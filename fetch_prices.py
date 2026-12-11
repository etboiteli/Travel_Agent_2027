"""
2027 七大生活圈 × 彈性天數機票追蹤引擎 (fetch_prices.py)
規則唯一基準詳見 SPEC.md：
1. 主價格統一為「成人 1 位、來回（Round-trip）含稅裸票價 (TWD)」，嚴禁把單程票價誤當來回票價。
2. booking_url 採 URL-safe Base64 tfs 完整編碼出發機場、抵達機場、去回日期、來回行程與 1 位成人。
3. 純來回機票主價格分級（不含行李費與當地交通費）：
   - 短途快閃 (3–5天)：hard_cap = NT$8,000 (`short_trip_hard_cap_twd: 8000`)，> NT$8,000 一律過濾隱藏。
   - 6天以上中長程：< NT$15,000 -> SWEET_SPOT；NT$15,000~19,999 -> ACCEPTABLE；>= NT$20,000 -> OVER_BUDGET
     （大陸 B 類兩段式內陸線除外，轉為 SMART_TIMING 智慧買點卡片）。
   - 尚未開賣 -> NOT_OPEN_YET (保留追蹤)。
4. 低價去程錨點延伸：短途快閃掃描 +3/+4/+5 天找出低價去程日後，自動延伸查詢同去程日 +7 天（下週同日回）
   與 快閃天數 + 7 天（3+7=10、4+7=11、5+7=12 天），並採並發排程與去重快取加速抓價。
5. 全航線統一最多 1 次轉機 (max_stops=1) ＋ 單向長轉機 Day Tour 規則：
   單段轉機 > 6 小時 (360 分鐘) 必須搭配另一趟 <= 4.5 小時順暢轉機，雙向皆 > 6 小時直接剔除；
   符合者標註「🏙️ 單向長轉機 Day Tour（去/回程轉機 Xh）」。
6. 行李費依「航空公司類型 × 天數 × 出發季節」動態估算，當地交通費獨立列示，絕不混算主票價。
"""

from __future__ import annotations

import csv
import json
import re
import sys
import threading
import time
from base64 import urlsafe_b64decode, urlsafe_b64encode
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
from datetime import date, datetime, timedelta, timezone
from pathlib import Path
from typing import Any
from urllib.parse import parse_qs, urlencode, urlparse

import requests
import yaml
from selectolax.lexbor import LexborHTMLParser

try:
    import pandas as pd  # type: ignore

    HAS_PANDAS = True
except ImportError:
    pd = None
    HAS_PANDAS = False


BASE_DIR = Path(__file__).resolve().parent
NETWORK_CONFIG_PATH = BASE_DIR / "travel_network.yaml"
HISTORY_CSV_PATH = BASE_DIR / "flight_history.csv"
DIGEST_MD_PATH = BASE_DIR / "daily_digest.md"
DASHBOARD_JSON_PATH = BASE_DIR / "dashboard_data.json"
INDEX_HTML_PATH = BASE_DIR / "index.html"

GOOGLE_FLIGHTS_SEARCH_URL = "https://www.google.com/travel/flights/search"
REQUEST_DELAY_SECONDS = 0.08
REQUEST_TIMEOUT_SECONDS = 25
DEFAULT_MAX_WORKERS = 6

CST_TZ = timezone(timedelta(hours=8))
WEEKDAY_ZH = ("一", "二", "三", "四", "五", "六", "日")

CSV_COLUMNS = [
    "timestamp",
    "window_id",
    "window",
    "month_key",
    "tier",
    "days",
    "zone_id",
    "zone_name",
    "proposal_type",
    "airport_role",
    "origin_airport",
    "route",
    "entry_airport",
    "exit_airport",
    "depart_date",
    "return_date",
    "travel_dates_short",
    "status",
    "price_tier",
    "visible_default",
    "airline",
    "is_lcc",
    "stops",
    "flight_duration",
    "layover_tag",
    "layover_detail",
    "flight_price_twd",
    "baggage_estimate_twd",
    "baggage_label",
    "local_transport_ref_twd",
    "local_transport_ref_label",
    "booking_url",
]


@dataclass
class LayoverInfo:
    minutes: int
    airport_code: str
    city: str
    start_dt: datetime | None
    end_dt: datetime | None


@dataclass
class FlightOption:
    airlines: list[str]
    stops: int
    duration_minutes: int | None
    total_price_twd: int
    per_person_price_twd: int
    bucket: str
    layover: LayoverInfo | None = None
    checked_bags_included: bool | None = None
    checked_bags_count: int | None = None


@dataclass
class FetchResult:
    status: str  # "OPEN", "NOT_OPEN_YET", "NETWORK_ERROR"
    best_flight: FlightOption | None = None
    all_options: list[FlightOption] | None = None
    search_url: str = ""
    booking_url: str = ""
    note: str = ""


# ==============================================================================
# Pure-Python Protobuf Encoder / Decoder for Google Flights `tfs` URL parameter
# ==============================================================================

SEAT_CODE_MAP = {
    "economy": 1,
    "premium-economy": 2,
    "business": 3,
    "first": 4,
}
SEAT_NAME_MAP = {v: k for k, v in SEAT_CODE_MAP.items()}

TRIP_CODE_MAP = {
    "round-trip": 1,
    "one-way": 2,
    "multi-city": 3,
}
TRIP_NAME_MAP = {v: k for k, v in TRIP_CODE_MAP.items()}


def _pb_encode_varint(value: int) -> bytes:
    out = bytearray()
    v = int(value)
    if v < 0:
        v &= (1 << 64) - 1
    while True:
        b = v & 0x7F
        v >>= 7
        if v:
            out.append(b | 0x80)
        else:
            out.append(b)
            break
    return bytes(out)


def _pb_encode_key(field_num: int, wire_type: int) -> bytes:
    return _pb_encode_varint((field_num << 3) | wire_type)


def _pb_field_varint(field_num: int, value: int) -> bytes:
    return _pb_encode_key(field_num, 0) + _pb_encode_varint(value)


def _pb_field_bytes(field_num: int, data: bytes) -> bytes:
    return _pb_encode_key(field_num, 2) + _pb_encode_varint(len(data)) + data


def _pb_decode_varint(buf: bytes, pos: int) -> tuple[int, int]:
    result = 0
    shift = 0
    n = len(buf)
    while pos < n:
        b = buf[pos]
        pos += 1
        result |= (b & 0x7F) << shift
        if not (b & 0x80):
            return result, pos
        shift += 7
        if shift > 64:
            raise ValueError("Invalid protobuf varint")
    raise ValueError("Truncated protobuf varint")


def _pb_iter_fields(buf: bytes) -> list[tuple[int, int, Any]]:
    pos = 0
    n = len(buf)
    fields: list[tuple[int, int, Any]] = []
    while pos < n:
        key, pos = _pb_decode_varint(buf, pos)
        field_num = key >> 3
        wire_type = key & 0x07
        if wire_type == 0:
            val, pos = _pb_decode_varint(buf, pos)
            fields.append((field_num, wire_type, val))
        elif wire_type == 2:
            length, pos = _pb_decode_varint(buf, pos)
            end = pos + length
            if end > n:
                raise ValueError("Truncated length-delimited protobuf field")
            fields.append((field_num, wire_type, buf[pos:end]))
            pos = end
        elif wire_type == 1:
            fields.append((field_num, wire_type, buf[pos : pos + 8]))
            pos += 8
        elif wire_type == 5:
            fields.append((field_num, wire_type, buf[pos : pos + 4]))
            pos += 4
        else:
            raise ValueError(f"Unsupported protobuf wire type: {wire_type}")
    return fields


def encode_tfs_string(
    *,
    legs: list[tuple[str, str, str]],
    trip: str,
    adults: int = 1,
    children: int = 0,
    infants_in_seat: int = 0,
    infants_on_lap: int = 0,
    seat: str = "economy",
    max_stops: int | None = None,
    max_layover_minutes: int | None = None,
    per_leg_max_layover: list[int | None] | None = None,
) -> str:
    """
    將航段、行程型態、乘客人數與轉機限制編碼為 Google Flights URL-safe Base64 `tfs` 字串。
    """
    if trip == "round-trip" and len(legs) != 2:
        raise ValueError(f"round-trip 必須精確包含 2 段航程 (去程+回程)，實際：{legs}")
    if trip == "multi-city" and len(legs) < 2:
        raise ValueError(f"multi-city 必須至少包含 2 段航程，實際：{legs}")

    msg = bytearray()
    for leg_idx, (leg_date, orig, dest) in enumerate(legs):
        fd = bytearray()
        fd += _pb_field_bytes(2, str(leg_date).encode("utf-8"))
        if max_stops is not None:
            fd += _pb_field_varint(5, int(max_stops))
        from_ap = _pb_field_bytes(2, str(orig).upper().encode("utf-8"))
        to_ap = _pb_field_bytes(2, str(dest).upper().encode("utf-8"))
        fd += _pb_field_bytes(13, from_ap)
        fd += _pb_field_bytes(14, to_ap)
        leg_max_lv = (
            per_leg_max_layover[leg_idx]
            if (per_leg_max_layover is not None and leg_idx < len(per_leg_max_layover))
            else max_layover_minutes
        )
        if leg_max_lv is not None:
            fd += _pb_field_varint(18, int(leg_max_lv))
        msg += _pb_field_bytes(3, bytes(fd))

    passengers = [
        *(1 for _ in range(max(1, int(adults)))),
        *(2 for _ in range(max(0, int(children)))),
        *(3 for _ in range(max(0, int(infants_in_seat)))),
        *(4 for _ in range(max(0, int(infants_on_lap)))),
    ]
    packed_pax = b"".join(_pb_encode_varint(p) for p in passengers)
    msg += _pb_field_bytes(8, packed_pax)
    msg += _pb_field_varint(9, SEAT_CODE_MAP.get(seat, 1))
    msg += _pb_field_varint(19, TRIP_CODE_MAP.get(trip, 1))

    return urlsafe_b64encode(bytes(msg)).decode("ascii")


def decode_tfs_string(tfs: str) -> dict[str, Any]:
    """解碼 Google Flights `tfs` Base64 Protobuf，供 --audit-urls 驗證航點、日期、來回行程與人數。"""
    raw_tfs = tfs.strip()
    padded = raw_tfs + "=" * (-len(raw_tfs) % 4)
    data = urlsafe_b64decode(padded.encode("ascii"))

    legs: list[dict[str, Any]] = []
    passengers: list[int] = []
    seat_code = 1
    trip_code = 1

    for fnum, wtype, val in _pb_iter_fields(data):
        if fnum == 3 and wtype == 2:
            leg_date = ""
            from_ap = ""
            to_ap = ""
            leg_max_stops = None
            leg_max_layover = None
            for lf, lw, lval in _pb_iter_fields(val):
                if lf == 2 and lw == 2:
                    leg_date = lval.decode("utf-8", errors="replace")
                elif lf == 5 and lw == 0:
                    leg_max_stops = int(lval)
                elif lf == 13 and lw == 2:
                    for af, aw, aval in _pb_iter_fields(lval):
                        if af == 2 and aw == 2:
                            from_ap = aval.decode("utf-8", errors="replace").upper()
                elif lf == 14 and lw == 2:
                    for af, aw, aval in _pb_iter_fields(lval):
                        if af == 2 and aw == 2:
                            to_ap = aval.decode("utf-8", errors="replace").upper()
                elif lf == 18 and lw == 0:
                    leg_max_layover = int(lval)
            legs.append(
                {
                    "date": leg_date,
                    "from_airport": from_ap,
                    "to_airport": to_ap,
                    "max_stops": leg_max_stops,
                    "max_layover_minutes": leg_max_layover,
                }
            )
        elif fnum == 8:
            if wtype == 2:
                ppos = 0
                while ppos < len(val):
                    pv, ppos = _pb_decode_varint(val, ppos)
                    passengers.append(int(pv))
            elif wtype == 0:
                passengers.append(int(val))
        elif fnum == 9 and wtype == 0:
            seat_code = int(val)
        elif fnum == 19 and wtype == 0:
            trip_code = int(val)

    return {
        "legs": legs,
        "passengers": passengers,
        "adults": sum(1 for p in passengers if p == 1),
        "seat": SEAT_NAME_MAP.get(seat_code, "unknown"),
        "trip": TRIP_NAME_MAP.get(trip_code, "unknown"),
    }


def decode_booking_url(url: str) -> dict[str, Any]:
    """從完整 Google Flights booking_url 解碼所有查詢參數與 tfs 行程資訊。"""
    parsed = urlparse(url)
    qs = parse_qs(parsed.query)
    tfs_list = qs.get("tfs", [])
    if not tfs_list:
        raise ValueError("booking_url 缺少 tfs 參數")
    decoded = decode_tfs_string(tfs_list[0])
    decoded["hl"] = (qs.get("hl") or [""])[0]
    decoded["curr"] = (qs.get("curr") or [""])[0]
    decoded["gl"] = (qs.get("gl") or [""])[0]
    decoded["host"] = parsed.netloc
    decoded["path"] = parsed.path
    return decoded


def build_query_params(
    *,
    legs: list[tuple[str, str, str]],
    trip: str,
    defaults: dict[str, Any],
    language: str = "zh-TW",
    max_layover_minutes: int | None = None,
    max_stops_override: int | None = None,
    per_leg_max_layover: list[int | None] | None = None,
) -> tuple[dict[str, str], str]:
    adults = int(defaults.get("adults", 1))
    children = int(defaults.get("children", 0))
    infants_in_seat = int(defaults.get("infants_in_seat", 0))
    infants_on_lap = int(defaults.get("infants_on_lap", 0))
    seat = str(defaults.get("seat", "economy"))
    max_stops = max_stops_override if max_stops_override is not None else defaults.get("max_stops", 1)
    if max_stops is not None:
        max_stops = int(max_stops)
    currency = str(defaults.get("currency", "TWD"))
    gl = str(defaults.get("gl", "TW"))
    lang = str(defaults.get("language", language))

    tfs = encode_tfs_string(
        legs=legs,
        trip=trip,
        adults=adults,
        children=children,
        infants_in_seat=infants_in_seat,
        infants_on_lap=infants_on_lap,
        seat=seat,
        max_stops=max_stops,
        max_layover_minutes=max_layover_minutes,
        per_leg_max_layover=per_leg_max_layover,
    )
    params = {"tfs": tfs, "hl": lang, "curr": currency, "gl": gl}
    booking_url = f"{GOOGLE_FLIGHTS_SEARCH_URL}?{urlencode(params)}"
    return params, booking_url


# ==============================================================================
# Core Domain Rules (Date formatting, Pricing, Baggage, Layovers, Smart Timing)
# ==============================================================================

def now_cst() -> datetime:
    return datetime.now(CST_TZ)


def format_cst_timestamp(dt: datetime | None = None) -> str:
    d = dt or now_cst()
    return d.strftime("%Y-%m-%d %H:%M:%S CST")


def format_date_with_weekday(date_str: str) -> str:
    d = date.fromisoformat(str(date_str))
    return f"{d.month:02d}/{d.day:02d}({WEEKDAY_ZH[d.weekday()]})"


def format_date_range_with_weekday(depart_date: str, return_date: str) -> str:
    """輸出如 03/19(五) - 03/22(一) 之精簡日期星期格式。"""
    return f"{format_date_with_weekday(depart_date)} - {format_date_with_weekday(return_date)}"


def compute_smart_buy_date(depart_date: str, lead_days: int = 45) -> tuple[str, str]:
    """出發日倒推 45 天，回傳 (YYYY-MM-DD, YYYY-MM-DD(週X))。"""
    d = date.fromisoformat(str(depart_date)) - timedelta(days=int(lead_days))
    return d.isoformat(), f"{d.isoformat()}({WEEKDAY_ZH[d.weekday()]})"


def _parse_google_time(value: Any) -> tuple[int, int]:
    if not isinstance(value, list):
        return (0, 0)
    padded = [*value, None, None]
    return (int(padded[0] or 0), int(padded[1] or 0))


def _parse_google_dt(date_arr: Any, time_arr: Any) -> datetime | None:
    try:
        if not isinstance(date_arr, list) or len(date_arr) < 3:
            return None
        y, m, d = int(date_arr[0]), int(date_arr[1]), int(date_arr[2])
        hh, mm = _parse_google_time(time_arr)
        return datetime(y, m, d, hh, mm)
    except (TypeError, ValueError):
        return None


def compute_window_overlap_hours(
    start_dt: datetime, end_dt: datetime, win_start_hour: int, win_end_hour: int
) -> float:
    if end_dt <= start_dt:
        return 0.0
    total_seconds = 0.0
    cur_date = start_dt.date() - timedelta(days=1)
    end_date = end_dt.date() + timedelta(days=1)
    while cur_date <= end_date:
        if win_start_hour < win_end_hour:
            w_start = datetime(cur_date.year, cur_date.month, cur_date.day, win_start_hour, 0)
            w_end = datetime(cur_date.year, cur_date.month, cur_date.day, win_end_hour, 0)
        else:
            w_start = datetime(cur_date.year, cur_date.month, cur_date.day, win_start_hour, 0)
            next_day = cur_date + timedelta(days=1)
            w_end = datetime(next_day.year, next_day.month, next_day.day, win_end_hour, 0)
        ov_start = max(start_dt, w_start)
        ov_end = min(end_dt, w_end)
        if ov_end > ov_start:
            total_seconds += (ov_end - ov_start).total_seconds()
        cur_date += timedelta(days=1)
    return total_seconds / 3600.0


def classify_airfare_tier(
    bare_roundtrip_price_twd: int | None,
    *,
    is_short_trip: bool = False,
    is_lcc: bool = False,
    short_trip_sweet_spot_max_twd: int = 5999,
    short_trip_hard_cap_twd: int = 8000,
    lcc_sweet_spot_max_twd: int = 5999,
    lcc_hard_cap_twd: int = 12000,
    full_service_sweet_spot_max_twd: int = 10999,
    full_service_hard_cap_twd: int = 16000,
) -> str:
    """
    純來回含稅裸票價分級規則（不含行李費與當地交通費；依天數 × 廉航/傳航分流）：
    - None -> NOT_OPEN_YET
    - 3–5 天短途快閃 (is_short_trip=True，廉航與傳航統一)：
      * < 6,000 (<= 5,999) -> SWEET_SPOT (🔥 破盤甜蜜價)
      * 6,000 ~ 8,000 -> ACCEPTABLE (✅ 達標可買)
      * > 8,000 -> OVER_BUDGET (🚫 一律過濾隱藏)
    - 6–14 天中長程 — 廉價航空 (is_lcc=True)：
      * < 6,000 (<= 5,999) -> SWEET_SPOT (🔥 破盤甜蜜價)
      * 6,000 ~ 12,000 -> ACCEPTABLE (✅ 達標可買)
      * > 12,000 -> OVER_BUDGET (🚫 一律過濾隱藏)
    - 6–14 天中長程 — 傳統航空 (is_lcc=False)：
      * < 11,000 (<= 10,999) -> SWEET_SPOT (🔥 破盤甜蜜價)
      * 11,000 ~ 16,000 -> ACCEPTABLE (✅ 達標可買)
      * > 16,000 -> OVER_BUDGET (🚫 過濾隱藏；大陸 B 類兩段式內陸線轉 SMART_TIMING)
    """
    if bare_roundtrip_price_twd is None:
        return "NOT_OPEN_YET"
    if is_short_trip:
        if bare_roundtrip_price_twd <= short_trip_sweet_spot_max_twd:
            return "SWEET_SPOT"
        if bare_roundtrip_price_twd <= short_trip_hard_cap_twd:
            return "ACCEPTABLE"
        return "OVER_BUDGET"
    if is_lcc:
        if bare_roundtrip_price_twd <= lcc_sweet_spot_max_twd:
            return "SWEET_SPOT"
        if bare_roundtrip_price_twd <= lcc_hard_cap_twd:
            return "ACCEPTABLE"
        return "OVER_BUDGET"
    if bare_roundtrip_price_twd <= full_service_sweet_spot_max_twd:
        return "SWEET_SPOT"
    if bare_roundtrip_price_twd <= full_service_hard_cap_twd:
        return "ACCEPTABLE"
    return "OVER_BUDGET"


def expand_short_trip_date_pairs(
    win: dict[str, Any],
    *,
    flash_offsets: list[int] | tuple[int, ...] = (3, 4, 5),
    blackout_ranges: list[tuple[str, str]] | None = None,
) -> list[dict[str, Any]]:
    """
    將 3–5 天快閃時間窗展開為短途快閃組合（主去程日搭配 +3, +4, +5 天回程，加上既定週六去程切入日）。
    自動避開農曆春節等 blackout 區間並去重。
    """
    raw_pairs = list(
        win.get("date_pairs")
        or [{"depart": str(win["depart_date"]), "return": str(win["return_date"]), "label": ""}]
    )
    expanded: list[dict[str, Any]] = []
    seen: set[tuple[str, str]] = set()
    blackouts = blackout_ranges or []

    def _add_pair(dep_iso: str, ret_iso: str, label: str) -> None:
        key = (dep_iso, ret_iso)
        if key in seen:
            return
        for b_start, b_end in blackouts:
            if dates_overlap(dep_iso, ret_iso, b_start, b_end):
                return
        seen.add(key)
        d1 = date.fromisoformat(dep_iso)
        d2 = date.fromisoformat(ret_iso)
        offset = max(1, (d2 - d1).days)
        expanded.append(
            {
                "depart": dep_iso,
                "return": ret_iso,
                "offset_days": offset,
                "days": offset + 1,
                "label": label,
            }
        )

    if raw_pairs:
        primary_dep = date.fromisoformat(str(raw_pairs[0]["depart"]))
        dep_wd = WEEKDAY_ZH[primary_dep.weekday()]
        for off in flash_offsets:
            ret_d = primary_dep + timedelta(days=int(off))
            ret_wd = WEEKDAY_ZH[ret_d.weekday()]
            _add_pair(
                primary_dep.isoformat(),
                ret_d.isoformat(),
                f"週{dep_wd}去～週{ret_wd}回 (+{int(off)}天)",
            )

    for rp in raw_pairs:
        dep_s = str(rp["depart"])
        ret_s = str(rp["return"])
        d1 = date.fromisoformat(dep_s)
        d2 = date.fromisoformat(ret_s)
        off = max(1, (d2 - d1).days)
        lbl = str(rp.get("label") or f"週{WEEKDAY_ZH[d1.weekday()]}去～週{WEEKDAY_ZH[d2.weekday()]}回")
        if f"+{off}" not in lbl:
            lbl = f"{lbl} (+{off}天)"
        _add_pair(dep_s, ret_s, lbl)

    return expanded


def expand_window_date_pairs(
    win: dict[str, Any],
    *,
    blackout_ranges: list[tuple[str, str]] | None = None,
) -> list[dict[str, Any]]:
    """
    將中圈 (medium_5_9) 與大圈 (large_9_14) 時間窗展開為多組切入日比價清單：
    - 若設定檔提供 `date_pairs`，逐組驗證避開 blackout 並計算精確天數與標籤。
    - 否則回傳主 `depart_date` ~ `return_date`。
    """
    raw_pairs = list(
        win.get("date_pairs")
        or [
            {
                "depart": str(win["depart_date"]),
                "return": str(win["return_date"]),
                "days": int(win["days"]),
                "label": "",
            }
        ]
    )
    expanded: list[dict[str, Any]] = []
    seen: set[tuple[str, str]] = set()
    blackouts = blackout_ranges or []

    for rp in raw_pairs:
        dep_s = str(rp["depart"])
        ret_s = str(rp["return"])
        key = (dep_s, ret_s)
        if key in seen:
            continue
        if any(dates_overlap(dep_s, ret_s, b_start, b_end) for b_start, b_end in blackouts):
            continue
        seen.add(key)
        d1 = date.fromisoformat(dep_s)
        d2 = date.fromisoformat(ret_s)
        off = max(1, (d2 - d1).days)
        days_inclusive = int(rp.get("days") or (off + 1))
        lbl = str(rp.get("label") or "")
        if not lbl and len(raw_pairs) > 1:
            lbl = f"週{WEEKDAY_ZH[d1.weekday()]}去～週{WEEKDAY_ZH[d2.weekday()]}回 ({days_inclusive}天)"
        expanded.append(
            {
                "depart": dep_s,
                "return": ret_s,
                "offset_days": off,
                "days": days_inclusive,
                "label": lbl,
            }
        )

    return expanded


def build_anchor_extension_pairs(
    anchor_depart: str,
    flash_offset_days: int,
    *,
    week_offset_days: int = 7,
    flash_plus_days: int = 7,
) -> list[dict[str, Any]]:
    """
    低價去程錨點跨週延伸：
    使用同一個去程日 `anchor_depart`，延伸查詢：
    1. +7 天（下週同日回，如週五去下週五回）
    2. 快閃天數 + 7 天（如 3+7=10 天、4+7=11 天、5+7=12 天）
    """
    dep_d = date.fromisoformat(str(anchor_depart))
    dep_wd = WEEKDAY_ZH[dep_d.weekday()]
    specs: list[tuple[int, str]] = [
        (int(week_offset_days), f"錨點延伸 +{int(week_offset_days)}天（週{dep_wd}去下週{dep_wd}回）"),
        (
            int(flash_offset_days) + int(flash_plus_days),
            f"錨點延伸 +{int(flash_offset_days) + int(flash_plus_days)}天（快閃+{int(flash_offset_days)}再+7天）",
        ),
    ]
    out: list[dict[str, Any]] = []
    seen_offsets: set[int] = set()
    for off, lbl in specs:
        if off <= 0 or off in seen_offsets:
            continue
        seen_offsets.add(off)
        ret_d = dep_d + timedelta(days=off)
        days_inclusive = off + 1
        ext_tier = "medium_5_9" if days_inclusive <= 9 else "large_9_14"
        out.append(
            {
                "depart": dep_d.isoformat(),
                "return": ret_d.isoformat(),
                "offset_days": off,
                "days": days_inclusive,
                "tier": ext_tier,
                "label": lbl,
            }
        )
    return out


def estimate_baggage_reference(
    *,
    is_lcc: bool,
    days: int,
    depart_date: str,
    tier: str | None = None,
    checked_bags_included: bool | None = None,
) -> dict[str, Any]:
    """
    行李資訊顯示規則（優先依據 Google Flights `ds:1` 解析之實際託運行李欄位，絕不混算進主票價）：
    - checked_bags_included is True（Google Flights 明確含免費託運）：
      `🧳 已含免費託運行李 (NT$0)`
    - checked_bags_included is False（Google Flights 明確不含託運）：
      `🎒 不含託運行李（依天數／季節預估加購 +NT$1,800~2,800）`
    - checked_bags_included is None（Google Flights 未回傳行李資訊／未知空值）：
      強制標示 `⚠️ 行李資訊未標示（請點訂票連結確認是否含託運）`
    """
    if checked_bags_included is True:
        return {
            "status": "included",
            "estimate_twd": 0,
            "label": "🧳 已含免費託運行李 (NT$0)",
            "season": "included",
        }

    if checked_bags_included is None:
        return {
            "status": "unknown",
            "estimate_twd": 0,
            "label": "⚠️ 行李資訊未標示（請點訂票連結確認是否含託運）",
            "season": "unknown",
        }

    month = date.fromisoformat(str(depart_date)).month
    is_spring_summer = month in {4, 5, 6, 7, 8, 9, 10}
    season_key = "spring_summer" if is_spring_summer else "autumn_winter"

    eff_tier = tier
    if eff_tier not in {"small_3_5", "medium_5_9", "large_9_14"}:
        if days <= 5:
            eff_tier = "small_3_5"
        elif days <= 9:
            eff_tier = "medium_5_9"
        else:
            eff_tier = "large_9_14"

    if eff_tier == "small_3_5":
        if is_spring_summer:
            return {
                "status": "excluded",
                "estimate_twd": 1800,
                "label": "🎒 不含託運行李（可手提 NT$0，依春夏短途預估加購 20kg +NT$1,800）",
                "season": season_key,
            }
        return {
            "status": "excluded",
            "estimate_twd": 1800,
            "label": "🎒 不含託運行李（依秋冬短途預估加購 20kg +NT$1,800）",
            "season": season_key,
        }

    if eff_tier == "medium_5_9":
        if is_spring_summer:
            return {
                "status": "excluded",
                "estimate_twd": 2000,
                "label": "🎒 不含託運行李（依春夏中程預估加購 20kg +NT$2,000）",
                "season": season_key,
            }
        return {
            "status": "excluded",
            "estimate_twd": 2800,
            "label": "🎒 不含託運行李（依秋冬中程預估加購 25-30kg +NT$2,800）",
            "season": season_key,
        }

    return {
        "status": "excluded",
        "estimate_twd": 2800,
        "label": "🎒 不含託運行李（依長程預估加購 25-30kg +NT$2,800）",
        "season": season_key,
    }


def should_reject_short_trip_hub(
    *,
    days: int,
    one_way_transit_hours: float,
    max_days: int = 4,
    max_hours: float = 2.5,
) -> bool:
    """僅在天數 <= 4 天時過濾掉單程地面接駁 > 2.5 小時的遠端跳板。"""
    return days <= max_days and one_way_transit_hours > max_hours


def _airline_free_hotel_policy(airlines: list[str], airport_code: str) -> str:
    joined = " ".join(airlines)
    code_up = (airport_code or "").upper()
    if "南方航空" in joined or "China Southern" in joined:
        return (
            "中國南方航空：國際轉國內聯程中轉超過 6~8 小時（廣州 CAN／北京大興 PKX／深圳 SZX／鄭州 CGO／武漢等樞紐），"
            "符合指定艙等通常可免費申請 1 晚中轉住宿（含接駁）；開票後務必透過南航 App／官網或客服提前預訂確認艙等資格"
            + ("（上海浦東 PVG 非主基地，特別需提前致電確認）" if code_up == "PVG" else "。")
        )
    if "國際航空" in joined or "Air China" in joined:
        return (
            "中國國際航空：北京首都 (PEK)／成都天府 (TFU)／上海 (PVG) 隔夜聯程中轉（6~24 小時），"
            "符合艙等可於國航 App「中轉住宿」免費預約 1 晚（建議起飛前 48 小時以上申請，特價促銷艙須先核對資格）。"
        )
    if "東方航空" in joined or "China Eastern" in joined:
        return (
            "中國東方航空：上海浦東 (PVG)／昆明 (KMG)／北京大興 (PKX) 隔夜聯程中轉符合指定艙等可申請中轉酒店，"
            "惟超低促銷艙常不含免費住宿，開票前請先致電東航確認。"
        )
    if "廈門航空" in joined or "XiamenAir" in joined:
        return (
            "廈門航空：廈門 (XMN)／福州 (FOC) 隔夜中轉（6~24 小時）常提供免費中轉住宿或休息室，"
            "須於行前透過廈航官網／小程序預約並確認行李是否直掛。"
        )
    if "深圳航空" in joined or "Shenzhen Airlines" in joined:
        return (
            "深圳航空：深圳寶安 (SZX) 隔夜聯程中轉（6~24 小時）符合艙等可向深航客服申請免費中轉住宿，"
            "建議訂票後 24 小時內電話預約。"
        )
    if "四川航空" in joined or "Sichuan Airlines" in joined:
        return (
            "四川航空：成都天府 (TFU) 隔夜聯程中轉符合艙等可透過川航 App 免費申請中轉酒店，請提前確認艙等與接駁班次。"
        )
    return (
        "請於開票前確認該航司聯程艙等是否附贈免費中轉住宿，並確認託運行李是否直掛最終目的地（是否需於中轉地提領重掛）。"
    )


def _recommended_overnight_lodging(hours: float, airport_code: str, city: str) -> str:
    loc = f"{city} ({airport_code})" if (city and airport_code) else (city or airport_code or "中轉機場")
    if hours <= 8.5:
        return (
            f"等待約 {hours:.1f} 小時偏緊湊，優先建議入住 {loc} 航廈內過境計時旅館／膠囊休息艙，"
            "免去往返市區與重複安檢耗時；記得備妥有效台胞證或入境證件以備領取行李。"
        )
    return (
        f"跨夜等待約 {hours:.1f} 小時，建議優先使用航司免費中轉酒店；若不符資格，推薦入住 {loc} "
        "航廈連通飯店或車程 10 分鐘內附 24h 免費接駁巴士的連鎖商旅（需備有效台胞證／入境證件）。"
    )


DEFAULT_TRANSIT_CITY_GUIDES: dict[str, dict[str, str]] = {
    "SIN": {
        "city": "新加坡",
        "metro_route": "星耀樟宜 Jewel 瀑布／地鐵東西線 ~35 分鐘直達【濱海灣金沙／魚尾獅公園／牛車水美食】",
        "hotel_note": "新加坡樟宜機場提供免費市區導覽 Free Singapore Tour（轉機 5.5~24 小時可預約），亦有航廈內過境旅館。",
    },
    "HKG": {
        "city": "香港",
        "metro_route": "機場快線 24 分鐘直達【中環／尖沙咀維港／東涌昂坪 360 纜車】",
        "hotel_note": "香港國際機場轉機動線順暢，持台胞證或預辦入境登記可輕鬆快閃中環或東涌。",
    },
    "MNL": {
        "city": "馬尼拉",
        "metro_route": "Grab ~25 分鐘可達【馬尼拉灣 MOA 亞洲購物中心／馬卡蒂商圈】（建議預留 3.5 小時返場）",
        "hotel_note": "馬尼拉機場航廈間交通較塞車，若非同航廈轉機務必保留充裕時間並確認簽證規定。",
    },
    "BKK": {
        "city": "曼谷",
        "metro_route": "機場快線 ARL ~30 分鐘直達市區【Phaya Thai／Siam 暹羅商圈／水門市場】",
        "hotel_note": "曼谷素萬那普轉機可輕裝搭機場快線進市區按摩與吃泰菜，返場請預留 3 小時。",
    },
    "TAO": {
        "city": "青島",
        "metro_route": "地鐵 8 號線轉 3 號線 ~45 分鐘進市區【棧橋／八大關／五四廣場／啤酒街】",
        "hotel_note": "山東航空於青島膠東主基地提供指定聯程艙等免費中轉住宿／休息室，開票後可透過山航 App 或客服預約。",
    },
    "XMN": {
        "city": "廈門",
        "metro_route": "BRT／計程車 ~25 分鐘直達【中山路步行街／沙坡尾／鼓浪嶼渡輪碼頭】",
        "hotel_note": "廈門航空於廈門高崎主基地提供 6~24 小時中轉免費住宿或中轉休息室，行前請透過廈航官網／小程序預約。",
    },
    "SZX": {
        "city": "深圳",
        "metro_route": "地鐵 11 號線 ~40 分鐘直達【蛇口海上世界（明華輪、濱海長廊、蛇口老街美食）＋前海灣】",
        "hotel_note": "南航隔夜中轉住宿申請提醒：國際轉國內聯程符合艙等與時數，開票後務必於南航 App／官網／客服提前預約免費中轉酒店（含接駁）。",
    },
    "CAN": {
        "city": "廣州",
        "metro_route": "地鐵 3 號線 ~45 分鐘直達【珠江新城／花城廣場／永慶坊西關美食】",
        "hotel_note": "南航主基地（廣州白雲）免費中轉住宿提醒：南航國際聯程中轉符合艙等可免費申請中轉酒店與接駁，起飛前請於南航 App 預約。",
    },
    "PEK": {
        "city": "北京",
        "metro_route": "機場快軌 ~30 分鐘進市區【前門大街／故宮周邊／三里屯】",
        "hotel_note": "國航／南航中轉住宿提醒：北京首都國際聯程隔夜中轉符合指定艙等，可於國航 App 提前 48 小時免費申請中轉酒店。",
    },
    "PKX": {
        "city": "北京",
        "metro_route": "機場快軌 ~30 分鐘進市區【前門大街／故宮周邊／三里屯】",
        "hotel_note": "國航／南航中轉住宿提醒：北京大興國際聯程隔夜中轉符合指定艙等，可於南航／東航 App 提前預約免費中轉住宿。",
    },
    "PVG": {
        "city": "上海",
        "metro_route": "磁浮／地鐵 ~45 分鐘直達【外灘／陸家嘴／武康路】",
        "hotel_note": "上海浦東中轉住宿提醒：東航／國航指定艙等可查詢免費中轉住宿；南航非主基地請致電確認，或選航廈連通飯店／磁浮沿線商旅。",
    },
    "SHA": {
        "city": "上海",
        "metro_route": "磁浮／地鐵 ~45 分鐘直達【外灘／陸家嘴／武康路】",
        "hotel_note": "上海虹橋中轉住宿提醒：鄰近虹橋樞紐與市區地鐵，可優先查詢承運航司免費中轉住宿或入住虹橋周邊商旅。",
    },
    "TFU": {
        "city": "成都",
        "metro_route": "地鐵 18 號線 ~40 分鐘直達【太古里／寬窄巷子／地道火鍋】",
        "hotel_note": "國航／川航成都天府隔夜聯程中轉符合指定艙等可於 App 申請免費中轉住宿，建議提前預約並確認行李直掛。",
    },
    "CTU": {
        "city": "成都",
        "metro_route": "地鐵 18 號線／10 號線 ~40 分鐘直達【太古里／寬窄巷子／地道火鍋】",
        "hotel_note": "成都雙流距市區近，可查詢國航／川航免費中轉住宿或入住航廈周邊飯店。",
    },
    "DEFAULT": {
        "city": "中轉城市",
        "metro_route": "機場快線進市區半日遊（建議預留 3 小時通關與返場）",
        "hotel_note": "航廈內過境旅館或機場周邊附接駁飯店建議（開票前請先確認承運航司是否提供免費中轉住宿與行李直掛）。",
    },
}


def _format_hours_compact(hours: float) -> str:
    txt = f"{float(hours):.1f}"
    return txt[:-2] if txt.endswith(".0") else txt


def get_transit_city_guide(
    airport_code: str,
    city: str = "",
    guides_cfg: dict[str, Any] | None = None,
) -> dict[str, str]:
    guides = {**DEFAULT_TRANSIT_CITY_GUIDES, **(guides_cfg or {})}
    code_up = (airport_code or "").upper()
    if code_up in guides:
        return dict(guides[code_up])
    city_s = (city or "").strip()
    city_fallback_map = {
        "新加坡": "SIN",
        "香港": "HKG",
        "馬尼拉": "MNL",
        "曼谷": "BKK",
        "青島": "TAO",
        "廈門": "XMN",
        "深圳": "SZX",
        "廣州": "CAN",
        "北京": "PEK",
        "上海": "PVG",
        "成都": "TFU",
    }
    for kw, mapped_code in city_fallback_map.items():
        if kw in city_s and mapped_code in guides:
            return dict(guides[mapped_code])
    base = dict(guides.get("DEFAULT", DEFAULT_TRANSIT_CITY_GUIDES["DEFAULT"]))
    if city_s:
        base["city"] = city_s
    return base


def evaluate_roundtrip_layover_combo(
    out_layover_hours: float | None,
    ret_layover_hours: float | None,
    *,
    long_min_hours: float = 6.0,
    long_max_hours: float = 28.0,
    other_max_hours: float = 4.5,
) -> tuple[str, str | None, str]:
    """
    單向長轉機 Day Tour 檢核（> 6 小時 / 360 分鐘）：
    - 任一趟 > 28h -> REJECT_OVER_28H
    - 去程與回程同時 > 6h -> REJECT_BOTH_LONG（直接剔除）
    - 僅回程 > 6h 且去程 <= 4.5h -> SINGLE_DAY_TOUR_OK, "回程"
    - 僅去程 > 6h 且回程 <= 4.5h -> SINGLE_DAY_TOUR_OK, "去程"
    - 一趟 > 6h 但另一趟 > 4.5h -> REJECT_OTHER_TOO_LONG（直接剔除）
    - 兩趟皆 <= 6h -> NORMAL
    """
    out_h = max(0.0, float(out_layover_hours or 0.0))
    ret_h = max(0.0, float(ret_layover_hours or 0.0))

    if out_h > long_max_hours or ret_h > long_max_hours:
        return (
            "REJECT_OVER_28H",
            None,
            f"單程轉機超過 {long_max_hours:.0f} 小時無效滯留（去 {out_h:.1f}h / 回 {ret_h:.1f}h），直接淘汰",
        )
    if out_h > long_min_hours and ret_h > long_min_hours:
        return (
            "REJECT_BOTH_LONG",
            None,
            f"去程 ({out_h:.1f}h) 與回程 ({ret_h:.1f}h) 兩趟同時 > {long_min_hours:.0f} 小時，依單向長轉機原則直接剔除",
        )
    if ret_h > long_min_hours:
        if out_h <= other_max_hours:
            return (
                "SINGLE_DAY_TOUR_OK",
                "回程",
                f"去程順暢 ({out_h:.1f}h <= {other_max_hours:.1f}h) ＋ 回程 {ret_h:.1f}h 單向長轉機 Day Tour",
            )
        return (
            "REJECT_OTHER_TOO_LONG",
            None,
            f"回程長轉機 ({ret_h:.1f}h) 但去程轉機 {out_h:.1f}h > {other_max_hours:.1f}h，直接剔除",
        )
    if out_h > long_min_hours:
        if ret_h <= other_max_hours:
            return (
                "SINGLE_DAY_TOUR_OK",
                "去程",
                f"去程 {out_h:.1f}h 單向長轉機 Day Tour ＋ 回程順暢 ({ret_h:.1f}h <= {other_max_hours:.1f}h)",
            )
        return (
            "REJECT_OTHER_TOO_LONG",
            None,
            f"去程長轉機 ({out_h:.1f}h) 但回程轉機 {ret_h:.1f}h > {other_max_hours:.1f}h，直接剔除",
        )
    return ("NORMAL", None, f"雙程皆 <= {long_min_hours:.0f}h 常規轉機")


def build_layover_plan(
    *,
    layover_minutes: int | None,
    airport_code: str = "",
    city: str = "",
    start_dt: datetime | None = None,
    end_dt: datetime | None = None,
    airlines: list[str] | None = None,
    direction_label: str = "",
    other_leg_hours: float | None = None,
    guides_cfg: dict[str, Any] | None = None,
) -> dict[str, Any]:
    if layover_minutes is None or layover_minutes <= 0:
        return {
            "tag": "",
            "kind": "direct",
            "direction": "",
            "direction_label": "",
            "detail": "",
            "city": "",
            "airport_code": "",
            "hours": 0.0,
            "other_leg_hours": None,
            "time_window": "",
            "sightseeing_usable_hours": None,
            "metro_route": "",
            "airline_policy": "",
            "lodging_advice": "",
            "other_leg_note": "",
        }

    hours = round(layover_minutes / 60.0, 1)
    h_str = _format_hours_compact(hours)
    code_up = (airport_code or "").upper()
    city_str = (city or "").strip()
    guide = get_transit_city_guide(code_up, city_str, guides_cfg=guides_cfg)
    display_city = city_str or guide.get("city", "")
    loc_label = f"{display_city} ({code_up})" if (display_city and code_up) else (display_city or code_up or "中轉點")

    time_window = ""
    if start_dt and end_dt:
        plus_day = "+1" if end_dt.date() > start_dt.date() else ""
        time_window = f"抵達 {start_dt.strftime('%H:%M')} → 起飛 {end_dt.strftime('%H:%M')}{plus_day}"
    detail = f"{loc_label} 轉機 {h_str}h" + (f"｜{time_window}" if time_window else "")

    daytime_hours = (
        compute_window_overlap_hours(start_dt, end_dt, 8, 19)
        if (start_dt and end_dt)
        else 0.0
    )

    if hours <= 4.5:
        return {
            "tag": "[⚡ 順暢轉機]",
            "kind": "smooth",
            "direction": "",
            "direction_label": "",
            "detail": detail,
            "city": display_city,
            "airport_code": code_up,
            "hours": hours,
            "other_leg_hours": other_leg_hours,
            "time_window": time_window,
            "sightseeing_usable_hours": None,
            "metro_route": "",
            "airline_policy": "",
            "lodging_advice": "",
            "other_leg_note": "",
        }

    if layover_minutes > 360 and hours <= 28.0:
        dir_word = "回程" if "回程" in (direction_label or "") else "去程"
        dir_lbl = f"{dir_word}轉機（最推薦）" if dir_word == "回程" else "去程轉機"
        tag = f"🏙️ 單向長轉機 Day Tour（{dir_word}轉機 {h_str}h）"
        usable_base = daytime_hours if daytime_hours > 0 else min(10.0, hours * 0.55)
        usable_hours = round(max(1.5, usable_base - 2.5), 1)
        other_note = (
            f"另一趟轉機僅 {other_leg_hours:.1f}h（<= 4.5h，符合單向長轉機原則）"
            if other_leg_hours is not None
            else "符合單向長轉機原則（另一趟 <= 4.5h）"
        )
        stopover_detail = (
            f"{dir_lbl}｜{loc_label} 轉機 {h_str}h（約可出境順遊 {usable_hours:.1f} 小時）"
            + (f"｜{time_window}" if time_window else "")
        )
        policy = guide.get("hotel_note") or _airline_free_hotel_policy(airlines or [], code_up)
        return {
            "tag": tag,
            "kind": "single_day_tour",
            "direction": dir_word,
            "direction_label": dir_lbl,
            "detail": stopover_detail,
            "city": display_city,
            "airport_code": code_up,
            "hours": hours,
            "other_leg_hours": other_leg_hours,
            "time_window": time_window,
            "sightseeing_usable_hours": usable_hours,
            "metro_route": guide["metro_route"],
            "airline_policy": policy,
            "lodging_advice": _recommended_overnight_lodging(hours, code_up, display_city),
            "other_leg_note": other_note,
        }

    return {
        "tag": f"[⏱️ 轉機 {h_str}h]",
        "kind": "medium",
        "direction": "",
        "direction_label": "",
        "detail": detail,
        "city": display_city,
        "airport_code": code_up,
        "hours": hours,
        "other_leg_hours": other_leg_hours,
        "time_window": time_window,
        "sightseeing_usable_hours": round(max(0.0, daytime_hours - 2.5), 1) if daytime_hours >= 4.5 else None,
        "metro_route": "",
        "airline_policy": "",
        "lodging_advice": "",
        "other_leg_note": "",
    }


# ==============================================================================
# Google Flights HTML Parser & HTTP Query Client
# ==============================================================================

def _extract_group_flights(
    group: Any,
    bucket: str,
    priced_passengers: int,
    max_stops: int | None,
    max_layover_minutes: int | None = 1680,
) -> list[FlightOption]:
    options: list[FlightOption] = []
    if not isinstance(group, list):
        return options
    for item in group:
        try:
            flight = item[0]
            price_block = item[1]
            raw_price = None
            if isinstance(price_block, list) and price_block:
                first_price = price_block[0]
                if isinstance(first_price, list):
                    if len(first_price) > 1 and isinstance(first_price[1], (int, float)):
                        raw_price = first_price[1]
                    elif len(first_price) == 1 and isinstance(first_price[0], (int, float)):
                        raw_price = first_price[0]
                elif isinstance(first_price, (int, float)):
                    raw_price = first_price
            if not isinstance(raw_price, (int, float)) or raw_price <= 0:
                continue

            legs = flight[2] if len(flight) > 2 and isinstance(flight[2], list) else []
            stops = max(0, len(legs) - 1) if legs else 0
            if max_stops is not None and stops > max_stops:
                continue

            raw_airlines = flight[1] if len(flight) > 1 and isinstance(flight[1], list) else []
            airlines = [str(a).strip() for a in raw_airlines if a] or ["未知航空"]

            duration_minutes: int | None = None
            if len(flight) > 9 and isinstance(flight[9], (int, float)) and flight[9] > 0:
                duration_minutes = int(flight[9])
            elif legs:
                leg_durs = [
                    int(lg[11])
                    for lg in legs
                    if isinstance(lg, list) and len(lg) > 11 and isinstance(lg[11], (int, float))
                ]
                if leg_durs:
                    duration_minutes = sum(leg_durs)

            layover_info: LayoverInfo | None = None
            exceeds_max_layover = False
            if stops >= 1:
                raw_layovers = flight[13] if len(flight) > 13 and isinstance(flight[13], list) else []
                parsed_layovers: list[LayoverInfo] = []
                lv_count = max(len(raw_layovers), max(0, len(legs) - 1))
                for idx_lv in range(lv_count):
                    l_mins = None
                    l_code = ""
                    l_city = ""
                    if idx_lv < len(raw_layovers) and isinstance(raw_layovers[idx_lv], list):
                        lv = raw_layovers[idx_lv]
                        if len(lv) > 0 and isinstance(lv[0], (int, float)):
                            l_mins = int(lv[0])
                        if len(lv) > 1 and lv[1]:
                            l_code = str(lv[1])
                        if len(lv) > 5 and lv[5]:
                            l_city = str(lv[5])
                        elif len(lv) > 4 and lv[4]:
                            l_city = str(lv[4])

                    start_dt = None
                    end_dt = None
                    if (
                        idx_lv + 1 < len(legs)
                        and isinstance(legs[idx_lv], list)
                        and isinstance(legs[idx_lv + 1], list)
                    ):
                        if len(legs[idx_lv]) > 21 and len(legs[idx_lv + 1]) > 20:
                            start_dt = _parse_google_dt(legs[idx_lv][21], legs[idx_lv][10])
                            end_dt = _parse_google_dt(legs[idx_lv + 1][20], legs[idx_lv + 1][8])
                        if not l_code and len(legs[idx_lv]) > 6 and legs[idx_lv][6]:
                            l_code = str(legs[idx_lv][6])
                        if l_mins is None and start_dt and end_dt and end_dt > start_dt:
                            l_mins = int((end_dt - start_dt).total_seconds() // 60)

                    if l_mins is not None and l_mins > 0:
                        if max_layover_minutes is not None and l_mins > max_layover_minutes:
                            exceeds_max_layover = True
                            break
                        parsed_layovers.append(
                            LayoverInfo(
                                minutes=l_mins,
                                airport_code=l_code,
                                city=l_city,
                                start_dt=start_dt,
                                end_dt=end_dt,
                            )
                        )
                if exceeds_max_layover:
                    continue
                if parsed_layovers:
                    layover_info = max(parsed_layovers, key=lambda x: x.minutes)

            checked_bags_included: bool | None = None
            checked_bags_count: int | None = None
            bag_block = item[4] if len(item) > 4 and isinstance(item[4], list) else None
            if bag_block:
                raw_checked = None
                if len(bag_block) > 5 and isinstance(bag_block[5], int):
                    raw_checked = bag_block[5]
                elif (
                    len(bag_block) > 6
                    and isinstance(bag_block[6], list)
                    and len(bag_block[6]) > 0
                    and isinstance(bag_block[6][0], int)
                ):
                    raw_checked = bag_block[6][0]
                if raw_checked is not None:
                    checked_bags_count = int(raw_checked)
                    checked_bags_included = checked_bags_count >= 1

            options.append(
                FlightOption(
                    airlines=airlines,
                    stops=stops,
                    duration_minutes=duration_minutes,
                    total_price_twd=int(round(raw_price)),
                    per_person_price_twd=int(round(raw_price / max(1, priced_passengers))),
                    bucket=bucket,
                    layover=layover_info,
                    checked_bags_included=checked_bags_included,
                    checked_bags_count=checked_bags_count,
                )
            )
        except (IndexError, TypeError, ValueError):
            continue
    return options


def parse_flights_html(
    html: str,
    *,
    priced_passengers: int = 1,
    max_stops: int | None = None,
    max_layover_minutes: int | None = 1680,
) -> tuple[bool, list[FlightOption]]:
    parser = LexborHTMLParser(html)
    script = parser.css_first(r"script.ds\:1")
    if script is None:
        return False, []
    js = script.text()
    if "data:" not in js:
        return False, []
    after_data = js.split("data:", 1)[1]
    if ", sideChannel:" in after_data:
        data_str = after_data.split(", sideChannel:", 1)[0].strip()
    else:
        data_str = after_data.rsplit(",", 1)[0].strip()
    if data_str.endswith("errorHasStatus: true") or not data_str.startswith("["):
        return True, []
    try:
        payload = json.loads(data_str)
    except json.JSONDecodeError:
        return True, []
    if not isinstance(payload, list):
        return True, []

    best_group = (
        payload[2][0]
        if len(payload) > 2 and isinstance(payload[2], list) and len(payload[2]) > 0
        else None
    )
    other_group = (
        payload[3][0]
        if len(payload) > 3 and isinstance(payload[3], list) and len(payload[3]) > 0
        else None
    )
    options: list[FlightOption] = []
    options.extend(_extract_group_flights(best_group, "best", priced_passengers, max_stops, max_layover_minutes))
    options.extend(_extract_group_flights(other_group, "other", priced_passengers, max_stops, max_layover_minutes))
    return True, options


def build_google_flights_session() -> requests.Session:
    session = requests.Session()
    session.headers.update(
        {
            "User-Agent": (
                "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
                "AppleWebKit/537.36 (KHTML, like Gecko) "
                "Chrome/131.0.0.0 Safari/537.36"
            ),
            "Accept-Language": "zh-TW,zh;q=0.9,en-US;q=0.8,en;q=0.7",
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        }
    )
    session.cookies.set("SOCS", "CAESHAgBEhIaAB", domain=".google.com")
    return session


class FlightQueryClient:
    def __init__(self, defaults: dict[str, Any], *, max_layover_minutes: int = 1680) -> None:
        self.defaults = dict(defaults)
        self.defaults["adults"] = int(defaults.get("adults", 1))
        self.max_layover_minutes = max_layover_minutes
        self._local = threading.local()
        self._lock = threading.Lock()
        self._cache: dict[tuple[str, tuple[tuple[str, str, str], ...], int | None], FetchResult] = {}
        self._inflight: dict[tuple[str, tuple[tuple[str, str, str], ...], int | None], threading.Event] = {}
        self.http_calls = 0

    def _get_session(self) -> requests.Session:
        sess = getattr(self._local, "session", None)
        if sess is None:
            sess = build_google_flights_session()
            self._local.session = sess
        return sess

    def _reset_session(self) -> requests.Session:
        sess = build_google_flights_session()
        self._local.session = sess
        return sess

    def prefetch(
        self,
        queries: list[tuple[str, list[tuple[str, str, str]], int | None]],
        *,
        max_workers: int = DEFAULT_MAX_WORKERS,
    ) -> None:
        """去重後並發預抓多個獨立查詢，顯著縮短整體抓價時間並確保快取命中。"""
        unique_jobs: list[tuple[str, list[tuple[str, str, str]], int | None]] = []
        seen_keys: set[tuple[str, tuple[tuple[str, str, str], ...], int | None]] = set()
        for trip, legs, max_stops in queries:
            eff_ms = int(max_stops) if max_stops is not None else int(self.defaults.get("max_stops", 1))
            key = (trip, tuple(legs), eff_ms)
            if key in seen_keys:
                continue
            with self._lock:
                if key in self._cache:
                    continue
            seen_keys.add(key)
            unique_jobs.append((trip, legs, eff_ms))

        if not unique_jobs:
            return
        workers = max(1, min(int(max_workers), len(unique_jobs)))
        with ThreadPoolExecutor(max_workers=workers) as pool:
            futures = [
                pool.submit(self.query, trip=t, legs=lg, max_stops=ms)
                for (t, lg, ms) in unique_jobs
            ]
            for fut in as_completed(futures):
                try:
                    fut.result()
                except Exception:
                    pass

    def query(
        self,
        *,
        trip: str,
        legs: list[tuple[str, str, str]],
        max_stops: int | None = None,
    ) -> FetchResult:
        if trip == "round-trip":
            if len(legs) != 2 or legs[0][1] != legs[1][2] or legs[0][2] != legs[1][1]:
                raise ValueError(f"來回行程航段驗證失敗（嚴禁誤查單程）：{legs}")

        eff_max_stops = max_stops if max_stops is not None else self.defaults.get("max_stops", 1)
        if eff_max_stops is not None:
            eff_max_stops = int(eff_max_stops)

        cache_key = (trip, tuple(legs), eff_max_stops)
        while True:
            with self._lock:
                cached = self._cache.get(cache_key)
                if cached is not None:
                    return cached
                inflight_ev = self._inflight.get(cache_key)
                if inflight_ev is None:
                    inflight_ev = threading.Event()
                    self._inflight[cache_key] = inflight_ev
                    break
            inflight_ev.wait()

        try:
            adults = int(self.defaults.get("adults", 1))
            children = int(self.defaults.get("children", 0))
            infants_in_seat = int(self.defaults.get("infants_in_seat", 0))
            priced_passengers = max(1, adults + children + infants_in_seat)

            # 取消查詢層過度轉機時間限制（tfs 不鎖定 field 18），讓廉航（虎航、越捷、酷航等）與 OTA 完整回傳，
            # 再由 Python 層依 max_stops=1 與單向長轉機 Day Tour 規則精準篩選。
            params, booking_url = build_query_params(
                legs=legs,
                trip=trip,
                defaults=self.defaults,
                language=str(self.defaults.get("language", "zh-TW")),
                max_layover_minutes=None,
                max_stops_override=eff_max_stops,
            )

            if REQUEST_DELAY_SECONDS > 0:
                time.sleep(REQUEST_DELAY_SECONDS)

            last_error = ""
            sess = self._get_session()
            for attempt in range(4):
                if attempt > 0:
                    time.sleep(0.5 * attempt)
                    sess = self._reset_session()
                with self._lock:
                    self.http_calls += 1
                try:
                    resp = sess.get(
                        GOOGLE_FLIGHTS_SEARCH_URL,
                        params=params,
                        timeout=REQUEST_TIMEOUT_SECONDS,
                    )
                    resp.raise_for_status()
                except Exception as exc:
                    last_error = f"{type(exc).__name__}: {exc}"
                    continue

                has_script, options = parse_flights_html(
                    resp.text,
                    priced_passengers=priced_passengers,
                    max_stops=eff_max_stops,
                    max_layover_minutes=self.max_layover_minutes,
                )
                if not has_script:
                    last_error = "輕量殼頁 (無 ds:1)"
                    continue

                if not options:
                    result = FetchResult(
                        status="NOT_OPEN_YET",
                        all_options=[],
                        search_url=booking_url,
                        booking_url=booking_url,
                        note="Google Flights 尚未開賣或查無符合條件航班",
                    )
                else:
                    options.sort(
                        key=lambda o: (
                            o.per_person_price_twd,
                            o.stops,
                            o.duration_minutes if o.duration_minutes is not None else 99999,
                        )
                    )
                    result = FetchResult(
                        status="OPEN",
                        best_flight=options[0],
                        all_options=options,
                        search_url=booking_url,
                        booking_url=booking_url,
                        note=f"共取得 {len(options)} 筆航班",
                    )
                with self._lock:
                    self._cache[cache_key] = result
                return result

            result = FetchResult(
                status="NETWORK_ERROR",
                all_options=[],
                search_url=booking_url,
                booking_url=booking_url,
                note=f"網路連線失敗 ({last_error})",
            )
            with self._lock:
                self._cache[cache_key] = result
            return result
        finally:
            with self._lock:
                ev = self._inflight.pop(cache_key, None)
                if ev is not None:
                    ev.set()


def is_lcc_airline(airlines: list[str], lcc_keywords: list[str]) -> bool:
    joined = " ".join(airlines).lower()
    return any(kw.lower() in joined for kw in lcc_keywords)


def dates_overlap(start_a: str, end_a: str, start_b: str, end_b: str) -> bool:
    da1, da2 = date.fromisoformat(start_a), date.fromisoformat(end_a)
    db1, db2 = date.fromisoformat(start_b), date.fromisoformat(end_b)
    return da1 <= db2 and db1 <= da2


def format_duration(minutes: int | None) -> str:
    if minutes is None or minutes <= 0:
        return "-"
    hours, mins = divmod(minutes, 60)
    if hours and mins:
        return f"{hours}小時{mins}分"
    if hours:
        return f"{hours}小時"
    return f"{mins}分"


def resolve_local_transport_ref(ap_cfg: dict[str, Any], tier_key: str) -> tuple[int, str]:
    by_tier = ap_cfg.get("local_transport_ref_by_tier", {})
    if isinstance(by_tier, dict) and tier_key in by_tier:
        t_cfg = by_tier[tier_key]
        return int(t_cfg.get("twd", 0)), str(t_cfg.get("label", ""))
    return (
        int(ap_cfg.get("local_transport_ref_twd", 0)),
        str(ap_cfg.get("local_transport_ref_label", "")),
    )


def select_representative_options(
    all_options: list[FlightOption],
    *,
    is_china: bool,
    hard_cap_twd: int,
) -> list[FlightOption]:
    """
    相容保留函式：選出候選航班（實際主流程使用 select_valid_roundtrip_candidates 執行完整單向長轉機檢核與備援挑選）。
    """
    if not all_options:
        return []
    cheapest = all_options[0]
    selected: list[FlightOption] = [cheapest]
    seen_kinds: set[str] = set()
    if cheapest.layover:
        p0 = build_layover_plan(
            layover_minutes=cheapest.layover.minutes,
            airport_code=cheapest.layover.airport_code,
            city=cheapest.layover.city,
            start_dt=cheapest.layover.start_dt,
            end_dt=cheapest.layover.end_dt,
            airlines=cheapest.airlines,
        )
        seen_kinds.add(p0["kind"])

    for opt in all_options[1:]:
        if opt.per_person_price_twd >= hard_cap_twd:
            continue
        if opt.stops == 0 and "direct" not in seen_kinds and cheapest.stops >= 1:
            selected.append(opt)
            seen_kinds.add("direct")
            continue
        if not opt.layover:
            continue
        plan = build_layover_plan(
            layover_minutes=opt.layover.minutes,
            airport_code=opt.layover.airport_code,
            city=opt.layover.city,
            start_dt=opt.layover.start_dt,
            end_dt=opt.layover.end_dt,
            airlines=opt.airlines,
        )
        if plan["kind"] in ("smooth", "single_day_tour") and plan["kind"] not in seen_kinds:
            selected.append(opt)
            seen_kinds.add(plan["kind"])
    return selected


def pick_best_date_pair_result(
    pair_results: list[tuple[dict[str, Any], FetchResult]],
    *,
    lcc_keywords: list[str] | None = None,
    short_trip_hard_cap_twd: int = 8000,
    lcc_hard_cap_twd: int = 12000,
    full_service_hard_cap_twd: int = 16000,
) -> tuple[dict[str, Any], FetchResult]:
    """
    在多組切入日（短途 +3/+4/+5 天、中圈五去三回 vs 四去三回、大圈連假切入日）之間，
    優先挑出含符合預算上限航班之最低價組合；同價者優先直飛／轉機少／時長短。
    """
    open_candidates: list[tuple[tuple[int, int, int, int], dict[str, Any], FetchResult]] = []
    for pair_cfg, res in pair_results:
        if res.status == "OPEN" and res.best_flight is not None:
            opts = res.all_options or [res.best_flight]
            pair_days = int(pair_cfg.get("days", 6))
            is_short = pair_days <= 5
            in_budget_opts: list[FlightOption] = []
            if lcc_keywords is not None:
                for o in opts:
                    o_lcc = is_lcc_airline(o.airlines, lcc_keywords)
                    o_cap = short_trip_hard_cap_twd if is_short else (lcc_hard_cap_twd if o_lcc else full_service_hard_cap_twd)
                    if o.per_person_price_twd <= o_cap:
                        in_budget_opts.append(o)
            ref_opt = in_budget_opts[0] if in_budget_opts else res.best_flight
            rank_key = (
                0 if (in_budget_opts or lcc_keywords is None) else 1,
                ref_opt.per_person_price_twd,
                ref_opt.stops,
                ref_opt.duration_minutes if ref_opt.duration_minutes is not None else 99999,
            )
            open_candidates.append((rank_key, pair_cfg, res))

    if open_candidates:
        open_candidates.sort(key=lambda x: x[0])
        _, best_pair, best_res = open_candidates[0]
        return best_pair, best_res

    return pair_results[0]


def _min_return_layover_hours(
    return_options: list[FlightOption], preferred_airlines: list[str]
) -> float | None:
    if not return_options:
        return None
    pref_set = set(preferred_airlines)
    same_airline = [o for o in return_options if pref_set.intersection(o.airlines)]
    pool = same_airline or return_options
    hours_list = [round(o.layover.minutes / 60.0, 1) if o.layover else 0.0 for o in pool]
    return min(hours_list) if hours_list else None


def _find_return_long_stopover(
    return_options: list[FlightOption],
    preferred_airlines: list[str],
    min_h: float = 6.0,
    max_h: float = 28.0,
) -> FlightOption | None:
    if not return_options:
        return None
    pref_set = set(preferred_airlines)
    candidates = [
        o
        for o in return_options
        if o.layover and o.layover.minutes > int(round(min_h * 60)) and (o.layover.minutes / 60.0) <= max_h
    ]
    if not candidates:
        return None
    same = [o for o in candidates if pref_set.intersection(o.airlines)]
    pool = same or candidates
    pool.sort(key=lambda o: o.per_person_price_twd)
    return pool[0]


def select_valid_roundtrip_candidates(
    *,
    all_options: list[FlightOption],
    ret_ow_options: list[FlightOption],
    hard_cap_twd: int,
    long_min_h: float = 6.0,
    long_max_h: float = 28.0,
    other_max_h: float = 4.5,
    lcc_keywords: list[str] | None = None,
    lcc_hard_cap_twd: int | None = None,
    full_service_hard_cap_twd: int | None = None,
) -> tuple[list[dict[str, Any]], list[str]]:
    """
    對所有候選去程航班執行「最多 1 次轉機 ＋ 單向長轉機 Day Tour（>6h 且另一趟 <=4.5h）」檢核：
    - 若最便宜航班雙向皆 >6h 或另一趟 >4.5h，記錄剔除原因並自動往後尋找下一個符合規則之航班，避免航線空白。
    - 若主選為去程長轉機 Day Tour，額外挑選 1 筆預算內順暢/直飛備選方便比較。
    - 若主選為廉價航空 (LCC) 且提供 lcc_keywords，額外挑選 1 筆預算內（<= full_service_hard_cap_twd）最便宜且合規之傳統航空代表，
      確保前端「✈️ 傳統航空」篩選器完整呈現華航／星宇／長榮／日航／國泰等實價。
    回傳 (accepted_candidates, rejection_reasons)。
    """
    accepted: list[dict[str, Any]] = []
    rejections: list[str] = []
    long_min_mins = int(round(long_min_h * 60))
    eff_lcc_cap = lcc_hard_cap_twd if lcc_hard_cap_twd is not None else hard_cap_twd
    eff_fs_cap = full_service_hard_cap_twd if full_service_hard_cap_twd is not None else hard_cap_twd

    primary: dict[str, Any] | None = None
    for idx, bf in enumerate(all_options):
        out_lv_mins = bf.layover.minutes if (bf.stops >= 1 and bf.layover is not None) else 0
        out_lv_h = round(out_lv_mins / 60.0, 1) if out_lv_mins > 0 else 0.0

        if bf.stops >= 1 and out_lv_mins > long_min_mins:
            min_ret_h = _min_return_layover_hours(ret_ow_options, bf.airlines)
            if min_ret_h is not None:
                verdict, dir_lbl, v_reason = evaluate_roundtrip_layover_combo(
                    out_lv_h,
                    min_ret_h,
                    long_min_hours=long_min_h,
                    long_max_hours=long_max_h,
                    other_max_hours=other_max_h,
                )
                if verdict.startswith("REJECT"):
                    rejections.append(f"{'/'.join(bf.airlines)} NT${bf.per_person_price_twd:,}: {v_reason}")
                    continue
                primary = {
                    "opt_idx": idx,
                    "flight": bf,
                    "layover_source": bf.layover,
                    "direction": dir_lbl or "去程",
                    "other_leg_h": min_ret_h,
                    "is_secondary": False,
                }
                break
            else:
                if out_lv_h > long_max_h:
                    rejections.append(f"{'/'.join(bf.airlines)}: 去程轉機 {out_lv_h:.1f}h > {long_max_h:.0f}h")
                    continue
                primary = {
                    "opt_idx": idx,
                    "flight": bf,
                    "layover_source": bf.layover,
                    "direction": "去程",
                    "other_leg_h": None,
                    "is_secondary": False,
                }
                break
        else:
            # 去程 <= 6h（含直飛）；若為轉機且回程最短轉機 > 6h，檢核是否構成「回程單向長轉機 Day Tour」
            if bf.stops >= 1 and ret_ow_options:
                min_ret_h = _min_return_layover_hours(ret_ow_options, bf.airlines)
                if min_ret_h is not None and min_ret_h > long_min_h:
                    verdict, dir_lbl, v_reason = evaluate_roundtrip_layover_combo(
                        out_lv_h,
                        min_ret_h,
                        long_min_hours=long_min_h,
                        long_max_hours=long_max_h,
                        other_max_hours=other_max_h,
                    )
                    if verdict.startswith("REJECT"):
                        rejections.append(f"{'/'.join(bf.airlines)} NT${bf.per_person_price_twd:,}: {v_reason}")
                        continue
                    ret_long_opt = _find_return_long_stopover(
                        ret_ow_options, bf.airlines, min_h=long_min_h, max_h=long_max_h
                    )
                    primary = {
                        "opt_idx": idx,
                        "flight": bf,
                        "layover_source": ret_long_opt.layover if (ret_long_opt and ret_long_opt.layover) else bf.layover,
                        "direction": dir_lbl or "回程",
                        "other_leg_h": out_lv_h,
                        "is_secondary": False,
                    }
                    break
            primary = {
                "opt_idx": idx,
                "flight": bf,
                "layover_source": bf.layover if bf.stops >= 1 else None,
                "direction": "",
                "other_leg_h": None,
                "is_secondary": False,
            }
            break

    if primary is None:
        return [], rejections

    accepted.append(primary)

    # 若主選為單向長轉機 Day Tour (>6h)，再找 1 筆預算內直飛或順暢轉機 (<=4.5h) 供對比
    p_bf: FlightOption = primary["flight"]
    p_out_mins = p_bf.layover.minutes if (p_bf.stops >= 1 and p_bf.layover is not None) else 0
    if p_out_mins > long_min_mins:
        for idx, opt in enumerate(all_options):
            if idx <= primary["opt_idx"]:
                continue
            opt_cap = (
                eff_lcc_cap
                if (lcc_keywords and is_lcc_airline(opt.airlines, lcc_keywords))
                else eff_fs_cap
            )
            if opt.per_person_price_twd > opt_cap:
                continue
            o_mins = opt.layover.minutes if (opt.stops >= 1 and opt.layover is not None) else 0
            if opt.stops == 0 or (o_mins > 0 and o_mins <= int(round(other_max_h * 60))):
                # 確認回程不會同時 >6h（若直飛或回程 <=4.5h 則納入）
                min_ret_h = _min_return_layover_hours(ret_ow_options, opt.airlines) if (opt.stops >= 1 and ret_ow_options) else 0.0
                if min_ret_h is not None and min_ret_h > long_max_h:
                    continue
                accepted.append(
                    {
                        "opt_idx": idx,
                        "flight": opt,
                        "layover_source": opt.layover if opt.stops >= 1 else None,
                        "direction": "",
                        "other_leg_h": None,
                        "is_secondary": True,
                        "is_full_service_alt": False,
                    }
                )
                break

    # 若主選為廉價航空且尚未收錄傳統航空，額外挑選 1 筆預算內 (<= eff_fs_cap) 最便宜且合規的傳統航空 (is_lcc=False) 供雙軌比價與前端篩選
    if lcc_keywords and all(is_lcc_airline(c["flight"].airlines, lcc_keywords) for c in accepted):
        used_indices = {int(c["opt_idx"]) for c in accepted}
        for idx, opt in enumerate(all_options):
            if idx in used_indices:
                continue
            if opt.per_person_price_twd > eff_fs_cap:
                continue
            if is_lcc_airline(opt.airlines, lcc_keywords):
                continue
            out_lv_mins = opt.layover.minutes if (opt.stops >= 1 and opt.layover is not None) else 0
            out_lv_h = round(out_lv_mins / 60.0, 1) if out_lv_mins > 0 else 0.0
            if opt.stops >= 1 and out_lv_mins > long_min_mins:
                min_ret_h = _min_return_layover_hours(ret_ow_options, opt.airlines)
                if min_ret_h is not None:
                    verdict, dir_lbl, _ = evaluate_roundtrip_layover_combo(
                        out_lv_h,
                        min_ret_h,
                        long_min_hours=long_min_h,
                        long_max_hours=long_max_h,
                        other_max_hours=other_max_h,
                    )
                    if verdict.startswith("REJECT"):
                        continue
                    accepted.append(
                        {
                            "opt_idx": idx,
                            "flight": opt,
                            "layover_source": opt.layover,
                            "direction": dir_lbl or "去程",
                            "other_leg_h": min_ret_h,
                            "is_secondary": True,
                            "is_full_service_alt": True,
                        }
                    )
                    break
                if out_lv_h > long_max_h:
                    continue
                accepted.append(
                    {
                        "opt_idx": idx,
                        "flight": opt,
                        "layover_source": opt.layover,
                        "direction": "去程",
                        "other_leg_h": None,
                        "is_secondary": True,
                        "is_full_service_alt": True,
                    }
                )
                break
            else:
                if opt.stops >= 1 and ret_ow_options:
                    min_ret_h = _min_return_layover_hours(ret_ow_options, opt.airlines)
                    if min_ret_h is not None and min_ret_h > long_min_h:
                        verdict, dir_lbl, _ = evaluate_roundtrip_layover_combo(
                            out_lv_h,
                            min_ret_h,
                            long_min_hours=long_min_h,
                            long_max_hours=long_max_h,
                            other_max_hours=other_max_h,
                        )
                        if verdict.startswith("REJECT"):
                            continue
                        ret_long_opt = _find_return_long_stopover(
                            ret_ow_options, opt.airlines, min_h=long_min_h, max_h=long_max_h
                        )
                        accepted.append(
                            {
                                "opt_idx": idx,
                                "flight": opt,
                                "layover_source": ret_long_opt.layover if (ret_long_opt and ret_long_opt.layover) else opt.layover,
                                "direction": dir_lbl or "回程",
                                "other_leg_h": out_lv_h,
                                "is_secondary": True,
                                "is_full_service_alt": True,
                            }
                        )
                        break
                accepted.append(
                    {
                        "opt_idx": idx,
                        "flight": opt,
                        "layover_source": opt.layover if opt.stops >= 1 else None,
                        "direction": "",
                        "other_leg_h": None,
                        "is_secondary": True,
                        "is_full_service_alt": True,
                    }
                )
                break

    return accepted, rejections


def evaluate_open_jaw(
    *,
    client: FlightQueryClient,
    origin: str,
    entry_code: str,
    exit_code: str,
    depart_date: str,
    return_date: str,
    lcc_keywords: list[str],
    allow_oneway_fallback: bool,
    max_stops: int | None = None,
    long_min_h: float = 6.0,
    long_max_h: float = 28.0,
    other_max_h: float = 4.5,
    guides_cfg: dict[str, Any] | None = None,
) -> dict[str, Any]:
    empty_plan = build_layover_plan(layover_minutes=None)
    long_min_mins = int(round(long_min_h * 60))
    mc = client.query(
        trip="multi-city",
        legs=[(depart_date, origin, entry_code), (return_date, exit_code, origin)],
        max_stops=max_stops,
    )
    if mc.status == "OPEN" and mc.all_options:
        ret_ow_opts: list[FlightOption] | None = None
        chosen_mc: FlightOption | None = None
        chosen_dir = ""
        chosen_other_h: float | None = None
        chosen_idx = 0

        for idx, bf in enumerate(mc.all_options):
            out_mins = bf.layover.minutes if (bf.stops >= 1 and bf.layover is not None) else 0
            out_h = round(out_mins / 60.0, 1) if out_mins > 0 else 0.0
            if bf.stops >= 1 and out_mins > long_min_mins:
                if ret_ow_opts is None:
                    r_ow = client.query(trip="one-way", legs=[(return_date, exit_code, origin)], max_stops=max_stops)
                    ret_ow_opts = r_ow.all_options or []
                min_ret_h = _min_return_layover_hours(ret_ow_opts, bf.airlines)
                if min_ret_h is not None:
                    verdict, dir_lbl, _ = evaluate_roundtrip_layover_combo(
                        out_h,
                        min_ret_h,
                        long_min_hours=long_min_h,
                        long_max_hours=long_max_h,
                        other_max_hours=other_max_h,
                    )
                    if verdict.startswith("REJECT"):
                        continue
                    chosen_mc = bf
                    chosen_dir = dir_lbl or "去程"
                    chosen_other_h = min_ret_h
                    chosen_idx = idx
                    break
                elif out_h <= long_max_h:
                    chosen_mc = bf
                    chosen_dir = "去程"
                    chosen_idx = idx
                    break
            else:
                chosen_mc = bf
                chosen_idx = idx
                break

        if chosen_mc is not None:
            bf = chosen_mc
            lcc = is_lcc_airline(bf.airlines, lcc_keywords)
            lplan = (
                build_layover_plan(
                    layover_minutes=bf.layover.minutes,
                    airport_code=bf.layover.airport_code,
                    city=bf.layover.city,
                    start_dt=bf.layover.start_dt,
                    end_dt=bf.layover.end_dt,
                    airlines=bf.airlines,
                    direction_label=chosen_dir,
                    other_leg_hours=chosen_other_h,
                    guides_cfg=guides_cfg,
                )
                if (bf.stops >= 1 and bf.layover is not None)
                else empty_plan
            )
            mc_url = mc.booking_url
            if chosen_idx > 0:
                out_h = round(bf.layover.minutes / 60.0, 1) if (bf.stops >= 1 and bf.layover) else 0.0
                if bf.stops == 0:
                    _, mc_url = build_query_params(
                        legs=[(depart_date, origin, entry_code), (return_date, exit_code, origin)],
                        trip="multi-city",
                        defaults=client.defaults,
                        max_stops_override=0,
                        max_layover_minutes=None,
                    )
                elif out_h <= other_max_h:
                    _, mc_url = build_query_params(
                        legs=[(depart_date, origin, entry_code), (return_date, exit_code, origin)],
                        trip="multi-city",
                        defaults=client.defaults,
                        max_stops_override=max_stops,
                        per_leg_max_layover=[int(round(other_max_h * 60)), None],
                    )
            return {
                "status": "OPEN",
                "flight_price_twd": bf.per_person_price_twd,
                "airline": " / ".join(bf.airlines),
                "is_lcc": lcc,
                "stops": bf.stops,
                "flight_duration": format_duration(bf.duration_minutes),
                "booking_url": mc_url,
                "outbound_booking_url": "",
                "return_booking_url": "",
                "price_source": "google_flights_multicity",
                "layover_plan": lplan,
                "checked_bags_included": bf.checked_bags_included,
            }

    if not allow_oneway_fallback:
        return {
            "status": mc.status,
            "flight_price_twd": None,
            "airline": "",
            "is_lcc": False,
            "stops": "",
            "flight_duration": "-",
            "booking_url": mc.booking_url,
            "outbound_booking_url": "",
            "return_booking_url": "",
            "price_source": "google_flights_multicity",
            "layover_plan": empty_plan,
            "checked_bags_included": None,
        }

    ow_out = client.query(trip="one-way", legs=[(depart_date, origin, entry_code)], max_stops=max_stops)
    if ow_out.status != "OPEN" or not ow_out.all_options:
        return {
            "status": ow_out.status,
            "flight_price_twd": None,
            "airline": "",
            "is_lcc": False,
            "stops": "",
            "flight_duration": "-",
            "booking_url": mc.booking_url,
            "outbound_booking_url": ow_out.booking_url,
            "return_booking_url": "",
            "price_source": "oneway_sum",
            "layover_plan": empty_plan,
        }

    ow_back = client.query(trip="one-way", legs=[(return_date, exit_code, origin)], max_stops=max_stops)
    if ow_back.status != "OPEN" or not ow_back.all_options:
        return {
            "status": ow_back.status,
            "flight_price_twd": None,
            "airline": "",
            "is_lcc": False,
            "stops": "",
            "flight_duration": "-",
            "booking_url": mc.booking_url,
            "outbound_booking_url": ow_out.booking_url,
            "return_booking_url": ow_back.booking_url,
            "price_source": "oneway_sum",
            "layover_plan": empty_plan,
        }

    # 挑選符合單向長轉機原則之最低總價雙單程組合
    best_pair: tuple[int, int, int, FlightOption, FlightOption, str, float | None] | None = None
    for idx_o, b_o in enumerate(ow_out.all_options[:6]):
        o_h = round(b_o.layover.minutes / 60.0, 1) if (b_o.stops >= 1 and b_o.layover) else 0.0
        for idx_b, b_b in enumerate(ow_back.all_options[:6]):
            b_h = round(b_b.layover.minutes / 60.0, 1) if (b_b.stops >= 1 and b_b.layover) else 0.0
            verdict, dir_lbl, _ = evaluate_roundtrip_layover_combo(
                o_h,
                b_h,
                long_min_hours=long_min_h,
                long_max_hours=long_max_h,
                other_max_hours=other_max_h,
            )
            if verdict.startswith("REJECT"):
                continue
            total_p = b_o.per_person_price_twd + b_b.per_person_price_twd
            other_h = b_h if dir_lbl == "去程" else (o_h if dir_lbl == "回程" else None)
            if best_pair is None or total_p < best_pair[0]:
                best_pair = (total_p, idx_o, idx_b, b_o, b_b, dir_lbl or "", other_h)

    if best_pair is None:
        return {
            "status": "NOT_OPEN_YET",
            "flight_price_twd": None,
            "airline": "",
            "is_lcc": False,
            "stops": "",
            "flight_duration": "-",
            "booking_url": mc.booking_url,
            "outbound_booking_url": ow_out.booking_url,
            "return_booking_url": ow_back.booking_url,
            "price_source": "oneway_sum",
            "layover_plan": empty_plan,
        }

    total_p, idx_o, idx_b, b_out, b_back, dir_lbl, other_h = best_pair
    lcc_out = is_lcc_airline(b_out.airlines, lcc_keywords)
    lcc_back = is_lcc_airline(b_back.airlines, lcc_keywords)
    combined_airlines = list(dict.fromkeys([*b_out.airlines, *b_back.airlines]))
    max_leg_stops = max(b_out.stops, b_back.stops)
    dur_str = f"去{format_duration(b_out.duration_minutes)} / 回{format_duration(b_back.duration_minutes)}"
    if dir_lbl == "回程" and b_back.layover:
        lv = b_back.layover
    elif dir_lbl == "去程" and b_out.layover:
        lv = b_out.layover
    else:
        lv = b_out.layover or b_back.layover
    lplan = (
        build_layover_plan(
            layover_minutes=lv.minutes,
            airport_code=lv.airport_code,
            city=lv.city,
            start_dt=lv.start_dt,
            end_dt=lv.end_dt,
            airlines=combined_airlines,
            direction_label=dir_lbl,
            other_leg_hours=other_h,
            guides_cfg=guides_cfg,
        )
        if lv
        else empty_plan
    )
    out_url = ow_out.booking_url
    ret_url = ow_back.booking_url
    if idx_o > 0:
        if b_out.stops == 0:
            _, out_url = build_query_params(
                legs=[(depart_date, origin, entry_code)], trip="one-way", defaults=client.defaults, max_stops_override=0
            )
        elif b_out.layover and b_out.layover.minutes <= int(round(other_max_h * 60)):
            _, out_url = build_query_params(
                legs=[(depart_date, origin, entry_code)],
                trip="one-way",
                defaults=client.defaults,
                max_stops_override=max_stops,
                per_leg_max_layover=[int(round(other_max_h * 60))],
            )
    if idx_b > 0:
        if b_back.stops == 0:
            _, ret_url = build_query_params(
                legs=[(return_date, exit_code, origin)], trip="one-way", defaults=client.defaults, max_stops_override=0
            )
        elif b_back.layover and b_back.layover.minutes <= int(round(other_max_h * 60)):
            _, ret_url = build_query_params(
                legs=[(return_date, exit_code, origin)],
                trip="one-way",
                defaults=client.defaults,
                max_stops_override=max_stops,
                per_leg_max_layover=[int(round(other_max_h * 60))],
            )
    if b_out.checked_bags_included is True and b_back.checked_bags_included is True:
        oj_checked_bags: bool | None = True
    elif b_out.checked_bags_included is False or b_back.checked_bags_included is False:
        oj_checked_bags = False
    else:
        oj_checked_bags = None

    return {
        "status": "OPEN",
        "flight_price_twd": total_p,
        "airline": " + ".join(combined_airlines),
        "is_lcc": (lcc_out or lcc_back),
        "stops": max_leg_stops,
        "flight_duration": dur_str,
        "booking_url": mc.booking_url,
        "outbound_booking_url": out_url,
        "return_booking_url": ret_url,
        "price_source": "oneway_sum",
        "layover_plan": lplan,
        "checked_bags_included": oj_checked_bags,
    }


def apply_tsa_advantage_notes(
    proposals: list[dict[str, Any]],
    *,
    premium_threshold_twd: int = 1000,
) -> None:
    """
    同航點與檔期若同時有 TPE 與 TSA 報價，且 TSA 只比 TPE 貴 <= NT$1,000（或更便宜），
    在 [TSA 松山出發] 卡片自動附註「松山出發省去桃園交通與提早報到時間，實際更划算」。
    """
    tpe_min_by_key: dict[tuple[str, str, str, str], int] = {}
    for item in proposals:
        if item.get("status") != "OPEN" or item.get("flight_price_twd") is None:
            continue
        if item.get("origin_airport") == "TPE":
            key = (
                str(item.get("window_id", "")),
                str(item.get("zone_id", "")),
                str(item.get("entry_airport", "")),
                str(item.get("proposal_type", "")),
            )
            price = int(item["flight_price_twd"])
            if key not in tpe_min_by_key or price < tpe_min_by_key[key]:
                tpe_min_by_key[key] = price

    for item in proposals:
        if item.get("status") != "OPEN" or item.get("flight_price_twd") is None:
            continue
        if item.get("origin_airport") != "TSA":
            continue
        key = (
            str(item.get("window_id", "")),
            str(item.get("zone_id", "")),
            str(item.get("entry_airport", "")),
            str(item.get("proposal_type", "")),
        )
        tpe_price = tpe_min_by_key.get(key)
        if tpe_price is None:
            continue
        diff = int(item["flight_price_twd"]) - tpe_price
        if diff <= premium_threshold_twd:
            if diff < 0:
                diff_txt = f"（比桃園便宜 NT${abs(diff):,}）"
            elif diff == 0:
                diff_txt = "（與桃園同價）"
            else:
                diff_txt = f"（僅比桃園貴 NT${diff:,}）"
            item["tsa_advantage_note"] = (
                f"💡 松山出發省去桃園交通與提早報到時間，實際更划算{diff_txt}"
            )
            item["tsa_diff_vs_tpe_twd"] = diff


def load_previous_min_prices(csv_path: Path) -> dict[tuple[str, str, str, str], int]:
    """讀取歷史紀錄各 (window_id, route, depart_date, return_date) 最低價，供偵測全新 <1.3萬破盤甜蜜價。"""
    prev: dict[tuple[str, str, str, str], int] = {}
    if not csv_path.exists() or csv_path.stat().st_size == 0:
        return prev
    try:
        with csv_path.open("r", encoding="utf-8-sig", newline="") as f:
            reader = csv.DictReader(f)
            for row in reader:
                if row.get("status") != "OPEN":
                    continue
                p_raw = row.get("flight_price_twd")
                if not p_raw:
                    continue
                try:
                    price = int(float(p_raw))
                except ValueError:
                    continue
                key = (
                    str(row.get("window_id", "")),
                    str(row.get("route", "")),
                    str(row.get("depart_date", "")),
                    str(row.get("return_date", "")),
                )
                if key not in prev or price < prev[key]:
                    prev[key] = price
    except Exception:
        return {}
    return prev


def append_to_history_csv(rows: list[dict[str, Any]], csv_path: Path) -> None:
    need_rewrite_header = False
    if csv_path.exists() and csv_path.stat().st_size > 0:
        with csv_path.open("r", encoding="utf-8-sig", newline="") as f:
            first_line = f.readline().strip()
        if first_line != ",".join(CSV_COLUMNS):
            need_rewrite_header = True
    if need_rewrite_header:
        csv_path.unlink()

    file_exists = csv_path.exists() and csv_path.stat().st_size > 0
    if HAS_PANDAS:
        df = pd.DataFrame(rows, columns=CSV_COLUMNS)
        df.to_csv(
            csv_path,
            mode="a" if file_exists else "w",
            header=not file_exists,
            index=False,
            encoding="utf-8-sig",
        )
        return

    with csv_path.open("a" if file_exists else "w", newline="", encoding="utf-8-sig") as f:
        writer = csv.DictWriter(f, fieldnames=CSV_COLUMNS)
        if not file_exists:
            writer.writeheader()
        for row in rows:
            writer.writerow({col: row.get(col, "") for col in CSV_COLUMNS})


def filter_purchasable_proposals(
    proposals: list[dict[str, Any]],
    *,
    short_trip_hard_cap_twd: int = 8000,
    lcc_hard_cap_twd: int = 12000,
    full_service_hard_cap_twd: int = 16000,
    hard_cap_twd: int | None = None,
) -> list[dict[str, Any]]:
    """
    嚴格過濾掉所有未抓到實際票價之占位卡片（NOT_OPEN_YET、flight_price_twd is None 或 <= 0）
    與超預算項目（3–5天短途快閃 > NT$8,000、6–14天廉航 > NT$12,000、6–14天傳統航空 > NT$16,000），
    確保 dashboard_data.json 與 index.html 僅保留符合最新門檻之實際可購買方案。
    """
    eff_fs_cap = full_service_hard_cap_twd if hard_cap_twd is None else min(full_service_hard_cap_twd, hard_cap_twd)
    cleaned: list[dict[str, Any]] = []
    for r in proposals:
        if r.get("status") == "NOT_OPEN_YET" or r.get("price_tier") == "NOT_OPEN_YET":
            continue
        if r.get("price_tier") == "OVER_BUDGET":
            continue
        price_raw = r.get("flight_price_twd")
        if price_raw is None:
            continue
        try:
            price_val = int(price_raw)
        except (TypeError, ValueError):
            continue
        if price_val <= 0:
            continue
        days_raw = r.get("days")
        days_val = int(days_raw) if days_raw is not None and str(days_raw).strip() != "" else None
        if days_val is not None:
            is_short = days_val <= 5
        else:
            is_short = r.get("tier") == "small_3_5"
        if is_short:
            if price_val > short_trip_hard_cap_twd:
                continue
        else:
            item_is_lcc = bool(r.get("is_lcc", False))
            cap_val = lcc_hard_cap_twd if item_is_lcc else eff_fs_cap
            if price_val > cap_val:
                continue
        cleaned.append(r)
    return cleaned


def guard_against_empty_scrape(
    new_proposals: list[dict[str, Any]],
    prev_proposals: list[dict[str, Any]],
    *,
    short_trip_hard_cap_twd: int = 8000,
    lcc_hard_cap_twd: int = 12000,
    full_service_hard_cap_twd: int = 16000,
    hard_cap_twd: int | None = None,
    min_prev_baseline: int = 20,
    min_keep_ratio: float = 0.15,
    min_floor: int = 5,
) -> tuple[list[dict[str, Any]], str | None]:
    """
    防止偶發 Google Flights 限流或抓取失敗將儀表板洗成 0 張卡片：
    - 若本次有效卡片為 0 且前次有有效卡片 -> 保留前次有效卡片（已套用最新規則過濾）。
    - 若前次基線 >= 20 筆而本次驟降至 < max(5, 15%) -> 以本次新價覆蓋並合併保留既有有效卡片。
    """
    clean_new = filter_purchasable_proposals(
        new_proposals,
        short_trip_hard_cap_twd=short_trip_hard_cap_twd,
        lcc_hard_cap_twd=lcc_hard_cap_twd,
        full_service_hard_cap_twd=full_service_hard_cap_twd,
        hard_cap_twd=hard_cap_twd,
    )
    clean_prev = filter_purchasable_proposals(
        prev_proposals,
        short_trip_hard_cap_twd=short_trip_hard_cap_twd,
        lcc_hard_cap_twd=lcc_hard_cap_twd,
        full_service_hard_cap_twd=full_service_hard_cap_twd,
        hard_cap_twd=hard_cap_twd,
    )
    if not clean_prev:
        return clean_new, None

    if len(clean_new) == 0:
        return (
            clean_prev,
            f"⚠️ 本次即時抓價未取得有效票價（疑遭 Google Flights 暫時限流），已自動保留上一輪 {len(clean_prev)} 筆有效卡片，避免儀表板歸零。",
        )

    min_expected = max(min_floor, int(len(clean_prev) * min_keep_ratio))
    if len(clean_prev) >= min_prev_baseline and len(clean_new) < min_expected:
        merged: list[dict[str, Any]] = list(clean_new)
        seen_keys = {
            (
                str(r.get("origin_airport", "")),
                str(r.get("entry_airport", "")),
                str(r.get("exit_airport", "")),
                str(r.get("depart_date", "")),
                str(r.get("return_date", "")),
                str(r.get("proposal_type", "")),
                str((r.get("layover_plan") or {}).get("kind", "")),
            )
            for r in clean_new
        }
        for pr in clean_prev:
            pk = (
                str(pr.get("origin_airport", "")),
                str(pr.get("entry_airport", "")),
                str(pr.get("exit_airport", "")),
                str(pr.get("depart_date", "")),
                str(pr.get("return_date", "")),
                str(pr.get("proposal_type", "")),
                str((pr.get("layover_plan") or {}).get("kind", "")),
            )
            if pk not in seen_keys:
                seen_keys.add(pk)
                merged.append(pr)
        return (
            merged,
            f"⚠️ 本次僅抓到 {len(clean_new)} 筆有效票價（遠低於前次基線 {len(clean_prev)} 筆），已自動合併保留既有有效卡片共 {len(merged)} 筆，避免儀表板歸零。",
        )

    return clean_new, None


def generate_daily_digest(*, payload: dict[str, Any], digest_path: Path) -> None:
    meta = payload["meta"]
    summary = payload["summary"]
    short_cap = int(meta.get("short_trip_hard_cap_twd", 8000))
    lcc_cap = int(meta.get("lcc_hard_cap_twd", 12000))
    fs_cap = int(meta.get("full_service_hard_cap_twd", 16000))
    items = filter_purchasable_proposals(
        payload["proposals"],
        short_trip_hard_cap_twd=short_cap,
        lcc_hard_cap_twd=lcc_cap,
        full_service_hard_cap_twd=fs_cap,
    )
    health = payload.get("audit_health") or {}
    flash_deals = payload.get("new_flash_deals") or []
    promo_deals = payload.get("promo_airport_deals") or []

    sweet = [r for r in items if r["price_tier"] == "SWEET_SPOT"]
    acceptable = [r for r in items if r["price_tier"] == "ACCEPTABLE"]

    lines: list[str] = []
    lines.append("# ✈️ 2027 七大生活圈 × 彈性天數 — 機票實價快報")
    lines.append("")
    lines.append(f"- **最後更新**：`{meta['updated_at']}`（基準：成人 1 位來回含稅裸票價 TWD，僅列實際可購買票價）")
    if health.get("summary_text"):
        lines.append(f"- **自動對帳健康度**：{health['summary_text']}")
    lines.append(
        "- **純來回機票主價格分級（廉航 vs 傳航分流；行李與當地交通獨立列示）**："
        f"3–5天短途 `<6,000` 破盤 / `6,000~{short_cap:,}` 可買 / `>{short_cap:,}` 隱藏 ｜ "
        f"6–14天廉航 `<6,000` 破盤 / `6,000~{lcc_cap:,}` 可買 / `>{lcc_cap:,}` 隱藏 ｜ "
        f"6–14天傳航 `<11,000` 破盤 / `11,000~{fs_cap:,}` 可買 / `>{fs_cap:,}` 隱藏"
    )
    lines.append(
        f"- **本次統計**：🔥 破盤甜蜜價 `{summary['sweet_spot_count']}` 筆 ｜ "
        f"✅ 達標可買 `{summary['acceptable_count']}` 筆 ｜ "
        f"📆 跨週錨點延伸 `{summary.get('anchor_extended_count', 0)}` 筆 ｜ "
        f"🏙️ 單向長轉機 Day Tour `{summary.get('single_day_tour_count', 0)}` 筆 ｜ "
        f"✨ 黃金 A進B出 `{summary['open_jaw_count']}` 筆 ｜ "
        f"🚫 超預算隱藏 `{summary['over_budget_hidden_count']}` 筆"
    )
    lines.append("")

    if promo_deals:
        lines.append("## 🎯 米子 (YGJ) ／ 新千歲 (CTS) 促銷價警報")
        lines.append("")
        for pd_item in promo_deals[:10]:
            lv_s = f"｜{pd_item['layover_tag']}" if pd_item.get("layover_tag") else ""
            lines.append(
                f"- **{pd_item['zone_icon']} {pd_item['zone_name']} `{pd_item['route']}`** ({pd_item['travel_dates_short']}・{pd_item.get('days', '')}天)："
                f"**NT${pd_item['flight_price_twd']:,}**｜{pd_item['airline']}{lv_s}｜{pd_item['baggage_label']}｜[訂票查價]({pd_item['booking_url']})"
            )
        lines.append("")

    if flash_deals:
        lines.append("## 🚨 全新破盤甜蜜價警報（廉航 < NT$6,000 ／ 傳統航空 < NT$11,000）")
        lines.append("")
        for fd in flash_deals[:10]:
            lv_s = f"｜{fd['layover_tag']}" if fd.get("layover_tag") else ""
            lines.append(
                f"- **{fd['zone_icon']} {fd['zone_name']} `{fd['route']}`** ({fd['travel_dates_short']}・{fd.get('days', '')}天)："
                f"**NT${fd['flight_price_twd']:,}**｜{fd['airline']}{lv_s}｜{fd['baggage_label']}｜[訂票查價]({fd['booking_url']})"
            )
        lines.append("")

    lines.append("## 🔥 破盤甜蜜價精選（短途 & 廉航 < NT$6,000 ｜ 6天+傳航 < NT$11,000）")
    lines.append("")
    if sweet:
        lines.append("| 生活圈 | 日期 / 天數 | 出發/航線 | **純來回裸票** | 行李資訊 | 當地交通參考 | 航司 / 轉機標籤 |")
        lines.append("| --- | :---: | :---: | ---: | --- | --- | --- |")
        for r in sorted(sweet, key=lambda x: x["flight_price_twd"]):
            ref_txt = f"約 NT${r['local_transport_ref_twd']:,}" if r["local_transport_ref_twd"] > 0 else "NT$0"
            air_txt = r["airline"] + (f" {r['layover_tag']}" if r.get("layover_tag") else "")
            ext_badge = " 📆跨週延伸" if r.get("is_anchor_extended") else ""
            lines.append(
                f"| {r['zone_icon']} {r['zone_name']} | `{r['travel_dates_short']}` ({r['days']}天{ext_badge}) | `{r['route']}` | "
                f"**NT${r['flight_price_twd']:,}** | {r['baggage_label']} | {ref_txt} | {air_txt} |"
            )
    else:
        lines.append("> 本次尚無低於破盤甜蜜價門檻之方案。")
    lines.append("")

    lines.append("## ✅ 達標可買方案（短途 <=8千 ｜ 6天+廉航 <=1.2萬・傳航 <=1.6萬）")
    lines.append("")
    if acceptable:
        lines.append("| 生活圈 | 日期 / 天數 | 航線 | **純來回裸票** | 行李資訊 | 當地交通參考 | 航司 / 轉機標籤 |")
        lines.append("| --- | :---: | :---: | ---: | --- | --- | --- |")
        for r in sorted(acceptable, key=lambda x: x["flight_price_twd"]):
            ref_txt = f"約 NT${r['local_transport_ref_twd']:,}" if r["local_transport_ref_twd"] > 0 else "NT$0"
            air_txt = r["airline"] + (f" {r['layover_tag']}" if r.get("layover_tag") else "")
            ext_badge = " 📆跨週延伸" if r.get("is_anchor_extended") else ""
            lines.append(
                f"| {r['zone_icon']} {r['zone_name']} | `{r['travel_dates_short']}` ({r['days']}天{ext_badge}) | `{r['route']}` | "
                f"**NT${r['flight_price_twd']:,}** | {r['baggage_label']} | {ref_txt} | {air_txt} |"
            )
    else:
        lines.append("> 本次無達標可買區間方案。")
    lines.append("")
    digest_path.write_text("\n".join(lines), encoding="utf-8")


def inject_data_into_index_html(payload: dict[str, Any], html_path: Path) -> None:
    if not html_path.exists():
        return
    html = html_path.read_text(encoding="utf-8")
    marker_pattern = re.compile(
        r"/\* __DASHBOARD_DATA_START__ \*/.*?/\* __DASHBOARD_DATA_END__ \*/",
        flags=re.DOTALL,
    )
    json_str = json.dumps(payload, ensure_ascii=False, indent=2)
    replacement = f"/* __DASHBOARD_DATA_START__ */\nwindow.DASHBOARD_DATA = {json_str};\n/* __DASHBOARD_DATA_END__ */"
    if marker_pattern.search(html):
        updated = marker_pattern.sub(lambda _: replacement, html, count=1)
        html_path.write_text(updated, encoding="utf-8")


def rebuild_summary(payload: dict[str, Any]) -> None:
    """重新計算 payload['summary']，供 fetch_prices.py 與 --prune-anomalies 共用。"""
    proposals = payload.get("proposals", [])
    day_tour_cnt = sum(
        1
        for r in proposals
        if (r.get("layover_plan") or {}).get("kind") in ("single_day_tour", "single_stopover")
    )
    payload["summary"] = {
        "living_zone_count": len(payload.get("living_zones", [])),
        "sweet_spot_count": sum(1 for r in proposals if r.get("price_tier") == "SWEET_SPOT"),
        "acceptable_count": sum(1 for r in proposals if r.get("price_tier") == "ACCEPTABLE"),
        "open_jaw_count": sum(1 for r in proposals if r.get("proposal_type") == "open_jaw"),
        "single_stopover_count": day_tour_cnt,
        "single_day_tour_count": day_tour_cnt,
        "anchor_extended_count": sum(1 for r in proposals if r.get("is_anchor_extended")),
        "smart_timing_count": sum(1 for r in proposals if r.get("price_tier") == "SMART_TIMING"),
        "not_open_count": sum(1 for r in proposals if r.get("price_tier") == "NOT_OPEN_YET"),
        "over_budget_hidden_count": len(payload.get("over_budget_meta", [])),
        "short_trip_hub_filtered_count": len(payload.get("short_trip_hub_filtered", [])),
        "layover_rejected_count": int(payload.get("summary", {}).get("layover_rejected_count", 0)),
        "audit_pruned_count": len((payload.get("audit_health") or {}).get("intercepted_anomalies", [])),
    }


def _resolve_zone_airports(
    *,
    zone: dict[str, Any],
    zone_id: str,
    tier_key: str,
    days: int,
    short_max_days: int,
    short_max_hours: float,
    win_name: str,
    month_key: str,
    short_trip_hub_filtered: list[dict[str, Any]] | None = None,
) -> list[dict[str, Any]]:
    zone_name = zone["name"]
    airports_to_query: list[dict[str, Any]] = list(zone.get("core_airports", []))
    if tier_key == "small_3_5":
        for p_ap in zone.get("peripheral_airports", []):
            ow_h = float(p_ap.get("one_way_transit_hours", 0.5))
            if ow_h <= short_max_hours and p_ap["code"] in {"HIJ", "TAK", "CKG"}:
                airports_to_query.append(p_ap)
    else:
        airports_to_query.extend(zone.get("peripheral_airports", []))

    for h_ap in zone.get("hub_airports", []):
        # 解鎖關西大阪 (KIX) 與東京 (TYO, TPE+TSA) 納入 3–5 天短途快閃直飛比價（進市區 0.6h，當地交通參考 NT$0）
        if tier_key == "small_3_5" and h_ap.get("short_trip_direct"):
            short_ap = dict(h_ap)
            short_ap["one_way_transit_hours"] = float(h_ap.get("short_trip_one_way_transit_hours", 0.6))
            short_ap["role"] = "core"
            airports_to_query.append(short_ap)
            continue
        ow_h = float(h_ap.get("one_way_transit_hours", 99.0))
        if should_reject_short_trip_hub(
            days=days,
            one_way_transit_hours=ow_h,
            max_days=short_max_days,
            max_hours=short_max_hours,
        ):
            if short_trip_hub_filtered is not None:
                msg = f"{days}天輕旅行淘汰：遠端跳板 {h_ap['code']} 單程接駁 {ow_h:.1f}h > {short_max_hours:.1f}h"
                short_trip_hub_filtered.append(
                    {
                        "zone_id": zone_id,
                        "zone_name": zone_name,
                        "tier": tier_key,
                        "month_key": month_key,
                        "window": win_name,
                        "airport": h_ap["code"],
                        "reason": msg,
                    }
                )
            continue
        if h_ap.get("min_days") and days < int(h_ap["min_days"]):
            continue
        airports_to_query.append(h_ap)
    return airports_to_query


def _emit_roundtrip_cards(
    *,
    client: FlightQueryClient,
    defaults: dict[str, Any],
    run_timestamp: str,
    win_id: str,
    win_name: str,
    month_key: str,
    month_label: str,
    leave_hint: str,
    tier_key: str,
    tier_label: str,
    trip_days: int,
    use_depart: str,
    use_return: str,
    entry_pattern_label: str,
    zone_id: str,
    zone: dict[str, Any],
    ap: dict[str, Any],
    dep_origin: str,
    res: FetchResult,
    zone_max_stops: int,
    short_trip_sweet_spot_max_twd: int,
    short_trip_hard_cap_twd: int,
    lcc_sweet_spot_max_twd: int,
    lcc_hard_cap_twd: int,
    full_service_sweet_spot_max_twd: int,
    full_service_hard_cap_twd: int,
    lcc_keywords: list[str],
    class_b_airports: set[str],
    china_fare_tip: str,
    long_layover_min_h: float,
    long_layover_max_h: float,
    other_max_h: float,
    transit_city_guides: dict[str, Any],
    is_anchor_extended: bool,
    anchor_offset_days: int | None,
    emitted_dedup_keys: set[tuple[str, str, str, str, str, str]],
    csv_rows: list[dict[str, Any]],
    visible_proposals: list[dict[str, Any]],
    over_budget_hidden: list[dict[str, Any]],
    layover_rejected: list[dict[str, Any]],
    best_class_b_over_cap_box: list[dict[str, Any] | None],
) -> tuple[bool, bool]:
    """
    處理單組 (origin, dest, depart, return) 已開賣之來回航班結果：
    - 套用短途快閃 (<= NT$8,000) / 中長程 (< NT$20,000) 硬上限。
    - 套用最多 1 次轉機 ＋ 單向長轉機 Day Tour（>6h 且另一趟 <=4.5h）規則。
    回傳 (any_valid_found, any_under_cap_visible)。
    """
    code = ap["code"]
    role = ap.get("role", "core")
    ow_h = float(ap.get("one_way_transit_hours", 0.5))
    zone_name = zone["name"]
    zone_icon = zone.get("icon", "✈️")
    is_china = zone.get("country") == "CN"
    is_class_b_inland = is_china and (code in class_b_airports)
    # 嚴格以實際行程天數 trip_days 判定短途快閃 (<= 5 天維持 NT$8,000 硬上限)；
    # 凡實際天數 >= 6 天（含短途時間窗展開 +5 天形成的 6 天）自動升級歸入 medium_5_9，適用 6 天以上分級標準。
    is_short_trip = trip_days <= 5
    if tier_key == "small_3_5" and trip_days >= 6:
        tier_key = "medium_5_9" if trip_days <= 9 else "large_9_14"
        if tier_label in ("3–5天快閃", "small_3_5"):
            tier_label = "5–9天深度多點" if tier_key == "medium_5_9" else "9–14天大縱走"
        win_name = re.sub(r"\d+天", f"{trip_days}天", win_name)
    eff_lcc_cap = short_trip_hard_cap_twd if is_short_trip else lcc_hard_cap_twd
    eff_fs_cap = short_trip_hard_cap_twd if is_short_trip else full_service_hard_cap_twd
    effective_cap = max(eff_lcc_cap, eff_fs_cap)
    origin_badge = "[TSA 松山出發]" if dep_origin == "TSA" else "[TPE 桃園出發]"
    ref_twd, ref_label = resolve_local_transport_ref(ap, tier_key)
    radius_note = zone.get("radius_notes", {}).get(tier_key, zone.get("subtitle", ""))
    use_travel_dates = f"{use_depart} ~ {use_return}"
    use_travel_dates_short = format_date_range_with_weekday(use_depart, use_return)

    all_opts = res.all_options or ([res.best_flight] if res.best_flight else [])
    if not all_opts:
        return False, False

    needs_ret_check = any(o.stops >= 1 for o in all_opts)
    ret_ow_options: list[FlightOption] = []
    if needs_ret_check:
        ret_res = client.query(
            trip="one-way",
            legs=[(use_return, code, dep_origin)],
            max_stops=zone_max_stops,
        )
        ret_ow_options = ret_res.all_options or []

    accepted_cands, rej_reasons = select_valid_roundtrip_candidates(
        all_options=all_opts,
        ret_ow_options=ret_ow_options,
        hard_cap_twd=effective_cap,
        long_min_h=long_layover_min_h,
        long_max_h=long_layover_max_h,
        other_max_h=other_max_h,
        lcc_keywords=lcc_keywords,
        lcc_hard_cap_twd=eff_lcc_cap,
        full_service_hard_cap_twd=eff_fs_cap,
    )
    for reason in rej_reasons:
        layover_rejected.append(
            {
                "zone_id": zone_id,
                "tier": tier_key,
                "month_key": month_key,
                "window": win_name,
                "route": f"{dep_origin}-{code}",
                "reason": reason,
            }
        )

    if not accepted_cands:
        return False, False

    any_under_cap = False
    emitted_return_day_tour = False

    for cand in accepted_cands:
        bf: FlightOption = cand["flight"]
        opt_idx = int(cand["opt_idx"])
        is_secondary = bool(cand["is_secondary"])
        direction_str = str(cand["direction"] or "")
        other_leg_h: float | None = cand["other_leg_h"]
        lv_src: LayoverInfo | None = cand["layover_source"]

        lcc = is_lcc_airline(bf.airlines, lcc_keywords)
        bag_ref = estimate_baggage_reference(
            is_lcc=lcc,
            days=trip_days,
            depart_date=use_depart,
            tier=tier_key,
            checked_bags_included=bf.checked_bags_included,
        )
        bare_fare = bf.per_person_price_twd
        price_tier = classify_airfare_tier(
            bare_fare,
            is_short_trip=is_short_trip,
            is_lcc=lcc,
            short_trip_sweet_spot_max_twd=short_trip_sweet_spot_max_twd,
            short_trip_hard_cap_twd=short_trip_hard_cap_twd,
            lcc_sweet_spot_max_twd=lcc_sweet_spot_max_twd,
            lcc_hard_cap_twd=lcc_hard_cap_twd,
            full_service_sweet_spot_max_twd=full_service_sweet_spot_max_twd,
            full_service_hard_cap_twd=full_service_hard_cap_twd,
        )

        # 6 天以上大陸 B 類兩段式內陸線若遠期全價 >= NT$20,000 -> 收集最低遠期參考價轉智慧買點卡片；
        # 3–5 天短途快閃若 > NT$8,000 一律直接過濾隱藏（不寫入 dashboard_data.json / index.html / 快報）。
        if (not is_short_trip) and is_class_b_inland and price_tier == "OVER_BUDGET":
            prev_best = best_class_b_over_cap_box[0]
            if prev_best is None or bare_fare < prev_best["remote_price_twd"]:
                best_class_b_over_cap_box[0] = {
                    "origin": dep_origin,
                    "origin_badge": origin_badge,
                    "tier_key": tier_key,
                    "tier_label": tier_label,
                    "days": trip_days,
                    "depart_date": use_depart,
                    "return_date": use_return,
                    "travel_dates": use_travel_dates,
                    "travel_dates_short": use_travel_dates_short,
                    "entry_pattern_label": entry_pattern_label,
                    "remote_price_twd": bare_fare,
                    "airline": " / ".join(bf.airlines),
                    "is_lcc": lcc,
                    "bag_ref": bag_ref,
                    "stops": bf.stops,
                    "flight_duration": format_duration(bf.duration_minutes),
                    "booking_url": res.booking_url,
                }
            continue

        visible = price_tier != "OVER_BUDGET"
        lplan = (
            build_layover_plan(
                layover_minutes=lv_src.minutes,
                airport_code=lv_src.airport_code,
                city=lv_src.city,
                start_dt=lv_src.start_dt,
                end_dt=lv_src.end_dt,
                airlines=bf.airlines,
                direction_label=direction_str,
                other_leg_hours=other_leg_h,
                guides_cfg=transit_city_guides,
            )
            if (bf.stops >= 1 and lv_src is not None)
            else build_layover_plan(layover_minutes=None)
        )

        dedup_key = (
            dep_origin,
            code,
            code,
            use_depart,
            use_return,
            f"{lplan.get('kind', 'direct')}:{'lcc' if lcc else 'fs'}",
        )
        if visible and dedup_key in emitted_dedup_keys:
            continue

        # booking_url 精準校準：
        # opt_idx == 0 保留原始 tfs；若因前序 >6h 航班被剔除或為次選順暢/直飛卡片，收緊去程參數以確保實價對帳誤差 <= NT$500。
        card_booking_url = res.booking_url
        if opt_idx > 0:
            out_lv_h = round(bf.layover.minutes / 60.0, 1) if (bf.stops >= 1 and bf.layover) else 0.0
            if bf.stops == 0:
                _, card_booking_url = build_query_params(
                    legs=[(use_depart, dep_origin, code), (use_return, code, dep_origin)],
                    trip="round-trip",
                    defaults=defaults,
                    language=str(defaults.get("language", "zh-TW")),
                    max_layover_minutes=None,
                    max_stops_override=0,
                )
            elif out_lv_h <= other_max_h:
                _, card_booking_url = build_query_params(
                    legs=[(use_depart, dep_origin, code), (use_return, code, dep_origin)],
                    trip="round-trip",
                    defaults=defaults,
                    language=str(defaults.get("language", "zh-TW")),
                    max_layover_minutes=None,
                    max_stops_override=zone_max_stops,
                    per_leg_max_layover=[int(round(other_max_h * 60)), None],
                )
            elif out_lv_h <= long_layover_min_h:
                _, card_booking_url = build_query_params(
                    legs=[(use_depart, dep_origin, code), (use_return, code, dep_origin)],
                    trip="round-trip",
                    defaults=defaults,
                    language=str(defaults.get("language", "zh-TW")),
                    max_layover_minutes=None,
                    max_stops_override=zone_max_stops,
                    per_leg_max_layover=[int(round(long_layover_min_h * 60)), None],
                )

        role_label = {"core": "直飛核心", "peripheral": "周邊直飛", "hub": "長線樞紐"}.get(role, "直飛")
        ext_suffix = f"・跨週+{anchor_offset_days}天" if (is_anchor_extended and anchor_offset_days) else ""
        fs_suffix = "・傳統航空" if bool(cand.get("is_full_service_alt")) else ""
        sec_suffix = f"・{lplan['tag']}" if (is_secondary and not fs_suffix and lplan["tag"]) else ""
        item = {
            "timestamp": run_timestamp,
            "window_id": win_id,
            "window": win_name,
            "month_key": month_key,
            "month_label": month_label,
            "entry_pattern_label": entry_pattern_label,
            "is_anchor_extended": is_anchor_extended,
            "anchor_offset_days": anchor_offset_days,
            "origin_airport": dep_origin,
            "origin_badge": origin_badge,
            "tsa_advantage_note": "",
            "tsa_diff_vs_tpe_twd": None,
            "tier": tier_key,
            "tier_label": tier_label,
            "days": trip_days,
            "leave_hint": leave_hint,
            "depart_date": use_depart,
            "return_date": use_return,
            "travel_dates": use_travel_dates,
            "travel_dates_short": use_travel_dates_short,
            "zone_id": zone_id,
            "zone_name": zone_name,
            "zone_icon": zone_icon,
            "radius_note": radius_note,
            "proposal_type": "round_trip",
            "airport_role": role,
            "proposal_title": f"{origin_badge} {role_label}：{ap['name']} ({code}){ext_suffix}{fs_suffix}{sec_suffix}",
            "route": f"{dep_origin}-{code}",
            "entry_airport": code,
            "exit_airport": code,
            "one_way_transit_hours": ow_h,
            "status": "OPEN",
            "price_tier": price_tier,
            "price_source": "google_flights_roundtrip",
            "visible_default": visible,
            "airline": " / ".join(bf.airlines),
            "is_lcc": lcc,
            "is_full_service_alt": bool(cand.get("is_full_service_alt", False)),
            "stops": bf.stops,
            "flight_duration": format_duration(bf.duration_minutes),
            "layover_tag": lplan["tag"],
            "layover_detail": lplan["detail"],
            "layover_plan": lplan,
            "flight_price_twd": bare_fare,
            "main_price_twd": bare_fare,
            "baggage_status": bag_ref["status"],
            "baggage_estimate_twd": bag_ref["estimate_twd"],
            "baggage_label": bag_ref["label"],
            "local_transport_ref_twd": ref_twd,
            "local_transport_ref_label": ref_label,
            "china_fare_tip": china_fare_tip if is_china else "",
            "smart_timing": None,
            "route_highlights": ap.get("note", ""),
            "booking_url": card_booking_url,
            "search_url": card_booking_url,
            "outbound_booking_url": "",
            "return_booking_url": "",
        }
        csv_rows.append(item)
        if visible:
            emitted_dedup_keys.add(dedup_key)
            any_under_cap = True
            visible_proposals.append(item)
            badge = "🔥SWEET" if price_tier == "SWEET_SPOT" else "✅ACC"
            tag_s = f" | {lplan['tag']}" if lplan["tag"] else ""
            ext_s = f" [錨點+{anchor_offset_days}天]" if (is_anchor_extended and anchor_offset_days) else ""
            print(
                f"    {dep_origin}-{code} ({ap['name']}) {use_travel_dates_short} ({trip_days}天){ext_s}: "
                f"{badge} NT${bare_fare:,} | {bag_ref['label']} | {item['airline']}{tag_s}"
            )
        else:
            over_budget_hidden.append(item)
            if is_short_trip:
                cap_lbl = f"> NT${short_trip_hard_cap_twd:,} 短途快閃上限"
            elif lcc:
                cap_lbl = f"> NT${lcc_hard_cap_twd:,} 廉航上限"
            else:
                cap_lbl = f"> NT${full_service_hard_cap_twd:,} 傳統航空上限"
            print(
                f"    🚫 {dep_origin}-{code} ({ap['name']}) {use_travel_dates_short}: OVER_BUDGET NT${bare_fare:,} ({cap_lbl} 已隱藏)"
            )

        # 若去程順暢 (<= 4.5h) 且有轉機，檢查同航司回程是否存在 >6h 單向長轉機 Day Tour 選項
        out_lv_h_cur = round(bf.layover.minutes / 60.0, 1) if (bf.stops >= 1 and bf.layover) else 0.0
        if (
            visible
            and not is_secondary
            and not emitted_return_day_tour
            and direction_str == ""
            and bf.stops >= 1
            and out_lv_h_cur <= other_max_h
            and ret_ow_options
        ):
            ret_stop_opt = _find_return_long_stopover(
                ret_ow_options, bf.airlines, min_h=long_layover_min_h, max_h=long_layover_max_h
            )
            if ret_stop_opt is not None and ret_stop_opt.layover is not None:
                ret_lv_h = round(ret_stop_opt.layover.minutes / 60.0, 1)
                verdict, dir_lbl, _ = evaluate_roundtrip_layover_combo(
                    out_lv_h_cur,
                    ret_lv_h,
                    long_min_hours=long_layover_min_h,
                    long_max_hours=long_layover_max_h,
                    other_max_hours=other_max_h,
                )
                same_carrier = bool(set(bf.airlines).intersection(ret_stop_opt.airlines))
                ret_dedup_key = (dep_origin, code, code, use_depart, use_return, "single_day_tour")
                if verdict == "SINGLE_DAY_TOUR_OK" and same_carrier and ret_dedup_key not in emitted_dedup_keys:
                    emitted_return_day_tour = True
                    emitted_dedup_keys.add(ret_dedup_key)
                    ret_plan = build_layover_plan(
                        layover_minutes=ret_stop_opt.layover.minutes,
                        airport_code=ret_stop_opt.layover.airport_code,
                        city=ret_stop_opt.layover.city,
                        start_dt=ret_stop_opt.layover.start_dt,
                        end_dt=ret_stop_opt.layover.end_dt,
                        airlines=ret_stop_opt.airlines,
                        direction_label=dir_lbl or "回程",
                        other_leg_hours=out_lv_h_cur,
                        guides_cfg=transit_city_guides,
                    )
                    ret_item = {
                        **item,
                        "proposal_title": f"{origin_badge} {role_label}：{ap['name']} ({code}){ext_suffix}・回程 Day Tour",
                        "layover_tag": ret_plan["tag"],
                        "layover_detail": ret_plan["detail"],
                        "layover_plan": ret_plan,
                        "booking_url": res.booking_url,
                        "search_url": res.booking_url,
                    }
                    csv_rows.append(ret_item)
                    visible_proposals.append(ret_item)

    return True, any_under_cap


def main() -> int:
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    if hasattr(sys.stderr, "reconfigure"):
        sys.stderr.reconfigure(encoding="utf-8", errors="replace")

    if not NETWORK_CONFIG_PATH.exists():
        print(f"[錯誤] 找不到設定檔：{NETWORK_CONFIG_PATH}", file=sys.stderr)
        return 1

    with NETWORK_CONFIG_PATH.open("r", encoding="utf-8") as f:
        cfg = yaml.safe_load(f)

    defaults = cfg.get("defaults", {})
    defaults["adults"] = int(defaults.get("adults", 1))
    defaults["max_stops"] = int(defaults.get("max_stops", 1))
    rules = cfg.get("rules", {})
    tiers = cfg.get("duration_tiers", {})
    living_zones: dict[str, dict[str, Any]] = cfg.get("living_zones", {})
    windows: list[dict[str, Any]] = cfg.get("windows", [])

    origin = str(defaults.get("origin", "TPE"))
    short_trip_sweet_spot_max_twd = int(rules.get("short_trip_sweet_spot_max_twd", 5999))
    short_trip_hard_cap_twd = int(rules.get("short_trip_hard_cap_twd", 8000))
    lcc_sweet_spot_max_twd = int(rules.get("lcc_sweet_spot_max_twd", 5999))
    lcc_hard_cap_twd = int(rules.get("lcc_hard_cap_twd", 12000))
    full_service_sweet_spot_max_twd = int(rules.get("full_service_sweet_spot_max_twd", 10999))
    full_service_hard_cap_twd = int(rules.get("full_service_hard_cap_twd", 16000))
    flash_deal_lcc_twd = int(rules.get("flash_deal_lcc_twd", 6000))
    flash_deal_fs_twd = int(rules.get("flash_deal_full_service_twd", 11000))
    sweet_spot_max = int(rules.get("sweet_spot_max_twd", full_service_sweet_spot_max_twd))
    flash_deal_alert_twd = int(rules.get("flash_deal_alert_twd", flash_deal_fs_twd))
    hard_cap_twd = int(rules.get("hard_cap_twd", full_service_hard_cap_twd))
    audit_max_diff_twd = int(rules.get("audit_max_diff_twd", 500))
    tsa_premium_twd = int(rules.get("tsa_convenience_premium_twd", 1000))
    short_max_days = int(rules.get("short_trip_max_days", 4))
    short_max_hours = float(rules.get("short_trip_max_one_way_hub_transit_hours", 2.5))
    lcc_keywords: list[str] = list(rules.get("lcc_airlines", []))

    promo_alert_airports: dict[str, int] = {
        str(k).upper(): int(v)
        for k, v in (rules.get("promo_alert_airports") or {"YGJ": 12000, "CTS": 12000}).items()
    }

    anchor_cfg = rules.get("anchor_extension", {})
    anchor_ext_enabled = bool(anchor_cfg.get("enabled", True))
    flash_offsets: list[int] = [int(x) for x in (anchor_cfg.get("short_flash_offsets_days") or [3, 4, 5])]
    ext_week_offset = int(anchor_cfg.get("extend_week_offset_days", 7))
    ext_flash_plus = int(anchor_cfg.get("extend_flash_plus_days", 7))
    anchor_trigger_lcc_twd = int(anchor_cfg.get("trigger_max_lcc_twd", lcc_hard_cap_twd))
    anchor_trigger_fs_twd = int(anchor_cfg.get("trigger_max_full_service_twd", full_service_hard_cap_twd))

    cny_blackout = rules.get("lunar_new_year_blackout", {"start": "2027-02-06", "end": "2027-02-10"})
    cn_blackout = rules.get("china_blackout", {"start": "2027-09-30", "end": "2027-10-07"})

    china_rules = rules.get("china_rules", {})
    china_origins: list[str] = list(china_rules.get("origins", ["TPE", "TSA"]))
    china_max_stops = int(china_rules.get("max_stops", 1))
    class_b_airports: set[str] = set(china_rules.get("class_b_inland_airports", ["HRB", "CGQ", "SHE", "HET", "HLD"]))
    smart_lead_days = int(china_rules.get("smart_timing_lead_days", 45))
    smart_status_label = str(
        china_rules.get("smart_timing_status_label", "⏳ 內陸段未放折扣艙・建議出發前 45 天再搶")
    )
    smart_est_range = str(china_rules.get("smart_timing_estimated_range", "NT$11,000–15,000"))
    china_fare_tip = str(
        china_rules.get(
            "fare_tip",
            "💡 大陸國內段 3~4 折特價艙通常於出發前 30~60 天釋出（建議出發前 45 天啟動搶票），遠期全價僅供參考。",
        )
    )

    layover_rules = rules.get("layover", {})
    max_layover_minutes = int(layover_rules.get("max_layover_minutes", 1680))
    long_layover_min_h = float(layover_rules.get("long_layover_min_hours", 6.0))
    long_layover_max_h = float(layover_rules.get("max_single_leg_hours", 28.0))
    other_max_h = float(layover_rules.get("other_direction_max_hours", 4.5))
    transit_city_guides = rules.get("transit_city_guides", DEFAULT_TRANSIT_CITY_GUIDES)

    prev_min_prices = load_previous_min_prices(HISTORY_CSV_PATH)
    run_timestamp = format_cst_timestamp()
    t_start = time.time()
    print("=" * 88)
    print(f"2027 七大生活圈 × 彈性天數機票追蹤系統 ({run_timestamp})")
    print(
        f"基準：成人 {defaults['adults']} 位來回含稅裸票 ｜ 短途 <=NT${short_trip_hard_cap_twd:,} (<6千破盤) ｜ "
        f"6天+廉航 <=NT${lcc_hard_cap_twd:,} (<6千破盤) ｜ 6天+傳航 <=NT${full_service_hard_cap_twd:,} (<1.1萬破盤) ｜ "
        f"max_stops={defaults['max_stops']}"
    )
    print("=" * 88)

    client = FlightQueryClient(defaults, max_layover_minutes=max_layover_minutes)

    # 預先展開各時間窗之查詢組合（短途快閃展開 +3/+4/+5 與週六切入；中圈與大圈支援多組 date_pairs 自動比價）
    win_date_pairs_map: dict[str, list[dict[str, Any]]] = {}
    for win in windows:
        win_id = win["id"]
        tier_key = win["tier"]
        if tier_key == "small_3_5":
            win_date_pairs_map[win_id] = expand_short_trip_date_pairs(
                win,
                flash_offsets=flash_offsets,
                blackout_ranges=[(cny_blackout["start"], cny_blackout["end"])],
            )
        else:
            win_date_pairs_map[win_id] = expand_window_date_pairs(
                win,
                blackout_ranges=[(cny_blackout["start"], cny_blackout["end"])],
            )

    # === Phase 1: 並發預抓所有時間窗與 A進B出 multi-city 查詢 ===
    phase1_queries: list[tuple[str, list[tuple[str, str, str]], int | None]] = []
    for win in windows:
        win_id = win["id"]
        tier_key = win["tier"]
        tier_cfg = tiers.get(tier_key, {})
        allow_open_jaw = bool(tier_cfg.get("allow_open_jaw", False))
        depart_date = str(win["depart_date"])
        return_date = str(win["return_date"])
        days = int(win["days"])
        date_pairs = win_date_pairs_map[win_id]
        if not date_pairs:
            continue
        for zone_id in win.get("zones", []):
            if zone_id not in living_zones:
                continue
            zone = living_zones[zone_id]
            is_china = zone.get("country") == "CN"
            zone_default_origins = list(zone.get("origins") or (china_origins if is_china else [origin]))
            zone_max_stops = int(zone.get("max_stops", china_max_stops if is_china else defaults.get("max_stops", 1)))
            airports_to_query = _resolve_zone_airports(
                zone=zone,
                zone_id=zone_id,
                tier_key=tier_key,
                days=days,
                short_max_days=short_max_days,
                short_max_hours=short_max_hours,
                win_name=win["name"],
                month_key=str(win.get("month_key") or depart_date[:7]),
            )
            for ap in airports_to_query:
                code = ap["code"]
                ap_origins = list(ap.get("origins") or zone_default_origins)
                for dep_origin in ap_origins:
                    for dp in date_pairs:
                        if is_china and dates_overlap(dp["depart"], dp["return"], cn_blackout["start"], cn_blackout["end"]):
                            continue
                        phase1_queries.append(
                            (
                                "round-trip",
                                [(str(dp["depart"]), dep_origin, code), (str(dp["return"]), code, dep_origin)],
                                zone_max_stops,
                            )
                        )
            if allow_open_jaw:
                for loop in zone.get("open_jaw_routes", []):
                    if tier_key not in loop.get("tiers", []):
                        continue
                    for dp in date_pairs:
                        if is_china and dates_overlap(dp["depart"], dp["return"], cn_blackout["start"], cn_blackout["end"]):
                            continue
                        phase1_queries.append(
                            (
                                "multi-city",
                                [(str(dp["depart"]), origin, loop["entry"]), (str(dp["return"]), loop["exit"], origin)],
                                zone_max_stops,
                            )
                        )

    print(f"[Phase 1] 並發預抓主時間窗與短途 +3/+4/+5 組合（去重前 {len(phase1_queries)} 筆，workers={DEFAULT_MAX_WORKERS}）...")
    client.prefetch(phase1_queries, max_workers=DEFAULT_MAX_WORKERS)
    print(f"  -> Phase 1 完成（累計 HTTP={client.http_calls}，耗時 {time.time() - t_start:.1f}s）")

    # === Phase 2: 偵測低價去程錨點，自動延伸查詢 +7 天（下週同日回）與 快閃天數+7 天 (10/11/12天) ===
    anchor_extension_tasks: list[dict[str, Any]] = []
    phase2_queries: list[tuple[str, list[tuple[str, str, str]], int | None]] = []
    seen_ext_task_keys: set[tuple[str, str, str, str, str]] = set()

    if anchor_ext_enabled:
        for win in windows:
            if win["tier"] != "small_3_5":
                continue
            win_id = win["id"]
            depart_date = str(win["depart_date"])
            return_date = str(win["return_date"])
            if dates_overlap(depart_date, return_date, cny_blackout["start"], cny_blackout["end"]):
                continue
            date_pairs = win_date_pairs_map[win_id]
            for zone_id in win.get("zones", []):
                if zone_id not in living_zones:
                    continue
                zone = living_zones[zone_id]
                is_china = zone.get("country") == "CN"
                zone_default_origins = list(zone.get("origins") or (china_origins if is_china else [origin]))
                zone_max_stops = int(zone.get("max_stops", china_max_stops if is_china else defaults.get("max_stops", 1)))
                airports_to_query = _resolve_zone_airports(
                    zone=zone,
                    zone_id=zone_id,
                    tier_key="small_3_5",
                    days=int(win["days"]),
                    short_max_days=short_max_days,
                    short_max_hours=short_max_hours,
                    win_name=win["name"],
                    month_key=str(win.get("month_key") or depart_date[:7]),
                )
                for ap in airports_to_query:
                    code = ap["code"]
                    ap_origins = list(ap.get("origins") or zone_default_origins)
                    for dep_origin in ap_origins:
                        pair_results: list[tuple[dict[str, Any], FetchResult]] = []
                        for dp in date_pairs:
                            if is_china and dates_overlap(dp["depart"], dp["return"], cn_blackout["start"], cn_blackout["end"]):
                                continue
                            r_dp = client.query(
                                trip="round-trip",
                                legs=[(str(dp["depart"]), dep_origin, code), (str(dp["return"]), code, dep_origin)],
                                max_stops=zone_max_stops,
                            )
                            pair_results.append((dp, r_dp))
                        if not pair_results:
                            continue
                        chosen_pair, res = pick_best_date_pair_result(
                            pair_results,
                            lcc_keywords=lcc_keywords,
                            short_trip_hard_cap_twd=short_trip_hard_cap_twd,
                            lcc_hard_cap_twd=lcc_hard_cap_twd,
                            full_service_hard_cap_twd=full_service_hard_cap_twd,
                        )
                        if res.status != "OPEN" or res.best_flight is None:
                            continue
                        # 收緊低價去程錨點延伸條件：僅當去程符合門檻（廉航 <= 12,000 或 傳航 <= 16,000）才延伸查詢跨週長天數
                        p_opts = res.all_options or [res.best_flight]
                        qualifies_anchor = any(
                            o.per_person_price_twd
                            <= (anchor_trigger_lcc_twd if is_lcc_airline(o.airlines, lcc_keywords) else anchor_trigger_fs_twd)
                            for o in p_opts
                        )
                        if not qualifies_anchor:
                            continue
                        ext_pairs = build_anchor_extension_pairs(
                            str(chosen_pair["depart"]),
                            int(chosen_pair["offset_days"]),
                            week_offset_days=ext_week_offset,
                            flash_plus_days=ext_flash_plus,
                        )
                        for ep in ext_pairs:
                            if dates_overlap(ep["depart"], ep["return"], cny_blackout["start"], cny_blackout["end"]):
                                continue
                            if is_china and dates_overlap(ep["depart"], ep["return"], cn_blackout["start"], cn_blackout["end"]):
                                continue
                            tkey = (zone_id, dep_origin, code, ep["depart"], ep["return"])
                            if tkey in seen_ext_task_keys:
                                continue
                            seen_ext_task_keys.add(tkey)
                            anchor_extension_tasks.append(
                                {
                                    "win": win,
                                    "zone_id": zone_id,
                                    "ap": ap,
                                    "dep_origin": dep_origin,
                                    "zone_max_stops": zone_max_stops,
                                    "ext_pair": ep,
                                }
                            )
                            phase2_queries.append(
                                (
                                    "round-trip",
                                    [(ep["depart"], dep_origin, code), (ep["return"], code, dep_origin)],
                                    zone_max_stops,
                                )
                            )

    if phase2_queries:
        print(f"[Phase 2] 並發預抓低價去程錨點跨週延伸（+7天／快閃+7天，共 {len(phase2_queries)} 筆）...")
        client.prefetch(phase2_queries, max_workers=DEFAULT_MAX_WORKERS)
        print(f"  -> Phase 2 完成（累計 HTTP={client.http_calls}，耗時 {time.time() - t_start:.1f}s）")

    # === Phase 3: 並發預抓所有 1次轉機航班之回程單程檢核（驗證單向長轉機 Day Tour）與 A進B出單程備援 ===
    phase3_queries: list[tuple[str, list[tuple[str, str, str]], int | None]] = []
    for (q_trip, q_legs, q_ms), q_res in list(client._cache.items()):
        if q_trip == "round-trip" and q_res.status == "OPEN" and q_res.all_options:
            if any(o.stops >= 1 for o in q_res.all_options):
                ret_date_s, dst_c, orig_c = q_legs[1]
                phase3_queries.append(("one-way", [(ret_date_s, dst_c, orig_c)], q_ms))
        elif q_trip == "multi-city":
            dep_d_s, orig_c, ent_c = q_legs[0]
            ret_d_s, ext_c, _ = q_legs[1]
            if q_res.status == "OPEN" and q_res.all_options:
                if any(o.stops >= 1 and o.layover and o.layover.minutes > int(round(long_layover_min_h * 60)) for o in q_res.all_options):
                    phase3_queries.append(("one-way", [(ret_d_s, ext_c, orig_c)], q_ms))
            else:
                phase3_queries.append(("one-way", [(dep_d_s, orig_c, ent_c)], q_ms))
                phase3_queries.append(("one-way", [(ret_d_s, ext_c, orig_c)], q_ms))

    if phase3_queries:
        print(f"[Phase 3] 並發預抓轉機回程檢核與 A進B出單程備援（去重前 {len(phase3_queries)} 筆）...")
        client.prefetch(phase3_queries, max_workers=DEFAULT_MAX_WORKERS)
        print(f"  -> Phase 3 完成（累計 HTTP={client.http_calls}，耗時 {time.time() - t_start:.1f}s）")

    # === Phase 4: 確定性組裝所有方案 ===
    csv_rows: list[dict[str, Any]] = []
    visible_proposals: list[dict[str, Any]] = []
    over_budget_hidden: list[dict[str, Any]] = []
    short_trip_hub_filtered: list[dict[str, Any]] = []
    layover_rejected: list[dict[str, Any]] = []
    emitted_dedup_keys: set[tuple[str, str, str, str, str, str]] = set()
    network_error_count = 0
    total_attempts = 0

    # 優先處理 medium_5_9 與 large_9_14，再處理 small_3_5，
    # 確保同為週五去～週三回 (6天) 時優先歸屬於專屬中圈時間窗，並由 emitted_dedup_keys 自動去重。
    ordered_windows = [
        *[w for w in windows if w.get("tier") != "small_3_5"],
        *[w for w in windows if w.get("tier") == "small_3_5"],
    ]

    for win in ordered_windows:
        win_id = win["id"]
        win_name = win["name"]
        tier_key = win["tier"]
        tier_cfg = tiers.get(tier_key, {})
        tier_label = tier_cfg.get("label", tier_key)
        allow_open_jaw = bool(tier_cfg.get("allow_open_jaw", False))
        depart_date = str(win["depart_date"])
        return_date = str(win["return_date"])
        month_key = str(win.get("month_key") or depart_date[:7])
        month_label = str(win.get("month_label") or month_key)
        date_pairs = win_date_pairs_map[win_id]
        days = int(win["days"])

        if not date_pairs:
            print(f"\n[跳過] {win_name} 與農曆春節尖峰 ({cny_blackout['start']}~{cny_blackout['end']}) 重疊。")
            continue

        travel_dates_short = format_date_range_with_weekday(depart_date, return_date)
        if tier_key == "small_3_5":
            pair_hint = f"｜短途快閃(+{'/+'.join(str(x) for x in flash_offsets)}天＋週六切入)"
        elif len(date_pairs) > 1:
            pair_hint = f"｜多切入日比價 ({len(date_pairs)}組)"
        else:
            pair_hint = ""
        print(f"\n>>> {win_name} ({travel_dates_short} | {tier_label}{pair_hint})")

        for zone_id in win.get("zones", []):
            if zone_id not in living_zones:
                continue
            zone = living_zones[zone_id]
            zone_name = zone["name"]
            zone_icon = zone.get("icon", "✈️")
            is_china = zone.get("country") == "CN"
            zone_default_origins: list[str] = list(
                zone.get("origins") or (china_origins if is_china else [origin])
            )
            zone_max_stops = int(zone.get("max_stops", china_max_stops if is_china else defaults.get("max_stops", 1)))
            radius_note = zone.get("radius_notes", {}).get(tier_key, zone.get("subtitle", ""))

            valid_zone_pairs = [
                dp
                for dp in date_pairs
                if not (is_china and dates_overlap(dp["depart"], dp["return"], cn_blackout["start"], cn_blackout["end"]))
            ]
            if not valid_zone_pairs:
                print(f"  [跳過] {zone_name} 與中國十一連假 ({cn_blackout['start']}~{cn_blackout['end']}) 重疊。")
                continue

            print(f"  [{zone_icon} {zone_name}] ({radius_note})")

            airports_to_query = _resolve_zone_airports(
                zone=zone,
                zone_id=zone_id,
                tier_key=tier_key,
                days=days,
                short_max_days=short_max_days,
                short_max_hours=short_max_hours,
                win_name=win_name,
                month_key=month_key,
                short_trip_hub_filtered=short_trip_hub_filtered,
            )

            open_airports_in_zone: set[str] = set()
            zone_core_not_open_recorded = False

            for ap in airports_to_query:
                code = ap["code"]
                role = ap.get("role", "core")
                ow_h = float(ap.get("one_way_transit_hours", 0.5))
                ref_twd, ref_label = resolve_local_transport_ref(ap, tier_key)
                ap_origins: list[str] = list(ap.get("origins") or zone_default_origins)
                is_class_b_inland = is_china and (code in class_b_airports)

                ap_any_open = False
                ap_any_under_cap = False
                best_class_b_over_cap_box: list[dict[str, Any] | None] = [None]
                first_unopen_pair = valid_zone_pairs[0]
                first_unopen_url = ""
                first_unopen_origin = ap_origins[0]

                for dep_origin in ap_origins:
                    pair_results: list[tuple[dict[str, Any], FetchResult]] = []
                    for dp in valid_zone_pairs:
                        total_attempts += 1
                        r_dp = client.query(
                            trip="round-trip",
                            legs=[(str(dp["depart"]), dep_origin, code), (str(dp["return"]), code, dep_origin)],
                            max_stops=zone_max_stops,
                        )
                        if r_dp.status == "NETWORK_ERROR":
                            network_error_count += 1
                        pair_results.append((dp, r_dp))

                    if not pair_results:
                        continue

                    # 短途時間窗展開 +3/+4/+5 天時，嚴格切分：
                    # 1) 真正 3–5 天 (days <= 5) 挑選最低價並維持 <= NT$8,000 硬上限；
                    # 2) +5 天展開形成 6 天以上 (days >= 6) 獨立挑選最低價並自動升級歸入 medium_5_9 (6天以上標準)。
                    # 中圈與大圈則從所有 date_pairs 挑選純來回裸票價最低組輸出。
                    selected_buckets: list[tuple[dict[str, Any], FetchResult]] = []
                    if tier_key == "small_3_5":
                        short_pr = [(dp, r) for dp, r in pair_results if int(dp.get("days", days)) <= 5]
                        six_plus_pr = [(dp, r) for dp, r in pair_results if int(dp.get("days", days)) >= 6]
                        if short_pr:
                            selected_buckets.append(
                                pick_best_date_pair_result(
                                    short_pr,
                                    lcc_keywords=lcc_keywords,
                                    short_trip_hard_cap_twd=short_trip_hard_cap_twd,
                                    lcc_hard_cap_twd=lcc_hard_cap_twd,
                                    full_service_hard_cap_twd=full_service_hard_cap_twd,
                                )
                            )
                        if six_plus_pr:
                            selected_buckets.append(
                                pick_best_date_pair_result(
                                    six_plus_pr,
                                    lcc_keywords=lcc_keywords,
                                    short_trip_hard_cap_twd=short_trip_hard_cap_twd,
                                    lcc_hard_cap_twd=lcc_hard_cap_twd,
                                    full_service_hard_cap_twd=full_service_hard_cap_twd,
                                )
                            )
                    else:
                        selected_buckets.append(
                            pick_best_date_pair_result(
                                pair_results,
                                lcc_keywords=lcc_keywords,
                                short_trip_hard_cap_twd=short_trip_hard_cap_twd,
                                lcc_hard_cap_twd=lcc_hard_cap_twd,
                                full_service_hard_cap_twd=full_service_hard_cap_twd,
                            )
                        )

                    for chosen_pair, res in selected_buckets:
                        if not first_unopen_url:
                            first_unopen_pair = chosen_pair
                            first_unopen_url = res.booking_url
                            first_unopen_origin = dep_origin

                        if res.status != "OPEN" or res.best_flight is None:
                            continue

                        ap_any_open = True
                        open_airports_in_zone.add(code)
                        pair_days = int(chosen_pair.get("days", days))
                        eff_tier_key = tier_key
                        eff_win_name = win_name
                        if eff_tier_key == "small_3_5" and pair_days >= 6:
                            eff_tier_key = "medium_5_9" if pair_days <= 9 else "large_9_14"
                            eff_win_name = re.sub(r"\d+天", f"{pair_days}天", win_name)
                        eff_tier_label = tiers.get(eff_tier_key, {}).get("label", eff_tier_key)

                        _, under_cap = _emit_roundtrip_cards(
                            client=client,
                            defaults=defaults,
                            run_timestamp=run_timestamp,
                            win_id=win_id,
                            win_name=eff_win_name,
                            month_key=month_key,
                            month_label=month_label,
                            leave_hint=win.get("leave_hint", ""),
                            tier_key=eff_tier_key,
                            tier_label=eff_tier_label,
                            trip_days=pair_days,
                            use_depart=str(chosen_pair["depart"]),
                            use_return=str(chosen_pair["return"]),
                            entry_pattern_label=str(chosen_pair.get("label", "")),
                            zone_id=zone_id,
                            zone=zone,
                            ap=ap,
                            dep_origin=dep_origin,
                            res=res,
                            zone_max_stops=zone_max_stops,
                            short_trip_sweet_spot_max_twd=short_trip_sweet_spot_max_twd,
                            short_trip_hard_cap_twd=short_trip_hard_cap_twd,
                            lcc_sweet_spot_max_twd=lcc_sweet_spot_max_twd,
                            lcc_hard_cap_twd=lcc_hard_cap_twd,
                            full_service_sweet_spot_max_twd=full_service_sweet_spot_max_twd,
                            full_service_hard_cap_twd=full_service_hard_cap_twd,
                            lcc_keywords=lcc_keywords,
                            class_b_airports=class_b_airports,
                            china_fare_tip=china_fare_tip,
                            long_layover_min_h=long_layover_min_h,
                            long_layover_max_h=long_layover_max_h,
                            other_max_h=other_max_h,
                            transit_city_guides=transit_city_guides,
                            is_anchor_extended=False,
                            anchor_offset_days=None,
                            emitted_dedup_keys=emitted_dedup_keys,
                            csv_rows=csv_rows,
                            visible_proposals=visible_proposals,
                            over_budget_hidden=over_budget_hidden,
                            layover_rejected=layover_rejected,
                            best_class_b_over_cap_box=best_class_b_over_cap_box,
                        )
                        if under_cap:
                            ap_any_under_cap = True

                # 6天以上大陸 B 類內陸線若遠期全價 >= 2萬 且無 <2萬方案 -> 發出「智慧買點卡片」
                best_class_b_over_cap = best_class_b_over_cap_box[0]
                if (
                    best_class_b_over_cap is not None
                    and int(best_class_b_over_cap.get("days", days)) > 5
                    and is_class_b_inland
                    and (not ap_any_under_cap)
                ):
                    binfo = best_class_b_over_cap
                    b_tier_key = str(binfo.get("tier_key", tier_key))
                    b_tier_label = str(binfo.get("tier_label", tier_label))
                    b_days = int(binfo.get("days", days))
                    buy_iso, buy_lbl = compute_smart_buy_date(binfo["depart_date"], lead_days=smart_lead_days)
                    smart_item = {
                        "timestamp": run_timestamp,
                        "window_id": win_id,
                        "window": win_name,
                        "month_key": month_key,
                        "month_label": month_label,
                        "entry_pattern_label": binfo["entry_pattern_label"],
                        "is_anchor_extended": False,
                        "anchor_offset_days": None,
                        "origin_airport": binfo["origin"],
                        "origin_badge": binfo["origin_badge"],
                        "tsa_advantage_note": "",
                        "tsa_diff_vs_tpe_twd": None,
                        "tier": b_tier_key,
                        "tier_label": b_tier_label,
                        "days": b_days,
                        "leave_hint": win.get("leave_hint", ""),
                        "depart_date": binfo["depart_date"],
                        "return_date": binfo["return_date"],
                        "travel_dates": binfo["travel_dates"],
                        "travel_dates_short": binfo["travel_dates_short"],
                        "zone_id": zone_id,
                        "zone_name": zone_name,
                        "zone_icon": zone_icon,
                        "radius_note": radius_note,
                        "proposal_type": "smart_timing",
                        "airport_role": role,
                        "proposal_title": f"{binfo['origin_badge']} 智慧買點：{ap['name']} ({code})",
                        "route": f"{binfo['origin']}-{code}",
                        "entry_airport": code,
                        "exit_airport": code,
                        "one_way_transit_hours": ow_h,
                        "status": "SMART_TIMING",
                        "price_tier": "SMART_TIMING",
                        "price_source": "smart_timing_advisor",
                        "visible_default": True,
                        "airline": binfo["airline"],
                        "is_lcc": binfo["is_lcc"],
                        "stops": binfo["stops"],
                        "flight_duration": binfo["flight_duration"],
                        "layover_tag": "",
                        "layover_detail": "",
                        "layover_plan": build_layover_plan(layover_minutes=None),
                        "flight_price_twd": None,
                        "main_price_twd": None,
                        "baggage_estimate_twd": binfo["bag_ref"]["estimate_twd"],
                        "baggage_label": binfo["bag_ref"]["label"],
                        "local_transport_ref_twd": ref_twd,
                        "local_transport_ref_label": ref_label,
                        "china_fare_tip": china_fare_tip,
                        "smart_timing": {
                            "is_smart_timing": True,
                            "status_label": smart_status_label,
                            "lead_days": smart_lead_days,
                            "recommended_buy_date": buy_iso,
                            "recommended_buy_date_label": buy_lbl,
                            "estimated_split_range": smart_est_range,
                            "remote_full_fare_twd": binfo["remote_price_twd"],
                            "remote_full_fare_airline": binfo["airline"],
                            "remote_full_fare_note": (
                                f"目前遠期聯程全價參考：NT${binfo['remote_price_twd']:,}（{binfo['airline']}，非折扣底價，無須提早買貴）"
                            ),
                        },
                        "route_highlights": ap.get("note", ""),
                        "booking_url": binfo["booking_url"],
                        "search_url": binfo["booking_url"],
                        "outbound_booking_url": "",
                        "return_booking_url": "",
                    }
                    csv_rows.append(smart_item)
                    visible_proposals.append(smart_item)
                    print(
                        f"    ⏳ {binfo['origin']}-{code} ({ap['name']}): SMART_TIMING | 建議搶票日 {buy_lbl} "
                        f"| 預估 {smart_est_range} (目前遠期參考 NT${binfo['remote_price_twd']:,})"
                    )

                # 尚未開賣 (NOT_OPEN_YET) 或未抓到實際票價之組合直接略過，不產生無票價占位卡片。

            # 5–9天深度多點 & 9–14天大縱走：查詢 ✨ 黃金 A進B出（同步支援多組 date_pairs 自動比價最低者）
            if allow_open_jaw:
                for loop in zone.get("open_jaw_routes", []):
                    if tier_key not in loop.get("tiers", []):
                        continue
                    entry_c = loop["entry"]
                    exit_c = loop["exit"]
                    ref_twd = int(loop.get("local_transport_ref_twd", 0))
                    ref_label = str(loop.get("local_transport_ref_label", ""))

                    allow_ow = bool(
                        (entry_c in open_airports_in_zone)
                        or (exit_c in open_airports_in_zone)
                        or (entry_c in {"KIX", "TYO", "NGO", "KMQ", "TOY", "CTS", "HKD", "OKJ", "YGJ"})
                    )
                    best_oj_pair: tuple[dict[str, Any], dict[str, Any]] | None = None
                    for dp in valid_zone_pairs:
                        total_attempts += 1
                        oj_cand = evaluate_open_jaw(
                            client=client,
                            origin=origin,
                            entry_code=entry_c,
                            exit_code=exit_c,
                            depart_date=str(dp["depart"]),
                            return_date=str(dp["return"]),
                            lcc_keywords=lcc_keywords,
                            allow_oneway_fallback=allow_ow,
                            max_stops=zone_max_stops,
                            long_min_h=long_layover_min_h,
                            long_max_h=long_layover_max_h,
                            other_max_h=other_max_h,
                            guides_cfg=transit_city_guides,
                        )
                        if oj_cand["status"] == "NETWORK_ERROR":
                            network_error_count += 1
                        if oj_cand["status"] != "OPEN" or oj_cand["flight_price_twd"] is None:
                            continue
                        if best_oj_pair is None:
                            best_oj_pair = (dp, oj_cand)
                        else:
                            cur_best_oj = best_oj_pair[1]
                            cand_days = int(dp.get("days", days))
                            best_days = int(best_oj_pair[0].get("days", days))
                            cand_cap = short_trip_hard_cap_twd if cand_days <= 5 else (lcc_hard_cap_twd if oj_cand["is_lcc"] else full_service_hard_cap_twd)
                            best_cap = short_trip_hard_cap_twd if best_days <= 5 else (lcc_hard_cap_twd if cur_best_oj["is_lcc"] else full_service_hard_cap_twd)
                            cand_key = (0 if int(oj_cand["flight_price_twd"]) <= cand_cap else 1, int(oj_cand["flight_price_twd"]), int(oj_cand.get("stops") or 0))
                            best_key = (0 if int(cur_best_oj["flight_price_twd"]) <= best_cap else 1, int(cur_best_oj["flight_price_twd"]), int(cur_best_oj.get("stops") or 0))
                            if cand_key < best_key:
                                best_oj_pair = (dp, oj_cand)

                    if best_oj_pair is None:
                        continue

                    chosen_dp, oj = best_oj_pair
                    oj_depart = str(chosen_dp["depart"])
                    oj_return = str(chosen_dp["return"])
                    oj_days = int(chosen_dp.get("days", days))
                    oj_dates_short = format_date_range_with_weekday(oj_depart, oj_return)
                    bare_fare = int(oj["flight_price_twd"])
                    bag_ref = estimate_baggage_reference(
                        is_lcc=bool(oj["is_lcc"]),
                        days=oj_days,
                        depart_date=oj_depart,
                        tier=tier_key,
                        checked_bags_included=oj.get("checked_bags_included"),
                    )
                    price_tier = classify_airfare_tier(
                        bare_fare,
                        is_short_trip=(oj_days <= 5),
                        is_lcc=bool(oj["is_lcc"]),
                        short_trip_sweet_spot_max_twd=short_trip_sweet_spot_max_twd,
                        short_trip_hard_cap_twd=short_trip_hard_cap_twd,
                        lcc_sweet_spot_max_twd=lcc_sweet_spot_max_twd,
                        lcc_hard_cap_twd=lcc_hard_cap_twd,
                        full_service_sweet_spot_max_twd=full_service_sweet_spot_max_twd,
                        full_service_hard_cap_twd=full_service_hard_cap_twd,
                    )
                    visible = price_tier != "OVER_BUDGET"
                    lplan = oj["layover_plan"]
                    oj_dedup_key = (origin, entry_c, exit_c, oj_depart, oj_return, str(lplan.get("kind", "direct")))
                    if visible and oj_dedup_key in emitted_dedup_keys:
                        continue
                    loop_item = {
                        "timestamp": run_timestamp,
                        "window_id": win_id,
                        "window": win_name,
                        "month_key": month_key,
                        "month_label": month_label,
                        "entry_pattern_label": str(chosen_dp.get("label", "")),
                        "is_anchor_extended": False,
                        "anchor_offset_days": None,
                        "origin_airport": origin,
                        "origin_badge": "[TPE 桃園出發]",
                        "tier": tier_key,
                        "tier_label": tier_label,
                        "days": oj_days,
                        "leave_hint": win.get("leave_hint", ""),
                        "depart_date": oj_depart,
                        "return_date": oj_return,
                        "travel_dates": f"{oj_depart} ~ {oj_return}",
                        "travel_dates_short": oj_dates_short,
                        "zone_id": zone_id,
                        "zone_name": zone_name,
                        "zone_icon": zone_icon,
                        "radius_note": radius_note,
                        "proposal_type": "open_jaw",
                        "airport_role": "open_jaw",
                        "proposal_title": f"[TPE 桃園出發] ✨ {loop['name']}",
                        "route": f"{origin}→{entry_c} / {exit_c}→{origin}",
                        "entry_airport": entry_c,
                        "exit_airport": exit_c,
                        "one_way_transit_hours": 0.0,
                        "status": "OPEN",
                        "price_tier": price_tier,
                        "price_source": oj["price_source"],
                        "visible_default": visible,
                        "airline": oj["airline"],
                        "is_lcc": oj["is_lcc"],
                        "stops": oj["stops"],
                        "flight_duration": oj["flight_duration"],
                        "layover_tag": lplan["tag"],
                        "layover_detail": lplan["detail"],
                        "layover_plan": lplan,
                        "flight_price_twd": bare_fare,
                        "main_price_twd": bare_fare,
                        "baggage_status": bag_ref["status"],
                        "baggage_estimate_twd": bag_ref["estimate_twd"],
                        "baggage_label": bag_ref["label"],
                        "local_transport_ref_twd": ref_twd,
                        "local_transport_ref_label": ref_label,
                        "china_fare_tip": china_fare_tip if is_china else "",
                        "smart_timing": None,
                        "route_highlights": loop.get("route_highlights", ""),
                        "booking_url": oj["booking_url"],
                        "search_url": oj["booking_url"],
                        "outbound_booking_url": oj["outbound_booking_url"],
                        "return_booking_url": oj["return_booking_url"],
                        "tsa_advantage_note": "",
                        "tsa_diff_vs_tpe_twd": None,
                    }
                    csv_rows.append(loop_item)
                    if visible:
                        emitted_dedup_keys.add(oj_dedup_key)
                        visible_proposals.append(loop_item)
                        badge = "🔥SWEET" if price_tier == "SWEET_SPOT" else "✅ACC"
                        tag_s = f" | {lplan['tag']}" if lplan["tag"] else ""
                        print(
                            f"    ✨ A進B出 {entry_c}/{exit_c} {oj_dates_short} ({oj_days}天): {badge} NT${bare_fare:,} | {bag_ref['label']} | {oj['airline']}{tag_s}"
                        )
                    else:
                        over_budget_hidden.append(loop_item)

    # === 輸出低價去程錨點跨週延伸行程 (+7天 / 快閃+7天) ===
    if anchor_extension_tasks:
        print(f"\n>>> 📆 低價去程錨點跨週延伸（+7天／快閃+7天，共檢查 {len(anchor_extension_tasks)} 組）")
        for task in anchor_extension_tasks:
            win = task["win"]
            zone_id = task["zone_id"]
            zone = living_zones[zone_id]
            ap = task["ap"]
            code = ap["code"]
            dep_origin = task["dep_origin"]
            zone_max_stops = int(task["zone_max_stops"])
            ep = task["ext_pair"]
            ext_offset = int(ep["offset_days"])
            ext_days = int(ep["days"])
            ext_tier_key = str(ep["tier"])
            ext_tier_label = tiers.get(ext_tier_key, {}).get("label", ext_tier_key)
            month_key = str(win.get("month_key") or ep["depart"][:7])
            month_label = str(win.get("month_label") or month_key)
            ext_win_id = f"{win['id']}_ext{ext_offset}"
            ext_win_name = f"跨週延伸 {month_label} [+{ext_offset}天／{ext_days}天]"

            total_attempts += 1
            res = client.query(
                trip="round-trip",
                legs=[(ep["depart"], dep_origin, code), (ep["return"], code, dep_origin)],
                max_stops=zone_max_stops,
            )
            if res.status == "NETWORK_ERROR":
                network_error_count += 1
            if res.status != "OPEN" or res.best_flight is None:
                continue

            ext_class_b_box: list[dict[str, Any] | None] = [None]
            _emit_roundtrip_cards(
                client=client,
                defaults=defaults,
                run_timestamp=run_timestamp,
                win_id=ext_win_id,
                win_name=ext_win_name,
                month_key=month_key,
                month_label=month_label,
                leave_hint=f"由低價去程錨點 {ep['depart']} 自動跨週延伸 (+{ext_offset}天)",
                tier_key=ext_tier_key,
                tier_label=ext_tier_label,
                trip_days=ext_days,
                use_depart=ep["depart"],
                use_return=ep["return"],
                entry_pattern_label=ep["label"],
                zone_id=zone_id,
                zone=zone,
                ap=ap,
                dep_origin=dep_origin,
                res=res,
                zone_max_stops=zone_max_stops,
                short_trip_sweet_spot_max_twd=short_trip_sweet_spot_max_twd,
                short_trip_hard_cap_twd=short_trip_hard_cap_twd,
                lcc_sweet_spot_max_twd=lcc_sweet_spot_max_twd,
                lcc_hard_cap_twd=lcc_hard_cap_twd,
                full_service_sweet_spot_max_twd=full_service_sweet_spot_max_twd,
                full_service_hard_cap_twd=full_service_hard_cap_twd,
                lcc_keywords=lcc_keywords,
                class_b_airports=class_b_airports,
                china_fare_tip=china_fare_tip,
                long_layover_min_h=long_layover_min_h,
                long_layover_max_h=long_layover_max_h,
                other_max_h=other_max_h,
                transit_city_guides=transit_city_guides,
                is_anchor_extended=True,
                anchor_offset_days=ext_offset,
                emitted_dedup_keys=emitted_dedup_keys,
                csv_rows=csv_rows,
                visible_proposals=visible_proposals,
                over_budget_hidden=over_budget_hidden,
                layover_rejected=layover_rejected,
                best_class_b_over_cap_box=ext_class_b_box,
            )

    if total_attempts > 0 and network_error_count == total_attempts:
        print("\n[錯誤] 所有網路連線皆失敗，未覆寫紀錄檔。", file=sys.stderr)
        return 1

    # 嚴格過濾：移除所有 NOT_OPEN_YET、flight_price_twd is None / <= 0、以及超預算（短途 >8,000 / 6天+ >=20,000）卡片
    # 並套用防歸零保護：若偶發抓價異常導致歸零或大幅驟降，自動保留／合併既有 dashboard_data.json 之有效卡片
    prev_dashboard_proposals: list[dict[str, Any]] = []
    if DASHBOARD_JSON_PATH.exists():
        try:
            prev_payload = json.loads(DASHBOARD_JSON_PATH.read_text(encoding="utf-8"))
            if isinstance(prev_payload, dict) and isinstance(prev_payload.get("proposals"), list):
                prev_dashboard_proposals = prev_payload["proposals"]
        except Exception:
            prev_dashboard_proposals = []

    visible_proposals, scrape_guard_warning = guard_against_empty_scrape(
        visible_proposals,
        prev_dashboard_proposals,
        short_trip_hard_cap_twd=short_trip_hard_cap_twd,
        lcc_hard_cap_twd=lcc_hard_cap_twd,
        full_service_hard_cap_twd=full_service_hard_cap_twd,
    )
    if scrape_guard_warning:
        print(f"\n[防歸零保護] {scrape_guard_warning}", file=sys.stderr)

    # 套用「松山出發省去桃園交通與提早報到時間，實際更划算」自動比價附註
    apply_tsa_advantage_notes(visible_proposals, premium_threshold_twd=tsa_premium_twd)

    # 偵測全新破盤甜蜜價（廉航 < NT$6,000 或 傳統航空 < NT$11,000）與米子 YGJ / 新千歲 CTS 促銷價，供非 09:05 班次防吵快報使用
    new_flash_deals: list[dict[str, Any]] = []
    promo_airport_deals: list[dict[str, Any]] = []
    for r in visible_proposals:
        if r.get("status") != "OPEN" or r.get("flight_price_twd") is None:
            continue
        price = int(r["flight_price_twd"])
        item_is_lcc = bool(r.get("is_lcc", False))
        key = (str(r["window_id"]), str(r["route"]), str(r["depart_date"]), str(r["return_date"]))
        prev_price = prev_min_prices.get(key)
        is_new_or_drop = prev_price is None or price < prev_price - 200

        deal_record = {
            "zone_id": r["zone_id"],
            "zone_name": r["zone_name"],
            "zone_icon": r["zone_icon"],
            "route": r["route"],
            "days": r["days"],
            "travel_dates_short": r["travel_dates_short"],
            "flight_price_twd": price,
            "previous_min_twd": prev_price,
            "airline": r["airline"],
            "is_lcc": item_is_lcc,
            "layover_tag": r.get("layover_tag", ""),
            "baggage_label": r["baggage_label"],
            "booking_url": r["booking_url"],
        }
        flash_thresh = flash_deal_lcc_twd if item_is_lcc else flash_deal_fs_twd
        if price < flash_thresh and is_new_or_drop:
            new_flash_deals.append(deal_record)

        ent_ap = str(r.get("entry_airport", "")).upper()
        ext_ap = str(r.get("exit_airport", "")).upper()
        matched_thresh = None
        if ent_ap in promo_alert_airports:
            matched_thresh = promo_alert_airports[ent_ap]
        elif ext_ap in promo_alert_airports:
            matched_thresh = promo_alert_airports[ext_ap]
        if matched_thresh is not None and price <= matched_thresh and is_new_or_drop:
            promo_airport_deals.append(deal_record)

    new_flash_deals.sort(key=lambda x: x["flight_price_twd"])
    promo_airport_deals.sort(key=lambda x: x["flight_price_twd"])

    month_map: dict[str, str] = {}
    for w in windows:
        mk = str(w.get("month_key") or str(w["depart_date"])[:7])
        ml = str(w.get("month_label") or mk)
        month_map.setdefault(mk, ml)
    month_filters = [{"key": k, "label": month_map[k]} for k in sorted(month_map.keys())]

    payload: dict[str, Any] = {
        "meta": {
            "updated_at": run_timestamp,
            "origin": origin,
            "adults": int(defaults["adults"]),
            "seat": str(defaults.get("seat", "economy")),
            "price_basis": "成人 1 位・來回含稅裸票價 (TWD)",
            "max_stops": int(defaults.get("max_stops", 1)),
            "max_layover_minutes": max_layover_minutes,
            "long_layover_min_hours": long_layover_min_h,
            "other_direction_max_hours": other_max_h,
            "short_trip_sweet_spot_max_twd": short_trip_sweet_spot_max_twd,
            "short_trip_hard_cap_twd": short_trip_hard_cap_twd,
            "lcc_sweet_spot_max_twd": lcc_sweet_spot_max_twd,
            "lcc_hard_cap_twd": lcc_hard_cap_twd,
            "full_service_sweet_spot_max_twd": full_service_sweet_spot_max_twd,
            "full_service_hard_cap_twd": full_service_hard_cap_twd,
            "flash_deal_lcc_twd": flash_deal_lcc_twd,
            "flash_deal_full_service_twd": flash_deal_fs_twd,
            "sweet_spot_max_twd": sweet_spot_max,
            "flash_deal_alert_twd": flash_deal_alert_twd,
            "hard_cap_twd": hard_cap_twd,
            "promo_alert_airports": promo_alert_airports,
            "audit_max_diff_twd": audit_max_diff_twd,
            "short_trip_max_days": short_max_days,
            "short_trip_max_one_way_hub_transit_hours": short_max_hours,
            "lunar_new_year_blackout": cny_blackout,
            "china_blackout": cn_blackout,
            "http_calls_made": client.http_calls,
            "elapsed_seconds": round(time.time() - t_start, 1),
        },
        "audit_health": {
            "last_fetch_cst": run_timestamp,
            "last_audit_cst": None,
            "status": "DEGRADED_GUARDED" if scrape_guard_warning else "PENDING_AUDIT",
            "summary_text": (
                scrape_guard_warning
                if scrape_guard_warning
                else f"抓價完成 ({run_timestamp})，等待執行 validate_rules.py --audit-urls 實價對帳"
            ),
            "passed_count": 0,
            "sampled_count": 0,
            "url_checked_count": len(visible_proposals),
            "url_failed_count": 0,
            "max_diff_twd": audit_max_diff_twd,
            "sample_results": [],
            "intercepted_anomalies": [],
        },
        "summary": {
            "layover_rejected_count": len(layover_rejected),
        },
        "new_flash_deals": new_flash_deals,
        "promo_airport_deals": promo_airport_deals,
        "living_zones": [
            {
                "id": zid,
                "rank": z["rank"],
                "name": z["name"],
                "subtitle": z["subtitle"],
                "country": z["country"],
                "icon": z["icon"],
                "radius_notes": z.get("radius_notes", {}),
            }
            for zid, z in sorted(living_zones.items(), key=lambda kv: kv[1]["rank"])
        ],
        "duration_tiers": tiers,
        "month_filters": month_filters,
        "windows": [
            {
                "id": w["id"],
                "name": w["name"],
                "month_key": str(w.get("month_key") or str(w["depart_date"])[:7]),
                "month_label": str(w.get("month_label") or str(w["depart_date"])[:7]),
                "tier": w["tier"],
                "days": w["days"],
                "depart_date": w["depart_date"],
                "return_date": w["return_date"],
                "leave_hint": w.get("leave_hint", ""),
            }
            for w in windows
        ],
        "proposals": visible_proposals,
        "over_budget_meta": [
            {
                "zone_id": r["zone_id"],
                "tier": r["tier"],
                "month_key": r["month_key"],
                "proposal_type": r["proposal_type"],
                "is_lcc": bool(r.get("is_lcc", False)),
            }
            for r in over_budget_hidden
        ],
        "short_trip_hub_filtered": short_trip_hub_filtered,
    }
    rebuild_summary(payload)

    append_to_history_csv(csv_rows, HISTORY_CSV_PATH)
    DASHBOARD_JSON_PATH.write_text(json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")
    generate_daily_digest(payload=payload, digest_path=DIGEST_MD_PATH)
    inject_data_into_index_html(payload, INDEX_HTML_PATH)

    s = payload["summary"]
    print("\n" + "=" * 88)
    print(f"完成！實際發出 {client.http_calls} 次 HTTP 查詢（已並發去重快取，耗時 {time.time() - t_start:.1f}s）")
    print(
        f"- 畫面顯示（僅實際可購票價）：🔥 甜蜜價 {s['sweet_spot_count']} 筆 ｜ ✅ 可接受 {s['acceptable_count']} 筆 ｜ "
        f"📆 跨週錨點延伸 {s['anchor_extended_count']} 筆 ｜ 🏙️ 單向長轉機 Day Tour {s['single_day_tour_count']} 筆 ｜ "
        f"✨ 黃金 A進B出 {s['open_jaw_count']} 筆"
    )
    print(
        f"- 全新破盤甜蜜價（廉航<NT${flash_deal_lcc_twd:,} / 傳航<NT${flash_deal_fs_twd:,}）：{len(new_flash_deals)} 筆 ｜ "
        f"🎯 YGJ/CTS 促銷價：{len(promo_airport_deals)} 筆 ｜ "
        f"🚫 超預算隱藏 {s['over_budget_hidden_count']} 筆 ｜ "
        f"🛑 雙向長轉機淘汰 {s['layover_rejected_count']} 筆 ｜ "
        f"⏱️ <=4天 >{short_max_hours}h 跳板淘汰 {s['short_trip_hub_filtered_count']} 筆"
    )
    print("=" * 88)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
