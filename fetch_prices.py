"""
2027 七大生活圈 × 彈性天數機票追蹤引擎 (fetch_prices.py)
規則唯一基準詳見 SPEC.md：
1. 主價格統一為「成人 1 位、來回（Round-trip）含稅裸票價 (TWD)」，嚴禁把單程票價誤當來回票價。
2. booking_url 採 URL-safe Base64 tfs 完整編碼出發機場、抵達機場、去回日期、來回行程與 1 位成人。
3. 純來回機票主價格分級（不含行李費與當地交通費）：
   - < NT$15,000 -> SWEET_SPOT (🔥 甜蜜價 <1.5萬，優先置頂；<13,000 全新破盤價觸發快報)
   - NT$15,000 ~ 19,999 -> ACCEPTABLE (正常顯示)
   - >= NT$20,000 -> OVER_BUDGET (自動隱藏；大陸 B 類兩段式內陸線除外，轉為 SMART_TIMING 智慧買點卡片)
   - 尚未開賣 -> NOT_OPEN_YET (保留追蹤)
4. 行李費依「航空公司類型 × 天數 × 出發季節」動態估算，獨立列於卡片明細（不卡死主票價）。
5. 當地交通費獨立列為參考資訊（不計入 NT$20,000 機票硬上限）。
6. 七大生活圈（新增越南峴港 DAD）、2027-02~11 全年掃描（避開春節初一至初五 2/6~2/10 與中國十一 9/30~10/7）、
   3–5 天快閃全月份解禁雙切入日、桃園 TPE + 松山 TSA 雙機場比價與松山划算附註、
   大陸智慧買點提示 (Smart Timing Advisor) 與單程長中轉順遊 (12~28h)。
"""

from __future__ import annotations

import csv
import json
import re
import sys
import time
from base64 import urlsafe_b64decode, urlsafe_b64encode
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
REQUEST_DELAY_SECONDS = 0.15
REQUEST_TIMEOUT_SECONDS = 25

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
    max_layover_minutes: int | None = 1680,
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
    sweet_spot_max_twd: int = 14999,
    hard_cap_twd: int = 20000,
) -> str:
    """
    純來回含稅裸票價分級規則（不含行李費與當地交通費）：
    - None -> NOT_OPEN_YET
    - < 15,000 -> SWEET_SPOT
    - 15,000 ~ 19,999 -> ACCEPTABLE
    - >= 20,000 -> OVER_BUDGET
    """
    if bare_roundtrip_price_twd is None:
        return "NOT_OPEN_YET"
    if bare_roundtrip_price_twd <= sweet_spot_max_twd:
        return "SWEET_SPOT"
    if bare_roundtrip_price_twd < hard_cap_twd:
        return "ACCEPTABLE"
    return "OVER_BUDGET"


def estimate_baggage_reference(
    *,
    is_lcc: bool,
    days: int,
    depart_date: str,
    tier: str | None = None,
) -> dict[str, Any]:
    """
    行李費動態參考標籤（依航空公司類型 × 天數 × 出發季節，獨立列於卡片明細，絕不計入主票價）：
    - 傳統航空：🧳 已含 23kg 託運行李 (NT$0)
    - 廉價航空：
      * 3–5 天（春夏 4–10 月）：🧳 可免託運手提 (NT$0，加購 20kg 約 +NT$1,800)
      * 3–5 天（秋冬 2–3 月、11 月）：🧳 秋冬建議 20kg 託運 (預估 +NT$1,800)
      * 5–9 天（春夏 4–10 月）：🧳 必備 20kg 託運 (預估 +NT$2,000)
      * 5–9 天（秋冬 2–3 月、11 月）或 9–14 天長程：🧳 建議 25-30kg 大件託運 (預估 +NT$2,800)
    """
    if not is_lcc:
        return {
            "estimate_twd": 0,
            "label": "🧳 已含 23kg 託運行李 (NT$0)",
            "season": "full_service",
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
                "estimate_twd": 0,
                "label": "🧳 可免託運手提 (NT$0，加購 20kg 約 +NT$1,800)",
                "season": season_key,
            }
        return {
            "estimate_twd": 1800,
            "label": "🧳 秋冬建議 20kg 託運 (預估 +NT$1,800)",
            "season": season_key,
        }

    if eff_tier == "medium_5_9":
        if is_spring_summer:
            return {
                "estimate_twd": 2000,
                "label": "🧳 必備 20kg 託運 (預估 +NT$2,000)",
                "season": season_key,
            }
        return {
            "estimate_twd": 2800,
            "label": "🧳 建議 25-30kg 大件託運 (預估 +NT$2,800)",
            "season": season_key,
        }

    return {
        "estimate_twd": 2800,
        "label": "🧳 建議 25-30kg 大件託運 (預估 +NT$2,800)",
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


def get_transit_city_guide(
    airport_code: str,
    city: str = "",
    guides_cfg: dict[str, Any] | None = None,
) -> dict[str, str]:
    guides = guides_cfg or DEFAULT_TRANSIT_CITY_GUIDES
    code_up = (airport_code or "").upper()
    if code_up in guides:
        return dict(guides[code_up])
    city_s = (city or "").strip()
    city_fallback_map = {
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
    long_min_hours: float = 12.0,
    long_max_hours: float = 28.0,
    other_max_hours: float = 6.0,
) -> tuple[str, str | None, str]:
    """
    單程長中轉順遊（12~28h）與單程限定鐵律檢核：
    - 任一趟 > 28h -> REJECT_OVER_28H
    - 去回兩趟都 > 12h -> REJECT_BOTH_LONG
    - 僅回程 12~28h 且去程 <= 6h -> SINGLE_STOPOVER_OK, "回程順遊（最推薦）"
    - 僅去程 12~28h 且回程 <= 6h -> SINGLE_STOPOVER_OK, "去程順遊"
    - 一趟 12~28h 但另一趟 > 6h -> REJECT_OTHER_TOO_LONG
    - 兩趟皆 < 12h -> NORMAL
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
            f"去程 ({out_h:.1f}h) 與回程 ({ret_h:.1f}h) 兩趟皆 > {long_min_hours:.0f} 小時，依單程限定鐵律淘汰不顯示",
        )
    if long_min_hours <= ret_h <= long_max_hours:
        if out_h <= other_max_hours:
            return (
                "SINGLE_STOPOVER_OK",
                "回程順遊（最推薦）",
                f"去程順暢 ({out_h:.1f}h <= {other_max_hours:.0f}h) ＋ 回程 {ret_h:.1f}h 順遊中轉城",
            )
        return (
            "REJECT_OTHER_TOO_LONG",
            None,
            f"回程長中轉 ({ret_h:.1f}h) 但去程轉機 {out_h:.1f}h > {other_max_hours:.0f}h，淘汰不顯示",
        )
    if long_min_hours <= out_h <= long_max_hours:
        if ret_h <= other_max_hours:
            return (
                "SINGLE_STOPOVER_OK",
                "去程順遊",
                f"去程 {out_h:.1f}h 順遊中轉城 ＋ 回程順暢 ({ret_h:.1f}h <= {other_max_hours:.0f}h)",
            )
        return (
            "REJECT_OTHER_TOO_LONG",
            None,
            f"去程長中轉 ({out_h:.1f}h) 但回程轉機 {ret_h:.1f}h > {other_max_hours:.0f}h，淘汰不顯示",
        )
    return ("NORMAL", None, "雙程皆 < 12h 常規轉機")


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
            "direction_label": "",
            "detail": "",
            "city": "",
            "airport_code": "",
            "hours": 0.0,
            "time_window": "",
            "sightseeing_usable_hours": None,
            "metro_route": "",
            "airline_policy": "",
            "lodging_advice": "",
            "other_leg_note": "",
        }

    hours = round(layover_minutes / 60.0, 1)
    code_up = (airport_code or "").upper()
    city_str = (city or "").strip()
    guide = get_transit_city_guide(code_up, city_str, guides_cfg=guides_cfg)
    display_city = city_str or guide.get("city", "")
    loc_label = f"{display_city} ({code_up})" if (display_city and code_up) else (display_city or code_up or "中轉點")

    time_window = ""
    if start_dt and end_dt:
        plus_day = "+1" if end_dt.date() > start_dt.date() else ""
        time_window = f"抵達 {start_dt.strftime('%H:%M')} → 起飛 {end_dt.strftime('%H:%M')}{plus_day}"
    detail = f"{loc_label} 轉機 {hours:.1f}h" + (f"｜{time_window}" if time_window else "")

    daytime_hours = (
        compute_window_overlap_hours(start_dt, end_dt, 8, 19)
        if (start_dt and end_dt)
        else 0.0
    )
    late_night_hours = (
        compute_window_overlap_hours(start_dt, end_dt, 22, 6)
        if (start_dt and end_dt)
        else 0.0
    )
    crosses_midnight = bool(start_dt and end_dt and end_dt.date() > start_dt.date())
    is_overnight = crosses_midnight or (late_night_hours >= 0.5)

    if hours <= 4.5:
        return {
            "tag": "[⚡ 順暢轉機]",
            "kind": "smooth",
            "direction_label": "",
            "detail": detail,
            "city": display_city,
            "airport_code": code_up,
            "hours": hours,
            "time_window": time_window,
            "sightseeing_usable_hours": None,
            "metro_route": "",
            "airline_policy": "",
            "lodging_advice": "",
            "other_leg_note": "",
        }

    if 12.0 <= hours <= 28.0:
        dir_lbl = direction_label or "去程順遊"
        usable_base = daytime_hours if daytime_hours > 0 else min(10.0, hours * 0.5)
        usable_hours = round(max(2.0, usable_base - 2.5), 1)
        other_note = (
            f"另一趟轉機僅 {other_leg_hours:.1f}h（<= 6h，符合單程限定鐵律）"
            if other_leg_hours is not None
            else "符合單程限定鐵律（另一趟 <= 6h）"
        )
        stopover_detail = (
            f"{dir_lbl}｜{loc_label} 轉機 {hours:.1f}h（約可出境順遊 {usable_hours:.1f} 小時）"
            + (f"｜{time_window}" if time_window else "")
        )
        return {
            "tag": "[🌆 單程順遊中轉・可玩1天]",
            "kind": "single_stopover",
            "direction_label": dir_lbl,
            "detail": stopover_detail,
            "city": display_city,
            "airport_code": code_up,
            "hours": hours,
            "time_window": time_window,
            "sightseeing_usable_hours": usable_hours,
            "metro_route": guide["metro_route"],
            "airline_policy": guide["hotel_note"],
            "lodging_advice": _recommended_overnight_lodging(hours, code_up, display_city),
            "other_leg_note": other_note,
        }

    if 6.0 <= hours < 12.0 and is_overnight:
        return {
            "tag": "[🌙 過夜轉機計畫]",
            "kind": "overnight",
            "direction_label": "",
            "detail": detail,
            "city": display_city,
            "airport_code": code_up,
            "hours": hours,
            "time_window": time_window,
            "sightseeing_usable_hours": None,
            "metro_route": guide["metro_route"],
            "airline_policy": _airline_free_hotel_policy(airlines or [], code_up),
            "lodging_advice": _recommended_overnight_lodging(hours, code_up, display_city),
            "other_leg_note": "",
        }

    return {
        "tag": f"[⏱️ 中長轉機 {hours:.1f}h]",
        "kind": "medium",
        "direction_label": "",
        "detail": detail,
        "city": display_city,
        "airport_code": code_up,
        "hours": hours,
        "time_window": time_window,
        "sightseeing_usable_hours": round(max(0.0, daytime_hours - 2.5), 1) if daytime_hours >= 4.5 else None,
        "metro_route": guide["metro_route"] if hours >= 6.0 else "",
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
                if isinstance(first_price, list) and len(first_price) > 1:
                    raw_price = first_price[1]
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

            options.append(
                FlightOption(
                    airlines=airlines,
                    stops=stops,
                    duration_minutes=duration_minutes,
                    total_price_twd=int(round(raw_price)),
                    per_person_price_twd=int(round(raw_price / max(1, priced_passengers))),
                    bucket=bucket,
                    layover=layover_info,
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
        self.session = build_google_flights_session()
        self._cache: dict[tuple[str, tuple[tuple[str, str, str], ...], int | None], FetchResult] = {}
        self.http_calls = 0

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
        if cache_key in self._cache:
            return self._cache[cache_key]

        adults = int(self.defaults.get("adults", 1))
        children = int(self.defaults.get("children", 0))
        infants_in_seat = int(self.defaults.get("infants_in_seat", 0))
        priced_passengers = max(1, adults + children + infants_in_seat)

        params, booking_url = build_query_params(
            legs=legs,
            trip=trip,
            defaults=self.defaults,
            language=str(self.defaults.get("language", "zh-TW")),
            max_layover_minutes=self.max_layover_minutes,
            max_stops_override=eff_max_stops,
        )

        if self.http_calls > 0:
            time.sleep(REQUEST_DELAY_SECONDS)

        last_error = ""
        for attempt in range(2):
            self.http_calls += 1
            try:
                resp = self.session.get(
                    GOOGLE_FLIGHTS_SEARCH_URL,
                    params=params,
                    timeout=REQUEST_TIMEOUT_SECONDS,
                )
                resp.raise_for_status()
            except Exception as exc:
                last_error = f"{type(exc).__name__}: {exc}"
                if attempt == 0:
                    time.sleep(1.5)
                continue

            has_script, options = parse_flights_html(
                resp.text,
                priced_passengers=priced_passengers,
                max_stops=eff_max_stops,
                max_layover_minutes=self.max_layover_minutes,
            )
            if not has_script and attempt == 0:
                self.session = build_google_flights_session()
                time.sleep(1.0)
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
            self._cache[cache_key] = result
            return result

        result = FetchResult(
            status="NETWORK_ERROR",
            all_options=[],
            search_url=booking_url,
            booking_url=booking_url,
            note=f"網路連線失敗 ({last_error})",
        )
        self._cache[cache_key] = result
        return result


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
    選擇最具代表性之航班：
    - 必收最便宜的來回含稅裸票航班。
    - 若為大陸航線且有轉機，若另存在 < NT$20,000 硬上限內之不同轉機型態（如 [⚡ 順暢轉機] 或 [🌆 單程順遊中轉・可玩1天]），一併收錄方便比較。
    """
    if not all_options:
        return []
    cheapest = all_options[0]
    selected: list[FlightOption] = [cheapest]
    if not is_china:
        return selected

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
        if not opt.layover:
            continue
        if opt.per_person_price_twd >= hard_cap_twd:
            continue
        plan = build_layover_plan(
            layover_minutes=opt.layover.minutes,
            airport_code=opt.layover.airport_code,
            city=opt.layover.city,
            start_dt=opt.layover.start_dt,
            end_dt=opt.layover.end_dt,
            airlines=opt.airlines,
        )
        if plan["kind"] in ("smooth", "single_stopover") and plan["kind"] not in seen_kinds:
            selected.append(opt)
            seen_kinds.add(plan["kind"])
    return selected


def pick_best_date_pair_result(
    pair_results: list[tuple[dict[str, str], FetchResult]],
) -> tuple[dict[str, str], FetchResult]:
    """
    在多組切入日（例如 3–5 天快閃的「週五去週一回」與「週六去週二回」）之間，
    挑出純來回含稅裸票價最低的一組；同價者優先直飛／轉機少／時長短。
    """
    open_candidates: list[tuple[tuple[int, int, int], dict[str, str], FetchResult]] = []
    for pair_cfg, res in pair_results:
        if res.status == "OPEN" and res.best_flight is not None:
            bf = res.best_flight
            rank_key = (
                bf.per_person_price_twd,
                bf.stops,
                bf.duration_minutes if bf.duration_minutes is not None else 99999,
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
    min_h: float = 12.0,
    max_h: float = 28.0,
) -> FlightOption | None:
    if not return_options:
        return None
    pref_set = set(preferred_airlines)
    candidates = [
        o
        for o in return_options
        if o.layover and min_h <= (o.layover.minutes / 60.0) <= max_h
    ]
    if not candidates:
        return None
    same = [o for o in candidates if pref_set.intersection(o.airlines)]
    pool = same or candidates
    pool.sort(key=lambda o: o.per_person_price_twd)
    return pool[0]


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
) -> dict[str, Any]:
    empty_plan = build_layover_plan(layover_minutes=None)
    mc = client.query(
        trip="multi-city",
        legs=[(depart_date, origin, entry_code), (return_date, exit_code, origin)],
        max_stops=max_stops,
    )
    if mc.status == "OPEN" and mc.best_flight is not None:
        bf = mc.best_flight
        lcc = is_lcc_airline(bf.airlines, lcc_keywords)
        lplan = (
            build_layover_plan(
                layover_minutes=bf.layover.minutes,
                airport_code=bf.layover.airport_code,
                city=bf.layover.city,
                start_dt=bf.layover.start_dt,
                end_dt=bf.layover.end_dt,
                airlines=bf.airlines,
            )
            if bf.layover
            else empty_plan
        )
        return {
            "status": "OPEN",
            "flight_price_twd": bf.per_person_price_twd,
            "airline": " / ".join(bf.airlines),
            "is_lcc": lcc,
            "stops": bf.stops,
            "flight_duration": format_duration(bf.duration_minutes),
            "booking_url": mc.booking_url,
            "outbound_booking_url": "",
            "return_booking_url": "",
            "price_source": "google_flights_multicity",
            "layover_plan": lplan,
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
        }

    ow_out = client.query(trip="one-way", legs=[(depart_date, origin, entry_code)], max_stops=max_stops)
    if ow_out.status != "OPEN" or ow_out.best_flight is None:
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
    if ow_back.status != "OPEN" or ow_back.best_flight is None:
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

    b_out = ow_out.best_flight
    b_back = ow_back.best_flight
    lcc_out = is_lcc_airline(b_out.airlines, lcc_keywords)
    lcc_back = is_lcc_airline(b_back.airlines, lcc_keywords)
    combined_airlines = list(dict.fromkeys([*b_out.airlines, *b_back.airlines]))
    max_leg_stops = max(b_out.stops, b_back.stops)
    dur_str = f"去{format_duration(b_out.duration_minutes)} / 回{format_duration(b_back.duration_minutes)}"
    lv = b_out.layover or b_back.layover
    lplan = (
        build_layover_plan(
            layover_minutes=lv.minutes,
            airport_code=lv.airport_code,
            city=lv.city,
            start_dt=lv.start_dt,
            end_dt=lv.end_dt,
            airlines=combined_airlines,
        )
        if lv
        else empty_plan
    )
    return {
        "status": "OPEN",
        "flight_price_twd": b_out.per_person_price_twd + b_back.per_person_price_twd,
        "airline": " + ".join(combined_airlines),
        "is_lcc": (lcc_out or lcc_back),
        "stops": max_leg_stops,
        "flight_duration": dur_str,
        "booking_url": mc.booking_url,
        "outbound_booking_url": ow_out.booking_url,
        "return_booking_url": ow_back.booking_url,
        "price_source": "oneway_sum",
        "layover_plan": lplan,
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


def generate_daily_digest(*, payload: dict[str, Any], digest_path: Path) -> None:
    meta = payload["meta"]
    summary = payload["summary"]
    items = payload["proposals"]
    health = payload.get("audit_health") or {}
    flash_deals = payload.get("new_flash_deals") or []

    sweet = [r for r in items if r["price_tier"] == "SWEET_SPOT"]
    acceptable = [r for r in items if r["price_tier"] == "ACCEPTABLE"]
    smart_timing = [r for r in items if r["price_tier"] == "SMART_TIMING"]
    not_open = [r for r in items if r["price_tier"] == "NOT_OPEN_YET"]

    lines: list[str] = []
    lines.append("# ✈️ 2027 七大生活圈 × 彈性天數 — 機票實價快報")
    lines.append("")
    lines.append(f"- **最後更新**：`{meta['updated_at']}`（基準：成人 1 位來回含稅裸票價 TWD）")
    if health.get("summary_text"):
        lines.append(f"- **自動對帳健康度**：{health['summary_text']}")
    lines.append(
        "- **純來回機票主價格分級（行李與當地交通獨立參考）**："
        "`< NT$15,000` = 🔥 `SWEET_SPOT` ｜ `NT$15,000~19,999` = `ACCEPTABLE` ｜ "
        "`>= NT$20,000` = `OVER_BUDGET`（自動隱藏；大陸 B 類轉 `SMART_TIMING` 智慧買點卡片）"
    )
    lines.append(
        f"- **本次統計**：🔥 甜蜜價 `{summary['sweet_spot_count']}` 筆 ｜ "
        f"✅ 可接受 `<2萬` `{summary['acceptable_count']}` 筆 ｜ "
        f"✨ 黃金 A進B出 `{summary['open_jaw_count']}` 筆 ｜ "
        f"⏳ 智慧買點 `{summary['smart_timing_count']}` 筆 ｜ "
        f"📅 待開賣 `{summary['not_open_count']}` 筆 ｜ "
        f"🚫 已隱藏 `>=2萬` `{summary['over_budget_hidden_count']}` 筆"
    )
    lines.append("")

    if flash_deals:
        lines.append("## 🚨 全新破盤甜蜜價警報（< NT$13,000）")
        lines.append("")
        for fd in flash_deals[:10]:
            lines.append(
                f"- **{fd['zone_icon']} {fd['zone_name']} `{fd['route']}`** ({fd['travel_dates_short']})："
                f"**NT${fd['flight_price_twd']:,}**｜{fd['airline']}｜{fd['baggage_label']}｜[訂票查價]({fd['booking_url']})"
            )
        lines.append("")

    lines.append("## 🔥 甜蜜價精選（成人 1 位來回含稅裸票 < NT$15,000，低價優先置頂）")
    lines.append("")
    if sweet:
        lines.append("| 生活圈 | 日期 | 出發/航線 | **純來回裸票** | 行李動態參考 | 當地交通參考 | 航司 / 轉機 |")
        lines.append("| --- | :---: | :---: | ---: | --- | --- | --- |")
        for r in sorted(sweet, key=lambda x: x["flight_price_twd"]):
            ref_txt = f"約 NT${r['local_transport_ref_twd']:,}" if r["local_transport_ref_twd"] > 0 else "NT$0"
            air_txt = r["airline"] + (f" {r['layover_tag']}" if r.get("layover_tag") else "")
            lines.append(
                f"| {r['zone_icon']} {r['zone_name']} | `{r['travel_dates_short']}` | `{r['route']}` | "
                f"**NT${r['flight_price_twd']:,}** | {r['baggage_label']} | {ref_txt} | {air_txt} |"
            )
    else:
        lines.append("> 本次尚無低於 NT$15,000 的甜蜜價方案。")
    lines.append("")

    lines.append("## ✅ 可接受票價（NT$15,000 ~ 19,999）")
    lines.append("")
    if acceptable:
        lines.append("| 生活圈 | 日期 | 航線 | **純來回裸票** | 行李動態參考 | 當地交通參考 | 航司 / 轉機 |")
        lines.append("| --- | :---: | :---: | ---: | --- | --- | --- |")
        for r in sorted(acceptable, key=lambda x: x["flight_price_twd"]):
            ref_txt = f"約 NT${r['local_transport_ref_twd']:,}" if r["local_transport_ref_twd"] > 0 else "NT$0"
            air_txt = r["airline"] + (f" {r['layover_tag']}" if r.get("layover_tag") else "")
            lines.append(
                f"| {r['zone_icon']} {r['zone_name']} | `{r['travel_dates_short']}` | `{r['route']}` | "
                f"**NT${r['flight_price_twd']:,}** | {r['baggage_label']} | {ref_txt} | {air_txt} |"
            )
    else:
        lines.append("> 本次無 15,000 ~ 19,999 區間方案。")
    lines.append("")

    if smart_timing:
        lines.append(f"## ⏳ 大陸內陸線智慧買點追蹤（共 {len(smart_timing)} 筆，建議出發前 45 天再搶）")
        lines.append("")
        for r in smart_timing[:12]:
            st = r.get("smart_timing") or {}
            lines.append(
                f"- {r['zone_icon']} `{r['route']}` ({r['travel_dates_short']})：建議搶票日 `{st.get('recommended_buy_date_label', '-')}`｜"
                f"預估合理區間 `{st.get('estimated_split_range', 'NT$11,000–15,000')}`（目前遠期全價參考 NT${st.get('remote_full_fare_twd', 0):,}）"
            )
        lines.append("")

    lines.append(f"## 📅 尚未開賣追蹤（共 {len(not_open)} 筆核心／檔期，詳見 index.html）")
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
    payload["summary"] = {
        "living_zone_count": len(payload.get("living_zones", [])),
        "sweet_spot_count": sum(1 for r in proposals if r.get("price_tier") == "SWEET_SPOT"),
        "acceptable_count": sum(1 for r in proposals if r.get("price_tier") == "ACCEPTABLE"),
        "open_jaw_count": sum(1 for r in proposals if r.get("proposal_type") == "open_jaw"),
        "single_stopover_count": sum(
            1 for r in proposals if (r.get("layover_plan") or {}).get("kind") == "single_stopover"
        ),
        "smart_timing_count": sum(1 for r in proposals if r.get("price_tier") == "SMART_TIMING"),
        "not_open_count": sum(1 for r in proposals if r.get("price_tier") == "NOT_OPEN_YET"),
        "over_budget_hidden_count": len(payload.get("over_budget_meta", [])),
        "short_trip_hub_filtered_count": len(payload.get("short_trip_hub_filtered", [])),
        "layover_rejected_count": int(payload.get("summary", {}).get("layover_rejected_count", 0)),
        "audit_pruned_count": len((payload.get("audit_health") or {}).get("intercepted_anomalies", [])),
    }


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
    rules = cfg.get("rules", {})
    tiers = cfg.get("duration_tiers", {})
    living_zones: dict[str, dict[str, Any]] = cfg.get("living_zones", {})
    windows: list[dict[str, Any]] = cfg.get("windows", [])

    origin = str(defaults.get("origin", "TPE"))
    sweet_spot_max = int(rules.get("sweet_spot_max_twd", 14999))
    flash_deal_alert_twd = int(rules.get("flash_deal_alert_twd", 13000))
    hard_cap_twd = int(rules.get("hard_cap_twd", 20000))
    audit_max_diff_twd = int(rules.get("audit_max_diff_twd", 500))
    tsa_premium_twd = int(rules.get("tsa_convenience_premium_twd", 1000))
    short_max_days = int(rules.get("short_trip_max_days", 4))
    short_max_hours = float(rules.get("short_trip_max_one_way_hub_transit_hours", 2.5))
    lcc_keywords: list[str] = list(rules.get("lcc_airlines", []))

    cny_blackout = rules.get("lunar_new_year_blackout", {"start": "2027-02-06", "end": "2027-02-10"})
    cn_blackout = rules.get("china_blackout", {"start": "2027-09-30", "end": "2027-10-07"})

    china_rules = rules.get("china_rules", {})
    china_origins: list[str] = list(china_rules.get("origins", ["TPE", "TSA"]))
    china_max_stops = int(china_rules.get("max_stops", 2))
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
    stopover_min_h = float(layover_rules.get("single_stopover_min_hours", 12.0))
    stopover_max_h = float(layover_rules.get("single_stopover_max_hours", 28.0))
    other_max_h = float(layover_rules.get("other_direction_max_hours", 6.0))
    transit_city_guides = rules.get("transit_city_guides", DEFAULT_TRANSIT_CITY_GUIDES)

    prev_min_prices = load_previous_min_prices(HISTORY_CSV_PATH)
    run_timestamp = format_cst_timestamp()
    print("=" * 84)
    print(f"2027 七大生活圈 × 彈性天數機票追蹤系統 ({run_timestamp})")
    print(
        f"查詢基準：成人 {defaults['adults']} 位來回含稅裸票 ｜ <NT${sweet_spot_max + 1:,} SWEET_SPOT ｜ "
        f"<NT${hard_cap_twd:,} ACCEPTABLE ｜ 行李與當地交通獨立列參考"
    )
    print("=" * 84)

    client = FlightQueryClient(defaults, max_layover_minutes=max_layover_minutes)
    csv_rows: list[dict[str, Any]] = []
    visible_proposals: list[dict[str, Any]] = []
    over_budget_hidden: list[dict[str, Any]] = []
    short_trip_hub_filtered: list[dict[str, Any]] = []
    layover_rejected: list[dict[str, Any]] = []
    network_error_count = 0
    total_attempts = 0

    for win in windows:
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
        date_pairs: list[dict[str, str]] = list(
            win.get("date_pairs")
            or [{"depart": depart_date, "return": return_date, "label": ""}]
        )
        days = int(win["days"])

        # 防呆：避開 2027 農曆春節初一至初五尖峰
        if dates_overlap(depart_date, return_date, cny_blackout["start"], cny_blackout["end"]):
            print(f"\n[跳過] {win_name} 與農曆春節尖峰 ({cny_blackout['start']}~{cny_blackout['end']}) 重疊。")
            continue

        travel_dates_short = format_date_range_with_weekday(depart_date, return_date)
        pair_hint = "｜雙切入日(週五去/週六去)" if len(date_pairs) > 1 else ""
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

            if is_china and dates_overlap(depart_date, return_date, cn_blackout["start"], cn_blackout["end"]):
                print(f"  [跳過] {zone_name} 與中國十一連假 ({cn_blackout['start']}~{cn_blackout['end']}) 重疊。")
                continue

            print(f"  [{zone_icon} {zone_name}] ({radius_note})")

            airports_to_query: list[dict[str, Any]] = list(zone.get("core_airports", []))
            if tier_key == "small_3_5":
                for p_ap in zone.get("peripheral_airports", []):
                    ow_h = float(p_ap.get("one_way_transit_hours", 0.5))
                    if ow_h <= short_max_hours and p_ap["code"] in {"HIJ", "TAK", "CKG"}:
                        airports_to_query.append(p_ap)
            else:
                airports_to_query.extend(zone.get("peripheral_airports", []))

            for h_ap in zone.get("hub_airports", []):
                ow_h = float(h_ap.get("one_way_transit_hours", 99.0))
                if should_reject_short_trip_hub(
                    days=days,
                    one_way_transit_hours=ow_h,
                    max_days=short_max_days,
                    max_hours=short_max_hours,
                ):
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
                best_class_b_over_cap: dict[str, Any] | None = None
                first_unopen_pair = date_pairs[0]
                first_unopen_url = ""
                first_unopen_origin = ap_origins[0]

                for dep_origin in ap_origins:
                    origin_badge = "[TSA 松山出發]" if dep_origin == "TSA" else "[TPE 桃園出發]"
                    pair_results: list[tuple[dict[str, str], FetchResult]] = []
                    for dp in date_pairs:
                        total_attempts += 1
                        r_dp = client.query(
                            trip="round-trip",
                            legs=[(str(dp["depart"]), dep_origin, code), (str(dp["return"]), code, dep_origin)],
                            max_stops=zone_max_stops,
                        )
                        if r_dp.status == "NETWORK_ERROR":
                            network_error_count += 1
                        pair_results.append((dp, r_dp))

                    chosen_pair, res = pick_best_date_pair_result(pair_results)
                    if not first_unopen_url:
                        first_unopen_pair = chosen_pair
                        first_unopen_url = res.booking_url
                        first_unopen_origin = dep_origin

                    if res.status != "OPEN" or res.best_flight is None:
                        continue

                    ap_any_open = True
                    open_airports_in_zone.add(code)
                    use_depart = str(chosen_pair["depart"])
                    use_return = str(chosen_pair["return"])
                    use_travel_dates = f"{use_depart} ~ {use_return}"
                    use_travel_dates_short = format_date_range_with_weekday(use_depart, use_return)
                    entry_pattern_label = str(chosen_pair.get("label", ""))

                    rep_opts = select_representative_options(
                        res.all_options or [res.best_flight],
                        is_china=is_china,
                        hard_cap_twd=hard_cap_twd,
                    )
                    ret_ow_options: list[FlightOption] | None = None
                    emitted_return_stopover = False

                    for opt_idx, bf in enumerate(rep_opts):
                        lcc = is_lcc_airline(bf.airlines, lcc_keywords)
                        bag_ref = estimate_baggage_reference(
                            is_lcc=lcc,
                            days=days,
                            depart_date=use_depart,
                            tier=tier_key,
                        )
                        bare_fare = bf.per_person_price_twd
                        price_tier = classify_airfare_tier(
                            bare_fare,
                            sweet_spot_max_twd=sweet_spot_max,
                            hard_cap_twd=hard_cap_twd,
                        )

                        # 大陸 B 類兩段式內陸線若遠期全價 >= NT$20,000 -> 收集最低遠期參考價，改轉智慧買點卡片
                        if is_class_b_inland and price_tier == "OVER_BUDGET":
                            if best_class_b_over_cap is None or bare_fare < best_class_b_over_cap["remote_price_twd"]:
                                best_class_b_over_cap = {
                                    "origin": dep_origin,
                                    "origin_badge": origin_badge,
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
                        out_lv_h = round(bf.layover.minutes / 60.0, 1) if (bf.stops >= 1 and bf.layover) else 0.0
                        direction_label = ""
                        other_leg_h: float | None = None

                        if bf.stops >= 1 and bf.layover is not None and out_lv_h >= stopover_min_h:
                            if ret_ow_options is None:
                                ret_res = client.query(
                                    trip="one-way",
                                    legs=[(use_return, code, dep_origin)],
                                    max_stops=zone_max_stops,
                                )
                                ret_ow_options = ret_res.all_options or []
                            min_ret_h = _min_return_layover_hours(ret_ow_options, bf.airlines)
                            if min_ret_h is not None:
                                verdict, dir_lbl, v_reason = evaluate_roundtrip_layover_combo(
                                    out_lv_h,
                                    min_ret_h,
                                    long_min_hours=stopover_min_h,
                                    long_max_hours=stopover_max_h,
                                    other_max_hours=other_max_h,
                                )
                                if verdict.startswith("REJECT"):
                                    layover_rejected.append(
                                        {
                                            "zone_id": zone_id,
                                            "tier": tier_key,
                                            "month_key": month_key,
                                            "window": win_name,
                                            "route": f"{dep_origin}-{code}",
                                            "reason": v_reason,
                                        }
                                    )
                                    continue
                                direction_label = dir_lbl or "去程順遊"
                                other_leg_h = min_ret_h
                            else:
                                direction_label = "去程順遊"

                        lplan = (
                            build_layover_plan(
                                layover_minutes=bf.layover.minutes,
                                airport_code=bf.layover.airport_code,
                                city=bf.layover.city,
                                start_dt=bf.layover.start_dt,
                                end_dt=bf.layover.end_dt,
                                airlines=bf.airlines,
                                direction_label=direction_label,
                                other_leg_hours=other_leg_h,
                                guides_cfg=transit_city_guides,
                            )
                            if (bf.stops >= 1 and bf.layover is not None)
                            else build_layover_plan(layover_minutes=None)
                        )
                        role_label = {"core": "直飛核心", "peripheral": "周邊直飛", "hub": "長線樞紐"}.get(role, "直飛")
                        suffix = f"・{lplan['tag']}" if (opt_idx > 0 and lplan["tag"]) else ""
                        # 僅當 opt_idx > 0 的次選 [⚡ 順暢轉機] (<=4.5h) 卡片（例如最便宜的 12h+ 航班已被單程鐵律淘汰或另列），
                        # 才僅對「去程」收緊 max_layover_minutes=270（回程維持 1680 避免誤濾回程低價班次），
                        # 確保點擊訂票按鈕第一眼即呈現該順暢轉機航班與完全一致之票價；opt_idx == 0 一律保留原查詢 booking_url。
                        card_booking_url = res.booking_url
                        if opt_idx > 0 and bf.stops >= 1 and lplan.get("kind") == "smooth":
                            _, smooth_url = build_query_params(
                                legs=[(use_depart, dep_origin, code), (use_return, code, dep_origin)],
                                trip="round-trip",
                                defaults=defaults,
                                language=str(defaults.get("language", "zh-TW")),
                                max_layover_minutes=max_layover_minutes,
                                max_stops_override=zone_max_stops,
                                per_leg_max_layover=[270, max_layover_minutes],
                            )
                            card_booking_url = smooth_url
                        item = {
                            "timestamp": run_timestamp,
                            "window_id": win_id,
                            "window": win_name,
                            "month_key": month_key,
                            "month_label": month_label,
                            "entry_pattern_label": entry_pattern_label,
                            "origin_airport": dep_origin,
                            "origin_badge": origin_badge,
                            "tsa_advantage_note": "",
                            "tsa_diff_vs_tpe_twd": None,
                            "tier": tier_key,
                            "tier_label": tier_label,
                            "days": days,
                            "leave_hint": win.get("leave_hint", ""),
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
                            "proposal_title": f"{origin_badge} {role_label}：{ap['name']} ({code}){suffix}",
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
                            "stops": bf.stops,
                            "flight_duration": format_duration(bf.duration_minutes),
                            "layover_tag": lplan["tag"],
                            "layover_detail": lplan["detail"],
                            "layover_plan": lplan,
                            "flight_price_twd": bare_fare,
                            "main_price_twd": bare_fare,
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
                            ap_any_under_cap = True
                            visible_proposals.append(item)
                            badge = "🔥SWEET" if price_tier == "SWEET_SPOT" else "✅ACC"
                            tag_s = f" | {lplan['tag']}" if lplan["tag"] else ""
                            print(
                                f"    {dep_origin}-{code} ({ap['name']}) {use_travel_dates_short}: {badge} NT${bare_fare:,} "
                                f"| {bag_ref['label']} | {item['airline']}{tag_s}"
                            )
                        else:
                            over_budget_hidden.append(item)
                            print(
                                f"    🚫 {dep_origin}-{code} ({ap['name']}): OVER_BUDGET NT${bare_fare:,} (>= NT${hard_cap_twd:,} 已隱藏)"
                            )

                        # 大陸航線去程順暢 (<= 6h) 且在預算內，檢查回程是否有 12~28h「回程順遊（最推薦）」
                        if is_china and visible and out_lv_h <= other_max_h and not emitted_return_stopover:
                            if ret_ow_options is None:
                                ret_res = client.query(
                                    trip="one-way",
                                    legs=[(use_return, code, dep_origin)],
                                    max_stops=zone_max_stops,
                                )
                                ret_ow_options = ret_res.all_options or []
                            ret_stop_opt = _find_return_long_stopover(
                                ret_ow_options, bf.airlines, min_h=stopover_min_h, max_h=stopover_max_h
                            )
                            if ret_stop_opt is not None and ret_stop_opt.layover is not None:
                                ret_lv_h = round(ret_stop_opt.layover.minutes / 60.0, 1)
                                verdict, dir_lbl, _ = evaluate_roundtrip_layover_combo(
                                    out_lv_h,
                                    ret_lv_h,
                                    long_min_hours=stopover_min_h,
                                    long_max_hours=stopover_max_h,
                                    other_max_hours=other_max_h,
                                )
                                same_carrier = bool(set(bf.airlines).intersection(ret_stop_opt.airlines))
                                if verdict == "SINGLE_STOPOVER_OK" and same_carrier:
                                    emitted_return_stopover = True
                                    ret_plan = build_layover_plan(
                                        layover_minutes=ret_stop_opt.layover.minutes,
                                        airport_code=ret_stop_opt.layover.airport_code,
                                        city=ret_stop_opt.layover.city,
                                        start_dt=ret_stop_opt.layover.start_dt,
                                        end_dt=ret_stop_opt.layover.end_dt,
                                        airlines=ret_stop_opt.airlines,
                                        direction_label=dir_lbl or "回程順遊（最推薦）",
                                        other_leg_hours=out_lv_h,
                                        guides_cfg=transit_city_guides,
                                    )
                                    ret_item = {
                                        **item,
                                        "proposal_title": f"{origin_badge} {role_label}：{ap['name']} ({code})・回程順遊",
                                        "layover_tag": ret_plan["tag"],
                                        "layover_detail": ret_plan["detail"],
                                        "layover_plan": ret_plan,
                                        "booking_url": res.booking_url,
                                        "search_url": res.booking_url,
                                    }
                                    csv_rows.append(ret_item)
                                    visible_proposals.append(ret_item)

                # 大陸 B 類內陸線若遠期全價 >= 2萬 且無 <2萬方案 -> 發出「智慧買點卡片」
                if is_class_b_inland and (not ap_any_under_cap) and best_class_b_over_cap is not None:
                    binfo = best_class_b_over_cap
                    buy_iso, buy_lbl = compute_smart_buy_date(binfo["depart_date"], lead_days=smart_lead_days)
                    role_label = {"core": "內陸核心", "peripheral": "內陸周邊", "hub": "長線延伸"}.get(role, "內陸線")
                    smart_item = {
                        "timestamp": run_timestamp,
                        "window_id": win_id,
                        "window": win_name,
                        "month_key": month_key,
                        "month_label": month_label,
                        "entry_pattern_label": binfo["entry_pattern_label"],
                        "origin_airport": binfo["origin"],
                        "origin_badge": binfo["origin_badge"],
                        "tsa_advantage_note": "",
                        "tsa_diff_vs_tpe_twd": None,
                        "tier": tier_key,
                        "tier_label": tier_label,
                        "days": days,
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

                if not ap_any_open:
                    if role == "core" and not zone_core_not_open_recorded:
                        zone_core_not_open_recorded = True
                        use_depart = str(first_unopen_pair["depart"])
                        use_return = str(first_unopen_pair["return"])
                        use_travel_dates = f"{use_depart} ~ {use_return}"
                        use_travel_dates_short = format_date_range_with_weekday(use_depart, use_return)
                        entry_pattern_label = str(first_unopen_pair.get("label", ""))
                        o_badge = "[TSA 松山出發]" if first_unopen_origin == "TSA" else "[TPE 桃園出發]"
                        smart_info = None
                        if is_class_b_inland:
                            buy_iso, buy_lbl = compute_smart_buy_date(use_depart, lead_days=smart_lead_days)
                            smart_info = {
                                "is_smart_timing": True,
                                "status_label": smart_status_label,
                                "lead_days": smart_lead_days,
                                "recommended_buy_date": buy_iso,
                                "recommended_buy_date_label": buy_lbl,
                                "estimated_split_range": smart_est_range,
                                "remote_full_fare_twd": None,
                                "remote_full_fare_airline": "",
                                "remote_full_fare_note": "遠期聯程尚未釋票，建議於出發前 45 天起追蹤內陸段 3~4 折艙位。",
                            }
                        item = {
                            "timestamp": run_timestamp,
                            "window_id": win_id,
                            "window": win_name,
                            "month_key": month_key,
                            "month_label": month_label,
                            "entry_pattern_label": entry_pattern_label,
                            "origin_airport": first_unopen_origin,
                            "origin_badge": o_badge,
                            "tsa_advantage_note": "",
                            "tsa_diff_vs_tpe_twd": None,
                            "tier": tier_key,
                            "tier_label": tier_label,
                            "days": days,
                            "leave_hint": win.get("leave_hint", ""),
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
                            "proposal_title": f"{o_badge} 直飛核心：{ap['name']} ({code})",
                            "route": f"{first_unopen_origin}-{code}",
                            "entry_airport": code,
                            "exit_airport": code,
                            "one_way_transit_hours": ow_h,
                            "status": "NOT_OPEN_YET",
                            "price_tier": "NOT_OPEN_YET",
                            "price_source": "google_flights_roundtrip",
                            "visible_default": True,
                            "airline": "",
                            "is_lcc": False,
                            "stops": "",
                            "flight_duration": "-",
                            "layover_tag": "",
                            "layover_detail": "",
                            "layover_plan": build_layover_plan(layover_minutes=None),
                            "flight_price_twd": None,
                            "main_price_twd": None,
                            "baggage_estimate_twd": 0,
                            "baggage_label": "待開賣後依航司與季節動態標註",
                            "local_transport_ref_twd": ref_twd,
                            "local_transport_ref_label": ref_label,
                            "china_fare_tip": china_fare_tip if is_china else "",
                            "smart_timing": smart_info,
                            "route_highlights": ap.get("note", ""),
                            "booking_url": first_unopen_url,
                            "search_url": first_unopen_url,
                            "outbound_booking_url": "",
                            "return_booking_url": "",
                        }
                        csv_rows.append(item)
                        visible_proposals.append(item)
                        print(f"    📅 {first_unopen_origin}-{code} ({ap['name']}): NOT_OPEN_YET (保留追蹤)")

            # 5–9天深度多點 & 9–14天大縱走：查詢 ✨ 黃金 A進B出
            if allow_open_jaw:
                for loop in zone.get("open_jaw_routes", []):
                    if tier_key not in loop.get("tiers", []):
                        continue
                    entry_c = loop["entry"]
                    exit_c = loop["exit"]
                    ref_twd = int(loop.get("local_transport_ref_twd", 0))
                    ref_label = str(loop.get("local_transport_ref_label", ""))
                    total_attempts += 1

                    allow_ow = bool(
                        (entry_c in open_airports_in_zone)
                        or (exit_c in open_airports_in_zone)
                        or (entry_c in {"KIX", "TYO", "NGO", "CTS", "HKD", "OKJ", "YGJ"})
                    )
                    oj = evaluate_open_jaw(
                        client=client,
                        origin=origin,
                        entry_code=entry_c,
                        exit_code=exit_c,
                        depart_date=depart_date,
                        return_date=return_date,
                        lcc_keywords=lcc_keywords,
                        allow_oneway_fallback=allow_ow,
                        max_stops=zone_max_stops,
                    )
                    if oj["status"] == "NETWORK_ERROR":
                        network_error_count += 1
                    if oj["status"] != "OPEN" or oj["flight_price_twd"] is None:
                        continue

                    bare_fare = int(oj["flight_price_twd"])
                    bag_ref = estimate_baggage_reference(
                        is_lcc=bool(oj["is_lcc"]),
                        days=days,
                        depart_date=depart_date,
                        tier=tier_key,
                    )
                    price_tier = classify_airfare_tier(
                        bare_fare,
                        sweet_spot_max_twd=sweet_spot_max,
                        hard_cap_twd=hard_cap_twd,
                    )
                    visible = price_tier != "OVER_BUDGET"
                    lplan = oj["layover_plan"]
                    loop_item = {
                        "timestamp": run_timestamp,
                        "window_id": win_id,
                        "window": win_name,
                        "month_key": month_key,
                        "month_label": month_label,
                        "entry_pattern_label": "",
                        "origin_airport": origin,
                        "origin_badge": "[TPE 桃園出發]",
                        "tsa_advantage_note": "",
                        "tsa_diff_vs_tpe_twd": None,
                        "tier": tier_key,
                        "tier_label": tier_label,
                        "days": days,
                        "leave_hint": win.get("leave_hint", ""),
                        "depart_date": depart_date,
                        "return_date": return_date,
                        "travel_dates": f"{depart_date} ~ {return_date}",
                        "travel_dates_short": travel_dates_short,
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
                    }
                    csv_rows.append(loop_item)
                    if visible:
                        visible_proposals.append(loop_item)
                        badge = "🔥SWEET" if price_tier == "SWEET_SPOT" else "✅ACC"
                        print(
                            f"    ✨ A進B出 {entry_c}/{exit_c}: {badge} NT${bare_fare:,} | {bag_ref['label']} | {oj['airline']}"
                        )
                    else:
                        over_budget_hidden.append(loop_item)

    if total_attempts > 0 and network_error_count == total_attempts:
        print("\n[錯誤] 所有網路連線皆失敗，未覆寫紀錄檔。", file=sys.stderr)
        return 1

    # 套用「松山出發省去桃園交通與提早報到時間，實際更划算」自動比價附註
    apply_tsa_advantage_notes(visible_proposals, premium_threshold_twd=tsa_premium_twd)

    # 偵測全新破盤甜蜜價 (< NT$13,000) 供非 08:00 班次防吵快報使用
    new_flash_deals: list[dict[str, Any]] = []
    for r in visible_proposals:
        if r.get("status") != "OPEN" or r.get("flight_price_twd") is None:
            continue
        price = int(r["flight_price_twd"])
        if price >= flash_deal_alert_twd:
            continue
        key = (str(r["window_id"]), str(r["route"]), str(r["depart_date"]), str(r["return_date"]))
        prev_price = prev_min_prices.get(key)
        if prev_price is None or price < prev_price - 200:
            new_flash_deals.append(
                {
                    "zone_id": r["zone_id"],
                    "zone_name": r["zone_name"],
                    "zone_icon": r["zone_icon"],
                    "route": r["route"],
                    "travel_dates_short": r["travel_dates_short"],
                    "flight_price_twd": price,
                    "previous_min_twd": prev_price,
                    "airline": r["airline"],
                    "baggage_label": r["baggage_label"],
                    "booking_url": r["booking_url"],
                }
            )
    new_flash_deals.sort(key=lambda x: x["flight_price_twd"])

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
            "sweet_spot_max_twd": sweet_spot_max,
            "flash_deal_alert_twd": flash_deal_alert_twd,
            "hard_cap_twd": hard_cap_twd,
            "audit_max_diff_twd": audit_max_diff_twd,
            "short_trip_max_days": short_max_days,
            "short_trip_max_one_way_hub_transit_hours": short_max_hours,
            "lunar_new_year_blackout": cny_blackout,
            "china_blackout": cn_blackout,
            "http_calls_made": client.http_calls,
        },
        "audit_health": {
            "last_fetch_cst": run_timestamp,
            "last_audit_cst": None,
            "status": "PENDING_AUDIT",
            "summary_text": f"抓價完成 ({run_timestamp})，等待執行 validate_rules.py --audit-urls 實價對帳",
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
    print("\n" + "=" * 84)
    print(f"完成！實際發出 {client.http_calls} 次 HTTP 查詢（已去重快取）")
    print(
        f"- 畫面顯示：🔥 甜蜜價 {s['sweet_spot_count']} 筆 ｜ ✅ 可接受 {s['acceptable_count']} 筆 ｜ "
        f"✨ 黃金 A進B出 {s['open_jaw_count']} 筆 ｜ ⏳ 智慧買點 {s['smart_timing_count']} 筆 ｜ 📅 待開賣 {s['not_open_count']} 筆"
    )
    print(
        f"- 全新破盤甜蜜價 (<NT${flash_deal_alert_twd:,})：{len(new_flash_deals)} 筆 ｜ "
        f"🚫 >=NT${hard_cap_twd:,} 隱藏 {s['over_budget_hidden_count']} 筆 ｜ "
        f"⏱️ <=4天 >{short_max_hours}h 跳板淘汰 {s['short_trip_hub_filtered_count']} 筆"
    )
    print("=" * 84)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
