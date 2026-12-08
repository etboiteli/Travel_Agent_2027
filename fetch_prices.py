"""
2027 六大生活圈 × 彈性天數機票追蹤引擎 (fetch_prices.py)
規則唯一基準詳見 SPEC.md：
1. 純機票分級（只算「機票＋託運行李」，不把當地 JR/高鐵算進機票上限）：
   - < NT$15,000 -> SWEET_SPOT (🔥 甜蜜價 <1.5萬，優先置頂)
   - NT$15,000 ~ 19,999 -> ACCEPTABLE (正常顯示)
   - >= NT$20,000 -> OVER_BUDGET (預設畫面隱藏不顯示)
   - 尚未開賣 -> NOT_OPEN_YET (保留顯示方便追蹤開賣)
2. 當地交通費獨立列為「參考資訊」（不卡機票上限）。
3. 中轉與過夜轉機計畫明確化：
   - <= 4.5h -> [⚡ 順暢轉機]
   - 13~24h（含白天）-> [🌆 順遊中轉城]（列中轉城與可出境順遊時數）
   - 6~12h（跨深夜/凌晨）-> [🌙 過夜轉機計畫]（列時段、航司免費住宿條件、建議過夜方案）
4. 六大生活圈全支援 3–5天 / 5–9天 / 9–14天 與 ✨ 黃金 A進B出；
   僅在 <= 4 天時過濾掉單程地面接駁 > 2.5 小時的遠端跳板。
"""

from __future__ import annotations

import csv
import importlib.util
import json
import re
import sys
import time
from base64 import b64encode
from dataclasses import dataclass
from datetime import date, datetime, timedelta
from pathlib import Path
from typing import Any

import requests
import yaml
from selectolax.lexbor import LexborHTMLParser

try:
    import pandas as pd  # type: ignore

    HAS_PANDAS = True
except ImportError:
    pd = None
    HAS_PANDAS = False

try:
    import fast_flights  # type: ignore

    HAS_NATIVE_FAST_FLIGHTS = True
except ImportError:
    fast_flights = None
    HAS_NATIVE_FAST_FLIGHTS = False


BASE_DIR = Path(__file__).resolve().parent
NETWORK_CONFIG_PATH = BASE_DIR / "travel_network.yaml"
HISTORY_CSV_PATH = BASE_DIR / "flight_history.csv"
DIGEST_MD_PATH = BASE_DIR / "daily_digest.md"
DASHBOARD_JSON_PATH = BASE_DIR / "dashboard_data.json"
INDEX_HTML_PATH = BASE_DIR / "index.html"

GOOGLE_FLIGHTS_URL = "https://www.google.com/travel/flights"
REQUEST_DELAY_SECONDS = 0.35
REQUEST_TIMEOUT_SECONDS = 25

CSV_COLUMNS = [
    "timestamp",
    "window_id",
    "window",
    "tier",
    "days",
    "zone_id",
    "zone_name",
    "proposal_type",
    "airport_role",
    "route",
    "entry_airport",
    "exit_airport",
    "travel_dates",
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
    "baggage_fee_twd",
    "airfare_with_baggage_twd",
    "local_transport_ref_twd",
    "local_transport_ref_label",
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
    note: str = ""


_PB_MODULE: Any = None


def _load_fast_flights_pb() -> Any:
    global _PB_MODULE
    if _PB_MODULE is not None:
        return _PB_MODULE
    spec = importlib.util.find_spec("fast_flights")
    if spec is None or not spec.origin:
        raise RuntimeError("找不到 fast-flights 套件，請先執行 python -m pip install fast-flights")
    pb_path = Path(spec.origin).parent / "pb" / "flights_pb2.py"
    pb_spec = importlib.util.spec_from_file_location("_ff_flights_pb2", pb_path)
    if pb_spec is None or pb_spec.loader is None:
        raise RuntimeError(f"無法載入 fast-flights protobuf 模組：{pb_path}")
    pb_mod = importlib.util.module_from_spec(pb_spec)
    pb_spec.loader.exec_module(pb_mod)
    _PB_MODULE = pb_mod
    return pb_mod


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
    airfare_with_baggage_twd: int | None,
    *,
    sweet_spot_max_twd: int = 14999,
    hard_cap_twd: int = 20000,
) -> str:
    """
    純機票（含託運行李，不含當地交通費）分級規則：
    - None -> NOT_OPEN_YET
    - < 15,000 -> SWEET_SPOT
    - 15,000 ~ 19,999 -> ACCEPTABLE
    - >= 20,000 -> OVER_BUDGET
    """
    if airfare_with_baggage_twd is None:
        return "NOT_OPEN_YET"
    if airfare_with_baggage_twd <= sweet_spot_max_twd:
        return "SWEET_SPOT"
    if airfare_with_baggage_twd < hard_cap_twd:
        return "ACCEPTABLE"
    return "OVER_BUDGET"


def compute_baggage_fee(
    *,
    days: int,
    is_lcc: bool,
    short_trip_max_days: int = 4,
    lcc_roundtrip_baggage_twd: int = 2600,
) -> int:
    """天數與行李規則：<= 4 天廉航裸票 NT$0；>= 5 天廉航加 NT$2,600；傳統航空 NT$0。"""
    if days <= short_trip_max_days:
        return 0
    return lcc_roundtrip_baggage_twd if is_lcc else 0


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
        "hotel_note": "南航隔夜中轉住宿申請提醒：國際轉國內聯程符合艙等與時數，開票後務必透過南航 App／官網／客服提前預約免費中轉酒店（含接駁）。",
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
    - 任一趟 > 28h -> REJECT_OVER_28H（嚴格排除無效滯留票）
    - 去回兩趟都 > 12h -> REJECT_BOTH_LONG（單程限定鐵律，直接淘汰）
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
    """
    中轉與過夜／單程順遊轉機計畫分類（SPEC.md 第 4 節）：
    - <= 4.5h -> [⚡ 順暢轉機]
    - 單程 12~28h（通過單程限定鐵律）-> [🌆 單程順遊中轉・可玩1天]（含去程順遊/回程順遊、45分地鐵動線與住宿提醒）
    - 6~12h（跨深夜／凌晨）-> [🌙 過夜轉機計畫]（含時段、航司免費住宿提醒、建議過夜方案）
    """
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

    # 1. <= 4.5 小時 -> [⚡ 順暢轉機]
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

    # 2. 單程 12~28 小時 -> [🌆 單程順遊中轉・可玩1天]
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

    # 3. 6~12 小時（跨深夜／凌晨）-> [🌙 過夜轉機計畫]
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

    # 4. 其他日間中長轉機（如 4.6~6h 或純白天 6~11.9h）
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


def build_query_params(
    *,
    legs: list[tuple[str, str, str]],
    trip: str,
    defaults: dict[str, Any],
    language: str = "zh-TW",
    max_layover_minutes: int | None = 1680,
    max_stops_override: int | None = None,
) -> tuple[dict[str, str], str]:
    adults = int(defaults.get("adults", 2))
    children = int(defaults.get("children", 0))
    infants_in_seat = int(defaults.get("infants_in_seat", 0))
    infants_on_lap = int(defaults.get("infants_on_lap", 0))
    seat = str(defaults.get("seat", "economy"))
    max_stops = max_stops_override if max_stops_override is not None else defaults.get("max_stops", 1)
    if max_stops is not None:
        max_stops = int(max_stops)
    currency = str(defaults.get("currency", "TWD"))

    if HAS_NATIVE_FAST_FLIGHTS:
        q = fast_flights.create_query(
            flights=[
                fast_flights.FlightQuery(
                    date=d,
                    from_airport=o,
                    to_airport=t,
                    max_stops=max_stops,
                    max_layover_minutes=max_layover_minutes,
                )
                for d, o, t in legs
            ],
            seat=seat,
            trip=trip,
            passengers=fast_flights.Passengers(
                adults=adults,
                children=children,
                infants_in_seat=infants_in_seat,
                infants_on_lap=infants_on_lap,
            ),
            language=language,
            currency=currency,
            max_stops=max_stops,
        )
        return q.params(), q.url()

    pb = _load_fast_flights_pb()
    seat_lookup = {
        "economy": pb.Seat.ECONOMY,
        "premium-economy": pb.Seat.PREMIUM_ECONOMY,
        "business": pb.Seat.BUSINESS,
        "first": pb.Seat.FIRST,
    }
    trip_lookup = {
        "round-trip": pb.Trip.ROUND_TRIP,
        "one-way": pb.Trip.ONE_WAY,
        "multi-city": pb.Trip.MULTI_CITY,
    }
    passengers = [
        *(pb.Passenger.ADULT for _ in range(adults)),
        *(pb.Passenger.CHILD for _ in range(children)),
        *(pb.Passenger.INFANT_IN_SEAT for _ in range(infants_in_seat)),
        *(pb.Passenger.INFANT_ON_LAP for _ in range(infants_on_lap)),
    ]
    info = pb.Info(
        data=[
            pb.FlightData(
                date=d,
                from_airport=pb.Airport(airport=o),
                to_airport=pb.Airport(airport=t),
                max_stops=max_stops,
                max_layover_minutes=max_layover_minutes,
            )
            for d, o, t in legs
        ],
        seat=seat_lookup.get(seat, pb.Seat.ECONOMY),
        trip=trip_lookup.get(trip, pb.Trip.ROUND_TRIP),
        passengers=passengers,
    )
    tfs = b64encode(info.SerializeToString()).decode("utf-8")
    params = {"tfs": tfs, "hl": language, "curr": currency}
    url = f"https://www.google.com/travel/flights/search?tfs={tfs}&hl={language}&curr={currency}"
    return params, url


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
                        # 【24小時內過夜上限】嚴格排除任一轉機段超過 28 小時 (1680 分鐘) 的無效滯留票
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
                    # 2 次轉機時以最長轉機段作為主要中轉順遊／過夜判斷依據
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
    priced_passengers: int,
    max_stops: int | None,
    max_layover_minutes: int | None = 1680,
) -> tuple[bool, list[FlightOption]]:
    parser = LexborHTMLParser(html)
    script = parser.css_first(r"script.ds\:1")
    if script is None:
        return False, []
    js = script.text()
    if "data:" not in js:
        return False, []
    data_str = js.split("data:", 1)[1].rsplit(",", 1)[0].strip()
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


class FlightQueryClient:
    def __init__(self, defaults: dict[str, Any], *, max_layover_minutes: int = 1680) -> None:
        self.defaults = defaults
        self.max_layover_minutes = max_layover_minutes
        self.session = requests.Session()
        self.session.headers.update(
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
        self.session.cookies.set("SOCS", "CAESHAgBEhIaAB", domain=".google.com")
        self._cache: dict[tuple[str, tuple[tuple[str, str, str], ...], int | None], FetchResult] = {}
        self.http_calls = 0

    def query(
        self,
        *,
        trip: str,
        legs: list[tuple[str, str, str]],
        max_stops: int | None = None,
    ) -> FetchResult:
        eff_max_stops = max_stops if max_stops is not None else self.defaults.get("max_stops", 1)
        if eff_max_stops is not None:
            eff_max_stops = int(eff_max_stops)

        cache_key = (trip, tuple(legs), eff_max_stops)
        if cache_key in self._cache:
            return self._cache[cache_key]

        adults = int(self.defaults.get("adults", 2))
        children = int(self.defaults.get("children", 0))
        infants_in_seat = int(self.defaults.get("infants_in_seat", 0))
        priced_passengers = max(1, adults + children + infants_in_seat)

        params, search_url = build_query_params(
            legs=legs,
            trip=trip,
            defaults=self.defaults,
            language="zh-TW",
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
                    GOOGLE_FLIGHTS_URL,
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
                time.sleep(1.2)
                continue

            if not options:
                result = FetchResult(
                    status="NOT_OPEN_YET",
                    all_options=[],
                    search_url=search_url,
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
                    search_url=search_url,
                    note=f"共取得 {len(options)} 筆航班",
                )
            self._cache[cache_key] = result
            return result

        result = FetchResult(
            status="NETWORK_ERROR",
            all_options=[],
            search_url=search_url,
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
    days: int,
    short_max_days: int,
    lcc_keywords: list[str],
    lcc_rt_baggage: int,
    hard_cap_twd: int,
) -> list[FlightOption]:
    """
    選擇最具代表性之航班：
    - 必收最便宜的航班。
    - 若為大陸航線且有 1 次轉機，若另存在 < NT$20,000 硬上限內之不同轉機型態（如 [⚡ 順暢轉機] 或 [🌆 順遊中轉城]），一併收錄方便比較。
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
        lcc = is_lcc_airline(opt.airlines, lcc_keywords)
        bag = compute_baggage_fee(
            days=days,
            is_lcc=lcc,
            short_trip_max_days=short_max_days,
            lcc_roundtrip_baggage_twd=lcc_rt_baggage,
        )
        if opt.per_person_price_twd + bag >= hard_cap_twd:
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
    *,
    days: int,
    short_max_days: int = 4,
    lcc_keywords: list[str] | None = None,
    lcc_rt_baggage: int = 2600,
) -> tuple[dict[str, str], FetchResult]:
    """
    在多組切入日（例如 3–5 天輕旅行的「週五去～週一回」與「週六去～週二回」）之間，
    挑出純機票（含託運行李）最低價的一組；同價者優先直飛／轉機少／時長短。
    避免因廉航非每日飛航而在單一星期誤抓到超過 2 萬元的轉機票。
    """
    keywords = lcc_keywords or []
    open_candidates: list[tuple[tuple[int, int, int], dict[str, str], FetchResult]] = []
    for pair_cfg, res in pair_results:
        if res.status == "OPEN" and res.best_flight is not None:
            bf = res.best_flight
            lcc = is_lcc_airline(bf.airlines, keywords)
            bag = compute_baggage_fee(
                days=days,
                is_lcc=lcc,
                short_trip_max_days=short_max_days,
                lcc_roundtrip_baggage_twd=lcc_rt_baggage,
            )
            airfare = bf.per_person_price_twd + bag
            rank_key = (
                airfare,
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
    """從回程單程航班中取得最短可行轉機時數（優先比對同航司，無則取全體最短）。"""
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
    """尋找回程 12~28h 的單程順遊中轉航班（優先同航司）。"""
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
    days: int,
    short_max_days: int,
    lcc_keywords: list[str],
    lcc_rt_baggage: int,
    lcc_ow_baggage: int,
    allow_oneway_fallback: bool,
    max_stops: int | None = None,
) -> tuple[str, int | None, int, str, bool, int | str, str, str, dict[str, Any]]:
    empty_plan = build_layover_plan(layover_minutes=None)
    mc = client.query(
        trip="multi-city",
        legs=[(depart_date, origin, entry_code), (return_date, exit_code, origin)],
        max_stops=max_stops,
    )
    if mc.status == "OPEN" and mc.best_flight is not None:
        bf = mc.best_flight
        lcc = is_lcc_airline(bf.airlines, lcc_keywords)
        bag = compute_baggage_fee(
            days=days,
            is_lcc=lcc,
            short_trip_max_days=short_max_days,
            lcc_roundtrip_baggage_twd=lcc_rt_baggage,
        )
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
        return (
            "OPEN",
            bf.per_person_price_twd,
            bag,
            " / ".join(bf.airlines),
            lcc,
            bf.stops,
            format_duration(bf.duration_minutes),
            mc.search_url,
            lplan,
        )

    if not allow_oneway_fallback:
        return (mc.status, None, 0, "", False, "", "-", mc.search_url, empty_plan)

    ow_out = client.query(trip="one-way", legs=[(depart_date, origin, entry_code)], max_stops=max_stops)
    if ow_out.status != "OPEN" or ow_out.best_flight is None:
        return (ow_out.status, None, 0, "", False, "", "-", mc.search_url, empty_plan)

    ow_back = client.query(trip="one-way", legs=[(return_date, exit_code, origin)], max_stops=max_stops)
    if ow_back.status != "OPEN" or ow_back.best_flight is None:
        return (ow_back.status, None, 0, "", False, "", "-", mc.search_url, empty_plan)

    b_out = ow_out.best_flight
    b_back = ow_back.best_flight
    lcc_out = is_lcc_airline(b_out.airlines, lcc_keywords)
    lcc_back = is_lcc_airline(b_back.airlines, lcc_keywords)
    bag = 0
    if days > short_max_days:
        if lcc_out:
            bag += lcc_ow_baggage
        if lcc_back:
            bag += lcc_ow_baggage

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
    return (
        "OPEN",
        b_out.per_person_price_twd + b_back.per_person_price_twd,
        bag,
        " + ".join(combined_airlines),
        (lcc_out or lcc_back),
        max_leg_stops,
        dur_str,
        mc.search_url,
        lplan,
    )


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

    sweet = [r for r in items if r["price_tier"] == "SWEET_SPOT"]
    acceptable = [r for r in items if r["price_tier"] == "ACCEPTABLE"]
    not_open = [r for r in items if r["price_tier"] == "NOT_OPEN_YET"]

    lines: list[str] = []
    lines.append("# ✈️ 2027 六大生活圈 × 彈性天數 — 每日機票摘要")
    lines.append("")
    lines.append(f"- **最後更新**：`{meta['updated_at']}`")
    lines.append(
        "- **純機票分級（含託運行李，不含當地交通費）**："
        "`< NT$15,000` = 🔥 `SWEET_SPOT` ｜ `NT$15,000~19,999` = `ACCEPTABLE` ｜ "
        "`>= NT$20,000` = `OVER_BUDGET`（預設隱藏） ｜ `NOT_OPEN_YET`（保留追蹤）"
    )
    lines.append(
        f"- **本次統計**：🔥 甜蜜價 `{summary['sweet_spot_count']}` 筆 ｜ "
        f"✅ 可接受 `<2萬` `{summary['acceptable_count']}` 筆 ｜ "
        f"✨ 黃金 A進B出 `{summary['open_jaw_count']}` 筆 ｜ "
        f"⏳ 待開賣 `{summary['not_open_count']}` 筆 ｜ "
        f"🚫 已隱藏 `>=2萬` 機票 `{summary['over_budget_hidden_count']}` 筆 ｜ "
        f"⏱️ 輕旅行淘汰 `>2.5h` 跳板 `{summary['short_trip_hub_filtered_count']}` 筆"
    )
    lines.append("")

    lines.append("## 🔥 甜蜜價精選（純機票含行李 < NT$15,000，置頂顯示）")
    lines.append("")
    if sweet:
        lines.append("| 生活圈 | 時間窗 | 方案 | 航線 | **純機票(含行李)** | 當地交通參考（不計機票上限） | 航司 / 轉機標籤 |")
        lines.append("| --- | --- | :---: | :---: | ---: | --- | --- |")
        for r in sorted(sweet, key=lambda x: x["airfare_with_baggage_twd"]):
            ptype = "✨ 黃金A進B出" if r["proposal_type"] == "open_jaw" else ("長線樞紐" if r["airport_role"] == "hub" else "直飛核心/周邊")
            ref_txt = f"約 NT${r['local_transport_ref_twd']:,}｜{r['local_transport_ref_label']}" if r["local_transport_ref_twd"] > 0 else r["local_transport_ref_label"]
            air_txt = r["airline"] + (f" {r['layover_tag']}" if r.get("layover_tag") else "")
            lines.append(
                f"| {r['zone_icon']} {r['zone_name']} | {r['window']} | {ptype} | `{r['route']}` | "
                f"**NT${r['airfare_with_baggage_twd']:,}** (票{r['flight_price_twd']:,}+行{r['baggage_fee_twd']:,}) | "
                f"{ref_txt} | {air_txt} |"
            )
    else:
        lines.append("> 本次尚無低於 NT$15,000 的甜蜜價方案。")
    lines.append("")

    lines.append("## ✅ 可接受票價（NT$15,000 ~ 19,999）")
    lines.append("")
    if acceptable:
        lines.append("| 生活圈 | 時間窗 | 方案 | 航線 | **純機票(含行李)** | 當地交通參考 | 航司 / 轉機標籤 |")
        lines.append("| --- | --- | :---: | :---: | ---: | --- | --- |")
        for r in sorted(acceptable, key=lambda x: x["airfare_with_baggage_twd"]):
            ptype = "✨ 黃金A進B出" if r["proposal_type"] == "open_jaw" else ("長線樞紐" if r["airport_role"] == "hub" else "直飛核心/周邊")
            ref_txt = f"約 NT${r['local_transport_ref_twd']:,}" if r["local_transport_ref_twd"] > 0 else "NT$0"
            air_txt = r["airline"] + (f" {r['layover_tag']}" if r.get("layover_tag") else "")
            lines.append(
                f"| {r['zone_icon']} {r['zone_name']} | {r['window']} | {ptype} | `{r['route']}` | "
                f"**NT${r['airfare_with_baggage_twd']:,}** | {ref_txt} | {air_txt} |"
            )
    else:
        lines.append("> 本次無 15,000 ~ 19,999 區間方案。")
    lines.append("")

    lines.append(f"## ⏳ 尚未開賣追蹤（共 {len(not_open)} 筆核心／A進B出，詳見 index.html）")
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


def fetch_china_split_ticket_refs(
    *,
    client: FlightQueryClient,
    gateways: list[dict[str, str]],
    depart_date: str,
    return_date: str,
    days: int,
    short_max_days: int,
    lcc_keywords: list[str],
    lcc_rt_baggage: int,
    hard_cap_twd: int,
) -> list[dict[str, Any]]:
    """
    查詢台北 (TPE/TSA) ↔ 上海 (PVG/SHA) / 深圳 (SZX) / 成都 (TFU) 兩岸直飛底價（max_stops=0），
    供遠期聯程票 > NT$20,000 或未開賣時分開購票參考（結果由 FlightQueryClient 自動快取共用）。
    """
    refs: list[dict[str, Any]] = []
    for gw in gateways:
        gw_o = str(gw["origin"])
        gw_d = str(gw["destination"])
        gw_name = str(gw.get("name", f"{gw_o}↔{gw_d}直飛"))
        res = client.query(
            trip="round-trip",
            legs=[(depart_date, gw_o, gw_d), (return_date, gw_d, gw_o)],
            max_stops=0,
        )
        if res.status != "OPEN" or res.best_flight is None:
            continue
        bf = res.best_flight
        lcc = is_lcc_airline(bf.airlines, lcc_keywords)
        bag = compute_baggage_fee(
            days=days,
            is_lcc=lcc,
            short_trip_max_days=short_max_days,
            lcc_roundtrip_baggage_twd=lcc_rt_baggage,
        )
        airfare_total = bf.per_person_price_twd + bag
        if airfare_total >= hard_cap_twd:
            continue
        refs.append(
            {
                "origin": gw_o,
                "destination": gw_d,
                "route": f"{gw_o}-{gw_d}",
                "gateway_name": gw_name,
                "airline": " / ".join(bf.airlines),
                "is_lcc": lcc,
                "flight_price_twd": bf.per_person_price_twd,
                "baggage_fee_twd": bag,
                "airfare_with_baggage_twd": airfare_total,
                "flight_duration": format_duration(bf.duration_minutes),
                "search_url": res.search_url,
            }
        )
    refs.sort(key=lambda x: x["airfare_with_baggage_twd"])
    return refs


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
    rules = cfg.get("rules", {})
    tiers = cfg.get("duration_tiers", {})
    living_zones: dict[str, dict[str, Any]] = cfg.get("living_zones", {})
    windows: list[dict[str, Any]] = cfg.get("windows", [])

    origin = str(defaults.get("origin", "TPE"))
    sweet_spot_max = int(rules.get("sweet_spot_max_twd", 14999))
    hard_cap_twd = int(rules.get("hard_cap_twd", 20000))
    short_max_days = int(rules.get("short_trip_max_days", 4))
    short_max_hours = float(rules.get("short_trip_max_one_way_hub_transit_hours", 2.5))
    lcc_rt_baggage = int(rules.get("lcc_roundtrip_baggage_twd", 2600))
    lcc_ow_baggage = int(rules.get("lcc_oneway_baggage_twd", 1300))
    lcc_keywords: list[str] = list(rules.get("lcc_airlines", []))
    blackout = rules.get("china_blackout", {"start": "2027-09-30", "end": "2027-10-07"})
    china_rules = rules.get("china_rules", {})
    china_origins: list[str] = list(china_rules.get("origins", ["TPE", "TSA"]))
    china_max_stops = int(china_rules.get("max_stops", 2))
    china_fare_tip = str(
        china_rules.get(
            "fare_tip",
            "💡 大陸國內段 3~4 折特價艙通常於出發前 30~60 天釋出，目前顯示為遠期聯程基準價；亦可搭配兩岸直飛底價分開購票。",
        )
    )
    china_split_gateways: list[dict[str, str]] = list(
        china_rules.get(
            "split_ticket_gateways",
            [
                {"origin": "TPE", "destination": "PVG", "name": "桃園↔上海浦東直飛"},
                {"origin": "TSA", "destination": "SHA", "name": "松山↔上海虹橋直飛"},
                {"origin": "TPE", "destination": "SZX", "name": "桃園↔深圳直飛"},
                {"origin": "TSA", "destination": "TFU", "name": "松山↔成都天府直飛"},
                {"origin": "TPE", "destination": "TFU", "name": "桃園↔成都天府直飛"},
            ],
        )
    )
    layover_rules = rules.get("layover", {})
    max_layover_minutes = int(layover_rules.get("max_layover_minutes", 1680))
    stopover_min_h = float(layover_rules.get("single_stopover_min_hours", 12.0))
    stopover_max_h = float(layover_rules.get("single_stopover_max_hours", 28.0))
    other_max_h = float(layover_rules.get("other_direction_max_hours", 6.0))
    transit_city_guides = rules.get("transit_city_guides", DEFAULT_TRANSIT_CITY_GUIDES)

    run_timestamp = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    print("=" * 80)
    print(f"2027 六大生活圈 × 彈性天數機票追蹤系統 ({run_timestamp})")
    print(
        f"純機票分級：< NT${sweet_spot_max + 1:,} SWEET_SPOT ｜ < NT${hard_cap_twd:,} ACCEPTABLE ｜ "
        f">= NT${hard_cap_twd:,} OVER_BUDGET 隱藏 ｜ 遠期轉機放寬至 {max_layover_minutes // 60}h"
    )
    print("=" * 80)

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
        travel_dates = f"{depart_date} ~ {return_date}"
        pair_hint = "｜雙切入日自動取最低價(週五去/週六去)" if len(date_pairs) > 1 else ""

        print(f"\n>>> {win_name} ({travel_dates} | {tier_label} | 廉航行李: {'NT$0裸票' if days <= short_max_days else '+NT$2,600'}{pair_hint})")

        for zone_id in win.get("zones", []):
            if zone_id not in living_zones:
                continue
            zone = living_zones[zone_id]
            zone_name = zone["name"]
            zone_icon = zone.get("icon", "✈️")
            is_china = zone.get("country") == "CN"
            zone_origins: list[str] = list(zone.get("origins") or (china_origins if is_china else [origin]))
            zone_max_stops = int(zone.get("max_stops", china_max_stops if is_china else defaults.get("max_stops", 1)))
            radius_note = zone.get("radius_notes", {}).get(tier_key, zone.get("subtitle", ""))

            if is_china and dates_overlap(depart_date, return_date, blackout["start"], blackout["end"]):
                print(f"  [跳過] {zone_name} 與中國十一連假 ({blackout['start']}~{blackout['end']}) 重疊。")
                continue

            origin_badge = f"｜起點 {'+'.join(zone_origins)}｜max_stops={zone_max_stops}" if is_china else ""
            print(f"  [{zone_icon} {zone_name}] ({radius_note}{origin_badge})")

            # 整理本時間窗要查詢的單點來回機場
            airports_to_query: list[dict[str, Any]] = list(zone.get("core_airports", []))
            if tier_key == "small_3_5":
                # 小圈只納入 <= 2.5h 的短程周邊機場（如 HIJ/TAK/CKG），其餘周邊與遠端跳板不查或淘汰
                for p_ap in zone.get("peripheral_airports", []):
                    ow_h = float(p_ap.get("one_way_transit_hours", 0.5))
                    if ow_h <= short_max_hours and p_ap["code"] in {"HIJ", "TAK", "CKG"}:
                        airports_to_query.append(p_ap)
            else:
                airports_to_query.extend(zone.get("peripheral_airports", []))

            # 處理長線樞紐跳板（<= 4 天時物理時間 > 2.5h 直接淘汰）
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
                    print(f"    ⏱️ 淘汰跳板 {h_ap['code']}: {msg}")
                    continue
                if h_ap.get("min_days") and days < int(h_ap["min_days"]):
                    continue
                airports_to_query.append(h_ap)

            open_airports_in_zone: set[str] = set()
            zone_core_not_open_recorded = False
            zone_had_over_budget_or_unopen = False
            zone_visible_through_count = 0
            zone_not_open_items: list[dict[str, Any]] = []

            for ap in airports_to_query:
                code = ap["code"]
                role = ap.get("role", "core")
                ow_h = float(ap.get("one_way_transit_hours", 0.5))
                ref_twd, ref_label = resolve_local_transport_ref(ap, tier_key)

                # 大陸航線同時掃描桃園 TPE 與松山 TSA；日本航線維持 TPE
                ap_any_open = False
                first_unopen_pair = date_pairs[0]
                first_unopen_url = ""

                for dep_origin in zone_origins:
                    origin_label = "松山 TSA" if dep_origin == "TSA" else "桃園 TPE"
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

                    chosen_pair, res = pick_best_date_pair_result(
                        pair_results,
                        days=days,
                        short_max_days=short_max_days,
                        lcc_keywords=lcc_keywords,
                        lcc_rt_baggage=lcc_rt_baggage,
                    )
                    if not first_unopen_url:
                        first_unopen_pair = chosen_pair
                        first_unopen_url = res.search_url

                    if res.status != "OPEN" or res.best_flight is None:
                        continue

                    ap_any_open = True
                    open_airports_in_zone.add(code)
                    use_depart = str(chosen_pair["depart"])
                    use_return = str(chosen_pair["return"])
                    use_travel_dates = f"{use_depart} ~ {use_return}"
                    entry_pattern_label = str(chosen_pair.get("label", ""))

                    rep_opts = select_representative_options(
                        res.all_options or [res.best_flight],
                        is_china=is_china,
                        days=days,
                        short_max_days=short_max_days,
                        lcc_keywords=lcc_keywords,
                        lcc_rt_baggage=lcc_rt_baggage,
                        hard_cap_twd=hard_cap_twd,
                    )
                    ret_ow_options: list[FlightOption] | None = None
                    emitted_return_stopover = False

                    for opt_idx, bf in enumerate(rep_opts):
                        lcc = is_lcc_airline(bf.airlines, lcc_keywords)
                        bag = compute_baggage_fee(
                            days=days,
                            is_lcc=lcc,
                            short_trip_max_days=short_max_days,
                            lcc_roundtrip_baggage_twd=lcc_rt_baggage,
                        )
                        airfare_total = bf.per_person_price_twd + bag
                        price_tier = classify_airfare_tier(
                            airfare_total,
                            sweet_spot_max_twd=sweet_spot_max,
                            hard_cap_twd=hard_cap_twd,
                        )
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
                                    print(f"    ❌ {dep_origin}-{code} 單程鐵律淘汰：{v_reason}")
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
                        orig_prefix = f"[{origin_label}出發] " if is_china else ""
                        suffix = f"・{lplan['tag']}" if (opt_idx > 0 and lplan["tag"]) else ""
                        item = {
                            "timestamp": run_timestamp,
                            "window_id": win_id,
                            "window": win_name,
                            "month_key": month_key,
                            "month_label": month_label,
                            "entry_pattern_label": entry_pattern_label,
                            "origin_airport": dep_origin,
                            "tier": tier_key,
                            "tier_label": tier_label,
                            "days": days,
                            "leave_hint": win.get("leave_hint", ""),
                            "depart_date": use_depart,
                            "return_date": use_return,
                            "travel_dates": use_travel_dates,
                            "zone_id": zone_id,
                            "zone_name": zone_name,
                            "zone_icon": zone_icon,
                            "radius_note": radius_note,
                            "proposal_type": "round_trip",
                            "airport_role": role,
                            "proposal_title": f"{orig_prefix}{role_label}：{ap['name']} ({code}){suffix}",
                            "route": f"{dep_origin}-{code}",
                            "entry_airport": code,
                            "exit_airport": code,
                            "one_way_transit_hours": ow_h,
                            "status": "OPEN",
                            "price_tier": price_tier,
                            "visible_default": visible,
                            "airline": " / ".join(bf.airlines),
                            "is_lcc": lcc,
                            "stops": bf.stops,
                            "flight_duration": format_duration(bf.duration_minutes),
                            "layover_tag": lplan["tag"],
                            "layover_detail": lplan["detail"],
                            "layover_plan": lplan,
                            "flight_price_twd": bf.per_person_price_twd,
                            "baggage_fee_twd": bag,
                            "airfare_with_baggage_twd": airfare_total,
                            "local_transport_ref_twd": ref_twd,
                            "local_transport_ref_label": ref_label,
                            "china_fare_tip": china_fare_tip if is_china else "",
                            "split_ticket_refs": [],
                            "route_highlights": ap.get("note", ""),
                            "search_url": res.search_url,
                        }
                        csv_rows.append(item)
                        if visible:
                            visible_proposals.append(item)
                            zone_visible_through_count += 1
                            badge = "🔥SWEET_SPOT" if price_tier == "SWEET_SPOT" else "✅ACCEPTABLE"
                            tag_s = f" | {lplan['tag']}" if lplan["tag"] else ""
                            pat_s = f" [{entry_pattern_label} {use_travel_dates}]" if entry_pattern_label else ""
                            print(
                                f"    {dep_origin}-{code} ({ap['name']}){pat_s}: {badge} | 純機票 NT${airfare_total:,} "
                                f"(票{bf.per_person_price_twd:,}+行{bag:,}) | 當地參考 NT${ref_twd:,} | {item['airline']}{tag_s}"
                            )
                        else:
                            zone_had_over_budget_or_unopen = True
                            over_budget_hidden.append(item)
                            print(
                                f"    🚫 {dep_origin}-{code} ({ap['name']}): OVER_BUDGET NT${airfare_total:,} (>= NT${hard_cap_twd:,} 已隱藏)"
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
                                        "proposal_title": f"{orig_prefix}{role_label}：{ap['name']} ({code})・回程順遊",
                                        "layover_tag": ret_plan["tag"],
                                        "layover_detail": ret_plan["detail"],
                                        "layover_plan": ret_plan,
                                    }
                                    csv_rows.append(ret_item)
                                    visible_proposals.append(ret_item)
                                    print(
                                        f"    🌆 {dep_origin}-{code} ({ap['name']}): {ret_plan['tag']} ({ret_plan['direction_label']}) | "
                                        f"純機票 NT${airfare_total:,} | {ret_plan['detail']}"
                                    )

                if not ap_any_open:
                    zone_had_over_budget_or_unopen = True
                    # 尚未開賣：保留第一順位核心機場顯示 NOT_OPEN_YET，方便追蹤開賣
                    if role == "core" and not zone_core_not_open_recorded:
                        zone_core_not_open_recorded = True
                        use_depart = str(first_unopen_pair["depart"])
                        use_return = str(first_unopen_pair["return"])
                        use_travel_dates = f"{use_depart} ~ {use_return}"
                        entry_pattern_label = str(first_unopen_pair.get("label", ""))
                        item = {
                            "timestamp": run_timestamp,
                            "window_id": win_id,
                            "window": win_name,
                            "month_key": month_key,
                            "month_label": month_label,
                            "entry_pattern_label": entry_pattern_label,
                            "origin_airport": origin,
                            "tier": tier_key,
                            "tier_label": tier_label,
                            "days": days,
                            "leave_hint": win.get("leave_hint", ""),
                            "depart_date": use_depart,
                            "return_date": use_return,
                            "travel_dates": use_travel_dates,
                            "zone_id": zone_id,
                            "zone_name": zone_name,
                            "zone_icon": zone_icon,
                            "radius_note": radius_note,
                            "proposal_type": "round_trip",
                            "airport_role": role,
                            "proposal_title": f"直飛核心：{ap['name']} ({code})",
                            "route": f"{'+'.join(zone_origins)}-{code}",
                            "entry_airport": code,
                            "exit_airport": code,
                            "one_way_transit_hours": ow_h,
                            "status": "NOT_OPEN_YET",
                            "price_tier": "NOT_OPEN_YET",
                            "visible_default": True,
                            "airline": "",
                            "is_lcc": False,
                            "stops": "",
                            "flight_duration": "-",
                            "layover_tag": "",
                            "layover_detail": "",
                            "layover_plan": build_layover_plan(layover_minutes=None),
                            "flight_price_twd": None,
                            "baggage_fee_twd": 0,
                            "airfare_with_baggage_twd": None,
                            "local_transport_ref_twd": ref_twd,
                            "local_transport_ref_label": ref_label,
                            "china_fare_tip": china_fare_tip if is_china else "",
                            "split_ticket_refs": [],
                            "route_highlights": ap.get("note", ""),
                            "search_url": first_unopen_url,
                        }
                        csv_rows.append(item)
                        visible_proposals.append(item)
                        zone_not_open_items.append(item)
                        print(f"    ⏳ {'+'.join(zone_origins)}-{code} ({ap['name']}): NOT_OPEN_YET (保留追蹤)")

            # 大陸航線「分開開票參考（兩岸直飛底價）」：當遠期聯程 >2萬 或未開賣時，抓取 TPE/TSA↔PVG/SHA/SZX/TFU 直飛底價
            if is_china and zone_had_over_budget_or_unopen:
                split_refs = fetch_china_split_ticket_refs(
                    client=client,
                    gateways=china_split_gateways,
                    depart_date=depart_date,
                    return_date=return_date,
                    days=days,
                    short_max_days=short_max_days,
                    lcc_keywords=lcc_keywords,
                    lcc_rt_baggage=lcc_rt_baggage,
                    hard_cap_twd=hard_cap_twd,
                )
                if split_refs:
                    # 依生活圈排序優先顯示最適合的兩岸門戶（川西優先 TFU，東北優先 PVG/SHA/SZX）
                    if zone_id == "sichuan":
                        ordered_refs = sorted(
                            split_refs,
                            key=lambda x: (0 if x["destination"] == "TFU" else 1, x["airfare_with_baggage_twd"]),
                        )
                    else:
                        ordered_refs = sorted(
                            split_refs,
                            key=lambda x: (0 if x["destination"] in {"PVG", "SHA", "SZX"} else 1, x["airfare_with_baggage_twd"]),
                        )
                    for no_item in zone_not_open_items:
                        no_item["split_ticket_refs"] = ordered_refs[:3]

                    # 挑選最多 2 筆（桃園 1 筆 + 松山 1 筆，或最便宜前 2 筆）建立獨立「✂️ 分開開票參考」卡片
                    picked_split: list[dict[str, Any]] = []
                    seen_orig: set[str] = set()
                    for sr in ordered_refs:
                        if sr["origin"] not in seen_orig:
                            picked_split.append(sr)
                            seen_orig.add(sr["origin"])
                        if len(picked_split) >= 2:
                            break
                    for sr in picked_split:
                        sp_tier = classify_airfare_tier(
                            sr["airfare_with_baggage_twd"],
                            sweet_spot_max_twd=sweet_spot_max,
                            hard_cap_twd=hard_cap_twd,
                        )
                        if sp_tier == "OVER_BUDGET":
                            continue
                        orig_tag = "松山 TSA" if sr["origin"] == "TSA" else "桃園 TPE"
                        inner_hint = (
                            "再於出發前 30~60 天補買內陸段（上海／深圳→哈爾濱／長春 3~4 折特價艙）"
                            if zone_id == "cn_northeast"
                            else "直抵成都或出發前 30~60 天補買上海／深圳→成都／重慶 3~4 折內陸段"
                        )
                        sp_item = {
                            "timestamp": run_timestamp,
                            "window_id": win_id,
                            "window": win_name,
                            "month_key": month_key,
                            "month_label": month_label,
                            "entry_pattern_label": "",
                            "origin_airport": sr["origin"],
                            "tier": tier_key,
                            "tier_label": tier_label,
                            "days": days,
                            "leave_hint": win.get("leave_hint", ""),
                            "depart_date": depart_date,
                            "return_date": return_date,
                            "travel_dates": travel_dates,
                            "zone_id": zone_id,
                            "zone_name": zone_name,
                            "zone_icon": zone_icon,
                            "radius_note": radius_note,
                            "proposal_type": "split_ticket",
                            "airport_role": "split_gateway",
                            "proposal_title": f"✂️ 分開開票參考：[{orig_tag}] {sr['gateway_name']}底價",
                            "route": f"{sr['route']} (+內陸段)",
                            "entry_airport": sr["destination"],
                            "exit_airport": sr["destination"],
                            "one_way_transit_hours": 0.0,
                            "status": "OPEN",
                            "price_tier": sp_tier,
                            "visible_default": True,
                            "airline": sr["airline"],
                            "is_lcc": sr["is_lcc"],
                            "stops": 0,
                            "flight_duration": sr["flight_duration"],
                            "layover_tag": "",
                            "layover_detail": "",
                            "layover_plan": build_layover_plan(layover_minutes=None),
                            "flight_price_twd": sr["flight_price_twd"],
                            "baggage_fee_twd": sr["baggage_fee_twd"],
                            "airfare_with_baggage_twd": sr["airfare_with_baggage_twd"],
                            "local_transport_ref_twd": 0,
                            "local_transport_ref_label": inner_hint,
                            "china_fare_tip": china_fare_tip,
                            "split_ticket_refs": ordered_refs[:4],
                            "route_highlights": f"兩岸直飛底價 {sr['route']} NT${sr['airfare_with_baggage_twd']:,}（{sr['airline']}）｜{inner_hint}",
                            "search_url": sr["search_url"],
                        }
                        csv_rows.append(sp_item)
                        visible_proposals.append(sp_item)
                        badge = "🔥SWEET_SPOT" if sp_tier == "SWEET_SPOT" else "✅ACCEPTABLE"
                        print(
                            f"    ✂️ 分開開票參考 {sr['route']}: {badge} | 兩岸直飛底價 NT${sr['airfare_with_baggage_twd']:,} | {sr['airline']}"
                        )

            # 5–9天中圈 & 9–14天大圈：查詢 ✨ 黃金 A進B出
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
                    st, f_price, bag, airline_str, lcc, stops, dur_str, url, lplan = evaluate_open_jaw(
                        client=client,
                        origin=origin,
                        entry_code=entry_c,
                        exit_code=exit_c,
                        depart_date=depart_date,
                        return_date=return_date,
                        days=days,
                        short_max_days=short_max_days,
                        lcc_keywords=lcc_keywords,
                        lcc_rt_baggage=lcc_rt_baggage,
                        lcc_ow_baggage=lcc_ow_baggage,
                        allow_oneway_fallback=allow_ow,
                        max_stops=zone_max_stops,
                    )
                    if st == "NETWORK_ERROR":
                        network_error_count += 1
                    if st != "OPEN" or f_price is None:
                        continue

                    airfare_total = f_price + bag
                    price_tier = classify_airfare_tier(
                        airfare_total,
                        sweet_spot_max_twd=sweet_spot_max,
                        hard_cap_twd=hard_cap_twd,
                    )
                    visible = price_tier != "OVER_BUDGET"
                    loop_item = {
                        "timestamp": run_timestamp,
                        "window_id": win_id,
                        "window": win_name,
                        "month_key": month_key,
                        "month_label": month_label,
                        "entry_pattern_label": "",
                        "tier": tier_key,
                        "tier_label": tier_label,
                        "days": days,
                        "leave_hint": win.get("leave_hint", ""),
                        "depart_date": depart_date,
                        "return_date": return_date,
                        "travel_dates": travel_dates,
                        "zone_id": zone_id,
                        "zone_name": zone_name,
                        "zone_icon": zone_icon,
                        "radius_note": radius_note,
                        "proposal_type": "open_jaw",
                        "airport_role": "open_jaw",
                        "proposal_title": f"✨ {loop['name']}",
                        "route": f"{origin}→{entry_c} / {exit_c}→{origin}",
                        "entry_airport": entry_c,
                        "exit_airport": exit_c,
                        "one_way_transit_hours": 0.0,
                        "status": "OPEN",
                        "price_tier": price_tier,
                        "visible_default": visible,
                        "airline": airline_str,
                        "is_lcc": lcc,
                        "stops": stops,
                        "flight_duration": dur_str,
                        "layover_tag": lplan["tag"],
                        "layover_detail": lplan["detail"],
                        "layover_plan": lplan,
                        "flight_price_twd": f_price,
                        "baggage_fee_twd": bag,
                        "airfare_with_baggage_twd": airfare_total,
                        "local_transport_ref_twd": ref_twd,
                        "local_transport_ref_label": ref_label,
                        "china_fare_tip": china_fare_tip if is_china else "",
                        "split_ticket_refs": [],
                        "route_highlights": loop.get("route_highlights", ""),
                        "search_url": url,
                    }
                    csv_rows.append(loop_item)
                    if visible:
                        visible_proposals.append(loop_item)
                        badge = "🔥SWEET_SPOT" if price_tier == "SWEET_SPOT" else "✅ACCEPTABLE"
                        print(
                            f"    ✨ A進B出 {entry_c}/{exit_c}: {badge} | 純機票 NT${airfare_total:,} "
                            f"(票{f_price:,}+行{bag:,}) | 當地參考 NT${ref_twd:,} | {airline_str}"
                        )
                    else:
                        over_budget_hidden.append(loop_item)
                        print(f"    🚫 A進B出 {entry_c}/{exit_c}: OVER_BUDGET NT${airfare_total:,} (已隱藏)")

    if total_attempts > 0 and network_error_count == total_attempts:
        print("\n[錯誤] 所有網路連線皆失敗，未覆寫紀錄檔。", file=sys.stderr)
        return 1

    sweet_count = sum(1 for r in visible_proposals if r["price_tier"] == "SWEET_SPOT")
    acc_count = sum(1 for r in visible_proposals if r["price_tier"] == "ACCEPTABLE")
    not_open_count = sum(1 for r in visible_proposals if r["price_tier"] == "NOT_OPEN_YET")
    open_jaw_count = sum(1 for r in visible_proposals if r["proposal_type"] == "open_jaw")
    single_stopover_count = sum(
        1 for r in visible_proposals if (r.get("layover_plan") or {}).get("kind") == "single_stopover"
    )

    month_map: dict[str, str] = {}
    for w in windows:
        mk = str(w.get("month_key") or str(w["depart_date"])[:7])
        ml = str(w.get("month_label") or mk)
        month_map.setdefault(mk, ml)
    month_filters = [
        {"key": k, "label": month_map[k]} for k in sorted(month_map.keys())
    ]

    payload = {
        "meta": {
            "updated_at": run_timestamp,
            "origin": origin,
            "adults": int(defaults.get("adults", 2)),
            "seat": str(defaults.get("seat", "economy")),
            "max_stops": int(defaults.get("max_stops", 1)),
            "max_layover_minutes": max_layover_minutes,
            "sweet_spot_max_twd": sweet_spot_max,
            "hard_cap_twd": hard_cap_twd,
            "short_trip_max_days": short_max_days,
            "short_trip_max_one_way_hub_transit_hours": short_max_hours,
            "lcc_roundtrip_baggage_twd": lcc_rt_baggage,
            "china_blackout": blackout,
            "http_calls_made": client.http_calls,
        },
        "summary": {
            "living_zone_count": len(living_zones),
            "sweet_spot_count": sweet_count,
            "acceptable_count": acc_count,
            "open_jaw_count": open_jaw_count,
            "single_stopover_count": single_stopover_count,
            "not_open_count": not_open_count,
            "over_budget_hidden_count": len(over_budget_hidden),
            "short_trip_hub_filtered_count": len(short_trip_hub_filtered),
            "layover_rejected_count": len(layover_rejected),
        },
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

    append_to_history_csv(csv_rows, HISTORY_CSV_PATH)
    DASHBOARD_JSON_PATH.write_text(json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")
    generate_daily_digest(payload=payload, digest_path=DIGEST_MD_PATH)
    inject_data_into_index_html(payload, INDEX_HTML_PATH)

    print("\n" + "=" * 80)
    print(f"完成！實際發出 {client.http_calls} 次 HTTP 查詢（已去重快取）")
    print(
        f"- 畫面顯示：🔥 甜蜜價 {sweet_count} 筆 ｜ ✅ 可接受 {acc_count} 筆 ｜ "
        f"✨ 黃金 A進B出 {open_jaw_count} 筆 ｜ ⏳ 待開賣 {not_open_count} 筆"
    )
    print(
        f"- 自動過濾：🚫 >=NT${hard_cap_twd:,} 隱藏 {len(over_budget_hidden)} 筆 ｜ "
        f"⏱️ <=4天 >{short_max_hours}h 跳板淘汰 {len(short_trip_hub_filtered)} 筆"
    )
    print(f"- 已更新：{HISTORY_CSV_PATH.name} / {DIGEST_MD_PATH.name} / {DASHBOARD_JSON_PATH.name} / {INDEX_HTML_PATH.name}")
    print("=" * 80)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
