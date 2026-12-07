"""
2027 多目的地機票與旅遊靈感追蹤系統 — 核心目的地抓價與跳板 CP 值過濾引擎 (fetch_prices.py)

嚴格規則：
1. 鎖定 6 大核心目的地（哈爾濱、成都、日本東北、日本北陸、山陰出雲鳥取、北海道），
   絕不出現沖繩、首爾、香港或純東京／純大阪購物提案。
2. 山陰地理成本修正：
   - 僅直飛米子 (YGJ) 計交通費 NT$0；
   - 飛岡山 (OKJ) 強制加計「JR 山陰＆岡山周遊券 NT$1,200」與「特急八雲號/超級因幡號車程 2~3 小時」說明。
3. 輕旅行（天數 <= 4 天）物理時間過濾：
   - 廉航採 NT$0 裸票；凡單程地面接駁 > 2 小時的跳板組合一律淘汰不顯示。
4. 跳板機場 CP 值過濾器（5~12 天）：
   - 強制加上地面交通費與行車時間，須比直飛核心便宜 >= NT$2,000（核心未開賣時須 <= 目標價），
     或構成不走回頭路開口大環線，否則直接過濾不顯示。
5. 哈爾濱 1 次轉機標籤化：
   - 轉機 <= 4.5h：[⚡ 順暢轉機]
   - 深圳／廣州／北京轉機 13~24h 且含白天：[🌆 順遊中轉城]
   - 深夜等待 6~12h：[🌙 過夜轉機（需確認中轉住宿）]
6. 單一入口網頁輸出至 index.html（取代 dashboard.html，方便直接部署 GitHub Pages）。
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
REQUEST_DELAY_SECONDS = 0.65
REQUEST_TIMEOUT_SECONDS = 25

CSV_COLUMNS = [
    "timestamp",
    "window_id",
    "window",
    "tier",
    "days",
    "core_dest_id",
    "core_dest_name",
    "proposal_type",
    "route",
    "entry_airport",
    "exit_airport",
    "travel_dates",
    "status",
    "filter_status",
    "filter_reason",
    "airline",
    "is_lcc",
    "stops",
    "flight_duration",
    "layover_tag",
    "layover_detail",
    "flight_price_twd",
    "baggage_fee_twd",
    "ground_transport_twd",
    "ground_transit_time",
    "effective_total_twd",
    "core_best_total_twd",
    "savings_vs_core_twd",
    "target_price_twd",
    "hit_target",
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
    """解析 Google Flights 省略零值的時間陣列，如 [15] -> (15, 0), [None, 31] -> (0, 31)。"""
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
    """計算 [start_dt, end_dt] 與每日 [win_start_hour:00, win_end_hour:00] 時段的重疊總小時數。"""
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
            # 跨日夜間時段，如 22:00 ~ 次日 06:00
            w_start = datetime(cur_date.year, cur_date.month, cur_date.day, win_start_hour, 0)
            next_day = cur_date + timedelta(days=1)
            w_end = datetime(next_day.year, next_day.month, next_day.day, win_end_hour, 0)
        ov_start = max(start_dt, w_start)
        ov_end = min(end_dt, w_end)
        if ov_end > ov_start:
            total_seconds += (ov_end - ov_start).total_seconds()
        cur_date += timedelta(days=1)
    return total_seconds / 3600.0


def classify_harbin_layover(
    *,
    layover_minutes: int | None,
    airport_code: str = "",
    city: str = "",
    start_dt: datetime | None = None,
    end_dt: datetime | None = None,
) -> tuple[str, str]:
    """
    哈爾濱 1 次轉機標籤化規則：
    - 轉機 <= 4.5h -> [⚡ 順暢轉機]
    - 深圳/廣州/北京轉機 13~24h 且含白天 -> [🌆 順遊中轉城]
    - 深夜等待 6~12h -> [🌙 過夜轉機（需確認中轉住宿）]
    回傳：(tag, detail_text)
    """
    if layover_minutes is None or layover_minutes <= 0:
        return ("", "")

    hours = layover_minutes / 60.0
    code_up = (airport_code or "").upper()
    city_str = (city or "").strip()
    loc_label = f"{city_str} ({code_up})" if (city_str and code_up) else (city_str or code_up or "中轉點")

    time_span = ""
    if start_dt and end_dt:
        plus_day = "+1" if end_dt.date() > start_dt.date() else ""
        time_span = f"｜{start_dt.strftime('%H:%M')}→{end_dt.strftime('%H:%M')}{plus_day}"
    detail = f"{loc_label} 轉機 {hours:.1f}h{time_span}"

    # 1. 轉機 <= 4.5h
    if hours <= 4.5:
        return ("[⚡ 順暢轉機]", detail)

    # 2. 深圳 / 廣州 / 北京 轉機 13~24h 且含白天 (>= 4h 落在 08:00~19:00)
    sightseeing_airports = {"SZX", "CAN", "PEK", "PKX"}
    sightseeing_cities = ("深圳", "廣州", "北京")
    is_sightseeing_city = (code_up in sightseeing_airports) or any(c in city_str for c in sightseeing_cities)
    daytime_hours = (
        compute_window_overlap_hours(start_dt, end_dt, 8, 19)
        if (start_dt and end_dt)
        else 0.0
    )
    if 13.0 <= hours <= 24.0 and is_sightseeing_city and daytime_hours >= 4.0:
        return ("[🌆 順遊中轉城]", detail)

    # 3. 深夜等待 6~12h（跨日或與 22:00~06:00 重疊 >= 0.5h）
    late_night_hours = (
        compute_window_overlap_hours(start_dt, end_dt, 22, 6)
        if (start_dt and end_dt)
        else 0.0
    )
    crosses_midnight = bool(start_dt and end_dt and end_dt.date() > start_dt.date())
    is_late_or_overnight = crosses_midnight or (late_night_hours >= 0.5)

    if 6.0 <= hours <= 12.0 and is_late_or_overnight:
        return ("[🌙 過夜轉機（需確認中轉住宿）]", detail)

    # 4. 其他長時過夜或非上述區間之明確提示
    if hours > 6.0 and is_late_or_overnight:
        return ("[🌙 過夜轉機（需確認中轉住宿）]", detail)
    return (f"[⏱️ 中長轉機 {hours:.1f}h]", detail)


def should_reject_short_trip_hub(
    *,
    days: int,
    one_way_transit_hours: float,
    max_days: int = 4,
    max_hours: float = 2.0,
) -> bool:
    """輕旅行（天數 <= 4 天）物理時間過濾：單程地面接駁 > 2 小時的跳板一律淘汰。"""
    return days <= max_days and one_way_transit_hours > max_hours


def evaluate_hub_cp(
    *,
    effective_total_twd: int,
    core_best_total_twd: int | None,
    target_price_twd: int,
    min_savings_twd: int = 2000,
) -> tuple[bool, int | None, str]:
    """跳板 CP 值嚴格過濾器：回傳 (passed, savings_vs_core, reason)。"""
    if core_best_total_twd is not None:
        savings = core_best_total_twd - effective_total_twd
        if savings >= min_savings_twd:
            return (
                True,
                savings,
                f"高 CP 跳板勝出！含交通與行李仍比直飛核心便宜 NT${savings:,}",
            )
        if savings >= 0:
            gap = min_savings_twd - savings
            return (
                False,
                savings,
                f"僅比直飛便宜 NT${savings:,}（未達 NT${min_savings_twd:,} 門檻，還差 NT${gap:,}），過濾不推薦",
            )
        return (
            False,
            savings,
            f"加計交通費後反比直飛貴 NT${abs(savings):,}，過濾不推薦",
        )

    if effective_total_twd <= target_price_twd:
        return (
            True,
            None,
            f"核心機場尚未開賣，但此跳板含交通與行李總價 NT${effective_total_twd:,} 已低於目標價 NT${target_price_twd:,}",
        )
    return (
        False,
        None,
        f"核心未開賣且跳板含交通總價 NT${effective_total_twd:,} 超過目標價 NT${target_price_twd:,}，過濾不推薦",
    )


def compute_baggage_fee(
    *,
    days: int,
    is_lcc: bool,
    short_trip_max_days: int = 4,
    lcc_roundtrip_baggage_twd: int = 2600,
) -> int:
    """天數與行李計價規則：3~4 天輕旅行不加行李；5~12 天廉航加 NT$2,600。"""
    if days <= short_trip_max_days:
        return 0
    return lcc_roundtrip_baggage_twd if is_lcc else 0


def build_query_params(
    *,
    legs: list[tuple[str, str, str]],
    trip: str,
    defaults: dict[str, Any],
    language: str = "zh-TW",
) -> tuple[dict[str, str], str]:
    adults = int(defaults.get("adults", 2))
    children = int(defaults.get("children", 0))
    infants_in_seat = int(defaults.get("infants_in_seat", 0))
    infants_on_lap = int(defaults.get("infants_on_lap", 0))
    seat = str(defaults.get("seat", "economy"))
    max_stops = defaults.get("max_stops", 1)
    if max_stops is not None:
        max_stops = int(max_stops)
    currency = str(defaults.get("currency", "TWD"))

    if HAS_NATIVE_FAST_FLIGHTS:
        q = fast_flights.create_query(
            flights=[
                fast_flights.FlightQuery(
                    date=d, from_airport=o, to_airport=t, max_stops=max_stops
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
            if stops >= 1:
                raw_layovers = flight[13] if len(flight) > 13 and isinstance(flight[13], list) else []
                l_mins = None
                l_code = ""
                l_city = ""
                if raw_layovers and isinstance(raw_layovers[0], list):
                    lv = raw_layovers[0]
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
                if len(legs) >= 2 and isinstance(legs[0], list) and isinstance(legs[1], list):
                    if len(legs[0]) > 21 and len(legs[1]) > 20:
                        start_dt = _parse_google_dt(legs[0][21], legs[0][10])
                        end_dt = _parse_google_dt(legs[1][20], legs[1][8])
                    if not l_code and len(legs[0]) > 6 and legs[0][6]:
                        l_code = str(legs[0][6])
                    if l_mins is None and start_dt and end_dt and end_dt > start_dt:
                        l_mins = int((end_dt - start_dt).total_seconds() // 60)

                if l_mins is not None and l_mins > 0:
                    layover_info = LayoverInfo(
                        minutes=l_mins,
                        airport_code=l_code,
                        city=l_city,
                        start_dt=start_dt,
                        end_dt=end_dt,
                    )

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
    html: str, *, priced_passengers: int, max_stops: int | None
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
    options.extend(_extract_group_flights(best_group, "best", priced_passengers, max_stops))
    options.extend(_extract_group_flights(other_group, "other", priced_passengers, max_stops))
    return True, options


class FlightQueryClient:
    def __init__(self, defaults: dict[str, Any]) -> None:
        self.defaults = defaults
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
        self._cache: dict[tuple[str, tuple[tuple[str, str, str], ...]], FetchResult] = {}
        self.http_calls = 0

    def query(self, *, trip: str, legs: list[tuple[str, str, str]]) -> FetchResult:
        cache_key = (trip, tuple(legs))
        if cache_key in self._cache:
            return self._cache[cache_key]

        adults = int(self.defaults.get("adults", 2))
        children = int(self.defaults.get("children", 0))
        infants_in_seat = int(self.defaults.get("infants_in_seat", 0))
        priced_passengers = max(1, adults + children + infants_in_seat)
        max_stops = self.defaults.get("max_stops", 1)
        if max_stops is not None:
            max_stops = int(max_stops)

        params, search_url = build_query_params(
            legs=legs, trip=trip, defaults=self.defaults, language="zh-TW"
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
                    time.sleep(1.8)
                continue

            has_script, options = parse_flights_html(
                resp.text, priced_passengers=priced_passengers, max_stops=max_stops
            )
            if not has_script and attempt == 0:
                time.sleep(1.5)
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


def evaluate_open_jaw(
    *,
    client: FlightQueryClient,
    origin: str,
    entry_code: str,
    exit_code: str,
    depart_date: str,
    return_date: str,
    add_lcc_baggage: bool,
    lcc_keywords: list[str],
    lcc_rt_baggage: int,
    lcc_ow_baggage: int,
) -> tuple[str, int | None, int, str, bool, int | str, str, str, str]:
    mc = client.query(
        trip="multi-city",
        legs=[(depart_date, origin, entry_code), (return_date, exit_code, origin)],
    )
    if mc.status == "OPEN" and mc.best_flight is not None:
        bf = mc.best_flight
        lcc = is_lcc_airline(bf.airlines, lcc_keywords)
        bag = lcc_rt_baggage if (add_lcc_baggage and lcc) else 0
        return (
            "OPEN",
            bf.per_person_price_twd,
            bag,
            " / ".join(bf.airlines),
            lcc,
            bf.stops,
            format_duration(bf.duration_minutes),
            mc.search_url,
            "multi-city",
        )

    ow_out = client.query(trip="one-way", legs=[(depart_date, origin, entry_code)])
    if ow_out.status != "OPEN" or ow_out.best_flight is None:
        return (ow_out.status, None, 0, "", False, "", "-", mc.search_url, "open-jaw")

    ow_back = client.query(trip="one-way", legs=[(return_date, exit_code, origin)])
    if ow_back.status != "OPEN" or ow_back.best_flight is None:
        return (ow_back.status, None, 0, "", False, "", "-", mc.search_url, "open-jaw")

    b_out = ow_out.best_flight
    b_back = ow_back.best_flight
    lcc_out = is_lcc_airline(b_out.airlines, lcc_keywords)
    lcc_back = is_lcc_airline(b_back.airlines, lcc_keywords)
    bag = 0
    if add_lcc_baggage:
        if lcc_out:
            bag += lcc_ow_baggage
        if lcc_back:
            bag += lcc_ow_baggage

    combined_airlines = list(dict.fromkeys([*b_out.airlines, *b_back.airlines]))
    max_leg_stops = max(b_out.stops, b_back.stops)
    dur_str = f"去{format_duration(b_out.duration_minutes)} / 回{format_duration(b_back.duration_minutes)}"
    return (
        "OPEN",
        b_out.per_person_price_twd + b_back.per_person_price_twd,
        bag,
        " + ".join(combined_airlines),
        (lcc_out or lcc_back),
        max_leg_stops,
        dur_str,
        mc.search_url,
        "two-one-way",
    )


def _select_harbin_representative_options(all_options: list[FlightOption]) -> list[FlightOption]:
    """
    哈爾濱航班代表挑選：
    - 必收最便宜的航班（無論轉機標籤）。
    - 若另存在價差 <= NT$3,500 內的 [⚡ 順暢轉機] 或 [🌆 順遊中轉城] 航班，一併收錄方便比較。
    """
    if not all_options:
        return []
    cheapest = all_options[0]
    selected: list[FlightOption] = [cheapest]
    seen_tags: set[str] = set()
    if cheapest.layover:
        t0, _ = classify_harbin_layover(
            layover_minutes=cheapest.layover.minutes,
            airport_code=cheapest.layover.airport_code,
            city=cheapest.layover.city,
            start_dt=cheapest.layover.start_dt,
            end_dt=cheapest.layover.end_dt,
        )
        seen_tags.add(t0)

    for opt in all_options[1:]:
        if opt.per_person_price_twd > cheapest.per_person_price_twd + 3500:
            continue
        if not opt.layover:
            continue
        tag, _ = classify_harbin_layover(
            layover_minutes=opt.layover.minutes,
            airport_code=opt.layover.airport_code,
            city=opt.layover.city,
            start_dt=opt.layover.start_dt,
            end_dt=opt.layover.end_dt,
        )
        if tag in ("[⚡ 順暢轉機]", "[🌆 順遊中轉城]") and tag not in seen_tags:
            selected.append(opt)
            seen_tags.add(tag)
    return selected


def generate_daily_digest(*, payload: dict[str, Any], digest_path: Path) -> None:
    meta = payload["meta"]
    summary = payload["summary"]
    recommendations = payload["recommendations"]
    filtered_out = payload["filtered_out_hubs"]

    lines: list[str] = []
    lines.append("# ✈️ 2027 六大核心目的地機票與跳板 CP 值追蹤摘要")
    lines.append("")
    lines.append(f"- **最後更新**：`{meta['updated_at']}`")
    lines.append(
        "- **鎖定 6 大核心目的地**：① 哈爾濱 ｜ ② 成都 ｜ ③ 日本東北 ｜ ④ 日本北陸 ｜ ⑤ 山陰出雲鳥取 ｜ ⑥ 北海道"
    )
    lines.append(
        f"- **地理與過濾規則**：山陰僅米子 `YGJ` 交通 NT$0，飛岡山 `OKJ` 強制加計 `JR 山陰＆岡山周遊券 NT$1,200`（特急八雲號/超級因幡號 2~3h）；"
        f"輕旅行（<=4天）單程接駁 `> {meta['short_trip_max_one_way_hub_transit_hours']}h` 跳板一律淘汰；"
        f"5~12天跳板含交通行李須省 `>= NT${meta['hub_min_savings_twd']:,}`；哈爾濱 1 次轉機自動標註中轉標籤。"
    )
    lines.append(
        f"- **本次統計**：推薦方案 `{summary['recommended_open']}` 筆（🎯 達標 `{summary['hit_target_count']}` 筆、"
        f"高 CP 跳板 `{summary['hub_passed_count']}` 筆、開口大環線 `{summary['open_jaw_count']}` 筆）｜ "
        f"已過濾跳板 `{len(filtered_out)}` 筆 ｜ 尚未開賣核心 `{summary['not_open_core_count']}` 筆"
    )
    lines.append("")

    top_hits = [r for r in recommendations if r["status"] == "OPEN" and r["hit_target"] == "YES"]
    top_hits.sort(key=lambda r: r["effective_total_twd"] - r["target_price_twd"])
    lines.append("## 🎯 達標推薦方案（實際總價 <= 目標價）")
    lines.append("")
    if top_hits:
        lines.append("| 核心目的地 | 時間窗 | 類型 | 航線 | 機票 | 行李 | 交通 | **實際總價** | 目標價 | 航司 / 轉機標籤 |")
        lines.append("| --- | --- | :---: | :---: | ---: | ---: | ---: | ---: | ---: | --- |")
        for r in top_hits:
            type_label = {"core": "直飛核心", "hub": "⚡高CP跳板", "open_jaw": "🌟開口大環線"}.get(
                r["proposal_type"], r["proposal_type"]
            )
            extra = r["airline"]
            if r.get("layover_tag"):
                extra += f" {r['layover_tag']}"
            lines.append(
                f"| {r['core_dest_icon']} {r['core_dest_name']} | {r['window']} | {type_label} | `{r['route']}` | "
                f"NT${r['flight_price_twd']:,} | NT${r['baggage_fee_twd']:,} | NT${r['ground_transport_twd']:,} | "
                f"**NT${r['effective_total_twd']:,}** | NT${r['target_price_twd']:,} | {extra} |"
            )
    else:
        lines.append("> 目前尚無總價低於目標價之方案。")
    lines.append("")

    lines.append("## 🗺️ 6 大核心目的地推薦明細")
    lines.append("")
    for dest in payload["core_destinations"]:
        did = dest["id"]
        dest_recs = [r for r in recommendations if r["core_dest_id"] == did]
        lines.append(f"### {dest['icon']} {dest['rank']}. {dest['name']} — {dest['subtitle']}")
        lines.append("")
        lines.append("| 時間窗 | 層級 | 類型 | 航線 | 狀態 | 機票 | 行李 | 交通 | **實際總價** | 目標價 | 說明 / 轉機標籤 |")
        lines.append("| --- | :---: | :---: | --- | :---: | ---: | ---: | ---: | ---: | ---: | --- |")
        for r in dest_recs:
            type_label = {"core": "核心", "hub": "⚡跳板", "open_jaw": "🌟大環線"}.get(
                r["proposal_type"], r["proposal_type"]
            )
            if r["status"] == "OPEN":
                badge = "🎯 達標" if r["hit_target"] == "YES" else "✅ OPEN"
                note_parts = [r["airline"]]
                if r.get("layover_tag"):
                    note_parts.append(f"{r['layover_tag']} ({r.get('layover_detail', '')})")
                if r["ground_transport_twd"] > 0:
                    note_parts.append(f"{r.get('ground_pass_name', '')} {r.get('ground_transit_time', '')}")
                lines.append(
                    f"| {r['window']} | {r['tier_label']} | {type_label} | `{r['route']}` | {badge} | "
                    f"NT${r['flight_price_twd']:,} | NT${r['baggage_fee_twd']:,} | NT${r['ground_transport_twd']:,} | "
                    f"**NT${r['effective_total_twd']:,}** | NT${r['target_price_twd']:,} | {'｜'.join(p for p in note_parts if p)} |"
                )
            else:
                lines.append(
                    f"| {r['window']} | {r['tier_label']} | {type_label} | `{r['route']}` | ⏳ 未開賣 | "
                    f"- | - | NT${r['ground_transport_twd']:,} | - | NT${r['target_price_twd']:,} | 尚未開賣 |"
                )
        lines.append("")

    if filtered_out:
        lines.append("## 🛡️ 已過濾淘汰跳板紀錄（不顯示於網頁推薦區）")
        lines.append("")
        for f_item in filtered_out:
            lines.append(
                f"- ❌ `{f_item['core_dest_name']}`｜{f_item['window']}｜跳板 `{f_item['route']}` → {f_item['filter_reason']}"
            )
        lines.append("")

    digest_path.write_text("\n".join(lines), encoding="utf-8")


def inject_data_into_index_html(payload: dict[str, Any], html_path: Path) -> None:
    """將最新 JSON 內嵌至單一入口 index.html，免後端即可本機或 GitHub Pages 開啟。"""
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


def main() -> int:
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    if hasattr(sys.stderr, "reconfigure"):
        sys.stderr.reconfigure(encoding="utf-8", errors="replace")

    if not NETWORK_CONFIG_PATH.exists():
        print(f"[錯誤] 找不到核心路網設定檔：{NETWORK_CONFIG_PATH}", file=sys.stderr)
        return 1

    with NETWORK_CONFIG_PATH.open("r", encoding="utf-8") as f:
        cfg = yaml.safe_load(f)

    defaults = cfg.get("defaults", {})
    rules = cfg.get("rules", {})
    tiers = cfg.get("duration_tiers", {})
    core_destinations: dict[str, dict[str, Any]] = cfg.get("core_destinations", {})
    windows: list[dict[str, Any]] = cfg.get("windows", [])

    origin = str(defaults.get("origin", "TPE"))
    hub_min_savings = int(rules.get("hub_min_savings_twd", 2000))
    short_max_days = int(rules.get("short_trip_max_days", 4))
    short_max_hours = float(rules.get("short_trip_max_one_way_hub_transit_hours", 2.0))
    lcc_rt_baggage = int(rules.get("lcc_roundtrip_baggage_twd", 2600))
    lcc_ow_baggage = int(rules.get("lcc_oneway_baggage_twd", 1300))
    lcc_keywords: list[str] = list(rules.get("lcc_airlines", []))
    blackout = rules.get("china_blackout", {"start": "2027-09-30", "end": "2027-10-07"})

    run_timestamp = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    print("=" * 78)
    print(f"2027 六大核心目的地機票與跳板 CP 值追蹤系統 ({run_timestamp})")
    print("鎖定 6 大核心：哈爾濱 / 成都 / 日本東北 / 日本北陸 / 山陰出雲鳥取 / 北海道")
    print("=" * 78)

    client = FlightQueryClient(defaults)
    csv_rows: list[dict[str, Any]] = []
    recommendations: list[dict[str, Any]] = []
    filtered_out_hubs: list[dict[str, Any]] = []
    network_error_count = 0
    total_attempts = 0

    for win in windows:
        win_id = win["id"]
        win_name = win["name"]
        tier_key = win["tier"]
        tier_cfg = tiers.get(tier_key, {})
        tier_label = tier_cfg.get("label", tier_key)
        add_lcc_baggage = bool(tier_cfg.get("add_lcc_baggage", True))
        allow_open_jaw = bool(tier_cfg.get("allow_open_jaw", False))
        depart_date = str(win["depart_date"])
        return_date = str(win["return_date"])
        days = int(win["days"])
        travel_dates = f"{depart_date} ~ {return_date}"

        print(f"\n>>> {win_name} ({travel_dates} | {tier_label} | 廉航行李: {'+NT$2,600' if add_lcc_baggage else 'NT$0裸票'})")

        for dest_id, target_price in win.get("targets", {}).items():
            if dest_id not in core_destinations:
                continue
            dest = core_destinations[dest_id]
            dest_name = dest["name"]
            dest_icon = dest.get("icon", "✈️")
            target_price = int(target_price)

            if dest.get("country") == "CN" and dates_overlap(
                depart_date, return_date, blackout["start"], blackout["end"]
            ):
                print(f"  [跳過] {dest_name} 與中國十一連假 ({blackout['start']}~{blackout['end']}) 重疊，依規則排除。")
                continue

            if days <= short_max_days and not dest.get("short_trip_eligible", False):
                print(f"  [跳過] {dest_name} 不適合 {days} 天輕旅行。")
                continue

            print(f"  [{dest_icon} {dest_name}] 目標價 NT${target_price:,}/人")

            # --- Step A: 核心機場 ---
            core_candidates: list[dict[str, Any]] = []
            for ap in dest.get("core_airports", []):
                if days <= short_max_days and not ap.get("short_trip_eligible", False):
                    continue
                code = ap["code"]
                core_ground_cost = int(ap.get("ground_transport_twd", 0))
                core_ground_time = str(ap.get("ground_transit_time", "核心直達"))
                core_ground_pass = str(ap.get("ground_pass_name", "無需跨區跳板接駁"))
                total_attempts += 1

                res = client.query(
                    trip="round-trip",
                    legs=[(depart_date, origin, code), (return_date, code, origin)],
                )
                if res.status == "NETWORK_ERROR":
                    network_error_count += 1
                route_str = f"{origin}-{code}"

                if res.status == "OPEN" and res.best_flight is not None:
                    selected_opts = (
                        _select_harbin_representative_options(res.all_options or [res.best_flight])
                        if dest_id == "harbin"
                        else [res.best_flight]
                    )
                    for opt_idx, bf in enumerate(selected_opts):
                        lcc = is_lcc_airline(bf.airlines, lcc_keywords)
                        bag = compute_baggage_fee(
                            days=days,
                            is_lcc=lcc,
                            short_trip_max_days=short_max_days,
                            lcc_roundtrip_baggage_twd=lcc_rt_baggage,
                        )
                        eff_total = bf.per_person_price_twd + bag + core_ground_cost
                        hit = "YES" if eff_total <= target_price else "NO"

                        layover_tag = ""
                        layover_detail = ""
                        if bf.stops >= 1 and bf.layover is not None:
                            if dest_id == "harbin":
                                layover_tag, layover_detail = classify_harbin_layover(
                                    layover_minutes=bf.layover.minutes,
                                    airport_code=bf.layover.airport_code,
                                    city=bf.layover.city,
                                    start_dt=bf.layover.start_dt,
                                    end_dt=bf.layover.end_dt,
                                )
                            else:
                                hrs = bf.layover.minutes / 60.0
                                loc = bf.layover.city or bf.layover.airport_code
                                layover_detail = f"{loc} 轉機 {hrs:.1f}h"

                        title_suffix = f"・{layover_tag}" if (dest_id == "harbin" and opt_idx > 0 and layover_tag) else ""
                        item = {
                            "timestamp": run_timestamp,
                            "window_id": win_id,
                            "window": win_name,
                            "tier": tier_key,
                            "tier_label": tier_label,
                            "days": days,
                            "leave_hint": win.get("leave_hint", ""),
                            "depart_date": depart_date,
                            "return_date": return_date,
                            "travel_dates": travel_dates,
                            "core_dest_id": dest_id,
                            "core_dest_name": dest_name,
                            "core_dest_icon": dest_icon,
                            "proposal_type": "core",
                            "proposal_title": f"直飛核心：{ap['name']} ({code}){title_suffix}",
                            "route": route_str,
                            "entry_airport": code,
                            "exit_airport": code,
                            "status": "OPEN",
                            "filter_status": "RECOMMENDED",
                            "filter_reason": "核心機場直達" if core_ground_cost == 0 else f"核心門戶（含{core_ground_pass} NT${core_ground_cost:,}）",
                            "airline": " / ".join(bf.airlines),
                            "is_lcc": lcc,
                            "stops": bf.stops,
                            "flight_duration": format_duration(bf.duration_minutes),
                            "layover_tag": layover_tag,
                            "layover_detail": layover_detail,
                            "flight_price_twd": bf.per_person_price_twd,
                            "baggage_fee_twd": bag,
                            "ground_transport_twd": core_ground_cost,
                            "ground_transit_time": core_ground_time,
                            "ground_pass_name": core_ground_pass,
                            "route_highlights": ap.get("note", ""),
                            "effective_total_twd": eff_total,
                            "core_best_total_twd": eff_total,
                            "savings_vs_core_twd": 0,
                            "target_price_twd": target_price,
                            "hit_target": hit,
                            "search_url": res.search_url,
                        }
                        core_candidates.append(item)
                        tag_log = f" | {layover_tag} ({layover_detail})" if layover_tag else ""
                        print(
                            f"    核心 {code} ({ap['name']}): OPEN | 機票 NT${bf.per_person_price_twd:,} + 行李 NT${bag:,} + "
                            f"交通 NT${core_ground_cost:,} = NT${eff_total:,} ({'🎯達標' if hit == 'YES' else '未達標'}) | "
                            f"{item['airline']}{tag_log}"
                        )
                else:
                    item = {
                        "timestamp": run_timestamp,
                        "window_id": win_id,
                        "window": win_name,
                        "tier": tier_key,
                        "tier_label": tier_label,
                        "days": days,
                        "leave_hint": win.get("leave_hint", ""),
                        "depart_date": depart_date,
                        "return_date": return_date,
                        "travel_dates": travel_dates,
                        "core_dest_id": dest_id,
                        "core_dest_name": dest_name,
                        "core_dest_icon": dest_icon,
                        "proposal_type": "core",
                        "proposal_title": f"直飛核心：{ap['name']} ({code})",
                        "route": route_str,
                        "entry_airport": code,
                        "exit_airport": code,
                        "status": res.status,
                        "filter_status": res.status,
                        "filter_reason": res.note,
                        "airline": "",
                        "is_lcc": False,
                        "stops": "",
                        "flight_duration": "-",
                        "layover_tag": "",
                        "layover_detail": "",
                        "flight_price_twd": None,
                        "baggage_fee_twd": 0,
                        "ground_transport_twd": core_ground_cost,
                        "ground_transit_time": core_ground_time,
                        "ground_pass_name": core_ground_pass,
                        "route_highlights": ap.get("note", ""),
                        "effective_total_twd": None,
                        "core_best_total_twd": None,
                        "savings_vs_core_twd": None,
                        "target_price_twd": target_price,
                        "hit_target": "N/A",
                        "search_url": res.search_url,
                    }
                    core_candidates.append(item)
                    print(f"    核心 {code} ({ap['name']}): {res.status}")

            open_cores = [c for c in core_candidates if c["status"] == "OPEN" and c["effective_total_twd"] is not None]
            core_best_total: int | None = (
                min(c["effective_total_twd"] for c in open_cores) if open_cores else None
            )
            for c in core_candidates:
                c["core_best_total_twd"] = core_best_total
                csv_rows.append(c)

            if open_cores:
                for oc in sorted(open_cores, key=lambda x: x["effective_total_twd"]):
                    recommendations.append(oc)
            elif core_candidates:
                recommendations.append(core_candidates[0])

            # --- Step B: 跳板機場（物理時間過濾 + CP 值過濾） ---
            for hub in dest.get("hub_airports", []):
                hcode = hub["code"]
                one_way_hours = float(hub.get("one_way_transit_hours", 99.0))
                ground_cost = int(hub["ground_transport_twd"])
                ground_time = str(hub["ground_transit_time"])
                ground_pass = str(hub.get("ground_pass_name", "地面交通估算"))

                # 輕旅行（天數 <= 4 天）物理時間過濾：單程接駁 > 2 小時一律淘汰不顯示
                if should_reject_short_trip_hub(
                    days=days,
                    one_way_transit_hours=one_way_hours,
                    max_days=short_max_days,
                    max_hours=short_max_hours,
                ):
                    reason = (
                        f"輕旅行物理時間淘汰：{days}天行程，跳板 {hcode} 單程接駁 {one_way_hours:.1f}h "
                        f"> {short_max_hours:.1f}h 上限，直接淘汰不顯示"
                    )
                    filtered_out_hubs.append(
                        {
                            "core_dest_id": dest_id,
                            "core_dest_name": dest_name,
                            "window": win_name,
                            "route": f"{origin}-{hcode} → {dest_name}",
                            "filter_status": "FILTERED_TIME_LIMIT",
                            "filter_reason": reason,
                        }
                    )
                    print(f"    ❌ 跳板淘汰 {hcode} ({hub['name']}): {reason}")
                    continue

                if days <= short_max_days and not hub.get("short_trip_eligible", False):
                    continue
                if hub.get("min_days") and days < int(hub["min_days"]):
                    continue

                total_attempts += 1
                res = client.query(
                    trip="round-trip",
                    legs=[(depart_date, origin, hcode), (return_date, hcode, origin)],
                )
                if res.status == "NETWORK_ERROR":
                    network_error_count += 1
                if res.status != "OPEN" or res.best_flight is None:
                    print(f"    跳板 {hcode} ({hub['name']}): {res.status} (略過)")
                    continue

                bf = res.best_flight
                lcc = is_lcc_airline(bf.airlines, lcc_keywords)
                bag = compute_baggage_fee(
                    days=days,
                    is_lcc=lcc,
                    short_trip_max_days=short_max_days,
                    lcc_roundtrip_baggage_twd=lcc_rt_baggage,
                )
                eff_total = bf.per_person_price_twd + bag + ground_cost
                hit = "YES" if eff_total <= target_price else "NO"

                passed, savings_vs_core, reason = evaluate_hub_cp(
                    effective_total_twd=eff_total,
                    core_best_total_twd=core_best_total,
                    target_price_twd=target_price,
                    min_savings_twd=hub_min_savings,
                )

                hub_item = {
                    "timestamp": run_timestamp,
                    "window_id": win_id,
                    "window": win_name,
                    "tier": tier_key,
                    "tier_label": tier_label,
                    "days": days,
                    "leave_hint": win.get("leave_hint", ""),
                    "depart_date": depart_date,
                    "return_date": return_date,
                    "travel_dates": travel_dates,
                    "core_dest_id": dest_id,
                    "core_dest_name": dest_name,
                    "core_dest_icon": dest_icon,
                    "proposal_type": "hub",
                    "proposal_title": f"高 CP 跳板：{hub['name']} ({hcode}) → {dest_name}",
                    "route": f"{origin}-{hcode} → {dest_name}",
                    "entry_airport": hcode,
                    "exit_airport": hcode,
                    "status": "OPEN",
                    "filter_status": "RECOMMENDED" if passed else "FILTERED_LOW_CP",
                    "filter_reason": reason,
                    "airline": " / ".join(bf.airlines),
                    "is_lcc": lcc,
                    "stops": bf.stops,
                    "flight_duration": format_duration(bf.duration_minutes),
                    "layover_tag": "",
                    "layover_detail": "",
                    "flight_price_twd": bf.per_person_price_twd,
                    "baggage_fee_twd": bag,
                    "ground_transport_twd": ground_cost,
                    "one_way_transit_hours": one_way_hours,
                    "ground_transit_time": ground_time,
                    "ground_pass_name": ground_pass,
                    "route_highlights": f"由 {hub['name']} 進，搭 {ground_pass}（{ground_time}）前往 {dest_name}",
                    "effective_total_twd": eff_total,
                    "core_best_total_twd": core_best_total,
                    "savings_vs_core_twd": savings_vs_core,
                    "target_price_twd": target_price,
                    "hit_target": hit,
                    "search_url": res.search_url,
                }
                csv_rows.append(hub_item)
                if passed:
                    recommendations.append(hub_item)
                    print(
                        f"    ⚡ 跳板通過 {hcode}: 機票 NT${bf.per_person_price_twd:,} + 行李 NT${bag:,} + 交通 NT${ground_cost:,} "
                        f"= NT${eff_total:,} ({reason})"
                    )
                else:
                    filtered_out_hubs.append(hub_item)
                    print(
                        f"    ❌ 跳板過濾 {hcode}: 機票 NT${bf.per_person_price_twd:,} + 行李 NT${bag:,} + 交通 NT${ground_cost:,} "
                        f"= NT${eff_total:,} ({reason})"
                    )

            # --- Step C: 9~12 天連假延伸「不走回頭路開口大環線」 ---
            if allow_open_jaw:
                for loop in dest.get("open_jaw_loops", []):
                    entry_c = loop["entry"]
                    exit_c = loop["exit"]
                    g_cost = int(loop["ground_transport_twd"])
                    g_time = str(loop["ground_transit_time"])
                    g_pass = str(loop.get("ground_pass_name", "跨區交通估算"))
                    total_attempts += 1

                    st, f_price, bag, airline_str, lcc, stops, dur_str, url, mode = evaluate_open_jaw(
                        client=client,
                        origin=origin,
                        entry_code=entry_c,
                        exit_code=exit_c,
                        depart_date=depart_date,
                        return_date=return_date,
                        add_lcc_baggage=add_lcc_baggage,
                        lcc_keywords=lcc_keywords,
                        lcc_rt_baggage=lcc_rt_baggage,
                        lcc_ow_baggage=lcc_ow_baggage,
                    )
                    if st == "NETWORK_ERROR":
                        network_error_count += 1
                    if st != "OPEN" or f_price is None:
                        print(f"    🌟 大環線 {entry_c}/{exit_c}: {st}")
                        continue

                    eff_total = f_price + bag + g_cost
                    loop_budget_cap = target_price + 12000
                    passed = eff_total <= loop_budget_cap
                    hit = "YES" if eff_total <= target_price else "NO"
                    savings = (core_best_total - eff_total) if core_best_total is not None else None
                    reason = (
                        f"9~12天不走回頭路開口大環線（{mode} 組合）"
                        if passed
                        else f"開口大環線含交通總價 NT${eff_total:,} 超過合理上限 NT${loop_budget_cap:,}，暫不推薦"
                    )
                    loop_item = {
                        "timestamp": run_timestamp,
                        "window_id": win_id,
                        "window": win_name,
                        "tier": tier_key,
                        "tier_label": tier_label,
                        "days": days,
                        "leave_hint": win.get("leave_hint", ""),
                        "depart_date": depart_date,
                        "return_date": return_date,
                        "travel_dates": travel_dates,
                        "core_dest_id": dest_id,
                        "core_dest_name": dest_name,
                        "core_dest_icon": dest_icon,
                        "proposal_type": "open_jaw",
                        "proposal_title": loop["name"],
                        "route": f"{origin}→{entry_c} / {exit_c}→{origin}",
                        "entry_airport": entry_c,
                        "exit_airport": exit_c,
                        "status": "OPEN",
                        "filter_status": "RECOMMENDED" if passed else "FILTERED_LOW_CP",
                        "filter_reason": reason,
                        "airline": airline_str,
                        "is_lcc": lcc,
                        "stops": stops,
                        "flight_duration": dur_str,
                        "layover_tag": "",
                        "layover_detail": "",
                        "flight_price_twd": f_price,
                        "baggage_fee_twd": bag,
                        "ground_transport_twd": g_cost,
                        "ground_transit_time": g_time,
                        "ground_pass_name": g_pass,
                        "route_highlights": loop.get("route_highlights", ""),
                        "effective_total_twd": eff_total,
                        "core_best_total_twd": core_best_total,
                        "savings_vs_core_twd": savings,
                        "target_price_twd": target_price,
                        "hit_target": hit,
                        "search_url": url,
                    }
                    csv_rows.append(loop_item)
                    if passed:
                        recommendations.append(loop_item)
                        print(
                            f"    🌟 大環線推薦 {entry_c}/{exit_c}: 機票 NT${f_price:,} + 行李 NT${bag:,} + 交通 NT${g_cost:,} "
                            f"= NT${eff_total:,} | {airline_str}"
                        )
                    else:
                        filtered_out_hubs.append(loop_item)
                        print(f"    ❌ 大環線超預算 {entry_c}/{exit_c}: NT${eff_total:,}")

    if total_attempts > 0 and network_error_count == total_attempts:
        print("\n[錯誤] 所有連線皆失敗，未覆寫紀錄檔，請確認網路狀態。", file=sys.stderr)
        return 1

    open_recs = [r for r in recommendations if r["status"] == "OPEN"]
    payload = {
        "meta": {
            "updated_at": run_timestamp,
            "origin": origin,
            "adults": int(defaults.get("adults", 2)),
            "seat": str(defaults.get("seat", "economy")),
            "max_stops": int(defaults.get("max_stops", 1)),
            "hub_min_savings_twd": hub_min_savings,
            "short_trip_max_days": short_max_days,
            "short_trip_max_one_way_hub_transit_hours": short_max_hours,
            "lcc_roundtrip_baggage_twd": lcc_rt_baggage,
            "china_blackout": blackout,
            "http_calls_made": client.http_calls,
        },
        "summary": {
            "core_destination_count": len(core_destinations),
            "window_count": len(windows),
            "recommended_open": len(open_recs),
            "hit_target_count": sum(1 for r in open_recs if r["hit_target"] == "YES"),
            "hub_passed_count": sum(1 for r in open_recs if r["proposal_type"] == "hub"),
            "open_jaw_count": sum(1 for r in open_recs if r["proposal_type"] == "open_jaw"),
            "filtered_out_count": len(filtered_out_hubs),
            "not_open_core_count": sum(1 for r in recommendations if r["status"] != "OPEN"),
        },
        "core_destinations": [
            {
                "id": did,
                "rank": d["rank"],
                "name": d["name"],
                "subtitle": d["subtitle"],
                "country": d["country"],
                "icon": d["icon"],
                "core_airports": [a["code"] for a in d.get("core_airports", [])],
                "hub_airports": [h["code"] for h in d.get("hub_airports", [])],
            }
            for did, d in sorted(core_destinations.items(), key=lambda kv: kv[1]["rank"])
        ],
        "duration_tiers": tiers,
        "windows": [
            {
                "id": w["id"],
                "name": w["name"],
                "tier": w["tier"],
                "days": w["days"],
                "depart_date": w["depart_date"],
                "return_date": w["return_date"],
                "leave_hint": w.get("leave_hint", ""),
            }
            for w in windows
        ],
        "recommendations": recommendations,
        "filtered_out_hubs": filtered_out_hubs,
    }

    append_to_history_csv(csv_rows, HISTORY_CSV_PATH)
    DASHBOARD_JSON_PATH.write_text(json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")
    generate_daily_digest(payload=payload, digest_path=DIGEST_MD_PATH)
    inject_data_into_index_html(payload, INDEX_HTML_PATH)

    print("\n" + "=" * 78)
    print(f"完成！實際發出 {client.http_calls} 次 HTTP 查詢（已自動去重快取）")
    print(
        f"- 推薦可用方案：{len(open_recs)} 筆（達標 {payload['summary']['hit_target_count']} 筆、"
        f"高 CP 跳板 {payload['summary']['hub_passed_count']} 筆、開口大環線 {payload['summary']['open_jaw_count']} 筆）"
    )
    print(f"- 已自動過濾淘汰跳板：{len(filtered_out_hubs)} 筆")
    print(f"- 已更新：{HISTORY_CSV_PATH.name} / {DIGEST_MD_PATH.name} / {DASHBOARD_JSON_PATH.name} / {INDEX_HTML_PATH.name}")
    print("=" * 78)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
