"""
0 Token 規則自檢腳本 (validate_rules.py) — 依據 SPEC.md 唯一基準驗證

用途：
- 預設執行：檢查 SPEC.md、travel_network.yaml 與 fetch_prices.py 核心邏輯單元測試。
- 加上 --check-output：額外檢查產出的 dashboard_data.json 與 index.html，確保：
  1. 六大生活圈完整且無無關目的地。
  2. 純機票分級（<15,000 SWEET_SPOT / 15,000~19,999 ACCEPTABLE / >=20,000 OVER_BUDGET 預設隱藏）100% 精準，且絕不把當地交通費混算進機票上限。
  3. 當地交通參考費正確（米子 YGJ=0、岡山 OKJ=1200、東京進東北=6500、關西進北陸=3800、哈大高鐵=600、川青鐵路=1100）。
  4. <=4 天輕旅行絕不出現單程接駁 >2.5h 的遠端跳板。
  5. 中轉標籤（順暢轉機 / 順遊中轉城 / 過夜轉機計畫）與過夜詳情完整無缺。
"""

from __future__ import annotations

import argparse
import json
import sys
from datetime import datetime
from pathlib import Path

import yaml

import fetch_prices as fp

BASE_DIR = Path(__file__).resolve().parent
SPEC_PATH = BASE_DIR / "SPEC.md"
NETWORK_CONFIG_PATH = BASE_DIR / "travel_network.yaml"
DASHBOARD_JSON_PATH = BASE_DIR / "dashboard_data.json"
INDEX_HTML_PATH = BASE_DIR / "index.html"

EXPECTED_ZONE_IDS = {"tohoku", "hokuriku", "sanin", "hokkaido", "cn_northeast", "sichuan"}
FORBIDDEN_AIRPORTS = {"OKA", "ICN", "GMP", "HKG", "MFM", "BKK", "DMK", "SIN", "KUL", "SGN"}


def assert_true(cond: bool, msg: str, failures: list[str]) -> None:
    if not cond:
        failures.append(msg)


def validate_config_and_logic() -> list[str]:
    failures: list[str] = []

    assert_true(SPEC_PATH.exists(), f"缺少唯一基準規格書：{SPEC_PATH}", failures)
    if not NETWORK_CONFIG_PATH.exists():
        return [*failures, f"找不到設定檔：{NETWORK_CONFIG_PATH}"]

    with NETWORK_CONFIG_PATH.open("r", encoding="utf-8") as f:
        cfg = yaml.safe_load(f)

    rules = cfg.get("rules", {})
    zones = cfg.get("living_zones", {})
    windows = cfg.get("windows", [])

    # 1. 六大生活圈鎖定與關鍵機場檢核
    assert_true(
        set(zones.keys()) == EXPECTED_ZONE_IDS,
        f"生活圈必須嚴格為 6 大生活圈 {sorted(EXPECTED_ZONE_IDS)}，目前為 {sorted(zones.keys())}",
        failures,
    )

    required_airports = {
        "tohoku": {"SDJ", "FKS", "AOJ", "AXT", "HNA", "TYO", "CTS"},
        "hokuriku": {"NGO", "KMQ", "TOY", "KIX", "TYO"},
        "sanin": {"YGJ", "OKJ", "HIJ", "TAK", "FUK", "KIX"},
        "hokkaido": {"CTS", "HKD", "AKJ"},
        "cn_northeast": {"HRB", "CGQ", "SHE", "HET", "HLD"},
        "sichuan": {"TFU", "CTU", "CKG"},
    }
    for zid, req_codes in required_airports.items():
        z = zones.get(zid, {})
        all_aps = [
            *z.get("core_airports", []),
            *z.get("peripheral_airports", []),
            *z.get("hub_airports", []),
        ]
        found_codes = {a["code"] for a in all_aps}
        missing = req_codes - found_codes
        assert_true(not missing, f"生活圈 {zid} 缺少 SPEC 規定機場：{sorted(missing)}", failures)
        for a in all_aps:
            assert_true(
                a["code"] not in FORBIDDEN_AIRPORTS,
                f"生活圈 {zid} 含有無關機場 {a['code']}",
                failures,
            )

    # 2. 當地交通參考費關鍵數值驗證
    sanin_aps = {a["code"]: a for a in zones["sanin"]["core_airports"]}
    assert_true(sanin_aps["YGJ"]["local_transport_ref_twd"] == 0, "米子 YGJ 當地參考交通費須為 0", failures)
    assert_true(sanin_aps["OKJ"]["local_transport_ref_twd"] == 1200, "岡山 OKJ 當地參考交通費須為 1200", failures)
    assert_true(
        "JR 山陰岡山券" in sanin_aps["OKJ"]["local_transport_ref_label"],
        "岡山 OKJ 參考標籤須包含 JR 山陰岡山券",
        failures,
    )

    tohoku_hubs = {a["code"]: a for a in zones["tohoku"]["hub_airports"]}
    assert_true(tohoku_hubs["TYO"]["local_transport_ref_twd"] == 6500, "東京進東北 JR 東北周遊券參考費須為 6500", failures)

    hoku_hubs = {a["code"]: a for a in zones["hokuriku"]["hub_airports"]}
    assert_true(hoku_hubs["KIX"]["local_transport_ref_twd"] == 3800, "關西進北陸 JR 關西北陸券參考費須為 3800", failures)

    cn_ne_periph = {a["code"]: a for a in zones["cn_northeast"]["peripheral_airports"]}
    assert_true(cn_ne_periph["CGQ"]["local_transport_ref_twd"] == 600, "哈爾濱-長春哈大高鐵參考費須為 600", failures)

    sichuan_tfu = {a["code"]: a for a in zones["sichuan"]["core_airports"]}["TFU"]
    assert_true(
        sichuan_tfu["local_transport_ref_by_tier"]["medium_5_9"]["twd"] == 1100,
        "成都-九寨川青鐵路高鐵參考費須為 1100",
        failures,
    )

    # 3. 純機票價格分級與硬上限單元測試（獨立於當地交通費）
    assert_true(int(rules.get("sweet_spot_max_twd", 0)) == 14999, "sweet_spot_max_twd 須為 14999", failures)
    assert_true(int(rules.get("hard_cap_twd", 0)) == 20000, "hard_cap_twd 須為 20000", failures)
    assert_true(fp.classify_airfare_tier(14999) == "SWEET_SPOT", "14,999 應為 SWEET_SPOT", failures)
    assert_true(fp.classify_airfare_tier(15000) == "ACCEPTABLE", "15,000 應為 ACCEPTABLE", failures)
    assert_true(fp.classify_airfare_tier(19999) == "ACCEPTABLE", "19,999 應為 ACCEPTABLE", failures)
    assert_true(fp.classify_airfare_tier(20000) == "OVER_BUDGET", "20,000 應為 OVER_BUDGET", failures)
    assert_true(fp.classify_airfare_tier(None) == "NOT_OPEN_YET", "None 應為 NOT_OPEN_YET", failures)

    # 4. 輕旅行（<= 4 天）單程接駁 > 2.5 小時跳板過濾單元測試
    assert_true(
        int(rules.get("short_trip_max_days", 0)) == 4
        and float(rules.get("short_trip_max_one_way_hub_transit_hours", 0)) == 2.5,
        "rules 須設定 short_trip_max_days=4 且 short_trip_max_one_way_hub_transit_hours=2.5",
        failures,
    )
    assert_true(fp.should_reject_short_trip_hub(days=4, one_way_transit_hours=2.6) is True, "4天 + 2.6h 跳板必須淘汰", failures)
    assert_true(fp.should_reject_short_trip_hub(days=4, one_way_transit_hours=2.5) is False, "4天 + 2.5h 不應淘汰", failures)
    assert_true(fp.should_reject_short_trip_hub(days=8, one_way_transit_hours=4.0) is False, "8天不應受 <=4天 2.5h 限制", failures)

    # 5. 行李規則單元測試
    assert_true(fp.compute_baggage_fee(days=4, is_lcc=True) == 0, "<=4天廉航行李費須為 0", failures)
    assert_true(fp.compute_baggage_fee(days=5, is_lcc=True) == 2600, ">=5天廉航行李費須為 2600", failures)
    assert_true(fp.compute_baggage_fee(days=9, is_lcc=False) == 0, "傳統航空行李費須為 0", failures)

    # 6. 遠期 28h 放寬、單程限定鐵律與 1 日順遊動線單元測試
    layover_cfg = rules.get("layover", {})
    assert_true(int(layover_cfg.get("max_layover_minutes", 0)) == 1680, "max_layover_minutes 須放寬至 1680 (28h)", failures)
    assert_true(float(layover_cfg.get("single_stopover_min_hours", 0)) == 12.0, "single_stopover_min_hours 須為 12.0", failures)
    assert_true(float(layover_cfg.get("single_stopover_max_hours", 0)) == 28.0, "single_stopover_max_hours 須為 28.0", failures)
    assert_true(float(layover_cfg.get("other_direction_max_hours", 0)) == 6.0, "other_direction_max_hours 須為 6.0", failures)

    # 單程限定鐵律單元測試
    v1, d1, _ = fp.evaluate_roundtrip_layover_combo(2.5, 18.0)
    assert_true(v1 == "SINGLE_STOPOVER_OK" and d1 == "回程順遊（最推薦）", f"去2.5h/回18h 應為回程順遊（最推薦）：{v1}/{d1}", failures)
    v2, d2, _ = fp.evaluate_roundtrip_layover_combo(16.0, 4.0)
    assert_true(v2 == "SINGLE_STOPOVER_OK" and d2 == "去程順遊", f"去16h/回4h 應為去程順遊：{v2}/{d2}", failures)
    v3, _, _ = fp.evaluate_roundtrip_layover_combo(14.0, 15.0)
    assert_true(v3 == "REJECT_BOTH_LONG", f"去14h/回15h 兩趟都 >12h 必須淘汰：{v3}", failures)
    v4, _, _ = fp.evaluate_roundtrip_layover_combo(16.0, 8.0)
    assert_true(v4 == "REJECT_OTHER_TOO_LONG", f"去16h/回8h (另一趟 >6h) 必須淘汰：{v4}", failures)
    v5, _, _ = fp.evaluate_roundtrip_layover_combo(29.0, 2.0)
    assert_true(v5 == "REJECT_OVER_28H", f"單程 29h (>28h) 必須淘汰：{v5}", failures)

    p_smooth = fp.build_layover_plan(
        layover_minutes=210,
        airport_code="CAN",
        city="廣州市",
        start_dt=datetime(2027, 6, 5, 16, 0),
        end_dt=datetime(2027, 6, 5, 19, 30),
        airlines=["中國南方航空"],
    )
    assert_true(p_smooth["tag"] == "[⚡ 順暢轉機]", f"3.5h 應為 [⚡ 順暢轉機]，實際：{p_smooth['tag']}", failures)

    # 測試 5 大中轉城市 1 日順遊動線
    city_expect = {
        "SZX": "蛇口海上世界",
        "CAN": "珠江新城",
        "PEK": "前門大街",
        "PVG": "外灘",
        "TFU": "太古里",
    }
    for acode, expected_kw in city_expect.items():
        p_stop = fp.build_layover_plan(
            layover_minutes=18 * 60,
            airport_code=acode,
            city="",
            start_dt=datetime(2027, 6, 5, 9, 0),
            end_dt=datetime(2027, 6, 6, 3, 0),
            airlines=["中國南方航空"],
            direction_label="回程順遊（最推薦）",
            other_leg_hours=3.0,
            guides_cfg=rules.get("transit_city_guides"),
        )
        assert_true(
            p_stop["tag"] == "[🌆 單程順遊中轉・可玩1天]"
            and p_stop["direction_label"] == "回程順遊（最推薦）"
            and expected_kw in p_stop["metro_route"]
            and bool(p_stop["airline_policy"]),
            f"{acode} 18h 單程順遊應含 {expected_kw} 與住宿提醒：{p_stop}",
            failures,
        )

    p_other = fp.build_layover_plan(
        layover_minutes=15 * 60,
        airport_code="CGO",
        city="鄭州市",
        start_dt=datetime(2027, 6, 5, 8, 30),
        end_dt=datetime(2027, 6, 5, 23, 30),
        airlines=["中國南方航空"],
        direction_label="去程順遊",
        other_leg_hours=2.5,
        guides_cfg=rules.get("transit_city_guides"),
    )
    assert_true(
        p_other["tag"] == "[🌆 單程順遊中轉・可玩1天]" and "機場快線進市區半日遊" in p_other["metro_route"],
        f"其他中轉城 15h 應帶出機場快線半日遊提示：{p_other}",
        failures,
    )

    p_night = fp.build_layover_plan(
        layover_minutes=635,
        airport_code="PVG",
        city="上海",
        start_dt=datetime(2027, 6, 5, 20, 5),
        end_dt=datetime(2027, 6, 6, 6, 40),
        airlines=["中國南方航空"],
    )
    assert_true(
        p_night["tag"] == "[🌙 過夜轉機計畫]"
        and bool(p_night["time_window"])
        and "南方航空" in p_night["airline_policy"]
        and bool(p_night["lodging_advice"]),
        f"10.6h 過夜轉機應為 [🌙 過夜轉機計畫] 且含三項詳情：{p_night}",
        failures,
    )

    # 7. 中國十一連假避開驗證 + 3–5天輕旅行 (4月/5月/11月) 與雙切入日防漏抓檢查
    small_months_by_zone: dict[str, set[str]] = {zid: set() for zid in EXPECTED_ZONE_IDS}
    for w in windows:
        if w.get("tier") == "small_3_5":
            mk = str(w.get("month_key") or str(w["depart_date"])[:7])
            pairs = w.get("date_pairs") or []
            assert_true(
                len(pairs) >= 2,
                f"3–5天輕旅行 {w['name']} 須同時設定週五去與週六去兩組 date_pairs",
                failures,
            )
            dep_weekdays = {datetime.fromisoformat(str(p["depart"])).weekday() for p in pairs}
            assert_true(
                4 in dep_weekdays and 5 in dep_weekdays,
                f"3–5天輕旅行 {w['name']} 須包含週五 (Fri) 與週六 (Sat) 兩組切入日：{pairs}",
                failures,
            )
            for zid in w.get("zones", []):
                if zid in small_months_by_zone:
                    small_months_by_zone[zid].add(mk)

        for zid in w.get("zones", []):
            if zid in zones and zones[zid].get("country") == "CN":
                assert_true(
                    not fp.dates_overlap(w["depart_date"], w["return_date"], "2027-09-30", "2027-10-07"),
                    f"大陸生活圈 {zid} 時間窗 {w['name']} 與 9/30~10/7 十一連假重疊",
                    failures,
                )

    for zid, months in small_months_by_zone.items():
        missing_m = {"2027-04", "2027-05", "2027-11"} - months
        assert_true(
            not missing_m,
            f"生活圈 {zid} 缺少 3–5天輕旅行檔期月份：{sorted(missing_m)}",
            failures,
        )

    # 8. 雙切入日取最低價單元測試（避免廉航星期幾沒飛被 >2萬轉機票誤殺）
    p_fri = {"depart": "2027-04-16", "return": "2027-04-19", "label": "週五去～週一回"}
    p_sat = {"depart": "2027-04-17", "return": "2027-04-20", "label": "週六去～週二回"}
    res_fri = fp.FetchResult(
        status="OPEN",
        best_flight=fp.FlightOption(airlines=["星宇航空"], stops=1, duration_minutes=400, total_price_twd=47216, per_person_price_twd=23608, bucket="best"),
    )
    res_sat = fp.FetchResult(
        status="OPEN",
        best_flight=fp.FlightOption(airlines=["台灣虎航"], stops=0, duration_minutes=155, total_price_twd=18324, per_person_price_twd=9162, bucket="best"),
    )
    win_pair, win_res = fp.pick_best_date_pair_result(
        [(p_fri, res_fri), (p_sat, res_sat)],
        days=4,
        short_max_days=4,
        lcc_keywords=rules.get("lcc_airlines", []),
        lcc_rt_baggage=2600,
    )
    assert_true(
        win_pair["depart"] == "2027-04-17" and win_res.best_flight is not None and win_res.best_flight.per_person_price_twd == 9162,
        f"雙切入日比價應選週六去 NT$9,162，實際：{win_pair}",
        failures,
    )

    # 9. 大陸生活圈 TPE+TSA 雙起點、max_stops=2 與分開開票兩岸直飛門戶檢查
    cn_rules = rules.get("china_rules", {})
    assert_true(
        set(cn_rules.get("origins", [])) == {"TPE", "TSA"},
        f"china_rules.origins 須同時包含 TPE 與 TSA：{cn_rules.get('origins')}",
        failures,
    )
    assert_true(
        int(cn_rules.get("max_stops", 0)) == 2,
        f"china_rules.max_stops 須放寬至 2：{cn_rules.get('max_stops')}",
        failures,
    )
    assert_true(
        "30~60" in str(cn_rules.get("fare_tip", "")),
        "china_rules.fare_tip 須說明大陸國內段 3~4 折特價艙於出發前 30~60 天釋出",
        failures,
    )
    gw_codes = {(g["origin"], g["destination"]) for g in cn_rules.get("split_ticket_gateways", [])}
    for req_gw in [("TPE", "PVG"), ("TSA", "SHA"), ("TPE", "SZX"), ("TSA", "TFU")]:
        assert_true(
            req_gw in gw_codes,
            f"china_rules.split_ticket_gateways 缺少兩岸直飛門戶 {req_gw}",
            failures,
        )
    for cn_zid in ("cn_northeast", "sichuan"):
        cz = zones.get(cn_zid, {})
        assert_true(
            set(cz.get("origins", [])) == {"TPE", "TSA"} and int(cz.get("max_stops", 0)) == 2,
            f"大陸生活圈 {cn_zid} 須設定 origins=[TPE, TSA] 且 max_stops=2",
            failures,
        )

    return failures


def validate_outputs() -> list[str]:
    failures: list[str] = []
    if not DASHBOARD_JSON_PATH.exists():
        return [f"找不到輸出檔：{DASHBOARD_JSON_PATH}"]
    if not INDEX_HTML_PATH.exists():
        return [f"找不到單一入口網頁：{INDEX_HTML_PATH}"]

    html_text = INDEX_HTML_PATH.read_text(encoding="utf-8")
    assert_true("window.DASHBOARD_DATA = {" in html_text, "index.html 尚未內嵌 window.DASHBOARD_DATA", failures)
    assert_true('id="monthFilterRow"' in html_text, "index.html 缺少第三排【出發月份／檔期】篩選器 (monthFilterRow)", failures)

    payload = json.loads(DASHBOARD_JSON_PATH.read_text(encoding="utf-8"))
    assert_true(
        isinstance(payload.get("month_filters"), list) and len(payload["month_filters"]) >= 5,
        "dashboard_data.json 缺少 month_filters 月份清單",
        failures,
    )
    proposals = payload.get("proposals", [])

    for r in proposals:
        assert_true(r.get("zone_id") in EXPECTED_ZONE_IDS, f"出現非 6 大生活圈項目：{r.get('zone_id')}", failures)
        assert_true(
            bool(r.get("month_key")) and bool(r.get("month_label")),
            f"方案缺少 month_key / month_label：{r.get('window')} {r.get('route')}",
            failures,
        )

        # 硬上限驗證：預設可見清單絕不可包含 >= 20,000 的純機票
        if r.get("status") == "OPEN":
            fare = int(r["airfare_with_baggage_twd"])
            assert_true(
                fare == int(r["flight_price_twd"]) + int(r["baggage_fee_twd"]),
                f"純機票計算誤混當地交通費：{r['route']} ({fare} != {r['flight_price_twd']} + {r['baggage_fee_twd']})",
                failures,
            )
            assert_true(
                fare < 20000 and r.get("price_tier") in ("SWEET_SPOT", "ACCEPTABLE"),
                f"違規！>= NT$20,000 的 OVER_BUDGET 機票出現在預設清單：{r['route']} NT${fare}",
                failures,
            )

        # <=4 天不可出現 >2.5h 的長線樞紐跳板
        if r.get("airport_role") == "hub" and int(r.get("days", 0)) <= 4:
            ow_h = float(r.get("one_way_transit_hours", 99.0))
            assert_true(
                ow_h <= 2.5,
                f"違規！<=4 天輕旅行出現單程接駁 {ow_h}h > 2.5h 的跳板：{r['route']}",
                failures,
            )

        # 檢查單程轉機不可 > 28h，且單程順遊中轉必須含方向標註與 1 日動線
        lp = r.get("layover_plan") or {}
        if lp.get("hours"):
            assert_true(
                float(lp["hours"]) <= 28.0,
                f"違規！出現超過 28h 的無效滯留票：{r['route']} ({lp['hours']}h)",
                failures,
            )
        if lp.get("kind") == "single_stopover":
            assert_true(
                lp.get("tag") == "[🌆 單程順遊中轉・可玩1天]"
                and lp.get("direction_label") in ("去程順遊", "回程順遊（最推薦）")
                and bool(lp.get("metro_route")),
                f"單程順遊中轉缺少方向標註或 1 日動線：{r['route']} {lp}",
                failures,
            )

        # 過夜轉機必須含完整三項計畫詳情
        if r.get("layover_tag") == "[🌙 過夜轉機計畫]":
            assert_true(
                bool(lp.get("time_window")) and bool(lp.get("airline_policy")) and bool(lp.get("lodging_advice")),
                f"過夜轉機缺少詳情：{r['route']} {lp}",
                failures,
            )

        # 大陸生活圈卡片必須含「大陸遠期票價特性提示」
        if r.get("zone_id") in ("cn_northeast", "sichuan"):
            assert_true(
                "30~60" in str(r.get("china_fare_tip", "")),
                f"大陸卡片缺少 30~60 天遠期票價特性提示：{r.get('window')} {r.get('route')}",
                failures,
            )

    return failures


def main() -> int:
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    if hasattr(sys.stderr, "reconfigure"):
        sys.stderr.reconfigure(encoding="utf-8", errors="replace")

    parser = argparse.ArgumentParser(description="2027 機票追蹤系統 0 Token 規則自檢 (SPEC.md)")
    parser.add_argument("--check-output", action="store_true", help="額外檢查 dashboard_data.json 與 index.html")
    args = parser.parse_args()

    print("[validate_rules.py] 依據 SPEC.md 開始 0 Token 自檢...")
    failures = validate_config_and_logic()
    if args.check_output:
        failures.extend(validate_outputs())

    if failures:
        print(f"[FAIL] 發現 {len(failures)} 項違規：", file=sys.stderr)
        for i, msg in enumerate(failures, 1):
            print(f"  {i}. {msg}", file=sys.stderr)
        return 1

    scope = "SPEC + 設定檔 + 核心邏輯 + 輸出產物" if args.check_output else "SPEC + 設定檔 + 核心邏輯"
    print(f"[PASS] 全部自檢通過！（檢查範圍：{scope}，0 Token 耗用）")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
