"""
0 Token 規則自檢腳本 (validate_rules.py)

用途：
- 零 API、零 Token、純本機規則驗證，供 run_daily.bat 每日排程於抓價前後自動把關。
- 預設執行：檢查 travel_network.yaml 設定與 fetch_prices.py 核心業務邏輯單元測試。
- 加上 --check-output：額外檢查產出的 dashboard_data.json 與 index.html 是否 100% 符合所有規則。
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
NETWORK_CONFIG_PATH = BASE_DIR / "travel_network.yaml"
DASHBOARD_JSON_PATH = BASE_DIR / "dashboard_data.json"
INDEX_HTML_PATH = BASE_DIR / "index.html"

EXPECTED_CORE_IDS = {"harbin", "chengdu", "tohoku", "hokuriku", "sanin", "hokkaido"}
FORBIDDEN_AIRPORTS = {"OKA", "ICN", "GMP", "HKG", "MFM", "BKK", "DMK", "SIN", "KUL", "SGN"}


def assert_true(cond: bool, msg: str, failures: list[str]) -> None:
    if not cond:
        failures.append(msg)


def validate_config_and_logic() -> list[str]:
    failures: list[str] = []

    if not NETWORK_CONFIG_PATH.exists():
        return [f"找不到設定檔：{NETWORK_CONFIG_PATH}"]

    with NETWORK_CONFIG_PATH.open("r", encoding="utf-8") as f:
        cfg = yaml.safe_load(f)

    rules = cfg.get("rules", {})
    core_dests = cfg.get("core_destinations", {})
    windows = cfg.get("windows", [])

    # 1. 嚴格鎖定 6 大核心目的地
    actual_ids = set(core_dests.keys())
    assert_true(
        actual_ids == EXPECTED_CORE_IDS,
        f"核心目的地必須嚴格為 6 大核心 {sorted(EXPECTED_CORE_IDS)}，目前為 {sorted(actual_ids)}",
        failures,
    )

    for did, d in core_dests.items():
        for ap in d.get("core_airports", []):
            assert_true(
                ap["code"] not in FORBIDDEN_AIRPORTS,
                f"{did} 核心機場包含無關機場 {ap['code']}",
                failures,
            )
        for hub in d.get("hub_airports", []):
            assert_true(
                hub["code"] not in FORBIDDEN_AIRPORTS,
                f"{did} 跳板機場包含無關機場 {hub['code']}",
                failures,
            )
            assert_true(
                isinstance(hub.get("one_way_transit_hours"), (int, float))
                and hub["one_way_transit_hours"] > 0,
                f"{did} 跳板 {hub['code']} 缺少正數 one_way_transit_hours",
                failures,
            )
            assert_true(
                isinstance(hub.get("ground_transport_twd"), (int, float))
                and hub["ground_transport_twd"] > 0,
                f"{did} 跳板 {hub['code']} 必須有正數地面交通費 ground_transport_twd",
                failures,
            )

    # 2. 山陰地理成本規則：僅 YGJ=0，OKJ 強制 +1200 且含特急八雲號/超級因幡號 2~3 小時說明
    sanin = core_dests.get("sanin", {})
    sanin_cores = {ap["code"]: ap for ap in sanin.get("core_airports", [])}
    assert_true("YGJ" in sanin_cores, "山陰缺少核心機場 YGJ (米子)", failures)
    assert_true("OKJ" in sanin_cores, "山陰缺少核心機場 OKJ (岡山)", failures)
    if "YGJ" in sanin_cores:
        assert_true(
            int(sanin_cores["YGJ"].get("ground_transport_twd", -1)) == 0,
            f"山陰米子 YGJ 交通費必須為 0，目前為 {sanin_cores['YGJ'].get('ground_transport_twd')}",
            failures,
        )
    if "OKJ" in sanin_cores:
        okj = sanin_cores["OKJ"]
        assert_true(
            int(okj.get("ground_transport_twd", -1)) == 1200,
            f"山陰岡山 OKJ 交通費必須強制為 1200，目前為 {okj.get('ground_transport_twd')}",
            failures,
        )
        assert_true(
            "山陰" in str(okj.get("ground_pass_name", "")) and "岡山" in str(okj.get("ground_pass_name", "")),
            f"OKJ ground_pass_name 須包含 JR 山陰＆岡山周遊券：{okj.get('ground_pass_name')}",
            failures,
        )
        transit_txt = str(okj.get("ground_transit_time", ""))
        assert_true(
            "八雲號" in transit_txt and "超級因幡號" in transit_txt and "2~3" in transit_txt,
            f"OKJ ground_transit_time 須說明特急八雲號/超級因幡號車程 2~3 小時：{transit_txt}",
            failures,
        )

    # 3. 輕旅行（<= 4 天）物理時間過濾規則 + 單元測試
    assert_true(
        int(rules.get("short_trip_max_days", 0)) == 4
        and float(rules.get("short_trip_max_one_way_hub_transit_hours", 0)) == 2.0,
        "rules 須設定 short_trip_max_days=4 且 short_trip_max_one_way_hub_transit_hours=2.0",
        failures,
    )
    assert_true(
        fp.should_reject_short_trip_hub(days=4, one_way_transit_hours=2.5) is True,
        "單元測試失敗：4天行程 + 單程接駁 2.5h 跳板必須被淘汰",
        failures,
    )
    assert_true(
        fp.should_reject_short_trip_hub(days=3, one_way_transit_hours=2.1) is True,
        "單元測試失敗：3天行程 + 單程接駁 2.1h 跳板必須被淘汰",
        failures,
    )
    assert_true(
        fp.should_reject_short_trip_hub(days=4, one_way_transit_hours=2.0) is False,
        "單元測試失敗：4天行程 + 單程接駁 2.0h 不應誤殺",
        failures,
    )
    assert_true(
        fp.should_reject_short_trip_hub(days=8, one_way_transit_hours=3.5) is False,
        "單元測試失敗：8天行程不應套用輕旅行 2h 限制",
        failures,
    )

    # 4. 哈爾濱 1 次轉機標籤化單元測試
    tag_smooth, _ = fp.classify_harbin_layover(
        layover_minutes=140,
        airport_code="CAN",
        city="廣州市",
        start_dt=datetime(2027, 6, 5, 17, 15),
        end_dt=datetime(2027, 6, 5, 19, 35),
    )
    assert_true(
        tag_smooth == "[⚡ 順暢轉機]",
        f"哈爾濱 2.3h 轉機應為 [⚡ 順暢轉機]，實際：{tag_smooth}",
        failures,
    )

    tag_smooth_edge, _ = fp.classify_harbin_layover(
        layover_minutes=270,
        airport_code="SZX",
        city="深圳市",
        start_dt=datetime(2027, 6, 5, 12, 0),
        end_dt=datetime(2027, 6, 5, 16, 30),
    )
    assert_true(
        tag_smooth_edge == "[⚡ 順暢轉機]",
        f"哈爾濱 4.5h 轉機應為 [⚡ 順暢轉機]，實際：{tag_smooth_edge}",
        failures,
    )

    for code, cname in [("SZX", "深圳市"), ("CAN", "廣州市"), ("PEK", "北京市")]:
        tag_city, _ = fp.classify_harbin_layover(
            layover_minutes=15 * 60,
            airport_code=code,
            city=cname,
            start_dt=datetime(2027, 6, 5, 8, 30),
            end_dt=datetime(2027, 6, 5, 23, 30),
        )
        assert_true(
            tag_city == "[🌆 順遊中轉城]",
            f"哈爾濱 {cname}({code}) 白天 15h 轉機應為 [🌆 順遊中轉城]，實際：{tag_city}",
            failures,
        )

    tag_night, _ = fp.classify_harbin_layover(
        layover_minutes=635,
        airport_code="PVG",
        city="上海",
        start_dt=datetime(2027, 6, 5, 20, 5),
        end_dt=datetime(2027, 6, 6, 6, 40),
    )
    assert_true(
        tag_night == "[🌙 過夜轉機（需確認中轉住宿）]",
        f"哈爾濱 10.6h 深夜轉機應為 [🌙 過夜轉機（需確認中轉住宿）]，實際：{tag_night}",
        failures,
    )

    # 5. 行李費與跳板 CP 值過濾器單元測試
    assert_true(fp.compute_baggage_fee(days=4, is_lcc=True) == 0, "3~4天廉航行李費必須為 0", failures)
    assert_true(fp.compute_baggage_fee(days=8, is_lcc=True) == 2600, "5~8天廉航行李費必須為 2600", failures)
    assert_true(fp.compute_baggage_fee(days=9, is_lcc=False) == 0, "傳統航空行李費必須為 0", failures)

    ok_low, _, _ = fp.evaluate_hub_cp(effective_total_twd=13001, core_best_total_twd=15000, target_price_twd=15000)
    assert_true(ok_low is False, "跳板僅省 NT$1,999（< NT$2,000）必須被過濾", failures)
    ok_high, sav, _ = fp.evaluate_hub_cp(effective_total_twd=13000, core_best_total_twd=15000, target_price_twd=15000)
    assert_true(ok_high is True and sav == 2000, "跳板省滿 NT$2,000 應通過過濾", failures)

    # 6. 中國十一連假避開檢查
    blackout = rules.get("china_blackout", {})
    assert_true(
        blackout.get("start") == "2027-09-30" and blackout.get("end") == "2027-10-07",
        "china_blackout 必須涵蓋 2027-09-30 ~ 2027-10-07",
        failures,
    )
    for w in windows:
        for did in w.get("targets", {}).keys():
            if did in core_dests and core_dests[did].get("country") == "CN":
                assert_true(
                    not fp.dates_overlap(w["depart_date"], w["return_date"], "2027-09-30", "2027-10-07"),
                    f"中國目的地 {did} 的時間窗 {w['name']} 與 9/30~10/7 十一連假重疊",
                    failures,
                )

    return failures


def validate_outputs() -> list[str]:
    failures: list[str] = []

    if not DASHBOARD_JSON_PATH.exists():
        return [f"找不到輸出資料檔：{DASHBOARD_JSON_PATH}"]
    if not INDEX_HTML_PATH.exists():
        return [f"找不到單一入口網頁：{INDEX_HTML_PATH}"]

    html_text = INDEX_HTML_PATH.read_text(encoding="utf-8")
    assert_true(
        "window.DASHBOARD_DATA = {" in html_text,
        "index.html 尚未正確內嵌 window.DASHBOARD_DATA JSON 資料",
        failures,
    )

    payload = json.loads(DASHBOARD_JSON_PATH.read_text(encoding="utf-8"))
    recs = payload.get("recommendations", [])

    for r in recs:
        did = r.get("core_dest_id")
        assert_true(did in EXPECTED_CORE_IDS, f"推薦出現非 6 大核心目的地：{did}", failures)

        # 檢查輕旅行（<= 4天）不可存在單程接駁 > 2h 的跳板
        if r.get("proposal_type") == "hub" and int(r.get("days", 0)) <= 4:
            ow_h = float(r.get("one_way_transit_hours", 99.0))
            assert_true(
                ow_h <= 2.0,
                f"違規！輕旅行 ({r['window']}) 出現單程接駁 {ow_h}h > 2h 的跳板：{r['route']}",
                failures,
            )

        # 檢查山陰 OKJ / YGJ 交通費
        if did == "sanin" and r.get("proposal_type") == "core":
            if r.get("entry_airport") == "OKJ":
                assert_true(
                    int(r.get("ground_transport_twd", -1)) == 1200,
                    f"違規！山陰 OKJ ({r['window']}) 交通費非 1200：{r.get('ground_transport_twd')}",
                    failures,
                )
                if r.get("status") == "OPEN":
                    expected_tot = int(r["flight_price_twd"]) + int(r["baggage_fee_twd"]) + 1200
                    assert_true(
                        int(r["effective_total_twd"]) == expected_tot,
                        f"違規！山陰 OKJ 總價計算不符：{r['effective_total_twd']} != {expected_tot}",
                        failures,
                    )
            elif r.get("entry_airport") == "YGJ":
                assert_true(
                    int(r.get("ground_transport_twd", -1)) == 0,
                    f"違規！山陰 YGJ ({r['window']}) 交通費非 0：{r.get('ground_transport_twd')}",
                    failures,
                )

        # 檢查哈爾濱已開賣 1 次轉機必有轉機標籤
        if did == "harbin" and r.get("status") == "OPEN" and r.get("stops") == 1:
            assert_true(
                bool(r.get("layover_tag")),
                f"違規！哈爾濱 1 次轉機 ({r['window']}) 缺少轉機標籤",
                failures,
            )

    return failures


def main() -> int:
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    if hasattr(sys.stderr, "reconfigure"):
        sys.stderr.reconfigure(encoding="utf-8", errors="replace")

    parser = argparse.ArgumentParser(description="2027 機票追蹤系統 0 Token 規則自檢")
    parser.add_argument(
        "--check-output",
        action="store_true",
        help="額外驗證已產出的 dashboard_data.json 與 index.html",
    )
    args = parser.parse_args()

    print("[validate_rules.py] 開始 0 Token 規則自檢...")
    failures = validate_config_and_logic()
    if args.check_output:
        failures.extend(validate_outputs())

    if failures:
        print(f"[FAIL] 發現 {len(failures)} 項規則違規：", file=sys.stderr)
        for idx, msg in enumerate(failures, 1):
            print(f"  {idx}. {msg}", file=sys.stderr)
        return 1

    mode_str = "設定檔 + 核心邏輯 + 輸出產物" if args.check_output else "設定檔 + 核心邏輯"
    print(f"[PASS] 全部自檢通過！（檢查範圍：{mode_str}，0 Token 耗用）")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
