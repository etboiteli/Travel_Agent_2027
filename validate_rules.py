"""
0 Token 規則自檢與零截圖實價對帳腳本 (validate_rules.py) — 依據 SPEC.md 唯一基準驗證

模式說明：
- 預設執行：檢查 SPEC.md、travel_network.yaml 與 fetch_prices.py 核心邏輯單元測試。
- --check-output：額外檢查產出的 dashboard_data.json 與 index.html 是否符合所有 SPEC 規則。
- --audit-urls：零截圖純程式自動對帳模式（節省 Token，禁止截圖視覺辨識）：
  1. 解碼所有卡片 booking_url 參數，核對出發/抵達機場、去回日期、來回行程與 1 位成人設定。
  2. 抽樣前 5 筆代表性最低價連結（含全場最低價、米子 YGJ、峴港 DAD、日本東北抽樣），
     透過純文字解析（requests / 可選 Playwright 無頭純文字）比對實際網頁票價。
  3. 終端機輸出簡潔的 5 行純文字對帳報告，並將健康度摘要回寫至 dashboard_data.json、index.html 與 daily_digest.md。
  4. 雲端模式 (--prune-anomalies 或 GITHUB_ACTIONS=true) 下，誤差 > NT$500 或 URL 異常項目自動剔除並記錄於健康度狀態列。
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
import time
from datetime import datetime
from pathlib import Path
from typing import Any

import yaml

import fetch_prices as fp

BASE_DIR = Path(__file__).resolve().parent
SPEC_PATH = BASE_DIR / "SPEC.md"
NETWORK_CONFIG_PATH = BASE_DIR / "travel_network.yaml"
DASHBOARD_JSON_PATH = BASE_DIR / "dashboard_data.json"
INDEX_HTML_PATH = BASE_DIR / "index.html"
DIGEST_MD_PATH = BASE_DIR / "daily_digest.md"

EXPECTED_ZONE_IDS = {
    "tohoku",
    "hokuriku",
    "sanin",
    "hokkaido",
    "danang",
    "cn_northeast",
    "sichuan",
}
FORBIDDEN_AIRPORTS = {"OKA", "ICN", "GMP", "HKG", "MFM", "BKK", "DMK", "SIN", "KUL", "SGN"}
EXPECTED_SMALL_MONTHS = {
    "2027-02",
    "2027-03",
    "2027-04",
    "2027-05",
    "2027-06",
    "2027-07",
    "2027-08",
    "2027-09",
    "2027-10",
    "2027-11",
}


def assert_true(cond: bool, msg: str, failures: list[str]) -> None:
    if not cond:
        failures.append(msg)


def verify_proposal_booking_url(r: dict[str, Any]) -> list[str]:
    """純程式解碼單張卡片 booking_url，核對機場、去回日期、來回行程與 1 位成人。"""
    errs: list[str] = []
    url = str(r.get("booking_url") or r.get("search_url") or "")
    route = str(r.get("route", ""))
    if not url:
        return [f"{route} 缺少 booking_url"]
    try:
        dec = fp.decode_booking_url(url)
    except Exception as exc:
        return [f"{route} booking_url 解碼失敗: {exc}"]

    if dec.get("curr") != "TWD":
        errs.append(f"{route} 幣別非 TWD ({dec.get('curr')})")
    if int(dec.get("adults", 0)) != 1:
        errs.append(f"{route} 乘客人數非 1 位成人 ({dec.get('adults')})")

    legs = dec.get("legs") or []
    ptype = str(r.get("proposal_type", "round_trip"))
    dep_d = str(r.get("depart_date", ""))
    ret_d = str(r.get("return_date", ""))
    orig = str(r.get("origin_airport", "TPE")).upper()
    entry_ap = str(r.get("entry_airport", "")).upper()
    exit_ap = str(r.get("exit_airport", entry_ap)).upper()

    if ptype == "open_jaw":
        if dec.get("trip") != "multi-city":
            errs.append(f"{route} A進B出 trip 應為 multi-city，實際 {dec.get('trip')}")
        if len(legs) != 2:
            errs.append(f"{route} A進B出應為 2 段航程，實際 {len(legs)} 段")
        else:
            if (legs[0]["date"], legs[0]["from_airport"], legs[0]["to_airport"]) != (dep_d, orig, entry_ap):
                errs.append(f"{route} 去程參數不符: URL={legs[0]} vs 卡片=({dep_d},{orig},{entry_ap})")
            if (legs[1]["date"], legs[1]["from_airport"], legs[1]["to_airport"]) != (ret_d, exit_ap, orig):
                errs.append(f"{route} 回程參數不符: URL={legs[1]} vs 卡片=({ret_d},{exit_ap},{orig})")
    else:
        if dec.get("trip") != "round-trip":
            errs.append(f"{route} 來回票 trip 應為 round-trip，嚴禁單程 (實際 {dec.get('trip')})")
        if len(legs) != 2:
            errs.append(f"{route} 來回票應為 2 段航程，實際 {len(legs)} 段")
        else:
            if (legs[0]["date"], legs[0]["from_airport"], legs[0]["to_airport"]) != (dep_d, orig, entry_ap):
                errs.append(f"{route} 去程參數不符: URL={legs[0]} vs 卡片=({dep_d},{orig},{entry_ap})")
            if (legs[1]["date"], legs[1]["from_airport"], legs[1]["to_airport"]) != (ret_d, entry_ap, orig):
                errs.append(f"{route} 回程參數不符: URL={legs[1]} vs 卡片=({ret_d},{entry_ap},{orig})")

    return errs


def validate_config_and_logic() -> list[str]:
    failures: list[str] = []

    assert_true(SPEC_PATH.exists(), f"缺少唯一基準規格書：{SPEC_PATH}", failures)
    if not NETWORK_CONFIG_PATH.exists():
        return [*failures, f"找不到設定檔：{NETWORK_CONFIG_PATH}"]

    with NETWORK_CONFIG_PATH.open("r", encoding="utf-8") as f:
        cfg = yaml.safe_load(f)

    defaults = cfg.get("defaults", {})
    rules = cfg.get("rules", {})
    zones = cfg.get("living_zones", {})
    windows = cfg.get("windows", [])

    # 1. 查詢基準：成人 1 位來回含稅裸票、全航線統一 max_stops=1
    assert_true(int(defaults.get("adults", 0)) == 1, "defaults.adults 必須為 1（成人 1 位來回含稅裸票價）", failures)
    assert_true(str(defaults.get("currency", "")) == "TWD", "defaults.currency 必須為 TWD", failures)
    assert_true(int(defaults.get("max_stops", 0)) == 1, "defaults.max_stops 必須為 1", failures)

    # 2. booking_url 編解碼單元測試
    _, test_url = fp.build_query_params(
        legs=[("2027-03-19", "TPE", "DAD"), ("2027-03-22", "DAD", "TPE")],
        trip="round-trip",
        defaults=defaults,
        max_layover_minutes=1680,
        max_stops_override=1,
    )
    dec = fp.decode_booking_url(test_url)
    assert_true(
        dec["trip"] == "round-trip"
        and dec["adults"] == 1
        and dec["curr"] == "TWD"
        and len(dec["legs"]) == 2
        and dec["legs"][0]["from_airport"] == "TPE"
        and dec["legs"][0]["to_airport"] == "DAD"
        and dec["legs"][0]["date"] == "2027-03-19"
        and dec["legs"][1]["from_airport"] == "DAD"
        and dec["legs"][1]["to_airport"] == "TPE"
        and dec["legs"][1]["date"] == "2027-03-22",
        f"booking_url 編解碼檢核失敗：{dec}",
        failures,
    )

    # 3. 七大生活圈鎖定與關鍵機場檢核（含新增越南峴港 DAD）
    assert_true(
        set(zones.keys()) == EXPECTED_ZONE_IDS,
        f"生活圈必須嚴格為 7 大生活圈 {sorted(EXPECTED_ZONE_IDS)}，目前為 {sorted(zones.keys())}",
        failures,
    )
    required_airports = {
        "tohoku": {"SDJ", "FKS", "AOJ", "AXT", "HNA", "TYO", "CTS"},
        "hokuriku": {"NGO", "KMQ", "TOY", "KIX", "TYO"},
        "sanin": {"YGJ", "OKJ", "HIJ", "TAK", "FUK", "KIX"},
        "hokkaido": {"CTS", "HKD", "AKJ"},
        "danang": {"DAD"},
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

    # 4. 當地交通參考費關鍵數值驗證
    sanin_aps = {a["code"]: a for a in zones["sanin"]["core_airports"]}
    assert_true(sanin_aps["YGJ"]["local_transport_ref_twd"] == 0, "米子 YGJ 當地參考交通費須為 0", failures)
    assert_true(sanin_aps["OKJ"]["local_transport_ref_twd"] == 1200, "岡山 OKJ 當地參考交通費須為 1200", failures)
    assert_true("JR 山陰岡山券" in sanin_aps["OKJ"]["local_transport_ref_label"], "岡山 OKJ 須標示 JR 山陰岡山券", failures)
    assert_true({a["code"]: a for a in zones["tohoku"]["hub_airports"]}["TYO"]["local_transport_ref_twd"] == 6500, "JR 東北周遊券須為 6500", failures)
    assert_true({a["code"]: a for a in zones["hokuriku"]["hub_airports"]}["KIX"]["local_transport_ref_twd"] == 3800, "JR 關西北陸券須為 3800", failures)
    assert_true({a["code"]: a for a in zones["cn_northeast"]["peripheral_airports"]}["CGQ"]["local_transport_ref_twd"] == 600, "哈大高鐵須為 600", failures)
    assert_true(
        {a["code"]: a for a in zones["sichuan"]["core_airports"]}["TFU"]["local_transport_ref_by_tier"]["medium_5_9"]["twd"] == 1100,
        "川青鐵路高鐵須為 1100",
        failures,
    )
    assert_true(
        {a["code"]: a for a in zones["danang"]["core_airports"]}["DAD"]["local_transport_ref_twd"] == 0,
        "峴港 DAD 小圈當地交通參考費須為 0",
        failures,
    )

    assert_true(
        {a["code"]: a for a in zones["tohoku"]["hub_airports"]}["TYO"].get("short_trip_direct") is True
        and float({a["code"]: a for a in zones["tohoku"]["hub_airports"]}["TYO"].get("short_trip_one_way_transit_hours", 99)) == 0.6,
        "東京 TYO 須解鎖 3–5 天短途快閃 (short_trip_direct=true, 0.6h)",
        failures,
    )
    assert_true(
        {a["code"]: a for a in zones["hokuriku"]["hub_airports"]}["KIX"].get("short_trip_direct") is True
        and float({a["code"]: a for a in zones["hokuriku"]["hub_airports"]}["KIX"].get("short_trip_one_way_transit_hours", 99)) == 0.6,
        "大阪關西 KIX 須解鎖 3–5 天短途快閃 (short_trip_direct=true, 0.6h)",
        failures,
    )

    # 5. 純來回機票主價格分級與硬上限（3–5天短途 <6千破盤/<=8千可買；6–14天廉航 <6千/<=1.2萬；6–14天傳航 <1.1萬/<=1.6萬）
    assert_true(int(rules.get("short_trip_sweet_spot_max_twd", 0)) == 5999, "short_trip_sweet_spot_max_twd 須為 5999", failures)
    assert_true(int(rules.get("short_trip_hard_cap_twd", 0)) == 8000, "short_trip_hard_cap_twd 須為 8000", failures)
    assert_true(int(rules.get("lcc_sweet_spot_max_twd", 0)) == 5999, "lcc_sweet_spot_max_twd 須為 5999", failures)
    assert_true(int(rules.get("lcc_hard_cap_twd", 0)) == 12000, "lcc_hard_cap_twd 須為 12000", failures)
    assert_true(int(rules.get("full_service_sweet_spot_max_twd", 0)) == 10999, "full_service_sweet_spot_max_twd 須為 10999", failures)
    assert_true(int(rules.get("full_service_hard_cap_twd", 0)) == 16000, "full_service_hard_cap_twd 須為 16000", failures)
    assert_true(int(rules.get("flash_deal_lcc_twd", 0)) == 6000, "flash_deal_lcc_twd 須為 6000", failures)
    assert_true(int(rules.get("flash_deal_full_service_twd", 0)) == 11000, "flash_deal_full_service_twd 須為 11000", failures)
    assert_true(int(rules.get("audit_max_diff_twd", 0)) == 500, "audit_max_diff_twd 須為 500", failures)

    assert_true(fp.classify_airfare_tier(5999, is_short_trip=True, is_lcc=True) == "SWEET_SPOT", "短途 5,999 應為 SWEET_SPOT", failures)
    assert_true(fp.classify_airfare_tier(6000, is_short_trip=True, is_lcc=True) == "ACCEPTABLE", "短途 6,000 應為 ACCEPTABLE", failures)
    assert_true(fp.classify_airfare_tier(8000, is_short_trip=True, is_lcc=False) == "ACCEPTABLE", "短途 8,000 應為 ACCEPTABLE", failures)
    assert_true(fp.classify_airfare_tier(8001, is_short_trip=True, is_lcc=False) == "OVER_BUDGET", "短途 8,001 應為 OVER_BUDGET 隱藏", failures)

    assert_true(fp.classify_airfare_tier(5999, is_short_trip=False, is_lcc=True) == "SWEET_SPOT", "6天+廉航 5,999 應為 SWEET_SPOT", failures)
    assert_true(fp.classify_airfare_tier(6000, is_short_trip=False, is_lcc=True) == "ACCEPTABLE", "6天+廉航 6,000 應為 ACCEPTABLE", failures)
    assert_true(fp.classify_airfare_tier(12000, is_short_trip=False, is_lcc=True) == "ACCEPTABLE", "6天+廉航 12,000 應為 ACCEPTABLE", failures)
    assert_true(fp.classify_airfare_tier(12001, is_short_trip=False, is_lcc=True) == "OVER_BUDGET", "6天+廉航 12,001 應為 OVER_BUDGET", failures)

    assert_true(fp.classify_airfare_tier(10999, is_short_trip=False, is_lcc=False) == "SWEET_SPOT", "6天+傳航 10,999 應為 SWEET_SPOT", failures)
    assert_true(fp.classify_airfare_tier(11000, is_short_trip=False, is_lcc=False) == "ACCEPTABLE", "6天+傳航 11,000 應為 ACCEPTABLE", failures)
    assert_true(fp.classify_airfare_tier(16000, is_short_trip=False, is_lcc=False) == "ACCEPTABLE", "6天+傳航 16,000 應為 ACCEPTABLE", failures)
    assert_true(fp.classify_airfare_tier(16001, is_short_trip=False, is_lcc=False) == "OVER_BUDGET", "6天+傳航 16,001 應為 OVER_BUDGET", failures)
    assert_true(fp.classify_airfare_tier(None) == "NOT_OPEN_YET", "None 應為 NOT_OPEN_YET", failures)

    # 5a. 無票價占位卡片與分流上限過濾單元測試 (短途>8k / 6天+廉航>12k / 6天+傳航>16k / NOT_OPEN_YET / None / <=0 必剔除)
    mock_unpriced = [
        {"status": "OPEN", "price_tier": "ACCEPTABLE", "tier": "medium_5_9", "days": 8, "is_lcc": True, "flight_price_twd": 11500},
        {"status": "OPEN", "price_tier": "ACCEPTABLE", "tier": "medium_5_9", "days": 8, "is_lcc": True, "flight_price_twd": 12500},
        {"status": "OPEN", "price_tier": "ACCEPTABLE", "tier": "medium_5_9", "days": 8, "is_lcc": False, "flight_price_twd": 15500},
        {"status": "OPEN", "price_tier": "ACCEPTABLE", "tier": "medium_5_9", "days": 8, "is_lcc": False, "flight_price_twd": 16500},
        {"status": "OPEN", "price_tier": "ACCEPTABLE", "tier": "small_3_5", "days": 4, "is_lcc": True, "flight_price_twd": 7900},
        {"status": "OPEN", "price_tier": "ACCEPTABLE", "tier": "small_3_5", "days": 4, "is_lcc": True, "flight_price_twd": 8500},
        {"status": "NOT_OPEN_YET", "price_tier": "NOT_OPEN_YET", "tier": "medium_5_9", "days": 8, "is_lcc": False, "flight_price_twd": None},
        {"status": "OPEN", "price_tier": "SWEET_SPOT", "tier": "medium_5_9", "days": 8, "is_lcc": False, "flight_price_twd": None},
        {"status": "OPEN", "price_tier": "SWEET_SPOT", "tier": "medium_5_9", "days": 8, "is_lcc": False, "flight_price_twd": 0},
        {"status": "OPEN", "price_tier": "SWEET_SPOT", "tier": "medium_5_9", "days": 8, "is_lcc": False, "flight_price_twd": -500},
        {"status": "SMART_TIMING", "price_tier": "SMART_TIMING", "tier": "medium_5_9", "days": 8, "is_lcc": False, "flight_price_twd": None},
    ]
    filtered_mock = fp.filter_purchasable_proposals(mock_unpriced)
    assert_true(
        len(filtered_mock) == 3 and {x["flight_price_twd"] for x in filtered_mock} == {11500, 15500, 7900},
        f"filter_purchasable_proposals 應嚴格剔除超分流上限與無票價卡片，實際：{filtered_mock}",
        failures,
    )
    # 防歸零保護單元測試：當本次抓到 0 張卡片而前次有有效卡片時，不可洗成 0 張
    prev_mock = [
        {"status": "OPEN", "price_tier": "SWEET_SPOT", "tier": "medium_5_9", "days": 8, "flight_price_twd": 9500, "origin_airport": "TPE", "entry_airport": "YGJ", "exit_airport": "YGJ", "depart_date": "2027-06-18", "return_date": "2027-06-25", "proposal_type": "round_trip"},
    ]
    guarded_props, guard_msg = fp.guard_against_empty_scrape([], prev_mock)
    assert_true(
        len(guarded_props) == 1 and guard_msg is not None,
        f"guard_against_empty_scrape 應保留既有有效卡片避免歸零，實際：{guarded_props}, msg={guard_msg}",
        failures,
    )

    # 5b. 低價去程錨點延伸 (+7 天與 快閃天數 + 7 天) 單元測試
    ext_3 = fp.build_anchor_extension_pairs("2027-03-19", 3)
    ext_4 = fp.build_anchor_extension_pairs("2027-03-19", 4)
    ext_5 = fp.build_anchor_extension_pairs("2027-03-19", 5)
    assert_true(
        [(e["offset_days"], e["return"]) for e in ext_3] == [(7, "2027-03-26"), (10, "2027-03-29")],
        f"錨點 +3 延伸組合錯誤：{ext_3}",
        failures,
    )
    assert_true(
        [(e["offset_days"], e["return"]) for e in ext_4] == [(7, "2027-03-26"), (11, "2027-03-30")],
        f"錨點 +4 延伸組合錯誤：{ext_4}",
        failures,
    )
    assert_true(
        [(e["offset_days"], e["return"]) for e in ext_5] == [(7, "2027-03-26"), (12, "2027-03-31")],
        f"錨點 +5 延伸組合錯誤：{ext_5}",
        failures,
    )

    # 6. 行李資訊解析與未標示警示單元測試（ds:1 明確含託運 / 明確不含託運 / 未回傳強制警示）
    b_inc = fp.estimate_baggage_reference(is_lcc=False, days=4, depart_date="2027-04-16", tier="small_3_5", checked_bags_included=True)
    assert_true(b_inc["label"] == "🧳 已含免費託運行李 (NT$0)" and b_inc["estimate_twd"] == 0 and b_inc["status"] == "included", f"明確含託運行李標籤錯誤：{b_inc}", failures)

    b_unk = fp.estimate_baggage_reference(is_lcc=False, days=6, depart_date="2027-04-16", tier="medium_5_9", checked_bags_included=None)
    assert_true(b_unk["label"] == "⚠️ 行李資訊未標示（請點訂票連結確認是否含託運）" and b_unk["status"] == "unknown", f"行李未知警示標籤錯誤：{b_unk}", failures)

    b_ex_s = fp.estimate_baggage_reference(is_lcc=True, days=4, depart_date="2027-05-14", tier="small_3_5", checked_bags_included=False)
    assert_true("🎒 不含託運行李" in b_ex_s["label"] and b_ex_s["estimate_twd"] == 1800 and b_ex_s["status"] == "excluded", f"短途不含託運標籤錯誤：{b_ex_s}", failures)

    b_ex_m = fp.estimate_baggage_reference(is_lcc=True, days=8, depart_date="2027-06-05", tier="medium_5_9", checked_bags_included=False)
    assert_true("🎒 不含託運行李" in b_ex_m["label"] and b_ex_m["estimate_twd"] == 2000 and b_ex_m["status"] == "excluded", f"中程春夏不含託運標籤錯誤：{b_ex_m}", failures)

    b_ex_l = fp.estimate_baggage_reference(is_lcc=True, days=10, depart_date="2027-09-18", tier="large_9_14", checked_bags_included=False)
    assert_true("🎒 不含託運行李" in b_ex_l["label"] and b_ex_l["estimate_twd"] == 2800 and b_ex_l["status"] == "excluded", f"長程不含託運標籤錯誤：{b_ex_l}", failures)

    # 7. 日期星期格式化 & 輕旅行跳板過濾
    assert_true(
        fp.format_date_range_with_weekday("2027-03-19", "2027-03-22") == "03/19(五) - 03/22(一)",
        "日期星期格式應為 03/19(五) - 03/22(一)",
        failures,
    )
    assert_true(fp.should_reject_short_trip_hub(days=4, one_way_transit_hours=2.6) is True, "4天+2.6h跳板必淘汰", failures)
    assert_true(fp.should_reject_short_trip_hub(days=4, one_way_transit_hours=2.5) is False, "4天+2.5h不應淘汰", failures)

    # 8. 松山 TSA <= NT$1,000 自動附註單元測試
    mock_props = [
        {"status": "OPEN", "origin_airport": "TPE", "window_id": "w1", "zone_id": "sichuan", "entry_airport": "TFU", "proposal_type": "round_trip", "flight_price_twd": 12000, "tsa_advantage_note": ""},
        {"status": "OPEN", "origin_airport": "TSA", "window_id": "w1", "zone_id": "sichuan", "entry_airport": "TFU", "proposal_type": "round_trip", "flight_price_twd": 12900, "tsa_advantage_note": ""},
        {"status": "OPEN", "origin_airport": "TSA", "window_id": "w1", "zone_id": "sichuan", "entry_airport": "TFU", "proposal_type": "round_trip", "flight_price_twd": 13500, "tsa_advantage_note": ""},
    ]
    fp.apply_tsa_advantage_notes(mock_props, premium_threshold_twd=1000)
    assert_true(
        "實際更划算" in mock_props[1]["tsa_advantage_note"] and mock_props[2]["tsa_advantage_note"] == "",
        f"松山 <= NT$1,000 划算附註邏輯錯誤：{mock_props}",
        failures,
    )

    # 9. 大陸智慧買點 (45天倒推)、A/B 類設定與全航線統一 max_stops=1 檢查
    cn_rules = rules.get("china_rules", {})
    assert_true(set(cn_rules.get("origins", [])) == {"TPE", "TSA"}, "china_rules.origins 須為 TPE+TSA", failures)
    assert_true(int(cn_rules.get("max_stops", 0)) == 1, "china_rules.max_stops 須統一為 1", failures)
    for zid, z in zones.items():
        if "max_stops" in z:
            assert_true(int(z["max_stops"]) <= 1, f"生活圈 {zid} max_stops 須 <= 1，目前 {z['max_stops']}", failures)
    assert_true(int(cn_rules.get("smart_timing_lead_days", 0)) == 45, "smart_timing_lead_days 須為 45", failures)
    assert_true(set(cn_rules.get("class_b_inland_airports", [])) >= {"HRB", "CGQ", "SHE", "HET", "HLD"}, "B 類內陸線機場設定不完整", failures)
    buy_iso, _ = fp.compute_smart_buy_date("2027-04-16", lead_days=45)
    assert_true(buy_iso == "2027-03-02", f"45 天倒推日期錯誤：{buy_iso}", failures)

    # 10. 單向長轉機 Day Tour (>6h 且另一趟 <=4.5h) 鐵律與中轉城市 1 日動線
    v1, d1, _ = fp.evaluate_roundtrip_layover_combo(2.5, 11.0)
    assert_true(v1 == "SINGLE_DAY_TOUR_OK" and d1 == "回程", f"去2.5h/回11h 應為回程 Day Tour，實際 ({v1}, {d1})", failures)
    v2, d2, _ = fp.evaluate_roundtrip_layover_combo(11.0, 4.5)
    assert_true(v2 == "SINGLE_DAY_TOUR_OK" and d2 == "去程", f"去11h/回4.5h 應為去程 Day Tour，實際 ({v2}, {d2})", failures)
    v3, _, _ = fp.evaluate_roundtrip_layover_combo(7.0, 7.5)
    assert_true(v3 == "REJECT_BOTH_LONG", f"雙向皆 >6h 必須剔除，實際 {v3}", failures)
    v4, _, _ = fp.evaluate_roundtrip_layover_combo(8.0, 5.0)
    assert_true(v4 == "REJECT_OTHER_TOO_LONG", f"去8h/回5h (>4.5h) 必須剔除，實際 {v4}", failures)
    v5, _, _ = fp.evaluate_roundtrip_layover_combo(29.0, 2.0)
    assert_true(v5 == "REJECT_OVER_28H", "單程 >28h 必須淘汰", failures)
    v6, _, _ = fp.evaluate_roundtrip_layover_combo(4.0, 3.5)
    assert_true(v6 == "NORMAL", "雙程 <=6h 應為 NORMAL", failures)
    for acode, kw in {"SIN": "星耀樟宜", "HKG": "中環", "SZX": "蛇口海上世界", "CAN": "珠江新城", "PEK": "前門大街", "PVG": "外灘", "TFU": "太古里"}.items():
        ps = fp.build_layover_plan(
            layover_minutes=11 * 60,
            airport_code=acode,
            start_dt=datetime(2027, 6, 5, 9, 0),
            end_dt=datetime(2027, 6, 5, 20, 0),
            airlines=["酷航"],
            direction_label="回程",
            other_leg_hours=3.0,
            guides_cfg=rules.get("transit_city_guides"),
        )
        assert_true(
            ps["tag"] == "🏙️ 單向長轉機 Day Tour（回程轉機 11h）" and ps["kind"] == "single_day_tour" and kw in ps["metro_route"],
            f"{acode} Day Tour 標籤或動線不符：{ps}",
            failures,
        )

    # 10b. 雲端排程與指派寄信設定檢查 (CST 09:05 / 16:00 / 00:00 + assignees + createComment)
    wf_path = BASE_DIR / ".github" / "workflows" / "daily_flight_check.yml"
    if wf_path.exists():
        wf_txt = wf_path.read_text(encoding="utf-8")
        assert_true("5 1 * * *" in wf_txt and "0 8,16 * * *" in wf_txt, "daily_flight_check.yml cron 須設定 '5 1 * * *' 與 '0 8,16 * * *'", failures)
        assert_true("assignees:" in wf_txt and "createComment" in wf_txt, "daily_flight_check.yml 須設定 Issue assignees 與 createComment 以觸發 Gmail 通知", failures)
        assert_true("50000" in wf_txt, "daily_flight_check.yml 須設定 Issue body 超過 50,000 字元自動截斷保護", failures)

    # 11. 2027-02 ~ 2027-11 3–5 天快閃全月份解禁 + 避開農曆春節初一至初五 (2/6~2/10) 與中國十一 (9/30~10/7)
    small_months_by_zone: dict[str, set[str]] = {zid: set() for zid in EXPECTED_ZONE_IDS}
    for w in windows:
        assert_true(
            not fp.dates_overlap(w["depart_date"], w["return_date"], "2027-02-06", "2027-02-10"),
            f"時間窗 {w['name']} 與 2027 農曆春節初一至初五 (2/6~2/10) 重疊",
            failures,
        )
        if w.get("tier") == "small_3_5":
            mk = str(w.get("month_key") or str(w["depart_date"])[:7])
            pairs = w.get("date_pairs") or []
            assert_true(len(pairs) >= 2, f"3–5天快閃 {w['name']} 須設定週五去與週六去兩組 date_pairs", failures)
            dep_wds = {datetime.fromisoformat(str(p["depart"])).weekday() for p in pairs}
            assert_true(4 in dep_wds and 5 in dep_wds, f"3–5天快閃 {w['name']} 須含週五與週六切入日", failures)
            for p in pairs:
                assert_true(
                    not fp.dates_overlap(p["depart"], p["return"], "2027-02-06", "2027-02-10"),
                    f"date_pair {p} 與農曆春節初一至初五重疊",
                    failures,
                )
            for zid in w.get("zones", []):
                if zid in small_months_by_zone:
                    small_months_by_zone[zid].add(mk)

        for zid in w.get("zones", []):
            if zid in zones and zones[zid].get("country") == "CN":
                assert_true(
                    not fp.dates_overlap(w["depart_date"], w["return_date"], "2027-09-30", "2027-10-07"),
                    f"大陸生活圈 {zid} 時間窗 {w['name']} 與十一連假重疊",
                    failures,
                )

    for zid, months in small_months_by_zone.items():
        missing_m = EXPECTED_SMALL_MONTHS - months
        assert_true(not missing_m, f"生活圈 {zid} 3–5天快閃缺少月份：{sorted(missing_m)}", failures)

    return failures


def validate_outputs() -> list[str]:
    failures: list[str] = []
    if not DASHBOARD_JSON_PATH.exists():
        return [f"找不到輸出檔：{DASHBOARD_JSON_PATH}"]
    if not INDEX_HTML_PATH.exists():
        return [f"找不到單一入口網頁：{INDEX_HTML_PATH}"]

    html_text = INDEX_HTML_PATH.read_text(encoding="utf-8")
    assert_true("window.DASHBOARD_DATA = {" in html_text, "index.html 尚未內嵌 window.DASHBOARD_DATA", failures)
    assert_true('id="healthStatusBar"' in html_text, "index.html 缺少頂部【系統自動回測健康度狀態列】 (healthStatusBar)", failures)
    assert_true('id="zoneFilterRow"' in html_text, "index.html 缺少第一排【生活圈】篩選器", failures)
    assert_true('id="tierFilterRow"' in html_text, "index.html 缺少第二排【天數與玩法】篩選器", failures)
    assert_true('id="monthFilterRow"' in html_text, "index.html 缺少第三排【出發月份／檔期】篩選器", failures)
    assert_true('id="airlineTypeFilterRow"' in html_text, "index.html 缺少第四排【航空公司類型】篩選器", failures)

    payload = json.loads(DASHBOARD_JSON_PATH.read_text(encoding="utf-8"))
    assert_true(int(payload.get("meta", {}).get("adults", 0)) == 1, "dashboard_data.json meta.adults 須為 1", failures)
    assert_true(len(payload.get("month_filters", [])) >= 10, "month_filters 須涵蓋 2027-02 ~ 2027-11 (至少 10 個月)", failures)

    for r in payload.get("proposals", []):
        assert_true(r.get("zone_id") in EXPECTED_ZONE_IDS, f"出現非 7 大生活圈項目：{r.get('zone_id')}", failures)
        assert_true(bool(r.get("travel_dates_short")), f"缺少日期星期欄位 travel_dates_short：{r.get('route')}", failures)
        assert_true(bool(r.get("baggage_label")), f"缺少動態行李參考標籤 baggage_label：{r.get('route')}", failures)

        # 嚴禁任何尚未開賣 (NOT_OPEN_YET) 或無實際票價 (price is None / <= 0) 占位卡片寫入輸出
        assert_true(
            r.get("status") != "NOT_OPEN_YET" and r.get("price_tier") != "NOT_OPEN_YET",
            f"違規！出現未過濾之 NOT_OPEN_YET 占位卡片：{r.get('route')} ({r.get('travel_dates_short')})",
            failures,
        )
        raw_fare = r.get("flight_price_twd")
        assert_true(
            raw_fare is not None and int(raw_fare) > 0,
            f"違規！出現無實際票價 (None 或 <= 0) 卡片：{r.get('route')} flight_price_twd={raw_fare}",
            failures,
        )

        # 全卡片 URL 參數解碼核對
        url_errs = verify_proposal_booking_url(r)
        failures.extend(url_errs)

        if raw_fare is not None and int(raw_fare) > 0:
            fare = int(raw_fare)
            is_short = int(r.get("days", 0)) <= 5
            item_is_lcc = bool(r.get("is_lcc", False))
            if is_short:
                exp_pt = "SWEET_SPOT" if fare < 6000 else "ACCEPTABLE"
                assert_true(
                    fare <= 8000 and r.get("price_tier") == exp_pt,
                    f"違規！3–5天短途快閃分級或上限錯誤：{r['route']} ({r.get('days')}天) NT${fare} tier={r.get('price_tier')} (預期 {exp_pt})",
                    failures,
                )
            elif item_is_lcc:
                exp_pt = "SWEET_SPOT" if fare < 6000 else "ACCEPTABLE"
                assert_true(
                    fare <= 12000 and r.get("price_tier") == exp_pt,
                    f"違規！6天+廉航分級或上限錯誤 (>12,000)：{r['route']} ({r.get('days')}天) NT${fare} tier={r.get('price_tier')} (預期 {exp_pt})",
                    failures,
                )
            else:
                exp_pt = "SWEET_SPOT" if fare < 11000 else "ACCEPTABLE"
                assert_true(
                    fare <= 16000 and r.get("price_tier") == exp_pt,
                    f"違規！6天+傳統航空分級或上限錯誤 (>16,000)：{r['route']} ({r.get('days')}天) NT${fare} tier={r.get('price_tier')} (預期 {exp_pt})",
                    failures,
                )
            stops_v = r.get("stops")
            if isinstance(stops_v, int):
                assert_true(
                    stops_v <= 1,
                    f"違規！轉機超過 1 次 ({stops_v} 次)：{r['route']}",
                    failures,
                )

        if r.get("price_tier") == "SMART_TIMING":
            st = r.get("smart_timing") or {}
            assert_true(
                bool(st.get("recommended_buy_date")) and "45" in str(st.get("status_label", "")),
                f"智慧買點卡片缺少 45 天搶票建議：{r.get('route')}",
                failures,
            )

        if r.get("airport_role") == "hub" and int(r.get("days", 0)) <= 4:
            assert_true(
                float(r.get("one_way_transit_hours", 99.0)) <= 2.5,
                f"<=4 天輕旅行出現 >2.5h 跳板：{r.get('route')}",
                failures,
            )

        lp = r.get("layover_plan") or {}
        if lp.get("hours"):
            lv_h = float(lp["hours"])
            assert_true(lv_h <= 28.0, f"超過 28h 無效滯留票：{r.get('route')}", failures)
            if lv_h > 6.0:
                assert_true(
                    lp.get("kind") == "single_day_tour" and "🏙️ 單向長轉機 Day Tour" in str(r.get("layover_tag", "")),
                    f">6h 轉機卡片須標註 🏙️ 單向長轉機 Day Tour：{r.get('route')} tag={r.get('layover_tag')}",
                    failures,
                )
                if lp.get("other_leg_hours") is not None:
                    assert_true(
                        float(lp["other_leg_hours"]) <= 4.5,
                        f"單向長轉機另一趟超過 4.5h：{r.get('route')} other={lp.get('other_leg_hours')}h",
                        failures,
                    )

    return failures


# ==============================================================================
# Zero-Screenshot Live Price Audit (--audit-urls)
# ==============================================================================

def select_audit_samples(
    proposals: list[dict[str, Any]],
    count: int = 5,
    sample_round: int = 1,
) -> list[dict[str, Any]]:
    """
    挑選 5 筆代表性已開賣卡片進行零截圖實價對帳（支援多輪多樣本抽驗）：
    - Round 1（預設）：涵蓋全場最低價 + 米子 (YGJ) + 峴港 (DAD) + 日本東北核心 (SDJ/FKS 優先) + 異航點最低價，避免重複單一航點。
    - Round 2：涵蓋北海道 (CTS) + 北陸中部 (NGO/KMQ) + 大陸東北 (HRB) + 川西成渝 (TFU/CTU/CKG) + 黃金 A進B出 (open_jaw)。
    - Round 3：涵蓋松山出發 (TSA) + 2–3 月初春/早春 + 5–9 天中圈 + 9–14 天大圈 + 另一組 A進B出 (open_jaw)。
    """
    open_items = [
        r
        for r in fp.filter_purchasable_proposals(proposals)
        if r.get("status") == "OPEN"
        and r.get("booking_url")
    ]
    open_items.sort(key=lambda r: (int(r["flight_price_twd"]), str(r.get("depart_date", ""))))

    picked: list[dict[str, Any]] = []
    seen_keys: set[tuple[str, str, str, str]] = set()
    seen_routes: set[str] = set()

    def _try_add(candidate: dict[str, Any] | None, *, allow_dup_route: bool = False) -> None:
        if candidate is None or len(picked) >= count:
            return
        route_key = str(candidate.get("route", ""))
        if not allow_dup_route and route_key in seen_routes:
            return
        k = (
            route_key,
            str(candidate.get("depart_date", "")),
            str(candidate.get("return_date", "")),
            str(candidate.get("booking_url", "")),
        )
        if k not in seen_keys:
            seen_keys.add(k)
            seen_routes.add(route_key)
            picked.append(candidate)

    if sample_round == 2:
        _try_add(next((r for r in open_items if r.get("zone_id") == "hokkaido" and r.get("proposal_type") == "round_trip"), None))
        _try_add(next((r for r in open_items if r.get("zone_id") == "hokuriku" and r.get("proposal_type") == "round_trip"), None))
        _try_add(next((r for r in open_items if r.get("zone_id") == "cn_northeast" and r.get("proposal_type") == "round_trip"), None))
        _try_add(next((r for r in open_items if r.get("zone_id") == "sichuan" and r.get("proposal_type") == "round_trip"), None))
        _try_add(next((r for r in open_items if r.get("proposal_type") == "open_jaw"), None))
    elif sample_round == 3:
        _try_add(next((r for r in open_items if r.get("origin_airport") == "TSA"), None))
        _try_add(next((r for r in open_items if r.get("month_key") == "2027-02" and r.get("zone_id") == "sanin"), None))
        _try_add(next((r for r in open_items if r.get("month_key") == "2027-03" and r.get("zone_id") == "danang"), None))
        _try_add(next((r for r in open_items if r.get("tier") == "medium_5_9" and r.get("proposal_type") == "round_trip"), None))
        oj_list = [r for r in open_items if r.get("proposal_type") == "open_jaw"]
        if len(oj_list) >= 2:
            _try_add(oj_list[1], allow_dup_route=True)
        elif oj_list:
            _try_add(oj_list[0], allow_dup_route=True)
    else:
        # Round 1: 全場最低價 + 米子 YGJ + 峴港 DAD + 日本東北（優先核心 SDJ/FKS）+ 異航點最低價
        if open_items:
            _try_add(open_items[0])
        _try_add(next((r for r in open_items if r.get("entry_airport") == "YGJ"), None))
        _try_add(next((r for r in open_items if r.get("entry_airport") == "DAD"), None))
        tohoku_core = next((r for r in open_items if r.get("zone_id") == "tohoku" and r.get("entry_airport") in {"SDJ", "FKS"}), None)
        _try_add(tohoku_core or next((r for r in open_items if r.get("zone_id") == "tohoku"), None))

    # 優先以不重複航線補足至 count 筆
    for r in open_items:
        if len(picked) >= count:
            break
        _try_add(r, allow_dup_route=False)
    for r in open_items:
        if len(picked) >= count:
            break
        _try_add(r, allow_dup_route=True)

    return picked


def _extract_min_price_via_requests(
    session: Any,
    url: str,
    *,
    max_stops: int | None = None,
    max_layover_minutes: int | None = 1680,
    expected_airline: str = "",
    require_single_stopover: bool = False,
) -> tuple[int | None, str]:
    last_reason = "網頁查無票價"
    cur_session = session
    for attempt in range(4):
        if attempt > 0:
            time.sleep(0.8 * attempt)
            # Google Flights 偶發回傳 83KB 輕量殼頁 (has_ds1=False) 並寫入 cookie；
            # 重試時重建乾淨 Session 即可恢復完整 2MB SSR 頁面。
            cur_session = fp.build_google_flights_session()
        try:
            resp = cur_session.get(url, timeout=fp.REQUEST_TIMEOUT_SECONDS)
            resp.raise_for_status()
        except Exception as exc:
            last_reason = f"HTTP錯誤({type(exc).__name__})"
            continue

        has_script, options = fp.parse_flights_html(
            resp.text,
            priced_passengers=1,
            max_stops=max_stops,
            max_layover_minutes=max_layover_minutes,
        )
        if not has_script:
            last_reason = "輕量殼頁重試中"
            continue
        if options:
            pool = options
            if require_single_stopover and expected_airline:
                carrier_opts = [o for o in options if " / ".join(o.airlines) == expected_airline]
                if carrier_opts:
                    pool = carrier_opts
            best = min(pool, key=lambda o: o.per_person_price_twd)
            return best.per_person_price_twd, "requests:ds1"

        # 純文字備援：從 HTML 文字中抓取 NT$ / TWD 價格（禁止任何截圖）
        matches = re.findall(r"(?:NT\$|TWD\s*)\s*([0-9]{1,3}(?:,[0-9]{3})+)", resp.text)
        nums = [int(m.replace(",", "")) for m in matches if 1500 <= int(m.replace(",", "")) <= 120000]
        if nums:
            return min(nums), "requests:text"
        last_reason = "網頁查無票價"
    return None, last_reason


def _extract_min_price_via_playwright_text(url: str) -> tuple[int | None, str]:
    """可選無頭 Playwright 純文字抽取（嚴禁截圖）。"""
    try:
        from playwright.sync_api import sync_playwright  # type: ignore
    except ImportError:
        return None, "無Playwright"

    try:
        with sync_playwright() as p:
            browser = p.chromium.launch(headless=True)
            context = browser.new_context(locale="zh-TW")
            context.add_cookies([{"name": "SOCS", "value": "CAESHAgBEhIaAB", "domain": ".google.com", "path": "/"}])
            page = context.new_page()
            page.goto(url, wait_until="networkidle", timeout=30000)
            body_text = page.inner_text("body")
            browser.close()
        matches = re.findall(r"(?:NT\$|TWD\s*)\s*([0-9]{1,3}(?:,[0-9]{3})+)", body_text)
        nums = [int(m.replace(",", "")) for m in matches if 1500 <= int(m.replace(",", "")) <= 120000]
        if nums:
            return min(nums), "playwright:text"
        return None, "Playwright無票價"
    except Exception as exc:
        return None, f"Playwright錯誤({type(exc).__name__})"


def fetch_live_price_for_card(
    session: Any,
    card: dict[str, Any],
    *,
    use_playwright: bool = False,
) -> tuple[int | None, str]:
    dec = fp.decode_booking_url(str(card["booking_url"]))
    leg0 = (dec.get("legs") or [{}])[0]
    max_stops = leg0.get("max_stops")
    max_layover = leg0.get("max_layover_minutes") or 1680

    if card.get("price_source") == "oneway_sum" and card.get("outbound_booking_url") and card.get("return_booking_url"):
        p_out, src_out = _extract_min_price_via_requests(
            session, str(card["outbound_booking_url"]), max_stops=max_stops, max_layover_minutes=max_layover
        )
        time.sleep(0.25)
        p_ret, src_ret = _extract_min_price_via_requests(
            session, str(card["return_booking_url"]), max_stops=max_stops, max_layover_minutes=max_layover
        )
        if p_out is not None and p_ret is not None:
            return p_out + p_ret, f"{src_out}+{src_ret}"
        return None, f"開口雙單程抽驗失敗({src_out}/{src_ret})"

    if use_playwright:
        pw_price, pw_src = _extract_min_price_via_playwright_text(str(card["booking_url"]))
        if pw_price is not None:
            return pw_price, pw_src

    is_stopover_card = (card.get("layover_plan") or {}).get("kind") in ("single_day_tour", "single_stopover")
    match_carrier = bool(is_stopover_card or card.get("is_full_service_alt") or (card.get("is_lcc") is False))
    price, src = _extract_min_price_via_requests(
        session,
        str(card["booking_url"]),
        max_stops=max_stops,
        max_layover_minutes=max_layover,
        expected_airline=str(card.get("airline", "")),
        require_single_stopover=match_carrier,
    )
    if price is None and not use_playwright:
        # 若 requests 無法解析，自動嘗試無頭 Playwright 純文字備援（若有安裝）
        pw_price, pw_src = _extract_min_price_via_playwright_text(str(card["booking_url"]))
        if pw_price is not None:
            return pw_price, pw_src
    return price, src


def run_audit_urls(
    *,
    max_diff_twd: int = 500,
    prune_anomalies: bool = False,
    use_playwright: bool = False,
    sample_round: int = 1,
) -> int:
    if not DASHBOARD_JSON_PATH.exists():
        print(f"[FAIL] 找不到 {DASHBOARD_JSON_PATH}，請先執行 python fetch_prices.py", file=sys.stderr)
        return 1

    payload = json.loads(DASHBOARD_JSON_PATH.read_text(encoding="utf-8"))
    proposals: list[dict[str, Any]] = list(payload.get("proposals", []))
    audit_cst = fp.format_cst_timestamp()

    # Step 1: 全卡片 booking_url 解碼核對
    url_anomalies: list[dict[str, Any]] = []
    bad_card_ids: set[int] = set()
    for idx, card in enumerate(proposals):
        errs = verify_proposal_booking_url(card)
        if errs:
            bad_card_ids.add(idx)
            url_anomalies.append(
                {
                    "type": "URL_MISMATCH",
                    "route": card.get("route", ""),
                    "travel_dates_short": card.get("travel_dates_short", ""),
                    "card_price_twd": card.get("flight_price_twd"),
                    "live_price_twd": None,
                    "diff_twd": None,
                    "reason": "; ".join(errs),
                }
            )

    # Step 2: 僅從「已成功抓到實價的卡片」中抽取最多 5 筆進行零截圖實價對帳；
    # 若單筆遇 Google Flights 暫時無回應，自動重試並跳過（可補抽遞補樣本），絕不誤刪有效卡片或將儀表板清空歸零。
    candidate_pool = select_audit_samples(proposals, count=min(len(proposals), 10), sample_round=sample_round)
    session = fp.build_google_flights_session()
    sample_results: list[dict[str, Any]] = []
    price_anomalies: list[dict[str, Any]] = []
    passed_count = 0
    verified_count = 0
    skipped_transient_count = 0
    target_verified = min(5, len(candidate_pool))

    for attempt_idx, card in enumerate(candidate_pool, 1):
        if verified_count >= target_verified:
            break
        if attempt_idx > 1:
            time.sleep(0.3)
        card_price = int(card["flight_price_twd"])
        live_price, extractor = fetch_live_price_for_card(session, card, use_playwright=use_playwright)
        route = str(card.get("route", ""))
        dates_s = str(card.get("travel_dates_short") or card.get("travel_dates", ""))
        url_errs = verify_proposal_booking_url(card)

        if url_errs:
            verified_count += 1
            diff_val = None
            passed = False
            reason = "; ".join(url_errs)
            line = f"[{verified_count}/{target_verified}] FAIL | {route} {dates_s} | 卡片 NT${card_price:,} vs 實價 N/A ({reason})"
        elif live_price is None:
            # Google Flights 暫時無回應／限流 -> 跳過此筆且不加入 bad_card_ids，避免誤刪有效卡片導致歸零
            skipped_transient_count += 1
            print(f"[SKIP] {route} {dates_s} | Google Flights 暫時無回應 ({extractor})，已跳過且保留卡片")
            continue
        else:
            verified_count += 1
            diff_val = abs(card_price - live_price)
            passed = diff_val <= max_diff_twd
            if passed:
                passed_count += 1
                reason = f"誤差 NT${diff_val:,} <= {max_diff_twd}"
                line = f"[{verified_count}/{target_verified}] PASS | {route} {dates_s} | 卡片 NT${card_price:,} vs 實價 NT${live_price:,} (誤差 NT${diff_val:,} <= {max_diff_twd})"
            else:
                reason = f"誤差 NT${diff_val:,} > {max_diff_twd}"
                line = f"[{verified_count}/{target_verified}] FAIL | {route} {dates_s} | 卡片 NT${card_price:,} vs 實價 NT${live_price:,} (誤差 NT${diff_val:,} > {max_diff_twd})"

        # 精簡輸出：終端機列印純文字比對結果
        print(line)

        res_obj = {
            "rank": verified_count,
            "passed": passed,
            "route": route,
            "zone_name": card.get("zone_name", ""),
            "travel_dates_short": dates_s,
            "card_price_twd": card_price,
            "live_price_twd": live_price,
            "diff_twd": diff_val,
            "extractor": extractor,
            "reason": reason,
        }
        sample_results.append(res_obj)
        if not passed:
            price_anomalies.append(
                {
                    "type": "PRICE_DIFF_OVER_CAP",
                    "route": route,
                    "travel_dates_short": dates_s,
                    "card_price_twd": card_price,
                    "live_price_twd": live_price,
                    "diff_twd": diff_val,
                    "reason": reason,
                }
            )
            for idx, orig_card in enumerate(proposals):
                if orig_card is card:
                    bad_card_ids.add(idx)

    all_anomalies = [*url_anomalies, *price_anomalies]

    # Step 3: 雲端日常模式僅剔除確認異常之單筆卡片；嚴格保護絕不把既有有效卡片清空歸零！
    pruned_actual = 0
    if prune_anomalies and bad_card_ids:
        remaining = [c for idx, c in enumerate(proposals) if idx not in bad_card_ids]
        if len(remaining) > 0:
            bad_urls = {str(proposals[idx].get("booking_url", "")) for idx in bad_card_ids}
            pruned_actual = len(proposals) - len(remaining)
            payload["proposals"] = remaining
            payload["new_flash_deals"] = [
                fd for fd in payload.get("new_flash_deals", []) if str(fd.get("booking_url", "")) not in bad_urls
            ]
            payload["promo_airport_deals"] = [
                pd for pd in payload.get("promo_airport_deals", []) if str(pd.get("booking_url", "")) not in bad_urls
            ]
        else:
            print(
                f"[防歸零保護] 偵測到剔除動作會將有效卡片清空為 0（原有 {len(proposals)} 筆），已中止剔除以保留既有有效卡片。",
                file=sys.stderr,
            )

    final_proposals = fp.filter_purchasable_proposals(payload.get("proposals", []))
    payload["proposals"] = final_proposals
    total_samples = verified_count
    all_ok = (len(url_anomalies) == 0) and (passed_count == total_samples) and (total_samples > 0)
    if all_ok:
        health_status = "HEALTHY"
        skip_note = f"｜另有 {skipped_transient_count} 筆暫時無回應已跳過" if skipped_transient_count else ""
        summary_text = f"✅ 實價對帳通過：{passed_count}/{total_samples} 筆誤差 <= NT${max_diff_twd}（全站 {len(final_proposals)} 筆 URL 參數 100% 吻合{skip_note}）"
    elif total_samples == 0 and len(url_anomalies) == 0 and skipped_transient_count > 0:
        health_status = "DEGRADED_SKIPPED"
        summary_text = (
            f"⚠️ 對帳時 Google Flights 暫時無回應（跳過 {skipped_transient_count} 筆，未誤刪任何卡片；"
            f"保留既有 {len(final_proposals)} 筆有效卡片）"
        )
    elif prune_anomalies:
        health_status = "DEGRADED_PRUNED"
        summary_text = (
            f"⚠️ 實價對帳通過：{passed_count}/{total_samples} 筆誤差 <= NT${max_diff_twd}｜"
            f"已安全剔除 {pruned_actual} 筆異常航線（保留 {len(final_proposals)} 筆有效卡片）"
        )
    else:
        health_status = "FAILED"
        summary_text = (
            f"❌ 實價對帳異常：{passed_count}/{total_samples} 筆通過｜"
            f"發現 {len(all_anomalies)} 筆異常（URL異常 {len(url_anomalies)} / 價差>{max_diff_twd} {len(price_anomalies)}）"
        )

    payload["audit_health"] = {
        "last_fetch_cst": payload.get("meta", {}).get("updated_at", audit_cst),
        "last_audit_cst": audit_cst,
        "status": health_status,
        "summary_text": summary_text,
        "passed_count": passed_count,
        "sampled_count": total_samples,
        "skipped_transient_count": skipped_transient_count,
        "url_checked_count": len(final_proposals),
        "url_failed_count": len(url_anomalies),
        "max_diff_twd": max_diff_twd,
        "sample_results": sample_results,
        "intercepted_anomalies": all_anomalies,
    }
    fp.rebuild_summary(payload)

    DASHBOARD_JSON_PATH.write_text(json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")
    fp.generate_daily_digest(payload=payload, digest_path=DIGEST_MD_PATH)
    fp.inject_data_into_index_html(payload, INDEX_HTML_PATH)

    if not all_ok and not prune_anomalies and health_status != "DEGRADED_SKIPPED":
        return 1
    return 0


def main() -> int:
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    if hasattr(sys.stderr, "reconfigure"):
        sys.stderr.reconfigure(encoding="utf-8", errors="replace")

    parser = argparse.ArgumentParser(description="2027 機票追蹤系統 0 Token 規則自檢與零截圖對帳 (SPEC.md)")
    parser.add_argument("--check-output", action="store_true", help="檢查 dashboard_data.json 與 index.html")
    parser.add_argument("--audit-urls", action="store_true", help="執行零截圖 URL 解碼與前 5 筆實價自動對帳")
    parser.add_argument(
        "--prune-anomalies",
        action="store_true",
        help="雲端日常模式：誤差 > NT$500 或 URL 異常自動標記並從網頁與快報剔除",
    )
    parser.add_argument("--use-playwright", action="store_true", help="優先使用無頭 Playwright 純文字抽價（禁止截圖）")
    parser.add_argument("--sample-round", type=int, default=1, choices=[1, 2, 3], help="多輪多樣本抽驗批次 (1/2/3)")
    parser.add_argument(
        "--audit-all-rounds",
        action="store_true",
        help="一次執行全部 3 輪多樣本實價對帳（Round 2 -> Round 3 -> Round 1 並回寫健康度狀態列）",
    )
    args = parser.parse_args()

    # 若僅執行 --audit-urls，保持終端機輸出極致精簡（僅 5 行純文字對帳結果）
    if args.audit_urls and not args.check_output and not args.audit_all_rounds:
        prune = bool(args.prune_anomalies or os.environ.get("GITHUB_ACTIONS", "").lower() == "true")
        return run_audit_urls(
            max_diff_twd=500,
            prune_anomalies=prune,
            use_playwright=args.use_playwright,
            sample_round=args.sample_round,
        )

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

    if args.audit_all_rounds:
        prune = bool(args.prune_anomalies or os.environ.get("GITHUB_ACTIONS", "").lower() == "true")
        # 依序執行 Round 2 -> Round 3 -> Round 1（最後由 Round 1 回寫標準健康度狀態列）
        rc_all = 0
        for rnd, label in (
            (2, "Round 2：北海道 / 東京樞紐 / 大陸東北 / 川西成渝 / A進B出"),
            (3, "Round 3：松山出發 TSA / 2月初春 / 3月峴港 / A進B出 #2 / 米子"),
            (1, "Round 1（最終回寫）：全場最低價 / 米子 YGJ / 日本東北 SDJ / 岡山 OKJ / A進B出"),
        ):
            print(f"\n--- {label} ---")
            rc = run_audit_urls(
                max_diff_twd=500,
                prune_anomalies=prune,
                use_playwright=args.use_playwright,
                sample_round=rnd,
            )
            if rc != 0:
                rc_all = rc
        return rc_all

    if args.audit_urls:
        prune = bool(args.prune_anomalies or os.environ.get("GITHUB_ACTIONS", "").lower() == "true")
        return run_audit_urls(
            max_diff_twd=500,
            prune_anomalies=prune,
            use_playwright=args.use_playwright,
            sample_round=args.sample_round,
        )

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
