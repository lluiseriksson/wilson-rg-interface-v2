"""Pytest zero-float exact verification tests for ARR-2026-0WG9YDY5BA9S3RF4 (v2)."""
from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_audit() -> None:
    res = ast_zero_float_audit.run_audit()
    assert res["violations"] == 0


def test_suite_1_af_flow_and_summability() -> None:
    res = exact_verify.verify_suite_1_af_flow()
    assert res["status"] == "PASS"
    assert res["checked_triples"] == 108


def test_suite_2_rstaple_support_and_threshold() -> None:
    res = exact_verify.verify_suite_2_rstaple_support()
    assert res["status"] == "PASS"
    assert res["overlap_witnesses"]["r=1,n=2,u=1"] == -3
    assert res["overlap_witnesses"]["r=2,n=3,u=2"] == -5


def test_suite_3_adversarial_collapse_and_antibypass() -> None:
    res = exact_verify.verify_suite_3_adversarial_and_noncollapse()
    assert res["status"] == "PASS"
    assert res["distinct_v2_points"] == 90


def test_suite_4_z2_ladder_enumeration_and_w1() -> None:
    res = exact_verify.verify_suite_4_z2_ladder_exact()
    assert res["status"] == "PASS"
    assert Fraction(res["W1_c2_over_c0_exact"]) > Fraction(18, 1)


def test_suite_5_symbolic_identity_and_w3() -> None:
    res = exact_verify.verify_suite_5_symbolic_and_w3()
    assert res["status"] == "PASS"
    assert res["W3_u1_values"]["n=1"] == "5/9"
    assert res["W3_u1_values"]["n=2"] == "169/288"


def test_suite_6_lean_inventory() -> None:
    res = exact_verify.verify_suite_6_lean_inventory()
    assert res["audited_theorem_count"] == 38


def test_exact_witnesses_json_roundtrip() -> None:
    rep = exact_verify.run_all()
    saved = json.loads((ROOT / "data" / "exact_witnesses.json").read_text(encoding="utf-8"))
    assert saved == rep
