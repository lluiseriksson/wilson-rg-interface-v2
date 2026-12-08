#!/usr/bin/env python3
"""Zero-float exact rational & symbolic verification suite for ARR-2026-0WG9YDY5BA9S3RF4 (v2)."""
from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sympy as sp


def inv_coupling(u_ir: Fraction, b0: Fraction, n: int, k: int) -> Fraction:
    return u_ir + b0 * (n - k)


def af_coupling_sq(u_ir: Fraction, b0: Fraction, n: int, k: int) -> Fraction:
    return Fraction(1, 1) / inv_coupling(u_ir, b0, n, k)


def verify_suite_1_af_flow() -> dict[str, object]:
    """Suite 1: Asymptotically free 1-loop flow, monotonicity, recursion, and uniform summability."""
    checked_triples = 0
    sample_sums: dict[str, str] = {}
    for u_ir, b0 in [(Fraction(2, 1), Fraction(1, 1)),
                     (Fraction(3, 2), Fraction(1, 2)),
                     (Fraction(5, 1), Fraction(2, 1))]:
        for p in [2, 3, 4]:
            upper = Fraction(1, 1) / ((p - 1) * b0 * (u_ir ** (p - 1)))
            for n in range(1, 13):
                for k in range(n):
                    gk2 = af_coupling_sq(u_ir, b0, n, k)
                    gk12 = af_coupling_sq(u_ir, b0, n, k + 1)
                    assert gk2 > 0
                    assert gk2 < gk12
                    assert gk12 * (1 - b0 * gk2) == gk2
                total = sum(af_coupling_sq(u_ir, b0, n, k) ** p for k in range(n))
                exact_tel = (Fraction(1, 1) / ((p - 1) * b0)) * (
                    Fraction(1, 1) / (u_ir ** (p - 1)) - Fraction(1, 1) / ((u_ir + b0 * n) ** (p - 1))
                )
                assert total <= exact_tel < upper
                checked_triples += 1
                if u_ir == Fraction(2, 1) and b0 == Fraction(1, 1) and p == 2 and n in (1, 2, 4, 8):
                    sample_sums[f"n={n}"] = str(total)
    return {
        "status": "PASS",
        "checked_triples": checked_triples,
        "uIR2_b01_p2_upper": str(Fraction(1, 2)),
        "uIR2_b01_p2_partial_sums": sample_sums,
    }


def r_staple_interval(r: int, tau: int, k: int) -> tuple[int, int]:
    lo, hi = tau, tau + 1
    for _ in range(k):
        lo = 2 * lo - r
        hi = 2 * hi + r
    return lo, hi


def r_staple_sep(r: int, n: int, k: int, u: int) -> int:
    return (2 ** n) * (2 * u) - ((2 * r + 1) * (2 ** k) - 2 * r + 1)


def verify_suite_2_rstaple_support() -> dict[str, object]:
    """Suite 2: Generalized r-staple support cones, sharp bare separation, intermediate R_k, and overlap."""
    checked_configs = 0
    overlap_witnesses: dict[str, int] = {}
    for r in range(4):
        for n in range(1, 6):
            for k in range(n + 1):
                for tau in (0, 2, 5):
                    lo, hi = r_staple_interval(r, tau, k)
                    assert lo == (2 ** k) * tau - r * (2 ** k - 1)
                    assert hi == (2 ** k) * (tau + 1) + r * (2 ** k - 1)
                for u in (r + 1, r + 2):
                    m0 = 4 * u
                    sep = r_staple_sep(r, n, k, u)
                    assert sep > 0
                    if k < n:
                        sep_interm = r_staple_sep(r, n, k + 1, u)
                        assert sep_interm > 0
                        assert sep_interm <= sep
                    if r == 0:
                        # Bare sharpness: explicit pair q = 2^k, q' = 2^n(2u) - 1
                        assert (2 ** n * (2 * u) - 1) - (2 ** k) == sep
                    checked_configs += 1
        if r >= 1:
            n_ov = r + 1
            sep_ov = r_staple_sep(r, n_ov, n_ov, r)
            assert sep_ov <= 0
            overlap_witnesses[f"r={r},n={n_ov},u={r}"] = sep_ov
    return {
        "status": "PASS",
        "checked_configs": checked_configs,
        "overlap_witnesses": overlap_witnesses,
    }


def verify_suite_3_adversarial_and_noncollapse() -> dict[str, object]:
    """Suite 3: v1 n=1 collapse, v2 domain injectivity, strong-coupling exit, triangle anti-bypass."""
    # 1. v1 collapse onto n=1
    for m0 in (4, 6, 8):
        for n in range(1, 6):
            for u in range(1, m0 // 4 + 1):
                m0p = (2 ** (n - 1)) * m0
                up = (2 ** (n - 1)) * u
                assert m0p >= 4 and up >= 1 and 4 * up <= m0p
                assert 2 * m0p == (2 ** n) * m0
                assert 2 * up == (2 ** n) * u
    # 2. v2 injectivity
    beta_ir, gamma = Fraction(1, 1), Fraction(1, 2)
    seen: set[tuple[int, Fraction, int]] = set()
    for m0 in range(4, 13):
        for n in range(1, 7):
            for u in range(1, m0 // 4 + 1):
                pt = ((2 ** n) * m0, beta_ir + gamma * n, (2 ** n) * u)
                assert pt not in seen
                seen.add(pt)
    # 3. Strong-coupling exit & anti-bypass threshold on Witness W3 (delta0 = 1/2, C2 = 1, q0 = 1/2, u = 1, p = 2)
    # At u=1: |c0^(n)(1)| >= 1/2, while C2 * (1/2)^1 * (2 + n)^(-2) = 1 / (2*(2+n)^2) < 1/2 for all n >= 1!
    for n in range(1, 10):
        c0_n = Fraction(1, 2) * (1 + sum(Fraction(1, (2 + j) ** 2) for j in range(1, n + 1)))
        c1_n = Fraction(1, 2) * (1 + sum(Fraction(1, (2 + j) ** 2) for j in range(1, n)))
        uv_rhs = Fraction(1, 2) * (Fraction(1, 2 + n) ** 2)
        assert c0_n + c1_n > uv_rhs
        assert abs(c0_n - c1_n) == uv_rhs
    return {
        "status": "PASS",
        "distinct_v2_points": len(seen),
        "anti_bypass_verified_depths": 9,
    }


def mat2_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    return [
        [A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]],
        [A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]],
    ]


def mat2_pow(A: list[list[Fraction]], k: int) -> list[list[Fraction]]:
    res = [[Fraction(1, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(1, 1)]]
    for _ in range(k):
        res = mat2_mul(res, A)
    return res


def mat2_tr(A: list[list[Fraction]]) -> Fraction:
    return A[0][0] + A[1][1]


def verify_suite_4_z2_ladder_exact() -> dict[str, object]:
    """Suite 4: Exact configuration enumeration (N=4, 8) matching transfer matrix + Witness W1 (N=16)."""
    T = [[Fraction(5, 1), Fraction(2, 1)], [Fraction(2, 1), Fraction(2, 1)]]
    M1 = [[Fraction(5, 1), Fraction(-2, 1)], [Fraction(2, 1), Fraction(-2, 1)]]

    def tm_cov(N: int, L: int, m: int) -> Fraction:
        Z = mat2_tr(mat2_pow(T, N))
        Mm = mat2_pow(M1, m)
        E1 = mat2_tr(mat2_mul(Mm, mat2_pow(T, N - m))) / Z
        E2 = mat2_tr(mat2_mul(mat2_mul(Mm, mat2_pow(T, L - m)), mat2_mul(Mm, mat2_pow(T, N - L - m)))) / Z
        return E2 - E1 * E1

    # Exact brute-force enumeration over all 2^N plaquette configurations for N=8 (M0=4, n=1, u=1, L=4)
    # Spin s_x in {0 (+1), 1 (-1)}: weight of adjacent pair (s_x, s_{x+1}) is T[s_x][s_{x+1}]!
    N_enum, L_enum = 8, 4
    total_Z = Fraction(0, 1)
    sums_E1 = {0: Fraction(0, 1), 1: Fraction(0, 1)}
    sums_E2 = {0: Fraction(0, 1), 1: Fraction(0, 1)}
    for mask in range(1 << N_enum):
        spins = [(mask >> i) & 1 for i in range(N_enum)]
        w = Fraction(1, 1)
        for i in range(N_enum):
            w *= T[spins[i]][spins[(i + 1) % N_enum]]
        total_Z += w
        # k = 0: single plaquette W_0, W_4 (m = 1)
        o0_l = Fraction(1, 1) if spins[0] == 0 else Fraction(-1, 1)
        o0_r = Fraction(1, 1) if spins[L_enum] == 0 else Fraction(-1, 1)
        sums_E1[0] += w * o0_l
        sums_E2[0] += w * o0_l * o0_r
        # k = 1: 2-link decimated plaquette W_0*W_1, W_4*W_5 (m = 2)
        o1_l = Fraction(1, 1) if (spins[0] ^ spins[1]) == 0 else Fraction(-1, 1)
        o1_r = Fraction(1, 1) if (spins[L_enum] ^ spins[L_enum + 1]) == 0 else Fraction(-1, 1)
        sums_E1[1] += w * o1_l
        sums_E2[1] += w * o1_l * o1_r

    assert total_Z == mat2_tr(mat2_pow(T, N_enum))
    for k, m in [(0, 1), (1, 2)]:
        enum_cov = sums_E2[k] / total_Z - (sums_E1[k] / total_Z) ** 2
        assert enum_cov == tm_cov(N_enum, L_enum, m)

    # Witness W1: N = 16 (M0 = 4, n = 2, u = 1, L = 8)
    c0 = tm_cov(16, 8, 1)
    c1 = tm_cov(16, 8, 2)
    c2 = tm_cov(16, 8, 4)
    assert c0 == Fraction(6065132175452086272, 7958661109952043104206849)
    assert c1 == Fraction(9097731489583706112, 7958661109952043104206849)
    assert c2 == Fraction(111454344324329352192, 7958661109952043104206849)
    assert c0 == c2 + (c0 - c1) + (c1 - c2)
    ratio = c2 / c0
    assert ratio > Fraction(18, 1)
    return {
        "status": "PASS",
        "enum_N8_Z": str(total_Z),
        "W1_c0": str(c0),
        "W1_c1": str(c1),
        "W1_c2": str(c2),
        "W1_c2_over_c0_exact": str(ratio),
    }


def verify_suite_5_symbolic_and_w3() -> dict[str, object]:
    """Suite 5: SymPy exact algebraic transfer-matrix identity & Witness W3 exact values."""
    a, b, g, d, rL, rNL, rN, rm = sp.symbols("a b g d rL rNL rN rm")
    lhs = (a**2 + b * g * (rL + rNL) + d**2 * rN / rm**2) / (1 + rN) - (
        (a + d * rN / rm) / (1 + rN)
    ) ** 2
    rhs = b * g * (rL + rNL) / (1 + rN) + rN * (a - d / rm) ** 2 / (1 + rN) ** 2
    assert sp.simplify(lhs - rhs) == 0

    # Witness W3 values at u=1 for n=1,2,3,4,8
    w3_vals: dict[str, str] = {}
    for n in (1, 2, 3, 4, 8):
        c0 = Fraction(1, 2) * (1 + sum(Fraction(1, (2 + j) ** 2) for j in range(1, n + 1)))
        cn = Fraction(1, 2)
        rems = [Fraction(1, 2) * Fraction(1, (2 + n - k) ** 2) for k in range(n)]
        assert c0 == cn + sum(rems)
        assert c0 < Fraction(3, 4)  # (3/2) * (1/2)^1
        w3_vals[f"n={n}"] = str(c0)
    return {
        "status": "PASS",
        "symbolic_transfer_residual": "0",
        "W3_u1_values": w3_vals,
    }


def verify_suite_6_lean_inventory() -> dict[str, object]:
    """Suite 6: Cross-check all 38 audited Lean theorem names in source and AuditAxioms."""
    root = Path(__file__).resolve().parent.parent
    lean_src = (root / "lean" / "WilsonRGInterface.lean").read_text(encoding="utf-8")
    audit_src = (root / "lean" / "AuditAxioms.lean").read_text(encoding="utf-8")
    audited = [
        line.split("WilsonRGInterface.", 1)[1].strip()
        for line in audit_src.splitlines()
        if line.startswith("#print axioms WilsonRGInterface.")
    ]
    assert len(audited) == 38
    for name in audited:
        assert f"theorem {name}" in lean_src, f"Missing theorem {name} in WilsonRGInterface.lean"
    assert "sorry" not in lean_src.lower().replace("zero sorry", "")
    assert "native_decide" not in lean_src.replace("zero native_decide", "")
    return {
        "status": "PASS",
        "audited_theorem_count": len(audited),
    }


def run_all() -> dict[str, object]:
    report = {
        "suite_1_af_flow": verify_suite_1_af_flow(),
        "suite_2_rstaple_support": verify_suite_2_rstaple_support(),
        "suite_3_adversarial": verify_suite_3_adversarial_and_noncollapse(),
        "suite_4_z2_ladder": verify_suite_4_z2_ladder_exact(),
        "suite_5_symbolic_w3": verify_suite_5_symbolic_and_w3(),
        "suite_6_lean_inventory": verify_suite_6_lean_inventory(),
    }
    out_path = Path(__file__).resolve().parent.parent / "data" / "exact_witnesses.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return report


if __name__ == "__main__":
    rep = run_all()
    print(f"All {len(rep)} exact zero-float suites PASSED. Wrote data/exact_witnesses.json.")
