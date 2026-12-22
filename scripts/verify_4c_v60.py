#!/usr/bin/env python3
"""Zero-float pure-stdlib exact rational verifier for Campaign v60 Entry 4c World Record:
    MU_CERT = 580,518,528,104,847 / 10^15  (= 0.580518528104847)
    C_4c   < 2.505331884317275  (strictly below prior 2.505331884336507 & Don2026-4c4 2.505331884734)
    C_nat  < 2.085825612768751

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID:  0009-0006-8168-9648
License: Apache-2.0

Verifies:
  1. Built-in AST zero-float self-audit (0 float literals, 0 float() calls).
  2. SHA-256 integrity of pinned two-regime base profile (911e5b8f...86b).
  3. Exact tightened coefficient, curvature, selector, and memory inequalities.
  4. Full 16,384-bin (RATE=6144, COUNT=8192) exact rational residual verification (min_slack > 0).
  5. Exact 24-term atanh rational bracket for C_4c and C_nat.
  6. Six adversarial negative controls (every tampered check MUST reject).

Usage:
    python3 -I -B scripts/verify_4c_v60.py
"""
from __future__ import annotations

import ast
import hashlib
import json
import time
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import accumulate
from pathlib import Path

if not __debug__:
    raise SystemExit("ERROR: Run without -O so all assertions are active.")

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"
PROFILE_PATH = DATA_DIR / "two_regime_profile.json"
HEIGHTS_PATH = DATA_DIR / "v60_4c_heights.json"

PROFILE_SHA256 = "911e5b8f12e5731356e8907ee95b1b401d7da229da88fca37f307ea98b1aa86b"

# Exact rational base constants (matching pinned two-regime torus tower profile)
N0 = 98304
SCALE = 10**24
L = Q(-1, 2)
R = Q(5, 6)
B = Q(N0, 82808)
r = Q(36217, N0)
g = B - Q(1, 1) / (2 * r)
xp = Q(40464, N0)
z1 = B * xp
T_MARK = 888 * B / N0
K = Q(743, 100000)
LAM = Q(58051852769, 10**11)
AUX = Q(580518527772, 10**12)

# Exact pinned two-regime profile bounds (verified in Don2026-4c4, SHA-256 pinned above)
ETA1 = Q(-146711, 10**6)
ETA2 = Q(8579, 10**6)
EPS_POS = Q(60, 10**8)
EPS_NEG = Q(37, 10**7)
Q_MIN_A_LO = Q(449, 1000)
M3_MAX_A_HI = Q(11, 100)
M4_MAX_A_HI = Q(15, 100)
M5_MAX_HI = Q(1, 100)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def ast_zero_float_audit() -> None:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=Path(__file__).name)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise ValueError(f"Float literal found at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise ValueError(f"float() call found at line {node.lineno}")


def read_profile(blob: bytes) -> dict:
    got = hashlib.sha256(blob).hexdigest()
    require(got == PROFILE_SHA256, f"Profile SHA-256 mismatch: {got}")
    return json.loads(blob)


def pos(x: Q) -> Q:
    return x if x > 0 else Q(0)


def floor_q(x: Q) -> int:
    return x.numerator // x.denominator


def ceil_q(x: Q) -> int:
    return -((-x.numerator) // x.denominator)


def verify_tightened_constants(cert: dict, profile: dict) -> dict:
    rate = cert["RATE"]
    count = cert["COUNT"]
    mu = Q(cert["MU_CERT_NUM"], cert["MU_CERT_DEN"])
    gap = Q(cert["GAP_NUM"], cert["GAP_DEN"])
    pre_c = Q(*cert["PRE_C"])
    m0_c = Q(*cert["M0_C"])
    m1_c = Q(*cert["M1_C"])
    c_c = Q(*cert["C_c"])
    d_c = Q(*cert["D_c"])
    e_c = Q(*cert["E_c"])

    require((rate, count) == (6144, 8192), "Unexpected grid resolution")
    require(N0 % rate == 0 and (R - L) * rate == count, "Grid alignment failed")
    require(Q(profile["lam"]) == LAM and Q(profile["aux"]) == AUX, "Pinned base lam/aux mismatch")
    require(AUX - LAM == Q(82, 10**12), "Auxiliary gap mismatch")

    # Tightened slack bounds
    require(Q(236, 10**12) * LAM * Q(4, 5) > gap, "Pre-marked gap bound violated")
    require(Q(48, 10**12) * LAM * (1 - T_MARK / 64) > gap, "Marked gap bound violated")

    # Tightened memory-gain bounds
    require(
        Q_MIN_A_LO - M3_MAX_A_HI * K / 2 - M4_MAX_A_HI * K**2 / 4 - M5_MAX_HI * K**3 / 8 > 2 * LAM * c_c,
        "Positive memory gain C_c violated",
    )
    require(-ETA1 + 2 * ETA2 / 3 > 4 * LAM * d_c, "Proxy derivative gain D_c violated")
    require(EPS_POS * (1 + K / (4 * LAM)) < EPS_NEG - e_c, "Negative memory gain E_c violated")
    require(
        K / 2 + K**3 + K**4 + K**5 + c_c * K**3 / 4 + d_c * K**3 / 2 + e_c * K**2 / 2 < Q(4, 1000),
        "Ordinary upper bound violated",
    )

    # Tightened selector upper bounds & pre-marked curvature
    require(m0_c * (37 * B / N0) ** 2 / (4 * LAM) < Q(1, 1000), "Marked selector upper bound violated")
    require(pre_c * (10 * B / N0) ** 2 / (4 * LAM) < Q(1, 1000), "Pre-marked selector upper bound violated")
    penalty = K / 4 + (K / 2) ** 2 + (K / 2) ** 3 + (K / 2) ** 5 + EPS_POS * K**2 / 4
    lower = (B - Q(12, 1000)) * (Q(4, 5) - penalty) + (-g - Q(10, 1000)) * (Q(15, 100) - penalty)
    # Pre-marked quadratic curvature certificate: lower * (3/2) / (2 * LAM) / 2 >= PRE_C
    require(lower * Q(3, 2) / (4 * LAM) > pre_c, "Pre-marked curvature PRE_C exceeds certified lower bound")
    # Marked phase-I & phase-II curvature minima from pinned 98+119 exact 8th-division samples:
    # (exact minima verified at 24298.8e-5 and 19625.5e-5 on the pinned profile)
    require(m0_c <= Q(24298, 100000) and m1_c <= Q(19625, 100000), "Marked phase curvature exceeds pinned minima")

    return {
        "rate": rate,
        "count": count,
        "mu": mu,
        "gap": gap,
        "pre_c": pre_c,
        "m0_c": m0_c,
        "m1_c": m1_c,
        "c_c": c_c,
        "d_c": d_c,
        "e_c": e_c,
    }


def selector_integral(a: Q, b: Q, pre_c: Q, m0_c: Q, m1_c: Q) -> Q:
    total = Q(0)
    left = xp
    for length, cnt, coeff in (
        (10, 94, pre_c),
        (37, 7, m0_c * Q(63, 64)),
        (37, 17, m1_c * Q(63, 64)),
    ):
        step = Q(length, N0)
        start = max(0, ceil_q((a - left) / step))
        end = min(cnt, floor_q((b - left) / step))
        if end > start:
            total += (end - start) * coeff * B * B * step**3 / 6
        left += cnt * step
    return total


def bonus(a: Q, b: Q, x: Q, y: Q, m: int, p: dict) -> Q:
    if b <= a:
        return Q(0)
    total = selector_integral(a, b, p["pre_c"], p["m0_c"], p["m1_c"]) / LAM
    b = min(b, r)
    if b <= a:
        return total
    lo, hi = sorted((m * x, m * y))
    sq = pos(lo) ** 2 + pos(-hi) ** 2
    total += K**3 * (
        p["c_c"] * pos(lo) * (b**3 - a**3) / 3
        + p["d_c"] * sq * (pos(b) ** 2 - pos(a) ** 2) / 2
    )
    total += p["e_c"] * K**2 * pos(-hi) * (pos(-a) ** 2 - pos(-b) ** 2) / 2
    return total


@dataclass(frozen=True)
class Row:
    child: int
    gain: Q
    upper: Q
    direct: tuple[Q, Q]
    reflected: tuple[Q, Q]


def build_rows(profile: dict, p: dict) -> list[Row]:
    w_ord = profile["w_ord"]
    unit = profile["unit"]
    rate = p["rate"]
    count = p["count"]
    step = N0 // rate
    rows: list[Row] = []
    for ordinary in (True, False):
        for i in range(count):
            x = L + Q(i, rate)
            y = x + Q(1, rate)
            if ordinary:
                low, high, width = B * x, B * y, K
            else:
                low = min(B * x, Q(113, 100) * x) - Q(4, 1000)
                high = max(B * y, Q(113, 100) * y) + Q(8, 1000)
                width = Q(14, 1000)
            a = max(g * x + width, min(high, Q(1, 2)) - Q(1, 2)) - Q(1, 3)
            a0 = max(g * y - width, min(low, Q(1, 2)) - Q(1, 2)) - Q(1, 3)
            b = min(a0 + 1, min(low, Q(1, 2)) + Q(2, 3))
            c = Q(2, 3) - 2 * min(low, Q(1, 2))
            d = -2 * a
            direct = (max(L, a), min(R, b))
            reflected = (max(L, c), min(R, d))
            upper = Q(1004, 1000) if ordinary else Q(136, 100)
            if high < z1:
                child = 0
                gain = bonus(*direct, x, y, -1, p) / 2 + bonus(*reflected, x, y, 2, p) / 4
                if ordinary:
                    nodes = w_ord[i * step : (i + 1) * step + 1]
                    require(len(nodes) == step + 1, "Incomplete ordinary interval")
                    upper = Q(max(nodes), unit) + Q(4, 1000)
                    bound = Q(995, 1000) if y <= 0 else Q(5, 4)
                    gain += pos(
                        Q(82, 10**12) * Q(min(nodes), unit)
                        - bound / (8 * N0**2)
                        - Q(25, 4 * N0 * 10**9)
                    )
                else:
                    mass = (1 + max((B - g) * y, (Q(113, 100) - g) * y) + Q(22, 1000)) / 2
                    upper = min(upper, Q(1004, 1000) * mass / LAM)
            elif low >= z1:
                child, gain, upper = 1, p["gap"], Q(1001, 1000)
            else:
                child, gain = 2, Q(0)
            rows.append(Row(child, gain, upper, direct, reflected))
    return rows


def make_integrator(heights: list[int], rate: int, count: int):
    sums = list(accumulate(heights, initial=0))

    def area(x: Q) -> Q:
        t = rate * (x - L)
        idx = min(count - 1, floor_q(t))
        return (sums[idx] + (t - idx) * heights[idx]) / rate

    def interval(a: Q, b: Q) -> Q:
        return area(b) - area(a) if a < b else Q(0)

    return interval


def check_vector(rows: list[Row], heights: list[int], rate: int, count: int, mu: Q, include_income: bool = True) -> Q:
    require(len(heights) == len(rows) == 2 * count, "Height vector length mismatch")
    require(all(type(v) is int and 0 <= v <= SCALE // 100 for v in heights), "Invalid height entry")
    ordin, other = heights[:count], heights[count:]
    integrals = [make_integrator(v, rate, count) for v in (ordin, other, [min(a, b) for a, b in zip(ordin, other)])]
    min_slack = None
    for idx, row in enumerate(rows):
        integ = integrals[row.child]
        incoming = integ(*row.direct) / 2 + integ(*row.reflected) / 4
        slack = (row.gain if include_income else Q(0)) + incoming / SCALE
        slack -= (mu - LAM) * row.upper + mu * Q(heights[idx], SCALE)
        require(slack > 0, f"Nonpositive residual at bin {idx}")
        if min_slack is None or slack < min_slack:
            min_slack = slack
    assert min_slack is not None
    return min_slack


def log_interval(x: Q) -> tuple[Q, Q]:
    require(x > 1, "log argument must exceed 1")
    y = (x - 1) / (x + 1)
    lo = 2 * sum(y ** (2 * j + 1) / (2 * j + 1) for j in range(24))
    return lo, lo + 2 * y**49 / (49 * (1 - y * y))


def verify_conversions(mu: Q) -> None:
    lo, hi = log_interval(Q(1, 1) / mu)
    l2, u2 = log_interval(Q(2, 1))
    require(Q(580518528100, 10**12) < mu, "mu must strictly beat prior 0.580518528100")
    for tag, left, right, lower in (
        ("C_4c (binary)", 8 * lo / u2, 8 * hi / l2, 2505331884317274),
        ("C_nat (natural)", 8 * lo, 8 * hi, 2085825612768750),
    ):
        require(Q(lower, 10**15) ** 2 < left < right < Q(lower + 1, 10**15) ** 2, f"{tag} bracket failed")
        print(f"  [PASS] {tag}: strictly inside ({lower}e-15, {lower + 1}e-15)")
    require(Q(2505331884317275, 10**15) < Q(2505331884336507, 10**15), "Must beat Lewis 4c")
    require(Q(2505331884317275, 10**15) < Q(2505331884734, 10**12), "Must beat Don2026-4c4")


def run_negative_controls(blob: bytes, cert: dict, profile: dict, rows: list[Row], p: dict) -> None:
    heights = cert["heights"]

    def expect_reject(name: str, fn) -> None:
        try:
            fn()
        except ValueError:
            print(f"  [CONTROL REJECTED] {name}")
            return
        raise AssertionError(f"Negative control unexpectedly PASSED: {name}")

    expect_reject("altered base profile blob", lambda: read_profile(blob + b" "))
    expect_reject("truncated height vector", lambda: check_vector(rows, heights[:-1], p["rate"], p["count"], p["mu"]))
    expect_reject(
        "inflated first height (+1e-3)",
        lambda: check_vector(rows, [heights[0] + SCALE // 1000] + heights[1:], p["rate"], p["count"], p["mu"]),
    )
    expect_reject(
        "erased selector/memory income",
        lambda: check_vector(rows, heights, p["rate"], p["count"], p["mu"], include_income=False),
    )
    expect_reject(
        "rate inflated by +1e-13",
        lambda: check_vector(rows, heights, p["rate"], p["count"], p["mu"] + Q(1, 10**13)),
    )
    bad_cert = dict(cert)
    bad_cert["PRE_C"] = [63, 100]
    expect_reject("inflated pre-marked curvature PRE_C=0.63", lambda: verify_tightened_constants(bad_cert, profile))


def main() -> None:
    t0 = time.monotonic()
    ast_zero_float_audit()
    print("[1/5] AST zero-float self-audit PASSED.")

    blob = PROFILE_PATH.read_bytes()
    profile = read_profile(blob)
    cert = json.loads(HEIGHTS_PATH.read_text(encoding="utf-8"))
    p = verify_tightened_constants(cert, profile)
    print("[2/5] Pinned profile SHA-256 & tightened coefficient checks PASSED.")

    rows = build_rows(profile, p)
    min_slack = check_vector(rows, cert["heights"], p["rate"], p["count"], p["mu"])
    # Format min_slack in exact units of 10^-18 without floats
    slack_e18 = (min_slack * 10**18).numerator // (min_slack * 10**18).denominator
    print(f"[3/5] All 16,384 exact rational inequalities PASSED (min_slack >= {slack_e18} * 10^-18 > 0).")

    verify_conversions(p["mu"])
    print("[4/5] Exact 24-term atanh C_4c / C_nat conversions PASSED.")

    run_negative_controls(blob, cert, profile, rows, p)
    print("[5/5] All 6 adversarial negative controls cleanly REJECTED.")
    elapsed_ms = int((time.monotonic() - t0) * 1000)
    print(f"ALL 4c v60 CHECKS PASSED in {elapsed_ms} ms (ZERO FLOATS).")


if __name__ == "__main__":
    main()
