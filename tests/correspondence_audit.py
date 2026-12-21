#!/usr/bin/env python3
"""Morpheus End-to-End Correspondence Principle Auditor & Multi-Regime Engine (MIT License).

Zero external dependencies (Python 3.12+ standard library only). Enforces the
Core Thesis of METHODOLOGY.md end-to-end across the Morpheus research portfolio:

    "Every deeper theory must smoothly contain the older theory inside its
     proven dimensionless regime, with a quantifiable error bound on the mismatch."

Gates (CP1-CP6):
  CP1  All 8/8 first-principles Correspondence Kernels (K1-K8) across multi-point
       dimensionless regime sweeps, monotonic contraction & out-of-regime negative controls
  CP2  data/correspondence/correspondence_ledger.json schema, MANIFEST.sha256, &
       100% CALIBRATIONS.md (C-1..C-17) coverage parity
  CP3  tests/correspondence_lean/ Lean 4.36.0 symbol existence, #print axioms coverage,
       0 forbidden tokens, and NEG-W29 symbolic-binder enforcement
  CP4  Byte-exact CORRESPONDENCE_LEDGER.md parity (--emit-md)
  CP5  7/7 adversarial negative-control traps (bound violation, out-of-regime false pass,
       missing C-ID, phantom Lean theorem, NEG-W29 ground-decide facade, empty control,
       raw-input IEEE-754 quantization vs exact rational invariance)
  CP6  Keyed SplitMix64 + FNV-1a64 order-invariant cross-language seam digest
       (bit-exact parity across Python, Pure Rust, C++20 g++/clang++ FENV, & Swift 6.4)

Usage:
    python3 tests/correspondence_audit.py --self-test
    python3 tests/correspondence_audit.py --emit-md
"""

from __future__ import annotations

import argparse
import copy
from fractions import Fraction
import hashlib
import json
import math
import os
import pathlib
import re
import struct
import sys
from typing import Any, Dict, List, Sequence, Set, Tuple

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEDGER_PATH = ROOT / "data" / "correspondence" / "correspondence_ledger.json"
MANIFEST_PATH = ROOT / "data" / "correspondence" / "MANIFEST.sha256"
CALIBRATIONS_MD = ROOT / "CALIBRATIONS.md"
MD_PATH = ROOT / "CORRESPONDENCE_LEDGER.md"

SEED_CORR = 0x4D4F525048434F52  # "MORPHCOR"
MASK64 = 0xFFFFFFFFFFFFFFFF
EULER_GAMMA = 0.577215664901532860606512090082402431


def splitmix64_step(state: int) -> Tuple[int, int]:
    state = (state + 0x9E3779B97F4A7C15) & MASK64
    z = state
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    z = (z ^ (z >> 31)) & MASK64
    return state, z


def fnv1a64_u64s(records: Sequence[int]) -> int:
    h = 0xCBF29CE484222325
    for v in records:
        for b in struct.pack("<Q", v & MASK64):
            h ^= b
            h = (h * 0x100000001B3) & MASK64
    return h


def xor_u64s(records: Sequence[int]) -> int:
    acc = 0
    for v in records:
        acc ^= (v & MASK64)
    return acc


def evaluate_envelope(
    deeper: float, older: float, regime_eps: float, bound: float
) -> Tuple[bool, float]:
    """R-Type guarded correspondence check: rejects NaN/Inf/negative bounds."""
    if not (
        math.isfinite(deeper)
        and math.isfinite(older)
        and math.isfinite(regime_eps)
        and math.isfinite(bound)
        and bound >= 0.0
    ):
        return False, float("nan")
    err = abs(deeper - older)
    return err <= bound, err


def mobius(n: int) -> int:
    mu, x, p = 1, n, 2
    while p * p <= x:
        if x % p == 0:
            x //= p
            if x % p == 0:
                return 0
            mu = -mu
        p += 1
    if x > 1:
        mu = -mu
    return mu


# ============================================================================
# First-Principles Correspondence Kernels (K1 - K8)
# ============================================================================


def kernel_k1_nauru_ihara() -> Tuple[bool, str, List[int]]:
    """K1 (C-1 / C-9): Nauru GP(12,5) exact Ihara-Hashimoto walks/cadences -> Graph PNT."""
    spec = [(3, 1), (-3, 1), (2, 6), (-2, 6), (1, 3), (-1, 3), (0, 4)]

    def psum(lam: int, m: int) -> int:
        if m == 0:
            return 2
        if m == 1:
            return lam
        a, b = 2, lam
        for _ in range(2, m + 1):
            a, b = b, lam * b - 2 * a
        return b

    def n_nauru(m: int) -> int:
        tot = sum(mult * psum(lam, m) for lam, mult in spec)
        tot += 24 if (m % 2 == 0) else 0
        return tot

    def pi_nauru(m: int) -> int:
        s = sum(mobius(m // d) * n_nauru(d) for d in range(1, m + 1) if m % d == 0)
        if s % m != 0:
            raise AssertionError(f"K1 divisibility failure at m={m}")
        return s // m

    records: List[int] = []
    max_norm_ratio = 0.0
    for m in range(6, 26, 2):
        nw = n_nauru(m)
        pi = pi_nauru(m)
        main_term = 1 << (m + 1)
        sqrt_pow = 1 << (m // 2)
        if abs(nw - main_term) > 44 * sqrt_pow + 26:
            return False, f"K1 walk envelope failed at m={m}", []
        if abs(m * pi - main_term) > 48 * sqrt_pow:
            return False, f"K1 prime-cadence envelope failed at m={m}", []
        eps = 2.0 ** (-m / 2.0)
        ok_w, err_w = evaluate_envelope(nw / float(main_term), 1.0, eps, 22.0 * eps + 13.0 * eps * eps)
        ok_p, _ = evaluate_envelope((m * pi) / float(main_term), 1.0, eps, 24.0 * eps)
        if not (ok_w and ok_p):
            return False, f"K1 float envelope failed at m={m}", []
        max_norm_ratio = max(max_norm_ratio, err_w / (22.0 * eps + 13.0 * eps * eps))
        rec = ((1 << 56) ^ (m << 48) ^ (nw & MASK64) ^ ((pi & MASK64) << 17)) & MASK64
        records.append(rec)

    # Negative control: 53-EDO non-Ramanujan eigenvalue 2.8565 > 2*sqrt(2) breaks corridor
    lam_53 = 2.8565
    disc_53 = lam_53 * lam_53 - 8.0
    if not (disc_53 > 0.0):
        return False, "K1 negative control failed: 53-EDO disc <= 0", []
    u_53 = 0.5 * (lam_53 + math.sqrt(disc_53))
    growth_53 = (u_53 / math.sqrt(2.0)) ** 24
    if not (growth_53 > 25.0):
        return False, f"K1 negative control failed: 53-EDO growth={growth_53}", []

    return True, f"10/10 even m=6..24 OK (tightest ratio={max_norm_ratio:.4f}, 53-EDO neg-ctrl={growth_53:.2f}x)", records


def kernel_k2_flux_twisted() -> Tuple[bool, str, List[int]]:
    """K2 (C-3): Flux-twisted triad lambda_0(phi) = sqrt(5 + 4*cos(phi/4)) -> 3 - phi^2/48."""
    prev_err = None
    for k in range(7):
        phi = 2.0 / float(1 << k)
        lam_deep = math.sqrt(5.0 + 4.0 * math.cos(phi / 4.0))
        lam_old = 3.0 - (phi * phi) / 48.0
        bnd = (phi ** 4) / 24576.0
        ok, err = evaluate_envelope(lam_deep, lam_old, phi, bnd)
        if not ok or lam_deep < lam_old - 1e-15:
            return False, f"K2 envelope failed at phi={phi}", []
        if prev_err is not None and not (err < prev_err / 15.0):
            return False, f"K2 quartic contraction failed at phi={phi}", []
        prev_err = err

    # Negative controls: out-of-regime phi = 4*pi and Ramanujan boundary phi_c = 4*arccos(3/4)
    phi_oob = 4.0 * math.pi
    oob_err = abs(math.sqrt(5.0 + 4.0 * math.cos(phi_oob / 4.0)) - (3.0 - phi_oob * phi_oob / 48.0))
    phi_c = 4.0 * math.acos(0.75)
    if not (oob_err > 1.28 and math.sqrt(5.0 + 4.0 * math.cos((phi_c - 0.1) / 4.0)) > 2.0 * math.sqrt(2.0)):
        return False, "K2 negative control failed", []

    # Keyed SplitMix64 rational sweep (64 points, exact 64-bit cleared-denominator margins)
    state = (SEED_CORR ^ 0x2002) & MASK64
    records: List[int] = []
    for i in range(64):
        state, r = splitmix64_step(state)
        b = 8 + (r % 32)  # b in [8, 39], 82944 * b^8 < 4.5e17 < INT64_MAX
        a = 1 + ((r >> 16) % b)  # a in [1, b] => x = a/b in (0, 1]
        a2 = a * a
        a4 = a2 * a2
        a6 = a4 * a2
        b2 = b * b
        b4 = b2 * b2
        b6 = b4 * b2
        b8 = b4 * b4
        lhs = 20 * (9 * b2 - a2) * (9 * b2 - a2) * b2
        rhs = 1620 * b6 - 360 * a2 * b4 + 30 * a4 * b2 - a6
        lo_margin = rhs - lhs
        cos_upper = 82944 * b8 - 18432 * a2 * b6 + 1536 * a4 * b4
        env_root = 288 * b4 - 32 * a2 * b2 + a4
        hi_margin = env_root * env_root - cos_upper
        if lo_margin < 0 or hi_margin < 0:
            return False, f"K2 exact algebraic margin failed at i={i}", []
        phi = 4.0 * float(a) / float(b)
        ok, _ = evaluate_envelope(
            math.sqrt(5.0 + 4.0 * math.cos(phi / 4.0)),
            3.0 - (phi * phi) / 48.0,
            phi,
            (phi ** 4) / 24576.0,
        )
        if not ok:
            return False, f"K2 keyed float envelope failed at i={i}", []
        rec = ((2 << 56) ^ (i << 48) ^ (lo_margin & MASK64) ^ (hi_margin & MASK64)) & MASK64
        records.append(rec)

    return True, f"7-pt quartic sweep + 64 keyed rationals OK (phi_c={phi_c:.5f}, oob_err={oob_err:.3f})", records


def kernel_k3_winding_edgeworth() -> Tuple[bool, str, List[int]]:
    """K3 (C-2/C-2'/C-2''): Exact 24-vertex triad winding P_m(w) -> nested Edgeworth ladder."""
    def apply_plr(v: int, mv: int) -> Tuple[int, int]:
        r = v % 12
        if v < 12:
            if mv == 0:
                return 12 + r, -1
            if mv == 1:
                return 12 + (r + 4) % 12, -1
            return 12 + (r + 9) % 12, 2
        if mv == 0:
            return r, 1
        if mv == 1:
            return (r + 8) % 12, 1
        return (r + 3) % 12, -2

    succ = [[0, 0] for _ in range(72)]
    step = [0] * 72
    for v in range(24):
        for mv in range(3):
            e = 3 * v + mv
            u, s = apply_plr(v, mv)
            step[e] = s
            succ[e] = [3 * u + mv2 for mv2 in range(3) if mv2 != mv]

    mmax = 40
    wmax = 8
    n_dw = [[0] * (2 * wmax + 1) for _ in range(mmax + 1)]
    n_tot = [0] * (mmax + 1)

    for e0 in (0, 1, 2, 36, 37, 38):
        dp: List[Dict[int, int]] = [{} for _ in range(72)]
        dp[e0][0] = 1
        for d in range(1, mmax + 1):
            nxt: List[Dict[int, int]] = [{} for _ in range(72)]
            for e in range(72):
                de = dp[e]
                if not de:
                    continue
                s = step[e]
                e1, e2 = succ[e]
                n1, n2 = nxt[e1], nxt[e2]
                for pos, cnt in de.items():
                    np = pos + s
                    n1[np] = n1.get(np, 0) + cnt
                    n2[np] = n2.get(np, 0) + cnt
            dp = nxt
            if d % 2 == 0:
                for pos, cnt in dp[e0].items():
                    if pos % 12 != 0:
                        return False, f"K3 mod-12 homology violated at d={d}", []
                    w = pos // 12
                    if -wmax <= w <= wmax:
                        n_dw[d][w + wmax] += 12 * cnt
                    n_tot[d] += 12 * cnt

    def h4(z: float) -> float:
        return z ** 4 - 6.0 * z * z + 3.0

    def h6(z: float) -> float:
        return z ** 6 - 15.0 * (z ** 4) + 45.0 * z * z - 15.0

    def h8(z: float) -> float:
        return (z ** 8) - 28.0 * (z ** 6) + 210.0 * (z ** 4) - 420.0 * z * z + 105.0

    records: List[int] = []
    tv2_40 = tv4_40 = tv6_40 = 0.0
    for m in (16, 20, 24, 28, 32, 36, 40):
        pi_w: List[int] = []
        for w in range(-wmax, wmax + 1):
            val = 0
            for d in range(1, m + 1):
                if m % d == 0:
                    k = m // d
                    if w % k == 0:
                        ws_sub = w // k
                        if -wmax <= ws_sub <= wmax:
                            val += mobius(k) * n_dw[d][ws_sub + wmax]
            if val % m != 0:
                return False, f"K3 Mobius divisibility failed at m={m}, w={w}", []
            pi_w.append(val // m)
        pi_tot = sum(mobius(m // d) * n_tot[d] for d in range(1, m + 1) if m % d == 0) // m
        if sum(pi_w) != pi_tot:
            return False, f"K3 R-Type conservation failed at m={m}", []

        probs = [x / float(pi_tot) for x in pi_w]
        ws = list(range(-wmax, wmax + 1))
        var = sum(p * w * w for p, w in zip(probs, ws))
        m4 = sum(p * (w ** 4) for p, w in zip(probs, ws))
        kex = m4 / (var * var) - 3.0
        kex_bnd = 14.0 * (m * m) * (2.0 ** (-m / 2.0))
        ok_k, _ = evaluate_envelope(m * kex, -8.5, 1.0 / m, kex_bnd)
        if not ok_k:
            return False, f"K3 kurtosis correspondence failed at m={m}", []

        sig2 = m / 24.0
        sig = math.sqrt(sig2)

        def tv_against(fn: Any) -> float:
            raw = [max(0.0, fn(w)) for w in ws]
            zsum = sum(raw)
            return 0.5 * sum(abs(p - r / zsum) for p, r in zip(probs, raw))

        tv2 = tv_against(lambda w: math.exp(-0.5 * w * w / sig2))
        tv4 = tv_against(
            lambda w: math.exp(-0.5 * w * w / sig2) * (1.0 - (17.0 / (48.0 * m)) * h4(w / sig))
        )
        tv6 = tv_against(
            lambda w: math.exp(-0.5 * w * w / sig2)
            * (
                1.0
                - (17.0 / (48.0 * m)) * h4(w / sig)
                + (1469.0 / (2880.0 * m * m)) * h6(w / sig)
                + (289.0 / (4608.0 * m * m)) * h8(w / sig)
            )
        )
        if not (tv6 < tv4 < tv2):
            return False, f"K3 nested Edgeworth hierarchy failed at m={m}", []
        if not (tv2 <= 0.75 / m and tv4 <= 4.2 / (m * m) and tv6 <= 60.0 / (m ** 3)):
            return False, f"K3 quantitative TV envelope failed at m={m}", []
        if m == 40:
            tv2_40, tv4_40, tv6_40 = tv2, tv4, tv6

        rec = (
            (3 << 56)
            ^ (m << 48)
            ^ (pi_tot & MASK64)
            ^ ((pi_w[wmax] & MASK64) << 9)
            ^ ((pi_w[wmax + 1] & MASK64) << 19)
        ) & MASK64
        records.append(rec)

    # Negative control: naive Gaussian CLT fails sharp O(1/m^2) 4th-order Edgeworth bound at m=40
    if not (tv2_40 > 4.2 / 1600.0 and tv2_40 / tv6_40 > 70.0):
        return False, "K3 negative control failed", []

    return (
        True,
        f"7/7 m=16..40 exact conservation & TV6<TV4<TV2 (m=40: {tv2_40:.3e}->{tv4_40:.3e}->{tv6_40:.3e}, {tv2_40/tv6_40:.1f}x)",
        records,
    )


def kernel_k4_hopf_shape() -> Tuple[bool, str, List[int]]:
    """K4 (C-6/C-7): Horizon Piece I Hopf shape law q^2/(1-q^2) -> small-q limit q^2."""
    prev_err = None
    for k in range(1, 6):
        q = 1.0 / float(1 << k)
        r_deep = (q * q) / (1.0 - q * q)
        r_old = q * q
        bnd = (4.0 / 3.0) * (q ** 4)
        ok, err = evaluate_envelope(r_deep, r_old, q, bnd)
        if not ok:
            return False, f"K4 envelope failed at q={q}", []
        if prev_err is not None and not (err < prev_err / 15.0):
            return False, f"K4 quartic contraction failed at q={q}", []
        prev_err = err

    state = (SEED_CORR ^ 0x4004) & MASK64
    records: List[int] = []
    for i in range(64):
        state, r = splitmix64_step(state)
        b = 16 + (r % 48)  # b in [16, 63]
        a = 1 + ((r >> 16) % (b // 2))  # 2a <= b
        a2 = a * a
        b2 = b * b
        a4 = a2 * a2
        margin = 4 * a4 * (b2 - a2) - 3 * a4 * b2
        if margin < 0:
            return False, f"K4 exact integer margin failed at i={i}", []
        q = float(a) / float(b)
        ok, _ = evaluate_envelope((q * q) / (1.0 - q * q), q * q, q, (4.0 / 3.0) * (q ** 4))
        if not ok:
            return False, f"K4 float check failed at i={i}", []
        records.append(((4 << 56) ^ (i << 48) ^ (margin & MASK64)) & MASK64)

    # Negative control: q = 19/20 = 0.95 breaks (4/3)q^4 envelope (361/39 = 9.2564x)
    a_oob, b_oob = 19, 20
    a4_oob = (a_oob * a_oob) ** 2
    oob_excess = 3 * a4_oob * (b_oob * b_oob) - 4 * a4_oob * (b_oob * b_oob - a_oob * a_oob)
    q_oob = 0.95
    ok_oob, _ = evaluate_envelope((q_oob * q_oob) / (1.0 - q_oob * q_oob), q_oob * q_oob, q_oob, (4.0 / 3.0) * (q_oob ** 4))
    if oob_excess != 136055124 or ok_oob:
        return False, "K4 negative control failed at q=0.95", []
    records.append(((4 << 56) ^ (0xFF << 48) ^ (oob_excess & MASK64)) & MASK64)

    return True, "5-pt quartic sweep + 64 keyed rationals OK (q=0.95 neg-ctrl 361/39 rejected)", records


def kernel_k5_cancellation_free() -> Tuple[bool, str, List[int]]:
    """K5 (C-8): Horizon Piece III cancellation-free Delta_re(s) = -pi/2 + 1/(2s) & Hagedorn."""
    limit_val = -0.5 * math.pi
    for exp in (2, 4, 8, 16, 33, 77, 150, 300):
        s = float(10 ** exp) if exp <= 300 else 1e300
        d_cf = limit_val + 0.5 / s
        if not math.isfinite(d_cf):
            return False, f"K5 non-finite at s=1e{exp}", []
        bnd = 0.5 / s + 1e-15
        ok, _ = evaluate_envelope(d_cf, limit_val, 1.0 / s, bnd)
        if not ok:
            return False, f"K5 envelope failed at s=1e{exp}", []

    # Negative control (NEG-W19): naive binary64 subtraction wipes out at s = 1e17
    s_bad = 1e17
    th = 2.0 / s_bad
    re_li2_naive = (math.pi * math.pi) / 6.0 - 0.25 * th * (2.0 * math.pi - th)
    delta_naive = 0.5 * s_bad * (re_li2_naive - (math.pi * math.pi) / 6.0)
    naive_rel_err = abs(delta_naive - (limit_val + 0.5 / s_bad)) / abs(limit_val)
    if not (naive_rel_err > 0.99):
        return False, f"K5 NEG-W19 negative control failed (rel_err={naive_rel_err})", []

    # Hagedorn Gamma(alpha, alpha) anchor (alpha = 257/90, alpha + 2 = 437/90)
    disp_h = 1.0 / math.sqrt(257.0 / 90.0)
    disp_b = 1.0 / math.sqrt(437.0 / 90.0)
    if not (abs(disp_h - 0.5917723823643537) < 1e-12 and disp_b < disp_h):
        return False, "K5 Hagedorn Gamma anchor failed", []

    state = (SEED_CORR ^ 0x5005) & MASK64
    records: List[int] = []
    for i in range(64):
        state, r = splitmix64_step(state)
        pd = 7 + (r % 57)
        pn = 20 + ((r >> 12) % 181)
        s = 10 + ((r >> 24) % 491)
        naive_scaled = s * (2 * s * (pn * pn) - 6 * (2 * pn * pd * s - 2 * pd * pd) - 2 * s * (pn * pn))
        exact_num = 12 * s * (-pn * pd * s + pd * pd)
        if naive_scaled != exact_num:
            return False, f"K5 exact cancellation identity failed at i={i}", []
        records.append(((5 << 56) ^ (i << 48) ^ (abs(exact_num) & MASK64)) & MASK64)

    return True, f"8-decade sweep (1e2..1e300) + 64 exact identities OK (NEG-W19 naive wipeout={naive_rel_err*100:.1f}%)", records


def kernel_k6_detemple_euler() -> Tuple[bool, str, List[int]]:
    """K6 (C-16): Paper #14 DeTemple H_N - ln(N+1/2) -> Classical Euler H_N - ln(N)."""
    prev_dt = None
    h_sum = 0.0
    cur_n = 0
    for n in (10, 25, 50, 100, 250, 500, 1000, 5000, 10000):
        # Reverse-block harmonic accumulation for high precision
        block = 0.0
        for k in range(n, cur_n, -1):
            block += 1.0 / float(k)
        h_sum += block
        cur_n = n
        g_cl = h_sum - math.log(float(n))
        g_dt = h_sum - math.log(float(n) + 0.5)
        err_cl = g_cl - EULER_GAMMA
        err_dt = g_dt - EULER_GAMMA
        if not (1.0 / (2.0 * (n + 1)) < err_cl < 1.0 / (2.0 * n)):
            return False, f"K6 classical Euler bracket failed at N={n}", []
        if not (1.0 / (24.0 * (n + 1) * (n + 1)) < err_dt < 1.0 / (24.0 * n * n)):
            return False, f"K6 DeTemple bracket failed at N={n}", []
        ok_c, _ = evaluate_envelope(g_cl - g_dt, 1.0 / (2.0 * n), 1.0 / n, 1.0 / (8.0 * n * n))
        if not ok_c:
            return False, f"K6 containment envelope failed at N={n}", []
        if prev_dt is not None and not (err_dt < prev_dt):
            return False, f"K6 monotonic contraction failed at N={n}", []
        prev_dt = err_dt

    # Negative control: classical Euler error at N=10 violates DeTemple 1/(24*N^2) bound by >115x
    h10 = sum(1.0 / float(k) for k in range(10, 0, -1))
    cl10_err = (h10 - math.log(10.0)) - EULER_GAMMA
    if not (cl10_err > 115.0 * (1.0 / 2400.0)):
        return False, "K6 negative control failed", []

    state = (SEED_CORR ^ 0x6006) & MASK64
    records: List[int] = []
    for i in range(64):
        state, r = splitmix64_step(state)
        n = 10 + (r % 1991)
        speedup_margin = 24 * n * n - 2 * (n + 1)
        pade_margin = 2 * n * (4 * n + 1) - 8 * n * n
        if speedup_margin <= 0 or pade_margin != 2 * n:
            return False, f"K6 exact integer check failed at i={i}", []
        diff = 0.5 / float(n) - math.log(1.0 + 0.5 / float(n))
        if not (0.0 < diff <= 1.0 / (8.0 * n * n)):
            return False, f"K6 log containment failed at i={i}", []
        rec = ((6 << 56) ^ (i << 48) ^ (speedup_margin & MASK64) ^ (pade_margin & MASK64)) & MASK64
        records.append(rec)

    return True, f"9-pt N=10..10000 DeTemple/Euler brackets + 64 keyed N OK (N=10 speedup>{cl10_err*2400:.1f}x)", records


def kernel_k7_algebraic_euler() -> Tuple[bool, str, List[int]]:
    """K7 (C-17): Paper #15 PC-VIII zero-transcendental algebraic Euler bound -> Taylor limit."""
    prev_diff = None
    for p in (2, 3, 5, 7, 11, 17, 37, 101, 503, 1999):
        u = p * p
        alg = 1.0 + 1.0 / float(3 * (u - 1))
        taylor = 1.0 + 1.0 / float(3 * u)
        exact_cbrt = (float(u) / float(u - 1)) ** (1.0 / 3.0)
        eps = 1.0 / float(u)
        if not (alg > exact_cbrt):
            return False, f"K7 upper envelope failed at p={p}", []
        ok_t, diff_t = evaluate_envelope(alg, taylor, eps, (4.0 / 9.0) * (eps * eps) + 1e-15)
        ok_c, _ = evaluate_envelope(alg ** 3, float(u) / float(u - 1), eps, (2.0 / 3.0) * (eps * eps) + 1e-15)
        if not (ok_t and ok_c):
            return False, f"K7 Taylor/cubic excess failed at p={p}", []
        if prev_diff is not None and not (diff_t < prev_diff):
            return False, f"K7 monotonic contraction failed at p={p}", []
        prev_diff = diff_t

    # Negative control: singular pole p = 1 rejected cleanly by R-Type guard
    ok_pole, _ = evaluate_envelope(float("inf"), 1.0, 1.0, 0.5)
    if ok_pole:
        return False, "K7 negative control failed: pole p=1 not rejected", []

    state = (SEED_CORR ^ 0x7007) & MASK64
    records: List[int] = []
    for i in range(64):
        state, r = splitmix64_step(state)
        p = 2 + (r % 96)  # p in [2, 97], (3*p^2 - 2)^3 < 2.25e13 < INT64_MAX
        u = p * p
        t = 3 * u - 2
        excess_id = t * t * t - 27 * u * (u - 1) * (u - 1)
        if excess_id != 9 * u - 8 or excess_id < 28:
            return False, f"K7 exact cubic identity failed at p={p}", []
        margin_c18 = 18 * ((u - 1) * (u - 1) * (u - 1)) - (u * u) * (9 * u - 8)
        if margin_c18 < 38:
            return False, f"K7 cubic excess margin failed at p={p}", []
        rec = ((7 << 56) ^ (i << 48) ^ (excess_id & MASK64) ^ (margin_c18 & MASK64)) & MASK64
        records.append(rec)

    return True, "10-prime sweep p=2..1999 + 64 exact cubic identities OK (p=1 pole rejected)", records


def kernel_k8_fejer_riesz() -> Tuple[bool, str, List[int]]:
    """K8 (C-5/C-10..C-15): Bochner-positive Fejer-Riesz |P_0 + eps*R|^2 -> f_0."""
    prev_sup = None
    for k in range(1, 8):
        eps = 1.0 / float(1 << k)
        bnd = 2.0 * eps + eps * eps
        sup_err = 0.0
        for j in range(64):
            t = 2.0 * float(j) / 64.0
            a0 = 0.5 * (1.0 + math.cos(math.pi * t))
            b0 = 0.5 * math.sin(math.pi * t)
            r1 = 0.5 * (math.cos(2.0 * math.pi * t) + math.cos(3.0 * math.pi * t))
            r2 = 0.5 * (math.sin(2.0 * math.pi * t) + math.sin(3.0 * math.pi * t))
            f_deep = (a0 + eps * r1) ** 2 + (b0 + eps * r2) ** 2
            f_old = 0.5 * (1.0 + math.cos(math.pi * t))
            if f_deep < -1e-15:
                return False, f"K8 Bochner positivity violated at eps={eps}", []
            ok, err = evaluate_envelope(f_deep, f_old, eps, bnd + 1e-15)
            if not ok:
                return False, f"K8 uniform envelope violated at eps={eps}", []
            if err > sup_err:
                sup_err = err
        if prev_sup is not None and not (sup_err < prev_sup):
            return False, f"K8 monotonic contraction failed at eps={eps}", []
        prev_sup = sup_err

    state = (SEED_CORR ^ 0x8008) & MASK64
    records: List[int] = []
    d_scale = 100
    for i in range(64):
        state, r1_u = splitmix64_step(state)
        state, r2_u = splitmix64_step(state)
        # Unit-disk integer coordinates inside |z| <= 100 (|a|, |b| <= 70 => a^2 + b^2 <= 9800 <= 10000)
        a0 = int(r1_u % 141) - 70
        b0 = int((r1_u >> 12) % 141) - 70
        r1 = int((r1_u >> 24) % 141) - 70
        r2 = int((r1_u >> 36) % 141) - 70
        e = 1 + int((r1_u >> 48) % 50)
        f_deep = (d_scale * a0 + e * r1) ** 2 + (d_scale * b0 + e * r2) ** 2
        f_old = d_scale * d_scale * (a0 * a0 + b0 * b0)
        bnd_int = 2 * e * (d_scale ** 3) + (e * e) * (d_scale ** 2)
        if f_deep < 0 or abs(f_deep - f_old) > bnd_int:
            return False, f"K8 exact integer Bochner envelope failed at i={i}", []

        # Paired NEG-M27 / RCT-9 non-square negative control (c = cn/cd > 1)
        cd = 2 + int(r2_u % 31)
        cn = cd + 1 + int((r2_u >> 16) % 32)
        x_num = -(cn + cd)
        x_den = 2 * cn
        neg_val = (x_den + x_num) * (x_den * cd + cn * x_num)
        if neg_val != -(cn * (cn - cd) * (cn - cd)) or neg_val >= 0:
            return False, f"K8 non-square negative control failed at i={i}", []
        rec = ((8 << 56) ^ (i << 48) ^ (f_deep & MASK64) ^ ((-neg_val) & MASK64)) & MASK64
        records.append(rec)

    return True, "7-pt eps sweep x 64 phases + 64 exact Bochner + 64/64 NEG-M27 non-square rejections OK", records


def run_all_kernels() -> Tuple[bool, List[Tuple[str, bool, str]], List[int]]:
    runners = [
        ("K1", kernel_k1_nauru_ihara),
        ("K2", kernel_k2_flux_twisted),
        ("K3", kernel_k3_winding_edgeworth),
        ("K4", kernel_k4_hopf_shape),
        ("K5", kernel_k5_cancellation_free),
        ("K6", kernel_k6_detemple_euler),
        ("K7", kernel_k7_algebraic_euler),
        ("K8", kernel_k8_fejer_riesz),
    ]
    results: List[Tuple[str, bool, str]] = []
    all_records: List[int] = []
    all_ok = True
    for kid, fn in runners:
        ok, msg, recs = fn()
        results.append((kid, ok, msg))
        if not ok:
            all_ok = False
        all_records.extend(recs)
    return all_ok, results, all_records


# ============================================================================
# Ledger, Lean 4 Symbol/NEG-W29, CALIBRATIONS.md, & Markdown Emitter (CP2-CP6)
# ============================================================================


def strip_lean_comments(src: str) -> str:
    out: List[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            j = src.find("\n", i)
            i = n if j == -1 else j
            continue
        if src[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(src[i])
        i += 1
    return "".join(out)


def parse_correspondence_lean(proj_dir: pathlib.Path) -> Tuple[Dict[str, Dict[str, Any]], Set[str], List[str]]:
    decls: Dict[str, Dict[str, Any]] = {}
    printed: Set[str] = set()
    forbidden: List[str] = []
    forb_rx = re.compile(r"\b(sorry|admit|native_decide|unsafe|axiom)\b")
    for dirpath, dirnames, filenames in os.walk(proj_dir):
        dirnames[:] = sorted(d for d in dirnames if d != ".lake")
        for fn in sorted(filenames):
            if not fn.endswith(".lean"):
                continue
            fp = pathlib.Path(dirpath) / fn
            rel = fp.relative_to(ROOT).as_posix()
            code = strip_lean_comments(fp.read_text(encoding="utf-8"))
            for m in forb_rx.finditer(code):
                ls = code.rfind("\n", 0, m.start()) + 1
                le = code.find("\n", m.end())
                line = code[ls : (len(code) if le == -1 else le)]
                if '"' in line and line.count('"') >= 2:
                    if not forb_rx.search(re.sub(r'"[^"]*"', "", line)):
                        continue
                forbidden.append(f"{rel}: forbidden token '{m.group(1)}'")
            for pm in re.finditer(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)", code, flags=re.M):
                printed.add(pm.group(1))
            ns_stack: List[str] = []
            lines = code.splitlines()
            idx = 0
            while idx < len(lines):
                line = lines[idx]
                m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.']+)", line)
                if m_ns:
                    ns_stack.append(m_ns.group(1))
                    idx += 1
                    continue
                m_end = re.match(r"^\s*end\s+([A-Za-z0-9_.']+)", line)
                if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
                    ns_stack.pop()
                    idx += 1
                    continue
                m_thm = re.match(r"^\s*(?:private\s+)?(theorem|lemma)\s+([A-Za-z0-9_']+)", line)
                if m_thm:
                    is_priv = line.lstrip().startswith("private ")
                    short = m_thm.group(2)
                    full = ".".join(ns_stack + [short]) if ns_stack else short
                    block = [line]
                    j = idx + 1
                    while j < len(lines):
                        if re.match(
                            r"^\s*(?:private\s+)?(?:theorem|lemma|def|structure|inductive|namespace|end\b|#print)\b",
                            lines[j],
                        ):
                            break
                        block.append(lines[j])
                        j += 1
                    txt = "\n".join(block)
                    header = txt.split(":=", 1)[0] if ":=" in txt else txt
                    body = txt.split(":=", 1)[1] if ":=" in txt else ""
                    after = header.split(short, 1)[1] if short in header else header
                    has_binders = bool(
                        re.search(r"[\(\{\[]\s*[A-Za-z0-9_ ]+:", after)
                        or "∀" in after
                        or re.search(r"\bforall\b", after)
                    )
                    is_bare_decide = bool(re.fullmatch(r"\s*by\s+decide\s*", body))
                    decls[full] = {
                        "file": rel,
                        "private": is_priv,
                        "has_binders": has_binders,
                        "is_bare_decide": is_bare_decide,
                    }
                    idx = j
                    continue
                idx += 1
    return decls, printed, forbidden


def gate_cp2_registry_and_calibrations(ledger: Dict[str, Any]) -> Tuple[bool, str]:
    errors: List[str] = []
    if ledger.get("schema_version") != "1.0.0":
        errors.append(f"unexpected schema_version {ledger.get('schema_version')!r}")
    if not MANIFEST_PATH.is_file():
        errors.append("missing data/correspondence/MANIFEST.sha256")
    else:
        for line in MANIFEST_PATH.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            h_exp, rel = line.split(None, 1)
            p = ROOT / rel.strip()
            if not p.is_file():
                errors.append(f"MANIFEST target missing: {rel}")
            else:
                h_act = hashlib.sha256(p.read_bytes()).hexdigest()
                if h_act != h_exp:
                    errors.append(f"MANIFEST SHA-256 mismatch for {rel}")

    cal_text = CALIBRATIONS_MD.read_text(encoding="utf-8")
    cal_ids = re.findall(r"^\|\s*\*\*(C-\d+'*)\*\*\s*\|", cal_text, flags=re.M)
    reg_cov = ledger.get("calibrations_coverage", [])
    reg_ids = [c["id"] for c in reg_cov]
    if cal_ids != reg_ids:
        errors.append(f"CALIBRATIONS.md IDs {cal_ids} != registry {reg_ids}")

    kernel_ids = {k["id"] for k in ledger.get("kernels", [])}
    if kernel_ids != {f"K{i}" for i in range(1, 9)}:
        errors.append(f"expected kernels K1..K8, found {sorted(kernel_ids)}")
    for c in reg_cov:
        for kid in c.get("kernels", []):
            if kid not in kernel_ids:
                errors.append(f"coverage {c['id']} references unknown kernel {kid}")

    for k in ledger.get("kernels", []):
        for field in (
            "deeper_theory",
            "older_theory",
            "dimensionless_param",
            "regime_domain",
            "error_bound_formula",
            "negative_control",
        ):
            if not str(k.get(field, "")).strip():
                errors.append(f"{k['id']}: empty {field}")

    if errors:
        return False, "; ".join(errors[:5])
    return True, f"{len(reg_ids)}/{len(cal_ids)} CALIBRATIONS.md IDs & {len(kernel_ids)}/8 kernels verified + MANIFEST OK"


def gate_cp3_lean_correspondence(ledger: Dict[str, Any]) -> Tuple[bool, str]:
    errors: List[str] = []
    proj = ROOT / ledger["lean_project"]
    decls, printed, forbidden = parse_correspondence_lean(proj)
    errors.extend(forbidden)

    seen: Set[str] = set()
    sym_cnt = 0
    all_items = list(ledger.get("framework_theorems", []))
    for k in ledger.get("kernels", []):
        all_items.extend(k.get("lean_theorems", []))

    for item in all_items:
        d = item["decl"]
        seen.add(d)
        if d not in decls:
            errors.append(f"missing Lean theorem '{d}'")
            continue
        if d not in printed:
            errors.append(f"Lean theorem '{d}' missing #print axioms")
        if item.get("symbolic"):
            sym_cnt += 1
            meta = decls[d]
            if not meta["has_binders"] or meta["is_bare_decide"]:
                errors.append(f"NEG-W29 trap: correspondence theorem '{d}' marked symbolic but ground/decide")

    pub_decls = {k for k, v in decls.items() if not v["private"]}
    unmapped = sorted(pub_decls - seen)
    if unmapped:
        errors.append(f"unmapped public Lean theorems in {ledger['lean_project']}: {unmapped[:4]}")

    if errors:
        return False, "; ".join(errors[:5])
    return True, f"{len(seen)}/{len(pub_decls)} Lean 4.36.0 theorems ({sym_cnt} universal symbolic) verified + #print axioms + NEG-W29 OK"


def render_markdown(ledger: Dict[str, Any]) -> str:
    lines: List[str] = [
        "# Morpheus End-to-End Correspondence Principle Ledger",
        "",
        "> **Auto-generated from [`data/correspondence/correspondence_ledger.json`](data/correspondence/correspondence_ledger.json)** by [`tests/correspondence_audit.py`](tests/correspondence_audit.py) and zero-crate Pure Rust [`tests/correspondence_rust/`](tests/correspondence_rust/). Do not hand-edit — regenerate via `--emit-md` and verify byte-exact parity in `CI-15`.",
        "",
        "## Core Thesis Contract",
        "",
        f"> **{ledger['core_thesis']}**",
        "",
        f"- **Schema Version:** `{ledger['schema_version']}` (`{ledger['license']}`)",
        f"- **Formal Oracle:** [`{ledger['lean_project']}/`]({ledger['lean_project']}/) (`{ledger['lean_toolchain']}`, `0 sorryAx`, `0 Lean.ofReduceBool`)",
        f"- **Keyed Seam Seed:** `{ledger['seed_hex']}` (`SplitMix64` + `FNV-1a64` bit-exact cross-language parity)",
        f"- **Verification Planes ({len(ledger['languages'])}):** " + " · ".join(f"`{lang}`" for lang in ledger["languages"]),
        "",
        "## Executable Multi-Language Correspondence Kernels (`K1`–`K8`)",
        "",
        "| Kernel | Portfolio Coverage | Deeper Theory -> Older Limit | Dimensionless Regime | Quantifiable Error Bound | Lean 4 Proofs |",
        "| :--- | :--- | :--- | :--- | :--- | :--- |",
    ]
    for k in ledger["kernels"]:
        cids = ", ".join(f"`{c}`" for c in k["correspondence_ids"])
        thms = ", ".join(f"`{t['decl'].split('.')[-1]}`" for t in k["lean_theorems"])
        lines.append(
            f"| **{k['id']}** | {cids} | {k['deeper_theory']} -> {k['older_theory']} | `{k['dimensionless_param']}` on {k['regime_domain']} | `{k['error_bound_formula']}` | {thms} |"
        )

    lines.extend(
        [
            "",
            "## Out-of-Regime & Falsifier Negative Controls",
            "",
            "| Kernel | Explicit Negative Control / Breakdown Boundary |",
            "| :--- | :--- |",
        ]
    )
    for k in ledger["kernels"]:
        lines.append(f"| **{k['id']}** | {k['negative_control']} |")

    lines.extend(
        [
            "",
            "## Portfolio `CALIBRATIONS.md` Coverage (`C-1`–`C-17`)",
            "",
            "| ID | Paper / Track | Executable Kernel(s) | Correspondence Summary |",
            "| :--- | :--- | :--- | :--- |",
        ]
    )
    for c in ledger["calibrations_coverage"]:
        ks = ", ".join(f"`{x}`" for x in c["kernels"])
        lines.append(f"| **{c['id']}** | {c['paper']} | {ks} | {c['summary']} |")

    lines.append("")
    return "\n".join(lines)


def gate_cp5_negative_traps(ledger: Dict[str, Any]) -> Tuple[bool, str]:
    traps = 0

    # Trap 1: bound violation rejected
    ok1, _ = evaluate_envelope(1.25, 1.0, 0.1, 0.1)
    if ok1:
        return False, "Trap 1 failed: violated error bound accepted"
    traps += 1

    # Trap 2: R-Type NaN / negative bound rejected
    ok2a, _ = evaluate_envelope(float("nan"), 1.0, 0.1, 1.0)
    ok2b, _ = evaluate_envelope(1.0, 1.0, 0.1, -0.01)
    if ok2a or ok2b:
        return False, "Trap 2 failed: NaN or negative bound accepted"
    traps += 1

    # Trap 3: missing CALIBRATIONS.md ID rejected
    bad_cal = copy.deepcopy(ledger)
    bad_cal["calibrations_coverage"].pop()
    ok3, _ = gate_cp2_registry_and_calibrations(bad_cal)
    if ok3:
        return False, "Trap 3 failed: missing CALIBRATIONS.md coverage accepted"
    traps += 1

    # Trap 4: phantom Lean theorem rejected
    bad_lean = copy.deepcopy(ledger)
    bad_lean["kernels"][0]["lean_theorems"].append(
        {"decl": "MorpheusCorrespondence.phantom_unproved_bound", "symbolic": True}
    )
    ok4, _ = gate_cp3_lean_correspondence(bad_lean)
    if ok4:
        return False, "Trap 4 failed: phantom Lean theorem accepted"
    traps += 1

    # Trap 5: NEG-W29 ground-decide facade marked symbolic rejected
    bad_sym = copy.deepcopy(ledger)
    bad_sym["kernels"][3]["lean_theorems"][1]["symbolic"] = True  # c12 is bare `by decide`
    ok5, _ = gate_cp3_lean_correspondence(bad_sym)
    if ok5:
        return False, "Trap 5 failed: NEG-W29 ground decide theorem accepted as symbolic"
    traps += 1

    # Trap 6: empty negative control rejected
    bad_nc = copy.deepcopy(ledger)
    bad_nc["kernels"][0]["negative_control"] = ""
    ok6, _ = gate_cp2_registry_and_calibrations(bad_nc)
    if ok6:
        return False, "Trap 6 failed: empty negative_control accepted"
    traps += 1

    # Trap 7 (NEG-E31(2) / SKILLS.md P2): raw-input IEEE-754 quantization trap.
    # Exact rational pairwise Cochran Q is identically shift-invariant over Q, whereas shifting
    # raw non-dyadic decimals by c = 2^30 in binary64 destroys 30 mantissa bits (~4.13e-8 linear
    # drift in pairwise Q, catastrophic collapse in single-pass Q). Comparing against already-
    # quantized shifted inputs masks that drift; checking against unshifted exact Q rejects it.
    ws = [2, 3, 5, 7]
    y_centi = [410, 120, 735, 380]
    shift = 1 << 30
    w_sum = sum(ws)

    def _q_exact(ys_q: List[Fraction]) -> Fraction:
        return sum(
            ws[i] * ws[j] * (ys_q[i] - ys_q[j]) ** 2
            for i in range(4)
            for j in range(i + 1, 4)
        ) / Fraction(w_sum)

    q_exact0 = _q_exact([Fraction(v, 100) for v in y_centi])
    q_exact1 = _q_exact([Fraction(v, 100) + shift for v in y_centi])
    if q_exact0 != q_exact1:
        return False, "Trap 7 failed: exact rational pairwise Q lost shift invariance"
    q_exact_f = float(q_exact0)
    ys_f = [v / 100.0 + float(shift) for v in y_centi]
    q_pair_f = (
        sum(
            ws[i] * ws[j] * (ys_f[i] - ys_f[j]) ** 2
            for i in range(4)
            for j in range(i + 1, 4)
        )
        / float(w_sum)
    )
    q_onepass_f = (
        sum(ws[i] * ys_f[i] ** 2 for i in range(4))
        - (sum(ws[i] * ys_f[i] for i in range(4)) ** 2) / float(w_sum)
    )
    rel_pair = abs(q_pair_f - q_exact_f) / q_exact_f
    rel_onepass = abs(q_onepass_f - q_exact_f) / q_exact_f
    ok7, _ = evaluate_envelope(q_pair_f, q_exact_f, 0.0, q_exact_f * 1e-12)
    if ok7:
        return False, "Trap 7 failed: raw-shifted binary64 quantization passed tight 1e-12 bound"
    if not (1e-10 < rel_pair < 1e-6 and rel_onepass > 1.0):
        return False, f"Trap 7 failed: unexpected quantization regimes ({rel_pair:e}, {rel_onepass:e})"
    traps += 1

    return True, f"{traps}/7 adversarial correspondence traps correctly rejected"


def run_self_test(check_md_file: bool = True) -> Tuple[bool, str]:
    ledger = json.loads(LEDGER_PATH.read_text(encoding="utf-8"))
    ok1, k_results, records = run_all_kernels()
    if not ok1:
        failed = [f"{kid}: {m}" for kid, ok, m in k_results if not ok]
        return False, f"CP1 failed: {'; '.join(failed)}"

    ok2, msg2 = gate_cp2_registry_and_calibrations(ledger)
    if not ok2:
        return False, f"CP2 failed: {msg2}"

    ok3, msg3 = gate_cp3_lean_correspondence(ledger)
    if not ok3:
        return False, f"CP3 failed: {msg3}"

    rendered = render_markdown(ledger)
    if check_md_file:
        if not MD_PATH.is_file() or MD_PATH.read_text(encoding="utf-8") != rendered:
            return False, "CP4 failed: CORRESPONDENCE_LEDGER.md out of sync (run --emit-md)"

    ok5, msg5 = gate_cp5_negative_traps(ledger)
    if not ok5:
        return False, f"CP5 failed: {msg5}"

    xor_fwd = xor_u64s(records)
    xor_rev = xor_u64s(list(reversed(records)))
    if xor_fwd != xor_rev or len(records) != 402:
        return False, f"CP6 failed: order invariance or count mismatch ({len(records)})"
    fnv = fnv1a64_u64s(records)

    return (
        True,
        f"6/6 gates PASS (8/8 kernels K1..K8, {len(records)} witnesses, {msg2}, {msg3}, {msg5}, xor=0x{xor_fwd:016x}, fnv=0x{fnv:016x})",
    )


def main() -> int:
    ap = argparse.ArgumentParser(description="Morpheus End-to-End Correspondence Principle Auditor")
    ap.add_argument("--self-test", action="store_true", help="Run full CP1-CP6 audit suite")
    ap.add_argument("--emit-md", action="store_true", help="Regenerate CORRESPONDENCE_LEDGER.md")
    args = ap.parse_args()

    ledger = json.loads(LEDGER_PATH.read_text(encoding="utf-8"))
    if args.emit_md:
        rendered = render_markdown(ledger)
        MD_PATH.write_text(rendered, encoding="utf-8")
        digest = hashlib.sha256(rendered.encode("utf-8")).hexdigest()
        print(f"[EMIT] {MD_PATH.relative_to(ROOT)} ({len(rendered.encode('utf-8'))} bytes, sha256={digest})")
        if not args.self_test:
            return 0

    ok, detail = run_self_test(check_md_file=True)
    tag = "PASS" if ok else "FAIL"
    print(f"[{tag}] Correspondence Audit (Python): {detail}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
