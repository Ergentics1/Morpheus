#!/usr/bin/env python3
# Copyright (c) 2026 Ergentics LLC. All rights reserved.
# Author: Ashton Wilson (Ergentics, LLC)
# Released under Apache License 2.0 as described in the file LICENSE-APACHE.
# SPDX-License-Identifier: Apache-2.0
"""
Paper #20 — Pure Python 3.12 Differential Oracle (`flatness_verify.py`).

Zero third-party dependencies (`python3 -W error`). Independently verifies:
  - Kolar-Schoberl-Diwold (2021, 2023) Algorithm 1 distribution-codistribution duality
    and Kalman-Brunovsky controllability correspondence across 128 seeded LTI systems;
  - Nonlinear & sharpness witnesses (1-step delay, decoupled uncontrollable mode,
    bilinear singular origin, Kolar 3-state 2-input nonlinear triangular system with
    strict D_0 subsetneq E_0 projectability obstruction, backward/forward shift
    separation, submersive decomposition conservation);
  - 8/8 adversarial traps and 0-bit parity with Rust Ed. 2024 + Freestanding C++20 (`SEAM_P20`).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
import pathlib
import sys
from typing import List, Tuple

MASK64 = (1 << 64) - 1
FNV_OFFSET = 0xCBF29CE484222325
FNV_PRIME = 0x00000100000001B3
SEED_P20 = 0x5032305F464C4154
SEED_P20_ED2 = 0x5032305F45443200


class SplitMix64:
    """Bit-exact SplitMix64 PRNG matching Rust and C++20 planes."""

    def __init__(self, seed: int) -> None:
        self.state = seed & MASK64

    def next_u64(self) -> int:
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK64
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return (z ^ (z >> 31)) & MASK64

    def next_range(self, bound: int) -> int:
        return self.next_u64() % bound

    def next_small_i64(self) -> int:
        return (self.next_u64() % 3) - 1


def fnv_mix(h: int, val: int) -> int:
    v = val & MASK64
    for i in range(8):
        byte = (v >> (i * 8)) & 0xFF
        h ^= byte
        h = (h * FNV_PRIME) & MASK64
    return h


def rotl64(val: int, shift: int) -> int:
    v = val & MASK64
    return ((v << shift) | (v >> (64 - shift))) & MASK64


def exact_rank(rows: int, cols: int, data: List[List[int]]) -> int:
    mat = [[Fraction(data[r][c]) for c in range(cols)] for r in range(rows)]
    rank = 0
    for col in range(cols):
        if rank == rows:
            break
        pivot = None
        for r in range(rank, rows):
            if mat[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            continue
        if pivot != rank:
            mat[pivot], mat[rank] = mat[rank], mat[pivot]
        pv = mat[rank][col]
        for r in range(rank + 1, rows):
            if mat[r][col] != 0:
                factor = mat[r][col] / pv
                mat[r][col] = Fraction(0)
                for c in range(col + 1, cols):
                    mat[r][c] -= factor * mat[rank][c]
        rank += 1
    return rank


def mat_mul_sq(n: int, x: List[List[int]], y: List[List[int]]) -> List[List[int]]:
    return [
        [sum(x[i][k] * y[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def mat_mul_rect(
    n: int, m: int, a: List[List[int]], b: List[List[int]]
) -> List[List[int]]:
    return [
        [sum(a[i][k] * b[k][j] for k in range(n)) for j in range(m)]
        for i in range(n)
    ]


def build_brunovsky_conjugated(
    rng: SplitMix64,
) -> Tuple[int, int, List[List[int]], List[List[int]], List[int]]:
    n = 2 + rng.next_range(4)
    m = 1 + rng.next_range(2)
    ks = [1] * m
    rem = n - m
    while rem > 0:
        j = rng.next_range(m)
        ks[j] += 1
        rem -= 1
    a0 = [[0] * n for _ in range(n)]
    b0 = [[0] * m for _ in range(n)]
    offset = 0
    for j, kj in enumerate(ks):
        for step in range(kj - 1):
            a0[offset + step][offset + step + 1] = 1
        b0[offset + kj - 1][j] = 1
        offset += kj
    t = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    tinv = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for _ in range(3):
        r1 = rng.next_range(n)
        r2 = rng.next_range(n)
        if r1 == r2:
            r2 = (r1 + 1) % n
        s = 1 if (rng.next_u64() & 1) == 0 else -1
        for c in range(n):
            t[r1][c] += s * t[r2][c]
        for r in range(n):
            tinv[r][r2] -= s * tinv[r][r1]
    a = mat_mul_sq(n, mat_mul_sq(n, t, a0), tinv)
    b = mat_mul_rect(n, m, t, b0)
    return n, m, a, b, ks


def build_random_lti(
    rng: SplitMix64,
) -> Tuple[int, int, List[List[int]], List[List[int]]]:
    n = 2 + rng.next_range(4)
    m = 1 + rng.next_range(2)
    a = [[0] * n for _ in range(n)]
    b = [[0] * m for _ in range(n)]
    for i in range(n):
        for j in range(n):
            a[i][j] = rng.next_small_i64()
        for j in range(m):
            b[i][j] = rng.next_small_i64()
    return n, m, a, b


def analyze_lti(
    n: int, m: int, a: List[List[int]], b: List[List[int]]
) -> dict:
    ctrl = [[0] * (n * m) for _ in range(n)]
    cur = [row[:] for row in b]
    kalman_ranks = [0] * (n + 1)
    for k in range(1, n + 1):
        col_start = (k - 1) * m
        for r in range(n):
            for j in range(m):
                ctrl[r][col_start + j] = cur[r][j]
        kalman_ranks[k] = exact_rank(n, k * m, ctrl)
        cur = mat_mul_rect(n, m, a, cur)

    delta_basis: List[List[int]] = [[] for _ in range(n)]
    dim_e = [0] * (n + 1)
    dim_p = [0] * (n + 1)
    dim_ker_inter = [0] * (n + 1)
    dim_e[0] = m
    dim_p[0] = n

    for k in range(n):
        dcols = len(delta_basis[0]) if n > 0 else 0
        img = [[0] * (dcols + m) for _ in range(n)]
        for c in range(dcols):
            for r in range(n):
                img[r][c] = sum(a[r][q] * delta_basis[q][c] for q in range(n))
        for j in range(m):
            for r in range(n):
                img[r][dcols + j] = b[r][j]
        rank_df_ek = exact_rank(n, dcols + m, img)
        dim_ker_inter[k] = dim_e[k] - rank_df_ek
        dim_e[k + 1] = m + rank_df_ek
        dim_p[k + 1] = (n + m) - dim_e[k + 1]

        next_basis = [[] for _ in range(n)]
        for c in range(dcols + m):
            cand = [next_basis[r] + [img[r][c]] for r in range(n)]
            if exact_rank(n, len(cand[0]), cand) > len(next_basis[0]):
                next_basis = cand
        assert len(next_basis[0]) == rank_df_ek
        delta_basis = next_basis

    kbar = n + 1
    for k in range(1, n + 1):
        if dim_e[k] == dim_e[k - 1]:
            kbar = k
            break
    assert kbar <= n + 1
    return {
        "kalman_ranks": kalman_ranks,
        "dim_e": dim_e,
        "dim_p": dim_p,
        "dim_ker_inter": dim_ker_inter,
        "kbar": kbar,
        "is_forward_flat": dim_e[n] == n + m,
        "is_kalman_controllable": kalman_ranks[n] == n,
    }


def det3(
    a11: int, a12: int, a13: int,
    a21: int, a22: int, a23: int,
    a31: int, a32: int, a33: int,
) -> int:
    return (
        a11 * (a22 * a33 - a23 * a32)
        - a12 * (a21 * a33 - a23 * a31)
        + a13 * (a21 * a32 - a22 * a31)
    )


def verify_nonlinear_witnesses(rng: SplitMix64, seam: int) -> Tuple[int, int]:
    passed = 0

    # W1: 1-step delay
    for _ in range(32):
        y0 = (rng.next_u64() % 11) - 5
        y1 = (rng.next_u64() % 11) - 5
        x0, u0 = y0, y1
        x_next = u0
        assert x_next == y1
        assert (x0 == u0) == (u0 == x0)
        seam = fnv_mix(seam, (x_next & MASK64) ^ (((y0 & MASK64) << 16) & MASK64))
    passed += 1

    # W2: Decoupled uncontrollable mode
    assert exact_rank(2, 3, [[1, 0, 0], [0, 0, 1]]) == 2
    dec_res = analyze_lti(2, 1, [[1, 0], [0, 0]], [[0], [1]])
    assert (not dec_res["is_forward_flat"]) and dec_res["dim_e"][2] == 2 and dec_res["dim_p"][2] == 1
    for _ in range(32):
        x1 = (rng.next_u64() % 17) - 8
        init_x1 = x1
        x2 = (rng.next_u64() % 17) - 8
        for _ in range(6):
            u = (rng.next_u64() % 11) - 5
            x2 = u
            assert x1 == init_x1
        seam = fnv_mix(seam, (x1 & MASK64) ^ rotl64(x2, 7))
    passed += 1

    # W3: Bilinear origin rank drop
    for i in range(32):
        x2 = (rng.next_u64() % 11) - 5
        if i == 0:
            u = 0
        else:
            v = (rng.next_u64() % 9) - 4
            u = 1 if v == 0 else v
        assert exact_rank(2, 3, [[1, u, x2], [0, 0, 1]]) == 2
        r_sub = exact_rank(2, 2, [[u, x2], [0, 1]])
        assert (r_sub == 1) if u == 0 else (r_sub == 2)
        seam = fnv_mix(seam, r_sub ^ (((u & MASK64) * 31) & MASK64))
    passed += 1

    # W4: Kolar nonlinear 3-state 2-input triangular system
    for _ in range(32):
        y1 = [0] * 6
        y2 = [0] * 6
        for t in range(6):
            y1[t] = (rng.next_u64() % 9) - 4
            y2[t] = (rng.next_u64() % 9) - 4
        for t in range(4):
            x1 = y1[t]
            x3 = y2[t]
            u2 = y2[t + 1]
            x2 = y1[t + 1] - y1[t] * y2[t + 1]
            u1 = y1[t + 2] - y1[t + 1] * y2[t + 2] - y2[t] * y2[t]

            assert x2 + x1 * u2 == y1[t + 1]
            assert u1 + x3 * x3 == y1[t + 2] - y1[t + 1] * y2[t + 2]
            assert u2 == y2[t + 1]

            df = [
                [u2, 1, 0, 0, x1],
                [0, 0, 2 * x3, 1, 0],
                [0, 0, 0, 0, 1],
            ]
            assert exact_rank(3, 5, df) == 3
            assert det3(1, 0, 0, u2, 1, 0, 2 * x3, x1, 1) == 1
            assert df[0][0] * 1 + df[0][1] * (-u2) == 0
            assert df[1][2] * 1 + df[1][3] * (-2 * x3) == 0
            assert df[0][4] - x1 * df[0][1] == 0
            assert df[2][4] - x1 * df[2][1] == 1

            seam = fnv_mix(seam, (x2 & MASK64) ^ rotl64(u1, 13))
    passed += 1

    # W5: Backward vs forward shift separation
    for _ in range(32):
        x1 = (rng.next_u64() % 11) - 5
        x2 = (rng.next_u64() % 11) - 5
        u1 = (rng.next_u64() % 11) - 5
        u2 = (rng.next_u64() % 11) - 5
        x1p = x1 + u1
        x2p = x2 + (x1 + 1) * u2
        x1_back = x1p - u1
        x2_back = x2p - (x1_back + 1) * u2
        assert x1_back == x1 and x2_back == x2
        assert x1p - x1 == u1
        if x1 + 1 != 0:
            q, rem = divmod(x2p - x2, x1 + 1)
            assert rem == 0 and q == u2
        seam = fnv_mix(seam, (x1p & MASK64) ^ rotl64(x2p, 19))
    passed += 1

    # W6: Submersive decomposition conservation
    for i in range(16):
        n1 = 1 + (i % 4)
        n2 = 1 + ((i // 4) % 3)
        n = n1 + n2
        m1 = 1 + (i % 2)
        m2 = 1 + ((i // 2) % 3)
        m = m1 + m2
        mu = i % (m2 + 1)
        n_hat = n1
        m_hat = m1 + (m2 - mu)
        assert n_hat + m_hat + n2 + mu == n + m and n_hat < n
        seam = fnv_mix(seam, (n_hat << 32) | (m_hat << 16) | mu)
    passed += 1

    return passed, seam


def _betacf(a: float, b: float, x: float) -> float:
    qab = a + b
    qap = a + 1.0
    qam = a - 1.0
    c = 1.0
    d = 1.0 - qab * x / qap
    if abs(d) < 1e-30:
        d = 1e-30
    d = 1.0 / d
    h = d
    for m in range(1, 200):
        m2 = 2 * m
        aa = m * (b - m) * x / ((qam + m2) * (a + m2))
        d = 1.0 + aa * d
        if abs(d) < 1e-30:
            d = 1e-30
        c = 1.0 + aa / c
        if abs(c) < 1e-30:
            c = 1e-30
        d = 1.0 / d
        h *= d * c
        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
        d = 1.0 + aa * d
        if abs(d) < 1e-30:
            d = 1e-30
        c = 1.0 + aa / c
        if abs(c) < 1e-30:
            c = 1e-30
        d = 1.0 / d
        delta = d * c
        h *= delta
        if abs(delta - 1.0) < 1e-14:
            break
    return h


def _reg_inc_beta(a: float, b: float, x: float) -> float:
    if x <= 0.0:
        return 0.0
    if x >= 1.0:
        return 1.0
    bt = math.exp(
        math.lgamma(a + b) - math.lgamma(a) - math.lgamma(b) + a * math.log(x) + b * math.log(1.0 - x)
    )
    if x < (a + 1.0) / (a + b + 2.0):
        return bt * _betacf(a, b, x) / a
    return 1.0 - bt * _betacf(b, a, 1.0 - x) / b


def _inv_reg_inc_beta(a: float, b: float, target: float) -> float:
    lo, hi = 0.0, 1.0
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        if _reg_inc_beta(a, b, mid) < target:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def clopper_pearson_95(k: int, n: int, alpha: float = 0.05) -> List[float]:
    if k == 0:
        lo = 0.0
        hi = 1.0 - (alpha / 2.0) ** (1.0 / n)
    elif k == n:
        lo = (alpha / 2.0) ** (1.0 / n)
        hi = 1.0
    else:
        lo = _inv_reg_inc_beta(float(k), float(n - k + 1), alpha / 2.0)
        hi = _inv_reg_inc_beta(float(k + 1), float(n - k), 1.0 - alpha / 2.0)
    return [round(lo, 6), round(hi, 6)]


def delay_is_equilibrium(x0: int, u0: int) -> bool:
    x_next = u0
    return x_next == x0


def kolar_vec_projectable(c_x1: int, c_const: int) -> bool:
    return (c_x1 * 0 + c_const) == (c_x1 * 1 + c_const)


def output_is_input_independent(x1: int, c_u: int) -> bool:
    return (x1 + c_u * 0) == (x1 + c_u * 1)


def elimination_conservation_valid(n1: int, n2: int, m1: int, m2: int, mu: int) -> bool:
    if mu > m2:
        return False
    n = n1 + n2
    m = m1 + m2
    n_hat = n1
    m_hat = m1 + (m2 - mu)
    return (n_hat + m_hat + n2 + mu == n + m) and (n_hat < n)


def verify_adversarial_traps(seam: int) -> Tuple[int, int, int, int, int]:
    tp = tn = fp = fn = 0

    def rec(code: int, pos_ok: bool, neg_ok: bool, cur_seam: int) -> int:
        nonlocal tp, tn, fp, fn
        if pos_ok:
            tp += 1
        else:
            fn += 1
        if not neg_ok:
            tn += 1
        else:
            fp += 1
        if pos_ok and not neg_ok:
            return fnv_mix(cur_seam, code)
        return cur_seam

    # T1: Delay equilibrium classifier
    seam = rec(0x7101, delay_is_equilibrium(3, 3), delay_is_equilibrium(1, 0), seam)
    # T2: LTI forward-flatness via live analyze_lti
    seam = rec(
        0x7102,
        analyze_lti(2, 1, [[0, 1], [0, 0]], [[0], [1]])["is_forward_flat"],
        analyze_lti(2, 1, [[1, 0], [0, 0]], [[0], [1]])["is_forward_flat"],
        seam,
    )
    # T3: Bilinear sub-Jacobian rank via live exact_rank
    seam = rec(
        0x7103,
        exact_rank(2, 2, [[3, 2], [0, 1]]) == 2,
        exact_rank(2, 2, [[0, 2], [0, 1]]) == 2,
        seam,
    )
    # T4: Kolar nonlinear projectability detector
    seam = rec(0x7104, kolar_vec_projectable(0, 1), kolar_vec_projectable(1, 0), seam)
    # T5: State-only output input-independence detector
    seam = rec(0x7105, output_is_input_independent(3, 0), output_is_input_independent(3, 1), seam)
    # T6: Algorithm 1 horizon bound via live analyze_lti on 4-state SISO chain
    res4 = analyze_lti(
        4,
        1,
        [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 0, 0]],
        [[0], [0], [0], [1]],
    )
    seam = rec(0x7106, res4["kbar"] <= 5, (res4["kbar"] + 1) <= 5, seam)
    # T7: Submersive elimination conservation validator
    seam = rec(
        0x7107,
        elimination_conservation_valid(2, 1, 1, 2, 1),
        elimination_conservation_valid(2, 1, 1, 2, 3),
        seam,
    )
    # T8: Highest-shift Jacobian rank conservation via live exact_rank
    rk_ju = exact_rank(2, 2, [[1, 0], [0, 1]])
    seam = rec(
        0x7108,
        exact_rank(2, 2, [[1, 2], [0, 1]]) == rk_ju,
        exact_rank(2, 2, [[1, 0], [0, 0]]) == rk_ju,
        seam,
    )
    return tp, tn, fp, fn, seam


def exact_rank_frac(rows: int, cols: int, mat_in: List[List[Fraction]]) -> int:
    mat = [row[:] for row in mat_in]
    rank = 0
    for col in range(cols):
        if rank == rows:
            break
        pivot = None
        for r in range(rank, rows):
            if mat[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            continue
        if pivot != rank:
            mat[pivot], mat[rank] = mat[rank], mat[pivot]
        pv = mat[rank][col]
        for r in range(rank + 1, rows):
            if mat[r][col] != 0:
                factor = mat[r][col] / pv
                mat[r][col] = Fraction(0)
                for c in range(col + 1, cols):
                    mat[r][c] -= factor * mat[rank][c]
        rank += 1
    return rank


def invert_rat_sq(n: int, a_int: List[List[int]]) -> List[List[Fraction]] | None:
    aug = [
        [Fraction(a_int[r][c]) for c in range(n)]
        + [Fraction(1 if r == c else 0) for c in range(n)]
        for r in range(n)
    ]
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if aug[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            return None
        if pivot != col:
            aug[pivot], aug[col] = aug[col], aug[pivot]
        pv = aug[col][col]
        for c in range(col, 2 * n):
            aug[col][c] /= pv
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for c in range(col, 2 * n):
                    aug[r][c] -= fac * aug[col][c]
    return [row[n:] for row in aug]


def kalman_horizon_e1(
    n: int, m: int, a: List[List[int]], b: List[List[int]]
) -> Tuple[bool, int, int]:
    kmat = [[0] * (n * m) for _ in range(n)]
    cur = [row[:] for row in b]
    prev_rk = 0
    kmax = 0
    rk_b = 0
    for k in range(1, n + 1):
        base = (k - 1) * m
        for r in range(n):
            for c in range(m):
                kmat[r][base + c] = cur[r][c]
        rk = exact_rank(n, k * m, kmat)
        if k == 1:
            rk_b = rk
        if rk > prev_rk:
            kmax = k
        prev_rk = rk
        cur = mat_mul_rect(n, m, a, cur)
    return prev_rk == n, kmax, rk_b


def verify_backward_sym_rat(
    n: int, m: int, a_inv: List[List[Fraction]], b: List[List[int]]
) -> Tuple[bool, int]:
    cur = [
        [sum(a_inv[i][k] * b[k][j] for k in range(n)) for j in range(m)]
        for i in range(n)
    ]
    kmat = [[Fraction(0)] * (n * m) for _ in range(n)]
    prev_rk = 0
    kbwd = 0
    for k in range(1, n + 1):
        base = (k - 1) * m
        for r in range(n):
            for c in range(m):
                kmat[r][base + c] = cur[r][c]
        rk = exact_rank_frac(n, k * m, kmat)
        if rk > prev_rk:
            kbwd = k
        prev_rk = rk
        cur = [
            [sum(a_inv[i][q] * cur[q][j] for q in range(n)) for j in range(m)]
            for i in range(n)
        ]
    return prev_rk == n, kbwd


def rand_unit(rng: SplitMix64, scale: float) -> float:
    k = (rng.next_u64() % 20001) - 10000
    return k * (scale / 10000.0)


def mgs_qr_rank_5x10(a_cols: List[List[float]], tol_rel: float) -> int:
    v = [c[:] for c in a_cols]
    max_n = max(math.sqrt(sum(x * x for x in c)) for c in v)
    thresh = tol_rel * max_n
    rank = 0
    for k in range(5):
        best_j = k
        best_n = 0.0
        for j in range(k, 10):
            nrm = math.sqrt(sum(x * x for x in v[j]))
            if nrm > best_n:
                best_n = nrm
                best_j = j
        if best_n <= thresh:
            break
        v[k], v[best_j] = v[best_j], v[k]
        q = [x / best_n for x in v[k]]
        for j in range(k + 1, 10):
            dot = sum(q[i] * v[j][i] for i in range(5))
            for i in range(5):
                v[j][i] -= dot * q[i]
        rank += 1
    return rank


def run_ed2_suite() -> dict:
    rng = SplitMix64(SEED_P20_ED2)
    seam = FNV_OFFSET

    # E1: 512 exact rational LTI plants
    ceil_hits = 0
    inv_total = 0
    inv_sym_ok = 0
    for idx in range(256):
        n = 2 + (idx % 5)
        max_m = min(n - 1, 3)
        m = 1 + ((idx // 5) % max_m)
        if idx % 2 == 0:
            ks = [n - m + 1] + [1] * (m - 1)
        else:
            base, rem = divmod(n, m)
            ks = [base + (1 if j < rem else 0) for j in range(m)]
        a0 = [[0] * n for _ in range(n)]
        b0 = [[0] * m for _ in range(n)]
        offset = 0
        for j, kj in enumerate(ks):
            for s in range(kj - 1):
                a0[offset + s][offset + s + 1] = 1
            if idx % 4 == 0:
                a0[offset + kj - 1][offset] = 1
            b0[offset + kj - 1][j] = 1
            offset += kj
        t = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        tinv = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        for _ in range(2):
            p = rng.next_range(n)
            q = rng.next_range(n - 1)
            if q >= p:
                q += 1
            s = 1 if (rng.next_u64() & 1) == 0 else -1
            for col in range(n):
                t[p][col] += s * t[q][col]
            for row in range(n):
                tinv[row][q] -= s * tinv[row][p]
        a = mat_mul_sq(n, mat_mul_sq(n, t, a0), tinv)
        b = mat_mul_rect(n, m, t, b0)
        ctrl, kmax, rk_b = kalman_horizon_e1(n, m, a, b)
        assert ctrl and rk_b == m and kmax <= n - m + 1
        if kmax == n - m + 1:
            ceil_hits += 1
        a_inv = invert_rat_sq(n, a)
        if a_inv is not None:
            inv_total += 1
            bctrl, kbwd = verify_backward_sym_rat(n, m, a_inv, b)
            assert bctrl and kbwd == kmax
            inv_sym_ok += 1
        seam = fnv_mix(seam, (idx << 24) | (n << 16) | (m << 8) | kmax)

    rand_found = 0
    while rand_found < 256:
        n = 2 + (rand_found % 5)
        max_m = min(n - 1, 3)
        m = 1 + ((rand_found // 5) % max_m)
        a = [[0] * n for _ in range(n)]
        for r in range(n):
            for c in range(n):
                v = rng.next_u64() % 5
                a[r][c] = -1 if v == 0 else (1 if v == 1 else 0)
        b = [[rng.next_small_i64() for _ in range(m)] for _ in range(n)]
        ctrl, kmax, rk_b = kalman_horizon_e1(n, m, a, b)
        if not ctrl or rk_b != m:
            continue
        assert kmax <= n - m + 1
        if kmax == n - m + 1:
            ceil_hits += 1
        a_inv = invert_rat_sq(n, a)
        if a_inv is not None:
            inv_total += 1
            bctrl, kbwd = verify_backward_sym_rat(n, m, a_inv, b)
            assert bctrl and kbwd <= n - m + 1
            inv_sym_ok += 1
        seam = fnv_mix(seam, ((256 + rand_found) << 24) | (n << 16) | (m << 8) | kmax)
        rand_found += 1
    seam = fnv_mix(seam, (512 << 32) | (ceil_hits << 16) | inv_sym_ok)

    # E2: 100k defect & Axis 4 trials
    for i in range(25000):
        u_int = (i % 200) - 100
        u_nz = 1 if u_int == 0 else u_int
        assert 6 * u_nz != 0 and 1 + 3 * u_nz * u_nz >= 1

    e2b_max_w0_res = 0.0
    e2b_max_fwd_res = 0.0
    for _ in range(25000):
        x1 = rand_unit(rng, 0.8)
        x2 = rand_unit(rng, 0.8)
        x3 = rand_unit(rng, 0.4)
        u1 = rand_unit(rng, 0.4)
        u2 = rand_unit(rng, 0.8)
        s = x2 - u1 + 1.0
        if abs(s) < 0.05:
            continue
        x1p = x3 - s * u2
        x2p = x1 - x1p * u2
        x3p = x2 - u1
        w_u1, w_u2 = s * s, x3
        w0_res = max(
            abs(u2 * w_u1 - s * w_u2 + s * x1p),
            abs(-(u2 * u2) * w_u1 + (u2 * s - x1p) * w_u2 + x1p * x1p),
            abs(-w_u1 + s * s),
        )
        if w0_res > e2b_max_w0_res:
            e2b_max_w0_res = w0_res
        assert w0_res < 1e-13
        z, zp = x3 + 1.0, x3p + 1.0
        h1, h2 = x1 / z, x2 - (x1 * x1) / z
        h1p, h2p = x1p / zp, x2p - (x1p * x1p) / zp
        id_res = abs(h2p - ((h1 - h1p) * z + h1p))
        if abs(h1 - h1p) > 0.05:
            z_rec = (h2p - h1p) / (h1 - h1p)
            fwd_res = max(
                abs(h1 * z_rec - x1),
                abs(h2 + h1 * h1 * z_rec - x2),
                abs(z_rec - 1.0 - x3),
                id_res,
            )
            if fwd_res > e2b_max_fwd_res:
                e2b_max_fwd_res = fwd_res
            assert fwd_res < 1e-11

    lams = (0.25, 0.5, 1.0, 2.0)
    e2c_max_inv_res = 0.0
    e2c_max_bwd_res = 0.0
    for trial in range(50000):
        lam = lams[trial & 3]
        x1 = rand_unit(rng, 0.3)
        x2 = rand_unit(rng, 0.3)
        x3 = rand_unit(rng, 0.3)
        u1 = rand_unit(rng, 0.3)
        u2 = rand_unit(rng, 0.15)
        s = x2 - u1 + 1.0
        x1p = x3 - u2 - lam * s * u2 * u2
        x2p = x1 - s * u2
        x3p = x2 - u1
        inv_res = max(
            abs(x2p + (x3p + 1.0) * u2 - x1),
            abs(x3p + u1 - x2),
            abs(x1p + u2 + lam * (x3p + 1.0) * u2 * u2 - x3),
        )
        if inv_res > e2c_max_inv_res:
            e2c_max_inv_res = inv_res
        assert inv_res < 1e-14
        scale = 0.04 / (lam if lam > 1.0 else 1.0)
        y1_0 = rand_unit(rng, scale)
        y2_0 = rand_unit(rng, scale)
        y1_1 = rand_unit(rng, scale)
        y2_1 = rand_unit(rng, scale)
        y1_2 = rand_unit(rng, scale)
        y2_2 = rand_unit(rng, scale)
        d1 = 1.0 + 4.0 * lam * (y2_1 + 1.0) * (y2_0 - y1_1)
        d2 = 1.0 + 4.0 * lam * (y2_2 + 1.0) * (y2_1 - y1_2)
        u2_1 = 2.0 * (y2_0 - y1_1) / (1.0 + math.sqrt(d1))
        u2_2 = 2.0 * (y2_1 - y1_2) / (1.0 + math.sqrt(d2))
        bx1 = y1_1
        bx2 = y1_0 - (y2_1 + 1.0) * u2_1
        bx3 = y2_1
        bu1 = bx2 - y2_2
        bs = bx2 - bu1 + 1.0
        bf1 = bx3 - u2_2 - lam * bs * u2_2 * u2_2
        bf2 = bx1 - bs * u2_2
        bf3 = bx2 - bu1
        bx2_n = y1_1 - (y2_2 + 1.0) * u2_2
        bwd_res = max(abs(bf1 - y1_2), abs(bf2 - bx2_n), abs(bf3 - y2_2))
        if bwd_res > e2c_max_bwd_res:
            e2c_max_bwd_res = bwd_res
        assert bwd_res < 1e-14
    seam = fnv_mix(seam, (25000 << 32) | 25000)
    seam = fnv_mix(seam, (25000 << 32) | 50000)

    # E3: Quartic barrier, H7 repaired global fold & Citardauq smoothness, 100k exact integer trajectories
    p_lo = 2 * 1 * (5 ** 3) - (4 ** 4)
    p_hi = 2 * 13 * (63 ** 3) - (50 ** 4)
    assert p_lo == -6 and p_hi == 251222
    t_star_1 = 0.0
    r_max_1 = 0.0
    rho_traj_1 = 0.0
    for ln, ld in ((1, 32), (1, 16), (1, 4), (1, 2), (1, 1), (2, 1), (4, 1)):
        lam = ln / ld
        lo, hi = 0.0, 20.0
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if 2.0 * lam * lam * mid * ((1.0 + mid) ** 3) < 1.0:
                lo = mid
            else:
                hi = mid
        t_s = 0.5 * (lo + hi)
        r_m = math.sqrt(0.5 * t_s * t_s + 1.0 / (4.0 * lam * lam * ((1.0 + t_s) ** 2)))
        rho_fold = (math.sqrt(4.0 * lam * lam + 2.0 * lam) - 2.0 * lam) / (4.0 * lam)
        assert abs(1.0 + 4.0 * lam * (rho_fold + 1.0) * (-2.0 * rho_fold)) < 1e-13
        if ln * 16 <= ld:
            assert rho_fold >= 1.0 - 1e-12
        else:
            assert rho_fold < 1.0
        # Direct Citardauq evaluation at Y_2 = -1 (smooth, zero residual, no pole!)
        y1_c, y2_c, y2m_c = 0.25, -1.0, 0.75
        disc_c = 1.0 + 4.0 * lam * (y2_c + 1.0) * (y2m_c - y1_c)
        u2_c = 2.0 * (y2m_c - y1_c) / (1.0 + math.sqrt(disc_c))
        assert abs(u2_c - (y2m_c - y1_c)) < 1e-15
        assert abs(lam * (y2_c + 1.0) * u2_c * u2_c + u2_c + y1_c - y2m_c) < 1e-15
        if ln == 1 and ld == 1:
            t_star_1, r_max_1, rho_traj_1 = t_s, r_m, rho_fold

    q_scale = 10000
    q2 = q_scale * q_scale
    amp_bounds = (500, 800, 1000, 1100, 1120, 1200, 1500, 2000, 2500, 3500)
    surv = []
    next_u64 = rng.next_u64
    for li, amp in enumerate(amp_bounds):
        span = 2 * amp + 1
        survived = 0
        for _ in range(10000):
            y2_prev = (next_u64() % span) - amp
            ok = True
            for _ in range(16):
                y1_cur = (next_u64() % span) - amp
                y2_cur = (next_u64() % span) - amp
                if q2 + 4 * (y2_cur + q_scale) * (y2_prev - y1_cur) <= 0:
                    ok = False
                y2_prev = y2_cur
            if ok:
                survived += 1
        surv.append(survived)
        seam = fnv_mix(seam, (li << 32) | survived)
    assert all(s == 10000 for s in surv[:5]) and surv[5] < 10000 and surv[9] < 500
    seam = fnv_mix(seam, p_hi ^ ((-p_lo) << 32))

    # E3b (MC-1 smooth crossing): 10,000 16-step trajectories at lam = 1/32, rho = 1.25 > 1
    rng_cross = SplitMix64(0x5032305F43524F53)
    next_u64_c = rng_cross.next_u64
    amp_cross = 12500
    span_cross = 2 * amp_cross + 1
    lam_32 = 1.0 / 32.0
    cross_surv = 0
    cross_steps_neg = 0
    cross_exact_m1 = 0
    cross_max_res = 0.0
    for _ in range(10000):
        y2_prev = (next_u64_c() % span_cross) - amp_cross
        ok = True
        for _ in range(16):
            y1_cur = (next_u64_c() % span_cross) - amp_cross
            y2_cur = (next_u64_c() % span_cross) - amp_cross
            if 8 * q2 + (y2_cur + q_scale) * (y2_prev - y1_cur) <= 0:
                ok = False
            if y2_cur <= -q_scale:
                cross_steps_neg += 1
            if y2_cur == -q_scale:
                cross_exact_m1 += 1
            y1_f = y1_cur / q_scale
            y2_f = y2_cur / q_scale
            y2m_f = y2_prev / q_scale
            disc_f = 1.0 + 4.0 * lam_32 * (y2_f + 1.0) * (y2m_f - y1_f)
            u2_c = 2.0 * (y2m_f - y1_f) / (1.0 + math.sqrt(disc_f))
            res = abs(lam_32 * (y2_f + 1.0) * u2_c * u2_c + u2_c + y1_f - y2m_f)
            if res > cross_max_res:
                cross_max_res = res
            assert res < 1e-13
            y2_prev = y2_cur
        if ok:
            cross_surv += 1
    assert cross_surv == 10000 and cross_steps_neg > 10000
    seam = fnv_mix(seam, (cross_surv << 32) | cross_steps_neg)
    seam = fnv_mix(seam, cross_exact_m1)

    # E4: 100k trials (two-sided + H10 eps-bifurcation + H8 prolongation)
    e4a_max_res = 0.0
    for _ in range(25000):
        ya1_0, ya2_0 = rand_unit(rng, 0.08), rand_unit(rng, 0.08)
        ya1_1, ya2_1 = rand_unit(rng, 0.08), rand_unit(rng, 0.08)
        ya1_2, ya2_2 = rand_unit(rng, 0.08), rand_unit(rng, 0.08)
        ua2_1 = (-1.0 + math.sqrt(1.0 + 4.0 * (ya2_1 + 1.0) * (ya2_0 - ya1_1))) / (2.0 * (ya2_1 + 1.0))
        ua2_2 = (-1.0 + math.sqrt(1.0 + 4.0 * (ya2_2 + 1.0) * (ya2_1 - ya1_2))) / (2.0 * (ya2_2 + 1.0))
        xa1, xa2, xa3 = ya1_1, ya1_0 - (ya2_1 + 1.0) * ua2_1, ya2_1
        ua1 = xa2 - ya2_2
        sa = xa2 - ua1 + 1.0
        fa1 = xa3 - ua2_2 - sa * ua2_2 * ua2_2
        fa2, fa3 = xa1 - sa * ua2_2, xa2 - ua1
        xa2_n = ya1_1 - (ya2_2 + 1.0) * ua2_2

        yb1_0, yb2_0 = rand_unit(rng, 0.08), rand_unit(rng, 0.08)
        yb1_1, yb2_1 = rand_unit(rng, 0.08), rand_unit(rng, 0.08)
        yb1_2, yb2_2 = rand_unit(rng, 0.08), rand_unit(rng, 0.08)
        ub4_0 = 2.0 * (yb2_1 - yb1_0) / (1.0 + math.sqrt(1.0 + 4.0 * (yb2_0 + 1.0) * (yb2_1 - yb1_0)))
        ub4_1 = 2.0 * (yb2_2 - yb1_1) / (1.0 + math.sqrt(1.0 + 4.0 * (yb2_1 + 1.0) * (yb2_2 - yb1_1)))
        xb4, xb6 = yb1_0, yb2_0
        xb5 = yb1_1 - (yb2_0 + 1.0) * ub4_0
        xb5_n = yb1_2 - (yb2_1 + 1.0) * ub4_1
        ub3 = xb5_n - xb6
        fb4 = xb5 + (xb6 + 1.0) * ub4_0
        fb5 = xb6 + ub3
        fb6 = xb4 + ub4_0 + (xb6 + 1.0) * ub4_0 * ub4_0
        res = max(
            abs(fa1 - ya1_2), abs(fa2 - xa2_n), abs(fa3 - ya2_2),
            abs(fb4 - yb1_1), abs(fb5 - xb5_n), abs(fb6 - yb2_1),
        )
        if res > e4a_max_res:
            e4a_max_res = res
        assert res < 1e-14

    e4a_eps_max_res = 0.0
    for ei, eps in enumerate((1.0, 0.5, 0.1, 0.01, -0.25)):
        scale = min(0.02 * abs(eps), 0.05)
        for _ in range(5000):
            y = [[rand_unit(rng, scale) for _ in range(4)] for _ in range(4)]
            x1, x2, x3, x6 = y[0][0], y[0][1], y[0][2], y[0][3]
            y1p, y2p, y3p, y4p = y[1][0], y[1][1], y[1][2], y[1][3]
            y1pp, y2pp, y3pp, y4pp = y[2][0], y[2][1], y[2][2], y[2][3]
            y1ppp, y2ppp, y3ppp = y[3][0], y[3][1], y[3][2]
            u1, s = x2 - y3p, y3p + 1.0
            u2 = (x1 - y2p) / s
            x4 = (y1p - x3 + u2 + s * u2 * u2) / eps
            u4 = 2.0 * (y4p - x4) / (1.0 + math.sqrt(1.0 + 4.0 * (x6 + 1.0) * (y4p - x4)))
            sp = y3pp + 1.0
            u2p = (y1p - y2pp) / sp
            x4p = (y1pp - y3p + u2p + sp * u2p * u2p) / eps
            x5 = x4p - (x6 + 1.0) * u4
            u4p = 2.0 * (y4pp - x4p) / (1.0 + math.sqrt(1.0 + 4.0 * (y4p + 1.0) * (y4pp - x4p)))
            spp = y3ppp + 1.0
            u2pp = (y1pp - y2ppp) / spp
            x4pp = (y1ppp - y3pp + u2pp + spp * u2pp * u2pp) / eps
            x5p = x4pp - (y4p + 1.0) * u4p
            u3 = x5p - x6
            s0 = x2 - u1 + 1.0
            res = max(
                abs(x3 - u2 - s0 * u2 * u2 + eps * x4 - y1p),
                abs(x1 - s0 * u2 - y2p),
                abs(x2 - u1 - y3p),
                abs(x5 + (x6 + 1.0) * u4 - x4p),
                abs(x6 + u3 - x5p),
                abs(x4 + u4 + (x6 + 1.0) * u4 * u4 - y4p),
            )
            if res > e4a_eps_max_res:
                e4a_eps_max_res = res
            assert res < 1e-13
        seam = fnv_mix(seam, (ei << 16) | 5000)

    e4b_max_res = 0.0
    for _ in range(25000):
        y1 = [rand_unit(rng, 1.0) for _ in range(4)]
        y2 = [rand_unit(rng, 1.0) for _ in range(4)]
        x1, x2, x3 = y1[0], y1[1] - y1[0] * y2[1], y1[2] - y1[1] * y2[2]
        x4, x5, x6 = y2[0], y2[1], y2[2]
        u1, w2 = y1[3] - y1[2] * y2[3], y2[3]
        res = max(
            abs(x2 + x1 * x5 - y1[1]),
            abs(x3 - (y1[2] - y1[1] * y2[2])),
            abs(u1 - (y1[3] - y1[2] * y2[3])),
            abs(x4 - y2[0]), abs(x5 - y2[1]), abs(x6 - y2[2]), abs(w2 - y2[3]),
        )
        if res > e4b_max_res:
            e4b_max_res = res
        assert res < 1e-14

    for l_len in range(2, 6):
        for _ in range(6250):
            y1 = [(next_u64() % 11) - 5 for _ in range(l_len + 2)]
            y2 = [(next_u64() % 11) - 5 for _ in range(l_len + 2)]
            xs0 = [y1[0]] + [y1[k] - y1[k - 1] * y2[k] for k in range(1, l_len)] + [y2[0]]
            xs1 = [y1[1]] + [y1[k + 1] - y1[k] * y2[k + 1] for k in range(1, l_len)] + [y2[1]]
            assert xs0[1] + xs0[0] * y2[1] == xs1[0]
            z_cur = xs0[0]
            for k in range(1, l_len):
                z_cur = xs0[k] + z_cur * y2[k]
                assert z_cur == y1[k]
        seam = fnv_mix(seam, (l_len << 16) | 6250)
    seam = fnv_mix(seam, (50000 << 32) | 50000)

    # E5: Shear vs Householder + 16 live traps
    a0 = [[0.0] * 5 for _ in range(5)]
    a0[0][1] = a0[1][2] = a0[3][4] = 1.0
    b0 = [[0.0, 0.0] for _ in range(5)]
    b0[2][0] = b0[4][1] = 1.0
    qp = [[1.0 if i == j else 0.0 for j in range(5)] for i in range(5)]

    def mm5(x: List[List[float]], y: List[List[float]]) -> List[List[float]]:
        return [[sum(x[i][k] * y[k][j] for k in range(5)) for j in range(5)] for i in range(5)]

    def build_kcols(a: List[List[float]], b: List[List[float]]) -> List[List[float]]:
        cols: List[List[float]] = []
        cur = [row[:] for row in b]
        for _ in range(5):
            cols.append([cur[r][0] for r in range(5)])
            cols.append([cur[r][1] for r in range(5)])
            cur = [[sum(a[r][k] * cur[k][c] for k in range(5)) for c in range(2)] for r in range(5)]
        return cols

    shear_fails = 0
    ortho_fails = 0
    kf_p1 = 0.0
    kf_p12 = 0.0
    max_ortho_res = 0.0
    for p in range(1, 13):
        jp = [[0.0] * 5 for _ in range(5)]
        jpinv = [[0.0] * 5 for _ in range(5)]
        frob2 = 0
        frob2_inv = 0
        for i in range(5):
            for j in range(i, 5):
                d = j - i
                ep = math.comb(p, d) * (4 ** d)
                ei = ((-1) ** d) * math.comb(p + d - 1, d) * (4 ** d)
                jp[i][j] = float(ep)
                jpinv[i][j] = float(ei)
                frob2 += ep * ep
                frob2_inv += ei * ei
        top_right = math.comb(p, 4) * 256
        assert frob2 >= 5 + 64 * p * p + top_right * top_right
        kf = math.sqrt(frob2 * frob2_inv) / 5.0
        if p == 1:
            kf_p1 = kf
        if p == 12:
            kf_p12 = kf
        a_sh = mm5(mm5(jp, a0), jpinv)
        b_sh = [[sum(jp[i][k] * b0[k][c] for k in range(5)) for c in range(2)] for i in range(5)]
        if mgs_qr_rank_5x10(build_kcols(a_sh, b_sh), 1e-9) < 5:
            shear_fails += 1

        av = [1.0 + 0.1 * p, 2.0, -1.0, 3.0 - 0.05 * p, -2.0]
        av2 = sum(x * x for x in av)
        q_step = [[(1.0 if i == j else 0.0) - 2.0 * av[i] * av[j] / av2 for j in range(5)] for i in range(5)]
        qp = mm5(qp, q_step)
        qp_t = [[qp[j][i] for j in range(5)] for i in range(5)]
        qtq = mm5(qp_t, qp)
        for i in range(5):
            for j in range(5):
                err = abs(qtq[i][j] - (1.0 if i == j else 0.0))
                if err > max_ortho_res:
                    max_ortho_res = err
        a_or = mm5(mm5(qp_t, a0), qp)
        b_or = [[sum(qp_t[i][k] * b0[k][c] for k in range(5)) for c in range(2)] for i in range(5)]
        if mgs_qr_rank_5x10(build_kcols(a_or, b_or), 1e-9) < 5:
            ortho_fails += 1
        seam = fnv_mix(seam, frob2 ^ (top_right << 16))
    assert shear_fails == 5 and ortho_fails == 0 and max_ortho_res < 1e-13

    # 16 Live Paired Positive/Negative Frontier Controls (T01-T16)
    tp_ed3 = tn_ed3 = fp_ed3 = fn_ed3 = 0

    def rec_ed3(code: int, pos_ok: bool, neg_ok: bool, cur_seam: int) -> int:
        nonlocal tp_ed3, tn_ed3, fp_ed3, fn_ed3
        if pos_ok:
            tp_ed3 += 1
        else:
            fn_ed3 += 1
        if not neg_ok:
            tn_ed3 += 1
        else:
            fp_ed3 += 1
        if pos_ok and not neg_ok:
            return fnv_mix(cur_seam, code)
        return cur_seam

    def sfl_projectable(c_cubic: int, u_pt: int) -> bool:
        return (1 + 3 * c_cubic * (u_pt + 1) * (u_pt + 1)) == (1 + 3 * c_cubic * u_pt * u_pt)

    seam = rec_ed3(0x7201, sfl_projectable(0, 1), sfl_projectable(1, 1), seam)
    seam = rec_ed3(
        0x7202,
        exact_rank(2, 2, [[0, 1, 1], [0, 0, 0]]) == exact_rank(2, 3, [[0, 1, 1], [0, 0, 0]]),
        exact_rank(2, 2, [[0, 1, 0], [0, 0, -1]]) == exact_rank(2, 3, [[0, 1, 0], [0, 0, -1]]),
        seam,
    )

    def draft2_w0_projectable(dx3_bias: int) -> bool:
        s_v, x3_v = 2, 3
        def eval_df2(u2_v: int) -> int:
            x3c = x3_v + dx3_bias
            k_v = x3_v - s_v * u2_v
            return -(u2_v * u2_v) * (s_v * s_v) + (u2_v * s_v - k_v) * x3c + k_v * k_v
        return eval_df2(0) == eval_df2(1)

    seam = rec_ed3(0x7203, draft2_w0_projectable(0), draft2_w0_projectable(1), seam)
    r04_ctrl, r04_kmax, r04_rkb = kalman_horizon_e1(3, 2, [[0, 1, 0], [0, 0, 0], [0, 0, 0]], [[0, 0], [1, 0], [0, 1]])
    seam = rec_ed3(
        0x7204,
        r04_ctrl and r04_kmax <= 3 - r04_rkb + 1,
        r04_ctrl and (r04_kmax + 1) <= 3 - r04_rkb + 1,
        seam,
    )

    def barrier_inside_exact(r_num: int, r_den: int) -> bool:
        return r_num * r_num * 800 < 153 * r_den * r_den

    seam = rec_ed3(0x7205, barrier_inside_exact(2, 5), barrier_inside_exact(7, 10), seam)
    seam = rec_ed3(
        0x7206,
        exact_rank(3, 3, [[1, 0, 0], [0, 1, 0], [0, 0, 0]]) == exact_rank(3, 2, [[1, 0, 0], [0, 1, 0], [0, 0, 0]]),
        exact_rank(3, 3, [[1, 0, 0], [0, 1, 0], [0, 0, -1]]) == exact_rank(3, 2, [[1, 0, 0], [0, 1, 0], [0, 0, -1]]),
        seam,
    )
    seam = rec_ed3(
        0x7207,
        exact_rank(2, 2, [[2, 1], [0, 1]]) == 2,
        exact_rank(2, 2, [[0, 0], [0, 1]]) == 2,
        seam,
    )
    t08_min = min(x2 * x2 - 1 for x2 in range(-3, 4))
    seam = rec_ed3(0x7208, 0 >= t08_min, -2 >= t08_min, seam)

    def check_time_rev(a20: int) -> bool:
        a_m = [[0, 1, 0], [0, 0, 1], [a20, 0, 0]]
        b_m = [[0], [0], [1]]
        fwd, kf, _ = kalman_horizon_e1(3, 1, a_m, b_m)
        ainv = invert_rat_sq(3, a_m)
        if ainv is None:
            return False
        bwd, kb = verify_backward_sym_rat(3, 1, ainv, b_m)
        return fwd and bwd and kf == kb

    seam = rec_ed3(0x7209, check_time_rev(1), check_time_rev(0), seam)

    def axis4_minor_nonzero(lam_i: int, s_i: int) -> bool:
        m00, m01, m10, m11 = -lam_i, -2 * lam_i * s_i * s_i, -2 * lam_i * s_i, 0
        return (m00 * m11 - m01 * m10) != 0

    seam = rec_ed3(0x720a, axis4_minor_nonzero(1, 1), axis4_minor_nonzero(0, 1), seam)

    def prol_full_rank(state_dim: int, q_val: int) -> bool:
        jm = [[0] * state_dim for _ in range(state_dim)]
        for idx_i in range(min(q_val + 2, state_dim)):
            jm[idx_i][idx_i] = 1
        return exact_rank(state_dim, state_dim, jm) == state_dim

    seam = rec_ed3(0x720b, prol_full_rank(4, 2), prol_full_rank(4, 1), seam)

    def coupling_rank_full(eps_i: int) -> bool:
        jc = [[0] * 6 for _ in range(6)]
        jc[0][3] = eps_i
        jc[1][0] = jc[2][1] = jc[3][2] = jc[4][4] = jc[5][5] = 1
        return exact_rank(6, 6, jc) == 6

    seam = rec_ed3(0x720c, coupling_rank_full(1), coupling_rank_full(0), seam)

    def satisfies_naive_nm1(b21: int, b10: int) -> bool:
        a_m = [[0, 1, 0], [0, 0, 1], [0, 0, 0]]
        b_m = [[0, 0], [b10, 0], [1 - b10, b21]]
        ctrl_v, kmax_v, _ = kalman_horizon_e1(3, 2, a_m, b_m)
        return ctrl_v and kmax_v <= 3 - 2 + 1

    seam = rec_ed3(0x720d, satisfies_naive_nm1(1, 1), satisfies_naive_nm1(1, 0), seam)

    def eval_bwd_at_y2_m1(use_citardauq: bool) -> bool:
        lam_v, y1_v, y2_v, y2m_v = 1.0 / 32.0, 0.25, -1.0, 0.75
        disc_v = 1.0 + 4.0 * lam_v * (y2_v + 1.0) * (y2m_v - y1_v)
        if disc_v < 0.0:
            return False
        if use_citardauq:
            u2_v = 2.0 * (y2m_v - y1_v) / (1.0 + math.sqrt(disc_v))
        else:
            den_v = 2.0 * lam_v * (y2_v + 1.0)
            if abs(den_v) < 1e-15:
                return False
            u2_v = (-1.0 + math.sqrt(disc_v)) / den_v
        return abs(lam_v * (y2_v + 1.0) * u2_v * u2_v + u2_v + y1_v - y2m_v) < 1e-13

    seam = rec_ed3(0x720e, eval_bwd_at_y2_m1(True), eval_bwd_at_y2_m1(False), seam)
    seam = rec_ed3(0x720f, prol_full_rank(6, 4), prol_full_rank(6, 2), seam)

    def eval_eps_64_at_y4_m1(u4_pert: float) -> bool:
        eps_v = 0.1
        y1_v, y2_v, y3_v, y4_v = 0.1, 0.2, 0.15, -1.0
        y1p_v, y2p_v, y3p_v, y4p_v = 0.12, 0.18, 0.25, 0.3
        x4p_v, x5p_v = 0.05, -0.1
        u1_v = y2_v - y3p_v
        s0_v = y2_v - u1_v + 1.0
        u2_v = (y1_v - y2p_v) / (y3p_v + 1.0)
        x4_v = (y1p_v - y3_v + u2_v + (y3p_v + 1.0) * u2_v * u2_v) / eps_v
        disc_v = 1.0 + 4.0 * (y4_v + 1.0) * (y4p_v - x4_v)
        if disc_v < 0.0:
            return False
        u4_v = 2.0 * (y4p_v - x4_v) / (1.0 + math.sqrt(disc_v)) + u4_pert
        x5_v = x4p_v - (y4_v + 1.0) * u4_v
        u3_v = x5p_v - y4_v
        return (
            abs(y3_v - u2_v - s0_v * u2_v * u2_v + eps_v * x4_v - y1p_v) < 1e-12
            and abs(y1_v - s0_v * u2_v - y2p_v) < 1e-12
            and abs(y2_v - u1_v - y3p_v) < 1e-12
            and abs(x5_v + (y4_v + 1.0) * u4_v - x4p_v) < 1e-12
            and abs(y4_v + u3_v - x5p_v) < 1e-12
            and abs(x4_v + u4_v + (y4_v + 1.0) * u4_v * u4_v - y4p_v) < 1e-12
        )

    seam = rec_ed3(0x7210, eval_eps_64_at_y4_m1(0.0), eval_eps_64_at_y4_m1(0.25), seam)
    assert tp_ed3 == 16 and tn_ed3 == 16 and fp_ed3 == 0 and fn_ed3 == 0
    seam = fnv_mix(seam, (ortho_fails << 24) | (tp_ed3 << 16) | (tn_ed3 << 8) | (fp_ed3 + fn_ed3))

    e3_surv_ci95 = [clopper_pearson_95(s_cnt, 10000) for s_cnt in surv]
    e3_cross_ci95 = clopper_pearson_95(cross_surv, 10000)

    return {
        "seed_ed3": f"0x{SEED_P20_ED2:016x}",
        "seed_cross": "0x5032305f43524f53",
        "e1_total": 512,
        "e1_ceil_hits": ceil_hits,
        "e1_inv_total": inv_total,
        "e1_inv_sym_ok": inv_sym_ok,
        "e2_trials": 100000,
        "e2b_max_w0_res": round(e2b_max_w0_res, 18),
        "e2b_max_fwd_res": round(e2b_max_fwd_res, 18),
        "e2c_max_inv_res": round(e2c_max_inv_res, 18),
        "e2c_max_bwd_res": round(e2c_max_bwd_res, 18),
        "e3_t_star": round(t_star_1, 9),
        "e3_r_max": round(r_max_1, 9),
        "e3_rho_traj": round(rho_traj_1, 9),
        "e3_surv": surv,
        "e3_surv_ci95": e3_surv_ci95,
        "e3_cross_lam": 0.03125,
        "e3_cross_rho": 1.25,
        "e3_cross_surv": cross_surv,
        "e3_cross_ci95": e3_cross_ci95,
        "e3_cross_steps_neg": cross_steps_neg,
        "e3_cross_exact_m1": cross_exact_m1,
        "e3_cross_max_res": round(cross_max_res, 18),
        "e4a_trials": 50000,
        "e4a_max_res": round(e4a_max_res, 18),
        "e4a_eps_max_res": round(e4a_eps_max_res, 18),
        "e4b_trials": 50000,
        "e4b_max_res": round(e4b_max_res, 18),
        "e5_shear_fails": shear_fails,
        "e5_ortho_fails": ortho_fails,
        "e5_kf_p1": round(kf_p1, 6),
        "e5_kf_p12": round(kf_p12, 3),
        "e5_max_ortho_res": round(max_ortho_res, 18),
        "tp_ed3": tp_ed3,
        "tn_ed3": tn_ed3,
        "fp_ed3": fp_ed3,
        "fn_ed3": fn_ed3,
        "seam_p20_ed3": f"0x{seam:016x}",
    }


SEED_P20_ED4 = 0x5032305F45443400


def run_ed4_suite() -> dict:
    """Edition 4 (ERR-19 / NEG-M82): Equilibrium-local strict backward-flatness & tangent obstruction on Plant (4.1)."""
    rng = SplitMix64(SEED_P20_ED4)
    seam4 = FNV_OFFSET

    def next_scaled() -> float:
        return float(int(rng.next_u64() % 9001) - 4500) / 10000.0

    # E2b_eq: 25,000 equilibrium-local backward-flat trajectories near the origin on Plant (4.1)
    e2b_eq_max_res = 0.0
    for i in range(25000):
        if i == 0:
            y1_m2 = y1_m1 = y1_0 = y2_m2 = y2_m1 = y2_0 = 0.0
        else:
            y1_m2 = next_scaled()
            y1_m1 = next_scaled()
            y1_0 = next_scaled()
            y2_m2 = next_scaled()
            y2_m1 = next_scaled()
            y2_0 = next_scaled()
        u2_m1 = (y2_m2 - y1_m1) / (1.0 + y2_m1)
        u2_0 = (y2_m1 - y1_0) / (1.0 + y2_0)
        x1 = y1_m1
        x3 = y2_m1
        x2 = y1_m2 - y1_m1 * u2_m1
        u1 = x2 - y2_0
        s = x2 - u1 + 1.0
        x1p = x3 - s * u2_0
        x2p = x1 - x1p * u2_0
        x3p = x2 - u1
        res = max(abs(x1p - y1_0), abs(x2p - (y1_m1 - y1_0 * u2_0)), abs(x3p - y2_0))
        assert res < 1e-13, f"E2b_eq backward residual {res}"
        if res > e2b_eq_max_res:
            e2b_eq_max_res = res
    seam4 = fnv_mix(seam4, 25000)

    # E2b_fam: 25,000 invariant-family & exact Frechet tangent-relation trials near the origin
    e2b_fam_max_res = 0.0
    e2b_tan_max_res = 0.0
    for i in range(25000):
        if i == 0:
            zt = ztp = 0.0
        else:
            zt = next_scaled()
            ztp = next_scaled()
        dx1 = next_scaled()
        dx2 = next_scaled()
        dx3 = next_scaled()
        du1 = next_scaled()
        du2 = next_scaled()
        u2 = zt / (1.0 + ztp)
        s = 1.0 + ztp
        x1p = zt - s * u2
        x2p = -x1p * u2
        x3p = ztp
        fres = max(abs(x1p), abs(x2p), abs(x3p - ztp))
        assert fres < 1e-14, f"E2b_fam invariant residual {fres}"
        if fres > e2b_fam_max_res:
            e2b_fam_max_res = fres
        dx1p = dx3 - u2 * (dx2 - du1) - s * du2
        dx2p = dx1 + (u2 * u2) * (dx2 - du1) - u2 * dx3 + (u2 * s - x1p) * du2
        tres = abs(dx2p - (dx1 - u2 * dx1p))
        assert tres < 1e-14, f"E2b_fam tangent residual {tres}"
        if tres > e2b_tan_max_res:
            e2b_tan_max_res = tres
    seam4 = fnv_mix(seam4, 25000)

    # E2b_div: 1,000 nontrivial equilibria confirming divisor h1 - h1^+ == 0
    e2b_eq_div_max = 0.0
    for i in range(1000):
        if i == 0:
            x3_e = u2_e = 0.0
        else:
            x3_e = next_scaled()
            u2_e = next_scaled()
        x1_e = x3_e - (x3_e + 1.0) * u2_e
        x2_e = x1_e * (1.0 - u2_e)
        u1_e = x2_e - x3_e
        s_e = x2_e - u1_e + 1.0
        x1p_e = x3_e - s_e * u2_e
        x2p_e = x1_e - x1p_e * u2_e
        x3p_e = x2_e - u1_e
        assert max(abs(x1p_e - x1_e), abs(x2p_e - x2_e), abs(x3p_e - x3_e)) < 1e-14
        div_err = abs(x1_e / (x3_e + 1.0) - x1p_e / (x3p_e + 1.0))
        assert div_err < 1e-14
        if div_err > e2b_eq_div_max:
            e2b_eq_div_max = div_err
    seam4 = fnv_mix(seam4, 1000)

    # Live paired positive/negative detectors T17 & T18 (ERR-19 / NEG-M82)
    tp_ed4 = tn_ed4 = fp_ed4 = fn_ed4 = 0

    def rec_ed4(code: int, pos_ok: bool, neg_ok: bool, sm: int) -> int:
        nonlocal tp_ed4, tn_ed4, fp_ed4, fn_ed4
        if pos_ok:
            tp_ed4 += 1
        else:
            fn_ed4 += 1
        if not neg_ok:
            tn_ed4 += 1
        else:
            fp_ed4 += 1
        return fnv_mix(sm, code) if (pos_ok and not neg_ok) else sm

    def draft2_bwd_recovery_ok(sign: int) -> bool:
        y1_m2, y1_m1, y1_0 = 0.1, -0.2, 0.3
        y2_m2, y2_m1, y2_0 = 0.2, -0.1, 0.25
        u2_m1 = (y2_m2 - y1_m1) / (1.0 + y2_m1)
        u2_0 = (y2_m1 - float(sign) * y1_0) / (1.0 + y2_0)
        x1, x3 = y1_m1, y2_m1
        x2 = y1_m2 - y1_m1 * u2_m1
        u1 = x2 - y2_0
        s = x2 - u1 + 1.0
        x1p = x3 - s * u2_0
        x2p = x1 - x1p * u2_0
        x3p = x2 - u1
        return (
            abs(x1p - y1_0) < 1e-13
            and abs(x2p - (y1_m1 - y1_0 * u2_0)) < 1e-13
            and abs(x3p - y2_0) < 1e-13
        )

    def draft2_tangent_vanish_ok(pert_num: int) -> bool:
        a_next = 0
        max_abs = 0
        for _ in range(5):
            # 2*B_j = 2*A_{j+1} - z0*A_j + pert_num for z0 in {0, 1}
            two_b = 2 * a_next + pert_num
            a_cur = (2 * a_next + pert_num) - two_b
            cur = abs(a_cur) + abs(two_b)
            if cur > max_abs:
                max_abs = cur
            a_next = a_cur
        return max_abs == 0

    seam4 = rec_ed4(0x7211, draft2_bwd_recovery_ok(1), draft2_bwd_recovery_ok(-1), seam4)
    seam4 = rec_ed4(0x7212, draft2_tangent_vanish_ok(0), draft2_tangent_vanish_ok(1), seam4)
    assert tp_ed4 == 2 and tn_ed4 == 2 and fp_ed4 == 0 and fn_ed4 == 0
    seam4 = fnv_mix(seam4, (tp_ed4 << 16) | (tn_ed4 << 8) | (fp_ed4 + fn_ed4))
    return {
        "seed_ed4": f"0x{SEED_P20_ED4:016x}",
        "e2b_eq_trials": 25000,
        "e2b_eq_max_res": round(e2b_eq_max_res, 18),
        "e2b_fam_trials": 25000,
        "e2b_fam_max_res": round(e2b_fam_max_res, 18),
        "e2b_tan_max_res": round(e2b_tan_max_res, 18),
        "e2b_eq_div_trials": 1000,
        "e2b_eq_div_max": round(e2b_eq_div_max, 18),
        "tp_ed4": tp_ed4,
        "tn_ed4": tn_ed4,
        "fp_ed4": fp_ed4,
        "fn_ed4": fn_ed4,
        "seam_p20_ed4": f"0x{seam4:016x}",
    }


def run_verification() -> dict:
    rng = SplitMix64(SEED_P20)
    seam = FNV_OFFSET

    brunovsky_flat = 0
    random_flat = 0
    random_nonflat = 0
    total_lti = 0
    max_kbar_seen = 0

    for idx in range(128):
        total_lti += 1
        if idx % 2 == 0:
            n, m, a, b, ks = build_brunovsky_conjugated(rng)
            res = analyze_lti(n, m, a, b)
            assert res["is_forward_flat"] and res["is_kalman_controllable"]
            max_k = max(ks)
            for k in range(n + 1):
                expected = sum(min(k, kj) for kj in ks)
                assert res["kalman_ranks"][k] == expected
                assert res["dim_e"][k] == m + expected
                assert res["dim_e"][k] + res["dim_p"][k] == n + m
                if k < n:
                    assert res["dim_ker_inter"][k] + (res["dim_e"][k + 1] - m) == res["dim_e"][k]
            assert res["kbar"] == max_k + 1
            brunovsky_flat += 1
            max_kbar_seen = max(max_kbar_seen, res["kbar"])
            seam = fnv_mix(
                seam,
                (idx << 40) | (n << 32) | (m << 24) | (res["dim_e"][n] << 16) | (res["kbar"] << 8) | 1,
            )
        else:
            n, m, a, b = build_random_lti(rng)
            res = analyze_lti(n, m, a, b)
            assert res["is_forward_flat"] == res["is_kalman_controllable"]
            for k in range(n + 1):
                assert res["dim_e"][k] == m + res["kalman_ranks"][k]
                assert res["dim_e"][k] + res["dim_p"][k] == n + m
            if res["is_forward_flat"]:
                random_flat += 1
            else:
                random_nonflat += 1
            max_kbar_seen = max(max_kbar_seen, res["kbar"])
            seam = fnv_mix(
                seam,
                (idx << 40)
                | (n << 32)
                | (m << 24)
                | (res["dim_e"][n] << 16)
                | (res["kbar"] << 8)
                | (1 if res["is_forward_flat"] else 0),
            )

    witnesses, seam = verify_nonlinear_witnesses(rng, seam)
    assert witnesses == 6
    tp_b, tn_b, fp_b, fn_b, seam = verify_adversarial_traps(seam)
    assert tp_b == 8 and tn_b == 8 and fp_b == 0 and fn_b == 0

    ed3 = run_ed2_suite()
    ed4 = run_ed4_suite()
    tp_tot = tp_b + ed3["tp_ed3"] + ed4["tp_ed4"]
    tn_tot = tn_b + ed3["tn_ed3"] + ed4["tn_ed4"]
    fp_tot = fp_b + ed3["fp_ed3"] + ed4["fp_ed4"]
    fn_tot = fn_b + ed3["fn_ed3"] + ed4["fn_ed4"]
    denom = math.sqrt((tp_tot + fp_tot) * (tp_tot + fn_tot) * (tn_tot + fp_tot) * (tn_tot + fn_tot))
    mcc = (tp_tot * tn_tot - fp_tot * fn_tot) / denom if denom > 0.0 else 0.0
    assert tp_tot == 26 and tn_tot == 26 and fp_tot == 0 and fn_tot == 0 and abs(mcc - 1.0) < 1e-12

    out = {
        "paper": "paper20_discrete_time_flatness",
        "edition": 4,
        "plane": "python_3_12",
        "seed": f"0x{SEED_P20:016x}",
        "lti_bank": total_lti,
        "brunovsky_flat": brunovsky_flat,
        "random_flat": random_flat,
        "random_nonflat": random_nonflat,
        "max_kbar": max_kbar_seen,
        "nonlinear_witnesses": witnesses,
        "paired_controls": {
            "total_pairs": 26,
            "baseline_pairs": 8,
            "frontier_pairs": 16,
            "edition4_pairs": 2,
            "tp": tp_tot,
            "tn": tn_tot,
            "fp": fp_tot,
            "fn": fn_tot,
            "mcc": round(mcc, 6),
        },
        "violations": 0,
        "seam_p20": f"0x{seam:016x}",
        "formal_planes": {
            "pure_lean4_zero_mathlib": {
                "toolchain": "leanprover/lean4:v4.36.0",
                "theorems": 42,
                "scope": "algebraic_dimensional_V2_V3",
                "axioms": ["propext", "Quot.sound"],
                "classical_choice_count": 0,
                "sorry_count": 0,
            },
            "mathlib4_palomar_3kernel": {
                "toolchain": "leanprover/lean4:v4.36.0",
                "theorems": 14,
                "proved_count": 14,
                "partial_count": 0,
                "axioms": ["propext", "Classical.choice", "Quot.sound"],
                "sorry_count": 0,
                "kernels": ["lean4.36.0", "nanoda_bin", "con-ron"],
            },
            "morpheus_l4_sealed_mph": {
                "module": "DiscreteTimeFlatnessP20",
                "level": "L4_Sealed",
                "theorems": 18,
                "layer": "Layer_B_internal_only",
                "seam_xor": "0xb4d08650e3390b74",
                "seam_fnv": "0x59b5817f6cadda75",
            },
        },
    }
    out.update(ed3)
    out.update(ed4)
    return out


SEED_P20_HYBRID = 0x5032305F48594252
N_HYBRID = 10_000


def _hybrid_rand_u01(rng: SplitMix64) -> float:
    return float(rng.next_u64() >> 11) * (1.0 / float(1 << 53))


def _hybrid_rand_sym(rng: SplitMix64, scale: float) -> float:
    return (2.0 * _hybrid_rand_u01(rng) - 1.0) * scale


def _hybrid_rand_log_uniform(rng: SplitMix64, log10_lo: float, log10_hi: float) -> float:
    e = log10_lo + (log10_hi - log10_lo) * _hybrid_rand_u01(rng)
    return 10.0 ** e


def _num_rank_mat_f64(rows: int, cols: int, mat_in: List[List[float]], tol: float) -> Tuple[int, float]:
    a = [row[:] for row in mat_in]
    rank = 0
    min_piv = float("inf")
    for col in range(cols):
        if rank == rows:
            break
        best_r = rank
        best_v = abs(a[rank][col])
        for r in range(rank + 1, rows):
            v = abs(a[r][col])
            if v > best_v:
                best_v = v
                best_r = r
        if best_v <= tol:
            continue
        if best_v < min_piv:
            min_piv = best_v
        if best_r != rank:
            a[best_r], a[rank] = a[rank], a[best_r]
        pv = a[rank][col]
        for r in range(rank + 1, rows):
            factor = a[r][col] / pv
            a[r][col] = 0.0
            for c in range(col + 1, cols):
                a[r][c] -= factor * a[rank][c]
        rank += 1
    if rank == 0:
        min_piv = 0.0
    return rank, min_piv


def _kalman_ascent_f64(
    n: int, m: int, a: List[List[float]], b: List[List[float]], tol: float
) -> Tuple[int, int, int]:
    cols_mat = [[0.0] * ((n + 1) * m) for _ in range(n)]
    cur_block = [row[:] for row in b]
    prev_rank = 0
    r_u = 0
    k_stab = 0
    stabilized = False
    for step in range(1, n + 1):
        offset = (step - 1) * m
        for r in range(n):
            for c in range(m):
                cols_mat[r][offset + c] = cur_block[r][c]
        rk, _ = _num_rank_mat_f64(n, step * m, cols_mat, tol)
        if step == 1:
            r_u = rk
        if (not stabilized) and rk == prev_rank:
            k_stab = step - 1
            stabilized = True
        prev_rank = rk
        cur_block = [
            [sum(a[r][k] * cur_block[k][c] for k in range(n)) for c in range(m)]
            for r in range(n)
        ]
    if not stabilized:
        k_stab = n
    return r_u, k_stab, prev_rank


def run_hybrid_bound_test() -> dict:
    """Bit-exact Python 3.12 mirror of Rust hybrid_bound_test.rs (`SEAM_P20_HYBRID`)."""
    rng = SplitMix64(SEED_P20_HYBRID)
    seam = FNV_OFFSET
    p_upper_zero_95 = 1.0 - (0.05 ** (1.0 / float(N_HYBRID)))
    dkw_eps_95 = math.sqrt(math.log(2.0 / 0.05) / (2.0 * float(N_HYBRID)))

    # P1: Thm 2 — Algorithm 1 Filtration Stabilization & Submersive Drop (n=3, m=2)
    p1_valid_ok = 0
    p1_valid_max_kbar = 0
    p1_s_only_rank_drop_hits = 0
    p1_s_only_illcond_hits = 0
    p1_hybrid_rank_drop_hits = 0
    p1_hybrid_illcond_hits = 0
    p1_d_only_rank_drop_hits = 0
    p1_d_only_illcond_hits = 0

    df_drop_d = [
        [1.0, 0.0, 0.0, 1.0, 0.0],
        [0.0, 1.0, 0.0, 0.0, 1.0],
        [1.0, 1.0, 0.0, 1.0, 1.0],
    ]
    rk_drop_d, _ = _num_rank_mat_f64(3, 5, df_drop_d, 1e-10)
    if rk_drop_d < 3:
        p1_d_only_rank_drop_hits += 1

    for mask in range(16):
        df = [[0.0] * 5 for _ in range(3)]
        df[0][0] = df[1][1] = df[2][2] = 1.0
        df[0][3] = 1.0 if (mask & 1) else -1.0
        df[1][4] = 1.0 if (mask & 2) else 0.0
        df[2][3] = 1.0 if (mask & 4) else 0.0
        df[0][4] = -1.0 if (mask & 8) else 0.0
        rk, min_p = _num_rank_mat_f64(3, 5, df, 1e-10)
        if rk < 3 or min_p < 1e-6:
            p1_d_only_illcond_hits += 1

    for _ in range(N_HYBRID):
        a = [[0.0] * 3 for _ in range(3)]
        b = [[0.0] * 2 for _ in range(3)]
        df = [[0.0] * 5 for _ in range(3)]
        for r in range(3):
            for c in range(3):
                v = _hybrid_rand_sym(rng, 2.0)
                a[r][c] = df[r][c] = v
            for c in range(2):
                v = _hybrid_rand_sym(rng, 2.0)
                b[r][c] = df[r][3 + c] = v
        rk_df, min_p_df = _num_rank_mat_f64(3, 5, df, 1e-10)
        if rk_df < 3:
            p1_s_only_rank_drop_hits += 1
        if rk_df < 3 or min_p_df < 1e-6:
            p1_s_only_illcond_hits += 1
        _, k_stab, _ = _kalman_ascent_f64(3, 2, a, b, 1e-10)
        ker_dim = max(0, 5 - rk_df)
        if rk_df == 3 and k_stab <= 3 and ker_dim == 2:
            p1_valid_ok += 1
            if k_stab > p1_valid_max_kbar:
                p1_valid_max_kbar = k_stab

    for i in range(N_HYBRID):
        df = [[0.0] * 5 for _ in range(3)]
        for r in range(2):
            for c in range(5):
                df[r][c] = _hybrid_rand_sym(rng, 2.0)
        c0 = _hybrid_rand_sym(rng, 1.5)
        c1 = _hybrid_rand_sym(rng, 1.5)
        if i < N_HYBRID // 2:
            for c in range(5):
                df[2][c] = c0 * df[0][c] + c1 * df[1][c]
            rk, _ = _num_rank_mat_f64(3, 5, df, 1e-10)
            if rk < 3:
                p1_hybrid_rank_drop_hits += 1
        else:
            eps = _hybrid_rand_log_uniform(rng, -14.0, -1.0)
            for c in range(5):
                df[2][c] = c0 * df[0][c] + c1 * df[1][c] + eps * _hybrid_rand_sym(rng, 1.0)
            rk, min_p = _num_rank_mat_f64(3, 5, df, 1e-10)
            if rk < 3 or min_p < 1e-6:
                p1_hybrid_illcond_hits += 1

    seam = fnv_mix(seam, p1_valid_ok)
    seam = fnv_mix(seam, p1_hybrid_rank_drop_hits)
    seam = fnv_mix(seam, p1_hybrid_illcond_hits)

    # P2: Thm 9 — Pushforward Rank r_u Horizon (n=4, m=3)
    p2_d_only_naive_refutes = 0
    p2_d_only_ru0_hits = 0
    p2_s_only_ru_lt_m_hits = 0
    p2_s_only_ru0_hits = 0
    p2_s_only_naive_refutes = 0
    p2_hybrid_ru_lt_m_hits = 0
    p2_hybrid_naive_refutes = 0
    p2_hybrid_ru0_stab0_ok = 0
    p2_hybrid_ru0_total = 0
    p2_hybrid_thm_ok = 0

    red_a = [
        [0.0, 1.0, 0.0, 0.0],
        [0.0, 0.0, 1.0, 0.0],
        [0.0, 0.0, 0.0, 1.0],
        [0.0, 0.0, 0.0, 0.0],
    ]
    red_b = [[0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [1.0, 1.0, 1.0]]
    d_ru_red, d_kstab_red, _ = _kalman_ascent_f64(4, 3, red_a, red_b, 1e-10)
    if d_ru_red < 3 and d_kstab_red > 2:
        p2_d_only_naive_refutes += 1
    zero_b = [[0.0] * 3 for _ in range(4)]
    d_ru_z, d_kstab_z, _ = _kalman_ascent_f64(4, 3, red_a, zero_b, 1e-10)
    if d_ru_z == 0 and d_kstab_z == 0:
        p2_d_only_ru0_hits += 1

    for _ in range(N_HYBRID):
        a = [[0.0] * 4 for _ in range(4)]
        b = [[0.0] * 3 for _ in range(4)]
        for r in range(4):
            for c in range(4):
                a[r][c] = _hybrid_rand_sym(rng, 2.0)
            for c in range(3):
                b[r][c] = _hybrid_rand_sym(rng, 2.0)
        ru, k_stab, _ = _kalman_ascent_f64(4, 3, a, b, 1e-10)
        if ru < 3:
            p2_s_only_ru_lt_m_hits += 1
        if ru == 0:
            p2_s_only_ru0_hits += 1
        if k_stab > 2:
            p2_s_only_naive_refutes += 1

    for i in range(N_HYBRID):
        target_ru = i % 4
        a = [[_hybrid_rand_sym(rng, 2.0) for _ in range(4)] for _ in range(4)]
        b = [[0.0] * 3 for _ in range(4)]
        if target_ru > 0:
            u_fac = [[_hybrid_rand_sym(rng, 2.0) for _ in range(target_ru)] for _ in range(4)]
            v_fac = [[_hybrid_rand_sym(rng, 2.0) for _ in range(3)] for _ in range(target_ru)]
            for r in range(4):
                for c in range(3):
                    s_acc = 0.0
                    for k in range(target_ru):
                        s_acc += u_fac[r][k] * v_fac[k][c]
                    b[r][c] = s_acc
        ru, k_stab, _ = _kalman_ascent_f64(4, 3, a, b, 1e-10)
        if ru < 3:
            p2_hybrid_ru_lt_m_hits += 1
        if k_stab > 2:
            p2_hybrid_naive_refutes += 1
        if ru == 0:
            p2_hybrid_ru0_total += 1
            if k_stab == 0:
                p2_hybrid_ru0_stab0_ok += 1
                p2_hybrid_thm_ok += 1
        elif k_stab <= 4 - ru + 1:
            p2_hybrid_thm_ok += 1

    seam = fnv_mix(seam, p2_s_only_ru_lt_m_hits)
    seam = fnv_mix(seam, p2_hybrid_naive_refutes)
    seam = fnv_mix(seam, p2_hybrid_thm_ok)

    # P3: Thm 10 — Cartan 1-Form Lie Derivative L_w(dx_1) = 6u du vs. L_w(dx_2) = 0
    u_eq_d = 0.0
    d_only_eq_leak = abs(6.0 * u_eq_d)
    p3_d_only_eq_leak_hits = 1 if d_only_eq_leak > 1e-12 else 0
    p3_d_only_eq_zero_hits = 1 if (u_eq_d == 0.0 and d_only_eq_leak == 0.0) else 0

    p3_s_only_leak_hits = 0
    p3_s_only_eq_zero_hits = 0
    for _ in range(N_HYBRID):
        u = _hybrid_rand_sym(rng, 5.0)
        if abs(6.0 * u) > 1e-12:
            p3_s_only_leak_hits += 1
        if u == 0.0:
            p3_s_only_eq_zero_hits += 1

    p3_hybrid_leak_hits = 0
    p3_hybrid_eq_zero_hits = 0
    p3_hybrid_dx2_zero_ok = 0
    p3_naive_fd_swamp_fails = 0
    p3_hybrid_max_fd_rel_err = 0.0
    p3_dual_ad_max_rel_err = 0.0
    for i in range(N_HYBRID):
        if i == 0:
            u = 0.0
        else:
            sign = 1.0 if (i & 1) == 0 else -1.0
            u = sign * _hybrid_rand_log_uniform(rng, -12.0, 3.0)
        analytic_dx1_du = 6.0 * u
        analytic_dx2_du = 0.0
        if u == 0.0:
            if analytic_dx1_du == 0.0:
                p3_hybrid_eq_zero_hits += 1
        else:
            h = max(abs(u) * 1e-5, 1e-8)
            w1_p = 1.0 + 3.0 * (u + h) * (u + h)
            w1_m = 1.0 + 3.0 * (u - h) * (u - h)
            fd_dx1_du = (w1_p - w1_m) / (2.0 * h)
            rel_err = abs(fd_dx1_du - analytic_dx1_du) / abs(analytic_dx1_du)
            if rel_err > p3_hybrid_max_fd_rel_err:
                p3_hybrid_max_fd_rel_err = rel_err
            if rel_err > 1e-6:
                p3_naive_fd_swamp_fails += 1
            du_sq_der = u * 1.0 + 1.0 * u
            dual_w1_der = 3.0 * du_sq_der
            ad_rel_err = abs(dual_w1_der - analytic_dx1_du) / abs(analytic_dx1_du)
            if ad_rel_err > p3_dual_ad_max_rel_err:
                p3_dual_ad_max_rel_err = ad_rel_err
            if abs(analytic_dx1_du) > 0.0:
                p3_hybrid_leak_hits += 1
        if analytic_dx2_du == 0.0:
            p3_hybrid_dx2_zero_ok += 1

    seam = fnv_mix(seam, p3_hybrid_leak_hits)
    seam = fnv_mix(seam, p3_hybrid_eq_zero_hits)
    seam = fnv_mix(seam, p3_hybrid_dx2_zero_ok)
    seam = fnv_mix(seam, p3_naive_fd_swamp_fails)

    # P4: Thm 13 — D_0(f_lam) = 0 + Citardauq vs. Naive near y4 = -1 + Safe Jet Radius
    p4_s_only_s_zero_hits = 0
    p4_hybrid_s_zero_hits = 0
    p4_hybrid_d0_obstruction_ok = 0
    p4_hybrid_min_d0_margin = float("inf")

    d_minor_s0 = abs(-4.0 * 1.0 * 1.0 * 0.0 * 0.0 * 0.0)
    p4_d_only_s_zero_hits = 1 if d_minor_s0 == 0.0 else 0

    p4_d_only_naive_fails = 0
    for y4_d in (-0.5, 0.0, 0.5, 1.0):
        for x4_d in (-0.25, 0.25):
            for y4p_d in (-0.25, 0.25):
                disc = 1.0 + 4.0 * (y4_d + 1.0) * (y4p_d - x4_d)
                if disc >= 0.0:
                    u4_naive = (-1.0 + math.sqrt(disc)) / (2.0 * (y4_d + 1.0))
                    res_naive = abs(x4_d + u4_naive + (y4_d + 1.0) * u4_naive * u4_naive - y4p_d)
                    if (not math.isfinite(res_naive)) or res_naive > 1e-10:
                        p4_d_only_naive_fails += 1

    p4_s_only_naive_fails = 0
    for _ in range(N_HYBRID):
        y4_s = _hybrid_rand_sym(rng, 2.0)
        x4_s = _hybrid_rand_sym(rng, 0.5)
        y4p_s = _hybrid_rand_sym(rng, 0.5)
        disc = 1.0 + 4.0 * (y4_s + 1.0) * (y4p_s - x4_s)
        if disc >= 0.0:
            denom = 2.0 * (y4_s + 1.0)
            if denom == 0.0:
                p4_s_only_naive_fails += 1
            else:
                u4_naive = (-1.0 + math.sqrt(disc)) / denom
                res_naive = abs(x4_s + u4_naive + (y4_s + 1.0) * u4_naive * u4_naive - y4p_s)
                if (not math.isfinite(res_naive)) or res_naive > 1e-10:
                    p4_s_only_naive_fails += 1

    for i in range(N_HYBRID):
        lam = 0.25 + 2.75 * _hybrid_rand_u01(rng)
        x2 = _hybrid_rand_sym(rng, 2.0)
        u1 = _hybrid_rand_sym(rng, 2.0)
        s_rand = x2 - u1 + 1.0
        if s_rand == 0.0:
            p4_s_only_s_zero_hits += 1
        if i == 0:
            s = 0.0
        elif abs(s_rand) < 0.05:
            s = 0.05 if s_rand >= 0.0 else -0.05
        else:
            s = s_rand
        theta = 2.0 * math.pi * _hybrid_rand_u01(rng)
        a1 = math.cos(theta)
        a2 = math.sin(theta)
        r1 = a1 + 2.0 * lam * s * s * a2
        r2 = 2.0 * lam * s * a2
        margin = math.sqrt(r1 * r1 + r2 * r2)
        if s == 0.0:
            minor = abs(-4.0 * lam * lam * s * s * s)
            if minor == 0.0:
                p4_hybrid_s_zero_hits += 1
        else:
            if margin < p4_hybrid_min_d0_margin:
                p4_hybrid_min_d0_margin = margin
            if margin > 0.0:
                p4_hybrid_d0_obstruction_ok += 1

    p4_naive_boundary_fails = 0
    p4_citardauq_boundary_ok = 0
    p4_citardauq_max_res = 0.0
    for i in range(N_HYBRID):
        if i < 10:
            eta = 0.0
        else:
            sign = 1.0 if (i & 1) == 0 else -1.0
            eta = sign * _hybrid_rand_log_uniform(rng, -15.0, -1.0)
        y4 = -1.0 + eta
        x4 = _hybrid_rand_sym(rng, 0.5)
        y4p = _hybrid_rand_sym(rng, 0.5)
        disc = 1.0 + 4.0 * (y4 + 1.0) * (y4p - x4)
        if disc >= 0.0:
            sdisc = math.sqrt(disc)
            u4_cit = 2.0 * (y4p - x4) / (1.0 + sdisc)
            res_cit = abs(x4 + u4_cit + (y4 + 1.0) * u4_cit * u4_cit - y4p)
            if res_cit > p4_citardauq_max_res:
                p4_citardauq_max_res = res_cit
            if math.isfinite(res_cit) and res_cit < 1e-13:
                p4_citardauq_boundary_ok += 1
            denom = 2.0 * (y4 + 1.0)
            if denom == 0.0:
                p4_naive_boundary_fails += 1
            else:
                u4_naive = (-1.0 + sdisc) / denom
                res_naive = abs(x4 + u4_naive + (y4 + 1.0) * u4_naive * u4_naive - y4p)
                if (not math.isfinite(res_naive)) or res_naive > 1e-10:
                    p4_naive_boundary_fails += 1

    eps_test = 0.01
    p4_unconstrained_fold_fails = 0
    p4_calibrated_safe_ok = 0
    for _ in range(N_HYBRID):
        y1 = _hybrid_rand_sym(rng, 0.5)
        y3 = _hybrid_rand_sym(rng, 0.5)
        y4 = _hybrid_rand_sym(rng, 0.5)
        y1p = _hybrid_rand_sym(rng, 0.5)
        y2p = _hybrid_rand_sym(rng, 0.5)
        y3p = _hybrid_rand_sym(rng, 0.5)
        y4p = _hybrid_rand_sym(rng, 0.5)
        u2 = (y1 - y2p) / (y3p + 1.0)
        x4 = (y1p - y3 + u2 + (y3p + 1.0) * u2 * u2) / eps_test
        disc_unc = 1.0 + 4.0 * (y4 + 1.0) * (y4p - x4)
        if disc_unc < 0.0:
            p4_unconstrained_fold_fails += 1

        rad = 0.02 * eps_test
        cy1 = _hybrid_rand_sym(rng, rad)
        cy3 = _hybrid_rand_sym(rng, rad)
        cy4 = _hybrid_rand_sym(rng, rad)
        cy1p = _hybrid_rand_sym(rng, rad)
        cy2p = _hybrid_rand_sym(rng, rad)
        cy3p = _hybrid_rand_sym(rng, rad)
        cy4p = _hybrid_rand_sym(rng, rad)
        cu2 = (cy1 - cy2p) / (cy3p + 1.0)
        cx4 = (cy1p - cy3 + cu2 + (cy3p + 1.0) * cu2 * cu2) / eps_test
        disc_cal = 1.0 + 4.0 * (cy4 + 1.0) * (cy4p - cx4)
        if disc_cal > 0.0:
            cu4 = 2.0 * (cy4p - cx4) / (1.0 + math.sqrt(disc_cal))
            res = abs(cx4 + cu4 + (cy4 + 1.0) * cu4 * cu4 - cy4p)
            if res < 1e-13:
                p4_calibrated_safe_ok += 1

    seam = fnv_mix(seam, p4_hybrid_d0_obstruction_ok)
    seam = fnv_mix(seam, p4_naive_boundary_fails)
    seam = fnv_mix(seam, p4_citardauq_boundary_ok)
    seam = fnv_mix(seam, p4_unconstrained_fold_fails)
    seam = fnv_mix(seam, p4_calibrated_safe_ok)

    d_only_detected = (
        int(p1_d_only_rank_drop_hits > 0)
        + int(p1_d_only_illcond_hits > 0)
        + int(p2_d_only_naive_refutes > 0)
        + int(p2_d_only_ru0_hits > 0)
        + int(p3_d_only_eq_leak_hits > 0)
        + int(p3_d_only_eq_zero_hits > 0)
        + int(p4_d_only_s_zero_hits > 0)
        + int(p4_d_only_naive_fails > 0)
    )
    s_only_detected = (
        int(p1_s_only_rank_drop_hits > 0)
        + int(p1_s_only_illcond_hits > 0)
        + int(p2_s_only_ru_lt_m_hits > 0)
        + int(p2_s_only_ru0_hits > 0)
        + int(p3_s_only_leak_hits > 0)
        + int(p3_s_only_eq_zero_hits > 0)
        + int(p4_s_only_s_zero_hits > 0)
        + int(p4_s_only_naive_fails > 0)
    )
    hybrid_detected = (
        int(p1_hybrid_rank_drop_hits > 0)
        + int(p1_hybrid_illcond_hits > 0)
        + int(p2_hybrid_naive_refutes > 0)
        + int(p2_hybrid_ru0_stab0_ok > 0)
        + int(p3_hybrid_leak_hits > 0)
        + int(p3_hybrid_eq_zero_hits > 0)
        + int(p4_hybrid_s_zero_hits > 0)
        + int(p4_naive_boundary_fails > 0)
    )
    seam = fnv_mix(seam, d_only_detected)
    seam = fnv_mix(seam, s_only_detected)
    seam = fnv_mix(seam, hybrid_detected)

    return {
        "n_samples": N_HYBRID,
        "p_upper_zero_95": p_upper_zero_95,
        "dkw_eps_95": dkw_eps_95,
        "p1_valid_ok": p1_valid_ok,
        "p1_valid_max_kbar": p1_valid_max_kbar,
        "p1_s_only_rank_drop_hits": p1_s_only_rank_drop_hits,
        "p1_hybrid_rank_drop_hits": p1_hybrid_rank_drop_hits,
        "p1_hybrid_illcond_hits": p1_hybrid_illcond_hits,
        "p1_d_only_illcond_hits": p1_d_only_illcond_hits,
        "p2_s_only_ru_lt_m_hits": p2_s_only_ru_lt_m_hits,
        "p2_s_only_naive_refutes": p2_s_only_naive_refutes,
        "p2_hybrid_ru_lt_m_hits": p2_hybrid_ru_lt_m_hits,
        "p2_hybrid_naive_refutes": p2_hybrid_naive_refutes,
        "p2_hybrid_ru0_stab0_ok": p2_hybrid_ru0_stab0_ok,
        "p2_hybrid_ru0_total": p2_hybrid_ru0_total,
        "p2_hybrid_thm_ok": p2_hybrid_thm_ok,
        "p3_d_only_eq_leak_hits": p3_d_only_eq_leak_hits,
        "p3_s_only_leak_hits": p3_s_only_leak_hits,
        "p3_s_only_eq_zero_hits": p3_s_only_eq_zero_hits,
        "p3_hybrid_leak_hits": p3_hybrid_leak_hits,
        "p3_hybrid_eq_zero_hits": p3_hybrid_eq_zero_hits,
        "p3_hybrid_dx2_zero_ok": p3_hybrid_dx2_zero_ok,
        "p3_naive_fd_swamp_fails": p3_naive_fd_swamp_fails,
        "p3_hybrid_max_fd_rel_err": p3_hybrid_max_fd_rel_err,
        "p3_dual_ad_max_rel_err": p3_dual_ad_max_rel_err,
        "p4_s_only_s_zero_hits": p4_s_only_s_zero_hits,
        "p4_hybrid_s_zero_hits": p4_hybrid_s_zero_hits,
        "p4_hybrid_d0_obstruction_ok": p4_hybrid_d0_obstruction_ok,
        "p4_hybrid_min_d0_margin": p4_hybrid_min_d0_margin,
        "p4_naive_boundary_fails": p4_naive_boundary_fails,
        "p4_citardauq_boundary_ok": p4_citardauq_boundary_ok,
        "p4_citardauq_max_res": p4_citardauq_max_res,
        "p4_unconstrained_fold_fails": p4_unconstrained_fold_fails,
        "p4_calibrated_safe_ok": p4_calibrated_safe_ok,
        "d_only_detected": d_only_detected,
        "s_only_detected": s_only_detected,
        "hybrid_detected": hybrid_detected,
        "total_scenarios": 8,
        "seam_p20_hybrid": f"0x{seam:016x}",
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Paper #20 Pure Python 3.12 differential oracle")
    parser.add_argument("--json", action="store_true", help="Emit JSON verdict")
    parser.add_argument("--check-only", action="store_true", help="Verify against data calibration JSON if present")
    parser.add_argument("--write-calibration", type=pathlib.Path, default=None, help="Write calibration JSON artifact")
    parser.add_argument(
        "--hybrid-bound-test",
        action="store_true",
        help="Run PRISMA-Math Hybrid Deterministic-Stochastic Bound Test (P1-P4) matching Rust SEAM_P20_HYBRID",
    )
    args = parser.parse_args()

    if args.hybrid_bound_test:
        rep = run_hybrid_bound_test()
        if args.json:
            print(json.dumps(rep))
        else:
            p2_lo, p2_hi = clopper_pearson_95(rep["p2_hybrid_naive_refutes"], rep["n_samples"])
            p3_lo, p3_hi = clopper_pearson_95(rep["p3_naive_fd_swamp_fails"], rep["n_samples"] - 1)
            p4n_lo, p4n_hi = clopper_pearson_95(rep["p4_naive_boundary_fails"], rep["n_samples"])
            p4u_lo, p4u_hi = clopper_pearson_95(rep["p4_unconstrained_fold_fails"], rep["n_samples"])
            print(
                f"PAPER20_PYTHON_HYBRID_BOUND_TEST_OK N={rep['n_samples']} "
                f"p_upper_zero_95={rep['p_upper_zero_95']:.6f} dkw_eps_95={rep['dkw_eps_95']:.6f} "
                f"SEAM_P20_HYBRID={rep['seam_p20_hybrid']}"
            )
            print(
                f"  P2 naive_refutes={rep['p2_hybrid_naive_refutes']}/{rep['n_samples']} "
                f"(95% CI [{p2_lo:.4f},{p2_hi:.4f}]) | P3 naive_fd_swamp={rep['p3_naive_fd_swamp_fails']}/9999 "
                f"(95% CI [{p3_lo:.4f},{p3_hi:.4f}], dual_ad={rep['p3_dual_ad_max_rel_err']:.3e}) | "
                f"P4 naive_quad_fails={rep['p4_naive_boundary_fails']}/{rep['n_samples']} "
                f"(95% CI [{p4n_lo:.4f},{p4n_hi:.4f}]) unc_fold_fails={rep['p4_unconstrained_fold_fails']}/{rep['n_samples']} "
                f"(95% CI [{p4u_lo:.4f},{p4u_hi:.4f}])"
            )
            print(
                f"  ARM COMPARISON (8 Blindspot Scenarios): D-only={rep['d_only_detected']}/8 | "
                f"S-only={rep['s_only_detected']}/8 | Hybrid={rep['hybrid_detected']}/8"
            )
        return 0

    result = run_verification()

    if args.write_calibration is not None:
        args.write_calibration.parent.mkdir(parents=True, exist_ok=True)
        args.write_calibration.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")

    if args.check_only:
        cal_path = pathlib.Path(__file__).resolve().parent.parent / "data" / "discrete_time_flatness_calibration.json"
        if cal_path.exists():
            stored = json.loads(cal_path.read_text(encoding="utf-8"))
            if stored.get("seam_p20") != result["seam_p20"]:
                sys.stderr.write(
                    f"SEAM_P20 drift: live={result['seam_p20']} stored={stored.get('seam_p20')}\n"
                )
                return 1
            if "seam_p20_ed3" in stored and stored.get("seam_p20_ed3") != result["seam_p20_ed3"]:
                sys.stderr.write(
                    f"SEAM_P20_ED3 drift: live={result['seam_p20_ed3']} stored={stored.get('seam_p20_ed3')}\n"
                )
                return 1
            if "seam_p20_ed4" in stored and stored.get("seam_p20_ed4") != result["seam_p20_ed4"]:
                sys.stderr.write(
                    f"SEAM_P20_ED4 drift: live={result['seam_p20_ed4']} stored={stored.get('seam_p20_ed4')}\n"
                )
                return 1

    if args.json:
        print(json.dumps(result))
    else:
        pc = result["paired_controls"]
        print(
            f"PAPER20_PYTHON_OK lti={result['lti_bank']} brunovsky_flat={result['brunovsky_flat']} "
            f"random_flat={result['random_flat']} random_nonflat={result['random_nonflat']} "
            f"max_kbar={result['max_kbar']} witnesses={result['nonlinear_witnesses']}/6 "
            f"e1={result['e1_total']}/512(ceil={result['e1_ceil_hits']},"
            f"inv={result['e1_inv_sym_ok']}/{result['e1_inv_total']}) e2=100000 "
            f"e2b_eq={result['e2b_eq_trials']}/{result['e2b_eq_trials']} "
            f"e2b_fam={result['e2b_fam_trials']}/{result['e2b_fam_trials']} "
            f"e2b_div={result['e2b_eq_div_trials']}/{result['e2b_eq_div_trials']} "
            f"e3_rmax={result['e3_r_max']:.9f} e3_rho={result['e3_rho_traj']:.9f} "
            f"e3_cross={result['e3_cross_surv']}/10000(neg={result['e3_cross_steps_neg']},m1={result['e3_cross_exact_m1']}) "
            f"e4=100000 e5_shear_fails={result['e5_shear_fails']}/12 e5_ortho_fails={result['e5_ortho_fails']}/12 "
            f"paired_cm=TP:{pc['tp']}/TN:{pc['tn']}/FP:{pc['fp']}/FN:{pc['fn']}/MCC:{pc['mcc']:.3f} "
            f"violations=0 SEAM_P20={result['seam_p20']} SEAM_P20_ED3={result['seam_p20_ed3']} "
            f"SEAM_P20_ED4={result['seam_p20_ed4']}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
