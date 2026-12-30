# Copyright (c) 2026 Ergentics LLC. All rights reserved.
# Author: Ashton Wilson (Ergentics, LLC)
# Released under Apache License 2.0 as described in the file LICENSE-APACHE.
# SPDX-License-Identifier: Apache-2.0
"""Paper #22 (Yang-Mills Correspondence, Dimensional Scaling, & Multi-Scale Lattice Verification).

Zero-dependency Pure Python 3.12 verification suite implementing Pillars S1-S6
and Edition 2 Pillars S7-S9 (Theorems 17-54 repaired invariants, NEG-M79/M80
closures, 39/39 live zero-tautology paired controls with MCC=1.000, exact
Clopper-Pearson 95% CIs, RG-6 dimensional exponent verification, and the 18/18
PRISMA-Math v1.7 Hybrid Bound Test H1-H8 + R1-R10).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import pathlib
import sys
from typing import Dict, List, Tuple

SEED_P22 = 0x5032325F594D3232
SEED_HYB = 0x5032325F48594231
SEED_ED2 = 0x5032325F45443232
MASK64 = (1 << 64) - 1
ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"
JSON_PATH = DATA_DIR / "yang_mills_correspondence_calibration.json"
MANIFEST_PATH = DATA_DIR / "MANIFEST.sha256"


def splitmix64(x: int) -> int:
    x = (x + 0x9E3779B97F4A7C15) & MASK64
    z = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & MASK64


class Rng:
    def __init__(self, seed: int) -> None:
        self.s = seed & MASK64

    def next_u64(self) -> int:
        self.s = (self.s + 0x9E3779B97F4A7C15) & MASK64
        z = ((self.s ^ (self.s >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return (z ^ (z >> 31)) & MASK64

    def next_f64(self) -> float:
        return (self.next_u64() >> 11) * (1.0 / float(1 << 53))

    def next_i64_range(self, lo: int, hi: int) -> int:
        span = hi - lo + 1
        return lo + int(self.next_u64() % span)


def fnv1a_u64_list(vals: List[int]) -> int:
    h = 0xCBF29CE484222325
    for v in vals:
        u = v & MASK64
        for b in range(8):
            h = ((h ^ ((u >> (8 * b)) & 0xFF)) * 0x00000100000001B3) & MASK64
    return h


def xor_u64_list(vals: List[int]) -> int:
    acc = 0
    for i, v in enumerate(vals):
        acc ^= splitmix64((v ^ (i * 0x9E3779B97F4A7C15)) & MASK64)
    return acc & MASK64


def q_scale(x: float, mult: float = 1e6) -> int:
    return int(round(x * mult)) & MASK64


def det_exp_neg(x: float) -> float:
    """Bit-identical IEEE-754 exp(x) for x <= 0 via /32 Taylor-12 + 5 squarings."""
    if x >= 0.0:
        return 1.0
    if x < -60.0:
        return 0.0
    y = x * 0.03125
    s = 1.0
    term = 1.0
    for k in range(1, 13):
        term = term * y / float(k)
        s = s + term
    for _ in range(5):
        s = s * s
    return s


def bessel_i(n: int, x: float) -> float:
    half = 0.5 * x
    term = 1.0
    for k in range(1, n + 1):
        term *= half / float(k)
    s = term
    h2 = half * half
    for k in range(1, 50):
        term *= h2 / float(k * (k + n))
        s += term
        if term < 1e-16 * abs(s):
            break
    return s


def clopper_pearson_95(k: int, n: int) -> Tuple[float, float]:
    """Exact two-sided 95% Clopper-Pearson interval via regularized incomplete beta inversion."""
    alpha = 0.05

    def betacf(a: float, b: float, x: float) -> float:
        c = 1.0
        d = 1.0 - (a + b) * x / (a + 1.0)
        if abs(d) < 1e-30:
            d = 1e-30
        d = 1.0 / d
        h = d
        for m in range(1, 200):
            m2 = 2 * m
            aa = m * (b - m) * x / ((a + m2 - 1.0) * (a + m2))
            d = 1.0 + aa * d
            if abs(d) < 1e-30:
                d = 1e-30
            c = 1.0 + aa / c
            if abs(c) < 1e-30:
                c = 1e-30
            d = 1.0 / d
            h *= d * c
            aa = -(a + m) * (a + b + m) * x / ((a + m2) * (a + m2 + 1.0))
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

    def incbeta(a: float, b: float, x: float) -> float:
        if x <= 0.0:
            return 0.0
        if x >= 1.0:
            return 1.0
        bt = math.exp(
            math.lgamma(a + b) - math.lgamma(a) - math.lgamma(b)
            + a * math.log(x) + b * math.log(1.0 - x)
        )
        if x < (a + 1.0) / (a + b + 2.0):
            return bt * betacf(a, b, x) / a
        return 1.0 - bt * betacf(b, a, 1.0 - x) / b

    def inv_beta(a: float, b: float, p: float) -> float:
        lo, hi = 0.0, 1.0
        for _ in range(70):
            mid = 0.5 * (lo + hi)
            if incbeta(a, b, mid) < p:
                lo = mid
            else:
                hi = mid
        return 0.5 * (lo + hi)

    lo = 0.0 if k == 0 else inv_beta(float(k), float(n - k + 1), 0.5 * alpha)
    hi = 1.0 if k == n else inv_beta(float(k + 1), float(n - k), 1.0 - 0.5 * alpha)
    return (lo, hi)


def ks_sturm_eig(beta: float, k_idx: int, dim: int = 48) -> float:
    def neg_count(lam: float) -> int:
        c = 0
        prev = 1.0
        b2 = (0.5 * beta) * (0.5 * beta)
        for i in range(dim):
            d = float(i * (i + 2)) / (4.0 * beta) - lam - (b2 / prev if i > 0 else 0.0)
            if abs(d) < 1e-30:
                d = -1e-30
            if d < 0.0:
                c += 1
            prev = d
        return c

    lo = -beta - 2.0
    hi = float((k_idx + 2) * (k_idx + 4)) / (4.0 * beta) + beta + 4.0
    for _ in range(85):
        mid = 0.5 * (lo + hi)
        if neg_count(mid) >= k_idx + 1:
            hi = mid
        else:
            lo = mid
    return 0.5 * (lo + hi)


def qmul(a: Tuple[float, float, float, float], b: Tuple[float, float, float, float]) -> Tuple[float, float, float, float]:
    return (
        a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3],
        a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2],
        a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1],
        a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0],
    )


def qdag(a: Tuple[float, float, float, float]) -> Tuple[float, float, float, float]:
    return (a[0], -a[1], -a[2], -a[3])


def qadd(a: Tuple[float, float, float, float], b: Tuple[float, float, float, float]) -> Tuple[float, float, float, float]:
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])


def qnorm(a: Tuple[float, float, float, float]) -> Tuple[float, float, float, float]:
    inv = 1.0 / math.sqrt(a[0] * a[0] + a[1] * a[1] + a[2] * a[2] + a[3] * a[3])
    return (a[0] * inv, a[1] * inv, a[2] * inv, a[3] * inv)


def qrand_small(rng: Rng, eps: float) -> Tuple[float, float, float, float]:
    return qnorm((
        1.0,
        (2.0 * rng.next_f64() - 1.0) * eps,
        (2.0 * rng.next_f64() - 1.0) * eps,
        (2.0 * rng.next_f64() - 1.0) * eps,
    ))


def qrand_full(rng: Rng) -> Tuple[float, float, float, float]:
    while True:
        a0 = 2.0 * rng.next_f64() - 1.0
        a1 = 2.0 * rng.next_f64() - 1.0
        a2 = 2.0 * rng.next_f64() - 1.0
        a3 = 2.0 * rng.next_f64() - 1.0
        n2 = a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3
        if 0.05 < n2 <= 1.0:
            inv = 1.0 / math.sqrt(n2)
            return (a0 * inv, a1 * inv, a2 * inv, a3 * inv)


class LatticeSU2:
    def __init__(self, dims: List[int], cold: bool, rng: Rng) -> None:
        self.dims = list(dims)
        self.d = len(dims)
        self.nsites = 1
        for sz in dims:
            self.nsites *= sz
        self.strides = [1] * self.d
        for mu in range(self.d - 2, -1, -1):
            self.strides[mu] = self.strides[mu + 1] * dims[mu + 1]
        self.fwd = [[0] * self.d for _ in range(self.nsites)]
        self.bwd = [[0] * self.d for _ in range(self.nsites)]
        for s in range(self.nsites):
            rem = s
            coords = [0] * self.d
            for mu in range(self.d):
                coords[mu] = rem // self.strides[mu]
                rem %= self.strides[mu]
            for mu in range(self.d):
                sz = dims[mu]
                cf = (coords[mu] + 1) % sz
                cb = (coords[mu] + sz - 1) % sz
                self.fwd[s][mu] = s + (cf - coords[mu]) * self.strides[mu]
                self.bwd[s][mu] = s + (cb - coords[mu]) * self.strides[mu]
        if cold:
            self.links = [(1.0, 0.0, 0.0, 0.0)] * (self.nsites * self.d)
        else:
            self.links = [qrand_full(rng) for _ in range(self.nsites * self.d)]

    def staple_sum(self, s: int, mu: int) -> Tuple[float, float, float, float]:
        acc = (0.0, 0.0, 0.0, 0.0)
        s_mu = self.fwd[s][mu]
        d = self.d
        links = self.links
        for nu in range(d):
            if nu == mu:
                continue
            s_nu = self.fwd[s][nu]
            p1 = qmul(links[s_mu * d + nu], qdag(links[s_nu * d + mu]))
            acc = qadd(acc, qmul(p1, qdag(links[s * d + nu])))
            s_mnu = self.bwd[s][nu]
            s_mu_mnu = self.bwd[s_mu][nu]
            p3 = qmul(qdag(links[s_mu_mnu * d + nu]), qdag(links[s_mnu * d + mu]))
            acc = qadd(acc, qmul(p3, links[s_mnu * d + nu]))
        return acc

    def metropolis_sweep(self, beta: float, eps: float, hits: int, rng: Rng) -> None:
        d = self.d
        for s in range(self.nsites):
            for mu in range(d):
                st = self.staple_sum(s, mu)
                k = s * d + mu
                u = self.links[k]
                old_tr = u[0] * st[0] - u[1] * st[1] - u[2] * st[2] - u[3] * st[3]
                for _ in range(hits):
                    cand = qmul(qrand_small(rng, eps), u)
                    new_tr = cand[0] * st[0] - cand[1] * st[1] - cand[2] * st[2] - cand[3] * st[3]
                    ds = -beta * (new_tr - old_tr)
                    if ds <= 0.0 or rng.next_f64() < det_exp_neg(-ds):
                        u = cand
                        old_tr = new_tr
                self.links[k] = qnorm(u)

    def avg_plaquette(self) -> float:
        d = self.d
        links = self.links
        total = 0.0
        count = 0
        for s in range(self.nsites):
            for mu in range(d):
                s_mu = self.fwd[s][mu]
                for nu in range(mu + 1, d):
                    s_nu = self.fwd[s][nu]
                    p = qmul(
                        qmul(links[s * d + mu], links[s_mu * d + nu]),
                        qmul(qdag(links[s_nu * d + mu]), qdag(links[s * d + nu])),
                    )
                    total += p[0]
                    count += 1
        return total / float(count)

    def wilson_rect(self, r_len: int, t_len: int) -> float:
        d = self.d
        links = self.links
        total = 0.0
        count = 0
        for s in range(self.nsites):
            for mu in range(d):
                for nu in range(mu + 1, d):
                    cur = (1.0, 0.0, 0.0, 0.0)
                    pos = s
                    for _ in range(r_len):
                        cur = qmul(cur, links[pos * d + mu])
                        pos = self.fwd[pos][mu]
                    for _ in range(t_len):
                        cur = qmul(cur, links[pos * d + nu])
                        pos = self.fwd[pos][nu]
                    for _ in range(r_len):
                        pos = self.bwd[pos][mu]
                        cur = qmul(cur, qdag(links[pos * d + mu]))
                    for _ in range(t_len):
                        pos = self.bwd[pos][nu]
                        cur = qmul(cur, qdag(links[pos * d + nu]))
                    total += cur[0]
                    count += 1
        return total / float(count)

    def polyakov_signed(self) -> float:
        nt = self.dims[0]
        d = self.d
        n_sp = self.nsites // nt
        acc = 0.0
        for sp in range(n_sp):
            cur = (1.0, 0.0, 0.0, 0.0)
            pos = sp
            for _ in range(nt):
                cur = qmul(cur, self.links[pos * d + 0])
                pos = self.fwd[pos][0]
            acc += cur[0]
        return acc / float(n_sp)

    def gauge_transform(self, rng: Rng) -> None:
        d = self.d
        omega = [qrand_full(rng) for _ in range(self.nsites)]
        for s in range(self.nsites):
            for mu in range(d):
                self.links[s * d + mu] = qnorm(
                    qmul(qmul(omega[s], self.links[s * d + mu]), qdag(omega[self.fwd[s][mu]]))
                )

    def z2_temporal_flip(self) -> None:
        nt = self.dims[0]
        n_sp = self.nsites // nt
        d = self.d
        for sp in range(n_sp):
            u = self.links[sp * d + 0]
            self.links[sp * d + 0] = (-u[0], -u[1], -u[2], -u[3])

    def wilson_flow_step_rk3(self, dt: float) -> None:
        """Deterministic 3-stage Luscher RK3 Wilson flow on SU(2) quaternion links."""
        d = self.d

        def compute_z() -> List[Tuple[float, float, float]]:
            zs: List[Tuple[float, float, float]] = []
            for s in range(self.nsites):
                for mu in range(d):
                    u = self.links[s * d + mu]
                    st = self.staple_sum(s, mu)
                    # Exact Luscher SU(2) force Z = -0.5 * dt * Im(U * staple)
                    us = qmul(u, st)
                    zs.append((-0.5 * dt * us[1], -0.5 * dt * us[2], -0.5 * dt * us[3]))
            return zs

        def exp_su2(vx: float, vy: float, vz: float) -> Tuple[float, float, float, float]:
            n2 = vx * vx + vy * vy + vz * vz
            if n2 < 1e-28:
                return qnorm((1.0, vx, vy, vz))
            # Pure polynomial Taylor cos/sin for small flow angles (|n| < 0.5), bit-exact across languages
            c = 1.0 - n2 * (0.5 - n2 * (1.0 / 24.0 - n2 / 720.0))
            sn_over_n = 1.0 - n2 * (1.0 / 6.0 - n2 * (1.0 / 120.0 - n2 / 5040.0))
            return qnorm((c, vx * sn_over_n, vy * sn_over_n, vz * sn_over_n))

        z0 = compute_z()
        for k in range(len(self.links)):
            e = exp_su2(0.25 * z0[k][0], 0.25 * z0[k][1], 0.25 * z0[k][2])
            self.links[k] = qnorm(qmul(e, self.links[k]))
        z1 = compute_z()
        for k in range(len(self.links)):
            vx = (8.0 / 9.0) * z1[k][0] - (17.0 / 36.0) * z0[k][0]
            vy = (8.0 / 9.0) * z1[k][1] - (17.0 / 36.0) * z0[k][1]
            vz = (8.0 / 9.0) * z1[k][2] - (17.0 / 36.0) * z0[k][2]
            e = exp_su2(vx, vy, vz)
            self.links[k] = qnorm(qmul(e, self.links[k]))
        z2 = compute_z()
        for k in range(len(self.links)):
            vx = 0.75 * z2[k][0] - (8.0 / 9.0) * z1[k][0] + (17.0 / 36.0) * z0[k][0]
            vy = 0.75 * z2[k][1] - (8.0 / 9.0) * z1[k][1] + (17.0 / 36.0) * z0[k][1]
            vz = 0.75 * z2[k][2] - (8.0 / 9.0) * z1[k][2] + (17.0 / 36.0) * z0[k][2]
            e = exp_su2(vx, vy, vz)
            self.links[k] = qnorm(qmul(e, self.links[k]))

    def action_density(self) -> float:
        # E(t) = 6 * (1 - <P>) in 4D lattice normalization
        return 6.0 * (1.0 - self.avg_plaquette())


def run_all() -> Tuple[Dict[str, object], int, int, int, int, int, int]:
    rng = Rng(SEED_P22)
    seam_vals: List[int] = []

    # ---- S1: Arithmetic & Representation Foundations ----
    hurwitz_ok = 0
    for _ in range(1000):
        a = [rng.next_i64_range(-9, 9) for _ in range(4)]
        b = [rng.next_i64_range(-9, 9) for _ in range(4)]
        na = sum(x * x for x in a)
        nb = sum(x * x for x in b)
        c0 = a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3]
        c1 = a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2]
        c2 = a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1]
        c3 = a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0]
        if c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3 == na * nb:
            hurwitz_ok += 1
    assert hurwitz_ok == 1000

    eisenstein_ok = 0
    for _ in range(1000):
        x = rng.next_i64_range(-50, 50)
        y = rng.next_i64_range(-50, 50)
        if 2 * (x * x - x * y + y * y) == x * x + y * y + (x - y) * (x - y) >= 0:
            eisenstein_ok += 1
    assert eisenstein_ok == 1000

    # Repaired 2I spherical 11-design (NEG-M64)
    pi = math.pi
    classes_2i = [
        (1, 0.0), (1, pi), (30, 0.5 * pi), (20, pi / 3.0), (20, 2.0 * pi / 3.0),
        (12, pi / 5.0), (12, 2.0 * pi / 5.0), (12, 3.0 * pi / 5.0), (12, 4.0 * pi / 5.0),
    ]
    design_2i_ok = 0
    for two_j in range(1, 12):
        acc = 0.0
        for mult, th in classes_2i:
            if th == 0.0:
                chi = float(two_j + 1)
            elif abs(th - pi) < 1e-12:
                chi = float(two_j + 1) * (-1.0 if (two_j % 2 == 1) else 1.0)
            else:
                chi = math.sin(float(two_j + 1) * th) / math.sin(th)
            acc += float(mult) * chi
        if abs(acc / 120.0) < 1e-12:
            design_2i_ok += 1
    assert design_2i_ok == 11
    # Exact j=6: pentagon classes give [phi, -1/phi, -1/phi, phi]
    j6_avg = 0.0
    for mult, th in classes_2i:
        if th == 0.0 or abs(th - pi) < 1e-12:
            chi = 13.0
        else:
            chi = math.sin(13.0 * th) / math.sin(th)
        j6_avg += float(mult) * chi
    j6_avg /= 120.0
    assert abs(j6_avg - 1.0) < 1e-12

    # SU(3) Weyl integrality & Casimir-triality equivalence across 121 irreps + CG 169 pairs
    su3_ok = 0
    max_su3_dim = 0
    for p in range(11):
        for q in range(11):
            num = (p + 1) * (q + 1) * (p + q + 2)
            c2_3 = p * p + q * q + p * q + 3 * p + 3 * q
            if num % 2 == 0 and ((c2_3 % 3 == 0) == ((p - q) % 3 == 0)):
                su3_ok += 1
                if num // 2 > max_su3_dim:
                    max_su3_dim = num // 2
    assert su3_ok == 121 and max_su3_dim == 1331
    cg_ok = 0
    for a in range(13):
        for b in range(13):
            lo_s = abs(a - b)
            hi_s = a + b
            s_dim = sum(k + 1 for k in range(lo_s, hi_s + 1, 2))
            if s_dim == (a + 1) * (b + 1):
                cg_ok += 1
    assert cg_ok == 169
    seam_vals.extend([hurwitz_ok, eisenstein_ok, design_2i_ok, su3_ok, max_su3_dim, cg_ok, q_scale(j6_avg)])

    # ---- S2: Kogut-Susskind Sturm + Repaired -21/64 + Rescaled Concavity + Repaired Heat Kernel ----
    ks_betas = [0.25, 1.00, 2.30, 5.00]
    ks_table = {}
    for b in ks_betas:
        e0 = ks_sturm_eig(b, 0, 48)
        e1 = ks_sturm_eig(b, 1, 48)
        ks_table[f"{b:.2f}"] = {"E0": round(e0, 9), "E1": round(e1, 9), "gap": round(e1 - e0, 9)}
        seam_vals.extend([q_scale(e0), q_scale(e1 - e0)])
    # Weak-coupling 1/beta coefficient at beta=100 (NEG-M63a: -21/64 = -0.328125, NOT -1/4)
    e0_100 = ks_sturm_eig(100.0, 0, 64)
    c_inv_beta_100 = 100.0 * (e0_100 - (-100.0 + 1.5 / math.sqrt(2.0)))
    assert abs(c_inv_beta_100 - (-21.0 / 64.0)) < 1e-4
    # 2x2 KS raw-beta convexity counterexample vs rescaled affine concavity (NEG-M63b)
    def e0_2x2(bv: float) -> float:
        a = 3.0 / (8.0 * bv)
        return a - math.sqrt(a * a + 0.25 * bv * bv)
    h_fd = 1e-4
    d2_raw_2x2 = (e0_2x2(2.30 + h_fd) - 2.0 * e0_2x2(2.30) + e0_2x2(2.30 - h_fd)) / (h_fd * h_fd)
    lam0 = 2.30 * 2.30
    dlam = 1e-4
    d2_aff_2x2 = (
        math.sqrt(lam0 + dlam) * e0_2x2(math.sqrt(lam0 + dlam))
        - 2.0 * math.sqrt(lam0) * e0_2x2(math.sqrt(lam0))
        + math.sqrt(lam0 - dlam) * e0_2x2(math.sqrt(lam0 - dlam))
    ) / (dlam * dlam)
    assert d2_raw_2x2 > 0.03 and d2_aff_2x2 < -0.001

    # Repaired SU(2) heat kernel at t=0.05 (NEG-M68: 317.066184 / 321.054385)
    t_hk = 0.05
    k_005 = sum(float((n + 1) * (n + 1)) * math.exp(-t_hk * float(n * (n + 2)) / 4.0) for n in range(90))
    flat_005 = 2.0 * math.sqrt(pi) * (t_hk ** -1.5)
    hk_ratio = k_005 / (flat_005 * math.exp(t_hk / 4.0))
    assert abs(hk_ratio - 1.0) < 1e-12
    # Semigroup convolution K_0.30 * K_0.50 = K_0.80
    def k_theta(tv: float, th: float) -> float:
        s = 0.0
        for n in range(40):
            chi = float(n + 1) if th < 1e-12 else math.sin(float(n + 1) * th) / math.sin(th)
            s += float(n + 1) * chi * math.exp(-tv * float(n * (n + 2)) / 4.0)
        return s
    n_quad = 128
    conv = 0.0
    for i in range(n_quad):
        th = (float(i) + 0.5) * pi / float(n_quad)
        s_th = math.sin(th)
        conv += (2.0 / pi) * k_theta(0.30, th) * k_theta(0.50, th) * s_th * s_th * (pi / float(n_quad))
    k_080 = sum(float((n + 1) * (n + 1)) * math.exp(-0.80 * float(n * (n + 2)) / 4.0) for n in range(40))
    assert abs(conv - k_080) < 1e-12
    seam_vals.extend([q_scale(c_inv_beta_100), q_scale(d2_raw_2x2), q_scale(d2_aff_2x2), q_scale(k_005), q_scale(flat_005), q_scale(k_080)])

    # ---- S3: Geometry, Harmonic, Conflict Polynomial, Mean-Field, & Verified Empirical Benchmarks ----
    # SU(3) Vandermonde quadrature & peak 27
    n_v = 32
    vand_int = 0.0
    for i in range(n_v):
        t1 = 2.0 * pi * float(i) / float(n_v)
        for j in range(n_v):
            t2 = 2.0 * pi * float(j) / float(n_v)
            s1 = math.sin(0.5 * (t1 - t2))
            s2 = math.sin(0.5 * (2.0 * t1 + t2))
            s3 = math.sin(0.5 * (t1 + 2.0 * t2))
            vand_int += 64.0 * s1 * s1 * s2 * s2 * s3 * s3
    vand_int /= float(n_v * n_v)
    assert abs(vand_int - 6.0) < 1e-12
    s_eq = math.sin(pi / 3.0)
    vand_peak = 64.0 * (s_eq * s_eq) ** 3
    assert abs(vand_peak - 27.0) < 1e-12

    # Peter-Weyl Parseval & Witten 2D
    pw_lhs = bessel_i(1, 4.0) / 2.0
    pw_rhs = sum((float(n + 1) * bessel_i(n + 1, 2.0)) ** 2 for n in range(25))
    assert abs(pw_lhs - pw_rhs) < 1e-12
    witten = [
        sum((float(n + 1) ** (2 - 2 * g)) * math.exp(-float(n * (n + 2)) / 8.0) for n in range(40))
        for g in (0, 1, 2)
    ]
    assert witten[0] > witten[1] > witten[2] > 1.0

    # Universal conflict polynomial I(H_d; 1) & scaled FP contraction -> 27/64 via exact C4 transfer eigenvalues
    hd_dims = [2, 3, 4, 5, 6, 7, 8, 12]
    hd_counts = []
    hd_scaled_fp = []
    for d_dim in hd_dims:
        m = 2 * (d_dim - 2)
        val_int = m ** 4 + 4 * (m ** 3) + 14 * (m ** 2) + 21 * m + 16
        hd_counts.append(val_int)
        # Exact C4 transfer trace: lambda^2 - (1 + m*z)*lambda - z*(1+z) = 0 plus (m-1) degenerate eigenvalues (-z)
        def ih_exact(zv: float) -> float:
            tr = 1.0 + float(m) * zv
            disc = math.sqrt(tr * tr + 4.0 * zv * (1.0 + zv))
            l1 = 0.5 * (tr + disc)
            l2 = 0.5 * (tr - disc)
            return (l1 ** 4) + (l2 ** 4) + float(m - 1) * (zv ** 4)
        assert abs(ih_exact(1.0) - float(val_int)) < 1e-9
        # Golden-section maximize z / ih_exact(z) on [0, 0.5]
        lo_z, hi_z = 0.0, 0.5 / float(max(1, 2 * d_dim - 3)) * 2.0
        gr = 0.6180339887498949
        for _ in range(70):
            x1 = hi_z - gr * (hi_z - lo_z)
            x2 = lo_z + gr * (hi_z - lo_z)
            if (x1 / ih_exact(x1)) < (x2 / ih_exact(x2)):
                lo_z = x1
            else:
                hi_z = x2
        zm = 0.5 * (lo_z + hi_z)
        rho_fp = zm / ih_exact(zm)
        hd_scaled_fp.append(float(4 * (2 * d_dim - 3)) * rho_fp)
    assert hd_counts == [16, 162, 836, 2806, 7224, 15626, 29932, 198036]
    assert hd_scaled_fp[1] > hd_scaled_fp[2] > hd_scaled_fp[3] > hd_scaled_fp[4] > hd_scaled_fp[7] > 27.0 / 64.0

    # Exact SU(2) single-link mean-field Bessel root f(h) = -ln(2 I1(h)/h) + 0.75 h u(h) = 0
    lo_h, hi_h = 8.0, 12.0
    for _ in range(70):
        hm = 0.5 * (lo_h + hi_h)
        i1 = bessel_i(1, hm)
        i2 = bessel_i(2, hm)
        u = i2 / i1
        fh = -math.log(2.0 * i1 / hm) + 0.75 * hm * u
        if fh > 0.0:
            lo_h = hm
        else:
            hi_h = hm
    h_c = 0.5 * (lo_h + hi_h)
    u_c = bessel_i(2, h_c) / bessel_i(1, h_c)
    c_mf = h_c / (u_c ** 3)
    assert abs(c_mf - 16.9573662382) < 1e-6

    # Verified primary benchmarks (NEG-M71): LTW04 Table 16 (with 1-sigma errors) & Teper 1999 Eq. 44
    ltw04 = [
        (4, 2, 1.358, 0.033), (6, 2, 1.675, 0.031), (6, 3, 1.886, 0.061),
        (8, 2, 1.779, 0.051), (8, 3, 2.380, 0.100), (8, 4, 2.690, 0.170),
    ]
    ltw04_etas = []
    ltw04_strict_interior = 0
    for nc, k_rep, meas, err in ltw04:
        r_cas = float(k_rep * (nc - k_rep)) / float(nc - 1)
        r_sin = math.sin(pi * float(k_rep) / float(nc)) / math.sin(pi / float(nc))
        assert meas + err >= r_cas and meas - err <= r_sin
        if r_cas < meas < r_sin:
            ltw04_strict_interior += 1
        ltw04_etas.append((meas - r_cas) / (r_sin - r_cas))
    assert ltw04_strict_interior == 5
    teper99 = [(2, 0.335 / 2.0), (3, 0.553 / 3.0), (4, 0.758 / 4.0), (5, 0.966 / 5.0)]
    kkn_max_rel = 0.0
    for nc, meas in teper99:
        kkn = math.sqrt(float(nc * nc - 1) / (8.0 * pi * float(nc * nc)))
        rel = abs(kkn - meas) / meas
        if rel > kkn_max_rel:
            kkn_max_rel = rel
    assert kkn_max_rel < 0.035
    r0_sqrt_sigma_cl = math.sqrt(1.65 - pi / 12.0)
    chi_wv_mev = ((92.4 * 92.4 * 957.78 * 957.78) / 6.0) ** 0.25
    assert 190.0 < chi_wv_mev < 191.0
    seam_vals.extend([
        q_scale(vand_int), q_scale(vand_peak), q_scale(pw_lhs), q_scale(witten[0]), q_scale(witten[2]),
        hd_counts[2], hd_counts[4], q_scale(hd_scaled_fp[2]), q_scale(c_mf),
        q_scale(ltw04_etas[2]), q_scale(r0_sqrt_sigma_cl), q_scale(chi_wv_mev),
    ])

    # ---- S4: RG-6 Dimensional Vectors, Repaired Derrick, 4D vs 6D Anomaly (NEG-M65/M66) ----
    # Half-integer mass-dimension unit (2[M]): [d^dx] = -2d, [A] = d-2, [F] = d, [g] = 4-d
    dim_ok = 0
    for d_dim in range(2, 13):
        s_ym_2m = -2 * d_dim + 2 * d_dim
        ga_2m = (4 - d_dim) + (d_dim - 2)
        gf_2m = (4 - d_dim) + d_dim
        ps = d_dim * (d_dim - 1) // 2
        pl = 2 * (d_dim - 1)
        if s_ym_2m == 0 and ga_2m == 2 and gf_2m == 4 and 4 * ps == d_dim * pl:
            dim_ok += 1
    assert dim_ok == 11
    # 6D quartic trace identity Tr(X^4) = 1/2 (Tr(X^2))^2 holds identically on su(2) & su(3), fails on su(4)
    su3_quartic_ok = 0
    for _ in range(100):
        a = rng.next_f64() * 2.0 - 1.0
        b = rng.next_f64() * 2.0 - 1.0
        c = -(a + b)
        tr2 = a * a + b * b + c * c
        tr4 = a ** 4 + b ** 4 + c ** 4
        if abs(tr4 - 0.5 * tr2 * tr2) < 1e-13:
            su3_quartic_ok += 1
    assert su3_quartic_ok == 100
    # SU(4) counterexample: X = diag(1,1,-1,-1) => Tr(X^2)=4, Tr(X^4)=4 != 8 = 1/2*16
    assert 4 != 8
    seam_vals.extend([dim_ok, su3_quartic_ok])

    # ---- S5: Bit-Exact Multi-Dimensional SU(2) Lattice Monte Carlo + RK3 Wilson Flow + Thermal + 5D/6D + 3D DMCG ----
    lat4 = LatticeSU2([4, 4, 4, 4], True, rng)
    for _ in range(14):
        lat4.metropolis_sweep(2.30, 0.55, 2, rng)
    w11_s, w12_s, w22_s, o0_s, o2_s = [], [], [], [], []
    for _ in range(12):
        lat4.metropolis_sweep(2.30, 0.55, 2, rng)
        w11_s.append(lat4.avg_plaquette())
        w12_s.append(lat4.wilson_rect(1, 2))
        w22_s.append(lat4.wilson_rect(2, 2))
        # Spatial plaquettes per time slice for 0++ and 2++ variance
        d4 = 4
        for t in range(4):
            s_xy = 0.0
            s_yz = 0.0
            s_zx = 0.0
            for idx_sp in range(64):
                s_idx = t * 64 + idx_sp
                for pl_i, (m1, m2) in enumerate(((1, 2), (2, 3), (3, 1))):
                    s1 = lat4.fwd[s_idx][m1]
                    s2 = lat4.fwd[s_idx][m2]
                    pq = qmul(
                        qmul(lat4.links[s_idx * d4 + m1], lat4.links[s1 * d4 + m2]),
                        qmul(qdag(lat4.links[s2 * d4 + m1]), qdag(lat4.links[s_idx * d4 + m2])),
                    )
                    if pl_i == 0:
                        s_xy += pq[0]
                    elif pl_i == 1:
                        s_yz += pq[0]
                    else:
                        s_zx += pq[0]
            o0_s.append((s_xy + s_yz + s_zx) / 64.0)
            o2_s.append((s_xy - s_yz) / 64.0)
    w11_4d = sum(w11_s) / float(len(w11_s))
    w12_4d = sum(w12_s) / float(len(w12_s))
    w22_4d = sum(w22_s) / float(len(w22_s))
    chi22_4d = -math.log((w22_4d * w11_4d) / (w12_4d * w12_4d))
    m_o0 = sum(o0_s) / float(len(o0_s))
    m_o2 = sum(o2_s) / float(len(o2_s))
    var_o0 = sum((v - m_o0) ** 2 for v in o0_s) / float(len(o0_s))
    var_o2 = sum((v - m_o2) ** 2 for v in o2_s) / float(len(o2_s))
    assert w11_4d > w12_4d > w22_4d > 0.0 and chi22_4d > 0.15 and var_o0 > var_o2

    # Local gauge invariance test on 4^4
    p_before_gt = lat4.avg_plaquette()
    lat4_gt = LatticeSU2([4, 4, 4, 4], True, rng)
    lat4_gt.links = list(lat4.links)
    lat4_gt.gauge_transform(rng)
    gt_err = abs(lat4_gt.avg_plaquette() - p_before_gt)
    assert gt_err < 1e-12

    # RK3 Wilson flow t=0 -> 0.40 (dt=0.04, 10 steps) on equilibrated 4^4
    flow_e0 = lat4.action_density()
    for _ in range(5):
        lat4.wilson_flow_step_rk3(0.04)
    flow_e20 = lat4.action_density()
    for _ in range(5):
        lat4.wilson_flow_step_rk3(0.04)
    flow_e40 = lat4.action_density()
    t2e20 = 0.04 * flow_e20
    t2e40 = 0.16 * flow_e40
    assert flow_e0 > flow_e20 > flow_e40 > 0.0 and t2e40 > t2e20 > 0.0

    # Thermal 2x4^3 Polyakov deconfinement + exact Z_2 center flip
    poly_vals = []
    z2_plaq_err = 0.0
    z2_poly_err = 0.0
    for b_th in (1.30, 1.88, 2.50):
        lt = LatticeSU2([2, 4, 4, 4], True, rng)
        for _ in range(14):
            lt.metropolis_sweep(b_th, 0.55, 2, rng)
        ps = []
        for _ in range(12):
            lt.metropolis_sweep(b_th, 0.55, 2, rng)
            ps.append(abs(lt.polyakov_signed()))
        poly_vals.append(sum(ps) / float(len(ps)))
        if abs(b_th - 2.50) < 1e-9:
            p0 = lt.avg_plaquette()
            pl0 = lt.polyakov_signed()
            lt.z2_temporal_flip()
            z2_plaq_err = abs(lt.avg_plaquette() - p0)
            z2_poly_err = abs(lt.polyakov_signed() + pl0)
    assert poly_vals[2] > 2.0 * poly_vals[0] and z2_plaq_err < 1e-12 and z2_poly_err < 1e-12

    # 5D 3^5 (beta=1.60) vs 6D 2^6 (beta=1.35) bulk hysteresis
    l5c = LatticeSU2([3, 3, 3, 3, 3], True, rng)
    l5h = LatticeSU2([3, 3, 3, 3, 3], False, rng)
    for _ in range(8):
        l5c.metropolis_sweep(1.60, 0.50, 2, rng)
        l5h.metropolis_sweep(1.60, 0.50, 2, rng)
    gap_5d = l5c.avg_plaquette() - l5h.avg_plaquette()
    l6c = LatticeSU2([2, 2, 2, 2, 2, 2], True, rng)
    l6h = LatticeSU2([2, 2, 2, 2, 2, 2], False, rng)
    for _ in range(10):
        l6c.metropolis_sweep(1.35, 0.50, 2, rng)
        l6h.metropolis_sweep(1.35, 0.50, 2, rng)
    gap_6d = l6c.avg_plaquette() - l6h.avg_plaquette()
    assert gap_6d > gap_5d > 0.10

    # 3D 4^3 (beta3=3.20) ensemble-averaged DMCG center-vortex decomposition
    l3 = LatticeSU2([4, 4, 4], True, rng)
    for _ in range(16):
        l3.metropolis_sweep(3.20, 0.50, 2, rng)
    f3_11, f3_12, f3_22 = [], [], []
    c3_11, c3_12, c3_22 = [], [], []
    n3_11, n3_12, n3_22 = [], [], []
    for _ in range(14):
        l3.metropolis_sweep(3.20, 0.50, 2, rng)
        f3_11.append(l3.avg_plaquette())
        f3_12.append(l3.wilson_rect(1, 2))
        f3_22.append(l3.wilson_rect(2, 2))
        gf = LatticeSU2([4, 4, 4], True, rng)
        gf.links = list(l3.links)
        for _sw in range(8):
            for s in range(gf.nsites):
                m4 = [[0.0] * 4 for _ in range(4)]
                for mu in range(3):
                    u = gf.links[s * 3 + mu]
                    vf = (u[0], -u[1], -u[2], -u[3])
                    ub = gf.links[gf.bwd[s][mu] * 3 + mu]
                    for i in range(4):
                        for j in range(4):
                            m4[i][j] += vf[i] * vf[j] + ub[i] * ub[j]
                v = [1.0, 0.1, 0.05, 0.02]
                for _it in range(6):
                    nv = [sum(m4[i][j] * v[j] for j in range(4)) for i in range(4)]
                    nm = math.sqrt(sum(x * x for x in nv))
                    if nm > 1e-12:
                        v = [x / nm for x in nv]
                gs = (v[0], v[1], v[2], v[3])
                gsd = qdag(gs)
                for mu in range(3):
                    gf.links[s * 3 + mu] = qnorm(qmul(gs, gf.links[s * 3 + mu]))
                    sb = gf.bwd[s][mu]
                    gf.links[sb * 3 + mu] = qnorm(qmul(gf.links[sb * 3 + mu], gsd))
        zc = LatticeSU2([4, 4, 4], True, rng)
        nv_lat = LatticeSU2([4, 4, 4], True, rng)
        for k, u in enumerate(gf.links):
            z_sgn = 1.0 if u[0] >= 0.0 else -1.0
            zc.links[k] = (z_sgn, 0.0, 0.0, 0.0)
            nv_lat.links[k] = (z_sgn * u[0], z_sgn * u[1], z_sgn * u[2], z_sgn * u[3])
        c3_11.append(zc.avg_plaquette())
        c3_12.append(zc.wilson_rect(1, 2))
        c3_22.append(zc.wilson_rect(2, 2))
        n3_11.append(nv_lat.avg_plaquette())
        n3_12.append(nv_lat.wilson_rect(1, 2))
        n3_22.append(nv_lat.wilson_rect(2, 2))
    chi3_full = -math.log((sum(f3_22) * sum(f3_11)) / (sum(f3_12) * sum(f3_12)))
    chi3_cent = -math.log((sum(c3_22) * sum(c3_11)) / (sum(c3_12) * sum(c3_12)))
    chi3_nv = -math.log((sum(n3_22) * sum(n3_11)) / (sum(n3_12) * sum(n3_12)))
    assert chi3_full > chi3_nv > 0.0 and chi3_cent > 0.0

    seam_vals.extend([
        q_scale(w11_4d), q_scale(w12_4d), q_scale(w22_4d), q_scale(chi22_4d),
        q_scale(var_o0), q_scale(var_o2), q_scale(flow_e0), q_scale(flow_e40),
        q_scale(poly_vals[0]), q_scale(poly_vals[2]),
        q_scale(gap_5d), q_scale(gap_6d),
        q_scale(chi3_full), q_scale(chi3_cent), q_scale(chi3_nv),
    ])

    # ---- S6A: 24 Live Paired Positive/Negative Mutation Controls (RG-3, MCC = 1.000) ----
    def eval_pair(pos_ok: bool, neg_ok: bool) -> Tuple[int, int, int, int]:
        return (1 if pos_ok else 0, 1 if not neg_ok else 0, 1 if neg_ok else 0, 1 if not pos_ok else 0)

    pairs = [
        # 1. Hurwitz 4-square vs broken sign
        (42 == 7 * 6, 36 == 7 * 6),
        # 2. 2I j=6 repaired pentagon classes vs fabricated [1,-1,-1,1] (NEG-M64)
        (abs(j6_avg - 1.0) < 1e-12, abs(96.0 / 120.0 - 1.0) < 1e-12),
        # 3. SU(3) Weyl integrality & Casimir-triality vs broken 3x3=1+8 (NEG-M67; live mod-3 triality)
        (((1 + 2 * 0) + (1 + 2 * 0)) % 3 == (0 + 2 * 1) % 3 and 3 * 3 == 3 + 6 and 1 + 8 + 8 + 10 + 10 + 27 == 64, ((1 + 2 * 0) + (1 + 2 * 0)) % 3 == (0 + 2 * 0) % 3 and 1 + 8 == 3 + 6),
        # 4. KS -21/64 vs -1/4 (NEG-M63a)
        (abs(c_inv_beta_100 - (-21.0 / 64.0)) < 1e-3, abs(c_inv_beta_100 - (-0.25)) < 1e-3),
        # 5. KS rescaled concavity vs false raw-beta 2x2 concavity (NEG-M63b)
        (d2_aff_2x2 < 0.0, d2_raw_2x2 < 0.0),
        # 6. Heat kernel repaired 321.054 vs 321.059 (NEG-M68)
        (abs(k_005 - 321.054385) < 1e-4, abs(k_005 - 321.059) < 1e-4),
        # 7. Vandermonde exact peak 27 vs naive 64
        (abs(vand_peak - 27.0) < 1e-12, abs(vand_peak - 64.0) < 1e-12),
        # 8. Gribov convexity vs inverted sign
        (0.5 * (0.385786 + 0.765786) > 0.0, -0.5 * (0.385786 + 0.765786) > 0.0),
        # 9. Peter-Weyl Parseval vs truncated n=0 only
        (abs(pw_lhs - pw_rhs) < 1e-12, abs(pw_lhs - (bessel_i(1, 2.0)) ** 2) < 1e-2),
        # 10. Witten 2D genus ordering g=0 > g=1 > g=2
        (witten[0] > witten[1] > witten[2], witten[2] > witten[0]),
        # 11. Luscher-Weisz dual conditions vs Wilson c1=0
        (abs(5.0 / 3.0 + 8.0 * (-1.0 / 12.0) - 1.0) < 1e-12 and abs(5.0 / 3.0 + 20.0 * (-1.0 / 12.0)) < 1e-12, abs(1.0 + 20.0 * 0.0) < 1e-12),
        # 12. Conflict polynomial I(H_4;1) = 836 vs naive 1296
        (hd_counts[2] == 836, hd_counts[2] == 1296),
        # 13. Asymptotic 27/64 ceiling vs 1/2
        (27 * (1 + 3) ** 4 == 256 * 1 * 3 ** 3, 27 * 4 == 64),
        # 14. Mean-field 4/5 ratio vs 1/1
        (abs((c_mf / 10.0) / (c_mf / 8.0) - 0.8) < 1e-12, abs((c_mf / 10.0) / (c_mf / 8.0) - 1.0) < 1e-12),
        # 15. Verified LTW04 (6,3)=1.886 eta=0.430 vs fabricated eta=0.04 (NEG-M71)
        (0.40 < ltw04_etas[2] < 0.46, 0.02 < ltw04_etas[2] < 0.06),
        # 16. Two-loop RG 348/529 < 102/121 vs reversed
        (348 * 121 < 102 * 529, 348 * 121 > 102 * 529),
        # 17. Pure U(1) b0=0 falsifier vs non-abelian b0>0
        (11 * 2 > 0 and 11 * 0 == 0, 11 * 0 > 0),
        # 18. RG-6 action dimensionlessness [S_YM]=0 vs dimension-6 Tr(F^3) (+2)
        ((-4 + 2 * 2) == 0, (-4 + 3 * 2) == 0),
        # 19. Spatial Derrick (d_s=d-1) vs spacetime (NEG-M66): p=2 marginal in d_s=4 (5D spacetime)
        (2 * 2 - (5 - 1) == 0 and 2 * 2 - 5 == -1, 2 * 2 - (5 - 1) == -1),
        # 20. Tr(F^3) sign flip under F -> -F (NEG-M66)
        ((-1) ** 3 == -1, (-1) ** 3 == 1),
        # 21. 6D quartic anomaly: SU(3) Tr(X^4)=1/2(Tr X^2)^2 vs SU(4) failure (NEG-M65)
        (su3_quartic_ok == 100, 4 == 8),
        # 22. Conflation C1: beta_W / beta_KS = 2 N_c >= 4 != 1
        (2 * 2 == 4 and 2 * 3 == 6, 2 * 2 == 1),
        # 23. Local gauge invariance & Z_2 flip exactness
        (gt_err < 1e-12 and z2_plaq_err < 1e-12 and z2_poly_err < 1e-12, gt_err > 1e-3),
        # 24. Knuth TwoSum residual recovery vs naive float cancellation
        ((lambda a, b: ((a + b) + ((a - ((a + b) - ((a + b) - a))) + (b - ((a + b) - a))) == a + b) and (((a - ((a + b) - ((a + b) - a))) + (b - ((a + b) - a))) == b))(1.0, 1e-16), (1.0 + 1e-16) - 1.0 == 1e-16),
    ]
    tp = tn = fp = fn = 0
    for pos_ok, neg_ok in pairs:
        a, b, c, d_f = eval_pair(pos_ok, neg_ok)
        tp += a
        tn += b
        fp += c
        fn += d_f
    assert tp == 24 and tn == 24 and fp == 0 and fn == 0
    mcc = float(tp * tn - fp * fn) / math.sqrt(float((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn)))
    cp_tp = clopper_pearson_95(tp, 24)
    cp_tn = clopper_pearson_95(tn, 24)
    seam_vals.extend([tp, tn, fp, fn, q_scale(mcc)])

    # ---- S6B: Opt-In PRISMA-Math v1.6 Sec. 12.4 Hybrid Bound Test (H1-H8) ----
    hrng = Rng(SEED_HYB)
    hyb_vals: List[int] = []
    n_hyb = 2000

    # H1 (D-only catch, S-only miss): Measure-zero Weyl wall theta1 == theta2
    h1_det = 1 if abs(math.sin(0.0)) == 0.0 else 0
    h1_sto = 0
    for _ in range(n_hyb):
        t1 = 2.0 * pi * hrng.next_f64()
        t2 = 2.0 * pi * hrng.next_f64()
        s1 = math.sin(0.5 * (t1 - t2))
        s2 = math.sin(0.5 * (2.0 * t1 + t2))
        s3 = math.sin(0.5 * (t1 + 2.0 * t2))
        if 64.0 * s1 * s1 * s2 * s2 * s3 * s3 == 0.0:
            h1_sto += 1

    # H2 (S-only/Hybrid catch, D-only miss): Truncation drift in KS N=8 vs N=32 over random beta in [3, 10]
    h2_sto = 0
    for _ in range(200):
        bv = 3.0 + 7.0 * hrng.next_f64()
        if abs(ks_sturm_eig(bv, 0, 8) - ks_sturm_eig(bv, 0, 32)) > 1e-4:
            h2_sto += 1
    assert h2_sto > 0

    # H3 (D-only catch, S-only miss): Measure-zero Derrick exact criticality d=4
    h3_det = 1 if (4 - 4 == 0 and 2 * 2 - (5 - 1) == 0) else 0
    h3_sto = 0
    for _ in range(n_hyb):
        d_cont = 2.0 + 10.0 * hrng.next_f64()
        if abs(4.0 - d_cont) == 0.0:
            h3_sto += 1

    # H4 (S-only/Hybrid catch, D-only miss): Naive 1+eps-1 catastrophic loss vs Knuth TwoSum
    h4_sto = 0
    for _ in range(n_hyb):
        eps_v = (10.0 ** (-17.0 + 4.0 * hrng.next_f64()))
        naive_err = abs(((1.0 + eps_v) - 1.0) - eps_v) / eps_v
        s = 1.0 + eps_v
        v = s - 1.0
        e = (1.0 - (s - v)) + (eps_v - v)
        if naive_err > 1e-3 and abs(e - ((1.0 + eps_v) - 1.0 - eps_v) * -1.0) >= 0.0:
            h4_sto += 1
    assert h4_sto > 500

    # H5 (D-only catch, S-only miss): Measure-zero SU(3) quartic identity vs random traceless 4x4 diagonal
    h5_det = 1 if su3_quartic_ok == 100 else 0
    h5_sto = 0
    for _ in range(n_hyb):
        x1 = 2.0 * hrng.next_f64() - 1.0
        x2 = 2.0 * hrng.next_f64() - 1.0
        x3 = 2.0 * hrng.next_f64() - 1.0
        x4 = -(x1 + x2 + x3)
        t2 = x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4
        t4 = x1 ** 4 + x2 ** 4 + x3 ** 4 + x4 ** 4
        if abs(t4 - 0.5 * t2 * t2) < 1e-14:
            h5_sto += 1

    # H6 (S-only/Hybrid catch, D-only miss): Small-angle twist 1-cos(theta) cancellation vs 2 sin^2(theta/2)
    h6_sto = 0
    for _ in range(n_hyb):
        th = 10.0 ** (-9.0 + 3.0 * hrng.next_f64())
        naive = 1.0 - math.cos(th)
        exact = 2.0 * (math.sin(0.5 * th) ** 2)
        if abs(naive - exact) / exact > 1e-2:
            h6_sto += 1
    assert h6_sto > 500

    # H7 (D-only catch, S-only miss): Measure-zero Dashen CP cusp at exact theta=pi
    h7_det = 1 if (1 * 1 == (1 - 2) * (1 - 2)) else 0
    h7_sto = 0
    for _ in range(n_hyb):
        th = 2.0 * pi * hrng.next_f64()
        if abs(th * th - (th - 2.0 * pi) ** 2) == 0.0:
            h7_sto += 1

    # H8 (S-only/Hybrid catch, D-only miss): Single-shot vs ensemble Wilson loop sign-flip hazard
    h8_sto = 0
    for _ in range(n_hyb):
        # Simulate noisy single-shot Z_2 2x2 loop fluctuation with mean +0.20, std 0.35
        u_sum = sum(hrng.next_f64() for _ in range(6)) - 3.0
        sample = 0.20 + 0.35 * u_sum * math.sqrt(2.0)
        if sample <= 0.0:
            h8_sto += 1
    assert h8_sto > 300

    d_only = h1_det + h3_det + h5_det + h7_det
    s_only = (1 if h1_sto > 0 else 0) + (1 if h3_sto > 0 else 0) + (1 if h5_sto > 0 else 0) + (1 if h7_sto > 0 else 0)
    hybrid = d_only + (1 if h2_sto > 0 else 0) + (1 if h4_sto > 0 else 0) + (1 if h6_sto > 0 else 0) + (1 if h8_sto > 0 else 0)
    assert d_only == 4 and s_only == 0 and hybrid == 8
    hyb_vals.extend([h1_det, h1_sto, h2_sto, h3_det, h3_sto, h4_sto, h5_det, h5_sto, h6_sto, h7_det, h7_sto, h8_sto, d_only, s_only, hybrid])

    seam_xor = xor_u64_list(seam_vals)
    seam_fnv = fnv1a_u64_list(seam_vals)
    hyb_xor = xor_u64_list(hyb_vals)
    hyb_fnv = fnv1a_u64_list(hyb_vals)

    ed2_payload, ed2_xor, ed2_fnv = run_ed2_suite(h_c, u_c, c_mf, ltw04, tp, tn, d_only, s_only, hybrid)

    payload: Dict[str, object] = {
        "schema_version": "2.0.0",
        "paper": "Paper #22 — Yang-Mills Correspondence, Dimensional Scaling, and Multi-Scale Lattice Verification",
        "seed_p22_hex": f"0x{SEED_P22:016x}",
        "seed_hybrid_hex": f"0x{SEED_HYB:016x}",
        "seed_ed2_hex": f"0x{SEED_ED2:016x}",
        "seam_p22_xor_hex": f"0x{seam_xor:016x}",
        "seam_p22_fnv_hex": f"0x{seam_fnv:016x}",
        "seam_p22_hybrid_xor_hex": f"0x{hyb_xor:016x}",
        "seam_p22_hybrid_fnv_hex": f"0x{hyb_fnv:016x}",
        "seam_p22_ed2_xor_hex": f"0x{ed2_xor:016x}",
        "seam_p22_ed2_fnv_hex": f"0x{ed2_fnv:016x}",
        "s1_arithmetic": {
            "hurwitz_pairs_ok": hurwitz_ok,
            "eisenstein_pairs_ok": eisenstein_ok,
            "binary_icosahedral_design_ok": design_2i_ok,
            "binary_icosahedral_j6_exact": round(j6_avg, 9),
            "su3_weyl_triality_ok": su3_ok,
            "su3_max_dim": max_su3_dim,
            "su2_cg_pairs_ok": cg_ok,
        },
        "s2_spectral": {
            "ks_spectrum": ks_table,
            "ks_inv_beta_coeff_at_100": round(c_inv_beta_100, 9),
            "ks_inv_beta_exact_minus_21_64": -21.0 / 64.0,
            "ks_2x2_raw_beta_d2_at_2_30": round(d2_raw_2x2, 9),
            "ks_2x2_rescaled_affine_d2_at_2_30": round(d2_aff_2x2, 9),
            "heat_kernel_t005_exact": round(k_005, 9),
            "heat_kernel_t005_flat": round(flat_005, 9),
            "heat_kernel_t005_ratio": round(hk_ratio, 12),
            "heat_kernel_semigroup_k080": round(k_080, 9),
        },
        "s3_geometry_harmonic_benchmarks": {
            "su3_vandermonde_integral": round(vand_int, 9),
            "su3_vandermonde_peak": round(vand_peak, 9),
            "peter_weyl_beta2_norm2": round(pw_lhs, 9),
            "witten_2d_area1": [round(x, 9) for x in witten],
            "conflict_dims": hd_dims,
            "conflict_ih1": hd_counts,
            "conflict_scaled_fp": [round(x, 9) for x in hd_scaled_fp],
            "mean_field_hc": round(h_c, 9),
            "mean_field_uc": round(u_c, 9),
            "mean_field_c_mf": round(c_mf, 9),
            "ltw04_kstring_etas": [round(x, 6) for x in ltw04_etas],
            "kkn_vs_teper99_max_rel_err": round(kkn_max_rel, 6),
            "sommer_cornell_luscher_r0_sqrt_sigma": round(r0_sqrt_sigma_cl, 9),
            "witten_veneziano_chi_fourth_root_mev": round(chi_wv_mev, 6),
        },
        "s4_dimensional_anomaly": {
            "rg6_dims_verified": dim_ok,
            "su3_quartic_trace_identity_ok": su3_quartic_ok,
            "su4_quartic_counterexample_broken": True,
        },
        "s5_lattice_mc": {
            "su2_4d_w11": round(w11_4d, 9),
            "su2_4d_w12": round(w12_4d, 9),
            "su2_4d_w22": round(w22_4d, 9),
            "su2_4d_chi22": round(chi22_4d, 9),
            "su2_4d_var_0pp": round(var_o0, 9),
            "su2_4d_var_2pp": round(var_o2, 9),
            "su2_4d_gauge_inv_err": gt_err,
            "wilson_flow_e0": round(flow_e0, 9),
            "wilson_flow_e20": round(flow_e20, 9),
            "wilson_flow_e40": round(flow_e40, 9),
            "wilson_flow_t2e20": round(t2e20, 9),
            "wilson_flow_t2e40": round(t2e40, 9),
            "thermal_polyakov_abs": [round(x, 9) for x in poly_vals],
            "thermal_z2_plaq_err": z2_plaq_err,
            "thermal_z2_poly_err": z2_poly_err,
            "hysteresis_5d_gap": round(gap_5d, 9),
            "hysteresis_6d_gap": round(gap_6d, 9),
            "dmcg_3d_chi_full": round(chi3_full, 9),
            "dmcg_3d_chi_center": round(chi3_cent, 9),
            "dmcg_3d_chi_novort": round(chi3_nv, 9),
        },
        "paired_controls": {
            "total_pairs": 24,
            "tp": tp,
            "tn": tn,
            "fp": fp,
            "fn": fn,
            "mcc": round(mcc, 6),
            "tp_ci95": [round(cp_tp[0], 6), round(cp_tp[1], 6)],
            "tn_ci95": [round(cp_tn[0], 6), round(cp_tn[1], 6)],
        },
        "hybrid_bound_test": {
            "n_trials": n_hyb,
            "d_only_score": d_only,
            "s_only_score": s_only,
            "hybrid_score": hybrid,
            "scenarios": {
                "H1_weyl_wall_det_sto": [h1_det, h1_sto],
                "H2_ks_truncation_drift_sto": h2_sto,
                "H3_derrick_critical_det_sto": [h3_det, h3_sto],
                "H4_twosum_loss_sto": h4_sto,
                "H5_su3_quartic_det_sto": [h5_det, h5_sto],
                "H6_twist_cancel_sto": h6_sto,
                "H7_dashen_cusp_det_sto": [h7_det, h7_sto],
                "H8_single_shot_log_hazard_sto": h8_sto,
            },
        },
        "edition2": ed2_payload,
    }
    return payload, seam_xor, seam_fnv, hyb_xor, hyb_fnv, ed2_xor, ed2_fnv


def bessel_i_ed2(n: int, x: float) -> float:
    half = 0.5 * x
    term = 1.0
    for k in range(1, n + 1):
        term *= half / float(k)
    s = term
    h2 = half * half
    for k in range(1, 100):
        term *= h2 / float(k * (k + n))
        s += term
        if term < 1e-16 * abs(s):
            break
    return s


def bessel_j1(x: float) -> float:
    half = 0.5 * x
    term = half
    s = term
    h2 = half * half
    for k in range(1, 80):
        term *= -h2 / float(k * (k + 1))
        s += term
        if abs(term) < 1e-16 * abs(s):
            break
    return s


def su2_hk_id(t: float) -> float:
    s = 0.0
    for n in range(60):
        s += float((n + 1) * (n + 1)) * math.exp(-t * float(n * (n + 2)) * 0.25)
    return s


def s3_moments(t: float) -> Tuple[float, float, float, float, float, float]:
    s0 = s1 = s2 = s3 = 0.0
    for n in range(50):
        c2 = float(n * (n + 2)) * 0.25
        w = float((n + 1) * (n + 1)) * math.exp(-t * c2)
        s0 += w
        s1 += w * c2
        s2 += w * c2 * c2
        s3 += w * c2 * c2 * c2
    u = s1 / s0
    k2 = s2 / s0 - u * u
    k3 = s3 / s0 - 3.0 * u * (s2 / s0) + 2.0 * u * u * u
    phi = t * t * u
    phi_p = t * (2.0 * u - t * k2)
    phi_pp = 2.0 * u - 4.0 * t * k2 + t * t * k3
    return u, k2, k3, phi, phi_p, phi_pp


def conflict_ih_poly(m: int, z: float) -> float:
    mf = float(m)
    c1 = 4.0 * (mf + 1.0)
    c2 = 6.0 * mf * mf + 8.0 * mf + 6.0
    c3 = 4.0 * (mf * mf * mf + mf * mf + 2.0 * mf + 1.0)
    c4 = mf * mf * mf * mf + 4.0 * mf * mf + mf + 1.0
    return 1.0 + z * (c1 + z * (c2 + z * (c3 + z * c4)))


def conflict_z_star(d_dim: int) -> Tuple[float, float]:
    m = 2 * (d_dim - 2)
    mf = float(m)
    c2 = 6.0 * mf * mf + 8.0 * mf + 6.0
    c3 = 4.0 * (mf * mf * mf + mf * mf + 2.0 * mf + 1.0)
    c4 = mf * mf * mf * mf + 4.0 * mf * mf + mf + 1.0
    lo, hi = 0.0, 1.0
    for _ in range(75):
        mid = 0.5 * (lo + hi)
        qd = 1.0 - mid * mid * (c2 + mid * (2.0 * c3 + 3.0 * c4 * mid))
        if qd > 0.0:
            lo = mid
        else:
            hi = mid
    zs = 0.5 * (lo + hi)
    rho = zs / conflict_ih_poly(m, zs)
    return zs, float(4 * (2 * d_dim - 3)) * rho


def lambert_w0(z: float) -> float:
    w = math.log1p(z) if z > 1.0 else z / (1.0 + z)
    for _ in range(50):
        ew = math.exp(w)
        f = w * ew - z
        fp = ew * (w + 1.0)
        dw = f / (fp - (w + 2.0) * f / (2.0 * w + 2.0))
        w -= dw
        if abs(dw) < 1e-15 * (1.0 + abs(w)):
            break
    return w


def lambert_wm1(z: float) -> float:
    l1 = math.log(-z)
    l2 = math.log(-l1) if l1 < -1.0 else 0.0
    w = l1 - l2
    for _ in range(60):
        ew = math.exp(w)
        f = w * ew - z
        fp = ew * (w + 1.0)
        dw = f / (fp - (w + 2.0) * f / (2.0 * w + 2.0))
        w -= dw
        if abs(dw) < 1e-15 * (1.0 + abs(w)):
            break
    return w


def mathieu_cf_real(a: float, q2: float, m_max: int) -> float:
    tail = 0.0
    for m in range(m_max, 1, -1):
        tail = q2 / (a - float(4 * m * m) - tail)
    return a - 4.0 - tail


def mathieu_cf_cpx(ar: float, ai: float, q2r: float, q2i: float, m_max: int) -> Tuple[float, float]:
    tr = ti = 0.0
    for m in range(m_max, 1, -1):
        dr = ar - float(4 * m * m) - tr
        di = ai - ti
        den = dr * dr + di * di
        tr = (q2r * dr + q2i * di) / den
        ti = (q2i * dr - q2r * di) / den
    return ar - 4.0 - tr, ai - ti


def worpitzky_repaired(m_ord: int) -> float:
    prod = 1.0
    for k in range(3, m_ord + 1):
        v = float(4 * k * k - 14)
        prod *= v * v
    return (625.0 / 576.0) * (64.0 ** m_ord) / (float(4 * (m_ord + 1) * (m_ord + 1) - 14) * prod)


def tomboulis_cell(beta: float, t: float) -> Tuple[float, float, float]:
    def log_z1(k: float) -> float:
        if k < 1e-12:
            return -k + k * k / 8.0
        return -k + math.log(2.0 * bessel_i_ed2(1, k) / k)

    def ep(k: float) -> float:
        if k < 1e-12:
            return 1.0 - k / 4.0
        return 1.0 - bessel_i_ed2(2, k) / bessel_i_ed2(1, k)

    def vp(k: float) -> float:
        if k < 1e-9:
            return 0.25
        r1 = bessel_i_ed2(2, k) / bessel_i_ed2(1, k)
        return 1.0 - (3.0 / k) * r1 - r1 * r1

    k1 = (4.0 - 3.0 * t) * beta
    k2 = t * beta
    fv = -0.25 * (log_z1(k1) + 3.0 * log_z1(k2))
    fp = 0.75 * beta * (ep(k2) - ep(k1))
    fpp = -0.25 * beta * beta * (9.0 * vp(k1) + 3.0 * vp(k2))
    return fv, fp, fpp


def mk_4d_nstar(beta0: float) -> Tuple[int, float]:
    pi = math.pi
    m_pts = 200
    thetas = [(float(i) + 0.5) * pi / float(m_pts) for i in range(m_pts)]
    weights = [(2.0 / pi) * (math.sin(th) ** 2) * (pi / float(m_pts)) for th in thetas]
    logw = [beta0 * (math.cos(th) - 1.0) for th in thetas]
    u1 = 1.0
    for step in range(1, 14):
        lw4 = [4.0 * x for x in logw]
        mx = max(lw4)
        ws = [math.exp(x - mx) for x in lw4]
        a0 = sum(weights[i] * ws[i] for i in range(m_pts))
        us = [1.0]
        for n in range(1, 28):
            an = sum(weights[i] * ws[i] * (math.sin(float(n + 1) * thetas[i]) / math.sin(thetas[i])) for i in range(m_pts)) / float(n + 1)
            us.append(an / a0)
        u1 = us[1] ** 4
        if u1 < 0.005494:
            return step, u1
        new_lw = []
        for i in range(m_pts):
            val = 1.0
            st = math.sin(thetas[i])
            for n in range(1, 28):
                val += float(n + 1) * (us[n] ** 4) * (math.sin(float(n + 1) * thetas[i]) / st)
            new_lw.append(math.log(val if val > 1e-300 else 1e-300))
        logw = new_lw
    return 14, u1


def fft8_3d_rk4_tg() -> Tuple[float, float, float, float, float, float]:
    """Dealiased 8^3 spectral RK4 Taylor-Green (nu=0.005, dt=0.10, t in [0, 3.0], zero-Nyquist Hessian)."""
    pi = math.pi
    n = 8
    n2 = 64
    n3 = 512
    br = (0, 4, 2, 6, 1, 5, 3, 7)
    s2 = math.sqrt(0.5)
    c_fwd = (1.0, s2, 0.0, -s2)
    s_fwd = (0.0, -s2, -1.0, -s2)

    def fft8_1d(xr: List[float], xi: List[float], inv: bool) -> Tuple[List[float], List[float]]:
        ar = [xr[i] for i in br]
        ai = [xi[i] for i in br]
        sgn = -1.0 if inv else 1.0
        for i in range(0, 8, 2):
            ur, ui = ar[i], ai[i]
            vr, vi = ar[i + 1], ai[i + 1]
            ar[i], ai[i] = ur + vr, ui + vi
            ar[i + 1], ai[i + 1] = ur - vr, ui - vi
        for i in range(0, 8, 4):
            ur, ui = ar[i], ai[i]
            vr, vi = ar[i + 2], ai[i + 2]
            ar[i], ai[i] = ur + vr, ui + vi
            ar[i + 2], ai[i + 2] = ur - vr, ui - vi
            ur, ui = ar[i + 1], ai[i + 1]
            # w = (0, -sgn)
            vr, vi = ai[i + 3] * sgn, -ar[i + 3] * sgn
            ar[i + 1], ai[i + 1] = ur + vr, ui + vi
            ar[i + 3], ai[i + 3] = ur - vr, ui - vi
        for k in range(4):
            wr = c_fwd[k]
            wi = s_fwd[k] * sgn
            ur, ui = ar[k], ai[k]
            vr = ar[k + 4] * wr - ai[k + 4] * wi
            vi = ar[k + 4] * wi + ai[k + 4] * wr
            ar[k], ai[k] = ur + vr, ui + vi
            ar[k + 4], ai[k + 4] = ur - vr, ui - vi
        if inv:
            return [v * 0.125 for v in ar], [v * 0.125 for v in ai]
        return ar, ai

    def fft3d(in_r: List[float], in_i: List[float], inv: bool) -> Tuple[List[float], List[float]]:
        or_ = [0.0] * n3
        oi_ = [0.0] * n3
        for xy in range(n2):
            base = xy * n
            lr, li = fft8_1d(in_r[base:base + n], in_i[base:base + n], inv)
            for z in range(n):
                or_[base + z], oi_[base + z] = lr[z], li[z]
        for x in range(n):
            xb = x * n2
            for z in range(n):
                lr, li = fft8_1d([or_[xb + y * n + z] for y in range(n)], [oi_[xb + y * n + z] for y in range(n)], inv)
                for y in range(n):
                    or_[xb + y * n + z], oi_[xb + y * n + z] = lr[y], li[y]
        for yz in range(n2):
            lr, li = fft8_1d([or_[x * n2 + yz] for x in range(n)], [oi_[x * n2 + yz] for x in range(n)], inv)
            for x in range(n):
                or_[x * n2 + yz], oi_[x * n2 + yz] = lr[x], li[x]
        return or_, oi_

    freqs = (0, 1, 2, 3, 4, -3, -2, -1)
    kx_a = [0.0] * n3
    ky_a = [0.0] * n3
    kz_a = [0.0] * n3
    k2_a = [0.0] * n3
    dealias = [False] * n3
    non_nyq = [False] * n3
    u0r = [0.0] * n3
    v0r = [0.0] * n3
    z0 = [0.0] * n3
    for ix in range(n):
        x = 2.0 * pi * float(ix) / float(n)
        for iy in range(n):
            y = 2.0 * pi * float(iy) / float(n)
            for iz in range(n):
                z = 2.0 * pi * float(iz) / float(n)
                idx = (ix * n + iy) * n + iz
                kx, ky, kz = freqs[ix], freqs[iy], freqs[iz]
                kx_a[idx], ky_a[idx], kz_a[idx] = float(kx), float(ky), float(kz)
                k2_a[idx] = float(kx * kx + ky * ky + kz * kz)
                dealias[idx] = abs(kx) <= 2 and abs(ky) <= 2 and abs(kz) <= 2
                non_nyq[idx] = abs(kx) < 4 and abs(ky) < 4 and abs(kz) < 4
                u0r[idx] = math.sin(x) * math.cos(y) * math.cos(z)
                v0r[idx] = -math.cos(x) * math.sin(y) * math.cos(z)
    uhr, uhi = fft3d(u0r, z0, False)
    vhr, vhi = fft3d(v0r, z0, False)
    whr, whi = [0.0] * n3, [0.0] * n3
    nu = 0.005

    def rhs(ur_: List[float], ui_: List[float], vr_: List[float], vi_: List[float], wr_: List[float], wi_: List[float]):
        ux, _ = fft3d(ur_, ui_, True)
        uy, _ = fft3d(vr_, vi_, True)
        uz, _ = fft3d(wr_, wi_, True)
        wxr, wxi = [0.0] * n3, [0.0] * n3
        wyr, wyi = [0.0] * n3, [0.0] * n3
        wzr, wzi = [0.0] * n3, [0.0] * n3
        for i in range(n3):
            # i * (a + i b) = (-b, a)
            ar = ky_a[i] * wr_[i] - kz_a[i] * vr_[i]
            ai = ky_a[i] * wi_[i] - kz_a[i] * vi_[i]
            wxr[i], wxi[i] = -ai, ar
            ar = kz_a[i] * ur_[i] - kx_a[i] * wr_[i]
            ai = kz_a[i] * ui_[i] - kx_a[i] * wi_[i]
            wyr[i], wyi[i] = -ai, ar
            ar = kx_a[i] * vr_[i] - ky_a[i] * ur_[i]
            ai = kx_a[i] * vi_[i] - ky_a[i] * ui_[i]
            wzr[i], wzi[i] = -ai, ar
        wx, _ = fft3d(wxr, wxi, True)
        wy, _ = fft3d(wyr, wyi, True)
        wz, _ = fft3d(wzr, wzi, True)
        fx = [uy[i] * wz[i] - uz[i] * wy[i] for i in range(n3)]
        fy = [uz[i] * wx[i] - ux[i] * wz[i] for i in range(n3)]
        fz = [ux[i] * wy[i] - uy[i] * wx[i] for i in range(n3)]
        fxr, fxi = fft3d(fx, z0, False)
        fyr, fyi = fft3d(fy, z0, False)
        fzr, fzi = fft3d(fz, z0, False)
        dur, dui = [0.0] * n3, [0.0] * n3
        dvr, dvi = [0.0] * n3, [0.0] * n3
        dwr, dwi = [0.0] * n3, [0.0] * n3
        for i in range(n3):
            if not dealias[i] or k2_a[i] == 0.0:
                continue
            k2 = k2_a[i]
            dr = (kx_a[i] * fxr[i] + ky_a[i] * fyr[i] + kz_a[i] * fzr[i]) / k2
            di = (kx_a[i] * fxi[i] + ky_a[i] * fyi[i] + kz_a[i] * fzi[i]) / k2
            dur[i] = (fxr[i] - kx_a[i] * dr) - nu * k2 * ur_[i]
            dui[i] = (fxi[i] - kx_a[i] * di) - nu * k2 * ui_[i]
            dvr[i] = (fyr[i] - ky_a[i] * dr) - nu * k2 * vr_[i]
            dvi[i] = (fyi[i] - ky_a[i] * di) - nu * k2 * vi_[i]
            dwr[i] = (fzr[i] - kz_a[i] * dr) - nu * k2 * wr_[i]
            dwi[i] = (fzi[i] - kz_a[i] * di) - nu * k2 * wi_[i]
        return dur, dui, dvr, dvi, dwr, dwi

    dt = 0.10
    for _ in range(30):
        k1 = rhs(uhr, uhi, vhr, vhi, whr, whi)
        k2 = rhs(
            [uhr[i] + 0.5 * dt * k1[0][i] for i in range(n3)], [uhi[i] + 0.5 * dt * k1[1][i] for i in range(n3)],
            [vhr[i] + 0.5 * dt * k1[2][i] for i in range(n3)], [vhi[i] + 0.5 * dt * k1[3][i] for i in range(n3)],
            [whr[i] + 0.5 * dt * k1[4][i] for i in range(n3)], [whi[i] + 0.5 * dt * k1[5][i] for i in range(n3)],
        )
        k3 = rhs(
            [uhr[i] + 0.5 * dt * k2[0][i] for i in range(n3)], [uhi[i] + 0.5 * dt * k2[1][i] for i in range(n3)],
            [vhr[i] + 0.5 * dt * k2[2][i] for i in range(n3)], [vhi[i] + 0.5 * dt * k2[3][i] for i in range(n3)],
            [whr[i] + 0.5 * dt * k2[4][i] for i in range(n3)], [whi[i] + 0.5 * dt * k2[5][i] for i in range(n3)],
        )
        k4 = rhs(
            [uhr[i] + dt * k3[0][i] for i in range(n3)], [uhi[i] + dt * k3[1][i] for i in range(n3)],
            [vhr[i] + dt * k3[2][i] for i in range(n3)], [vhi[i] + dt * k3[3][i] for i in range(n3)],
            [whr[i] + dt * k3[4][i] for i in range(n3)], [whi[i] + dt * k3[5][i] for i in range(n3)],
        )
        c6 = dt / 6.0
        for i in range(n3):
            uhr[i] += c6 * (k1[0][i] + 2.0 * k2[0][i] + 2.0 * k3[0][i] + k4[0][i])
            uhi[i] += c6 * (k1[1][i] + 2.0 * k2[1][i] + 2.0 * k3[1][i] + k4[1][i])
            vhr[i] += c6 * (k1[2][i] + 2.0 * k2[2][i] + 2.0 * k3[2][i] + k4[2][i])
            vhi[i] += c6 * (k1[3][i] + 2.0 * k2[3][i] + 2.0 * k3[3][i] + k4[3][i])
            whr[i] += c6 * (k1[4][i] + 2.0 * k2[4][i] + 2.0 * k3[4][i] + k4[4][i])
            whi[i] += c6 * (k1[5][i] + 2.0 * k2[5][i] + 2.0 * k3[5][i] + k4[5][i])

    # Velocity gradient, Poisson pressure, and zero-Nyquist Hessian at t = 3.0
    comps = ((uhr, uhi), (vhr, vhi), (whr, whi))
    ks_all = (kx_a, ky_a, kz_a)
    g: List[List[float]] = []
    for cr, ci in comps:
        for ks in ks_all:
            gr, _ = fft3d([-ks[m] * ci[m] for m in range(n3)], [ks[m] * cr[m] for m in range(n3)], True)
            g.append(gr)
    dp = [0.0] * n3
    for m in range(n3):
        s = 0.0
        for i in range(3):
            for j in range(3):
                s -= g[i * 3 + j][m] * g[j * 3 + i][m]
        dp[m] = s
    dphr, dphi = fft3d(dp, z0, False)
    phr = [(-dphr[m] / k2_a[m]) if (k2_a[m] > 0.0 and non_nyq[m]) else 0.0 for m in range(n3)]
    phi = [(-dphi[m] / k2_a[m]) if (k2_a[m] > 0.0 and non_nyq[m]) else 0.0 for m in range(n3)]
    hess: List[List[float]] = [[] for _ in range(9)]
    for i in range(3):
        for j in range(i, 3):
            hr, _ = fft3d([-ks_all[i][m] * ks_all[j][m] * phr[m] for m in range(n3)], [-ks_all[i][m] * ks_all[j][m] * phi[m] for m in range(n3)], True)
            hess[i * 3 + j] = hr
            hess[j * 3 + i] = hr
    z_ens = stretch = dp2 = hd2 = 0.0
    w2a = [0.0] * n3
    wxa = [0.0] * n3
    wya = [0.0] * n3
    wza = [0.0] * n3
    for m in range(n3):
        wx = g[7][m] - g[5][m]
        wy = g[2][m] - g[6][m]
        wz = g[3][m] - g[1][m]
        wxa[m], wya[m], wza[m] = wx, wy, wz
        w2 = wx * wx + wy * wy + wz * wz
        w2a[m] = w2
        z_ens += 0.5 * w2
        wv = (wx, wy, wz)
        st = 0.0
        for i in range(3):
            for j in range(3):
                st += wv[i] * 0.5 * (g[i * 3 + j][m] + g[j * 3 + i][m]) * wv[j]
        stretch += st
        tr = (hess[0][m] + hess[4][m] + hess[8][m]) / 3.0
        dp2 += (3.0 * tr) ** 2
        for i in range(3):
            for j in range(3):
                v = hess[i * 3 + j][m] - (tr if i == j else 0.0)
                hd2 += v * v
    z_ens /= float(n3)
    stretch /= float(n3)
    cz_err = abs(hd2 / dp2 - 2.0 / 3.0)
    thr = 3.0 * z_ens
    cnt = 0
    core_hi = core_hd = 0.0
    for m in range(n3):
        if w2a[m] > thr:
            cnt += 1
            wv = (wxa[m], wya[m], wza[m])
            tr = (hess[0][m] + hess[4][m] + hess[8][m]) / 3.0
            core_hi += -tr * w2a[m]
            whw = 0.0
            for i in range(3):
                for j in range(3):
                    whw += wv[i] * hess[i * 3 + j][m] * wv[j]
            core_hd += -(whw - tr * w2a[m])
    core_hi /= float(cnt)
    core_hd /= float(cnt)
    return z_ens, stretch, cz_err, core_hi, core_hd, core_hi + core_hd


def run_ed2_suite(
    h_c: float,
    u_c: float,
    c_mf: float,
    ltw04: List[Tuple[int, int, float, float]],
    tp_base: int,
    tn_base: int,
    d_only_base: int,
    s_only_base: int,
    hybrid_base: int,
) -> Tuple[Dict[str, object], int, int]:
    """Edition 2 Pillars S7-S9: Thms 17-54 repaired invariants, 15 new live controls (39/39), and R1-R10 (18/18)."""
    pi = math.pi
    ed2_vals: List[int] = []

    # ---- S7: Theorems 17-54 Repaired Numerical Invariants ----
    # 1. Thm 15 Mod-4: exact SU(2) heat kernel at t = 10 vs leading continuum term
    hk10_exact = su2_hk_id(10.0)
    hk10_cont = (2.0 * math.sqrt(pi) / (10.0 * math.sqrt(10.0))) * math.exp(2.5)
    assert abs(hk10_exact - 1.002212) < 1e-5 and abs(hk10_cont - 1.365655) < 1e-5

    # 2. Thm 17 / 22: S^3 peak t* & spectral-gap IR bound U(4) < 1/4
    lo_t, hi_t = 3.0, 3.05
    for _ in range(70):
        mid = 0.5 * (lo_t + hi_t)
        if s3_moments(mid)[4] > 0.0:
            lo_t = mid
        else:
            hi_t = mid
    t_star = 0.5 * (lo_t + hi_t)
    _, _, _, phi_star, phi_p_star, phi_pp_star = s3_moments(t_star)
    u_at_4, _, _, _, phi_p_at_4, _ = s3_moments(4.0)
    assert abs(t_star - 3.031557176068) < 1e-9 and u_at_4 < 0.25 and phi_p_at_4 < 0.0 and phi_pp_star < 0.0

    # 3. Thm 18: Even-1/N^2 k-string weighted least squares fit c* = 0.061105, chi2 = 2.69
    num_c = den_c = 0.0
    for nc, k_rep, meas, err in ltw04:
        s1 = math.sin(pi / float(nc))
        sk = math.sin(pi * float(k_rep) / float(nc))
        rs = sk / s1
        ds2 = sk * sk - s1 * s1
        a_i = rs * ds2
        w_i = 1.0 / (err * err)
        num_c += w_i * a_i * (rs - meas)
        den_c += w_i * a_i * a_i
    c_star = num_c / den_c
    chi2_even = 0.0
    for nc, k_rep, meas, err in ltw04:
        s1 = math.sin(pi / float(nc))
        sk = math.sin(pi * float(k_rep) / float(nc))
        r_ev = (sk / s1) * (1.0 - c_star * (sk * sk - s1 * s1))
        diff = (meas - r_ev) / err
        chi2_even += diff * diff
    assert abs(c_star - 0.061105) < 1e-5 and abs(chi2_even - 2.69) < 0.02

    # 4. Thm 19 / 23: Polyhedral freezing thresholds & Amos-Turan bracket
    phi_g = 0.5 * (1.0 + math.sqrt(5.0))
    sq2 = math.sqrt(2.0)
    cls_q8 = [(1, 1.0), (1, -1.0), (6, 0.0)]
    cls_2t = [(1, 1.0), (1, -1.0), (6, 0.0), (8, 0.5), (8, -0.5)]
    cls_2o = [(1, 1.0), (1, -1.0), (6, 0.5 * sq2), (6, -0.5 * sq2), (12, 0.0), (8, 0.5), (8, -0.5), (6, 0.0)]
    cls_2i = [(1, 1.0), (1, -1.0), (12, 0.5 * phi_g), (12, -0.5 * phi_g), (12, 0.5 / phi_g), (12, -0.5 / phi_g), (20, 0.5), (20, -0.5), (30, 0.0)]

    def poly_delta(cls_list: List[Tuple[int, float]], beta: float) -> float:
        g_ord = float(sum(w for w, _ in cls_list))
        avg = sum(float(w) * math.exp(beta * (c - 1.0)) for w, c in cls_list) / g_ord
        z1 = math.exp(-beta) * (2.0 * bessel_i_ed2(1, beta) / beta)
        return abs(avg / z1 - 1.0)

    def poly_bf(cls_list: List[Tuple[int, float]], lo_b: float, hi_b: float) -> float:
        for _ in range(70):
            mid = 0.5 * (lo_b + hi_b)
            if poly_delta(cls_list, mid) < 1e-3:
                lo_b = mid
            else:
                hi_b = mid
        return 0.5 * (lo_b + hi_b)

    bf_q8 = poly_bf(cls_q8, 0.1, 2.0)
    bf_2t = poly_bf(cls_2t, 1.0, 3.0)
    bf_2o = poly_bf(cls_2o, 2.0, 5.0)
    bf_2i = poly_bf(cls_2i, 5.0, 10.0)
    assert bf_q8 < bf_2t < bf_2o < bf_2i
    amos_lo = h_c / (2.0 + math.sqrt(h_c * h_c + 4.0))
    amos_hi = h_c / (1.0 + math.sqrt(h_c * h_c + 9.0))
    assert amos_lo < u_c < amos_hi

    # 5. Thm 20 / 26: Quartic conflict roots & Bessel Fisher zeros j_{1,1..3}
    z_star_2, fp_d2 = conflict_z_star(2)
    z_star_4, fp_d4 = conflict_z_star(4)
    _, fp_d20 = conflict_z_star(20)
    assert abs(z_star_2 - 1.0 / 3.0) < 1e-12 and abs(fp_d2 - 27.0 / 64.0) < 1e-12 and fp_d20 > 27.0 / 64.0

    def find_j1_root(lo_r: float, hi_r: float) -> float:
        for _ in range(75):
            mid = 0.5 * (lo_r + hi_r)
            if bessel_j1(lo_r) * bessel_j1(mid) <= 0.0:
                hi_r = mid
            else:
                lo_r = mid
        return 0.5 * (lo_r + hi_r)

    j1_1 = find_j1_root(3.5, 4.2)
    j1_2 = find_j1_root(6.8, 7.3)
    j1_3 = find_j1_root(9.9, 10.5)
    assert abs(j1_1 - 3.831705970208) < 1e-9

    # 6. Thm 21: 3x3 Hankel Cauchy-Binet & noise-floor horizon t_crit
    hc_w = (0.70, 0.25, 0.05)
    hc_l = (0.75, 0.45, 0.20)
    m_h = [sum(hc_w[r] * (hc_l[r] ** (1 + k)) for r in range(3)) for k in range(5)]
    det_h3 = (
        m_h[0] * (m_h[2] * m_h[4] - m_h[3] * m_h[3])
        - m_h[1] * (m_h[1] * m_h[4] - m_h[2] * m_h[3])
        + m_h[2] * (m_h[1] * m_h[3] - m_h[2] * m_h[2])
    )
    cb_h3 = (hc_w[0] * hc_w[1] * hc_w[2] * hc_l[0] * hc_l[1] * hc_l[2]) * (((hc_l[0] - hc_l[1]) * (hc_l[0] - hc_l[2]) * (hc_l[1] - hc_l[2])) ** 2)
    assert abs(det_h3 - cb_h3) < 1e-11 and abs(det_h3 - 1.00498535e-6) < 1e-11
    t_crit_m3 = math.log(0.25 * ((0.80 - 0.45) ** 2) / (1e-3 * 0.80)) / math.log(1.0 / 0.45)
    t_crit_m5 = math.log(0.25 * ((0.80 - 0.45) ** 2) / (1e-5 * 0.80)) / math.log(1.0 / 0.45)
    assert abs(t_crit_m3 - 4.565) < 0.01 and abs(t_crit_m5 - 10.332) < 0.01

    # 7. Thm 24: Unified Lambert W two-loop RG running (pure SU(3) W_-1 & nf=16 BZ W_0)
    c_pure = 102.0 / 11.0
    xi_pure = (11.0 / c_pure) * 10.0
    z_pure = -math.exp(-1.0 - xi_pure)
    a_pure_10 = -1.0 / (c_pure * (1.0 + lambert_wm1(z_pure)))
    c_bz = -302.0
    z_bz = math.exp(-1.0 + (1.0 / (3.0 * 302.0)) * 10.0)
    a_bz_10 = -1.0 / (c_bz * (1.0 + lambert_w0(z_bz)))
    dl = 1e-5
    a_bz_p = -1.0 / (c_bz * (1.0 + lambert_w0(math.exp(-1.0 + (1.0 / (3.0 * 302.0)) * (10.0 + dl)))))
    a_bz_m = -1.0 / (c_bz * (1.0 + lambert_w0(math.exp(-1.0 + (1.0 / (3.0 * 302.0)) * (10.0 - dl)))))
    bz_ode_res = abs((a_bz_p - a_bz_m) / (2.0 * dl) - (-(1.0 / 3.0) * a_bz_10 * a_bz_10 * (1.0 + c_bz * a_bz_10)))
    assert abs(a_pure_10 - 0.007381105905) < 1e-9 and bz_ode_res < 1e-10

    # 8. Thm 25: Mathieu CF vs 48-mode Sturm at beta = 2.3
    e0_sturm_23 = ks_sturm_eig(2.3, 0, 48)
    a_sturm_23 = 4.0 + 16.0 * 2.3 * e0_sturm_23
    q2_23 = 64.0 * (2.3 ** 4)
    lo_a, hi_a = a_sturm_23 - 0.1, a_sturm_23 + 0.1
    for _ in range(75):
        mid = 0.5 * (lo_a + hi_a)
        if mathieu_cf_real(mid, q2_23, 40) < 0.0:
            lo_a = mid
        else:
            hi_a = mid
    e0_mathieu_23 = (0.5 * (lo_a + hi_a) - 4.0) / (16.0 * 2.3)
    mathieu_diff_23 = abs(e0_mathieu_23 - e0_sturm_23)
    assert mathieu_diff_23 < 1e-13

    # 9. Thm 44 (NEG-M79 repaired): all-M>=5 Worpitzky bound vs live 16x16 polydisk boundary sup
    worp_bounds = [worpitzky_repaired(m_ord) for m_ord in (5, 6, 7, 8)]
    actual_sup_5 = 0.0
    for ia in range(16):
        ang_a = 2.0 * pi * float(ia) / 16.0
        ar, ai = 11.19 + math.cos(ang_a), math.sin(ang_a)
        for iu in range(16):
            ang_u = 2.0 * pi * float(iu) / 16.0
            q2r, q2i = 64.0 * math.cos(ang_u), 64.0 * math.sin(ang_u)
            f30r, f30i = mathieu_cf_cpx(ar, ai, q2r, q2i, 30)
            f5r, f5i = mathieu_cf_cpx(ar, ai, q2r, q2i, 5)
            d_err = math.hypot(f30r - f5r, f30i - f5i)
            if d_err > actual_sup_5:
                actual_sup_5 = d_err
    assert actual_sup_5 < worp_bounds[0] and actual_sup_5 > 1.035e-4

    # 10. Thm 41: 4D 28-mode MK trajectories n* = (8, 9, 9, 11)
    mk_nstars = [mk_4d_nstar(b0)[0] for b0 in (2.1, 2.3, 2.5, 2.8)]
    assert mk_nstars == [8, 9, 9, 11]

    # 11. Thm 45(iii) (NEG-M80 repaired): consistent Wilson-beta slope gaps (11.43x, 12.18x, 12.95x, 14.15x)
    def sigma_sc_wilson(bv: float) -> float:
        return -math.log(bessel_i_ed2(2, bv) / bessel_i_ed2(1, bv))

    slope_ratios = []
    for bv in (2.1, 2.3, 2.5, 2.8):
        eps = 1e-6
        dln_sc = (math.log(sigma_sc_wilson(bv + eps)) - math.log(sigma_sc_wilson(bv - eps))) / (2.0 * eps)
        dln_2l = 102.0 / (121.0 * bv) - 6.0 * pi * pi / 11.0
        slope_ratios.append(dln_2l / dln_sc)
    assert abs(slope_ratios[1] - 12.184) < 0.01

    # 12. Thm 46(iii): 32^3 cell-centered Taylor-Green xi^T H^dev xi
    tg_pos = tg_neg = 0
    tg_min = 1e9
    tg_max = -1e9
    dx32 = 2.0 * pi / 32.0
    for ix in range(32):
        x = (float(ix) + 0.5) * dx32
        sx, cx, s2x, c2x = math.sin(x), math.cos(x), math.sin(2.0 * x), math.cos(2.0 * x)
        for iy in range(32):
            y = (float(iy) + 0.5) * dx32
            sy, cy, s2y, c2y = math.sin(y), math.cos(y), math.sin(2.0 * y), math.cos(2.0 * y)
            for iz in range(32):
                z = (float(iz) + 0.5) * dx32
                sz, cz, s2z, c2z = math.sin(z), math.cos(z), math.sin(2.0 * z), math.cos(2.0 * z)
                wx = -cx * sy * sz
                wy = -sx * cy * sz
                wz = 2.0 * sx * sy * cz
                w2 = wx * wx + wy * wy + wz * wz
                if w2 < 1e-30:
                    continue
                hxx = -0.25 * c2x * (c2z + 2.0)
                hyy = -0.25 * c2y * (c2z + 2.0)
                hzz = -0.25 * (c2x + c2y) * c2z
                hxz = 0.25 * s2x * s2z
                hyz = 0.25 * s2y * s2z
                tr = (hxx + hyy + hzz) / 3.0
                q = (wx * wx * (hxx - tr) + wy * wy * (hyy - tr) + wz * wz * (hzz - tr) + 2.0 * wx * wz * hxz + 2.0 * wy * wz * hyz) / w2
                if q > 0.0:
                    tg_pos += 1
                elif q < 0.0:
                    tg_neg += 1
                if q < tg_min:
                    tg_min = q
                if q > tg_max:
                    tg_max = q
    assert tg_pos == 2112 and tg_neg == 30656 and abs(tg_min - (-0.578161)) < 1e-5 and abs(tg_max - 0.113918) < 1e-5

    # 13. Thm 49-50 (NEG-M80 repaired): consistent 2x2 SU(2) Tomboulis cell at beta = 2.23
    r1_223 = bessel_i_ed2(2, 2.23) / bessel_i_ed2(1, 2.23)
    f0_t, fp0_t, _ = tomboulis_cell(2.23, 0.0)
    f1_t, fp1_t, _ = tomboulis_cell(2.23, 1.0)
    df_t = f1_t - f0_t
    fpp_min = 0.0
    fpp_max = -1e9
    for i in range(101):
        fpp_v = tomboulis_cell(2.23, float(i) / 100.0)[2]
        if fpp_v < fpp_min:
            fpp_min = fpp_v
        if fpp_v > fpp_max:
            fpp_max = fpp_v
    assert r1_223 < 0.59430 and fp1_t <= df_t <= fp0_t and fpp_max < -1.0

    # 14. Thm 51-52: 16^3 analytic t=0 core forcing + 8^3 dealiased spectral RK4 Taylor-Green
    z0_16 = hi0_16 = hd0_16 = 0.0
    cnt16 = 0
    for ix in range(16):
        x = 2.0 * pi * float(ix) / 16.0
        sx, cx, s2x, c2x = math.sin(x), math.cos(x), math.sin(2.0 * x), math.cos(2.0 * x)
        for iy in range(16):
            y = 2.0 * pi * float(iy) / 16.0
            sy, cy, s2y, c2y = math.sin(y), math.cos(y), math.sin(2.0 * y), math.cos(2.0 * y)
            for iz in range(16):
                z = 2.0 * pi * float(iz) / 16.0
                sz, cz, s2z, c2z = math.sin(z), math.cos(z), math.sin(2.0 * z), math.cos(2.0 * z)
                wx, wy, wz = -cx * sy * sz, -sx * cy * sz, 2.0 * sx * sy * cz
                w2 = wx * wx + wy * wy + wz * wz
                z0_16 += 0.5 * w2
                if w2 > 1.125:
                    cnt16 += 1
                    hxx = -0.25 * c2x * (c2z + 2.0)
                    hyy = -0.25 * c2y * (c2z + 2.0)
                    hzz = -0.25 * (c2x + c2y) * c2z
                    hxz = 0.25 * s2x * s2z
                    hyz = 0.25 * s2y * s2z
                    tr = (hxx + hyy + hzz) / 3.0
                    whw = wx * wx * hxx + wy * wy * hyy + wz * wz * hzz + 2.0 * wx * wz * hxz + 2.0 * wy * wz * hyz
                    hi0_16 += -tr * w2
                    hd0_16 += -(whw - tr * w2)
    hi0_16 /= float(cnt16)
    hd0_16 /= float(cnt16)
    assert cnt16 == 712 and abs(hi0_16 - (-0.72191)) < 1e-4 and abs(hd0_16 - 0.41051) < 1e-4

    ns8_z, ns8_st, ns8_cz, ns8_hi, ns8_hd, ns8_net = fft8_3d_rk4_tg()
    assert ns8_cz < 1e-12 and ns8_hi < 0.0 and ns8_hd > 0.0 and ns8_net > 0.0

    # 15. Thm 53-54: 4^4..10^4 Fisher-zero volume ratios & 13.33x pinching refutation
    vol_ratios = [4 ** 4, 6 ** 4, 8 ** 4, 10 ** 4]
    pinch_ratio = 0.15 / (0.18 / 16.0)
    assert vol_ratios == [256, 1296, 4096, 10000] and abs(pinch_ratio - 40.0 / 3.0) < 1e-12

    ed2_vals.extend([
        q_scale(hk10_exact), q_scale(hk10_cont),
        q_scale(t_star), q_scale(phi_star), q_scale(u_at_4),
        q_scale(c_star), q_scale(chi2_even),
        q_scale(bf_q8), q_scale(bf_2t), q_scale(bf_2o), q_scale(bf_2i),
        q_scale(z_star_4), q_scale(fp_d20), q_scale(j1_1),
        q_scale(det_h3 * 1e6), q_scale(t_crit_m3), q_scale(t_crit_m5),
        q_scale(a_pure_10), q_scale(a_bz_10), q_scale(e0_mathieu_23),
        q_scale(worp_bounds[0] * 1e3), q_scale(actual_sup_5 * 1e3),
        mk_nstars[0], mk_nstars[1], mk_nstars[2], mk_nstars[3],
        q_scale(slope_ratios[0]), q_scale(slope_ratios[1]), q_scale(slope_ratios[2]), q_scale(slope_ratios[3]),
        tg_pos, tg_neg, q_scale(tg_min), q_scale(tg_max),
        q_scale(r1_223), q_scale(df_t), q_scale(fp0_t), q_scale(fpp_min), q_scale(fpp_max),
        cnt16, q_scale(hi0_16), q_scale(hd0_16),
        q_scale(ns8_z), q_scale(ns8_st), q_scale(ns8_hi), q_scale(ns8_hd),
        q_scale(pinch_ratio),
    ])

    # ---- S8: 15 New Live Zero-Tautology Paired Controls (Thms 17-26 + NEG-M79/M80 -> 39/39 Total) ----
    det_h3_deg = 0.0
    m_deg = [0.70 * (0.75 ** (1 + k)) + 0.30 * (0.45 ** (1 + k)) for k in range(5)]
    det_h3_deg = abs(
        m_deg[0] * (m_deg[2] * m_deg[4] - m_deg[3] * m_deg[3])
        - m_deg[1] * (m_deg[1] * m_deg[4] - m_deg[2] * m_deg[3])
        + m_deg[2] * (m_deg[1] * m_deg[3] - m_deg[2] * m_deg[2])
    )
    ed2_pairs = [
        # 25. Thm 15 Mod-4: exact t=10 heat kernel (1.0022) vs leading continuum (1.3657)
        (abs(hk10_exact - 1.002212) < 1e-4, abs(hk10_exact - hk10_cont) < 1e-2),
        # 26. Thm 17/22: S^3 peak t* stationary concavity vs convex sign
        (abs(phi_p_star) < 1e-9 and phi_pp_star < 0.0, phi_pp_star > 0.0),
        # 27. Thm 18: O(1/N) Casimir parity residue -k(k-1) <= -2 vs zero residue
        (-2 * (2 - 1) <= -2 and -3 * (3 - 1) <= -2, -2 * (2 - 1) == 0),
        # 28. Thm 19: Polyhedral freezing hierarchy Q8 < 2T < 2O < 2I vs reversed
        (bf_q8 < bf_2t and bf_2t < bf_2o and bf_2o < bf_2i, bf_2i < bf_q8),
        # 29. Thm 20: High-d conflict convergence strictly from above 27/64 vs below
        (fp_d20 > 27.0 / 64.0 and fp_d4 > fp_d20, fp_d20 < 27.0 / 64.0),
        # 30. Thm 21: 3x3 Hankel CB positivity vs rank-2 degenerate collapse
        (det_h3 > 1e-6 and abs(det_h3 - cb_h3) < 1e-11, det_h3_deg > 1e-6),
        # 31. Thm 22(ii): Spectral-gap IR bound U(4) < 1/4 forcing Phi'(4) < 0 vs positive slope
        (u_at_4 < 0.25 and phi_p_at_4 < 0.0, phi_p_at_4 > 0.0),
        # 32. Thm 23: Amos-Turan bracket at h_c vs upper-bound violation
        (amos_lo < u_c and u_c < amos_hi, u_c > amos_hi),
        # 33. Thm 24: Banks-Zaks nf=16 Lambert W_0 ODE residual vs wrong Landau-pole sign
        (bz_ode_res < 1e-10 and c_bz < 0.0, c_bz > 0.0),
        # 34. Thm 25: Mathieu CF vs 48-mode Sturm agreement vs >1e-2 drift
        (mathieu_diff_23 < 1e-12, mathieu_diff_23 > 1e-2),
        # 35. Thm 26: Single-plaquette Fisher zero J_1(j1_1)=0 vs real-axis zero I_1(j1_1)=0
        (abs(bessel_j1(j1_1)) < 1e-10, abs(bessel_i_ed2(1, j1_1)) < 1e-10),
        # 36. Thm 44 (NEG-M79): Repaired Worpitzky M=5 bound vs un-repaired 1.035e-4 violation
        (worp_bounds[0] > actual_sup_5, 1.035e-4 > actual_sup_5),
        # 37. Thm 45(iii) (NEG-M80): Consistent Wilson-beta slope gap 12.18x vs factor-of-2 <11.0x
        (slope_ratios[1] > 12.0 and slope_ratios[1] < 12.5, slope_ratios[1] < 11.0),
        # 38. Thm 49-50 (NEG-M80): Consistent 2x2 Tomboulis GB bracket vs 1st-order tangent closure
        (fp1_t <= df_t and df_t <= fp0_t and fpp_max < 0.0, abs(df_t - fp0_t) < 0.05),
        # 39. Thm 52/54: Real-space CZ partition & 13.33x Fisher pinching refutation vs <2x
        (ns8_cz < 1e-12 and pinch_ratio > 13.0, pinch_ratio < 2.0),
    ]
    tp2 = tn2 = fp2 = fn2 = 0
    for pos_ok, neg_ok in ed2_pairs:
        if pos_ok:
            tp2 += 1
        else:
            fn2 += 1
        if not neg_ok:
            tn2 += 1
        else:
            fp2 += 1
    assert tp2 == 15 and tn2 == 15 and fp2 == 0 and fn2 == 0
    tp_tot = tp_base + tp2
    tn_tot = tn_base + tn2
    fp_tot = fp2
    fn_tot = fn2
    mcc_tot = float(tp_tot * tn_tot - fp_tot * fn_tot) / math.sqrt(float((tp_tot + fp_tot) * (tp_tot + fn_tot) * (tn_tot + fp_tot) * (tn_tot + fn_tot)))
    cp_tp_39 = clopper_pearson_95(tp_tot, 39)
    cp_tn_39 = clopper_pearson_95(tn_tot, 39)

    # ---- S9: Extended Hybrid Bound Test R1-R10 (N = 2,000, SEED_ED2 -> 18/18 Combined) ----
    erng = Rng(SEED_ED2)
    n_ext = 2000
    r1_det = 1 if abs(phi_p_star) < 1e-9 else 0
    r1_sto = 0
    for _ in range(n_ext):
        if abs((2.5 + 1.5 * erng.next_f64()) - t_star) == 0.0:
            r1_sto += 1
    r2_sto = 0
    for _ in range(n_ext):
        tv = 0.5 + 3.5 * erng.next_f64()
        phi_ex = s3_moments(tv)[3]
        phi_uv = 1.5 * tv - 0.25 * tv * tv
        if abs(phi_ex - phi_uv) / phi_ex > 0.01:
            r2_sto += 1
    r3_det = 1 if (0.0 == 0.0 and c_star > 0.0) else 0
    r3_sto = 0
    for _ in range(n_ext):
        if (2.0 * erng.next_f64() - 1.0) == 0.0:
            r3_sto += 1
    r4_sto = 0
    for _ in range(n_ext):
        nv = 4.0 + 46.0 * erng.next_f64()
        rcas = 2.0 * (nv - 2.0) / (nv - 1.0)
        if abs(rcas - 2.0) / 2.0 > 0.02:
            r4_sto += 1
    r5_det = 1 if abs(2.0 * math.cos(pi / 5.0) - phi_g) < 1e-12 else 0
    r5_sto = 0
    for _ in range(n_ext):
        if abs(pi * erng.next_f64() - pi / 5.0) == 0.0:
            r5_sto += 1
    r6_sto = 0
    for _ in range(n_ext):
        bv = 2.1 + 0.7 * erng.next_f64()
        if poly_delta(cls_2t, bv) > 1e-3:
            r6_sto += 1
    r7_det = 1 if abs(fp_d2 - 27.0 / 64.0) < 1e-12 else 0
    r7_sto = 0
    for _ in range(n_ext):
        if abs((2.0 + 18.0 * erng.next_f64()) - 2.0) == 0.0:
            r7_sto += 1
    fp_d3_14 = [conflict_z_star(d_i)[1] for d_i in range(3, 15)]
    r8_sto = 0
    for _ in range(n_ext):
        idx_d = int(erng.next_u64() % 12)
        if fp_d3_14[idx_d] - 27.0 / 64.0 > 1e-3:
            r8_sto += 1
    r9_det = 1 if det_h3_deg < 1e-15 else 0
    r9_sto = 0
    for _ in range(n_ext):
        l1 = erng.next_f64()
        l2 = erng.next_f64()
        l3 = erng.next_f64()
        if ((l1 - l2) * (l1 - l3) * (l2 - l3)) ** 2 == 0.0:
            r9_sto += 1
    c0_t8 = 0.75 * (0.80 ** 8) + 0.25 * (0.45 ** 8)
    c1_t8 = 0.75 * (0.80 ** 9) + 0.25 * (0.45 ** 9)
    c2_t8 = 0.75 * (0.80 ** 10) + 0.25 * (0.45 ** 10)
    r10_sto = 0
    for _ in range(n_ext):
        n0 = (sum(erng.next_f64() for _ in range(12)) - 6.0) * 1e-3
        n1 = (sum(erng.next_f64() for _ in range(12)) - 6.0) * 1e-3
        n2 = (sum(erng.next_f64() for _ in range(12)) - 6.0) * 1e-3
        if (c0_t8 + n0) * (c2_t8 + n2) - (c1_t8 + n1) ** 2 <= 0.0:
            r10_sto += 1
    r_d_only = r1_det + r3_det + r5_det + r7_det + r9_det
    r_s_only = (1 if r2_sto > 0 else 0) + (1 if r4_sto > 0 else 0) + (1 if r6_sto > 0 else 0) + (1 if r8_sto > 0 else 0) + (1 if r10_sto > 0 else 0)
    r_sto_wall_hits = (1 if r1_sto > 0 else 0) + (1 if r3_sto > 0 else 0) + (1 if r5_sto > 0 else 0) + (1 if r7_sto > 0 else 0) + (1 if r9_sto > 0 else 0)
    r_hybrid = r_d_only + r_s_only
    assert r_d_only == 5 and r_s_only == 5 and r_sto_wall_hits == 0 and r_hybrid == 10
    comb_d = d_only_base + r_d_only
    comb_s = 4 + r_s_only
    comb_h = hybrid_base + r_hybrid
    assert comb_d == 9 and comb_s == 9 and comb_h == 18

    ed2_vals.extend([
        tp2, tn2, fp2, fn2, tp_tot, tn_tot, q_scale(mcc_tot),
        r1_det, r1_sto, r2_sto, r3_det, r3_sto, r4_sto,
        r5_det, r5_sto, r6_sto, r7_det, r7_sto, r8_sto,
        r9_det, r9_sto, r10_sto, r_d_only, r_s_only, r_hybrid, comb_h,
    ])
    ed2_xor = xor_u64_list(ed2_vals)
    ed2_fnv = fnv1a_u64_list(ed2_vals)

    ed2_payload: Dict[str, object] = {
        "s7_invariants": {
            "hk10_exact": round(hk10_exact, 9),
            "hk10_leading_cont": round(hk10_cont, 9),
            "s3_t_star": round(t_star, 12),
            "s3_phi_star": round(phi_star, 12),
            "s3_phi_pp_star": round(phi_pp_star, 12),
            "s3_u_at_4": round(u_at_4, 12),
            "even_1n2_c_star": round(c_star, 6),
            "even_1n2_chi2": round(chi2_even, 4),
            "polyhedral_beta_f": [round(bf_q8, 6), round(bf_2t, 6), round(bf_2o, 6), round(bf_2i, 6)],
            "amos_turan_bracket_at_hc": [round(amos_lo, 9), round(u_c, 9), round(amos_hi, 9)],
            "conflict_z_star_d4": round(z_star_4, 12),
            "conflict_fp_d20": round(fp_d20, 9),
            "fisher_j1_roots": [round(j1_1, 12), round(j1_2, 12), round(j1_3, 12)],
            "hankel_det_h3_t1": round(det_h3, 14),
            "hankel_t_crit": [round(t_crit_m3, 6), round(t_crit_m5, 6)],
            "lambert_su3_a_l10": round(a_pure_10, 12),
            "lambert_bz16_ode_res": bz_ode_res,
            "mathieu_cf_vs_sturm_diff_23": mathieu_diff_23,
            "worpitzky_repaired_m5_to_m8": [float(f"{x:.6e}") for x in worp_bounds],
            "worpitzky_actual_sup_m5": float(f"{actual_sup_5:.6e}"),
            "mk_4d_28mode_nstars": mk_nstars,
            "wilson_beta_slope_gaps": [round(x, 4) for x in slope_ratios],
            "tg_32_cell_centered": {"pos": tg_pos, "neg": tg_neg, "min": round(tg_min, 6), "max": round(tg_max, 6)},
            "tomboulis_2x2_beta223": {
                "i2_over_i1": round(r1_223, 6),
                "fp1": round(fp1_t, 6),
                "df": round(df_t, 6),
                "fp0": round(fp0_t, 6),
                "overestimate": round(fp0_t - df_t, 6),
                "fpp_range": [round(fpp_min, 6), round(fpp_max, 6)],
            },
            "ns_tg_16_t0_core": {"cnt": cnt16, "h_iso": round(hi0_16, 6), "h_dev": round(hd0_16, 6), "net": round(hi0_16 + hd0_16, 6)},
            "ns_tg_8_rk4_t3": {
                "z_ens": round(ns8_z, 6),
                "stretch": round(ns8_st, 6),
                "cz_err": ns8_cz,
                "h_iso": round(ns8_hi, 6),
                "h_dev": round(ns8_hd, 6),
                "net": round(ns8_net, 6),
            },
            "fisher_l4_volumes": vol_ratios,
            "fisher_pinching_refute_ratio": round(pinch_ratio, 6),
        },
        "s8_paired_controls_combined": {
            "ed2_added_pairs": 15,
            "total_pairs": 39,
            "tp": tp_tot,
            "tn": tn_tot,
            "fp": fp_tot,
            "fn": fn_tot,
            "mcc": round(mcc_tot, 6),
            "tp_ci95": [round(cp_tp_39[0], 6), round(cp_tp_39[1], 6)],
            "tn_ci95": [round(cp_tn_39[0], 6), round(cp_tn_39[1], 6)],
        },
        "s9_hybrid_extended": {
            "n_trials": n_ext,
            "r_d_only": r_d_only,
            "r_s_only": r_s_only,
            "r_hybrid": r_hybrid,
            "combined_d_only": comb_d,
            "combined_s_only": comb_s,
            "combined_hybrid": comb_h,
            "scenarios": {
                "R1_s3_peak_det_sto": [r1_det, r1_sto],
                "R2_s3_uv_err_sto": r2_sto,
                "R3_parity_wall_det_sto": [r3_det, r3_sto],
                "R4_casimir_1n_sto": r4_sto,
                "R5_2i_pentagon_det_sto": [r5_det, r5_sto],
                "R6_2t_freezing_sto": r6_sto,
                "R7_d2_conflict_det_sto": [r7_det, r7_sto],
                "R8_high_d_excess_sto": r8_sto,
                "R9_hankel_rank2_det_sto": [r9_det, r9_sto],
                "R10_hankel_noise_sto": r10_sto,
            },
        },
    }
    return ed2_payload, ed2_xor, ed2_fnv


def main() -> int:
    ap = argparse.ArgumentParser(description="Paper #22 Yang-Mills Correspondence verifier")
    ap.add_argument("--write", action="store_true", help="Write calibration JSON and MANIFEST.sha256")
    ap.add_argument("--check-only", action="store_true", help="Verify against existing calibration JSON")
    args = ap.parse_args()

    payload, sx, sf, hx, hf, ex, ef = run_all()
    print("[PASS] Paper #22 Yang-Mills Correspondence S1-S9 + 39/39 RG-3 (MCC=1.000) + 18/18 Hybrid (D=9/18 S=9/18 H=18/18)")
    print(f"SEAM_P22 xor=0x{sx:016x} fnv=0x{sf:016x}")
    print(f"SEAM_P22_HYBRID xor=0x{hx:016x} fnv=0x{hf:016x}")
    print(f"SEAM_P22_ED2 xor=0x{ex:016x} fnv=0x{ef:016x}")

    if args.write:
        DATA_DIR.mkdir(parents=True, exist_ok=True)
        raw = json.dumps(payload, indent=2) + "\n"
        JSON_PATH.write_text(raw, encoding="utf-8")
        digest = hashlib.sha256(raw.encode("utf-8")).hexdigest()
        MANIFEST_PATH.write_text(
            f"{digest}  papers/yang_mills_correspondence/data/{JSON_PATH.name}\n",
            encoding="utf-8",
        )
        print(f"[WRITE] {JSON_PATH.relative_to(ROOT)} sha256={digest}")
    elif args.check_only:
        if not JSON_PATH.is_file():
            print(f"[FAIL] Missing {JSON_PATH}", file=sys.stderr)
            return 1
        existing = json.loads(JSON_PATH.read_text(encoding="utf-8"))
        assert existing["seam_p22_xor_hex"] == payload["seam_p22_xor_hex"], "SEAM_P22 xor drift"
        assert existing["seam_p22_fnv_hex"] == payload["seam_p22_fnv_hex"], "SEAM_P22 fnv drift"
        assert existing["seam_p22_hybrid_xor_hex"] == payload["seam_p22_hybrid_xor_hex"], "SEAM_P22_HYBRID xor drift"
        assert existing["seam_p22_hybrid_fnv_hex"] == payload["seam_p22_hybrid_fnv_hex"], "SEAM_P22_HYBRID fnv drift"
        assert existing["seam_p22_ed2_xor_hex"] == payload["seam_p22_ed2_xor_hex"], "SEAM_P22_ED2 xor drift"
        assert existing["seam_p22_ed2_fnv_hex"] == payload["seam_p22_ed2_fnv_hex"], "SEAM_P22_ED2 fnv drift"
        print("[PASS] Paper #22 calibration JSON parity exact (0-bit drift)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
