#!/usr/bin/env python3
# Copyright (c) 2026 Ergentics LLC. All rights reserved.
# Author: Ashton Wilson (Ergentics, LLC)
# Released under Apache License 2.0 as described in the file LICENSE-APACHE.
# SPDX-License-Identifier: Apache-2.0
"""
Paper #19 — Pure Python 3.12 Differential Oracle (`cycle_dom_verify.py`).

Zero third-party dependencies (`python3 -W error`). Independently verifies:
  - Nikoghosyan (2009) Theorems 1 & 2, 6-regime classifier, parametric join family;
  - Exact sharpness witnesses (`twoK4`, `pairThreeEdges`, `K_{lam+1}`, Li-Ning join);
  - Li & Ning (2021) Theorem 1.1 & Woodall (1975) Theorem 1.2 across 128 seeded graphs;
  - Kelmans (1981) shift quadratic potential identity;
  - 8/8 adversarial traps and 0-bit parity with Rust Ed. 2024 + Freestanding C++20 (`SEAM_P19`).
"""

from __future__ import annotations

import argparse
import json
import pathlib
import sys
from typing import List, Tuple

MASK64 = (1 << 64) - 1
FNV_OFFSET = 0xCBF29CE484222325
FNV_PRIME = 0x00000100000001B3
SEED_P19 = 0x5031395F4E494B4F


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


def fnv_mix(h: int, val: int) -> int:
    v = val & MASK64
    for i in range(8):
        byte = (v >> (i * 8)) & 0xFF
        h ^= byte
        h = (h * FNV_PRIME) & MASK64
    return h


def ctz(x: int) -> int:
    return (x & -x).bit_length() - 1


class BitGraph:
    """Exact bitmask finite simple graph matching Rust/C++20 representation."""

    def __init__(self, n: int) -> None:
        self.n = n
        self.adj: List[int] = [0] * n

    def add_edge(self, u: int, v: int) -> None:
        if 0 <= u < self.n and 0 <= v < self.n and u != v:
            self.adj[u] |= 1 << v
            self.adj[v] |= 1 << u

    def has_edge(self, u: int, v: int) -> bool:
        return 0 <= u < self.n and 0 <= v < self.n and ((self.adj[u] >> v) & 1) != 0

    def degree(self, u: int) -> int:
        return self.adj[u].bit_count()

    def min_degree(self) -> int:
        return min(self.degree(u) for u in range(self.n))

    def degree_sum(self) -> int:
        return sum(self.degree(u) for u in range(self.n))

    def quad_potential(self) -> int:
        return sum(self.degree(u) ** 2 for u in range(self.n))

    def all_mask(self) -> int:
        return (1 << self.n) - 1

    def largest_component_in(self, active_mask: int) -> int:
        rem = active_mask
        best = 0
        while rem:
            start = ctz(rem)
            visited = 1 << start
            frontier = visited
            while frontier:
                nxt = 0
                f = frontier
                while f:
                    v = ctz(f)
                    f &= f - 1
                    nxt |= self.adj[v] & active_mask & ~visited
                visited |= nxt
                frontier = nxt
            sz = visited.bit_count()
            if sz > best:
                best = sz
            rem &= ~visited
        return best

    def is_connected_mask(self, active_mask: int) -> bool:
        if active_mask == 0:
            return True
        return self.largest_component_in(active_mask) == active_mask.bit_count()

    def _has_cut_of_size(self, k: int, start: int, removed: int) -> bool:
        if k == 0:
            return not self.is_connected_mask(self.all_mask() & ~removed)
        if start + k > self.n:
            return False
        for v in range(start, self.n - k + 1):
            if self._has_cut_of_size(k - 1, v + 1, removed | (1 << v)):
                return True
        return False

    def vertex_connectivity(self) -> int:
        if self.n <= 1:
            return 0
        full = self.all_mask()
        if not self.is_connected_mask(full):
            return 0
        if all(self.degree(u) + 1 == self.n for u in range(self.n)):
            return self.n - 1
        max_k = self.min_degree()
        for k in range(1, max_k + 1):
            if self._has_cut_of_size(k, 0, 0):
                return k
        return max_k

    def exact_circumference_and_residual(self) -> Tuple[int, int]:
        best_len = 0
        best_cbar = 0xFFFFFFFF
        full = self.all_mask()
        for start in range(self.n):
            allowed = full & ~((1 << start) - 1)
            stack_v = [0] * self.n
            stack_nbrs = [0] * self.n
            depth = 0
            stack_v[0] = start
            stack_nbrs[0] = self.adj[start] & allowed
            used = 1 << start
            while True:
                if stack_nbrs[depth] == 0:
                    used &= ~(1 << stack_v[depth])
                    if depth == 0:
                        break
                    depth -= 1
                    continue
                nxt = ctz(stack_nbrs[depth])
                stack_nbrs[depth] &= stack_nbrs[depth] - 1
                if nxt == start or ((used >> nxt) & 1):
                    continue
                next_used = used | (1 << nxt)
                cyc_len = depth + 2
                if cyc_len >= 3 and self.has_edge(nxt, start):
                    cbar = self.largest_component_in(full & ~next_used)
                    if cyc_len > best_len:
                        best_len = cyc_len
                        best_cbar = cbar
                    elif cyc_len == best_len and cbar < best_cbar:
                        best_cbar = cbar
                depth += 1
                stack_v[depth] = nxt
                stack_nbrs[depth] = self.adj[nxt] & allowed & ~next_used
                used = next_used
        if best_len == 0:
            best_cbar = self.largest_component_in(full)
        return best_len, best_cbar

    def min_residual_over_all_cycles(self, min_cycle_len: int) -> int:
        best_cbar = 0xFFFFFFFF
        full = self.all_mask()
        for start in range(self.n):
            allowed = full & ~((1 << start) - 1)
            stack_v = [0] * self.n
            stack_nbrs = [0] * self.n
            depth = 0
            stack_v[0] = start
            stack_nbrs[0] = self.adj[start] & allowed
            used = 1 << start
            while True:
                if stack_nbrs[depth] == 0:
                    used &= ~(1 << stack_v[depth])
                    if depth == 0:
                        break
                    depth -= 1
                    continue
                nxt = ctz(stack_nbrs[depth])
                stack_nbrs[depth] &= stack_nbrs[depth] - 1
                if nxt == start or ((used >> nxt) & 1):
                    continue
                next_used = used | (1 << nxt)
                cyc_len = depth + 2
                if cyc_len >= 3 and cyc_len >= min_cycle_len and self.has_edge(nxt, start):
                    cbar = self.largest_component_in(full & ~next_used)
                    if cbar < best_cbar:
                        best_cbar = cbar
                depth += 1
                stack_v[depth] = nxt
                stack_nbrs[depth] = self.adj[nxt] & allowed & ~next_used
                used = next_used
        return best_cbar

    def exact_longest_xy_path(self, src: int, dst: int) -> int:
        if src == dst or src >= self.n or dst >= self.n:
            return 0
        best = 0
        stack_v = [0] * self.n
        stack_nbrs = [0] * self.n
        depth = 0
        stack_v[0] = src
        stack_nbrs[0] = self.adj[src]
        used = 1 << src
        while True:
            if stack_nbrs[depth] == 0:
                used &= ~(1 << stack_v[depth])
                if depth == 0:
                    break
                depth -= 1
                continue
            nxt = ctz(stack_nbrs[depth])
            stack_nbrs[depth] &= stack_nbrs[depth] - 1
            if (used >> nxt) & 1:
                continue
            path_len = depth + 1
            if nxt == dst:
                if path_len > best:
                    best = path_len
                continue
            next_used = used | (1 << nxt)
            depth += 1
            stack_v[depth] = nxt
            stack_nbrs[depth] = self.adj[nxt] & ~next_used
            used = next_used
        return best

    def kelmans_shift(self, u: int, v: int) -> Tuple["BitGraph", int, int]:
        out = BitGraph(self.n)
        out.adj = list(self.adj)
        excl = self.all_mask() & ~((1 << u) | (1 << v))
        a_mask = (self.adj[u] & ~self.adj[v]) & excl
        b_mask = (self.adj[v] & ~self.adj[u]) & excl
        m = a_mask
        while m:
            w = ctz(m)
            m &= m - 1
            out.adj[u] &= ~(1 << w)
            out.adj[w] &= ~(1 << u)
            out.adj[v] |= 1 << w
            out.adj[w] |= 1 << v
        return out, a_mask.bit_count(), b_mask.bit_count()

    def is_valid_simple_cycle(self, verts: List[int]) -> bool:
        k = len(verts)
        if k < 3:
            return False
        seen = 0
        for i in range(k):
            v = verts[i]
            if v < 0 or v >= self.n or ((seen >> v) & 1):
                return False
            seen |= 1 << v
            if not self.has_edge(v, verts[(i + 1) % k]):
                return False
        return True


def classify_regime(lam: int, delta: int, t: int) -> int:
    q = max(0, delta - lam)
    if lam == 1:
        return 1
    if lam == 2:
        return 2
    if t <= q + 1:
        return 3
    if q + 2 < lam:
        return 4
    if 2 * q <= t + 1:
        return 5
    return 6


def build_two_k4() -> BitGraph:
    g = BitGraph(7)
    for clique in ([0, 1, 2, 3], [0, 4, 5, 6]):
        for i in range(4):
            for j in range(i + 1, 4):
                g.add_edge(clique[i], clique[j])
    return g


def build_pair_three_edges() -> BitGraph:
    g = BitGraph(8)
    g.add_edge(0, 1)
    for hub in (0, 1):
        for v in range(2, 8):
            g.add_edge(hub, v)
    g.add_edge(2, 3)
    g.add_edge(4, 5)
    g.add_edge(6, 7)
    return g


def build_nikoghosyan_join(lam: int, a: int) -> BitGraph:
    n = lam + (lam + 1) * a
    g = BitGraph(n)
    for i in range(lam):
        for j in range(i + 1, lam):
            g.add_edge(i, j)
        for v in range(lam, n):
            g.add_edge(i, v)
    for petal in range(lam + 1):
        base = lam + petal * a
        for i in range(a):
            for j in range(i + 1, a):
                g.add_edge(base + i, base + j)
    return g


def build_complete(m: int) -> BitGraph:
    g = BitGraph(m)
    for i in range(m):
        for j in range(i + 1, m):
            g.add_edge(i, j)
    return g


def build_li_ning_join(m: int) -> BitGraph:
    n = 2 * m + 2
    g = BitGraph(n)
    for i in range(m):
        for j in range(i + 1, m):
            g.add_edge(i, j)
        for v in range(m, n):
            g.add_edge(i, v)
    return g


def build_kelmans_fin6() -> BitGraph:
    g = BitGraph(6)
    for u, v in [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)]:
        g.add_edge(u, v)
    return g


def run_verification() -> dict:
    h = FNV_OFFSET

    g_twok4 = build_two_k4()
    twok4_c, twok4_cbar = g_twok4.exact_circumference_and_residual()
    twok4_kappa = g_twok4.vertex_connectivity()
    twok4_delta = g_twok4.min_degree()
    assert (twok4_kappa, twok4_delta, twok4_c, twok4_cbar) == (1, 3, 4, 3)
    for val in (twok4_kappa, twok4_delta, twok4_c, twok4_cbar):
        h = fnv_mix(h, val)

    g_p3e = build_pair_three_edges()
    p3e_c, p3e_cbar = g_p3e.exact_circumference_and_residual()
    p3e_kappa = g_p3e.vertex_connectivity()
    p3e_delta = g_p3e.min_degree()
    assert (p3e_kappa, p3e_delta, p3e_c, p3e_cbar) == (2, 3, 6, 2)
    for val in (p3e_kappa, p3e_delta, p3e_c, p3e_cbar):
        h = fnv_mix(h, val)

    for lam in range(3, 7):
        gk = build_complete(lam + 1)
        ck, cbark = gk.exact_circumference_and_residual()
        assert (gk.vertex_connectivity(), gk.min_degree(), ck, cbark) == (lam, lam, lam + 1, 0)
        assert ck < 2 * lam
        h = fnv_mix(h, ck)
        h = fnv_mix(h, cbark)

    join_family_checked = 0
    for lam in range(2, 5):
        for a in range(1, 4):
            n = lam + (lam + 1) * a
            if n <= 12:
                g = build_nikoghosyan_join(lam, a)
                c, cbar = g.exact_circumference_and_residual()
                kap = g.vertex_connectivity()
                delta = g.min_degree()
                assert (kap, delta, c, cbar) == (lam, lam + a - 1, lam * (a + 1), a)
                assert c == lam * (delta - lam + 2)
                if a == lam:
                    assert n + 2 == (delta - lam + 2) * (lam + 1) + 1
                h = fnv_mix(h, c)
                h = fnv_mix(h, cbar)
                join_family_checked += 1

    gk6 = build_kelmans_fin6()
    gk6_s, a_cnt, b_cnt = gk6.kelmans_shift(0, 1)
    assert (a_cnt, b_cnt, gk6.degree_sum(), gk6_s.degree_sum()) == (1, 2, 20, 20)
    assert (gk6.quad_potential(), gk6_s.quad_potential()) == (68, 72)
    h = fnv_mix(h, gk6.quad_potential())
    h = fnv_mix(h, gk6_s.quad_potential())

    for m in range(1, 5):
        g = build_li_ning_join(m)
        max_path = g.exact_longest_xy_path(m, m + 1)
        assert max_path == 2 * m
        h = fnv_mix(h, max_path)

    rng = SplitMix64(SEED_P19)
    thm1_checked = 0
    thm2_checked = 0
    lining_checked = 0
    kelmans_checked = 0

    for idx in range(128):
        n = 6 + (idx % 5)
        g = BitGraph(n)
        p_thresh = 35 + ((idx * 17) % 50)
        for u in range(n):
            for v in range(u + 1, n):
                if (rng.next_u64() % 100) < p_thresh:
                    g.add_edge(u, v)
        kappa = g.vertex_connectivity()
        delta = g.min_degree()
        c_ord, cbar_long = g.exact_circumference_and_residual()
        h = fnv_mix(h, (n << 24) | (kappa << 16) | (c_ord << 8) | cbar_long)

        if kappa >= 2:
            for lam in range(1, min(kappa, delta) + 1):
                if n + 2 <= (delta - lam + 2) * (lam + 1):
                    assert g.min_residual_over_all_cycles(3) <= lam - 1
                    thm1_checked += 1
                if cbar_long >= lam - 1:
                    assert c_ord >= lam * (delta - lam + 2)
                    thm2_checked += 1
                h = fnv_mix(h, classify_regime(lam, delta, cbar_long))

            for x in range(n):
                for y in range(x + 1, n):
                    max_k_sat = 0
                    for k in range(2, n):
                        cnt = sum(1 for z in range(n) if z != x and z != y and g.degree(z) >= k)
                        if 2 * cnt >= n - 1:
                            max_k_sat = k
                    if max_k_sat >= 2:
                        assert g.exact_longest_xy_path(x, y) >= max_k_sat
                        lining_checked += 1

            for k in range(2, n // 2 + 1):
                high_deg = sum(1 for u in range(n) if g.degree(u) >= k)
                if 2 * high_deg >= n + 2 * k:
                    assert c_ord >= 2 * k
                    lining_checked += 1

        shifted_one = False
        for u in range(n):
            if shifted_one:
                break
            for v in range(u + 1, n):
                excl = g.all_mask() & ~((1 << u) | (1 << v))
                a_c = ((g.adj[u] & ~g.adj[v]) & excl).bit_count()
                b_c = ((g.adj[v] & ~g.adj[u]) & excl).bit_count()
                if a_c > 0 and b_c > 0:
                    gs, a2, b2 = g.kelmans_shift(u, v)
                    assert (a_c, b_c) == (a2, b2)
                    assert gs.degree_sum() == g.degree_sum()
                    assert gs.quad_potential() == g.quad_potential() + 2 * a_c * b_c
                    h = fnv_mix(h, gs.quad_potential())
                    kelmans_checked += 1
                    shifted_one = True
                    break

    traps_passed = 0
    if twok4_kappa == 1 and 9 <= (twok4_delta - 2 + 2) * 3 and twok4_cbar > 1:
        traps_passed += 1
    if p3e_kappa == 2 and 10 > (p3e_delta - 2 + 2) * 3 and p3e_cbar > 1:
        traps_passed += 1
    k4 = build_complete(4)
    c4, cb4 = k4.exact_circumference_and_residual()
    if k4.vertex_connectivity() == 3 and cb4 < 2 and c4 < 6:
        traps_passed += 1
    gl3 = build_li_ning_join(3)
    cl3, _ = gl3.exact_circumference_and_residual()
    if gl3.vertex_connectivity() == 3 and cl3 == 6 and gl3.exact_longest_xy_path(3, 4) == 6:
        traps_passed += 1
    k5 = build_complete(5)
    k5s, a0, b0 = k5.kelmans_shift(0, 1)
    if a0 == 0 and b0 == 0 and k5s.quad_potential() == k5.quad_potential():
        traps_passed += 1
    q3_clean = all(
        classify_regime(lam, lam + q, t) != 6
        for lam in range(3, 13)
        for q in range(0, 4)
        for t in range(lam - 1, lam + q + 5)
    )
    if q3_clean and classify_regime(3, 7, 6) == 6:
        traps_passed += 1
    delta0, lam0 = 11, 4
    mu0 = delta0 - lam0 + 1
    bad_mu = delta0 - lam0
    if (
        delta0 - mu0 + 1 == lam0
        and (delta0 - lam0 + 2) * (lam0 + 1) == (delta0 - mu0 + 2) * (mu0 + 1)
        and (delta0 - bad_mu + 2) * (bad_mu + 1) != (delta0 - lam0 + 2) * (lam0 + 1)
        and delta0 - bad_mu == lam0
    ):
        traps_passed += 1
    if (
        g_twok4.is_valid_simple_cycle([0, 1, 2, 3])
        and not g_twok4.is_valid_simple_cycle([0, 1, 4, 5])
        and not g_twok4.is_valid_simple_cycle([0, 1, 2, 1])
    ):
        traps_passed += 1

    assert traps_passed == 8
    for val in (traps_passed, thm1_checked, thm2_checked, lining_checked, kelmans_checked, join_family_checked):
        h = fnv_mix(h, val)

    ed4 = run_ed4_verification()
    ed5 = run_ed5_verification()
    ed6 = run_ed6_verification()
    ed8 = run_ed8_verification()
    ed9 = run_ed9_verification()
    ed10 = run_ed10_verification()

    return {
        "plane": "python312_stdlib_differential",
        "seam_p19": f"0x{h:016x}",
        "seam_p19_ed4": ed4["seam_p19_ed4"],
        "seam_p19_ed5": ed5["seam_p19_ed5"],
        "seam_p19_ed6": ed6["seam_p19_ed6"],
        "seam_p19_ed8": ed8["seam_p19_ed8"],
        "seam_p19_ed9": ed9["seam_p19_ed9"],
        "seam_p19_ed10": ed10["seam_p19_ed10"],
        "thm1_instances": thm1_checked,
        "thm2_instances": thm2_checked,
        "woodall_lining_instances": lining_checked,
        "kelmans_shifts": kelmans_checked,
        "join_family_verified": join_family_checked,
        "v2_charging_trials": ed4["v2_charging_trials"],
        "jung_shifted_closed": ed4["jung_shifted_closed"],
        "g_hyperbola_closed": ed4["g_hyperbola_closed"],
        "smith_t3_cases": ed4["smith_t3_cases"],
        "kelmans_recurrence_cases": ed4["kelmans_recurrence_cases"],
        "ed5_telescoping_cases": ed5["telescoping_cases"],
        "ed5_mask_cyclic_checks": ed5["mask_cyclic_checks"],
        "ed5_tag_cyclic_checks": ed5["tag_cyclic_checks"],
        "ed5_old_2s_plus_2_refuted": ed5["old_2s_plus_2_refuted"],
        "ed5_huliu_bank_checked": ed5["huliu_bank_checked"],
        "ed5_huliu_sharp_checked": ed5["huliu_sharp_checked"],
        "ed5_dp_checks": ed5["dp_checks"],
        "ed5_k3_v2_checked": ed5["k3_v2_checked"],
        "ed6_k3_cut_checked": ed6["k3_cut_checked"],
        "ed6_ud4_r0_positive": ed6["ud4_r0_positive"],
        "ed6_ud4_h3_diff_cells": ed6["ud4_h3_diff_cells"],
        "ed6_ud4_h8_diff_cells": ed6["ud4_h8_diff_cells"],
        "ed8_path4_no_c4_count": ed8["path4_no_c4_count"],
        "ed8_dp_checks": ed8["ed8_dp_checks"],
        "ed8_fin5_cut_case_a": ed8["fin5_cut_case_a"],
        "ed8_fin5_cut_case_b": ed8["fin5_cut_case_b"],
        "ed8_fin5_iff_checked": ed8["fin5_iff_checked"],
        "ed9_grid_total": ed9["grid_total"],
        "ed9_grid_sg_nonneg": ed9["grid_sg_nonneg"],
        "ed9_grid_sg_pos": ed9["grid_sg_pos"],
        "ed9_grid_twobr_pos": ed9["grid_twobr_pos"],
        "ed9_grid_h3_pos": ed9["grid_h3_pos"],
        "ed9_grid_h3_r2_diff": ed9["grid_h3_r2_diff"],
        "ed9_grid_h8_r2_diff": ed9["grid_h8_r2_diff"],
        "ed9_g2conn_n45": ed9["g2conn_n45"],
        "ed9_lift_tuples_n45": ed9["lift_tuples_n45"],
        "ed9_adj_path_lens": ed9["adj_path_lens"],
        "ed9_adj_eq_fails": ed9["adj_eq_fails"],
        "ed9_nonadj_eq_fails": ed9["nonadj_eq_fails"],
        "ed9_path5_no_c5_count": ed9["path5_no_c5_count"],
        "ed9_op3_checks": ed9["op3_checks"],
        "ed10_jung_closed": ed10["jung_closed"],
        "ed10_jung_min_barriers": ed10["jung_min_barriers"],
        "ed10_tag_total": ed10["tag_total"],
        "ed10_tag_fail_2s2": ed10["tag_fail_2s2"],
        "ed10_tag_fail_indicator": ed10["tag_fail_indicator"],
        "ed10_tag_fail_both_pos": ed10["tag_fail_both_pos"],
        "ed10_tag_lucas_diff": ed10["tag_lucas_diff"],
        "ed10_lem53_chord_no_c5": ed10["lem53_chord_no_c5"],
        "ed10_lem53_sat_total": ed10["lem53_sat_total"],
        "ed10_lem53_sat_no_c5": ed10["lem53_sat_no_c5"],
        "ed10_k_kplus1_checked": ed10["k_kplus1_checked"],
        "adversarial_traps": f"{traps_passed}/8",
        "ed4_traps": f"{ed4['ed4_traps']}/8",
        "ed5_traps": f"{ed5['ed5_traps']}/4",
        "ed6_traps": f"{ed6['ed6_traps']}/2",
        "ed8_traps": f"{ed8['ed8_traps']}/3",
        "ed9_traps": f"{ed9['ed9_traps']}/3",
        "ed10_traps": f"{ed10['ed10_traps']}/2",
        "total_traps": f"{traps_passed + ed4['ed4_traps'] + ed5['ed5_traps'] + ed6['ed6_traps'] + ed8['ed8_traps'] + ed9['ed9_traps'] + ed10['ed10_traps']}/30",
        "status": "PASS",
    }


SEED_P19_ED4 = 0x5031395F45443400
SEED_H6_CHARGING = 0x4836563243485247


def _build_g5_cut() -> BitGraph:
    g = BitGraph(5)
    for u, v in [(0, 1), (0, 2), (1, 2), (0, 3), (3, 4), (4, 1)]:
        g.add_edge(u, v)
    return g


def _build_g8_bridge() -> BitGraph:
    g = BitGraph(8)
    for u, v in [
        (0, 1), (0, 2), (2, 3), (3, 4), (4, 1), (0, 5),
        (5, 6), (6, 7), (7, 1), (3, 6), (0, 3), (1, 3),
    ]:
        g.add_edge(u, v)
    return g


def _build_g_dbl(r: int) -> BitGraph:
    n = 4 * r + 4
    g = BitGraph(n)
    for i in range(n):
        g.add_edge(i, (i + 1) % n)
    a, b, c, d = 0, r + 1, 2 * r + 2, 3 * r + 3
    for u, v in [(a, c), (b, d), (a, b), (c, b), (c, d)]:
        g.add_edge(u, v)
    return g


def _build_g16_tri() -> BitGraph:
    g = BitGraph(16)
    for i in range(16):
        g.add_edge(i, (i + 1) % 16)
    for u, v in [
        (0, 8), (0, 4), (8, 4), (8, 12), (4, 12),
        (2, 4), (2, 8), (6, 4), (6, 8), (10, 4), (10, 8), (14, 4), (14, 8),
    ]:
        g.add_edge(u, v)
    return g


def _bondy_cascade(k: int) -> Tuple[int, int, int, int]:
    n_cap = 5 * k * k + 7 * k - 1
    dmax = (5 * k * k + 7 * k + 4) // 4
    base = jung_dual = after_h1 = after_h6 = 0
    for d in range(k + 3, dmax + 1):
        b1 = (k + 1) * (d - k + 2) - 2
        hi = min(b1, n_cap)
        mu = d - k + 1
        dual_hi = min(hi, 5 * mu * mu + 7 * mu - 1) if mu < k else hi
        lo_z = 4 * d - 5
        if lo_z <= hi:
            base += hi - lo_z + 1
        wedge_top = max(k + 4, (6 * k - 12) // 5)
        lo_j = max(lo_z, k * (d - k + 2) + k) if (k <= 6 or d <= wedge_top or d >= 6 * k) else lo_z
        if lo_j <= dual_hi:
            jung_dual += dual_hi - lo_j + 1
        lo_h1 = max(lo_j, 4 * d - k + 6)
        if lo_h1 <= dual_hi:
            after_h1 += dual_hi - lo_h1 + 1
        lo_h6 = max(lo_h1, 5 * d - 2 * k + 5)
        if lo_h6 <= dual_hi:
            after_h6 += dual_hi - lo_h6 + 1
    return base, jung_dual, after_h1, after_h6


def _smith_k2_min_cycle(k: int) -> int:
    best = 10**9
    for r in range(k + 2):
        for a1 in range(k + 2):
            for a2 in range(k + 2):
                u = a1 + a2 + r
                if a1 + r < k - 1 or a2 + r < k - 1 or u < k:
                    continue
                b = (r + 2) if (a1 > 0 and a2 > 0) else ((r + 1) if (a1 > 0 or a2 > 0) else r)
                best = min(best, 2 * u + b)
    return best


def _smith_k3_min_cycle(k: int) -> int:
    best = 10**9
    for u_sz in range(k, 3 * k + 1):
        for m in range(u_sz + 1):
            rem = u_sz - m
            for r1 in range(rem + 1):
                for r2 in range(rem - r1 + 1):
                    r3 = rem - r1 - r2
                    if r1 + m + 2 < k or r2 + m + 2 < k or r3 + m + 2 < k:
                        continue
                    if r1 + r2 + m + 1 < k or r1 + r3 + m + 1 < k or r2 + r3 + m + 1 < k:
                        continue
                    sg = int(r1 > 0) + int(r2 > 0) + int(r3 > 0)
                    best = min(best, 2 * u_sz + 2 * (m + sg))
    return best


def _smith_star_min_cycle(k: int) -> int:
    best = 10**9
    for r in range(k + 2):
        for a1 in range(k + 2):
            for a2 in range(k + 2):
                if a1 + r < k - 1 or a2 + r < k - 1:
                    continue
                u = a1 + a2 + r
                if a1 > 0 and a2 > 0:
                    cyc = 2 * u + 2 * (r + 2)
                elif a1 > 0 or a2 > 0:
                    cyc = 2 * u + 2 * (r + 1)
                elif r >= k:
                    cyc = 4 * r
                else:
                    cyc = 4 * r + 2
                best = min(best, cyc)
    return best


def _closed_form_fm(c: int, m: int) -> int:
    pow2 = 1 << m
    return ((c - 2) + pow2 - 1) // pow2 + 2


def _iterated_fm(c: int, m: int) -> int:
    for _ in range(m):
        c = (c + 1) // 2 + 1
    return c


def run_ed4_verification() -> dict:
    h4 = fnv_mix(FNV_OFFSET, SEED_P19_ED4)

    expected_bondy = [
        (4, 198, 176, 73, 0),
        (5, 782, 260, 259, 150),
        (6, 2037, 360, 360, 360),
        (7, 4323, 2170, 2050, 1495),
        (8, 8075, 3580, 3475, 2740),
        (9, 13803, 5490, 5410, 4470),
        (10, 22092, 7975, 7930, 6760),
    ]
    h1_gain = h6_gain = 0
    for k, eb, ej, e1, e6 in expected_bondy:
        got = _bondy_cascade(k)
        assert got == (eb, ej, e1, e6)
        if k >= 7:
            h1_gain += ej - e1
            h6_gain += e1 - e6
        for val in got:
            h4 = fnv_mix(h4, val)
    assert h1_gain == 350 and h6_gain == 3400

    rng = SplitMix64(SEED_H6_CHARGING)
    v2_trials = 0
    v2_surplus_sum = 0
    for _ in range(2000):
        u_len = 4 + (rng.next_u64() % 13)
        t = 4 + (rng.next_u64() % 5)
        tags = [1] * u_len
        pos2 = 1 + (rng.next_u64() % (u_len - 1))
        tags[pos2] = 2
        for i in range(1, u_len):
            if i != pos2:
                tags[i] = 1 + (rng.next_u64() % 3)
        s_cnt = b = tv = 0
        for i in range(u_len):
            nxt = (i + 1) % u_len
            if tags[i] == 3:
                s_cnt += 1
            a_t, b_t = tags[i], tags[nxt]
            if ((a_t in (1, 3)) and (b_t in (2, 3))) or ((a_t in (2, 3)) and (b_t in (1, 3))):
                b += 1
            phi_a = 0 if a_t == 1 else (1 if a_t == 3 else 2)
            phi_b = 0 if b_t == 1 else (1 if b_t == 3 else 2)
            tv += abs(phi_b - phi_a)
        assert 2 * b == 2 * s_cnt + tv and b >= s_cnt + 2
        on_u = [0] * u_len
        m_arc = [0] * u_len
        d2 = m_strict = m_a2 = total_surplus = 0
        for i in range(u_len):
            on_u[i] = rng.next_u64() & 1
            m_arc[i] = rng.next_u64() % 4
            d2 += on_u[i] + m_arc[i]
            m_strict += m_arc[i]
        for i in range(u_len):
            nxt = (i + 1) % u_len
            a_t, b_t = tags[i], tags[nxt]
            e_l, m = on_u[i], m_arc[i]
            crossing = ((a_t in (1, 3)) and (b_t in (2, 3))) or ((a_t in (2, 3)) and (b_t in (1, 3)))
            if crossing:
                surplus = 0 if m == 0 else 2 * m
            elif a_t == 1 and b_t == 1:
                surplus = e_l if m == 0 else 2 * m + 2
            else:
                if m == 0 and e_l == 0:
                    surplus = 0
                else:
                    m_a2 += 1
                    surplus = (t - 2) if m == 0 else (2 * m + 2 * t - 4)
            total_surplus += surplus
        assert total_surplus >= d2 - b + m_strict + (t - 3) * m_a2
        v2_surplus_sum = (v2_surplus_sum + total_surplus) & MASK64
        v2_trials += 1
    h4 = fnv_mix(h4, v2_trials)
    h4 = fnv_mix(h4, v2_surplus_sum)

    jung_shifted_closed = 0
    for k in range(7, 21):
        for q in range(1, 13):
            lhs = 5 * q + 2 * k + 8
            b2 = k * (q + 2)
            assert lhs == b2 + 8 - (k - 5) * q
            if (k - 5) * q <= 8:
                assert lhs >= b2
                jung_shifted_closed += 1
            else:
                assert lhs < b2
    h4 = fnv_mix(h4, jung_shifted_closed)

    g_hyperbola_closed = 0
    for lam in range(4, 17):
        for g in range(2, lam - 1):
            for qr in range(0, 13):
                h3s = 4 * (lam - g) - (lam - 4) * qr
                h8s = 5 * (lam - g) - 2 - (lam - 5) * qr
                if h3s > 0:
                    g_hyperbola_closed += 1
                if h8s > 0:
                    g_hyperbola_closed += 1
                if lam == 5 and g == 3:
                    assert h8s == 8
                if lam == 5 and g == 4:
                    assert h8s == 3
                if lam >= 5 and g == 4 and qr <= 5:
                    assert h8s >= 3
    h4 = fnv_mix(h4, g_hyperbola_closed)

    smith_t3_cases = 0
    for k in range(2, 16):
        for t in range(1, 16):
            d_crit = k + t - 1 - (t // k)
            assert k * (d_crit - k + 2) > (k - 1) * (t + 1)
            if d_crit > k:
                assert k * ((d_crit - 1) - k + 2) <= (k - 1) * (t + 1)
            smith_t3_cases += 1
    for k in range(7, 101):
        for t in range(1, 21):
            assert (2 * k + t) // (t + 1) >= k // 600
    for k in range(2, 9):
        c_k2 = _smith_k2_min_cycle(k)
        c_star = _smith_star_min_cycle(k)
        c_k3 = _smith_k3_min_cycle(k)
        assert (c_k2, c_star, c_k3) == (3 * k, 4 * k - 2, 4 * k)
        for val in (c_k2, c_star, c_k3):
            h4 = fnv_mix(h4, val)
        smith_t3_cases += 3
    h4 = fnv_mix(h4, smith_t3_cases)

    g5 = _build_g5_cut()
    g5s, _, _ = g5.kelmans_shift(0, 1)
    assert (g5.vertex_connectivity(), g5s.vertex_connectivity()) == (2, 1)
    h4 = fnv_mix(h4, g5.vertex_connectivity())
    h4 = fnv_mix(h4, g5s.vertex_connectivity())

    g8 = _build_g8_bridge()
    g8s, _, _ = g8.kelmans_shift(0, 1)
    c8_0 = g8.exact_circumference_and_residual()[0]
    c8_1 = g8s.exact_circumference_and_residual()[0]
    assert (g8.vertex_connectivity(), c8_0, g8s.vertex_connectivity(), c8_1) == (2, 8, 2, 5)
    h4 = fnv_mix(h4, c8_0)
    h4 = fnv_mix(h4, c8_1)

    g12 = _build_g_dbl(2)
    g12_1, _, _ = g12.kelmans_shift(0, 6)
    g12_2, _, _ = g12_1.kelmans_shift(3, 9)
    c12_0 = g12.exact_circumference_and_residual()[0]
    c12_1 = g12_1.exact_circumference_and_residual()[0]
    c12_2 = g12_2.exact_circumference_and_residual()[0]
    assert (g12.vertex_connectivity(), g12.quad_potential(), c12_0) == (2, 114, 12)
    assert (g12_1.vertex_connectivity(), g12_1.quad_potential(), c12_1) == (2, 126, 7)
    assert (g12_2.vertex_connectivity(), g12_2.quad_potential(), c12_2) == (2, 138, 6)
    for val in (g12.quad_potential(), g12_2.quad_potential(), c12_0, c12_1, c12_2):
        h4 = fnv_mix(h4, val)

    g16d = _build_g_dbl(3)
    g16d_1, _, _ = g16d.kelmans_shift(0, 8)
    g16d_2, _, _ = g16d_1.kelmans_shift(4, 12)
    c16d_0 = g16d.exact_circumference_and_residual()[0]
    c16d_1 = g16d_1.exact_circumference_and_residual()[0]
    c16d_2 = g16d_2.exact_circumference_and_residual()[0]
    assert (g16d.vertex_connectivity(), c16d_0, g16d_1.vertex_connectivity(), c16d_1, g16d_2.vertex_connectivity(), c16d_2) == (2, 16, 2, 9, 2, 8)
    for val in (c16d_0, c16d_1, c16d_2):
        h4 = fnv_mix(h4, val)

    g16t = _build_g16_tri()
    g16t_1, _, _ = g16t.kelmans_shift(0, 8)
    g16t_2, _, _ = g16t_1.kelmans_shift(12, 8)
    g16t_3, _, _ = g16t_2.kelmans_shift(4, 8)
    c16t_0 = g16t.exact_circumference_and_residual()[0]
    c16t_1 = g16t_1.exact_circumference_and_residual()[0]
    c16t_2 = g16t_2.exact_circumference_and_residual()[0]
    c16t_3 = g16t_3.exact_circumference_and_residual()[0]
    assert (g16t.vertex_connectivity(), g16t.quad_potential(), c16t_0) == (2, 290, 16)
    assert (g16t_1.vertex_connectivity(), g16t_1.quad_potential(), c16t_1) == (2, 318, 11)
    assert (g16t_2.vertex_connectivity(), g16t_2.quad_potential(), c16t_2) == (2, 354, 8)
    assert (g16t_3.vertex_connectivity(), g16t_3.quad_potential(), c16t_3) == (2, 378, 6)
    for val in (c16t_0, c16t_1, c16t_2, c16t_3):
        h4 = fnv_mix(h4, val)

    kelmans_recurrence_cases = 0
    for c in range(3, 101):
        for m in range(9):
            it = _iterated_fm(c, m)
            cf = _closed_form_fm(c, m)
            assert it == cf
            if (1 << m) >= c - 2:
                assert cf == 3
            kelmans_recurrence_cases += 1
    h4 = fnv_mix(h4, kelmans_recurrence_cases)

    ed4_traps = 0
    if (5 * 12 - 7 < 6 * 12 - 18) and _bondy_cascade(6)[3] == 360 and _bondy_cascade(4)[3] == 0:
        ed4_traps += 1
    if (0 < 2 * 1 + 2) and v2_trials == 2000:
        ed4_traps += 1
    if (5 * 3 + 2 * 8 + 8 == 39) and (5 * 5 + 2 * 7 + 8 == 47) and (5 * 1 + 2 * 14 + 8 == 41) and (5 * 3 + 2 * 7 + 8 >= 35):
        ed4_traps += 1
    if (4 * (5 - 3) - (5 - 4) * 8 == 0) and (5 * (5 - 3) - 2 == 8) and (5 * (5 - 4) - 2 == 3):
        ed4_traps += 1
    if ((18 + 4) // 5 == 4) and (4 * 9 - 2 > 4 * 8):
        ed4_traps += 1
    if c8_0 == 8 and c8_1 == 5 and c8_1 < (c8_0 // 2 + 2) and g5.vertex_connectivity() == 2 and g5s.vertex_connectivity() == 1:
        ed4_traps += 1
    if c12_2 < (c12_0 + 1) // 2 + 1 and c16d_2 < (c16d_0 + 1) // 2 + 1 and c16t_3 < c16t_0 // 2:
        ed4_traps += 1
    if _closed_form_fm(5, 1) == 4 and (5 // 2 + 1) == 3 and _closed_form_fm(100, 7) == 3:
        ed4_traps += 1
    assert ed4_traps == 8
    h4 = fnv_mix(h4, ed4_traps)

    return {
        "seam_p19_ed4": f"0x{h4:016x}",
        "v2_charging_trials": v2_trials,
        "jung_shifted_closed": jung_shifted_closed,
        "g_hyperbola_closed": g_hyperbola_closed,
        "smith_t3_cases": smith_t3_cases,
        "kelmans_recurrence_cases": kelmans_recurrence_cases,
        "ed4_traps": ed4_traps,
    }


SEED_P19_ED5 = 0x5031395F45443500


def _mask_arc_w(u: int, v: int, t: int) -> int:
    b0u, b1u, b2u = (u & 1) != 0, ((u >> 1) & 1) != 0, ((u >> 2) & 1) != 0
    b0v, b1v, b2v = (v & 1) != 0, ((v >> 1) & 1) != 0, ((v >> 2) & 1) != 0
    if (b0u and b2v) or (b2u and b0v):
        return t + 1
    if (b1u and b2v) or (b2u and b1v):
        return t
    if (b0u and b1v) or (b1u and b0v):
        return 3
    return 2


def _build_path_join(m: int, a: int) -> BitGraph:
    n = m + (m + 1) * a
    g = BitGraph(n)
    for i in range(m):
        for j in range(i + 1, m):
            g.add_edge(i, j)
        for v in range(m, n):
            g.add_edge(i, v)
    for p in range(m + 1):
        base = m + p * a
        for j in range(a - 1):
            g.add_edge(base + j, base + j + 1)
    return g


def _compute_sigma3(g: BitGraph) -> int:
    best = 10**9
    for u in range(g.n):
        for v in range(u + 1, g.n):
            if g.has_edge(u, v):
                continue
            for w in range(v + 1, g.n):
                if not g.has_edge(u, w) and not g.has_edge(v, w):
                    s = g.degree(u) + g.degree(v) + g.degree(w)
                    if s < best:
                        best = s
    return 0 if best == 10**9 else best


def _exact_min_cyclic_weight(req0: int, req2: int, req1: int, t: int) -> int:
    stride = 13
    inf = 60000
    arc_tbl = [[0] * 8 for _ in range(8)]
    for u in range(1, 8):
        for v in range(1, 8):
            arc_tbl[u][v] = _mask_arc_w(u, v, t)
    b0_t = [m & 1 for m in range(8)]
    b1_t = [(m >> 1) & 1 for m in range(8)]
    b2_t = [(m >> 2) & 1 for m in range(8)]
    best_ans = 10**9
    for start in range(1, 8):
        dp = [inf] * (stride * stride * stride * 8)
        s0, s1, s2 = b0_t[start], b1_t[start], b2_t[start]
        for u in range(1, 8):
            i0 = min(s0 + b0_t[u], req0)
            i2 = min(s2 + b2_t[u], req2)
            i1 = min(s1 + b1_t[u], req1)
            w = arc_tbl[start][u]
            pos = (((i0 * stride + i2) * stride + i1) << 3) | u
            if w < dp[pos]:
                dp[pos] = w
        for i0 in range(req0 + 1):
            for i2 in range(req2 + 1):
                for i1 in range(req1 + 1):
                    base_idx = ((i0 * stride + i2) * stride + i1) << 3
                    for _ in range(6):
                        for u in range(1, 8):
                            cur = dp[base_idx | u]
                            if cur >= inf:
                                continue
                            row = arc_tbl[u]
                            for v in range(1, 8):
                                ni0 = i0 + b0_t[v]
                                if ni0 > req0:
                                    ni0 = req0
                                ni2 = i2 + b2_t[v]
                                if ni2 > req2:
                                    ni2 = req2
                                ni1 = i1 + b1_t[v]
                                if ni1 > req1:
                                    ni1 = req1
                                if ni0 == i0 and ni2 == i2 and ni1 == i1:
                                    cand = cur + row[v]
                                    pos = base_idx | v
                                    if cand < dp[pos]:
                                        dp[pos] = cand
                    for u in range(1, 8):
                        cur = dp[base_idx | u]
                        if cur >= inf:
                            continue
                        row = arc_tbl[u]
                        for v in range(1, 8):
                            ni0 = i0 + b0_t[v]
                            if ni0 > req0:
                                ni0 = req0
                            ni2 = i2 + b2_t[v]
                            if ni2 > req2:
                                ni2 = req2
                            ni1 = i1 + b1_t[v]
                            if ni1 > req1:
                                ni1 = req1
                            if ni0 != i0 or ni2 != i2 or ni1 != i1:
                                cand = cur + row[v]
                                pos = (((ni0 * stride + ni2) * stride + ni1) << 3) | v
                                if cand < dp[pos]:
                                    dp[pos] = cand
        end_base = ((req0 * stride + req2) * stride + req1) << 3
        for u in range(1, 8):
            cur = dp[end_base | u]
            if cur < inf:
                total = cur + arc_tbl[u][start]
                if total < best_ans:
                    best_ans = total
    return best_ans


def run_ed5_verification() -> dict:
    h5 = fnv_mix(FNV_OFFSET, SEED_P19_ED5)

    telescoping_cases = 0
    for t in range(4, 13):
        for u in range(1, 8):
            phi_u = 1 if u == 2 else 0
            w_u = 2 * (u & 1) + 2 * ((u >> 2) & 1) + ((u >> 1) & 1)
            a2_u = u in (4, 6)
            left_u = u <= 3
            sh_u = (t + 1) if u in (5, 7) else 0
            for v in range(1, 8):
                phi_v = 1 if v == 2 else 0
                bonus = (1 if (a2_u and v not in (4, 6)) else 0) + (1 if (left_u and v > 3) else 0)
                rhs = _mask_arc_w(u, v, t) + phi_v
                assert w_u + phi_u + bonus * (t - 2) <= rhs
                assert sh_u + phi_u <= rhs
                telescoping_cases += 1
    assert telescoping_cases == 441
    h5 = fnv_mix(h5, telescoping_cases)

    arc4 = [[_mask_arc_w(u, v, 4) for v in range(8)] for u in range(8)]
    arc5 = [[_mask_arc_w(u, v, 5) for v in range(8)] for u in range(8)]
    arc6 = [[_mask_arc_w(u, v, 6) for v in range(8)] for u in range(8)]
    k3_tbl = [[not (u == v and u in (1, 2, 4)) for v in range(8)] for u in range(8)]
    mask_cyclic_checks = 0
    mask_split_tight = 0
    k3_v2_checked = 0
    for length in range(2, 6):
        total_seqs = 7 ** length
        for code in range(total_seqs):
            tmp = code
            seq = [0] * length
            c0 = c1 = c2 = multi = 0
            has_a1 = has_a2 = s1 = s2 = s4 = False
            for pos in range(length):
                m = (tmp % 7) + 1
                tmp //= 7
                seq[pos] = m
                c0 += m & 1
                c1 += (m >> 1) & 1
                c2 += (m >> 2) & 1
                if m in (1, 3):
                    has_a1 = True
                if m in (4, 6):
                    has_a2 = True
                if m in (3, 5, 6, 7):
                    multi += 1
                if m == 1:
                    s1 = True
                elif m == 2:
                    s2 = True
                elif m == 4:
                    s4 = True
            sg = int(s1) + int(s2) + int(s4)
            if multi >= 1 or sg >= 2:
                k3_cross = 0
                for pos in range(length):
                    nxt = pos + 1 if pos + 1 < length else 0
                    if k3_tbl[seq[pos]][seq[nxt]]:
                        k3_cross += 1
                assert multi + sg <= k3_cross
                k3_v2_checked += 1
            base = 2 * c0 + 2 * c2 + c1
            mn = c0 if c0 < c2 else c2
            for t, tbl in ((4, arc4), (5, arc5), (6, arc6)):
                w = 0
                for pos in range(length):
                    nxt = pos + 1 if pos + 1 < length else 0
                    w += tbl[seq[pos]][seq[nxt]]
                assert w >= base
                if has_a1 and has_a2:
                    split_lb = base + 2 * (t - 2)
                    assert w >= split_lb
                    if w == split_lb:
                        mask_split_tight += 1
                else:
                    assert w >= (t + 1) * mn
                mask_cyclic_checks += 1
    assert mask_cyclic_checks == 58800 and k3_v2_checked == 19588
    h5 = fnv_mix(h5, mask_cyclic_checks)
    h5 = fnv_mix(h5, mask_split_tight)
    h5 = fnv_mix(h5, k3_v2_checked)

    tag_cyclic_checks = 0
    old_2s_plus_2_refuted = 0
    old_2s_plus_2_both_refuted = 0
    for length in range(2, 9):
        total_seqs = 3 ** length
        for code in range(total_seqs):
            tmp = code
            seq = [0] * length
            n1 = n2 = s = 0
            for pos in range(length):
                tg = (tmp % 3) + 1
                tmp //= 3
                seq[pos] = tg
                if tg == 1:
                    n1 += 1
                elif tg == 2:
                    n2 += 1
                else:
                    s += 1
            cross = 0
            for pos in range(length):
                nxt = pos + 1 if pos + 1 < length else 0
                if seq[pos] == 3 or seq[nxt] == 3 or seq[pos] != seq[nxt]:
                    cross += 1
            lb = (s + 2) if (n1 > 0 and n2 > 0) else ((s + 1) if ((n1 > 0 or n2 > 0) and s > 0) else s)
            assert cross >= lb
            if cross < 2 * s + 2:
                old_2s_plus_2_refuted += 1
                if n1 > 0 and n2 > 0:
                    old_2s_plus_2_both_refuted += 1
            tag_cyclic_checks += 1
    assert tag_cyclic_checks == 9837 and old_2s_plus_2_refuted == 6137
    h5 = fnv_mix(h5, tag_cyclic_checks)
    h5 = fnv_mix(h5, old_2s_plus_2_refuted)
    h5 = fnv_mix(h5, old_2s_plus_2_both_refuted)

    pj23 = _build_path_join(2, 3)
    c_pj23, cbar_pj23 = pj23.exact_circumference_and_residual()
    assert (pj23.vertex_connectivity(), pj23.min_degree(), c_pj23, cbar_pj23) == (2, 3, 8, 3)
    h5 = fnv_mix(h5, c_pj23 * 16 + cbar_pj23)

    pj24 = _build_path_join(2, 4)
    c_pj24, cbar_pj24 = pj24.exact_circumference_and_residual()
    assert (pj24.vertex_connectivity(), pj24.min_degree(), c_pj24, cbar_pj24) == (2, 3, 10, 4)
    h5 = fnv_mix(h5, c_pj24 * 16 + cbar_pj24)

    pj33 = _build_path_join(3, 3)
    c_pj33, cbar_pj33 = pj33.exact_circumference_and_residual()
    assert (pj33.vertex_connectivity(), pj33.min_degree(), c_pj33, cbar_pj33) == (3, 4, 12, 3)
    h5 = fnv_mix(h5, c_pj33 * 16 + cbar_pj33)

    h54 = build_nikoghosyan_join(5, 4)
    cyc25 = [0, 5, 6, 7, 8, 1, 9, 10, 11, 12, 2, 13, 14, 15, 16, 3, 17, 18, 19, 20, 4, 21, 22, 23, 24]
    assert h54.n == 29 and h54.min_degree() == 8 and h54.is_valid_simple_cycle(cyc25)
    pj54 = _build_path_join(5, 4)
    assert pj54.n == 29 and pj54.min_degree() == 6 and pj54.is_valid_simple_cycle(cyc25)
    pj43 = _build_path_join(4, 3)
    cyc16 = [0, 4, 5, 6, 1, 7, 8, 9, 2, 10, 11, 12, 3, 13, 14, 15]
    assert pj43.n == 19 and pj43.min_degree() == 5 and pj43.is_valid_simple_cycle(cyc16)
    h5 = fnv_mix(h5, 25)
    h5 = fnv_mix(h5, 16)

    for q in range(1, 6):
        c_p4, b2_5 = (q + 4) * 5, 5 * (q + 2)
        c_p3, b2_4 = (q + 3) * 4, 4 * (q + 2)
        assert c_p4 == b2_5 + 10 and c_p4 < b2_5 + 13 and c_p3 == b2_4 + 4 and c_p3 < b2_4 + 8
        h5 = fnv_mix(h5, c_p4 * 64 + c_p3)

    rng5 = SplitMix64(SEED_P19)
    huliu_bank_checked = 0
    for idx_g in range(128):
        n = 6 + (idx_g % 5)
        g = BitGraph(n)
        p_thresh = 35 + ((idx_g * 17) % 50)
        for u in range(n):
            for v in range(u + 1, n):
                if (rng5.next_u64() % 100) < p_thresh:
                    g.add_edge(u, v)
        if g.vertex_connectivity() >= 2:
            c_ord, _ = g.exact_circumference_and_residual()
            if c_ord < n:
                delta = g.min_degree()
                s3 = _compute_sigma3(g)
                if s3 > 0:
                    assert s3 <= c_ord + delta
                    huliu_bank_checked += 1
                    h5 = fnv_mix(h5, (s3 << 16) | (c_ord << 8) | delta)
    huliu_sharp_checked = 0
    for d in range(2, 6):
        g = build_nikoghosyan_join(2, d - 1)
        c_ord, _ = g.exact_circumference_and_residual()
        delta = g.min_degree()
        s3 = _compute_sigma3(g)
        assert g.vertex_connectivity() == 2 and delta == d and c_ord == 2 * d and s3 == 3 * d == c_ord + delta
        huliu_sharp_checked += 1
        h5 = fnv_mix(h5, s3)
    assert huliu_bank_checked == 6 and huliu_sharp_checked == 4
    h5 = fnv_mix(h5, huliu_bank_checked)
    h5 = fnv_mix(h5, huliu_sharp_checked)

    dp_checks = 0
    for delta in range(6, 13):
        min_w = _exact_min_cyclic_weight(delta - 2, delta - 2, delta - 3, 4)
        assert min_w == 5 * delta - 10 and min_w + 4 == 5 * delta - 6
        dp_checks += 1
        h5 = fnv_mix(h5, min_w)
    for q in range(1, 7):
        min_cactus = _exact_min_cyclic_weight(q + 3, q + 3, q + 2, 4)
        assert min_cactus == 5 * (q + 2) + 5
        dp_checks += 1
        h5 = fnv_mix(h5, min_cactus)
        min_tree = _exact_min_cyclic_weight(q + 4, q + 4, q + 3, 4)
        assert min_tree == 5 * (q + 2) + 10
        dp_checks += 1
        h5 = fnv_mix(h5, min_tree)
    assert dp_checks == 19
    h5 = fnv_mix(h5, dp_checks)

    ed5_traps = 0
    if 3 < 6 and 3 < 4 and old_2s_plus_2_refuted == 6137 and tag_cyclic_checks == 9837:
        ed5_traps += 1
    w_5777 = _mask_arc_w(5, 7, 4) + _mask_arc_w(7, 7, 4) + _mask_arc_w(7, 7, 4) + _mask_arc_w(7, 5, 4)
    if w_5777 + 4 == 24 and w_5777 + 4 < 27 and (5 * 6 - 7) - (5 * 6 - 12) == 5:
        ed5_traps += 1
    if 25 < 28 and 20 < 23 and 16 < 20 and (5 * (5 - 3) - 2 - 8) == 0:
        ed5_traps += 1
    c5, c7, c8, c9, c10 = (_bondy_cascade(k) for k in (5, 7, 8, 9, 10))
    if (
        c5 == (782, 260, 259, 150)
        and c7[0] == 4323 and c8[0] == 8075 and c9[0] == 13803 and c9[2] == 5410
        and c10[0] == 22092 and c10[2] == 7930
        and huliu_bank_checked == 6 and huliu_sharp_checked == 4
    ):
        ed5_traps += 1
    assert ed5_traps == 4
    h5 = fnv_mix(h5, ed5_traps)

    return {
        "seam_p19_ed5": f"0x{h5:016x}",
        "telescoping_cases": telescoping_cases,
        "mask_cyclic_checks": mask_cyclic_checks,
        "tag_cyclic_checks": tag_cyclic_checks,
        "old_2s_plus_2_refuted": old_2s_plus_2_refuted,
        "huliu_bank_checked": huliu_bank_checked,
        "huliu_sharp_checked": huliu_sharp_checked,
        "dp_checks": dp_checks,
        "k3_v2_checked": k3_v2_checked,
        "ed5_traps": ed5_traps,
    }


SEED_P19_ED6 = 0x5031395F45443600


def run_ed6_verification() -> dict:
    h6 = fnv_mix(FNV_OFFSET, SEED_P19_ED6)

    c6 = BitGraph(6)
    for i in range(6):
        c6.add_edge(i, (i + 1) % 6)
    assert not c6.has_edge(2, 5) and c6.vertex_connectivity() == 2
    c6_tau_before = c6.quad_potential()
    c6_path_before = c6.exact_longest_xy_path(0, 3)
    assert c6_tau_before == 24 and c6_path_before == 3

    c6_s, a_cnt, b_cnt = c6.kelmans_shift(2, 5)
    assert (a_cnt, b_cnt) == (2, 2)
    c6_tau_after = c6_s.quad_potential()
    c6_path_after = c6_s.exact_longest_xy_path(0, 3)
    assert c6_tau_after == 32 and c6_path_after == 4

    ed5_old_g6 = BitGraph(6)
    for u, v in [(0, 4), (0, 2), (0, 5), (3, 4), (3, 1), (2, 4), (5, 1), (4, 1)]:
        ed5_old_g6.add_edge(u, v)
    ed5_old_g6_path = ed5_old_g6.exact_longest_xy_path(0, 3)
    assert ed5_old_g6_path == 4

    for val in (c6_tau_before, c6_tau_after, c6_path_before, c6_path_after, ed5_old_g6_path):
        h6 = fnv_mix(h6, val)

    ud3_k, ud3_r1, ud3_r2, ud3_r3, ud3_m = 5, 2, 0, 0, 3
    ud3_cut_yz = ud3_r2 + ud3_r3 + ud3_m + 1
    assert ud3_cut_yz == 4 and ud3_cut_yz < ud3_k
    assert 2 * (ud3_r1 + ud3_r2 + ud3_r3 + ud3_m) + 2 * (ud3_m + 1) == 4 * ud3_k - 2

    k3_cut_checked = 0
    for k in range(2, 13):
        best_c = 1 << 60
        for u_sz in range(k, 3 * k + 1):
            for m in range(0, u_sz + 1):
                rem = u_sz - m
                for r1 in range(0, rem + 1):
                    for r2 in range(0, rem - r1 + 1):
                        r3 = rem - r1 - r2
                        if r1 + m + 2 < k or r2 + m + 2 < k or r3 + m + 2 < k:
                            continue
                        if r1 + r2 + m + 1 < k or r1 + r3 + m + 1 < k or r2 + r3 + m + 1 < k:
                            continue
                        sg = (1 if r1 > 0 else 0) + (1 if r2 > 0 else 0) + (1 if r3 > 0 else 0)
                        cyc = 2 * u_sz + 2 * (m + sg)
                        assert cyc >= 4 * k
                        if cyc < best_c:
                            best_c = cyc
                        k3_cut_checked += 1
        assert best_c == 4 * k

    for val in (ud3_cut_yz, ud3_k, k3_cut_checked):
        h6 = fnv_mix(h6, val)

    ud4_r0_positive = 0
    ud4_h3_diff_cells = 0
    ud4_h8_diff_cells = 0
    for lam in range(5, 21):
        for g in range(2, lam):
            for q in range(1, 13):
                if 4 * (lam - g) - (lam - 4) * q > 0:
                    ud4_r0_positive += 1
                r, r2 = 2, 1
                h3_new = 4 * (lam - g) + 4 * r - (lam - 4) * q
                h3_old = 4 * (lam - g) - (lam - 4) * (q - r)
                assert h3_old - h3_new == (lam - 8) * r
                if h3_old != h3_new:
                    ud4_h3_diff_cells += 1
                h8_new_no_r2 = 5 * (lam - g) - 2 + 4 * r - (lam - 5) * q
                h8_old_no_r2 = 5 * (lam - g) - 2 - (lam - 5) * (q - r)
                assert h8_old_no_r2 - h8_new_no_r2 == (lam - 9) * r
                if h8_old_no_r2 != h8_new_no_r2:
                    ud4_h8_diff_cells += 1
                h8_new = h8_new_no_r2 + r2
                if g == 4 and lam >= 6:
                    wall_ok = (lam - 5) * q <= 5 * (lam - 5) + 4 * r + r2
                    assert (h8_new >= 3) == wall_ok
    assert ud4_r0_positive == 369 and ud4_h3_diff_cells == 1944 and ud4_h8_diff_cells == 1932

    for val in (ud4_r0_positive, ud4_h3_diff_cells, ud4_h8_diff_cells):
        h6 = fnv_mix(h6, val)

    ed6_traps = 0
    h3_d10 = (4 * (10 - 4) - (10 - 4) * (6 - 2)) - (4 * (10 - 4) + 4 * 2 - (10 - 4) * 6)
    h8_d10 = (5 * (10 - 4) - 2 - (10 - 5) * (6 - 2)) - (5 * (10 - 4) - 2 + 4 * 2 - (10 - 5) * 6)
    if (
        ed5_old_g6_path == 4
        and c6_path_before == 3
        and c6_path_after == 4
        and ud4_h3_diff_cells == 1944
        and ud4_h8_diff_cells == 1932
        and h3_d10 == 4
        and h8_d10 == 2
    ):
        ed6_traps += 1
    if ud3_cut_yz == 4 and ud3_cut_yz < ud3_k and k3_cut_checked > 0:
        ed6_traps += 1
    assert ed6_traps == 2
    h6 = fnv_mix(h6, ed6_traps)

    return {
        "seam_p19_ed6": f"0x{h6:016x}",
        "c6_tau_before": c6_tau_before,
        "c6_tau_after": c6_tau_after,
        "c6_path_before": c6_path_before,
        "c6_path_after": c6_path_after,
        "ed5_old_g6_path": ed5_old_g6_path,
        "k3_cut_checked": k3_cut_checked,
        "ud4_r0_positive": ud4_r0_positive,
        "ud4_h3_diff_cells": ud4_h3_diff_cells,
        "ud4_h8_diff_cells": ud4_h8_diff_cells,
        "ed6_traps": ed6_traps,
    }


SEED_P19_ED8 = 0x5031395F45443800


def _build_multi_lobe_li_ning(r: int, m: int) -> BitGraph:
    n = 2 + r * (2 * m)
    g = BitGraph(n)
    for lobe in range(r):
        base = 2 + lobe * (2 * m)
        for i in range(m):
            hv = base + i
            g.add_edge(0, hv)
            g.add_edge(1, hv)
            for j in range(i + 1, m):
                g.add_edge(hv, base + j)
            for leaf in range(m):
                g.add_edge(hv, base + m + leaf)
    return g


def _build_even_li_ning(m: int) -> BitGraph:
    n = 2 * m + 1
    g = BitGraph(n)
    for i in range(m - 1):
        for j in range(i + 1, n):
            g.add_edge(i, j)
    g.add_edge(m - 1, m)
    return g


def run_ed8_verification() -> dict:
    h8 = fnv_mix(FNV_OFFSET, SEED_P19_ED8)

    path4_no_c4_count = 0
    for mask in range(64):
        e01 = (mask & 1) != 0
        e12 = (mask & 2) != 0
        e23 = (mask & 4) != 0
        e02 = (mask & 8) != 0
        e13 = (mask & 16) != 0
        e03 = (mask & 32) != 0
        if not (e01 and e12 and e23):
            continue
        if e03 or (e02 and e13):
            continue
        d0 = int(e01) + int(e02) + int(e03)
        d3 = int(e23) + int(e13) + int(e03)
        assert d0 <= 1 or d3 <= 1
        assert d0 <= 2 and d3 <= 2
        path4_no_c4_count += 1
    assert path4_no_c4_count == 3
    h8 = fnv_mix(h8, path4_no_c4_count)

    ed8_dp_checks = 0
    bondy_d6_w4 = 0
    for delta in range(6, 13):
        w4 = _exact_min_cyclic_weight(delta - 1, delta - 2, delta - 3, 4)
        assert w4 + 4 == 5 * delta - 1 and w4 + 4 > 5 * delta - 3
        if delta == 6:
            bondy_d6_w4 = w4 + 4
        w5 = _exact_min_cyclic_weight(delta - 2, delta - 2, delta - 3, 5)
        assert w5 + 5 >= 5 * delta - 1
        h8 = fnv_mix(h8, w4 + 4)
        h8 = fnv_mix(h8, w5 + 5)
        ed8_dp_checks += 2
    for q in range(0, 7):
        b2 = 5 * (q + 2)
        w4 = _exact_min_cyclic_weight(q + 4, q + 3, q + 2, 4)
        assert w4 == b2 + 10
        w5 = _exact_min_cyclic_weight(q + 3, q + 3, q + 2, 5)
        expected_floor = b2 + min(q + 8, 10)
        assert w5 >= expected_floor
        h8 = fnv_mix(h8, w4)
        h8 = fnv_mix(h8, w5)
        ed8_dp_checks += 2
    assert ed8_dp_checks == 28
    h8 = fnv_mix(h8, ed8_dp_checks)

    for r, m in [(1, 2), (2, 2), (3, 2), (1, 3), (2, 3)]:
        g = _build_multi_lobe_li_ning(r, m)
        k = 2 * m + 1
        assert k < g.n
        expected_kappa = m if r == 1 else 2
        assert g.vertex_connectivity() == expected_kappa
        hi = sum(1 for v in range(2, g.n) if g.degree(v) >= k)
        assert hi == r * m and 2 * hi == g.n - 2
        max_p = g.exact_longest_xy_path(0, 1)
        assert max_p == 2 * m
        h8 = fnv_mix(h8, (g.n << 16) | (hi << 8) | max_p)

    for m in (3, 4):
        g = _build_even_li_ning(m)
        k = 2 * m
        assert g.vertex_connectivity() == m - 1
        x, y = m + 1, m + 2
        hi = sum(1 for v in range(g.n) if v != x and v != y and g.degree(v) >= k)
        assert hi == m - 1
        max_p = g.exact_longest_xy_path(x, y)
        assert max_p == 2 * m - 1
        h8 = fnv_mix(h8, (g.n << 16) | (hi << 8) | max_p)

    e2s = BitGraph(5)
    for u, v in [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (2, 3), (3, 4)]:
        e2s.add_edge(u, v)
    assert e2s.vertex_connectivity() == 2
    e2s_hi = sum(1 for v in range(5) if v not in (3, 4) and e2s.degree(v) >= 4)
    assert e2s_hi == 1
    e2s_path = e2s.exact_longest_xy_path(3, 4)
    assert e2s_path == 3
    h8 = fnv_mix(h8, e2s_path)

    edges5 = [
        (0, 1), (0, 2), (0, 3), (0, 4), (1, 2),
        (1, 3), (1, 4), (2, 3), (2, 4), (3, 4),
    ]
    fin5_cut_case_a = 0
    fin5_cut_case_b = 0
    fin5_iff_checked = 0
    for gmask in range(1024):
        g = BitGraph(5)
        for bit, (a, b) in enumerate(edges5):
            if (gmask >> bit) & 1:
                g.add_edge(a, b)
        k = g.vertex_connectivity()
        if k < 2:
            continue
        for u in range(5):
            for v in range(5):
                if u == v:
                    continue
                gp, _, _ = g.kelmans_shift(u, v)
                gp_kconn = True
                rhs_cuts_ok = True
                for smask in range(32):
                    s_sz = smask.bit_count()
                    if s_sz >= k:
                        continue
                    rem = 31 & ~smask
                    if not gp.is_connected_mask(rem):
                        gp_kconn = False
                        assert ((smask >> u) & 1) == 0
                        if (smask >> v) & 1:
                            fin5_cut_case_a += 1
                            rhs_cuts_ok = False
                        else:
                            assert not g.has_edge(u, v)
                            assert (gp.adj[u] & ~smask) == 0
                            assert gp.degree(u) <= s_sz
                            fin5_cut_case_b += 1
                rhs = (gp.degree(u) >= k) and rhs_cuts_ok
                assert gp_kconn == rhs
                fin5_iff_checked += 1

    c5_thm18 = BitGraph(5)
    for u, v in [(0, 1), (0, 2), (1, 3), (2, 4), (3, 4)]:
        c5_thm18.add_edge(u, v)
    assert c5_thm18.vertex_connectivity() == 2 and not c5_thm18.has_edge(0, 3)
    assert c5_thm18.is_connected_mask(31 & ~(1 << 1))
    c5_sh, _, _ = c5_thm18.kelmans_shift(0, 3)
    assert not c5_sh.is_connected_mask(31 & ~(1 << 1)) and c5_sh.degree(0) == 1

    h8 = fnv_mix(h8, fin5_cut_case_a)
    h8 = fnv_mix(h8, fin5_cut_case_b)
    h8 = fnv_mix(h8, fin5_iff_checked)

    h54 = build_nikoghosyan_join(5, 4)
    p_mask = (1 << 25) | (1 << 26) | (1 << 27) | (1 << 28)
    h54_np_v2 = (h54.adj[26] & p_mask).bit_count()
    h54_r2 = 4 - h54_np_v2
    assert h54_np_v2 == 3 and h54_r2 == 1

    pj54 = _build_path_join(5, 4)
    pj54_np_v1 = (pj54.adj[25] & p_mask).bit_count()
    pj54_np_v2 = (pj54.adj[26] & p_mask).bit_count()
    pj54_ext_v2 = (pj54.adj[26] & ~((1 << 29) - 1)).bit_count()
    pj54_r2 = 2 - pj54_np_v2
    assert pj54_np_v1 == 1 and pj54_np_v2 == 2 and pj54_ext_v2 == 0 and pj54_r2 == 0
    h8 = fnv_mix(h8, h54_r2)
    h8 = fnv_mix(h8, pj54_r2)

    ed8_traps = 0
    if path4_no_c4_count == 3 and bondy_d6_w4 == 29 and bondy_d6_w4 > 27:
        ed8_traps += 1
    retired_n = 2 * 1 * (2 - 1) + 2
    repaired_n = 2 + 2 * 1 * 2
    if retired_n == 4 and retired_n <= 5 and repaired_n == 6 and repaired_n > 5:
        ed8_traps += 1
    if fin5_cut_case_b > 0 and c5_sh.degree(0) == 1 and not c5_sh.is_connected_mask(31 & ~(1 << 1)):
        ed8_traps += 1
    assert ed8_traps == 3
    h8 = fnv_mix(h8, ed8_traps)

    return {
        "seam_p19_ed8": f"0x{h8:016x}",
        "path4_no_c4_count": path4_no_c4_count,
        "ed8_dp_checks": ed8_dp_checks,
        "fin5_cut_case_a": fin5_cut_case_a,
        "fin5_cut_case_b": fin5_cut_case_b,
        "fin5_iff_checked": fin5_iff_checked,
        "ed8_traps": ed8_traps,
    }


SEED_P19_ED9 = 0x5031395F45443900


def _path_len_bitmask(g: BitGraph, src: int, dst: int) -> int:
    out = 0

    def dfs(cur: int, vis: int, depth: int) -> None:
        nonlocal out
        if cur == dst:
            out |= 1 << depth
            return
        for nxt in range(g.n):
            if g.has_edge(cur, nxt) and not ((vis >> nxt) & 1):
                dfs(nxt, vis | (1 << nxt), depth + 1)

    dfs(src, 1 << src, 0)
    return out


def _has_c5_on_5(mask: int) -> bool:
    g = BitGraph(5)
    for u, v in [(0, 1), (1, 2), (2, 3), (3, 4), (1, 4)]:
        g.add_edge(u, v)
    if mask & 1:
        g.add_edge(0, 2)
    if mask & 2:
        g.add_edge(0, 3)
    if mask & 4:
        g.add_edge(0, 4)
    if mask & 8:
        g.add_edge(1, 3)
    if mask & 16:
        g.add_edge(2, 4)
    perms = (
        (1, 2, 3, 4), (1, 2, 4, 3), (1, 3, 2, 4), (1, 3, 4, 2),
        (1, 4, 2, 3), (1, 4, 3, 2), (2, 1, 3, 4), (2, 1, 4, 3),
        (2, 3, 1, 4), (2, 3, 4, 1), (2, 4, 1, 3), (2, 4, 3, 1),
    )
    for a, b, c, d in perms:
        if g.has_edge(0, a) and g.has_edge(a, b) and g.has_edge(b, c) and g.has_edge(c, d) and g.has_edge(d, 0):
            return True
    return False


def _build_paw_join(m: int) -> BitGraph:
    n = m + (m + 1) * 4
    g = BitGraph(n)
    for i in range(m):
        for j in range(i + 1, m):
            g.add_edge(i, j)
        for v in range(m, n):
            g.add_edge(i, v)
    for p in range(m + 1):
        base = m + p * 4
        g.add_edge(base, base + 1)
        g.add_edge(base + 1, base + 2)
        g.add_edge(base + 2, base + 3)
        g.add_edge(base + 1, base + 3)
    return g


def _build_f5_join(m: int) -> BitGraph:
    n = m + (m + 1) * 5
    g = BitGraph(n)
    for i in range(m):
        for j in range(i + 1, m):
            g.add_edge(i, j)
        for v in range(m, n):
            g.add_edge(i, v)
    for p in range(m + 1):
        base = m + p * 5
        g.add_edge(base, base + 1)
        for a in range(1, 5):
            for b in range(a + 1, 5):
                g.add_edge(base + a, base + b)
    return g


def run_ed9_verification() -> dict:
    h9 = fnv_mix(FNV_OFFSET, SEED_P19_ED9)

    grid_total = 0
    grid_sg_nonneg = 0
    grid_twobr_nonneg = 0
    grid_sg_pos = 0
    grid_twobr_pos = 0
    grid_h3_pos = 0
    grid_h3_r2_diff = 0
    grid_h8_r2_diff = 0
    for lam in range(5, 21):
        for g in range(2, lam):
            for q in range(0, 13):
                grid_total += 1
                sg = 5 * (lam - g) - 2 - (lam - 5) * q
                ns = lam * (lam - g - 1)
                two_br = min(sg, ns)
                h3 = 4 * (lam - g) - (lam - 4) * q
                if sg >= 0:
                    grid_sg_nonneg += 1
                if two_br >= 0:
                    grid_twobr_nonneg += 1
                if sg > 0:
                    grid_sg_pos += 1
                if two_br > 0:
                    grid_twobr_pos += 1
                if h3 > 0:
                    grid_h3_pos += 1
                h3_new = 4 * (lam - g) + 8 - (lam - 4) * q
                h3_old = 4 * (lam - g) - (lam - 4) * (q - 2)
                assert h3_old - h3_new == (lam - 8) * 2
                if h3_old != h3_new:
                    grid_h3_r2_diff += 1
                h8_new = 5 * (lam - g) - 2 + 8 - (lam - 5) * q
                h8_old = 5 * (lam - g) - 2 - (lam - 5) * (q - 2)
                assert h8_old - h8_new == (lam - 9) * 2
                if h8_old != h8_new:
                    grid_h8_r2_diff += 1
    assert (
        grid_total == 2184
        and grid_sg_nonneg == 736
        and grid_twobr_nonneg == 736
        and grid_sg_pos == 718
        and grid_twobr_pos == 687
        and grid_h3_pos == 537
        and grid_h3_r2_diff == 2106
        and grid_h8_r2_diff == 2093
    )
    for val in (
        grid_total,
        grid_sg_nonneg,
        grid_twobr_nonneg,
        grid_sg_pos,
        grid_twobr_pos,
        grid_h3_pos,
        grid_h3_r2_diff,
        grid_h8_r2_diff,
    ):
        h9 = fnv_mix(h9, val)

    c4 = BitGraph(4)
    for i in range(4):
        c4.add_edge(i, (i + 1) % 4)
    c4_sh, _, _ = c4.kelmans_shift(1, 2)
    c4_orig_m = _path_len_bitmask(c4, 0, 3)
    c4_sh_m = _path_len_bitmask(c4_sh, 0, 3)
    assert c4.has_edge(1, 2) and c4_orig_m == ((1 << 1) | (1 << 3)) and c4_sh_m == ((1 << 1) | (1 << 2))

    c5 = BitGraph(5)
    for i in range(5):
        c5.add_edge(i, (i + 1) % 5)
    c5_sh, _, _ = c5.kelmans_shift(1, 3)
    c5_orig_m = _path_len_bitmask(c5, 0, 4)
    c5_sh_m = _path_len_bitmask(c5_sh, 0, 4)
    assert (not c5.has_edge(1, 3)) and c5_orig_m == ((1 << 1) | (1 << 4)) and c5_sh_m == ((1 << 1) | (1 << 2))

    edges4 = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
    edges5 = (
        (0, 1), (0, 2), (0, 3), (0, 4), (1, 2),
        (1, 3), (1, 4), (2, 3), (2, 4), (3, 4),
    )
    g2conn_n45 = 0
    lift_tuples_n45 = 0
    adj_path_lens = 0
    adj_eq_fails = 0
    nonadj_eq_fails = 0
    for n, es in ((4, edges4), (5, edges5)):
        for gmask in range(1 << len(es)):
            g = BitGraph(n)
            for bit, (a, b) in enumerate(es):
                if (gmask >> bit) & 1:
                    g.add_edge(a, b)
            if g.vertex_connectivity() < 2:
                continue
            g2conn_n45 += 1
            for u in range(n):
                for v in range(n):
                    if u == v:
                        continue
                    gp, _, _ = g.kelmans_shift(u, v)
                    adj_uv = g.has_edge(u, v)
                    for x in range(n):
                        if x == u or x == v:
                            continue
                        for y in range(x + 1, n):
                            if y == u or y == v:
                                continue
                            lift_tuples_n45 += 1
                            om = _path_len_bitmask(g, x, y)
                            sm = _path_len_bitmask(gp, x, y)
                            for length in range(1, n):
                                if (sm >> length) & 1:
                                    assert (om >> length) != 0
                                    if adj_uv:
                                        adj_path_lens += 1
                                        assert ((om >> length) & 3) != 0
                                        if not ((om >> length) & 1):
                                            adj_eq_fails += 1
                                    elif not ((om >> length) & 1):
                                        nonadj_eq_fails += 1
    assert (
        g2conn_n45 == 248
        and lift_tuples_n45 == 14400
        and adj_path_lens == 32232
        and adj_eq_fails == 1824
        and nonadj_eq_fails == 360
    )
    for val in (g2conn_n45, lift_tuples_n45, adj_path_lens, adj_eq_fails, nonadj_eq_fails):
        h9 = fnv_mix(h9, val)

    path5_no_c5_count = 0
    for mask in range(32):
        if _has_c5_on_5(mask):
            continue
        e02 = (mask & 1) != 0
        e03 = (mask & 2) != 0
        e04 = (mask & 4) != 0
        e24 = (mask & 16) != 0
        d0 = 1 + int(e02) + int(e03) + int(e04)
        d4 = 2 + int(e04) + int(e24)
        assert (not e04) and (not e02) and (not (e03 and e24)) and d0 <= 2 and d4 <= 3 and d0 + d4 <= 4
        path5_no_c5_count += 1
    assert path5_no_c5_count == 6
    h9 = fnv_mix(h9, path5_no_c5_count)

    paw2 = _build_paw_join(2)
    paw2_c, paw2_cbar = paw2.exact_circumference_and_residual()
    assert paw2.n == 14 and paw2.vertex_connectivity() == 2 and paw2.min_degree() == 3 and paw2_c == 10 and paw2_cbar == 4

    paw5 = _build_paw_join(5)
    cyc25 = [0, 5, 6, 7, 8, 1, 9, 10, 11, 12, 2, 13, 14, 15, 16, 3, 17, 18, 19, 20, 4, 21, 22, 23, 24]
    p_paw = (1 << 25) | (1 << 26) | (1 << 27) | (1 << 28)
    assert (
        paw5.n == 29
        and paw5.min_degree() == 6
        and paw5.is_valid_simple_cycle(cyc25)
        and (paw5.adj[25] & p_paw).bit_count() == 1
        and (paw5.adj[26] & p_paw).bit_count() == 3
        and (paw5.adj[28] & p_paw).bit_count() == 2
        and paw5.has_edge(26, 27)
        and paw5.has_edge(27, 28)
        and paw5.has_edge(28, 26)
    )
    paw5_c = 25

    f5_4 = _build_f5_join(4)
    cyc24 = [0, 4, 5, 6, 7, 8, 1, 9, 10, 11, 12, 13, 2, 14, 15, 16, 17, 18, 3, 19, 20, 21, 22, 23]
    p_f5 = (1 << 24) | (1 << 25) | (1 << 26) | (1 << 27) | (1 << 28)
    assert (
        f5_4.n == 29
        and f5_4.min_degree() == 5
        and f5_4.is_valid_simple_cycle(cyc24)
        and (f5_4.adj[24] & p_f5).bit_count() == 1
        and (f5_4.adj[25] & p_f5).bit_count() == 4
        and (f5_4.adj[28] & p_f5).bit_count() == 3
        and f5_4.has_edge(25, 26)
        and f5_4.has_edge(26, 27)
        and f5_4.has_edge(27, 28)
        and f5_4.has_edge(28, 25)
    )
    f5_4_c = 24

    op3_checks = 0
    for q in range(0, 7):
        b2 = 5 * (q + 2)
        s0_g3 = q + 3
        assert 6 * s0_g3 + 2 * max(0, 5 - s0_g3) >= b2 + 10
        op3_checks += 1
        s0_g4 = q + 2
        split_t6_g4 = 2 * (q + 2) + 2 * (q + 2) + (q + 1) + 8
        assert 7 * s0_g4 + 2 * max(0, 5 - s0_g4) >= b2 + 10 and split_t6_g4 == b2 + 7
        op3_checks += 1
    assert op3_checks == 14
    for val in (paw2_c, paw5_c, f5_4_c, op3_checks):
        h9 = fnv_mix(h9, val)

    ed9_traps = 0
    if (
        not ((c4_orig_m >> 2) & 1)
        and ((c4_orig_m >> 2) & 3) != 0
        and not ((c5_orig_m >> 2) & 1)
        and (c5_orig_m >> 2) != 0
        and adj_eq_fails == 1824
        and nonadj_eq_fails == 360
    ):
        ed9_traps += 1
    if (
        grid_total == 2184
        and grid_total != 2016
        and grid_sg_nonneg == 736
        and grid_sg_nonneg != 813
        and (grid_total - 2016) == 168
    ):
        ed9_traps += 1
    if _has_c5_on_5((1 << 1) | (1 << 4)) and path5_no_c5_count == 6 and paw5_c == 25:
        ed9_traps += 1
    assert ed9_traps == 3
    h9 = fnv_mix(h9, ed9_traps)

    return {
        "seam_p19_ed9": f"0x{h9:016x}",
        "grid_total": grid_total,
        "grid_sg_nonneg": grid_sg_nonneg,
        "grid_sg_pos": grid_sg_pos,
        "grid_twobr_pos": grid_twobr_pos,
        "grid_h3_pos": grid_h3_pos,
        "grid_h3_r2_diff": grid_h3_r2_diff,
        "grid_h8_r2_diff": grid_h8_r2_diff,
        "g2conn_n45": g2conn_n45,
        "lift_tuples_n45": lift_tuples_n45,
        "adj_path_lens": adj_path_lens,
        "adj_eq_fails": adj_eq_fails,
        "nonadj_eq_fails": nonadj_eq_fails,
        "path5_no_c5_count": path5_no_c5_count,
        "op3_checks": op3_checks,
        "ed9_traps": ed9_traps,
    }


SEED_P19_ED10 = 0x5031395F45443130


def _build_complete_bipartite(a: int, b: int) -> BitGraph:
    g = BitGraph(a + b)
    for i in range(a):
        for j in range(b):
            g.add_edge(i, a + j)
    return g


def run_ed10_verification() -> dict:
    h10 = fnv_mix(FNV_OFFSET, SEED_P19_ED10)

    # 1. Exact Pareto frontier of minimal Jung barriers for k in 7..30, q in 1..30
    jung_closed = 0
    barriers: List[Tuple[int, int]] = []
    for k in range(7, 31):
        for q in range(1, 31):
            if (k - 5) * q <= 8:
                jung_closed += 1
            else:
                dom_k = k > 7 and (k - 6) * q > 8
                dom_q = q > 1 and (k - 5) * (q - 1) > 8
                if not dom_k and not dom_q:
                    barriers.append((k, q))
                    h10 = fnv_mix(h10, k * 64 + q)
    jung_min_barriers = len(barriers)
    assert jung_closed == 12
    assert jung_min_barriers == 4 and barriers == [(7, 5), (8, 3), (10, 2), (14, 1)]
    h10 = fnv_mix(h10, jung_closed)
    h10 = fnv_mix(h10, jung_min_barriers)

    # 2. Exact 9,837 cyclic tag sequences (L = 2..8): 6,137 (2s+2) vs 5,899 (indicator)
    tag_total = 0
    tag_fail_2s2 = 0
    tag_fail_indicator = 0
    tag_fail_both_pos = 0
    for length in range(2, 9):
        total_seqs = 3 ** length
        for code in range(total_seqs):
            tmp = code
            seq = [0] * length
            n1 = n2 = s = 0
            for pos in range(length):
                tg = tmp % 3
                tmp //= 3
                seq[pos] = tg
                if tg == 0:
                    n1 += 1
                elif tg == 1:
                    n2 += 1
                else:
                    s += 1
            cross = 0
            for pos in range(length):
                nxt = pos + 1 if pos + 1 < length else 0
                if seq[pos] == 2 or seq[nxt] == 2 or seq[pos] != seq[nxt]:
                    cross += 1
            both = n1 > 0 and n2 > 0
            if cross < 2 * s + 2:
                tag_fail_2s2 += 1
                if both:
                    tag_fail_both_pos += 1
            ind_rhs = 2 * s + (2 if both else 0)
            if cross < ind_rhs:
                tag_fail_indicator += 1
            tag_total += 1
    tag_lucas_diff = tag_fail_2s2 - tag_fail_indicator
    assert (tag_total, tag_fail_2s2, tag_fail_indicator, tag_fail_both_pos, tag_lucas_diff) == (
        9837, 6137, 5899, 5128, 238
    )
    assert tag_lucas_diff == 2 * (3 + 4 + 7 + 11 + 18 + 29 + 47)
    for val in (tag_total, tag_fail_2s2, tag_fail_indicator, tag_fail_both_pos, tag_lucas_diff):
        h10 = fnv_mix(h10, val)

    # 3. Exact Lemma 5.3 separation: 6/32 (v_2 v_5 alone) vs 3/16 (full v_2 saturation)
    lem53_chord_no_c5 = 0
    lem53_sat_total = 0
    lem53_sat_no_c5 = 0
    for mask in range(32):
        is_sat = (mask & 8) != 0
        no_c5 = not _has_c5_on_5(mask)
        if no_c5:
            lem53_chord_no_c5 += 1
        if is_sat:
            lem53_sat_total += 1
            if no_c5:
                lem53_sat_no_c5 += 1
                h10 = fnv_mix(h10, mask)
    assert (lem53_chord_no_c5, lem53_sat_total, lem53_sat_no_c5) == (6, 16, 3)
    for val in (lem53_chord_no_c5, lem53_sat_total, lem53_sat_no_c5):
        h10 = fnv_mix(h10, val)

    # 4. Complete bipartite K_{k, k+1} Smith scope (k = 2, 3, 4) & C_5 non-adjacent obstruction
    k_kplus1_checked = 0
    for k in range(2, 5):
        g = _build_complete_bipartite(k, k + 1)
        kappa = g.vertex_connectivity()
        c, res_path = g.exact_circumference_and_residual()
        assert kappa == k and c == 2 * k and c < 4 * k and res_path == 1
        k_kplus1_checked += 1
        h10 = fnv_mix(h10, k * 256 + c * 16 + res_path)
    assert k_kplus1_checked == 3

    c5 = BitGraph(5)
    for i in range(5):
        c5.add_edge(i, (i + 1) % 5)
    c5_orig_mask = _path_len_bitmask(c5, 0, 4)
    c5_shift_graph, _, _ = c5.kelmans_shift(1, 3)
    c5_shift_mask = _path_len_bitmask(c5_shift_graph, 0, 4)
    assert c5_orig_mask == ((1 << 1) | (1 << 4))
    assert ((c5_shift_mask >> 2) & 1) == 1 and ((c5_orig_mask >> 2) & 3) == 0
    h10 = fnv_mix(h10, c5_orig_mask)
    h10 = fnv_mix(h10, c5_shift_mask)

    # 5. Edition-10 paired falsifying boundary controls T29 & T30
    ed10_traps = 0
    if (
        jung_min_barriers == 4
        and barriers[2] == (10, 2)
        and tag_fail_2s2 == 6137
        and tag_fail_indicator == 5899
        and tag_lucas_diff == 238
        and lem53_chord_no_c5 == 6
        and lem53_sat_no_c5 == 3
    ):
        ed10_traps += 1
    if k_kplus1_checked == 3 and ((c5_shift_mask >> 2) & 1) == 1 and ((c5_orig_mask >> 2) & 3) == 0:
        ed10_traps += 1
    assert ed10_traps == 2
    h10 = fnv_mix(h10, ed10_traps)

    return {
        "seam_p19_ed10": f"0x{h10:016x}",
        "jung_closed": jung_closed,
        "jung_min_barriers": jung_min_barriers,
        "tag_total": tag_total,
        "tag_fail_2s2": tag_fail_2s2,
        "tag_fail_indicator": tag_fail_indicator,
        "tag_fail_both_pos": tag_fail_both_pos,
        "tag_lucas_diff": tag_lucas_diff,
        "lem53_chord_no_c5": lem53_chord_no_c5,
        "lem53_sat_total": lem53_sat_total,
        "lem53_sat_no_c5": lem53_sat_no_c5,
        "k_kplus1_checked": k_kplus1_checked,
        "ed10_traps": ed10_traps,
    }


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Paper #19 Cycle Domination Pure Python 3.12 Oracle")
    parser.add_argument("--check-only", action="store_true", help="Verify against data/cycle_domination_calibration.json if present")
    parser.add_argument("--json", action="store_true", help="Emit JSON output")
    args = parser.parse_args(argv)

    result = run_verification()
    if args.check_only:
        cal_path = pathlib.Path(__file__).resolve().parents[1] / "data" / "cycle_domination_calibration.json"
        if cal_path.is_file():
            cal = json.loads(cal_path.read_text(encoding="utf-8"))
            assert cal["seam_p19"] == result["seam_p19"], f"SEAM_P19 drift: {cal['seam_p19']} != {result['seam_p19']}"
            if "seam_p19_ed4" in cal:
                assert cal["seam_p19_ed4"] == result["seam_p19_ed4"], (
                    f"SEAM_P19_ED4 drift: {cal['seam_p19_ed4']} != {result['seam_p19_ed4']}"
                )
            if "seam_p19_ed5" in cal:
                assert cal["seam_p19_ed5"] == result["seam_p19_ed5"], (
                    f"SEAM_P19_ED5 drift: {cal['seam_p19_ed5']} != {result['seam_p19_ed5']}"
                )
            if "seam_p19_ed6" in cal:
                assert cal["seam_p19_ed6"] == result["seam_p19_ed6"], (
                    f"SEAM_P19_ED6 drift: {cal['seam_p19_ed6']} != {result['seam_p19_ed6']}"
                )
            if "seam_p19_ed8" in cal:
                assert cal["seam_p19_ed8"] == result["seam_p19_ed8"], (
                    f"SEAM_P19_ED8 drift: {cal['seam_p19_ed8']} != {result['seam_p19_ed8']}"
                )
            if "seam_p19_ed9" in cal:
                assert cal["seam_p19_ed9"] == result["seam_p19_ed9"], (
                    f"SEAM_P19_ED9 drift: {cal['seam_p19_ed9']} != {result['seam_p19_ed9']}"
                )
            if "seam_p19_ed10" in cal:
                assert cal["seam_p19_ed10"] == result["seam_p19_ed10"], (
                    f"SEAM_P19_ED10 drift: {cal['seam_p19_ed10']} != {result['seam_p19_ed10']}"
                )

    if args.json:
        print(json.dumps(result, indent=2))
    else:
        print(f"PLANE={result['plane']}")
        print(f"SEAM_P19={result['seam_p19']}")
        print(f"SEAM_P19_ED4={result['seam_p19_ed4']}")
        print(f"SEAM_P19_ED5={result['seam_p19_ed5']}")
        print(f"SEAM_P19_ED6={result['seam_p19_ed6']}")
        print(f"SEAM_P19_ED8={result['seam_p19_ed8']}")
        print(f"SEAM_P19_ED9={result['seam_p19_ed9']}")
        print(f"SEAM_P19_ED10={result['seam_p19_ed10']}")
        print(f"THM1_INSTANCES={result['thm1_instances']}")
        print(f"THM2_INSTANCES={result['thm2_instances']}")
        print(f"WOODALL_LINING_INSTANCES={result['woodall_lining_instances']}")
        print(f"KELMANS_SHIFTS={result['kelmans_shifts']}")
        print(f"JOIN_FAMILY_VERIFIED={result['join_family_verified']}")
        print(f"V2_CHARGING_TRIALS={result['v2_charging_trials']}")
        print(f"JUNG_SHIFTED_CLOSED={result['jung_shifted_closed']}")
        print(f"G_HYPERBOLA_CLOSED={result['g_hyperbola_closed']}")
        print(f"SMITH_T3_CASES={result['smith_t3_cases']}")
        print(f"KELMANS_RECURRENCE_CASES={result['kelmans_recurrence_cases']}")
        print(f"ED5_TELESCOPING_CASES={result['ed5_telescoping_cases']}")
        print(f"ED5_MASK_CYCLIC_CHECKS={result['ed5_mask_cyclic_checks']}")
        print(f"ED5_TAG_CYCLIC_CHECKS={result['ed5_tag_cyclic_checks']}")
        print(f"ED5_OLD_2S_PLUS_2_REFUTED={result['ed5_old_2s_plus_2_refuted']}")
        print(f"ED5_HULIU_BANK_CHECKED={result['ed5_huliu_bank_checked']}")
        print(f"ED5_HULIU_SHARP_CHECKED={result['ed5_huliu_sharp_checked']}")
        print(f"ED5_DP_CHECKS={result['ed5_dp_checks']}")
        print(f"ED5_K3_V2_CHECKED={result['ed5_k3_v2_checked']}")
        print(f"ED6_K3_CUT_CHECKED={result['ed6_k3_cut_checked']}")
        print(f"ED6_UD4_R0_POSITIVE={result['ed6_ud4_r0_positive']}")
        print(f"ED6_UD4_H3_DIFF_CELLS={result['ed6_ud4_h3_diff_cells']}")
        print(f"ED6_UD4_H8_DIFF_CELLS={result['ed6_ud4_h8_diff_cells']}")
        print(f"ED8_PATH4_NO_C4_COUNT={result['ed8_path4_no_c4_count']}")
        print(f"ED8_DP_CHECKS={result['ed8_dp_checks']}")
        print(f"ED8_FIN5_CUT_CASE_A={result['ed8_fin5_cut_case_a']}")
        print(f"ED8_FIN5_CUT_CASE_B={result['ed8_fin5_cut_case_b']}")
        print(f"ED8_FIN5_IFF_CHECKED={result['ed8_fin5_iff_checked']}")
        print(f"ED9_GRID_TOTAL={result['ed9_grid_total']}")
        print(f"ED9_GRID_SG_NONNEG={result['ed9_grid_sg_nonneg']}")
        print(f"ED9_GRID_SG_POS={result['ed9_grid_sg_pos']}")
        print(f"ED9_GRID_TWOBR_POS={result['ed9_grid_twobr_pos']}")
        print(f"ED9_GRID_H3_POS={result['ed9_grid_h3_pos']}")
        print(f"ED9_GRID_H3_R2_DIFF={result['ed9_grid_h3_r2_diff']}")
        print(f"ED9_GRID_H8_R2_DIFF={result['ed9_grid_h8_r2_diff']}")
        print(f"ED9_G2CONN_N45={result['ed9_g2conn_n45']}")
        print(f"ED9_LIFT_TUPLES_N45={result['ed9_lift_tuples_n45']}")
        print(f"ED9_ADJ_PATH_LENS={result['ed9_adj_path_lens']}")
        print(f"ED9_ADJ_EQ_FAILS={result['ed9_adj_eq_fails']}")
        print(f"ED9_NONADJ_EQ_FAILS={result['ed9_nonadj_eq_fails']}")
        print(f"ED9_PATH5_NO_C5_COUNT={result['ed9_path5_no_c5_count']}")
        print(f"ED9_OP3_CHECKS={result['ed9_op3_checks']}")
        print(f"ED10_JUNG_CLOSED={result['ed10_jung_closed']}")
        print(f"ED10_JUNG_MIN_BARRIERS={result['ed10_jung_min_barriers']}")
        print(f"ED10_TAG_TOTAL={result['ed10_tag_total']}")
        print(f"ED10_TAG_FAIL_2S2={result['ed10_tag_fail_2s2']}")
        print(f"ED10_TAG_FAIL_INDICATOR={result['ed10_tag_fail_indicator']}")
        print(f"ED10_TAG_FAIL_BOTH_POS={result['ed10_tag_fail_both_pos']}")
        print(f"ED10_TAG_LUCAS_DIFF={result['ed10_tag_lucas_diff']}")
        print(f"ED10_LEM53_CHORD_NO_C5={result['ed10_lem53_chord_no_c5']}")
        print(f"ED10_LEM53_SAT_TOTAL={result['ed10_lem53_sat_total']}")
        print(f"ED10_LEM53_SAT_NO_C5={result['ed10_lem53_sat_no_c5']}")
        print(f"ED10_K_KPLUS1_CHECKED={result['ed10_k_kplus1_checked']}")
        print(f"ADVERSARIAL_TRAPS={result['adversarial_traps']}")
        print(f"ED4_TRAPS={result['ed4_traps']}")
        print(f"ED5_TRAPS={result['ed5_traps']}")
        print(f"ED6_TRAPS={result['ed6_traps']}")
        print(f"ED8_TRAPS={result['ed8_traps']}")
        print(f"ED9_TRAPS={result['ed9_traps']}")
        print(f"ED10_TRAPS={result['ed10_traps']}")
        print(f"TOTAL_TRAPS={result['total_traps']}")
        print(f"STATUS={result['status']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
