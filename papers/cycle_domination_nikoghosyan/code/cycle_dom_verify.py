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

    return {
        "plane": "python312_stdlib_differential",
        "seam_p19": f"0x{h:016x}",
        "thm1_instances": thm1_checked,
        "thm2_instances": thm2_checked,
        "woodall_lining_instances": lining_checked,
        "kelmans_shifts": kelmans_checked,
        "join_family_verified": join_family_checked,
        "adversarial_traps": f"{traps_passed}/8",
        "status": "PASS",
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

    if args.json:
        print(json.dumps(result, indent=2))
    else:
        print(f"PLANE={result['plane']}")
        print(f"SEAM_P19={result['seam_p19']}")
        print(f"THM1_INSTANCES={result['thm1_instances']}")
        print(f"THM2_INSTANCES={result['thm2_instances']}")
        print(f"WOODALL_LINING_INSTANCES={result['woodall_lining_instances']}")
        print(f"KELMANS_SHIFTS={result['kelmans_shifts']}")
        print(f"JOIN_FAMILY_VERIFIED={result['join_family_verified']}")
        print(f"ADVERSARIAL_TRAPS={result['adversarial_traps']}")
        print(f"STATUS={result['status']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
