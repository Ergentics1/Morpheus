#!/usr/bin/env python3
# Copyright (c) 2026 Ergentics LLC. All rights reserved.
# Author: Ashton Wilson (Ergentics, LLC)
# Released under Apache License 2.0 as described in the file LICENSE-APACHE.
# SPDX-License-Identifier: Apache-2.0
"""Paper #21 Plane 5 Pure Python 3.12 exact integer differential oracle."""

from __future__ import annotations

import argparse
import json
import pathlib
import sys

SEED_P21 = 0x5032315F53504543
FNV_OFFSET = 0xCBF29CE484222325
FNV_PRIME = 0x0100000001B3
MASK64 = 0xFFFFFFFFFFFFFFFF


def rotl64(x: int, r: int) -> int:
    x &= MASK64
    return x if r == 0 else (((x << r) | (x >> (64 - r))) & MASK64)


class SplitMix64:
    def __init__(self, seed: int) -> None:
        self.state = seed & MASK64

    def next_u64(self) -> int:
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK64
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return (z ^ (z >> 31)) & MASK64

    def next_range(self, lo: int, hi: int) -> int:
        return lo + (self.next_u64() % (hi - lo + 1))


class SeamAccumulator:
    def __init__(self) -> None:
        self.xor_digest = 0
        self.fnv_digest = FNV_OFFSET
        self.count = 0

    def mix(self, tag: int, val: int) -> None:
        z = (tag ^ rotl64(val, 17) ^ ((self.count * 0x9E3779B97F4A7C15) & MASK64)) & MASK64
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        z = (z ^ (z >> 31)) & MASK64
        self.xor_digest ^= z
        for i in range(8):
            b = (z >> (8 * i)) & 0xFF
            self.fnv_digest = ((self.fnv_digest ^ b) * FNV_PRIME) & MASK64
        self.count += 1


def in_gersgorin(z: int, diag: list[int], radii: list[int]) -> bool:
    return any(abs(z - d) <= r for d, r in zip(diag, radii))


def in_brauer(z: int, diag: list[int], radii: list[int]) -> bool:
    n = len(diag)
    for i in range(n):
        di = abs(z - diag[i])
        for j in range(i + 1, n):
            if di * abs(z - diag[j]) <= radii[i] * radii[j]:
                return True
    return False


def in_brualdi(z: int, n: int, mat: list[list[int]], diag: list[int], radii: list[int]) -> bool:
    for i in range(n):
        for j in range(i + 1, n):
            if mat[i][j] != 0 and mat[j][i] != 0:
                if abs(z - diag[i]) * abs(z - diag[j]) <= radii[i] * radii[j]:
                    return True
    for i in range(n):
        for j in range(i + 1, n):
            if mat[i][j] == 0:
                continue
            for k in range(i + 1, n):
                if k == j or mat[j][k] == 0 or mat[k][i] == 0:
                    continue
                if (
                    abs(z - diag[i]) * abs(z - diag[j]) * abs(z - diag[k])
                    <= radii[i] * radii[j] * radii[k]
                ):
                    return True
    if n == 4:
        for p0, p1, p2 in (
            (1, 2, 3),
            (1, 3, 2),
            (2, 1, 3),
            (2, 3, 1),
            (3, 1, 2),
            (3, 2, 1),
        ):
            if mat[0][p0] != 0 and mat[p0][p1] != 0 and mat[p1][p2] != 0 and mat[p2][0] != 0:
                lhs = (
                    abs(z - diag[0])
                    * abs(z - diag[p0])
                    * abs(z - diag[p1])
                    * abs(z - diag[p2])
                )
                if lhs <= radii[0] * radii[p0] * radii[p1] * radii[p2]:
                    return True
    return False


def charpoly_3x3(m: list[list[int]]) -> list[int]:
    tr = m[0][0] + m[1][1] + m[2][2]
    m01 = m[0][0] * m[1][1] - m[0][1] * m[1][0]
    m02 = m[0][0] * m[2][2] - m[0][2] * m[2][0]
    m12 = m[1][1] * m[2][2] - m[1][2] * m[2][1]
    det = (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )
    return [-det, m01 + m02 + m12, -tr, 1]


def cubic_discriminant(c: list[int]) -> int:
    q, p, b, a = c[0], c[1], c[2], c[3]
    return (
        18 * a * b * p * q
        - 4 * b * b * b * q
        + b * b * p * p
        - 4 * a * p * p * p
        - 27 * a * a * q * q
    )


def tree_walk_count(d: int, steps: int) -> int:
    cur = [0] * (steps + 1)
    cur[0] = 1
    for _ in range(steps):
        nxt = [0] * (steps + 1)
        for h in range(steps + 1):
            down = 0 if h == 0 else (d * cur[0] if h == 1 else (d - 1) * cur[h - 1])
            up = cur[h + 1] if h + 1 <= steps else 0
            nxt[h] = down + up
        cur = nxt
    return cur[0]


def diag_pow_trace(adj: list[list[int]], steps: int) -> list[int]:
    n = len(adj)
    cur = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for _ in range(steps):
        nxt = [[0] * n for _ in range(n)]
        for i in range(n):
            for k in range(n):
                cik = cur[i][k]
                if cik == 0:
                    continue
                for j in range(n):
                    nxt[i][j] += cik * adj[k][j]
        cur = nxt
    return [cur[i][i] for i in range(n)]


def make_circulant(n: int, gens: tuple[int, ...]) -> list[list[int]]:
    a = [[0] * n for _ in range(n)]
    for i in range(n):
        for g in gens:
            a[i][(i + g) % n] = 1
            a[i][(i + n - (g % n)) % n] = 1
    return a


def make_k_dd(d: int) -> list[list[int]]:
    n = 2 * d
    a = [[0] * n for _ in range(n)]
    for i in range(d):
        for j in range(d):
            a[i][d + j] = 1
            a[d + j][i] = 1
    return a


def make_q3() -> list[list[int]]:
    a = [[0] * 8 for _ in range(8)]
    for i in range(8):
        for b in range(3):
            a[i][i ^ (1 << b)] = 1
    return a


def make_petersen() -> list[list[int]]:
    a = [[0] * 10 for _ in range(10)]
    edges = [
        (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
        (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
        (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
    ]
    for u, v in edges:
        a[u][v] = 1
        a[v][u] = 1
    return a


def make_gen_petersen(m: int, k: int) -> list[list[int]]:
    n = 2 * m
    a = [[0] * n for _ in range(n)]
    for i in range(m):
        j = (i + 1) % m
        a[i][j] = 1
        a[j][i] = 1
        a[i][m + i] = 1
        a[m + i][i] = 1
        inner = m + ((i + k) % m)
        a[m + i][inner] = 1
        a[inner][m + i] = 1
    return a


def run_verification() -> dict[str, object]:
    rng = SplitMix64(SEED_P21)
    seam = SeamAccumulator()

    bank_a_strict_bk = 0
    bank_a_strict_kg = 0
    bank_a_violations = 0
    for idx in range(64):
        n = 3 if idx < 32 else 4
        mat = [[0] * 4 for _ in range(4)]
        for i in range(n):
            mat[i][i] = rng.next_range(-4, 4)
            nxt = (i + 1) % n
            mat[i][nxt] = rng.next_range(1, 2)
            for j in range(n):
                if j != i and j != nxt:
                    mat[i][j] = 1 if rng.next_range(0, 3) == 0 else 0
        diag = [mat[i][i] for i in range(n)]
        radii = [sum(abs(mat[i][j]) for j in range(n) if j != i) for i in range(n)]
        mask_b = mask_k = mask_g = 0
        for bit, z in enumerate(range(-8, 9)):
            b = in_brualdi(z, n, mat, diag, radii)
            k = in_brauer(z, diag, radii)
            g = in_gersgorin(z, diag, radii)
            if (b and not k) or (k and not g):
                bank_a_violations += 1
            if b:
                mask_b |= 1 << bit
            if k:
                mask_k |= 1 << bit
            if g:
                mask_g |= 1 << bit
        if mask_b != mask_k:
            bank_a_strict_bk += 1
        if mask_k != mask_g:
            bank_a_strict_kg += 1
        seam.mix(0xA100 + idx, ((mask_b << 34) ^ (mask_k << 17) ^ mask_g) & MASK64)
    assert bank_a_violations == 0

    bank_b_real_rooted = 0
    for idx in range(32):
        d0 = rng.next_range(-3, 0)
        d1 = d0 + rng.next_range(1, 3)
        d2 = d1 + rng.next_range(1, 3)
        p1, q1 = rng.next_range(1, 3), 4
        p2, q2 = rng.next_range(1, 3), 4
        vecs = [
            [[rng.next_range(-2, 2) for _ in range(3)] for _ in range(2)]
            for _ in range(2)
        ]
        exp_poly = [0, 0, 0, 0]
        for b1 in range(2):
            w1 = p1 if b1 == 0 else (q1 - p1)
            for b2 in range(2):
                w2 = p2 if b2 == 0 else (q2 - p2)
                w = w1 * w2
                m = [[0] * 3 for _ in range(3)]
                m[0][0], m[1][1], m[2][2] = d0, d1, d2
                for i in range(3):
                    for j in range(3):
                        m[i][j] += (
                            vecs[0][b1][i] * vecs[0][b1][j]
                            + vecs[1][b2][i] * vecs[1][b2][j]
                        )
                cp = charpoly_3x3(m)
                for k in range(4):
                    exp_poly[k] += w * cp[k]
        disc = cubic_discriminant(exp_poly)
        assert disc >= 0
        bank_b_real_rooted += 1
        hval = (
            (exp_poly[0] & MASK64)
            ^ rotl64(exp_poly[1] & MASK64, 11)
            ^ rotl64(exp_poly[2] & MASK64, 23)
            ^ rotl64(disc & MASK64, 37)
        )
        seam.mix(0xB200 + idx, hval)

    graphs: list[tuple[int, list[list[int]]]] = [
        (3, make_circulant(4, (1, 2))),
        (3, make_k_dd(3)),
        (3, make_q3()),
        (3, make_petersen()),
        (3, make_gen_petersen(3, 1)),
        (3, make_gen_petersen(4, 1)),
        (3, make_gen_petersen(5, 1)),
        (3, make_gen_petersen(6, 1)),
        (3, make_gen_petersen(6, 2)),
        (3, make_gen_petersen(7, 2)),
        (3, make_gen_petersen(7, 3)),
        (3, make_gen_petersen(8, 3)),
        (3, make_circulant(6, (1, 3))),
        (3, make_circulant(8, (1, 4))),
        (3, make_circulant(10, (1, 5))),
        (3, make_circulant(12, (1, 6))),
        (4, make_circulant(5, (1, 2))),
        (4, make_k_dd(4)),
    ]
    for n in range(6, 20):
        g2 = 3 if (n % 2 == 0 and n > 6) else 2
        g2_adj = 2 if 2 * g2 == n else g2
        graphs.append((4, make_circulant(n, (1, g2_adj))))
    assert len(graphs) == 32

    for idx, (d, adj) in enumerate(graphs):
        n = len(adj)
        for i in range(n):
            assert adj[i][i] == 0 and sum(adj[i]) == d
        sig = 0
        for steps in range(7):
            td = tree_walk_count(d, steps)
            dw = diag_pow_trace(adj, steps)
            assert all(w >= td for w in dw)
            sig ^= rotl64(dw[0] & MASK64, steps * 7) ^ (td & MASK64)
        seam.mix(0xC300 + idx, sig)

    traps_caught = 0
    if in_gersgorin(5, [0, 4, 0], [1, 2, 1]) and not in_brauer(5, [0, 4, 0], [1, 2, 1]):
        traps_caught += 1
    a2 = [[0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 4, 0], [0, 0, 0, 0]]
    if in_brauer(1, [0, 0, 4], [1, 1, 1]) and not in_brualdi(1, 3, a2, [0, 0, 4], [1, 1, 1]):
        traps_caught += 1
    a3 = [[5, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 0]]
    if not in_brualdi(5, 3, a3, [5, 0, 0], [0, 1, 1]):
        traps_caught += 1
    if (-2) * (-2) - 4 * 1 * 2 < 0:
        traps_caught += 1
    if diag_pow_trace(graphs[0][1], 4)[0] > tree_walk_count(3, 4):
        traps_caught += 1
    if diag_pow_trace(graphs[3][1], 5)[0] > tree_walk_count(3, 5):
        traps_caught += 1
    if diag_pow_trace(graphs[2][1], 5)[0] == 0 and tree_walk_count(3, 5) == 0:
        traps_caught += 1
    if 30 * tree_walk_count(3, 6) > 3**6 + 29 * (2**6):
        traps_caught += 1
    assert traps_caught == 8
    seam.mix(0xDEAD0021, (traps_caught << 32) ^ (bank_a_strict_bk << 16) ^ bank_a_strict_kg)

    return {
        "schema_version": "1.0.0",
        "paper_slug": "spectral-graph-interlacing-tauceti",
        "author": "Ashton Wilson",
        "affiliation": "Ergentics, LLC",
        "seed_hex": f"0x{SEED_P21:016x}",
        "bank_a_matrices": 64,
        "bank_a_strict_bk": bank_a_strict_bk,
        "bank_a_strict_kg": bank_a_strict_kg,
        "bank_a_violations": bank_a_violations,
        "bank_b_rank_one_mixtures": bank_b_real_rooted,
        "bank_c_regular_graphs": 32,
        "tree_walks_d3_0_to_6": [tree_walk_count(3, k) for k in range(7)],
        "tree_walks_d4_0_to_6": [tree_walk_count(4, k) for k in range(7)],
        "k4_walks_0_to_6": [diag_pow_trace(graphs[0][1], k)[0] for k in range(7)],
        "petersen_walks_0_to_6": [diag_pow_trace(graphs[3][1], k)[0] for k in range(7)],
        "mobius_kantor_walks_0_to_6": [diag_pow_trace(graphs[11][1], k)[0] for k in range(7)],
        "traps_caught": traps_caught,
        "seam_xor_hex": f"0x{seam.xor_digest:016x}",
        "seam_fnv_hex": f"0x{seam.fnv_digest:016x}",
        "seam_count": seam.count,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Paper #21 spectral interlacing oracle")
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--write-json", type=str, default="")
    args = parser.parse_args()
    res = run_verification()
    if args.write_json and not args.check_only:
        out = pathlib.Path(args.write_json)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    print(
        f"[PASS] Paper #21 Python 3.12 Oracle: bankA=64 (strict_BK={res['bank_a_strict_bk']} "
        f"strict_KG={res['bank_a_strict_kg']} viol=0), bankB=32/32 real-rooted, "
        f"bankC=32/32 Serre-OK, traps={res['traps_caught']}/8, "
        f"SEAM_P21 xor={res['seam_xor_hex']} fnv={res['seam_fnv_hex']}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
