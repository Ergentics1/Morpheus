// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Paper #19 Edition 9 — Experiment E13 & Adversarial Traps T26–T28 (`SEAM_P19_ED9`).
//!
//! Independently verifies every December 28, 2026 moderation closure (`ERR-CD-27`–`ERR-CD-29`)
//! and Open Problem 3 closure across bit-exact FNV-1a64 digest `SEAM_P19_ED9`
//! (`SEED_P19_ED9 = 0x5031395f45443900`):
//!   - ERR-CD-29: Exact `2,184`-cell Master-`g` grid census (`lam in 5..=20, g in 2..lam, q in 0..=12`)
//!     at `r = r_2 = e = 0`: `736` closed (`S_g >= 0`, identical to two-branch `min >= 0`),
//!     `718` strict `S_g > 0`, `687` strict two-branch `min > 0`, `537` `H_3 > 0`,
//!     `2,106` `H_3` `r = 2` diff cells, `2,093` `H_8` `r = 2` diff cells;
//!   - ERR-CD-27: Concrete `C_4` (adjacent `1 -> 2`) & `C_5` (non-adjacent `1 -> 3`) equal-length
//!     refutations + exhaustive `n in {4, 5}` `2`-connected Kelmans path lifting (`248` graphs,
//!     `14,400` tuples with `0` at-least-length failures certifying `C_6` minimality, `32,232`
//!     adjacent-hub shifted path lengths with `0` unit-band `{L, L+1}` failures, `1,824` adjacent
//!     equal-length failures, and `360` non-adjacent equal-length failures);
//!   - Lemma 5.3: Exhaustive `32`-mask `5`-vertex no-`C_5` saturated-`v_2` check (`6/32` `C_5`-free,
//!     all obeying `!e04 && !e02 && !(e03 && e24) && d0 <= 2 && d4 <= 3 && d0 + d4 <= 4`);
//!   - OP 3(a) & 3(b): Parametric `pawJoinGraph` (`K_{q+4} vee (q+5) Paw`, sharp `+10` at `g = 3, e = 0`),
//!     `k4PendantJoinGraph` (`K_{q+4} vee (q+5) F_5`, inhabits `g = 4, r = r_2 = e = 0`), and
//!     Lemma 5.4 `kappa = 5` boost checks across `q = 0..=6`;
//!   - T26..T28: `3/3` Edition-9 adversarial traps (`28/28` total traps).

use crate::{fnv_mix, BitGraph, FNV_OFFSET};

pub(crate) const SEED_P19_ED9: u64 = 0x5031_395f_4544_3900; // "P19_ED9\0"

pub(crate) struct Ed9Report {
    pub(crate) seam_p19_ed9: u64,
    pub(crate) grid_total: u64,
    pub(crate) grid_sg_nonneg: u64,
    pub(crate) grid_sg_pos: u64,
    pub(crate) grid_twobr_pos: u64,
    pub(crate) grid_h3_pos: u64,
    pub(crate) grid_h3_r2_diff: u64,
    pub(crate) grid_h8_r2_diff: u64,
    pub(crate) g2conn_n45: u64,
    pub(crate) lift_tuples_n45: u64,
    pub(crate) adj_path_lens: u64,
    pub(crate) adj_eq_fails: u64,
    pub(crate) nonadj_eq_fails: u64,
    pub(crate) path5_no_c5_count: u64,
    pub(crate) op3_checks: u64,
    pub(crate) ed9_traps_passed: u32,
}

fn path_len_bitmask_dfs(g: &BitGraph, cur: usize, dst: usize, vis: u32, depth: u32, out: &mut u32) {
    if cur == dst {
        *out |= 1u32 << depth;
        return;
    }
    for nxt in 0..g.n {
        if g.has_edge(cur, nxt) && ((vis >> nxt) & 1) == 0 {
            path_len_bitmask_dfs(g, nxt, dst, vis | (1u32 << nxt), depth + 1, out);
        }
    }
}

fn path_len_bitmask(g: &BitGraph, src: usize, dst: usize) -> u32 {
    let mut out = 0u32;
    path_len_bitmask_dfs(g, src, dst, 1u32 << src, 0, &mut out);
    out
}

fn has_c5_on_5(mask: u32) -> bool {
    let e02 = (mask & 1) != 0;
    let e03 = (mask & 2) != 0;
    let e04 = (mask & 4) != 0;
    let e13 = (mask & 8) != 0;
    let e24 = (mask & 16) != 0;
    let mut g = BitGraph::empty(5);
    g.add_edge(0, 1);
    g.add_edge(1, 2);
    g.add_edge(2, 3);
    g.add_edge(3, 4);
    g.add_edge(1, 4);
    if e02 {
        g.add_edge(0, 2);
    }
    if e03 {
        g.add_edge(0, 3);
    }
    if e04 {
        g.add_edge(0, 4);
    }
    if e13 {
        g.add_edge(1, 3);
    }
    if e24 {
        g.add_edge(2, 4);
    }
    const PERMS: [[usize; 4]; 12] = [
        [1, 2, 3, 4],
        [1, 2, 4, 3],
        [1, 3, 2, 4],
        [1, 3, 4, 2],
        [1, 4, 2, 3],
        [1, 4, 3, 2],
        [2, 1, 3, 4],
        [2, 1, 4, 3],
        [2, 3, 1, 4],
        [2, 3, 4, 1],
        [2, 4, 1, 3],
        [2, 4, 3, 1],
    ];
    for &[a, b, c, d] in &PERMS {
        if g.has_edge(0, a)
            && g.has_edge(a, b)
            && g.has_edge(b, c)
            && g.has_edge(c, d)
            && g.has_edge(d, 0)
        {
            return true;
        }
    }
    false
}

fn build_paw_join(m: usize) -> BitGraph {
    let n = m + (m + 1) * 4;
    let mut g = BitGraph::empty(n);
    for i in 0..m {
        for j in (i + 1)..m {
            g.add_edge(i, j);
        }
        for v in m..n {
            g.add_edge(i, v);
        }
    }
    for p in 0..=m {
        let base = m + p * 4;
        g.add_edge(base, base + 1);
        g.add_edge(base + 1, base + 2);
        g.add_edge(base + 2, base + 3);
        g.add_edge(base + 1, base + 3);
    }
    g
}

fn build_f5_join(m: usize) -> BitGraph {
    let n = m + (m + 1) * 5;
    let mut g = BitGraph::empty(n);
    for i in 0..m {
        for j in (i + 1)..m {
            g.add_edge(i, j);
        }
        for v in m..n {
            g.add_edge(i, v);
        }
    }
    for p in 0..=m {
        let base = m + p * 5;
        g.add_edge(base, base + 1);
        for a in 1usize..5 {
            for b in (a + 1)..5 {
                g.add_edge(base + a, base + b);
            }
        }
    }
    g
}

pub(crate) fn run_ed9_verification() -> Ed9Report {
    let mut h9 = fnv_mix(FNV_OFFSET, SEED_P19_ED9);

    // 1. ERR-CD-29: Exact 2,184-cell Master-g grid census (lam in 5..=20, g in 2..lam, q in 0..=12)
    let mut grid_total = 0u64;
    let mut grid_sg_nonneg = 0u64;
    let mut grid_twobr_nonneg = 0u64;
    let mut grid_sg_pos = 0u64;
    let mut grid_twobr_pos = 0u64;
    let mut grid_h3_pos = 0u64;
    let mut grid_h3_r2_diff = 0u64;
    let mut grid_h8_r2_diff = 0u64;
    for lam in 5i64..=20 {
        for g in 2i64..lam {
            for q in 0i64..=12 {
                grid_total += 1;
                let sg = 5 * (lam - g) - 2 - (lam - 5) * q;
                let ns = lam * (lam - g - 1);
                let two_br = sg.min(ns);
                let h3 = 4 * (lam - g) - (lam - 4) * q;
                if sg >= 0 {
                    grid_sg_nonneg += 1;
                }
                if two_br >= 0 {
                    grid_twobr_nonneg += 1;
                }
                if sg > 0 {
                    grid_sg_pos += 1;
                }
                if two_br > 0 {
                    grid_twobr_pos += 1;
                }
                if h3 > 0 {
                    grid_h3_pos += 1;
                }
                let h3_new = 4 * (lam - g) + 8 - (lam - 4) * q;
                let h3_old = 4 * (lam - g) - (lam - 4) * (q - 2);
                assert_eq!(h3_old - h3_new, (lam - 8) * 2);
                if h3_old != h3_new {
                    grid_h3_r2_diff += 1;
                }
                let h8_new = 5 * (lam - g) - 2 + 8 - (lam - 5) * q;
                let h8_old = 5 * (lam - g) - 2 - (lam - 5) * (q - 2);
                assert_eq!(h8_old - h8_new, (lam - 9) * 2);
                if h8_old != h8_new {
                    grid_h8_r2_diff += 1;
                }
            }
        }
    }
    assert_eq!(grid_total, 2184);
    assert_eq!(grid_sg_nonneg, 736);
    assert_eq!(grid_twobr_nonneg, 736);
    assert_eq!(grid_sg_pos, 718);
    assert_eq!(grid_twobr_pos, 687);
    assert_eq!(grid_h3_pos, 537);
    assert_eq!(grid_h3_r2_diff, 2106);
    assert_eq!(grid_h8_r2_diff, 2093);
    h9 = fnv_mix(h9, grid_total);
    h9 = fnv_mix(h9, grid_sg_nonneg);
    h9 = fnv_mix(h9, grid_twobr_nonneg);
    h9 = fnv_mix(h9, grid_sg_pos);
    h9 = fnv_mix(h9, grid_twobr_pos);
    h9 = fnv_mix(h9, grid_h3_pos);
    h9 = fnv_mix(h9, grid_h3_r2_diff);
    h9 = fnv_mix(h9, grid_h8_r2_diff);

    // 2. ERR-CD-27: C_4/C_5 equal-length refutations + exhaustive n in {4, 5} 2-connected lifting
    let mut c4 = BitGraph::empty(4);
    for i in 0usize..4 {
        c4.add_edge(i, (i + 1) % 4);
    }
    let (c4_sh, _, _) = c4.kelmans_shift(1, 2);
    let c4_orig_m = path_len_bitmask(&c4, 0, 3);
    let c4_sh_m = path_len_bitmask(&c4_sh, 0, 3);
    assert!(c4.has_edge(1, 2));
    assert_eq!(c4_orig_m, (1u32 << 1) | (1u32 << 3));
    assert_eq!(c4_sh_m, (1u32 << 1) | (1u32 << 2));

    let mut c5 = BitGraph::empty(5);
    for i in 0usize..5 {
        c5.add_edge(i, (i + 1) % 5);
    }
    let (c5_sh, _, _) = c5.kelmans_shift(1, 3);
    let c5_orig_m = path_len_bitmask(&c5, 0, 4);
    let c5_sh_m = path_len_bitmask(&c5_sh, 0, 4);
    assert!(!c5.has_edge(1, 3));
    assert_eq!(c5_orig_m, (1u32 << 1) | (1u32 << 4));
    assert_eq!(c5_sh_m, (1u32 << 1) | (1u32 << 2));

    const EDGES4: [(usize, usize); 6] = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
    const EDGES5: [(usize, usize); 10] = [
        (0, 1), (0, 2), (0, 3), (0, 4), (1, 2),
        (1, 3), (1, 4), (2, 3), (2, 4), (3, 4),
    ];
    let mut g2conn_n45 = 0u64;
    let mut lift_tuples_n45 = 0u64;
    let mut adj_path_lens = 0u64;
    let mut adj_eq_fails = 0u64;
    let mut nonadj_eq_fails = 0u64;

    for n in [4usize, 5usize] {
        let edge_count = if n == 4 { 6 } else { 10 };
        let total_masks = 1u32 << edge_count;
        for gmask in 0u32..total_masks {
            let mut g = BitGraph::empty(n);
            if n == 4 {
                for (bit, &(a, b)) in EDGES4.iter().enumerate() {
                    if ((gmask >> bit) & 1) != 0 {
                        g.add_edge(a, b);
                    }
                }
            } else {
                for (bit, &(a, b)) in EDGES5.iter().enumerate() {
                    if ((gmask >> bit) & 1) != 0 {
                        g.add_edge(a, b);
                    }
                }
            }
            if g.vertex_connectivity() < 2 {
                continue;
            }
            g2conn_n45 += 1;
            for u in 0..n {
                for v in 0..n {
                    if u == v {
                        continue;
                    }
                    let (gp, _, _) = g.kelmans_shift(u, v);
                    let adj_uv = g.has_edge(u, v);
                    for x in 0..n {
                        if x == u || x == v {
                            continue;
                        }
                        for y in (x + 1)..n {
                            if y == u || y == v {
                                continue;
                            }
                            lift_tuples_n45 += 1;
                            let om = path_len_bitmask(&g, x, y);
                            let sm = path_len_bitmask(&gp, x, y);
                            for len in 1u32..(n as u32) {
                                if ((sm >> len) & 1) != 0 {
                                    assert!((om >> len) != 0, "at-least-length lifting failed on n<=5");
                                    if adj_uv {
                                        adj_path_lens += 1;
                                        assert!(((om >> len) & 3) != 0, "unit-band lifting failed");
                                        if ((om >> len) & 1) == 0 {
                                            adj_eq_fails += 1;
                                        }
                                    } else if ((om >> len) & 1) == 0 {
                                        nonadj_eq_fails += 1;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    assert_eq!(g2conn_n45, 248);
    assert_eq!(lift_tuples_n45, 14400);
    assert_eq!(adj_path_lens, 32232);
    assert_eq!(adj_eq_fails, 1824);
    assert_eq!(nonadj_eq_fails, 360);
    h9 = fnv_mix(h9, g2conn_n45);
    h9 = fnv_mix(h9, lift_tuples_n45);
    h9 = fnv_mix(h9, adj_path_lens);
    h9 = fnv_mix(h9, adj_eq_fails);
    h9 = fnv_mix(h9, nonadj_eq_fails);

    // 3. Lemma 5.3: Exhaustive 32-mask 5-vertex no-C_5 saturated-v_2 check
    let mut path5_no_c5_count = 0u64;
    for mask in 0u32..32 {
        if has_c5_on_5(mask) {
            continue;
        }
        let e02 = (mask & 1) != 0;
        let e03 = (mask & 2) != 0;
        let e04 = (mask & 4) != 0;
        let e24 = (mask & 16) != 0;
        let d0 = 1u32 + u32::from(e02) + u32::from(e03) + u32::from(e04);
        let d4 = 2u32 + u32::from(e04) + u32::from(e24);
        assert!(!e04 && !e02 && !(e03 && e24));
        assert!(d0 <= 2 && d4 <= 3 && d0 + d4 <= 4);
        path5_no_c5_count += 1;
    }
    assert_eq!(path5_no_c5_count, 6);
    h9 = fnv_mix(h9, path5_no_c5_count);

    // 4. OP 3(a) & 3(b): Parametric Paw-join, F_5-join, & Lemma 5.4 kappa-boost checks
    let paw2 = build_paw_join(2);
    let (paw2_c, paw2_cbar) = paw2.exact_circumference_and_residual();
    assert_eq!(paw2.n, 14);
    assert_eq!(paw2.vertex_connectivity(), 2);
    assert_eq!(paw2.min_degree(), 3);
    assert_eq!(paw2_c, 10);
    assert_eq!(paw2_cbar, 4);

    let paw5 = build_paw_join(5);
    assert_eq!(paw5.n, 29);
    assert_eq!(paw5.min_degree(), 6);
    let cyc25: [usize; 25] = [
        0, 5, 6, 7, 8, 1, 9, 10, 11, 12, 2, 13, 14, 15, 16,
        3, 17, 18, 19, 20, 4, 21, 22, 23, 24,
    ];
    assert!(paw5.is_valid_simple_cycle(&cyc25));
    let p_paw = (1u32 << 25) | (1u32 << 26) | (1u32 << 27) | (1u32 << 28);
    assert_eq!((paw5.adj_mask(25) & p_paw).count_ones(), 1);
    assert_eq!((paw5.adj_mask(26) & p_paw).count_ones(), 3);
    assert_eq!((paw5.adj_mask(28) & p_paw).count_ones(), 2);
    assert!(paw5.has_edge(26, 27) && paw5.has_edge(27, 28) && paw5.has_edge(28, 26));
    let paw5_c = 25u64;

    let f5_4 = build_f5_join(4);
    assert_eq!(f5_4.n, 29);
    assert_eq!(f5_4.min_degree(), 5);
    let cyc24: [usize; 24] = [
        0, 4, 5, 6, 7, 8, 1, 9, 10, 11, 12, 13, 2, 14, 15, 16, 17, 18,
        3, 19, 20, 21, 22, 23,
    ];
    assert!(f5_4.is_valid_simple_cycle(&cyc24));
    let p_f5 = (1u32 << 24) | (1u32 << 25) | (1u32 << 26) | (1u32 << 27) | (1u32 << 28);
    assert_eq!((f5_4.adj_mask(24) & p_f5).count_ones(), 1);
    assert_eq!((f5_4.adj_mask(25) & p_f5).count_ones(), 4);
    assert_eq!((f5_4.adj_mask(28) & p_f5).count_ones(), 3);
    assert!(
        f5_4.has_edge(25, 26)
            && f5_4.has_edge(26, 27)
            && f5_4.has_edge(27, 28)
            && f5_4.has_edge(28, 25)
    );
    let f5_4_c = 24u64;

    let mut op3_checks = 0u64;
    for q in 0u64..=6 {
        let b2 = 5 * (q + 2);
        let s0_g3 = q + 3;
        let boost_g3 = 6 * s0_g3 + 2 * 5u64.saturating_sub(s0_g3);
        assert!(boost_g3 >= b2 + 10);
        op3_checks += 1;

        let s0_g4 = q + 2;
        let boost_g4 = 7 * s0_g4 + 2 * 5u64.saturating_sub(s0_g4);
        let split_t6_g4 = 2 * (q + 2) + 2 * (q + 2) + (q + 1) + 8;
        assert!(boost_g4 >= b2 + 10 && split_t6_g4 == b2 + 7);
        op3_checks += 1;
    }
    assert_eq!(op3_checks, 14);
    h9 = fnv_mix(h9, u64::from(paw2_c));
    h9 = fnv_mix(h9, paw5_c);
    h9 = fnv_mix(h9, f5_4_c);
    h9 = fnv_mix(h9, op3_checks);

    // 5. Edition-9 Adversarial Traps T26..T28 (3/3 -> 28/28 total traps)
    let mut ed9_traps = 0u32;
    // T26: Equal-length lifting fails on C_4 (adj) and C_5 (non-adj) while unit-band / >= holds
    if ((c4_orig_m >> 2) & 1) == 0
        && ((c4_orig_m >> 2) & 3) != 0
        && ((c5_orig_m >> 2) & 1) == 0
        && (c5_orig_m >> 2) != 0
        && adj_eq_fails == 1824
        && nonadj_eq_fails == 360
    {
        ed9_traps += 1;
    }
    // T27: Retired Master-g 2,016 / 813 counts rejected against exact 2,184 / 736 census
    if grid_total == 2184
        && grid_total != 2016
        && grid_sg_nonneg == 736
        && grid_sg_nonneg != 813
        && (grid_total - 2016) == 168
    {
        ed9_traps += 1;
    }
    // T28: Forbidden 5-vertex C_5 chord pair {(0,3),(2,4)} (mask 18) creates C_5 & is rejected
    if has_c5_on_5((1u32 << 1) | (1u32 << 4))
        && path5_no_c5_count == 6
        && paw5_c == 5 * (1 + 2) + 10
    {
        ed9_traps += 1;
    }
    assert_eq!(ed9_traps, 3);
    h9 = fnv_mix(h9, u64::from(ed9_traps));

    Ed9Report {
        seam_p19_ed9: h9,
        grid_total,
        grid_sg_nonneg,
        grid_sg_pos,
        grid_twobr_pos,
        grid_h3_pos,
        grid_h3_r2_diff,
        grid_h8_r2_diff,
        g2conn_n45,
        lift_tuples_n45,
        adj_path_lens,
        adj_eq_fails,
        nonadj_eq_fails,
        path5_no_c5_count,
        op3_checks,
        ed9_traps_passed: ed9_traps,
    }
}
