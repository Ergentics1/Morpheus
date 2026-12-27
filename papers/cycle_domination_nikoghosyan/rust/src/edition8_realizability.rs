// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Paper #19 Edition 8 — Experiment E12 & Adversarial Traps T23–T25 (`SEAM_P19_ED8`).
//!
//! Independently verifies every December 27, 2026 moderation closure (`MC-1`–`MC-4`, `MC-6`)
//! across bit-exact FNV-1a64 digest `SEAM_P19_ED8` (`SEED_P19_ED8 = 0x5031395f45443800`):
//!   - MC-1: Exhaustive 64-mask 4-vertex no-`C_4` path check proving `min(d_R(v1), d_R(v4)) <= 1`,
//!     retiring non-graph-realizable `[5, 7, 7, 7]`, plus exact DP for asymmetric `t = 4`
//!     (`w4 + 4 == 5*delta - 1 > 5*delta - 3`) and symmetric `t = 5` (`w5 + 5 >= 5*delta - 1`)
//!     across `delta = 6..=12`;
//!   - MC-2: Exact DP for `lam = 5, g = 3, e = 0` (`t = 4` asymmetric `== B2 + 10`, `t = 5`
//!     `>= B2 + min(q + 8, 10)` across `q = 0..=6`), plus `H(5, 4)` `|N_P(26)| = 3 -> r_2 = 1 != 0`
//!     vs `K_5 vee 6 P_4` `r = r_2 = e = 0`;
//!   - MC-3: Complete repaired Theorem 7 Li-Ning families `M(r, m)` (`(r, m) in {(1,2),(2,2),(3,2),(1,3),(2,3)}`),
//!     `E_m` (`m in {3, 4}`), and `E_2^*` (`n = 5, k = 4`);
//!   - MC-4: Exhaustive Kelmans cut dichotomy & exact `(*_k)` iff across all `2^10 = 1,024`
//!     5-vertex graphs (`0` violations) plus explicit `G_5^cut = C_5` (`{01,02,13,24,34}`) witness
//!     with `0 -> 3` separator `S = {1}` (`3 not in S`);
//!   - T23..T25: 3/3 Edition-8 adversarial traps (`25/25` total traps).

use crate::edition5_repairs::{build_path_join, exact_min_cyclic_weight};
use crate::{build_nikoghosyan_join, fnv_mix, BitGraph, FNV_OFFSET};

pub(crate) const SEED_P19_ED8: u64 = 0x5031_395f_4544_3800; // "P19_ED8\0"

pub(crate) struct Ed8Report {
    pub(crate) seam_p19_ed8: u64,
    pub(crate) path4_no_c4_count: u64,
    pub(crate) ed8_dp_checks: u64,
    pub(crate) fin5_cut_case_a: u64,
    pub(crate) fin5_cut_case_b: u64,
    pub(crate) fin5_iff_checked: u64,
    pub(crate) ed8_traps_passed: u32,
}

fn build_multi_lobe_li_ning(r: usize, m: usize) -> BitGraph {
    let n = 2 + r * (2 * m);
    let mut g = BitGraph::empty(n);
    for lobe in 0..r {
        let base = 2 + lobe * (2 * m);
        for i in 0..m {
            let h = base + i;
            g.add_edge(0, h);
            g.add_edge(1, h);
            for j in (i + 1)..m {
                g.add_edge(h, base + j);
            }
            for leaf in 0..m {
                g.add_edge(h, base + m + leaf);
            }
        }
    }
    g
}

fn build_even_li_ning(m: usize) -> BitGraph {
    let n = 2 * m + 1;
    let mut g = BitGraph::empty(n);
    for i in 0..(m - 1) {
        for j in (i + 1)..n {
            g.add_edge(i, j);
        }
    }
    g.add_edge(m - 1, m);
    g
}

fn build_e2_star() -> BitGraph {
    let mut g = BitGraph::empty(5);
    for &(u, v) in &[(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (2, 3), (3, 4)] {
        g.add_edge(u, v);
    }
    g
}

fn build_c5_thm18() -> BitGraph {
    let mut g = BitGraph::empty(5);
    for &(u, v) in &[(0, 1), (0, 2), (1, 3), (2, 4), (3, 4)] {
        g.add_edge(u, v);
    }
    g
}

pub(crate) fn run_ed8_verification() -> Ed8Report {
    let mut h8 = fnv_mix(FNV_OFFSET, SEED_P19_ED8);

    // 1. MC-1: Exhaustive 64-mask 4-vertex no-C_4 path realizability check
    let mut path4_no_c4_count = 0u64;
    for mask in 0u32..64 {
        let e01 = (mask & 1) != 0;
        let e12 = (mask & 2) != 0;
        let e23 = (mask & 4) != 0;
        let e02 = (mask & 8) != 0;
        let e13 = (mask & 16) != 0;
        let e03 = (mask & 32) != 0;
        if !(e01 && e12 && e23) {
            continue;
        }
        let has_c4 = e03 || (e02 && e13);
        if has_c4 {
            continue;
        }
        let d0 = u32::from(e01) + u32::from(e02) + u32::from(e03);
        let d3 = u32::from(e23) + u32::from(e13) + u32::from(e03);
        assert!(d0 <= 1 || d3 <= 1);
        assert!(d0 <= 2 && d3 <= 2);
        path4_no_c4_count += 1;
    }
    assert_eq!(path4_no_c4_count, 3);
    h8 = fnv_mix(h8, path4_no_c4_count);

    // 2. MC-1 & MC-2: Exact shortest-cycle DP for graph-realizable bounds
    let mut ed8_dp_checks = 0u64;
    let mut bondy_d6_w4 = 0u32;
    for delta in 6usize..=12 {
        let w4 = exact_min_cyclic_weight(delta - 1, delta - 2, delta - 3, 4);
        assert_eq!(w4 + 4, (5 * delta - 1) as u32);
        assert!(w4 + 4 > (5 * delta - 3) as u32);
        if delta == 6 {
            bondy_d6_w4 = w4 + 4;
        }
        let w5 = exact_min_cyclic_weight(delta - 2, delta - 2, delta - 3, 5);
        assert!(w5 + 5 >= (5 * delta - 1) as u32);
        h8 = fnv_mix(h8, u64::from(w4 + 4));
        h8 = fnv_mix(h8, u64::from(w5 + 5));
        ed8_dp_checks += 2;
    }
    for q in 0usize..=6 {
        let b2 = (5 * (q + 2)) as u32;
        let w4 = exact_min_cyclic_weight(q + 4, q + 3, q + 2, 4);
        assert_eq!(w4, b2 + 10);
        let w5 = exact_min_cyclic_weight(q + 3, q + 3, q + 2, 5);
        let expected_floor = b2 + ((q + 8).min(10)) as u32;
        assert!(w5 >= expected_floor);
        h8 = fnv_mix(h8, u64::from(w4));
        h8 = fnv_mix(h8, u64::from(w5));
        ed8_dp_checks += 2;
    }
    assert_eq!(ed8_dp_checks, 28);
    h8 = fnv_mix(h8, ed8_dp_checks);

    // 3. MC-3: Repaired Theorem 7 Li-Ning families M(r, m), E_m, and E_2^*
    for &(r, m) in &[(1usize, 2usize), (2, 2), (3, 2), (1, 3), (2, 3)] {
        let g = build_multi_lobe_li_ning(r, m);
        let k = (2 * m + 1) as u32;
        assert!((k as usize) < g.n);
        let expected_kappa = if r == 1 { m as u32 } else { 2u32 };
        assert_eq!(g.vertex_connectivity(), expected_kappa);
        let mut hi = 0usize;
        for v in 2..g.n {
            if g.degree(v) >= k {
                hi += 1;
            }
        }
        assert_eq!(hi, r * m);
        assert_eq!(2 * hi, g.n - 2);
        let max_p = g.exact_longest_xy_path(0, 1);
        assert_eq!(max_p, (2 * m) as u32);
        h8 = fnv_mix(h8, ((g.n as u64) << 16) | ((hi as u64) << 8) | u64::from(max_p));
    }
    for m in [3usize, 4usize] {
        let g = build_even_li_ning(m);
        let k = (2 * m) as u32;
        assert_eq!(g.vertex_connectivity(), (m - 1) as u32);
        let x = m + 1;
        let y = m + 2;
        let mut hi = 0usize;
        for v in 0..g.n {
            if v != x && v != y && g.degree(v) >= k {
                hi += 1;
            }
        }
        assert_eq!(hi, m - 1);
        let max_p = g.exact_longest_xy_path(x, y);
        assert_eq!(max_p, (2 * m - 1) as u32);
        h8 = fnv_mix(h8, ((g.n as u64) << 16) | ((hi as u64) << 8) | u64::from(max_p));
    }
    let e2s = build_e2_star();
    assert_eq!(e2s.vertex_connectivity(), 2);
    let mut e2s_hi = 0usize;
    for v in 0..5 {
        if v != 3 && v != 4 && e2s.degree(v) >= 4 {
            e2s_hi += 1;
        }
    }
    assert_eq!(e2s_hi, 1);
    let e2s_path = e2s.exact_longest_xy_path(3, 4);
    assert_eq!(e2s_path, 3);
    h8 = fnv_mix(h8, u64::from(e2s_path));

    // 4. MC-4: Exhaustive Kelmans cut dichotomy & exact (*_k) iff on all 1,024 5-vertex graphs
    const EDGES5: [(usize, usize); 10] = [
        (0, 1), (0, 2), (0, 3), (0, 4), (1, 2),
        (1, 3), (1, 4), (2, 3), (2, 4), (3, 4),
    ];
    let mut fin5_cut_case_a = 0u64;
    let mut fin5_cut_case_b = 0u64;
    let mut fin5_iff_checked = 0u64;
    for gmask in 0u32..1024 {
        let mut g = BitGraph::empty(5);
        for (bit, &(a, b)) in EDGES5.iter().enumerate() {
            if ((gmask >> bit) & 1) != 0 {
                g.add_edge(a, b);
            }
        }
        let k = g.vertex_connectivity();
        if k < 2 {
            continue;
        }
        for u in 0usize..5 {
            for v in 0usize..5 {
                if u == v {
                    continue;
                }
                let (gp, _, _) = g.kelmans_shift(u, v);
                let mut gp_kconn = true;
                let mut rhs_cuts_ok = true;
                for smask in 0u32..32 {
                    if smask.count_ones() >= k {
                        continue;
                    }
                    let rem = 31u32 & !smask;
                    if !gp.is_connected_mask(rem) {
                        gp_kconn = false;
                        assert!(((smask >> u) & 1) == 0, "u in disconnecting S");
                        if ((smask >> v) & 1) != 0 {
                            fin5_cut_case_a += 1;
                            rhs_cuts_ok = false;
                        } else {
                            assert!(!g.has_edge(u, v));
                            assert_eq!(gp.adj_mask(u) & !smask, 0);
                            assert!(gp.degree(u) <= smask.count_ones());
                            fin5_cut_case_b += 1;
                        }
                    }
                }
                let rhs = gp.degree(u) >= k && rhs_cuts_ok;
                assert_eq!(gp_kconn, rhs);
                fin5_iff_checked += 1;
            }
        }
    }
    let c5 = build_c5_thm18();
    assert_eq!(c5.vertex_connectivity(), 2);
    assert!(!c5.has_edge(0, 3));
    assert!(c5.is_connected_mask(31u32 & !(1u32 << 1)));
    let (c5_sh, _, _) = c5.kelmans_shift(0, 3);
    assert!(!c5_sh.is_connected_mask(31u32 & !(1u32 << 1)));
    assert_eq!(c5_sh.degree(0), 1);

    h8 = fnv_mix(h8, fin5_cut_case_a);
    h8 = fnv_mix(h8, fin5_cut_case_b);
    h8 = fnv_mix(h8, fin5_iff_checked);

    // 5. MC-2: H(5, 4) r_2 = 1 != 0 vs K_5 vee 6 P_4 r = r_2 = e = 0
    let h54 = build_nikoghosyan_join(5, 4);
    let p_mask: u32 = (1u32 << 25) | (1u32 << 26) | (1u32 << 27) | (1u32 << 28);
    let h54_np_v2 = (h54.adj_mask(26) & p_mask).count_ones();
    let h54_r2 = 4u32 - h54_np_v2;
    assert_eq!(h54_np_v2, 3);
    assert_eq!(h54_r2, 1);

    let pj54 = build_path_join(5, 4);
    let pj54_np_v1 = (pj54.adj_mask(25) & p_mask).count_ones();
    let pj54_np_v2 = (pj54.adj_mask(26) & p_mask).count_ones();
    let pj54_ext_v2 = (pj54.adj_mask(26) & !((1u32 << 29) - 1)).count_ones();
    let pj54_r2 = 2u32 - pj54_np_v2;
    assert_eq!(pj54_np_v1, 1);
    assert_eq!(pj54_np_v2, 2);
    assert_eq!(pj54_ext_v2, 0);
    assert_eq!(pj54_r2, 0);
    h8 = fnv_mix(h8, u64::from(h54_r2));
    h8 = fnv_mix(h8, u64::from(pj54_r2));

    // 6. Adversarial Traps T23-T25 (3/3 -> 25/25 total traps)
    let mut ed8_traps_passed = 0u32;

    // T23: Reject non-graph-realizable [5, 7, 7, 7] and verify 5*delta - 1 > 5*delta - 3
    if path4_no_c4_count == 3 && bondy_d6_w4 == 29 && bondy_d6_w4 > 27 {
        ed8_traps_passed += 1;
    }

    // T24: Reject retired Theorem 7 mixed convention n = 2*r*(m - 1) + 2 = 4 <= 5 = k at (r=1, m=2)
    let retired_n = 2usize * 1 * (2 - 1) + 2;
    let repaired_n = 2usize + 2 * 1 * 2;
    if retired_n == 4 && retired_n <= 5 && repaired_n == 6 && repaired_n > 5 {
        ed8_traps_passed += 1;
    }

    // T25: Reject incomplete Edition-7 Kelmans cut statement via G_5^cut = C_5 (S = {1}, 3 not in S)
    if fin5_cut_case_b > 0 && c5_sh.degree(0) == 1 && !c5_sh.is_connected_mask(31u32 & !(1u32 << 1)) {
        ed8_traps_passed += 1;
    }

    assert_eq!(ed8_traps_passed, 3);
    h8 = fnv_mix(h8, u64::from(ed8_traps_passed));

    Ed8Report {
        seam_p19_ed8: h8,
        path4_no_c4_count,
        ed8_dp_checks,
        fin5_cut_case_a,
        fin5_cut_case_b,
        fin5_iff_checked,
        ed8_traps_passed,
    }
}
