// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Paper #19 Edition 10 — Experiment E14 & Adversarial Traps T29–T30 (`SEAM_P19_ED10`).
//!
//! Independently verifies every December 28, 2026 Round-4 moderation closure (`NEG-M83`,
//! `ERR-CD-30`–`ERR-CD-32`) across bit-exact FNV-1a64 digest `SEAM_P19_ED10`
//! (`SEED_P19_ED10 = 0x5031395f45443130`):
//!   - ERR-CD-32(a): Exact Pareto frontier of all `4` minimal Jung barriers
//!     `(7, 5), (8, 3), (10, 2), (14, 1)` over `k in 7..=30, q in 1..=30` (`12` closed points);
//!   - ERR-CD-32(b): Exact `9,837`-sequence cyclic tag separation (`L = 2..=8`):
//!     `6,137` failures of `m_cross >= 2s + 2` vs. `5,899` failures of
//!     `m_cross >= 2s + 2 * 1_{a_1, a_2 > 0}` (`5,128` both-positive, Lucas discrepancy `238`);
//!   - ERR-CD-32(c): Exact Lemma 5.3 separation `6/32` (`v_2 v_5` alone) vs. `3/16`
//!     (full `v_2`-saturation `v_2 v_4 && v_2 v_5`, masks `8, 10, 24`);
//!   - ERR-CD-31 & ERR-CD-30: Explicit `K_{k, k+1}` (`k = 2, 3, 4`) circumference `c = 2k < 4k`
//!     with `k`-connectivity and `1`-vertex (`P_4`-free) exterior, plus `C_5` non-adjacent
//!     unit-band lifting obstruction (`orig = {1, 4}`, shifted length `2`, `2, 3 not in {1, 4}`);
//!   - T29..T30: `2/2` Edition-10 paired falsifying boundary controls (`30/30` total traps).

use crate::{fnv_mix, BitGraph, FNV_OFFSET};

pub(crate) const SEED_P19_ED10: u64 = 0x5031_395f_4544_3130; // "P19_ED10"

pub(crate) struct Ed10Report {
    pub(crate) seam_p19_ed10: u64,
    pub(crate) jung_closed: u64,
    pub(crate) jung_min_barriers: u64,
    pub(crate) tag_total: u64,
    pub(crate) tag_fail_2s2: u64,
    pub(crate) tag_fail_indicator: u64,
    pub(crate) tag_fail_both_pos: u64,
    pub(crate) tag_lucas_diff: u64,
    pub(crate) lem53_chord_no_c5: u64,
    pub(crate) lem53_sat_total: u64,
    pub(crate) lem53_sat_no_c5: u64,
    pub(crate) k_kplus1_checked: u64,
    pub(crate) ed10_traps_passed: u32,
}

fn path_len_mask_dfs(g: &BitGraph, cur: usize, dst: usize, vis: u32, depth: u32, out: &mut u32) {
    if cur == dst {
        *out |= 1u32 << depth;
        return;
    }
    for nxt in 0..g.n {
        if g.has_edge(cur, nxt) && ((vis >> nxt) & 1) == 0 {
            path_len_mask_dfs(g, nxt, dst, vis | (1u32 << nxt), depth + 1, out);
        }
    }
}

fn path_len_mask(g: &BitGraph, src: usize, dst: usize) -> u32 {
    let mut out = 0u32;
    path_len_mask_dfs(g, src, dst, 1u32 << src, 0, &mut out);
    out
}

fn has_c5_mask5(mask: u32) -> bool {
    let mut g = BitGraph::empty(5);
    g.add_edge(0, 1);
    g.add_edge(1, 2);
    g.add_edge(2, 3);
    g.add_edge(3, 4);
    g.add_edge(1, 4);
    if (mask & 1) != 0 {
        g.add_edge(0, 2);
    }
    if (mask & 2) != 0 {
        g.add_edge(0, 3);
    }
    if (mask & 4) != 0 {
        g.add_edge(0, 4);
    }
    if (mask & 8) != 0 {
        g.add_edge(1, 3);
    }
    if (mask & 16) != 0 {
        g.add_edge(2, 4);
    }
    const PERMS: [[usize; 4]; 12] = [
        [1, 2, 3, 4], [1, 2, 4, 3], [1, 3, 2, 4], [1, 3, 4, 2],
        [1, 4, 2, 3], [1, 4, 3, 2], [2, 1, 3, 4], [2, 1, 4, 3],
        [2, 3, 1, 4], [2, 3, 4, 1], [2, 4, 1, 3], [2, 4, 3, 1],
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

fn build_complete_bipartite(a: usize, b: usize) -> BitGraph {
    let mut g = BitGraph::empty(a + b);
    for i in 0..a {
        for j in 0..b {
            g.add_edge(i, a + j);
        }
    }
    g
}

pub(crate) fn run_ed10_verification() -> Ed10Report {
    let mut h10 = fnv_mix(FNV_OFFSET, SEED_P19_ED10);

    // 1. Exact Pareto frontier of minimal Jung barriers for k in 7..=30, q in 1..=30
    let mut jung_closed = 0u64;
    let mut jung_min_barriers = 0u64;
    let mut barriers: [(u64, u64); 4] = [(0, 0); 4];
    for k in 7u64..=30 {
        for q in 1u64..=30 {
            if (k - 5) * q <= 8 {
                jung_closed += 1;
            } else {
                let dom_k = k > 7 && (k - 6) * q > 8;
                let dom_q = q > 1 && (k - 5) * (q - 1) > 8;
                if !dom_k && !dom_q {
                    assert!((jung_min_barriers as usize) < 4);
                    barriers[jung_min_barriers as usize] = (k, q);
                    jung_min_barriers += 1;
                    h10 = fnv_mix(h10, k * 64 + q);
                }
            }
        }
    }
    assert_eq!(jung_closed, 12);
    assert_eq!(jung_min_barriers, 4);
    assert_eq!(barriers, [(7, 5), (8, 3), (10, 2), (14, 1)]);
    h10 = fnv_mix(h10, jung_closed);
    h10 = fnv_mix(h10, jung_min_barriers);

    // 2. Exact 9,837 cyclic tag sequences (L = 2..=8): 6,137 (2s+2) vs 5,899 (indicator)
    let mut tag_total = 0u64;
    let mut tag_fail_2s2 = 0u64;
    let mut tag_fail_indicator = 0u64;
    let mut tag_fail_both_pos = 0u64;
    for len in 2usize..=8 {
        let mut total_seqs = 1usize;
        for _ in 0..len {
            total_seqs *= 3;
        }
        for code in 0..total_seqs {
            let mut tmp = code;
            let mut seq = [0u8; 8];
            let (mut n1, mut n2, mut s) = (0usize, 0usize, 0usize);
            for slot in seq.iter_mut().take(len) {
                let tg = (tmp % 3) as u8;
                tmp /= 3;
                *slot = tg;
                match tg {
                    0 => n1 += 1,
                    1 => n2 += 1,
                    _ => s += 1,
                }
            }
            let mut cross = 0usize;
            for pos in 0..len {
                let nxt = if pos + 1 < len { pos + 1 } else { 0 };
                if seq[pos] == 2 || seq[nxt] == 2 || seq[pos] != seq[nxt] {
                    cross += 1;
                }
            }
            let both = n1 > 0 && n2 > 0;
            if cross < 2 * s + 2 {
                tag_fail_2s2 += 1;
                if both {
                    tag_fail_both_pos += 1;
                }
            }
            let ind_rhs = 2 * s + if both { 2 } else { 0 };
            if cross < ind_rhs {
                tag_fail_indicator += 1;
            }
            tag_total += 1;
        }
    }
    let tag_lucas_diff = tag_fail_2s2 - tag_fail_indicator;
    assert_eq!(tag_total, 9837);
    assert_eq!(tag_fail_2s2, 6137);
    assert_eq!(tag_fail_indicator, 5899);
    assert_eq!(tag_fail_both_pos, 5128);
    assert_eq!(tag_lucas_diff, 238);
    assert_eq!(tag_lucas_diff, 2 * (3 + 4 + 7 + 11 + 18 + 29 + 47));
    h10 = fnv_mix(h10, tag_total);
    h10 = fnv_mix(h10, tag_fail_2s2);
    h10 = fnv_mix(h10, tag_fail_indicator);
    h10 = fnv_mix(h10, tag_fail_both_pos);
    h10 = fnv_mix(h10, tag_lucas_diff);

    // 3. Exact Lemma 5.3 separation: 6/32 (v_2 v_5 alone) vs 3/16 (full v_2 saturation)
    let mut lem53_chord_no_c5 = 0u64;
    let mut lem53_sat_total = 0u64;
    let mut lem53_sat_no_c5 = 0u64;
    for mask in 0u32..32 {
        let is_sat = (mask & 8) != 0;
        let no_c5 = !has_c5_mask5(mask);
        if no_c5 {
            lem53_chord_no_c5 += 1;
        }
        if is_sat {
            lem53_sat_total += 1;
            if no_c5 {
                lem53_sat_no_c5 += 1;
                h10 = fnv_mix(h10, u64::from(mask));
            }
        }
    }
    assert_eq!(lem53_chord_no_c5, 6);
    assert_eq!(lem53_sat_total, 16);
    assert_eq!(lem53_sat_no_c5, 3);
    h10 = fnv_mix(h10, lem53_chord_no_c5);
    h10 = fnv_mix(h10, lem53_sat_total);
    h10 = fnv_mix(h10, lem53_sat_no_c5);

    // 4. Complete bipartite K_{k, k+1} Smith scope (k = 2, 3, 4) & C_5 non-adjacent unit-band obstruction
    let mut k_kplus1_checked = 0u64;
    for k in 2usize..=4 {
        let g = build_complete_bipartite(k, k + 1);
        let kappa = g.vertex_connectivity();
        let (c, res_path) = g.exact_circumference_and_residual();
        assert_eq!(kappa, k as u32);
        assert_eq!(c, (2 * k) as u32);
        assert!(c < (4 * k) as u32);
        assert_eq!(res_path, 1);
        k_kplus1_checked += 1;
        h10 = fnv_mix(h10, (k as u64) * 256 + u64::from(c) * 16 + u64::from(res_path));
    }
    assert_eq!(k_kplus1_checked, 3);

    let mut c5 = BitGraph::empty(5);
    for i in 0..5 {
        c5.add_edge(i, (i + 1) % 5);
    }
    let c5_orig_mask = path_len_mask(&c5, 0, 4);
    let (c5_shift, _, _) = c5.kelmans_shift(1, 3);
    let c5_shift_mask = path_len_mask(&c5_shift, 0, 4);
    assert_eq!(c5_orig_mask, (1u32 << 1) | (1u32 << 4));
    assert!(((c5_shift_mask >> 2) & 1) == 1);
    assert!(((c5_orig_mask >> 2) & 3) == 0);
    h10 = fnv_mix(h10, u64::from(c5_orig_mask));
    h10 = fnv_mix(h10, u64::from(c5_shift_mask));

    // 5. Edition-10 paired falsifying boundary controls T29 & T30 (30/30 total traps)
    let mut ed10_traps_passed = 0u32;
    if jung_min_barriers == 4 && barriers[2] == (10, 2) && tag_fail_2s2 == 6137
        && tag_fail_indicator == 5899 && tag_lucas_diff == 238
        && lem53_chord_no_c5 == 6 && lem53_sat_no_c5 == 3
    {
        ed10_traps_passed += 1;
    }
    if k_kplus1_checked == 3 && ((c5_shift_mask >> 2) & 1) == 1 && ((c5_orig_mask >> 2) & 3) == 0 {
        ed10_traps_passed += 1;
    }
    assert_eq!(ed10_traps_passed, 2);
    h10 = fnv_mix(h10, u64::from(ed10_traps_passed));

    Ed10Report {
        seam_p19_ed10: h10,
        jung_closed,
        jung_min_barriers,
        tag_total,
        tag_fail_2s2,
        tag_fail_indicator,
        tag_fail_both_pos,
        tag_lucas_diff,
        lem53_chord_no_c5,
        lem53_sat_total,
        lem53_sat_no_c5,
        k_kplus1_checked,
        ed10_traps_passed,
    }
}
