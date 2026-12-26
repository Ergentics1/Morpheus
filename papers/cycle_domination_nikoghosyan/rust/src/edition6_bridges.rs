// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Paper #19 Edition 6 — Experiment E11 & Adversarial Traps T21–T22 (`SEAM_P19_ED6`).
//!
//! Independently verifies every Edition-6 zero-trust audit repair and refutation across
//! bit-exact FNV-1a64 digest `SEAM_P19_ED6` (`SEED_P19_ED6 = 0x5031395f45443600`):
//!   - UD1 (`ERR-CD-20`): Minimal 2-connected 6-cycle `C_6` non-adjacent Kelmans shift
//!     (`!adj(2, 5)`, `kappa = 2`, `tau: 24 -> 32`, max `(0, 3)`-path `3 -> 4`) plus
//!     negative control on Edition 5's misprinted 8-edge `G_6` (pre-shift `(0, 3)`-path `== 4`);
//!   - UD3 Refutation: Explicit `[1, 1, 7, 6, 6]` witness at `k = 5` (`r1=2, r2=r3=0, m=3`)
//!     violates 5-connectivity (`cut_yz = 4 < 5`), plus exhaustive cut-respecting `K_3`
//!     verification across `k = 2..=12` confirming exact minimum circumference `4*k`;
//!   - UD4 (`ERR-CD-21`, `ERR-CD-22`): Exact Master-`g` `+4*r` and shifted `+4*r + r2` grid
//!     (`lam = 5..=20, g = 2..=lam-1, q = 1..=12`): `r = 0` positive count `== 369`,
//!     exact signed discrepancies `(lam - 8)*r` (`1,944` cells at `r = 2`) and `(lam - 9)*r`
//!     (`1,932` cells at `r = 2`), and exact `+3` wall at `g = 4, lam >= 6`;
//!   - T21..T22: 2/2 Edition-6 adversarial traps (`22/22` total traps).

use crate::{fnv_mix, BitGraph, FNV_OFFSET};

pub(crate) const SEED_P19_ED6: u64 = 0x5031_395f_4544_3600; // "P19_ED6\0"

pub(crate) struct Ed6Report {
    pub(crate) seam_p19_ed6: u64,
    pub(crate) k3_cut_checked: u64,
    pub(crate) ud4_r0_positive: u64,
    pub(crate) ud4_h3_diff_cells: u64,
    pub(crate) ud4_h8_diff_cells: u64,
    pub(crate) ed6_traps_passed: u32,
}

fn build_c6_cycle() -> BitGraph {
    let mut g = BitGraph::empty(6);
    for i in 0..6 {
        g.add_edge(i, (i + 1) % 6);
    }
    g
}

fn build_ed5_old_g6() -> BitGraph {
    let mut g = BitGraph::empty(6);
    for &(u, v) in &[
        (0, 4),
        (0, 2),
        (0, 5),
        (3, 4),
        (3, 1),
        (2, 4),
        (5, 1),
        (4, 1),
    ] {
        g.add_edge(u, v);
    }
    g
}

pub(crate) fn run_ed6_verification() -> Ed6Report {
    let mut h6 = fnv_mix(FNV_OFFSET, SEED_P19_ED6);

    // 1. UD1 / ERR-CD-20: Minimal 2-connected C_6 non-adjacent Kelmans witness + Ed5 negative control
    let c6 = build_c6_cycle();
    assert!(!c6.has_edge(2, 5));
    assert_eq!(c6.vertex_connectivity(), 2);
    let c6_tau_before = c6.quad_potential();
    let c6_path_before = c6.exact_longest_xy_path(0, 3);
    assert_eq!(c6_tau_before, 24);
    assert_eq!(c6_path_before, 3);

    let (c6_shifted, a_cnt, b_cnt) = c6.kelmans_shift(2, 5);
    assert_eq!((a_cnt, b_cnt), (2, 2));
    let c6_tau_after = c6_shifted.quad_potential();
    let c6_path_after = c6_shifted.exact_longest_xy_path(0, 3);
    assert_eq!(c6_tau_after, 32);
    assert_eq!(c6_path_after, 4);

    let ed5_old_g6 = build_ed5_old_g6();
    let ed5_old_g6_path = ed5_old_g6.exact_longest_xy_path(0, 3);
    assert_eq!(ed5_old_g6_path, 4);

    h6 = fnv_mix(h6, c6_tau_before);
    h6 = fnv_mix(h6, c6_tau_after);
    h6 = fnv_mix(h6, u64::from(c6_path_before));
    h6 = fnv_mix(h6, u64::from(c6_path_after));
    h6 = fnv_mix(h6, u64::from(ed5_old_g6_path));

    // 2. UD3 Refutation: explicit [1, 1, 7, 6, 6] non-5-connected cut + exhaustive K_3 k=2..=12
    let ud3_k = 5u64;
    let ud3_r1 = 2u64;
    let ud3_r2 = 0u64;
    let ud3_r3 = 0u64;
    let ud3_m = 3u64;
    let ud3_cut_yz = ud3_r2 + ud3_r3 + ud3_m + 1;
    assert_eq!(ud3_cut_yz, 4);
    assert!(ud3_cut_yz < ud3_k);
    assert_eq!(2 * (ud3_r1 + ud3_r2 + ud3_r3 + ud3_m) + 2 * (ud3_m + 1), 4 * ud3_k - 2);

    let mut k3_cut_checked = 0u64;
    for k in 2u64..=12 {
        let mut best_c = u64::MAX;
        for u_sz in k..=(3 * k) {
            for m in 0..=u_sz {
                let rem = u_sz - m;
                for r1 in 0..=rem {
                    for r2 in 0..=(rem - r1) {
                        let r3 = rem - r1 - r2;
                        if r1 + m + 2 < k || r2 + m + 2 < k || r3 + m + 2 < k {
                            continue;
                        }
                        if r1 + r2 + m + 1 < k || r1 + r3 + m + 1 < k || r2 + r3 + m + 1 < k {
                            continue;
                        }
                        let sg = u64::from(r1 > 0) + u64::from(r2 > 0) + u64::from(r3 > 0);
                        let cyc = 2 * u_sz + 2 * (m + sg);
                        assert!(cyc >= 4 * k, "K_3 cut-respecting tuple fell below 4k");
                        if cyc < best_c {
                            best_c = cyc;
                        }
                        k3_cut_checked += 1;
                    }
                }
            }
        }
        assert_eq!(best_c, 4 * k);
    }

    h6 = fnv_mix(h6, ud3_cut_yz);
    h6 = fnv_mix(h6, ud3_k);
    h6 = fnv_mix(h6, k3_cut_checked);

    // 3. UD4 / ERR-CD-21 & ERR-CD-22: Exact Master-g (+4*r) and Shifted (+4*r + r2) census
    let mut ud4_r0_positive = 0u64;
    let mut ud4_h3_diff_cells = 0u64;
    let mut ud4_h8_diff_cells = 0u64;
    for lam in 5i64..=20 {
        for g in 2i64..lam {
            for q in 1i64..=12 {
                let h3_r0 = 4 * (lam - g) - (lam - 4) * q;
                if h3_r0 > 0 {
                    ud4_r0_positive += 1;
                }
                let r = 2i64;
                let r2 = 1i64;
                let h3_new = 4 * (lam - g) + 4 * r - (lam - 4) * q;
                let h3_old = 4 * (lam - g) - (lam - 4) * (q - r);
                assert_eq!(h3_old - h3_new, (lam - 8) * r);
                if h3_old != h3_new {
                    ud4_h3_diff_cells += 1;
                }
                let h8_new_no_r2 = 5 * (lam - g) - 2 + 4 * r - (lam - 5) * q;
                let h8_old_no_r2 = 5 * (lam - g) - 2 - (lam - 5) * (q - r);
                assert_eq!(h8_old_no_r2 - h8_new_no_r2, (lam - 9) * r);
                if h8_old_no_r2 != h8_new_no_r2 {
                    ud4_h8_diff_cells += 1;
                }
                let h8_new = h8_new_no_r2 + r2;
                if g == 4 && lam >= 6 {
                    let wall_ok = (lam - 5) * q <= 5 * (lam - 5) + 4 * r + r2;
                    assert_eq!(h8_new >= 3, wall_ok);
                }
            }
        }
    }
    assert_eq!(ud4_r0_positive, 369);
    assert_eq!(ud4_h3_diff_cells, 1944);
    assert_eq!(ud4_h8_diff_cells, 1932);

    h6 = fnv_mix(h6, ud4_r0_positive);
    h6 = fnv_mix(h6, ud4_h3_diff_cells);
    h6 = fnv_mix(h6, ud4_h8_diff_cells);

    // 4. Adversarial Traps T21-T22 (22/22 total)
    let mut ed6_traps_passed = 0u32;

    // T21: Reject Ed5 misprinted 8-edge G_6 (pre-shift path == 4 > 3) & UD4 planted r*(lam-4)/(lam-5)
    {
        let h3_discrep_lam10 = (4 * (10i64 - 4) - (10 - 4) * (6 - 2))
            - (4 * (10 - 4) + 4 * 2 - (10 - 4) * 6);
        let h8_discrep_lam10 = (5 * (10i64 - 4) - 2 - (10 - 5) * (6 - 2))
            - (5 * (10 - 4) - 2 + 4 * 2 - (10 - 5) * 6);
        if ed5_old_g6_path == 4
            && c6_path_before == 3
            && c6_path_after == 4
            && ud4_h3_diff_cells == 1944
            && ud4_h8_diff_cells == 1932
            && h3_discrep_lam10 == 4
            && h8_discrep_lam10 == 2
        {
            ed6_traps_passed += 1;
        }
    }

    // T22: Reject UD3 false 4k - 2 claim via non-5-connected [1, 1, 7, 6, 6]
    if ud3_cut_yz == 4 && ud3_cut_yz < ud3_k && k3_cut_checked > 0 {
        ed6_traps_passed += 1;
    }

    assert_eq!(ed6_traps_passed, 2);
    h6 = fnv_mix(h6, u64::from(ed6_traps_passed));

    Ed6Report {
        seam_p19_ed6: h6,
        k3_cut_checked,
        ud4_r0_positive,
        ud4_h3_diff_cells,
        ud4_h8_diff_cells,
        ed6_traps_passed,
    }
}
