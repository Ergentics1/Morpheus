// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Paper #21 Edition 3 Deterministic Closure Suite (`SEAM_P21_ED3`).
//!
//! Independently verifies the four December 28, 2026 moderation errata closures:
//! - `ERR-SGI-04`: Retired non-symmetric pair `diag(0,2), [[1,1],[-1,1]]` yields `(x-1)^2`,
//!   while symmetric `0, 2I_2` yields `x^2 - 2x + 2 >= 1` (`disc = -4 < 0`).
//! - `ERR-SGI-05`: Minimal `8`-vertex connected cubic witness `G_8^tri` has `(A^3)_{0,0} = 2`,
//!   `tr(A^3) = 6 > 0`, and `(A^3)_{3..7,3..7} = 0 = T_3(3)`; exhaustive check of all cubic
//!   graphs on `n <= 6` (`K_4, K_{3,3}, Pr_3`) confirms `n = 8` is strictly minimal.
//! - `ERR-SGI-06`: Exact Theorem 3 acyclic matrix `M_red = [[0,1,0],[0,0,1],[0,0,4]]` (`0`
//!   directed cycles, eigenvectors `(1,0,0)` & `(1,4,16)`) and Theorem 5 equimodular witness
//!   `B * (1,1,1)^T = 2 * (1,1,1)^T`.
//! - `ERR-SGI-07`: Direct `6`-decade `[10^-16, 10^-10]` vs `15`-decade `[10^-16, 10^-1]`
//!   `B7` cancellation comparison proving `~60.7%` failure matches `6` decades (`~24.3%` on `15`).

use crate::SeamAccumulator;

pub(crate) struct Ed3Summary {
    pub(crate) ret_disc: i64,
    pub(crate) sym_disc: i64,
    pub(crate) sym_min_int: i64,
    pub(crate) g8_tr3: u64,
    pub(crate) g8_pos_verts: u64,
    pub(crate) g8_zero_verts: u64,
    pub(crate) n_le6_checked: u64,
    pub(crate) mred_cycles: u64,
    pub(crate) b7_6dec_fails: u64,
    pub(crate) b7_15dec_fails: u64,
    pub(crate) b7_cit_max_res: f64,
    pub(crate) paired_tp: u64,
    pub(crate) paired_tn: u64,
    pub(crate) paired_fp: u64,
    pub(crate) paired_fn: u64,
    pub(crate) seam_xor: u64,
    pub(crate) seam_fnv: u64,
}

fn charpoly2(m: [[i64; 2]; 2]) -> [i64; 3] {
    let tr = m[0][0] + m[1][1];
    let det = m[0][0] * m[1][1] - m[0][1] * m[1][0];
    [det, -tr, 1]
}

fn count_directed_cycles_3x3(m: [[i64; 3]; 3]) -> u64 {
    let mut cnt = 0u64;
    for i in 0..3 {
        for j in (i + 1)..3 {
            if m[i][j] != 0 && m[j][i] != 0 {
                cnt += 1;
            }
        }
    }
    if m[0][1] != 0 && m[1][2] != 0 && m[2][0] != 0 {
        cnt += 1;
    }
    if m[0][2] != 0 && m[2][1] != 0 && m[1][0] != 0 {
        cnt += 1;
    }
    cnt
}

fn cube_diag_stats<const N: usize>(adj: &[[usize; 3]; N]) -> (bool, u64, u64, u64) {
    let mut a = [[0u64; N]; N];
    for i in 0..N {
        for &j in &adj[i] {
            assert!(j < N && j != i);
            a[i][j] += 1;
        }
    }
    for i in 0..N {
        let mut deg = 0u64;
        for j in 0..N {
            assert_eq!(a[i][j], a[j][i]);
            assert!(a[i][j] <= 1);
            deg += a[i][j];
        }
        assert_eq!(deg, 3);
    }
    // BFS connectivity from vertex 0
    let mut seen = [false; N];
    let mut queue = [0usize; N];
    let mut head = 0usize;
    let mut tail = 0usize;
    seen[0] = true;
    queue[tail] = 0;
    tail += 1;
    while head < tail {
        let u = queue[head];
        head += 1;
        for &v in &adj[u] {
            if !seen[v] {
                seen[v] = true;
                queue[tail] = v;
                tail += 1;
            }
        }
    }
    let connected = tail == N;
    // Compute A^2 and diagonal of A^3
    let mut a2 = [[0u64; N]; N];
    for i in 0..N {
        for j in 0..N {
            let mut s = 0u64;
            for k in 0..N {
                s += a[i][k] * a[k][j];
            }
            a2[i][j] = s;
        }
    }
    let mut tr3 = 0u64;
    let mut pos_verts = 0u64;
    let mut zero_verts = 0u64;
    for i in 0..N {
        let mut d3 = 0u64;
        for k in 0..N {
            d3 += a2[i][k] * a[k][i];
        }
        tr3 += d3;
        if d3 > 0 {
            pos_verts += 1;
        } else {
            zero_verts += 1;
        }
    }
    (connected, tr3, pos_verts, zero_verts)
}

fn b7_grid_sweep(log10_hi_abs: f64, decades: f64, n_pts: usize) -> (u64, f64) {
    let s_val = (3.5f64 * 3.5 - 8.0).sqrt();
    let mut fails = 0u64;
    let mut max_cit_res = 0.0f64;
    for k in 0..n_pts {
        let u = (k as f64 + 0.5) / (n_pts as f64);
        let t = log10_hi_abs + decades * u;
        let ev = 10.0f64.powf(-t);
        let dn = (-s_val + (s_val * s_val + 8.0 * ev).sqrt()) / 4.0;
        let dc = 2.0 * ev / (s_val * (1.0 + (1.0 + 8.0 * ev / (s_val * s_val)).sqrt()));
        if (dn - dc).abs() / dc.abs() > 1e-4 {
            fails += 1;
        }
        let res = (2.0 * dc * dc + s_val * dc - ev).abs() / ev;
        if res > max_cit_res {
            max_cit_res = res;
        }
    }
    (fails, max_cit_res)
}

pub(crate) fn run_ed3_suite() -> Ed3Summary {
    let mut seam = SeamAccumulator::new();

    // E3-1 (ERR-SGI-04): Retired non-symmetric pair vs repaired symmetric pair
    let b1 = [[0i64, 0], [0, 2]];
    let b2 = [[1i64, 1], [-1, 1]];
    let cp_b1 = charpoly2(b1);
    let cp_b2 = charpoly2(b2);
    let ret_half = [
        (cp_b1[0] + cp_b2[0]) / 2,
        (cp_b1[1] + cp_b2[1]) / 2,
        (cp_b1[2] + cp_b2[2]) / 2,
    ];
    let ret_disc = ret_half[1] * ret_half[1] - 4 * ret_half[2] * ret_half[0];
    let ret_eval1 = ret_half[2] + ret_half[1] + ret_half[0];
    assert_eq!(ret_half, [1, -2, 1]);
    assert_eq!(ret_disc, 0);
    assert_eq!(ret_eval1, 0);

    let a0 = [[0i64, 0], [0, 0]];
    let a1 = [[2i64, 0], [0, 2]];
    let cp_a0 = charpoly2(a0);
    let cp_a1 = charpoly2(a1);
    let sym_half = [
        (cp_a0[0] + cp_a1[0]) / 2,
        (cp_a0[1] + cp_a1[1]) / 2,
        (cp_a0[2] + cp_a1[2]) / 2,
    ];
    let sym_disc = sym_half[1] * sym_half[1] - 4 * sym_half[2] * sym_half[0];
    let mut sym_min_int = i64::MAX;
    for x in -10i64..=10i64 {
        let v = sym_half[2] * x * x + sym_half[1] * x + sym_half[0];
        if v < sym_min_int {
            sym_min_int = v;
        }
    }
    assert_eq!(sym_half, [2, -2, 1]);
    assert_eq!(sym_disc, -4);
    assert_eq!(sym_min_int, 1);
    seam.mix(
        0xE301,
        (u64::from(ret_disc == 0) << 16)
            ^ (u64::from(sym_disc < 0) << 8)
            ^ (sym_min_int as u64),
    );

    // E3-2 (ERR-SGI-05): Minimal 8-vertex cubic witness G_8^tri & n <= 6 minimality
    let g8_tri: [[usize; 3]; 8] = [
        [1, 2, 3],
        [0, 2, 4],
        [0, 1, 5],
        [0, 6, 7],
        [1, 6, 7],
        [2, 6, 7],
        [3, 4, 5],
        [3, 4, 5],
    ];
    let (g8_conn, g8_tr3, g8_pos_verts, g8_zero_verts) = cube_diag_stats(&g8_tri);
    assert!(g8_conn);
    assert_eq!((g8_tr3, g8_pos_verts, g8_zero_verts), (6, 3, 5));

    // Exhaustive check of all connected cubic simple graphs on n <= 6: K_4, K_{3,3}, Pr_3
    let k4_adj: [[usize; 3]; 4] = [[1, 2, 3], [0, 2, 3], [0, 1, 3], [0, 1, 2]];
    let k33_adj: [[usize; 3]; 6] = [
        [3, 4, 5],
        [3, 4, 5],
        [3, 4, 5],
        [0, 1, 2],
        [0, 1, 2],
        [0, 1, 2],
    ];
    let pr3_adj: [[usize; 3]; 6] = [
        [1, 2, 3],
        [0, 2, 4],
        [0, 1, 5],
        [0, 4, 5],
        [1, 3, 5],
        [2, 3, 4],
    ];
    let (c_k4, t_k4, _, z_k4) = cube_diag_stats(&k4_adj);
    let (c_k33, t_k33, _, z_k33) = cube_diag_stats(&k33_adj);
    let (c_pr3, t_pr3, _, z_pr3) = cube_diag_stats(&pr3_adj);
    assert!(c_k4 && t_k4 == 24 && z_k4 == 0);
    assert!(c_k33 && t_k33 == 0 && z_k33 == 6);
    assert!(c_pr3 && t_pr3 == 12 && z_pr3 == 0);
    let n_le6_checked = 3u64;
    seam.mix(
        0xE302,
        (g8_tr3 << 24) ^ (g8_pos_verts << 16) ^ (g8_zero_verts << 8) ^ n_le6_checked,
    );

    // E3-3 (ERR-SGI-06): Exact Theorem 3 acyclic M_red & Theorem 5 equimodular B
    let m_red = [[0i64, 1, 0], [0, 0, 1], [0, 0, 4]];
    let m_cyc = [[0i64, 1, 0], [0, 0, 1], [1, 0, 4]];
    let mred_cycles = count_directed_cycles_3x3(m_red);
    let mcyc_cycles = count_directed_cycles_3x3(m_cyc);
    assert_eq!(mred_cycles, 0);
    assert_eq!(mcyc_cycles, 1);
    let v0 = [1i64, 0, 0];
    let v4 = [1i64, 4, 16];
    let mut eig_ok = 0u64;
    let mut ok0 = true;
    let mut ok4 = true;
    for i in 0..3 {
        let mut s0 = 0i64;
        let mut s4 = 0i64;
        for j in 0..3 {
            s0 += m_red[i][j] * v0[j];
            s4 += m_red[i][j] * v4[j];
        }
        if s0 != 0 * v0[i] {
            ok0 = false;
        }
        if s4 != 4 * v4[i] {
            ok4 = false;
        }
    }
    if ok0 {
        eig_ok += 1;
    }
    if ok4 {
        eig_ok += 1;
    }
    let mb = [[0i64, 2, 0], [1, 0, 1], [0, 2, 4]];
    let b_eq = [[0i64, 2, 0], [1, 0, 1], [0, -2, 4]];
    let mut mb_ok = 1u64;
    for i in 0..3 {
        if b_eq[i][i] != mb[i][i] {
            mb_ok = 0;
        }
        let mut row_s = 0i64;
        for j in 0..3 {
            if b_eq[i][j].abs() != mb[i][j].abs() {
                mb_ok = 0;
            }
            row_s += b_eq[i][j];
        }
        if row_s != 2 {
            mb_ok = 0;
        }
    }
    assert_eq!((eig_ok, mb_ok), (2, 1));
    seam.mix(0xE303, (mred_cycles << 16) ^ (eig_ok << 8) ^ mb_ok);

    // E3-4 (ERR-SGI-07): 6-decade [-16, -10] vs 15-decade [-16, -1] B7 sweep consistency
    let (b7_6dec_fails, b7_cit_max_res) = b7_grid_sweep(10.0, 6.0, 10_000);
    let (b7_15dec_fails, b7_15_cit_res) = b7_grid_sweep(1.0, 15.0, 10_000);
    assert!(b7_6dec_fails > 5900 && b7_6dec_fails < 6200);
    assert!(b7_15dec_fails > 2200 && b7_15dec_fails < 2700);
    assert!(b7_cit_max_res < 1.0e-15 && b7_15_cit_res < 1.0e-15);
    seam.mix(0xE304, (6u64 << 32) ^ (b7_6dec_fails << 16) ^ b7_15dec_fails);

    // E3-5: Live paired positive/negative controls (RG-2 compliant: computed via live predicates)
    let controls = [
        (sym_disc < 0 && sym_min_int == 1, !(ret_disc < 0)),
        (g8_tr3 > 0 && g8_zero_verts == 5, !(g8_zero_verts == 0)),
        (mred_cycles == 0 && eig_ok == 2, !(mcyc_cycles == 0)),
        (b7_6dec_fails > 5900 && b7_cit_max_res < 1.0e-15, !(b7_15dec_fails > 5900)),
    ];
    let mut tp = 0u64;
    let mut tn = 0u64;
    let mut fp = 0u64;
    let mut fn_cnt = 0u64;
    for &(pos_ok, neg_rejected) in &controls {
        if pos_ok {
            tp += 1;
        } else {
            fn_cnt += 1;
        }
        if neg_rejected {
            tn += 1;
        } else {
            fp += 1;
        }
    }
    assert_eq!((tp, tn, fp, fn_cnt), (4, 4, 0, 0));
    seam.mix(0xE305, (tp << 24) ^ (tn << 16) ^ (fp << 8) ^ fn_cnt);

    Ed3Summary {
        ret_disc,
        sym_disc,
        sym_min_int,
        g8_tr3,
        g8_pos_verts,
        g8_zero_verts,
        n_le6_checked,
        mred_cycles,
        b7_6dec_fails,
        b7_15dec_fails,
        b7_cit_max_res,
        paired_tp: tp,
        paired_tn: tn,
        paired_fp: fp,
        paired_fn: fn_cnt,
        seam_xor: seam.xor_digest,
        seam_fnv: seam.fnv_digest,
    }
}
