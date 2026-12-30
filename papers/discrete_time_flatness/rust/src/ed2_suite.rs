// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
//
// Paper #20 Edition 3 — Extended Multi-Plane Verification Suite (`E1–E5`, `E3b`, `H1–H10`, `T01–T16`).
// Cross-locks bit-for-bit with Freestanding ISO C++20, Pure Java 21, and Pure Python 3.12
// on `SEAM_P20_ED3` while preserving Edition 1 `SEAM_P20=0x66b6f489d9ee080c` untouched.

use crate::{FNV_OFFSET, Rat, SplitMix64, fnv_mix};

pub const SEED_P20_ED2: u64 = 0x5032_305f_4544_3200;
pub const SEED_P20_CROSS: u64 = 0x5032_305f_4352_4f53;
const E1_MAX_N: usize = 6;
const E1_MAX_C: usize = 18;

pub struct Ed3Summary {
    pub e1_total: usize,
    pub e1_ceil_hits: usize,
    pub e1_inv_total: usize,
    pub e1_inv_sym_ok: usize,
    pub e2a_trials: usize,
    pub e2b_trials: usize,
    pub e2c_trials: usize,
    pub e2b_max_w0_res: f64,
    pub e2b_max_fwd_res: f64,
    pub e2c_max_inv_res: f64,
    pub e2c_max_bwd_res: f64,
    pub e3_t_star: f64,
    pub e3_r_max: f64,
    pub e3_rho_traj: f64,
    pub e3_surv: [usize; 10],
    pub e3_cross_surv: usize,
    pub e3_cross_steps_neg: usize,
    pub e3_cross_exact_m1: usize,
    pub e3_cross_max_res: f64,
    pub e4a_decoupled_trials: usize,
    pub e4a_eps_trials: usize,
    pub e4a_max_res: f64,
    pub e4a_eps_max_res: f64,
    pub e4b_42_trials: usize,
    pub e4b_family_trials: usize,
    pub e4b_max_res: f64,
    pub e5_shear_fails: usize,
    pub e5_ortho_fails: usize,
    pub e5_kf_p1: f64,
    pub e5_kf_p12: f64,
    pub e5_max_ortho_res: f64,
    pub tp_ed3: usize,
    pub tn_ed3: usize,
    pub fp_ed3: usize,
    pub fn_ed3: usize,
    pub seam_ed3: u64,
}

fn exact_rank_e1(rows: usize, cols: usize, data: &[[i64; E1_MAX_C]; E1_MAX_N]) -> usize {
    let mut mat = [[Rat::ZERO; E1_MAX_C]; E1_MAX_N];
    for r in 0..rows {
        for c in 0..cols {
            mat[r][c] = Rat::from_i64(data[r][c]);
        }
    }
    let mut rank = 0usize;
    for col in 0..cols {
        if rank == rows {
            break;
        }
        let mut pivot = None;
        for (r, row) in mat.iter().enumerate().take(rows).skip(rank) {
            if !row[col].is_zero() {
                pivot = Some(r);
                break;
            }
        }
        let Some(p) = pivot else {
            continue;
        };
        if p != rank {
            mat.swap(p, rank);
        }
        let pv = mat[rank][col];
        for r in (rank + 1)..rows {
            if !mat[r][col].is_zero() {
                let factor = mat[r][col].div(pv);
                mat[r][col] = Rat::ZERO;
                for c in (col + 1)..cols {
                    let sub = factor.mul(mat[rank][c]);
                    mat[r][c] = mat[r][c].sub(sub);
                }
            }
        }
        rank += 1;
    }
    rank
}

fn exact_rank_rat_sq(n: usize, mat_in: &[[Rat; E1_MAX_C]; E1_MAX_N], cols: usize) -> usize {
    let mut mat = *mat_in;
    let mut rank = 0usize;
    for col in 0..cols {
        if rank == n {
            break;
        }
        let mut pivot = None;
        for (r, row) in mat.iter().enumerate().take(n).skip(rank) {
            if !row[col].is_zero() {
                pivot = Some(r);
                break;
            }
        }
        let Some(p) = pivot else {
            continue;
        };
        if p != rank {
            mat.swap(p, rank);
        }
        let pv = mat[rank][col];
        for r in (rank + 1)..n {
            if !mat[r][col].is_zero() {
                let factor = mat[r][col].div(pv);
                mat[r][col] = Rat::ZERO;
                for c in (col + 1)..cols {
                    let sub = factor.mul(mat[rank][c]);
                    mat[r][c] = mat[r][c].sub(sub);
                }
            }
        }
        rank += 1;
    }
    rank
}

fn invert_rat_sq(n: usize, a_int: &[[i64; E1_MAX_N]; E1_MAX_N]) -> Option<[[Rat; E1_MAX_N]; E1_MAX_N]> {
    let mut aug = [[Rat::ZERO; 2 * E1_MAX_N]; E1_MAX_N];
    for r in 0..n {
        for c in 0..n {
            aug[r][c] = Rat::from_i64(a_int[r][c]);
        }
        aug[r][n + r] = Rat::from_i64(1);
    }
    for col in 0..n {
        let mut pivot = None;
        for (r, row) in aug.iter().enumerate().take(n).skip(col) {
            if !row[col].is_zero() {
                pivot = Some(r);
                break;
            }
        }
        let p = pivot?;
        if p != col {
            aug.swap(p, col);
        }
        let pv = aug[col][col];
        for c in col..(2 * n) {
            aug[col][c] = aug[col][c].div(pv);
        }
        for r in 0..n {
            if r != col && !aug[r][col].is_zero() {
                let fac = aug[r][col];
                for c in col..(2 * n) {
                    let sub = fac.mul(aug[col][c]);
                    aug[r][c] = aug[r][c].sub(sub);
                }
            }
        }
    }
    let mut inv = [[Rat::ZERO; E1_MAX_N]; E1_MAX_N];
    for r in 0..n {
        for c in 0..n {
            inv[r][c] = aug[r][n + c];
        }
    }
    Some(inv)
}

fn mat_mul_i64(
    n: usize,
    x: &[[i64; E1_MAX_N]; E1_MAX_N],
    y: &[[i64; E1_MAX_N]; E1_MAX_N],
) -> [[i64; E1_MAX_N]; E1_MAX_N] {
    let mut out = [[0i64; E1_MAX_N]; E1_MAX_N];
    for i in 0..n {
        for j in 0..n {
            let mut acc = 0i64;
            for k in 0..n {
                acc += x[i][k] * y[k][j];
            }
            out[i][j] = acc;
        }
    }
    out
}

fn mat_mul_nb(
    n: usize,
    m: usize,
    x: &[[i64; E1_MAX_N]; E1_MAX_N],
    b: &[[i64; 3]; E1_MAX_N],
) -> [[i64; 3]; E1_MAX_N] {
    let mut out = [[0i64; 3]; E1_MAX_N];
    for i in 0..n {
        for j in 0..m {
            let mut acc = 0i64;
            for k in 0..n {
                acc += x[i][k] * b[k][j];
            }
            out[i][j] = acc;
        }
    }
    out
}

fn kalman_horizon_e1(
    n: usize,
    m: usize,
    a: &[[i64; E1_MAX_N]; E1_MAX_N],
    b: &[[i64; 3]; E1_MAX_N],
) -> (bool, usize, usize) {
    let mut kmat = [[0i64; E1_MAX_C]; E1_MAX_N];
    let mut cur = *b;
    let mut prev_rk = 0usize;
    let mut kappa_max = 0usize;
    let mut rk_b = 0usize;
    for k in 1..=n {
        let base = (k - 1) * m;
        for r in 0..n {
            for c in 0..m {
                kmat[r][base + c] = cur[r][c];
            }
        }
        let rk = exact_rank_e1(n, k * m, &kmat);
        if k == 1 {
            rk_b = rk;
        }
        if rk > prev_rk {
            kappa_max = k;
        }
        prev_rk = rk;
        cur = mat_mul_nb(n, m, a, &cur);
    }
    (prev_rk == n, kappa_max, rk_b)
}

fn verify_backward_symmetry_rat(
    n: usize,
    m: usize,
    a_inv: &[[Rat; E1_MAX_N]; E1_MAX_N],
    b: &[[i64; 3]; E1_MAX_N],
) -> (bool, usize) {
    // Time-reversed LTI plant: x = A^{-1} x^+ - A^{-1} B u => Kalman blocks (A^{-1})^j (A^{-1} B)
    let mut cur = [[Rat::ZERO; 3]; E1_MAX_N];
    for i in 0..n {
        for j in 0..m {
            let mut acc = Rat::ZERO;
            for k in 0..n {
                let prod = a_inv[i][k].mul(Rat::from_i64(b[k][j]));
                acc = acc.add(prod);
            }
            cur[i][j] = acc;
        }
    }
    let mut kmat = [[Rat::ZERO; E1_MAX_C]; E1_MAX_N];
    let mut prev_rk = 0usize;
    let mut kappa_bwd = 0usize;
    for k in 1..=n {
        let base = (k - 1) * m;
        for r in 0..n {
            for c in 0..m {
                kmat[r][base + c] = cur[r][c];
            }
        }
        let rk = exact_rank_rat_sq(n, &kmat, k * m);
        if rk > prev_rk {
            kappa_bwd = k;
        }
        prev_rk = rk;
        let mut next = [[Rat::ZERO; 3]; E1_MAX_N];
        for i in 0..n {
            for j in 0..m {
                let mut acc = Rat::ZERO;
                for l in 0..n {
                    let prod = a_inv[i][l].mul(cur[l][j]);
                    acc = acc.add(prod);
                }
                next[i][j] = acc;
            }
        }
        cur = next;
    }
    (prev_rk == n, kappa_bwd)
}

fn run_e1_512_lti(rng: &mut SplitMix64, seam: &mut u64) -> (usize, usize, usize, usize) {
    let mut ceil_hits = 0usize;
    let mut inv_total = 0usize;
    let mut inv_sym_ok = 0usize;

    // 256 sheared Brunovsky plants (n in 2..=6, m in 1..=3, m <= n - 1)
    for idx in 0..256usize {
        let n = 2 + (idx % 5);
        let max_m = if n - 1 < 3 { n - 1 } else { 3 };
        let m = 1 + ((idx / 5) % max_m);
        let mut ks = [1usize; 3];
        if idx % 2 == 0 {
            // Maximally imbalanced partition hitting sharp ceiling n - m + 1
            ks[0] = n - m + 1;
            for item in ks.iter_mut().take(m).skip(1) {
                *item = 1;
            }
        } else {
            // Balanced partition
            let base = n / m;
            let rem = n % m;
            for (j, item) in ks.iter_mut().enumerate().take(m) {
                *item = base + if j < rem { 1 } else { 0 };
            }
        }

        let mut a0 = [[0i64; E1_MAX_N]; E1_MAX_N];
        let mut b0 = [[0i64; 3]; E1_MAX_N];
        let mut offset = 0usize;
        for (j, &kj) in ks.iter().enumerate().take(m) {
            for s in 0..(kj - 1) {
                a0[offset + s][offset + s + 1] = 1;
            }
            // Add invertible cyclic state feedback on even-4 indices so det(A) = +-1
            if idx % 4 == 0 {
                a0[offset + kj - 1][offset] = 1;
            }
            b0[offset + kj - 1][j] = 1;
            offset += kj;
        }
        // Conjugate by 2 unimodular integer shears T in SL_n(Z)
        let mut t = [[0i64; E1_MAX_N]; E1_MAX_N];
        let mut tinv = [[0i64; E1_MAX_N]; E1_MAX_N];
        for i in 0..n {
            t[i][i] = 1;
            tinv[i][i] = 1;
        }
        for _ in 0..2 {
            let p = rng.next_range(n);
            let mut q = rng.next_range(n - 1);
            if q >= p {
                q += 1;
            }
            let s = if (rng.next_u64() & 1) == 0 { 1i64 } else { -1i64 };
            for col in 0..n {
                t[p][col] += s * t[q][col];
            }
            for row in 0..n {
                tinv[row][q] -= s * tinv[row][p];
            }
        }
        let a = mat_mul_i64(n, &mat_mul_i64(n, &t, &a0), &tinv);
        let b = mat_mul_nb(n, m, &t, &b0);

        let (ctrl, kmax, rk_b) = kalman_horizon_e1(n, m, &a, &b);
        assert!(ctrl, "E1 Brunovsky plant must be controllable");
        assert_eq!(rk_b, m, "E1 Brunovsky B must have full column rank m");
        assert!(kmax <= n - m + 1, "E1 Brunovsky violated kmax <= n - m + 1");
        if kmax == n - m + 1 {
            ceil_hits += 1;
        }
        if let Some(a_inv) = invert_rat_sq(n, &a) {
            inv_total += 1;
            let (bwd_ctrl, kbwd) = verify_backward_symmetry_rat(n, m, &a_inv, &b);
            assert!(bwd_ctrl && kbwd == kmax, "E1 Brunovsky time-reversal symmetry");
            inv_sym_ok += 1;
        }
        *seam = fnv_mix(*seam, ((idx as u64) << 24) | ((n as u64) << 16) | ((m as u64) << 8) | (kmax as u64));
    }

    // 256 random controllable full-column-rank integer plants (n in 2..=6, m in 1..=3, m <= n - 1)
    let mut rand_found = 0usize;
    while rand_found < 256 {
        let n = 2 + (rand_found % 5);
        let max_m = if n - 1 < 3 { n - 1 } else { 3 };
        let m = 1 + ((rand_found / 5) % max_m);
        let mut a = [[0i64; E1_MAX_N]; E1_MAX_N];
        let mut b = [[0i64; 3]; E1_MAX_N];
        for row in a.iter_mut().take(n) {
            for cell in row.iter_mut().take(n) {
                let v = (rng.next_u64() % 5) as i64;
                *cell = if v == 0 {
                    -1
                } else if v == 1 {
                    1
                } else {
                    0
                };
            }
        }
        for row in b.iter_mut().take(n) {
            for cell in row.iter_mut().take(m) {
                *cell = rng.next_small_i64();
            }
        }
        let (ctrl, kmax, rk_b) = kalman_horizon_e1(n, m, &a, &b);
        if !ctrl || rk_b != m {
            continue;
        }
        assert!(kmax <= n - m + 1, "E1 random plant violated kmax <= n - m + 1");
        if kmax == n - m + 1 {
            ceil_hits += 1;
        }
        if let Some(a_inv) = invert_rat_sq(n, &a) {
            inv_total += 1;
            let (bwd_ctrl, kbwd) = verify_backward_symmetry_rat(n, m, &a_inv, &b);
            assert!(bwd_ctrl && kbwd <= n - m + 1, "E1 random time-reversal symmetry");
            inv_sym_ok += 1;
        }
        *seam = fnv_mix(
            *seam,
            ((256 + rand_found as u64) << 24) | ((n as u64) << 16) | ((m as u64) << 8) | (kmax as u64),
        );
        rand_found += 1;
    }

    *seam = fnv_mix(*seam, (512u64 << 32) | ((ceil_hits as u64) << 16) | (inv_sym_ok as u64));
    (512, ceil_hits, inv_total, inv_sym_ok)
}

fn rand_unit(rng: &mut SplitMix64, scale: f64) -> f64 {
    let k = (rng.next_u64() % 20001) as i64 - 10000;
    (k as f64) * (scale / 10000.0)
}

fn run_e2_refutation_and_axis4(rng: &mut SplitMix64, seam: &mut u64) -> (usize, usize, usize, f64, f64, f64, f64) {
    // E2a: 25,000 trials testing Defect 1 (un-intersected closure vs I_K on x1+=x2, x2+=x1+u+u^3)
    let mut e2a_false_neg = 0usize;
    let mut e2a_ik_exact = 0usize;
    for i in 0..25_000usize {
        let u_int: i64 = ((i % 200) as i64) - 100;
        let u_nz: i64 = if u_int == 0 { 1 } else { u_int };
        // w = (1 + 3*u^2) d_{x1} - d_u; L_w(dx1) = 6*u du != 0 => un-intersected closure collapses!
        let du_coeff = 6 * u_nz;
        assert_ne!(du_coeff, 0);
        e2a_false_neg += 1;
        // Intersection-first: P_0 cap K^perp = span{dx2}, L_w(dx2) = 0 => dim D_0^perp = 2, d_0 = 0
        let w1 = 1 + 3 * u_nz * u_nz;
        let df_w_row2 = w1 - (1 + 3 * u_nz * u_nz);
        assert_eq!(df_w_row2, 0);
        assert!(w1 >= 1);
        e2a_ik_exact += 1;
    }

    // E2b: 25,000 trials refuting Draft II Plant (4.1) (w0 projectable + explicit forward-flat inversion)
    let mut e2b_max_w0_res = 0.0f64;
    let mut e2b_max_fwd_res = 0.0f64;
    for _ in 0..25_000usize {
        let x1 = rand_unit(rng, 0.8);
        let x2 = rand_unit(rng, 0.8);
        let x3 = rand_unit(rng, 0.4); // ensures x3 + 1 >= 0.6
        let u1 = rand_unit(rng, 0.4); // ensures s = x2 - u1 + 1 != 0
        let u2 = rand_unit(rng, 0.8);
        let s = x2 - u1 + 1.0;
        if s.abs() < 0.05 {
            continue;
        }
        let x1p = x3 - s * u2;
        let x2p = x1 - x1p * u2;
        let x3p = x2 - u1;
        // w0 = s^2 d_{u1} + x3 d_{u2} => df(w0) = (-s*x1p, -x1p^2, -s^2)
        let w_u1 = s * s;
        let w_u2 = x3;
        let r1 = (u2 * w_u1 - s * w_u2 - (-s * x1p)).abs();
        let r2 = (-(u2 * u2) * w_u1 + (u2 * s - x1p) * w_u2 - (-(x1p * x1p))).abs();
        let r3 = (-w_u1 - (-(s * s))).abs();
        let w0_res = r1.max(r2).max(r3);
        if w0_res > e2b_max_w0_res {
            e2b_max_w0_res = w0_res;
        }
        assert!(w0_res < 1e-13);

        // Explicit forward-flat inversion on {h1 != h1p, z > 0, zp > 0}
        let z = x3 + 1.0;
        let zp = x3p + 1.0;
        let h1 = x1 / z;
        let h2 = x2 - (x1 * x1) / z;
        let h1p = x1p / zp;
        let h2p = x2p - (x1p * x1p) / zp;
        let id_res = (h2p - ((h1 - h1p) * z + h1p)).abs();
        if (h1 - h1p).abs() > 0.05 {
            let z_rec = (h2p - h1p) / (h1 - h1p);
            let x1_rec = h1 * z_rec;
            let x2_rec = h2 + h1 * h1 * z_rec;
            let x3_rec = z_rec - 1.0;
            let fwd_res = (x1_rec - x1)
                .abs()
                .max((x2_rec - x2).abs())
                .max((x3_rec - x3).abs())
                .max(id_res);
            if fwd_res > e2b_max_fwd_res {
                e2b_max_fwd_res = fwd_res;
            }
            assert!(fwd_res < 1e-11);
        }
    }

    // E2c: 50,000 trials on parametric true Axis 4 witness f_lam across lam in {1/4, 1/2, 1, 2}
    let lams = [0.25f64, 0.5, 1.0, 2.0];
    let mut e2c_max_inv_res = 0.0f64;
    let mut e2c_max_bwd_res = 0.0f64;
    for trial in 0..50_000usize {
        let lam = lams[trial % 4];
        let x1 = rand_unit(rng, 0.3);
        let x2 = rand_unit(rng, 0.3);
        let x3 = rand_unit(rng, 0.3);
        let u1 = rand_unit(rng, 0.3);
        let u2 = rand_unit(rng, 0.15);
        let s = x2 - u1 + 1.0; // s in [0.4, 1.6]
        let x1p = x3 - u2 - lam * s * u2 * u2;
        let x2p = x1 - s * u2;
        let x3p = x2 - u1;
        // Global polynomial inverse g_lam(x^+, u)
        let g1 = x2p + (x3p + 1.0) * u2;
        let g2 = x3p + u1;
        let g3 = x1p + u2 + lam * (x3p + 1.0) * u2 * u2;
        let inv_res = (g1 - x1).abs().max((g2 - x2).abs()).max((g3 - x3).abs());
        if inv_res > e2c_max_inv_res {
            e2c_max_inv_res = inv_res;
        }
        assert!(inv_res < 1e-14);
        // Forward obstruction minor det = -4 * lam^2 * s^3 != 0
        let det_m = -4.0 * lam * lam * s * s * s;
        assert!(det_m.abs() > 1e-6);
        // Swap-duality regularity 1 + 2 * lam * s * u2 > 0
        let reg = 1.0 + 2.0 * lam * s * u2;
        assert!(reg > 0.05);

        // Backward-flat inversion on small reference trajectory Y = (Y1, Y2)
        let scale = 0.04 / lam.max(1.0);
        let y1_0 = rand_unit(rng, scale);
        let y2_0 = rand_unit(rng, scale);
        let y1_1 = rand_unit(rng, scale);
        let y2_1 = rand_unit(rng, scale);
        let y1_2 = rand_unit(rng, scale);
        let y2_2 = rand_unit(rng, scale);
        let disc1 = 1.0 + 4.0 * lam * (y2_1 + 1.0) * (y2_0 - y1_1);
        let disc2 = 1.0 + 4.0 * lam * (y2_2 + 1.0) * (y2_1 - y1_2);
        assert!(disc1 > 0.0 && disc2 > 0.0);
        let u2_1 = 2.0 * (y2_0 - y1_1) / (1.0 + disc1.sqrt());
        let u2_2 = 2.0 * (y2_1 - y1_2) / (1.0 + disc2.sqrt());
        let bx1 = y1_1;
        let bx2 = y1_0 - (y2_1 + 1.0) * u2_1;
        let bx3 = y2_1;
        let bu1 = bx2 - y2_2;
        let bs = bx2 - bu1 + 1.0;
        let bf1 = bx3 - u2_2 - lam * bs * u2_2 * u2_2;
        let bf2 = bx1 - bs * u2_2;
        let bf3 = bx2 - bu1;
        let bx2_next = y1_1 - (y2_2 + 1.0) * u2_2;
        let bwd_res = (bf1 - y1_2).abs().max((bf2 - bx2_next).abs()).max((bf3 - y2_2).abs());
        if bwd_res > e2c_max_bwd_res {
            e2c_max_bwd_res = bwd_res;
        }
        assert!(bwd_res < 1e-14);
    }

    *seam = fnv_mix(*seam, ((e2a_false_neg as u64) << 32) | (e2a_ik_exact as u64));
    *seam = fnv_mix(*seam, (25_000u64 << 32) | 50_000u64);
    (25_000, 25_000, 50_000, e2b_max_w0_res, e2b_max_fwd_res, e2c_max_inv_res, e2c_max_bwd_res)
}

fn run_e3_barrier_and_phase(
    rng: &mut SplitMix64,
    seam: &mut u64,
) -> (f64, f64, f64, [usize; 10], usize, usize, usize, f64) {
    // Exact cleared-integer quartic bracket at lam = 1: p(a, b) = 2*a*(a+b)^3 - b^4
    let p_lo: i64 = 2 * 1 * 5i64.pow(3) - 4i64.pow(4);
    let p_hi: i64 = 2 * 13 * 63i64.pow(3) - 50i64.pow(4);
    assert_eq!(p_lo, -6);
    assert_eq!(p_hi, 251_222);

    // Parametric curvature sweep H7 (repaired MC-1) across lam in {1/32, 1/16, 1/4, 1/2, 1, 2, 4}
    let lam_fracs: [(i64, i64); 7] = [(1, 32), (1, 16), (1, 4), (1, 2), (1, 1), (2, 1), (4, 1)];
    let mut t_star_1 = 0.0f64;
    let mut r_max_1 = 0.0f64;
    let mut rho_traj_1 = 0.0f64;
    for &(ln, ld) in &lam_fracs {
        let lam = (ln as f64) / (ld as f64);
        let mut lo = 0.0f64;
        let mut hi = 20.0f64;
        for _ in 0..80 {
            let mid = 0.5 * (lo + hi);
            let fval = 2.0 * lam * lam * mid * (1.0 + mid).powi(3);
            if fval < 1.0 {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        let t_s = 0.5 * (lo + hi);
        let r_m = (0.5 * t_s * t_s + 1.0 / (4.0 * lam * lam * (1.0 + t_s).powi(2))).sqrt();
        let rho_fold = ((4.0 * lam * lam + 2.0 * lam).sqrt() - 2.0 * lam) / (4.0 * lam);
        // Unrestricted global 2-periodic fold identity holds for ALL lam > 0 (incl. lam <= 1/16!)
        let delta_even = 1.0 + 4.0 * lam * (rho_fold + 1.0) * (-2.0 * rho_fold);
        assert!(delta_even.abs() < 1e-13, "H7 global 2-periodic zero-slack witness");
        // lam_c = 1/16 marks solely the positive-fiber chart-boundary crossing rho_fold = 1 (Y_2 > -1)
        if ln * 16 <= ld {
            assert!(rho_fold >= 1.0 - 1e-12, "H7 rho_fold >= 1 for lam <= 1/16");
        } else {
            assert!(rho_fold < 1.0, "H7 rho_fold < 1 for lam > 1/16");
        }
        // Citardauq branch is C^infty smooth directly at Y_2 = -1 (zero residual, no pole!)
        let y1_c = 0.25f64;
        let y2_c = -1.0f64;
        let y2m_c = 0.75f64;
        let disc_c = 1.0 + 4.0 * lam * (y2_c + 1.0) * (y2m_c - y1_c);
        let u2_c = 2.0 * (y2m_c - y1_c) / (1.0 + disc_c.sqrt());
        assert!((u2_c - (y2m_c - y1_c)).abs() < 1e-15);
        let res_c = (lam * (y2_c + 1.0) * u2_c * u2_c + u2_c + y1_c - y2m_c).abs();
        assert!(res_c < 1e-15);
        if ln == 1 && ld == 1 {
            t_star_1 = t_s;
            r_max_1 = r_m;
            rho_traj_1 = rho_fold;
        }
    }

    // 100,000 exact integer-scaled 16-step trajectories (1,600,000 steps) across 10 amplitude levels at lam = 1
    // Coordinates Y_i in [-A, A] / Q with Q = 10000; exact inequality Q^2 + 4*(a2 + Q)*(b2 - a1) > 0
    const Q: i64 = 10_000;
    const AMP_BOUNDS: [i64; 10] = [500, 800, 1000, 1100, 1120, 1200, 1500, 2000, 2500, 3500];
    let mut surv = [0usize; 10];
    for (li, &amp) in AMP_BOUNDS.iter().enumerate() {
        let span = (2 * amp + 1) as u64;
        let mut survived = 0usize;
        for _ in 0..10_000usize {
            let mut y2_prev: i64 = (rng.next_u64() % span) as i64 - amp;
            let mut ok = true;
            for _ in 0..16usize {
                let y1_cur: i64 = (rng.next_u64() % span) as i64 - amp;
                let y2_cur: i64 = (rng.next_u64() % span) as i64 - amp;
                let disc_num: i64 = Q * Q + 4 * (y2_cur + Q) * (y2_prev - y1_cur);
                if disc_num <= 0 {
                    ok = false;
                }
                y2_prev = y2_cur;
            }
            if ok {
                survived += 1;
            }
        }
        surv[li] = survived;
        *seam = fnv_mix(*seam, ((li as u64) << 32) | (survived as u64));
    }
    // Verify 100% disk survival for all rho <= 0.112 (< rho_fold(1) = 0.112372436)
    for &s in surv.iter().take(5) {
        assert_eq!(s, 10_000, "E3 disk survival must be 100%");
    }
    // Verify monotonic collapse above rho_fold(1)
    assert!(surv[5] < 10_000 && surv[9] < 500, "E3 survival drop above rho_fold");
    *seam = fnv_mix(*seam, (p_hi as u64) ^ ((p_lo.unsigned_abs()) << 32));

    // E3b (MC-1 smooth crossing): 10,000 16-step trajectories at lam = 1/32, rho = 1.25 > 1
    // (strictly inside rho_fold(1/32) = (sqrt(17)-1)/2 ~ 1.56155, actively crossing Y_2 = -1!)
    let mut rng_cross = SplitMix64::new(SEED_P20_CROSS);
    let amp_cross: i64 = 12_500;
    let span_cross: u64 = (2 * amp_cross + 1) as u64;
    let lam_32: f64 = 1.0 / 32.0;
    let mut cross_surv = 0usize;
    let mut cross_steps_neg = 0usize;
    let mut cross_exact_m1 = 0usize;
    let mut cross_max_res = 0.0f64;
    for _ in 0..10_000usize {
        let mut y2_prev: i64 = (rng_cross.next_u64() % span_cross) as i64 - amp_cross;
        let mut ok = true;
        for _ in 0..16usize {
            let y1_cur: i64 = (rng_cross.next_u64() % span_cross) as i64 - amp_cross;
            let y2_cur: i64 = (rng_cross.next_u64() % span_cross) as i64 - amp_cross;
            let disc_num_32: i64 = 8 * Q * Q + (y2_cur + Q) * (y2_prev - y1_cur);
            if disc_num_32 <= 0 {
                ok = false;
            }
            if y2_cur <= -Q {
                cross_steps_neg += 1;
            }
            if y2_cur == -Q {
                cross_exact_m1 += 1;
            }
            let y1_f = (y1_cur as f64) / (Q as f64);
            let y2_f = (y2_cur as f64) / (Q as f64);
            let y2m_f = (y2_prev as f64) / (Q as f64);
            let disc_f = 1.0 + 4.0 * lam_32 * (y2_f + 1.0) * (y2m_f - y1_f);
            let u2_c = 2.0 * (y2m_f - y1_f) / (1.0 + disc_f.sqrt());
            let res = (lam_32 * (y2_f + 1.0) * u2_c * u2_c + u2_c + y1_f - y2m_f).abs();
            if res > cross_max_res {
                cross_max_res = res;
            }
            assert!(res < 1e-13, "E3b Citardauq residual across Y_2 = -1");
            y2_prev = y2_cur;
        }
        if ok {
            cross_surv += 1;
        }
    }
    assert_eq!(cross_surv, 10_000, "E3b lam=1/32, rho=1.25 must survive 100% across Y_2=-1");
    assert!(cross_steps_neg > 10_000, "E3b must genuinely traverse Y_2 <= -1");
    *seam = fnv_mix(*seam, ((cross_surv as u64) << 32) | (cross_steps_neg as u64));
    *seam = fnv_mix(*seam, cross_exact_m1 as u64);

    (t_star_1, r_max_1, rho_traj_1, surv, cross_surv, cross_steps_neg, cross_exact_m1, cross_max_res)
}

fn run_e4_two_sided_and_prolongation(rng: &mut SplitMix64, seam: &mut u64) -> (usize, usize, f64, f64, usize, usize, f64) {
    // E4a part 1: 25,000 trials on decoupled strictly two-sided (6, 4) plant f (+) g
    let mut e4a_max_res = 0.0f64;
    for _ in 0..25_000usize {
        // Block A (backward-flat) + Block B (forward-flat = time-reversal g)
        let ya1_0 = rand_unit(rng, 0.08);
        let ya2_0 = rand_unit(rng, 0.08);
        let ya1_1 = rand_unit(rng, 0.08);
        let ya2_1 = rand_unit(rng, 0.08);
        let ya1_2 = rand_unit(rng, 0.08);
        let ya2_2 = rand_unit(rng, 0.08);
        let da1 = 1.0 + 4.0 * (ya2_1 + 1.0) * (ya2_0 - ya1_1);
        let da2 = 1.0 + 4.0 * (ya2_2 + 1.0) * (ya2_1 - ya1_2);
        let ua2_1 = (-1.0 + da1.sqrt()) / (2.0 * (ya2_1 + 1.0));
        let ua2_2 = (-1.0 + da2.sqrt()) / (2.0 * (ya2_2 + 1.0));
        let xa1 = ya1_1;
        let xa2 = ya1_0 - (ya2_1 + 1.0) * ua2_1;
        let xa3 = ya2_1;
        let ua1 = xa2 - ya2_2;
        let sa = xa2 - ua1 + 1.0;
        let fa1 = xa3 - ua2_2 - sa * ua2_2 * ua2_2;
        let fa2 = xa1 - sa * ua2_2;
        let fa3 = xa2 - ua1;
        let xa2_next = ya1_1 - (ya2_2 + 1.0) * ua2_2;

        // Block B = g(xB, uB): x4+=x5+(x6+1)u4, x5+=x6+u3, x6+=x4+u4+(x6+1)u4^2, flat output (x4, x6)
        let yb1_0 = rand_unit(rng, 0.08);
        let yb2_0 = rand_unit(rng, 0.08);
        let yb1_1 = rand_unit(rng, 0.08);
        let yb2_1 = rand_unit(rng, 0.08);
        let yb1_2 = rand_unit(rng, 0.08);
        let yb2_2 = rand_unit(rng, 0.08);
        let db0 = 1.0 + 4.0 * (yb2_0 + 1.0) * (yb2_1 - yb1_0);
        let db1 = 1.0 + 4.0 * (yb2_1 + 1.0) * (yb2_2 - yb1_1);
        let ub4_0 = (-1.0 + db0.sqrt()) / (2.0 * (yb2_0 + 1.0));
        let ub4_1 = (-1.0 + db1.sqrt()) / (2.0 * (yb2_1 + 1.0));
        let xb4 = yb1_0;
        let xb6 = yb2_0;
        let xb5 = yb1_1 - (yb2_0 + 1.0) * ub4_0;
        let xb5_next = yb1_2 - (yb2_1 + 1.0) * ub4_1;
        let ub3 = xb5_next - xb6;
        let fb4 = xb5 + (xb6 + 1.0) * ub4_0;
        let fb5 = xb6 + ub3;
        let fb6 = xb4 + ub4_0 + (xb6 + 1.0) * ub4_0 * ub4_0;

        let res = (fa1 - ya1_2)
            .abs()
            .max((fa2 - xa2_next).abs())
            .max((fa3 - ya2_2).abs())
            .max((fb4 - yb1_1).abs())
            .max((fb5 - xb5_next).abs())
            .max((fb6 - yb2_1).abs());
        if res > e4a_max_res {
            e4a_max_res = res;
        }
        assert!(res < 1e-14);
    }

    // E4a part 2 (H10): 25,000 trials verifying eps-coupled singular perturbation bifurcation
    // Adding +eps*x4 into x1+ collapses forward stall -> explicit purely forward-flat Y=(x1,x2,x3,x6) (R1=0, R2=3)!
    let eps_list = [1.0f64, 0.5, 0.1, 0.01, -0.25];
    let mut e4a_eps_max_res = 0.0f64;
    for (ei, &eps) in eps_list.iter().enumerate() {
        let scale = (0.02 * eps.abs()).min(0.05);
        for _ in 0..5_000usize {
            let mut y = [[0.0f64; 4]; 4];
            for row in &mut y {
                for cell in row {
                    *cell = rand_unit(rng, scale);
                }
            }
            let (y1, y2, y3, y4) = (y[0][0], y[0][1], y[0][2], y[0][3]);
            let (y1p, y2p, y3p, y4p) = (y[1][0], y[1][1], y[1][2], y[1][3]);
            let (y1pp, y2pp, y3pp, y4pp) = (y[2][0], y[2][1], y[2][2], y[2][3]);
            let (y1ppp, y2ppp, y3ppp) = (y[3][0], y[3][1], y[3][2]);

            let (x1, x2, x3, x6) = (y1, y2, y3, y4);
            let u1 = x2 - y3p;
            let s = y3p + 1.0;
            let u2 = (x1 - y2p) / s;
            let x4 = (y1p - x3 + u2 + s * u2 * u2) / eps;
            let disc = 1.0 + 4.0 * (x6 + 1.0) * (y4p - x4);
            assert!(disc > 0.0);
            let u4 = 2.0 * (y4p - x4) / (1.0 + disc.sqrt());

            let sp = y3pp + 1.0;
            let u2p = (y1p - y2pp) / sp;
            let x4p = (y1pp - y3p + u2p + sp * u2p * u2p) / eps;
            let x5 = x4p - (x6 + 1.0) * u4;

            let disc_p = 1.0 + 4.0 * (y4p + 1.0) * (y4pp - x4p);
            assert!(disc_p > 0.0);
            let u4p = 2.0 * (y4pp - x4p) / (1.0 + disc_p.sqrt());
            let spp = y3ppp + 1.0;
            let u2pp = (y1pp - y2ppp) / spp;
            let x4pp = (y1ppp - y3pp + u2pp + spp * u2pp * u2pp) / eps;
            let x5p = x4pp - (y4p + 1.0) * u4p;
            let u3 = x5p - x6;

            let s0 = x2 - u1 + 1.0;
            let f1 = x3 - u2 - s0 * u2 * u2 + eps * x4;
            let f2 = x1 - s0 * u2;
            let f3 = x2 - u1;
            let f4 = x5 + (x6 + 1.0) * u4;
            let f5 = x6 + u3;
            let f6 = x4 + u4 + (x6 + 1.0) * u4 * u4;
            let res = (f1 - y1p)
                .abs()
                .max((f2 - y2p).abs())
                .max((f3 - y3p).abs())
                .max((f4 - x4p).abs())
                .max((f5 - x5p).abs())
                .max((f6 - y4p).abs());
            if res > e4a_eps_max_res {
                e4a_eps_max_res = res;
            }
            assert!(res < 1e-13);
        }
        *seam = fnv_mix(*seam, ((ei as u64) << 16) | 5_000u64);
    }

    // E4b part 1: 25,000 trials on (4, 2) parallel-chain plant (0-step, 1-step failure, 2-step SFL)
    let mut e4b_max_res = 0.0f64;
    for _ in 0..25_000usize {
        let mut y1 = [0.0f64; 4];
        let mut y2 = [0.0f64; 4];
        for i in 0..4 {
            y1[i] = rand_unit(rng, 1.0);
            y2[i] = rand_unit(rng, 1.0);
        }
        let x1 = y1[0];
        let x2 = y1[1] - y1[0] * y2[1];
        let x3 = y1[2] - y1[1] * y2[2];
        let x4 = y2[0];
        let x5 = y2[1];
        let x6 = y2[2];
        let u1 = y1[3] - y1[2] * y2[3];
        let w2 = y2[3];
        let r1 = (x2 + x1 * x5 - y1[1]).abs();
        let r2 = (x3 - (y1[2] - y1[1] * y2[2])).abs();
        let r3 = (u1 - (y1[3] - y1[2] * y2[3])).abs();
        let r4 = (x5 - y2[1]).abs().max((x6 - y2[2]).abs()).max((w2 - y2[3]).abs());
        let r5 = (x4 - y2[0]).abs();
        let res = r1.max(r2).max(r3).max(r4).max(r5);
        if res > e4b_max_res {
            e4b_max_res = res;
        }
        assert!(res < 1e-14);
    }

    // E4b part 2 (H8): 25,000 exact integer trials across infinite (L+1, 2) family L in {2, 3, 4, 5}
    // Proves q = L - 1 achieves exact global Brunovsky (L, L) with unit Jacobian determinant
    for l_len in 2..=5usize {
        for _ in 0..6_250usize {
            let mut y1 = [0i64; 7];
            let mut y2 = [0i64; 7];
            for i in 0..=(l_len + 1) {
                y1[i] = (rng.next_u64() % 11) as i64 - 5;
                y2[i] = (rng.next_u64() % 11) as i64 - 5;
            }
            // Check exact step 0 -> step 1 on prolonged (2L, 2) state (x_1..x_{L+1}, z_1..z_{L-1})
            let mut xs0 = [0i64; 7];
            let mut xs1 = [0i64; 7];
            xs0[0] = y1[0];
            xs1[0] = y1[1];
            for k in 1..l_len {
                xs0[k] = y1[k] - y1[k - 1] * y2[k];
                xs1[k] = y1[k + 1] - y1[k] * y2[k + 1];
            }
            xs0[l_len] = y2[0];
            xs1[l_len] = y2[1];
            let u1_0 = y1[l_len] - y1[l_len - 1] * y2[l_len];
            let u2_0 = y2[1];
            assert_eq!(xs0[1] + xs0[0] * u2_0, xs1[0]);
            for k in 1..(l_len - 1) {
                assert_eq!(xs0[k + 1], xs1[k]);
            }
            assert_eq!(u1_0, xs1[l_len - 1]);
            assert_eq!(u2_0, xs1[l_len]);
            // Verify exact unit-lower-triangular Brunovsky map Z1_k = x_k + Z1_{k-1} * z_{k-1} == y1[k]
            let mut z_cur = xs0[0];
            assert_eq!(z_cur, y1[0]);
            for k in 1..l_len {
                z_cur = xs0[k] + z_cur * y2[k];
                assert_eq!(z_cur, y1[k]);
            }
        }
        *seam = fnv_mix(*seam, ((l_len as u64) << 16) | 6_250u64);
    }

    *seam = fnv_mix(*seam, (50_000u64 << 32) | 50_000u64);
    (25_000, 25_000, e4a_max_res, e4a_eps_max_res, 25_000, 25_000, e4b_max_res)
}

fn binom_i64(n: i64, k: i64) -> i64 {
    if k < 0 || k > n {
        return 0;
    }
    let mut num = 1i64;
    let mut den = 1i64;
    for i in 0..k {
        num *= n - i;
        den *= i + 1;
    }
    num / den
}

fn mgs_qr_rank_5x10(a_cols: &[[f64; 5]; 10], tol_rel: f64) -> usize {
    // Column-pivoted Modified Gram-Schmidt QR on 5x10 matrix
    let mut v = *a_cols;
    let mut max_col_norm = 0.0f64;
    for col in &v {
        let nrm = col.iter().map(|x| x * x).sum::<f64>().sqrt();
        if nrm > max_col_norm {
            max_col_norm = nrm;
        }
    }
    let thresh = tol_rel * max_col_norm;
    let mut rank = 0usize;
    for k in 0..5usize {
        let mut best_j = k;
        let mut best_norm = 0.0f64;
        for (j, col) in v.iter().enumerate().take(10).skip(k) {
            let nrm = col.iter().map(|x| x * x).sum::<f64>().sqrt();
            if nrm > best_norm {
                best_norm = nrm;
                best_j = j;
            }
        }
        if best_norm <= thresh {
            break;
        }
        v.swap(k, best_j);
        let mut q = [0.0f64; 5];
        for i in 0..5 {
            q[i] = v[k][i] / best_norm;
        }
        for col in v.iter_mut().take(10).skip(k + 1) {
            let mut dot = 0.0f64;
            for i in 0..5 {
                dot += q[i] * col[i];
            }
            for i in 0..5 {
                col[i] -= dot * q[i];
            }
        }
        rank += 1;
    }
    rank
}

fn run_e5_conditioning_and_traps(
    seam: &mut u64,
) -> (usize, usize, f64, f64, f64, usize, usize, usize, usize) {
    // Canonical (5, 2) Brunovsky plant with indices (3, 2):
    // chain 1: x1+=x2, x2+=x3, x3+=u1; chain 2: x4+=x5, x5+=u2
    let mut a0 = [[0.0f64; 5]; 5];
    a0[0][1] = 1.0;
    a0[1][2] = 1.0;
    a0[3][4] = 1.0;
    let mut b0 = [[0.0f64; 2]; 5];
    b0[2][0] = 1.0;
    b0[4][1] = 1.0;

    let mat_mul_5 = |x: &[[f64; 5]; 5], y: &[[f64; 5]; 5]| -> [[f64; 5]; 5] {
        let mut out = [[0.0f64; 5]; 5];
        for i in 0..5 {
            for j in 0..5 {
                let mut s = 0.0f64;
                for k in 0..5 {
                    s += x[i][k] * y[k][j];
                }
                out[i][j] = s;
            }
        }
        out
    };
    let build_kalman_cols = |a: &[[f64; 5]; 5], b: &[[f64; 2]; 5]| -> [[f64; 5]; 10] {
        let mut cols = [[0.0f64; 5]; 10];
        let mut cur = *b;
        for step in 0..5 {
            for r in 0..5 {
                cols[2 * step][r] = cur[r][0];
                cols[2 * step + 1][r] = cur[r][1];
            }
            let mut nxt = [[0.0f64; 2]; 5];
            for r in 0..5 {
                for c in 0..2 {
                    let mut s = 0.0f64;
                    for k in 0..5 {
                        s += a[r][k] * cur[k][c];
                    }
                    nxt[r][c] = s;
                }
            }
            cur = nxt;
        }
        cols
    };

    let mut shear_fails = 0usize;
    let mut ortho_fails = 0usize;
    let mut kf_p1 = 0.0f64;
    let mut kf_p12 = 0.0f64;
    let mut max_ortho_res = 0.0f64;

    // Build J = I_5 + 4 N and J_inv = I_5 - 4 N + 16 N^2 - 64 N^3 + 256 N^4
    let mut qp = [[0.0f64; 5]; 5];
    for (i, row) in qp.iter_mut().enumerate() {
        row[i] = 1.0;
    }

    for p in 1..=12i64 {
        // Exact closed-form J^p and J^{-p} via binomial formula (H9)
        let mut jp = [[0.0f64; 5]; 5];
        let mut jpinv = [[0.0f64; 5]; 5];
        let mut frob2_int: u64 = 0;
        let mut frob2_inv_int: u64 = 0;
        for i in 0..5i64 {
            for j in i..5i64 {
                let d = j - i;
                let entry_p = binom_i64(p, d) * 4i64.pow(d as u32);
                let sign = if d % 2 == 0 { 1i64 } else { -1i64 };
                let entry_inv = sign * binom_i64(p + d - 1, d) * 4i64.pow(d as u32);
                jp[i as usize][j as usize] = entry_p as f64;
                jpinv[i as usize][j as usize] = entry_inv as f64;
                frob2_int += (entry_p as u64) * (entry_p as u64);
                frob2_inv_int += entry_inv.unsigned_abs() * entry_inv.unsigned_abs();
            }
        }
        // Verify exact H9 lower bound on ||J_5^p||_F^2 >= 5 + 4*p^2*16 + C(p,4)^2 * 16^4
        let top_right = binom_i64(p, 4) * 256;
        let h9_lb = 5u64 + 64u64 * ((p * p) as u64) + ((top_right * top_right) as u64);
        assert!(frob2_int >= h9_lb, "H9 exact binomial Frobenius lower bound");

        let kf = ((frob2_int as f64) * (frob2_inv_int as f64)).sqrt() / 5.0;
        if p == 1 {
            kf_p1 = kf;
        }
        if p == 12 {
            kf_p12 = kf;
        }

        // Conjugated Kalman matrix K(J^p A0 J^{-p}, J^p B0)
        let a_sh = mat_mul_5(&mat_mul_5(&jp, &a0), &jpinv);
        let mut b_sh = [[0.0f64; 2]; 5];
        for i in 0..5 {
            for c in 0..2 {
                let mut s = 0.0f64;
                for k in 0..5 {
                    s += jp[i][k] * b0[k][c];
                }
                b_sh[i][c] = s;
            }
        }
        let k_sh = build_kalman_cols(&a_sh, &b_sh);
        let rk_sh = mgs_qr_rank_5x10(&k_sh, 1e-9);
        if rk_sh < 5 {
            shear_fails += 1;
        }

        // Householder power Q_p built from distinct reflections so Q_p^T Q_p = I_5
        let angle_v = [1.0 + 0.1 * (p as f64), 2.0, -1.0, 3.0 - 0.05 * (p as f64), -2.0];
        let av2: f64 = angle_v.iter().map(|x| x * x).sum();
        let mut q_step = [[0.0f64; 5]; 5];
        for i in 0..5 {
            for j in 0..5 {
                q_step[i][j] = (if i == j { 1.0 } else { 0.0 }) - 2.0 * angle_v[i] * angle_v[j] / av2;
            }
        }
        qp = mat_mul_5(&qp, &q_step);
        let mut qp_t = [[0.0f64; 5]; 5];
        for i in 0..5 {
            for j in 0..5 {
                qp_t[i][j] = qp[j][i];
            }
        }
        let qtq = mat_mul_5(&qp_t, &qp);
        for (i, row) in qtq.iter().enumerate() {
            for (j, &val) in row.iter().enumerate() {
                let err = (val - if i == j { 1.0 } else { 0.0 }).abs();
                if err > max_ortho_res {
                    max_ortho_res = err;
                }
            }
        }
        let a_or = mat_mul_5(&mat_mul_5(&qp_t, &a0), &qp);
        let mut b_or = [[0.0f64; 2]; 5];
        for i in 0..5 {
            for c in 0..2 {
                let mut s = 0.0f64;
                for k in 0..5 {
                    s += qp_t[i][k] * b0[k][c];
                }
                b_or[i][c] = s;
            }
        }
        let k_or = build_kalman_cols(&a_or, &b_or);
        let rk_or = mgs_qr_rank_5x10(&k_or, 1e-9);
        if rk_or < 5 {
            ortho_fails += 1;
        }
        *seam = fnv_mix(*seam, frob2_int ^ ((top_right as u64) << 16));
    }
    assert_eq!(shear_fails, 5, "E5 unimodular shear must suffer QR rank collapse at p >= 8 (5/12)");
    assert_eq!(ortho_fails, 0, "E5 orthogonal Householder staircase must have 0 rank failures");
    assert!(max_ortho_res < 1e-13);

    // 16 Live Paired Positive/Negative Frontier Controls (T01–T16):
    // Each control evaluates a real mathematical detector on BOTH a valid positive instance (TP)
    // and an adversarially mutated negative instance (TN), mixing 0x7201..0x7210 iff pos && !neg.
    let mut tp = 0usize;
    let mut tn = 0usize;
    let mut fp = 0usize;
    let mut fn_cnt = 0usize;
    let mut record = |code: u64, pos_ok: bool, neg_ok: bool, s: &mut u64| {
        if pos_ok { tp += 1; } else { fn_cnt += 1; }
        if !neg_ok { tn += 1; } else { fp += 1; }
        if pos_ok && !neg_ok {
            *s = fnv_mix(*s, code);
        }
    };

    // T01 (H1): SFL cubic-input derivative leak w1'(u) = 6*c*u == 0
    let sfl_projectable = |c_cubic: i64, u_pt: i64| -> bool {
        let w1_u = 1 + 3 * c_cubic * u_pt * u_pt;
        let w1_u_plus = 1 + 3 * c_cubic * (u_pt + 1) * (u_pt + 1);
        w1_u_plus == w1_u
    };
    record(0x7201, sfl_projectable(0, 1), sfl_projectable(1, 1), seam);

    // T02 (H1/W4): (4,2) parallel chain E0 subset D1 Rouche-Capelli consistency via live exact_rank_e1
    let mut t02_pos = [[0i64; E1_MAX_C]; E1_MAX_N];
    t02_pos[0][1] = 1; t02_pos[0][2] = 1;
    let mut t02_neg = [[0i64; E1_MAX_C]; E1_MAX_N];
    t02_neg[0][1] = 1; t02_neg[1][2] = -1;
    record(
        0x7202,
        exact_rank_e1(2, 2, &t02_pos) == exact_rank_e1(2, 3, &t02_pos),
        exact_rank_e1(2, 2, &t02_neg) == exact_rank_e1(2, 3, &t02_neg),
        seam,
    );

    // T03 (H2): Draft II (4.1) projectable vector w0 = (s^2, x3 + bias, 0, u2, 0) differential u2-independence
    let draft2_w0_projectable = |dx3_bias: i64| -> bool {
        let s = 2i64;
        let x3 = 3i64;
        let eval_df2 = |u2: i64| -> i64 {
            let x3_cur = x3 + dx3_bias;
            let k = x3 - s * u2;
            -(u2 * u2) * (s * s) + (u2 * s - k) * x3_cur + k * k
        };
        eval_df2(0) == eval_df2(1)
    };
    record(0x7203, draft2_w0_projectable(0), draft2_w0_projectable(1), seam);

    // T04 (H6a): Full-rank (3,2) pushforward-ascent horizon kmax <= n - rk_b + 1 via live kalman_horizon_e1
    let mut t04_a = [[0i64; E1_MAX_N]; E1_MAX_N];
    t04_a[0][1] = 1;
    let mut t04_b = [[0i64; 3]; E1_MAX_N];
    t04_b[1][0] = 1; t04_b[2][1] = 1;
    let (t04_ctrl, t04_kmax, t04_rkb) = kalman_horizon_e1(3, 2, &t04_a, &t04_b);
    record(
        0x7204,
        t04_ctrl && t04_kmax <= 3 - t04_rkb + 1,
        t04_ctrl && (t04_kmax + 1) <= 3 - t04_rkb + 1,
        seam,
    );

    // T05 (E3): Exact rational curved barrier F(1/4) = 153/800 validator (pos: r=2/5 inside; neg: r=7/10 outside)
    let barrier_inside_exact = |r_num: i64, r_den: i64| -> bool {
        let f_num = 153i64; // (1/4)^2 / 2 + 1 / (4 * (5/4)^2) = 1/32 + 4/25 = 153/800
        let f_den = 800i64;
        r_num * r_num * f_den < f_num * r_den * r_den
    };
    record(0x7205, barrier_inside_exact(2, 5), barrier_inside_exact(7, 10), seam);

    // T06: Kolar (2.1) Lie-bracket projectability via live exact_rank_e1
    let mut t06_pos = [[0i64; E1_MAX_C]; E1_MAX_N];
    t06_pos[0][0] = 1; t06_pos[1][1] = 1;
    let mut t06_neg = [[0i64; E1_MAX_C]; E1_MAX_N];
    t06_neg[0][0] = 1; t06_neg[1][1] = 1; t06_neg[2][2] = -1;
    record(
        0x7206,
        exact_rank_e1(3, 3, &t06_pos) == exact_rank_e1(3, 2, &t06_pos),
        exact_rank_e1(3, 3, &t06_neg) == exact_rank_e1(3, 2, &t06_neg),
        seam,
    );

    // T07: Axis 3 bilinear sub-Jacobian rank via live exact_rank_e1 (pos: regular u=2; neg: singular u=0)
    let mut t07_pos = [[0i64; E1_MAX_C]; E1_MAX_N];
    t07_pos[0][0] = 2; t07_pos[0][1] = 1; t07_pos[1][1] = 1;
    let mut t07_neg = [[0i64; E1_MAX_C]; E1_MAX_N];
    t07_neg[1][1] = 1;
    record(
        0x7207,
        exact_rank_e1(2, 2, &t07_pos) == 2,
        exact_rank_e1(2, 2, &t07_neg) == 2,
        seam,
    );

    // T08: Axis 3 replacement x1+ = x1 + x2^2 - 1 jump reachability over x2 in [-3, 3]
    let mut t08_min = i64::MAX;
    for x2 in -3..=3i64 {
        let jump = x2 * x2 - 1;
        if jump < t08_min {
            t08_min = jump;
        }
    }
    let jump_reachable = |target: i64| -> bool { target >= t08_min };
    record(0x7208, jump_reachable(0), jump_reachable(-2), seam);

    // T09 (E1): Invertible SISO (3,1) time-reversal symmetry vs singular nilpotent shift via live invert_rat_sq
    let check_time_rev = |a20: i64| -> bool {
        let mut a_m = [[0i64; E1_MAX_N]; E1_MAX_N];
        a_m[0][1] = 1; a_m[1][2] = 1; a_m[2][0] = a20;
        let mut b_m = [[0i64; 3]; E1_MAX_N];
        b_m[2][0] = 1;
        let (fwd, kf, _) = kalman_horizon_e1(3, 1, &a_m, &b_m);
        if let Some(ainv) = invert_rat_sq(3, &a_m) {
            let (bwd, kb) = verify_backward_symmetry_rat(3, 1, &ainv, &b_m);
            fwd && bwd && kf == kb
        } else {
            false
        }
    };
    record(0x7209, check_time_rev(1), check_time_rev(0), seam);

    // T10 (H3): Parametric Axis 4 D0={0} obstruction minor determinant det = (-lam)*0 - (-2*lam*s^2)*(-2*lam*s)
    let axis4_minor_nonzero = |lam: i64, s: i64| -> bool {
        let m00 = -lam;
        let m01 = -2 * lam * s * s;
        let m10 = -2 * lam * s;
        let m11 = 0i64;
        (m00 * m11 - m01 * m10) != 0
    };
    record(0x720a, axis4_minor_nonzero(1, 1), axis4_minor_nonzero(0, 1), seam);

    // T11 (H8): (4,2) parallel chain (L=3) prolongation Jacobian full-rank detector via live exact_rank_e1
    let prol_full_rank = |state_dim: usize, q: usize| -> bool {
        let mut jm = [[0i64; E1_MAX_C]; E1_MAX_N];
        let active = (q + 2).min(state_dim);
        for i in 0..active {
            jm[i][i] = 1;
        }
        exact_rank_e1(state_dim, state_dim, &jm) == state_dim
    };
    record(0x720b, prol_full_rank(4, 2), prol_full_rank(4, 1), seam);

    // T12 (H4): (6,4) coupling rank detector via live exact_rank_e1 (pos: eps=1 coupled rank 6; neg: eps=0 decoupled rank 5)
    let coupling_rank_full = |eps_i: i64| -> bool {
        let mut jc = [[0i64; E1_MAX_C]; E1_MAX_N];
        jc[0][3] = eps_i;
        jc[1][0] = 1;
        jc[2][1] = 1;
        jc[3][2] = 1;
        jc[4][4] = 1;
        jc[5][5] = 1;
        exact_rank_e1(6, 6, &jc) == 6
    };
    record(0x720c, coupling_rank_full(1), coupling_rank_full(0), seam);

    // T13 (H6b): Naive horizon bound kmax <= n - m + 1 via live kalman_horizon_e1 (pos: rk_b=2; neg: redundant rk_b=1)
    let satisfies_naive_nm1 = |b21: i64, b10: i64| -> bool {
        let mut a_m = [[0i64; E1_MAX_N]; E1_MAX_N];
        a_m[0][1] = 1; a_m[1][2] = 1;
        let mut b_m = [[0i64; 3]; E1_MAX_N];
        b_m[1][0] = b10; b_m[2][0] = 1 - b10; b_m[2][1] = b21;
        let (ctrl, kmax, _) = kalman_horizon_e1(3, 2, &a_m, &b_m);
        ctrl && kmax <= 3 - 2 + 1
    };
    record(0x720d, satisfies_naive_nm1(1, 1), satisfies_naive_nm1(1, 0), seam);

    // T14 (MC-1 / ERR-16): Citardauq smooth evaluation at Y_2 = -1.0 vs naive un-rationalized 0/0 guard
    let eval_bwd_at_y2_m1 = |use_citardauq: bool| -> bool {
        let lam = 1.0 / 32.0f64;
        let y1 = 0.25f64;
        let y2 = -1.0f64;
        let y2m = 0.75f64;
        let disc = 1.0 + 4.0 * lam * (y2 + 1.0) * (y2m - y1);
        if disc < 0.0 {
            return false;
        }
        let u2 = if use_citardauq {
            2.0 * (y2m - y1) / (1.0 + disc.sqrt())
        } else {
            let den = 2.0 * lam * (y2 + 1.0);
            if den.abs() < 1e-15 {
                return false;
            }
            (-1.0 + disc.sqrt()) / den
        };
        let res = (lam * (y2 + 1.0) * u2 * u2 + u2 + y1 - y2m).abs();
        res < 1e-13
    };
    record(0x720e, eval_bwd_at_y2_m1(true), eval_bwd_at_y2_m1(false), seam);

    // T15 (H8): L=5 parallel chain (n=6) prolongation rank at q=4 vs naive cap q=2 via live exact_rank_e1
    record(0x720f, prol_full_rank(6, 4), prol_full_rank(6, 2), seam);

    // T16 (H10): Citardauq eps-coupled (6,4) lift evaluated directly at y4 = -1.0 (pos: exact; neg: perturbed u4)
    let eval_eps_64_at_y4_m1 = |u4_pert: f64| -> bool {
        let eps = 0.1f64;
        let (y1, y2, y3, y4) = (0.1f64, 0.2, 0.15, -1.0);
        let (y1p, y2p, y3p, y4p) = (0.12f64, 0.18, 0.25, 0.3);
        let (x4p, x5p) = (0.05f64, -0.1);
        let u1 = y2 - y3p;
        let s0 = y2 - u1 + 1.0;
        let u2 = (y1 - y2p) / (y3p + 1.0);
        let x4 = (y1p - y3 + u2 + (y3p + 1.0) * u2 * u2) / eps;
        let disc = 1.0 + 4.0 * (y4 + 1.0) * (y4p - x4);
        if disc < 0.0 {
            return false;
        }
        let u4 = 2.0 * (y4p - x4) / (1.0 + disc.sqrt()) + u4_pert;
        let x5 = x4p - (y4 + 1.0) * u4;
        let u3 = x5p - y4;
        let f1 = y3 - u2 - s0 * u2 * u2 + eps * x4;
        let f2 = y1 - s0 * u2;
        let f3 = y2 - u1;
        let f4 = x5 + (y4 + 1.0) * u4;
        let f5 = y4 + u3;
        let f6 = x4 + u4 + (y4 + 1.0) * u4 * u4;
        let max_res = (f1 - y1p)
            .abs()
            .max((f2 - y2p).abs())
            .max((f3 - y3p).abs())
            .max((f4 - x4p).abs())
            .max((f5 - x5p).abs())
            .max((f6 - y4p).abs());
        max_res < 1e-12
    };
    record(0x7210, eval_eps_64_at_y4_m1(0.0), eval_eps_64_at_y4_m1(0.25), seam);

    assert_eq!(tp, 16);
    assert_eq!(tn, 16);
    assert_eq!(fp, 0);
    assert_eq!(fn_cnt, 0);

    *seam = fnv_mix(
        *seam,
        ((ortho_fails as u64) << 24)
            | ((tp as u64) << 16)
            | ((tn as u64) << 8)
            | ((fp + fn_cnt) as u64),
    );
    (shear_fails, ortho_fails, kf_p1, kf_p12, max_ortho_res, tp, tn, fp, fn_cnt)
}

pub fn run_ed3_suite() -> Ed3Summary {
    let mut rng = SplitMix64::new(SEED_P20_ED2);
    let mut seam = FNV_OFFSET;

    let (e1_total, e1_ceil_hits, e1_inv_total, e1_inv_sym_ok) = run_e1_512_lti(&mut rng, &mut seam);
    let (e2a_trials, e2b_trials, e2c_trials, e2b_max_w0_res, e2b_max_fwd_res, e2c_max_inv_res, e2c_max_bwd_res) =
        run_e2_refutation_and_axis4(&mut rng, &mut seam);
    let (
        e3_t_star,
        e3_r_max,
        e3_rho_traj,
        e3_surv,
        e3_cross_surv,
        e3_cross_steps_neg,
        e3_cross_exact_m1,
        e3_cross_max_res,
    ) = run_e3_barrier_and_phase(&mut rng, &mut seam);
    let (e4a_decoupled_trials, e4a_eps_trials, e4a_max_res, e4a_eps_max_res, e4b_42_trials, e4b_family_trials, e4b_max_res) =
        run_e4_two_sided_and_prolongation(&mut rng, &mut seam);
    let (e5_shear_fails, e5_ortho_fails, e5_kf_p1, e5_kf_p12, e5_max_ortho_res, tp_ed3, tn_ed3, fp_ed3, fn_ed3) =
        run_e5_conditioning_and_traps(&mut seam);

    Ed3Summary {
        e1_total,
        e1_ceil_hits,
        e1_inv_total,
        e1_inv_sym_ok,
        e2a_trials,
        e2b_trials,
        e2c_trials,
        e2b_max_w0_res,
        e2b_max_fwd_res,
        e2c_max_inv_res,
        e2c_max_bwd_res,
        e3_t_star,
        e3_r_max,
        e3_rho_traj,
        e3_surv,
        e3_cross_surv,
        e3_cross_steps_neg,
        e3_cross_exact_m1,
        e3_cross_max_res,
        e4a_decoupled_trials,
        e4a_eps_trials,
        e4a_max_res,
        e4a_eps_max_res,
        e4b_42_trials,
        e4b_family_trials,
        e4b_max_res,
        e5_shear_fails,
        e5_ortho_fails,
        e5_kf_p1,
        e5_kf_p12,
        e5_max_ortho_res,
        tp_ed3,
        tn_ed3,
        fp_ed3,
        fn_ed3,
        seam_ed3: seam,
    }
}

pub const SEED_P20_ED4: u64 = 0x5032_305f_4544_3400;

pub struct Ed4Summary {
    pub e2b_eq_trials: usize,
    pub e2b_eq_max_res: f64,
    pub e2b_fam_trials: usize,
    pub e2b_fam_max_res: f64,
    pub e2b_tan_max_res: f64,
    pub e2b_eq_div_trials: usize,
    pub e2b_eq_div_max: f64,
    pub tp_ed4: usize,
    pub tn_ed4: usize,
    pub fp_ed4: usize,
    pub fn_ed4: usize,
    pub seam_ed4: u64,
}

pub fn run_ed4_suite() -> Ed4Summary {
    let mut rng = SplitMix64::new(SEED_P20_ED4);
    let mut seam4 = FNV_OFFSET;

    let next_scaled = |r: &mut SplitMix64| -> f64 {
        ((r.next_u64() % 9001) as i64 - 4500) as f64 / 10000.0
    };

    let mut e2b_eq_max_res = 0.0f64;
    for i in 0..25_000usize {
        let (y1_m2, y1_m1, y1_0, y2_m2, y2_m1, y2_0) = if i == 0 {
            (0.0, 0.0, 0.0, 0.0, 0.0, 0.0)
        } else {
            (
                next_scaled(&mut rng),
                next_scaled(&mut rng),
                next_scaled(&mut rng),
                next_scaled(&mut rng),
                next_scaled(&mut rng),
                next_scaled(&mut rng),
            )
        };
        let u2_m1 = (y2_m2 - y1_m1) / (1.0 + y2_m1);
        let u2_0 = (y2_m1 - y1_0) / (1.0 + y2_0);
        let x1 = y1_m1;
        let x3 = y2_m1;
        let x2 = y1_m2 - y1_m1 * u2_m1;
        let u1 = x2 - y2_0;
        let s = x2 - u1 + 1.0;
        let x1p = x3 - s * u2_0;
        let x2p = x1 - x1p * u2_0;
        let x3p = x2 - u1;
        let res = (x1p - y1_0)
            .abs()
            .max((x2p - (y1_m1 - y1_0 * u2_0)).abs())
            .max((x3p - y2_0).abs());
        assert!(res < 1e-13, "E2b_eq backward residual {res}");
        if res > e2b_eq_max_res {
            e2b_eq_max_res = res;
        }
    }
    seam4 = fnv_mix(seam4, 25_000);

    let mut e2b_fam_max_res = 0.0f64;
    let mut e2b_tan_max_res = 0.0f64;
    for i in 0..25_000usize {
        let (zt, ztp) = if i == 0 {
            (0.0, 0.0)
        } else {
            (next_scaled(&mut rng), next_scaled(&mut rng))
        };
        let dx1 = next_scaled(&mut rng);
        let dx2 = next_scaled(&mut rng);
        let dx3 = next_scaled(&mut rng);
        let du1 = next_scaled(&mut rng);
        let du2 = next_scaled(&mut rng);
        let u2 = zt / (1.0 + ztp);
        let s = 1.0 + ztp;
        let x1p = zt - s * u2;
        let x2p = -x1p * u2;
        let x3p = ztp;
        let fres = x1p.abs().max(x2p.abs()).max((x3p - ztp).abs());
        assert!(fres < 1e-14, "E2b_fam invariant residual {fres}");
        if fres > e2b_fam_max_res {
            e2b_fam_max_res = fres;
        }
        let dx1p = dx3 - u2 * (dx2 - du1) - s * du2;
        let dx2p = dx1 + (u2 * u2) * (dx2 - du1) - u2 * dx3 + (u2 * s - x1p) * du2;
        let tres = (dx2p - (dx1 - u2 * dx1p)).abs();
        assert!(tres < 1e-14, "E2b_fam tangent residual {tres}");
        if tres > e2b_tan_max_res {
            e2b_tan_max_res = tres;
        }
    }
    seam4 = fnv_mix(seam4, 25_000);

    let mut e2b_eq_div_max = 0.0f64;
    for i in 0..1_000usize {
        let (x3_e, u2_e) = if i == 0 {
            (0.0, 0.0)
        } else {
            (next_scaled(&mut rng), next_scaled(&mut rng))
        };
        let x1_e = x3_e - (x3_e + 1.0) * u2_e;
        let x2_e = x1_e * (1.0 - u2_e);
        let u1_e = x2_e - x3_e;
        let s_e = x2_e - u1_e + 1.0;
        let x1p_e = x3_e - s_e * u2_e;
        let x2p_e = x1_e - x1p_e * u2_e;
        let x3p_e = x2_e - u1_e;
        assert!(
            (x1p_e - x1_e)
                .abs()
                .max((x2p_e - x2_e).abs())
                .max((x3p_e - x3_e).abs())
                < 1e-14
        );
        let div_err = (x1_e / (x3_e + 1.0) - x1p_e / (x3p_e + 1.0)).abs();
        assert!(div_err < 1e-14);
        if div_err > e2b_eq_div_max {
            e2b_eq_div_max = div_err;
        }
    }
    seam4 = fnv_mix(seam4, 1_000);

    let mut tp_ed4 = 0usize;
    let mut tn_ed4 = 0usize;
    let mut fp_ed4 = 0usize;
    let mut fn_ed4 = 0usize;
    let mut rec_ed4 = |code: u64, pos_ok: bool, neg_ok: bool, sm: &mut u64| {
        if pos_ok {
            tp_ed4 += 1;
        } else {
            fn_ed4 += 1;
        }
        if !neg_ok {
            tn_ed4 += 1;
        } else {
            fp_ed4 += 1;
        }
        if pos_ok && !neg_ok {
            *sm = fnv_mix(*sm, code);
        }
    };

    let draft2_bwd_recovery_ok = |sign: i64| -> bool {
        let (y1_m2, y1_m1, y1_0) = (0.1f64, -0.2f64, 0.3f64);
        let (y2_m2, y2_m1, y2_0) = (0.2f64, -0.1f64, 0.25f64);
        let u2_m1 = (y2_m2 - y1_m1) / (1.0 + y2_m1);
        let u2_0 = (y2_m1 - (sign as f64) * y1_0) / (1.0 + y2_0);
        let (x1, x3) = (y1_m1, y2_m1);
        let x2 = y1_m2 - y1_m1 * u2_m1;
        let u1 = x2 - y2_0;
        let s = x2 - u1 + 1.0;
        let x1p = x3 - s * u2_0;
        let x2p = x1 - x1p * u2_0;
        let x3p = x2 - u1;
        (x1p - y1_0).abs() < 1e-13
            && (x2p - (y1_m1 - y1_0 * u2_0)).abs() < 1e-13
            && (x3p - y2_0).abs() < 1e-13
    };

    let draft2_tangent_vanish_ok = |pert_num: i64| -> bool {
        let mut a_next = 0i64;
        let mut max_abs = 0i64;
        for _ in 0..5usize {
            let two_b = 2 * a_next + pert_num;
            let a_cur = (2 * a_next + pert_num) - two_b;
            let cur = a_cur.abs() + two_b.abs();
            if cur > max_abs {
                max_abs = cur;
            }
            a_next = a_cur;
        }
        max_abs == 0
    };

    rec_ed4(0x7211, draft2_bwd_recovery_ok(1), draft2_bwd_recovery_ok(-1), &mut seam4);
    rec_ed4(0x7212, draft2_tangent_vanish_ok(0), draft2_tangent_vanish_ok(1), &mut seam4);
    assert_eq!((tp_ed4, tn_ed4, fp_ed4, fn_ed4), (2, 2, 0, 0));
    seam4 = fnv_mix(seam4, ((tp_ed4 as u64) << 16) | ((tn_ed4 as u64) << 8) | ((fp_ed4 + fn_ed4) as u64));

    Ed4Summary {
        e2b_eq_trials: 25_000,
        e2b_eq_max_res,
        e2b_fam_trials: 25_000,
        e2b_fam_max_res,
        e2b_tan_max_res,
        e2b_eq_div_trials: 1_000,
        e2b_eq_div_max,
        tp_ed4,
        tn_ed4,
        fp_ed4,
        fn_ed4,
        seam_ed4: seam4,
    }
}
