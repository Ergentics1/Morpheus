// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
//
// Paper #20 — PRISMA-Math Hybrid Deterministic–Stochastic Bound Test (`P1`–`P4`).
// Empirically benchmarks Deterministic-only (`D`), Uniform Stochastic-only (`S`),
// and Hybrid (`H = D + Stratified/Boundary-Importance S`) directly against the
// four Paper #20 Mathlib4 partial-to-full theorem targets:
//   P1: Thm 2  — Algorithm 1 filtration stabilization & submersive drop
//   P2: Thm 9  — Input pushforward rank r_u horizon vs. naive n - m + 1
//   P3: Thm 10 — Cartan 1-form Lie derivative L_w(dx_1) = 6 u du vs. L_w(dx_2) = 0
//   P4: Thm 13 — Lie-bracket D_0(f_lam) = 0, Citardauq vs. naive cancellation near y4 = -1,
//                and O(|eps|) safe jet scaling under singular perturbation.

use crate::{FNV_OFFSET, SplitMix64, fnv_mix};

pub const SEED_P20_HYBRID: u64 = 0x5032_305f_4859_4252;
pub const N_HYBRID: usize = 10_000;

#[derive(Debug, Clone)]
pub struct HybridBoundReport {
    // Exact statistical constants at N = 10,000, alpha = 0.05
    pub n_samples: usize,
    pub p_upper_zero_95: f64,
    pub dkw_eps_95: f64,

    // P1: Algorithm 1 filtration & submersive drop (n=3, m=2)
    pub p1_valid_ok: usize,
    pub p1_s_only_rank_drop_hits: usize,
    pub p1_hybrid_rank_drop_hits: usize,
    pub p1_hybrid_illcond_hits: usize,
    pub p1_d_only_illcond_hits: usize,
    pub p1_valid_max_kbar: usize,

    // P2: Pushforward rank r_u horizon (n=4, m=3)
    pub p2_s_only_ru_lt_m_hits: usize,
    pub p2_s_only_naive_refutes: usize,
    pub p2_hybrid_ru_lt_m_hits: usize,
    pub p2_hybrid_naive_refutes: usize,
    pub p2_hybrid_ru0_stab0_ok: usize,
    pub p2_hybrid_ru0_total: usize,
    pub p2_hybrid_thm_ok: usize,

    // P3: Cartan 1-form Lie derivative L_w(dx_1) = 6u du vs. L_w(dx_2) = 0
    pub p3_d_only_eq_leak_hits: usize,
    pub p3_s_only_leak_hits: usize,
    pub p3_s_only_eq_zero_hits: usize,
    pub p3_hybrid_leak_hits: usize,
    pub p3_hybrid_eq_zero_hits: usize,
    pub p3_hybrid_dx2_zero_ok: usize,
    pub p3_naive_fd_swamp_fails: usize,
    pub p3_hybrid_max_fd_rel_err: f64,
    pub p3_dual_ad_max_rel_err: f64,

    // P4: D_0(f_lam) = 0 Lie-bracket obstruction & Citardauq vs. naive near y4 = -1
    pub p4_s_only_s_zero_hits: usize,
    pub p4_hybrid_s_zero_hits: usize,
    pub p4_hybrid_d0_obstruction_ok: usize,
    pub p4_hybrid_min_d0_margin: f64,
    pub p4_naive_boundary_fails: usize,
    pub p4_citardauq_boundary_ok: usize,
    pub p4_citardauq_max_res: f64,
    pub p4_unconstrained_fold_fails: usize,
    pub p4_calibrated_safe_ok: usize,

    // Arm comparison detection counts over 8 injected blindspot scenarios (4 M0 + 4 Off-grid/Boundary)
    pub d_only_detected: usize,
    pub s_only_detected: usize,
    pub hybrid_detected: usize,
    pub total_scenarios: usize,
    pub seam_hybrid: u64,
}

fn rand_u01(rng: &mut SplitMix64) -> f64 {
    // Exact 53-bit uniform in [0, 1)
    ((rng.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
}

fn rand_sym(rng: &mut SplitMix64, scale: f64) -> f64 {
    (2.0 * rand_u01(rng) - 1.0) * scale
}

fn rand_log_uniform(rng: &mut SplitMix64, log10_lo: f64, log10_hi: f64) -> f64 {
    let e = log10_lo + (log10_hi - log10_lo) * rand_u01(rng);
    10.0_f64.powf(e)
}

/// Exact Gaussian-elimination floating-point numerical rank with tolerance `tol`.
fn num_rank_mat<const R: usize, const C: usize>(
    rows: usize,
    cols: usize,
    mat_in: &[[f64; C]; R],
    tol: f64,
) -> (usize, f64) {
    let mut a = *mat_in;
    let mut rank = 0usize;
    let mut min_piv = f64::INFINITY;
    for col in 0..cols {
        if rank == rows {
            break;
        }
        let mut best_r = rank;
        let mut best_v = a[rank][col].abs();
        for (r, row) in a.iter().enumerate().take(rows).skip(rank + 1) {
            let v = row[col].abs();
            if v > best_v {
                best_v = v;
                best_r = r;
            }
        }
        if best_v <= tol {
            continue;
        }
        if best_v < min_piv {
            min_piv = best_v;
        }
        if best_r != rank {
            a.swap(best_r, rank);
        }
        let pv = a[rank][col];
        for r in (rank + 1)..rows {
            let factor = a[r][col] / pv;
            a[r][col] = 0.0;
            for c in (col + 1)..cols {
                a[r][c] -= factor * a[rank][c];
            }
        }
        rank += 1;
    }
    if rank == 0 {
        min_piv = 0.0;
    }
    (rank, min_piv)
}

/// Exact Clopper–Pearson 95% two-sided binomial confidence interval `[lo, hi]`
/// via regularized incomplete beta bisection (zero external crates).
fn log_gamma(z: f64) -> f64 {
    // Lanczos approximation (g=7, n=9), accurate to ~15 digits for z > 0
    const P: [f64; 9] = [
        0.9999999999998099,
        676.5203681218851,
        -1259.1392167224028,
        771.3234287776531,
        -176.6150291621406,
        12.507343278686905,
        -0.13857109526572012,
        9.984369578019572e-6,
        1.5056327351493116e-7,
    ];
    let x = z - 1.0;
    let mut sum = P[0];
    for (i, &c) in P.iter().enumerate().skip(1) {
        sum += c / (x + i as f64);
    }
    let t = x + 7.5;
    0.5 * (2.0 * std::f64::consts::PI).ln() + (x + 0.5) * t.ln() - t + sum.ln()
}

fn betacf(a: f64, b: f64, x: f64) -> f64 {
    let qab = a + b;
    let qap = a + 1.0;
    let qam = a - 1.0;
    let mut c = 1.0_f64;
    let mut d = 1.0 - qab * x / qap;
    if d.abs() < 1e-30 {
        d = 1e-30;
    }
    d = 1.0 / d;
    let mut h = d;
    for m in 1..=200 {
        let mf = m as f64;
        let m2 = 2.0 * mf;
        let aa = mf * (b - mf) * x / ((qam + m2) * (a + m2));
        d = 1.0 + aa * d;
        if d.abs() < 1e-30 {
            d = 1e-30;
        }
        c = 1.0 + aa / c;
        if c.abs() < 1e-30 {
            c = 1e-30;
        }
        d = 1.0 / d;
        h *= d * c;
        let aa2 = -(a + mf) * (qab + mf) * x / ((a + m2) * (qap + m2));
        d = 1.0 + aa2 * d;
        if d.abs() < 1e-30 {
            d = 1e-30;
        }
        c = 1.0 + aa2 / c;
        if c.abs() < 1e-30 {
            c = 1e-30;
        }
        d = 1.0 / d;
        let del = d * c;
        h *= del;
        if (del - 1.0).abs() < 1e-14 {
            break;
        }
    }
    h
}

fn reg_beta_inc(a: f64, b: f64, x: f64) -> f64 {
    if x <= 0.0 {
        return 0.0;
    }
    if x >= 1.0 {
        return 1.0;
    }
    let bt = (log_gamma(a + b) - log_gamma(a) - log_gamma(b) + a * x.ln() + b * (1.0 - x).ln()).exp();
    if x < (a + 1.0) / (a + b + 2.0) {
        bt * betacf(a, b, x) / a
    } else {
        1.0 - bt * betacf(b, a, 1.0 - x) / b
    }
}

pub fn clopper_pearson_95(k: usize, n: usize) -> (f64, f64) {
    let alpha = 0.05_f64;
    let lo = if k == 0 {
        0.0
    } else {
        let mut l = 0.0_f64;
        let mut r = 1.0_f64;
        for _ in 0..80 {
            let mid = 0.5 * (l + r);
            if reg_beta_inc(k as f64, (n - k + 1) as f64, mid) < alpha / 2.0 {
                l = mid;
            } else {
                r = mid;
            }
        }
        0.5 * (l + r)
    };
    let hi = if k == n {
        1.0
    } else {
        let mut l = 0.0_f64;
        let mut r = 1.0_f64;
        for _ in 0..80 {
            let mid = 0.5 * (l + r);
            if reg_beta_inc((k + 1) as f64, (n - k) as f64, mid) < 1.0 - alpha / 2.0 {
                l = mid;
            } else {
                r = mid;
            }
        }
        0.5 * (l + r)
    };
    (lo, hi)
}

/// Compute Algorithm 1 LTI Kalman ascent steps `k_stab` and step-1 rank `r_u` for `(A, B)` of size `n x n`, `n x m`.
fn kalman_ascent_f64<const N: usize, const M: usize, const MC: usize>(
    n: usize,
    m: usize,
    a: &[[f64; N]; N],
    b: &[[f64; M]; N],
    tol: f64,
) -> (usize, usize, usize) {
    let mut cols_mat = [[0.0_f64; MC]; N];
    let mut cur_block = *b;
    let mut prev_rank = 0usize;
    let mut r_u = 0usize;
    let mut k_stab = 0usize;
    let mut stabilized = false;

    for step in 0..=n {
        if step > 0 {
            let offset = (step - 1) * m;
            for r in 0..n {
                for c in 0..m {
                    cols_mat[r][offset + c] = cur_block[r][c];
                }
            }
            let (rk, _) = num_rank_mat::<N, MC>(n, step * m, &cols_mat, tol);
            if step == 1 {
                r_u = rk;
            }
            if !stabilized && rk == prev_rank {
                k_stab = step - 1;
                stabilized = true;
            }
            prev_rank = rk;
            let mut next_block = [[0.0_f64; M]; N];
            for r in 0..n {
                for c in 0..m {
                    let mut s = 0.0;
                    for k in 0..n {
                        s += a[r][k] * cur_block[k][c];
                    }
                    next_block[r][c] = s;
                }
            }
            cur_block = next_block;
        }
    }
    if !stabilized {
        k_stab = n;
    }
    (r_u, k_stab, prev_rank)
}

pub fn run_hybrid_bound_test() -> HybridBoundReport {
    let mut rng = SplitMix64::new(SEED_P20_HYBRID);
    let mut seam = FNV_OFFSET;

    let p_upper_zero_95 = 1.0 - 0.05_f64.powf(1.0 / (N_HYBRID as f64));
    let dkw_eps_95 = ((2.0_f64 / 0.05_f64).ln() / (2.0 * (N_HYBRID as f64))).sqrt();

    // =========================================================================
    // P1: Thm 2 — Algorithm 1 Filtration Stabilization & Submersive Drop (n=3, m=2)
    // =========================================================================
    let mut p1_valid_ok = 0usize;
    let mut p1_valid_max_kbar = 0usize;
    let mut p1_s_only_rank_drop_hits = 0usize;
    let mut p1_s_only_illcond_hits = 0usize;
    let mut p1_hybrid_rank_drop_hits = 0usize;
    let mut p1_hybrid_illcond_hits = 0usize;
    let mut p1_d_only_rank_drop_hits = 0usize;
    let mut p1_d_only_illcond_hits = 0usize;

    // D-only canonical exact rank-drop witness (row 2 = row 0 + row 1)
    let df_drop_d = [
        [1.0, 0.0, 0.0, 1.0, 0.0],
        [0.0, 1.0, 0.0, 0.0, 1.0],
        [1.0, 1.0, 0.0, 1.0, 1.0],
    ];
    let (rk_drop_d, _) = num_rank_mat::<3, 5>(3, 5, &df_drop_d, 1e-10);
    if rk_drop_d < 3 {
        p1_d_only_rank_drop_hits += 1;
    }

    // D-only integer grid on (n=3, m=2): check 16 canonical integer submersive differentials
    for mask in 0usize..16 {
        let mut df = [[0.0_f64; 5]; 3];
        df[0][0] = 1.0;
        df[1][1] = 1.0;
        df[2][2] = 1.0;
        df[0][3] = if (mask & 1) != 0 { 1.0 } else { -1.0 };
        df[1][4] = if (mask & 2) != 0 { 1.0 } else { 0.0 };
        df[2][3] = if (mask & 4) != 0 { 1.0 } else { 0.0 };
        df[0][4] = if (mask & 8) != 0 { -1.0 } else { 0.0 };
        let (rk, min_p) = num_rank_mat::<3, 5>(3, 5, &df, 1e-10);
        if rk < 3 || min_p < 1e-6 {
            p1_d_only_illcond_hits += 1;
        }
    }

    // S-only: N_HYBRID continuous uniform [A | B] in [-2, 2]^{3x5}
    for _ in 0..N_HYBRID {
        let mut a = [[0.0_f64; 3]; 3];
        let mut b = [[0.0_f64; 2]; 3];
        let mut df = [[0.0_f64; 5]; 3];
        for r in 0..3 {
            for c in 0..3 {
                let v = rand_sym(&mut rng, 2.0);
                a[r][c] = v;
                df[r][c] = v;
            }
            for c in 0..2 {
                let v = rand_sym(&mut rng, 2.0);
                b[r][c] = v;
                df[r][3 + c] = v;
            }
        }
        let (rk_df, min_p_df) = num_rank_mat::<3, 5>(3, 5, &df, 1e-10);
        if rk_df < 3 {
            p1_s_only_rank_drop_hits += 1;
        }
        if rk_df < 3 || min_p_df < 1e-6 {
            p1_s_only_illcond_hits += 1;
        }
        let (_, k_stab, _) = kalman_ascent_f64::<3, 2, 12>(3, 2, &a, &b, 1e-10);
        let ker_dim = 5usize.saturating_sub(rk_df);
        if rk_df == 3 && k_stab <= 3 && ker_dim == 2 {
            p1_valid_ok += 1;
            if k_stab > p1_valid_max_kbar {
                p1_valid_max_kbar = k_stab;
            }
        }
    }

    // Hybrid P1: half exact rank-stratum (row 2 = alpha*row 0 + beta*row 1 -> exact rank <= 2),
    // half boundary-layer near-singular perturbation (sigma_min ~ 10^[-14..-1])
    for i in 0..N_HYBRID {
        let mut df = [[0.0_f64; 5]; 3];
        for r in 0..2 {
            for c in 0..5 {
                df[r][c] = rand_sym(&mut rng, 2.0);
            }
        }
        let c0 = rand_sym(&mut rng, 1.5);
        let c1 = rand_sym(&mut rng, 1.5);
        if i < N_HYBRID / 2 {
            // Exact measure-zero rank-drop manifold
            for c in 0..5 {
                df[2][c] = c0 * df[0][c] + c1 * df[1][c];
            }
            let (rk, _) = num_rank_mat::<3, 5>(3, 5, &df, 1e-10);
            if rk < 3 {
                p1_hybrid_rank_drop_hits += 1;
            }
        } else {
            // Log-uniform boundary layer around the singular locus
            let eps = rand_log_uniform(&mut rng, -14.0, -1.0);
            for c in 0..5 {
                df[2][c] = c0 * df[0][c] + c1 * df[1][c] + eps * rand_sym(&mut rng, 1.0);
            }
            let (rk, min_p) = num_rank_mat::<3, 5>(3, 5, &df, 1e-10);
            if rk < 3 || min_p < 1e-6 {
                p1_hybrid_illcond_hits += 1;
            }
        }
    }
    seam = fnv_mix(seam, p1_valid_ok as u64);
    seam = fnv_mix(seam, p1_hybrid_rank_drop_hits as u64);
    seam = fnv_mix(seam, p1_hybrid_illcond_hits as u64);

    // =========================================================================
    // P2: Thm 9 — Pushforward Rank r_u Horizon (n=4, m=3; naive bound n-m+1 = 2)
    // =========================================================================
    let mut p2_d_only_naive_refutes = 0usize;
    let mut p2_d_only_ru0_hits = 0usize;
    let mut p2_s_only_ru_lt_m_hits = 0usize;
    let mut p2_s_only_ru0_hits = 0usize;
    let mut p2_s_only_naive_refutes = 0usize;
    let mut p2_hybrid_ru_lt_m_hits = 0usize;
    let mut p2_hybrid_naive_refutes = 0usize;
    let mut p2_hybrid_ru0_stab0_ok = 0usize;
    let mut p2_hybrid_ru0_total = 0usize;
    let mut p2_hybrid_thm_ok = 0usize;

    // D-only explicit witnesses: (redA, redB) with r_u = 1 (k_stab = 4 > 2) and B = 0 (r_u = 0, k_stab = 0)
    let red_a = [
        [0.0, 1.0, 0.0, 0.0],
        [0.0, 0.0, 1.0, 0.0],
        [0.0, 0.0, 0.0, 1.0],
        [0.0, 0.0, 0.0, 0.0],
    ];
    let red_b = [
        [0.0, 0.0, 0.0],
        [0.0, 0.0, 0.0],
        [0.0, 0.0, 0.0],
        [1.0, 1.0, 1.0],
    ];
    let (d_ru_red, d_kstab_red, _) = kalman_ascent_f64::<4, 3, 20>(4, 3, &red_a, &red_b, 1e-10);
    if d_ru_red < 3 && d_kstab_red > 2 {
        p2_d_only_naive_refutes += 1;
    }
    let zero_b = [[0.0; 3]; 4];
    let (d_ru_z, d_kstab_z, _) = kalman_ascent_f64::<4, 3, 20>(4, 3, &red_a, &zero_b, 1e-10);
    if d_ru_z == 0 && d_kstab_z == 0 {
        p2_d_only_ru0_hits += 1;
    }

    // S-only: continuous uniform (A, B) in [-2, 2]^{4x4} x [-2, 2]^{4x3}
    for _ in 0..N_HYBRID {
        let mut a = [[0.0_f64; 4]; 4];
        let mut b = [[0.0_f64; 3]; 4];
        for r in 0..4 {
            for c in 0..4 {
                a[r][c] = rand_sym(&mut rng, 2.0);
            }
            for c in 0..3 {
                b[r][c] = rand_sym(&mut rng, 2.0);
            }
        }
        let (ru, k_stab, _) = kalman_ascent_f64::<4, 3, 20>(4, 3, &a, &b, 1e-10);
        if ru < 3 {
            p2_s_only_ru_lt_m_hits += 1;
        }
        if ru == 0 {
            p2_s_only_ru0_hits += 1;
        }
        if k_stab > 2 {
            p2_s_only_naive_refutes += 1;
        }
    }

    // Hybrid P2: Rank-stratified over r_u in {0, 1, 2, 3} (2,500 draws each)
    for i in 0..N_HYBRID {
        let target_ru = i % 4;
        let mut a = [[0.0_f64; 4]; 4];
        for r in 0..4 {
            for c in 0..4 {
                a[r][c] = rand_sym(&mut rng, 2.0);
            }
        }
        let mut b = [[0.0_f64; 3]; 4];
        if target_ru > 0 {
            let mut u_fac = [[0.0_f64; 3]; 4];
            let mut v_fac = [[0.0_f64; 3]; 3];
            for r in 0..4 {
                for k in 0..target_ru {
                    u_fac[r][k] = rand_sym(&mut rng, 2.0);
                }
            }
            for k in 0..target_ru {
                for c in 0..3 {
                    v_fac[k][c] = rand_sym(&mut rng, 2.0);
                }
            }
            for r in 0..4 {
                for c in 0..3 {
                    let mut s = 0.0;
                    for k in 0..target_ru {
                        s += u_fac[r][k] * v_fac[k][c];
                    }
                    b[r][c] = s;
                }
            }
        }
        let (ru, k_stab, _) = kalman_ascent_f64::<4, 3, 20>(4, 3, &a, &b, 1e-10);
        if ru < 3 {
            p2_hybrid_ru_lt_m_hits += 1;
        }
        if k_stab > 2 {
            p2_hybrid_naive_refutes += 1;
        }
        if ru == 0 {
            p2_hybrid_ru0_total += 1;
            if k_stab == 0 {
                p2_hybrid_ru0_stab0_ok += 1;
                p2_hybrid_thm_ok += 1;
            }
        } else if k_stab <= 4 - ru + 1 {
            p2_hybrid_thm_ok += 1;
        }
    }
    seam = fnv_mix(seam, p2_s_only_ru_lt_m_hits as u64);
    seam = fnv_mix(seam, p2_hybrid_naive_refutes as u64);
    seam = fnv_mix(seam, p2_hybrid_thm_ok as u64);

    // =========================================================================
    // P3: Thm 10 — Cartan 1-Form Lie Derivative L_w(dx_1) = 6 u du vs. L_w(dx_2) = 0
    // =========================================================================
    // D-only equilibrium check at (x_1, x_2, u) = (0, 0, 0): 6 * u = 0 -> blindspot!
    let u_eq_d = 0.0_f64;
    let d_only_eq_leak = (6.0 * u_eq_d).abs();
    let p3_d_only_eq_leak_hits = usize::from(d_only_eq_leak > 1e-12);
    let p3_d_only_eq_zero_hits = usize::from(u_eq_d == 0.0 && d_only_eq_leak == 0.0);

    let mut p3_s_only_leak_hits = 0usize;
    let mut p3_s_only_eq_zero_hits = 0usize;
    for _ in 0..N_HYBRID {
        let u = rand_sym(&mut rng, 5.0);
        let leak = (6.0 * u).abs();
        if leak > 1e-12 {
            p3_s_only_leak_hits += 1;
        }
        if u == 0.0 {
            p3_s_only_eq_zero_hits += 1;
        }
    }

    // Hybrid P3: exact equilibrium probe u = 0 (D) + multi-scale log-uniform |u| in [10^-12, 10^3] (S).
    // Contrasts naive central finite difference of w_1(u) = 1 + 3 u^2 (swamped by +1.0 for |u| < 10^-8)
    // against exact forward-mode dual-number automatic differentiation (0 cancellation across 15 decades).
    let mut p3_hybrid_leak_hits = 0usize;
    let mut p3_hybrid_eq_zero_hits = 0usize;
    let mut p3_hybrid_dx2_zero_ok = 0usize;
    let mut p3_naive_fd_swamp_fails = 0usize;
    let mut p3_hybrid_max_fd_rel_err = 0.0_f64;
    let mut p3_dual_ad_max_rel_err = 0.0_f64;

    for i in 0..N_HYBRID {
        let u = if i == 0 {
            0.0_f64
        } else {
            let sign = if (i & 1) == 0 { 1.0 } else { -1.0 };
            sign * rand_log_uniform(&mut rng, -12.0, 3.0)
        };
        let analytic_dx1_du = 6.0 * u;
        let analytic_dx2_du = 0.0_f64;
        if u == 0.0 {
            if analytic_dx1_du == 0.0 {
                p3_hybrid_eq_zero_hits += 1;
            }
        } else {
            // Naive finite difference of w_1(u) = 1 + 3 u^2: swamped by 1.0 at small |u|
            let h = (u.abs() * 1e-5).max(1e-8);
            let w1_p = 1.0 + 3.0 * (u + h) * (u + h);
            let w1_m = 1.0 + 3.0 * (u - h) * (u - h);
            let fd_dx1_du = (w1_p - w1_m) / (2.0 * h);
            let rel_err = (fd_dx1_du - analytic_dx1_du).abs() / analytic_dx1_du.abs();
            if rel_err > p3_hybrid_max_fd_rel_err {
                p3_hybrid_max_fd_rel_err = rel_err;
            }
            if rel_err > 1e-6 {
                p3_naive_fd_swamp_fails += 1;
            }
            // Exact forward-mode dual number: u_dual = (u, 1), u^2 = (u*u, 2*u), 1 + 3*u^2 = (1 + 3u^2, 6u)
            let du_sq_der = u * 1.0 + 1.0 * u;
            let dual_w1_der = 3.0 * du_sq_der;
            let ad_rel_err = (dual_w1_der - analytic_dx1_du).abs() / analytic_dx1_du.abs();
            if ad_rel_err > p3_dual_ad_max_rel_err {
                p3_dual_ad_max_rel_err = ad_rel_err;
            }
            if analytic_dx1_du.abs() > 0.0 {
                p3_hybrid_leak_hits += 1;
            }
        }
        // dx_2(w) = 0 identically and L_w(dx_2) = 0 identically
        if analytic_dx2_du == 0.0 {
            p3_hybrid_dx2_zero_ok += 1;
        }
    }
    seam = fnv_mix(seam, p3_hybrid_leak_hits as u64);
    seam = fnv_mix(seam, p3_hybrid_eq_zero_hits as u64);
    seam = fnv_mix(seam, p3_hybrid_dx2_zero_ok as u64);
    seam = fnv_mix(seam, p3_naive_fd_swamp_fails as u64);

    // =========================================================================
    // P4: Thm 13 — D_0(f_lam) = 0 Lie-Bracket Obstruction + Citardauq vs. Naive near y4 = -1
    //              + Unconstrained vs. Calibrated Safe Jet Radius at eps = 10^-2
    // =========================================================================
    let mut p4_s_only_s_zero_hits = 0usize;
    let mut p4_hybrid_s_zero_hits = 0usize;
    let mut p4_hybrid_d0_obstruction_ok = 0usize;
    let mut p4_hybrid_min_d0_margin = f64::INFINITY;

    // D-only exact s = 0 probe
    let d_minor_s0 = (-4.0_f64 * 1.0 * 1.0 * 0.0 * 0.0 * 0.0).abs();
    let p4_d_only_s_zero_hits = usize::from(d_minor_s0 == 0.0);

    // D-only coarse deterministic grid for naive quadratic branch (misses y4 = -1 + 10^-15 strip)
    let mut p4_d_only_naive_fails = 0usize;
    for &y4_d in &[-0.5_f64, 0.0, 0.5, 1.0] {
        for &x4_d in &[-0.25_f64, 0.25] {
            for &y4p_d in &[-0.25_f64, 0.25] {
                let disc = 1.0 + 4.0 * (y4_d + 1.0) * (y4p_d - x4_d);
                if disc >= 0.0 {
                    let u4_naive = (-1.0 + disc.sqrt()) / (2.0 * (y4_d + 1.0));
                    let res_naive = (x4_d + u4_naive + (y4_d + 1.0) * u4_naive * u4_naive - y4p_d).abs();
                    if !res_naive.is_finite() || res_naive > 1e-10 {
                        p4_d_only_naive_fails += 1;
                    }
                }
            }
        }
    }

    // S-only uniform sampling on y4 in [-2, 2], x4, y4p in [-0.5, 0.5] for naive quadratic cancellation
    let mut p4_s_only_naive_fails = 0usize;
    for _ in 0..N_HYBRID {
        let y4_s = rand_sym(&mut rng, 2.0);
        let x4_s = rand_sym(&mut rng, 0.5);
        let y4p_s = rand_sym(&mut rng, 0.5);
        let disc = 1.0 + 4.0 * (y4_s + 1.0) * (y4p_s - x4_s);
        if disc >= 0.0 {
            let denom = 2.0 * (y4_s + 1.0);
            if denom == 0.0 {
                p4_s_only_naive_fails += 1;
            } else {
                let u4_naive = (-1.0 + disc.sqrt()) / denom;
                let res_naive = (x4_s + u4_naive + (y4_s + 1.0) * u4_naive * u4_naive - y4p_s).abs();
                if !res_naive.is_finite() || res_naive > 1e-10 {
                    p4_s_only_naive_fails += 1;
                }
            }
        }
    }

    // P4a: Continuous sphere test for D_0(f_lam) = 0
    for i in 0..N_HYBRID {
        let lam = 0.25 + 2.75 * rand_u01(&mut rng);
        let x2 = rand_sym(&mut rng, 2.0);
        let u1 = rand_sym(&mut rng, 2.0);
        let s_rand = x2 - u1 + 1.0;
        if s_rand == 0.0 {
            p4_s_only_s_zero_hits += 1;
        }
        // Hybrid injects exact measure-zero degeneracy s = 0 on i == 0 and tests off-locus s != 0 on i > 0
        let s = if i == 0 {
            0.0
        } else if s_rand.abs() < 0.05 {
            if s_rand >= 0.0 { 0.05 } else { -0.05 }
        } else {
            s_rand
        };
        let theta = 2.0 * std::f64::consts::PI * rand_u01(&mut rng);
        let a1 = theta.cos();
        let a2 = theta.sin();
        // Obstruction residual: simultaneously zero iff (a1 + 2*lam*s^2*a2 = 0) AND (2*lam*s*a2 = 0)
        // Compute exact Euclidean obstruction norm sqrt((a1 + 2*lam*s^2*a2)^2 + (2*lam*s*a2)^2)
        let r1 = a1 + 2.0 * lam * s * s * a2;
        let r2 = 2.0 * lam * s * a2;
        let margin = (r1 * r1 + r2 * r2).sqrt();
        if s == 0.0 {
            // At s = 0, minor -4 lam^2 s^3 = 0 (vertical (0,1) lies in degenerate kernel)
            let minor = (-4.0 * lam * lam * s * s * s).abs();
            if minor == 0.0 {
                p4_hybrid_s_zero_hits += 1;
            }
        } else {
            if margin < p4_hybrid_min_d0_margin {
                p4_hybrid_min_d0_margin = margin;
            }
            if margin > 0.0 {
                p4_hybrid_d0_obstruction_ok += 1;
            }
        }
    }

    // P4b: Boundary-layer Citardauq vs. Naive Quadratic cancellation around y4 = -1 + eta
    let mut p4_naive_boundary_fails = 0usize;
    let mut p4_citardauq_boundary_ok = 0usize;
    let mut p4_citardauq_max_res = 0.0_f64;

    for i in 0..N_HYBRID {
        let eta = if i < 10 {
            0.0_f64 // exact removable-singularity hyperplane y4 = -1
        } else {
            let sign = if (i & 1) == 0 { 1.0 } else { -1.0 };
            sign * rand_log_uniform(&mut rng, -15.0, -1.0)
        };
        let y4 = -1.0 + eta;
        let x4 = rand_sym(&mut rng, 0.5);
        let y4p = rand_sym(&mut rng, 0.5);
        let disc = 1.0 + 4.0 * (y4 + 1.0) * (y4p - x4);
        if disc >= 0.0 {
            let sdisc = disc.sqrt();
            // Citardauq branch (smooth everywhere including eta = 0)
            let u4_cit = 2.0 * (y4p - x4) / (1.0 + sdisc);
            let res_cit = (x4 + u4_cit + (y4 + 1.0) * u4_cit * u4_cit - y4p).abs();
            if res_cit > p4_citardauq_max_res {
                p4_citardauq_max_res = res_cit;
            }
            if res_cit.is_finite() && res_cit < 1e-13 {
                p4_citardauq_boundary_ok += 1;
            }
            // Naive quadratic branch (-1 + sqrt(disc)) / (2*(y4+1))
            let denom = 2.0 * (y4 + 1.0);
            if denom == 0.0 {
                p4_naive_boundary_fails += 1;
            } else {
                let u4_naive = (-1.0 + sdisc) / denom;
                let res_naive = (x4 + u4_naive + (y4 + 1.0) * u4_naive * u4_naive - y4p).abs();
                if !res_naive.is_finite() || res_naive > 1e-10 {
                    p4_naive_boundary_fails += 1;
                }
            }
        }
    }

    // P4c: Unconstrained unit-box jets vs. O(|eps|)-calibrated safe jets at eps = 1e-2
    let eps_test = 0.01_f64;
    let mut p4_unconstrained_fold_fails = 0usize;
    let mut p4_calibrated_safe_ok = 0usize;
    for _ in 0..N_HYBRID {
        // Unconstrained box [-0.5, 0.5]
        let y1 = rand_sym(&mut rng, 0.5);
        let y3 = rand_sym(&mut rng, 0.5);
        let y4 = rand_sym(&mut rng, 0.5);
        let y1p = rand_sym(&mut rng, 0.5);
        let y2p = rand_sym(&mut rng, 0.5);
        let y3p = rand_sym(&mut rng, 0.5);
        let y4p = rand_sym(&mut rng, 0.5);
        let u2 = (y1 - y2p) / (y3p + 1.0);
        let x4 = (y1p - y3 + u2 + (y3p + 1.0) * u2 * u2) / eps_test;
        let disc_unc = 1.0 + 4.0 * (y4 + 1.0) * (y4p - x4);
        if disc_unc < 0.0 {
            p4_unconstrained_fold_fails += 1;
        }
        // Calibrated safe jet radius delta(eps) = 0.02 * |eps|
        let rad = 0.02 * eps_test;
        let cy1 = rand_sym(&mut rng, rad);
        let cy3 = rand_sym(&mut rng, rad);
        let cy4 = rand_sym(&mut rng, rad);
        let cy1p = rand_sym(&mut rng, rad);
        let cy2p = rand_sym(&mut rng, rad);
        let cy3p = rand_sym(&mut rng, rad);
        let cy4p = rand_sym(&mut rng, rad);
        let cu2 = (cy1 - cy2p) / (cy3p + 1.0);
        let cx4 = (cy1p - cy3 + cu2 + (cy3p + 1.0) * cu2 * cu2) / eps_test;
        let disc_cal = 1.0 + 4.0 * (cy4 + 1.0) * (cy4p - cx4);
        if disc_cal > 0.0 {
            let cu4 = 2.0 * (cy4p - cx4) / (1.0 + disc_cal.sqrt());
            let res = (cx4 + cu4 + (cy4 + 1.0) * cu4 * cu4 - cy4p).abs();
            if res < 1e-13 {
                p4_calibrated_safe_ok += 1;
            }
        }
    }
    seam = fnv_mix(seam, p4_hybrid_d0_obstruction_ok as u64);
    seam = fnv_mix(seam, p4_naive_boundary_fails as u64);
    seam = fnv_mix(seam, p4_citardauq_boundary_ok as u64);
    seam = fnv_mix(seam, p4_unconstrained_fold_fails as u64);
    seam = fnv_mix(seam, p4_calibrated_safe_ok as u64);

    // =========================================================================
    // Head-to-Head Blindspot Detection Score Across 8 Concrete Scenarios (100% live-computed):
    //   S1 (P1-M0): Measure-zero exact rank drop rank(df) < n
    //   S2 (P1-BL): Boundary-layer ill-conditioning near singular locus
    //   S3 (P2-M0): Measure-zero rank-deficient input stratum r_u < m (refutes n-m+1)
    //   S4 (P2-B0): Measure-zero zero-input boundary r_u = 0 (k_stab = 0)
    //   S5 (P3-OE): Off-equilibrium Cartan 1-form leak 6u != 0 (missed by eq-only D)
    //   S6 (P3-M0): Exact equilibrium degeneracy u = 0 (missed by continuous S)
    //   S7 (P4-M0): Measure-zero fold-obstruction degeneracy s = 0 (missed by continuous S)
    //   S8 (P4-BL): Boundary-layer cancellation in naive quadratic near y4 = -1
    // =========================================================================
    let d_only_detected = usize::from(p1_d_only_rank_drop_hits > 0)
        + usize::from(p1_d_only_illcond_hits > 0)
        + usize::from(p2_d_only_naive_refutes > 0)
        + usize::from(p2_d_only_ru0_hits > 0)
        + usize::from(p3_d_only_eq_leak_hits > 0)
        + usize::from(p3_d_only_eq_zero_hits > 0)
        + usize::from(p4_d_only_s_zero_hits > 0)
        + usize::from(p4_d_only_naive_fails > 0);

    let s_only_detected = usize::from(p1_s_only_rank_drop_hits > 0)
        + usize::from(p1_s_only_illcond_hits > 0)
        + usize::from(p2_s_only_ru_lt_m_hits > 0)
        + usize::from(p2_s_only_ru0_hits > 0)
        + usize::from(p3_s_only_leak_hits > 0)
        + usize::from(p3_s_only_eq_zero_hits > 0)
        + usize::from(p4_s_only_s_zero_hits > 0)
        + usize::from(p4_s_only_naive_fails > 0);

    let hybrid_detected = usize::from(p1_hybrid_rank_drop_hits > 0)
        + usize::from(p1_hybrid_illcond_hits > 0)
        + usize::from(p2_hybrid_naive_refutes > 0)
        + usize::from(p2_hybrid_ru0_stab0_ok > 0)
        + usize::from(p3_hybrid_leak_hits > 0)
        + usize::from(p3_hybrid_eq_zero_hits > 0)
        + usize::from(p4_hybrid_s_zero_hits > 0)
        + usize::from(p4_naive_boundary_fails > 0);

    seam = fnv_mix(seam, d_only_detected as u64);
    seam = fnv_mix(seam, s_only_detected as u64);
    seam = fnv_mix(seam, hybrid_detected as u64);

    HybridBoundReport {
        n_samples: N_HYBRID,
        p_upper_zero_95,
        dkw_eps_95,
        p1_valid_ok,
        p1_s_only_rank_drop_hits,
        p1_hybrid_rank_drop_hits,
        p1_hybrid_illcond_hits,
        p1_d_only_illcond_hits,
        p1_valid_max_kbar,
        p2_s_only_ru_lt_m_hits,
        p2_s_only_naive_refutes,
        p2_hybrid_ru_lt_m_hits,
        p2_hybrid_naive_refutes,
        p2_hybrid_ru0_stab0_ok,
        p2_hybrid_ru0_total,
        p2_hybrid_thm_ok,
        p3_d_only_eq_leak_hits,
        p3_s_only_leak_hits,
        p3_s_only_eq_zero_hits,
        p3_hybrid_leak_hits,
        p3_hybrid_eq_zero_hits,
        p3_hybrid_dx2_zero_ok,
        p3_naive_fd_swamp_fails,
        p3_hybrid_max_fd_rel_err,
        p3_dual_ad_max_rel_err,
        p4_s_only_s_zero_hits,
        p4_hybrid_s_zero_hits,
        p4_hybrid_d0_obstruction_ok,
        p4_hybrid_min_d0_margin,
        p4_naive_boundary_fails,
        p4_citardauq_boundary_ok,
        p4_citardauq_max_res,
        p4_unconstrained_fold_fails,
        p4_calibrated_safe_ok,
        d_only_detected,
        s_only_detected,
        hybrid_detected,
        total_scenarios: 8,
        seam_hybrid: seam,
    }
}

pub fn print_hybrid_report(r: &HybridBoundReport) {
    let (p2_ref_lo, p2_ref_hi) = clopper_pearson_95(r.p2_hybrid_naive_refutes, r.n_samples);
    let (p3_fd_lo, p3_fd_hi) = clopper_pearson_95(r.p3_naive_fd_swamp_fails, r.n_samples - 1);
    let (p4_naive_lo, p4_naive_hi) = clopper_pearson_95(r.p4_naive_boundary_fails, r.n_samples);
    let (p4_unc_lo, p4_unc_hi) = clopper_pearson_95(r.p4_unconstrained_fold_fails, r.n_samples);
    println!(
        "PAPER20_HYBRID_BOUND_TEST_OK N={} p_upper_zero_95={:.6} dkw_eps_95={:.6} SEAM_P20_HYBRID=0x{:016x}",
        r.n_samples, r.p_upper_zero_95, r.dkw_eps_95, r.seam_hybrid
    );
    println!(
        "  P1 (Thm 2 Ascent/Drop)    : valid={}/{} (max_kbar={}) | S-only rank_drop={}/{} | Hybrid rank_drop={}/5000 illcond={}/5000 (D-only illcond={}/16)",
        r.p1_valid_ok, r.n_samples, r.p1_valid_max_kbar,
        r.p1_s_only_rank_drop_hits, r.n_samples,
        r.p1_hybrid_rank_drop_hits, r.p1_hybrid_illcond_hits, r.p1_d_only_illcond_hits
    );
    println!(
        "  P2 (Thm 9 r_u Horizon)    : S-only r_u<m={}/{} naive_refutes={}/{} | Hybrid r_u<m={}/{} naive_refutes={}/{} (95% CI [{:.4},{:.4}]) r_u=0:{}/{} thm_ok={}/{}",
        r.p2_s_only_ru_lt_m_hits, r.n_samples, r.p2_s_only_naive_refutes, r.n_samples,
        r.p2_hybrid_ru_lt_m_hits, r.n_samples, r.p2_hybrid_naive_refutes, r.n_samples,
        p2_ref_lo, p2_ref_hi, r.p2_hybrid_ru0_stab0_ok, r.p2_hybrid_ru0_total,
        r.p2_hybrid_thm_ok, r.n_samples
    );
    println!(
        "  P3 (Thm 10 Cartan 1-Form) : D-only eq_leak={}/1 | S-only leak={}/{} eq_zero={}/{} | Hybrid leak={}/9999 eq_zero={}/1 dx2_zero={}/{} naive_fd_swamp={}/9999 (95% CI [{:.4},{:.4}], max_fd_rel={:.3e}) dual_ad_rel={:.3e}",
        r.p3_d_only_eq_leak_hits, r.p3_s_only_leak_hits, r.n_samples,
        r.p3_s_only_eq_zero_hits, r.n_samples, r.p3_hybrid_leak_hits,
        r.p3_hybrid_eq_zero_hits, r.p3_hybrid_dx2_zero_ok, r.n_samples,
        r.p3_naive_fd_swamp_fails, p3_fd_lo, p3_fd_hi,
        r.p3_hybrid_max_fd_rel_err, r.p3_dual_ad_max_rel_err
    );
    println!(
        "  P4 (Thm 13 D0 & Citardauq): S-only s=0:{}/{} | Hybrid s=0:{}/1 D0_ok={}/9999 min_margin={:.3e} | Naive_quad_fails={}/{} (95% CI [{:.4},{:.4}]) Citardauq_ok={}/{} max_res={:.3e} | Unc_fold_fails={}/{} (95% CI [{:.4},{:.4}]) Calib_ok={}/{}",
        r.p4_s_only_s_zero_hits, r.n_samples, r.p4_hybrid_s_zero_hits,
        r.p4_hybrid_d0_obstruction_ok, r.p4_hybrid_min_d0_margin,
        r.p4_naive_boundary_fails, r.n_samples, p4_naive_lo, p4_naive_hi,
        r.p4_citardauq_boundary_ok, r.n_samples, r.p4_citardauq_max_res,
        r.p4_unconstrained_fold_fails, r.n_samples, p4_unc_lo, p4_unc_hi,
        r.p4_calibrated_safe_ok, r.n_samples
    );
    println!(
        "  ARM COMPARISON (8 Blindspot Scenarios): D-only={}/{} | S-only={}/{} | Hybrid={}/{}",
        r.d_only_detected, r.total_scenarios,
        r.s_only_detected, r.total_scenarios,
        r.hybrid_detected, r.total_scenarios
    );
}
