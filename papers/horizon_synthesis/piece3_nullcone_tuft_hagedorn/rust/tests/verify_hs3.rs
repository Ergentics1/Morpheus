// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
// Author: Ashton Wilson (Ergentics, LLC)

#![forbid(unsafe_code)]
#![forbid(deprecated)]
#![forbid(non_ascii_idents)]

use morpheus_hs3_verify::{
    lens_lp1_coexact_mult, run_gate_d1, run_gate_d2, run_gate_d3, run_gate_d4, run_gate_d5_p1,
};

#[test]
fn verify_all_five_hs3_suites_and_deterministic_replay() {
    let d1 = run_gate_d1();
    assert!(d1.pass, "Gate D1 failed");
    let d2 = run_gate_d2();
    assert!(d2.pass, "Gate D2 failed");
    let d3 = run_gate_d3();
    assert!(d3.pass, "Gate D3 failed");
    let d4 = run_gate_d4();
    assert!(d4.pass, "Gate D4 failed");
    let d5_a = run_gate_d5_p1(&d1, &d3, &d4);
    let d5_b = run_gate_d5_p1(&d1, &d3, &d4);
    assert!(d5_a.pass, "Gate D5/P1 failed");
    assert_eq!(d5_a.rct_digest, 0x79A0_E862_65D5_34E9);
    assert_eq!((d5_a.seam_xor, d5_a.seam_fnv), (d5_b.seam_xor, d5_b.seam_fnv));

    // Verify S^3 (p = 1) exact co-exact 1-form multiplicity 2 * (k^2 - 1)
    for k in 2..=12 {
        assert_eq!(lens_lp1_coexact_mult(1, k), 2 * (k * k - 1));
    }
}

#[test]
fn verify_governing_equations_first_principles() {
    // 1. Governing Clausen integral Cl_2(theta) = -int_0^theta ln(2 sin(t/2)) dt
    //    = (theta - theta ln(theta)) - int_0^theta ln(2 sin(t/2) / t) dt
    //    vs. theta - theta ln(theta) + theta^3 / 72 + theta^5 / 28800,
    //    and log-subtracted Cl_2(theta) + theta ln(2 sin(theta/2)) = theta - theta^3 / 36 + O(theta^5).
    let theta: f64 = 0.04;
    let n_quad: usize = 2000;
    let dt = theta / (n_quad as f64);
    let mut cl2_smooth_rem = 0.0_f64;
    for i in 0..n_quad {
        let t = ((i as f64) + 0.5) * dt;
        cl2_smooth_rem -= (2.0 * (0.5 * t).sin() / t).ln() * dt;
    }
    let cl2_exact = theta - theta * theta.ln() + cl2_smooth_rem;
    let cl2_asymp3 = theta - theta * theta.ln() + theta.powi(3) / 72.0;
    let cl2_asymp5 = cl2_asymp3 + theta.powi(5) / 14400.0;
    assert!((cl2_exact - cl2_asymp3).abs() < 1.0e-11);
    assert!((cl2_exact - cl2_asymp5).abs() < 1.0e-13);
    let log_sub = cl2_exact + theta * (2.0 * (0.5 * theta).sin()).ln();
    let log_sub_asymp = theta - theta.powi(3) / 36.0;
    assert!((log_sub - log_sub_asymp).abs() < 1.0e-10);

    // 2. Governing localized-patch Holder sharpness e^{-u}/(1 - u) at u(R) = (1 + ln R)^{-1}:
    //    Two-sided Euler-Montmort sandwich 1 + u^2/2 < e^{-u}/(1-u) < (1 - u + u^2/2)/(1 - u)
    //    and exact u <= 7/20 <=> R >= exp(13/7) window.
    for &r_area in &[2.0_f64, core::f64::consts::E, (13.0_f64 / 7.0).exp(), 100.0, 1.0e6] {
        let u = 1.0 / (1.0 + r_area.ln());
        let lo = 1.0 + 0.5 * u * u;
        let exact = (-u).exp() / (1.0 - u);
        let hi = (1.0 - u + 0.5 * u * u) / (1.0 - u);
        assert!(lo < exact && exact < hi);
    }
    let u_at_e: f64 = 1.0 / (1.0 + 1.0);
    let rem_at_e = (-u_at_e).exp() / (1.0 - u_at_e) - (1.0 + 0.5 * u_at_e * u_at_e);
    assert!((rem_at_e - 0.088061319425).abs() < 1.0e-10);
    let r_min = (13.0_f64 / 7.0).exp();
    let u_rmin = 1.0 / (1.0 + r_min.ln());
    assert!((u_rmin - 0.35).abs() < 1.0e-15);
    assert!((-u_rmin).exp() / (1.0 - u_rmin) - (1.0 + 0.5 * u_rmin * u_rmin) < 0.025);

    // 3. Governing 3-sector diagonal trace operator X = (Delta_eta / 2) diag(1 + c, -1, -c):
    //    Tr(P(A, B, C) X P(A, B, C)) = (Delta_eta / 2) [A(1 + c) - B - c C]
    //                                = (Delta_eta / 2) [(A - B) + c(A - C)].
    let c = (-core::f64::consts::PI * core::f64::consts::PI).exp();
    let delta_eta = 4.0 * (-0.5 * core::f64::consts::PI * core::f64::consts::PI).exp() / (1.0 + c);
    let trace_op = |a: f64, b: f64, cc: f64| -> f64 {
        0.5 * delta_eta * (a * (1.0 + c) - b - c * cc)
    };
    assert!((trace_op(2.0e4, 1.0e4, 1.0e4) - 143.8377).abs() < 1.0e-3);
    assert!((trace_op(2.0e4, 4.0e4, 1.0e4) - (-287.6530)).abs() < 1.0e-3);
    assert!((1.0 + c) / (3.0 - 1.0 + c) > 0.5); // r = 3 fails sign inversion
    for r in 4..=16 {
        assert!((1.0 + c) / ((r as f64) - 1.0 + c) < 0.5);
    }

    // 4. Governing S^3 orthonormal-coframe Hodge-star first-order system (*dA = +- 2m A):
    //    2 y g_m'(y) = (2m) f_m(y) and -2 (1 - y) f_m'(y) = (2m) g_m(y), with f_m(0)=0, g_m(1)=0.
    for m in 1..=5_usize {
        let lam = 2.0 * (m as f64);
        let mut a = vec![0.0_f64; m + 1];
        a[1] = 1.0;
        for j in 1..m {
            let jf = j as f64;
            let mf = m as f64;
            a[j + 1] = ((jf * jf - mf * mf) / (jf * (jf + 1.0))) * a[j];
        }
        let eval_f = |y: f64| -> (f64, f64, f64) {
            let mut fv = 0.0;
            let mut fp = 0.0;
            let mut fpp = 0.0;
            for (j, &aj) in a.iter().enumerate().skip(1) {
                let jf = j as f64;
                fv += aj * y.powi(j as i32);
                fp += aj * jf * y.powi((j - 1) as i32);
                if j >= 2 {
                    fpp += aj * jf * (jf - 1.0) * y.powi((j - 2) as i32);
                }
            }
            (fv, fp, fpp)
        };
        assert_eq!(eval_f(0.0).0, 0.0);
        let g_at_1 = -2.0 * (1.0 - 1.0) * eval_f(1.0).1 / lam;
        assert_eq!(g_at_1, 0.0);
        for k in 1..100 {
            let y = (k as f64) * 0.01;
            let (fv, fp, fpp) = eval_f(y);
            // From -2(1 - y) f'(y) = lam g(y), g'(y) = (-2 / lam) [(1 - y) f''(y) - f'(y)]
            let gp = (-2.0 / lam) * ((1.0 - y) * fpp - fp);
            // First coframe equation: 2 y g'(y) = lam f(y)
            let hodge_res_1 = 2.0 * y * gp - lam * fv;
            assert!(hodge_res_1.abs() < 1.0e-11, "Hodge coframe residual at m={m}, y={y}: {hodge_res_1}");
        }
    }
}

#[test]
fn verify_v2_hexagon_referee_closures() {
    use core::f64::consts::PI;

    // 1. Stefan-Boltzmann envelope constant b_SB = 4*pi / (3 * 5^(1/4)) = 2.80121284
    let a_sb = PI.powi(4) / 15.0;
    let b_sb = (4.0 / 3.0_f64.powf(0.75)) * a_sb.powf(0.25);
    assert!((b_sb - 2.801_212_839_031_1).abs() < 1.0e-12);
    assert!(((1.0 + a_sb) / b_sb - 2.675_248_127_471_4).abs() < 1.0e-12);

    // 2. Theorem 4.3(2a): right-truncated Gamma(a, a) on [0, 1] at fixed delta*Q_* = a
    let lower_gamma = |a: f64, x: f64| -> f64 {
        let mut s = 1.0 / a;
        let mut t = s;
        for n in 1..200 {
            t *= x / (a + (n as f64));
            s += t;
            if t < 1.0e-17 * s {
                break;
            }
        }
        x.powf(a) * (-x).exp() * s
    };
    let expected_tg = [
        (151.0 / 45.0, 0.6290, 0.3548),
        (257.0 / 90.0, 0.6038, 0.3864),
        (167.0 / 90.0, 0.5312, 0.4856),
    ];
    for (a, mean_exp, cv_exp) in expected_tg {
        let g0 = lower_gamma(a, a);
        let m1 = (lower_gamma(a + 1.0, a) / g0) / a;
        let m2 = (lower_gamma(a + 2.0, a) / g0) / (a * a);
        let cv = (m2 - m1 * m1).sqrt() / m1;
        assert!((m1 - mean_exp).abs() < 1.0e-4, "trunc Gamma mean mismatch at a={a}: {m1}");
        assert!((cv - cv_exp).abs() < 1.0e-4, "trunc Gamma CV mismatch at a={a}: {cv}");
    }

    // 3. Proposition 5.1(1): exact L(p,1) co-exact 1-form zeta determinant & Cheeger-Muller check
    let zeta_0 = |a: f64| 0.5 - a;
    let zeta_m1 = |a: f64| -0.5 * (a * a - a + 1.0 / 6.0);
    let zeta_m2 = |a: f64| -(a.powi(3) - 1.5 * a * a + 0.5 * a) / 3.0;
    let ln_gamma = |x: f64| -> f64 {
        let mut y = x;
        let mut shift = 0.0;
        while y < 12.0 {
            shift -= y.ln();
            y += 1.0;
        }
        shift + (y - 0.5) * y.ln() - y + 0.5 * (2.0 * PI).ln()
            + 1.0 / (12.0 * y) - 1.0 / (360.0 * y.powi(3)) + 1.0 / (1260.0 * y.powi(5))
    };
    let hzp = |k: u32, a: f64| -> f64 {
        if k == 0 {
            return ln_gamma(a) - 0.5 * (2.0 * PI).ln();
        }
        let bern = [1.0 / 6.0, -1.0 / 30.0, 1.0 / 42.0, -1.0 / 30.0, 5.0 / 66.0, -691.0 / 2730.0];
        let n_cut = 20_usize;
        let mut total = 0.0;
        for n in 0..n_cut {
            let x = (n as f64) + a;
            total -= x.powi(k as i32) * x.ln();
        }
        let xx = (n_cut as f64) + a;
        let kp1 = (k + 1) as f64;
        total += xx.powi((k + 1) as i32) * (xx.ln() / kp1 - 1.0 / (kp1 * kp1));
        total -= 0.5 * xx.powi(k as i32) * xx.ln();
        for (idx, &bm) in bern.iter().enumerate() {
            let m = idx + 1;
            let mut val = 1.0_f64;
            let mut der = 0.0_f64;
            for j in 0..(2 * m - 1) {
                let t = -(k as f64) + (j as f64);
                der = der * t + val;
                val *= t;
            }
            let mut fact = 1.0_f64;
            for f in 2..=(2 * m) {
                fact *= f as f64;
            }
            total += (bm / fact) * (der - val * xx.ln()) * xx.powi((k as i32) - (2 * m as i32) + 1);
        }
        total
    };
    let z3 = (1..=20_000_u32).map(|k| (k as f64).powi(-3)).sum::<f64>()
        + 0.5 / (20_000.5_f64 * 20_000.5_f64);
    let zp_m1_1 = hzp(1, 1.0);
    let ln_a = 1.0 / 12.0 - zp_m1_1;
    let c_coex = 8.0 * ln_a - (10.0 / 3.0) * 2.0_f64.ln() - (8.0 / 3.0) * PI.ln();
    assert!((c_coex - (-3.373_067_814_528)).abs() < 1.0e-8);
    for &p in &[3_u64, 10, 50] {
        let m_per = (2 * p) as f64;
        let mut zp = 0.0;
        for r in 1..=(2 * p) {
            let y1 = lens_lp1_coexact_mult(p, 2 * p + r) as f64;
            let y2 = lens_lp1_coexact_mult(p, 4 * p + r) as f64;
            let y3 = lens_lp1_coexact_mult(p, 6 * p + r) as f64;
            let c2 = (y3 - 2.0 * y2 + y1) / (2.0 * m_per * m_per);
            if c2.abs() < 1.0e-15 {
                continue;
            }
            let x1 = (2 * p + r) as f64;
            let x2 = (4 * p + r) as f64;
            let c1 = ((y2 - c2 * x2 * x2) - (y1 - c2 * x1 * x1)) / m_per;
            let c0 = (y1 - c2 * x1 * x1) - c1 * x1;
            let a = (r as f64) / m_per;
            zp += c2 * m_per * m_per * (-m_per.ln() * zeta_m2(a) + hzp(2, a));
            zp += c1 * m_per * (-m_per.ln() * zeta_m1(a) + hzp(1, a));
            zp += c0 * (-m_per.ln() * zeta_0(a) + hzp(0, a));
        }
        let d1c = -2.0 * zp;
        let pf = p as f64;
        let asymp = -(z3 / (2.0 * PI * PI)) * pf * pf + (8.0 / 3.0) * pf.ln() + c_coex
            - (2.0 * PI * PI / 135.0) / (pf * pf);
        assert!(
            (d1c - asymp).abs() < 0.1 / pf.powi(4) + 1.0e-7,
            "L({p},1) O(p^-4) residual too large: {}",
            d1c - asymp
        );
    }

    // 4. Proposition 5.1(2): SO(6) Weyl dimensions for S^5 co-exact 1-forms vs 2-forms (B_5)
    let dim_so6 = |l1: i64, l2: i64, l3: i64| -> i64 {
        let a = [l1 + 2, l2 + 1, l3];
        (a[0] * a[0] - a[1] * a[1]) * (a[0] * a[0] - a[2] * a[2]) * (a[1] * a[1] - a[2] * a[2]) / 12
    };
    for k in 1..=6_i64 {
        let m = k + 2;
        assert_eq!(dim_so6(k, 1, 0), m * m * (m * m - 4) / 3);
        assert_eq!(dim_so6(k, 1, 1) + dim_so6(k, 1, -1), (m * m - 1) * (m * m - 4) / 2);
    }
    let z5 = (1..=5_000_u32).map(|k| (k as f64).powi(-5)).sum::<f64>();
    let zp_m2 = -z3 / (4.0 * PI * PI);
    let zp_m4 = 3.0 * z5 / (4.0 * PI.powi(4));
    let zp_0 = -0.5 * (2.0 * PI).ln();
    let d2c_s5 = -2.0 * (0.5 * zp_m4 - 2.5 * zp_m2 + 2.0 * zp_0);
    assert!((d2c_s5 - 3.515_528_036).abs() < 1.0e-7);
    let rem1 = (3..5_000_u32)
        .map(|m| {
            let mf = m as f64;
            let x = 1.0 / (mf * mf);
            (mf * mf * (mf * mf - 4.0) / 3.0) * (-(-x).ln_1p() - x - 0.5 * x * x - x.powi(3) / 3.0)
        })
        .sum::<f64>()
        + (1.0 / 9.0) * (PI * PI / 6.0 - 1.25)
        - (4.0 / 9.0) * (PI.powi(4) / 90.0 - 17.0 / 16.0);
    let d1c_s5 = -(2.0 * (zp_m4 / 3.0 - 4.0 * zp_m2 / 3.0) + 5.0 / 3.0
        + 0.5 * (-1.0 / 6.0 - (4.0 / 3.0) * (PI * PI / 6.0))
        + 0.5
        + rem1);
    let rem0 = (3..5_000_u32)
        .map(|m| {
            let mf = m as f64;
            let x = 4.0 / (mf * mf);
            (mf * mf * (mf * mf - 1.0) / 12.0) * (-(-x).ln_1p() - x - 0.5 * x * x - x.powi(3) / 3.0)
        })
        .sum::<f64>()
        + (16.0 / 9.0) * (PI * PI / 6.0 - 1.25)
        - (16.0 / 9.0) * (PI.powi(4) / 90.0 - 17.0 / 16.0);
    let d0_s5 = -(2.0 * (zp_m4 / 12.0 - zp_m2 / 12.0) + 2.0 * 2.0_f64.ln() - 5.0 / 6.0
        + 0.5 * (-2.0 / 3.0 - (4.0 / 3.0) * (PI * PI / 6.0))
        - 0.5
        + rem0);
    assert!((d1c_s5 - (-1.109_454_460)).abs() < 1.0e-7);
    assert!((d0_s5 - 0.566_971_176).abs() < 1.0e-7);
    assert!(((d0_s5 - d1c_s5 + 0.5 * d2c_s5) - (PI.powi(3)).ln()).abs() < 1.0e-7);
}

#[test]
fn verify_v1_17_0_full_strength_errata_and_open_problems() {
    use morpheus_hs3_verify::{lens_lpq_coexact_det, run_gate_d6_errata_resolutions, Rat128};

    let d6_a = run_gate_d6_errata_resolutions();
    let d6_b = run_gate_d6_errata_resolutions();
    assert!(d6_a.pass, "Gate D6 errata & open-problem suite failed");
    assert_eq!((d6_a.seam_d6_xor, d6_a.seam_d6_fnv), (d6_b.seam_d6_xor, d6_b.seam_d6_fnv));

    // Confirm all 15 Table-3 L(p, q) co-exact 1-form determinants to 1e-7
    let expected_lpq: &[(u64, u64, f64)] = &[
        (1, 1, -3.553_960_30),
        (2, 1, -1.802_284_46),
        (3, 1, -1.007_177_02),
        (5, 1, -0.609_422_67),
        (10, 1, -3.323_989_08),
        (20, 1, -19.743_579_26),
        (5, 2, -0.047_550_08),
        (7, 2, 0.317_701_85),
        (8, 3, 0.604_922_78),
        (11, 3, 0.747_328_24),
        (13, 5, 1.071_396_50),
        (21, 8, 1.193_542_39),
        (34, 13, 0.900_708_02),
        (55, 21, 0.050_408_72),
        (89, 34, -1.513_075_95),
    ];
    for &(p, q, val) in expected_lpq {
        let got = lens_lpq_coexact_det(p, q);
        assert!(
            (got - val).abs() < 1.0e-7,
            "L({p},{q}) mismatch: got={got:.8}, expected={val:.8}"
        );
    }

    // Confirm NEG-E39 & NEG-E40 exact corrections (never regress to audit typos!)
    assert_eq!(d6_a.cumulant_c2_sen, Rat128::new(-2171, 16200));
    assert_ne!(d6_a.cumulant_c2_sen, Rat128::new(-2338, 16200));
    assert!(d6_a.s_100151_ulp_err > 1.0 && d6_a.s_100151_ulp_err < 1.2);
    assert!(d6_a.collar_laurent_eta005_err < 1.0e-7);
    assert!(d6_a.cumulant_s200_err < 1.0e-11); // exact 8.01e-12, NOT stale 1.487e-10
    let kappa_1 = (core::f64::consts::PI + 1.0) / (core::f64::consts::PI - 1.0);
    assert!(kappa_1 > 1.93385 && kappa_1 < 1.93390); // rounds to 1.9339, NOT 1.9338
    assert!((d6_a.beta3_os - (-1.142_312_656_2)).abs() < 1.0e-8);
}
