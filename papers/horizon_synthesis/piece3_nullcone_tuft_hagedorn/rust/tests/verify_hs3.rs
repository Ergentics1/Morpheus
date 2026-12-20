// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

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
