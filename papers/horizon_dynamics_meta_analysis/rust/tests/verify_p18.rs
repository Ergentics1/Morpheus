// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]
#![forbid(deprecated, non_ascii_idents)]

use morpheus_p18_horizon_meta_verify::{
    COHORT_18, RETROSPECTIVE_BY_DOMAIN, RETROSPECTIVE_BY_MECHANISM,
    beltrami_woltjer_arnold_morse_and_euler_check, bennu_kaula_unnormalized_equatorial,
    bennu_multipole_equatorial_and_laplace, compute_meta_analysis_summary,
    compute_reml_and_paule_mandel_summary, compute_seam_receipt, conformal_s2_collar_hs_vs_closed,
    didymos_extended_l2_equilibrium, four_body_post_jam_tension_residual,
    guo_2018_lambert_w_vs_rk4, hagedorn_gamma_beta_quadrature_residual, l4_two_window_stability,
    nullcone_anomaly_f64_vs_dd106, poncelet_overburden_integrating_identity_check,
    run_adversarial_fault_traps, solve_kepler_all_orbit_minimum,
    subtractive_quantization_floor_check, tag_stopping_depth_rk4_vs_closed, verify_all_18_systems,
};

#[test]
fn d1_all_18_governing_systems_pass() {
    let systems = verify_all_18_systems();
    assert_eq!(systems.len(), 18);
    for s in &systems {
        assert!(
            s.passed,
            "system {} failed: residual={:.3e} tol={:.3e}",
            s.id, s.residual, s.tolerance
        );
    }
}

#[test]
fn d2_cross_domain_closed_form_anchors() {
    let (e_star, xi_min, q_res) = solve_kepler_all_orbit_minimum();
    assert!(q_res < 1.0e-15);
    assert!((e_star - 0.181_082_873_628).abs() < 1.0e-11);
    assert!(xi_min > 9.32 && xi_min < 9.33);

    let (t_pos, r_pos) = four_body_post_jam_tension_residual(0.10);
    let (t_zero, r_zero) = four_body_post_jam_tension_residual(0.0);
    let (t_neg, r_neg) = four_body_post_jam_tension_residual(-0.10);
    assert!(r_pos < 1.0e-14 && r_zero < 1.0e-14 && r_neg < 1.0e-14);
    assert!((t_zero - 1.0).abs() < 1.0e-15);
    assert!((t_pos - 1.280_777_747).abs() < 1.0e-6 && (t_neg - 0.789_858_601).abs() < 1.0e-6);

    let (bennu_eq, lap_err) = bennu_multipole_equatorial_and_laplace();
    assert!((bennu_eq - 0.02615).abs() < 1.0e-15);
    assert!(lap_err < 1.0e-14);

    let (j2_k, c22_k, cx_k, lap_k) = bennu_kaula_unnormalized_equatorial();
    assert!((j2_k - 0.039_155_787_5).abs() < 1.0e-7);
    assert!((c22_k - 0.003_756_145_8).abs() < 1.0e-7);
    assert!((cx_k - 0.030_846_331_3).abs() < 1.0e-7);
    assert!(lap_k < 1.0e-14);

    // Complete L4 two-window stability at mu = 0.05
    let (_, _, _, k_delta, k_minus, k_plus, stab_w1) = l4_two_window_stability(0.05, 0.05);
    let (b2_s, b0_s, disc_s, _, _, _, stab_mid) = l4_two_window_stability(0.05, 1.0);
    let (_, _, _, _, _, _, stab_w2) = l4_two_window_stability(0.05, 3.0);
    assert!((k_delta - 0.017_656_25).abs() < 1.0e-15);
    assert!((k_minus - 0.110_980_56).abs() < 1.0e-7);
    assert!((k_plus - 2.889_019_44).abs() < 1.0e-7);
    assert!(stab_w1 && !stab_mid && stab_w2);
    assert!(b2_s == 3.0 && disc_s > 15.71 && b0_s < -1.67);
    let r_plus = 0.5 * (-b2_s + disc_s.sqrt());
    assert!((r_plus.sqrt() - 0.694_453_3).abs() < 1.0e-6);

    let (fx_res, tr_res, shift_m) = didymos_extended_l2_equilibrium();
    assert!(fx_res < 1.0e-14 && tr_res < 1.0e-14 && shift_m > 0.05);

    let (z600, z600_rk4, err600) = tag_stopping_depth_rk4_vs_closed(600.0);
    let (z1190, _, _) = tag_stopping_depth_rk4_vs_closed(1190.0);
    let (z500, _, _) = tag_stopping_depth_rk4_vs_closed(500.0);
    let (z700, _, _) = tag_stopping_depth_rk4_vs_closed(700.0);
    assert!(err600 < 1.0e-11 && (z600 - z600_rk4).abs() < 1.0e-9);
    assert!((z500 - 13.0499).abs() < 0.001);
    assert!((z600 - 11.5144).abs() < 0.001);
    assert!((z700 - 10.3364).abs() < 0.001);
    assert!((z1190 - 7.0367).abs() < 0.001);

    // Katsuragi-Durian (2007) / Guo (2018) exact Lambert-W depth-dependent overburden vs RK4
    let (z_w, z_rk4, w_err) = guo_2018_lambert_w_vs_rk4(0.006_234_4, 0.05, 13.571_68, 0.10);
    assert!(z_w > 0.0 && z_w < z600 / 100.0 && w_err < 1.0e-8 && (z_w - z_rk4).abs() < 1.0e-8);
    // Earth-gravity dropping from rest (a0 = -9.81, kappa_z = 250, k = 10, v_td = 0):
    let (z_earth_w, z_earth_rk4, earth_err) = guo_2018_lambert_w_vs_rk4(-9.81, 250.0, 10.0, 0.0);
    assert!(
        z_earth_w > 9.81 / 250.0 && earth_err < 1.0e-8 && (z_earth_w - z_earth_rk4).abs() < 1.0e-8
    );

    // Theorem 4.1(1) two-regime rounding verification
    let (dyadic_err, floor_violations) = subtractive_quantization_floor_check();
    assert_eq!(dyadic_err, 0.0);
    assert_eq!(floor_violations, 0);

    let (a64, a106, a_ex) = nullcone_anomaly_f64_vs_dd106(1.0e14);
    assert!((a64 - a_ex).abs() > 1.0e-2);
    assert!((a106 - a_ex).abs() < 1.0e-11);

    let (gb_ratio, gb_err) = hagedorn_gamma_beta_quadrature_residual();
    assert!((gb_ratio - (90.0_f64 / 437.0_f64).sqrt()).abs() < 1.0e-15);
    assert!(gb_err < 1.0e-10);
}

#[test]
fn d3_dersimonian_laird_and_stratified_anova() {
    let m = compute_meta_analysis_summary();
    assert_eq!(m.k_studies, 18);
    assert!((m.total_weight - 267.0).abs() < 1.0e-12);
    assert!(m.c_scale > 250.0);
    assert!(m.q_total_pairwise > 700.0);
    assert!(m.tau_sq_dl > 2.5);
    assert!(m.i_sq_percent > 97.0 && m.i_sq_percent < 100.0);

    // Exact Higgins-Thompson bijection: tau2_DL = (df / C) * I2 / (1 - I2)
    let i2_frac = m.i_sq_percent / 100.0;
    let tau2_from_i2 = (m.df_total / m.c_scale) * (i2_frac / (1.0 - i2_frac));
    assert!((m.tau_sq_dl - tau2_from_i2).abs() < 1.0e-13);

    // Exact random-effects shrinkage between min weight (10) and max weight (20)
    let w_min = 10.0_f64;
    let w_max = 20.0_f64;
    let w_min_re = 1.0 / (1.0 / w_min + m.tau_sq_dl);
    let w_max_re = 1.0 / (1.0 / w_max + m.tau_sq_dl);
    let ratio_re = w_max_re / w_min_re;
    assert!(ratio_re > 1.0 && ratio_re < w_max / w_min);

    // Exact multi-stratum ANOVA decompositions (within ~2 ULPs of 5.5e3 in f64)
    assert!((m.q_within_mech + m.q_between_mech - m.q_total_pairwise).abs() < 1.0e-11);
    assert!((m.q_within_domain + m.q_between_domain - m.q_total_pairwise).abs() < 1.0e-11);

    // Core meta-analytic thesis: >99% heterogeneity explained by mathematical mechanism, <1% by domain
    assert!(m.mech_explained_fraction > 0.99);
    assert!(m.q_within_mech < 12.0); // below df_within = 18 - 6 = 12 -> stratum homogeneity!
    assert!(m.domain_explained_fraction < 0.01);

    // Three-level shifted Cochran Q diagnostics at c = 2^30:
    // 1. Exact rational / integer centi-unit shift invariance: 0 difference
    assert_eq!(m.q_pairwise_exact_rational_shift_diff, 0);
    // 2. Stored 53-bit non-dyadic fl(y_g + 2^30) pairwise Q: ~839.60508586 (linear O(|c|*eps_mach) ~ 1.304e-8)
    assert!((m.q_pairwise_shifted_f64 - 839.605_085_856_889).abs() < 1.0e-10);
    assert!(
        m.q_pairwise_shifted_vs_unshifted_rel_err > 1.0e-8
            && m.q_pairwise_shifted_vs_unshifted_rel_err < 1.6e-8
    );
    // 3. Pairwise summation rounding vs 106-bit Dd106 on stored fl(y_g + 2^30): < 1e-12 (~2 ULPs of 839.6),
    //    whereas single-pass subtractive Cochran Q collapses to 0.0 (100% relative error)
    assert!(m.q_pairwise_shifted_summation_err < 1.0e-12);
    assert!((m.q_total_subtractive_shifted - m.q_total_pairwise).abs() > 800.0);
}

#[test]
fn d4_closed_form_discharges_reml_pm_morse_collar() {
    let rpm = compute_reml_and_paule_mandel_summary();
    assert!(rpm.tau_sq_reml > 2.5 && rpm.tau_sq_pm > 2.5);
    assert!(rpm.reml_score_residual < 1.0e-14);
    assert!(rpm.pm_q_gen_residual < 1.0e-14);
    assert!(rpm.reml_fisher_info_at_opt > 0.5);
    assert!(
        (rpm.reml_quad_single_pass_shifted_2p30 - rpm.reml_quad_pairwise_at_opt).abs() > 5.0,
        "single-pass REML quadratic score must expose catastrophic cancellation at c = 2^30"
    );
    assert!(rpm.reml_quad_pairwise_shifted_rel_err < 5.0e-8);

    let (morse, gap_m1, morse_ok) = beltrami_woltjer_arnold_morse_and_euler_check();
    assert!(morse_ok);
    assert_eq!(morse, [0, 11, 50, 133, 276, 495]);
    assert!((gap_m1 - 1.0 / 3.0).abs() < 1.0e-15);

    let (ser05, cl05, err_ser05, err_lau05) = conformal_s2_collar_hs_vs_closed(0.05);
    assert!(ser05 > 199.0 && cl05 > 199.0);
    assert!(err_ser05 < 1.0e-12);
    assert!(err_lau05 < 5.0e-8);

    let (exp_ex, rat_fl, sand_ok) = poncelet_overburden_integrating_identity_check(0.8);
    assert!(sand_ok && exp_ex > rat_fl && rat_fl > 0.0);
}

#[test]
fn r1_and_p1_adversarial_traps_and_deterministic_seam() {
    assert_eq!(COHORT_18.len(), 18);
    assert_eq!(RETROSPECTIVE_BY_MECHANISM.iter().sum::<usize>(), 24);
    assert_eq!(RETROSPECTIVE_BY_DOMAIN.iter().sum::<usize>(), 24);
    assert_eq!(run_adversarial_fault_traps(), 10);

    let r1 = compute_seam_receipt();
    let r2 = compute_seam_receipt();
    assert_eq!(r1, r2);
    assert_eq!(r1.trials, 1600);
    assert_eq!(
        r1.permutation_p_exceedances, 0,
        "between-mechanism ANOVA separation should be p < 1/1600"
    );
    assert_eq!(r1.xor_digest, 0xa72c_cd32_947d_1178);
    assert_eq!(r1.fnv_digest, 0x604d_725f_fe0a_046d);
}

#[test]
fn d5_five_pillar_frontiers_and_certified_bnb() {
    use morpheus_p18_horizon_meta_verify::five_pillars::{
        compute_five_pillar_seam_receipt, verify_pillar1_coupled_bryuno_melnikov,
        verify_pillar2_near_helical_beltrami_cones, verify_pillar3_correlational_and_resurgence,
        verify_pillar4_bethe_volterra_cohesive, verify_pillar5_certified_log_cholesky_bnb,
    };

    let p1 = verify_pillar1_coupled_bryuno_melnikov();
    assert!(p1.passed, "Pillar I failed: {p1:?}");
    let p2 = verify_pillar2_near_helical_beltrami_cones();
    assert!(p2.passed, "Pillar II failed: {p2:?}");
    let p3 = verify_pillar3_correlational_and_resurgence();
    assert!(p3.passed, "Pillar III failed: {p3:?}");
    let p4 = verify_pillar4_bethe_volterra_cohesive();
    assert!(p4.passed, "Pillar IV failed: {p4:?}");
    let p5 = verify_pillar5_certified_log_cholesky_bnb();
    assert!(p5.passed, "Pillar V failed: {p5:?}");
    assert!(p5.suboptimal_basin_pruned);

    let s1 = compute_five_pillar_seam_receipt();
    let s2 = compute_five_pillar_seam_receipt();
    assert_eq!(s1.zero_identity_violations, 0);
    assert_eq!(s1.trials, 1024);
    assert_eq!(s1.xor_digest, s2.xor_digest);
    assert_eq!(s1.fnv_digest, s2.fnv_digest);
    assert_eq!(s1.xor_digest, 0x6dfa_2f6b_8f0f_3b84);
    assert_eq!(s1.fnv_digest, 0x6a97_3146_17b7_9dd1);
    assert_eq!(
        morpheus_p18_horizon_meta_verify::five_pillars::run_five_pillar_adversarial_traps(),
        5
    );
}
