// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]
#![forbid(deprecated, non_ascii_idents)]

use morpheus_p18_horizon_meta_verify::{
    RETROSPECTIVE_BY_DOMAIN, RETROSPECTIVE_BY_MECHANISM,
    beltrami_woltjer_arnold_morse_and_euler_check, compute_meta_analysis_summary,
    compute_reml_and_paule_mandel_summary, compute_seam_receipt, conformal_s2_collar_hs_vs_closed,
    five_pillars::{
        compute_five_pillar_seam_receipt, verify_pillar1_coupled_bryuno_melnikov,
        verify_pillar2_near_helical_beltrami_cones, verify_pillar3_correlational_and_resurgence,
        verify_pillar4_bethe_volterra_cohesive, verify_pillar5_certified_log_cholesky_bnb,
    },
    run_adversarial_fault_traps, solve_kepler_all_orbit_minimum, tag_stopping_depth_rk4_vs_closed,
    verify_all_18_systems,
};
use std::process::ExitCode;

fn main() -> ExitCode {
    let systems = verify_all_18_systems();
    let passed_count = systems.iter().filter(|s| s.passed).count();
    if passed_count != 18 {
        for s in &systems {
            if !s.passed {
                eprintln!(
                    "[FAIL] {} residual={:.3e} tol={:.3e}",
                    s.id, s.residual, s.tolerance
                );
            }
        }
        return ExitCode::FAILURE;
    }

    let traps = run_adversarial_fault_traps();
    if traps != 10 {
        eprintln!("[FAIL] adversarial traps caught {traps}/10");
        return ExitCode::FAILURE;
    }

    let mech_sum: usize = RETROSPECTIVE_BY_MECHANISM.iter().sum();
    let dom_sum: usize = RETROSPECTIVE_BY_DOMAIN.iter().sum();
    if mech_sum != 24 || dom_sum != 24 {
        eprintln!("[FAIL] retrospective catalog partition mismatch ({mech_sum}, {dom_sum})");
        return ExitCode::FAILURE;
    }

    let (e_star, xi_min, _) = solve_kepler_all_orbit_minimum();
    let (z600_cm, _, _) = tag_stopping_depth_rk4_vs_closed(600.0);
    let meta = compute_meta_analysis_summary();
    let rpm = compute_reml_and_paule_mandel_summary();
    let (morse, gap_m1, morse_ok) = beltrami_woltjer_arnold_morse_and_euler_check();
    let (_, hs_collar_05, hs_ser_err, hs_lau_err) = conformal_s2_collar_hs_vs_closed(0.05);
    if !morse_ok || rpm.reml_score_residual > 1.0e-13 || rpm.pm_q_gen_residual > 1.0e-13 {
        eprintln!("[FAIL] closed-form discharge residual check failed");
        return ExitCode::FAILURE;
    }

    let p1 = verify_pillar1_coupled_bryuno_melnikov();
    let p2 = verify_pillar2_near_helical_beltrami_cones();
    let p3 = verify_pillar3_correlational_and_resurgence();
    let p4 = verify_pillar4_bethe_volterra_cohesive();
    let p5 = verify_pillar5_certified_log_cholesky_bnb();
    let seam_5p = compute_five_pillar_seam_receipt();
    if !p1.passed
        || !p2.passed
        || !p3.passed
        || !p4.passed
        || !p5.passed
        || seam_5p.zero_identity_violations != 0
    {
        eprintln!(
            "[FAIL] five-pillar check failed: p1={} p2={} p3={} p4={} p5={} viol={}",
            p1.passed, p2.passed, p3.passed, p4.passed, p5.passed, seam_5p.zero_identity_violations
        );
        return ExitCode::FAILURE;
    }

    let anova_mech_err = (meta.q_within_mech + meta.q_between_mech - meta.q_total_pairwise).abs();
    let anova_dom_err =
        (meta.q_within_domain + meta.q_between_domain - meta.q_total_pairwise).abs();
    if anova_mech_err > 1.0e-11 || anova_dom_err > 1.0e-11 {
        eprintln!("[FAIL] ANOVA decomposition drift ({anova_mech_err:.3e}, {anova_dom_err:.3e})");
        return ExitCode::FAILURE;
    }

    let seam = compute_seam_receipt();
    println!(
        "[PASS] Paper #18 Rust Ed.2024: 18/18 governing systems, 5/5 frontier pillars, 10/10 R1 fault traps, 24/24 cataloged discrepancies"
    );
    println!(
        "  Domain I/II anchors: e*_G4={e_star:.12} Xi_min={xi_min:.9} TAG_600={z600_cm:.4} cm"
    );
    println!(
        "  Meta-Analysis (k={}): W={:.0} C={:.6} mu_FE={:.6} Q_pair={:.6} Q_pair_f64_2p30={:.8} (rel_err={:.3e}) tau2_DL={:.6} I2={:.4}% mu_RE={:.6}+/-{:.6}",
        meta.k_studies,
        meta.total_weight,
        meta.c_scale,
        meta.fixed_mean,
        meta.q_total_pairwise,
        meta.q_pairwise_shifted_f64,
        meta.q_pairwise_shifted_vs_unshifted_rel_err,
        meta.tau_sq_dl,
        meta.i_sq_percent,
        meta.random_effects_mean,
        meta.random_effects_se
    );
    println!(
        "  Pairwise REML & PM: tau2_REML={:.9} (mu={:.6}+/-{:.6}, I2={:.4}%, I_Frob={:.6}, shift_rel={:.3e}) | tau2_PM={:.9} (mu={:.6}+/-{:.6}, I2={:.4}%)",
        rpm.tau_sq_reml,
        rpm.mu_reml,
        rpm.se_reml,
        rpm.i_sq_reml_percent,
        rpm.reml_fisher_info_at_opt,
        rpm.reml_quad_pairwise_shifted_rel_err,
        rpm.tau_sq_pm,
        rpm.mu_pm,
        rpm.se_pm,
        rpm.i_sq_pm_percent
    );
    println!(
        "  Discharges (OP2 & OP3): Morse_1..6={morse:?} gap_m1={gap_m1:.6} S2_collar(0.05)={hs_collar_05:.6} (ser_err={hs_ser_err:.2e}, laurent_err={hs_lau_err:.2e})"
    );
    println!(
        "  Five Pillars: P1 B(phi)={:.9} eps_ov={:.4e} | P2 C_S3={:.9} eps0*(0.1,2)={:.6} | P3 r(W,mu)={:+.6}->{:+.6} r(Q,yII)={:+.6}->{:+.6} RV={:.6} | P4 P_inf(0.25)={:.6} om_wave={:.6} | P5 BnB [{:.6},{:.6}] splits={} pruned_b={} pruned_m={} trap_pruned={} d3_ll={:.6}",
        p1.classical_bryuno_phi,
        p1.eps_ov_crit_rho2,
        p2.c_s3_exact,
        p2.eps0_nu_01_w2,
        p3.r_w_mu,
        p3.partial_w_mu,
        p3.r_q_yii,
        p3.partial_q_yii,
        p3.rv_primary_vs_partial,
        p4.p_inf_025,
        p4.omega_mem_wave,
        p5.bnb_certified_lb,
        p5.bnb_certified_ub,
        p5.bnb_splits,
        p5.bnb_pruned_bound,
        p5.bnb_pruned_monotone,
        p5.suboptimal_basin_pruned,
        p5.d3_reml_opt_ll
    );
    println!(
        "  Stratified ANOVA: Q_within_mech={:.6} Q_between_mech={:.6} ({:.4}%) vs Q_between_domain={:.6} ({:.4}%)",
        meta.q_within_mech,
        meta.q_between_mech,
        100.0 * meta.mech_explained_fraction,
        meta.q_between_domain,
        100.0 * meta.domain_explained_fraction
    );
    println!(
        "SEAM_P18 trials={} p_exceed={} xor=0x{:016x} fnv=0x{:016x}",
        seam.trials, seam.permutation_p_exceedances, seam.xor_digest, seam.fnv_digest
    );
    println!(
        "SEAM_P18_5P trials={} violations={} xor=0x{:016x} fnv=0x{:016x}",
        seam_5p.trials, seam_5p.zero_identity_violations, seam_5p.xor_digest, seam_5p.fnv_digest
    );
    ExitCode::SUCCESS
}
