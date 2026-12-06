#![forbid(unsafe_code)]

use morpheus_hs1_verify::{
    gate_d1, gate_d2, gate_d3, gate_d4, gate_d5, gate_p1, gate_r1, gate_r2, wp030_chart,
    EXPECTED_FINAL_DIGEST, EXPECTED_SEAM_FNV, EXPECTED_SEAM_XOR,
};
use std::f64::consts::PI;

#[test]
fn test_d1_cancellation_neg_w31_and_correspondence() {
    let r = gate_d1();
    assert!(r.pass, "D1 failed: {:?}", r);
    assert!(r.neg_w31_3d_max_err < 1e-15);
    assert!(r.maccullagh_max_c4 <= 16.0 + 1e-12);
}

#[test]
fn test_d2_hopf_holonomy_and_g1() {
    let r = gate_d2();
    assert!(r.pass, "D2 failed: {:?}", r);
    assert!((r.phys_g4n_deg + 90.0).abs() < 1e-12);
    assert!((r.g1_ke_q95 - 361.0 / 39.0).abs() < 1e-12);
}

#[test]
fn test_d3_safe_perigee_k9_k8() {
    let r = gate_d3();
    assert!(r.pass, "D3 failed: {:?}", r);
    assert!((r.k9_e_opt - 0.281_701_557_908_774_0).abs() < 1e-14);
    assert!((r.dv_yr_opt_20km_mps - 199.8882).abs() < 1e-3);
}

#[test]
fn test_r1_planar_4body_rk4_and_landis() {
    let r = gate_r1();
    assert!(r.pass, "R1 failed: {:?}", r);
    assert!(r.ecc_max_dj < 1e-10);
    assert!(r.landis_max_tumble_deg > 16_000.0);
}

#[test]
fn test_r2_3d_j2_control_and_so3() {
    let r = gate_r2();
    assert!(r.pass, "R2 failed: {:?}", r);
    assert!(r.l04_max_djz < 1e-11);
    assert!((r.subtracted_di_shape_mdeg - (-21.098)).abs() < 0.05);
}

#[test]
fn test_d4_theorem_g4_universal_and_hardware() {
    let r = gate_d4();
    assert!(r.pass, "D4 failed: {:?}", r);
    assert!(r.universal_all_orbit_floor > 9.32);
    assert!((r.m_hw_mech_canon_kg - 45.43).abs() < 0.05);
}

#[test]
fn test_p1_keyed_splitmix64_order_invariant_seam() {
    let r = gate_p1();
    assert!(r.pass, "P1 failed: {:?}", r);
    assert_eq!(r.passed, 1_600);
    assert!(r.order_invariant_replay);
    assert_eq!(r.final_digest, EXPECTED_FINAL_DIGEST);
    assert_eq!(r.seam_xor, EXPECTED_SEAM_XOR);
    assert_eq!(r.seam_fnv, EXPECTED_SEAM_FNV);
}

#[test]
fn test_negative_controls_neg_w2_and_neg_w31() {
    // NEG-W2: unrotated WP030 chart has exact binary collision at Phi = 0
    let rp = wp030_chart(0.0, PI / 3.0, 0.0, 2.0_f64.sqrt());
    assert!(rp[1].sub(rp[2]).abs() < 1e-14);
    // NEG-W31: v0.4.0 (1+s)^(3/2) denominator fails at s = 3, alpha = 1/2
    let lhs = 0.5_f64.powi(3) - 1.0;
    let buggy = -3.0 * 1.75 / (8.0 * 1.5);
    assert!((lhs - buggy).abs() > 0.43);
    // NEG-W32: radial dumbbell Eq. (2.2) requires +3*mu/(2*M*R^5) to match inward -2*mu*L^2/R^4
    let q_xx = 2.0_f64 / 3.0; // M = 1, L = 1, R = 1, mu = 1
    let bracket = (q_xx - 5.0 * q_xx) + 2.0 * q_xx; // -4/3
    assert!(((1.5 * bracket) - (-2.0)).abs() < 1e-15);
    assert!(((-1.5 * bracket) - (-2.0)).abs() > 3.9);
}

#[test]
fn test_d5_differential_fp32_and_thm42() {
    let r = gate_d5();
    assert!(r.pass, "D5 failed: {:?}", r);
    assert!(r.fr_kepler_max_de < 1e-8);
    assert!(r.fr_kepler_max_dlz < 1e-12);
    assert!(r.fp32_naive_wipeouts >= 250);
    assert!(r.fp32_max_factored_relerr < 1e-5);
    assert!(r.r1_fr_degradation > 1000.0);
    assert!((3.8..=4.2).contains(&r.thm42_dr_scale_ratio));
    assert!((1.9..=2.2).contains(&r.thm42_relerr_halving_ratio));
}
