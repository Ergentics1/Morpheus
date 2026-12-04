#![forbid(unsafe_code)]

use triadic_3adic_frontier_rust::{
    verify_r1_nauru_hashimoto_tplr_gonality,
    verify_r2_rational_b3_b5_level_3p5,
    verify_r3_real_quad_cubic_and_q7_congruence,
    verify_r4_dic6_cayley_cadences_scramble_and_exhaustive_dhar,
    verify_r5_all80_crt_left_mult_hurwitz_and_riehm,
    verify_r6_genus25_and_poitou_odlyzko,
    verify_r7_all_four_real_quadratic_orders,
    verify_r8_continuous_metric_dhar_and_scramble_maxflow,
    verify_r9_r1_faults_and_p1_splitmix64_parity,
};

#[test]
fn test_r1_nauru_hashimoto_tplr_gonality() {
    verify_r1_nauru_hashimoto_tplr_gonality();
}

#[test]
fn test_r2_rational_b3_b5_level_3p5() {
    verify_r2_rational_b3_b5_level_3p5();
}

#[test]
fn test_r3_real_quad_cubic_and_q7_congruence() {
    verify_r3_real_quad_cubic_and_q7_congruence();
}

#[test]
fn test_r4_dic6_cayley_cadences_scramble_and_exhaustive_dhar() {
    verify_r4_dic6_cayley_cadences_scramble_and_exhaustive_dhar();
}

#[test]
fn test_r5_all80_crt_left_mult_hurwitz_and_riehm() {
    verify_r5_all80_crt_left_mult_hurwitz_and_riehm();
}

#[test]
fn test_r6_genus25_and_poitou_odlyzko() {
    verify_r6_genus25_and_poitou_odlyzko();
}

#[test]
fn test_r7_all_four_real_quadratic_orders() {
    verify_r7_all_four_real_quadratic_orders();
}

#[test]
fn test_r8_continuous_metric_dhar_and_scramble_maxflow() {
    verify_r8_continuous_metric_dhar_and_scramble_maxflow();
}

#[test]
fn test_r9_r1_faults_and_p1_splitmix64_parity() {
    verify_r9_r1_faults_and_p1_splitmix64_parity();
}
