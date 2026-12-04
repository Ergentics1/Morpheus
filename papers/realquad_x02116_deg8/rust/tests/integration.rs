#![forbid(unsafe_code)]

use realquad_x02116_deg8_rust::{
    run_r1_frontier5_atlas_and_metabelian,
    run_r2_q33_mod8_packed_closure,
    run_r3_w_anatomy_subgroups_and_resonance,
    run_r4_exhaustive_dhar_deg4_to_8_and_scramble,
    run_r5_fejer_riesz_and_52field_sieve,
    run_r6_faults_and_splitmix64_seam,
    EXPECTED_FNV_SEAM,
    EXPECTED_XOR_SEAM,
};

#[test]
fn test_r1_frontier5_atlas_and_metabelian() {
    run_r1_frontier5_atlas_and_metabelian();
}

#[test]
fn test_r2_q33_mod8_and_2rank() {
    run_r2_q33_mod8_packed_closure();
}

#[test]
fn test_r3_w_anatomy_88_subgroups_and_m10() {
    run_r3_w_anatomy_subgroups_and_resonance();
}

#[test]
fn test_r4_exhaustive_dhar_deg4_to_8() {
    run_r4_exhaustive_dhar_deg4_to_8_and_scramble();
}

#[test]
fn test_r5_fejer_riesz_and_52field_sieve() {
    run_r5_fejer_riesz_and_52field_sieve();
}

#[test]
fn test_r6_splitmix64_seam_parity() {
    let (xor_d, fnv_d) = run_r6_faults_and_splitmix64_seam();
    assert_eq!(xor_d, EXPECTED_XOR_SEAM);
    assert_eq!(fnv_d, EXPECTED_FNV_SEAM);
}
