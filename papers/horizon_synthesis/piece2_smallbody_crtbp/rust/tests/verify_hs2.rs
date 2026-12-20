// SPDX-License-Identifier: MIT OR Apache-2.0
// Copyright (c) 2026 Ergentics LLC. All rights reserved.
#![forbid(unsafe_code)]
#![forbid(deprecated, non_ascii_idents)]

use morpheus_hs2_verify::{SEED_PIECE2, SplitMix64, run_all_gates};

#[test]
fn hs2_all_six_gates_and_bit_exact_replay() {
    let r1 = run_all_gates();
    let r2 = run_all_gates();
    assert!(r1.all_ok, "all 6 HS-II gates must pass");
    assert_eq!(r1.seam_xor, r2.seam_xor, "2-run bit-exact XOR replay");
    assert_eq!(r1.seam_fnv, r2.seam_fnv, "2-run bit-exact FNV replay");
    assert_eq!(r1.p1.mc_digest, 0xAA33_CA84_9E87_E22B);

    // Governing-equation checks (NEG-W33 referee repairs)
    // 1. §2.1 Bennu equatorial potential: -J_2 P_2(0) = +J_2 / 2 => 3 C_22 + J_2 / 2 = +0.02615
    assert!((r1.d1.c_eq_net - 0.02615).abs() < 1e-15);
    assert!((r1.d1.r_eq_srp_mono - 997.0171).abs() < 0.01);
    assert!((r1.d1.r_eq_srp_full - 1_000.9697).abs() < 0.01);

    // 2. §3.2 Extended-body L_2 equilibrium F_x(x_L2_ext; L) = 0 and Didymos L_y* = 39.07 m
    assert!(r1.d4.max_eq_force_res < 1e-13);
    assert!((r1.d4.didymos_l_y_star_m - 39.0693).abs() < 0.01);
    assert!((r1.d4.didymos_y_alt_m - 103.75).abs() < 0.1);
    assert!((r1.d4.didymos_x_50m_alt_m - 62.13).abs() < 0.1);

    // 3. §5.1 Fluidized braking ODE dq/dz = -2 a_eff - 2 k q => z_stop * ln(1 + 2 chi) / (2 chi)
    assert!(r1.p1.rk4_ode_err_m < 1e-11);
    assert!((r1.p1.sink_1190 - 7.0367).abs() < 0.01);
    assert!((r1.p1.sink_600 - 11.5144).abs() < 0.01);
    assert!((r1.p1.sink_500 - 13.0499).abs() < 0.01);
    assert!((r1.p1.sink_700 - 10.3364).abs() < 0.01);

    // 4. §4 42-ODE Halo W^u & Floquet station-keeping
    assert!(r1.r1.tau0_impacts);
    assert!((r1.r1.safe_tau - 0.75).abs() < 1e-12);
    assert!((r1.r1.safe_alt_km - 327.24).abs() < 0.2);
}

#[test]
fn hs2_splitmix64_determinism() {
    let mut a = SplitMix64::new(SEED_PIECE2);
    let mut b = SplitMix64::new(SEED_PIECE2);
    for _ in 0..32 {
        assert_eq!(a.next_u64(), b.next_u64());
    }
}
