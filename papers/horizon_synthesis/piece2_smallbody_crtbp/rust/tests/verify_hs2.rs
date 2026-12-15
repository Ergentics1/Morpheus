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
