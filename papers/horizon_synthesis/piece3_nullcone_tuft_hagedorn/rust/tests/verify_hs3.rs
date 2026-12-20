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
