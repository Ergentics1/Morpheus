// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
// Author: Ashton Wilson (Ergentics, LLC)

#![forbid(unsafe_code)]
#![forbid(deprecated)]
#![forbid(non_ascii_idents)]

use morpheus_hs3_verify::{
    run_gate_d1, run_gate_d2, run_gate_d3, run_gate_d4, run_gate_d5_p1,
    run_gate_d6_errata_resolutions,
};
use std::process::ExitCode;

fn main() -> ExitCode {
    let d1 = run_gate_d1();
    let d2 = run_gate_d2();
    let d3 = run_gate_d3();
    let d4 = run_gate_d4();
    let d5 = run_gate_d5_p1(&d1, &d3, &d4);
    let d6 = run_gate_d6_errata_resolutions();

    println!(
        "[{}] HS3_D1 theta*={:.12} R_min={:.9} beta*_C1={:.9} qd212(1e40)={:.2e} qd212(1e65)={:.3} qd212(1e68)={:.3}",
        if d1.pass { "PASS" } else { "FAIL" },
        d1.theta_star,
        d1.r_min_patch,
        d1.beta_star_ratio_c1,
        d1.sweep.iter().find(|r| r.exp_s == 40).unwrap().qd212_relerr,
        d1.sweep.iter().find(|r| r.exp_s == 65).unwrap().qd212_relerr,
        d1.sweep.iter().find(|r| r.exp_s == 68).unwrap().qd212_relerr,
    );
    println!(
        "[{}] HS3_D2 pair_1e4={:.4} cyc5_1e4={:.4} brute_L1={:.2e} cf36_max_err={:.2e}",
        if d2.pass { "PASS" } else { "FAIL" },
        d2.pair_1e4,
        d2.cyc5_1e4,
        d2.g5_brute_err_l1,
        d2.g5_cf_max_err_all6,
    );
    println!(
        "[{}] HS3_D3 C_area={}/{} C_micro={}/{} alpha={}/{} x*_clock={:.12}",
        if d3.pass { "PASS" } else { "FAIL" },
        d3.fixed_area_mixed.num,
        d3.fixed_area_mixed.den,
        d3.micro_clock.num,
        d3.micro_clock.den,
        d3.alpha_hagedorn.num,
        d3.alpha_hagedorn.den,
        d3.clock_lock_ratio,
    );
    println!(
        "[{}] HS3_D4 S3_ratio={:.12} S5_ratio={:.12} L3_1={:?} ae_4loop={:.4}sigma",
        if d4.pass { "PASS" } else { "FAIL" },
        d4.s3_true_ratio,
        d4.s5_true_ratio,
        d4.l3_1_low_mults,
        d4.ae_4loop_qed_pull_sigma,
    );
    println!(
        "[{}] HS3_D5_P1 x*_digamma={:.14} G6_gamma={:.12} G6_beta={:.12} rct_tail={:.6} rct=0x{:016x}",
        if d5.pass { "PASS" } else { "FAIL" },
        d5.gamma_argmin_xstar,
        d5.g6_sigma_over_mean_257_90,
        d5.g6_beta_rms_257_90,
        d5.rct_tail_ge_1,
        d5.rct_digest,
    );
    println!(
        "[{}] HS3_D6 fwd={:.6} ulp(1.00151)={:.4} collar(0.5)={:.8} c2={}/{} L(21,8)={:+.8} Morse={:?}",
        if d6.pass { "PASS" } else { "FAIL" },
        d6.sharp_fwd_factor,
        d6.s_100151_ulp_err,
        d6.collar_s2_eta05,
        d6.cumulant_c2_sen.num,
        d6.cumulant_c2_sen.den,
        d6.lpq_l21_8,
        d6.arnold_morse_1_to_6,
    );
    println!(
        "SEAM_HS3 xor=0x{:016x} fnv=0x{:016x}",
        d5.seam_xor, d5.seam_fnv
    );
    println!(
        "SEAM_HS3_D6 xor=0x{:016x} fnv=0x{:016x}",
        d6.seam_d6_xor, d6.seam_d6_fnv
    );

    let all_ok = d1.pass && d2.pass && d3.pass && d4.pass && d5.pass && d6.pass;
    println!(
        "[{}] Morpheus HS-III Zero-Crate Rust Ed. 2024 Verifier: {}",
        if all_ok { "PASS" } else { "FAIL" },
        if all_ok { "6/6 suites + fresh QD212/CF/Weyl/Errata-D6 evidence PASS" } else { "FAIL" }
    );
    if all_ok { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}
