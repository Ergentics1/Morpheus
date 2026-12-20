// SPDX-License-Identifier: MIT OR Apache-2.0
// Copyright (c) 2026 Ergentics LLC. All rights reserved.
#![forbid(unsafe_code)]
#![forbid(deprecated, non_ascii_idents)]

use morpheus_hs2_verify::run_all_gates;
use std::process::ExitCode;

fn main() -> ExitCode {
    let r = run_all_gates();
    println!(
        "[{}] D1_bennu_triaxial (c_eq={:.5}, da_mono={:.4e}, da_full={:.4e}, R_eq_full={:.2} m)",
        if r.d1.ok { "PASS" } else { "FAIL" },
        r.d1.c_eq_net,
        r.d1.da_mono_600,
        r.d1.da_full_600,
        r.d1.r_eq_srp_full
    );
    println!(
        "[{}] D2_theorem_G2_fdir (I_ret={:.4}, T3_ret={:.4}, T3_ext={:.4}, err={:.2e})",
        if r.d2.ok { "PASS" } else { "FAIL" },
        r.d2.i_ret,
        r.d2.tj_ret,
        r.d2.tj_ext,
        r.d2.poly_err
    );
    println!(
        "[{}] D3_L4_routh_fig8 (mu_R={:.7}, lam={:.6}, fig8_err={:.2e}, dE={:.2e}, kick={:.2}x)",
        if r.d3.ok { "PASS" } else { "FAIL" },
        r.d3.mu_r02,
        r.d3.gascheau_lyap,
        r.d3.closure_err,
        r.d3.max_de,
        r.d3.kick_amp
    );
    println!(
        "[{}] D4_theorem_G3_didymos (dgap_y={:.4}, L_y*={:.2} m, alt_y={:.1} m vs alt_x={:.1} m)",
        if r.d4.ok { "PASS" } else { "FAIL" },
        r.d4.dgap_y,
        r.d4.didymos_l_y_star_m,
        r.d4.didymos_y_alt_m,
        r.d4.didymos_x_50m_alt_m
    );
    println!(
        "[{}] R1_42ode_halo_wu_sk (lam_u={:.4}, symp={:.2e}, tau0={:.1} km, safe_tau={:.3}->rp={:.1} km, SK={:.0}x/{:.2} m/s)",
        if r.r1.ok { "PASS" } else { "FAIL" },
        r.r1.lambda_u,
        r.r1.symp_res,
        r.r1.tau0_rp_km,
        r.r1.safe_tau,
        r.r1.safe_rp_km,
        r.r1.sk_suppression,
        r.r1.sk_dv_mps
    );
    println!(
        "[{}] P1_bennu_tag_mc200 (drift={:.2} m, sink600={:.2} cm, safe={}/200, med={:.2} cm, p95={:.2} cm, mc=0x{:016x})",
        if r.p1.ok { "PASS" } else { "FAIL" },
        r.p1.drift_full,
        r.p1.sink_600,
        r.p1.safe_cnt,
        r.p1.median_cm,
        r.p1.p95_cm,
        r.p1.mc_digest
    );
    println!(
        "SEAM_HS2 xor=0x{:016x} fnv=0x{:016x}",
        r.seam_xor, r.seam_fnv
    );
    if r.all_ok {
        println!("[PASS] Morpheus HS-II Rust Ed. 2024 verifier: 6/6 gates PASS");
        ExitCode::SUCCESS
    } else {
        eprintln!("[FAIL] Morpheus HS-II Rust Ed. 2024 verifier failed");
        ExitCode::FAILURE
    }
}
