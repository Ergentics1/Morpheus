#![forbid(unsafe_code)]

use morpheus_hs1_verify::{gate_d1, gate_d2, gate_d3, gate_d4, gate_d5, gate_p1, gate_r1, gate_r2};

fn main() {
    let d1 = gate_d1();
    let d2 = gate_d2();
    let d3 = gate_d3();
    let r1 = gate_r1();
    let r2 = gate_r2();
    let d4 = gate_d4();
    let p1 = gate_p1();
    let d5 = gate_d5();

    let all = [
        ("D1_cancellation_neg_w31_correspondence", d1.pass),
        ("D2_hopf_holonomy_and_G1", d2.pass),
        ("D3_safe_perigee_K9_missions", d3.pass),
        ("R1_open_planar_4body", r1.pass),
        ("R2_3d_j2_with_L0_control", r2.pass),
        ("D4_theorem_G4_universal_mechanical_hub", d4.pass),
        ("P1_keyed_SplitMix64_RCT", p1.pass),
        ("D5_differential_fp32_and_controls", d5.pass),
    ];

    for (name, ok) in all {
        println!("[{}] {}", if ok { "PASS" } else { "FAIL" }, name);
    }
    println!(
        "HS-I Rust summary: {}/{} gates PASS | e_K9*={:.12} e_G4*={:.12} floor={:.6}x all_orbit_min={:.6}x",
        all.iter().filter(|x| x.1).count(),
        all.len(),
        d3.k9_e_opt,
        d4.e_g4_min,
        d4.ratio_floor,
        d4.universal_all_orbit_floor
    );
    println!(
        "HS-I P1 seam: {}/{} digest=0x{:016x} xor=0x{:016x} fnv=0x{:016x}",
        p1.passed, p1.trials, p1.final_digest, p1.seam_xor, p1.seam_fnv
    );
    println!(
        "HS-I D5 diff: FR_max_dE={:.2e} FP32_wipeouts={}/1024 factored_relerr={:.3e} FR/RK4={:.1}x Thm4.2_dR_ratio={:.3}",
        d5.fr_kepler_max_de,
        d5.fp32_naive_wipeouts,
        d5.fp32_max_factored_relerr,
        d5.r1_fr_degradation,
        d5.thm42_dr_scale_ratio
    );

    if !all.iter().all(|x| x.1) {
        std::process::exit(1);
    }
}
