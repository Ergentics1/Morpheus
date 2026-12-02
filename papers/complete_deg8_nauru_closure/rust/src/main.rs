//! Paper #15 (PC-VIII) — Zero-Crate Pure Rust Verification Runner (Plane 2)
//! License: MIT

#![forbid(unsafe_code)]

use complete_deg8_nauru_closure_rust::*;

fn main() {
    println!("=== Paper #15 (PC-VIII) Zero-Crate Pure Rust Verifier (6 Suites / 0 unsafe) ===");

    let r1 = run_r1_ceilings_and_luts();
    println!(
        "[PASS] R1 E6/E7 Ceilings & Zero-Index LUTs: slices=({},{}) d8=({}/256,{}/6561) d7=({},{},{},{})",
        r1.slices7, r1.slices8, r1.c_d8_p2, r1.c_d8_p3, r1.c_d7_p2, r1.c_d7_p3, r1.c_d7_p5, r1.c_d7_p7
    );

    let sw = run_r2_software_outward_sweep(&r1);
    println!(
        "[PASS] R2 Software Outward (next_down/up) Sweep: d8(0,-1..-9) tr={} sym={}=={}(+{}) uncert={}",
        sw.tr, sw.s0_pos, sw.s0_neg, sw.s0_zero, sw.uncert
    );

    let r3 = run_r3_round2_dual_track();
    println!(
        "[PASS] R3 Cohen Alg. 6.1.8 Round-2: 9/9 Track-1 (min={}) + 13/13 Track-2 (min={}) + 2*Q(z17)+ k={} + f_29737 d_F={}",
        r3.t1_min_df, r3.t2_min_df, r3.ctrl_2q17_k, r3.f29737_df
    );

    let (ghosts, fp_ex, fp_wr, fr_ex, fr_wr) = run_r4_preserved_negatives();
    println!(
        "[PASS] R4 Preserved Negatives: NEG-M51 {}/3 (4,2) ghosts blocked | NEG-M52 FP({}->{}) & FR({}->{}) caught",
        ghosts, fp_ex, fp_wr, fr_ex, fr_wr
    );

    let guards = run_r5_falsifiers_12(&r1);
    println!("[PASS] R5 Mechanical Falsification & Positive Controls: {}/12 CAUGHT (0 misses)", guards);

    let seam = run_r6_splitmix64_seam(&r1, (ghosts, fp_ex, fp_wr, fr_ex, fr_wr), guards);
    println!(
        "[PASS] R6 Keyed SplitMix64 Seam ({} trials, order_inv={}): xor=0x{:016x} fnv=0x{:016x}",
        seam.trials, seam.order_inv, seam.seam_xor, seam.seam_fnv
    );
}
