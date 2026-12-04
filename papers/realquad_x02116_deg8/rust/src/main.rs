#![forbid(unsafe_code)]

use realquad_x02116_deg8_rust::{
    run_r1_frontier5_atlas_and_metabelian,
    run_r2_q33_mod8_packed_closure,
    run_r3_w_anatomy_subgroups_and_resonance,
    run_r4_exhaustive_dhar_deg4_to_8_and_scramble,
    run_r5_fejer_riesz_and_52field_sieve,
    run_r6_faults_and_splitmix64_seam,
};

fn main() {
    run_r1_frontier5_atlas_and_metabelian();
    println!("[PASS] R1 Frontier 5a: 8+1 real-quadratic atlas (5 D_4-orbits, 4 fields) & SL_2(Z/2^k Z)'' K_4<=G''");
    run_r2_q33_mod8_packed_closure();
    println!("[PASS] R2 Frontier 5b: Q(sqrt(33)) mod (8) 147,456/73,728 & exhaustive 2-rank C_4xC_2 -/-> C_2^3");
    run_r3_w_anatomy_subgroups_and_resonance();
    println!("[PASS] R3 Frontier 6a: W=L(Q_3)xK_2 |Aut|=768, 88 reg (0 Dic_6), 143 inv (min beta_1=9), m=10 -10578/10692");
    run_r4_exhaustive_dhar_deg4_to_8_and_scramble();
    println!("[PASS] R4 Frontier 6b: Exhaustive Dhar deg 4..7 (0 hits) & FULL deg 8 (3/2,035,800 hits)");
    run_r5_fejer_riesz_and_52field_sieve();
    println!("[PASS] R5 Frontier 7: GL-128 Fejer-Riesz f_0..f_5 (642,364,642), 3 prime kills & 52-field sieve (515->512)");
    let (xor_d, fnv_d) = run_r6_faults_and_splitmix64_seam();
    println!("[PASS] R6 SplitMix64 RCT-10/11 seam parity: xor=0x{xor_d:016x} fnv=0x{fnv_d:016x}");
    println!("Summary: 6/6 Paper #11 (PC-V) Zero-Crate Pure Rust suites PASS.");
}
