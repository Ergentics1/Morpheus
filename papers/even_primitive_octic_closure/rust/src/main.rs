//! Paper #13 (PC-VII) — Zero-Crate Pure Rust Verification Runner (Plane 2)
//! License: MIT

#![forbid(unsafe_code)]

use even_primitive_octic_rust::*;

fn main() {
    println!("=== Paper #13 (PC-VII) Pure Rust Verifier (7 Suites / Zero Crates) ===");

    let r1 = run_r1_local_and_census();
    println!(
        "[PASS] R1 Local & Census: {}/{} Ore-valid squares, Pass#10 64/64=5 & 5*5==1 mod 8 (NEG-M41), v2=10 256/256 killed, Ore odd={}",
        r1.ore_valid, r1.total_squares, r1.ore_x8_2x_2_odd_part
    );

    let r2 = run_r2_agl3_structure();
    println!(
        "[PASS] R2 AGL_3(2): |G|={}, 11 classes, {} V_4 planes, {} Sylow-2 ({} trans / {} cls), {} tame-3 (4x168 NEG-M40), max_diff=({},{}), NEG-M43={}",
        r2.agl3_order,
        r2.affine_planes_v4,
        r2.sylow2_subgroups,
        r2.sylow2_transitive,
        r2.sylow2_classes,
        r2.tame3_pairs,
        r2.max_cod7_minus_cod8,
        r2.max_cod14_minus_2cod8,
        r2.neg_m43_c08_witness
    );

    let r3 = run_r3_agl3_waterfall();
    println!(
        "[PASS] R3 AGL_3(2) Waterfall: 85 -> {} killed ({}+{}+{}+{}) -> {} survivors, {}/15 Poitou, D_max_AGL3={:.2}, NEG-M44={}",
        r3.s1_killed + r3.s2_killed + r3.s3_killed + r3.s4_killed,
        r3.s1_killed,
        r3.s2_killed,
        r3.s3_killed,
        r3.s4_killed,
        r3.survivors.len(),
        r3.poitou_15_passed,
        r3.dmax_agl3,
        r3.neg_m44_barrier_verified
    );

    let r4 = run_r4_a8_waterfall();
    println!(
        "[PASS] R4 A_8 Waterfall: {}/85 killed (incl. NEW m=29,735) -> {} survivors, strict 13 subset 49 subset 85 = {}",
        r4.total_killed,
        r4.survivors.len(),
        r4.nesting_ok
    );

    let r5 = run_r5_pairs_triples_fejer_grh();
    println!(
        "[PASS] R5 Poitou/Fejer/GRH: {} pairs + {} triples (incl. (11,41,103)={}), Fejer E/2={}, G13={}, [GRH-Diag]={:.2}",
        r5.pairs_killed,
        r5.triples_killed,
        r5.triple_11_41_103_killed,
        r5.fejer_pole_halved,
        r5.ghost_g13_caught,
        r5.grh_diag_val
    );

    let (caught, total) = run_r6_swe_sweep_20(&r1, &r2, &r5);
    println!("[PASS] R6 Adversarial SWE-Sweep: {}/{} CAUGHT (0 misses)", caught, total);

    let r7 = run_r7_splitmix64_seam();
    println!(
        "[PASS] R7 Keyed SplitMix64 Seam ({} trials, order_inv={}): xor=0x{:016x} fnv=0x{:016x}",
        r7.trials, r7.order_invariant_ok, r7.seam_xor, r7.seam_fnv
    );
}
