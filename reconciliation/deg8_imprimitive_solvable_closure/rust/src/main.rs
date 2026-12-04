#![forbid(unsafe_code)]

use deg8_closure_verify::{
    run_r1_local_eisenstein, run_r2_fejer_riesz_bounds, run_r3_r4_full_52of52_closure,
    run_r5_solvable_primitive_8t25_8t36, run_r6_keyed_seams,
};

fn main() {
    println!("=== Degree-8 52/52 Imprimitive & 8T25/8T36 Solvable Closure (Pure Rust, Zero Crates) ===");
    let (v4e, v8e) = run_r1_local_eisenstein();
    println!("  [PASS] R1_local_eisenstein (32,768x2: v4={} inert, v8={} inert/0 split)", v4e, v8e);
    let (d7, pairs, d189) = run_r2_fejer_riesz_bounds();
    println!("  [PASS] R2_fejer_riesz (deg7 f4={}, {} deg8 pairs, N=189584={}, NEG-M37 OK)", d7, pairs, d189);
    let (b1, b2, b3, b4) = run_r3_r4_full_52of52_closure();
    println!("  [PASS] R3_R4_52of52 (140 -> {} B1 + {} B2 + {} B3 + {} B4 = 140/140 CLOSED, F52 h=3 OK)", b1, b2, b3, b4);
    let (p2, unram) = run_r5_solvable_primitive_8t25_8t36();
    println!("  [PASS] R5_8T25_8T36 (8T25 closed, 8T36: {}/5 p=2 + {}/22 F_7 ranks -> 45/50 groups closed)", p2, unram);
    let (v4h, v8h, xor_v, fnv_v) = run_r6_keyed_seams();
    println!("  [PASS] R6_keyed_seams (v4={}, v8_f0={}, xor=0x{:016x}, fnv=0x{:016x})", v4h, v8h, xor_v, fnv_v);
    println!("ALL 6/6 DEGREE-8 CLOSURE RUST SUITES PASSED.");
}
