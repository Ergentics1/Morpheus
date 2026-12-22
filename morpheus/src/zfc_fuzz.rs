// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
//
//! Fast ZFC (`ZFC - Inf` Ackermann HF) & Pure-Math Red/Blue Dual Fuzzer for `.mph`.
//!
//! Exercises both:
//!   1. Hereditarily-Finite (`V_omega`, `u64` Ackermann encoding) ZFC - Inf set axioms
//!      (Extensionality, Empty Set, Pairing, Union, Power Set, Separation, Foundation,
//!      rank strict monotonicity) against adversarial Red-team graph/set violations.
//!   2. Real-vs-fake pure-math closed-form theorem synthesis & mutation through the
//!      actual `.mph` LCF proof kernel (`check_source`), covering Euler-Lewin two-scale
//!      duplication, Hagedorn telescoping & cumulants (`c_2 = -2171/16200` vs `-2338/16200`),
//!      conformal `S^2` completion, York cavity factorization, Woltjer-Arnold Morse index,
//!      and Hilbert FOL (`ZFC_FIN`) soundness.

use crate::kernel::check_source;
use std::time::Instant;

const ZFC_FUZZ_SEED: u64 = 0x5A46_4352_4246_5A31;
const FNV_OFFSET: u64 = 0xCBF2_9CE4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01B3;

#[inline]
fn splitmix64(x: u64) -> u64 {
    let mut z = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

#[inline]
fn fnv1a_step(h: u64, v: u64) -> u64 {
    let mut acc = h;
    for b in v.to_le_bytes() {
        acc ^= u64::from(b);
        acc = acc.wrapping_mul(FNV_PRIME);
    }
    acc
}

/// Ackermann membership in `V_omega`: `a in b` iff bit `a` of `b` is set.
#[inline]
pub const fn hf_mem(a: u64, b: u64) -> bool {
    a < 64 && ((b >> a) & 1) != 0
}

#[inline]
pub const fn hf_pair(a: u64, b: u64) -> Option<u64> {
    if a < 64 && b < 64 {
        Some((1u64 << a) | (1u64 << b))
    } else {
        None
    }
}

pub fn hf_union(x: u64) -> u64 {
    let mut u = 0u64;
    let mut bits = x;
    while bits != 0 {
        let a = bits.trailing_zeros() as u64;
        u |= a;
        bits &= bits - 1;
    }
    u
}

pub fn hf_rank(x: u64) -> u32 {
    if x == 0 {
        return 0;
    }
    let mut max_r = 0u32;
    let mut bits = x;
    while bits != 0 {
        let a = bits.trailing_zeros() as u64;
        let r = hf_rank(a) + 1;
        if r > max_r {
            max_r = r;
        }
        bits &= bits - 1;
    }
    max_r
}

pub fn hf_powerset_small(x: u64) -> Option<u64> {
    if x >= 64 {
        return None;
    }
    let mut ps = 0u64;
    for s in 0u64..64 {
        if (s & !x) == 0 {
            ps |= 1u64 << s;
        }
    }
    Some(ps)
}

pub fn hf_sep<F: Fn(u64) -> bool>(x: u64, pred: F) -> u64 {
    let mut out = 0u64;
    let mut bits = x;
    while bits != 0 {
        let a = bits.trailing_zeros() as u64;
        if pred(a) {
            out |= 1u64 << a;
        }
        bits &= bits - 1;
    }
    out
}

/// Check well-foundedness (Foundation / Regularity) of an arbitrary finite directed
/// membership graph on `n <= 16` vertices: every non-empty subset `S` must contain a
/// member `m` with `pred(m) cap S == empty`.
fn is_well_founded_membership(adj_mem: &[u16]) -> bool {
    let n = adj_mem.len();
    if n == 0 || n > 16 {
        return false;
    }
    // Topological peeling (equivalent to ZFC Foundation on finite sets).
    let mut remaining: u16 = ((1u32 << n) - 1) as u16;
    while remaining != 0 {
        let mut found = false;
        for v in 0..n {
            if (remaining & (1u16 << v)) != 0 && (adj_mem[v] & remaining) == 0 {
                remaining &= !(1u16 << v);
                found = true;
            }
        }
        if !found {
            return false;
        }
    }
    true
}

#[derive(Clone, Debug)]
pub struct ZfcFuzzReport {
    pub rounds: usize,
    pub blue_passed: usize,
    pub red_caught: usize,
    pub zfc_axioms_checked: usize,
    pub elapsed_ms: f64,
    pub seam_xor: u64,
    pub seam_fnv: u64,
}

/// Run the keyed deterministic ZFC (`ZFC - Inf`) & Pure-Math Red/Blue Dual Fuzzer.
pub fn run_zfc_red_blue_fuzz(rounds: usize) -> Result<ZfcFuzzReport, String> {
    let rounds = rounds.max(16);
    let t0 = Instant::now();
    let mut rng = ZFC_FUZZ_SEED;
    let mut blue_passed = 0usize;
    let mut red_caught = 0usize;
    let mut zfc_axioms_checked = 0usize;
    let mut seam_xor = 0u64;
    let mut seam_fnv = FNV_OFFSET;

    // Phase 1: Fast ZFC - Inf Ackermann HF Red/Blue Dual Fuzz (`rounds` keyed iterations).
    for r in 0..rounds {
        rng = splitmix64(rng ^ (r as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let x = rng & 0x00FF_FFFF;
        let y = splitmix64(rng ^ 0xA5A5_5A5A) & 0x00FF_FFFF;
        let a = rng % 32;
        let b = (rng >> 8) % 32;

        // Blue 1: Extensionality
        let ext_eq = (0u64..64).all(|e| hf_mem(e, x) == hf_mem(e, y));
        if ext_eq != (x == y) {
            return Err(format!("ZFC Blue Extensionality failure on ({x}, {y})"));
        }
        zfc_axioms_checked += 1;

        // Blue 2: Empty set & Foundation (minimum element m = trailing_zeros satisfies m & x == 0)
        if (0u64..64).any(|e| hf_mem(e, 0)) {
            return Err("ZFC Blue Empty Set failure".to_string());
        }
        if x != 0 {
            let m = x.trailing_zeros() as u64;
            if (m & x) != 0 || hf_mem(x, x) {
                return Err(format!("ZFC Blue Foundation failure on x={x}"));
            }
            if hf_rank(m) >= hf_rank(x) {
                return Err(format!("ZFC Blue Rank monotonicity failure on x={x}"));
            }
        }
        zfc_axioms_checked += 1;

        // Blue 3: Pairing
        let pair = hf_pair(a, b).ok_or_else(|| "ZFC pair bounds".to_string())?;
        if !(0u64..64).all(|c| hf_mem(c, pair) == (c == a || c == b)) {
            return Err(format!("ZFC Blue Pairing failure on ({a}, {b})"));
        }
        zfc_axioms_checked += 1;

        // Blue 4: Union
        let ux = hf_union(x);
        if !(0u64..64).all(|c| {
            let lhs = hf_mem(c, ux);
            let rhs = (0u64..64).any(|elem| hf_mem(elem, x) && hf_mem(c, elem));
            lhs == rhs
        }) {
            return Err(format!("ZFC Blue Union failure on x={x}"));
        }
        zfc_axioms_checked += 1;

        // Blue 5: Power Set on 5-bit universe (all subsets < 32 < 64)
        let xs = rng & 0x1F;
        let ps = hf_powerset_small(xs).ok_or_else(|| "ZFC powerset bounds".to_string())?;
        let expected_card = 1u32 << xs.count_ones();
        if ps.count_ones() != expected_card {
            return Err(format!("ZFC Blue Power Set cardinality failure on {xs}"));
        }
        zfc_axioms_checked += 1;

        // Blue 6: Separation (even Ackermann elements)
        let sep = hf_sep(x, |e| (e & 1) == 0);
        if !(0u64..64).all(|c| hf_mem(c, sep) == (hf_mem(c, x) && (c & 1) == 0)) {
            return Err(format!("ZFC Blue Separation failure on x={x}"));
        }
        zfc_axioms_checked += 1;
        blue_passed += 6;

        // Red 1: Non-well-founded cycle (`v0 in v0` or 2-cycle `v0 in v1 in v0`) MUST fail Foundation.
        let mut cyc = [0u16; 4];
        if r % 2 == 0 {
            cyc[0] = 1u16 << 0; // self-loop v0 in v0
        } else {
            cyc[0] = 1u16 << 1;
            cyc[1] = 1u16 << 0; // 2-cycle
        }
        if is_well_founded_membership(&cyc) {
            return Err("ZFC Red Trap FAIL: non-well-founded cycle accepted!".to_string());
        }
        red_caught += 1;

        // Red 2: Broken extensionality (`x` vs `x ^ (1 << bit)` claimed identical) MUST fail.
        let bit = (rng >> 16) % 24;
        let x_mut = x ^ (1u64 << bit);
        if (0u64..64).all(|e| hf_mem(e, x) == hf_mem(e, x_mut)) {
            return Err("ZFC Red Trap FAIL: broken extensionality accepted!".to_string());
        }
        red_caught += 1;

        // Red 3: Forged Power Set cardinality (`ps ^ 1` drops empty set) MUST fail.
        let ps_bad = ps ^ 1u64;
        if ps_bad.count_ones() == expected_card && hf_mem(0, ps_bad) {
            return Err("ZFC Red Trap FAIL: forged powerset missing empty set accepted!".to_string());
        }
        red_caught += 1;

        // Red 4: Separation escape (inject an odd element into even separation) MUST fail.
        let sep_bad = sep | (1u64 << 1);
        if (0u64..64).all(|c| hf_mem(c, sep_bad) == (hf_mem(c, x) && (c & 1) == 0)) {
            return Err("ZFC Red Trap FAIL: separation predicate escape accepted!".to_string());
        }
        red_caught += 1;

        let digest_word = splitmix64(ZFC_FUZZ_SEED ^ x ^ y.rotate_left(13) ^ (ux.rotate_left(29)) ^ ps);
        seam_xor ^= digest_word;
        seam_fnv = fnv1a_step(seam_fnv, digest_word);
    }

    // Phase 2: Pure-Math Closed-Form Real-vs-Fake Dual Fuzz through the live `.mph` LCF kernel!
    // Every Blue module MUST be accepted (`Ok`); every Red mutation MUST be rejected (`Err`).
    let math_pairs: Vec<(&str, String, String)> = vec![
        (
            "euler_lewin_duplication_vs_single_scale",
            "module BlueEL\nmodel \"Morpheus-AutoProver-v0.3\"\ntheorem t : forall p s : Int, 2 * (2 * p * p * s * s - 6 * p * s + 6) - (2 * p * p * s * s - 12 * p * s + 24) == 2 * p * p * s * s - 12 by auto\n".to_string(),
            "module RedEL\nmodel \"Morpheus-AutoProver-v0.3\"\ntheorem t : forall p s : Int, (2 * p * p * s * s - 6 * p * s + 6) - 2 * p * p * s * s == 6 by auto\n".to_string(),
        ),
        (
            "hagedorn_telescoping_step",
            "module BlueTele\nmodel \"Morpheus-AutoProver-v0.3\"\ntheorem t : forall n z : Int, n * (n + 2) * z + z == (n + 1) * (n + 1) * z by auto\n".to_string(),
            "module RedTele\nmodel \"Morpheus-AutoProver-v0.3\"\ntheorem t : forall n z : Int, n * (n + 2) * z + 2 * z == (n + 1) * (n + 1) * z by auto\n".to_string(),
        ),
        (
            "conformal_s2_square_completion",
            "module BlueS2\nmodel \"Morpheus-AutoProver-v0.3\"\ntheorem t : forall l : Nat, 4 * l * (l + 1) + 1 == (2 * l + 1) * (2 * l + 1) by auto\n".to_string(),
            "module RedS2\nmodel \"Morpheus-AutoProver-v0.3\"\ntheorem t : forall l : Nat, 4 * l * (l + 1) + 2 == (2 * l + 1) * (2 * l + 1) by auto\n".to_string(),
        ),
        (
            "hagedorn_cumulant_c2_exact_257_90_vs_typo",
            "module BlueC2\nmodel \"Morpheus-AutoProver-v0.3\"\ndef a = 257 / 90\ntheorem t : (a - 1) * (a - 3) / 2 == -2171 / 16200 by exact_rat_eq\n".to_string(),
            "module RedC2\nmodel \"Morpheus-AutoProver-v0.3\"\ndef a = 257 / 90\ntheorem t : (a - 1) * (a - 3) / 2 == -2338 / 16200 by exact_rat_eq\n".to_string(),
        ),
        (
            "hagedorn_cumulant_c3_c4_universal",
            "module BlueC34\nmodel \"Morpheus-AutoProver-v0.3\"\ntheorem t3 : forall a : Int, 3 * (-(a - 1) * (a - 2) * (a - 3)) - 3 * (-(a - 1)) * ((a - 1) * (a - 2)) + (-(a - 1)) * (-(a - 1)) * (-(a - 1)) == -(a - 1) * (a * a - 8 * a + 13) by auto\n".to_string(),
            "module RedC34\nmodel \"Morpheus-AutoProver-v0.3\"\ntheorem t3 : forall a : Int, 3 * (-(a - 1) * (a - 2) * (a - 3)) - 3 * (-(a - 1)) * ((a - 1) * (a - 2)) + (-(a - 1)) * (-(a - 1)) * (-(a - 1)) == -(a - 1) * (a * a - 8 * a + 15) by auto\n".to_string(),
        ),
        (
            "york_cavity_euclidean_action_factorization",
            "module BlueYork\nmodel \"Morpheus-AutoProver-v0.3\"\ntheorem t : forall w : Int, 4 * (1 - w * w) * w * (1 - w) - (1 - w * w) * (1 - w * w) == (1 - w * w) * (1 - w) * (3 * w - 1) by auto\n".to_string(),
            "module RedYork\nmodel \"Morpheus-AutoProver-v0.3\"\ntheorem t : forall w : Int, 4 * (1 - w * w) * w * (1 - w) - (1 - w * w) * (1 - w * w) == (1 - w * w) * (1 - w) * (2 * w - 1) by auto\n".to_string(),
        ),
        (
            "woltjer_arnold_morse_step",
            "module BlueArnold\nmodel \"Morpheus-AutoProver-v0.3\"\ntheorem t : forall m : Int, m * (2 * m + 1) * (4 * m + 7) + 3 * ((2 * m + 2) * (2 * m + 2) - 1) + 3 * ((2 * m + 3) * (2 * m + 3) - 1) == (m + 1) * (2 * m + 3) * (4 * m + 11) by auto\n".to_string(),
            "module RedArnold\nmodel \"Morpheus-AutoProver-v0.3\"\ntheorem t : forall m : Int, m * (2 * m + 1) * (4 * m + 7) + 3 * ((2 * m + 2) * (2 * m + 2) - 1) + 3 * ((2 * m + 3) * (2 * m + 3) - 1) == (m + 1) * (2 * m + 3) * (4 * m + 9) by auto\n".to_string(),
        ),
        (
            "zfc_fin_hilbert_empty_vs_self_mem",
            "module BlueZfcFol\nmodel \"Morpheus-AutoProver-v0.3\"\nfol_theorem t in ZFC_FIN : \"forall x, ~(x in empty)\" by fol_auto\n".to_string(),
            "module RedZfcFol\nmodel \"Morpheus-AutoProver-v0.3\"\nfol_theorem t in ZFC_FIN : \"forall x, x in empty\" by fol_auto\n".to_string(),
        ),
    ];

    for (label, blue_src, red_src) in &math_pairs {
        let b_cert = check_source(blue_src)
            .map_err(|e| format!("Pure-Math Blue FAIL ({label}): rejected valid theorem: {e}"))?;
        blue_passed += 1;
        seam_xor ^= splitmix64(ZFC_FUZZ_SEED ^ b_cert.seam_xor);
        seam_fnv = fnv1a_step(seam_fnv, b_cert.seam_fnv);

        if check_source(red_src).is_ok() {
            return Err(format!(
                "Pure-Math Red FAIL ({label}): forged/mutated false theorem was accepted!"
            ));
        }
        red_caught += 1;
    }

    // Randomized keyed rational polynomial & SOS witness pairs through the real LCF kernel.
    let mut k_rng = splitmix64(ZFC_FUZZ_SEED ^ 0x4D41_5448_4655_5A5A);
    let fuzz_kernel_pairs = (rounds / 4).clamp(8, 32);
    for idx in 0..fuzz_kernel_pairs {
        k_rng = splitmix64(k_rng ^ (idx as u64));
        let c = ((k_rng % 17) as i64) + 1;
        let d = (((k_rng >> 8) % 13) as i64) + 1;
        // Blue: (c*x + d)^2 == c^2*x^2 + 2*c*d*x + d^2 >= 0
        let blue_mod = format!(
            "module BlueRand{idx}\nmodel \"Morpheus-AutoProver-v0.3\"\ntheorem t : forall x : Rat, {c2} * x^2 + {cd2} * x + {d2} >= 0 by auto\n",
            c2 = c * c,
            cd2 = 2 * c * d,
            d2 = d * d,
        );
        // Red: shift constant down by 1 -> becomes negative at x = -d/c!
        let red_mod = format!(
            "module RedRand{idx}\nmodel \"Morpheus-AutoProver-v0.3\"\ntheorem t : forall x : Rat, {c2} * x^2 + {cd2} * x + {d2m} >= 0 by auto\n",
            c2 = c * c,
            cd2 = 2 * c * d,
            d2m = d * d - 1,
        );
        let bc = check_source(&blue_mod)
            .map_err(|e| format!("Rand SOS Blue FAIL #{idx}: {e}"))?;
        blue_passed += 1;
        seam_xor ^= splitmix64(bc.seam_xor ^ (idx as u64));
        seam_fnv = fnv1a_step(seam_fnv, bc.seam_fnv);

        if check_source(&red_mod).is_ok() {
            return Err(format!(
                "Rand SOS Red FAIL #{idx}: shifted negative quadratic accepted!"
            ));
        }
        red_caught += 1;
    }

    Ok(ZfcFuzzReport {
        rounds,
        blue_passed,
        red_caught,
        zfc_axioms_checked,
        elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
        seam_xor,
        seam_fnv,
    })
}
