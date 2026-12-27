// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
//! Integration tests for Morpheus Seven-Plane Forbid-Unsafe-Code Auditor & LEGION Clean-Room Matrix (CI-16).

#![forbid(unsafe_code)]
#![forbid(deprecated)]
#![forbid(non_ascii_idents)]

use morpheus_safety_rust::{
    compute_lattice_seam_digest, discover_repo_root, emit_safety_ledger_md, run_self_test,
    sha256_hex,
};

#[test]
fn test_ci16_all_seven_planes_lattice_threat_sweep_and_traps() {
    let root = discover_repo_root().expect("discover Morpheus repo root");
    let report = run_self_test(&root, true).expect("run CI-16 self-test");
    assert!(report.ok, "CI-16 failed: {}", report.summary);
    assert!(report.order_invariant, "SplitMix64 XOR seam must be order-invariant");
    assert_eq!(report.gates.len(), 12, "Expected 12 gates (S1..S11 + TRAPS_20)");
}

#[test]
fn test_four_plane_security_lattice_digest_exact() {
    let (xor_d, fnv_d, order_inv) = compute_lattice_seam_digest(0x4D4F_5250_4C41_5431);
    assert!(order_inv, "Lattice XOR digest must be order-invariant");
    assert_eq!(xor_d, 0x7595_0c92_efd3_5aae);
    assert_eq!(fnv_d, 0xbd42_2c36_0c18_531f);
}

#[test]
fn test_safety_ledger_md_byte_exact_parity() {
    let root = discover_repo_root().expect("discover Morpheus repo root");
    let emitted = emit_safety_ledger_md(&root).expect("emit SAFETY_LEDGER.md");
    let disk = std::fs::read_to_string(root.join("SAFETY_LEDGER.md")).expect("read SAFETY_LEDGER.md");
    assert_eq!(
        sha256_hex(emitted.as_bytes()),
        sha256_hex(disk.as_bytes()),
        "SAFETY_LEDGER.md on disk must match Pure Rust emitter byte-for-byte"
    );
}

#[test]
fn test_sha256_nist_abc_vector() {
    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
}

#[test]
fn test_legion_in_silico_cleanroom_matrix() {
    let root = discover_repo_root().expect("discover Morpheus repo root");
    let r1 = morpheus_safety_rust::legion_matrix::run_legion_matrix(&root).expect("matrix run 1");
    let r2 = morpheus_safety_rust::legion_matrix::run_legion_matrix(&root).expect("matrix run 2");
    assert!(r1.ok, "LEGION clean-room matrix failed");
    assert_eq!(r1.morpheus_tp, 24);
    assert_eq!(r1.morpheus_fn, 0);
    assert_eq!(r1.morpheus_fp, 0);
    assert_eq!(r1.morpheus_tn, 24);
    assert!(r1.naive_fn >= 18, "naive flat denylist must miss expansion/codename/IO/dynload/prompt/TeX/Python-sabotage bypasses");
    assert!(r1.shell_script_files.is_empty(), "zero .sh policy scripts allowed in repo");
    assert_eq!(r1.seam_xor, r2.seam_xor);
    assert_eq!(r1.seam_fnv, r2.seam_fnv);
}
