//! Integration tests for Morpheus Five-Language Forbid-Unsafe-Code Auditor (CI-16, MIT License).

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
    assert_eq!(report.gates.len(), 11, "Expected 11 gates (S1..S10 + TRAPS_14)");
}

#[test]
fn test_four_plane_security_lattice_digest_exact() {
    let (xor_d, fnv_d, order_inv) = compute_lattice_seam_digest(0x4D4F_5250_4C41_5431);
    assert!(order_inv, "Lattice XOR digest must be order-invariant");
    assert_eq!(xor_d, 0x1ffc_0112_b2e5_a2b0);
    assert_eq!(fnv_d, 0x3d18_421b_0d20_af14);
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
