// SPDX-License-Identifier: Apache-2.0
#![forbid(unsafe_code)]

use morpheus_ci_lattice::{
    compute_lattice_seam_digest, find_repo_root, run_self_test, sha256_hex, CasStore, Level,
    EXPECTED_LATTICE_FNV, EXPECTED_LATTICE_XOR,
};

#[test]
fn test_sha256_nist_vector() {
    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
}

#[test]
fn test_lattice_four_plane_seam_parity() {
    let (xor_acc, fnv_acc) = compute_lattice_seam_digest();
    assert_eq!(xor_acc, EXPECTED_LATTICE_XOR);
    assert_eq!(fnv_acc, EXPECTED_LATTICE_FNV);
}

#[test]
fn test_noninterference_and_cas_sealing() {
    let mut cas = CasStore::new();
    let a0 = cas.ingest_untrusted("probe.txt", b"morpheus-lattice");
    assert!(cas.promote(&a0, Level::L3FormalKernel, "illegal").is_err());
    assert!(cas.promote(&a0, Level::L4Sealed, "illegal").is_err());
    let a1 = cas.promote(&a0, Level::L1Sanitized, "s1").unwrap();
    let a2 = cas.promote(&a1, Level::L2Deterministic, "s2").unwrap();
    let a3 = cas.promote(&a2, Level::L3FormalKernel, "s3").unwrap();
    let a4 = cas.promote(&a3, Level::L4Sealed, "s4").unwrap();
    assert!(cas.promote(&a4, Level::L0Untrusted, "downgrade").is_err());
    assert!(cas.merkle_receipt(&[a3]).is_err());
    assert_eq!(cas.merkle_receipt(&[a4]).unwrap().len(), 64);
}

#[test]
fn test_full_ci_lattice_self_test() {
    let root = find_repo_root(None).expect("find Morpheus root");
    let msg = run_self_test(&root).expect("CI lattice self-test must pass");
    assert!(msg.contains("Apache-2.0 CI Lattice PASS"));
}
