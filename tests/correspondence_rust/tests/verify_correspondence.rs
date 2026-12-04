#![forbid(unsafe_code)]

use morpheus_correspondence_audit::{
    find_repo_root, fnv1a64_u64s, kernel_k1_nauru_ihara, kernel_k2_flux_twisted,
    kernel_k3_winding_edgeworth, kernel_k4_hopf_shape, kernel_k5_cancellation_free,
    kernel_k6_detemple_euler, kernel_k7_algebraic_euler, kernel_k8_fejer_riesz, parse_json,
    render_markdown, run_all_kernels, run_self_test, sha256_hex, xor_u64s,
};
use std::fs;

#[test]
fn all_eight_correspondence_kernels_pass() {
    assert!(kernel_k1_nauru_ihara().is_ok());
    assert!(kernel_k2_flux_twisted().is_ok());
    assert!(kernel_k3_winding_edgeworth().is_ok());
    assert!(kernel_k4_hopf_shape().is_ok());
    assert!(kernel_k5_cancellation_free().is_ok());
    assert!(kernel_k6_detemple_euler().is_ok());
    assert!(kernel_k7_algebraic_euler().is_ok());
    assert!(kernel_k8_fejer_riesz().is_ok());
}

#[test]
fn order_invariant_seam_digest_matches_canonical() {
    let (summaries, recs) = run_all_kernels().expect("K1..K8 must pass");
    assert_eq!(summaries.len(), 8);
    assert_eq!(recs.len(), 402);
    let rev: Vec<u64> = recs.iter().copied().rev().collect();
    assert_eq!(xor_u64s(&recs), xor_u64s(&rev));
    assert_eq!(xor_u64s(&recs), 0x07db_eeae_37a5_4b3e);
    assert_eq!(fnv1a64_u64s(&recs), 0x19ea_c465_0afa_0d2c);
}

#[test]
fn full_cp1_to_cp6_and_byte_exact_markdown_parity() {
    let root = find_repo_root(None).expect("locate Morpheus root");
    let msg = run_self_test(&root, true).expect("CP1..CP6 must pass");
    assert!(msg.contains("6/6 gates PASS"));
    let raw = fs::read_to_string(root.join("data/correspondence/correspondence_ledger.json")).unwrap();
    let ledger = parse_json(&raw).unwrap();
    let rendered = render_markdown(&ledger).unwrap();
    let disk = fs::read_to_string(root.join("CORRESPONDENCE_LEDGER.md")).unwrap();
    assert_eq!(sha256_hex(rendered.as_bytes()), sha256_hex(disk.as_bytes()));
}
