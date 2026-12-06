// SPDX-License-Identifier: Apache-2.0
#![forbid(unsafe_code)]

use morpheus_ci_lattice::{
    audit_pdf_safety, audit_tex_safety, compute_lattice_seam_digest, find_repo_root, run_benchmark,
    run_self_test, sha256_hex, CasStore, Level, PaperFormatPolicy, Sha256Hasher,
    EXPECTED_LATTICE_FNV, EXPECTED_LATTICE_XOR,
};

#[test]
fn test_sha256_nist_and_streaming_zero_copy() {
    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    let msg = b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
    let expected = "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1";
    assert_eq!(sha256_hex(msg), expected);
    for step in [1usize, 7, 13, 63, 64, 65] {
        let mut h = Sha256Hasher::new();
        for chunk in msg.chunks(step) {
            h.update(chunk);
        }
        assert_eq!(h.finalize_hex(), expected);
    }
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
fn test_zero_unsafe_paper_formatting_gate() {
    let bad_tex = "\\usepackage{xurl}\n\\pdfinfo{/Producer ()}\n\\write18{ls}\n\\nolinkurl{abc}\n";
    let errs = audit_tex_safety(bad_tex, PaperFormatPolicy::STRICT);
    assert!(errs.len() >= 4, "expected >=4 strict TeX errors, got {errs:?}");

    let clean_tex = "\\documentclass{amsart}\n\\ifdefined\\pdfinfo\\pdfinfo{/Producer () /Creator ()}\\fi\n\\begin{document}OK\\end{document}\n";
    assert!(audit_tex_safety(clean_tex, PaperFormatPolicy::STRICT).is_empty());

    let bad_pdf = b"%PDF-1.5\n1 0 obj << /JavaScript (x) /Type /ObjStm >> endobj\n";
    let pdf_errs = audit_pdf_safety(bad_pdf, PaperFormatPolicy::STRICT);
    assert!(pdf_errs.len() >= 2, "expected >=2 strict PDF errors, got {pdf_errs:?}");

    let clean_pdf = b"%PDF-1.4\n1 0 obj << /Type /Catalog >> endobj\n";
    assert!(audit_pdf_safety(clean_pdf, PaperFormatPolicy::STRICT).is_empty());
}

#[test]
fn test_full_ci_lattice_self_test_and_benchmark() {
    let root = find_repo_root(None).expect("find Morpheus root");
    let msg = run_self_test(&root).expect("CI lattice self-test must pass");
    assert!(msg.contains("Apache-2.0 CI Lattice PASS"));
    let bench = run_benchmark().expect("zero-copy benchmark must pass");
    assert!(bench.contains("hash_heap_copy=0 B"));
}
