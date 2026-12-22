// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
#![forbid(unsafe_code)]
#![forbid(deprecated)]
#![forbid(non_ascii_idents)]

use morpheus_ci_lattice::{
    audit_cve_deprecated_backdoor, audit_elf_hardening, audit_model_allowlist, audit_pdf_safety,
    audit_tex_safety, compute_lattice_seam_digest, find_repo_root, run_benchmark, run_self_test,
    sha256_hex, CasStore, Level, PaperFormatPolicy, Sha256Hasher, EXPECTED_LATTICE_FNV,
    EXPECTED_LATTICE_XOR,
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
    let bad_tex = "\\usepackage{xurl}\n\\usepackage{times}\n\\pdfinfo{/Producer ()}\n\\write18{ls}\n\\nolinkurl{abc}\n";
    let errs = audit_tex_safety(bad_tex, PaperFormatPolicy::STRICT);
    assert!(errs.len() >= 5, "expected >=5 strict TeX errors, got {errs:?}");

    let clean_tex = "\\documentclass{amsart}\n\\ifdefined\\pdfinfo\\pdfinfo{/Producer () /Creator ()}\\fi\n\\begin{document}OK\\end{document}\n";
    assert!(audit_tex_safety(clean_tex, PaperFormatPolicy::STRICT).is_empty());

    let bad_pdf = b"%PDF-1.5\n1 0 obj << /JavaScript (x) /Type /ObjStm >> endobj\n";
    let pdf_errs = audit_pdf_safety(bad_pdf, PaperFormatPolicy::STRICT);
    assert!(pdf_errs.len() >= 2, "expected >=2 strict PDF errors, got {pdf_errs:?}");

    let clean_pdf = b"%PDF-1.4\n1 0 obj << /Type /Catalog >> endobj\n";
    assert!(audit_pdf_safety(clean_pdf, PaperFormatPolicy::STRICT).is_empty());
}

#[test]
fn test_cve_deprecation_backdoor_and_elf_floor() {
    assert!(audit_model_allowlist("Gemini 4 Neon").is_ok());
    assert!(audit_model_allowlist("Morpheus-AutoProver-v0.1").is_ok());
    assert!(audit_model_allowlist("Claude 3.7").is_err());
    assert!(audit_model_allowlist("Grok Bot").is_err());

    let bad_src = "#[allow(deprecated)]\nlet p = tempfile.mktemp;\nlet c = LD_PRELOAD;\nlet w = \"tauceti-fleet\";\n";
    let errs = audit_cve_deprecated_backdoor("probe.rs", bad_src);
    assert!(errs.len() >= 4, "expected >=4 CVE/backdoor/model hits, got {errs:?}");
    assert!(audit_cve_deprecated_backdoor("ok.rs", "pub fn ok(x: u64) -> u64 { x }\n").is_empty());

    let mut bad_elf = vec![0u8; 128];
    bad_elf[0..4].copy_from_slice(b"\x7fELF");
    bad_elf[4] = 2;
    bad_elf[5] = 1;
    bad_elf[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
    bad_elf[32..40].copy_from_slice(&64u64.to_le_bytes());
    bad_elf[54..56].copy_from_slice(&56u16.to_le_bytes());
    bad_elf[56..58].copy_from_slice(&1u16.to_le_bytes());
    bad_elf[64..68].copy_from_slice(&0x6474_e551u32.to_le_bytes()); // PT_GNU_STACK
    bad_elf[68..72].copy_from_slice(&7u32.to_le_bytes()); // PF_X set
    assert!(audit_elf_hardening(&bad_elf, "bad.elf").is_err());
}

#[test]
fn test_full_ci_lattice_self_test_and_benchmark() {
    let root = find_repo_root(None).expect("find Morpheus root");
    let msg = run_self_test(&root).expect("CI lattice self-test must pass");
    assert!(msg.contains("Apache-2.0 CI Lattice PASS"));
    let bench = run_benchmark().expect("zero-copy benchmark must pass");
    assert!(bench.contains("hash_heap_copy=0 B"));
}
