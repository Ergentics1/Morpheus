// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]
#![forbid(deprecated)]
#![forbid(non_ascii_idents)]

use morpheus_zenodo_publisher::{find_repo_root, run_self_test};

#[test]
fn zenodo_rust_19_paper_and_18_edge_traps_pass() {
    let root = find_repo_root().expect("locate repo root");
    let s1 = run_self_test(&root).expect("Zenodo Rust self-test (run 1)");
    let s2 = run_self_test(&root).expect("Zenodo Rust self-test (run 2)");
    assert_eq!(s1.papers_verified, 19);
    assert_eq!(s1.traps_passed, 18);
    assert_ne!(s1.payload_xor, 0);
    assert_ne!(s1.pdf_sha_xor, 0);
    assert_ne!(s1.pdf_md5_xor, 0);
    assert_ne!(s1.tar_sha_xor, 0);
    assert_ne!(s1.tar_md5_xor, 0);
    assert_eq!(s1.papers_verified, s2.papers_verified);
    assert_eq!(s1.traps_passed, s2.traps_passed);
    assert_eq!(s1.payload_xor, s2.payload_xor);
    assert_eq!(s1.pdf_sha_xor, s2.pdf_sha_xor);
    assert_eq!(s1.pdf_md5_xor, s2.pdf_md5_xor);
    assert_eq!(s1.tar_sha_xor, s2.tar_sha_xor);
    assert_eq!(s1.tar_md5_xor, s2.tar_md5_xor);
}
