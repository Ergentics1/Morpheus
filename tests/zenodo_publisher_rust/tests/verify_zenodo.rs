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
    let summary = run_self_test(&root).expect("Zenodo Rust self-test");
    assert_eq!(summary.papers_verified, 19);
    assert_eq!(summary.traps_passed, 18);
    assert_eq!(summary.payload_xor, 0x1d61_fdf8_378c_f955);
    assert_eq!(summary.pdf_sha_xor, 0x083a_81f5_2371_007e);
    assert_eq!(summary.pdf_md5_xor, 0x95ae_721e_2b35_43ad);
    assert_eq!(summary.tar_sha_xor, 0xeadf_b376_25aa_e473);
    assert_eq!(summary.tar_md5_xor, 0xf6b9_f1e1_0a38_f8f7);
}
