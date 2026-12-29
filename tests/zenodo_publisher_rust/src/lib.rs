// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]
#![forbid(deprecated)]
#![forbid(non_ascii_idents)]

//! Pure zero-crate Rust Edition 2024 Zenodo Per-Paper Preprint Preflight,
//! Sealed Bundle Compiler, and Fail-Loud Transport State Machine (`E01`-`E18`).

pub mod bundle;
pub mod crypto;
pub mod json;
pub mod latex;
pub mod transport;

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use crate::bundle::{
    BundlePolicy, SealedUploadPlan, build_zenodo_metadata, finalize_sealed_plan,
    inspect_pdf_cleanliness, load_registry, make_sealed_file, seal_upload_plan,
};
use crate::crypto::{
    build_deterministic_stored_zip, fnv1a64_bytes, sha256_hex, validate_stored_hexagon_zip,
    wire_md5_hex,
};
use crate::transport::{
    FsmState, HttpMethod, MockZenodoTransport, TransportError, TransportFsm, TransportPolicy,
    sanitize_zenodo_text,
};

#[derive(Debug, Clone)]
pub struct SelfTestSummary {
    pub papers_verified: usize,
    pub payload_xor: u64,
    pub pdf_sha_xor: u64,
    pub pdf_md5_xor: u64,
    pub tar_sha_xor: u64,
    pub tar_md5_xor: u64,
    pub plan_xor: u64,
    pub total_bytes_triad: usize,
    pub total_bytes_pdf_only: usize,
    pub traps_passed: usize,
    pub traps_total: usize,
    pub repo_doi: String,
    pub elapsed_ms: f64,
}

#[derive(Debug, Clone)]
pub struct BenchReport {
    pub iters: usize,
    pub papers_per_iter: usize,
    pub policy: BundlePolicy,
    pub total_ms: f64,
    pub ms_per_iter: f64,
    pub us_per_paper: f64,
    pub bytes_processed_per_iter: usize,
    pub throughput_mbs: f64,
    pub payload_xor: u64,
    pub pdf_md5_xor: u64,
    pub tar_md5_xor: u64,
}

pub fn find_repo_root() -> Result<PathBuf, String> {
    let mut cur = std::env::current_dir().map_err(|e| format!("cwd: {e}"))?;
    for _ in 0..8 {
        if cur.join("data/zenodo/paper_dois.json").is_file() {
            return Ok(cur);
        }
        if !cur.pop() {
            break;
        }
    }
    Err("Could not locate repository root containing data/zenodo/paper_dois.json".into())
}

fn verify_crypto_vectors() -> Result<(), String> {
    if sha256_hex(b"abc") != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" {
        return Err("SHA-256 NIST vector 'abc' mismatch".into());
    }
    if sha256_hex(b"") != "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" {
        return Err("SHA-256 NIST vector '' mismatch".into());
    }
    if wire_md5_hex(b"abc") != "900150983cd24fb0d6963f7d28e17f72" {
        return Err("MD5 RFC 1321 vector 'abc' mismatch".into());
    }
    if wire_md5_hex(b"") != "d41d8cd98f00b204e9800998ecf8427e" {
        return Err("MD5 RFC 1321 vector '' mismatch".into());
    }
    Ok(())
}

pub fn run_self_test(root: &Path) -> Result<SelfTestSummary, String> {
    let t0 = Instant::now();
    verify_crypto_vectors()?;

    let reg_path = root.join("data/zenodo/paper_dois.json");
    let reg = load_registry(&reg_path)?;
    if reg.papers.len() < 19 {
        return Err(format!("Expected >= 19 canonical papers, found {}", reg.papers.len()));
    }

    let mut payload_xor: u64 = 0;
    let mut pdf_sha_xor: u64 = 0;
    let mut pdf_md5_xor: u64 = 0;
    let mut tar_sha_xor: u64 = 0;
    let mut tar_md5_xor: u64 = 0;
    let mut plan_xor: u64 = 0;
    let mut total_bytes_triad: usize = 0;
    let mut total_bytes_pdf_only: usize = 0;
    let mut first_plan: Option<SealedUploadPlan> = None;

    for entry in &reg.papers {
        // Z2 + Z6: Build twice and confirm bit-exact determinism
        let p1 = build_zenodo_metadata(root, entry, &reg.repo_meta, &reg.papers)?.to_canonical_json();
        let p2 = build_zenodo_metadata(root, entry, &reg.repo_meta, &reg.papers)?.to_canonical_json();
        if p1 != p2 {
            return Err(format!("Z6 FAIL: nondeterministic metadata JSON on {}", entry.slug));
        }

        // Z4: Seal triad (3 files) and verify TOCTOU integrity
        let plan_triad = seal_upload_plan(root, &reg, entry, BundlePolicy::Triad)?;
        plan_triad.verify_no_midrun_mutation(&reg_path)?;
        if plan_triad.files.len() != 3 {
            return Err(format!("Z4 FAIL: triad expected 3 files for {}", entry.slug));
        }
        payload_xor ^= plan_triad.payload_fnv64;
        pdf_sha_xor ^= fnv1a64_bytes(plan_triad.files[0].sha256.as_bytes());
        pdf_md5_xor ^= fnv1a64_bytes(plan_triad.files[0].md5.as_bytes());
        tar_sha_xor ^= fnv1a64_bytes(plan_triad.files[1].sha256.as_bytes());
        tar_md5_xor ^= fnv1a64_bytes(plan_triad.files[1].md5.as_bytes());
        plan_xor ^= fnv1a64_bytes(plan_triad.plan_sha256.as_bytes());
        total_bytes_triad += plan_triad.total_bytes;

        // Also validate pdf-only policy (1 file)
        let plan_pdf = seal_upload_plan(root, &reg, entry, BundlePolicy::PdfOnly)?;
        if plan_pdf.files.len() != 1 {
            return Err(format!("Z4 FAIL: pdf-only expected 1 file for {}", entry.slug));
        }
        total_bytes_pdf_only += plan_pdf.total_bytes;

        if first_plan.is_none() {
            first_plan = Some(plan_triad);
        }
    }

    let sample_plan = first_plan.ok_or("No papers in registry")?;
    let traps_passed = run_18_edge_traps(root, &reg, &sample_plan)?;
    if traps_passed != 18 {
        return Err(format!("Edge traps failed: {traps_passed}/18"));
    }

    Ok(SelfTestSummary {
        papers_verified: reg.papers.len(),
        payload_xor,
        pdf_sha_xor,
        pdf_md5_xor,
        tar_sha_xor,
        tar_md5_xor,
        plan_xor,
        total_bytes_triad,
        total_bytes_pdf_only,
        traps_passed,
        traps_total: 18,
        repo_doi: reg.repo_meta.version_doi.clone(),
        elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
    })
}

fn splitmix64(x: u64) -> u64 {
    let mut z = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

pub fn run_fleet_verdict(root: &Path) -> Result<(usize, usize, u64), String> {
    verify_crypto_vectors()?;
    let reg_path = root.join("data/zenodo/paper_dois.json");
    let reg = load_registry(&reg_path)?;
    if reg.papers.len() < 19 {
        return Err(format!(
            "Expected >= 19 canonical papers, found {}",
            reg.papers.len()
        ));
    }
    let last_idx = reg.papers.len() - 1;
    for (idx, entry) in reg.papers.iter().enumerate() {
        let p1 = build_zenodo_metadata(root, entry, &reg.repo_meta, &reg.papers)?.to_canonical_json();
        if idx == 0 || idx == last_idx {
            let p2 = build_zenodo_metadata(root, entry, &reg.repo_meta, &reg.papers)?.to_canonical_json();
            if p1 != p2 {
                return Err(format!(
                    "Z6 FAIL: nondeterministic metadata JSON on {}",
                    entry.slug
                ));
            }
        }
    }
    let sample_plan = seal_upload_plan(root, &reg, &reg.papers[0], BundlePolicy::PdfOnly)?;
    sample_plan.verify_no_midrun_mutation(&reg_path)?;
    if sample_plan.files.len() != 1 {
        return Err("Z4 FAIL: pdf-only expected 1 file".into());
    }
    let (traps_passed, trap_xor) = run_18_edge_traps_detailed(root, &reg, &sample_plan)?;
    if traps_passed != 18 {
        return Err(format!("Edge traps failed: {traps_passed}/18"));
    }
    Ok((traps_passed, 18, trap_xor))
}

fn run_18_edge_traps(
    root: &Path,
    reg: &crate::bundle::ZenodoRegistry,
    sample_plan: &SealedUploadPlan,
) -> Result<usize, String> {
    Ok(run_18_edge_traps_detailed(root, reg, sample_plan)?.0)
}

fn run_18_edge_traps_detailed(
    root: &Path,
    reg: &crate::bundle::ZenodoRegistry,
    sample_plan: &SealedUploadPlan,
) -> Result<(usize, u64), String> {
    let mut caught = 0usize;
    let mut state: u64 = 0x5A45_4E4F_444F_3138;
    let mut acc: u64 = 0;
    let mut record = |name: &str, ok: bool| {
        if ok {
            caught += 1;
            state = splitmix64(state ^ fnv1a64_bytes(name.as_bytes()));
            acc ^= state;
        }
    };
    let base = &reg.papers[0];

    // E01: AI author rejected
    let mut e01 = base.clone();
    e01.author = "Ergentics and Gemini 4 Neon".into();
    record(
        "E01_AI_AUTHOR_REJECT",
        build_zenodo_metadata(root, &e01, &reg.repo_meta, &reg.papers).is_err(),
    );

    // E02: Raw \texorpdfstring macro in title rejected
    let mut e02 = base.clone();
    e02.title = "Title with \\texorpdfstring{$x$}{x} leak".into();
    record(
        "E02_TEXORPDFSTRING_LEAK_REJECT",
        build_zenodo_metadata(root, &e02, &reg.repo_meta, &reg.papers).is_err(),
    );

    // E03: Unmapped \calX macro in title rejected
    let mut e03 = base.clone();
    e03.title = "Title with unmapped \\calX custom macro".into();
    record(
        "E03_UNMAPPED_MACRO_REJECT",
        build_zenodo_metadata(root, &e03, &reg.repo_meta, &reg.papers).is_err(),
    );

    // E04: Invalid ISO date rejected
    let mut e04 = base.clone();
    e04.publication_date = "November 2026".into();
    record(
        "E04_INVALID_ISO_DATE_REJECT",
        build_zenodo_metadata(root, &e04, &reg.repo_meta, &reg.papers).is_err(),
    );

    // E05: >10 keywords rejected
    let mut e05 = base.clone();
    e05.keywords = (0..11).map(|i| format!("tag-{i}")).collect();
    record(
        "E05_TOO_MANY_KEYWORDS_REJECT",
        build_zenodo_metadata(root, &e05, &reg.repo_meta, &reg.papers).is_err(),
    );

    // E06: Palomar ID / URL mismatch rejected
    let mut e06 = base.clone();
    e06.palomar_id = Some("PALOMAR-2026-12-04-000029".into());
    e06.palomar_url = Some(
        "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000102&version=1".into(),
    );
    record(
        "E06_PALOMAR_ID_URL_MISMATCH_REJECT",
        build_zenodo_metadata(root, &e06, &reg.repo_meta, &reg.papers).is_err(),
    );

    // E07: Invalid Morpheus archive DOI rejected
    let mut bad_repo = reg.repo_meta.clone();
    bad_repo.version_doi = "not-a-doi".into();
    record(
        "E07_INVALID_REPO_DOI_REJECT",
        build_zenodo_metadata(root, base, &bad_repo, &reg.papers).is_err(),
    );

    // E08: Active PDF /JavaScript token rejected
    record(
        "E08_PDF_ACTIVE_JAVASCRIPT_REJECT",
        inspect_pdf_cleanliness(b"%PDF-1.5\n1 0 obj<</JavaScript (alert(1))>>endobj\n", "trap.pdf", 0).is_err(),
    );

    // E09: Forbidden .bbl member inside Hexagon ZIP rejected
    let mut bad_zip_files = BTreeMap::new();
    bad_zip_files.insert("main.tex".into(), b"\\documentclass{article}".to_vec());
    bad_zip_files.insert("main.bbl".into(), b"\\begin{thebibliography}".to_vec());
    let bad_zip = build_deterministic_stored_zip(&bad_zip_files);
    record(
        "E09_HEXAGON_ZIP_BBL_MEMBER_REJECT",
        validate_stored_hexagon_zip(&bad_zip).is_err(),
    );

    // E10: Token, Bearer, access_token=, query-string, and newline redaction
    let redacted = sanitize_zenodo_text(
        "Bearer tok_secret_999 https://zenodo.org/api/deposit?access_token=tok_secret_999\nline2",
        "tok_secret_999",
        450,
    );
    record(
        "E10_SECRET_TOKEN_REDACTION",
        !redacted.contains("tok_secret_999")
            && !redacted.contains("access_token=")
            && !redacted.contains('\n')
            && redacted.contains("Bearer [REDACTED]"),
    );

    // E11: Mid-run TOCTOU file mutation detected before any transport
    let tmp_dir = std::env::temp_dir().join(format!(
        "morpheus-zenodo-toctou-{}-{}",
        std::process::id(),
        sample_plan.payload_fnv64
    ));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).map_err(|e| format!("mkdir tmp: {e}"))?;
    let mut_reg = tmp_dir.join("paper_dois.json");
    let mut_pdf = tmp_dir.join("paper.pdf");
    let orig_reg_bytes = b"{\"schema_version\":\"1.0.0\"}";
    let orig_pdf_bytes = b"%PDF-1.4\n1 0 obj<<>>endobj\n";
    fs::write(&mut_reg, orig_reg_bytes).map_err(|e| format!("write reg: {e}"))?;
    fs::write(&mut_pdf, orig_pdf_bytes).map_err(|e| format!("write pdf: {e}"))?;
    let f_sealed = make_sealed_file("paper.pdf".into(), Some(mut_pdf.clone()), orig_pdf_bytes.to_vec())?;
    let mut_plan = finalize_sealed_plan(
        "toctou-test".into(),
        "Test".into(),
        "1.0.0".into(),
        BundlePolicy::PdfOnly,
        sha256_hex(orig_reg_bytes),
        "{}".into(),
        0,
        vec![f_sealed],
    )?;
    // Mutate PDF byte mid-run after sealing
    fs::write(&mut_pdf, b"%PDF-1.4\n1 0 obj<<>>endobj!\n").map_err(|e| format!("mutate pdf: {e}"))?;
    let e11_err = mut_plan.verify_no_midrun_mutation(&mut_reg).err().unwrap_or_default();
    record("E11_MIDRUN_TOCTOU_FILE_MUTATION", e11_err.contains("E_MIDRUN_MUTATION"));

    // E12: Mid-run registry drift detected before any transport
    fs::write(&mut_pdf, orig_pdf_bytes).map_err(|e| format!("restore pdf: {e}"))?;
    fs::write(&mut_reg, b"{\"schema_version\":\"1.0.0\",\"drifted\":true}")
        .map_err(|e| format!("mutate reg: {e}"))?;
    let e12_err = mut_plan.verify_no_midrun_mutation(&mut_reg).err().unwrap_or_default();
    let _ = fs::remove_dir_all(&tmp_dir);
    record("E12_MIDRUN_REGISTRY_DRIFT", e12_err.contains("E_REGISTRY_DRIFT"));

    // E13: Non-idempotent POST retry forbidden + POST 504 fails loud in 1 shot (0 duplicate drafts)
    let bad_pol = TransportPolicy {
        post_max_attempts: 2,
        retry_idempotent: true,
        idempotent_max_attempts: 3,
    };
    let pol_rejected = bad_pol
        .validate()
        .err()
        .unwrap_or_default()
        .contains("E_POST_RETRY_FORBIDDEN");
    let mut mock_post504 = MockZenodoTransport::new(30_000_000);
    mock_post504.inject_fault(
        HttpMethod::Post,
        "/deposit/depositions",
        TransportError::Http {
            code: 504,
            body: "Gateway Time-out".into(),
        },
    );
    let mut fsm_post504 = TransportFsm::new(TransportPolicy::idempotent_retry_only(3)?)?;
    let rep_post504 = fsm_post504.run_draft(&mut mock_post504, sample_plan);
    record(
        "E13_POST_SINGLE_SHOT_NO_RETRY",
        pol_rejected
            && rep_post504.post_calls == 1
            && rep_post504.bytes_uploaded == 0
            && mock_post504.created_drafts_total == 0
            && rep_post504.final_state == FsmState::HaltedFailLoud
            && rep_post504
                .error
                .as_deref()
                .unwrap_or("")
                .contains("E_POST_SINGLE_SHOT"),
    );

    // E14: Upload-before-metadata structurally rejected by FSM guard
    let mut fsm_order = TransportFsm::new(TransportPolicy::strict_fail_loud())?;
    fsm_order.state = FsmState::DraftCreated(30_000_001);
    record(
        "E14_UPLOAD_BEFORE_METADATA_GUARD",
        fsm_order
            .guard_upload_order()
            .err()
            .unwrap_or_default()
            .contains("E_UPLOAD_BEFORE_METADATA"),
    );

    // E15: Excessive files (4 in triad / 2 in pdf-only), duplicate filenames, and 0-byte file rejected
    let sf1 = make_sealed_file("a.pdf".into(), None, b"%PDF-1.4\n".to_vec())?;
    let sf2 = make_sealed_file("b.tar.gz".into(), None, b"tar".to_vec())?;
    let sf3 = make_sealed_file("c.zip".into(), None, b"zip".to_vec())?;
    let sf4 = make_sealed_file("extra.bin".into(), None, b"extra".to_vec())?;
    let dup1 = make_sealed_file("a.pdf".into(), None, b"%PDF-1.4\n".to_vec())?;
    let rej_4_triad = finalize_sealed_plan(
        "s".into(), "p".into(), "1.0.0".into(), BundlePolicy::Triad,
        "0".into(), "{}".into(), 0, vec![sf1.clone(), sf2.clone(), sf3.clone(), sf4],
    ).is_err();
    let rej_2_pdf = finalize_sealed_plan(
        "s".into(), "p".into(), "1.0.0".into(), BundlePolicy::PdfOnly,
        "0".into(), "{}".into(), 0, vec![sf1.clone(), sf2.clone()],
    ).is_err();
    let rej_dup = finalize_sealed_plan(
        "s".into(), "p".into(), "1.0.0".into(), BundlePolicy::Triad,
        "0".into(), "{}".into(), 0, vec![sf1, dup1, sf3],
    ).is_err();
    let rej_empty = make_sealed_file("empty.pdf".into(), None, Vec::new()).is_err();
    record(
        "E15_EXCESSIVE_DUPLICATE_EMPTY_FILE",
        rej_4_triad && rej_2_pdf && rej_dup && rej_empty,
    );

    // E16: Remote bucket MD5 mismatch halts + rolls back fresh draft (0 orphans)
    let mut mock_md5 = MockZenodoTransport::new(30_000_010);
    mock_md5.corrupt_md5_for_file = Some(sample_plan.files[0].filename.clone());
    let mut fsm_md5 = TransportFsm::new(TransportPolicy::strict_fail_loud())?;
    let rep_md5 = fsm_md5.run_draft(&mut mock_md5, sample_plan);
    record(
        "E16_WIRE_MD5_MISMATCH_ROLLBACK",
        rep_md5.delete_calls == 1
            && mock_md5.active_drafts.is_empty()
            && matches!(rep_md5.final_state, FsmState::RolledBack(30_000_010))
            && rep_md5
                .error
                .as_deref()
                .unwrap_or("")
                .contains("E_WIRE_MD5_MISMATCH"),
    );

    // E17: Metadata HTTP 400 fails BEFORE uploading any file bytes + rolls back draft (0 bytes, 0 orphans)
    let mut mock_400 = MockZenodoTransport::new(30_000_020);
    mock_400.inject_fault(
        HttpMethod::Put,
        "/deposit/depositions/",
        TransportError::Http {
            code: 400,
            body: "Validation error: bad metadata".into(),
        },
    );
    let mut fsm_400 = TransportFsm::new(TransportPolicy::strict_fail_loud())?;
    let rep_400 = fsm_400.run_draft(&mut mock_400, sample_plan);
    record(
        "E17_METADATA_400_ZERO_BYTES_ROLLBACK",
        rep_400.put_file_calls == 0
            && rep_400.bytes_uploaded == 0
            && rep_400.delete_calls == 1
            && mock_400.active_drafts.is_empty()
            && matches!(rep_400.final_state, FsmState::RolledBack(30_000_020)),
    );

    // E18: Idempotent PUT 504: strict fail-loud rolls back cleanly; opt-in idempotent retry recovers with warning & 0 dup drafts
    let mut mock_strict = MockZenodoTransport::new(30_000_030);
    mock_strict.inject_fault(
        HttpMethod::Put,
        "/files/bucket-",
        TransportError::Http {
            code: 504,
            body: "Gateway Time-out".into(),
        },
    );
    let mut fsm_strict = TransportFsm::new(TransportPolicy::strict_fail_loud())?;
    let rep_strict = fsm_strict.run_draft(&mut mock_strict, sample_plan);

    let mut mock_retry = MockZenodoTransport::new(30_000_040);
    mock_retry.inject_fault(
        HttpMethod::Put,
        "/files/bucket-",
        TransportError::Http {
            code: 504,
            body: "Gateway Time-out".into(),
        },
    );
    let mut fsm_retry = TransportFsm::new(TransportPolicy::idempotent_retry_only(3)?)?;
    let rep_retry = fsm_retry.run_draft(&mut mock_retry, sample_plan);

    record(
        "E18_PUT_504_STRICT_VS_IDEMPOTENT_RETRY",
        matches!(rep_strict.final_state, FsmState::RolledBack(30_000_030))
            && mock_strict.active_drafts.is_empty()
            && rep_strict.retry_warnings.is_empty()
            && matches!(
                rep_retry.final_state,
                FsmState::CompleteDraft { dep_id: 30_000_040, .. }
            )
            && rep_retry.post_calls == 1
            && rep_retry.retry_warnings.len() == 1
            && mock_retry.created_drafts_total == 1
            && mock_retry.active_drafts.len() == 1,
    );

    Ok((caught, acc))
}

pub fn run_benchmark(root: &Path, iters: usize, policy: BundlePolicy) -> Result<BenchReport, String> {
    if iters == 0 {
        return Err("Benchmark iterations must be >= 1".into());
    }
    let reg_path = root.join("data/zenodo/paper_dois.json");
    let t0 = Instant::now();
    let mut last_payload_xor = 0u64;
    let mut last_pdf_md5_xor = 0u64;
    let mut last_tar_md5_xor = 0u64;
    let mut papers_per_iter = 0usize;
    let mut bytes_per_iter = 0usize;

    for _ in 0..iters {
        let reg = load_registry(&reg_path)?;
        papers_per_iter = reg.papers.len();
        let mut px = 0u64;
        let mut pmd5 = 0u64;
        let mut tmd5 = 0u64;
        let mut btot = 0usize;
        for entry in &reg.papers {
            let plan = seal_upload_plan(root, &reg, entry, policy)?;
            plan.verify_no_midrun_mutation(&reg_path)?;
            px ^= plan.payload_fnv64;
            pmd5 ^= fnv1a64_bytes(plan.files[0].md5.as_bytes());
            if plan.files.len() >= 2 {
                tmd5 ^= fnv1a64_bytes(plan.files[1].md5.as_bytes());
            }
            btot += plan.total_bytes;
        }
        last_payload_xor = px;
        last_pdf_md5_xor = pmd5;
        last_tar_md5_xor = tmd5;
        bytes_per_iter = btot;
    }

    let total_s = t0.elapsed().as_secs_f64();
    let total_ms = total_s * 1000.0;
    let ms_per_iter = total_ms / (iters as f64);
    let us_per_paper = (ms_per_iter * 1000.0) / (papers_per_iter.max(1) as f64);
    let total_mb = ((bytes_per_iter as f64) * (iters as f64)) / (1024.0 * 1024.0);
    let throughput_mbs = if total_s > 0.0 { total_mb / total_s } else { 0.0 };

    Ok(BenchReport {
        iters,
        papers_per_iter,
        policy,
        total_ms,
        ms_per_iter,
        us_per_paper,
        bytes_processed_per_iter: bytes_per_iter,
        throughput_mbs,
        payload_xor: last_payload_xor,
        pdf_md5_xor: last_pdf_md5_xor,
        tar_md5_xor: last_tar_md5_xor,
    })
}
