// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]
#![forbid(deprecated)]
#![forbid(non_ascii_idents)]

use std::process::ExitCode;

use morpheus_zenodo_publisher::bundle::{BundlePolicy, load_registry, seal_upload_plan};
use morpheus_zenodo_publisher::{find_repo_root, run_benchmark, run_fleet_verdict, run_self_test};

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut self_test = false;
    let mut verdict_json = false;
    let mut bench_iters: Option<usize> = None;
    let mut paper_slug: Option<String> = None;
    let mut policy = BundlePolicy::Triad;
    let mut json_mode = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--self-test" => self_test = true,
            "--verdict-json" => verdict_json = true,
            "--json" => json_mode = true,
            "--bench" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("[ERROR] --bench requires integer iteration count");
                    return ExitCode::from(2);
                };
                match val.parse::<usize>() {
                    Ok(n) if n > 0 => bench_iters = Some(n),
                    _ => {
                        eprintln!("[ERROR] Invalid --bench value: {val}");
                        return ExitCode::from(2);
                    }
                }
            }
            "--paper" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("[ERROR] --paper requires a slug or 'all'");
                    return ExitCode::from(2);
                };
                paper_slug = Some(val.clone());
            }
            "--bundle-policy" => {
                i += 1;
                match args.get(i).map(|s| s.as_str()) {
                    Some("triad") => policy = BundlePolicy::Triad,
                    Some("pdf-only") => policy = BundlePolicy::PdfOnly,
                    other => {
                        eprintln!("[ERROR] Unknown --bundle-policy: {other:?} (expected triad|pdf-only)");
                        return ExitCode::from(2);
                    }
                }
            }
            flag => {
                eprintln!("[ERROR] Unknown flag: {flag}");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }

    if !self_test && !verdict_json && bench_iters.is_none() && paper_slug.is_none() {
        self_test = true;
    }

    let root = match find_repo_root() {
        Ok(r) => r,
        Err(e) => {
            eprintln!("[ERROR] {e}");
            return ExitCode::from(1);
        }
    };

    if verdict_json {
        match run_fleet_verdict(&root) {
            Ok((passed, total, xor_digest)) => {
                println!(
                    "{{\"schema\":\"morpheus.verdict.v1\",\"engine\":\"zenodo_publisher_rust\",\"language\":\"Rust Ed. 2024\",\"status\":\"PASS\",\"traps_passed\":{passed},\"traps_total\":{total},\"digest\":\"xor=0x{xor_digest:016x}\"}}"
                );
                return ExitCode::SUCCESS;
            }
            Err(e) => {
                eprintln!("[FAIL] Zenodo Per-Paper Publisher (Pure Rust): {e}");
                return ExitCode::from(1);
            }
        }
    }

    if self_test {
        match run_self_test(&root) {
            Ok(s) => {
                if json_mode {
                    println!(
                        "{{\"schema\":\"morpheus.verdict.v1\",\"engine\":\"zenodo_publisher_rust\",\"status\":\"PASS\",\"papers\":{},\"traps_passed\":{},\"traps_total\":{},\"payload_xor\":\"0x{:016x}\",\"pdf_sha_xor\":\"0x{:016x}\",\"pdf_md5_xor\":\"0x{:016x}\",\"tar_sha_xor\":\"0x{:016x}\",\"tar_md5_xor\":\"0x{:016x}\",\"plan_xor\":\"0x{:016x}\",\"elapsed_ms\":{:.2}}}",
                        s.papers_verified,
                        s.traps_passed,
                        s.traps_total,
                        s.payload_xor,
                        s.pdf_sha_xor,
                        s.pdf_md5_xor,
                        s.tar_sha_xor,
                        s.tar_md5_xor,
                        s.plan_xor,
                        s.elapsed_ms
                    );
                } else {
                    println!(
                        "[PASS] Zenodo Per-Paper Publisher (Pure Rust Ed. 2024): {}/{} papers sealed (triad={} B, pdf-only={} B), isSupplementedBy->{}, {}/{} edge-case traps caught (E01-E18), payload_xor=0x{:016x}, pdf_sha_xor=0x{:016x}, pdf_md5_xor=0x{:016x}, tar_sha_xor=0x{:016x}, tar_md5_xor=0x{:016x} ({:.2} ms)",
                        s.papers_verified,
                        s.papers_verified,
                        s.total_bytes_triad,
                        s.total_bytes_pdf_only,
                        s.repo_doi,
                        s.traps_passed,
                        s.traps_total,
                        s.payload_xor,
                        s.pdf_sha_xor,
                        s.pdf_md5_xor,
                        s.tar_sha_xor,
                        s.tar_md5_xor,
                        s.elapsed_ms
                    );
                }
            }
            Err(e) => {
                eprintln!("[FAIL] Zenodo Per-Paper Publisher (Pure Rust): {e}");
                return ExitCode::from(1);
            }
        }
    }

    if let Some(slug) = paper_slug {
        let reg_path = root.join("data/zenodo/paper_dois.json");
        let reg = match load_registry(&reg_path) {
            Ok(r) => r,
            Err(e) => {
                eprintln!("[ERROR] {e}");
                return ExitCode::from(1);
            }
        };
        let selected: Vec<_> = if slug == "all" {
            reg.papers.iter().collect()
        } else {
            reg.papers.iter().filter(|p| p.slug == slug).collect()
        };
        if selected.is_empty() {
            eprintln!("[ERROR] Unknown paper slug: {slug}");
            return ExitCode::from(2);
        }
        for entry in selected {
            match seal_upload_plan(&root, &reg, entry, policy) {
                Ok(plan) => {
                    if let Err(e) = plan.verify_no_midrun_mutation(&reg_path) {
                        eprintln!("[FAIL] {e}");
                        return ExitCode::from(1);
                    }
                    println!(
                        "[SEALED:{}] {} ({}) v{} | policy={} | files={} ({} B) | payload_fnv=0x{:016x} | plan_sha256={}",
                        "rust",
                        plan.paper_id,
                        plan.slug,
                        plan.version,
                        plan.policy.as_str(),
                        plan.files.len(),
                        plan.total_bytes,
                        plan.payload_fnv64,
                        &plan.plan_sha256[..16]
                    );
                    for f in &plan.files {
                        println!(
                            "  - {} ({} B, sha256={}, md5={})",
                            f.filename,
                            f.size,
                            &f.sha256[..12],
                            &f.md5[..12]
                        );
                    }
                }
                Err(e) => {
                    eprintln!("[FAIL] {}: {e}", entry.slug);
                    return ExitCode::from(1);
                }
            }
        }
    }

    if let Some(iters) = bench_iters {
        match run_benchmark(&root, iters, policy) {
            Ok(b) => {
                println!(
                    "[BENCH:rust] policy={} iters={} papers={} total_ms={:.2} ms_per_iter={:.2} us_per_paper={:.1} bytes_per_iter={} throughput_mbs={:.2} payload_xor=0x{:016x} pdf_md5_xor=0x{:016x} tar_md5_xor=0x{:016x}",
                    b.policy.as_str(),
                    b.iters,
                    b.papers_per_iter,
                    b.total_ms,
                    b.ms_per_iter,
                    b.us_per_paper,
                    b.bytes_processed_per_iter,
                    b.throughput_mbs,
                    b.payload_xor,
                    b.pdf_md5_xor,
                    b.tar_md5_xor
                );
            }
            Err(e) => {
                eprintln!("[FAIL] Benchmark error: {e}");
                return ExitCode::from(1);
            }
        }
    }

    ExitCode::SUCCESS
}
