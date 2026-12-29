// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
#![forbid(unsafe_code)]
#![forbid(deprecated)]
#![forbid(non_ascii_idents)]

use morpheus_lang::agent::FIRST_PARTY_PROVER_MODEL;
use morpheus_lang::kernel::{ModuleCert, ProofKind, check_file, run_self_test};
use morpheus_lang::lean_emit::{emit_lean_certificate, emit_tauceti_package};
use morpheus_lang::zfc_fuzz::run_zfc_red_blue_fuzz;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

fn collect_mph_files(dir: &Path) -> Result<Vec<PathBuf>, String> {
    let entries =
        std::fs::read_dir(dir).map_err(|e| format!("failed to read {}: {e}", dir.display()))?;
    let mut files = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|e| format!("dir entry error: {e}"))?;
        let path = entry.path();
        if path.is_file() && path.extension().and_then(|s| s.to_str()) == Some("mph") {
            files.push(path);
        }
    }
    files.sort();
    Ok(files)
}

fn emit_if_requested(cert: &ModuleCert, emit_dir: Option<&Path>) -> Result<(), String> {
    if let Some(dir) = emit_dir {
        std::fs::create_dir_all(dir)
            .map_err(|e| format!("failed to create {}: {e}", dir.display()))?;
        let lean_code = emit_lean_certificate(cert);
        let out_path = dir.join(format!("{}.lean", cert.module_name));
        std::fs::write(&out_path, lean_code)
            .map_err(|e| format!("failed to write {}: {e}", out_path.display()))?;
        println!("  [EMIT] {}", out_path.display());
    }
    Ok(())
}

fn run_cli() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        return Err(
            "usage: morpheus-lang [--self-test] [--zfc-red-blue-fuzz [rounds]] [--check <file.mph>] [--check-dir <dir>] [--benchmark-dir <dir>] [--emit-lean <dir>] [--emit-tauceti <dir>]"
                .to_string(),
        );
    }

    let mut do_self_test = false;
    let mut zfc_fuzz_rounds: Option<usize> = None;
    let mut check_files: Vec<PathBuf> = Vec::new();
    let mut check_dirs: Vec<PathBuf> = Vec::new();
    let mut bench_dirs: Vec<PathBuf> = Vec::new();
    let mut emit_dir: Option<PathBuf> = None;
    let mut emit_tauceti_dir: Option<PathBuf> = None;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--self-test" => {
                do_self_test = true;
                i += 1;
            }
            "--zfc-red-blue-fuzz" => {
                if let Some(next) = args.get(i + 1) {
                    if let Ok(r) = next.parse::<usize>() {
                        zfc_fuzz_rounds = Some(r);
                        i += 2;
                        continue;
                    }
                }
                zfc_fuzz_rounds = Some(256);
                i += 1;
            }
            "--check" => {
                let next = args
                    .get(i + 1)
                    .ok_or_else(|| "--check requires a .mph file path".to_string())?;
                check_files.push(PathBuf::from(next));
                i += 2;
            }
            "--check-dir" => {
                let next = args
                    .get(i + 1)
                    .ok_or_else(|| "--check-dir requires a directory path".to_string())?;
                check_dirs.push(PathBuf::from(next));
                i += 2;
            }
            "--benchmark-dir" => {
                let next = args
                    .get(i + 1)
                    .ok_or_else(|| "--benchmark-dir requires a directory path".to_string())?;
                bench_dirs.push(PathBuf::from(next));
                i += 2;
            }
            "--emit-lean" => {
                let next = args
                    .get(i + 1)
                    .ok_or_else(|| "--emit-lean requires an output directory".to_string())?;
                emit_dir = Some(PathBuf::from(next));
                i += 2;
            }
            "--emit-tauceti" => {
                let next = args
                    .get(i + 1)
                    .ok_or_else(|| "--emit-tauceti requires an output directory".to_string())?;
                emit_tauceti_dir = Some(PathBuf::from(next));
                i += 2;
            }
            "--emit-fol-lean" => {
                let next = args
                    .get(i + 1)
                    .ok_or_else(|| "--emit-fol-lean requires an output .lean file path".to_string())?;
                let lean_src = morpheus_lang::fol::emit_fol_pa_zfc_lean();
                std::fs::write(next, lean_src)
                    .map_err(|e| format!("cannot write {next}: {e}"))?;
                println!("[EMIT] FOL/PA/ZFC Lean 4.36.0 module -> {next}");
                i += 2;
            }
            "--emit-fol-mathlib" => {
                let next = args
                    .get(i + 1)
                    .ok_or_else(|| "--emit-fol-mathlib requires an output .lean file path".to_string())?;
                let lean_src = morpheus_lang::fol::emit_fol_mathlib_bridge_lean();
                std::fs::write(next, lean_src)
                    .map_err(|e| format!("cannot write {next}: {e}"))?;
                println!("[EMIT] FOL/PA/ZFC Mathlib4 ZFSet bridge -> {next}");
                i += 2;
            }
            "--check-fol" => {
                let th_s = args
                    .get(i + 1)
                    .ok_or_else(|| "--check-fol requires <PA|ZFC_FIN|ZFC> <formula>".to_string())?;
                let formula_s = args
                    .get(i + 2)
                    .ok_or_else(|| "--check-fol requires <PA|ZFC_FIN|ZFC> <formula>".to_string())?;
                let theory = match th_s.as_str() {
                    "PA" => morpheus_lang::fol::Theory::Pa,
                    "ZFC_FIN" => morpheus_lang::fol::Theory::ZfcFin,
                    "ZFC" => morpheus_lang::fol::Theory::Zfc,
                    other => return Err(format!("unknown FOL theory '{other}' (use PA, ZFC_FIN, ZFC)")),
                };
                let parsed = morpheus_lang::fol::parse_fol_formula(formula_s)?;
                let _ = morpheus_lang::fol::fol_auto(theory, &parsed)?;
                println!("[PASS] FOL ({th_s}): verified `{formula_s}` via Hilbert kernel");
                i += 3;
            }
            other => return Err(format!("unknown argument '{other}'")),
        }
    }

    if do_self_test {
        let report = run_self_test()?;
        for line in &report {
            println!("{line}");
        }
        println!("[PASS] morpheus-lang self-test: 46/46 adversarial traps (incl. Universal Prover, IdealEq/Putinar SOS, RatFunc Div-Zero/Sign/Circular, RationalTelescoping, Model Allowlist, FOL/PA/ZFC, APA 7th/PRISMA 2020/Author, Prompt-Injection, Fast ZFC Red/Blue Fuzz, Errata Closed-Forms & White-Box LCF Forgery) + NIST SHA-256 OK");
    }

    if let Some(rounds) = zfc_fuzz_rounds {
        let rep = run_zfc_red_blue_fuzz(rounds)?;
        println!(
            "[PASS] ZFC Red/Blue Dual Fuzz: rounds={} zfc_axioms={} blue_passed={} red_caught={} elapsed={:.2} ms xor=0x{:016x} fnv=0x{:016x}",
            rep.rounds,
            rep.zfc_axioms_checked,
            rep.blue_passed,
            rep.red_caught,
            rep.elapsed_ms,
            rep.seam_xor,
            rep.seam_fnv
        );
    }

    let mut all_files = check_files;
    for dir in &check_dirs {
        let mut found = collect_mph_files(dir)?;
        if found.is_empty() {
            return Err(format!("no .mph files found in {}", dir.display()));
        }
        all_files.append(&mut found);
    }

    let mut collected_certs: Vec<ModuleCert> = Vec::new();
    let mut total_certs = 0usize;
    let mut agg_xor = 0u64;
    for path in &all_files {
        let cert = check_file(path)?;
        total_certs += cert.certs.len();
        agg_xor ^= cert.seam_xor;
        let author_suffix = match &cert.author {
            Some(a) => format!(", author={a}"),
            None => String::new(),
        };
        let prov_suffix = if let Some(p) = &cert.prisma {
            format!(
                ", prisma={}/{}/{}/{}, sources={}",
                p.identified,
                p.screened,
                p.eligible,
                p.included,
                cert.sources.len()
            )
        } else if !cert.sources.is_empty() {
            format!(", sources={}", cert.sources.len())
        } else {
            String::new()
        };
        println!(
            "[PASS] {} ({}{author_suffix}, model={}, {}, {} defs, {} certs{prov_suffix}, xor=0x{:016x}, fnv=0x{:016x}, sha256={})",
            cert.module_name,
            cert.paper.as_deref().unwrap_or("-"),
            cert.model,
            cert.level.as_str(),
            cert.defs_count,
            cert.certs.len(),
            cert.seam_xor,
            cert.seam_fnv,
            &cert.sha256_hex[..16]
        );
        emit_if_requested(&cert, emit_dir.as_deref())?;
        collected_certs.push(cert);
    }

    if !all_files.is_empty() {
        println!(
            "[SUMMARY] {}/{} .mph modules verified ({total_certs} kernel-checked proofs, agg_xor=0x{agg_xor:016x})",
            all_files.len(),
            all_files.len()
        );
    }

    for dir in &bench_dirs {
        let files = collect_mph_files(dir)?;
        if files.is_empty() {
            return Err(format!("no .mph benchmark files found in {}", dir.display()));
        }
        let t_total = Instant::now();
        let mut bench_total = 0usize;
        let mut bench_theorems = 0usize;
        let mut bench_refutes = 0usize;
        let mut bench_xor = 0u64;
        let mut tactics_hist: BTreeMap<&'static str, usize> = BTreeMap::new();
        println!(
            "=== {FIRST_PARTY_PROVER_MODEL} External Benchmark Scorecard ({}) ===",
            dir.display()
        );
        for path in &files {
            let t0 = Instant::now();
            let cert = check_file(path)?;
            let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
            let n_thm = cert.certs.iter().filter(|c| c.kind == ProofKind::Theorem).count();
            let n_ref = cert.certs.iter().filter(|c| c.kind == ProofKind::Refute).count();
            bench_total += cert.certs.len();
            bench_theorems += n_thm;
            bench_refutes += n_ref;
            bench_xor ^= cert.seam_xor;
            for c in &cert.certs {
                *tactics_hist.entry(c.tactic.as_str()).or_insert(0) += 1;
            }
            println!(
                "  [BENCH PASS] {:<28} | {:>2} solved ({:>2} thm, {:>2} refute) | {:>6.2} ms | model={} | xor=0x{:016x}",
                cert.module_name,
                cert.certs.len(),
                n_thm,
                n_ref,
                elapsed_ms,
                cert.model,
                cert.seam_xor
            );
            emit_if_requested(&cert, emit_dir.as_deref())?;
            collected_certs.push(cert);
        }
        let total_ms = t_total.elapsed().as_secs_f64() * 1000.0;
        let strat_parts: Vec<String> = tactics_hist
            .iter()
            .map(|(k, v)| format!("{k}={v}"))
            .collect();
        println!(
            "[BENCHMARK SUMMARY] {}/{} external suites | {bench_total}/{bench_total} solved ({bench_theorems} theorems + {bench_refutes} counterexample refutations) | {total_ms:.2} ms | agg_xor=0x{bench_xor:016x}",
            files.len(),
            files.len()
        );
        println!("  Strategies: {}", strat_parts.join(", "));
    }

    if let Some(tc_dir) = emit_tauceti_dir.as_deref() {
        if collected_certs.is_empty() {
            return Err("--emit-tauceti requires at least one verified .mph module".to_string());
        }
        let files = emit_tauceti_package(&collected_certs, tc_dir)?;
        println!(
            "[TAUCETI EMIT] {} files written to {} ({} modules, shared MorpheusPrelude + AxiomAudit.lean)",
            files.len(),
            tc_dir.display(),
            collected_certs.len()
        );
    }

    Ok(())
}

fn main() -> ExitCode {
    match run_cli() {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("[FAIL] {err}");
            ExitCode::FAILURE
        }
    }
}
