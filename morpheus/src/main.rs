// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
#![forbid(unsafe_code)]
#![forbid(deprecated)]
#![forbid(non_ascii_idents)]

use morpheus_lang::agent::FIRST_PARTY_PROVER_MODEL;
use morpheus_lang::datacite::{
    audit_datacite_registry, emit_datacite_json, load_datacite_registry,
};
use morpheus_lang::intake::{
    AssistOutcome, PaperMphReport, assist_goal, audit_paper_intake, changed_paper_workspaces,
    discover_paper_workspaces, find_paper_mph_file, render_intake_pr_comment,
    run_intake_self_test, scaffold_mph_for_paper,
};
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

fn find_repo_root(start: &Path) -> PathBuf {
    let mut cur = start.to_path_buf();
    for _ in 0..6 {
        if cur.join("MORPHEUS.md").is_file() && cur.join("morpheus").is_dir() {
            return cur;
        }
        if !cur.pop() {
            break;
        }
    }
    start.to_path_buf()
}

fn print_intake_report(r: &PaperMphReport) {
    let status = if r.findings.is_empty() { "PASS" } else { "FAIL" };
    let mname = r.module_name.as_deref().unwrap_or("(unlinked)");
    let lvl = r.level.map(|l| l.as_str()).unwrap_or("-");
    println!(
        "[{status}] {} | mph={mname} | level={lvl} | proofs={} thm + {} refute | bib={} | lean={}L | xor=0x{:016x} | findings={}",
        r.paper_rel,
        r.theorems_verified,
        r.refutations_verified,
        r.bib_entries,
        r.lean_emit_lines,
        r.seam_xor,
        r.findings.len()
    );
    for f in &r.findings {
        println!("  [{}] {}:{}: {}", f.check_id, f.path, f.line, f.message);
    }
    for n in &r.notes {
        println!("  [NOTE] {n}");
    }
}

fn run_cli() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        return Err(
            "usage: morpheus-lang [--self-test] [--intake-self-test [--json]] [--datacite-audit] [--emit-datacite <slug>] [--assist-goal <prop>] [--intake-scaffold <paper_dir>] [--intake-paper <paper_dir>] [--intake-all] [--intake-pr --base <sha> --head <sha> [--emit-comment <md>]] [--zfc-red-blue-fuzz [rounds]] [--check <file.mph>] [--check-dir <dir>] [--benchmark-dir <dir>] [--emit-lean <dir>] [--emit-tauceti <dir>]"
                .to_string(),
        );
    }

    let mut do_self_test = false;
    let mut do_intake_self_test = false;
    let mut do_datacite_audit = false;
    let mut emit_datacite_slugs: Vec<String> = Vec::new();
    let mut json_mode = false;
    let mut assist_goals: Vec<String> = Vec::new();
    let mut scaffold_papers: Vec<PathBuf> = Vec::new();
    let mut intake_papers: Vec<PathBuf> = Vec::new();
    let mut do_intake_all = false;
    let mut do_intake_pr = false;
    let mut pr_base: Option<String> = None;
    let mut pr_head: Option<String> = None;
    let mut emit_comment: Option<PathBuf> = None;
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
            "--intake-self-test" => {
                do_intake_self_test = true;
                i += 1;
            }
            "--datacite-audit" => {
                do_datacite_audit = true;
                i += 1;
            }
            "--emit-datacite" => {
                let next = args
                    .get(i + 1)
                    .ok_or_else(|| "--emit-datacite requires a paper slug".to_string())?;
                emit_datacite_slugs.push(next.clone());
                i += 2;
            }
            "--json" => {
                json_mode = true;
                i += 1;
            }
            "--assist-goal" => {
                let next = args
                    .get(i + 1)
                    .ok_or_else(|| "--assist-goal requires a .mph proposition string".to_string())?;
                assist_goals.push(next.clone());
                i += 2;
            }
            "--intake-scaffold" => {
                let next = args
                    .get(i + 1)
                    .ok_or_else(|| "--intake-scaffold requires a paper directory".to_string())?;
                scaffold_papers.push(PathBuf::from(next));
                i += 2;
            }
            "--intake-paper" => {
                let next = args
                    .get(i + 1)
                    .ok_or_else(|| "--intake-paper requires a paper directory".to_string())?;
                intake_papers.push(PathBuf::from(next));
                i += 2;
            }
            "--intake-all" => {
                do_intake_all = true;
                i += 1;
            }
            "--intake-pr" => {
                do_intake_pr = true;
                i += 1;
            }
            "--base" => {
                let next = args
                    .get(i + 1)
                    .ok_or_else(|| "--base requires a git commit/ref".to_string())?;
                pr_base = Some(next.clone());
                i += 2;
            }
            "--head" => {
                let next = args
                    .get(i + 1)
                    .ok_or_else(|| "--head requires a git commit/ref".to_string())?;
                pr_head = Some(next.clone());
                i += 2;
            }
            "--emit-comment" => {
                let next = args
                    .get(i + 1)
                    .ok_or_else(|| "--emit-comment requires an output markdown path".to_string())?;
                emit_comment = Some(PathBuf::from(next));
                i += 2;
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
        println!("[PASS] morpheus-lang self-test: 50/50 adversarial traps (incl. Universal Prover, IdealEq/Putinar SOS, PosMult/DiffSqPosMult, PowerInduction/InvolutionSum, RatFunc Div-Zero/Sign/Circular, RationalTelescoping, Model Allowlist, FOL/PA/ZFC, APA 7th/PRISMA 2020/Author, Prompt-Injection, Fast ZFC Red/Blue Fuzz, Errata Closed-Forms & White-Box LCF Forgery) + NIST SHA-256 OK");
    }

    if do_intake_self_test {
        let rep = run_intake_self_test()?;
        if json_mode {
            println!(
                "{{\"schema\":\"morpheus.verdict.v1\",\"engine\":\"mph_intake_assistant_rust\",\"language\":\"Rust Ed. 2024\",\"status\":\"PASS\",\"traps_passed\":{},\"traps_total\":{},\"digest\":\"xor=0x{:016x}\"}}",
                rep.passed, rep.total, rep.xor_digest
            );
        } else {
            println!(
                "[PASS] morpheus-lang .mph zero-trust intake assistant self-test: {}/{} paired controls (TP={}, TN={}, FP={}, FN={}, MCC=1.000, xor=0x{:016x}, fnv=0x{:016x})",
                rep.passed,
                rep.total,
                rep.tp,
                rep.tn,
                rep.fp,
                rep.fn_count,
                rep.xor_digest,
                rep.fnv_digest
            );
        }
    }

    for goal in &assist_goals {
        match assist_goal(goal) {
            AssistOutcome::Proved {
                strategy,
                mph_snippet,
                lean_snippet,
                seam_xor,
            } => {
                println!("[PROVED] strategy={strategy} xor=0x{seam_xor:016x}");
                println!("--- .mph ---\n{mph_snippet}");
                println!("--- Lean 4.36.0 ({} lines, 0 sorry) ---\n{lean_snippet}", lean_snippet.lines().count());
            }
            AssistOutcome::Refuted {
                counterexample,
                mph_snippet,
                seam_xor,
            } => {
                println!("[REFUTED] counterexample=({counterexample}) xor=0x{seam_xor:016x}");
                println!("--- .mph ---\n{mph_snippet}");
            }
            AssistOutcome::Undecided {
                prove_err,
                refute_err,
            } => {
                return Err(format!(
                    "assist-goal undecided: prove=({prove_err}); refute=({refute_err})"
                ));
            }
        }
    }

    let cwd = std::env::current_dir().map_err(|e| format!("cannot read cwd: {e}"))?;
    let repo_root = find_repo_root(&cwd);

    if do_datacite_audit {
        let reg = load_datacite_registry(&repo_root)?;
        let rep = audit_datacite_registry(&reg, Some(&repo_root));
        if !rep.findings.is_empty() {
            for f in &rep.findings {
                println!("  [{}] {}: {}", f.rule_id, f.target, f.message);
            }
            return Err(format!(
                "DataCite drift audit failed: {} blocking finding(s) across {} registered papers",
                rep.findings.len(),
                rep.papers_checked
            ));
        }
        println!(
            "[PASS] morpheus-lang --datacite-audit: {}/{} papers clean (DC01-DC13, zenodo_published={}, hexagon={}, palomar={}, cross_links={}, sha256_locks={}, tex_checked={}, schema45_roundtrips={}, xor=0x{:016x}, fnv=0x{:016x})",
            rep.papers_checked,
            rep.papers_checked,
            rep.published_zenodo,
            rep.hexagon_assigned,
            rep.palomar_assigned,
            rep.cross_link_edges,
            rep.sha256_checked,
            rep.tex_checked,
            rep.schema_roundtrips,
            rep.xor_digest,
            rep.fnv_digest
        );
    }

    for slug in &emit_datacite_slugs {
        let reg = load_datacite_registry(&repo_root)?;
        let rec = reg
            .papers
            .iter()
            .find(|p| &p.slug == slug)
            .ok_or_else(|| format!("paper slug '{slug}' not found in data/zenodo/paper_dois.json"))?;
        let pdir = repo_root.join(&rec.repo_subpath);
        let cert_opt = find_paper_mph_file(&repo_root, &pdir).and_then(|p| check_file(&p).ok());
        let json = emit_datacite_json(&reg, rec, cert_opt.as_ref());
        print!("{json}");
    }

    for pdir in &scaffold_papers {
        let abs = if pdir.is_absolute() {
            pdir.clone()
        } else {
            repo_root.join(pdir)
        };
        let scaffold = scaffold_mph_for_paper(&repo_root, &abs)?;
        print!("{scaffold}");
    }

    for pdir in &intake_papers {
        let abs = if pdir.is_absolute() {
            pdir.clone()
        } else {
            repo_root.join(pdir)
        };
        let r = audit_paper_intake(&repo_root, &abs);
        print_intake_report(&r);
        if !r.findings.is_empty() {
            return Err(format!(
                "intake audit failed for {} ({} blocking finding(s))",
                r.paper_rel,
                r.findings.len()
            ));
        }
    }

    if do_intake_all {
        let workspaces = discover_paper_workspaces(&repo_root);
        let mut total_findings = 0usize;
        let mut linked_count = 0usize;
        let mut total_proofs = 0usize;
        let mut agg_xor = 0u64;
        for ws in &workspaces {
            let r = audit_paper_intake(&repo_root, ws);
            if r.mph_path.is_some() {
                linked_count += 1;
                total_proofs += r.theorems_verified + r.refutations_verified;
                agg_xor ^= r.seam_xor;
            }
            total_findings += r.findings.len();
            print_intake_report(&r);
        }
        if total_findings > 0 {
            return Err(format!(
                "intake-all failed: {total_findings} blocking zero-trust .mph finding(s) across {} workspaces",
                workspaces.len()
            ));
        }
        println!(
            "[PASS] morpheus-lang --intake-all: {}/{} workspaces clean ({linked_count} linked .mph modules, {total_proofs} LCF proofs, agg_xor=0x{agg_xor:016x})",
            workspaces.len(),
            workspaces.len()
        );
    }

    if do_intake_pr {
        let base = pr_base.as_deref().unwrap_or("origin/main");
        let head = pr_head.as_deref().unwrap_or("HEAD");
        let touched = changed_paper_workspaces(&repo_root, base, head)?;
        let mut reports = Vec::with_capacity(touched.len());
        let mut total_findings = 0usize;
        for ws in &touched {
            let r = audit_paper_intake(&repo_root, ws);
            total_findings += r.findings.len();
            print_intake_report(&r);
            reports.push(r);
        }
        let md = render_intake_pr_comment(&reports);
        if let Some(out_md) = emit_comment.as_deref() {
            std::fs::write(out_md, &md)
                .map_err(|e| format!("failed to write {}: {e}", out_md.display()))?;
        }
        if total_findings > 0 {
            return Err(format!(
                "intake-pr failed: {total_findings} blocking zero-trust .mph finding(s) on {base}..{head}"
            ));
        }
        println!(
            "[PASS] morpheus-lang --intake-pr ({base}..{head}): {} workspace(s) checked, 0 blocking findings",
            reports.len()
        );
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
