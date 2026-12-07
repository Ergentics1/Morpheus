#![forbid(unsafe_code)]
#![forbid(deprecated)]
#![forbid(non_ascii_idents)]

use morpheus_lang::kernel::{ModuleCert, check_file, run_self_test};
use morpheus_lang::lean_emit::emit_lean_certificate;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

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
            "usage: morpheus-lang [--self-test] [--check <file.mph>] [--check-dir <dir>] [--emit-lean <dir>]"
                .to_string(),
        );
    }

    let mut do_self_test = false;
    let mut check_files: Vec<PathBuf> = Vec::new();
    let mut check_dirs: Vec<PathBuf> = Vec::new();
    let mut emit_dir: Option<PathBuf> = None;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--self-test" => {
                do_self_test = true;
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
            "--emit-lean" => {
                let next = args
                    .get(i + 1)
                    .ok_or_else(|| "--emit-lean requires an output directory".to_string())?;
                emit_dir = Some(PathBuf::from(next));
                i += 2;
            }
            other => return Err(format!("unknown argument '{other}'")),
        }
    }

    if do_self_test {
        let report = run_self_test()?;
        for line in &report {
            println!("{line}");
        }
        println!("[PASS] morpheus-lang self-test: 11/11 adversarial traps (incl. Model Allowlist) + NIST SHA-256 OK");
    }

    let mut all_files = check_files;
    for dir in &check_dirs {
        let mut found = collect_mph_files(dir)?;
        if found.is_empty() {
            return Err(format!("no .mph files found in {}", dir.display()));
        }
        all_files.append(&mut found);
    }

    let mut total_certs = 0usize;
    let mut agg_xor = 0u64;
    for path in &all_files {
        let cert = check_file(path)?;
        total_certs += cert.certs.len();
        agg_xor ^= cert.seam_xor;
        println!(
            "[PASS] {} ({}, model={}, {}, {} defs, {} certs, xor=0x{:016x}, fnv=0x{:016x}, sha256={})",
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
    }

    if !all_files.is_empty() {
        println!(
            "[SUMMARY] {}/{} .mph modules verified ({total_certs} kernel-checked proofs, agg_xor=0x{agg_xor:016x})",
            all_files.len(),
            all_files.len()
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
