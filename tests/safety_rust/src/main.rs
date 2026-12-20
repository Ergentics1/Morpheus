//! CLI entry point for Morpheus Seven-Plane Forbid-Unsafe-Code & Deprecation-as-CVE Auditor (CI-16, MIT License).

#![forbid(unsafe_code)]
#![forbid(deprecated)]
#![forbid(non_ascii_idents)]

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

use morpheus_safety_rust::legion_matrix::{format_legion_matrix, run_legion_matrix};
use morpheus_safety_rust::{
    discover_repo_root, emit_safety_ledger_md, run_self_test, sha256_hex,
};

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let mut emit_md = false;
    let mut write_md = false;
    let mut legion_matrix = false;
    let mut root_override: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--self-test" => {}
            "--emit-md" => emit_md = true,
            "--write-md" => write_md = true,
            "--legion-matrix" => legion_matrix = true,
            "--root" => {
                if i + 1 >= args.len() {
                    eprintln!("[FAIL] --root requires a directory path");
                    return ExitCode::from(2);
                }
                i += 1;
                root_override = Some(PathBuf::from(&args[i]));
            }
            "--help" | "-h" => {
                println!("Usage: morpheus-safety-rust [--self-test] [--emit-md] [--write-md] [--legion-matrix] [--root DIR]");
                return ExitCode::SUCCESS;
            }
            other => {
                eprintln!("[FAIL] Unknown argument: {other}");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }

    let root = match root_override {
        Some(p) => p,
        None => match discover_repo_root() {
            Ok(p) => p,
            Err(e) => {
                eprintln!("[FAIL] {e}");
                return ExitCode::from(1);
            }
        },
    };

    if legion_matrix {
        match run_legion_matrix(&root) {
            Ok(report) => {
                print!("{}", format_legion_matrix(&report));
                return if report.ok {
                    ExitCode::SUCCESS
                } else {
                    ExitCode::from(1)
                };
            }
            Err(e) => {
                eprintln!("[FAIL] LEGION Clean-Room Matrix: {e}");
                return ExitCode::from(1);
            }
        }
    }

    if emit_md || write_md {
        match emit_safety_ledger_md(&root) {
            Ok(md) => {
                if write_md {
                    let target = root.join("SAFETY_LEDGER.md");
                    if let Err(e) = fs::write(&target, md.as_bytes()) {
                        eprintln!("[FAIL] Failed writing SAFETY_LEDGER.md: {e}");
                        return ExitCode::from(1);
                    }
                    println!(
                        "[OK] Wrote SAFETY_LEDGER.md ({} bytes, sha256={})",
                        md.len(),
                        sha256_hex(md.as_bytes())
                    );
                } else {
                    print!("{md}");
                }
                return ExitCode::SUCCESS;
            }
            Err(e) => {
                eprintln!("[FAIL] {e}");
                return ExitCode::from(1);
            }
        }
    }

    match run_self_test(&root, true) {
        Ok(report) => {
            for (gid, ok, detail) in &report.gates {
                let tag = if *ok { "PASS" } else { "FAIL" };
                println!("  [{tag}] {gid}: {detail}");
            }
            let tag = if report.ok { "PASS" } else { "FAIL" };
            println!("[{tag}] Forbid-Unsafe-Code Audit (Pure Rust CI-16): {}", report.summary);
            if report.ok {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            }
        }
        Err(e) => {
            eprintln!("[FAIL] Forbid-Unsafe-Code Audit (Pure Rust CI-16): {e}");
            ExitCode::from(1)
        }
    }
}
