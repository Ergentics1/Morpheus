#![forbid(unsafe_code)]
//! Standalone zero-dependency Pure Rust CLI for Morpheus End-to-End
//! Formalization Ledger & Palomar Registry verification (`CI-14`).

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process;

use morpheus_formalization_audit::crypto::sha256_hex;
use morpheus_formalization_audit::find_repo_root;
use morpheus_formalization_audit::ledger::{
    load_ledger, render_markdown, run_formalization_self_test, verify_ledger_manifest,
};
use morpheus_formalization_audit::palomar::{
    find_palomar_packages, run_live_comparator, run_palomar_self_test,
};

fn print_usage() {
    eprintln!(
        "Usage: morpheus-formalization-audit [OPTIONS]\n\
         \n\
         Options:\n\
           --self-test            Run F1-F6 ledger audit, MANIFEST.sha256, and Palomar audit + traps (default)\n\
           --emit-md              Deterministically regenerate FORMALIZATION_LEDGER.md\n\
           --live-lean            Also run live Lean.collectAxioms over compiled .olean artifacts\n\
           --run-comparator       Execute live sandboxed bwrap lake comparator (3-kernel default)\n\
           --package <relpath>    Restrict --run-comparator to one Palomar package directory\n\
           --paranoid             Escalate --run-comparator to all 6 kernels (--paranoid)\n\
           --repo-root <path>     Explicit path to Morpheus repository root\n\
           -h, --help             Show this help message"
    );
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let mut do_self_test = false;
    let mut do_emit_md = false;
    let mut live_lean = false;
    let mut do_comparator = false;
    let mut paranoid = false;
    let mut package: Option<String> = None;
    let mut repo_root_arg: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--self-test" => do_self_test = true,
            "--emit-md" => do_emit_md = true,
            "--live-lean" => live_lean = true,
            "--run-comparator" => do_comparator = true,
            "--paranoid" => paranoid = true,
            "--package" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("[FAIL] --package requires a directory argument");
                    process::exit(2);
                }
                package = Some(args[i].clone());
            }
            "--repo-root" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("[FAIL] --repo-root requires a path argument");
                    process::exit(2);
                }
                repo_root_arg = Some(PathBuf::from(&args[i]));
            }
            "-h" | "--help" => {
                print_usage();
                process::exit(0);
            }
            other => {
                eprintln!("[FAIL] Unknown option: {}", other);
                print_usage();
                process::exit(2);
            }
        }
        i += 1;
    }

    if !do_self_test && !do_emit_md && !do_comparator {
        do_self_test = true;
    }

    let root = match find_repo_root(repo_root_arg.as_deref()) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("[FAIL] {}", e);
            process::exit(1);
        }
    };

    if do_emit_md {
        let ledger = match load_ledger(&root) {
            Ok(l) => l,
            Err(e) => {
                eprintln!("[FAIL] {}", e);
                process::exit(1);
            }
        };
        let md = render_markdown(&ledger);
        let out_path = root.join("FORMALIZATION_LEDGER.md");
        if let Err(e) = fs::write(&out_path, md.as_bytes()) {
            eprintln!("[FAIL] write {}: {}", out_path.display(), e);
            process::exit(1);
        }
        let digest = sha256_hex(md.as_bytes());
        println!(
            "[EMIT] FORMALIZATION_LEDGER.md ({} bytes, sha256={})",
            md.len(),
            digest
        );
    }

    let mut all_ok = true;

    if do_self_test {
        match verify_ledger_manifest(&root) {
            Ok(msg) => println!("[PASS] Ledger Manifest (Rust): {}", msg),
            Err(err) => {
                eprintln!("[FAIL] Ledger Manifest (Rust): {}", err);
                all_ok = false;
            }
        }

        let (ok_for, msg_for) = run_formalization_self_test(&root, true, live_lean);
        if ok_for {
            println!("[PASS] Formalization Ledger (Rust): {}", msg_for);
        } else {
            eprintln!("[FAIL] Formalization Ledger (Rust): {}", msg_for);
            all_ok = false;
        }

        let (ok_pal, msg_pal) = run_palomar_self_test(&root);
        if ok_pal {
            println!("[PASS] Palomar Audit (Rust): {}", msg_pal);
        } else {
            eprintln!("[FAIL] Palomar Audit (Rust): {}", msg_pal);
            all_ok = false;
        }
    }

    if do_comparator {
        let targets: Vec<PathBuf> = if let Some(pkg) = package {
            let p = PathBuf::from(&pkg);
            vec![if p.is_absolute() { p } else { root.join(p) }]
        } else {
            match find_palomar_packages(&root) {
                Ok(pkgs) => pkgs,
                Err(e) => {
                    eprintln!("[FAIL] Palomar package discovery: {}", e);
                    process::exit(1);
                }
            }
        };

        if targets.is_empty() {
            eprintln!("[FAIL] No Palomar packages found for --run-comparator");
            all_ok = false;
        }
        for pkg_dir in targets {
            let rel = pkg_dir
                .strip_prefix(&root)
                .unwrap_or(&pkg_dir)
                .to_string_lossy()
                .replace('\\', "/");
            let (ok_cmp, msg_cmp) = run_live_comparator(&pkg_dir, paranoid);
            if ok_cmp {
                println!("[PASS] Palomar Comparator [{}] (Rust): {}", rel, msg_cmp);
            } else {
                eprintln!("[FAIL] Palomar Comparator [{}] (Rust): {}", rel, msg_cmp);
                all_ok = false;
            }
        }
    }

    if !all_ok {
        process::exit(1);
    }
}
