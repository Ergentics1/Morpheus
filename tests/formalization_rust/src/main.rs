// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
#![forbid(unsafe_code)]
//! Standalone zero-dependency Pure Rust CLI for Morpheus End-to-End
//! Formalization Ledger & Palomar Registry verification (`CI-14`).

use std::env;
use std::fs;
use std::io::{self, BufRead, Write};
use std::path::PathBuf;
use std::process;

use morpheus_formalization_audit::crypto::sha256_hex;
use morpheus_formalization_audit::find_repo_root;
use morpheus_formalization_audit::json::parse_json;
use morpheus_formalization_audit::lean_lex::strip_lean_comments_and_strings;
use morpheus_formalization_audit::ledger::{
    load_ledger, render_markdown, run_formalization_self_test_scoped, verify_ledger_manifest,
};
use morpheus_formalization_audit::palomar::{
    find_palomar_packages, run_live_comparator, run_palomar_self_test,
};

fn unescape_batch_line(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some('\\') => out.push('\\'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
                None => out.push('\\'),
            }
        } else {
            out.push(c);
        }
    }
    out
}

fn escape_batch_line(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            other => out.push(other),
        }
    }
    out
}

fn run_parse_json_batch() -> i32 {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());
    for line in stdin.lock().lines() {
        let raw = match line {
            Ok(l) => l,
            Err(_) => return 1,
        };
        let decoded = unescape_batch_line(&raw);
        match parse_json(&decoded) {
            Ok(v) => {
                let _ = writeln!(out, "OK {}", escape_batch_line(&v.to_compact_string()));
            }
            Err(_) => {
                let _ = writeln!(out, "ERR");
            }
        }
    }
    let _ = out.flush();
    0
}

fn run_lex_lean_batch() -> i32 {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());
    for line in stdin.lock().lines() {
        let raw = match line {
            Ok(l) => l,
            Err(_) => return 1,
        };
        let decoded = unescape_batch_line(&raw);
        let stripped = strip_lean_comments_and_strings(&decoded);
        let _ = writeln!(out, "{}", escape_batch_line(&stripped));
    }
    let _ = out.flush();
    0
}

fn print_usage() {
    eprintln!(
        "Usage: morpheus-formalization-audit [OPTIONS]\n\
         \n\
         Options:\n\
           --self-test            Run F1-F7 ledger audit, MANIFEST.sha256, and Palomar audit + traps (default)\n\
           --emit-md              Deterministically regenerate FORMALIZATION_LEDGER.md\n\
           --live-lean            Also run live Lean.collectAxioms & F8 MetaM over compiled .olean artifacts\n\
           --core-only            Scope --live-lean strictly to the 6 core Pure Lean projects\n\
           --run-comparator       Execute live sandboxed bwrap lake comparator (3-kernel default)\n\
           --package <relpath>    Restrict --live-lean and/or --run-comparator to one Palomar package directory\n\
           --paranoid             Escalate --run-comparator to all 6 kernels (--paranoid)\n\
           --parse-json-batch     Read escaped JSON lines from stdin; emit OK <canonical> or ERR\n\
           --lex-lean-batch       Read escaped Lean 4 lines from stdin; emit stripped Lean 4\n\
           --repo-root <path>     Explicit path to Morpheus repository root\n\
           -h, --help             Show this help message"
    );
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let mut do_self_test = false;
    let mut do_emit_md = false;
    let mut live_lean = false;
    let mut core_only = false;
    let mut do_comparator = false;
    let mut paranoid = false;
    let mut package: Option<String> = None;
    let mut repo_root_arg: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--parse-json-batch" => process::exit(run_parse_json_batch()),
            "--lex-lean-batch" => process::exit(run_lex_lean_batch()),
            "--self-test" => do_self_test = true,
            "--emit-md" => do_emit_md = true,
            "--live-lean" => live_lean = true,
            "--core-only" => core_only = true,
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

    if package.is_some() && core_only {
        eprintln!("[FAIL] Cannot combine --package with --core-only");
        process::exit(2);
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

        let (ok_for, msg_for) = run_formalization_self_test_scoped(
            &root,
            true,
            live_lean,
            package.as_deref(),
            core_only,
        );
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
        let targets: Vec<PathBuf> = if let Some(ref pkg) = package {
            let p = PathBuf::from(pkg);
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
