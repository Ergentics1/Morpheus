// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
#![forbid(unsafe_code)]
#![forbid(deprecated)]
#![forbid(non_ascii_idents)]

use std::env;
use std::path::PathBuf;
use std::process::ExitCode;

use morpheus_ci_lattice::{
    attest_paper_workspace, audit_cloud_env, audit_elf_file, audit_elf_file_freestanding,
    find_repo_root, run_benchmark, run_self_test, PaperFormatPolicy,
};

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    let mut root_arg: Option<PathBuf> = None;
    let mut attest_dir: Option<String> = None;
    let mut audit_elf_paths: Vec<(PathBuf, bool)> = Vec::new();
    let mut do_bench = false;
    let mut do_self_test = false;
    let mut do_audit_env = false;
    let mut legacy_paper = false;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--root" if i + 1 < args.len() => {
                root_arg = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--attest-paper" if i + 1 < args.len() => {
                attest_dir = Some(args[i + 1].clone());
                i += 2;
            }
            "--audit-elf" if i + 1 < args.len() => {
                audit_elf_paths.push((PathBuf::from(&args[i + 1]), false));
                i += 2;
            }
            "--audit-elf-freestanding" if i + 1 < args.len() => {
                audit_elf_paths.push((PathBuf::from(&args[i + 1]), true));
                i += 2;
            }
            "--audit-env" => {
                do_audit_env = true;
                i += 1;
            }
            "--legacy-paper" => {
                legacy_paper = true;
                i += 1;
            }
            "--benchmark" => {
                do_bench = true;
                i += 1;
            }
            "--self-test" => {
                do_self_test = true;
                i += 1;
            }
            other => {
                eprintln!("[FAIL] Unknown argument: {other}");
                return ExitCode::from(2);
            }
        }
    }
    if !do_bench && !do_audit_env && attest_dir.is_none() && audit_elf_paths.is_empty() {
        do_self_test = true;
    }

    if do_audit_env {
        match audit_cloud_env() {
            Ok(msg) => println!("[PASS] {msg}"),
            Err(e) => {
                eprintln!("[FAIL] {e}");
                return ExitCode::from(1);
            }
        }
    }

    for (elf_path, freestanding) in &audit_elf_paths {
        let res = if *freestanding {
            audit_elf_file_freestanding(elf_path)
        } else {
            audit_elf_file(elf_path)
        };
        match res {
            Ok(msg) => println!("[PASS] {msg}"),
            Err(e) => {
                eprintln!("[FAIL] {e}");
                return ExitCode::from(1);
            }
        }
    }

    if !do_self_test && attest_dir.is_none() && !do_bench {
        return ExitCode::SUCCESS;
    }

    let root = match find_repo_root(root_arg.as_deref()) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("[FAIL] {e}");
            return ExitCode::from(1);
        }
    };

    if do_self_test {
        match run_self_test(&root) {
            Ok(msg) => println!("[PASS] {msg}"),
            Err(e) => {
                eprintln!("[FAIL] {e}");
                return ExitCode::from(1);
            }
        }
    }
    if let Some(rel) = attest_dir {
        let policy = if legacy_paper {
            PaperFormatPolicy::LEGACY_BASELINE
        } else {
            PaperFormatPolicy::STRICT
        };
        match attest_paper_workspace(&root, &rel, policy) {
            Ok(msg) => println!("[PASS] {msg}"),
            Err(e) => {
                eprintln!("[FAIL] {e}");
                return ExitCode::from(1);
            }
        }
    }
    if do_bench {
        match run_benchmark() {
            Ok(msg) => println!("[PASS] {msg}"),
            Err(e) => {
                eprintln!("[FAIL] {e}");
                return ExitCode::from(1);
            }
        }
    }
    ExitCode::SUCCESS
}
