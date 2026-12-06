// SPDX-License-Identifier: Apache-2.0
#![forbid(unsafe_code)]

use std::env;
use std::path::PathBuf;
use std::process::ExitCode;

use morpheus_ci_lattice::{
    attest_paper_workspace, find_repo_root, run_benchmark, run_self_test, PaperFormatPolicy,
};

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    let mut root_arg: Option<PathBuf> = None;
    let mut attest_dir: Option<String> = None;
    let mut do_bench = false;
    let mut do_self_test = false;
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
    if !do_bench && attest_dir.is_none() {
        do_self_test = true;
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
