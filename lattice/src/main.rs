// SPDX-License-Identifier: Apache-2.0
#![forbid(unsafe_code)]

use std::env;
use std::path::PathBuf;
use std::process::ExitCode;

use morpheus_ci_lattice::{find_repo_root, run_self_test};

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    let mut root_arg: Option<PathBuf> = None;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--root" if i + 1 < args.len() => {
                root_arg = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--self-test" => {
                i += 1;
            }
            other => {
                eprintln!("[FAIL] Unknown argument: {other}");
                return ExitCode::from(2);
            }
        }
    }
    let root = match find_repo_root(root_arg.as_deref()) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("[FAIL] {e}");
            return ExitCode::from(1);
        }
    };
    match run_self_test(&root) {
        Ok(msg) => {
            println!("[PASS] {msg}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("[FAIL] {e}");
            ExitCode::from(1)
        }
    }
}
