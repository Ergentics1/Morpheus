#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process;

use morpheus_correspondence_audit::{
    find_repo_root, parse_json, render_markdown, run_self_test, sha256_hex,
};

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let mut self_test = false;
    let mut emit_md = false;
    let mut repo_root_arg: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--self-test" => self_test = true,
            "--emit-md" => emit_md = true,
            "--repo-root" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("[FAIL] --repo-root requires a path");
                    process::exit(2);
                }
                repo_root_arg = Some(PathBuf::from(&args[i]));
            }
            other => {
                eprintln!("[FAIL] Unknown argument: {other}");
                process::exit(2);
            }
        }
        i += 1;
    }

    let root = match find_repo_root(repo_root_arg.as_deref()) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("[FAIL] Correspondence Audit (Rust): {e}");
            process::exit(1);
        }
    };

    if emit_md {
        let raw = match fs::read_to_string(root.join("data/correspondence/correspondence_ledger.json")) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("[FAIL] {e}");
                process::exit(1);
            }
        };
        let ledger = match parse_json(&raw) {
            Ok(v) => v,
            Err(e) => {
                eprintln!("[FAIL] {e}");
                process::exit(1);
            }
        };
        let rendered = match render_markdown(&ledger) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("[FAIL] {e}");
                process::exit(1);
            }
        };
        let md_path = root.join("CORRESPONDENCE_LEDGER.md");
        if let Err(e) = fs::write(&md_path, rendered.as_bytes()) {
            eprintln!("[FAIL] write {}: {e}", md_path.display());
            process::exit(1);
        }
        let digest = sha256_hex(rendered.as_bytes());
        println!(
            "[EMIT] CORRESPONDENCE_LEDGER.md ({} bytes, sha256={digest})",
            rendered.len()
        );
        if !self_test {
            return;
        }
    }

    match run_self_test(&root, true) {
        Ok(msg) => println!("[PASS] Correspondence Audit (Rust): {msg}"),
        Err(e) => {
            eprintln!("[FAIL] Correspondence Audit (Rust): {e}");
            process::exit(1);
        }
    }
}
