// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
#![forbid(unsafe_code)]
#![forbid(deprecated, deprecated_in_future, non_ascii_idents)]

use morpheus_spectral_wave_lum::{audit_hs1_srp_readonly, run_all_traps};
use std::env;
use std::path::PathBuf;
use std::process::ExitCode;

fn find_repo_root() -> PathBuf {
    let mut cur = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    loop {
        if cur.join("PROVENANCE.md").is_file() && cur.join("AGENTS.md").is_file() {
            return cur;
        }
        if !cur.pop() {
            return PathBuf::from(".");
        }
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let json_mode = args.iter().any(|a| a == "--json");
    let do_hs1 = args.iter().any(|a| a == "--audit-hs1");

    let summary = match run_all_traps() {
        Ok(s) => s,
        Err(e) => {
            if json_mode {
                println!(
                    "{{\"schema\":\"morpheus.verdict.v1\",\"engine\":\"spectral_wave_lum_rust\",\"language\":\"Rust Ed. 2024\",\"status\":\"FAIL\",\"traps_passed\":0,\"traps_total\":18,\"digest\":\"err=0x0000000000000000\"}}"
                );
            } else {
                eprintln!("[FAIL] {e}");
            }
            return ExitCode::FAILURE;
        }
    };

    let hs1_line = if do_hs1 {
        let root = find_repo_root();
        match audit_hs1_srp_readonly(&root) {
            Ok(line) => Some(line),
            Err(e) => {
                if json_mode {
                    println!(
                        "{{\"schema\":\"morpheus.verdict.v1\",\"engine\":\"spectral_wave_lum_rust\",\"language\":\"Rust Ed. 2024\",\"status\":\"FAIL\",\"traps_passed\":{},\"traps_total\":{},\"digest\":\"xor=0x{:016x}\"}}",
                        summary.traps_passed, summary.traps_total, summary.seam_xor
                    );
                } else {
                    eprintln!("[FAIL] {e}");
                }
                return ExitCode::FAILURE;
            }
        }
    } else {
        None
    };

    if json_mode {
        println!(
            "{{\"schema\":\"morpheus.verdict.v1\",\"engine\":\"spectral_wave_lum_rust\",\"language\":\"Rust Ed. 2024\",\"status\":\"PASS\",\"traps_passed\":{},\"traps_total\":{},\"digest\":\"xor=0x{:016x}\"}}",
            summary.traps_passed, summary.traps_total, summary.seam_xor
        );
        return ExitCode::SUCCESS;
    }

    if let Some(line) = hs1_line {
        println!("{line}");
    }
    for line in &summary.trap_lines {
        println!("{line}");
    }
    println!(
        "[PASS] Morpheus Spectral-Wave-Luminosity Bot (Rust Ed. 2024): {}/{} traps (SP01-SP06, WV01-WV06, LM01-LM06) OK (xor=0x{:016x}, fnv=0x{:016x})",
        summary.traps_passed, summary.traps_total, summary.seam_xor, summary.seam_fnv
    );
    ExitCode::SUCCESS
}
