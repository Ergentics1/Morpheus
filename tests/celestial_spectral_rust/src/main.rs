// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
#![forbid(unsafe_code)]
#![forbid(deprecated, deprecated_in_future, non_ascii_idents)]

use morpheus_celestial_spectral::{audit_horizon_readonly, run_all_traps};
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
    let show_ab = args.iter().any(|a| a == "--ab-neural");
    let do_horizon = args.iter().any(|a| a == "--audit-horizon");

    let summary = match run_all_traps() {
        Ok(s) => s,
        Err(e) => {
            if json_mode {
                println!(
                    "{{\"schema\":\"morpheus.verdict.v1\",\"engine\":\"celestial_spectral_rust\",\"language\":\"Rust Ed. 2024\",\"status\":\"FAIL\",\"traps_passed\":0,\"traps_total\":22,\"digest\":\"err=0x0000000000000000\"}}"
                );
            } else {
                eprintln!("[FAIL] {e}");
            }
            return ExitCode::FAILURE;
        }
    };

    if do_horizon {
        let root = find_repo_root();
        match audit_horizon_readonly(&root) {
            Ok(lines) => {
                if !json_mode {
                    println!("=== Horizon Series Read-Only Governing-Equation Audit ===");
                    for line in lines {
                        println!("{line}");
                    }
                }
            }
            Err(e) => {
                if json_mode {
                    println!(
                        "{{\"schema\":\"morpheus.verdict.v1\",\"engine\":\"celestial_spectral_rust\",\"language\":\"Rust Ed. 2024\",\"status\":\"FAIL\",\"traps_passed\":{},\"traps_total\":{},\"digest\":\"xor=0x{:016x}\"}}",
                        summary.traps_passed, summary.traps_total, summary.seam_xor
                    );
                } else {
                    eprintln!("[FAIL] {e}");
                }
                return ExitCode::FAILURE;
            }
        }
    }

    if json_mode {
        println!(
            "{{\"schema\":\"morpheus.verdict.v1\",\"engine\":\"celestial_spectral_rust\",\"language\":\"Rust Ed. 2024\",\"status\":\"PASS\",\"traps_passed\":{},\"traps_total\":{},\"digest\":\"xor=0x{:016x}\"}}",
            summary.traps_passed, summary.traps_total, summary.seam_xor
        );
        return ExitCode::SUCCESS;
    }

    for line in &summary.trap_lines {
        println!("{line}");
    }
    if show_ab {
        println!("=== Empirical A/B Test: Physics (0 weights) vs. Minimal Neural Weights ===");
        for r in &summary.ab_reports {
            println!(
                "  {:<22} params(phys={},nn={})  ID_err(phys={:.3e},nn={:.3e})  OOD_err(phys={:.3e},nn={:.3e})  flux_err(phys={:.2e},nn={:.2e})  min(phys={:.3e},nn={:.3e})  us(phys={},nn={})",
                r.task,
                r.physics_params,
                r.neural_params,
                r.physics_id_err,
                r.neural_id_err,
                r.physics_ood_err,
                r.neural_ood_err,
                r.physics_flux_err,
                r.neural_flux_err,
                r.physics_min_val,
                r.neural_min_val,
                r.physics_us,
                r.neural_us,
            );
        }
    }
    println!(
        "[PASS] Morpheus Celestial-Spectral-JWST Bot (Rust Ed. 2024): {}/{} traps (C01-C06, S01-S05, P01-P05, N01-N03, FP1-FP3) OK (xor=0x{:016x}, fnv=0x{:016x})",
        summary.traps_passed, summary.traps_total, summary.seam_xor, summary.seam_fnv
    );
    ExitCode::SUCCESS
}
