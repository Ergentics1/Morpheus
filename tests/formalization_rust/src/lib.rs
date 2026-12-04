#![forbid(unsafe_code)]
//! Self-contained, zero-crate Pure Rust End-to-End Formalization & Palomar
//! Registry Pipeline (`CI-14`, MIT License).
//!
//! Independently mirrors and cross-verifies `tests/formalization_audit.py` and
//! `tests/palomar_audit.py` with zero external crates and zero Python runtime:
//! - Pure-Rust FIPS 180-4 SHA-256 (`MANIFEST.sha256` + `FORMALIZATION_LEDGER.md`)
//! - Order-preserving RFC-8259 JSON & YAML `v0.4` parsers
//! - Lean 4 lexical analyzer (`module` header, 10,000-line cap, `NEG-W29` binders)
//! - Gates `F1`–`F6` (`LaTeX` coverage, Lean symbol/axiom coverage, anti-facade,
//!   acyclic DAG + byte-exact `FORMALIZATION_LEDGER.md` emitter, 5/5 negative
//!   traps, and bit-exact keyed `SplitMix64` / `FNV-1a64` seam parity)
//! - Palomar Registry static audit + 6/6 adversarial traps (`P1`–`P6`)
//! - Live `Lean.collectAxioms` `.olean` kernel audit (`--live-lean`)
//! - Live sandboxed `bwrap` 3-kernel / 6-kernel `lake comparator` (`--run-comparator`)

pub mod crypto;
pub mod json;
pub mod lean_lex;
pub mod ledger;
pub mod palomar;
pub mod yaml;

use std::env;
use std::path::{Path, PathBuf};

/// Locate the Morpheus repository root portably:
/// 1. Explicit `--repo-root` if provided,
/// 2. Walk upward from current working directory for `data/formalization/statement_ledger.json`,
/// 3. Fallback to `CARGO_MANIFEST_DIR/../..` (when invoked via Cargo).
pub fn find_repo_root(explicit: Option<&Path>) -> Result<PathBuf, String> {
    let marker = Path::new("data/formalization/statement_ledger.json");

    if let Some(p) = explicit {
        if p.join(marker).is_file() {
            return Ok(p.to_path_buf());
        }
        return Err(format!(
            "Explicit --repo-root '{}' does not contain {}",
            p.display(),
            marker.display()
        ));
    }

    if let Ok(mut cur) = env::current_dir() {
        loop {
            if cur.join(marker).is_file() {
                return Ok(cur);
            }
            if !cur.pop() {
                break;
            }
        }
    }

    let manifest_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf);
    if let Some(r) = manifest_root {
        if r.join(marker).is_file() {
            return Ok(r);
        }
    }

    Err(format!(
        "Could not locate Morpheus repository root containing {}",
        marker.display()
    ))
}
