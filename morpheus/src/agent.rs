// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! First-party Apache-2.0 Morpheus Model Allowlist & Deterministic Auto-Prover
//! (`Morpheus-AutoProver-v0.4`).
//!
//! Enforces the repository Active Model Allowlist (`Gemini*` and first-party
//! `Morpheus*` models ONLY) and exposes the untrusted, deterministic multi-strategy
//! LCF certificate synthesizer (`by auto`) whose candidate proofs are always
//! independently verified by the small trusted proof kernel.

use crate::lang::{Env, PropExpr};
use crate::prover::{AutoPlan, synthesize_plan as prover_synthesize_plan};

pub const FIRST_PARTY_PROVER_MODEL: &str = "Morpheus-AutoProver-v0.4";
pub const ALLOWED_MODEL_PREFIXES: &[&str] = &["Gemini", "Morpheus"];

/// Strictly enforces the Morpheus Active Model Allowlist:
/// only `Gemini*` and first-party `Morpheus*` identifiers are permitted.
pub fn is_allowed_model(model: &str) -> bool {
    let trimmed = model.trim();
    if trimmed.is_empty() || !trimmed.bytes().all(|b| (0x20..=0x7E).contains(&b)) {
        return false;
    }
    ALLOWED_MODEL_PREFIXES.iter().any(|prefix| {
        if let Some(rest) = trimmed.strip_prefix(prefix) {
            rest.is_empty()
                || rest.starts_with(' ')
                || rest.starts_with('-')
                || rest.starts_with('_')
                || rest.starts_with('/')
                || rest.starts_with('.')
        } else {
            false
        }
    })
}

/// Deterministic first-party LCF proof synthesizer (`Morpheus-AutoProver-v0.4`).
/// Produces a concrete, checkable mathematical certificate plan for `by auto` goals;
/// soundness rests strictly on the downstream small trusted kernel (`kernel.rs`).
pub fn synthesize_plan(prop: &PropExpr, env: &Env, refuted: bool) -> Result<AutoPlan, String> {
    prover_synthesize_plan(prop, env, refuted)
}
