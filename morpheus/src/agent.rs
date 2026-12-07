//! First-party Apache-2.0 Morpheus Model Allowlist & Deterministic Auto-Prover
//! (`Morpheus-AutoProver-v0.1`).
//!
//! Enforces the repository Active Model Allowlist (`Gemini*` and first-party
//! `Morpheus*` models ONLY) and provides an untrusted, deterministic LCF
//! tactic synthesizer (`by auto`) whose candidate tactics are always verified
//! by the small trusted proof kernel.

use crate::lang::{Env, Expr, PropExpr, RelOp, Tactic, Value, eval_expr};

pub const FIRST_PARTY_PROVER_MODEL: &str = "Morpheus-AutoProver-v0.1";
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

/// Deterministic first-party LCF tactic synthesizer (`Morpheus-AutoProver-v0.1`).
/// Produces a concrete tactic for `by auto` goals; soundness rests strictly on
/// the downstream small trusted kernel (`kernel::verify_prop`).
pub fn synthesize_tactic(prop: &PropExpr, env: &Env, refuted: bool) -> Result<Tactic, String> {
    match prop {
        PropExpr::Dvd(a_e, _) => match eval_expr(a_e, env)? {
            Value::Poly(_) => Ok(Tactic::PolyDvd),
            _ => Ok(Tactic::ExactIntDvd),
        },
        PropExpr::Congruent(_, _, _) => Ok(Tactic::ExactIntMod),
        PropExpr::TotallyReal(_) => Ok(Tactic::HermiteSylvester),
        PropExpr::PosDef(_) => Ok(Tactic::MatrixPd),
        PropExpr::InInterval(_, _) => Ok(Tactic::IntervalBound),
        PropExpr::Rel(op, lhs_e, rhs_e) => {
            if let Expr::Call(fn_name, _) = lhs_e {
                if fn_name == "sturm_total_real" || fn_name == "sturm_count" {
                    return Ok(Tactic::SturmRoots);
                }
                if fn_name == "det" && !refuted && *op == RelOp::Eq {
                    return Ok(Tactic::MatrixDet);
                }
            }
            let lv = eval_expr(lhs_e, env)?;
            let rv = eval_expr(rhs_e, env)?;
            if matches!(lv, Value::Iv(_)) || matches!(rv, Value::Iv(_)) {
                return Ok(Tactic::IntervalBound);
            }
            if matches!(lv, Value::Poly(_)) || matches!(rv, Value::Poly(_)) {
                return Ok(Tactic::PolyEq);
            }
            match (*op, refuted) {
                (RelOp::Eq, false) => Ok(Tactic::ExactRatEq),
                (RelOp::Neq, false) | (RelOp::Eq, true) => Ok(Tactic::ExactRatNeq),
                (RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge, _) => Ok(Tactic::ExactRatIneq),
                (RelOp::Neq, true) => {
                    Err("auto-prover: refuting '!=' reduces to '==' (write positive theorem)".to_string())
                }
            }
        }
    }
}
