// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! First-party Apache-2.0 `Morpheus-AutoProver-v0.4` multi-strategy synthesis portfolio.
//!
//! Coordinates Farkas linear arithmetic, Exact Polynomial Ideal Membership (`ideal.rs`),
//! Rational SOS / Putinar Ideal Positivstellensatz / Symmetric Order Cone / Artin Hilbert-17th,
//! Universal Rational-Function Clearing (incl. rational hypotheses), Polynomial / Rational
//! Telescoping / Rational Geometric Summation & Modular Periodicity Induction, Bezout
//! Coprimality, Universal `sqrt(d)` Irrationality Descent, Adaptive Interval Refinement,
//! and Counterexample-Guided Falsification.
//!
//! Soundness guarantee (zero-trust LCF architecture): every `AutoPlan` emitted here is
//! strictly untrusted until independently re-verified by the small trusted kernel (`kernel.rs`).

pub mod farkas;
pub mod ideal;
pub mod induction;
pub mod number_theory;
pub mod power_ind;
pub mod rat_func;
pub mod sos;

use crate::lang::{Domain, Env, Expr, PropExpr, RelOp, Tactic, Value, eval_expr, expr_to_mpoly};
use crate::math::{BigRat, Interval, MPoly};
use farkas::{FarkasCert, FarkasOutcome, LinearConstraint, mpoly_to_linear, prove_or_refute_linear};
use ideal::{IdealEqCert, IdealEqOutcome, prove_or_refute_ideal_eq};
use induction::{
    ModDivCert, ModDivOutcome, SumInductionCert, find_sum_counterexample, prove_or_refute_mod_div,
    synthesize_sum_induction,
};
use number_theory::{
    BezoutCert, IrrationalSqrtCert, IrrationalSqrtOutcome, synthesize_ground_bezout,
    synthesize_poly_bezout, try_irrational_sqrt,
};
use power_ind::{
    PowerIndCert, PowerIndOutcome, prove_or_refute_power_ind, split_multi_binders,
    try_involution_sum,
};
use rat_func::{RatFuncCert, RatFuncOutcome, prove_or_refute_rat_func};
use sos::{SosCert, SosOutcome, lower_poly_hyp_or_goal, prove_or_refute_poly_ineq};

#[derive(Clone, Debug)]
pub enum AutoPlan {
    /// Delegate directly to an existing ground kernel tactic.
    Ground(Tactic),
    /// Ground interval inequality with adaptively refined `sqrt_iv`/`pi_iv`/`exp_iv` iteration count.
    AdaptiveInterval {
        op: RelOp,
        lhs: Interval,
        rhs: Interval,
        iters_used: usize,
    },
    /// Universal polynomial identity `L(x) == R(x)` over `vars`.
    PolyIdentity {
        vars: Vec<String>,
        domain: Domain,
        lhs: MPoly,
        rhs: MPoly,
    },
    /// Universal polynomial equality proved via exact ideal cofactors `g(x) == sum_i c_i(x) * h_i(x)`.
    IdealEq(IdealEqCert),
    /// Universal polynomial inequality proved by exact SOS / Putinar Ideal / PosMult / Order Cone / Artin.
    Sos {
        vars: Vec<String>,
        domain: Domain,
        hyps: Vec<(MPoly, bool, bool)>,
        goal_poly: MPoly,
        cert: SosCert,
    },
    /// Universal linear entailment proved by exact Farkas Lemma multipliers.
    Farkas {
        vars: Vec<String>,
        domain: Domain,
        hyps: Vec<(MPoly, bool, bool)>,
        goal_poly: MPoly,
        /// For equality goals `g == 0`, holds two Farkas certs (`g >= 0` and `-g >= 0`).
        certs: Vec<FarkasCert>,
    },
    /// Universal finite summation induction over Nat (polynomial, rational telescoping, geometric).
    SumInd(SumInductionCert),
    /// Universal arbitrary-exponent power induction & finite-ensemble involution sums (`v0.5`).
    PowerInd(PowerIndCert),
    /// Universal modular periodicity divisibility induction over Nat.
    ModDiv(ModDivCert),
    /// Integer or universal polynomial Bezout coprimality `u*a + v*b == 1`.
    Bezout(BezoutCert),
    /// Universal irrationality of `sqrt(d)` via odd-prime descent.
    IrrationalSqrt(IrrationalSqrtCert),
    /// Universal rational-function identity/inequality with certified non-vanishing denominators.
    RatFunc(RatFuncCert),
    /// Exact rational/integer counterexample proving a `refute` declaration!
    Counterexample {
        vars: Vec<String>,
        domain: Domain,
        point: Vec<BigRat>,
    },
}

/// Evaluates an expression while refining `sqrt_iv`, `pi_iv`, and `exp_iv` up to `min_iters`.
fn eval_with_sqrt_iters(expr: &Expr, env: &Env, min_iters: usize) -> Result<Value, String> {
    match expr {
        Expr::Call(name, args) if name == "sqrt_iv" && args.len() == 2 => {
            let x = eval_with_sqrt_iters(&args[0], env, min_iters)?.as_rat()?;
            let orig = eval_with_sqrt_iters(&args[1], env, min_iters)?
                .as_int()?
                .to_usize()
                .ok_or_else(|| "sqrt_iv iters must be non-negative".to_string())?;
            Ok(Value::Iv(Interval::sqrt_bounds(&x, orig.max(min_iters))?))
        }
        Expr::Call(name, args) if name == "pi_iv" && args.len() == 1 => {
            let orig = eval_with_sqrt_iters(&args[0], env, min_iters)?
                .as_int()?
                .to_usize()
                .ok_or_else(|| "pi_iv iters must be non-negative".to_string())?;
            Ok(Value::Iv(Interval::pi_bounds(orig.max(min_iters).min(10))?))
        }
        Expr::Call(name, args) if name == "exp_iv" && args.len() == 2 => {
            let x = eval_with_sqrt_iters(&args[0], env, min_iters)?.as_rat()?;
            let orig = eval_with_sqrt_iters(&args[1], env, min_iters)?
                .as_int()?
                .to_usize()
                .ok_or_else(|| "exp_iv iters must be non-negative".to_string())?;
            Ok(Value::Iv(Interval::exp_bounds(&x, orig.max(min_iters).min(14))?))
        }
        Expr::Call(name, args) if (name == "lo" || name == "hi" || name == "width") && args.len() == 1 => {
            let iv = eval_with_sqrt_iters(&args[0], env, min_iters)?.as_iv()?;
            match name.as_str() {
                "lo" => Ok(Value::Rat(iv.lo().clone())),
                "hi" => Ok(Value::Rat(iv.hi().clone())),
                _ => Ok(Value::Rat(iv.width())),
            }
        }
        Expr::Neg(inner) => match eval_with_sqrt_iters(inner, env, min_iters)? {
            Value::Iv(iv) => Ok(Value::Iv(iv.neg())),
            Value::Rat(r) => Ok(Value::Rat(r.neg())),
            Value::Int(n) => Ok(Value::Int(n.neg())),
            other => Err(format!("cannot negate {other}")),
        },
        Expr::Bin(op, l, r) => {
            let lv = eval_with_sqrt_iters(l, env, min_iters)?;
            let rv = eval_with_sqrt_iters(r, env, min_iters)?;
            if matches!(lv, Value::Iv(_)) || matches!(rv, Value::Iv(_)) {
                let a = lv.as_iv()?;
                let b = rv.as_iv()?;
                return match op {
                    crate::lang::ast::BinOp::Add => Ok(Value::Iv(a.add(&b))),
                    crate::lang::ast::BinOp::Sub => Ok(Value::Iv(a.sub(&b))),
                    crate::lang::ast::BinOp::Mul => Ok(Value::Iv(a.mul(&b))),
                    crate::lang::ast::BinOp::Div => Ok(Value::Iv(a.div(&b)?)),
                    _ => Err("unsupported interval op".to_string()),
                };
            }
            eval_expr(expr, env)
        }
        _ => eval_expr(expr, env),
    }
}

fn contains_sqrt_iv(expr: &Expr) -> bool {
    match expr {
        Expr::Call(name, args) => {
            matches!(name.as_str(), "sqrt_iv" | "pi_iv" | "exp_iv")
                || args.iter().any(contains_sqrt_iv)
        }
        Expr::Neg(a) | Expr::Abs(a) => contains_sqrt_iv(a),
        Expr::Bin(_, a, b) => contains_sqrt_iv(a) || contains_sqrt_iv(b),
        _ => false,
    }
}

fn check_iv_rel(op: RelOp, lhs: &Interval, rhs: &Interval) -> bool {
    match op {
        RelOp::Lt => lhs.hi() < rhs.lo(),
        RelOp::Le => lhs.hi() <= rhs.lo(),
        RelOp::Gt => lhs.lo() > rhs.hi(),
        RelOp::Ge => lhs.lo() >= rhs.hi(),
        RelOp::Eq => lhs.lo() == lhs.hi() && rhs.lo() == rhs.hi() && lhs.lo() == rhs.lo(),
        RelOp::Neq => lhs.hi() < rhs.lo() || rhs.hi() < lhs.lo(),
    }
}

fn negate_rel(op: RelOp) -> RelOp {
    match op {
        RelOp::Eq => RelOp::Neq,
        RelOp::Neq => RelOp::Eq,
        RelOp::Lt => RelOp::Ge,
        RelOp::Le => RelOp::Gt,
        RelOp::Gt => RelOp::Le,
        RelOp::Ge => RelOp::Lt,
    }
}

/// Primary multi-strategy auto-prover portfolio (`Morpheus-AutoProver-v0.4`).
pub fn synthesize_plan(prop: &PropExpr, env: &Env, refuted: bool) -> Result<AutoPlan, String> {
    match prop {
        PropExpr::Coprime(a_e, b_e) => {
            if refuted {
                return Err("refute on ground coprime unsupported".to_string());
            }
            Ok(AutoPlan::Bezout(synthesize_ground_bezout(a_e, b_e, env)?))
        }
        PropExpr::Forall {
            vars,
            domain,
            hyps,
            body,
        } => synthesize_forall(vars, *domain, hyps, body, env, refuted),
        PropExpr::MultiForall {
            binders,
            hyps,
            body,
        } => {
            let (nat_vars, val_vars, val_domain) = split_multi_binders(binders)?;
            match prove_or_refute_power_ind(
                &nat_vars,
                &val_vars,
                val_domain,
                hyps,
                body,
                env,
                refuted,
            )? {
                PowerIndOutcome::Proved(cert) => {
                    if refuted {
                        Err("cannot refute: universal power/involution theorem holds universally".to_string())
                    } else {
                        Ok(AutoPlan::PowerInd(cert))
                    }
                }
                PowerIndOutcome::Counterexample { all_vars, point } => {
                    if refuted {
                        Ok(AutoPlan::Counterexample {
                            vars: all_vars,
                            domain: val_domain,
                            point,
                        })
                    } else {
                        Err(format!(
                            "universal power/involution theorem is FALSE (counterexample {point:?})"
                        ))
                    }
                }
            }
        }
        PropExpr::Dvd(a_e, _) => match eval_expr(a_e, env)? {
            Value::Poly(_) => Ok(AutoPlan::Ground(Tactic::PolyDvd)),
            _ => Ok(AutoPlan::Ground(Tactic::ExactIntDvd)),
        },
        PropExpr::Congruent(_, _, _) => Ok(AutoPlan::Ground(Tactic::ExactIntMod)),
        PropExpr::TotallyReal(_) => Ok(AutoPlan::Ground(Tactic::HermiteSylvester)),
        PropExpr::PosDef(_) => Ok(AutoPlan::Ground(Tactic::MatrixPd)),
        PropExpr::InInterval(_, _) => Ok(AutoPlan::Ground(Tactic::IntervalBound)),
        PropExpr::Rel(op, lhs_e, rhs_e) => {
            if let Expr::Call(fn_name, _) = lhs_e {
                if fn_name == "sturm_total_real" || fn_name == "sturm_count" {
                    return Ok(AutoPlan::Ground(Tactic::SturmRoots));
                }
                if fn_name == "det" && !refuted && *op == RelOp::Eq {
                    return Ok(AutoPlan::Ground(Tactic::MatrixDet));
                }
            }
            let lv = eval_expr(lhs_e, env)?;
            let rv = eval_expr(rhs_e, env)?;
            if matches!(lv, Value::Iv(_)) || matches!(rv, Value::Iv(_)) {
                let eff_op = if refuted { negate_rel(*op) } else { *op };
                let li = lv.as_iv()?;
                let ri = rv.as_iv()?;
                if check_iv_rel(eff_op, &li, &ri) {
                    return Ok(AutoPlan::Ground(Tactic::IntervalBound));
                }
                // Adaptive interval precision refinement when `sqrt_iv`/`pi_iv`/`exp_iv` needs tighter brackets!
                if contains_sqrt_iv(lhs_e) || contains_sqrt_iv(rhs_e) {
                    for iters in [3usize, 5, 7, 9] {
                        let li2 = eval_with_sqrt_iters(lhs_e, env, iters)?.as_iv()?;
                        let ri2 = eval_with_sqrt_iters(rhs_e, env, iters)?.as_iv()?;
                        if check_iv_rel(eff_op, &li2, &ri2) {
                            return Ok(AutoPlan::AdaptiveInterval {
                                op: eff_op,
                                lhs: li2,
                                rhs: ri2,
                                iters_used: iters,
                            });
                        }
                    }
                }
                return Ok(AutoPlan::Ground(Tactic::IntervalBound));
            }
            if matches!(lv, Value::Poly(_)) || matches!(rv, Value::Poly(_)) {
                return Ok(AutoPlan::Ground(Tactic::PolyEq));
            }
            match (*op, refuted) {
                (RelOp::Eq, false) => Ok(AutoPlan::Ground(Tactic::ExactRatEq)),
                (RelOp::Neq, false) | (RelOp::Eq, true) => Ok(AutoPlan::Ground(Tactic::ExactRatNeq)),
                (RelOp::Lt | RelOp::Le | RelOp::Gt | RelOp::Ge, _) => {
                    Ok(AutoPlan::Ground(Tactic::ExactRatIneq))
                }
                (RelOp::Neq, true) => Err(
                    "auto-prover: refuting '!=' reduces to '==' (write positive theorem)"
                        .to_string(),
                ),
            }
        }
    }
}

fn contains_sum_expr(e: &Expr) -> bool {
    match e {
        Expr::Sum { .. } => true,
        Expr::Neg(a) | Expr::Abs(a) => contains_sum_expr(a),
        Expr::Bin(_, a, b) => contains_sum_expr(a) || contains_sum_expr(b),
        Expr::Call(_, args) | Expr::PolyLit(args) => args.iter().any(contains_sum_expr),
        Expr::MatLit(rows) => rows.iter().any(|r| r.iter().any(contains_sum_expr)),
        _ => false,
    }
}

fn synthesize_forall(
    vars: &[String],
    domain: Domain,
    hyps: &[PropExpr],
    body: &PropExpr,
    env: &Env,
    refuted: bool,
) -> Result<AutoPlan, String> {
    // 1. Universal polynomial Bezout coprimality: `forall n, coprime(a(n), b(n))`
    if let PropExpr::Coprime(a_e, b_e) = body {
        if hyps.is_empty() && !refuted {
            return Ok(AutoPlan::Bezout(synthesize_poly_bezout(vars, a_e, b_e, env)?));
        }
    }

    // 2. Universal modular periodicity divisibility / congruence over Nat
    if matches!(body, PropExpr::Dvd(_, _) | PropExpr::Congruent(_, _, _)) {
        if domain != Domain::Nat || !hyps.is_empty() {
            return Err("mod_div_induction requires unconstrained 'forall n : Nat'".to_string());
        }
        return match prove_or_refute_mod_div(vars, body, env)? {
            ModDivOutcome::Proved(cert) => {
                if refuted {
                    Err("cannot refute: universal modular divisibility holds for all n : Nat".to_string())
                } else {
                    Ok(AutoPlan::ModDiv(cert))
                }
            }
            ModDivOutcome::Counterexample(r) => {
                if refuted {
                    Ok(AutoPlan::Counterexample {
                        vars: vars.to_vec(),
                        domain,
                        point: vec![BigRat::from_i64(r as i64)],
                    })
                } else {
                    Err(format!(
                        "universal modular divisibility is FALSE (counterexample {}={r})",
                        vars[0]
                    ))
                }
            }
        };
    }

    // 3. Finite summation induction (`sum(k, lo, n, ...)`, including rational telescoping & geometric)
    if let PropExpr::Rel(RelOp::Eq, l, r) = body {
        if contains_sum_expr(l) || contains_sum_expr(r) {
            if domain != Domain::Nat || !hyps.is_empty() {
                return Err("sum_induction requires unconstrained 'forall n : Nat'".to_string());
            }
            if refuted {
                if let Some(n) = find_sum_counterexample(vars, body, env) {
                    return Ok(AutoPlan::Counterexample {
                        vars: vars.to_vec(),
                        domain,
                        point: vec![BigRat::from_i64(n as i64)],
                    });
                }
                if synthesize_sum_induction(vars, body, env).is_ok() {
                    return Err(
                        "cannot refute: universal finite summation identity holds for all n : Nat"
                            .to_string(),
                    );
                }
                return Err("sum_induction refute: no finite counterexample found in n <= 8".to_string());
            }
            return match synthesize_sum_induction(vars, body, env) {
                Ok(cert) => Ok(AutoPlan::SumInd(cert)),
                Err(e) => {
                    if let Some(pcert) = try_involution_sum(vars, &[], Domain::Rat, hyps, body, env) {
                        return Ok(AutoPlan::PowerInd(pcert));
                    }
                    if let Some(n) = find_sum_counterexample(vars, body, env) {
                        Err(format!(
                            "universal summation identity is FALSE (counterexample {}={n})",
                            vars[0]
                        ))
                    } else {
                        Err(e)
                    }
                }
            };
        }
    }

    // 4. Universal irrationality of sqrt(d): `forall p q : Int, q != 0 => p^2 != d * q^2`
    if let Some(outcome) = try_irrational_sqrt(vars, hyps, body, env)? {
        return match outcome {
            IrrationalSqrtOutcome::Proved(cert) => {
                if refuted {
                    Err(format!("cannot refute: sqrt({}) is universally irrational", cert.d))
                } else {
                    Ok(AutoPlan::IrrationalSqrt(cert))
                }
            }
            IrrationalSqrtOutcome::Counterexample(p, q) => {
                if refuted {
                    Ok(AutoPlan::Counterexample {
                        vars: vars.to_vec(),
                        domain,
                        point: vec![BigRat::from_int(p), BigRat::from_int(q)],
                    })
                } else {
                    Err(format!(
                        "irrational_sqrt is FALSE: perfect square witness (p={p}, q={q})"
                    ))
                }
            }
        };
    }

    // 4a. Single-domain Nat arbitrary-exponent power goals (e.g., `(1 - (1/3)^(2*p + 2)) / 2 < 1 / 2`)
    if domain == Domain::Nat {
        if let PropExpr::Rel(_, lhs_e, rhs_e) = body {
            if expr_to_mpoly(lhs_e, vars, env).is_err() || expr_to_mpoly(rhs_e, vars, env).is_err() {
                if let Ok(outcome) =
                    prove_or_refute_power_ind(vars, &[], Domain::Rat, hyps, body, env, refuted)
                {
                    return match outcome {
                        PowerIndOutcome::Proved(cert) => {
                            if refuted {
                                Err("cannot refute: universal power inequality holds for all Nat".to_string())
                            } else {
                                Ok(AutoPlan::PowerInd(cert))
                            }
                        }
                        PowerIndOutcome::Counterexample { all_vars, point } => {
                            if refuted {
                                Ok(AutoPlan::Counterexample {
                                    vars: all_vars,
                                    domain,
                                    point,
                                })
                            } else {
                                Err(format!(
                                    "universal power inequality is FALSE (counterexample {point:?})"
                                ))
                            }
                        }
                    };
                }
            }
        }
    }

    // 4b. Universal Rational-Function Identity / Inequality (`P(x)/Q(x) op U(x)/V(x)` or rational hypotheses)
    if let PropExpr::Rel(_, lhs_e, rhs_e) = body {
        let body_is_rat =
            expr_to_mpoly(lhs_e, vars, env).is_err() || expr_to_mpoly(rhs_e, vars, env).is_err();
        let hyp_is_rat = hyps.iter().any(|h| match h {
            PropExpr::Rel(_, hl, hr) => {
                expr_to_mpoly(hl, vars, env).is_err() || expr_to_mpoly(hr, vars, env).is_err()
            }
            _ => false,
        });
        if body_is_rat || hyp_is_rat {
            return match prove_or_refute_rat_func(vars, domain, hyps, body, env, refuted)? {
                RatFuncOutcome::Proved(cert) => Ok(AutoPlan::RatFunc(cert)),
                RatFuncOutcome::Counterexample(pt) => Ok(AutoPlan::Counterexample {
                    vars: vars.to_vec(),
                    domain,
                    point: pt,
                }),
            };
        }
    }

    // 5. Universal Polynomial Identity `forall ..., L(x) == R(x)` (no hypotheses)
    if let PropExpr::Rel(RelOp::Eq, lhs_e, rhs_e) = body {
        if hyps.is_empty() {
            let lp = expr_to_mpoly(lhs_e, vars, env)?;
            let rp = expr_to_mpoly(rhs_e, vars, env)?;
            let diff = lp.sub(&rp);
            if diff.is_zero() {
                if refuted {
                    return Err("cannot refute: universal polynomial identity holds identically".to_string());
                }
                return Ok(AutoPlan::PolyIdentity {
                    vars: vars.to_vec(),
                    domain,
                    lhs: lp,
                    rhs: rp,
                });
            }
            if refuted {
                if let Some(pt) = find_nonzero_point(&diff, vars.len(), domain) {
                    return Ok(AutoPlan::Counterexample {
                        vars: vars.to_vec(),
                        domain,
                        point: pt,
                    });
                }
            }
            return Err(format!("polynomial identity failed: residual LHS - RHS = {diff}"));
        }
    }

    // 6. Lower polynomial hypotheses & relational goal
    let mut lowered_hyps: Vec<(MPoly, bool, bool)> = Vec::with_capacity(hyps.len());
    for h in hyps {
        lowered_hyps.push(lower_poly_hyp_or_goal(h, vars, env)?);
    }
    let (goal_poly, goal_is_eq, goal_is_strict) = lower_poly_hyp_or_goal(body, vars, env)?;

    // 6a. Exact Farkas Linear Arithmetic (if ALL hyps and goal are linear, degree <= 1!)
    let all_linear = goal_poly.total_degree() <= 1
        && lowered_hyps.iter().all(|(hp, _, _)| hp.total_degree() <= 1);
    if all_linear {
        let mut lin_hyps = Vec::with_capacity(lowered_hyps.len() + vars.len());
        for (hp, is_eq, is_strict) in &lowered_hyps {
            let (a, b) = mpoly_to_linear(hp)?;
            lin_hyps.push(LinearConstraint {
                a,
                b,
                is_eq: *is_eq,
                is_strict: *is_strict,
            });
        }
        if domain == Domain::Nat {
            for v in 0..vars.len() {
                let mut a = vec![BigRat::zero(); vars.len()];
                a[v] = BigRat::one();
                lin_hyps.push(LinearConstraint {
                    a,
                    b: BigRat::zero(),
                    is_eq: false,
                    is_strict: false,
                });
                let vp = MPoly::var(vars.len(), v)?;
                lowered_hyps.push((vp, false, false));
            }
        }
        let (ga, gb) = mpoly_to_linear(&goal_poly)?;
        if goal_is_eq {
            let g_pos = LinearConstraint {
                a: ga.clone(),
                b: gb.clone(),
                is_eq: false,
                is_strict: false,
            };
            let g_neg = LinearConstraint {
                a: ga.iter().map(BigRat::neg).collect(),
                b: gb.neg(),
                is_eq: false,
                is_strict: false,
            };
            let r1 = prove_or_refute_linear(vars.len(), &lin_hyps, &g_pos)?;
            let r2 = prove_or_refute_linear(vars.len(), &lin_hyps, &g_neg)?;
            return match (r1, r2) {
                (FarkasOutcome::Proved(c1), FarkasOutcome::Proved(c2)) => {
                    if refuted {
                        Err("cannot refute: Farkas linear equality holds universally".to_string())
                    } else {
                        Ok(AutoPlan::Farkas {
                            vars: vars.to_vec(),
                            domain,
                            hyps: lowered_hyps,
                            goal_poly,
                            certs: vec![c1, c2],
                        })
                    }
                }
                (FarkasOutcome::Counterexample(pt), _) | (_, FarkasOutcome::Counterexample(pt)) => {
                    if refuted {
                        Ok(AutoPlan::Counterexample {
                            vars: vars.to_vec(),
                            domain,
                            point: pt,
                        })
                    } else {
                        Err(format!("linear equality FALSE (counterexample {pt:?})"))
                    }
                }
            };
        } else {
            let g_lin = LinearConstraint {
                a: ga,
                b: gb,
                is_eq: false,
                is_strict: goal_is_strict,
            };
            return match prove_or_refute_linear(vars.len(), &lin_hyps, &g_lin)? {
                FarkasOutcome::Proved(cert) => {
                    if refuted {
                        Err("cannot refute: Farkas linear entailment holds universally".to_string())
                    } else {
                        Ok(AutoPlan::Farkas {
                            vars: vars.to_vec(),
                            domain,
                            hyps: lowered_hyps,
                            goal_poly,
                            certs: vec![cert],
                        })
                    }
                }
                FarkasOutcome::Counterexample(pt) => {
                    if refuted {
                        Ok(AutoPlan::Counterexample {
                            vars: vars.to_vec(),
                            domain,
                            point: pt,
                        })
                    } else {
                        Err(format!("Farkas linear entailment FALSE (counterexample {pt:?})"))
                    }
                }
            };
        }
    }

    // 6b. Polynomial Inequality Portfolio (OrthantCone -> UnivariateSOS -> MultivariateSOS ->
    //     SymmetricOrderCone -> PositivstellensatzCone -> PutinarIdealSos -> ArtinHilbert17 + Counterexample Falsifier)
    if !goal_is_eq {
        return match prove_or_refute_poly_ineq(
            vars,
            domain,
            &lowered_hyps,
            &goal_poly,
            goal_is_strict,
            refuted,
        )? {
            SosOutcome::Proved(cert) => {
                if refuted {
                    Err(format!(
                        "cannot refute: universal inequality proved via {}",
                        cert.strategy.as_str()
                    ))
                } else {
                    Ok(AutoPlan::Sos {
                        vars: vars.to_vec(),
                        domain,
                        hyps: lowered_hyps,
                        goal_poly,
                        cert,
                    })
                }
            }
            SosOutcome::Counterexample(pt) => {
                if refuted {
                    Ok(AutoPlan::Counterexample {
                        vars: vars.to_vec(),
                        domain,
                        point: pt,
                    })
                } else {
                    Err(format!(
                        "universal polynomial inequality is FALSE (counterexample {pt:?})"
                    ))
                }
            }
        };
    }

    // 6c. Nonlinear Polynomial Equality under Hypotheses (Exact Ideal Membership `g = sum c_i * h_i`)
    match prove_or_refute_ideal_eq(vars, domain, &lowered_hyps, &goal_poly, refuted)? {
        IdealEqOutcome::Proved(cert) => {
            if refuted {
                Err("cannot refute: universal polynomial ideal equality holds identically".to_string())
            } else {
                Ok(AutoPlan::IdealEq(cert))
            }
        }
        IdealEqOutcome::Counterexample(pt) => {
            if refuted {
                Ok(AutoPlan::Counterexample {
                    vars: vars.to_vec(),
                    domain,
                    point: pt,
                })
            } else {
                Err(format!(
                    "universal polynomial equality is FALSE (counterexample {pt:?})"
                ))
            }
        }
    }
}

fn find_nonzero_point(diff: &MPoly, nvars: usize, domain: Domain) -> Option<Vec<BigRat>> {
    let vals: &[i64] = match domain {
        Domain::Nat => &[0, 1, 2, 3, 4],
        _ => &[0, 1, -1, 2, -2, 3],
    };
    for &v in vals {
        let diag = vec![BigRat::from_i64(v); nvars];
        if diff.eval(&diag).is_ok_and(|r| !r.is_zero()) {
            return Some(diag);
        }
        for i in 0..nvars {
            let mut ax = vec![BigRat::zero(); nvars];
            ax[i] = BigRat::from_i64(v);
            if diff.eval(&ax).is_ok_and(|r| !r.is_zero()) {
                return Some(ax);
            }
        }
    }
    let total = 3usize.checked_pow(nvars as u32).unwrap_or(usize::MAX);
    if nvars <= 6 && total <= 1000 {
        let mut idx = vec![0usize; nvars];
        let mut pt = vec![BigRat::zero(); nvars];
        for _ in 0..total {
            for k in 0..nvars {
                pt[k] = BigRat::from_i64(vals[idx[k]]);
            }
            if diff.eval(&pt).is_ok_and(|r| !r.is_zero()) {
                return Some(pt);
            }
            for k in (0..nvars).rev() {
                idx[k] += 1;
                if idx[k] < 3 {
                    break;
                }
                idx[k] = 0;
            }
        }
    }
    None
}
