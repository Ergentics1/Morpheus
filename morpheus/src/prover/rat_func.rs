// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Universal Rational-Function Cleared-Denominator Synthesis (`RatFunc`) for `Morpheus-AutoProver-v0.4`.
//!
//! Lowers universally quantified rational-function propositions
//!   `forall (vars : Domain), H_1, ..., H_m => P(x)/Q(x) op U(x)/V(x)`
//! while tracking EVERY syntactic non-constant denominator factor encountered anywhere in the
//! expression trees (including nested divisions such as `1 / (1 / x)` where `x` cancels
//! algebraically). Every syntactic denominator factor `D_i(x)` must receive an independent
//! strict sign certificate (`D_i(x) > 0` or `-D_i(x) > 0`) via Farkas linear arithmetic or
//! strict Positivstellensatz SOS, establishing both `D_i(x) != 0` (preventing division-by-zero
//! soundness escapes) and the exact sign `sigma = sign(Q(x) * V(x)) in {+1, -1}` required for
//! sound inequality clearing.

use crate::lang::{BinOp, Domain, Env, Expr, PropExpr, RelOp, Value, eval_expr};
use crate::math::{BigInt, BigRat, MPoly};
use crate::prover::farkas::{FarkasCert, FarkasOutcome, LinearConstraint, mpoly_to_linear, prove_or_refute_linear};
use crate::prover::ideal::{IdealEqCert, solve_ideal_membership};
use crate::prover::sos::{SosCert, SosCertKind, SosOutcome, lower_poly_hyp_or_goal, prove_or_refute_poly_ineq};

#[derive(Clone, Debug)]
pub enum StrictPosProof {
    Farkas(FarkasCert),
    Sos(SosCert),
}

#[derive(Clone, Debug)]
pub struct DenSignCert {
    /// Irreducible syntactic denominator factor `D_i(x)`.
    pub poly: MPoly,
    /// If `true`, `proof` certifies `D_i(x) > 0`; if `false`, `proof` certifies `-D_i(x) > 0`.
    pub positive: bool,
    pub proof: StrictPosProof,
}

#[derive(Clone, Debug)]
pub enum ClearedGoalCert {
    /// Exact canonical `MPoly` identity `lhs == rhs` (`P * V == U * Q`).
    ZeroIdentity {
        lhs: MPoly,
        rhs: MPoly,
    },
    /// Exact Farkas linear entailment (`2` certs for `== 0`, `1` cert for `>= 0` or `> 0`).
    Farkas(Vec<FarkasCert>),
    /// Exact polynomial ideal membership certificate for cleared equality `raw_diff == sum c_k h_k`.
    Ideal(IdealEqCert),
    /// Exact Direct/IdealDirect/Order/Positivstellensatz/Artin SOS certificate for `cleared_poly >= 0` or `> 0`.
    Sos(SosCert),
}

#[derive(Clone, Debug)]
pub struct RatFuncCert {
    pub vars: Vec<String>,
    pub domain: Domain,
    /// Lowered polynomial hypotheses `(H_j, is_eq, is_strict)` (including denominator-cleared
    /// rational hypotheses and `x_v >= 0` on `Nat`).
    pub hyps: Vec<(MPoly, bool, bool)>,
    pub op: RelOp,
    pub lhs_num: MPoly,
    pub lhs_den: MPoly,
    pub lhs_factors: Vec<(usize, u32)>,
    pub rhs_num: MPoly,
    pub rhs_den: MPoly,
    pub rhs_factors: Vec<(usize, u32)>,
    pub den_certs: Vec<DenSignCert>,
    /// Sign-adjusted cleared goal polynomial `target_poly` (`== 0`, `>= 0`, or `> 0`).
    pub cleared_poly: MPoly,
    pub cleared_is_eq: bool,
    pub cleared_is_strict: bool,
    pub goal_cert: ClearedGoalCert,
}

#[derive(Clone, Debug)]
pub enum RatFuncOutcome {
    Proved(RatFuncCert),
    Counterexample(Vec<BigRat>),
}

/// Canonical rational representation `(num, den, den_factors)` over a shared `obligations` pool,
/// where `den == prod_{(idx, exp) in den_factors} obligations[idx]^exp` unconditionally.
#[derive(Clone, Debug)]
pub struct LoweredRatExpr {
    pub num: MPoly,
    pub den: MPoly,
    pub factors: Vec<(usize, u32)>,
}

fn add_factor(factors: &mut Vec<(usize, u32)>, idx: usize, exp: u32) {
    if exp == 0 {
        return;
    }
    if let Some(entry) = factors.iter_mut().find(|(i, _)| *i == idx) {
        entry.1 += exp;
    } else {
        factors.push((idx, exp));
    }
}

fn merge_factors(a: &[(usize, u32)], b: &[(usize, u32)]) -> Vec<(usize, u32)> {
    let mut out = a.to_vec();
    for &(idx, exp) in b {
        add_factor(&mut out, idx, exp);
    }
    out
}

fn scale_factors(a: &[(usize, u32)], k: u32) -> Vec<(usize, u32)> {
    if k == 0 {
        return Vec::new();
    }
    a.iter().map(|&(idx, exp)| (idx, exp * k)).collect()
}

fn intern_obligation(obligations: &mut Vec<MPoly>, poly: MPoly) -> usize {
    if let Some(pos) = obligations.iter().position(|p| *p == poly) {
        pos
    } else {
        let idx = obligations.len();
        obligations.push(poly);
        idx
    }
}

/// Decomposes a non-zero polynomial coming from an AST expression `den_expr` (when available)
/// or directly as a single factor `(const_scale, [(idx, exp)])` into `obligations`.
/// Specifically, `c * A * B` splits into `(c_A * c_B, factors(A) + factors(B))` and `A^k` splits
/// into `(c_A^k, k * factors(A))`, keeping denominator obligations low-degree (often linear!).
fn intern_poly_with_constant_extraction(
    obligations: &mut Vec<MPoly>,
    poly: &MPoly,
) -> Result<(BigRat, Vec<(usize, u32)>), String> {
    if poly.is_zero() {
        return Err("division by identically zero polynomial".to_string());
    }
    if poly.is_constant() {
        return Ok((poly.const_term(), Vec::new()));
    }
    // Normalize leading term sign/magnitude ONLY by positive scale or keep monic-up-to-sign?
    // Keeping exact polynomial `poly` when multi-term avoids unnecessary scaling; for a single
    // monomial `c * x_0^e_0 * ...`, peel off `c` and each variable power `x_v^e_v`!
    if poly.terms().len() == 1 {
        let (exp_vec, coeff) = poly.terms().iter().next().unwrap();
        let nvars = poly.nvars();
        let mut factors = Vec::new();
        for (v, &e) in exp_vec.iter().enumerate() {
            if e > 0 {
                let vp = MPoly::var(nvars, v)?;
                let idx = intern_obligation(obligations, vp);
                add_factor(&mut factors, idx, e);
            }
        }
        return Ok((coeff.clone(), factors));
    }
    let idx = intern_obligation(obligations, poly.clone());
    Ok((BigRat::one(), vec![(idx, 1)]))
}

/// Reconstructs `prod_{(idx, exp)} obligations[idx]^exp`.
pub fn reconstruct_den_from_factors(
    nvars: usize,
    obligations: &[MPoly],
    factors: &[(usize, u32)],
) -> Result<MPoly, String> {
    let mut acc = MPoly::one(nvars);
    for &(idx, exp) in factors {
        let Some(p) = obligations.get(idx) else {
            return Err(format!("denominator factor index {idx} out of bounds"));
        };
        if exp > 24 {
            return Err("denominator factor exponent exceeds safety cap 24".to_string());
        }
        acc = acc.mul(&p.pow_u32(exp));
    }
    Ok(acc)
}

/// Lowers `expr` into `(LoweredRatExpr, updated obligations)` while recording every syntactic
/// non-constant denominator factor encountered anywhere inside `expr`.
pub fn lower_expr_to_rat_func(
    expr: &Expr,
    vars: &[String],
    env: &Env,
    obligations: &mut Vec<MPoly>,
) -> Result<LoweredRatExpr, String> {
    let n = vars.len();
    match expr {
        Expr::IntLit(k) => Ok(LoweredRatExpr {
            num: MPoly::constant(n, BigRat::from_int(k.clone())),
            den: MPoly::one(n),
            factors: Vec::new(),
        }),
        Expr::Var(name) => {
            if let Some(idx) = vars.iter().position(|v| v == name) {
                Ok(LoweredRatExpr {
                    num: MPoly::var(n, idx)?,
                    den: MPoly::one(n),
                    factors: Vec::new(),
                })
            } else if let Some(val) = env.get(name) {
                Ok(LoweredRatExpr {
                    num: MPoly::constant(n, val.as_rat()?),
                    den: MPoly::one(n),
                    factors: Vec::new(),
                })
            } else {
                Err(format!("unbound symbolic identifier '{name}'"))
            }
        }
        Expr::Neg(inner) => {
            let mut r = lower_expr_to_rat_func(inner, vars, env, obligations)?;
            r.num = r.num.neg();
            Ok(r)
        }
        Expr::Bin(op, lhs, rhs) => match op {
            BinOp::Add | BinOp::Sub => {
                let l = lower_expr_to_rat_func(lhs, vars, env, obligations)?;
                let r = lower_expr_to_rat_func(rhs, vars, env, obligations)?;
                if l.factors == r.factors {
                    let num = if *op == BinOp::Add {
                        l.num.add(&r.num)
                    } else {
                        l.num.sub(&r.num)
                    };
                    Ok(LoweredRatExpr {
                        num,
                        den: l.den,
                        factors: l.factors,
                    })
                } else {
                    // Factor out common denominator factors `gcd_factors` to keep polynomial degree tight!
                    let mut common = Vec::new();
                    let mut l_rem = Vec::new();
                    for &(idx, exp_l) in &l.factors {
                        let exp_r = r
                            .factors
                            .iter()
                            .find(|(i, _)| *i == idx)
                            .map_or(0, |(_, e)| *e);
                        let c = exp_l.min(exp_r);
                        if c > 0 {
                            common.push((idx, c));
                        }
                        if exp_l > c {
                            l_rem.push((idx, exp_l - c));
                        }
                    }
                    let mut r_rem = Vec::new();
                    for &(idx, exp_r) in &r.factors {
                        let exp_l = l
                            .factors
                            .iter()
                            .find(|(i, _)| *i == idx)
                            .map_or(0, |(_, e)| *e);
                        let c = exp_l.min(exp_r);
                        if exp_r > c {
                            r_rem.push((idx, exp_r - c));
                        }
                    }
                    let l_rem_poly = reconstruct_den_from_factors(n, obligations, &l_rem)?;
                    let r_rem_poly = reconstruct_den_from_factors(n, obligations, &r_rem)?;
                    let term_l = l.num.mul(&r_rem_poly);
                    let term_r = r.num.mul(&l_rem_poly);
                    let num = if *op == BinOp::Add {
                        term_l.add(&term_r)
                    } else {
                        term_l.sub(&term_r)
                    };
                    let lcm_factors = merge_factors(&merge_factors(&common, &l_rem), &r_rem);
                    let den = reconstruct_den_from_factors(n, obligations, &lcm_factors)?;
                    Ok(LoweredRatExpr {
                        num,
                        den,
                        factors: lcm_factors,
                    })
                }
            }
            BinOp::Mul => {
                let l = lower_expr_to_rat_func(lhs, vars, env, obligations)?;
                let r = lower_expr_to_rat_func(rhs, vars, env, obligations)?;
                let factors = merge_factors(&l.factors, &r.factors);
                Ok(LoweredRatExpr {
                    num: l.num.mul(&r.num),
                    den: l.den.mul(&r.den),
                    factors,
                })
            }
            BinOp::Div => {
                let l = lower_expr_to_rat_func(lhs, vars, env, obligations)?;
                // Decompose syntactic products/powers in `rhs` when dividing so obligations stay factored!
                let (r_const_scale, r_num_factors, r_den_poly, r_den_factors) =
                    lower_divisor_expr(rhs, vars, env, obligations)?;
                let inv_c = r_const_scale.inv()?;
                let num = l.num.mul(&r_den_poly).scale(&inv_c);
                let factors = merge_factors(&l.factors, &r_num_factors);
                let _ = r_den_factors; // already recorded in `obligations` during `lower_divisor_expr`!
                let den = reconstruct_den_from_factors(n, obligations, &factors)?;
                if num.total_degree() > 24 || den.total_degree() > 24 {
                    return Err("rational function degree exceeds safety cap 24".to_string());
                }
                Ok(LoweredRatExpr { num, den, factors })
            }
            BinOp::Pow => {
                let base = lower_expr_to_rat_func(lhs, vars, env, obligations)?;
                let exp_r = lower_expr_to_rat_func(rhs, vars, env, obligations)?;
                if !exp_r.factors.is_empty() || !exp_r.num.is_constant() {
                    return Err("non-constant exponent unsupported in rational function".to_string());
                }
                let c = exp_r.num.const_term();
                if !c.is_integer() {
                    return Err("rational function exponent must be integer".to_string());
                }
                let e_i64 = c
                    .num()
                    .to_i64()
                    .ok_or_else(|| "rational function exponent overflow".to_string())?;
                if e_i64 == 0 {
                    // 0^0 / non-vanishing check: if base can vanish, only treat x^0 when base is non-zero;
                    // record base numerator if non-constant to forbid `0^0 == 1` soundness escape!
                    if base.num.is_zero() {
                        return Err("0^0 indeterminate form rejected".to_string());
                    }
                    if !base.num.is_constant() {
                        let _ = intern_poly_with_constant_extraction(obligations, &base.num)?;
                    }
                    return Ok(LoweredRatExpr {
                        num: MPoly::one(n),
                        den: MPoly::one(n),
                        factors: Vec::new(),
                    });
                }
                if e_i64 > 0 {
                    let e = u32::try_from(e_i64).map_err(|_| "exponent overflow".to_string())?;
                    if (!base.num.is_constant() || !base.factors.is_empty()) && e > 12 {
                        return Err("symbolic rational function exponent capped at 12".to_string());
                    }
                    if e > 256 {
                        return Err("constant exponent capped at 256".to_string());
                    }
                    let factors = scale_factors(&base.factors, e);
                    Ok(LoweredRatExpr {
                        num: base.num.pow_u32(e),
                        den: base.den.pow_u32(e),
                        factors,
                    })
                } else {
                    let k = u32::try_from(-e_i64).map_err(|_| "exponent overflow".to_string())?;
                    if k > 12 {
                        return Err("negative rational function exponent capped at -12".to_string());
                    }
                    let (c_scale, num_factors, den_poly, _) =
                        lower_divisor_expr(lhs, vars, env, obligations)?;
                    let inv_ck = c_scale.pow_u32(k).inv()?;
                    let factors = scale_factors(&num_factors, k);
                    let den = reconstruct_den_from_factors(n, obligations, &factors)?;
                    Ok(LoweredRatExpr {
                        num: den_poly.pow_u32(k).scale(&inv_ck),
                        den,
                        factors,
                    })
                }
            }
            BinOp::Mod => Err("modulo (%) unsupported in rational function".to_string()),
        },
        _ => Err("expression cannot be lowered to rational function".to_string()),
    }
}

/// Lowers a divisor expression `D` into `(const_scale, num_factors, den_poly, den_factors)` such that
/// `D == (const_scale * prod(num_factors)) / den_poly`, decomposing syntactic products `A * B`
/// and powers `A ^ k` into elementary denominator obligations!
fn lower_divisor_expr(
    expr: &Expr,
    vars: &[String],
    env: &Env,
    obligations: &mut Vec<MPoly>,
) -> Result<(BigRat, Vec<(usize, u32)>, MPoly, Vec<(usize, u32)>), String> {
    let n = vars.len();
    match expr {
        Expr::Neg(inner) => {
            let (c, nf, dp, df) = lower_divisor_expr(inner, vars, env, obligations)?;
            Ok((c.neg(), nf, dp, df))
        }
        Expr::Bin(BinOp::Mul, a, b) => {
            let (ca, nfa, dpa, dfa) = lower_divisor_expr(a, vars, env, obligations)?;
            let (cb, nfb, dpb, dfb) = lower_divisor_expr(b, vars, env, obligations)?;
            Ok((
                ca.mul(&cb),
                merge_factors(&nfa, &nfb),
                dpa.mul(&dpb),
                merge_factors(&dfa, &dfb),
            ))
        }
        Expr::Bin(BinOp::Div, a, b) => {
            let (ca, nfa, dpa, dfa) = lower_divisor_expr(a, vars, env, obligations)?;
            let (cb, nfb, _dpb, dfb) = lower_divisor_expr(b, vars, env, obligations)?;
            let c = ca.div(&cb)?;
            let extra_den = reconstruct_den_from_factors(n, obligations, &nfb)?;
            let new_den_poly = dpa.mul(&extra_den);
            let new_den_factors = merge_factors(&dfa, &nfb);
            let full_num_factors = merge_factors(&nfa, &dfb);
            Ok((c, full_num_factors, new_den_poly, new_den_factors))
        }
        Expr::Bin(BinOp::Pow, a, e_expr) => {
            let exp_r = lower_expr_to_rat_func(e_expr, vars, env, obligations)?;
            if !exp_r.factors.is_empty() || !exp_r.num.is_constant() || !exp_r.num.const_term().is_integer() {
                return Err("non-integer exponent in divisor".to_string());
            }
            let e_i64 = exp_r
                .num
                .const_term()
                .num()
                .to_i64()
                .ok_or_else(|| "divisor exponent overflow".to_string())?;
            if e_i64 > 0 {
                let k = u32::try_from(e_i64).map_err(|_| "exponent overflow".to_string())?;
                if k > 12 {
                    return Err("divisor exponent capped at 12".to_string());
                }
                let (ca, nfa, dpa, dfa) = lower_divisor_expr(a, vars, env, obligations)?;
                Ok((
                    ca.pow_u32(k),
                    scale_factors(&nfa, k),
                    dpa.pow_u32(k),
                    scale_factors(&dfa, k),
                ))
            } else {
                let r = lower_expr_to_rat_func(expr, vars, env, obligations)?;
                let (c, nf) = intern_poly_with_constant_extraction(obligations, &r.num)?;
                Ok((c, nf, r.den, r.factors))
            }
        }
        _ => {
            let r = lower_expr_to_rat_func(expr, vars, env, obligations)?;
            let (c, nf) = intern_poly_with_constant_extraction(obligations, &r.num)?;
            Ok((c, nf, r.den, r.factors))
        }
    }
}

/// Computes `sign(prod_{(idx, exp)} obligations[idx]^exp) in {+1, -1}` from verified `den_certs`.
pub fn sign_from_factors(factors: &[(usize, u32)], den_certs: &[DenSignCert]) -> Result<i32, String> {
    let mut s = 1i32;
    for &(idx, exp) in factors {
        let Some(dc) = den_certs.get(idx) else {
            return Err(format!("missing denominator sign certificate for index {idx}"));
        };
        if !dc.positive && exp % 2 == 1 {
            s = -s;
        }
    }
    Ok(s)
}

fn try_prove_strict_pos(
    vars: &[String],
    domain: Domain,
    hyps: &[(MPoly, bool, bool)],
    lin_hyps: Option<&[LinearConstraint]>,
    target: &MPoly,
) -> Option<StrictPosProof> {
    if target.total_degree() <= 1 {
        if let Some(lh) = lin_hyps {
            if let Ok((ga, gb)) = mpoly_to_linear(target) {
                let gl = LinearConstraint {
                    a: ga,
                    b: gb,
                    is_eq: false,
                    is_strict: true,
                };
                return match prove_or_refute_linear(vars.len(), lh, &gl) {
                    Ok(FarkasOutcome::Proved(fc)) => Some(StrictPosProof::Farkas(fc)),
                    _ => None,
                };
            }
        }
    }
    if let Ok(SosOutcome::Proved(sc)) =
        prove_or_refute_poly_ineq(vars, domain, hyps, target, true, false)
    {
        if matches!(
            sc.kind,
            SosCertKind::Direct { .. } | SosCertKind::IdealDirect { .. }
        ) && sc.goal_strict
        {
            return Some(StrictPosProof::Sos(sc));
        }
    }
    None
}

fn eval_ground_prop_safe(prop: &PropExpr, env: &Env) -> Option<bool> {
    match prop {
        PropExpr::Rel(op, l, r) => {
            let lv = eval_expr(l, env).ok()?.as_rat().ok()?;
            let rv = eval_expr(r, env).ok()?.as_rat().ok()?;
            Some(match op {
                RelOp::Eq => lv == rv,
                RelOp::Neq => lv != rv,
                RelOp::Lt => lv < rv,
                RelOp::Le => lv <= rv,
                RelOp::Gt => lv > rv,
                RelOp::Ge => lv >= rv,
            })
        }
        _ => None,
    }
}

fn is_valid_rat_func_cex(
    vars: &[String],
    domain: Domain,
    raw_hyps: &[PropExpr],
    raw_body: &PropExpr,
    env: &Env,
    pt: &[BigRat],
) -> bool {
    if pt.len() != vars.len() {
        return false;
    }
    let mut local = env.clone();
    for (v, val) in vars.iter().zip(pt.iter()) {
        let v_val = match domain {
            Domain::Nat => {
                if !val.is_integer() || val.is_neg() {
                    return false;
                }
                Value::Int(val.num().clone())
            }
            Domain::Int => {
                if !val.is_integer() {
                    return false;
                }
                Value::Int(val.num().clone())
            }
            Domain::Rat => Value::Rat(val.clone()),
        };
        local = local.with_local(v, v_val);
    }
    for h in raw_hyps {
        if eval_ground_prop_safe(h, &local) != Some(true) {
            return false;
        }
    }
    eval_ground_prop_safe(raw_body, &local) == Some(false)
}

fn find_rat_func_counterexample(
    vars: &[String],
    domain: Domain,
    raw_hyps: &[PropExpr],
    raw_body: &PropExpr,
    env: &Env,
) -> Option<Vec<BigRat>> {
    let grid: Vec<BigRat> = match domain {
        Domain::Nat => [0i64, 1, 2, 3, 4, 5, 6]
            .into_iter()
            .map(BigRat::from_i64)
            .collect(),
        Domain::Int => [0i64, 1, -1, 2, -2, 3, -3, 4, -4]
            .into_iter()
            .map(BigRat::from_i64)
            .collect(),
        Domain::Rat => {
            let pairs: &[(i64, i64)] = &[
                (1, 2),
                (4, 5),
                (1, 3),
                (2, 3),
                (3, 4),
                (1, 1),
                (2, 1),
                (3, 1),
                (4, 1),
                (-1, 2),
                (-1, 1),
                (-2, 1),
                (0, 1),
            ];
            pairs
                .iter()
                .filter_map(|&(p, q)| BigRat::new(BigInt::from_i64(p), BigInt::from_i64(q)).ok())
                .collect()
        }
    };

    let test_pt = |pt: &[BigRat]| -> bool {
        is_valid_rat_func_cex(vars, domain, raw_hyps, raw_body, env, pt)
    };

    let n = vars.len();
    for g in &grid {
        let diag = vec![g.clone(); n];
        if test_pt(&diag) {
            return Some(diag);
        }
    }
    let cap = grid.len().min(if n <= 2 { grid.len() } else { 5 });
    let total = cap.checked_pow(n as u32).unwrap_or(usize::MAX);
    if n <= 5 && total <= 3200 {
        let mut idx = vec![0usize; n];
        let mut pt = vec![BigRat::zero(); n];
        for _ in 0..total {
            for k in 0..n {
                pt[k] = grid[idx[k]].clone();
            }
            if test_pt(&pt) {
                return Some(pt);
            }
            for k in (0..n).rev() {
                idx[k] += 1;
                if idx[k] < cap {
                    break;
                }
                idx[k] = 0;
            }
        }
    }
    None
}

/// Lowered rational hypothesis pending denominator sign certification.
#[derive(Clone, Debug)]
pub struct PendingRatHyp {
    pub slot: usize,
    pub op: RelOp,
    pub lhs: LoweredRatExpr,
    pub rhs: LoweredRatExpr,
}

/// Lowers `raw_hyps` (both pure-polynomial and rational-function hypotheses) and
/// goal `(lhs_e, rhs_e)` into a shared non-circular denominator-obligation pool.
/// Returns `(goal_lhs, goal_rhs, obligations, base_poly_hyps, pending_rat_hyps)`.
/// `base_poly_hyps` places `(0, false, false)` at rational-hypothesis slots so
/// denominator certificates can NEVER depend circularly on rational hypotheses.
pub fn lower_hyps_and_goal_rat_func(
    vars: &[String],
    domain: Domain,
    raw_hyps: &[PropExpr],
    lhs_e: &Expr,
    rhs_e: &Expr,
    env: &Env,
) -> Result<
    (
        LoweredRatExpr,
        LoweredRatExpr,
        Vec<MPoly>,
        Vec<(MPoly, bool, bool)>,
        Vec<PendingRatHyp>,
    ),
    String,
> {
    let nvars = vars.len();
    let mut obligations = Vec::new();
    // Lower goal first to preserve exact obligation ordering when all hypotheses are polynomial.
    let l = lower_expr_to_rat_func(lhs_e, vars, env, &mut obligations)?;
    let r = lower_expr_to_rat_func(rhs_e, vars, env, &mut obligations)?;

    let mut base_hyps = Vec::with_capacity(raw_hyps.len() + nvars);
    let mut pending_rat_hyps = Vec::new();
    for (slot, h) in raw_hyps.iter().enumerate() {
        if let Ok(ph) = lower_poly_hyp_or_goal(h, vars, env) {
            base_hyps.push(ph);
        } else if let PropExpr::Rel(hop, hl_e, hr_e) = h {
            if *hop == RelOp::Neq {
                return Err("rat_func does not support '!=' rational hypotheses".to_string());
            }
            let hl = lower_expr_to_rat_func(hl_e, vars, env, &mut obligations)?;
            let hr = lower_expr_to_rat_func(hr_e, vars, env, &mut obligations)?;
            base_hyps.push((MPoly::zero(nvars), false, false));
            pending_rat_hyps.push(PendingRatHyp {
                slot,
                op: *hop,
                lhs: hl,
                rhs: hr,
            });
        } else {
            return Err("rat_func requires relational polynomial or rational hypotheses".to_string());
        }
    }
    if domain == Domain::Nat {
        for v in 0..nvars {
            base_hyps.push((MPoly::var(nvars, v)?, false, false));
        }
    }
    Ok((l, r, obligations, base_hyps, pending_rat_hyps))
}

/// Applies certified denominator signs to clear every pending rational hypothesis
/// into its exact equivalent polynomial hypothesis `(poly, is_eq, is_strict)`.
pub fn clear_pending_rat_hyps(
    base_hyps: &[(MPoly, bool, bool)],
    pending: &[PendingRatHyp],
    den_certs: &[DenSignCert],
) -> Result<Vec<(MPoly, bool, bool)>, String> {
    let mut full = base_hyps.to_vec();
    for p in pending {
        let sl = sign_from_factors(&p.lhs.factors, den_certs)?;
        let sr = sign_from_factors(&p.rhs.factors, den_certs)?;
        let sigma = sl * sr;
        let diff = p.lhs.num.mul(&p.rhs.den).sub(&p.rhs.num.mul(&p.lhs.den));
        let cleared = match p.op {
            RelOp::Eq => (diff, true, false),
            RelOp::Ge => (if sigma >= 0 { diff } else { diff.neg() }, false, false),
            RelOp::Gt => (if sigma >= 0 { diff } else { diff.neg() }, false, true),
            RelOp::Le => (if sigma >= 0 { diff.neg() } else { diff }, false, false),
            RelOp::Lt => (if sigma >= 0 { diff.neg() } else { diff }, false, true),
            RelOp::Neq => return Err("rat_func does not support '!=' rational hypotheses".to_string()),
        };
        full[p.slot] = cleared;
    }
    Ok(full)
}

fn build_linear_hyps(hyps: &[(MPoly, bool, bool)]) -> Result<Option<Vec<LinearConstraint>>, String> {
    if !hyps.iter().all(|(hp, _, _)| hp.total_degree() <= 1) {
        return Ok(None);
    }
    let mut out = Vec::with_capacity(hyps.len());
    for (hp, is_eq, is_strict) in hyps {
        let (a, b) = mpoly_to_linear(hp)?;
        out.push(LinearConstraint {
            a,
            b,
            is_eq: *is_eq,
            is_strict: *is_strict,
        });
    }
    Ok(Some(out))
}

/// Attempts to prove or refute a universally quantified rational-function proposition
/// `forall (vars : domain), raw_hyps => lhs_e op rhs_e` (including rational hypotheses).
pub fn prove_or_refute_rat_func(
    vars: &[String],
    domain: Domain,
    raw_hyps: &[PropExpr],
    raw_body: &PropExpr,
    env: &Env,
    refuted: bool,
) -> Result<RatFuncOutcome, String> {
    let PropExpr::Rel(op, lhs_e, rhs_e) = raw_body else {
        return Err("rat_func requires relational body".to_string());
    };

    if refuted {
        if let Some(pt) = find_rat_func_counterexample(vars, domain, raw_hyps, raw_body, env) {
            return Ok(RatFuncOutcome::Counterexample(pt));
        }
    }

    let (l, r, obligations, base_hyps, pending_rat_hyps) =
        lower_hyps_and_goal_rat_func(vars, domain, raw_hyps, lhs_e, rhs_e, env)?;
    if obligations.is_empty() {
        return Err("rat_func invoked on pure polynomial expression without non-constant denominators".to_string());
    }

    let base_lin_hyps = build_linear_hyps(&base_hyps)?;

    // 1. Certify strict positivity (`D_i > 0`) or strict negativity (`-D_i > 0`) for EVERY syntactic
    //    obligation strictly from polynomial `base_hyps` (zero circularity on rational hypotheses!).
    let mut den_certs = Vec::with_capacity(obligations.len());
    for ob in &obligations {
        if let Some(pf) = try_prove_strict_pos(vars, domain, &base_hyps, base_lin_hyps.as_deref(), ob) {
            den_certs.push(DenSignCert {
                poly: ob.clone(),
                positive: true,
                proof: pf,
            });
        } else if let Some(pf) =
            try_prove_strict_pos(vars, domain, &base_hyps, base_lin_hyps.as_deref(), &ob.neg())
        {
            den_certs.push(DenSignCert {
                poly: ob.clone(),
                positive: false,
                proof: pf,
            });
        } else {
            return Err(format!(
                "rat_func soundness guard: cannot certify denominator ({ob}) strictly non-zero under hypotheses"
            ));
        }
    }

    // 2. Clear rational hypotheses using the certified denominator signs, then clear goal denominators!
    let hyps = clear_pending_rat_hyps(&base_hyps, &pending_rat_hyps, &den_certs)?;
    let lin_hyps = build_linear_hyps(&hyps)?;

    let sign_l = sign_from_factors(&l.factors, &den_certs)?;
    let sign_r = sign_from_factors(&r.factors, &den_certs)?;
    let sigma = sign_l * sign_r;
    let lhs_cross = l.num.mul(&r.den);
    let rhs_cross = r.num.mul(&l.den);
    let raw_diff = lhs_cross.sub(&rhs_cross);

    // 3. Discharge the cleared polynomial goal!
    match op {
        RelOp::Eq => {
            if raw_diff.is_zero() {
                if refuted {
                    return Err("cannot refute: rational function identity holds universally".to_string());
                }
                return Ok(RatFuncOutcome::Proved(RatFuncCert {
                    vars: vars.to_vec(),
                    domain,
                    hyps,
                    op: *op,
                    lhs_num: l.num,
                    lhs_den: l.den,
                    lhs_factors: l.factors,
                    rhs_num: r.num,
                    rhs_den: r.den,
                    rhs_factors: r.factors,
                    den_certs,
                    cleared_poly: raw_diff,
                    cleared_is_eq: true,
                    cleared_is_strict: false,
                    goal_cert: ClearedGoalCert::ZeroIdentity {
                        lhs: lhs_cross,
                        rhs: rhs_cross,
                    },
                }));
            }
            if raw_diff.total_degree() <= 1 {
                if let Some(ref lh) = lin_hyps {
                    let (ga, gb) = mpoly_to_linear(&raw_diff)?;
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
                    if let (Ok(FarkasOutcome::Proved(c1)), Ok(FarkasOutcome::Proved(c2))) = (
                        prove_or_refute_linear(vars.len(), lh, &g_pos),
                        prove_or_refute_linear(vars.len(), lh, &g_neg),
                    ) {
                        if refuted {
                            return Err("cannot refute: rational equality holds under linear hypotheses".to_string());
                        }
                        return Ok(RatFuncOutcome::Proved(RatFuncCert {
                            vars: vars.to_vec(),
                            domain,
                            hyps,
                            op: *op,
                            lhs_num: l.num,
                            lhs_den: l.den,
                            lhs_factors: l.factors,
                            rhs_num: r.num,
                            rhs_den: r.den,
                            rhs_factors: r.factors,
                            den_certs,
                            cleared_poly: raw_diff,
                            cleared_is_eq: true,
                            cleared_is_strict: false,
                            goal_cert: ClearedGoalCert::Farkas(vec![c1, c2]),
                        }));
                    }
                }
            }
            if let Some(cofactors) = solve_ideal_membership(&raw_diff, &hyps)? {
                if refuted {
                    return Err("cannot refute: rational equality holds via polynomial ideal membership".to_string());
                }
                let ideal_cert = IdealEqCert {
                    vars: vars.to_vec(),
                    domain,
                    hyps: hyps.clone(),
                    goal_poly: raw_diff.clone(),
                    cofactors,
                };
                return Ok(RatFuncOutcome::Proved(RatFuncCert {
                    vars: vars.to_vec(),
                    domain,
                    hyps,
                    op: *op,
                    lhs_num: l.num,
                    lhs_den: l.den,
                    lhs_factors: l.factors,
                    rhs_num: r.num,
                    rhs_den: r.den,
                    rhs_factors: r.factors,
                    den_certs,
                    cleared_poly: raw_diff,
                    cleared_is_eq: true,
                    cleared_is_strict: false,
                    goal_cert: ClearedGoalCert::Ideal(ideal_cert),
                }));
            }
            if let Some(pt) = find_rat_func_counterexample(vars, domain, raw_hyps, raw_body, env) {
                if refuted {
                    return Ok(RatFuncOutcome::Counterexample(pt));
                }
                return Err(format!("rational function equality is FALSE (counterexample {pt:?})"));
            }
            Err(format!("rat_func equality failed: cleared residual = {raw_diff}"))
        }
        RelOp::Neq => {
            for cand in [raw_diff.clone(), raw_diff.neg()] {
                if let Some(pf) = try_prove_strict_pos(vars, domain, &hyps, lin_hyps.as_deref(), &cand) {
                    if refuted {
                        return Err("cannot refute: rational disequality holds universally".to_string());
                    }
                    let gc = match pf {
                        StrictPosProof::Farkas(fc) => ClearedGoalCert::Farkas(vec![fc]),
                        StrictPosProof::Sos(sc) => ClearedGoalCert::Sos(sc),
                    };
                    return Ok(RatFuncOutcome::Proved(RatFuncCert {
                        vars: vars.to_vec(),
                        domain,
                        hyps,
                        op: *op,
                        lhs_num: l.num,
                        lhs_den: l.den,
                        lhs_factors: l.factors,
                        rhs_num: r.num,
                        rhs_den: r.den,
                        rhs_factors: r.factors,
                        den_certs,
                        cleared_poly: cand,
                        cleared_is_eq: false,
                        cleared_is_strict: true,
                        goal_cert: gc,
                    }));
                }
            }
            Err("rat_func could not certify strict disequality".to_string())
        }
        RelOp::Ge | RelOp::Gt | RelOp::Le | RelOp::Lt => {
            let is_strict = matches!(op, RelOp::Gt | RelOp::Lt);
            let dir = match op {
                RelOp::Ge | RelOp::Gt => sigma,
                RelOp::Le | RelOp::Lt => -sigma,
                _ => 1,
            };
            let cleared_poly = if dir >= 0 { raw_diff } else { raw_diff.neg() };
            if cleared_poly.total_degree() <= 1 {
                if let Some(ref lh) = lin_hyps {
                    let (ga, gb) = mpoly_to_linear(&cleared_poly)?;
                    let gl = LinearConstraint {
                        a: ga,
                        b: gb,
                        is_eq: false,
                        is_strict,
                    };
                    match prove_or_refute_linear(vars.len(), lh, &gl) {
                        Ok(FarkasOutcome::Proved(fc)) => {
                            if refuted {
                                return Err("cannot refute: rational inequality holds universally".to_string());
                            }
                            return Ok(RatFuncOutcome::Proved(RatFuncCert {
                                vars: vars.to_vec(),
                                domain,
                                hyps,
                                op: *op,
                                lhs_num: l.num,
                                lhs_den: l.den,
                                lhs_factors: l.factors,
                                rhs_num: r.num,
                                rhs_den: r.den,
                                rhs_factors: r.factors,
                                den_certs,
                                cleared_poly,
                                cleared_is_eq: false,
                                cleared_is_strict: is_strict,
                                goal_cert: ClearedGoalCert::Farkas(vec![fc]),
                            }));
                        }
                        Ok(FarkasOutcome::Counterexample(pt))
                            if is_valid_rat_func_cex(vars, domain, raw_hyps, raw_body, env, &pt) =>
                        {
                            if refuted {
                                return Ok(RatFuncOutcome::Counterexample(pt));
                            }
                            return Err(format!(
                                "rational function inequality is FALSE (counterexample {pt:?})"
                            ));
                        }
                        _ => {}
                    }
                }
            }
            match prove_or_refute_poly_ineq(vars, domain, &hyps, &cleared_poly, is_strict, refuted) {
                Ok(SosOutcome::Proved(sc)) => {
                    if refuted {
                        return Err("cannot refute: rational inequality holds universally".to_string());
                    }
                    return Ok(RatFuncOutcome::Proved(RatFuncCert {
                        vars: vars.to_vec(),
                        domain,
                        hyps,
                        op: *op,
                        lhs_num: l.num,
                        lhs_den: l.den,
                        lhs_factors: l.factors,
                        rhs_num: r.num,
                        rhs_den: r.den,
                        rhs_factors: r.factors,
                        den_certs,
                        cleared_poly,
                        cleared_is_eq: false,
                        cleared_is_strict: is_strict,
                        goal_cert: ClearedGoalCert::Sos(sc),
                    }));
                }
                Ok(SosOutcome::Counterexample(pt))
                    if is_valid_rat_func_cex(vars, domain, raw_hyps, raw_body, env, &pt) =>
                {
                    if refuted {
                        return Ok(RatFuncOutcome::Counterexample(pt));
                    }
                    return Err(format!(
                        "rational function inequality is FALSE (counterexample {pt:?})"
                    ));
                }
                _ => {}
            }
            if let Some(pt) = find_rat_func_counterexample(vars, domain, raw_hyps, raw_body, env) {
                if refuted {
                    return Ok(RatFuncOutcome::Counterexample(pt));
                }
                return Err(format!("rational function inequality is FALSE (counterexample {pt:?})"));
            }
            Err(format!("rat_func could not prove cleared inequality ({cleared_poly})"))
        }
    }
}
