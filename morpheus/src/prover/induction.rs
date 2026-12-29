// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Universal mathematical induction engines for `Morpheus-AutoProver-v0.4`:
//! 1. Finite summation induction (`SumInduction`: Faulhaber polynomial sums,
//!    exact rational telescoping sums, integer & rational geometric series).
//! 2. Modular exponential & polynomial periodicity induction (`ModDivInduction`).

use crate::lang::{BinOp, Env, Expr, PropExpr, RelOp, Value, eval_expr, expr_to_mpoly};
use crate::math::{BigInt, BigRat, MPoly};
use crate::prover::rat_func::lower_expr_to_rat_func;

/// Certified finite summation induction proof for `forall n : Nat, scale * sum(k, lo, n, body(k)) == rhs(n)`.
#[derive(Clone, Debug)]
pub enum SumInductionKind {
    /// Polynomial summand & polynomial closed-form RHS:
    /// `scale * sum(k, lo, n, body(k)) == rhs(n)` with `rhs(n+1) - rhs(n) == scale * body(n+1)`.
    Polynomial {
        scale: BigRat,
        sum_var: String,
        lo: i64,
        body_poly: MPoly,
        rhs_poly: MPoly,
    },
    /// Exact rational telescoping sum:
    /// `scale * sum(k, lo, n, body_num(k) / body_den(k)) == rhs_num(n) / rhs_den(n)`
    /// with `body_den(k) > 0` for all `k >= lo`, `rhs_den(n) > 0` for all `n >= 0`,
    /// base case at `n = 0`, and cleared polynomial step identity.
    RationalTelescoping {
        scale: BigRat,
        sum_var: String,
        lo: i64,
        body_num: MPoly,
        body_den: MPoly,
        rhs_num: MPoly,
        rhs_den: MPoly,
    },
    /// Geometric series `(r - 1) * sum(k, 0, n, r^k) == r^(n + 1) - 1` (exact integer base `r`).
    Geometric {
        base: BigInt,
    },
    /// Rational geometric series `(1 - p/q) * sum(k, 0, n, (p/q)^k) == 1 - (p/q)^(n + 1)`
    /// (when `one_minus = true`) or `(p/q - 1) * sum(...) == (p/q)^(n + 1) - 1` (`one_minus = false`),
    /// with `q > 1`, `p != q`.
    RationalGeometric {
        num: BigInt,
        den: BigInt,
        one_minus: bool,
    },
}

#[derive(Clone, Debug)]
pub struct SumInductionCert {
    pub var_name: String,
    pub kind: SumInductionKind,
    pub base_val: BigRat,
}

/// Certified universal modular periodicity proof for `forall n : Nat, m | expr(n)` or `a(n) == b(n) (mod m)`.
#[derive(Clone, Debug)]
pub struct ExpTermSpec {
    pub base: BigInt,
    pub stride: u32,
    pub offset: u32,
}

#[derive(Clone, Debug)]
pub struct ModDivCert {
    pub var_name: String,
    pub modulus: BigInt,
    pub preperiod: usize,
    pub period: usize,
    pub exp_terms: Vec<ExpTermSpec>,
    /// Canonical expression `E(n)` whose value mod `modulus` is 0 for all `n : Nat`.
    pub target_expr: Expr,
}

#[derive(Clone, Debug)]
pub enum ModDivOutcome {
    Proved(ModDivCert),
    Counterexample(u64),
}

/// Certifies that a 1-variable polynomial `p(k)` is strictly positive for every `k >= lo` (`k : Nat`)
/// by shifting `k = u + lo` and verifying every coefficient of `p(u + lo)` is `>= 0` with `p(lo) > 0`.
pub fn is_univariate_pos_from(p: &MPoly, lo: i64) -> bool {
    if p.nvars() != 1 || p.is_zero() {
        return false;
    }
    let Ok(u) = MPoly::var(1, 0) else {
        return false;
    };
    let shifted = if lo == 0 {
        p.clone()
    } else {
        let shift = u.add(&MPoly::constant(1, BigRat::from_i64(lo)));
        let Ok(sp) = p.substitute(&[shift], 1) else {
            return false;
        };
        sp
    };
    shifted.const_term().is_pos() && shifted.terms().values().all(|c| !c.is_neg())
}

// ---------------------------------------------------------------------------
// 1. Finite Summation Induction (`SumInduction`)
// ---------------------------------------------------------------------------

/// Extracts `(scale, sum_var, lo_expr, hi_expr, body_expr)` if `expr` is `sum(...)` or `c * sum(...)`.
fn extract_scaled_sum<'a>(
    expr: &'a Expr,
    env: &Env,
) -> Option<(BigRat, &'a str, &'a Expr, &'a Expr, &'a Expr)> {
    match expr {
        Expr::Sum { var, lo, hi, body } => Some((BigRat::one(), var.as_str(), lo, hi, body)),
        Expr::Bin(BinOp::Mul, lhs, rhs) => {
            if let Expr::Sum { var, lo, hi, body } = rhs.as_ref() {
                if let Ok(c) = eval_expr(lhs, env).and_then(|v| v.as_rat()) {
                    return Some((c, var.as_str(), lo, hi, body));
                }
            }
            if let Expr::Sum { var, lo, hi, body } = lhs.as_ref() {
                if let Ok(c) = eval_expr(rhs, env).and_then(|v| v.as_rat()) {
                    return Some((c, var.as_str(), lo, hi, body));
                }
            }
            None
        }
        _ => None,
    }
}

/// Checks whether `body` is `r ^ k` for constant integer or rational `r` and summation variable `k`,
/// matching `(r - 1) * sum(k, 0, n, r^k) == r^(n + 1) - 1` or `(1 - r) * sum(k, 0, n, r^k) == 1 - r^(n + 1)`.
fn try_geometric_sum(
    n_var: &str,
    sum_var: &str,
    lo_val: i64,
    scale: &BigRat,
    body: &Expr,
    rhs: &Expr,
    env: &Env,
) -> Option<SumInductionCert> {
    if lo_val != 0 {
        return None;
    }
    let Expr::Bin(BinOp::Pow, base_e, exp_e) = body else {
        return None;
    };
    let Expr::Var(ek) = exp_e.as_ref() else {
        return None;
    };
    if ek != sum_var {
        return None;
    }
    let r_rat = eval_expr(base_e, env).ok()?.as_rat().ok()?;
    let n_plus_1 = MPoly::var(1, 0).ok()?.add(&MPoly::one(1));

    // Case A: `(r - 1) * sum(k, 0, n, r^k) == r^(n + 1) - 1`
    let Expr::Bin(BinOp::Sub, sub_l, sub_r) = rhs else {
        return None;
    };
    if let Ok(one_r) = eval_expr(sub_r, env).and_then(|v| v.as_rat()) {
        if one_r == BigRat::one() {
            if let Expr::Bin(BinOp::Pow, rb, re) = sub_l.as_ref() {
                if eval_expr(rb, env).ok()?.as_rat().ok()? == r_rat
                    && expr_to_mpoly(re, &[n_var.to_string()], env).ok()? == n_plus_1
                {
                    let expected_scale = r_rat.sub(&BigRat::one());
                    if *scale == expected_scale {
                        if r_rat.den().is_one() {
                            return Some(SumInductionCert {
                                var_name: n_var.to_string(),
                                kind: SumInductionKind::Geometric {
                                    base: r_rat.num().clone(),
                                },
                                base_val: expected_scale,
                            });
                        }
                        return Some(SumInductionCert {
                            var_name: n_var.to_string(),
                            kind: SumInductionKind::RationalGeometric {
                                num: r_rat.num().clone(),
                                den: r_rat.den().clone(),
                                one_minus: false,
                            },
                            base_val: expected_scale,
                        });
                    }
                }
            }
        }
    }

    // Case B: `(1 - r) * sum(k, 0, n, r^k) == 1 - r^(n + 1)` (exact rational `r = p/q`, `q > 1`)
    if let Ok(one_l) = eval_expr(sub_l, env).and_then(|v| v.as_rat()) {
        if one_l == BigRat::one() && !r_rat.den().is_one() {
            if let Expr::Bin(BinOp::Pow, rb, re) = sub_r.as_ref() {
                if eval_expr(rb, env).ok()?.as_rat().ok()? == r_rat
                    && expr_to_mpoly(re, &[n_var.to_string()], env).ok()? == n_plus_1
                {
                    let expected_scale = BigRat::one().sub(&r_rat);
                    if *scale == expected_scale {
                        return Some(SumInductionCert {
                            var_name: n_var.to_string(),
                            kind: SumInductionKind::RationalGeometric {
                                num: r_rat.num().clone(),
                                den: r_rat.den().clone(),
                                one_minus: true,
                            },
                            base_val: expected_scale,
                        });
                    }
                }
            }
        }
    }
    None
}

/// Exact rational telescoping induction:
/// `forall n : Nat, scale * sum(k, lo, n, P(k) / Q(k)) == R(n) / S(n)`.
fn try_rational_telescoping_sum(
    n_var: &str,
    sum_var: &str,
    lo_val: i64,
    scale: &BigRat,
    sum_body: &Expr,
    rhs_e: &Expr,
    env: &Env,
) -> Result<SumInductionCert, String> {
    let mut ob_b = Vec::new();
    let lb = lower_expr_to_rat_func(sum_body, &[sum_var.to_string()], env, &mut ob_b)?;
    let mut ob_r = Vec::new();
    let lr = lower_expr_to_rat_func(rhs_e, &[n_var.to_string()], env, &mut ob_r)?;

    if !is_univariate_pos_from(&lb.den, lo_val)
        || !ob_b
            .iter()
            .all(|ob| is_univariate_pos_from(ob, lo_val) || is_univariate_pos_from(&ob.neg(), lo_val))
    {
        return Err(format!(
            "sum_induction soundness guard: summand denominator ({}) not certified non-zero for k >= {lo_val}",
            lb.den
        ));
    }
    if !is_univariate_pos_from(&lr.den, 0)
        || !ob_r
            .iter()
            .all(|ob| is_univariate_pos_from(ob, 0) || is_univariate_pos_from(&ob.neg(), 0))
    {
        return Err(format!(
            "sum_induction soundness guard: RHS denominator ({}) not certified non-zero for n >= 0",
            lr.den
        ));
    }

    // 1. Base case n = 0
    let lhs_base = if lo_val == 0 {
        let b0 = lb.num.eval(&[BigRat::zero()])?.div(&lb.den.eval(&[BigRat::zero()])?)?;
        scale.mul(&b0)
    } else {
        BigRat::zero()
    };
    let rhs_base = lr.num.eval(&[BigRat::zero()])?.div(&lr.den.eval(&[BigRat::zero()])?)?;
    if lhs_base != rhs_base {
        return Err(format!(
            "rational sum_induction base case n=0 failed ({lhs_base} != {rhs_base})"
        ));
    }

    // 2. Inductive step: Q(n+1) * (R(n+1)*S(n) - R(n)*S(n+1)) == scale * P(n+1) * S(n) * S(n+1)
    let n1 = MPoly::var(1, 0)?.add(&MPoly::one(1));
    let rn1 = lr.num.substitute(&[n1.clone()], 1)?;
    let sn1 = lr.den.substitute(&[n1.clone()], 1)?;
    let pn1 = lb.num.substitute(&[n1.clone()], 1)?;
    let qn1 = lb.den.substitute(&[n1], 1)?;

    let lhs_step = qn1.mul(&rn1.mul(&lr.den).sub(&lr.num.mul(&sn1)));
    let rhs_step = pn1.scale(scale).mul(&lr.den).mul(&sn1);
    if lhs_step != rhs_step {
        return Err(format!(
            "rational sum_induction step failed: residual = {}",
            lhs_step.sub(&rhs_step)
        ));
    }

    Ok(SumInductionCert {
        var_name: n_var.to_string(),
        kind: SumInductionKind::RationalTelescoping {
            scale: scale.clone(),
            sum_var: sum_var.to_string(),
            lo: lo_val,
            body_num: lb.num,
            body_den: lb.den,
            rhs_num: lr.num,
            rhs_den: lr.den,
        },
        base_val: lhs_base,
    })
}

/// Finds a concrete `n : Nat` counterexample (`0..=8`) refuting a false summation identity.
pub fn find_sum_counterexample(vars: &[String], body_prop: &PropExpr, env: &Env) -> Option<u64> {
    if vars.len() != 1 {
        return None;
    }
    let PropExpr::Rel(RelOp::Eq, lhs, rhs) = body_prop else {
        return None;
    };
    for n in 0..=8u64 {
        let local = env.with_local(&vars[0], Value::Int(BigInt::from_u64(n)));
        if let (Ok(lv), Ok(rv)) = (
            eval_expr(lhs, &local).and_then(|v| v.as_rat()),
            eval_expr(rhs, &local).and_then(|v| v.as_rat()),
        ) {
            if lv != rv {
                return Some(n);
            }
        }
    }
    None
}

pub fn synthesize_sum_induction(
    vars: &[String],
    body_prop: &PropExpr,
    env: &Env,
) -> Result<SumInductionCert, String> {
    if vars.len() != 1 {
        return Err("sum_induction requires exactly 1 Nat induction variable".to_string());
    }
    let n_var = &vars[0];
    let PropExpr::Rel(RelOp::Eq, lhs, rhs) = body_prop else {
        return Err("sum_induction requires an equality 'LHS == RHS'".to_string());
    };
    let (scale, sum_var, lo_e, hi_e, sum_body, rhs_e) =
        if let Some((s, sv, lo, hi, b)) = extract_scaled_sum(lhs, env) {
            (s, sv, lo, hi, b, rhs)
        } else if let Some((s, sv, lo, hi, b)) = extract_scaled_sum(rhs, env) {
            (s, sv, lo, hi, b, lhs)
        } else {
            return Err("sum_induction requires a sum(k, lo, n, ...) term".to_string());
        };

    // Upper limit must be `n_var`
    match hi_e {
        Expr::Var(h) if h == n_var => {}
        _ => return Err(format!("sum upper bound must be induction variable '{n_var}'")),
    }
    let lo_val = eval_expr(lo_e, env)?
        .as_int()?
        .to_i64()
        .ok_or_else(|| "sum lower bound out of range".to_string())?;
    if lo_val != 0 && lo_val != 1 {
        return Err("sum_induction supports lower bound 0 or 1".to_string());
    }

    // 1. Try integer or rational geometric series first
    if let Some(geo) = try_geometric_sum(n_var, sum_var, lo_val, &scale, sum_body, rhs_e, env) {
        return Ok(geo);
    }

    // 2. If summand or RHS contains non-constant division, use exact RationalTelescoping induction!
    if expr_to_mpoly(sum_body, &[sum_var.to_string()], env).is_err()
        || expr_to_mpoly(rhs_e, &[n_var.to_string()], env).is_err()
    {
        return try_rational_telescoping_sum(n_var, sum_var, lo_val, &scale, sum_body, rhs_e, env);
    }

    // 3. Polynomial summation induction
    let body_poly = expr_to_mpoly(sum_body, &[sum_var.to_string()], env)?;
    let rhs_poly = expr_to_mpoly(rhs_e, &[n_var.to_string()], env)?;

    let lhs_base = if lo_val == 0 {
        scale.mul(&body_poly.eval(&[BigRat::zero()])?)
    } else {
        BigRat::zero()
    };
    let rhs_base = rhs_poly.eval(&[BigRat::zero()])?;
    if lhs_base != rhs_base {
        return Err(format!(
            "sum_induction base case n=0 failed ({lhs_base} != {rhs_base})"
        ));
    }

    let n_plus_1 = MPoly::var(1, 0)?.add(&MPoly::one(1));
    let rhs_next = rhs_poly.substitute(&[n_plus_1.clone()], 1)?;
    let diff = rhs_next.sub(&rhs_poly);
    let step_term = body_poly.substitute(&[n_plus_1], 1)?.scale(&scale);
    if diff != step_term {
        return Err(format!(
            "sum_induction step failed: rhs(n+1) - rhs(n) ({diff}) != scale*body(n+1) ({step_term})"
        ));
    }

    Ok(SumInductionCert {
        var_name: n_var.clone(),
        kind: SumInductionKind::Polynomial {
            scale,
            sum_var: sum_var.to_string(),
            lo: lo_val,
            body_poly,
            rhs_poly,
        },
        base_val: lhs_base,
    })
}

// ---------------------------------------------------------------------------
// 2. Modular Exponential & Polynomial Periodicity Induction (`ModDivInduction`)
// ---------------------------------------------------------------------------

/// Evaluates `expr(n)` modulo `m > 0` without computing giant intermediate powers!
pub fn eval_expr_mod(
    expr: &Expr,
    n_var: &str,
    n_val: u64,
    m: &BigInt,
    env: &Env,
) -> Result<BigInt, String> {
    match expr {
        Expr::IntLit(k) => k.rem_euclid(m),
        Expr::Var(name) => {
            if name == n_var {
                BigInt::from_u64(n_val).rem_euclid(m)
            } else if let Some(val) = env.get(name) {
                val.as_int()?.rem_euclid(m)
            } else {
                Err(format!("unbound identifier '{name}'"))
            }
        }
        Expr::Neg(inner) => eval_expr_mod(inner, n_var, n_val, m, env)?.neg().rem_euclid(m),
        Expr::Bin(op, lhs, rhs) => match op {
            BinOp::Add => eval_expr_mod(lhs, n_var, n_val, m, env)?
                .add(&eval_expr_mod(rhs, n_var, n_val, m, env)?)
                .rem_euclid(m),
            BinOp::Sub => eval_expr_mod(lhs, n_var, n_val, m, env)?
                .sub(&eval_expr_mod(rhs, n_var, n_val, m, env)?)
                .rem_euclid(m),
            BinOp::Mul => eval_expr_mod(lhs, n_var, n_val, m, env)?
                .mul(&eval_expr_mod(rhs, n_var, n_val, m, env)?)
                .rem_euclid(m),
            BinOp::Pow => {
                let base = eval_expr_mod(lhs, n_var, n_val, m, env)?;
                // Evaluate exponent EXACTLY in Z (not mod m!).
                let local_env = env.with_local(n_var, Value::Int(BigInt::from_u64(n_val)));
                let exp_big = eval_expr(rhs, &local_env)?.as_int()?;
                if exp_big.is_neg() {
                    return Err("negative exponent unsupported in modular induction".to_string());
                }
                let exp_u64 = exp_big
                    .to_usize()
                    .map(|u| u as u64)
                    .ok_or_else(|| "exponent out of u64 range".to_string())?;
                pow_mod_bigint(&base, exp_u64, m)
            }
            _ => Err(format!("operator {op:?} unsupported in modular induction")),
        },
        _ => Err("expression unsupported in modular induction".to_string()),
    }
}

pub fn pow_mod_bigint(base: &BigInt, mut exp: u64, m: &BigInt) -> Result<BigInt, String> {
    let mut b = base.rem_euclid(m)?;
    let mut acc = BigInt::one().rem_euclid(m)?;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = acc.mul(&b).rem_euclid(m)?;
        }
        exp >>= 1;
        if exp > 0 {
            b = b.mul(&b).rem_euclid(m)?;
        }
    }
    Ok(acc)
}

/// Scans `expr` to collect all exponential terms `base^(stride*n + offset)` and detects
/// whether `n` also appears polynomially (outside exponents).
pub fn analyze_mod_expr(
    expr: &Expr,
    n_var: &str,
    env: &Env,
    exps: &mut Vec<ExpTermSpec>,
    has_poly_n: &mut bool,
) -> Result<(), String> {
    match expr {
        Expr::IntLit(_) => Ok(()),
        Expr::Var(name) => {
            if name == n_var {
                *has_poly_n = true;
                Ok(())
            } else if env.get(name).is_some() {
                Ok(())
            } else {
                Err(format!("unbound identifier '{name}'"))
            }
        }
        Expr::Neg(inner) => analyze_mod_expr(inner, n_var, env, exps, has_poly_n),
        Expr::Bin(op, lhs, rhs) => match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                analyze_mod_expr(lhs, n_var, env, exps, has_poly_n)?;
                analyze_mod_expr(rhs, n_var, env, exps, has_poly_n)
            }
            BinOp::Pow => {
                // Check if exponent depends on `n_var` (exponential term) vs constant exponent (poly term).
                if let Ok(e_val) = eval_expr(rhs, env).and_then(|v| v.as_int()) {
                    if e_val.is_neg() {
                        return Err("negative exponent unsupported in modular induction".to_string());
                    }
                    return analyze_mod_expr(lhs, n_var, env, exps, has_poly_n);
                }
                // Exponential term: `base` must be constant integer >= 0, exponent must be linear `a*n + b` (a >= 0, b >= 0).
                let base = eval_expr(lhs, env)?.as_int()?;
                if base.is_neg() {
                    return Err("exponential base must be non-negative in modular induction".to_string());
                }
                let exp_poly = expr_to_mpoly(rhs, &[n_var.to_string()], env)?;
                if exp_poly.total_degree() > 1 {
                    return Err("exponent in modular induction must be linear in n".to_string());
                }
                let stride_r = exp_poly.coeff(&[1]);
                let offset_r = exp_poly.coeff(&[0]);
                if !stride_r.is_integer() || stride_r.is_neg() || !offset_r.is_integer() || offset_r.is_neg() {
                    return Err("linear exponent a*n + b must have non-negative integer a, b".to_string());
                }
                let stride = stride_r
                    .num()
                    .to_usize()
                    .and_then(|u| u32::try_from(u).ok())
                    .ok_or_else(|| "exponent stride overflow".to_string())?;
                let offset = offset_r
                    .num()
                    .to_usize()
                    .and_then(|u| u32::try_from(u).ok())
                    .ok_or_else(|| "exponent offset overflow".to_string())?;
                exps.push(ExpTermSpec {
                    base,
                    stride,
                    offset,
                });
                Ok(())
            }
            _ => Err(format!("operator {op:?} unsupported in modular induction")),
        },
        _ => Err("expression unsupported in modular induction".to_string()),
    }
}

fn find_exp_preperiod_period(spec: &ExpTermSpec, m: &BigInt) -> Result<(usize, usize), String> {
    let m_usize = m
        .to_usize()
        .ok_or_else(|| "modulus too large for periodicity induction".to_string())?;
    if m_usize == 0 || m_usize > 2048 {
        return Err("modular induction modulus capped at [1, 2048]".to_string());
    }
    let mut seen: std::collections::BTreeMap<BigInt, usize> = std::collections::BTreeMap::new();
    let step_mult = pow_mod_bigint(&spec.base, u64::from(spec.stride), m)?;
    let mut cur = pow_mod_bigint(&spec.base, u64::from(spec.offset), m)?;
    for idx in 0..=(m_usize + 1) {
        if let Some(&prev) = seen.get(&cur) {
            return Ok((prev, idx - prev));
        }
        seen.insert(cur.clone(), idx);
        cur = cur.mul(&step_mult).rem_euclid(m)?;
    }
    Err("pigeonhole period search unexpectedly exceeded modulus".to_string())
}

fn lcm_usize(a: usize, b: usize) -> usize {
    if a == 0 || b == 0 {
        return 0;
    }
    let g = gcd_usize(a, b);
    (a / g).saturating_mul(b)
}

fn gcd_usize(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

pub fn prove_or_refute_mod_div(
    vars: &[String],
    body_prop: &PropExpr,
    env: &Env,
) -> Result<ModDivOutcome, String> {
    if vars.len() != 1 {
        return Err("mod_div_induction requires exactly 1 Nat variable".to_string());
    }
    let n_var = &vars[0];
    let (modulus, target_expr) = match body_prop {
        PropExpr::Dvd(m_e, expr_e) => (eval_expr(m_e, env)?.as_int()?, expr_e.clone()),
        PropExpr::Congruent(a_e, b_e, m_e) => (
            eval_expr(m_e, env)?.as_int()?,
            Expr::Bin(BinOp::Sub, Box::new(a_e.clone()), Box::new(b_e.clone())),
        ),
        _ => return Err("mod_div_induction requires dvd(m, E(n)) or congruent(A(n), B(n), m)".to_string()),
    };
    if !modulus.is_pos() {
        return Err("modulus must be strictly positive".to_string());
    }
    let m_usize = modulus
        .to_usize()
        .ok_or_else(|| "modulus too large for modular periodicity induction".to_string())?;
    if m_usize > 2048 {
        return Err("modular periodicity induction modulus capped at 2048".to_string());
    }

    let mut exp_terms = Vec::new();
    let mut has_poly_n = false;
    analyze_mod_expr(&target_expr, n_var, env, &mut exp_terms, &mut has_poly_n)?;

    let mut preperiod = 0usize;
    let mut period = 1usize;
    if has_poly_n {
        period = lcm_usize(period, m_usize);
    }
    for spec in &exp_terms {
        let (t0, p) = find_exp_preperiod_period(spec, &modulus)?;
        preperiod = preperiod.max(t0);
        period = lcm_usize(period, p);
        if period > 4096 {
            return Err(format!("combined modular period {period} exceeds cap 4096"));
        }
    }
    // Refine period: if `has_poly_n` is true, check whether a smaller divisor of `period` works
    // only when `period` is valid; keep exact `period` for sound Lean 4 compilation!
    for r in 0..(preperiod + period) {
        let rem = eval_expr_mod(&target_expr, n_var, r as u64, &modulus, env)?;
        if !rem.is_zero() {
            return Ok(ModDivOutcome::Counterexample(r as u64));
        }
    }

    Ok(ModDivOutcome::Proved(ModDivCert {
        var_name: n_var.clone(),
        modulus,
        preperiod,
        period,
        exp_terms,
        target_expr,
    }))
}
