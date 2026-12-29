// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Universal Arbitrary-Exponent Power Induction & Finite-Ensemble Involution Sum Engine
//! (`PowerInduction`, `Morpheus-AutoProver-v0.5`).
//!
//! Synthesizes concrete, kernel-checkable certificates (zero heuristics trusted downstream) for:
//! 1. Universal arbitrary-exponent power-splitting Young inequality (`x^m * y^r <= x^(m+r) + y^(m+r)`).
//! 2. Universal arbitrary-`p >= 2` weighted polynomial Young inequality
//!    (`(k + c) * x * y^(k + c - 1) <= x^(k + c) + (k + c - 1) * y^(k + c)`).
//! 3. Universal arbitrary-`2p` Huang-Yau loop-error geometric tail & self-bounding closure.
//! 4. Universal arbitrary-`2p` Markov stochastic domination & exponential tail contraction.
//! 5. Symbolic `(n, d, l)` Bollobas-McKay short-cycle `O_d(n^{-1})` exact ratio scaling & strict decay.
//! 6. Universal finite-ensemble involution sum reversal & zero-drift switching-IBP antisymmetry.

use crate::lang::{BinOp, Domain, Env, Expr, PropExpr, RelOp, eval_expr, expr_to_mpoly};
use crate::math::{BigInt, BigRat, MPoly};
use crate::prover::sos::{SosTerm, certify_strict_pos_cone_pub, lower_poly_hyp_or_goal};

/// Non-negative affine natural-number exponent `sum_i coeffs[i] * nat_vars[i] + offset`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LinearNatExp {
    pub coeffs: Vec<u32>,
    pub offset: u32,
}

impl LinearNatExp {
    pub fn add(&self, other: &Self) -> Self {
        let n = self.coeffs.len().max(other.coeffs.len());
        let mut coeffs = vec![0u32; n];
        for i in 0..n {
            coeffs[i] = self.coeffs.get(i).copied().unwrap_or(0)
                + other.coeffs.get(i).copied().unwrap_or(0);
        }
        Self {
            coeffs,
            offset: self.offset + other.offset,
        }
    }

    pub fn add_const(&self, delta: u32) -> Self {
        Self {
            coeffs: self.coeffs.clone(),
            offset: self.offset + delta,
        }
    }

    pub fn sub_const(&self, delta: u32) -> Option<Self> {
        self.offset.checked_sub(delta).map(|offset| Self {
            coeffs: self.coeffs.clone(),
            offset,
        })
    }

    pub fn is_const(&self) -> bool {
        self.coeffs.iter().all(|&c| c == 0)
    }

    pub fn eval(&self, nat_vals: &[u64]) -> u64 {
        let mut acc = u64::from(self.offset);
        for (&c, &v) in self.coeffs.iter().zip(nat_vals.iter()) {
            acc = acc.saturating_add(u64::from(c).saturating_mul(v));
        }
        acc
    }

    /// Formats this exponent as a Lean 4 `Nat` expression using `nat_lean_names`.
    pub fn to_lean_nat(&self, nat_lean_names: &[String]) -> String {
        let mut parts = Vec::new();
        for (i, &c) in self.coeffs.iter().enumerate() {
            if c == 0 {
                continue;
            }
            let vn = &nat_lean_names[i];
            if c == 1 {
                parts.push(vn.clone());
            } else {
                parts.push(format!("({c} * {vn})"));
            }
        }
        if self.offset > 0 || parts.is_empty() {
            parts.push(format!("{}", self.offset));
        }
        let mut acc = parts[0].clone();
        for p in &parts[1..] {
            acc = format!("({acc} + {p})");
        }
        acc
    }
}

#[derive(Clone, Debug)]
pub enum PowerIndKind {
    /// `x^e1 * y^e2 <= x^(e1 + e2) + y^(e1 + e2)` for `x >= 0, y >= 0`.
    PowerSplitYoung {
        e1: LinearNatExp,
        e2: LinearNatExp,
        x_var: usize,
        y_var: usize,
        x_nonneg_hyp: Option<usize>,
        y_nonneg_hyp: Option<usize>,
        swapped_rhs: bool,
    },
    /// `(exp) * x * y^(exp - 1) <= x^exp + (exp - 1) * y^exp` for `exp >= 2, x >= 0, y >= 0`.
    WeightedPolyYoung {
        exp: LinearNatExp,
        x_var: usize,
        y_var: usize,
        x_nonneg_hyp: Option<usize>,
        y_nonneg_hyp: Option<usize>,
    },
    /// `(1 - (num / den)^exp) / div_scale < 1 / div_scale` (`0 < num < den`, `div_scale > 0`).
    LoopGeoTail {
        exp: LinearNatExp,
        num: BigInt,
        den: BigInt,
        div_scale: BigInt,
    },
    /// `m_top <= ((1 - (num / den)^exp) / 2) * (m_top + lam^exp) => m_top <= lam^exp`.
    LoopSelfBounding {
        exp: LinearNatExp,
        num: BigInt,
        den: BigInt,
        m_var: usize,
        lam_var: usize,
        m_nonneg_hyp: Option<usize>,
        lam_nonneg_hyp: Option<usize>,
        bound_hyp_idx: usize,
    },
    /// `eps > 0, prob >= 0, lam >= 0, prob * eps^exp <= m_mom, m_mom <= lam^exp => prob <= (lam / eps)^exp`.
    MarkovMomentDom {
        exp: LinearNatExp,
        prob_var: usize,
        eps_var: usize,
        mom_var: usize,
        lam_var: usize,
        eps_pos_hyp: usize,
        prob_nonneg_hyp: usize,
        lam_nonneg_hyp: usize,
        markov_hyp: usize,
        mom_hyp: usize,
    },
    /// `eps > 0, lam >= 0, lam < eps => (lam / eps)^exp <= (lam / eps)^base_exp` (`exp >= base_exp`).
    MarkovTailContract {
        exp: LinearNatExp,
        base_exp: u32,
        lam_var: usize,
        eps_var: usize,
        eps_pos_hyp: usize,
        lam_nonneg_hyp: usize,
        lt_hyp: usize,
    },
    /// `eps > 0, lam > 0, lam < eps => (lam / eps)^(exp + step) < (lam / eps)^exp` (`step >= 1`).
    MarkovStrictStepDecay {
        exp: LinearNatExp,
        step: u32,
        lam_var: usize,
        eps_var: usize,
        eps_pos_hyp: usize,
        lam_pos_hyp: usize,
        lt_hyp: usize,
    },
    /// `n > 0 => (C(vars) / n)^exp * n^(exp - 1) == C(vars)^exp / n` (`exp >= 2`).
    SymbolicRatioScaling {
        exp: LinearNatExp,
        base_poly: MPoly,
        n_var: usize,
        n_pos_hyp: usize,
    },
    /// `C(vars) > 0, n1 > 0, n2 > n1 => C(vars)^exp / n2 < C(vars)^exp / n1`.
    SymbolicMonotoneDecay {
        exp: LinearNatExp,
        base_poly: MPoly,
        base_pos_terms: Vec<SosTerm>,
        n1_var: usize,
        n2_var: usize,
        n1_pos_hyp: usize,
        n2_gt_n1_hyp: usize,
        rat_hyps: Vec<(MPoly, bool, bool)>,
    },
    /// `sum(k, 0, m, F(params, m - k)) == sum(k, 0, m, F(params, k))`.
    InvolutionSumReversal {
        sum_var: String,
        m_nat_idx: usize,
        /// Polynomial over `[rat_vars..., k, m]`.
        rhs_body: MPoly,
        /// Polynomial over `[rat_vars..., k, m]`.
        lhs_body: MPoly,
    },
    /// `sum(k, 0, m, G(params, k)) == 0` where `G(params, k) + G(params, m - k) == 0` identically.
    InvolutionAntisymmZero {
        sum_var: String,
        m_nat_idx: usize,
        /// Polynomial over `[rat_vars..., k, m]`.
        body: MPoly,
    },
}

#[derive(Clone, Debug)]
pub struct PowerIndCert {
    pub nat_vars: Vec<String>,
    pub val_vars: Vec<String>,
    pub val_domain: Domain,
    pub kind: PowerIndKind,
}

#[derive(Clone, Debug)]
pub enum PowerIndOutcome {
    Proved(PowerIndCert),
    Counterexample {
        all_vars: Vec<String>,
        point: Vec<BigRat>,
    },
}

/// Flattens `(binders)` into `(nat_vars, val_vars, val_domain)`.
/// Requires all non-Nat binders to share a single value domain (`Rat` or `Int`),
/// and at least one `Nat` variable.
pub fn split_multi_binders(
    binders: &[(Vec<String>, Domain)],
) -> Result<(Vec<String>, Vec<String>, Domain), String> {
    let mut nat_vars = Vec::new();
    let mut val_vars = Vec::new();
    let mut val_dom: Option<Domain> = None;
    for (vs, dom) in binders {
        match dom {
            Domain::Nat => nat_vars.extend(vs.iter().cloned()),
            Domain::Rat | Domain::Int => {
                if let Some(prev) = val_dom {
                    if prev != *dom {
                        return Err(
                            "power_induction requires a single non-Nat value domain (Rat or Int)"
                                .to_string(),
                        );
                    }
                } else {
                    val_dom = Some(*dom);
                }
                val_vars.extend(vs.iter().cloned());
            }
        }
    }
    if nat_vars.is_empty() {
        return Err("power_induction requires at least one Nat index/exponent variable".to_string());
    }
    Ok((nat_vars, val_vars, val_dom.unwrap_or(Domain::Rat)))
}

/// Parses an AST expression into a non-negative affine linear combination of `nat_vars`.
pub fn parse_linear_nat_exp(
    expr: &Expr,
    nat_vars: &[String],
    env: &Env,
) -> Option<LinearNatExp> {
    let mp = expr_to_mpoly(expr, nat_vars, env).ok()?;
    if mp.total_degree() > 1 {
        return None;
    }
    let mut coeffs = vec![0u32; nat_vars.len()];
    let mut offset = 0u32;
    for (exp, c) in mp.terms() {
        if !c.is_integer() || c.is_neg() {
            return None;
        }
        let u = c.num().to_usize().and_then(|v| u32::try_from(v).ok())?;
        let deg: u32 = exp.iter().sum();
        if deg == 0 {
            offset = u;
        } else if deg == 1 {
            let v = exp.iter().position(|&e| e == 1)?;
            coeffs[v] = u;
        } else {
            return None;
        }
    }
    Some(LinearNatExp { coeffs, offset })
}

/// Checks whether a hypothesis `h` states `v >= 0` (if `strict_req == false`) or `v > 0` (`strict_req == true`).
pub fn find_var_sign_hyp(
    hyps: &[PropExpr],
    val_vars: &[String],
    var_idx: usize,
    strict_req: bool,
    env: &Env,
) -> Option<usize> {
    let target_v = MPoly::var(val_vars.len(), var_idx).ok()?;
    for (i, h) in hyps.iter().enumerate() {
        if let Ok((hp, is_eq, is_strict)) = lower_poly_hyp_or_goal(h, val_vars, env) {
            if !is_eq && (!strict_req || is_strict) && hp == target_v {
                return Some(i);
            }
        }
    }
    None
}

/// Checks whether a hypothesis `h` states `a < b` (or `b > a`), i.e., `b - a > 0`.
pub fn find_var_lt_hyp(
    hyps: &[PropExpr],
    val_vars: &[String],
    lo_idx: usize,
    hi_idx: usize,
    env: &Env,
) -> Option<usize> {
    let lo_v = MPoly::var(val_vars.len(), lo_idx).ok()?;
    let hi_v = MPoly::var(val_vars.len(), hi_idx).ok()?;
    let diff = hi_v.sub(&lo_v);
    for (i, h) in hyps.iter().enumerate() {
        if let Ok((hp, is_eq, is_strict)) = lower_poly_hyp_or_goal(h, val_vars, env) {
            if !is_eq && is_strict && hp == diff {
                return Some(i);
            }
        }
    }
    None
}

fn match_var_pow(
    expr: &Expr,
    nat_vars: &[String],
    val_vars: &[String],
    env: &Env,
) -> Option<(usize, LinearNatExp)> {
    if let Expr::Bin(BinOp::Pow, b, e) = expr {
        if let Expr::Var(vname) = b.as_ref() {
            let v_idx = val_vars.iter().position(|v| v == vname)?;
            let exp = parse_linear_nat_exp(e, nat_vars, env)?;
            return Some((v_idx, exp));
        }
    }
    None
}

fn match_ratio_pow(
    expr: &Expr,
    nat_vars: &[String],
    val_vars: &[String],
    env: &Env,
) -> Option<(usize, usize, LinearNatExp)> {
    if let Expr::Bin(BinOp::Pow, b, e) = expr {
        if let Expr::Bin(BinOp::Div, num_e, den_e) = b.as_ref() {
            if let (Expr::Var(num_s), Expr::Var(den_s)) = (num_e.as_ref(), den_e.as_ref()) {
                let n_idx = val_vars.iter().position(|v| v == num_s)?;
                let d_idx = val_vars.iter().position(|v| v == den_s)?;
                let exp = parse_linear_nat_exp(e, nat_vars, env)?;
                return Some((n_idx, d_idx, exp));
            }
        }
    }
    None
}

fn match_const_rat_pow(
    expr: &Expr,
    nat_vars: &[String],
    env: &Env,
) -> Option<(BigInt, BigInt, LinearNatExp)> {
    if let Expr::Bin(BinOp::Pow, b, e) = expr {
        let r = eval_expr(b, env).ok()?.as_rat().ok()?;
        let exp = parse_linear_nat_exp(e, nat_vars, env)?;
        if r.num().is_pos() && r.den() > r.num() {
            return Some((r.num().clone(), r.den().clone(), exp));
        }
    }
    None
}

/// Evaluates an expression at concrete `(nat_vals, val_vals)` for counterexample testing.
fn eval_mixed_expr(
    expr: &Expr,
    nat_vars: &[String],
    nat_vals: &[u64],
    val_vars: &[String],
    val_vals: &[BigRat],
    env: &Env,
) -> Result<BigRat, String> {
    let mut local = env.clone();
    for (name, &v) in nat_vars.iter().zip(nat_vals.iter()) {
        local = local.with_local(name, crate::lang::Value::Int(BigInt::from_i64(v as i64)));
    }
    for (name, v) in val_vars.iter().zip(val_vals.iter()) {
        local = local.with_local(name, crate::lang::Value::Rat(v.clone()));
    }
    eval_expr(expr, &local)?.as_rat()
}

fn eval_mixed_rel(
    prop: &PropExpr,
    nat_vars: &[String],
    nat_vals: &[u64],
    val_vars: &[String],
    val_vals: &[BigRat],
    env: &Env,
) -> Option<bool> {
    let PropExpr::Rel(op, l, r) = prop else {
        return None;
    };
    let lv = eval_mixed_expr(l, nat_vars, nat_vals, val_vars, val_vals, env).ok()?;
    let rv = eval_mixed_expr(r, nat_vars, nat_vals, val_vars, val_vals, env).ok()?;
    Some(match op {
        RelOp::Eq => lv == rv,
        RelOp::Neq => lv != rv,
        RelOp::Lt => lv < rv,
        RelOp::Le => lv <= rv,
        RelOp::Gt => lv > rv,
        RelOp::Ge => lv >= rv,
    })
}

/// Deterministic small-grid counterexample search over mixed `(Nat, Rat/Int)` domains.
pub fn find_power_counterexample(
    nat_vars: &[String],
    val_vars: &[String],
    val_domain: Domain,
    hyps: &[PropExpr],
    body: &PropExpr,
    env: &Env,
) -> Option<Vec<BigRat>> {
    let nat_grid: &[u64] = &[0, 1, 2, 3];
    let val_grid: &[BigRat] = match val_domain {
        Domain::Nat => &[
            BigRat::from_i64(0),
            BigRat::from_i64(1),
            BigRat::from_i64(2),
            BigRat::from_i64(3),
        ],
        Domain::Int => &[
            BigRat::from_i64(-2),
            BigRat::from_i64(-1),
            BigRat::from_i64(0),
            BigRat::from_i64(1),
            BigRat::from_i64(2),
            BigRat::from_i64(3),
        ],
        Domain::Rat => &[
            BigRat::from_i64(-2),
            BigRat::from_i64(-1),
            BigRat::from_i64(0),
            BigRat::new(BigInt::from_i64(1), BigInt::from_i64(2)).ok()?,
            BigRat::from_i64(1),
            BigRat::from_i64(2),
            BigRat::from_i64(3),
            BigRat::from_i64(4),
        ],
    };

    let n_nat = nat_vars.len();
    let n_val = val_vars.len();
    if n_nat + n_val > 6 {
        return None;
    }
    let nat_cap = if n_nat <= 2 { nat_grid.len() } else { 2 };
    let val_cap = if n_val <= 2 {
        val_grid.len()
    } else if n_val <= 4 {
        4
    } else {
        3
    };
    let mut nat_idx = vec![0usize; n_nat];
    let mut val_idx = vec![0usize; n_val];
    let mut tried = 0usize;
    loop {
        let nat_vals: Vec<u64> = nat_idx.iter().map(|&i| nat_grid[i]).collect();
        let val_vals: Vec<BigRat> = val_idx.iter().map(|&i| val_grid[i].clone()).collect();
        let hyps_ok = hyps
            .iter()
            .all(|h| eval_mixed_rel(h, nat_vars, &nat_vals, val_vars, &val_vals, env) == Some(true));
        if hyps_ok
            && eval_mixed_rel(body, nat_vars, &nat_vals, val_vars, &val_vals, env) == Some(false)
        {
            let mut pt = Vec::with_capacity(n_nat + n_val);
            for &nv in &nat_vals {
                pt.push(BigRat::from_i64(nv as i64));
            }
            pt.extend(val_vals);
            return Some(pt);
        }
        tried += 1;
        if tried >= 8192 {
            break;
        }
        // Increment mixed radix counter.
        let mut carry = true;
        for j in (0..n_val).rev() {
            if carry {
                val_idx[j] += 1;
                if val_idx[j] < val_cap {
                    carry = false;
                } else {
                    val_idx[j] = 0;
                }
            }
        }
        for i in (0..n_nat).rev() {
            if carry {
                nat_idx[i] += 1;
                if nat_idx[i] < nat_cap {
                    carry = false;
                } else {
                    nat_idx[i] = 0;
                }
            }
        }
        if carry {
            break;
        }
    }
    None
}

/// Checks `PowerSplitYoung`: `x^e1 * y^e2 <= x^(e1 + e2) + y^(e1 + e2)` (or `>=` flipped).
fn try_power_split_young(
    nat_vars: &[String],
    val_vars: &[String],
    val_domain: Domain,
    hyps: &[PropExpr],
    body: &PropExpr,
    env: &Env,
) -> Option<PowerIndCert> {
    let (lhs, rhs) = match body {
        PropExpr::Rel(RelOp::Le, l, r) => (l, r),
        PropExpr::Rel(RelOp::Ge, l, r) => (r, l),
        _ => return None,
    };
    let Expr::Bin(BinOp::Mul, l1, l2) = lhs else {
        return None;
    };
    let Expr::Bin(BinOp::Add, r1, r2) = rhs else {
        return None;
    };
    let (x_var, e1) = match_var_pow(l1, nat_vars, val_vars, env)?;
    let (y_var, e2) = match_var_pow(l2, nat_vars, val_vars, env)?;
    if x_var == y_var {
        return None;
    }
    let e_sum = e1.add(&e2);
    let (rx1, re1) = match_var_pow(r1, nat_vars, val_vars, env)?;
    let (rx2, re2) = match_var_pow(r2, nat_vars, val_vars, env)?;
    let swapped_rhs = if rx1 == x_var && rx2 == y_var && re1 == e_sum && re2 == e_sum {
        false
    } else if rx1 == y_var && rx2 == x_var && re1 == e_sum && re2 == e_sum {
        true
    } else {
        return None;
    };
    let x_nonneg_hyp = find_var_sign_hyp(hyps, val_vars, x_var, false, env);
    let y_nonneg_hyp = find_var_sign_hyp(hyps, val_vars, y_var, false, env);
    if val_domain != Domain::Nat && (x_nonneg_hyp.is_none() || y_nonneg_hyp.is_none()) {
        return None;
    }
    Some(PowerIndCert {
        nat_vars: nat_vars.to_vec(),
        val_vars: val_vars.to_vec(),
        val_domain,
        kind: PowerIndKind::PowerSplitYoung {
            e1,
            e2,
            x_var,
            y_var,
            x_nonneg_hyp,
            y_nonneg_hyp,
            swapped_rhs,
        },
    })
}

/// Checks `WeightedPolyYoung`:
/// `(exp) * x * y^(exp - 1) <= x^exp + (exp - 1) * y^exp` for `exp >= 2, x >= 0, y >= 0`.
fn try_weighted_poly_young(
    nat_vars: &[String],
    val_vars: &[String],
    val_domain: Domain,
    hyps: &[PropExpr],
    body: &PropExpr,
    env: &Env,
) -> Option<PowerIndCert> {
    let (lhs, rhs) = match body {
        PropExpr::Rel(RelOp::Le, l, r) => (l, r),
        PropExpr::Rel(RelOp::Ge, l, r) => (r, l),
        _ => return None,
    };
    // RHS: `x^exp + (exp - 1) * y^exp`
    let Expr::Bin(BinOp::Add, r1, r2) = rhs else {
        return None;
    };
    let (x_var, exp) = match_var_pow(r1, nat_vars, val_vars, env)?;
    if exp.offset < 2 {
        return None;
    }
    let exp_m1 = exp.sub_const(1)?;
    let Expr::Bin(BinOp::Mul, r2_c, r2_pow) = r2.as_ref() else {
        return None;
    };
    let c_rhs = parse_linear_nat_exp(r2_c, nat_vars, env)?;
    let (y_var, y_exp) = match_var_pow(r2_pow, nat_vars, val_vars, env)?;
    if c_rhs != exp_m1 || y_exp != exp || x_var == y_var {
        return None;
    }
    // LHS: `((exp) * x) * y^(exp - 1)` OR `(exp) * (x * y^(exp - 1))`
    let lhs_ok = match lhs {
        Expr::Bin(BinOp::Mul, a, b) => {
            if let (Expr::Bin(BinOp::Mul, c_e, x_e), Some((yv2, ey2))) =
                (a.as_ref(), match_var_pow(b, nat_vars, val_vars, env))
            {
                parse_linear_nat_exp(c_e, nat_vars, env) == Some(exp.clone())
                    && matches!(x_e.as_ref(), Expr::Var(s) if val_vars.get(x_var).map(String::as_str) == Some(s.as_str()))
                    && yv2 == y_var
                    && ey2 == exp_m1
            } else if let (Some(c_l), Expr::Bin(BinOp::Mul, x_e, yp_e)) =
                (parse_linear_nat_exp(a, nat_vars, env), b.as_ref())
            {
                c_l == exp
                    && matches!(x_e.as_ref(), Expr::Var(s) if val_vars.get(x_var).map(String::as_str) == Some(s.as_str()))
                    && match_var_pow(yp_e, nat_vars, val_vars, env) == Some((y_var, exp_m1.clone()))
            } else {
                false
            }
        }
        _ => false,
    };
    if !lhs_ok {
        return None;
    }
    let x_nonneg_hyp = find_var_sign_hyp(hyps, val_vars, x_var, false, env);
    let y_nonneg_hyp = find_var_sign_hyp(hyps, val_vars, y_var, false, env);
    if val_domain != Domain::Nat && (x_nonneg_hyp.is_none() || y_nonneg_hyp.is_none()) {
        return None;
    }
    Some(PowerIndCert {
        nat_vars: nat_vars.to_vec(),
        val_vars: val_vars.to_vec(),
        val_domain,
        kind: PowerIndKind::WeightedPolyYoung {
            exp,
            x_var,
            y_var,
            x_nonneg_hyp,
            y_nonneg_hyp,
        },
    })
}

/// Checks `LoopGeoTail` (`(1 - (a/b)^exp) / s < 1 / s`) and `LoopSelfBounding`
/// (`m_top <= ((1 - (a/b)^exp) / 2) * (m_top + lam^exp) => m_top <= lam^exp`).
fn try_loop_error_closure(
    nat_vars: &[String],
    val_vars: &[String],
    val_domain: Domain,
    hyps: &[PropExpr],
    body: &PropExpr,
    env: &Env,
) -> Option<PowerIndCert> {
    // Form A: Strict geometric tail `(1 - (a / b)^exp) / s < 1 / s`
    if hyps.is_empty() && val_vars.is_empty() {
        let (lhs, rhs) = match body {
            PropExpr::Rel(RelOp::Lt, l, r) => (l, r),
            PropExpr::Rel(RelOp::Gt, l, r) => (r, l),
            _ => return None,
        };
        if let (Expr::Bin(BinOp::Div, ln, ld), Ok(rv)) =
            (lhs, eval_expr(rhs, env).and_then(|v| v.as_rat()))
        {
            if let Ok(div_s) = eval_expr(ld, env).and_then(|v| v.as_int()) {
                if div_s.is_pos() && rv == BigRat::new(BigInt::one(), div_s.clone()).ok()? {
                    if let Expr::Bin(BinOp::Sub, one_e, pow_e) = ln.as_ref() {
                        if eval_expr(one_e, env).and_then(|v| v.as_rat()).ok()
                            == Some(BigRat::one())
                        {
                            if let Some((num, den, exp)) = match_const_rat_pow(pow_e, nat_vars, env)
                            {
                                return Some(PowerIndCert {
                                    nat_vars: nat_vars.to_vec(),
                                    val_vars: Vec::new(),
                                    val_domain,
                                    kind: PowerIndKind::LoopGeoTail {
                                        exp,
                                        num,
                                        den,
                                        div_scale: div_s,
                                    },
                                });
                            }
                        }
                    }
                }
            }
        }
        return None;
    }

    // Form B: Self-bounding arbitrary-2p closure:
    // `m_top >= 0, lam >= 0, m_top <= ((1 - (num / den)^exp) / 2) * (m_top + lam^exp) => m_top <= lam^exp`
    let (m_e, lam_pow_e) = match body {
        PropExpr::Rel(RelOp::Le, l, r) => (l, r),
        PropExpr::Rel(RelOp::Ge, l, r) => (r, l),
        _ => return None,
    };
    let Expr::Var(m_name) = m_e else {
        return None;
    };
    let m_var = val_vars.iter().position(|v| v == m_name)?;
    let (lam_var, exp) = match_var_pow(lam_pow_e, nat_vars, val_vars, env)?;
    if m_var == lam_var || exp.offset == 0 {
        return None;
    }
    let m_nonneg_hyp = find_var_sign_hyp(hyps, val_vars, m_var, false, env);
    let lam_nonneg_hyp = find_var_sign_hyp(hyps, val_vars, lam_var, false, env);
    if val_domain != Domain::Nat && (m_nonneg_hyp.is_none() || lam_nonneg_hyp.is_none()) {
        return None;
    }
    for (hi, h) in hyps.iter().enumerate() {
        let (hl, hr) = match h {
            PropExpr::Rel(RelOp::Le, l, r) => (l, r),
            PropExpr::Rel(RelOp::Ge, l, r) => (r, l),
            _ => continue,
        };
        if hl != m_e {
            continue;
        }
        let Expr::Bin(BinOp::Mul, coef_e, sum_e) = hr else {
            continue;
        };
        let sum_ok = match sum_e.as_ref() {
            Expr::Bin(BinOp::Add, s1, s2) => {
                (s1.as_ref() == m_e && s2.as_ref() == lam_pow_e)
                    || (s2.as_ref() == m_e && s1.as_ref() == lam_pow_e)
            }
            _ => false,
        };
        if !sum_ok {
            continue;
        }
        if let Expr::Bin(BinOp::Div, num_part, den_part) = coef_e.as_ref() {
            if eval_expr(den_part, env).and_then(|v| v.as_int()).ok() == Some(BigInt::from_i64(2)) {
                if let Expr::Bin(BinOp::Sub, one_e, pow_e) = num_part.as_ref() {
                    if eval_expr(one_e, env).and_then(|v| v.as_rat()).ok() == Some(BigRat::one()) {
                        if let Some((num, den, h_exp)) = match_const_rat_pow(pow_e, nat_vars, env) {
                            if h_exp == exp {
                                return Some(PowerIndCert {
                                    nat_vars: nat_vars.to_vec(),
                                    val_vars: val_vars.to_vec(),
                                    val_domain,
                                    kind: PowerIndKind::LoopSelfBounding {
                                        exp,
                                        num,
                                        den,
                                        m_var,
                                        lam_var,
                                        m_nonneg_hyp,
                                        lam_nonneg_hyp,
                                        bound_hyp_idx: hi,
                                    },
                                });
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

/// Checks `MarkovMomentDom`, `MarkovTailContract`, and `MarkovStrictStepDecay`.
fn try_markov_power_dom(
    nat_vars: &[String],
    val_vars: &[String],
    val_domain: Domain,
    hyps: &[PropExpr],
    body: &PropExpr,
    env: &Env,
) -> Option<PowerIndCert> {
    // Form A: `prob <= (lam / eps)^exp` from `eps > 0, prob >= 0, lam >= 0, prob * eps^exp <= m_mom, m_mom <= lam^exp`
    if let PropExpr::Rel(RelOp::Le | RelOp::Ge, _, _) = body {
        let (lhs, rhs) = match body {
            PropExpr::Rel(RelOp::Le, l, r) => (l, r),
            PropExpr::Rel(RelOp::Ge, l, r) => (r, l),
            _ => unreachable!(),
        };
        if let (Expr::Var(p_name), Some((lam_var, eps_var, exp))) =
            (lhs, match_ratio_pow(rhs, nat_vars, val_vars, env))
        {
            if let Some(prob_var) = val_vars.iter().position(|v| v == p_name) {
                if exp.offset >= 1
                    && prob_var != eps_var
                    && prob_var != lam_var
                    && eps_var != lam_var
                {
                    if let (Some(eps_pos_hyp), Some(prob_nonneg_hyp), Some(lam_nonneg_hyp)) = (
                        find_var_sign_hyp(hyps, val_vars, eps_var, true, env),
                        find_var_sign_hyp(hyps, val_vars, prob_var, false, env),
                        find_var_sign_hyp(hyps, val_vars, lam_var, false, env),
                    ) {
                        for (i1, h1) in hyps.iter().enumerate() {
                            let (h1l, h1r) = match h1 {
                                PropExpr::Rel(RelOp::Le, l, r) => (l, r),
                                PropExpr::Rel(RelOp::Ge, l, r) => (r, l),
                                _ => continue,
                            };
                            let Expr::Bin(BinOp::Mul, p_part, ep_part) = h1l else {
                                continue;
                            };
                            let prod_ok = (matches!(p_part.as_ref(), Expr::Var(s) if s == p_name)
                                && match_var_pow(ep_part, nat_vars, val_vars, env)
                                    == Some((eps_var, exp.clone())))
                                || (matches!(ep_part.as_ref(), Expr::Var(s) if s == p_name)
                                    && match_var_pow(p_part, nat_vars, val_vars, env)
                                        == Some((eps_var, exp.clone())));
                            if !prod_ok {
                                continue;
                            }
                            let Expr::Var(m_name) = h1r else {
                                continue;
                            };
                            let Some(mom_var) = val_vars.iter().position(|v| v == m_name) else {
                                continue;
                            };
                            for (i2, h2) in hyps.iter().enumerate() {
                                let (h2l, h2r) = match h2 {
                                    PropExpr::Rel(RelOp::Le, l, r) => (l, r),
                                    PropExpr::Rel(RelOp::Ge, l, r) => (r, l),
                                    _ => continue,
                                };
                                if matches!(h2l, Expr::Var(s) if s == m_name)
                                    && match_var_pow(h2r, nat_vars, val_vars, env)
                                        == Some((lam_var, exp.clone()))
                                {
                                    return Some(PowerIndCert {
                                        nat_vars: nat_vars.to_vec(),
                                        val_vars: val_vars.to_vec(),
                                        val_domain,
                                        kind: PowerIndKind::MarkovMomentDom {
                                            exp,
                                            prob_var,
                                            eps_var,
                                            mom_var,
                                            lam_var,
                                            eps_pos_hyp,
                                            prob_nonneg_hyp,
                                            lam_nonneg_hyp,
                                            markov_hyp: i1,
                                            mom_hyp: i2,
                                        },
                                    });
                                }
                            }
                        }
                    }
                }
            }
        }

        // Form B: `(lam / eps)^exp <= (lam / eps)^base_exp`
        if let (Some((l1, e1, exp_l)), Some((l2, e2, exp_r))) = (
            match_ratio_pow(lhs, nat_vars, val_vars, env),
            match_ratio_pow(rhs, nat_vars, val_vars, env),
        ) {
            if l1 == l2 && e1 == e2 && l1 != e1 && exp_r.is_const() && exp_l.offset >= exp_r.offset {
                if let (Some(eps_pos_hyp), Some(lam_nonneg_hyp), Some(lt_hyp)) = (
                    find_var_sign_hyp(hyps, val_vars, e1, true, env),
                    find_var_sign_hyp(hyps, val_vars, l1, false, env),
                    find_var_lt_hyp(hyps, val_vars, l1, e1, env),
                ) {
                    return Some(PowerIndCert {
                        nat_vars: nat_vars.to_vec(),
                        val_vars: val_vars.to_vec(),
                        val_domain,
                        kind: PowerIndKind::MarkovTailContract {
                            exp: exp_l,
                            base_exp: exp_r.offset,
                            lam_var: l1,
                            eps_var: e1,
                            eps_pos_hyp,
                            lam_nonneg_hyp,
                            lt_hyp,
                        },
                    });
                }
            }
        }
    }

    // Form C: Strict exponential step decay `(lam / eps)^(exp + step) < (lam / eps)^exp`
    if let PropExpr::Rel(RelOp::Lt | RelOp::Gt, _, _) = body {
        let (lhs, rhs) = match body {
            PropExpr::Rel(RelOp::Lt, l, r) => (l, r),
            PropExpr::Rel(RelOp::Gt, l, r) => (r, l),
            _ => unreachable!(),
        };
        if let (Some((l1, e1, exp_hi)), Some((l2, e2, exp_lo))) = (
            match_ratio_pow(lhs, nat_vars, val_vars, env),
            match_ratio_pow(rhs, nat_vars, val_vars, env),
        ) {
            if l1 == l2
                && e1 == e2
                && l1 != e1
                && exp_hi.coeffs == exp_lo.coeffs
                && exp_hi.offset > exp_lo.offset
            {
                let step = exp_hi.offset - exp_lo.offset;
                if let (Some(eps_pos_hyp), Some(lam_pos_hyp), Some(lt_hyp)) = (
                    find_var_sign_hyp(hyps, val_vars, e1, true, env),
                    find_var_sign_hyp(hyps, val_vars, l1, true, env),
                    find_var_lt_hyp(hyps, val_vars, l1, e1, env),
                ) {
                    return Some(PowerIndCert {
                        nat_vars: nat_vars.to_vec(),
                        val_vars: val_vars.to_vec(),
                        val_domain,
                        kind: PowerIndKind::MarkovStrictStepDecay {
                            exp: exp_lo,
                            step,
                            lam_var: l1,
                            eps_var: e1,
                            eps_pos_hyp,
                            lam_pos_hyp,
                            lt_hyp,
                        },
                    });
                }
            }
        }
    }

    None
}

/// Checks `SymbolicRatioScaling` (`(C/n)^exp * n^(exp-1) == C^exp / n`) and
/// `SymbolicMonotoneDecay` (`C^exp / n2 < C^exp / n1`).
fn try_symbolic_power_decay(
    nat_vars: &[String],
    val_vars: &[String],
    val_domain: Domain,
    hyps: &[PropExpr],
    body: &PropExpr,
    env: &Env,
) -> Option<PowerIndCert> {
    // Form A: `(C(vars) / n)^exp * n^(exp - 1) == C(vars)^exp / n`
    if let PropExpr::Rel(RelOp::Eq, lhs, rhs) = body {
        let try_sides = |a: &Expr, b: &Expr| -> Option<PowerIndCert> {
            let Expr::Bin(BinOp::Mul, m1, m2) = a else {
                return None;
            };
            let Expr::Bin(BinOp::Div, r_pow, r_n) = b else {
                return None;
            };
            let Expr::Var(n_name) = r_n.as_ref() else {
                return None;
            };
            let n_var = val_vars.iter().position(|v| v == n_name)?;
            let Expr::Bin(BinOp::Pow, rc_e, re_e) = r_pow.as_ref() else {
                return None;
            };
            let base_poly = expr_to_mpoly(rc_e, val_vars, env).ok()?;
            let exp = parse_linear_nat_exp(re_e, nat_vars, env)?;
            if exp.offset < 2 {
                return None;
            }
            let exp_m1 = exp.sub_const(1)?;
            let match_lhs_pair = |ratio_p: &Expr, n_p: &Expr| -> bool {
                if let Expr::Bin(BinOp::Pow, rb, re) = ratio_p {
                    if let Expr::Bin(BinOp::Div, lc_e, ln_e) = rb.as_ref() {
                        return expr_to_mpoly(lc_e, val_vars, env).ok() == Some(base_poly.clone())
                            && matches!(ln_e.as_ref(), Expr::Var(s) if s == n_name)
                            && parse_linear_nat_exp(re, nat_vars, env) == Some(exp.clone())
                            && match_var_pow(n_p, nat_vars, val_vars, env)
                                == Some((n_var, exp_m1.clone()));
                    }
                }
                false
            };
            if !match_lhs_pair(m1, m2) && !match_lhs_pair(m2, m1) {
                return None;
            }
            let n_pos_hyp = find_var_sign_hyp(hyps, val_vars, n_var, true, env)?;
            Some(PowerIndCert {
                nat_vars: nat_vars.to_vec(),
                val_vars: val_vars.to_vec(),
                val_domain,
                kind: PowerIndKind::SymbolicRatioScaling {
                    exp,
                    base_poly,
                    n_var,
                    n_pos_hyp,
                },
            })
        };
        if let Some(c) = try_sides(lhs, rhs).or_else(|| try_sides(rhs, lhs)) {
            return Some(c);
        }
    }

    // Form B: `C(vars)^exp / n2 < C(vars)^exp / n1` (`C(vars) > 0, n1 > 0, n2 > n1`)
    if let PropExpr::Rel(RelOp::Lt | RelOp::Gt, _, _) = body {
        let (lhs, rhs) = match body {
            PropExpr::Rel(RelOp::Lt, l, r) => (l, r),
            PropExpr::Rel(RelOp::Gt, l, r) => (r, l),
            _ => unreachable!(),
        };
        if let (Expr::Bin(BinOp::Div, lp, ln2), Expr::Bin(BinOp::Div, rp, rn1)) = (lhs, rhs) {
            if let (
                Expr::Bin(BinOp::Pow, lc_e, le_e),
                Expr::Bin(BinOp::Pow, rc_e, re_e),
                Expr::Var(n2_s),
                Expr::Var(n1_s),
            ) = (lp.as_ref(), rp.as_ref(), ln2.as_ref(), rn1.as_ref())
            {
                let base_l = expr_to_mpoly(lc_e, val_vars, env).ok()?;
                let base_r = expr_to_mpoly(rc_e, val_vars, env).ok()?;
                let exp_l = parse_linear_nat_exp(le_e, nat_vars, env)?;
                let exp_r = parse_linear_nat_exp(re_e, nat_vars, env)?;
                if base_l == base_r && exp_l == exp_r {
                    let n1_var = val_vars.iter().position(|v| v == n1_s)?;
                    let n2_var = val_vars.iter().position(|v| v == n2_s)?;
                    if n1_var != n2_var {
                        let n1_pos_hyp = find_var_sign_hyp(hyps, val_vars, n1_var, true, env)?;
                        let n2_gt_n1_hyp = find_var_lt_hyp(hyps, val_vars, n1_var, n2_var, env)?;
                        let mut rat_hyps = Vec::with_capacity(hyps.len());
                        for h in hyps {
                            rat_hyps.push(lower_poly_hyp_or_goal(h, val_vars, env).ok()?);
                        }
                        let base_pos_terms =
                            certify_strict_pos_cone_pub(&base_l, &rat_hyps).ok()??;
                        return Some(PowerIndCert {
                            nat_vars: nat_vars.to_vec(),
                            val_vars: val_vars.to_vec(),
                            val_domain,
                            kind: PowerIndKind::SymbolicMonotoneDecay {
                                exp: exp_l,
                                base_poly: base_l,
                                base_pos_terms,
                                n1_var,
                                n2_var,
                                n1_pos_hyp,
                                n2_gt_n1_hyp,
                                rat_hyps,
                            },
                        });
                    }
                }
            }
        }
    }
    None
}

/// Checks `InvolutionSumReversal` (`sum(k, 0, m, F(m - k)) == sum(k, 0, m, F(k))`) and
/// `InvolutionAntisymmZero` (`sum(k, 0, m, G(k)) == 0` where `G(k) + G(m - k) == 0`).
pub fn try_involution_sum(
    nat_vars: &[String],
    val_vars: &[String],
    val_domain: Domain,
    hyps: &[PropExpr],
    body: &PropExpr,
    env: &Env,
) -> Option<PowerIndCert> {
    if !hyps.is_empty() || nat_vars.len() != 1 {
        return None;
    }
    let m_name = &nat_vars[0];
    let PropExpr::Rel(RelOp::Eq, lhs, rhs) = body else {
        return None;
    };

    // Helper: lower a summand over `[val_vars..., sum_var, m_name]` and substitute `sum_var -> m_name - sum_var`.
    let rev_subst = |p: &MPoly, n_val: usize| -> Option<MPoly> {
        let total = n_val + 2;
        let k_idx = n_val;
        let m_idx = n_val + 1;
        let mut imgs = Vec::with_capacity(total);
        for v in 0..n_val {
            imgs.push(MPoly::var(total, v).ok()?);
        }
        let m_minus_k = MPoly::var(total, m_idx).ok()?.sub(&MPoly::var(total, k_idx).ok()?);
        imgs.push(m_minus_k);
        imgs.push(MPoly::var(total, m_idx).ok()?);
        p.substitute(&imgs, total).ok()
    };

    // Form A: `sum(k, 0, m, L(k)) == sum(k, 0, m, R(k))` with `L(k) == R(m - k)`.
    if let (
        Expr::Sum {
            var: v1,
            lo: lo1,
            hi: hi1,
            body: b1,
        },
        Expr::Sum {
            var: v2,
            lo: lo2,
            hi: hi2,
            body: b2,
        },
    ) = (lhs, rhs)
    {
        if v1 == v2
            && eval_expr(lo1, env).and_then(|v| v.as_int()).ok() == Some(BigInt::zero())
            && eval_expr(lo2, env).and_then(|v| v.as_int()).ok() == Some(BigInt::zero())
            && matches!(hi1.as_ref(), Expr::Var(s) if s == m_name)
            && matches!(hi2.as_ref(), Expr::Var(s) if s == m_name)
        {
            let mut all_vars = val_vars.to_vec();
            all_vars.push(v1.clone());
            all_vars.push(m_name.clone());
            let lp = expr_to_mpoly(b1, &all_vars, env).ok()?;
            let rp = expr_to_mpoly(b2, &all_vars, env).ok()?;
            if rev_subst(&rp, val_vars.len())? == lp {
                return Some(PowerIndCert {
                    nat_vars: nat_vars.to_vec(),
                    val_vars: val_vars.to_vec(),
                    val_domain,
                    kind: PowerIndKind::InvolutionSumReversal {
                        sum_var: v1.clone(),
                        m_nat_idx: 0,
                        rhs_body: rp,
                        lhs_body: lp,
                    },
                });
            }
        }
    }

    // Form B: `sum(k, 0, m, G(k)) == 0` (or `0 == sum(...)`) where `G(k) + G(m - k) == 0`.
    let sum_side = if eval_expr(rhs, env).and_then(|v| v.as_rat()).ok() == Some(BigRat::zero()) {
        Some(lhs)
    } else if eval_expr(lhs, env).and_then(|v| v.as_rat()).ok() == Some(BigRat::zero()) {
        Some(rhs)
    } else {
        None
    };
    if let Some(Expr::Sum {
        var: sv,
        lo,
        hi,
        body: sb,
    }) = sum_side
    {
        if eval_expr(lo, env).and_then(|v| v.as_int()).ok() == Some(BigInt::zero())
            && matches!(hi.as_ref(), Expr::Var(s) if s == m_name)
        {
            let mut all_vars = val_vars.to_vec();
            all_vars.push(sv.clone());
            all_vars.push(m_name.clone());
            let gp = expr_to_mpoly(sb, &all_vars, env).ok()?;
            let gp_rev = rev_subst(&gp, val_vars.len())?;
            if gp.add(&gp_rev).is_zero() {
                return Some(PowerIndCert {
                    nat_vars: nat_vars.to_vec(),
                    val_vars: val_vars.to_vec(),
                    val_domain,
                    kind: PowerIndKind::InvolutionAntisymmZero {
                        sum_var: sv.clone(),
                        m_nat_idx: 0,
                        body: gp,
                    },
                });
            }
        }
    }
    None
}

/// Top-level synthesizer for `PowerInduction` (`MultiForall` and `Forall : Nat` power/involution goals).
pub fn prove_or_refute_power_ind(
    nat_vars: &[String],
    val_vars: &[String],
    val_domain: Domain,
    hyps: &[PropExpr],
    body: &PropExpr,
    env: &Env,
    prefer_refute: bool,
) -> Result<PowerIndOutcome, String> {
    let mut all_vars = Vec::with_capacity(nat_vars.len() + val_vars.len());
    all_vars.extend_from_slice(nat_vars);
    all_vars.extend_from_slice(val_vars);

    if prefer_refute {
        if let Some(pt) = find_power_counterexample(nat_vars, val_vars, val_domain, hyps, body, env)
        {
            return Ok(PowerIndOutcome::Counterexample {
                all_vars,
                point: pt,
            });
        }
    }

    if let Some(cert) = try_power_split_young(nat_vars, val_vars, val_domain, hyps, body, env)
        .or_else(|| try_weighted_poly_young(nat_vars, val_vars, val_domain, hyps, body, env))
        .or_else(|| try_loop_error_closure(nat_vars, val_vars, val_domain, hyps, body, env))
        .or_else(|| try_markov_power_dom(nat_vars, val_vars, val_domain, hyps, body, env))
        .or_else(|| try_symbolic_power_decay(nat_vars, val_vars, val_domain, hyps, body, env))
        .or_else(|| try_involution_sum(nat_vars, val_vars, val_domain, hyps, body, env))
    {
        return Ok(PowerIndOutcome::Proved(cert));
    }

    if !prefer_refute {
        if let Some(pt) = find_power_counterexample(nat_vars, val_vars, val_domain, hyps, body, env)
        {
            return Ok(PowerIndOutcome::Counterexample {
                all_vars,
                point: pt,
            });
        }
    }

    Err("power_induction could not synthesize a universal power/involution certificate".to_string())
}
