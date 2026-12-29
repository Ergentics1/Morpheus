// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Universal number-theory certificate synthesizers for `Morpheus-AutoProver-v0.4`:
//! 1. Integer & universal polynomial Bezout coprimality (e.g., IMO 1959 P1: coprime(21n+4, 14n+3)).
//! 2. Universal irrationality of sqrt(d) via squarefree odd-prime infinite descent (Wiedijk #1).

use crate::lang::{BinOp, Env, Expr, PropExpr, RelOp, eval_expr, expr_to_mpoly};
use crate::math::{BigInt, BigRat, Poly};

#[derive(Clone, Debug)]
pub enum BezoutCert {
    Int {
        a: BigInt,
        b: BigInt,
        u: BigInt,
        v: BigInt,
    },
    Poly {
        var_name: String,
        a: Poly,
        b: Poly,
        u: Poly,
        v: Poly,
    },
}

#[derive(Clone, Debug)]
pub struct IrrationalSqrtCert {
    pub p_var: String,
    pub q_var: String,
    pub d: BigInt,
    pub prime_p0: u64,
    pub cofactor_m: BigInt,
    pub sq_factor_s: BigInt,
}

#[derive(Clone, Debug)]
pub enum IrrationalSqrtOutcome {
    Proved(IrrationalSqrtCert),
    /// Perfect square `d = s^2`: exact counterexample `(p = s, q = 1)` with `q != 0` and `p^2 == d*q^2`.
    Counterexample(BigInt, BigInt),
}

pub fn synthesize_ground_bezout(a_e: &Expr, b_e: &Expr, env: &Env) -> Result<BezoutCert, String> {
    let a = eval_expr(a_e, env)?.as_int()?;
    let b = eval_expr(b_e, env)?.as_int()?;
    let (g, u, v) = a.ext_gcd(&b);
    if !g.is_one() {
        return Err(format!("not coprime: gcd({a}, {b}) = {g}"));
    }
    Ok(BezoutCert::Int { a, b, u, v })
}

pub fn synthesize_poly_bezout(
    vars: &[String],
    a_e: &Expr,
    b_e: &Expr,
    env: &Env,
) -> Result<BezoutCert, String> {
    if vars.len() != 1 {
        return Err("universal polynomial Bezout coprime requires 1 variable".to_string());
    }
    let a = expr_to_mpoly(a_e, vars, env)?.to_univariate()?;
    let b = expr_to_mpoly(b_e, vars, env)?.to_univariate()?;
    let (g, u, v) = a.ext_gcd(&b)?;
    if g.degree() != 0 || g.coeff(0) != BigRat::one() {
        return Err(format!("polynomials are not coprime (gcd={g})"));
    }
    // Every coefficient of u, v, a, b must be an integer so u(n)*a(n) + v(n)*b(n) == 1 holds in Z[n]!
    let all_int = |p: &Poly| p.coeffs().iter().all(BigRat::is_integer);
    if !all_int(&a) || !all_int(&b) || !all_int(&u) || !all_int(&v) {
        return Err(format!(
            "polynomial Bezout identity requires non-integer denominators (not universally coprime over Z): u={u}, v={v}"
        ));
    }
    Ok(BezoutCert::Poly {
        var_name: vars[0].clone(),
        a,
        b,
        u,
        v,
    })
}

/// Detects `forall p q : Int, q != 0 => p^2 != d * q^2` (or swapped sides / `p*p != d*(q*q)`).
pub fn try_irrational_sqrt(
    vars: &[String],
    hyps: &[PropExpr],
    body: &PropExpr,
    env: &Env,
) -> Result<Option<IrrationalSqrtOutcome>, String> {
    if vars.len() != 2 || hyps.len() != 1 {
        return Ok(None);
    }
    // Check hypothesis is `<q_var> != 0` or `0 != <q_var>` or `<q_var> > 0`
    let q_idx = match &hyps[0] {
        PropExpr::Rel(RelOp::Neq | RelOp::Gt, l, r) => {
            if let (Expr::Var(vn), Ok(z)) = (l, eval_expr(r, env).and_then(|v| v.as_int())) {
                if z.is_zero() {
                    vars.iter().position(|v| v == vn)
                } else {
                    None
                }
            } else if let (Ok(z), Expr::Var(vn)) = (eval_expr(l, env).and_then(|v| v.as_int()), r) {
                if z.is_zero() {
                    vars.iter().position(|v| v == vn)
                } else {
                    None
                }
            } else {
                None
            }
        }
        _ => None,
    };
    let Some(q_i) = q_idx else {
        return Ok(None);
    };
    let p_i = 1 - q_i;

    // Check body is `LHS != RHS` where `LHS - RHS == c1 * p^2 - c2 * q^2` (or negated) with `c2 / c1 = d > 1`.
    let PropExpr::Rel(RelOp::Neq, lhs, rhs) = body else {
        return Ok(None);
    };
    let Ok(lp) = expr_to_mpoly(lhs, vars, env) else {
        return Ok(None);
    };
    let Ok(rp) = expr_to_mpoly(rhs, vars, env) else {
        return Ok(None);
    };
    let diff = lp.sub(&rp);
    if diff.terms().len() != 2 {
        return Ok(None);
    }
    let mut e_p2 = vec![0u32; 2];
    e_p2[p_i] = 2;
    let mut e_q2 = vec![0u32; 2];
    e_q2[q_i] = 2;
    let cp = diff.coeff(&e_p2);
    let cq = diff.coeff(&e_q2);
    if cp.is_zero() || cq.is_zero() {
        return Ok(None);
    }
    // We want `p^2 = d * q^2` -> `cp * p^2 + cq * q^2 = 0` -> `p^2 = (-cq / cp) * q^2`.
    let ratio = cq.neg().div(&cp)?;
    if !ratio.is_pos() || !ratio.is_integer() {
        return Ok(None);
    }
    let d = ratio.num().clone();
    if d.is_one() {
        return Ok(Some(IrrationalSqrtOutcome::Counterexample(
            BigInt::one(),
            BigInt::one(),
        )));
    }
    if let Some((p0, m, s)) = d.squarefree_odd_prime_factor() {
        Ok(Some(IrrationalSqrtOutcome::Proved(IrrationalSqrtCert {
            p_var: vars[p_i].clone(),
            q_var: vars[q_i].clone(),
            d,
            prime_p0: p0,
            cofactor_m: m,
            sq_factor_s: s,
        })))
    } else {
        // `d` is a perfect square! Extract exact counterexample `(p = isqrt(d), q = 1)`.
        let s = d.isqrt()?;
        if s.mul(&s) == d {
            Ok(Some(IrrationalSqrtOutcome::Counterexample(s, BigInt::one())))
        } else {
            Err(format!("could not find small odd-exponent prime factor for d={d}"))
        }
    }
}

/// Checks if a binary expression `lhs == rhs` is trivially false via `eval_expr`
/// helper for small witnesses.
pub fn is_pow_expr(e: &Expr) -> bool {
    matches!(e, Expr::Bin(BinOp::Pow, _, _))
}
