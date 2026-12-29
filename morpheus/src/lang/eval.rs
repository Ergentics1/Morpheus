// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Deterministic exact evaluator for .mph expressions and native mathematical primitives.

use super::ast::{BinOp, Expr};
use crate::math::{BigInt, BigRat, Interval, Poly, RatMatrix};
use std::collections::BTreeMap;
use std::fmt;

#[derive(Clone, Eq, PartialEq)]
pub enum Value {
    Int(BigInt),
    Rat(BigRat),
    Poly(Poly),
    Mat(RatMatrix),
    Iv(Interval),
}

impl Value {
    pub fn as_int(&self) -> Result<BigInt, String> {
        match self {
            Self::Int(n) => Ok(n.clone()),
            Self::Rat(r) if r.is_integer() => Ok(r.num().clone()),
            other => Err(format!("expected Int, found {other}")),
        }
    }

    pub fn as_rat(&self) -> Result<BigRat, String> {
        match self {
            Self::Int(n) => Ok(BigRat::from_int(n.clone())),
            Self::Rat(r) => Ok(r.clone()),
            other => Err(format!("expected Rat, found {other}")),
        }
    }

    pub fn as_poly(&self) -> Result<Poly, String> {
        match self {
            Self::Poly(p) => Ok(p.clone()),
            other => Err(format!("expected Poly, found {other}")),
        }
    }

    pub fn as_mat(&self) -> Result<RatMatrix, String> {
        match self {
            Self::Mat(m) => Ok(m.clone()),
            other => Err(format!("expected Mat, found {other}")),
        }
    }

    pub fn as_iv(&self) -> Result<Interval, String> {
        match self {
            Self::Iv(iv) => Ok(iv.clone()),
            Self::Int(n) => Ok(Interval::point(BigRat::from_int(n.clone()))),
            Self::Rat(r) => Ok(Interval::point(r.clone())),
            other => Err(format!("expected Interval or Rat, found {other}")),
        }
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Int(n) => write!(f, "{n}"),
            Self::Rat(r) => write!(f, "{r}"),
            Self::Poly(p) => write!(f, "{p}"),
            Self::Mat(m) => write!(f, "{m}"),
            Self::Iv(iv) => write!(f, "{iv}"),
        }
    }
}

impl fmt::Debug for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

#[derive(Clone, Default)]
pub struct Env {
    bindings: BTreeMap<String, Value>,
}

impl Env {
    pub fn new() -> Self {
        Self {
            bindings: BTreeMap::new(),
        }
    }

    pub fn insert_immutable(&mut self, name: String, val: Value) -> Result<(), String> {
        if self.bindings.contains_key(&name) {
            return Err(format!("immutable definition '{name}' cannot be shadowed"));
        }
        self.bindings.insert(name, val);
        Ok(())
    }

    pub fn with_local(&self, name: &str, val: Value) -> Self {
        let mut cloned = self.clone();
        cloned.bindings.insert(name.to_string(), val);
        cloned
    }

    pub fn get(&self, name: &str) -> Option<&Value> {
        self.bindings.get(name)
    }
}

pub fn eval_expr(expr: &Expr, env: &Env) -> Result<Value, String> {
    match expr {
        Expr::IntLit(n) => Ok(Value::Int(n.clone())),
        Expr::Var(name) => env
            .get(name)
            .cloned()
            .ok_or_else(|| format!("unbound identifier '{name}'")),
        Expr::Neg(inner) => match eval_expr(inner, env)? {
            Value::Int(n) => Ok(Value::Int(n.neg())),
            Value::Rat(r) => Ok(Value::Rat(r.neg())),
            Value::Poly(p) => Ok(Value::Poly(p.neg())),
            Value::Iv(iv) => Ok(Value::Iv(iv.neg())),
            other => Err(format!("cannot negate {other}")),
        },
        Expr::Abs(inner) => match eval_expr(inner, env)? {
            Value::Int(n) => Ok(Value::Int(n.abs())),
            Value::Rat(r) => Ok(Value::Rat(r.abs())),
            other => Err(format!("abs requires Int or Rat, found {other}")),
        },
        Expr::PolyLit(items) => {
            let mut coeffs = Vec::with_capacity(items.len());
            for item in items {
                coeffs.push(eval_expr(item, env)?.as_rat()?);
            }
            Ok(Value::Poly(Poly::from_coeffs(coeffs)))
        }
        Expr::MatLit(rows) => {
            let mut out = Vec::with_capacity(rows.len());
            for row in rows {
                let mut rvals = Vec::with_capacity(row.len());
                for cell in row {
                    rvals.push(eval_expr(cell, env)?.as_rat()?);
                }
                out.push(rvals);
            }
            Ok(Value::Mat(RatMatrix::from_rows(out)?))
        }
        Expr::Bin(op, lhs, rhs) => eval_bin(*op, lhs, rhs, env),
        Expr::Call(name, args) => eval_call(name, args, env),
        Expr::Sum { var, lo, hi, body } => {
            let lo_v = eval_expr(lo, env)?
                .as_int()?
                .to_i64()
                .ok_or_else(|| "sum lower bound out of i64 range".to_string())?;
            let hi_v = eval_expr(hi, env)?
                .as_int()?
                .to_i64()
                .ok_or_else(|| "sum upper bound out of i64 range".to_string())?;
            if hi_v < lo_v {
                return Ok(Value::Int(BigInt::zero()));
            }
            if hi_v - lo_v > 100_000 {
                return Err("ground sum range capped at 100000 terms".to_string());
            }
            let mut acc_int = Some(BigInt::zero());
            let mut acc_rat = BigRat::zero();
            for k in lo_v..=hi_v {
                let local = env.with_local(var, Value::Int(BigInt::from_i64(k)));
                let v = eval_expr(body, &local)?;
                match (&mut acc_int, v) {
                    (Some(ai), Value::Int(n)) => {
                        *ai = ai.add(&n);
                        acc_rat = acc_rat.add(&BigRat::from_int(n));
                    }
                    (_, other) => {
                        acc_int = None;
                        acc_rat = acc_rat.add(&other.as_rat()?);
                    }
                }
            }
            if let Some(ai) = acc_int {
                Ok(Value::Int(ai))
            } else {
                Ok(Value::Rat(acc_rat))
            }
        }
    }
}

/// Lowers an AST expression over bound symbolic variables `vars` (plus ground `env` definitions)
/// into an exact canonical `MPoly` in `Q[vars[0], ..., vars[k-1]]`.
pub fn expr_to_mpoly(expr: &Expr, vars: &[String], env: &Env) -> Result<crate::math::MPoly, String> {
    use crate::math::MPoly;
    let n = vars.len();
    match expr {
        Expr::IntLit(k) => Ok(MPoly::constant(n, BigRat::from_int(k.clone()))),
        Expr::Var(name) => {
            if let Some(idx) = vars.iter().position(|v| v == name) {
                MPoly::var(n, idx)
            } else if let Some(val) = env.get(name) {
                Ok(MPoly::constant(n, val.as_rat()?))
            } else {
                Err(format!("unbound symbolic identifier '{name}'"))
            }
        }
        Expr::Neg(inner) => Ok(expr_to_mpoly(inner, vars, env)?.neg()),
        Expr::Bin(op, lhs, rhs) => {
            let l = expr_to_mpoly(lhs, vars, env)?;
            let r = expr_to_mpoly(rhs, vars, env)?;
            match op {
                BinOp::Add => Ok(l.add(&r)),
                BinOp::Sub => Ok(l.sub(&r)),
                BinOp::Mul => Ok(l.mul(&r)),
                BinOp::Div => {
                    if !r.is_constant() {
                        return Err("non-constant polynomial division unsupported in MPoly".to_string());
                    }
                    let inv = r.const_term().inv()?;
                    Ok(l.scale(&inv))
                }
                BinOp::Pow => {
                    if !r.is_constant() {
                        return Err("non-constant exponent unsupported in MPoly".to_string());
                    }
                    let c = r.const_term();
                    if !c.is_integer() || c.is_neg() {
                        return Err("MPoly exponent must be non-negative integer".to_string());
                    }
                    let e = c
                        .num()
                        .to_usize()
                        .and_then(|u| u32::try_from(u).ok())
                        .ok_or_else(|| "MPoly exponent overflow".to_string())?;
                    if l.is_constant() {
                        if e > 256 {
                            return Err("MPoly constant exponent capped at 256".to_string());
                        }
                        return Ok(MPoly::constant(vars.len(), l.const_term().pow_u32(e)));
                    }
                    if e > 16 {
                        return Err("MPoly exponent capped at 16".to_string());
                    }
                    Ok(l.pow_u32(e))
                }
                BinOp::Mod => Err("modulo (%) unsupported in MPoly".to_string()),
            }
        }
        _ => Err("expression cannot be lowered to MPoly".to_string()),
    }
}

fn eval_bin(op: BinOp, lhs: &Expr, rhs: &Expr, env: &Env) -> Result<Value, String> {
    let lv = eval_expr(lhs, env)?;
    let rv = eval_expr(rhs, env)?;

    if matches!(lv, Value::Iv(_)) || matches!(rv, Value::Iv(_)) {
        let a = lv.as_iv()?;
        let b = rv.as_iv()?;
        return match op {
            BinOp::Add => Ok(Value::Iv(a.add(&b))),
            BinOp::Sub => Ok(Value::Iv(a.sub(&b))),
            BinOp::Mul => Ok(Value::Iv(a.mul(&b))),
            BinOp::Div => Ok(Value::Iv(a.div(&b)?)),
            _ => Err(format!("operator {op:?} unsupported on Interval")),
        };
    }

    if matches!(lv, Value::Poly(_)) || matches!(rv, Value::Poly(_)) {
        return match (op, lv, rv) {
            (BinOp::Add, Value::Poly(a), Value::Poly(b)) => Ok(Value::Poly(a.add(&b))),
            (BinOp::Sub, Value::Poly(a), Value::Poly(b)) => Ok(Value::Poly(a.sub(&b))),
            (BinOp::Mul, Value::Poly(a), Value::Poly(b)) => Ok(Value::Poly(a.mul(&b))),
            (BinOp::Mul, Value::Poly(a), s) | (BinOp::Mul, s, Value::Poly(a)) => {
                Ok(Value::Poly(a.scale(&s.as_rat()?)))
            }
            (BinOp::Pow, Value::Poly(a), exp_val) => {
                let e = exp_val
                    .as_int()?
                    .to_usize()
                    .and_then(|u| u32::try_from(u).ok())
                    .ok_or_else(|| "polynomial exponent must be small non-negative integer".to_string())?;
                if e > 64 {
                    return Err("polynomial exponent capped at 64".to_string());
                }
                Ok(Value::Poly(a.pow_u32(e)))
            }
            _ => Err(format!("operator {op:?} unsupported on Poly")),
        };
    }

    match (op, lv, rv) {
        (BinOp::Add, Value::Int(a), Value::Int(b)) => Ok(Value::Int(a.add(&b))),
        (BinOp::Sub, Value::Int(a), Value::Int(b)) => Ok(Value::Int(a.sub(&b))),
        (BinOp::Mul, Value::Int(a), Value::Int(b)) => Ok(Value::Int(a.mul(&b))),
        (BinOp::Mod, Value::Int(a), Value::Int(b)) => Ok(Value::Int(a.rem_euclid(&b)?)),
        (BinOp::Pow, Value::Int(a), Value::Int(b)) => {
            if !b.is_neg() {
                let e = b
                    .to_usize()
                    .and_then(|u| u32::try_from(u).ok())
                    .ok_or_else(|| "exponent overflow".to_string())?;
                if e > 2048 {
                    return Err("integer exponent capped at 2048".to_string());
                }
                Ok(Value::Int(a.pow_u32(e)))
            } else {
                let e = b
                    .to_i64()
                    .and_then(|v| i32::try_from(v).ok())
                    .ok_or_else(|| "negative exponent out of range".to_string())?;
                if e < -2048 {
                    return Err("negative exponent capped at -2048".to_string());
                }
                Ok(Value::Rat(BigRat::from_int(a).pow_i32(e)?))
            }
        }
        (BinOp::Add, a, b) => Ok(Value::Rat(a.as_rat()?.add(&b.as_rat()?))),
        (BinOp::Sub, a, b) => Ok(Value::Rat(a.as_rat()?.sub(&b.as_rat()?))),
        (BinOp::Mul, a, b) => Ok(Value::Rat(a.as_rat()?.mul(&b.as_rat()?))),
        (BinOp::Div, a, b) => Ok(Value::Rat(a.as_rat()?.div(&b.as_rat()?)?)),
        (BinOp::Pow, a, b) => {
            let e = b
                .as_int()?
                .to_i64()
                .and_then(|v| i32::try_from(v).ok())
                .ok_or_else(|| "rational exponent out of range".to_string())?;
            if !(-512..=512).contains(&e) {
                return Err("rational exponent capped at [-512, 512]".to_string());
            }
            Ok(Value::Rat(a.as_rat()?.pow_i32(e)?))
        }
        (BinOp::Mod, _, _) => Err("modulo (%) requires integer operands".to_string()),
    }
}

fn eval_call(name: &str, args: &[Expr], env: &Env) -> Result<Value, String> {
    let mut vals = Vec::with_capacity(args.len());
    for a in args {
        vals.push(eval_expr(a, env)?);
    }
    match name {
        "abs" => {
            if vals.len() != 1 {
                return Err("abs expects 1 argument".to_string());
            }
            match &vals[0] {
                Value::Int(n) => Ok(Value::Int(n.abs())),
                Value::Rat(r) => Ok(Value::Rat(r.abs())),
                other => Err(format!("abs expects Int or Rat, found {other}")),
            }
        }
        "gcd" => {
            if vals.len() != 2 {
                return Err("gcd expects 2 integer arguments".to_string());
            }
            Ok(Value::Int(vals[0].as_int()?.gcd(&vals[1].as_int()?)))
        }
        "isqrt" => {
            if vals.len() != 1 {
                return Err("isqrt expects 1 integer argument".to_string());
            }
            Ok(Value::Int(vals[0].as_int()?.isqrt()?))
        }
        "iv" => {
            if vals.len() != 2 {
                return Err("iv expects 2 rational arguments (lo, hi)".to_string());
            }
            Ok(Value::Iv(Interval::new(
                vals[0].as_rat()?,
                vals[1].as_rat()?,
            )?))
        }
        "sqrt_iv" => {
            if vals.len() != 2 {
                return Err("sqrt_iv expects 2 arguments (x, iters)".to_string());
            }
            let x = vals[0].as_rat()?;
            let iters = vals[1]
                .as_int()?
                .to_usize()
                .ok_or_else(|| "sqrt_iv iters must be non-negative integer".to_string())?;
            Ok(Value::Iv(Interval::sqrt_bounds(&x, iters)?))
        }
        "pi_iv" => {
            if vals.len() != 1 {
                return Err("pi_iv expects 1 argument (iters)".to_string());
            }
            let iters = vals[0]
                .as_int()?
                .to_usize()
                .ok_or_else(|| "pi_iv iters must be non-negative integer".to_string())?;
            Ok(Value::Iv(Interval::pi_bounds(iters)?))
        }
        "exp_iv" => {
            if vals.len() != 2 {
                return Err("exp_iv expects 2 arguments (x, iters)".to_string());
            }
            let x = vals[0].as_rat()?;
            let iters = vals[1]
                .as_int()?
                .to_usize()
                .ok_or_else(|| "exp_iv iters must be non-negative integer".to_string())?;
            Ok(Value::Iv(Interval::exp_bounds(&x, iters)?))
        }
        "lo" => {
            if vals.len() != 1 {
                return Err("lo expects 1 interval argument".to_string());
            }
            Ok(Value::Rat(vals[0].as_iv()?.lo().clone()))
        }
        "hi" => {
            if vals.len() != 1 {
                return Err("hi expects 1 interval argument".to_string());
            }
            Ok(Value::Rat(vals[0].as_iv()?.hi().clone()))
        }
        "width" => {
            if vals.len() != 1 {
                return Err("width expects 1 interval argument".to_string());
            }
            Ok(Value::Rat(vals[0].as_iv()?.width()))
        }
        "det" => {
            if vals.len() != 1 {
                return Err("det expects 1 matrix argument".to_string());
            }
            Ok(Value::Rat(vals[0].as_mat()?.bareiss_det()?))
        }
        "trace" => {
            if vals.len() != 1 {
                return Err("trace expects 1 matrix argument".to_string());
            }
            Ok(Value::Rat(vals[0].as_mat()?.trace()?))
        }
        "hermite" => {
            if vals.len() != 1 {
                return Err("hermite expects 1 polynomial argument".to_string());
            }
            Ok(Value::Mat(
                RatMatrix::hermite_certificate(&vals[0].as_poly()?)?.hermite,
            ))
        }
        "deriv" => {
            if vals.len() != 1 {
                return Err("deriv expects 1 polynomial argument".to_string());
            }
            Ok(Value::Poly(vals[0].as_poly()?.deriv()))
        }
        "poly_gcd" => {
            if vals.len() != 2 {
                return Err("poly_gcd expects 2 polynomial arguments".to_string());
            }
            Ok(Value::Poly(vals[0].as_poly()?.gcd(&vals[1].as_poly()?)?))
        }
        "poly_eval" => {
            if vals.len() != 2 {
                return Err("poly_eval expects 2 arguments (poly, x)".to_string());
            }
            Ok(Value::Rat(vals[0].as_poly()?.eval(&vals[1].as_rat()?)))
        }
        "poly_deg" => {
            if vals.len() != 1 {
                return Err("poly_deg expects 1 polynomial argument".to_string());
            }
            Ok(Value::Int(BigInt::from_u64(
                vals[0].as_poly()?.degree() as u64
            )))
        }
        "sturm_count" => {
            if vals.len() != 3 {
                return Err("sturm_count expects 3 arguments (poly, a, b)".to_string());
            }
            let cert = vals[0]
                .as_poly()?
                .sturm_count_interval(&vals[1].as_rat()?, &vals[2].as_rat()?)?;
            Ok(Value::Int(BigInt::from_u64(cert.count as u64)))
        }
        "sturm_total_real" => {
            if vals.len() != 1 {
                return Err("sturm_total_real expects 1 polynomial argument".to_string());
            }
            let cert = vals[0].as_poly()?.sturm_total_real()?;
            Ok(Value::Int(BigInt::from_u64(cert.count as u64)))
        }
        other => Err(format!("unknown native primitive '{other}'")),
    }
}
