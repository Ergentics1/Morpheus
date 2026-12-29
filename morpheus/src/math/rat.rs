// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Exact canonical reduced rationals Q = BigInt / BigInt (den > 0, gcd(|num|, den) = 1).

use super::bigint::BigInt;
use std::cmp::Ordering;
use std::fmt;

#[derive(Clone, Eq, PartialEq, Hash)]
pub struct BigRat {
    num: BigInt,
    den: BigInt,
}

impl BigRat {
    pub fn zero() -> Self {
        Self {
            num: BigInt::zero(),
            den: BigInt::one(),
        }
    }

    pub fn one() -> Self {
        Self {
            num: BigInt::one(),
            den: BigInt::one(),
        }
    }

    pub fn from_int(n: BigInt) -> Self {
        Self {
            num: n,
            den: BigInt::one(),
        }
    }

    pub fn from_i64(n: i64) -> Self {
        Self::from_int(BigInt::from_i64(n))
    }

    pub fn new(mut num: BigInt, mut den: BigInt) -> Result<Self, String> {
        if den.is_zero() {
            return Err("rational division by zero".to_string());
        }
        if num.is_zero() {
            return Ok(Self::zero());
        }
        if den.is_neg() {
            num = num.neg();
            den = den.neg();
        }
        let g = num.gcd(&den);
        if !g.is_one() {
            num = num.div_exact(&g)?;
            den = den.div_exact(&g)?;
        }
        Ok(Self { num, den })
    }

    pub fn num(&self) -> &BigInt {
        &self.num
    }

    pub fn den(&self) -> &BigInt {
        &self.den
    }

    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    pub fn is_pos(&self) -> bool {
        self.num.is_pos()
    }

    pub fn is_neg(&self) -> bool {
        self.num.is_neg()
    }

    pub fn is_integer(&self) -> bool {
        self.den.is_one()
    }

    pub fn signum(&self) -> i32 {
        self.num.signum()
    }

    pub fn neg(&self) -> Self {
        Self {
            num: self.num.neg(),
            den: self.den.clone(),
        }
    }

    pub fn abs(&self) -> Self {
        Self {
            num: self.num.abs(),
            den: self.den.clone(),
        }
    }

    pub fn add(&self, rhs: &Self) -> Self {
        let num = self.num.mul(&rhs.den).add(&rhs.num.mul(&self.den));
        let den = self.den.mul(&rhs.den);
        // den > 0 guaranteed because both self.den and rhs.den > 0.
        Self::new(num, den).unwrap_or_else(|_| Self::zero())
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        self.add(&rhs.neg())
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        let num = self.num.mul(&rhs.num);
        let den = self.den.mul(&rhs.den);
        Self::new(num, den).unwrap_or_else(|_| Self::zero())
    }

    pub fn div(&self, rhs: &Self) -> Result<Self, String> {
        if rhs.is_zero() {
            return Err("rational division by zero".to_string());
        }
        Self::new(self.num.mul(&rhs.den), self.den.mul(&rhs.num))
    }

    pub fn inv(&self) -> Result<Self, String> {
        Self::one().div(self)
    }

    pub fn pow_u32(&self, exp: u32) -> Self {
        Self {
            num: self.num.pow_u32(exp),
            den: self.den.pow_u32(exp),
        }
    }

    pub fn pow_i32(&self, exp: i32) -> Result<Self, String> {
        if exp >= 0 {
            Ok(self.pow_u32(exp as u32))
        } else {
            let inv = self.inv()?;
            Ok(inv.pow_u32(exp.unsigned_abs()))
        }
    }

    /// Approximate conversion to f64 strictly for untrusted search heuristics (never in kernel).
    pub fn to_f64_approx(&self) -> f64 {
        let n = self.num.to_f64_approx();
        let d = self.den.to_f64_approx();
        if d == 0.0 { 0.0 } else { n / d }
    }

    /// Continued-fraction best rational approximation with denominator <= max_den.
    /// Used strictly by untrusted SOS rounding before exact kernel verification.
    pub fn from_f64_cf(val: f64, max_den: i64) -> Self {
        if !val.is_finite() || val.abs() < 1e-12 {
            return Self::zero();
        }
        let neg = val < 0.0;
        let x0 = val.abs();
        let mut x = x0;
        let mut p0: i128 = 0;
        let mut q0: i128 = 1;
        let mut p1: i128 = 1;
        let mut q1: i128 = 0;
        let lim = i128::from(max_den.max(1));
        for _ in 0..32 {
            let a_f = x.floor();
            if !a_f.is_finite() || a_f > 1e15 {
                break;
            }
            let a = a_f as i128;
            let p2 = a.saturating_mul(p1).saturating_add(p0);
            let q2 = a.saturating_mul(q1).saturating_add(q0);
            if q2 > lim || q2 <= 0 {
                // Semiconvergent check
                let k = (lim - q0) / q1.max(1);
                if k > 0 {
                    let ps = k.saturating_mul(p1).saturating_add(p0);
                    let qs = k.saturating_mul(q1).saturating_add(q0);
                    if qs > 0 && ((ps as f64 / qs as f64) - x0).abs() < ((p1 as f64 / q1.max(1) as f64) - x0).abs() {
                        p1 = ps;
                        q1 = qs;
                    }
                }
                break;
            }
            p0 = p1;
            q0 = q1;
            p1 = p2;
            q1 = q2;
            let frac = x - a_f;
            if frac < 1e-12 {
                break;
            }
            x = 1.0 / frac;
        }
        let signed_p = if neg { -p1 } else { p1 };
        let num = BigInt::parse_dec(&signed_p.to_string()).unwrap_or_else(|_| BigInt::zero());
        let den = BigInt::parse_dec(&q1.max(1).to_string()).unwrap_or_else(|_| BigInt::one());
        Self::new(num, den).unwrap_or_else(|_| Self::zero())
    }
}

impl Ord for BigRat {
    fn cmp(&self, other: &Self) -> Ordering {
        let lhs = self.num.mul(&other.den);
        let rhs = other.num.mul(&self.den);
        lhs.cmp(&rhs)
    }
}

impl PartialOrd for BigRat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for BigRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den.is_one() {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

impl fmt::Debug for BigRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}
