// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Certified exact rational interval arithmetic [lo, hi] subset of Q (zero IEEE-754 floats).

use super::bigint::BigInt;
use super::rat::BigRat;
use std::fmt;

#[derive(Clone, Eq, PartialEq, Hash)]
pub struct Interval {
    lo: BigRat,
    hi: BigRat,
    sqrt_witness: Option<BigRat>,
}

impl Interval {
    pub fn new(lo: BigRat, hi: BigRat) -> Result<Self, String> {
        if lo > hi {
            return Err(format!("inverted interval [{lo}, {hi}]"));
        }
        Ok(Self {
            lo,
            hi,
            sqrt_witness: None,
        })
    }

    pub fn point(x: BigRat) -> Self {
        Self {
            lo: x.clone(),
            hi: x,
            sqrt_witness: None,
        }
    }

    pub fn lo(&self) -> &BigRat {
        &self.lo
    }

    pub fn hi(&self) -> &BigRat {
        &self.hi
    }

    pub fn width(&self) -> BigRat {
        self.hi.sub(&self.lo)
    }

    pub fn sqrt_witness(&self) -> Option<&BigRat> {
        self.sqrt_witness.as_ref()
    }

    pub fn contains(&self, x: &BigRat) -> bool {
        &self.lo <= x && x <= &self.hi
    }

    pub fn add(&self, rhs: &Self) -> Self {
        Self {
            lo: self.lo.add(&rhs.lo),
            hi: self.hi.add(&rhs.hi),
            sqrt_witness: None,
        }
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        Self {
            lo: self.lo.sub(&rhs.hi),
            hi: self.hi.sub(&rhs.lo),
            sqrt_witness: None,
        }
    }

    pub fn neg(&self) -> Self {
        Self {
            lo: self.hi.neg(),
            hi: self.lo.neg(),
            sqrt_witness: None,
        }
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        let p1 = self.lo.mul(&rhs.lo);
        let p2 = self.lo.mul(&rhs.hi);
        let p3 = self.hi.mul(&rhs.lo);
        let p4 = self.hi.mul(&rhs.hi);
        let lo = p1.clone().min(p2.clone()).min(p3.clone()).min(p4.clone());
        let hi = p1.max(p2).max(p3).max(p4);
        Self {
            lo,
            hi,
            sqrt_witness: None,
        }
    }

    pub fn div(&self, rhs: &Self) -> Result<Self, String> {
        if !rhs.lo.is_pos() && !rhs.hi.is_neg() {
            return Err("interval division straddles zero".to_string());
        }
        let inv_rhs = Self {
            lo: rhs.hi.inv()?,
            hi: rhs.lo.inv()?,
            sqrt_witness: None,
        };
        Ok(self.mul(&inv_rhs))
    }

    /// Exact certified rational Newton/Heron bracket [lo, hi] enclosing sqrt(x)
    /// with kernel-checked invariant lo >= 0, lo^2 <= x <= hi^2.
    pub fn sqrt_bounds(x: &BigRat, iters: usize) -> Result<Self, String> {
        if x.is_neg() {
            return Err("sqrt_iv requires non-negative rational input".to_string());
        }
        if iters > 14 {
            return Err("sqrt_iv iterations capped at 14 to bound bit-length".to_string());
        }
        if x.is_zero() {
            return Ok(Self {
                lo: BigRat::zero(),
                hi: BigRat::zero(),
                sqrt_witness: Some(BigRat::zero()),
            });
        }
        let p_root = x.num().isqrt()?;
        let q_root = x.den().isqrt()?;
        let q_safe = if q_root.is_zero() {
            BigInt::one()
        } else {
            q_root
        };
        let mut u = BigRat::new(p_root.add(&BigInt::one()), q_safe)?;
        if u.mul(&u) < *x {
            u = x.add(&BigRat::one());
        }
        let half = BigRat::new(BigInt::one(), BigInt::from_i64(2))?;
        for _ in 0..iters {
            let x_over_u = x.div(&u)?;
            u = u.add(&x_over_u).mul(&half);
        }
        let l = x.div(&u)?;
        let lo = if l <= u { l } else { u.clone() };
        let hi = if lo == u { x.div(&u)? } else { u };
        if lo.is_neg() || lo.mul(&lo) > *x || hi.mul(&hi) < *x {
            return Err("internal error: sqrt_bounds failed exact certificate check".to_string());
        }
        Ok(Self {
            lo,
            hi,
            sqrt_witness: Some(x.clone()),
        })
    }

    /// Exact alternating-series bounds `[lo, hi]` enclosing `arctan(1 / m)` for integer `m >= 2`.
    fn arctan_inv_int_bounds(m: i64, pairs: usize) -> Result<(BigRat, BigRat), String> {
        if m < 2 || pairs == 0 || pairs > 10 {
            return Err("arctan_inv_int_bounds requires m >= 2 and 1 <= pairs <= 10".to_string());
        }
        let m_big = BigInt::from_i64(m);
        let m_sq = m_big.mul(&m_big);
        let mut pow_m = m_big;
        let mut acc = BigRat::zero();
        // Sum 2 * pairs terms: j = 0 .. 2*pairs - 1 (ends on negative term j = 2*pairs - 1 -> strict lower bound).
        for j in 0..(2 * pairs) {
            let denom = BigInt::from_u64((2 * j + 1) as u64).mul(&pow_m);
            let term = BigRat::new(BigInt::one(), denom)?;
            if j % 2 == 0 {
                acc = acc.add(&term);
            } else {
                acc = acc.sub(&term);
            }
            pow_m = pow_m.mul(&m_sq);
        }
        let lo = acc;
        let next_denom = BigInt::from_u64((4 * pairs + 1) as u64).mul(&pow_m);
        let next_term = BigRat::new(BigInt::one(), next_denom)?;
        let hi = lo.add(&next_term);
        if lo.is_neg() || lo > hi {
            return Err("internal error: arctan_inv_int_bounds monotonicity failed".to_string());
        }
        Ok((lo, hi))
    }

    /// Certified zero-float outward rational bracket `[lo, hi]` enclosing `pi`
    /// via Machin's identity `pi = 16 * arctan(1/5) - 4 * arctan(1/239)`.
    pub fn pi_bounds(iters: usize) -> Result<Self, String> {
        if iters == 0 || iters > 10 {
            return Err("pi_iv iterations must satisfy 1 <= iters <= 10".to_string());
        }
        let (l5, u5) = Self::arctan_inv_int_bounds(5, iters)?;
        let (l239, u239) = Self::arctan_inv_int_bounds(239, iters)?;
        let c16 = BigRat::from_i64(16);
        let c4 = BigRat::from_i64(4);
        let lo = c16.mul(&l5).sub(&c4.mul(&u239));
        let hi = c16.mul(&u5).sub(&c4.mul(&l239));
        let three = BigRat::from_i64(3);
        let four = BigRat::from_i64(4);
        if lo <= three || lo > hi || hi >= four {
            return Err("internal error: pi_bounds failed sanity enclosure (3, 4)".to_string());
        }
        Ok(Self {
            lo,
            hi,
            sqrt_witness: None,
        })
    }

    /// Certified zero-float outward rational bracket `[lo, hi]` enclosing `exp(x)` for `|x| <= 4`
    /// using strictly positive Taylor partial sums + geometric majorant tail (and exact inversion for `x < 0`).
    pub fn exp_bounds(x: &BigRat, iters: usize) -> Result<Self, String> {
        if iters == 0 || iters > 14 {
            return Err("exp_iv iterations must satisfy 1 <= iters <= 14".to_string());
        }
        let four = BigRat::from_i64(4);
        if x.abs() > four {
            return Err("exp_iv domain requires |x| <= 4".to_string());
        }
        if x.is_zero() {
            return Ok(Self::point(BigRat::one()));
        }
        if x.is_neg() {
            let pos = Self::exp_bounds(&x.neg(), iters)?;
            return Ok(Self {
                lo: pos.hi.inv()?,
                hi: pos.lo.inv()?,
                sqrt_witness: None,
            });
        }
        let n_terms = (2 * iters + 4).max(9);
        let mut sum = BigRat::one();
        let mut term = BigRat::one();
        for k in 1..=n_terms {
            term = term.mul(x).div(&BigRat::from_i64(k as i64))?;
            sum = sum.add(&term);
        }
        // Geometric tail bound for 0 < x <= 4 and n_terms + 1 >= 10 > x:
        // R_N(x) <= t_N * x / (N + 1 - x).
        let denom = BigRat::from_i64((n_terms + 1) as i64).sub(x);
        if !denom.is_pos() {
            return Err("internal error: exp_bounds geometric tail denominator non-positive".to_string());
        }
        let tail = term.mul(x).div(&denom)?;
        let lo = sum.clone();
        let hi = sum.add(&tail);
        if lo < BigRat::one() || lo > hi {
            return Err("internal error: exp_bounds failed positivity check".to_string());
        }
        Ok(Self {
            lo,
            hi,
            sqrt_witness: None,
        })
    }
}

impl fmt::Display for Interval {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}, {}]", self.lo, self.hi)
    }
}

impl fmt::Debug for Interval {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}
