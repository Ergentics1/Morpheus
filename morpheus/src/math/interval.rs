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
        if iters > 10 {
            return Err("sqrt_iv iterations capped at 10 to bound bit-length".to_string());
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
