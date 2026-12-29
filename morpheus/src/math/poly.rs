// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Exact univariate polynomials Q[x] with Euclidean GCD, square-free reduction,
//! and exact Sturm chain real-root counting.

use super::rat::BigRat;
use std::fmt;

#[derive(Clone, Eq, PartialEq, Hash)]
pub struct Poly {
    coeffs: Vec<BigRat>,
}

#[derive(Clone, Debug)]
pub struct SturmCert {
    pub square_free: Poly,
    pub chain: Vec<Poly>,
    pub quotients: Vec<Poly>,
    pub count: usize,
    pub lower: Option<BigRat>,
    pub upper: Option<BigRat>,
    pub var_lo: usize,
    pub var_hi: usize,
}

impl Poly {
    pub fn zero() -> Self {
        Self { coeffs: Vec::new() }
    }

    pub fn from_coeffs(mut coeffs: Vec<BigRat>) -> Self {
        while coeffs.last().is_some_and(BigRat::is_zero) {
            coeffs.pop();
        }
        Self { coeffs }
    }

    pub fn from_i64_coeffs(cs: &[i64]) -> Self {
        Self::from_coeffs(cs.iter().map(|&c| BigRat::from_i64(c)).collect())
    }

    pub fn coeffs(&self) -> &[BigRat] {
        &self.coeffs
    }

    pub fn is_zero(&self) -> bool {
        self.coeffs.is_empty()
    }

    pub fn degree(&self) -> usize {
        self.coeffs.len().saturating_sub(1)
    }

    pub fn leading_coeff(&self) -> BigRat {
        self.coeffs.last().cloned().unwrap_or_else(BigRat::zero)
    }

    pub fn coeff(&self, k: usize) -> BigRat {
        self.coeffs.get(k).cloned().unwrap_or_else(BigRat::zero)
    }

    pub fn neg(&self) -> Self {
        Self::from_coeffs(self.coeffs.iter().map(BigRat::neg).collect())
    }

    pub fn scale(&self, s: &BigRat) -> Self {
        if s.is_zero() {
            return Self::zero();
        }
        Self::from_coeffs(self.coeffs.iter().map(|c| c.mul(s)).collect())
    }

    pub fn monic(&self) -> Result<Self, String> {
        if self.is_zero() {
            return Err("cannot monicize zero polynomial".to_string());
        }
        let inv_lc = self.leading_coeff().inv()?;
        Ok(self.scale(&inv_lc))
    }

    pub fn add(&self, rhs: &Self) -> Self {
        let n = self.coeffs.len().max(rhs.coeffs.len());
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            out.push(self.coeff(i).add(&rhs.coeff(i)));
        }
        Self::from_coeffs(out)
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        let n = self.coeffs.len().max(rhs.coeffs.len());
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            out.push(self.coeff(i).sub(&rhs.coeff(i)));
        }
        Self::from_coeffs(out)
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        let mut out = vec![BigRat::zero(); self.coeffs.len() + rhs.coeffs.len() - 1];
        for (i, a) in self.coeffs.iter().enumerate() {
            for (j, b) in rhs.coeffs.iter().enumerate() {
                out[i + j] = out[i + j].add(&a.mul(b));
            }
        }
        Self::from_coeffs(out)
    }

    pub fn pow_u32(&self, mut exp: u32) -> Self {
        let mut base = self.clone();
        let mut acc = Self::from_i64_coeffs(&[1]);
        while exp > 0 {
            if (exp & 1) == 1 {
                acc = acc.mul(&base);
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul(&base);
            }
        }
        acc
    }

    pub fn deriv(&self) -> Self {
        if self.coeffs.len() <= 1 {
            return Self::zero();
        }
        let mut out = Vec::with_capacity(self.coeffs.len() - 1);
        for i in 1..self.coeffs.len() {
            out.push(self.coeffs[i].mul(&BigRat::from_i64(i as i64)));
        }
        Self::from_coeffs(out)
    }

    pub fn eval(&self, x: &BigRat) -> BigRat {
        let mut acc = BigRat::zero();
        for c in self.coeffs.iter().rev() {
            acc = acc.mul(x).add(c);
        }
        acc
    }

    pub fn div_rem(&self, divisor: &Self) -> Result<(Self, Self), String> {
        if divisor.is_zero() {
            return Err("polynomial division by zero".to_string());
        }
        let mut rem = self.coeffs.clone();
        let d_deg = divisor.degree();
        let d_lc = divisor.leading_coeff();
        if self.is_zero() || self.degree() < d_deg {
            return Ok((Self::zero(), self.clone()));
        }
        let q_len = self.degree() - d_deg + 1;
        let mut quot = vec![BigRat::zero(); q_len];
        for k in (0..q_len).rev() {
            let c = rem[k + d_deg].div(&d_lc)?;
            if !c.is_zero() {
                quot[k] = c.clone();
                for j in 0..=d_deg {
                    rem[k + j] = rem[k + j].sub(&c.mul(&divisor.coeffs[j]));
                }
            }
        }
        Ok((Self::from_coeffs(quot), Self::from_coeffs(rem)))
    }

    pub fn gcd(&self, other: &Self) -> Result<Self, String> {
        if self.is_zero() && other.is_zero() {
            return Ok(Self::zero());
        }
        let mut a = self.clone();
        let mut b = other.clone();
        while !b.is_zero() {
            let (_, r) = a.div_rem(&b)?;
            a = b;
            b = r;
        }
        a.monic()
    }

    pub fn square_free(&self) -> Result<Self, String> {
        if self.is_zero() {
            return Err("square_free requires non-zero polynomial".to_string());
        }
        if self.degree() == 0 {
            return Ok(Self::from_i64_coeffs(&[1]));
        }
        let g = self.gcd(&self.deriv())?;
        let (q, r) = self.div_rem(&g)?;
        if !r.is_zero() {
            return Err("internal error: non-exact square-free division".to_string());
        }
        q.monic()
    }

    fn sign_variations(signs: &[i32]) -> usize {
        let mut prev = 0i32;
        let mut changes = 0usize;
        for &s in signs {
            if s == 0 {
                continue;
            }
            if prev != 0 && prev != s {
                changes += 1;
            }
            prev = s;
        }
        changes
    }

    fn build_sturm_chain(sf: &Self) -> Result<(Vec<Self>, Vec<Self>), String> {
        let mut chain = vec![sf.clone()];
        let mut quotients = Vec::new();
        let d = sf.deriv();
        if !d.is_zero() {
            chain.push(d);
            while chain.len() >= 2 {
                let n = chain.len();
                let (q, r) = chain[n - 2].div_rem(&chain[n - 1])?;
                if r.is_zero() {
                    break;
                }
                quotients.push(q);
                chain.push(r.neg());
            }
        }
        Ok((chain, quotients))
    }

    /// Exact count of distinct real roots in (a, b].
    pub fn sturm_count_interval(&self, a: &BigRat, b: &BigRat) -> Result<SturmCert, String> {
        if self.is_zero() {
            return Err("sturm_count requires non-zero polynomial".to_string());
        }
        let sf = self.square_free()?;
        if sf.degree() == 0 || a >= b {
            return Ok(SturmCert {
                square_free: sf.clone(),
                chain: vec![sf],
                quotients: Vec::new(),
                count: 0,
                lower: Some(a.clone()),
                upper: Some(b.clone()),
                var_lo: 0,
                var_hi: 0,
            });
        }
        let (chain, quotients) = Self::build_sturm_chain(&sf)?;
        let signs_a: Vec<i32> = chain.iter().map(|p| p.eval(a).signum()).collect();
        let signs_b: Vec<i32> = chain.iter().map(|p| p.eval(b).signum()).collect();
        let va = Self::sign_variations(&signs_a);
        let vb = Self::sign_variations(&signs_b);
        let count = va.saturating_sub(vb);
        Ok(SturmCert {
            square_free: sf,
            chain,
            quotients,
            count,
            lower: Some(a.clone()),
            upper: Some(b.clone()),
            var_lo: va,
            var_hi: vb,
        })
    }

    /// Exact total count of distinct real roots on (-inf, +inf).
    pub fn sturm_total_real(&self) -> Result<SturmCert, String> {
        if self.is_zero() {
            return Err("sturm_total_real requires non-zero polynomial".to_string());
        }
        let sf = self.square_free()?;
        if sf.degree() == 0 {
            return Ok(SturmCert {
                square_free: sf.clone(),
                chain: vec![sf],
                quotients: Vec::new(),
                count: 0,
                lower: None,
                upper: None,
                var_lo: 0,
                var_hi: 0,
            });
        }
        let (chain, quotients) = Self::build_sturm_chain(&sf)?;
        let signs_neg_inf: Vec<i32> = chain
            .iter()
            .map(|p| {
                let lc = p.leading_coeff().signum();
                if p.degree() % 2 == 1 { -lc } else { lc }
            })
            .collect();
        let signs_pos_inf: Vec<i32> = chain.iter().map(|p| p.leading_coeff().signum()).collect();
        let v_neg = Self::sign_variations(&signs_neg_inf);
        let v_pos = Self::sign_variations(&signs_pos_inf);
        let count = v_neg.saturating_sub(v_pos);
        Ok(SturmCert {
            square_free: sf,
            chain,
            quotients,
            count,
            lower: None,
            upper: None,
            var_lo: v_neg,
            var_hi: v_pos,
        })
    }

    /// Extended Euclidean algorithm in Q[x]: returns `(g, u, v)` with monic `g`
    /// (or zero if both inputs zero) and `u*self + v*other == g`.
    pub fn ext_gcd(&self, other: &Self) -> Result<(Self, Self, Self), String> {
        let mut old_r = self.clone();
        let mut r = other.clone();
        let mut old_s = Self::from_i64_coeffs(&[1]);
        let mut s = Self::zero();
        let mut old_t = Self::zero();
        let mut t = Self::from_i64_coeffs(&[1]);
        while !r.is_zero() {
            let (q, rem) = old_r.div_rem(&r)?;
            old_r = r;
            r = rem;
            let ns = old_s.sub(&q.mul(&s));
            old_s = s;
            s = ns;
            let nt = old_t.sub(&q.mul(&t));
            old_t = t;
            t = nt;
        }
        if old_r.is_zero() {
            return Ok((old_r, old_s, old_t));
        }
        let inv_lc = old_r.leading_coeff().inv()?;
        Ok((old_r.scale(&inv_lc), old_s.scale(&inv_lc), old_t.scale(&inv_lc)))
    }

    /// Exact Yun square-free decomposition over Q[x]:
    /// returns `(lead_coeff, factors)` where `self == lead_coeff * prod_k (f_k^m_k)`
    /// and every `f_k` is monic, square-free, pairwise coprime, of degree >= 1.
    pub fn squarefree_decomp(&self) -> Result<(BigRat, Vec<(Self, usize)>), String> {
        if self.is_zero() {
            return Err("squarefree_decomp requires non-zero polynomial".to_string());
        }
        let lc = self.leading_coeff();
        let mut f = self.monic()?;
        if f.degree() == 0 {
            return Ok((lc, Vec::new()));
        }
        let mut factors = Vec::new();
        let df = f.deriv();
        let mut g = f.gcd(&df)?;
        let (mut w, _) = f.div_rem(&g)?;
        let mut i = 1usize;
        while w.degree() > 0 {
            let y = w.gcd(&g)?;
            let (z, _) = w.div_rem(&y)?;
            if z.degree() > 0 {
                factors.push((z.monic()?, i));
            }
            w = y;
            let (g_next, _) = g.div_rem(&w)?;
            g = g_next;
            i += 1;
        }
        // Sanity check product equals f
        let mut prod = Self::from_i64_coeffs(&[1]);
        for (fac, mult) in &factors {
            prod = prod.mul(&fac.pow_u32(*mult as u32));
        }
        if prod != f {
            f = self.monic()?;
            if prod != f {
                return Err("internal error: squarefree_decomp reconstruction mismatch".to_string());
            }
        }
        Ok((lc, factors))
    }
}

impl fmt::Display for Poly {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.coeffs.is_empty() {
            return write!(f, "0");
        }
        write!(f, "poly [")?;
        for (i, c) in self.coeffs.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{c}")?;
        }
        write!(f, "]")
    }
}

impl fmt::Debug for Poly {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}
