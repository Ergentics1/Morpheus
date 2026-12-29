// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Exact canonical sparse multivariate polynomials Q[x_0, ..., x_{k-1}].
//! Used by the auto-prover (PolyIdentity, IdealEq, SOS, Positivstellensatz, Farkas, Induction)
//! and independently verified by the small trusted LCF proof kernel.

use super::bigint::BigInt;
use super::poly::Poly;
use super::rat::BigRat;
use std::collections::BTreeMap;
use std::fmt;

#[derive(Clone, Eq, PartialEq, Hash)]
pub struct MPoly {
    nvars: usize,
    /// Map from exponent vector of length `nvars` to non-zero rational coefficient.
    terms: BTreeMap<Vec<u32>, BigRat>,
}

impl MPoly {
    pub fn zero(nvars: usize) -> Self {
        Self {
            nvars,
            terms: BTreeMap::new(),
        }
    }

    pub fn constant(nvars: usize, c: BigRat) -> Self {
        let mut p = Self::zero(nvars);
        if !c.is_zero() {
            p.terms.insert(vec![0; nvars], c);
        }
        p
    }

    pub fn one(nvars: usize) -> Self {
        Self::constant(nvars, BigRat::one())
    }

    pub fn var(nvars: usize, idx: usize) -> Result<Self, String> {
        if idx >= nvars {
            return Err(format!("variable index {idx} out of bounds ({nvars})"));
        }
        let mut exp = vec![0u32; nvars];
        exp[idx] = 1;
        let mut terms = BTreeMap::new();
        terms.insert(exp, BigRat::one());
        Ok(Self { nvars, terms })
    }

    pub fn from_terms(nvars: usize, raw: Vec<(Vec<u32>, BigRat)>) -> Result<Self, String> {
        let mut p = Self::zero(nvars);
        for (exp, c) in raw {
            if exp.len() != nvars {
                return Err(format!(
                    "monomial length {} != nvars {nvars}",
                    exp.len()
                ));
            }
            p.add_term(exp, c);
        }
        Ok(p)
    }

    pub fn nvars(&self) -> usize {
        self.nvars
    }

    pub fn terms(&self) -> &BTreeMap<Vec<u32>, BigRat> {
        &self.terms
    }

    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    pub fn is_constant(&self) -> bool {
        self.terms.keys().all(|e| e.iter().all(|&d| d == 0))
    }

    pub fn const_term(&self) -> BigRat {
        self.terms
            .get(&vec![0u32; self.nvars])
            .cloned()
            .unwrap_or_else(BigRat::zero)
    }

    pub fn coeff(&self, exp: &[u32]) -> BigRat {
        self.terms.get(exp).cloned().unwrap_or_else(BigRat::zero)
    }

    pub fn total_degree(&self) -> u32 {
        self.terms
            .keys()
            .map(|e| e.iter().copied().sum::<u32>())
            .max()
            .unwrap_or(0)
    }

    pub fn is_homogeneous(&self) -> bool {
        let mut deg: Option<u32> = None;
        for e in self.terms.keys() {
            let d: u32 = e.iter().copied().sum();
            match deg {
                None => deg = Some(d),
                Some(prev) if prev != d => return false,
                _ => {}
            }
        }
        true
    }

    pub fn all_coeffs_nonneg(&self) -> bool {
        self.terms.values().all(|c| !c.is_neg())
    }

    pub fn add_term(&mut self, exp: Vec<u32>, c: BigRat) {
        if c.is_zero() {
            return;
        }
        if let Some(existing) = self.terms.get(&exp).cloned() {
            let sum = existing.add(&c);
            if sum.is_zero() {
                self.terms.remove(&exp);
            } else {
                self.terms.insert(exp, sum);
            }
        } else {
            self.terms.insert(exp, c);
        }
    }

    pub fn neg(&self) -> Self {
        let mut terms = BTreeMap::new();
        for (e, c) in &self.terms {
            terms.insert(e.clone(), c.neg());
        }
        Self {
            nvars: self.nvars,
            terms,
        }
    }

    pub fn scale(&self, s: &BigRat) -> Self {
        if s.is_zero() {
            return Self::zero(self.nvars);
        }
        let mut terms = BTreeMap::new();
        for (e, c) in &self.terms {
            terms.insert(e.clone(), c.mul(s));
        }
        Self {
            nvars: self.nvars,
            terms,
        }
    }

    pub fn add(&self, rhs: &Self) -> Self {
        let mut out = self.clone();
        for (e, c) in &rhs.terms {
            out.add_term(e.clone(), c.clone());
        }
        out
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        self.add(&rhs.neg())
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero(self.nvars);
        }
        let mut out = Self::zero(self.nvars);
        for (e1, c1) in &self.terms {
            for (e2, c2) in &rhs.terms {
                let mut exp = Vec::with_capacity(self.nvars);
                for k in 0..self.nvars {
                    exp.push(e1[k] + e2[k]);
                }
                out.add_term(exp, c1.mul(c2));
            }
        }
        out
    }

    pub fn pow_u32(&self, mut exp: u32) -> Self {
        let mut base = self.clone();
        let mut acc = Self::one(self.nvars);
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

    pub fn eval(&self, point: &[BigRat]) -> Result<BigRat, String> {
        if point.len() != self.nvars {
            return Err(format!(
                "MPoly eval point dimension {} != nvars {}",
                point.len(),
                self.nvars
            ));
        }
        let mut acc = BigRat::zero();
        for (exp, c) in &self.terms {
            let mut term = c.clone();
            for (k, &deg) in exp.iter().enumerate() {
                if deg > 0 {
                    term = term.mul(&point[k].pow_u32(deg));
                }
            }
            acc = acc.add(&term);
        }
        Ok(acc)
    }

    /// Substitute `x_k <- images[k]` where all `images` live in a common target ring `out_nvars`.
    pub fn substitute(&self, images: &[MPoly], out_nvars: usize) -> Result<Self, String> {
        if images.len() != self.nvars {
            return Err("MPoly substitute arity mismatch".to_string());
        }
        let mut acc = Self::zero(out_nvars);
        for (exp, c) in &self.terms {
            let mut term = Self::constant(out_nvars, c.clone());
            for (k, &deg) in exp.iter().enumerate() {
                if deg > 0 {
                    term = term.mul(&images[k].pow_u32(deg));
                }
            }
            acc = acc.add(&term);
        }
        Ok(acc)
    }

    /// Permute variable indices: `new_exp[k] = old_exp[perm[k]]`.
    pub fn permute_vars(&self, perm: &[usize]) -> Result<Self, String> {
        if perm.len() != self.nvars {
            return Err("permutation length mismatch".to_string());
        }
        let mut out = Self::zero(self.nvars);
        for (exp, c) in &self.terms {
            let mut ne = vec![0u32; self.nvars];
            for (k, &src_idx) in perm.iter().enumerate() {
                ne[k] = exp[src_idx];
            }
            out.add_term(ne, c.clone());
        }
        Ok(out)
    }

    /// Checks full S_n permutation symmetry (adjacent transpositions generate S_n!).
    pub fn is_symmetric(&self) -> bool {
        if self.nvars <= 1 {
            return true;
        }
        for i in 0..(self.nvars - 1) {
            let mut perm: Vec<usize> = (0..self.nvars).collect();
            perm.swap(i, i + 1);
            match self.permute_vars(&perm) {
                Ok(p) if p == *self => {}
                _ => return false,
            }
        }
        true
    }

    /// Checks cyclic C_n symmetry `(x_0, x_1, ..., x_{n-1}) -> (x_1, ..., x_{n-1}, x_0)`.
    pub fn is_cyclic_symmetric(&self) -> bool {
        if self.nvars <= 1 {
            return true;
        }
        let mut perm: Vec<usize> = (1..self.nvars).collect();
        perm.push(0);
        matches!(self.permute_vars(&perm), Ok(p) if p == *self)
    }

    /// Clear denominators: returns `(D, int_terms)` with `D > 0` such that `D * self == sum c_e x^e`.
    pub fn clear_denominators(&self) -> (BigInt, Vec<(Vec<u32>, BigInt)>) {
        let mut d = BigInt::one();
        for c in self.terms.values() {
            d = d.lcm(c.den());
        }
        let mut out = Vec::with_capacity(self.terms.len());
        for (e, c) in &self.terms {
            let scale = d.div_exact(c.den()).unwrap_or_else(|_| BigInt::one());
            out.push((e.clone(), c.num().mul(&scale)));
        }
        (d, out)
    }

    /// Convert a 1-variable `MPoly` to univariate `Poly`.
    pub fn to_univariate(&self) -> Result<Poly, String> {
        if self.nvars != 1 {
            return Err("to_univariate requires nvars == 1".to_string());
        }
        let deg = self.total_degree() as usize;
        let mut coeffs = vec![BigRat::zero(); deg + 1];
        for (exp, c) in &self.terms {
            coeffs[exp[0] as usize] = c.clone();
        }
        Ok(Poly::from_coeffs(coeffs))
    }

    /// Convert univariate `Poly` to 1-variable `MPoly`.
    pub fn from_univariate(p: &Poly) -> Self {
        let mut out = Self::zero(1);
        for (d, c) in p.coeffs().iter().enumerate() {
            if !c.is_zero() {
                out.add_term(vec![d as u32], c.clone());
            }
        }
        out
    }

    /// Homogenize `self` to degree `target_deg` by appending homogenization variable `d` at index `nvars`.
    pub fn homogenize(&self, target_deg: u32) -> Result<Self, String> {
        let mut out = Self::zero(self.nvars + 1);
        for (exp, c) in &self.terms {
            let deg: u32 = exp.iter().copied().sum();
            if deg > target_deg {
                return Err(format!("term degree {deg} exceeds target {target_deg}"));
            }
            let mut h_exp = exp.clone();
            h_exp.push(target_deg - deg);
            out.add_term(h_exp, c.clone());
        }
        Ok(out)
    }
}

impl fmt::Display for MPoly {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.terms.is_empty() {
            return write!(f, "0");
        }
        for (idx, (exp, c)) in self.terms.iter().enumerate() {
            if idx > 0 {
                write!(f, " + ")?;
            }
            write!(f, "({c})")?;
            for (v, &e) in exp.iter().enumerate() {
                if e == 1 {
                    write!(f, "*x{v}")?;
                } else if e > 1 {
                    write!(f, "*x{v}^{e}")?;
                }
            }
        }
        Ok(())
    }
}

impl fmt::Debug for MPoly {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}
