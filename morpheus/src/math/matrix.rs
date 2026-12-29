// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Exact rational matrices with fraction-free Bareiss determinant, Sylvester PD check,
//! exact LDL^T factorization certificate, and Hermite quadratic form H(f).

use super::bigint::BigInt;
use super::poly::Poly;
use super::rat::BigRat;
use std::fmt;

#[derive(Clone, Eq, PartialEq, Hash)]
pub struct RatMatrix {
    rows: usize,
    cols: usize,
    data: Vec<BigRat>,
}

#[derive(Clone, Debug)]
pub struct LdlCert {
    pub lower: RatMatrix,
    pub diag: Vec<BigRat>,
    pub minors: Vec<BigRat>,
}

#[derive(Clone, Debug)]
pub struct HermiteCert {
    pub monic_poly: Poly,
    pub power_sums: Vec<BigRat>,
    pub hermite: RatMatrix,
    pub minors: Vec<BigRat>,
    pub ldl: Option<LdlCert>,
    pub totally_real: bool,
}

impl RatMatrix {
    pub fn new(rows: usize, cols: usize, data: Vec<BigRat>) -> Result<Self, String> {
        if rows == 0 || cols == 0 {
            return Err("matrix dimensions must be positive".to_string());
        }
        if data.len() != rows * cols {
            return Err("matrix data length mismatch".to_string());
        }
        Ok(Self { rows, cols, data })
    }

    pub fn from_rows(row_vecs: Vec<Vec<BigRat>>) -> Result<Self, String> {
        if row_vecs.is_empty() || row_vecs[0].is_empty() {
            return Err("matrix cannot be empty".to_string());
        }
        let rows = row_vecs.len();
        let cols = row_vecs[0].len();
        let mut data = Vec::with_capacity(rows * cols);
        for r in row_vecs {
            if r.len() != cols {
                return Err("ragged matrix row length".to_string());
            }
            data.extend(r);
        }
        Ok(Self { rows, cols, data })
    }

    pub fn rows(&self) -> usize {
        self.rows
    }

    pub fn cols(&self) -> usize {
        self.cols
    }

    pub fn get(&self, r: usize, c: usize) -> BigRat {
        self.data
            .get(r * self.cols + c)
            .cloned()
            .unwrap_or_else(BigRat::zero)
    }

    pub fn is_square(&self) -> bool {
        self.rows == self.cols
    }

    pub fn is_symmetric(&self) -> bool {
        if !self.is_square() {
            return false;
        }
        for i in 0..self.rows {
            for j in (i + 1)..self.cols {
                if self.get(i, j) != self.get(j, i) {
                    return false;
                }
            }
        }
        true
    }

    pub fn trace(&self) -> Result<BigRat, String> {
        if !self.is_square() {
            return Err("trace requires square matrix".to_string());
        }
        let mut acc = BigRat::zero();
        for i in 0..self.rows {
            acc = acc.add(&self.get(i, i));
        }
        Ok(acc)
    }

    pub fn submatrix_leading(&self, k: usize) -> Result<Self, String> {
        if k == 0 || k > self.rows || k > self.cols {
            return Err(format!("invalid leading submatrix size {k}"));
        }
        let mut data = Vec::with_capacity(k * k);
        for i in 0..k {
            for j in 0..k {
                data.push(self.get(i, j));
            }
        }
        Ok(Self {
            rows: k,
            cols: k,
            data,
        })
    }

    /// Exact Bareiss fraction-free determinant over BigInt after clearing row denominators.
    pub fn bareiss_det(&self) -> Result<BigRat, String> {
        if !self.is_square() {
            return Err("determinant requires square matrix".to_string());
        }
        let n = self.rows;
        let mut mat: Vec<Vec<BigInt>> = Vec::with_capacity(n);
        let mut scale_prod = BigInt::one();
        for i in 0..n {
            let mut row_lcm = BigInt::one();
            for j in 0..n {
                let d = self.get(i, j).den().clone();
                let g = row_lcm.gcd(&d);
                row_lcm = row_lcm.div_exact(&g)?.mul(&d);
            }
            scale_prod = scale_prod.mul(&row_lcm);
            let mut int_row = Vec::with_capacity(n);
            for j in 0..n {
                let entry = self.get(i, j);
                let mult = row_lcm.div_exact(entry.den())?;
                int_row.push(entry.num().mul(&mult));
            }
            mat.push(int_row);
        }

        let mut sign = 1i32;
        let mut prev_pivot = BigInt::one();
        for k in 0..n {
            if mat[k][k].is_zero() {
                let mut pivot_row = None;
                for r in (k + 1)..n {
                    if !mat[r][k].is_zero() {
                        pivot_row = Some(r);
                        break;
                    }
                }
                match pivot_row {
                    Some(r) => {
                        mat.swap(k, r);
                        sign = -sign;
                    }
                    None => return Ok(BigRat::zero()),
                }
            }
            let pivot = mat[k][k].clone();
            for i in (k + 1)..n {
                for j in (k + 1)..n {
                    let numer = mat[i][j].mul(&pivot).sub(&mat[i][k].mul(&mat[k][j]));
                    mat[i][j] = numer.div_exact(&prev_pivot)?;
                }
                mat[i][k] = BigInt::zero();
            }
            prev_pivot = pivot;
        }
        let raw_det = if sign < 0 {
            mat[n - 1][n - 1].neg()
        } else {
            mat[n - 1][n - 1].clone()
        };
        BigRat::new(raw_det, scale_prod)
    }

    pub fn leading_principal_minors(&self) -> Result<Vec<BigRat>, String> {
        if !self.is_square() {
            return Err("leading_principal_minors requires square matrix".to_string());
        }
        let mut minors = Vec::with_capacity(self.rows);
        for k in 1..=self.rows {
            minors.push(self.submatrix_leading(k)?.bareiss_det()?);
        }
        Ok(minors)
    }

    /// Exact rational L * diag(D) * L^T factorization for symmetric positive-definite matrices.
    pub fn ldl_certificate(&self) -> Result<LdlCert, String> {
        if !self.is_symmetric() {
            return Err("LDL^T certificate requires symmetric matrix".to_string());
        }
        let n = self.rows;
        let minors = self.leading_principal_minors()?;
        if !minors.iter().all(BigRat::is_pos) {
            return Err("matrix is not positive definite (Sylvester minor <= 0)".to_string());
        }
        let mut l = vec![vec![BigRat::zero(); n]; n];
        let mut d = vec![BigRat::zero(); n];
        for i in 0..n {
            l[i][i] = BigRat::one();
            let mut sum = self.get(i, i);
            for k in 0..i {
                let term = l[i][k].mul(&l[i][k]).mul(&d[k]);
                sum = sum.sub(&term);
            }
            if !sum.is_pos() {
                return Err(format!("non-positive LDL^T pivot at index {i}"));
            }
            d[i] = sum;
            for j in (i + 1)..n {
                let mut s = self.get(j, i);
                for k in 0..i {
                    s = s.sub(&l[j][k].mul(&l[i][k]).mul(&d[k]));
                }
                l[j][i] = s.div(&d[i])?;
            }
        }
        // Self-check L * diag(D) * L^T == self
        for i in 0..n {
            for j in 0..n {
                let mut acc = BigRat::zero();
                for k in 0..=i.min(j) {
                    acc = acc.add(&l[i][k].mul(&d[k]).mul(&l[j][k]));
                }
                if acc != self.get(i, j) {
                    return Err("internal error: LDL^T reconstruction mismatch".to_string());
                }
            }
        }
        Ok(LdlCert {
            lower: Self::from_rows(l)?,
            diag: d,
            minors,
        })
    }

    /// Exact pivoted symmetric congruent diagonalization `P^T M P = L D L^T` for
    /// positive-semidefinite (possibly rank-deficient!) symmetric matrices over Q.
    /// Returns `Ok(Some(rows))` where each entry `(c_k, row_k)` has `c_k > 0` and
    /// `M == sum_k c_k * row_k * row_k^T`, or `Ok(None)` if `M` is NOT positive semidefinite.
    pub fn psd_sum_of_squares(&self) -> Result<Option<Vec<(BigRat, Vec<BigRat>)>>, String> {
        if !self.is_symmetric() {
            return Ok(None);
        }
        let n = self.rows;
        let mut work = vec![vec![BigRat::zero(); n]; n];
        for (i, row) in work.iter_mut().enumerate() {
            for (j, cell) in row.iter_mut().enumerate() {
                *cell = self.get(i, j);
            }
        }
        let mut terms: Vec<(BigRat, Vec<BigRat>)> = Vec::new();
        let mut used = vec![false; n];

        for _ in 0..n {
            // Check if any remaining diagonal entry is negative -> NOT PSD!
            let mut best_piv: Option<usize> = None;
            for i in 0..n {
                if used[i] {
                    continue;
                }
                if work[i][i].is_neg() {
                    return Ok(None);
                }
                if work[i][i].is_pos() {
                    best_piv = match best_piv {
                        None => Some(i),
                        Some(b) => {
                            if work[i][i] > work[b][b] {
                                Some(i)
                            } else {
                                Some(b)
                            }
                        }
                    };
                }
            }
            let Some(p) = best_piv else {
                // All remaining diagonal entries are 0; verify off-diagonals are 0 too!
                for i in 0..n {
                    for j in 0..n {
                        if !work[i][j].is_zero() {
                            return Ok(None);
                        }
                    }
                }
                break;
            };
            used[p] = true;
            let pivot = work[p][p].clone();
            let mut v = vec![BigRat::zero(); n];
            for j in 0..n {
                v[j] = work[p][j].div(&pivot)?;
            }
            // Rank-1 Schur complement update: work <- work - pivot * v * v^T
            for i in 0..n {
                if v[i].is_zero() {
                    continue;
                }
                let coeff = pivot.mul(&v[i]);
                for j in 0..n {
                    if !v[j].is_zero() {
                        work[i][j] = work[i][j].sub(&coeff.mul(&v[j]));
                    }
                }
            }
            terms.push((pivot, v));
        }

        // Exact self-verification: sum_k c_k * v_k * v_k^T == self
        for i in 0..n {
            for j in 0..n {
                let mut acc = BigRat::zero();
                for (c, v) in &terms {
                    acc = acc.add(&c.mul(&v[i]).mul(&v[j]));
                }
                if acc != self.get(i, j) {
                    return Err("internal error: PSD rank-1 reconstruction mismatch".to_string());
                }
            }
        }
        Ok(Some(terms))
    }

    /// Exact Hermite quadratic form H(f) with Newton power sums and Sylvester total-reality test.
    pub fn hermite_certificate(p: &Poly) -> Result<HermiteCert, String> {
        if p.is_zero() || p.degree() == 0 {
            return Err("Hermite matrix requires polynomial of degree >= 1".to_string());
        }
        let monic = p.monic()?;
        let n = monic.degree();
        // Elementary symmetric polynomials e_k = (-1)^k * c_{n-k} for k = 1..=n.
        let mut elem = vec![BigRat::zero(); n + 1];
        for k in 1..=n {
            let c = monic.coeff(n - k);
            elem[k] = if k % 2 == 1 { c.neg() } else { c };
        }
        let num_sums = 2 * n - 1;
        let mut s = vec![BigRat::zero(); num_sums];
        s[0] = BigRat::from_i64(n as i64);
        for m in 1..num_sums {
            let mut acc = BigRat::zero();
            let limit = m.min(n);
            for j in 1..=limit {
                if j == m {
                    let term = elem[m].mul(&BigRat::from_i64(m as i64));
                    acc = if (m - 1) % 2 == 0 {
                        acc.add(&term)
                    } else {
                        acc.sub(&term)
                    };
                } else {
                    let term = elem[j].mul(&s[m - j]);
                    acc = if (j - 1) % 2 == 0 {
                        acc.add(&term)
                    } else {
                        acc.sub(&term)
                    };
                }
            }
            s[m] = acc;
        }
        let mut data = Vec::with_capacity(n * n);
        for i in 0..n {
            for j in 0..n {
                data.push(s[i + j].clone());
            }
        }
        let hermite = Self::new(n, n, data)?;
        let minors = hermite.leading_principal_minors()?;
        let totally_real = minors.iter().all(BigRat::is_pos);
        let ldl = if totally_real {
            Some(hermite.ldl_certificate()?)
        } else {
            None
        };
        Ok(HermiteCert {
            monic_poly: monic,
            power_sums: s,
            hermite,
            minors,
            ldl,
            totally_real,
        })
    }
}

impl fmt::Display for RatMatrix {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "mat [")?;
        for i in 0..self.rows {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "[")?;
            for j in 0..self.cols {
                if j > 0 {
                    write!(f, ", ")?;
                }
                write!(f, "{}", self.get(i, j))?;
            }
            write!(f, "]")?;
        }
        write!(f, "]")
    }
}

impl fmt::Debug for RatMatrix {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}
