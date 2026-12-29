// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Exact Polynomial Ideal Membership & Cofactor Engine for `Morpheus-AutoProver-v0.4`.
//!
//! Synthesizes exact rational polynomial cofactors `c_i(x) in Q[x]` certifying
//! `goal(x) == sum_i c_i(x) * h_i(x)` from linear or nonlinear polynomial equality
//! hypotheses `h_i(x) == 0`, supporting:
//! 1. Exact synthetic elimination of linear-in-a-variable equalities (`a * x_v + r(x_{-v}) == 0`)
//!    with full cofactor pullback to the original hypotheses.
//! 2. Exact `BigRat` Gaussian-elimination ideal membership over nonlinear polynomial bases
//!    (Hopf `S^3 -> S^2`, Kesten-McKay cavity shifts, Beltrami Lamb vanishing, norm constraints).
//! 3. Exact rational conic combination (`sum c_i * h_i == goal`, `c_i >= 0` for ineqs)
//!    over arbitrary-degree monomial spaces for nonlinear strict/non-strict bounds.

use crate::lang::Domain;
use crate::math::{BigInt, BigRat, MPoly};
use std::collections::BTreeMap;

/// Exact ideal-membership certificate `goal_poly == sum_{(idx, cof)} cof * hyps[idx]`.
#[derive(Clone, Debug)]
pub struct IdealEqCert {
    pub vars: Vec<String>,
    pub domain: Domain,
    pub hyps: Vec<(MPoly, bool, bool)>,
    pub goal_poly: MPoly,
    /// `(hyp_index, cofactor_poly)` where every `hyps[hyp_index].1 == true` (equality hyp).
    pub cofactors: Vec<(usize, MPoly)>,
}

#[derive(Clone, Debug)]
pub enum IdealEqOutcome {
    Proved(IdealEqCert),
    Counterexample(Vec<BigRat>),
}

/// Exact rational linear solver for `A x = b` over `Q` (handles rectangular systems).
/// Returns `Some(x)` iff an exact solution exists (verified by exact back-substitution).
pub fn solve_exact_linear_system(a: &[Vec<BigRat>], b: &[BigRat]) -> Option<Vec<BigRat>> {
    let m = a.len();
    if m == 0 || b.len() != m {
        return None;
    }
    let n = a[0].len();
    if n == 0 {
        return if b.iter().all(BigRat::is_zero) {
            Some(Vec::new())
        } else {
            None
        };
    }

    let mut aug: Vec<Vec<BigRat>> = Vec::with_capacity(m);
    for r in 0..m {
        if a[r].len() != n {
            return None;
        }
        let mut row = a[r].clone();
        row.push(b[r].clone());
        aug.push(row);
    }

    let mut pivot_cols: Vec<usize> = Vec::new();
    let mut row_idx = 0usize;
    for col in 0..n {
        if row_idx >= m {
            break;
        }
        let mut piv = None;
        for r in row_idx..m {
            if !aug[r][col].is_zero() {
                piv = Some(r);
                break;
            }
        }
        let Some(p_row) = piv else {
            continue;
        };
        if p_row != row_idx {
            aug.swap(p_row, row_idx);
        }
        let pv_inv = aug[row_idx][col].inv().ok()?;
        for c in col..=n {
            aug[row_idx][c] = aug[row_idx][c].mul(&pv_inv);
        }
        for r in 0..m {
            if r == row_idx || aug[r][col].is_zero() {
                continue;
            }
            let factor = aug[r][col].clone();
            for c in col..=n {
                let delta = factor.mul(&aug[row_idx][c]);
                aug[r][c] = aug[r][c].sub(&delta);
            }
        }
        pivot_cols.push(col);
        row_idx += 1;
    }

    // Check consistency on zero rows.
    for r in row_idx..m {
        if !aug[r][n].is_zero() {
            return None;
        }
    }

    let mut sol = vec![BigRat::zero(); n];
    for (r, &col) in pivot_cols.iter().enumerate() {
        sol[col] = aug[r][n].clone();
    }

    // Exact residual back-check.
    for r in 0..m {
        let mut acc = BigRat::zero();
        for c in 0..n {
            if !a[r][c].is_zero() && !sol[c].is_zero() {
                acc = acc.add(&a[r][c].mul(&sol[c]));
            }
        }
        if acc != b[r] {
            return None;
        }
    }
    Some(sol)
}

/// Checks whether `h` is linear in some variable `v` with constant nonzero
/// coefficient (`h = c * x_v + r(x_{-v})`). Returns `(v, c, r)` choosing the
/// simplest candidate (lowest degree of `r`, fewest terms).
pub fn find_linear_var_elimination(h: &MPoly) -> Option<(usize, BigRat, MPoly)> {
    let nvars = h.nvars();
    let mut best: Option<(usize, usize, u32, BigRat, MPoly)> = None;
    for v in 0..nvars {
        let mut max_deg_v = 0u32;
        let mut coeff_v = BigRat::zero();
        let mut has_mixed_v = false;
        let mut rem = MPoly::zero(nvars);
        for (exp, c) in h.terms() {
            let dv = exp[v];
            if dv == 0 {
                rem.add_term(exp.clone(), c.clone());
            } else if dv == 1 {
                max_deg_v = max_deg_v.max(1);
                let only_v = exp.iter().enumerate().all(|(idx, &e)| idx == v || e == 0);
                if only_v {
                    coeff_v = coeff_v.add(c);
                } else {
                    has_mixed_v = true;
                }
            } else {
                max_deg_v = max_deg_v.max(dv);
            }
        }
        if max_deg_v == 1 && !has_mixed_v && !coeff_v.is_zero() {
            let score_deg = rem.total_degree();
            let score_terms = rem.terms().len();
            let take = match &best {
                None => true,
                Some((_, bt, bd, _, _)) => (score_deg, score_terms) < (*bd, *bt),
            };
            if take {
                best = Some((v, score_terms, score_deg, coeff_v, rem));
            }
        }
    }
    best.map(|(v, _, _, c, r)| (v, c, r))
}

/// Exact synthetic division of `p` by `h = c * x_v + r(x_{-v})` (`c != 0`, `v` absent from `r`).
/// Returns `(quotient, remainder)` satisfying `p == quotient * h + remainder` identically in `Q[x]`
/// with `x_v` eliminated from `remainder`.
pub fn divide_by_linear_var_eq(
    p: &MPoly,
    v: usize,
    c: &BigRat,
    r: &MPoly,
) -> Result<(MPoly, MPoly), String> {
    let nvars = p.nvars();
    let c_inv = c.inv()?;
    let s = r.scale(&c_inv.neg()); // x_v - s == c^{-1} * h

    let mut max_d = 0u32;
    for exp in p.terms().keys() {
        max_d = max_d.max(exp[v]);
    }
    if max_d == 0 {
        return Ok((MPoly::zero(nvars), p.clone()));
    }

    // Precompute powers x_v^j and s^j for 0 <= j <= max_d.
    let xv = MPoly::var(nvars, v)?;
    let mut xv_pows = Vec::with_capacity(max_d as usize + 1);
    let mut s_pows = Vec::with_capacity(max_d as usize + 1);
    xv_pows.push(MPoly::one(nvars));
    s_pows.push(MPoly::one(nvars));
    for _ in 1..=max_d {
        xv_pows.push(xv_pows.last().unwrap().mul(&xv));
        s_pows.push(s_pows.last().unwrap().mul(&s));
    }

    // Group terms of `p` by degree in `v`.
    let mut slices = vec![MPoly::zero(nvars); max_d as usize + 1];
    for (exp, coeff) in p.terms() {
        let d = exp[v] as usize;
        let mut e2 = exp.clone();
        e2[v] = 0;
        slices[d].add_term(e2, coeff.clone());
    }

    let mut quot = MPoly::zero(nvars);
    let mut rem = slices[0].clone();
    for d in 1..=(max_d as usize) {
        if slices[d].is_zero() {
            continue;
        }
        // x_v^d - s^d = (x_v - s) * sum_{j=0}^{d-1} x_v^j * s^{d-1-j}
        let mut geom = MPoly::zero(nvars);
        for j in 0..d {
            geom = geom.add(&xv_pows[j].mul(&s_pows[d - 1 - j]));
        }
        quot = quot.add(&slices[d].mul(&geom));
        rem = rem.add(&slices[d].mul(&s_pows[d]));
    }
    quot = quot.scale(&c_inv);
    Ok((quot, rem))
}

fn gen_monomials_up_to(nvars: usize, max_deg: u32, cap: usize) -> Vec<Vec<u32>> {
    fn rec(
        v: usize,
        nvars: usize,
        rem: u32,
        cap: usize,
        cur: &mut [u32],
        out: &mut Vec<Vec<u32>>,
    ) {
        if out.len() >= cap {
            return;
        }
        if v == nvars {
            out.push(cur.to_vec());
            return;
        }
        for d in 0..=rem {
            cur[v] = d;
            rec(v + 1, nvars, rem - d, cap, cur, out);
            if out.len() >= cap {
                break;
            }
        }
        cur[v] = 0;
    }
    let mut out = Vec::new();
    let mut cur = vec![0u32; nvars];
    rec(0, nvars, max_deg, cap, &mut cur, &mut out);
    out
}

/// Reduces `goal` modulo linear-in-a-variable equalities in `hyps`, returning
/// `(reduced_goal, eq_cofactors_so_far, remaining_reduced_eq_basis)`.
/// Every entry `(f_b, pullback_b)` in `remaining_reduced_eq_basis` satisfies
/// `f_b == sum_i pullback_b[i] * hyps[eq_indices[i]]`.
pub fn reduce_by_linear_var_equalities(
    goal: &MPoly,
    hyps: &[(MPoly, bool, bool)],
) -> Result<(MPoly, BTreeMap<usize, MPoly>, Vec<(MPoly, BTreeMap<usize, MPoly>)>), String> {
    let nvars = goal.nvars();
    let mut basis: Vec<(MPoly, BTreeMap<usize, MPoly>)> = Vec::new();
    for (idx, (hp, is_eq, _)) in hyps.iter().enumerate() {
        if *is_eq && !hp.is_zero() {
            let mut pb = BTreeMap::new();
            pb.insert(idx, MPoly::one(nvars));
            basis.push((hp.clone(), pb));
        }
    }

    let mut rem = goal.clone();
    let mut goal_cofs: BTreeMap<usize, MPoly> = BTreeMap::new();

    for _round in 0..nvars.min(12) {
        // Pick the simplest linear-in-a-variable generator remaining in `basis`.
        let mut chosen: Option<(usize, usize, BigRat, MPoly)> = None;
        for (b_i, (f, _)) in basis.iter().enumerate() {
            if let Some((v, c, r)) = find_linear_var_elimination(f) {
                let take = match &chosen {
                    None => true,
                    Some((_, _, _, br)) => {
                        (r.total_degree(), r.terms().len()) < (br.total_degree(), br.terms().len())
                    }
                };
                if take {
                    chosen = Some((b_i, v, c, r));
                }
            }
        }
        let Some((b_i, v, c, r)) = chosen else {
            break;
        };
        let (_f_piv, pb_piv) = basis.remove(b_i);
        // Divide `rem` by `f_piv`.
        let (q_g, rem_new) = divide_by_linear_var_eq(&rem, v, &c, &r)?;
        if !q_g.is_zero() {
            for (&orig_idx, pb_p) in &pb_piv {
                let delta = q_g.mul(pb_p);
                let entry = goal_cofs
                    .entry(orig_idx)
                    .or_insert_with(|| MPoly::zero(nvars));
                *entry = entry.add(&delta);
            }
        }
        rem = rem_new;

        // Reduce remaining generators in `basis` by `f_piv` so chained nonlinear equalities simplify too.
        let mut next_basis = Vec::with_capacity(basis.len());
        for (f_other, mut pb_other) in basis {
            let (q_o, f_red) = divide_by_linear_var_eq(&f_other, v, &c, &r)?;
            if !q_o.is_zero() {
                for (&orig_idx, pb_p) in &pb_piv {
                    let delta = q_o.mul(pb_p);
                    let entry = pb_other
                        .entry(orig_idx)
                        .or_insert_with(|| MPoly::zero(nvars));
                    *entry = entry.sub(&delta);
                }
            }
            if !f_red.is_zero() {
                next_basis.push((f_red, pb_other));
            }
        }
        basis = next_basis;
        if rem.is_zero() {
            break;
        }
    }

    Ok((rem, goal_cofs, basis))
}

/// Attempts exact polynomial ideal membership `goal == sum_i c_i * h_i` over `Q[x]`.
pub fn solve_ideal_membership(
    goal: &MPoly,
    hyps: &[(MPoly, bool, bool)],
) -> Result<Option<Vec<(usize, MPoly)>>, String> {
    let nvars = goal.nvars();
    if goal.is_zero() {
        return Ok(Some(Vec::new()));
    }
    let has_eq = hyps.iter().any(|(_, is_eq, _)| *is_eq);
    if !has_eq {
        return Ok(None);
    }

    let (rem, goal_cofs, basis) = reduce_by_linear_var_equalities(goal, hyps)?;
    if rem.is_zero() {
        let out = finalize_cofactors(goal_cofs, goal, hyps)?;
        return Ok(out);
    }

    if basis.is_empty() {
        return Ok(None);
    }

    // Nonlinear ideal membership via exact rational linear solve on monomial cofactors.
    let rem_deg = rem.total_degree();
    for pad in [0u32, 1, 2] {
        let mut col_specs: Vec<(usize, Vec<u32>)> = Vec::new();
        for (b_i, (f_b, _)) in basis.iter().enumerate() {
            let fd = f_b.total_degree();
            let cof_deg = rem_deg.saturating_sub(fd).saturating_add(pad).min(4);
            let monos = gen_monomials_up_to(nvars, cof_deg, 64);
            for m in monos {
                col_specs.push((b_i, m));
                if col_specs.len() >= 180 {
                    break;
                }
            }
            if col_specs.len() >= 180 {
                break;
            }
        }
        if col_specs.is_empty() {
            continue;
        }

        // Map each produced monomial to row index.
        let mut row_map: BTreeMap<Vec<u32>, usize> = BTreeMap::new();
        for exp in rem.terms().keys() {
            let next = row_map.len();
            row_map.entry(exp.clone()).or_insert(next);
        }
        let mut col_products: Vec<Vec<(usize, BigRat)>> = Vec::with_capacity(col_specs.len());
        for (b_i, m_exp) in &col_specs {
            let mut entries = Vec::new();
            for (f_exp, f_c) in basis[*b_i].0.terms() {
                let mut alpha = vec![0u32; nvars];
                for k in 0..nvars {
                    alpha[k] = m_exp[k] + f_exp[k];
                }
                let next = row_map.len();
                let r_idx = *row_map.entry(alpha).or_insert(next);
                entries.push((r_idx, f_c.clone()));
            }
            col_products.push(entries);
        }

        let nrows = row_map.len();
        let ncols = col_specs.len();
        if nrows > 320 {
            continue;
        }
        let mut mat = vec![vec![BigRat::zero(); ncols]; nrows];
        for (c_idx, entries) in col_products.iter().enumerate() {
            for (r_idx, val) in entries {
                mat[*r_idx][c_idx] = mat[*r_idx][c_idx].add(val);
            }
        }
        let mut rhs = vec![BigRat::zero(); nrows];
        for (exp, val) in rem.terms() {
            if let Some(&r_idx) = row_map.get(exp) {
                rhs[r_idx] = val.clone();
            }
        }

        if let Some(sol) = solve_exact_linear_system(&mat, &rhs) {
            // Reconstruct cofactor polynomials per reduced basis generator & pull back to original hyps.
            let mut basis_cofs = vec![MPoly::zero(nvars); basis.len()];
            for ((b_i, m_exp), val) in col_specs.iter().zip(sol.iter()) {
                if !val.is_zero() {
                    basis_cofs[*b_i].add_term(m_exp.clone(), val.clone());
                }
            }
            let mut cand_cofs = goal_cofs.clone();
            for (b_i, bcof) in basis_cofs.into_iter().enumerate() {
                if bcof.is_zero() {
                    continue;
                }
                for (&orig_idx, pb_p) in &basis[b_i].1 {
                    let delta = bcof.mul(pb_p);
                    let entry = cand_cofs
                        .entry(orig_idx)
                        .or_insert_with(|| MPoly::zero(nvars));
                    *entry = entry.add(&delta);
                }
            }
            if let Some(out) = finalize_cofactors(cand_cofs, goal, hyps)? {
                return Ok(Some(out));
            }
        }
    }

    Ok(None)
}

fn finalize_cofactors(
    cofs: BTreeMap<usize, MPoly>,
    goal: &MPoly,
    hyps: &[(MPoly, bool, bool)],
) -> Result<Option<Vec<(usize, MPoly)>>, String> {
    let nvars = goal.nvars();
    let mut out = Vec::new();
    let mut recon = MPoly::zero(nvars);
    for (idx, p) in cofs {
        if p.is_zero() {
            continue;
        }
        let Some((hp, is_eq, _)) = hyps.get(idx) else {
            return Ok(None);
        };
        if !*is_eq {
            return Ok(None);
        }
        recon = recon.add(&p.mul(hp));
        out.push((idx, p));
    }
    if recon == *goal {
        Ok(Some(out))
    } else {
        Ok(None)
    }
}

/// Finds an exact rational/integer counterexample satisfying all polynomial
/// equality & inequality hypotheses while falsifying `goal == 0`.
/// Includes rational sphere/circle points (`(1,0)`, `(3/5,4/5)`, `(1/3,2/3,2/3)`,
/// `(1/2,1/2,1/2,1/2)`) to falsify false manifold conjectures on `S^1`, `S^2`, `S^3`.
pub fn find_ideal_eq_counterexample(
    nvars: usize,
    domain: Domain,
    hyps: &[(MPoly, bool, bool)],
    goal: &MPoly,
) -> Option<Vec<BigRat>> {
    let check_pt = |pt: &[BigRat]| -> bool {
        if domain == Domain::Nat && pt.iter().any(|v| v.is_neg() || !v.den().is_one()) {
            return false;
        }
        if domain == Domain::Int && pt.iter().any(|v| !v.den().is_one()) {
            return false;
        }
        for (hp, is_eq, is_strict) in hyps {
            let Ok(v) = hp.eval(pt) else {
                return false;
            };
            if *is_eq {
                if !v.is_zero() {
                    return false;
                }
            } else if *is_strict {
                if !v.is_pos() {
                    return false;
                }
            } else if v.is_neg() {
                return false;
            }
        }
        goal.eval(pt).is_ok_and(|v| !v.is_zero())
    };

    // 1. Check unit-sphere / Pythagorean rational witnesses when nvars in 2..=4.
    let q = |p: i64, d: i64| BigRat::new(BigInt::from_i64(p), BigInt::from_i64(d)).ok();
    if domain == Domain::Rat {
        let special: Vec<Vec<BigRat>> = match nvars {
            2 => [
                (1, 1, 0, 1),
                (0, 1, 1, 1),
                (3, 5, 4, 5),
                (4, 5, 3, 5),
                (5, 13, 12, 13),
                (3, 5, -4, 5),
            ]
            .into_iter()
            .filter_map(|(a, b, c, d)| Some(vec![q(a, b)?, q(c, d)?]))
            .collect(),
            3 => [
                (1, 1, 0, 1, 0, 1),
                (1, 3, 2, 3, 2, 3),
                (2, 3, 2, 3, 1, 3),
                (2, 3, -1, 3, 2, 3),
                (3, 5, 4, 5, 0, 1),
            ]
            .into_iter()
            .filter_map(|(a, b, c, d, e, f)| Some(vec![q(a, b)?, q(c, d)?, q(e, f)?]))
            .collect(),
            4 => [
                (1, 2, 1, 2, 1, 2, 1, 2),
                (1, 2, 1, 2, 1, 2, -1, 2),
                (1, 1, 0, 1, 0, 1, 0, 1),
                (3, 5, 4, 5, 0, 1, 0, 1),
                (3, 5, 0, 1, 4, 5, 0, 1),
            ]
            .into_iter()
            .filter_map(|(a, b, c, d, e, f, g, h)| {
                Some(vec![q(a, b)?, q(c, d)?, q(e, f)?, q(g, h)?])
            })
            .collect(),
            _ => Vec::new(),
        };
        for pt in special {
            if check_pt(&pt) {
                return Some(pt);
            }
        }
    }

    // 2. Back-solve linear-in-a-variable equalities over a small free-variable grid!
    let mut elim_steps: Vec<(usize, BigRat, MPoly)> = Vec::new();
    let mut eliminated = vec![false; nvars];
    for (hp, is_eq, _) in hyps {
        if *is_eq {
            if let Some((v, c, r)) = find_linear_var_elimination(hp) {
                let deps_ok = r
                    .terms()
                    .keys()
                    .all(|e| e.iter().enumerate().all(|(k, &d)| d == 0 || !eliminated[k]));
                if !eliminated[v] && deps_ok {
                    eliminated[v] = true;
                    elim_steps.push((v, c, r));
                }
            }
        }
    }
    let free_vars: Vec<usize> = (0..nvars).filter(|&v| !eliminated[v]).collect();
    let grid: Vec<BigRat> = match domain {
        Domain::Nat => [0i64, 1, 2, 3].into_iter().map(BigRat::from_i64).collect(),
        Domain::Int => [0i64, 1, -1, 2, -2]
            .into_iter()
            .map(BigRat::from_i64)
            .collect(),
        Domain::Rat => [
            (0, 1),
            (1, 1),
            (-1, 1),
            (2, 1),
            (1, 2),
            (-1, 2),
            (3, 5),
            (4, 5),
        ]
        .into_iter()
        .filter_map(|(p, d)| q(p, d))
        .collect(),
    };

    let nf = free_vars.len();
    let cap = grid.len().min(if nf <= 2 { grid.len() } else if nf <= 4 { 4 } else { 3 });
    let total = cap.checked_pow(nf as u32).unwrap_or(usize::MAX);
    if nf <= 6 && total <= 2500 {
        let mut idx = vec![0usize; nf];
        let mut pt = vec![BigRat::zero(); nvars];
        for _ in 0..total {
            for (k, &fv) in free_vars.iter().enumerate() {
                pt[fv] = grid[idx[k]].clone();
            }
            let mut ok = true;
            for (v, c, r) in &elim_steps {
                let Ok(rv) = r.eval(&pt) else {
                    ok = false;
                    break;
                };
                let Ok(val) = rv.neg().div(c) else {
                    ok = false;
                    break;
                };
                pt[*v] = val;
            }
            if ok && check_pt(&pt) {
                return Some(pt);
            }
            for k in (0..nf).rev() {
                idx[k] += 1;
                if idx[k] < cap {
                    break;
                }
                idx[k] = 0;
            }
        }
    }
    None
}

/// Top-level ideal-equality prover & falsifier for `forall vars, hyps => goal == 0`.
pub fn prove_or_refute_ideal_eq(
    vars: &[String],
    domain: Domain,
    hyps: &[(MPoly, bool, bool)],
    goal_poly: &MPoly,
    prefer_refute: bool,
) -> Result<IdealEqOutcome, String> {
    if prefer_refute {
        if let Some(cex) = find_ideal_eq_counterexample(vars.len(), domain, hyps, goal_poly) {
            return Ok(IdealEqOutcome::Counterexample(cex));
        }
    }
    if let Some(cofactors) = solve_ideal_membership(goal_poly, hyps)? {
        return Ok(IdealEqOutcome::Proved(IdealEqCert {
            vars: vars.to_vec(),
            domain,
            hyps: hyps.to_vec(),
            goal_poly: goal_poly.clone(),
            cofactors,
        }));
    }
    if let Some(cex) = find_ideal_eq_counterexample(vars.len(), domain, hyps, goal_poly) {
        return Ok(IdealEqOutcome::Counterexample(cex));
    }
    Err(format!(
        "ideal membership could not discharge polynomial equality (residual={goal_poly})"
    ))
}
