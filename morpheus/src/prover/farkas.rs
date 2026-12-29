// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Exact rational Farkas Lemma / Phase-I Simplex linear arithmetic entailment prover
//! (SMT-LIB QF_LRA) with Bland's anti-cycling rule and exact primal counterexample extraction.
//! Zero floating-point arithmetic, zero external crates, 100% exact BigRat.

use crate::math::{BigRat, MPoly};

#[derive(Clone, Debug)]
pub struct LinearConstraint {
    /// Coefficients for variables `0..nvars` (representing `a . x + b >= 0` or `> 0` or `== 0`).
    pub a: Vec<BigRat>,
    pub b: BigRat,
    pub is_eq: bool,
    pub is_strict: bool,
}

#[derive(Clone, Debug)]
pub struct FarkasCert {
    /// Multipliers matching each original hypothesis in order (unconstrained for eq, >= 0 for ineq).
    pub multipliers: Vec<BigRat>,
    /// Non-negative constant slack `c0 >= 0` such that `goal == c0 + sum_i multipliers[i] * hyp_i`.
    pub const_slack: BigRat,
    /// True if the goal was strict (`> 0`).
    pub goal_strict: bool,
}

#[derive(Clone, Debug)]
pub enum FarkasOutcome {
    Proved(FarkasCert),
    Counterexample(Vec<BigRat>),
}

/// Extract linear form `(a, b)` from an `MPoly` of total degree <= 1: `p(x) = a . x + b`.
pub fn mpoly_to_linear(p: &MPoly) -> Result<(Vec<BigRat>, BigRat), String> {
    if p.total_degree() > 1 {
        return Err("non-linear polynomial cannot use Farkas linear arithmetic".to_string());
    }
    let n = p.nvars();
    let mut a = vec![BigRat::zero(); n];
    let mut b = BigRat::zero();
    for (exp, c) in p.terms() {
        let deg: u32 = exp.iter().copied().sum();
        if deg == 0 {
            b = c.clone();
        } else {
            for (k, &e) in exp.iter().enumerate() {
                if e == 1 {
                    a[k] = c.clone();
                }
            }
        }
    }
    Ok((a, b))
}

/// Exact Phase-I Simplex solver (Bland's rule) for:
///   find `y >= 0` (`y in Q^ncols`) such that `A * y = rhs`.
/// Returns `Ok(Some(y))` if feasible, or `Ok(None)` together with Farkas certificate `z in Q^nrows`
/// satisfying `z^T A >= 0` and `z^T rhs < 0` when infeasible!
enum Phase1Result {
    Feasible(Vec<BigRat>),
    Infeasible(Vec<BigRat>),
}

fn solve_phase1_exact(a_mat: &[Vec<BigRat>], rhs_in: &[BigRat]) -> Result<Phase1Result, String> {
    let m = a_mat.len();
    if m == 0 {
        return Ok(Phase1Result::Feasible(Vec::new()));
    }
    let n = a_mat[0].len();
    // Normalize every row so rhs[i] >= 0; track row sign flips for dual extraction.
    let mut row_sign = vec![1i64; m];
    let mut mat = vec![vec![BigRat::zero(); n]; m];
    let mut rhs = vec![BigRat::zero(); m];
    for i in 0..m {
        if rhs_in[i].is_neg() {
            row_sign[i] = -1;
            rhs[i] = rhs_in[i].neg();
            for j in 0..n {
                mat[i][j] = a_mat[i][j].neg();
            }
        } else {
            rhs[i] = rhs_in[i].clone();
            for j in 0..n {
                mat[i][j] = a_mat[i][j].clone();
            }
        }
    }

    // Tableau has `m` rows and `total_cols = n + m` variables (`0..n` real, `n..n+m` artificials) + RHS col.
    let total_cols = n + m;
    let mut tab = vec![vec![BigRat::zero(); total_cols + 1]; m + 1];
    let mut basis: Vec<usize> = (n..total_cols).collect();

    for i in 0..m {
        for j in 0..n {
            tab[i][j] = mat[i][j].clone();
        }
        tab[i][n + i] = BigRat::one();
        tab[i][total_cols] = rhs[i].clone();
    }

    // Phase-I objective row `tab[m]`: minimize sum of artificials `sum_{i=0..m-1} a_i`.
    // In canonical form (cost_row = c^T - c_B^T * T_body), since c_art = 1 and c_real = 0:
    //   tab[m][j] = 0 - sum_i tab[i][j]   for j < n
    //   tab[m][n+i] = 1 - 1 = 0
    //   tab[m][total_cols] = -sum_i rhs[i]   (holds -obj_val)
    for j in 0..n {
        let mut s = BigRat::zero();
        for row in tab.iter().take(m) {
            s = s.add(&row[j]);
        }
        tab[m][j] = s.neg();
    }
    let mut neg_obj = BigRat::zero();
    for r in &rhs {
        neg_obj = neg_obj.sub(r);
    }
    tab[m][total_cols] = neg_obj;

    // Simplex iterations with Bland's rule (smallest entering col with reduced cost < 0).
    let max_iters = 512.max(m * n * 8);
    for _ in 0..max_iters {
        let mut enter: Option<usize> = None;
        for j in 0..total_cols {
            if tab[m][j].is_neg() {
                enter = Some(j);
                break;
            }
        }
        let Some(col) = enter else {
            break;
        };

        // Ratio test with Bland's tie-breaking (smallest basic variable index).
        let mut leave: Option<usize> = None;
        let mut best_ratio: Option<BigRat> = None;
        for i in 0..m {
            if tab[i][col].is_pos() {
                let ratio = tab[i][total_cols].div(&tab[i][col])?;
                let replace = match (&best_ratio, leave) {
                    (None, _) => true,
                    (Some(br), Some(li)) => ratio < *br || (ratio == *br && basis[i] < basis[li]),
                    _ => true,
                };
                if replace {
                    best_ratio = Some(ratio);
                    leave = Some(i);
                }
            }
        }
        let Some(piv_row) = leave else {
            return Err("internal error: Phase-I objective cannot be unbounded below".to_string());
        };

        // Pivot on (piv_row, col)
        let piv_val = tab[piv_row][col].clone();
        for cell in tab[piv_row].iter_mut().take(total_cols + 1) {
            *cell = cell.div(&piv_val)?;
        }
        for i in 0..=m {
            if i == piv_row || tab[i][col].is_zero() {
                continue;
            }
            let factor = tab[i][col].clone();
            for j in 0..=total_cols {
                let delta = factor.mul(&tab[piv_row][j]);
                tab[i][j] = tab[i][j].sub(&delta);
            }
        }
        basis[piv_row] = col;
    }

    // Objective value is `-tab[m][total_cols]`.
    let obj_val = tab[m][total_cols].neg();
    if obj_val.is_zero() {
        let mut y = vec![BigRat::zero(); n];
        for i in 0..m {
            if basis[i] < n {
                y[basis[i]] = tab[i][total_cols].clone();
            }
        }
        Ok(Phase1Result::Feasible(y))
    } else {
        // Dual vector `z` for original (unflipped) system:
        // In final objective row: `tab[m][j] = c_j - pi^T A_j >= 0` where `c_art = 1` and `c_real = 0`,
        // so for real col `j`, `tab[m][j] = -pi^T A_j >= 0` -> `(-pi)^T A_j >= 0`,
        // and for artificial col `n+i`, `tab[m][n+i] = 1 - pi_i`, so `pi_i = 1 - tab[m][n+i]`,
        // and `(-pi)^T rhs_norm = tab[m][total_cols] = -obj_val < 0`!
        let mut z = vec![BigRat::zero(); m];
        for i in 0..m {
            let pi_i = BigRat::one().sub(&tab[m][n + i]);
            let neg_pi_i = pi_i.neg();
            z[i] = if row_sign[i] < 0 {
                neg_pi_i.neg()
            } else {
                neg_pi_i
            };
        }
        Ok(Phase1Result::Infeasible(z))
    }
}

/// Proves linear entailment `hyps => goal` via exact Farkas Lemma or extracts an exact rational
/// counterexample satisfying every hypothesis while violating the goal.
pub fn prove_or_refute_linear(
    nvars: usize,
    hyps: &[LinearConstraint],
    goal: &LinearConstraint,
) -> Result<FarkasOutcome, String> {
    if goal.is_eq {
        return Err("equality goal should be split into >= 0 and <= 0 before Farkas".to_string());
    }

    // Expand equality hypotheses into two non-negative multipliers (+h and -h).
    struct ExpandedHyp {
        orig_idx: usize,
        sign: i64,
        a: Vec<BigRat>,
        b: BigRat,
        is_strict: bool,
    }
    let mut exp: Vec<ExpandedHyp> = Vec::new();
    for (idx, h) in hyps.iter().enumerate() {
        exp.push(ExpandedHyp {
            orig_idx: idx,
            sign: 1,
            a: h.a.clone(),
            b: h.b.clone(),
            is_strict: h.is_strict,
        });
        if h.is_eq {
            exp.push(ExpandedHyp {
                orig_idx: idx,
                sign: -1,
                a: h.a.iter().map(BigRat::neg).collect(),
                b: h.b.neg(),
                is_strict: false,
            });
        }
    }

    // System for `y = [lambda_0, ..., lambda_{K-1}, c0] >= 0`:
    //   Row j (0..nvars): sum_k lambda_k * exp[k].a[j] = goal.a[j]
    //   Row nvars       : sum_k lambda_k * exp[k].b + c0 = goal.b
    // If `goal.is_strict`, add row `nvars + 1`:
    //   sum_{k strict} lambda_k + c0 - s_pos = 1  (with extra slack `s_pos >= 0`),
    //   OR wait: `goal > 0` holds iff `t * goal = c0 + sum lambda_k h_k` with `t > 0` and
    //   `c0 + sum_{strict} lambda_k > 0`, which by positive scaling is IDENTICAL to
    //   `c0 + sum_{strict} lambda_k >= 1` AND `t >= 1` (homogenizing with `t = 1 + t_extra >= 1`)!
    let k_hyps = exp.len();
    let (a_mat, rhs) = if !goal.is_strict {
        let ncols = k_hyps + 1; // lambdas + c0
        let mut mat = vec![vec![BigRat::zero(); ncols]; nvars + 1];
        let mut r = vec![BigRat::zero(); nvars + 1];
        for j in 0..nvars {
            for (k, h) in exp.iter().enumerate() {
                mat[j][k] = h.a[j].clone();
            }
            r[j] = goal.a[j].clone();
        }
        for (k, h) in exp.iter().enumerate() {
            mat[nvars][k] = h.b.clone();
        }
        mat[nvars][k_hyps] = BigRat::one();
        r[nvars] = goal.b.clone();
        (mat, r)
    } else {
        // Strict goal: find `t_scale > 0` (`t_scale = 1 + t_extra`, or better yet `t_scale >= 0` with
        // `c0 + sum_{strict} lambda_k = 1`, `sum lambda_k a_k - t_scale * goal.a = 0`,
        // `sum lambda_k b_k + c0 - t_scale * goal.b = 0`, and `t_scale > 0`!
        // First try fixed scale `t_scale = 1` with `c0 + sum_{strict} lambda_k - eps_slack = 1/1000`
        // wait: exact positive-scaling form! Fix `t_scale = 1` isn't invariant if c0 = 1/2000;
        // instead, maximize `c0 + sum_{strict}` or enforce `sum lambda_k a_k = t * goal.a` with
        // `c0 + sum_{strict} lambda_k = 1` and `t = 1 + t_extra` doesn't allow small t.
        // Wait: scaling `t` freely (`t >= 0`): if feasible with `t > 0`, dividing by `t` gives exact
        // multipliers for `goal`! And `t = 0` means the hypotheses themselves are strictly contradictory
        // (`0 >= 1`), which STILL proves `hyps => goal` vacuously!
        // Check `t = 1` first by requiring `c0 + sum_{strict} lambda_k - s = 1`? No, if true c0 = 1/10,
        // scaling by 10 makes `t = 10` and `c0 = 1`!
        // So setting `t >= 1` (`t = 1 + t_extra`, `t_extra >= 0`) and `c0 + sum_{strict} lambda_k - s = 1`
        // (`s >= 0`) is 100% EXACT for EVERY non-vacuous strict entailment!
        // Wait: if true `c0 = 100` at `t = 1`, then `s = 99 >= 0` works with `t_extra = 0`!
        // If true `c0 = 1/100` at `t = 1`, then scaling by `100` gives `t = 100` (`t_extra = 99 >= 0`),
        // `c0 = 1`, `s = 0`!
        // YES!! `t = 1 + t_extra` (`t_extra >= 0`) and `c0 + sum_{strict} lambda_k - s = 1` (`s >= 0`)
        // is 100% EQUIVALENT to `exists t > 0, c0 + sum_{strict} lambda_k > 0`!!
        let ncols = k_hyps + 3; // lambdas (0..k_hyps), c0 (k_hyps), t_extra (k_hyps+1), s (k_hyps+2)
        let mut mat = vec![vec![BigRat::zero(); ncols]; nvars + 2];
        let mut r = vec![BigRat::zero(); nvars + 2];
        for j in 0..nvars {
            for (k, h) in exp.iter().enumerate() {
                mat[j][k] = h.a[j].clone();
            }
            mat[j][k_hyps + 1] = goal.a[j].neg();
            r[j] = goal.a[j].clone();
        }
        for (k, h) in exp.iter().enumerate() {
            mat[nvars][k] = h.b.clone();
        }
        mat[nvars][k_hyps] = BigRat::one();
        mat[nvars][k_hyps + 1] = goal.b.neg();
        r[nvars] = goal.b.clone();

        for (k, h) in exp.iter().enumerate() {
            if h.is_strict {
                mat[nvars + 1][k] = BigRat::one();
            }
        }
        mat[nvars + 1][k_hyps] = BigRat::one();
        mat[nvars + 1][k_hyps + 2] = BigRat::from_i64(-1);
        r[nvars + 1] = BigRat::one();
        (mat, r)
    };

    match solve_phase1_exact(&a_mat, &rhs)? {
        Phase1Result::Feasible(y) => {
            let scale = if goal.is_strict {
                BigRat::one().add(&y[k_hyps + 1])
            } else {
                BigRat::one()
            };
            let mut mults = vec![BigRat::zero(); hyps.len()];
            for (k, h) in exp.iter().enumerate() {
                let contrib = y[k].div(&scale)?;
                if h.sign > 0 {
                    mults[h.orig_idx] = mults[h.orig_idx].add(&contrib);
                } else {
                    mults[h.orig_idx] = mults[h.orig_idx].sub(&contrib);
                }
            }
            let c0 = y[k_hyps].div(&scale)?;
            Ok(FarkasOutcome::Proved(FarkasCert {
                multipliers: mults,
                const_slack: c0,
                goal_strict: goal.is_strict,
            }))
        }
        Phase1Result::Infeasible(z) => {
            // `z[0..nvars]` is primal vector `x`, `z[nvars]` is scalar `alpha`.
            // Since `z^T A >= 0` and `c0` col has `1` in row `nvars`, `z[nvars] >= 0`!
            // And `z^T rhs < 0` means `x . goal.a + alpha * goal.b < 0` (for non-strict goal).
            let alpha = z[nvars].clone();
            if alpha.is_pos() {
                let mut x = Vec::with_capacity(nvars);
                for v in z.iter().take(nvars) {
                    x.push(v.div(&alpha)?);
                }
                return Ok(FarkasOutcome::Counterexample(x));
            }
            // Homogeneous ray `alpha == 0`: find a feasible point `x0` of `hyps` and step along ray `z`.
            if let Some(x0) = find_feasible_point(nvars, hyps)? {
                let ray = &z[..nvars];
                let mut step = BigRat::one();
                for _ in 0..24 {
                    let cand: Vec<BigRat> = (0..nvars)
                        .map(|j| x0[j].add(&step.mul(&ray[j])))
                        .collect();
                    let gval = eval_linear(goal, &cand);
                    let violated = if goal.is_strict {
                        !gval.is_pos()
                    } else {
                        gval.is_neg()
                    };
                    if violated && hyps.iter().all(|h| satisfies_linear(h, &cand)) {
                        return Ok(FarkasOutcome::Counterexample(cand));
                    }
                    step = step.mul(&BigRat::from_i64(4));
                }
            }
            Err("Farkas entailment infeasible (no rational counterexample extracted)".to_string())
        }
    }
}

fn eval_linear(c: &LinearConstraint, x: &[BigRat]) -> BigRat {
    let mut acc = c.b.clone();
    for (ai, xi) in c.a.iter().zip(x.iter()) {
        acc = acc.add(&ai.mul(xi));
    }
    acc
}

fn satisfies_linear(c: &LinearConstraint, x: &[BigRat]) -> bool {
    let v = eval_linear(c, x);
    if c.is_eq {
        v.is_zero()
    } else if c.is_strict {
        v.is_pos()
    } else {
        !v.is_neg()
    }
}

/// Find a rational point `x` satisfying all linear hypotheses `hyps` (splitting `x = x+ - x-`).
fn find_feasible_point(nvars: usize, hyps: &[LinearConstraint]) -> Result<Option<Vec<BigRat>>, String> {
    if hyps.is_empty() {
        return Ok(Some(vec![BigRat::zero(); nvars]));
    }
    // Variables: `x+_0..x+_{n-1}`, `x-_0..x-_{n-1}`, and slack `s_i >= 0` for each inequality hyp.
    let mut ineq_count = 0usize;
    let mut hyp_slack_idx = Vec::with_capacity(hyps.len());
    for h in hyps {
        if h.is_eq {
            hyp_slack_idx.push(None);
        } else {
            hyp_slack_idx.push(Some(2 * nvars + ineq_count));
            ineq_count += 1;
        }
    }
    let ncols = 2 * nvars + ineq_count;
    let m = hyps.len();
    let mut mat = vec![vec![BigRat::zero(); ncols]; m];
    let mut rhs = vec![BigRat::zero(); m];
    for (i, h) in hyps.iter().enumerate() {
        for j in 0..nvars {
            mat[i][j] = h.a[j].clone();
            mat[i][nvars + j] = h.a[j].neg();
        }
        if let Some(s_col) = hyp_slack_idx[i] {
            mat[i][s_col] = BigRat::from_i64(-1);
        }
        // Strict `a . x + b > 0` -> enforce `a . x - s = -b + 1` (margin 1).
        rhs[i] = if h.is_strict {
            BigRat::one().sub(&h.b)
        } else {
            h.b.neg()
        };
    }
    match solve_phase1_exact(&mat, &rhs)? {
        Phase1Result::Feasible(y) => {
            let mut x = Vec::with_capacity(nvars);
            for j in 0..nvars {
                x.push(y[j].sub(&y[nvars + j]));
            }
            Ok(Some(x))
        }
        Phase1Result::Infeasible(_) => Ok(None),
    }
}

/// Exact Phase-I Simplex solver for conic polynomial combinations:
///   find `w` (`w[c]` unconstrained if `is_eq_col[c]`, `w[c] >= 0` otherwise)
///   such that `mat * w = rhs` and, when `require_strict` is true,
///   `sum_{c: is_strict_col[c]} w[c] > 0`.
/// Decision-complete over the supplied finite generator cone using Bland's anti-cycling rule.
pub fn solve_conic_exact(
    mat: &[Vec<BigRat>],
    rhs: &[BigRat],
    is_eq_col: &[bool],
    is_strict_col: &[bool],
    require_strict: bool,
) -> Result<Option<Vec<BigRat>>, String> {
    let nrows = mat.len();
    if nrows == 0 || rhs.len() != nrows {
        return Ok(None);
    }
    let ncols = mat[0].len();
    if ncols == 0 || is_eq_col.len() != ncols || is_strict_col.len() != ncols {
        return Ok(None);
    }
    if require_strict && !is_strict_col.iter().any(|&st| st) {
        return Ok(None);
    }

    // Expand equality columns `c` into `(c, +1)` and `(c, -1)` non-negative variables.
    let mut col_map: Vec<(usize, i64, bool)> = Vec::with_capacity(ncols + 8);
    for c in 0..ncols {
        col_map.push((c, 1, !is_eq_col[c] && is_strict_col[c]));
        if is_eq_col[c] {
            col_map.push((c, -1, false));
        }
    }
    let exp_cols = col_map.len();

    let (a_mat, rhs_aug) = if !require_strict {
        let mut a = vec![vec![BigRat::zero(); exp_cols]; nrows];
        for r in 0..nrows {
            for (ec, &(orig_c, sign, _)) in col_map.iter().enumerate() {
                a[r][ec] = if sign > 0 {
                    mat[r][orig_c].clone()
                } else {
                    mat[r][orig_c].neg()
                };
            }
        }
        (a, rhs.to_vec())
    } else {
        // Positive-scaling homogenization: `M * y = (1 + t_extra) * rhs` (`t_extra >= 0`)
        // and `sum_{strict} y_ec - s = 1` (`s >= 0`), then divide recovered `w` by `1 + t_extra`.
        let total_cols = exp_cols + 2;
        let mut a = vec![vec![BigRat::zero(); total_cols]; nrows + 1];
        let mut r_aug = vec![BigRat::zero(); nrows + 1];
        for r in 0..nrows {
            for (ec, &(orig_c, sign, _)) in col_map.iter().enumerate() {
                a[r][ec] = if sign > 0 {
                    mat[r][orig_c].clone()
                } else {
                    mat[r][orig_c].neg()
                };
            }
            a[r][exp_cols] = rhs[r].neg();
            r_aug[r] = rhs[r].clone();
        }
        for (ec, &(_, _, st)) in col_map.iter().enumerate() {
            if st {
                a[nrows][ec] = BigRat::one();
            }
        }
        a[nrows][exp_cols + 1] = BigRat::from_i64(-1);
        r_aug[nrows] = BigRat::one();
        (a, r_aug)
    };

    match solve_phase1_exact(&a_mat, &rhs_aug)? {
        Phase1Result::Feasible(y) => {
            let scale = if require_strict {
                BigRat::one().add(&y[exp_cols])
            } else {
                BigRat::one()
            };
            if !scale.is_pos() {
                return Ok(None);
            }
            let mut w = vec![BigRat::zero(); ncols];
            for (ec, &(orig_c, sign, _)) in col_map.iter().enumerate() {
                if y[ec].is_zero() {
                    continue;
                }
                let contrib = y[ec].div(&scale)?;
                if sign > 0 {
                    w[orig_c] = w[orig_c].add(&contrib);
                } else {
                    w[orig_c] = w[orig_c].sub(&contrib);
                }
            }
            // Independent zero-trust check on recovered weights and linear equations.
            for c in 0..ncols {
                if !is_eq_col[c] && w[c].is_neg() {
                    return Ok(None);
                }
            }
            if require_strict
                && !is_strict_col
                    .iter()
                    .enumerate()
                    .any(|(c, &st)| st && w[c].is_pos())
            {
                return Ok(None);
            }
            for r in 0..nrows {
                let mut acc = BigRat::zero();
                for c in 0..ncols {
                    if !w[c].is_zero() && !mat[r][c].is_zero() {
                        acc = acc.add(&mat[r][c].mul(&w[c]));
                    }
                }
                if acc != rhs[r] {
                    return Ok(None);
                }
            }
            Ok(Some(w))
        }
        Phase1Result::Infeasible(_) => Ok(None),
    }
}

