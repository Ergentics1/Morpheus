// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Exact Rational Sum-of-Squares (SOS), Symmetric Order Cone, Positivstellensatz,
//! Putinar Ideal-Augmented SOS, Artin Hilbert-17th Multiplier, and Counterexample-Guided
//! Falsifier for `Morpheus-AutoProver-v0.4`.
//!
//! Architecture (strict LCF separation):
//! - Search heuristics (`f64` Jacobi eigendecomposition + Dykstra alternating projection)
//!   are strictly UNTRUSTED and live solely in this module.
//! - Every returned `SosCert` consists exclusively of EXACT `BigRat` / `MPoly` terms and is
//!   independently re-verified from scratch by the small trusted kernel (`kernel.rs`) and
//!   compiled to standalone universal Lean 4.36.0 proofs (`lean_emit.rs`).

use crate::lang::{Domain, Env, PropExpr, RelOp, expr_to_mpoly};
use crate::math::{BigInt, BigRat, MPoly, Poly, RatMatrix};
use std::collections::{BTreeMap, BTreeSet};

/// One term `coeff * (prod_{idx in hyp_mask} hyp_idx(x)) * poly(x)^2` with `coeff > 0`.
#[derive(Clone, Debug)]
pub struct SosTerm {
    pub coeff: BigRat,
    /// Indices into the non-negative hypothesis polynomials (or diff-vars in `SymmetricOrder`).
    pub hyp_mask: Vec<usize>,
    pub poly: MPoly,
}

#[derive(Clone, Debug)]
pub enum SosStrategy {
    OrthantCone,
    UnivariateSos,
    MultivariateSos,
    SymmetricOrderCone,
    CyclicOrderCone,
    PositivstellensatzCone,
    PutinarIdealSos,
    PosMultPositivstellensatz,
    ArtinHilbert17,
}

impl SosStrategy {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::OrthantCone => "orthant_cone",
            Self::UnivariateSos => "univariate_sos",
            Self::MultivariateSos => "multivariate_sos",
            Self::SymmetricOrderCone => "symmetric_order_cone",
            Self::CyclicOrderCone => "cyclic_order_cone",
            Self::PositivstellensatzCone => "positivstellensatz_cone",
            Self::PutinarIdealSos => "putinar_ideal_sos",
            Self::PosMultPositivstellensatz => "pos_mult_positivstellensatz",
            Self::ArtinHilbert17 => "artin_hilbert17",
        }
    }
}

#[derive(Clone, Debug)]
pub enum SosCertKind {
    /// `goal_poly == sum_k coeff_k * (prod_{i in hyp_mask_k} hyp_i) * poly_k^2`.
    Direct {
        terms: Vec<SosTerm>,
    },
    /// Putinar ideal + quadratic-module certificate:
    /// `goal_poly == sum_{(j, cof)} cof * hyp_j + sum_k coeff_k * (prod_{i in hyp_mask_k} hyp_i) * poly_k^2`,
    /// where every `j` in `eq_cofactors` references an equality hypothesis (`hyp_j == 0`).
    IdealDirect {
        eq_cofactors: Vec<(usize, MPoly)>,
        terms: Vec<SosTerm>,
    },
    /// Positive-Multiplier Stengle / Positivstellensatz certificate (`v0.5`):
    /// `mult_poly` is strictly positive (`mult_poly == sum mult_terms > 0`), and
    /// `mult_poly * goal_poly == sum_{(j, cof)} cof * hyp_j + sum prod_terms` (`>= 0` or `> 0`),
    /// canceling `mult_poly > 0` unconditionally over ordered fields / integral domains.
    PosMult {
        mult_poly: MPoly,
        mult_terms: Vec<SosTerm>,
        eq_cofactors: Vec<(usize, MPoly)>,
        prod_terms: Vec<SosTerm>,
    },
    /// Nonnegative Difference-of-Squares Positive-Multiplier Positivstellensatz (`v0.5`):
    /// For non-strict `goal_poly >= 0`, `hyps[idx_a] = A >= 0`, `hyps[idx_b] = B >= 0`,
    /// `scale > 0`, `scale * (A - B) == goal_poly`, `mult_poly == sum mult_terms > 0`, and
    /// `mult_poly * (A + B) * goal_poly == sum_{(j, cof)} cof * hyp_j + sum prod_terms >= 0`.
    /// When `A + B == 0`, `A == B == 0` forces `goal_poly == 0`; when `A + B > 0`,
    /// canceling `mult_poly * (A + B) > 0` yields `goal_poly >= 0`.
    DiffSqPosMult {
        idx_a: usize,
        idx_b: usize,
        scale: BigRat,
        mult_poly: MPoly,
        mult_terms: Vec<SosTerm>,
        eq_cofactors: Vec<(usize, MPoly)>,
        prod_terms: Vec<SosTerm>,
    },
    /// `goal_poly` is fully S_n symmetric (when `terms_in_diffs_alt` is `None`) OR
    /// C_3 cyclic symmetric (when `terms_in_diffs_alt` is `Some`), hypotheses guarantee `x_i >= 0`,
    /// and under order-difference substitution `x_i = sum_{j=0..=i} u_j` (`u_j >= 0`),
    /// `goal_poly(x(u))` decomposes as exact non-negative cone SOS.
    SymmetricOrder {
        /// For each variable `i in 0..nvars`, the hypothesis index certifying `x_i >= 0` (or `None` if domain is Nat).
        nonneg_hyp_indices: Vec<Option<usize>>,
        /// Ordering `0 <= x_0 <= x_1 <= ... <= x_{n-1}`.
        terms_in_diffs: Vec<SosTerm>,
        /// For C_3 cyclic symmetry (`nvars == 3`): second branch `0 <= x_0 <= x_2 <= x_1`.
        terms_in_diffs_alt: Option<Vec<SosTerm>>,
    },
    /// Hilbert's 17th Problem / Artin rational SOS:
    /// `(sum_{v in mult_vars} x_v^2) * goal_poly == sum_k c_k * q_k^2` AND when all `v in mult_vars`
    /// vanish, the restricted polynomial equals `zero_branch_terms` (exact SOS >= 0).
    ArtinMultiplier {
        mult_vars: Vec<usize>,
        zero_branch_terms: Vec<SosTerm>,
        terms: Vec<SosTerm>,
    },
}

#[derive(Clone, Debug)]
pub struct SosCert {
    pub strategy: SosStrategy,
    pub nvars: usize,
    pub goal_strict: bool,
    pub kind: SosCertKind,
}

#[derive(Clone, Debug)]
pub enum SosOutcome {
    Proved(SosCert),
    Counterexample(Vec<BigRat>),
}

// ---------------------------------------------------------------------------
// 1. Fast Deterministic Counterexample-Guided Falsifier
// ---------------------------------------------------------------------------

/// Evaluates all polynomial hypotheses and tests if a candidate point violates `goal_poly >= 0` (or `> 0`).
fn is_counterexample(
    hyps: &[(MPoly, bool, bool)],
    goal_poly: &MPoly,
    goal_strict: bool,
    domain: Domain,
    pt: &[BigRat],
) -> bool {
    if domain == Domain::Nat && pt.iter().any(|x| !x.is_integer() || x.is_neg()) {
        return false;
    }
    if domain == Domain::Int && pt.iter().any(|x| !x.is_integer()) {
        return false;
    }
    for (hp, is_eq, is_strict) in hyps {
        let Ok(v) = hp.eval(pt) else {
            return false;
        };
        if *is_eq && !v.is_zero() {
            return false;
        }
        if !*is_eq && *is_strict && !v.is_pos() {
            return false;
        }
        if !*is_eq && !*is_strict && v.is_neg() {
            return false;
        }
    }
    let Ok(gv) = goal_poly.eval(pt) else {
        return false;
    };
    if goal_strict {
        !gv.is_pos()
    } else {
        gv.is_neg()
    }
}

/// Returns the exact maximum absolute rational coefficient of `poly` (or `None` if zero).
fn max_abs_coeff(poly: &MPoly) -> Option<BigRat> {
    let mut best: Option<BigRat> = None;
    for c in poly.terms().values() {
        let a = c.abs();
        if a.is_zero() {
            continue;
        }
        if best.as_ref().is_none_or(|b| a > *b) {
            best = Some(a);
        }
    }
    best
}

/// Exact symbolic partial derivative `d(poly)/d(x_var)` in `Q[x_0..x_{n-1}]`.
fn partial_deriv(poly: &MPoly, var: usize) -> MPoly {
    let mut out = MPoly::zero(poly.nvars());
    for (exp, c) in poly.terms() {
        let deg = exp[var];
        if deg > 0 {
            let mut next_exp = exp.clone();
            next_exp[var] = deg - 1;
            out.add_term(next_exp, c.mul(&BigRat::from_i64(i64::from(deg))));
        }
    }
    out
}

/// Fast untrusted `f64` evaluation of an already-normalized `MPoly` for search heuristics.
fn eval_mpoly_f64(poly: &MPoly, pt: &[f64]) -> f64 {
    let mut acc = 0.0f64;
    for (exp, c) in poly.terms() {
        let mut term = c.to_f64_approx();
        for (k, &e) in exp.iter().enumerate() {
            if e > 0 {
                term *= pt[k].powi(e as i32);
            }
        }
        acc += term;
    }
    acc
}

/// Exact Cauchy root-radius bound `1 + max |c_i / c_d|` for a non-zero univariate polynomial.
fn cauchy_root_bound(p: &Poly) -> BigRat {
    if p.degree() == 0 {
        return BigRat::one();
    }
    let lc = p.leading_coeff().abs();
    let mut max_r = BigRat::zero();
    for k in 0..p.degree() {
        if let Ok(r) = p.coeff(k).abs().div(&lc) {
            if r > max_r {
                max_r = r;
            }
        }
    }
    max_r.add(&BigRat::one())
}

/// Stage 0b: Exact univariate Sturm critical-point bisection falsifier.
/// Isolates real roots of `P'(x) = 0` using exact rational midpoints and tests exact `BigRat` evaluation.
fn find_univariate_critical_counterexample(
    hyps: &[(MPoly, bool, bool)],
    goal_poly: &MPoly,
    goal_strict: bool,
    domain: Domain,
) -> Option<Vec<BigRat>> {
    if domain != Domain::Rat {
        return None;
    }
    let p = goal_poly.to_univariate().ok()?;
    if p.is_zero() || p.degree() == 0 {
        return None;
    }
    let rad = cauchy_root_bound(&p);
    let big = rad.add(&BigRat::from_i64(2));
    for cand in [big.clone(), big.neg()] {
        let pt = vec![cand];
        if is_counterexample(hyps, goal_poly, goal_strict, domain, &pt) {
            return Some(pt);
        }
    }

    let dp = p.deriv();
    if dp.is_zero() {
        return None;
    }
    let dp_sf = dp.square_free().ok()?;
    if dp_sf.degree() == 1 {
        // Exact closed-form root `-b / a` of linear derivative!
        if let Ok(r) = dp_sf.coeff(0).neg().div(&dp_sf.coeff(1)) {
            let pt = vec![r];
            if is_counterexample(hyps, goal_poly, goal_strict, domain, &pt) {
                return Some(pt);
            }
        }
        return None;
    }

    let dr = cauchy_root_bound(&dp_sf);
    let lo0 = dr.neg();
    let hi0 = dr;
    let total_crit = dp_sf.sturm_count_interval(&lo0, &hi0).ok()?.count;
    if total_crit == 0 {
        return None;
    }

    let two = BigRat::from_i64(2);
    let mut stack: Vec<(BigRat, BigRat, usize)> = vec![(lo0, hi0, 0)];
    let mut nodes_visited = 0usize;
    while let Some((lo, hi, depth)) = stack.pop() {
        nodes_visited += 1;
        if nodes_visited > 256 {
            break;
        }
        let Ok(mid) = lo.add(&hi).div(&two) else {
            continue;
        };
        if is_counterexample(hyps, goal_poly, goal_strict, domain, std::slice::from_ref(&mid)) {
            return Some(vec![mid]);
        }
        if depth >= 28 {
            continue;
        }
        // Check exact root at midpoint or split into left/right subintervals containing critical points.
        let left_cnt = dp_sf
            .sturm_count_interval(&lo, &mid)
            .map(|c| c.count)
            .unwrap_or(0);
        let right_cnt = dp_sf
            .sturm_count_interval(&mid, &hi)
            .map(|c| c.count)
            .unwrap_or(0);
        if right_cnt > 0 {
            stack.push((mid.clone(), hi, depth + 1));
        }
        if left_cnt > 0 {
            stack.push((lo, mid, depth + 1));
        }
    }
    None
}

/// Stage 0c: Multivariate damped diagonal-Newton / Armijo descent falsifier with exact CF rational snap.
/// Strictly untrusted heuristic; every candidate is verified in exact `BigRat` arithmetic via `is_counterexample`.
fn find_multivariate_gradient_counterexample(
    nvars: usize,
    domain: Domain,
    hyps: &[(MPoly, bool, bool)],
    goal_poly: &MPoly,
    goal_strict: bool,
) -> Option<Vec<BigRat>> {
    if domain != Domain::Rat || nvars < 2 || nvars > 8 {
        return None;
    }
    let scale = max_abs_coeff(goal_poly)?;
    let p_norm = goal_poly.scale(&scale.inv().ok()?);
    let grad: Vec<MPoly> = (0..nvars).map(|k| partial_deriv(&p_norm, k)).collect();
    let hess_diag: Vec<MPoly> = (0..nvars).map(|k| partial_deriv(&grad[k], k)).collect();
    let nonneg_vars = find_nonneg_var_hyps(nvars, domain, hyps);

    let mut starts: Vec<Vec<f64>> = vec![
        vec![0.0; nvars],
        vec![0.5; nvars],
        vec![1.0; nvars],
        vec![-1.0; nvars],
    ];
    for k in 0..nvars {
        let mut e = vec![0.0; nvars];
        e[k] = 1.0;
        starts.push(e);
    }

    for mut x in starts {
        for (k, nn) in nonneg_vars.iter().enumerate() {
            if nn.is_some() && x[k] < 0.0 {
                x[k] = 0.0;
            }
        }
        let mut fx = eval_mpoly_f64(&p_norm, &x);
        if !fx.is_finite() {
            continue;
        }
        for _ in 0..64 {
            let mut g = vec![0.0f64; nvars];
            let mut step = vec![0.0f64; nvars];
            let mut g_norm2 = 0.0f64;
            for k in 0..nvars {
                g[k] = eval_mpoly_f64(&grad[k], &x);
                let hk = eval_mpoly_f64(&hess_diag[k], &x).abs();
                let denom = if hk > 1e-4 { hk } else { 1.0 };
                step[k] = -g[k] / denom;
                if nonneg_vars[k].is_some() && x[k] <= 0.0 && step[k] < 0.0 {
                    step[k] = 0.0;
                }
                g_norm2 += g[k] * g[k];
            }
            if !g_norm2.is_finite() || g_norm2 < 1e-24 {
                break;
            }
            let mut alpha = 1.0f64;
            let mut improved = false;
            for _ in 0..20 {
                let mut cand = vec![0.0f64; nvars];
                for k in 0..nvars {
                    let mut v = x[k] + alpha * step[k];
                    if nonneg_vars[k].is_some() && v < 0.0 {
                        v = 0.0;
                    }
                    cand[k] = v;
                }
                let fc = eval_mpoly_f64(&p_norm, &cand);
                if fc.is_finite() && fc < fx {
                    x = cand;
                    fx = fc;
                    improved = true;
                    break;
                }
                alpha *= 0.5;
            }
            if !improved {
                break;
            }
            if fx < -1e-14 || (goal_strict && fx <= 1e-14) {
                for &max_den in &[10i64, 100, 1000, 10000, 1_000_000] {
                    let pt: Vec<BigRat> = x
                        .iter()
                        .map(|&v| BigRat::from_f64_cf(v, max_den))
                        .collect();
                    if is_counterexample(hyps, goal_poly, goal_strict, domain, &pt) {
                        return Some(pt);
                    }
                }
            }
        }
        // Final snap check at converged stationary point
        for &max_den in &[10i64, 100, 1000, 10000, 1_000_000] {
            let pt: Vec<BigRat> = x
                .iter()
                .map(|&v| BigRat::from_f64_cf(v, max_den))
                .collect();
            if is_counterexample(hyps, goal_poly, goal_strict, domain, &pt) {
                return Some(pt);
            }
        }
    }
    None
}

fn find_poly_counterexample_grid(
    nvars: usize,
    domain: Domain,
    hyps: &[(MPoly, bool, bool)],
    goal_poly: &MPoly,
    goal_strict: bool,
) -> Option<Vec<BigRat>> {
    let grid: Vec<BigRat> = match domain {
        Domain::Nat => [0i64, 1, 2, 3, 4, 5]
            .into_iter()
            .map(BigRat::from_i64)
            .collect(),
        Domain::Int => [0i64, 1, -1, 2, -2, 3, -3]
            .into_iter()
            .map(BigRat::from_i64)
            .collect(),
        Domain::Rat => vec![
            BigRat::from_i64(0),
            BigRat::from_i64(1),
            BigRat::from_i64(-1),
            BigRat::from_i64(2),
            BigRat::from_i64(-2),
            BigRat::new(crate::math::BigInt::from_i64(1), crate::math::BigInt::from_i64(2))
                .unwrap_or_else(|_| BigRat::zero()),
            BigRat::new(crate::math::BigInt::from_i64(-1), crate::math::BigInt::from_i64(2))
                .unwrap_or_else(|_| BigRat::zero()),
            BigRat::from_i64(3),
            BigRat::from_i64(-3),
        ],
    };

    // 1. Diagonal & axis rays (fast O(n * |grid|) even for high nvars)
    for g in &grid {
        let diag = vec![g.clone(); nvars];
        if is_counterexample(hyps, goal_poly, goal_strict, domain, &diag) {
            return Some(diag);
        }
        for i in 0..nvars {
            let mut axis = vec![BigRat::zero(); nvars];
            axis[i] = g.clone();
            if is_counterexample(hyps, goal_poly, goal_strict, domain, &axis) {
                return Some(axis);
            }
        }
    }

    // 2. Full Cartesian grid for small dimensions (bounded to <= 2500 points)
    let small_grid: Vec<BigRat> = match domain {
        Domain::Nat => [0i64, 1, 2, 3].into_iter().map(BigRat::from_i64).collect(),
        Domain::Int => [0i64, 1, -1, 2, -2].into_iter().map(BigRat::from_i64).collect(),
        Domain::Rat => vec![
            BigRat::from_i64(0),
            BigRat::from_i64(1),
            BigRat::from_i64(-1),
            BigRat::from_i64(2),
            BigRat::new(crate::math::BigInt::from_i64(1), crate::math::BigInt::from_i64(2))
                .unwrap_or_else(|_| BigRat::zero()),
        ],
    };
    let max_pts = 2500usize;
    let total = small_grid.len().checked_pow(nvars as u32).unwrap_or(usize::MAX);
    if nvars <= 4 && total <= max_pts {
        let mut idx = vec![0usize; nvars];
        let mut pt = vec![BigRat::zero(); nvars];
        for _ in 0..total {
            for k in 0..nvars {
                pt[k] = small_grid[idx[k]].clone();
            }
            if is_counterexample(hyps, goal_poly, goal_strict, domain, &pt) {
                return Some(pt);
            }
            for k in (0..nvars).rev() {
                idx[k] += 1;
                if idx[k] < small_grid.len() {
                    break;
                }
                idx[k] = 0;
            }
        }
    }
    // Rational Pythagorean / sphere witnesses for equality-constrained manifold inequalities (S^1, S^2, S^3).
    if domain == Domain::Rat && hyps.iter().any(|(_, is_eq, _)| *is_eq) {
        let q = |p: i64, d: i64| BigRat::new(BigInt::from_i64(p), BigInt::from_i64(d)).ok();
        let sphere_pts: Vec<Vec<BigRat>> = match nvars {
            2 => [
                (3, 5, 4, 5),
                (4, 5, 3, 5),
                (5, 13, 12, 13),
                (3, 5, -4, 5),
            ]
            .into_iter()
            .filter_map(|(a, b, c, d)| Some(vec![q(a, b)?, q(c, d)?]))
            .collect(),
            3 => [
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
                (3, 5, 4, 5, 0, 1, 0, 1),
            ]
            .into_iter()
            .filter_map(|(a, b, c, d, e, f, g, h)| {
                Some(vec![q(a, b)?, q(c, d)?, q(e, f)?, q(g, h)?])
            })
            .collect(),
            _ => Vec::new(),
        };
        for pt in sphere_pts {
            if is_counterexample(hyps, goal_poly, goal_strict, domain, &pt) {
                return Some(pt);
            }
        }
    }
    None
}

/// Extracts an explicit linear-in-`v` binding `x_v = rhs(other_vars)` from `hp == 0`,
/// where `v` appears ONLY in a single degree-1 term `c * x_v` (`c != 0`) and nowhere else in `hp`.
fn extract_linear_var_binding(hp: &MPoly, prefer_free: &[bool]) -> Option<(usize, MPoly)> {
    let nvars = hp.nvars();
    if hp.terms().len() < 2 {
        return None;
    }
    for v in 0..nvars {
        if !prefer_free.get(v).copied().unwrap_or(false) {
            continue;
        }
        let mut lin_coeff: Option<BigRat> = None;
        let mut valid = true;
        let mut rest = MPoly::zero(nvars);
        for (exp, c) in hp.terms() {
            if exp[v] == 0 {
                rest.add_term(exp.clone(), c.clone());
            } else if exp[v] == 1 && exp.iter().sum::<u32>() == 1 {
                lin_coeff = Some(c.clone());
            } else {
                valid = false;
                break;
            }
        }
        if let (true, Some(c)) = (valid, lin_coeff) {
            if !c.is_zero() {
                if let Ok(neg_inv) = c.neg().inv() {
                    return Some((v, rest.scale(&neg_inv)));
                }
            }
        }
    }
    None
}

/// Stage 0d: Equality-eliminated & active-face rational counterexample falsifier for
/// high-dimensional (`2..=10` vars) semialgebraic refutations (e.g., Ward threshold sharpness).
/// Every returned witness is independently verified in exact `BigRat` arithmetic via `is_counterexample`.
fn find_active_face_counterexample(
    nvars: usize,
    domain: Domain,
    hyps: &[(MPoly, bool, bool)],
    goal_poly: &MPoly,
    goal_strict: bool,
) -> Option<Vec<BigRat>> {
    if domain != Domain::Rat || !(2..=10).contains(&nvars) || hyps.is_empty() {
        return None;
    }
    let mut is_free = vec![true; nvars];
    let mut raw_bindings: Vec<(usize, MPoly)> = Vec::new();

    // Pass 1: Mandatory explicit equalities (`x_v == rhs(others)`).
    for (hp, is_eq, _) in hyps {
        if *is_eq {
            if let Some((v, rhs)) = extract_linear_var_binding(hp, &is_free) {
                is_free[v] = false;
                raw_bindings.push((v, rhs));
            }
        }
    }

    // Pass 2: Candidate tight non-strict boundary faces (`h_i == 0`) to reduce free dimension to <= 4.
    for (hp, is_eq, is_strict) in hyps {
        if *is_eq || *is_strict {
            continue;
        }
        let free_cnt = is_free.iter().filter(|&&f| f).count();
        if free_cnt <= 3 {
            break;
        }
        if let Some((v, rhs)) = extract_linear_var_binding(hp, &is_free) {
            // Avoid creating a binding cycle against already-bound variables.
            let mut dep_ok = true;
            let mut test_bindings = raw_bindings.clone();
            test_bindings.push((v, rhs.clone()));
            let mut resolved = is_free.clone();
            resolved[v] = false;
            let mut rem = test_bindings.len();
            let mut done = vec![false; test_bindings.len()];
            while rem > 0 {
                let mut progressed = false;
                for (bi, (bv, brhs)) in test_bindings.iter().enumerate() {
                    if done[bi] {
                        continue;
                    }
                    let deps_ready = brhs.terms().keys().all(|exp| {
                        exp.iter()
                            .enumerate()
                            .all(|(k, &e)| e == 0 || resolved[k])
                    });
                    if deps_ready {
                        resolved[*bv] = true;
                        done[bi] = true;
                        rem -= 1;
                        progressed = true;
                    }
                }
                if !progressed {
                    dep_ok = false;
                    break;
                }
            }
            if dep_ok {
                is_free[v] = false;
                raw_bindings.push((v, rhs));
            }
        }
    }

    let free_vars: Vec<usize> = (0..nvars).filter(|&v| is_free[v]).collect();
    if free_vars.is_empty() || free_vars.len() > 4 {
        return None;
    }

    // Topological sort of `raw_bindings` so dependencies are evaluated before dependents.
    let mut resolved = is_free.clone();
    let mut ordered_bindings: Vec<(usize, MPoly)> = Vec::with_capacity(raw_bindings.len());
    let mut used = vec![false; raw_bindings.len()];
    while ordered_bindings.len() < raw_bindings.len() {
        let mut progressed = false;
        for (bi, (bv, brhs)) in raw_bindings.iter().enumerate() {
            if used[bi] {
                continue;
            }
            let deps_ready = brhs.terms().keys().all(|exp| {
                exp.iter()
                    .enumerate()
                    .all(|(k, &e)| e == 0 || resolved[k])
            });
            if deps_ready {
                resolved[*bv] = true;
                used[bi] = true;
                ordered_bindings.push((*bv, brhs.clone()));
                progressed = true;
            }
        }
        if !progressed {
            return None;
        }
    }

    let q = |p: i64, d: i64| BigRat::new(BigInt::from_i64(p), BigInt::from_i64(d)).ok();
    let grid: Vec<BigRat> = if free_vars.len() <= 3 {
        [(1, 2), (2, 3), (1, 1), (4, 3), (2, 1), (4, 1), (8, 1)]
            .into_iter()
            .filter_map(|(p, d)| q(p, d))
            .collect()
    } else {
        [(1, 2), (2, 3), (1, 1), (4, 3), (2, 1)]
            .into_iter()
            .filter_map(|(p, d)| q(p, d))
            .collect()
    };

    let fdim = free_vars.len();
    let total = grid.len().checked_pow(fdim as u32).unwrap_or(usize::MAX);
    if total > 1000 {
        return None;
    }
    let mut idx = vec![0usize; fdim];
    let mut pt = vec![BigRat::zero(); nvars];
    for _ in 0..total {
        for (pos, &fv) in free_vars.iter().enumerate() {
            pt[fv] = grid[idx[pos]].clone();
        }
        let mut eval_ok = true;
        for (bv, brhs) in &ordered_bindings {
            match brhs.eval(&pt) {
                Ok(val) => pt[*bv] = val,
                Err(_) => {
                    eval_ok = false;
                    break;
                }
            }
        }
        if eval_ok && is_counterexample(hyps, goal_poly, goal_strict, domain, &pt) {
            return Some(pt);
        }
        for pos in (0..fdim).rev() {
            idx[pos] += 1;
            if idx[pos] < grid.len() {
                break;
            }
            idx[pos] = 0;
        }
    }
    None
}

fn find_poly_counterexample_deep(
    nvars: usize,
    domain: Domain,
    hyps: &[(MPoly, bool, bool)],
    goal_poly: &MPoly,
    goal_strict: bool,
) -> Option<Vec<BigRat>> {
    // Stage 0b: Univariate exact Sturm critical-point isolation (catches tight off-grid minima)
    if nvars == 1 {
        if let Some(pt) =
            find_univariate_critical_counterexample(hyps, goal_poly, goal_strict, domain)
        {
            return Some(pt);
        }
    }
    // Stage 0c: Equality-eliminated & active-face rational counterexample falsifier
    if nvars >= 2 {
        if let Some(pt) =
            find_active_face_counterexample(nvars, domain, hyps, goal_poly, goal_strict)
        {
            return Some(pt);
        }
    }
    // Stage 0d: Multivariate damped diagonal-Newton descent + exact CF rational snap
    if nvars >= 2 {
        if let Some(pt) =
            find_multivariate_gradient_counterexample(nvars, domain, hyps, goal_poly, goal_strict)
        {
            return Some(pt);
        }
    }
    None
}

pub fn find_poly_counterexample(
    nvars: usize,
    domain: Domain,
    hyps: &[(MPoly, bool, bool)],
    goal_poly: &MPoly,
    goal_strict: bool,
) -> Option<Vec<BigRat>> {
    find_poly_counterexample_grid(nvars, domain, hyps, goal_poly, goal_strict)
        .or_else(|| find_poly_counterexample_deep(nvars, domain, hyps, goal_poly, goal_strict))
}

// ---------------------------------------------------------------------------
// 2. Orthant Cone Direct Decomposition (all coeffs >= 0 when vars >= 0)
// ---------------------------------------------------------------------------

/// Identifies for each variable `i` whether some hypothesis directly certifies `x_i >= 0` (or `> 0`),
/// or if domain is `Nat`.
fn find_nonneg_var_hyps(
    nvars: usize,
    domain: Domain,
    hyps: &[(MPoly, bool, bool)],
) -> Vec<Option<Option<usize>>> {
    // Inner `Some(None)` = guaranteed by Nat domain; `Some(Some(h_idx))` = guaranteed by hyp `h_idx`; `None` = unsigned.
    let mut out = vec![None; nvars];
    if domain == Domain::Nat {
        for slot in &mut out {
            *slot = Some(None);
        }
        return out;
    }
    for (h_idx, (hp, is_eq, _)) in hyps.iter().enumerate() {
        if *is_eq || hp.terms().len() != 1 {
            continue;
        }
        if let Some((exp, coeff)) = hp.terms().iter().next() {
            let sum_d: u32 = exp.iter().copied().sum();
            if sum_d == 1 && coeff.is_pos() {
                if let Some(v) = exp.iter().position(|&e| e == 1) {
                    if out[v].is_none() {
                        out[v] = Some(Some(h_idx));
                    }
                }
            }
        }
    }
    out
}

/// Decomposes a polynomial whose coefficients are all `>= 0` into `SosTerm`s whenever every
/// odd-exponent variable has a non-negativity certificate (`x_v >= 0`).
fn try_orthant_cone(
    poly: &MPoly,
    nonneg_vars: &[Option<Option<usize>>],
    hyps: &[(MPoly, bool, bool)],
    prefer_strict_hyp_powers: bool,
) -> Option<Vec<SosTerm>> {
    if !poly.all_coeffs_nonneg() {
        return None;
    }
    let nvars = poly.nvars();
    let mut terms = Vec::new();
    for (exp, coeff) in poly.terms() {
        if coeff.is_zero() {
            continue;
        }
        let mut hyp_mask = Vec::new();
        let mut half_exp = vec![0u32; nvars];
        let mut scale = coeff.clone();
        let can_all_strict = prefer_strict_hyp_powers
            && exp.iter().enumerate().all(|(v, &e)| {
                e == 0
                    || nonneg_vars[v]
                        .flatten()
                        .is_some_and(|hi| !hyps[hi].1 && hyps[hi].2)
            });
        for (v, &e) in exp.iter().enumerate() {
            if e > 0 && can_all_strict {
                let h_idx = nonneg_vars[v]?.unwrap();
                let c_h = hyps[h_idx].0.terms().values().next()?.clone();
                for _ in 0..e {
                    scale = scale.div(&c_h).ok()?;
                    hyp_mask.push(h_idx);
                }
            } else {
                half_exp[v] = e / 2;
                if e % 2 == 1 {
                    let cert = nonneg_vars[v]?;
                    if let Some(h_idx) = cert {
                        let c_h = hyps[h_idx].0.terms().values().next()?.clone();
                        scale = scale.div(&c_h).ok()?;
                        hyp_mask.push(h_idx);
                    } else {
                        return None;
                    }
                }
            }
        }
        let mut q = MPoly::zero(nvars);
        q.add_term(half_exp, BigRat::one());
        terms.push(SosTerm {
            coeff: scale,
            hyp_mask,
            poly: q,
        });
    }
    Some(terms)
}

/// Orthant decomposition when ALL variables `0..nvars` are known non-negative (`u_j >= 0`),
/// storing variable indices `j` directly in `hyp_mask`.
fn decompose_nonneg_orthant_direct(poly: &MPoly) -> Option<Vec<SosTerm>> {
    if !poly.all_coeffs_nonneg() {
        return None;
    }
    let nvars = poly.nvars();
    let mut terms = Vec::new();
    for (exp, coeff) in poly.terms() {
        if coeff.is_zero() {
            continue;
        }
        let mut mask = Vec::new();
        let mut half = vec![0u32; nvars];
        for (v, &e) in exp.iter().enumerate() {
            half[v] = e / 2;
            if e % 2 == 1 {
                mask.push(v);
            }
        }
        let mut q = MPoly::zero(nvars);
        q.add_term(half, BigRat::one());
        terms.push(SosTerm {
            coeff: coeff.clone(),
            hyp_mask: mask,
            poly: q,
        });
    }
    Some(terms)
}

// ---------------------------------------------------------------------------
// 3. Untrusted Jacobi Symmetric Eigendecomposition + Dykstra Gram SOS Search
// ---------------------------------------------------------------------------

/// Cyclic Jacobi symmetric eigendecomposition `A = Q * diag(eig) * Q^T` in pure safe Rust.
fn jacobi_eigh(a_in: &[Vec<f64>]) -> (Vec<f64>, Vec<Vec<f64>>) {
    let n = a_in.len();
    let mut a = a_in.to_vec();
    let mut q = vec![vec![0.0f64; n]; n];
    for (i, row) in q.iter_mut().enumerate() {
        row[i] = 1.0;
    }
    if n <= 1 {
        let eig = if n == 1 { vec![a[0][0]] } else { Vec::new() };
        return (eig, q);
    }
    for _sweep in 0..40 {
        let mut max_off = 0.0f64;
        for p in 0..n {
            for r in (p + 1)..n {
                let apq = a[p][r];
                if apq.abs() > max_off {
                    max_off = apq.abs();
                }
                if apq.abs() < 1e-14 {
                    continue;
                }
                let app = a[p][p];
                let arr = a[r][r];
                let tau = (arr - app) / (2.0 * apq);
                let t = if tau >= 0.0 {
                    1.0 / (tau + (1.0 + tau * tau).sqrt())
                } else {
                    -1.0 / (-tau + (1.0 + tau * tau).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;
                a[p][p] = app - t * apq;
                a[r][r] = arr + t * apq;
                a[p][r] = 0.0;
                a[r][p] = 0.0;
                for k in 0..n {
                    if k != p && k != r {
                        let akp = a[k][p];
                        let akr = a[k][r];
                        a[k][p] = c * akp - s * akr;
                        a[p][k] = a[k][p];
                        a[k][r] = s * akp + c * akr;
                        a[r][k] = a[k][r];
                    }
                    let qkp = q[k][p];
                    let qkr = q[k][r];
                    q[k][p] = c * qkp - s * qkr;
                    q[k][r] = s * qkp + c * qkr;
                }
            }
        }
        if max_off < 1e-13 {
            break;
        }
    }
    let eig = (0..n).map(|i| a[i][i]).collect();
    (eig, q)
}

/// Projects symmetric matrix `a` onto the PSD cone (`eig >= min_eig_floor`).
fn project_psd_f64(a: &[Vec<f64>], min_eig_floor: f64) -> (Vec<Vec<f64>>, f64) {
    let n = a.len();
    let (eig, q) = jacobi_eigh(a);
    let min_ev = eig.iter().copied().fold(f64::INFINITY, f64::min);
    let mut out = vec![vec![0.0f64; n]; n];
    for i in 0..n {
        for j in i..n {
            let mut s = 0.0f64;
            for k in 0..n {
                let ev = eig[k].max(min_eig_floor);
                if ev > 0.0 {
                    s += ev * q[i][k] * q[j][k];
                }
            }
            out[i][j] = s;
            out[j][i] = s;
        }
    }
    (out, min_ev)
}

/// Enumerates pruned monomial basis `v(x)` for `P(x)` using Newton-polytope bounding box
/// + homogeneity filter + parity-block detection.
fn build_gram_basis(poly: &MPoly) -> Vec<Vec<u32>> {
    let nvars = poly.nvars();
    let total_deg = poly.total_degree();
    if total_deg % 2 != 0 {
        return Vec::new();
    }
    let half_deg = total_deg / 2;
    let homog = poly.is_homogeneous();
    let mut max_per_var = vec![0u32; nvars];
    let mut min_per_var = vec![u32::MAX; nvars];
    for exp in poly.terms().keys() {
        for v in 0..nvars {
            max_per_var[v] = max_per_var[v].max(exp[v]);
            min_per_var[v] = min_per_var[v].min(exp[v]);
        }
    }
    let max_half: Vec<u32> = max_per_var.iter().map(|&m| m / 2).collect();
    let min_half: Vec<u32> = min_per_var
        .iter()
        .map(|&m| if m == u32::MAX { 0 } else { m.div_ceil(2) })
        .collect();

    // Multigraded Reznick Newton-Polytope hyperplanes: partition active variables by `max_per_var`;
    // whenever every term of `poly` has constant even total degree `2 * g_half` on a group `vs`,
    // every PSD Gram basis monomial `m` MUST satisfy `sum_{v in vs} m[v] == g_half`.
    let mut group_eqs: Vec<(Vec<usize>, u32)> = Vec::new();
    if !poly.terms().is_empty() {
        let mut by_max: BTreeMap<u32, Vec<usize>> = BTreeMap::new();
        for (v, &m) in max_per_var.iter().enumerate() {
            if m > 0 {
                by_max.entry(m).or_default().push(v);
            }
        }
        if by_max.len() >= 2 {
            for vs in by_max.into_values() {
                let mut first_sum: Option<u32> = None;
                let mut uniform = true;
                for exp in poly.terms().keys() {
                    let s: u32 = vs.iter().map(|&v| exp[v]).sum();
                    match first_sum {
                        None => first_sum = Some(s),
                        Some(fs) if fs == s => {}
                        Some(_) => {
                            uniform = false;
                            break;
                        }
                    }
                }
                if uniform {
                    if let Some(s) = first_sum {
                        if s % 2 == 0 {
                            group_eqs.push((vs, s / 2));
                        }
                    }
                }
            }
        }
    }

    let mut basis = Vec::new();
    let mut cur = vec![0u32; nvars];
    fn rec(
        v: usize,
        nvars: usize,
        rem_deg: u32,
        homog: bool,
        min_half: &[u32],
        max_half: &[u32],
        group_eqs: &[(Vec<usize>, u32)],
        cur: &mut [u32],
        out: &mut Vec<Vec<u32>>,
    ) {
        if out.len() >= 36 {
            return;
        }
        // Early multigraded pruning: reject partial prefixes that overshoot or cannot reach a group target.
        for (vs, target) in group_eqs {
            let mut sum_so_far = 0u32;
            let mut max_rem = 0u32;
            for &gv in vs {
                if gv < v {
                    sum_so_far += cur[gv];
                } else {
                    max_rem += max_half[gv];
                }
            }
            if sum_so_far > *target || sum_so_far + max_rem < *target {
                return;
            }
        }
        if v == nvars {
            if !homog || rem_deg == 0 {
                out.push(cur.to_vec());
            }
            return;
        }
        let lo = min_half[v];
        let hi = max_half[v].min(rem_deg);
        for d in lo..=hi {
            cur[v] = d;
            rec(
                v + 1,
                nvars,
                rem_deg - d,
                homog,
                min_half,
                max_half,
                group_eqs,
                cur,
                out,
            );
        }
        cur[v] = 0;
    }
    rec(
        0,
        nvars,
        half_deg,
        homog,
        &min_half,
        &max_half,
        &group_eqs,
        &mut cur,
        &mut basis,
    );

    // Reznick's Newton Polytope Theorem: `m` can only appear in a PSD Gram basis if `2*m` lies in
    // `conv(supp(poly))`, so for every linear functional `c . e`, `min_{e in supp} c.e <= 2*(c.m) <= max_{e in supp} c.e`!
    if nvars <= 4 && !poly.terms().is_empty() {
        let mut dirs: Vec<Vec<i32>> = Vec::new();
        let mut cur_d = vec![0i32; nvars];
        fn gen_dirs(v: usize, nvars: usize, cur: &mut [i32], out: &mut Vec<Vec<i32>>) {
            if v == nvars {
                if cur.iter().any(|&c| c != 0) {
                    out.push(cur.to_vec());
                }
                return;
            }
            let vals: &[i32] = if nvars <= 3 { &[-2, -1, 0, 1, 2] } else { &[-1, 0, 1] };
            for &c in vals {
                cur[v] = c;
                gen_dirs(v + 1, nvars, cur, out);
            }
            cur[v] = 0;
        }
        gen_dirs(0, nvars, &mut cur_d, &mut dirs);

        let supp: Vec<&Vec<u32>> = poly.terms().keys().collect();
        let mut bounds: Vec<(i32, i32)> = Vec::with_capacity(dirs.len());
        for d in &dirs {
            let mut lo = i32::MAX;
            let mut hi = i32::MIN;
            for e in &supp {
                let mut dot = 0i32;
                for k in 0..nvars {
                    dot += d[k] * (e[k] as i32);
                }
                lo = lo.min(dot);
                hi = hi.max(dot);
            }
            bounds.push((lo, hi));
        }
        basis.retain(|m| {
            for (d, &(lo, hi)) in dirs.iter().zip(bounds.iter()) {
                let mut dot2 = 0i32;
                for k in 0..nvars {
                    dot2 += 2 * d[k] * (m[k] as i32);
                }
                if dot2 < lo || dot2 > hi {
                    return false;
                }
            }
            true
        });
    }

    // Iterative PSD zero-diagonal pruning: if `2*m` has no other pair `m_i + m_j = 2*m` in the
    // remaining basis (respecting parity blocks) and `poly.coeff(2*m) <= 0`, then `G[m, m] = 0`
    // is forced, which by PSD forces the entire row & column `m` of `G` to be 0 -> prune `m`!
    let ev_vars = even_in_vars(poly);
    loop {
        let mut counts: BTreeMap<Vec<u32>, usize> = BTreeMap::new();
        for i in 0..basis.len() {
            let pk_i = parity_key(&basis[i], &ev_vars);
            for j in i..basis.len() {
                if parity_key(&basis[j], &ev_vars) != pk_i {
                    continue;
                }
                let mut sum_m = vec![0u32; nvars];
                for k in 0..nvars {
                    sum_m[k] = basis[i][k] + basis[j][k];
                }
                *counts.entry(sum_m).or_insert(0) += 1;
            }
        }
        let prev_len = basis.len();
        basis.retain(|m| {
            let two_m: Vec<u32> = m.iter().map(|&e| 2 * e).collect();
            let unique = counts.get(&two_m).copied().unwrap_or(0) <= 1;
            if unique && !poly.coeff(&two_m).is_pos() {
                return false;
            }
            true
        });
        if basis.len() == prev_len {
            break;
        }
    }

    basis
}

/// Checks if every monomial in `poly` has even exponent in variable `v`.
fn even_in_vars(poly: &MPoly) -> Vec<bool> {
    let nvars = poly.nvars();
    let mut even = vec![true; nvars];
    for exp in poly.terms().keys() {
        for v in 0..nvars {
            if exp[v] % 2 != 0 {
                even[v] = false;
            }
        }
    }
    even
}

fn parity_key(exp: &[u32], even_vars: &[bool]) -> u64 {
    let mut mask = 0u64;
    for (v, &is_ev) in even_vars.iter().enumerate() {
        if is_ev && (exp[v] % 2 == 1) && v < 64 {
            mask |= 1u64 << v;
        }
    }
    mask
}

/// Exact Gram-matrix SOS synthesizer using exact dynamic-range normalization, parity-block
/// reduction, closed-form Frobenius affine projection, over-relaxed Douglas–Rachford splitting,
/// exact continued-fraction rational rounding, and exact `RatMatrix::psd_sum_of_squares` certification.
pub fn find_gram_sos(poly: &MPoly) -> Result<Option<Vec<SosTerm>>, String> {
    if poly.is_zero() {
        return Ok(Some(Vec::new()));
    }
    if poly.is_constant() {
        let c = poly.const_term();
        if c.is_pos() {
            return Ok(Some(vec![SosTerm {
                coeff: c,
                hyp_mask: Vec::new(),
                poly: MPoly::one(poly.nvars()),
            }]));
        }
        return Ok(None);
    }
    if poly.total_degree() % 2 != 0 {
        return Ok(None);
    }
    let Some(raw_scale) = max_abs_coeff(poly) else {
        return Ok(Some(Vec::new()));
    };
    let lo_thresh = BigRat::new(crate::math::BigInt::one(), crate::math::BigInt::from_i64(1024))?;
    let hi_thresh = BigRat::from_i64(1024);
    let scale = if raw_scale >= lo_thresh && raw_scale <= hi_thresh {
        BigRat::one()
    } else {
        raw_scale
    };
    let p_norm = if scale == BigRat::one() {
        poly.clone()
    } else {
        poly.scale(&scale.inv()?)
    };
    let Some(mut terms) = find_gram_sos_normalized(&p_norm)? else {
        return Ok(None);
    };
    if scale != BigRat::one() {
        for t in &mut terms {
            t.coeff = t.coeff.mul(&scale);
        }
    }
    Ok(Some(terms))
}

fn find_gram_sos_normalized(poly: &MPoly) -> Result<Option<Vec<SosTerm>>, String> {
    let basis = build_gram_basis(poly);
    let n = basis.len();
    if n == 0 || n > 36 {
        return Ok(None);
    }

    // Group basis indices into independent parity blocks when `poly` is even in some variables!
    let ev_vars = even_in_vars(poly);
    let mut block_map: BTreeMap<u64, Vec<usize>> = BTreeMap::new();
    for (i, m) in basis.iter().enumerate() {
        block_map.entry(parity_key(m, &ev_vars)).or_default().push(i);
    }
    let blocks: Vec<Vec<usize>> = block_map.into_values().collect();

    // Build monomial buckets `(b_idx, local_i, local_j)` (`local_i <= local_j`) summing to each monomial `alpha`.
    let nvars = poly.nvars();
    let mut buckets: BTreeMap<Vec<u32>, Vec<(usize, usize, usize)>> = BTreeMap::new();
    for (b_idx, blk) in blocks.iter().enumerate() {
        let bn = blk.len();
        for li in 0..bn {
            for lj in li..bn {
                let mut sum_m = vec![0u32; nvars];
                for k in 0..nvars {
                    sum_m[k] = basis[blk[li]][k] + basis[blk[lj]][k];
                }
                buckets.entry(sum_m).or_default().push((b_idx, li, lj));
            }
        }
    }

    // Check every non-zero term of `poly` is covered by at least one bucket.
    for exp in poly.terms().keys() {
        if !buckets.contains_key(exp) {
            return Ok(None);
        }
    }

    // Helper: closed-form Frobenius projection of block Gram matrices onto `A(G) = P`!
    let project_affine = |gs: &mut [Vec<Vec<f64>>]| {
        for (alpha, pairs) in &buckets {
            let target = poly.coeff(alpha).to_f64_approx();
            let mut cur = 0.0f64;
            let mut weight_sum = 0.0f64;
            for &(b, li, lj) in pairs {
                let w = if li == lj { 1.0 } else { 2.0 };
                cur += w * gs[b][li][lj];
                weight_sum += w;
            }
            let mu = (target - cur) / weight_sum;
            for &(b, li, lj) in pairs {
                gs[b][li][lj] += mu;
                gs[b][lj][li] = gs[b][li][lj];
            }
        }
    };

    // Helper: try rounding floating-point blocks `gs` to exact `BigRat` and verifying exact PSD!
    let try_round_exact = |gs: &[Vec<Vec<f64>>]| -> Result<Option<Vec<SosTerm>>, String> {
        for &max_den in &[1i64, 2, 4, 6, 12, 24, 60, 120, 1000, 10_000, 1_000_000, 100_000_000] {
            let mut q_blocks: Vec<Vec<Vec<BigRat>>> = blocks
                .iter()
                .map(|blk| vec![vec![BigRat::zero(); blk.len()]; blk.len()])
                .collect();
            for (alpha, pairs) in &buckets {
                let target = poly.coeff(alpha);
                if pairs.len() == 1 {
                    let (b, li, lj) = pairs[0];
                    let val = if li == lj {
                        target
                    } else {
                        target.div(&BigRat::from_i64(2))?
                    };
                    q_blocks[b][li][lj] = val.clone();
                    q_blocks[b][lj][li] = val;
                } else {
                    // Pick diagonal entry as pivot whenever available so off-diagonals stay sparse/clean!
                    let piv_pos = pairs.iter().position(|&(_, li, lj)| li == lj).unwrap_or(0);
                    let mut rem = target;
                    for (idx, &(b, li, lj)) in pairs.iter().enumerate() {
                        if idx == piv_pos {
                            continue;
                        }
                        let r = BigRat::from_f64_cf(gs[b][li][lj], max_den);
                        q_blocks[b][li][lj] = r.clone();
                        q_blocks[b][lj][li] = r.clone();
                        let contrib = if li == lj {
                            r
                        } else {
                            r.mul(&BigRat::from_i64(2))
                        };
                        rem = rem.sub(&contrib);
                    }
                    let (pb, pli, plj) = pairs[piv_pos];
                    let pval = if pli == plj {
                        rem
                    } else {
                        rem.div(&BigRat::from_i64(2))?
                    };
                    q_blocks[pb][pli][plj] = pval.clone();
                    q_blocks[pb][plj][pli] = pval;
                }
            }

            // Independently verify every block is exact PSD via pivoted rational LDL^T!
            let mut all_terms: Vec<SosTerm> = Vec::new();
            let mut all_ok = true;
            for (b_idx, qm) in q_blocks.iter().enumerate() {
                let mat = RatMatrix::from_rows(qm.clone())?;
                match mat.psd_sum_of_squares()? {
                    Some(rank1) => {
                        let blk = &blocks[b_idx];
                        for (c, vec_row) in rank1 {
                            let mut q_poly = MPoly::zero(nvars);
                            for (local_i, coeff) in vec_row.into_iter().enumerate() {
                                if !coeff.is_zero() {
                                    q_poly.add_term(basis[blk[local_i]].clone(), coeff);
                                }
                            }
                            if !q_poly.is_zero() {
                                all_terms.push(SosTerm {
                                    coeff: c,
                                    hyp_mask: Vec::new(),
                                    poly: q_poly,
                                });
                            }
                        }
                    }
                    None => {
                        all_ok = false;
                        break;
                    }
                }
            }
            if all_ok {
                return Ok(Some(all_terms));
            }
        }
        Ok(None)
    };

    // Fast path 0: unique / canonical zero-initialized affine projection (solves all unique-Gram & many quadratic forms in 1 step!)
    let mut gs: Vec<Vec<Vec<f64>>> = blocks
        .iter()
        .map(|blk| vec![vec![0.0f64; blk.len()]; blk.len()])
        .collect();
    project_affine(&mut gs);
    if let Some(terms) = try_round_exact(&gs)? {
        return Ok(Some(terms));
    }

    // Over-relaxed Douglas-Rachford splitting between PSD cone and affine subspace `A(G) = P`:
    //   Y = P_PSD(Z),   X = P_aff(2*Y - Z),   Z <- Z + rho * (X - Y).
    // Unlike vanilla Dykstra (which stalls at O(1/sqrt(k)) on tangent/rank-deficient PSD faces
    // like Motzkin and Vasile Cirtoaje), Douglas-Rachford converges to ~1e-15 in ~150 iterations!
    for &(init_diag, interior_eps) in &[(1.0f64, 0.0f64), (0.0f64, 0.0f64), (1.0f64, 2e-2f64)] {
        let mut z: Vec<Vec<Vec<f64>>> = blocks
            .iter()
            .map(|blk| {
                let bn = blk.len();
                let mut m = vec![vec![0.0f64; bn]; bn];
                if init_diag != 0.0 {
                    for (i, row) in m.iter_mut().enumerate() {
                        row[i] = init_diag;
                    }
                }
                m
            })
            .collect();
        let rho = 1.5f64;

        for iter in 0..500 {
            let eps = if iter < 120 { interior_eps } else { 0.0 };
            // 1. Y = P_PSD(Z)
            let mut y = Vec::with_capacity(blocks.len());
            for zb in &z {
                let (yb, _) = project_psd_f64(zb, eps);
                y.push(yb);
            }
            // 2. X = P_aff(2*Y - Z)
            let mut x: Vec<Vec<Vec<f64>>> = blocks
                .iter()
                .enumerate()
                .map(|(b, blk)| {
                    let bn = blk.len();
                    let mut m = vec![vec![0.0f64; bn]; bn];
                    for i in 0..bn {
                        for j in 0..bn {
                            m[i][j] = 2.0 * y[b][i][j] - z[b][i][j];
                        }
                    }
                    m
                })
                .collect();
            project_affine(&mut x);
            // 3. Z <- Z + rho * (X - Y)
            for b in 0..blocks.len() {
                let bn = blocks[b].len();
                for i in 0..bn {
                    for j in 0..bn {
                        z[b][i][j] += rho * (x[b][i][j] - y[b][i][j]);
                    }
                }
            }

            if iter % 15 == 14 || iter == 499 {
                let mut worst_ev = f64::INFINITY;
                for xb in &x {
                    let (ev, _) = jacobi_eigh(xb);
                    let m = ev.iter().copied().fold(f64::INFINITY, f64::min);
                    if m < worst_ev {
                        worst_ev = m;
                    }
                }
                if worst_ev >= -1e-7 {
                    if let Some(terms) = try_round_exact(&x)? {
                        return Ok(Some(terms));
                    }
                }
            }
        }
    }

    Ok(None)
}

// ---------------------------------------------------------------------------
// 4. Univariate Exact SOS (Square-Free Factoring + Degree-2/4/6 Gram SOS)
// ---------------------------------------------------------------------------

fn try_univariate_sos(poly: &MPoly) -> Result<Option<Vec<SosTerm>>, String> {
    if poly.nvars() != 1 {
        return Ok(None);
    }
    let uni = poly.to_univariate()?;
    if uni.is_zero() {
        return Ok(Some(Vec::new()));
    }
    if uni.degree() == 0 {
        return if uni.coeff(0).is_pos() {
            Ok(Some(vec![SosTerm {
                coeff: uni.coeff(0),
                hyp_mask: Vec::new(),
                poly: MPoly::one(1),
            }]))
        } else {
            Ok(None)
        };
    }
    if uni.degree() % 2 != 0 || !uni.leading_coeff().is_pos() {
        return Ok(None);
    }

    // Exact Yun square-free decomposition: pull out ALL even-multiplicity factors as exact squares!
    let (lc, factors) = uni.squarefree_decomp()?;
    let mut sq_factor = crate::math::Poly::from_i64_coeffs(&[1]);
    let mut odd_rem = crate::math::Poly::from_i64_coeffs(&[1]);
    for (fac, mult) in &factors {
        let half = (mult / 2) as u32;
        if half > 0 {
            sq_factor = sq_factor.mul(&fac.pow_u32(half));
        }
        if mult % 2 == 1 {
            odd_rem = odd_rem.mul(fac);
        }
    }
    odd_rem = odd_rem.scale(&lc);
    // If `odd_rem` has ANY real root, `poly` changes sign!
    if odd_rem.degree() > 0 && odd_rem.sturm_total_real()?.count > 0 {
        return Ok(None);
    }
    let sq_mp = MPoly::from_univariate(&sq_factor);
    let odd_mp = MPoly::from_univariate(&odd_rem);
    let Some(odd_terms) = find_gram_sos(&odd_mp)? else {
        return Ok(None);
    };
    let mut out = Vec::with_capacity(odd_terms.len());
    for t in odd_terms {
        out.push(SosTerm {
            coeff: t.coeff,
            hyp_mask: Vec::new(),
            poly: t.poly.mul(&sq_mp),
        });
    }
    Ok(Some(out))
}

/// Stage 2b (`v0.5.1`): Univariate Endpoint-Shifted Taylor Putinar SOS.
///
/// For any univariate polynomial `g(x)` and linear inequality hypothesis `h(x) >= 0` (or `> 0`)
/// of degree `1`, repeated exact Euclidean division `g(x) = sum_{k=0}^d alpha_k * h(x)^k`
/// yields an immediate LCF-checkable Putinar SOS whenever every shifted Taylor coefficient
/// `alpha_k >= 0`: `sum alpha_{2j} (h^j)^2 + h * sum alpha_{2j+1} (h^j)^2`.
fn try_univariate_shifted_taylor_sos(
    poly: &MPoly,
    hyps: &[(MPoly, bool, bool)],
) -> Result<Option<Vec<SosTerm>>, String> {
    if poly.nvars() != 1 || poly.is_zero() {
        return Ok(None);
    }
    let g_uni = poly.to_univariate()?;
    for (h_idx, (hp, is_eq, _is_strict)) in hyps.iter().enumerate() {
        if *is_eq || hp.total_degree() != 1 {
            continue;
        }
        let h_uni = hp.to_univariate()?;
        if h_uni.degree() != 1 {
            continue;
        }
        let mut cur = g_uni.clone();
        let mut coeffs: Vec<BigRat> = Vec::with_capacity(g_uni.degree() + 1);
        let mut all_nonneg = true;
        while !cur.is_zero() {
            let (q, rem) = cur.div_rem(&h_uni)?;
            let c = rem.coeff(0);
            if c.is_neg() {
                all_nonneg = false;
                break;
            }
            coeffs.push(c);
            cur = q;
        }
        if !all_nonneg || coeffs.is_empty() {
            continue;
        }
        let mut terms = Vec::new();
        let mut h_pow = MPoly::one(1);
        for (k, c) in coeffs.into_iter().enumerate() {
            if !c.is_zero() {
                let mask = if k % 2 == 1 { vec![h_idx] } else { Vec::new() };
                terms.push(SosTerm {
                    coeff: c,
                    hyp_mask: mask,
                    poly: h_pow.clone(),
                });
            }
            if k % 2 == 1 {
                h_pow = h_pow.mul(hp);
            }
        }
        if !terms.is_empty() {
            return Ok(Some(terms));
        }
    }
    Ok(None)
}

/// Stage 5a' (`v0.5.1`): Direct Hypothesis-Residual Gram SOS (`g = SOS + c * h_i` or `SOS + c * h_i * h_j`).
///
/// Handles shifted-discriminant Putinar inequalities (e.g. Kato-Fujita / Lei-Lin
/// `4b(a + by^2 - Dy) = (2by - D)^2 + (4ab - D^2) > 0`) where subtracting a positive multiple
/// of a linear or nonlinear inequality hypothesis leaves an exact Gram SOS residual.
fn try_hyp_residual_sos(
    poly: &MPoly,
    hyps: &[(MPoly, bool, bool)],
    goal_strict: bool,
) -> Result<Option<Vec<SosTerm>>, String> {
    let nvars = poly.nvars();
    let ineq_hyps: Vec<(usize, &MPoly, bool)> = hyps
        .iter()
        .enumerate()
        .filter_map(|(i, (hp, is_eq, is_strict))| {
            if !*is_eq && !hp.is_zero() {
                Some((i, hp, *is_strict))
            } else {
                None
            }
        })
        .collect();
    if ineq_hyps.is_empty() {
        return Ok(None);
    }

    let try_sub = |target: &MPoly,
                   mask: Vec<usize>,
                   h_prod: &MPoly,
                   c: BigRat|
     -> Result<Option<Vec<SosTerm>>, String> {
        if !c.is_pos() {
            return Ok(None);
        }
        let rem = target.sub(&h_prod.scale(&c));
        if rem.is_zero() {
            return Ok(Some(vec![SosTerm {
                coeff: c,
                hyp_mask: mask,
                poly: MPoly::one(nvars),
            }]));
        }
        if let Some(mut sos_terms) = find_gram_sos(&rem)? {
            sos_terms.push(SosTerm {
                coeff: c,
                hyp_mask: mask,
                poly: MPoly::one(nvars),
            });
            return Ok(Some(sos_terms));
        }
        Ok(None)
    };

    for &(i, hp, is_strict) in &ineq_hyps {
        if goal_strict && !is_strict && !poly.const_term().is_pos() {
            // Still allow if `rem` provides a positive constant term, handled by caller's `check_strict_ok`.
        }
        let mut scales: Vec<BigRat> = vec![BigRat::one()];
        // Infer natural scale from matching monomials present in both `poly` and `hp`.
        for (exp, hc) in hp.terms() {
            let gc = poly.coeff(exp);
            if !gc.is_zero() && !hc.is_zero() {
                if let Ok(ratio) = gc.div(hc) {
                    if ratio.is_pos() && !scales.contains(&ratio) && scales.len() < 6 {
                        scales.push(ratio);
                    }
                }
            }
        }
        for c in scales {
            if let Some(terms) = try_sub(poly, vec![i], hp, c)? {
                if !goal_strict || is_strict || terms.iter().any(|t| t.coeff.is_pos() && t.poly.is_constant() && !t.poly.const_term().is_zero() && t.hyp_mask.is_empty()) {
                    return Ok(Some(terms));
                }
            }
        }
    }

    // Pairwise product residual `g - c * h_i * h_j = SOS`
    if ineq_hyps.len() <= 8 {
        for a in 0..ineq_hyps.len() {
            for b in (a + 1)..ineq_hyps.len() {
                let (i, hi, si) = ineq_hyps[a];
                let (j, hj, sj) = ineq_hyps[b];
                let prod = hi.mul(hj);
                if prod.total_degree() > poly.total_degree() {
                    continue;
                }
                if let Some(terms) = try_sub(poly, vec![i, j], &prod, BigRat::one())? {
                    if !goal_strict || (si && sj) {
                        return Ok(Some(terms));
                    }
                }
            }
        }
    }
    Ok(None)
}

// ---------------------------------------------------------------------------
// 5. Symmetric Order Cone (Schur deg 3/4, Nesbitt, 3-var AM-GM, Symmetric IMO)
// ---------------------------------------------------------------------------

fn try_symmetric_order_cone(
    poly: &MPoly,
    nonneg_vars: &[Option<Option<usize>>],
) -> Result<Option<SosCert>, String> {
    let nvars = poly.nvars();
    let full_sym = (2..=4).contains(&nvars) && poly.is_symmetric();
    let cyclic3 = !full_sym && nvars == 3 && poly.is_cyclic_symmetric();
    if !full_sym && !cyclic3 {
        return Ok(None);
    }
    // Every variable must be certified >= 0
    let mut hyp_indices = Vec::with_capacity(nvars);
    for slot in nonneg_vars {
        let Some(opt_h) = slot else {
            return Ok(None);
        };
        hyp_indices.push(*opt_h);
    }

    // Primary ordering `0 <= x_0 <= x_1 <= ... <= x_{n-1}`:
    //   x_0 = u_0, x_1 = u_0 + u_1, ..., x_i = u_0 + u_1 + ... + u_i   with all u_j >= 0!
    let mut images = Vec::with_capacity(nvars);
    let mut running = MPoly::zero(nvars);
    for j in 0..nvars {
        running = running.add(&MPoly::var(nvars, j)?);
        images.push(running.clone());
    }
    let transformed = poly.substitute(&images, nvars)?;
    let primary_terms = if let Some(terms) = decompose_nonneg_orthant_direct(&transformed) {
        Some(terms)
    } else {
        find_gram_sos(&transformed)?
    };
    let Some(terms_in_diffs) = primary_terms else {
        return Ok(None);
    };

    if full_sym {
        return Ok(Some(SosCert {
            strategy: SosStrategy::SymmetricOrderCone,
            nvars,
            goal_strict: false,
            kind: SosCertKind::SymmetricOrder {
                nonneg_hyp_indices: hyp_indices,
                terms_in_diffs,
                terms_in_diffs_alt: None,
            },
        }));
    }

    // Cyclic C_3 second branch: `0 <= x_0 <= x_2 <= x_1` -> `x_0 = u_0, x_2 = u_0 + u_1, x_1 = u_0 + u_1 + u_2`!
    let u0 = MPoly::var(3, 0)?;
    let u01 = u0.add(&MPoly::var(3, 1)?);
    let u012 = u01.add(&MPoly::var(3, 2)?);
    let alt_images = vec![u0, u012, u01];
    let transformed_alt = poly.substitute(&alt_images, 3)?;
    let alt_terms = if let Some(terms) = decompose_nonneg_orthant_direct(&transformed_alt) {
        Some(terms)
    } else {
        find_gram_sos(&transformed_alt)?
    };
    let Some(terms_in_diffs_alt) = alt_terms else {
        return Ok(None);
    };

    Ok(Some(SosCert {
        strategy: SosStrategy::CyclicOrderCone,
        nvars,
        goal_strict: false,
        kind: SosCertKind::SymmetricOrder {
            nonneg_hyp_indices: hyp_indices,
            terms_in_diffs,
            terms_in_diffs_alt: Some(terms_in_diffs_alt),
        },
    }))
}

// ---------------------------------------------------------------------------
// 6. Positivstellensatz Quadratic Module `s_0 + sum_i h_i * s_i`
// ---------------------------------------------------------------------------

fn try_positivstellensatz_linear_hyps(
    poly: &MPoly,
    hyps: &[(MPoly, bool, bool)],
) -> Result<Option<Vec<SosTerm>>, String> {
    let Some(scale) = max_abs_coeff(poly) else {
        return Ok(Some(Vec::new()));
    };
    let p_norm = poly.scale(&scale.inv()?);
    let Some(mut terms) = try_positivstellensatz_linear_hyps_normalized(&p_norm, hyps)? else {
        return Ok(None);
    };
    for t in &mut terms {
        t.coeff = t.coeff.mul(&scale);
    }
    Ok(Some(terms))
}

fn try_positivstellensatz_linear_hyps_normalized(
    poly: &MPoly,
    hyps: &[(MPoly, bool, bool)],
) -> Result<Option<Vec<SosTerm>>, String> {
    let nvars = poly.nvars();
    let deg = poly.total_degree();
    if hyps.is_empty() || deg > 6 {
        return Ok(None);
    }

    // Collect non-equality hypotheses `h_i >= 0` of degree <= deg.
    let mut mult_specs: Vec<(Vec<usize>, MPoly, Vec<Vec<u32>>)> = Vec::new();
    // Base SOS block `s_0` (only if degree is even)
    if deg % 2 == 0 {
        let b0 = build_gram_basis(poly);
        if !b0.is_empty() && b0.len() <= 20 {
            mult_specs.push((Vec::new(), MPoly::one(nvars), b0));
        }
    }
    // Single-hypothesis blocks `h_i * s_i` where `deg - deg(h_i)` is even and >= 0
    for (h_idx, (hp, is_eq, _)) in hyps.iter().enumerate() {
        if *is_eq {
            continue;
        }
        let hd = hp.total_degree();
        if hd <= deg && (deg - hd) % 2 == 0 {
            let half = (deg - hd) / 2;
            let mut basis = Vec::new();
            let mut cur = vec![0u32; nvars];
            let homog = poly.is_homogeneous() && hp.is_homogeneous();
            fn gen_b(
                v: usize,
                nvars: usize,
                rem: u32,
                homog: bool,
                cur: &mut [u32],
                out: &mut Vec<Vec<u32>>,
            ) {
                if out.len() >= 15 {
                    return;
                }
                if v == nvars {
                    if !homog || rem == 0 {
                        out.push(cur.to_vec());
                    }
                    return;
                }
                for d in 0..=rem {
                    cur[v] = d;
                    gen_b(v + 1, nvars, rem - d, homog, cur, out);
                }
                cur[v] = 0;
            }
            gen_b(0, nvars, half, homog, &mut cur, &mut basis);
            if !basis.is_empty() {
                mult_specs.push((vec![h_idx], hp.clone(), basis));
            }
        }
    }
    if mult_specs.is_empty() {
        return Ok(None);
    }

    // Build exact linear equations matching `sum_b mult_b * v_b^T G_b v_b == poly`!
    // Each unknown is `(b, li, lj)` (`li <= lj`). Map each monomial `alpha` to `Vec<(b, li, lj, coeff)>`.
    let mut eqs: BTreeMap<Vec<u32>, Vec<(usize, usize, usize, BigRat)>> = BTreeMap::new();
    for (b_idx, (_, mult_p, basis)) in mult_specs.iter().enumerate() {
        let bn = basis.len();
        for li in 0..bn {
            for lj in li..bn {
                let w = if li == lj {
                    BigRat::one()
                } else {
                    BigRat::from_i64(2)
                };
                for (m_exp, m_c) in mult_p.terms() {
                    let mut alpha = vec![0u32; nvars];
                    for k in 0..nvars {
                        alpha[k] = m_exp[k] + basis[li][k] + basis[lj][k];
                    }
                    eqs.entry(alpha)
                        .or_default()
                        .push((b_idx, li, lj, m_c.mul(&w)));
                }
            }
        }
    }
    for exp in poly.terms().keys() {
        if !eqs.contains_key(exp) {
            return Ok(None);
        }
    }

    // Kaczmarz row projection onto affine constraints + Jacobi PSD projection on each block!
    let eq_list: Vec<(Vec<u32>, f64, Vec<(usize, usize, usize, f64)>)> = eqs
        .iter()
        .map(|(alpha, entries)| {
            let rhs = poly.coeff(alpha).to_f64_approx();
            let flt: Vec<(usize, usize, usize, f64)> = entries
                .iter()
                .map(|(b, i, j, c)| (*b, *i, *j, c.to_f64_approx()))
                .collect();
            (alpha.clone(), rhs, flt)
        })
        .collect();

    let mut gs: Vec<Vec<Vec<f64>>> = mult_specs
        .iter()
        .map(|(_, _, b)| {
            let bn = b.len();
            let mut m = vec![vec![0.0f64; bn]; bn];
            for (i, row) in m.iter_mut().enumerate() {
                row[i] = 0.5;
            }
            m
        })
        .collect();

    for iter in 0..250 {
        // Affine Kaczmarz sweeps
        for _ in 0..4 {
            for (_, rhs, entries) in &eq_list {
                let mut cur = 0.0f64;
                let mut norm2 = 0.0f64;
                for &(b, li, lj, c) in entries {
                    cur += c * gs[b][li][lj];
                    let sym_w = if li == lj { 1.0 } else { 0.5 };
                    norm2 += c * c * sym_w;
                }
                if norm2 > 1e-18 {
                    let step = (rhs - cur) / norm2;
                    for &(b, li, lj, c) in entries {
                        let sym_w = if li == lj { 1.0 } else { 0.5 };
                        gs[b][li][lj] += step * c * sym_w;
                        gs[b][lj][li] = gs[b][li][lj];
                    }
                }
            }
        }
        // PSD block projection
        let mut worst_ev = f64::INFINITY;
        for gb in &mut gs {
            let (proj, min_ev) = project_psd_f64(gb, 0.0);
            if min_ev < worst_ev {
                worst_ev = min_ev;
            }
            *gb = proj;
        }
        if iter % 10 == 9 && worst_ev >= -1e-6 {
            // Try exact continued-fraction rational rounding across all blocks and exact MPoly equality check!
            for &max_den in &[1i64, 2, 4, 6, 12, 24] {
                let mut terms = Vec::new();
                let mut recon = MPoly::zero(nvars);
                let mut all_psd = true;
                for (b_idx, (mask, mult_p, basis)) in mult_specs.iter().enumerate() {
                    let bn = basis.len();
                    let mut qm = vec![vec![BigRat::zero(); bn]; bn];
                    for i in 0..bn {
                        for j in i..bn {
                            let r = BigRat::from_f64_cf(gs[b_idx][i][j], max_den);
                            qm[i][j] = r.clone();
                            qm[j][i] = r;
                        }
                    }
                    let mat = RatMatrix::from_rows(qm)?;
                    let Some(rank1) = mat.psd_sum_of_squares()? else {
                        all_psd = false;
                        break;
                    };
                    for (c, vec_row) in rank1 {
                        let mut q_poly = MPoly::zero(nvars);
                        for (li, coeff) in vec_row.into_iter().enumerate() {
                            if !coeff.is_zero() {
                                q_poly.add_term(basis[li].clone(), coeff);
                            }
                        }
                        if !q_poly.is_zero() {
                            let sq = q_poly.mul(&q_poly).scale(&c).mul(mult_p);
                            recon = recon.add(&sq);
                            terms.push(SosTerm {
                                coeff: c,
                                hyp_mask: mask.clone(),
                                poly: q_poly,
                            });
                        }
                    }
                }
                if all_psd && recon == *poly {
                    return Ok(Some(terms));
                }
            }
        }
    }
    Ok(None)
}

// ---------------------------------------------------------------------------
// 6b. Exact Nonlinear Conic Combination & Putinar Ideal + Pairwise SOS (v0.4)
// ---------------------------------------------------------------------------

/// Exact rational conic combination over constant `+1`, variable squares `x_v^2`,
/// square-weighted hypotheses `x_v^2 * h_i`, arbitrary-degree hypotheses, pairwise
/// inequality products `h_i * h_j`, triple inequality products `h_i * h_j * h_k`,
/// and equality hypotheses `h_k == 0`, backed by exact Phase-I Simplex (`farkas::solve_conic_exact`)
/// for decision-complete nonnegative cone search when generators are linearly dependent.
fn try_conic_hyp_combination(
    poly: &MPoly,
    hyps: &[(MPoly, bool, bool)],
    goal_strict: bool,
) -> Result<Option<(Vec<(usize, MPoly)>, Vec<SosTerm>)>, String> {
    let nvars = poly.nvars();
    let deg = poly.total_degree();
    if hyps.is_empty() || deg > 8 {
        return Ok(None);
    }
    let max_hyp_deg = hyps
        .iter()
        .map(|(hp, _, _)| hp.total_degree())
        .max()
        .unwrap_or(0);
    // Permit degree-canceling conic combinations (e.g., degree-3 cavity/Citardauq hypotheses,
    // symbolic n-dependent McKay denominators, and degree-5/6 Ward-to-Citardauq edge bootstraps).
    let gen_deg = if deg <= 5 && max_hyp_deg <= 5 {
        (deg.max(max_hyp_deg) + 1).min(6).max(deg)
    } else {
        deg.max(max_hyp_deg).min(6).max(deg)
    };

    // Candidate generators: `(is_eq, hyp_mask, base_sq_poly, gen_poly)` where
    // `gen_poly == base_sq_poly^2 * prod_{idx in hyp_mask} hyps[idx]` for inequalities.
    let one = MPoly::one(nvars);
    let mut gens: Vec<(bool, Vec<usize>, MPoly, MPoly)> = Vec::new();
    // Constant `+1` generator (empty hyp_mask, strictly positive cone element).
    gens.push((false, Vec::new(), one.clone(), one.clone()));
    for (i, (hp, is_eq, _)) in hyps.iter().enumerate() {
        if !hp.is_zero() && hp.total_degree() <= gen_deg {
            gens.push((*is_eq, vec![i], one.clone(), hp.clone()));
        }
    }
    // Include single-variable squares `x_v^2` and square-weighted inequality hypotheses `x_v^2 * h_i`
    // (discharges e.g. `n*d - d^2 - 4*d - 2*k = h_nd + d^2` and `2*d^2*(k - j)` without extra hyps).
    if gen_deg >= 2 {
        let max_sq_vars = nvars.min(10);
        let mut sq_hyp_count = 0usize;
        for v in 0..max_sq_vars {
            let xv = MPoly::var(nvars, v)?;
            let xv2 = xv.mul(&xv);
            gens.push((false, Vec::new(), xv.clone(), xv2.clone()));
            for (i, (hp, is_eq, _)) in hyps.iter().enumerate() {
                if *is_eq || hp.is_zero() || sq_hyp_count >= 32 {
                    continue;
                }
                if 2 + hp.total_degree() <= gen_deg {
                    gens.push((false, vec![i], xv.clone(), xv2.mul(hp)));
                    sq_hyp_count += 1;
                }
            }
        }
    }
    // Include pairwise inequality products `h_i * h_j` (`i <= j`, `deg(h_i) + deg(h_j) <= gen_deg`).
    let mut pair_count = 0usize;
    for i in 0..hyps.len() {
        if hyps[i].1 || hyps[i].0.is_zero() {
            continue;
        }
        for j in i..hyps.len() {
            if hyps[j].1 || hyps[j].0.is_zero() {
                continue;
            }
            if hyps[i].0.total_degree() + hyps[j].0.total_degree() <= gen_deg {
                gens.push((false, vec![i, j], one.clone(), hyps[i].0.mul(&hyps[j].0)));
                pair_count += 1;
                if pair_count >= 120 {
                    break;
                }
            }
        }
        if pair_count >= 120 {
            break;
        }
    }
    // Include triple inequality products `h_i * h_j * h_k` (`i <= j <= k`, `sum deg <= gen_deg`)
    // for 3-factor monotone inequalities (e.g., Brualdi 3-cycle, n=3 secular pole alternation).
    let mut triple_count = 0usize;
    if gen_deg >= 3 && gen_deg <= 6 {
        for i in 0..hyps.len() {
            if hyps[i].1 || hyps[i].0.is_zero() {
                continue;
            }
            let di = hyps[i].0.total_degree();
            if di == 0 || di > gen_deg {
                continue;
            }
            for j in i..hyps.len() {
                if hyps[j].1 || hyps[j].0.is_zero() {
                    continue;
                }
                let dj = hyps[j].0.total_degree();
                if dj == 0 || di + dj > gen_deg {
                    continue;
                }
                let hij = hyps[i].0.mul(&hyps[j].0);
                for k in j..hyps.len() {
                    if hyps[k].1 || hyps[k].0.is_zero() {
                        continue;
                    }
                    let dk = hyps[k].0.total_degree();
                    if dk == 0 || di + dj + dk > gen_deg {
                        continue;
                    }
                    gens.push((false, vec![i, j, k], one.clone(), hij.mul(&hyps[k].0)));
                    triple_count += 1;
                    if triple_count >= 144 {
                        break;
                    }
                }
                if triple_count >= 144 {
                    break;
                }
            }
            if triple_count >= 144 {
                break;
            }
        }
    }
    // Include monomial-weighted inequality products `(prod of nonnegative single-var hyps) * h_j`
    // and `(prod of nonnegative single-var hyps) * h_lin * h_j` for variables active in `poly`
    // (closes multi-factor bootstrap chains like Ward-to-Citardauq in degree <= 6).
    if gen_deg >= 4 && gen_deg <= 6 {
        let mut active_vars = vec![false; nvars];
        for exp in poly.terms().keys() {
            for (v, &e) in exp.iter().enumerate() {
                if e > 0 {
                    active_vars[v] = true;
                }
            }
        }
        // Single-variable nonnegative hypotheses `c * x_v >= 0` (or `> 0`) for active variables.
        let mut var_hyps: Vec<(usize, MPoly)> = Vec::new();
        for (idx, (hp, is_eq, _)) in hyps.iter().enumerate() {
            if *is_eq || hp.terms().len() != 1 || hp.total_degree() != 1 {
                continue;
            }
            let (exp, c) = hp.terms().iter().next().unwrap();
            if c.is_pos() {
                if let Some(v) = exp.iter().position(|&e| e == 1) {
                    if active_vars[v] && var_hyps.len() < 5 {
                        var_hyps.push((idx, hp.clone()));
                    }
                }
            }
        }
        if !var_hyps.is_empty() {
            // Build degree-2 and degree-3 monomials of active nonnegative single-var hypotheses,
            // prioritizing distinct-variable (square-free) products like `n * sigma` and `n * sigma * delta`.
            let mut mono_weights: Vec<(Vec<usize>, MPoly)> = Vec::new();
            for a in 0..var_hyps.len() {
                for b in (a + 1)..var_hyps.len() {
                    let mab = var_hyps[a].1.mul(&var_hyps[b].1);
                    mono_weights.push((vec![var_hyps[a].0, var_hyps[b].0], mab.clone()));
                    if gen_deg >= 5 {
                        for c in (b + 1)..var_hyps.len() {
                            mono_weights.push((
                                vec![var_hyps[a].0, var_hyps[b].0, var_hyps[c].0],
                                mab.mul(&var_hyps[c].1),
                            ));
                        }
                    }
                }
            }
            for a in 0..var_hyps.len() {
                let maa = var_hyps[a].1.mul(&var_hyps[a].1);
                mono_weights.push((vec![var_hyps[a].0, var_hyps[a].0], maa.clone()));
                if gen_deg >= 5 {
                    for b in 0..var_hyps.len() {
                        if b != a && mono_weights.len() < 32 {
                            let mut mask = vec![var_hyps[a].0, var_hyps[a].0, var_hyps[b].0];
                            mask.sort_unstable();
                            mono_weights.push((mask, maa.mul(&var_hyps[b].1)));
                        }
                    }
                }
            }
            let single_var_set: BTreeSet<usize> = var_hyps.iter().map(|(i, _)| *i).collect();
            let lin_nonmono: Vec<usize> = hyps
                .iter()
                .enumerate()
                .filter(|(i, (hp, is_eq, _))| {
                    !*is_eq
                        && !single_var_set.contains(i)
                        && hp.total_degree() == 1
                        && !hp.is_zero()
                })
                .map(|(i, _)| i)
                .take(4)
                .collect();
            let mut weighted_count = 0usize;
            for (m_mask, m_poly) in &mono_weights {
                let md = m_poly.total_degree();
                for (j, (hj, is_eq, _)) in hyps.iter().enumerate() {
                    if *is_eq || hj.is_zero() || single_var_set.contains(&j) {
                        continue;
                    }
                    let dj = hj.total_degree();
                    if dj == 0 {
                        continue;
                    }
                    if md + dj <= gen_deg && weighted_count < 360 {
                        let mut mask = m_mask.clone();
                        mask.push(j);
                        mask.sort_unstable();
                        gens.push((false, mask, one.clone(), m_poly.mul(hj)));
                        weighted_count += 1;
                    }
                    for &li in &lin_nonmono {
                        if weighted_count >= 360 {
                            continue;
                        }
                        if md + dj + 1 <= gen_deg {
                            let mut mask = m_mask.clone();
                            mask.push(li);
                            mask.push(j);
                            mask.sort_unstable();
                            gens.push((
                                false,
                                mask,
                                one.clone(),
                                m_poly.mul(&hyps[li].0).mul(hj),
                            ));
                            weighted_count += 1;
                        }
                    }
                }
            }
        }
    }
    if gens.is_empty() {
        return Ok(None);
    }

    // Exact fixed-point nonnegative-cone deductive pruning:
    // Any monomial row `alpha` untouched by equality columns where `poly[alpha] == 0`
    // and all active inequality generators have the same sign forces those weights to `0`.
    let mut active = vec![true; gens.len()];
    loop {
        let mut monom_flags: BTreeMap<&Vec<u32>, (bool, bool, bool)> = BTreeMap::new();
        for (c_idx, (is_eq, _, _, gp)) in gens.iter().enumerate() {
            if !active[c_idx] {
                continue;
            }
            for (exp, coeff) in gp.terms() {
                let entry = monom_flags.entry(exp).or_insert((false, false, false));
                if *is_eq {
                    entry.0 = true;
                } else if coeff.is_pos() {
                    entry.1 = true;
                } else if coeff.is_neg() {
                    entry.2 = true;
                }
            }
        }
        // Check immediate infeasibility on target monomials of `poly`.
        for (exp, rhs_c) in poly.terms() {
            let (has_eq, has_pos, has_neg) =
                monom_flags.get(exp).copied().unwrap_or((false, false, false));
            if !has_eq && ((rhs_c.is_pos() && !has_pos) || (rhs_c.is_neg() && !has_neg)) {
                return Ok(None);
            }
        }
        let mut changed = false;
        for (c_idx, (is_eq, _, _, gp)) in gens.iter().enumerate() {
            if !active[c_idx] || *is_eq {
                continue;
            }
            let forced_zero = gp.terms().keys().any(|exp| {
                if !poly.coeff(exp).is_zero() {
                    return false;
                }
                let (has_eq, has_pos, has_neg) =
                    monom_flags.get(exp).copied().unwrap_or((false, false, false));
                !has_eq && (has_pos ^ has_neg)
            });
            if forced_zero {
                active[c_idx] = false;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let gens: Vec<(bool, Vec<usize>, MPoly, MPoly)> = gens
        .into_iter()
        .zip(active.into_iter())
        .filter_map(|(g, keep)| if keep { Some(g) } else { None })
        .collect();
    if gens.is_empty() {
        return Ok(None);
    }

    // Build exact monomial linear system `M * w = poly`.
    let mut row_map: BTreeMap<Vec<u32>, usize> = BTreeMap::new();
    for exp in poly.terms().keys() {
        let next = row_map.len();
        row_map.entry(exp.clone()).or_insert(next);
    }
    for (_, _, _, gp) in &gens {
        for exp in gp.terms().keys() {
            let next = row_map.len();
            row_map.entry(exp.clone()).or_insert(next);
        }
    }
    let nrows = row_map.len();
    let ncols = gens.len();
    if nrows == 0 || nrows > 320 {
        return Ok(None);
    }

    let mut mat = vec![vec![BigRat::zero(); ncols]; nrows];
    let mut is_eq_col = vec![false; ncols];
    let mut is_strict_col = vec![false; ncols];
    for (c_idx, (is_eq, mask, base_p, gp)) in gens.iter().enumerate() {
        is_eq_col[c_idx] = *is_eq;
        is_strict_col[c_idx] = !*is_eq
            && base_p.is_constant()
            && !base_p.const_term().is_zero()
            && mask
                .iter()
                .all(|&idx| hyps.get(idx).is_some_and(|(_, eq, st)| !*eq && *st));
        for (exp, coeff) in gp.terms() {
            if let Some(&r_idx) = row_map.get(exp) {
                mat[r_idx][c_idx] = mat[r_idx][c_idx].add(coeff);
            }
        }
    }
    let mut rhs = vec![BigRat::zero(); nrows];
    for (exp, coeff) in poly.terms() {
        if let Some(&r_idx) = row_map.get(exp) {
            rhs[r_idx] = coeff.clone();
        }
    }

    // Fast path: exact RREF solution when unique/directly nonnegative; fall back to
    // decision-complete Phase-I Simplex conic search whenever RREF hits a negative weight,
    // misses strictness under linear dependence, or fails.
    let valid_solution = |w: &[BigRat]| -> bool {
        let mut strict_ok = !goal_strict;
        for (c, wc) in w.iter().enumerate() {
            if !is_eq_col[c] && wc.is_neg() {
                return false;
            }
            if is_strict_col[c] && wc.is_pos() {
                strict_ok = true;
            }
        }
        strict_ok
    };

    let mut chosen: Option<Vec<BigRat>> = None;
    if let Some(sol) = crate::prover::ideal::solve_exact_linear_system(&mat, &rhs) {
        if valid_solution(&sol) {
            chosen = Some(sol);
        }
    }
    if chosen.is_none() && nrows <= 96 && ncols <= 160 {
        if let Some(sol) = crate::prover::farkas::solve_conic_exact(
            &mat,
            &rhs,
            &is_eq_col,
            &is_strict_col,
            goal_strict,
        )? {
            if valid_solution(&sol) {
                chosen = Some(sol);
            }
        }
    }

    let Some(sol) = chosen else {
        return Ok(None);
    };

    let mut eq_cofactors: Vec<(usize, MPoly)> = Vec::new();
    let mut terms: Vec<SosTerm> = Vec::new();
    let mut has_strict = false;
    let mut recon = MPoly::zero(nvars);

    for ((is_eq, mask, base_p, gp), w) in gens.into_iter().zip(sol.into_iter()) {
        if w.is_zero() {
            continue;
        }
        if is_eq {
            let idx = mask[0];
            let cp = MPoly::constant(nvars, w);
            recon = recon.add(&cp.mul(&gp));
            eq_cofactors.push((idx, cp));
        } else {
            if w.is_neg() {
                return Ok(None);
            }
            let all_strict = base_p.is_constant()
                && !base_p.const_term().is_zero()
                && mask
                    .iter()
                    .all(|&idx| hyps.get(idx).is_some_and(|(_, eq, st)| !*eq && *st));
            if all_strict {
                has_strict = true;
            }
            recon = recon.add(&gp.scale(&w));
            terms.push(SosTerm {
                coeff: w,
                hyp_mask: mask,
                poly: base_p,
            });
        }
    }

    if recon != *poly {
        return Ok(None);
    }
    if goal_strict && !has_strict {
        return Ok(None);
    }
    Ok(Some((eq_cofactors, terms)))
}

/// Exact synthetic division of `poly` by a degree-1 linear polynomial `lin_hyp`
/// (`c0 * x_p + rest`, `c0 != 0`). Returns `Some(quot)` iff `quot * lin_hyp == poly`.
fn exact_div_by_linear(poly: &MPoly, lin_hyp: &MPoly) -> Result<Option<MPoly>, String> {
    if lin_hyp.total_degree() != 1 || poly.is_zero() {
        return Ok(None);
    }
    let nvars = poly.nvars();
    let mut pivot: Option<(usize, BigRat)> = None;
    for (exp, coeff) in lin_hyp.terms() {
        let deg: u32 = exp.iter().copied().sum();
        if deg == 1 && !coeff.is_zero() {
            if let Some(v) = exp.iter().position(|&e| e == 1) {
                pivot = Some((v, coeff.clone()));
                break;
            }
        }
    }
    let Some((p, c0)) = pivot else {
        return Ok(None);
    };
    let c0_inv = c0.inv()?;
    let max_d = poly
        .terms()
        .keys()
        .map(|exp| exp[p])
        .max()
        .unwrap_or(0);
    if max_d == 0 {
        return Ok(None);
    }

    let mut rem = poly.clone();
    let mut quot = MPoly::zero(nvars);
    for d in (1..=max_d).rev() {
        let mut slice = MPoly::zero(nvars);
        for (exp, coeff) in rem.terms() {
            if exp[p] == d {
                let mut e2 = exp.clone();
                e2[p] = d - 1;
                slice.add_term(e2, coeff.mul(&c0_inv));
            }
        }
        if !slice.is_zero() {
            quot = quot.add(&slice);
            rem = rem.sub(&slice.mul(lin_hyp));
        }
    }
    if rem.is_zero() && quot.mul(lin_hyp) == *poly {
        Ok(Some(quot))
    } else {
        Ok(None)
    }
}

/// Promotes any single-monomial square `c * (k * prod x_v^{e_v})^2` whose variables
/// all carry strict-positive hypotheses `x_v > 0` into `c' * (prod h_v^{2*e_v}) * 1^2`,
/// enabling zero-approximation strict positivity certificates (`(a*x+b)^2 + (a*y)^2 > 0`).
fn promote_strict_monomial_squares(
    terms: &mut [SosTerm],
    hyps: &[(MPoly, bool, bool)],
    nonneg_vars: &[Option<Option<usize>>],
) {
    let nvars = if let Some(first) = terms.first() {
        first.poly.nvars()
    } else {
        return;
    };
    for t in terms.iter_mut() {
        if !t.coeff.is_pos() || t.poly.terms().len() != 1 {
            continue;
        }
        let all_mask_strict = t
            .hyp_mask
            .iter()
            .all(|&idx| hyps.get(idx).is_some_and(|(_, eq, st)| !*eq && *st));
        if !all_mask_strict {
            continue;
        }
        let Some((exp, c_mono)) = t.poly.terms().iter().next() else {
            continue;
        };
        let deg: u32 = exp.iter().copied().sum();
        if deg == 0 || c_mono.is_zero() {
            continue;
        }
        let mut extra_mask = Vec::new();
        let mut scale = t.coeff.mul(c_mono).mul(c_mono);
        let mut ok = true;
        for (v, &e) in exp.iter().enumerate() {
            if e == 0 {
                continue;
            }
            let Some(Some(h_idx)) = nonneg_vars.get(v).copied().flatten() else {
                ok = false;
                break;
            };
            if hyps[h_idx].1 || !hyps[h_idx].2 {
                ok = false;
                break;
            }
            let Some(c_h) = hyps[h_idx].0.terms().values().next() else {
                ok = false;
                break;
            };
            for _ in 0..(2 * e) {
                let Ok(next_s) = scale.div(c_h) else {
                    ok = false;
                    break;
                };
                scale = next_s;
                extra_mask.push(h_idx);
            }
            if !ok {
                break;
            }
        }
        if ok && scale.is_pos() {
            t.coeff = scale;
            t.hyp_mask.extend(extra_mask);
            t.poly = MPoly::one(nvars);
        }
    }
}

/// Peels exact linear inequality factors `h_i` (`h_i >= 0` or `h_i > 0`) from `poly`,
/// then certifies the remaining cofactor via shifted univariate expansion (`x = (h_lin + c)/a`),
/// conic linear combination, or Gram SOS (certifying multi-factor products such as
/// Varga closing arcs and secular pole alternation).
fn try_linear_hyp_factor_cone(
    poly: &MPoly,
    hyps: &[(MPoly, bool, bool)],
    goal_strict: bool,
) -> Result<Option<Vec<SosTerm>>, String> {
    let nvars = poly.nvars();
    if poly.is_zero() || hyps.is_empty() {
        return Ok(None);
    }

    let mut rem = poly.clone();
    let mut base_mask: Vec<usize> = Vec::new();
    let mut changed = true;
    while changed && rem.total_degree() >= 1 && base_mask.len() < 12 {
        changed = false;
        for (h_idx, (hp, is_eq, _)) in hyps.iter().enumerate() {
            if *is_eq || hp.total_degree() != 1 {
                continue;
            }
            if let Some(q) = exact_div_by_linear(&rem, hp)? {
                rem = q;
                base_mask.push(h_idx);
                changed = true;
                break;
            }
        }
    }
    if base_mask.is_empty() {
        return Ok(None);
    }

    let base_all_strict = base_mask
        .iter()
        .all(|&idx| hyps.get(idx).is_some_and(|(_, eq, st)| !*eq && *st));

    // Case 1: Remainder is a positive constant.
    if rem.is_constant() {
        let c = rem.const_term();
        if c.is_pos() && (!goal_strict || base_all_strict) {
            return Ok(Some(vec![SosTerm {
                coeff: c,
                hyp_mask: base_mask,
                poly: MPoly::one(nvars),
            }]));
        }
        return Ok(None);
    }

    // Case 2: Remainder is a conic combination of hypotheses (`d3 - d1 = (d3 - d2) + (d2 - d1)`).
    if let Some((sub_eq, sub_terms)) = try_conic_hyp_combination(&rem, hyps, false)? {
        if sub_eq.is_empty() && !sub_terms.is_empty() {
            let mut lifted = Vec::with_capacity(sub_terms.len());
            for mut t in sub_terms {
                let mut m = base_mask.clone();
                m.extend(t.hyp_mask);
                t.hyp_mask = m;
                lifted.push(t);
            }
            let strict_satisfied = !goal_strict
                || lifted.iter().any(|t| {
                    t.coeff.is_pos()
                        && t.poly.is_constant()
                        && !t.poly.const_term().is_zero()
                        && t.hyp_mask
                            .iter()
                            .all(|&idx| hyps.get(idx).is_some_and(|(_, eq, st)| !*eq && *st))
                });
            if strict_satisfied {
                return Ok(Some(lifted));
            }
        }
    }

    // Case 3: Remainder is univariate in `x_v` and some linear hyp `a*x_v - b > 0` (`a > 0, b >= 0`)
    // shifts `rem(x_v)` into a polynomial with nonnegative coefficients in `u = a*x_v - b`
    // (e.g. `t^2` under `t - 1 > 0` -> `1 + 2*(t - 1) + (t - 1)^2`!).
    let mut active_vars: Vec<usize> = Vec::new();
    for exp in rem.terms().keys() {
        for (v, &e) in exp.iter().enumerate() {
            if e > 0 && !active_vars.contains(&v) {
                active_vars.push(v);
            }
        }
    }
    if active_vars.len() == 1 {
        let v = active_vars[0];
        let deg_v = rem.terms().keys().map(|e| e[v]).max().unwrap_or(0);
        if deg_v <= 6 {
            for (h_idx, (hp, is_eq, is_strict)) in hyps.iter().enumerate() {
                if *is_eq || hp.total_degree() != 1 {
                    continue;
                }
                // Check hp depends ONLY on variable `v`: `hp = a * x_v + c0` with `a != 0`.
                let mut only_v = true;
                let mut a_coeff = BigRat::zero();
                let mut c0 = BigRat::zero();
                for (exp, coeff) in hp.terms() {
                    let d: u32 = exp.iter().copied().sum();
                    if d == 0 {
                        c0 = coeff.clone();
                    } else if d == 1 && exp[v] == 1 {
                        a_coeff = coeff.clone();
                    } else {
                        only_v = false;
                        break;
                    }
                }
                if !only_v || a_coeff.is_zero() {
                    continue;
                }
                // Substitute `x_v = (u - c0) / a_coeff` as a univariate polynomial in `u = hp`.
                let a_inv = a_coeff.inv()?;
                let neg_c0_over_a = c0.neg().mul(&a_inv);
                let mut u_coeffs = vec![BigRat::zero(); (deg_v as usize) + 1];
                // Linear poly `L(u) = (1/a) * u + (-c0/a)`.
                let mut l_pow = vec![BigRat::one()];
                for d in 0..=deg_v {
                    let mut exp = vec![0u32; nvars];
                    exp[v] = d;
                    let cd = rem.coeff(&exp);
                    if !cd.is_zero() {
                        for (j, lj) in l_pow.iter().enumerate() {
                            u_coeffs[j] = u_coeffs[j].add(&cd.mul(lj));
                        }
                    }
                    if d < deg_v {
                        let mut next = vec![BigRat::zero(); l_pow.len() + 1];
                        for (j, lj) in l_pow.iter().enumerate() {
                            next[j] = next[j].add(&lj.mul(&neg_c0_over_a));
                            next[j + 1] = next[j + 1].add(&lj.mul(&a_inv));
                        }
                        l_pow = next;
                    }
                }
                if u_coeffs.iter().all(|c| !c.is_neg()) {
                    let mut lifted = Vec::new();
                    let mut has_strict_term = false;
                    for (j, cj) in u_coeffs.into_iter().enumerate() {
                        if cj.is_zero() {
                            continue;
                        }
                        let mut m = base_mask.clone();
                        for _ in 0..j {
                            m.push(h_idx);
                        }
                        if base_all_strict && (j == 0 || *is_strict) {
                            has_strict_term = true;
                        }
                        lifted.push(SosTerm {
                            coeff: cj,
                            hyp_mask: m,
                            poly: MPoly::one(nvars),
                        });
                    }
                    if !lifted.is_empty() && (!goal_strict || has_strict_term) {
                        return Ok(Some(lifted));
                    }
                }
            }
        }
    }

    // Case 4: Non-strict remainder is unconstrained Gram SOS.
    if !goal_strict {
        if let Some(sub_terms) = find_gram_sos(&rem)? {
            let mut lifted = Vec::with_capacity(sub_terms.len());
            for mut t in sub_terms {
                let mut m = base_mask.clone();
                m.extend(t.hyp_mask);
                t.hyp_mask = m;
                lifted.push(t);
            }
            return Ok(Some(lifted));
        }
    }

    Ok(None)
}

/// Putinar Ideal + Pairwise/Triple Quadratic Module solver:
/// `goal == sum_{(j, cof)} cof * h_j + s_0 + sum_i h_i * s_i + sum_{i<=j} h_i * h_j * s_{ij}`
/// where `h_j == 0` are equality hypotheses (with unconstrained polynomial cofactors)
/// and `h_i >= 0` (or `> 0`) are inequality hypotheses.
fn try_putinar_ideal_and_sos(
    poly: &MPoly,
    hyps: &[(MPoly, bool, bool)],
    goal_strict: bool,
) -> Result<Option<(Vec<(usize, MPoly)>, Vec<SosTerm>)>, String> {
    let nvars = poly.nvars();
    if hyps.is_empty() {
        return Ok(None);
    }

    // Step 1: Exact synthetic elimination of linear-in-a-variable equalities (`w_i == k*u_i`, etc.).
    let (rem_poly, linear_cofs, _rem_basis) =
        crate::prover::ideal::reduce_by_linear_var_equalities(poly, hyps)?;
    let has_linear_elim = !linear_cofs.is_empty();
    if has_linear_elim {
        let mut eq_out: Vec<(usize, MPoly)> = linear_cofs
            .into_iter()
            .filter(|(_, p)| !p.is_zero())
            .collect();
        if rem_poly.is_zero() && !goal_strict {
            return Ok(Some((eq_out, Vec::new())));
        }
        // Check if reduced remainder is an unconstrained SOS (e.g. `e^2 == p^2 + m^2 => e^2 - p^2 >= 0` -> `m^2`).
        if !goal_strict {
            if let Some(terms) = find_gram_sos(&rem_poly)? {
                return Ok(Some((eq_out, terms)));
            }
        }
        if let Some((mut sub_eq, terms)) =
            try_conic_hyp_combination(&rem_poly, hyps, goal_strict)?
        {
            eq_out.append(&mut sub_eq);
            return Ok(Some((merge_eq_cofactors(nvars, eq_out), terms)));
        }
        if let Some(terms) = try_linear_hyp_factor_cone(&rem_poly, hyps, goal_strict)? {
            return Ok(Some((eq_out, terms)));
        }
    }

    // Step 2: Direct nonlinear conic (1-, 2-, and 3-factor products) + linear factor peeling.
    if let Some((eq_cofs, terms)) = try_conic_hyp_combination(poly, hyps, goal_strict)? {
        return Ok(Some((eq_cofs, terms)));
    }
    if let Some(terms) = try_linear_hyp_factor_cone(poly, hyps, goal_strict)? {
        return Ok(Some((Vec::new(), terms)));
    }

    // Step 2a: Exact monomial-canceling scalar equality shift + linear factor peeling
    // (e.g. Varga closing arc `t^3 * r0 * r1 * r2 == d0 * d1 * d2 => d0 * d1 * d2 - t^2 * r0 * r1 * r2 > 0`).
    for (h_idx, (hp, is_eq, _)) in hyps.iter().enumerate() {
        if !*is_eq || hp.is_zero() {
            continue;
        }
        let mut tried_scales: Vec<BigRat> = Vec::new();
        for (exp, p_coeff) in poly.terms() {
            let h_coeff = hp.coeff(exp);
            if h_coeff.is_zero() {
                continue;
            }
            let c = p_coeff.div(&h_coeff)?;
            if tried_scales.contains(&c) {
                continue;
            }
            tried_scales.push(c.clone());
            let shifted = poly.sub(&hp.scale(&c));
            if shifted.is_zero() && !goal_strict {
                return Ok(Some((vec![(h_idx, MPoly::constant(nvars, c))], Vec::new())));
            }
            if let Some(terms) = try_linear_hyp_factor_cone(&shifted, hyps, goal_strict)? {
                return Ok(Some((vec![(h_idx, MPoly::constant(nvars, c))], terms)));
            }
            if let Some((mut sub_eq, terms)) =
                try_conic_hyp_combination(&shifted, hyps, goal_strict)?
            {
                sub_eq.push((h_idx, MPoly::constant(nvars, c)));
                return Ok(Some((merge_eq_cofactors(nvars, sub_eq), terms)));
            }
        }
    }

    // Step 2b: Exact Homogeneous Variety Lifting (`h = q - c == 0` where `q` is homogeneous of
    // degree `dq >= 1` and `c != 0`, e.g. `S^1`, `S^2`, `S^3`, ellipsoids, hyperplanes).
    // Replacing every lower-degree term `t` of degree `d` by `t * (q / c)^r` (`r = (D - d) / dq`)
    // gives the exact algebraic identity `poly == u_cof * h + p_hom`, where `p_hom` is homogeneous
    // of even degree `D` and can be certified directly via exact `find_gram_sos` in microseconds!
    if !goal_strict {
        for (h_idx, (hp, is_eq, _)) in hyps.iter().enumerate() {
            if !*is_eq || hp.is_zero() {
                continue;
            }
            let c_h = hp.const_term();
            if c_h.is_zero() {
                continue;
            }
            let c_const = c_h.neg();
            let q = hp.sub(&MPoly::constant(nvars, c_h.clone()));
            if q.is_zero() {
                continue;
            }
            let mut dq_opt: Option<u32> = None;
            let mut q_is_homog = true;
            for exp in q.terms().keys() {
                let d: u32 = exp.iter().copied().sum();
                match dq_opt {
                    None => dq_opt = Some(d),
                    Some(prev) if prev != d => {
                        q_is_homog = false;
                        break;
                    }
                    _ => {}
                }
            }
            if q_is_homog {
                if let Some(dq) = dq_opt.filter(|&d| d >= 1) {
                    let c_inv = c_const.inv()?;
                    let q_unit = q.scale(&c_inv);
                    let d_base = poly.total_degree().max(dq);
                    let d_even = if d_base % 2 == 0 { d_base } else { d_base + 1 };
                    let mut cand_degs = vec![d_even];
                    if dq % 2 == 0 && d_even + dq <= 8 {
                        cand_degs.push(d_even + dq);
                    } else if dq % 2 == 1 && d_even + 2 <= 8 {
                        cand_degs.push(d_even + 2);
                    }
                    for target_deg in cand_degs {
                        if target_deg > 8 {
                            continue;
                        }
                        let compatible = poly.terms().keys().all(|exp| {
                            let d: u32 = exp.iter().copied().sum();
                            d <= target_deg && (target_deg - d) % dq == 0
                        });
                        if !compatible {
                            continue;
                        }
                        let max_r = (target_deg / dq) as usize;
                        let mut q_pows = Vec::with_capacity(max_r + 1);
                        q_pows.push(MPoly::one(nvars));
                        for r in 1..=max_r {
                            let next = q_pows[r - 1].mul(&q_unit);
                            q_pows.push(next);
                        }
                        let mut geom_sums = Vec::with_capacity(max_r + 1);
                        geom_sums.push(MPoly::zero(nvars));
                        let mut running = MPoly::zero(nvars);
                        for r in 1..=max_r {
                            running = running.add(&q_pows[r - 1]);
                            geom_sums.push(running.scale(&c_inv));
                        }

                        let mut p_hom = MPoly::zero(nvars);
                        let mut u_add = MPoly::zero(nvars);
                        for (exp, coeff) in poly.terms() {
                            let d: u32 = exp.iter().copied().sum();
                            let r = ((target_deg - d) / dq) as usize;
                            let mut mono = MPoly::zero(nvars);
                            mono.add_term(exp.clone(), coeff.clone());
                            if r == 0 {
                                p_hom = p_hom.add(&mono);
                            } else {
                                p_hom = p_hom.add(&mono.mul(&q_pows[r]));
                                u_add = u_add.add(&mono.mul(&geom_sums[r]));
                            }
                        }
                        let u_cof = u_add.neg();
                        if u_cof.mul(hp).add(&p_hom) != *poly {
                            continue;
                        }
                        if p_hom.is_zero() {
                            return Ok(Some((vec![(h_idx, u_cof)], Vec::new())));
                        }
                        if let Some(terms) = find_gram_sos(&p_hom)? {
                            let cofs = if u_cof.is_zero() {
                                Vec::new()
                            } else {
                                vec![(h_idx, u_cof)]
                            };
                            return Ok(Some((cofs, terms)));
                        }
                    }
                }
            }

            // Fallback scalar constant-term shift for non-homogeneous constraints (`h = q + l - c`).
            let c_p = poly.const_term();
            if !c_p.is_zero() {
                let half = BigRat::new(BigInt::one(), BigInt::from_i64(2))?;
                let u_full = c_p.div(&c_h)?;
                let u_half = u_full.mul(&half);
                for u in [u_full, u_half] {
                    let rem = poly.sub(&hp.scale(&u));
                    if rem.is_zero() {
                        return Ok(Some((vec![(h_idx, MPoly::constant(nvars, u))], Vec::new())));
                    }
                    if let Some(terms) = find_gram_sos(&rem)? {
                        return Ok(Some((vec![(h_idx, MPoly::constant(nvars, u))], terms)));
                    }
                }
            }
        }
    }

    // Step 3: Joint Putinar Kaczmarz + PSD projection with unconstrained equality cofactors
    // and pairwise inequality product blocks (`c^2 + s^2 == 1 => c^4 + s^4 >= 1/2`, `S^2` bounds, etc.).
    let Some(scale) = max_abs_coeff(poly) else {
        return Ok(if goal_strict {
            None
        } else {
            Some((Vec::new(), Vec::new()))
        });
    };
    let p_norm = poly.scale(&scale.inv()?);
    let deg = p_norm.total_degree();
    let max_eq_deg = hyps
        .iter()
        .filter(|(hp, is_eq, _)| *is_eq && !hp.is_zero())
        .map(|(hp, _, _)| hp.total_degree())
        .max()
        .unwrap_or(0);
    let mut putinar_deg = deg.max(max_eq_deg);
    if putinar_deg % 2 == 1 {
        putinar_deg += 1;
    }
    if putinar_deg > 6 {
        return Ok(None);
    }

    let gen_basis = |half: u32, homog: bool| -> Vec<Vec<u32>> {
        fn rec(
            v: usize,
            nvars: usize,
            rem: u32,
            homog: bool,
            cur: &mut [u32],
            out: &mut Vec<Vec<u32>>,
        ) {
            if out.len() >= 20 {
                return;
            }
            if v == nvars {
                if !homog || rem == 0 {
                    out.push(cur.to_vec());
                }
                return;
            }
            for d in 0..=rem {
                cur[v] = d;
                rec(v + 1, nvars, rem - d, homog, cur, out);
            }
            cur[v] = 0;
        }
        let mut basis = Vec::new();
        let mut cur = vec![0u32; nvars];
        rec(0, nvars, half, homog, &mut cur, &mut basis);
        basis
    };

    for &use_full_basis in &[false, true] {
        let mut mult_specs: Vec<(Vec<usize>, MPoly, Vec<Vec<u32>>)> = Vec::new();
        let b0 = if use_full_basis {
            gen_basis(putinar_deg / 2, false)
        } else if deg % 2 == 0 {
            build_gram_basis(&p_norm)
        } else {
            Vec::new()
        };
        if !b0.is_empty() && b0.len() <= 20 {
            mult_specs.push((Vec::new(), MPoly::one(nvars), b0));
        }

        let eff_deg = if use_full_basis { putinar_deg } else { deg };
        for (h_idx, (hp, is_eq, _)) in hyps.iter().enumerate() {
            if *is_eq || hp.is_zero() {
                continue;
            }
            let hd = hp.total_degree();
            if hd <= eff_deg && (eff_deg - hd) % 2 == 0 {
                let basis = gen_basis((eff_deg - hd) / 2, false);
                if !basis.is_empty() {
                    mult_specs.push((vec![h_idx], hp.clone(), basis));
                }
            }
        }
        // Pairwise inequality products `h_i * h_j * s_{ij}`
        let mut pair_blocks = 0usize;
        for i in 0..hyps.len() {
            if hyps[i].1 || hyps[i].0.is_zero() {
                continue;
            }
            for j in (i + 1)..hyps.len() {
                if hyps[j].1 || hyps[j].0.is_zero() {
                    continue;
                }
                let hd = hyps[i].0.total_degree() + hyps[j].0.total_degree();
                if hd <= eff_deg && (eff_deg - hd) % 2 == 0 {
                    let basis = gen_basis((eff_deg - hd) / 2, false);
                    if !basis.is_empty() {
                        mult_specs.push((vec![i, j], hyps[i].0.mul(&hyps[j].0), basis));
                        pair_blocks += 1;
                        if pair_blocks >= 8 {
                            break;
                        }
                    }
                }
            }
            if pair_blocks >= 8 {
                break;
            }
        }

        // Unconstrained equality cofactor monomials: `(eq_hyp_idx, mono_exp, hyp_poly)`.
        let mut eq_vars: Vec<(usize, Vec<u32>, MPoly)> = Vec::new();
        for (h_idx, (hp, is_eq, _)) in hyps.iter().enumerate() {
            if !*is_eq || hp.is_zero() {
                continue;
            }
            let hd = hp.total_degree();
            if hd <= eff_deg {
                let cof_deg = (eff_deg - hd).min(4);
                let monos = gen_basis(cof_deg, false);
                for m in monos {
                    eq_vars.push((h_idx, m, hp.clone()));
                    if eq_vars.len() >= 40 {
                        break;
                    }
                }
            }
            if eq_vars.len() >= 40 {
                break;
            }
        }

        if mult_specs.is_empty() || (eq_vars.is_empty() && pair_blocks == 0 && !goal_strict) {
            continue;
        }

        // Build affine equations: each monomial maps to Gram entries + unconstrained equality entries.
        let mut gram_eqs: BTreeMap<Vec<u32>, Vec<(usize, usize, usize, f64)>> = BTreeMap::new();
        let mut lin_eqs: BTreeMap<Vec<u32>, Vec<(usize, f64)>> = BTreeMap::new();
        for (b_idx, (_, mult_p, basis)) in mult_specs.iter().enumerate() {
            let bn = basis.len();
            for li in 0..bn {
                for lj in li..bn {
                    let w = if li == lj { 1.0 } else { 2.0 };
                    for (m_exp, m_c) in mult_p.terms() {
                        let mut alpha = vec![0u32; nvars];
                        for k in 0..nvars {
                            alpha[k] = m_exp[k] + basis[li][k] + basis[lj][k];
                        }
                        gram_eqs
                            .entry(alpha)
                            .or_default()
                            .push((b_idx, li, lj, m_c.to_f64_approx() * w));
                    }
                }
            }
        }
        for (u_idx, (_, u_exp, hp)) in eq_vars.iter().enumerate() {
            for (h_exp, h_c) in hp.terms() {
                let mut alpha = vec![0u32; nvars];
                for k in 0..nvars {
                    alpha[k] = u_exp[k] + h_exp[k];
                }
                lin_eqs
                    .entry(alpha)
                    .or_default()
                    .push((u_idx, h_c.to_f64_approx()));
            }
        }

        let mut all_alphas: BTreeSet<Vec<u32>> = BTreeSet::new();
        for k in p_norm.terms().keys() {
            all_alphas.insert(k.clone());
        }
        for k in gram_eqs.keys() {
            all_alphas.insert(k.clone());
        }
        for k in lin_eqs.keys() {
            all_alphas.insert(k.clone());
        }

        let eq_list: Vec<(f64, Vec<(usize, usize, usize, f64)>, Vec<(usize, f64)>)> = all_alphas
            .into_iter()
            .map(|alpha| {
                let rhs = p_norm.coeff(&alpha).to_f64_approx();
                let g_ent = gram_eqs.remove(&alpha).unwrap_or_default();
                let l_ent = lin_eqs.remove(&alpha).unwrap_or_default();
                (rhs, g_ent, l_ent)
            })
            .collect();

        let mut gs: Vec<Vec<Vec<f64>>> = mult_specs
            .iter()
            .map(|(mask, _, b)| {
                let bn = b.len();
                let mut m = vec![vec![0.0f64; bn]; bn];
                let init_diag = if goal_strict
                    && !mask.is_empty()
                    && mask
                        .iter()
                        .all(|&idx| hyps.get(idx).is_some_and(|(_, eq, st)| !*eq && *st))
                {
                    1.0
                } else {
                    0.5
                };
                for (i, row) in m.iter_mut().enumerate() {
                    row[i] = init_diag;
                }
                m
            })
            .collect();
        let mut u_vals = vec![0.0f64; eq_vars.len()];

        let strict_ok = |terms: &[SosTerm]| -> bool {
            if !goal_strict {
                return true;
            }
            terms.iter().any(|t| {
                t.coeff.is_pos()
                    && t.poly.is_constant()
                    && !t.poly.const_term().is_zero()
                    && t.hyp_mask.iter().all(|&idx| {
                        hyps.get(idx)
                            .is_some_and(|(_, is_eq, is_strict)| !*is_eq && *is_strict)
                    })
            })
        };

        for iter in 0..280 {
            for _ in 0..4 {
                for (rhs, g_ent, l_ent) in &eq_list {
                    let mut cur = 0.0f64;
                    let mut norm2 = 0.0f64;
                    for &(b, li, lj, c) in g_ent {
                        cur += c * gs[b][li][lj];
                        let sym_w = if li == lj { 1.0 } else { 0.5 };
                        norm2 += c * c * sym_w;
                    }
                    for &(u_idx, c) in l_ent {
                        cur += c * u_vals[u_idx];
                        norm2 += c * c;
                    }
                    if norm2 > 1e-18 {
                        let step = (rhs - cur) / norm2;
                        for &(b, li, lj, c) in g_ent {
                            let sym_w = if li == lj { 1.0 } else { 0.5 };
                            gs[b][li][lj] += step * c * sym_w;
                            gs[b][lj][li] = gs[b][li][lj];
                        }
                        for &(u_idx, c) in l_ent {
                            u_vals[u_idx] += step * c;
                        }
                    }
                }
            }
            let mut worst_ev = f64::INFINITY;
            for gb in &mut gs {
                let (proj, min_ev) = project_psd_f64(gb, 0.0);
                if min_ev < worst_ev {
                    worst_ev = min_ev;
                }
                *gb = proj;
            }
            if iter % 10 == 9 && worst_ev >= -1e-6 {
                for &max_den in &[1i64, 2, 4, 6, 8, 12, 24] {
                    let mut eq_map: BTreeMap<usize, MPoly> = BTreeMap::new();
                    for (u_idx, (h_idx, m_exp, _)) in eq_vars.iter().enumerate() {
                        let r = BigRat::from_f64_cf(u_vals[u_idx], max_den);
                        if !r.is_zero() {
                            eq_map
                                .entry(*h_idx)
                                .or_insert_with(|| MPoly::zero(nvars))
                                .add_term(m_exp.clone(), r);
                        }
                    }
                    let mut eq_cofs = Vec::new();
                    let mut eq_sum = MPoly::zero(nvars);
                    for (h_idx, cof_p) in eq_map {
                        if !cof_p.is_zero() {
                            eq_sum = eq_sum.add(&cof_p.mul(&hyps[h_idx].0));
                            eq_cofs.push((h_idx, cof_p));
                        }
                    }

                    // Fast exact snap: when equality cofactors round cleanly, solve `p_norm - eq_sum`
                    // directly via exact Douglas-Rachford + rational pivot `find_gram_sos`!
                    if !eq_cofs.is_empty() && mult_specs.len() == 1 && !goal_strict {
                        let rem_sos = p_norm.sub(&eq_sum);
                        if rem_sos.is_zero() {
                            for (_, cp) in &mut eq_cofs {
                                *cp = cp.scale(&scale);
                            }
                            return Ok(Some((eq_cofs, Vec::new())));
                        }
                        if let Some(mut snap_terms) = find_gram_sos(&rem_sos)? {
                            for t in &mut snap_terms {
                                t.coeff = t.coeff.mul(&scale);
                            }
                            for (_, cp) in &mut eq_cofs {
                                *cp = cp.scale(&scale);
                            }
                            return Ok(Some((eq_cofs, snap_terms)));
                        }
                    }

                    let mut terms = Vec::new();
                    let mut recon = eq_sum;
                    let mut all_psd = true;
                    for (b_idx, (mask, mult_p, basis)) in mult_specs.iter().enumerate() {
                        let bn = basis.len();
                        let mut qm = vec![vec![BigRat::zero(); bn]; bn];
                        for i in 0..bn {
                            for j in i..bn {
                                let r = BigRat::from_f64_cf(gs[b_idx][i][j], max_den);
                                qm[i][j] = r.clone();
                                qm[j][i] = r;
                            }
                        }
                        let mat = RatMatrix::from_rows(qm)?;
                        let Some(rank1) = mat.psd_sum_of_squares()? else {
                            all_psd = false;
                            break;
                        };
                        for (c, vec_row) in rank1 {
                            let mut q_poly = MPoly::zero(nvars);
                            for (li, coeff) in vec_row.into_iter().enumerate() {
                                if !coeff.is_zero() {
                                    q_poly.add_term(basis[li].clone(), coeff);
                                }
                            }
                            if !q_poly.is_zero() {
                                recon = recon.add(&q_poly.mul(&q_poly).scale(&c).mul(mult_p));
                                terms.push(SosTerm {
                                    coeff: c,
                                    hyp_mask: mask.clone(),
                                    poly: q_poly,
                                });
                            }
                        }
                    }
                    if !all_psd {
                        continue;
                    }
                    if recon == p_norm && strict_ok(&terms) {
                        for t in &mut terms {
                            t.coeff = t.coeff.mul(&scale);
                        }
                        for (_, cp) in &mut eq_cofs {
                            *cp = cp.scale(&scale);
                        }
                        return Ok(Some((eq_cofs, terms)));
                    }
                }
            }
        }
    }
    Ok(None)
}

fn merge_eq_cofactors(nvars: usize, raw: Vec<(usize, MPoly)>) -> Vec<(usize, MPoly)> {
    let mut map: BTreeMap<usize, MPoly> = BTreeMap::new();
    for (idx, p) in raw {
        let entry = map.entry(idx).or_insert_with(|| MPoly::zero(nvars));
        *entry = entry.add(&p);
    }
    map.into_iter().filter(|(_, p)| !p.is_zero()).collect()
}

// ---------------------------------------------------------------------------
// 7. Artin Hilbert-17th Problem Multiplier `(sum x_i^2) * P(x) = SOS`
// ---------------------------------------------------------------------------

fn restrict_vars_zero(poly: &MPoly, zero_vars: &[usize]) -> Result<MPoly, String> {
    let nvars = poly.nvars();
    let mut images = Vec::with_capacity(nvars);
    for v in 0..nvars {
        if zero_vars.contains(&v) {
            images.push(MPoly::zero(nvars));
        } else {
            images.push(MPoly::var(nvars, v)?);
        }
    }
    poly.substitute(&images, nvars)
}

fn try_artin_hilbert17(poly: &MPoly) -> Result<Option<SosCert>, String> {
    let nvars = poly.nvars();
    if !(2..=3).contains(&nvars) || poly.total_degree() > 6 || poly.total_degree() % 2 != 0 {
        return Ok(None);
    }
    let zero_pt = vec![BigRat::zero(); nvars];
    let origin_val = poly.eval(&zero_pt)?;
    if origin_val.is_neg() {
        return Ok(None);
    }
    // Build multiplier candidates: full sum of squares `x_0^2 + ... + x_{k-1}^2`
    // AND 2-variable sums of squares `x_i^2 + x_j^2` (e.g., `(x^2 + y^2) * M_hom(x,y,z)`).
    let mut mult_candidates: Vec<Vec<usize>> = vec![(0..nvars).collect()];
    if nvars == 3 {
        mult_candidates.push(vec![0, 1]);
        mult_candidates.push(vec![1, 2]);
        mult_candidates.push(vec![0, 2]);
    }
    for mult_vars in mult_candidates {
        let mut mult_poly = MPoly::zero(nvars);
        for &v in &mult_vars {
            let mut exp = vec![0u32; nvars];
            exp[v] = 2;
            mult_poly.add_term(exp, BigRat::one());
        }
        let lifted = mult_poly.mul(poly);
        if let Some(terms) = find_gram_sos(&lifted)? {
            // Certify the zero-locus `mult_vars = 0`: the restricted polynomial must itself be SOS!
            let restricted = restrict_vars_zero(poly, &mult_vars)?;
            if let Some(zero_branch_terms) = find_gram_sos(&restricted)? {
                return Ok(Some(SosCert {
                    strategy: SosStrategy::ArtinHilbert17,
                    nvars,
                    goal_strict: false,
                    kind: SosCertKind::ArtinMultiplier {
                        mult_vars,
                        zero_branch_terms,
                        terms,
                    },
                }));
            }
        }
    }
    Ok(None)
}

// ---------------------------------------------------------------------------
// 7b. Positive-Multiplier Stengle / Positivstellensatz (v0.5)
// ---------------------------------------------------------------------------

fn sos_terms_strict_ok(terms: &[SosTerm], hyps: &[(MPoly, bool, bool)]) -> bool {
    terms.iter().any(|t| {
        t.coeff.is_pos()
            && t.poly.is_constant()
            && !t.poly.const_term().is_zero()
            && t.hyp_mask.iter().all(|&idx| {
                hyps.get(idx)
                    .is_some_and(|(_, is_eq, is_strict)| !*is_eq && *is_strict)
            })
    })
}

fn mul_sos_terms(a: &[SosTerm], b: &[SosTerm]) -> Vec<SosTerm> {
    let mut out = Vec::with_capacity(a.len() * b.len());
    for ta in a {
        for tb in b {
            let mut mask = Vec::with_capacity(ta.hyp_mask.len() + tb.hyp_mask.len());
            mask.extend_from_slice(&ta.hyp_mask);
            mask.extend_from_slice(&tb.hyp_mask);
            mask.sort_unstable();
            out.push(SosTerm {
                coeff: ta.coeff.mul(&tb.coeff),
                hyp_mask: mask,
                poly: ta.poly.mul(&tb.poly),
            });
        }
    }
    out
}

fn pow_sos_terms(base: &[SosTerm], exp: u32, nvars: usize) -> Vec<SosTerm> {
    let mut acc = vec![SosTerm {
        coeff: BigRat::one(),
        hyp_mask: Vec::new(),
        poly: MPoly::one(nvars),
    }];
    for _ in 0..exp {
        acc = mul_sos_terms(&acc, base);
    }
    acc
}

/// Public wrapper exposing strict inequality-cone positivity certification (`p > 0`).
pub fn certify_strict_pos_cone_pub(
    p: &MPoly,
    hyps: &[(MPoly, bool, bool)],
) -> Result<Option<Vec<SosTerm>>, String> {
    certify_strict_pos_cone(p, hyps)
}

/// Certifies `p > 0` strictly from inequality hypotheses ONLY (no equality cofactors).
fn certify_strict_pos_cone(
    p: &MPoly,
    hyps: &[(MPoly, bool, bool)],
) -> Result<Option<Vec<SosTerm>>, String> {
    if p.is_zero() {
        return Ok(None);
    }
    let nvars = p.nvars();
    if p.is_constant() {
        if p.const_term().is_pos() {
            return Ok(Some(vec![SosTerm {
                coeff: p.const_term(),
                hyp_mask: Vec::new(),
                poly: MPoly::one(nvars),
            }]));
        }
        return Ok(None);
    }
    // Fast path: direct positive scalar multiple of a single strict hypothesis.
    for (idx, (hp, is_eq, is_strict)) in hyps.iter().enumerate() {
        if *is_eq || !*is_strict || hp.terms().len() != p.terms().len() {
            continue;
        }
        if let Some((e0, c0)) = hp.terms().iter().next() {
            let cp = p.coeff(e0);
            if !c0.is_zero() && !cp.is_zero() {
                if let Ok(scale) = cp.div(c0) {
                    if scale.is_pos() && hp.scale(&scale) == *p {
                        return Ok(Some(vec![SosTerm {
                            coeff: scale,
                            hyp_mask: vec![idx],
                            poly: MPoly::one(nvars),
                        }]));
                    }
                }
            }
        }
    }
    if let Some((eq_cofs, terms)) = try_conic_hyp_combination(p, hyps, true)? {
        if eq_cofs.is_empty() && sos_terms_strict_ok(&terms, hyps) {
            return Ok(Some(terms));
        }
    }
    Ok(None)
}

fn gcd_u32(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn lcm_u32(a: u32, b: u32) -> u32 {
    if a == 0 || b == 0 {
        0
    } else {
        (a / gcd_u32(a, b)) * b
    }
}

/// Extracts a 2-term equality hypothesis `h_i == 0` of pure-power binomial form:
/// `sign * h_i == monom_p * x_target^deg_p - q_poly`, where `deg_p >= 2` and `monom_p` is
/// a unit-coefficient monomial over strictly positive variables disjoint from `{target_v, forbid_v}`.
fn extract_binomial_power_hyp(
    hp: &MPoly,
    target_v: usize,
    forbid_v: usize,
    strict_vars: &[Option<Vec<SosTerm>>],
) -> Option<(u32, Vec<u32>, MPoly, BigRat)> {
    if hp.terms().len() != 2 {
        return None;
    }
    let nvars = hp.nvars();
    let mut iter = hp.terms().iter();
    let (e1, c1) = iter.next()?;
    let (e2, c2) = iter.next()?;
    let try_orient = |ep: &Vec<u32>, cp: &BigRat, eq: &Vec<u32>, cq: &BigRat| -> Option<(u32, Vec<u32>, MPoly, BigRat)> {
        let deg_p = ep[target_v];
        if deg_p < 2 || ep[forbid_v] > 0 || eq[target_v] > 0 || eq[forbid_v] > 0 {
            return None;
        }
        let ratio = cq.neg().div(cp).ok()?;
        let mut p_exps = ep.clone();
        p_exps[target_v] = 0;
        for (v, &ev) in p_exps.iter().enumerate() {
            if ev > 0 && strict_vars.get(v).and_then(|o| o.as_ref()).is_none() {
                return None;
            }
        }
        let mut q_poly = MPoly::zero(nvars);
        q_poly.add_term(eq.clone(), ratio);
        let sign_scale = BigRat::one().div(cp).ok()?;
        Some((deg_p, p_exps, q_poly, sign_scale))
    };
    try_orient(e1, c1, e2, c2).or_else(|| try_orient(e2, c2, e1, c1))
}

fn monom_from_exps(exps: &[u32]) -> MPoly {
    let mut m = MPoly::zero(exps.len());
    m.add_term(exps.to_vec(), BigRat::one());
    m
}

fn strict_terms_for_monom(
    exps: &[u32],
    strict_vars: &[Option<Vec<SosTerm>>],
) -> Option<Vec<SosTerm>> {
    let nvars = exps.len();
    let mut acc = vec![SosTerm {
        coeff: BigRat::one(),
        hyp_mask: Vec::new(),
        poly: MPoly::one(nvars),
    }];
    for (v, &e) in exps.iter().enumerate() {
        if e > 0 {
            let base = strict_vars.get(v)?.as_ref()?;
            let pe = pow_sos_terms(base, e, nvars);
            acc = mul_sos_terms(&acc, &pe);
        }
    }
    Some(acc)
}

fn telescoping_power_cofactor(a: &MPoly, b: &MPoly, r: u32) -> MPoly {
    let nvars = a.nvars();
    let mut acc = MPoly::zero(nvars);
    for j in 0..r {
        let term = a.pow_u32(r - 1 - j).mul(&b.pow_u32(j));
        acc = acc.add(&term);
    }
    acc
}

/// Strategy B: Power-difference geometric-series ideal multiplier for symbolic crossover laws
/// (e.g., `n^2 * e_edge^3 == 1, n * e_bulk^2 == 1, n > 1 => e_bulk > e_edge`).
fn try_power_diff_pos_mult(
    goal_poly: &MPoly,
    hyps: &[(MPoly, bool, bool)],
    goal_strict: bool,
    strict_vars: &[Option<Vec<SosTerm>>],
) -> Result<Option<SosCert>, String> {
    if goal_poly.terms().len() != 2 || goal_poly.total_degree() != 1 {
        return Ok(None);
    }
    let nvars = goal_poly.nvars();
    let mut pos_v = None;
    let mut neg_v = None;
    let mut c_pos = BigRat::zero();
    let mut c_neg = BigRat::zero();
    for (exp, c) in goal_poly.terms() {
        if let Some(v) = exp.iter().position(|&e| e == 1) {
            if c.is_pos() {
                pos_v = Some(v);
                c_pos = c.clone();
            } else if c.is_neg() {
                neg_v = Some(v);
                c_neg = c.neg();
            }
        }
    }
    let (Some(u_v), Some(v_v)) = (pos_v, neg_v) else {
        return Ok(None);
    };
    if c_pos != c_neg {
        return Ok(None);
    }
    let (Some(u_terms), Some(v_terms)) = (strict_vars[u_v].as_ref(), strict_vars[v_v].as_ref()) else {
        return Ok(None);
    };

    let mut u_eqs = Vec::new();
    let mut v_eqs = Vec::new();
    for (h_idx, (hp, is_eq, _)) in hyps.iter().enumerate() {
        if !*is_eq {
            continue;
        }
        if let Some(info) = extract_binomial_power_hyp(hp, u_v, v_v, strict_vars) {
            u_eqs.push((h_idx, info));
        }
        if let Some(info) = extract_binomial_power_hyp(hp, v_v, u_v, strict_vars) {
            v_eqs.push((h_idx, info));
        }
    }

    let xu = MPoly::var(nvars, u_v)?;
    let xv = MPoly::var(nvars, v_v)?;
    for (h1_idx, (p, p1_exp, q1, s1)) in &u_eqs {
        for (h2_idx, (q, p2_exp, q2, s2)) in &v_eqs {
            if h1_idx == h2_idx {
                continue;
            }
            let cap_l = lcm_u32(*p, *q);
            if cap_l < 2 || cap_l > 8 {
                continue;
            }
            let r1 = cap_l / *p;
            let r2 = cap_l / *q;
            let mut p1r_exp = vec![0u32; nvars];
            let mut p2r_exp = vec![0u32; nvars];
            let mut lcm_exp = vec![0u32; nvars];
            let mut rem1_exp = vec![0u32; nvars];
            let mut rem2_exp = vec![0u32; nvars];
            for k in 0..nvars {
                p1r_exp[k] = p1_exp[k] * r1;
                p2r_exp[k] = p2_exp[k] * r2;
                lcm_exp[k] = p1r_exp[k].max(p2r_exp[k]);
                rem1_exp[k] = lcm_exp[k] - p1r_exp[k];
                rem2_exp[k] = lcm_exp[k] - p2r_exp[k];
            }
            let Some(p_lcm_terms) = strict_terms_for_monom(&lcm_exp, strict_vars) else {
                continue;
            };
            let p_lcm = monom_from_exps(&lcm_exp);
            let rem1 = monom_from_exps(&rem1_exp);
            let rem2 = monom_from_exps(&rem2_exp);
            let p1_m = monom_from_exps(p1_exp);
            let p2_m = monom_from_exps(p2_exp);

            let mut geom_poly = MPoly::zero(nvars);
            let mut geom_terms = Vec::new();
            for k in 0..cap_l {
                geom_poly = geom_poly.add(&xu.pow_u32(cap_l - 1 - k).mul(&xv.pow_u32(k)));
                let tu = pow_sos_terms(u_terms, cap_l - 1 - k, nvars);
                let tv = pow_sos_terms(v_terms, k, nvars);
                geom_terms.extend(mul_sos_terms(&tu, &tv));
            }
            let mult_poly = p_lcm.mul(&geom_poly);
            let mult_terms = mul_sos_terms(&p_lcm_terms, &geom_terms);
            if !sos_terms_strict_ok(&mult_terms, hyps) {
                continue;
            }

            let a1 = p1_m.mul(&xu.pow_u32(*p));
            let a2 = p2_m.mul(&xv.pow_u32(*q));
            let cof1 = rem1
                .mul(&telescoping_power_cofactor(&a1, q1, r1))
                .scale(&c_pos.mul(s1));
            let cof2 = rem2
                .mul(&telescoping_power_cofactor(&a2, q2, r2))
                .scale(&c_pos.mul(s2).neg());
            let remainder = rem1
                .mul(&q1.pow_u32(r1))
                .sub(&rem2.mul(&q2.pow_u32(r2)))
                .scale(&c_pos);

            let rem_res = if let Some(t) = try_positivstellensatz_linear_hyps(&remainder, hyps)? {
                if !goal_strict || sos_terms_strict_ok(&t, hyps) {
                    Some((Vec::new(), t))
                } else {
                    try_putinar_ideal_and_sos(&remainder, hyps, goal_strict)?
                }
            } else {
                try_putinar_ideal_and_sos(&remainder, hyps, goal_strict)?
            };
            if let Some((mut eq_cofs, prod_terms)) = rem_res {
                if goal_strict && !sos_terms_strict_ok(&prod_terms, hyps) {
                    continue;
                }
                eq_cofs.push((*h1_idx, cof1));
                eq_cofs.push((*h2_idx, cof2));
                let mut merged: BTreeMap<usize, MPoly> = BTreeMap::new();
                for (hi, c) in eq_cofs {
                    merged
                        .entry(hi)
                        .and_modify(|e| *e = e.add(&c))
                        .or_insert(c);
                }
                let eq_cofactors: Vec<(usize, MPoly)> =
                    merged.into_iter().filter(|(_, c)| !c.is_zero()).collect();
                return Ok(Some(SosCert {
                    strategy: SosStrategy::PosMultPositivstellensatz,
                    nvars,
                    goal_strict,
                    kind: SosCertKind::PosMult {
                        mult_poly,
                        mult_terms,
                        eq_cofactors,
                        prod_terms,
                    },
                }));
            }
        }
    }
    Ok(None)
}

/// Stage 5c: Positive-Multiplier Positivstellensatz (`M > 0` and `M * goal_poly >= 0` / `> 0`).
fn try_pos_multiplier_sos(
    goal_poly: &MPoly,
    hyps: &[(MPoly, bool, bool)],
    nonneg_vars: &[Option<Option<usize>>],
    goal_strict: bool,
) -> Result<Option<SosCert>, String> {
    if hyps.is_empty() || goal_poly.total_degree() > 5 {
        return Ok(None);
    }
    let nvars = goal_poly.nvars();

    let mut strict_vars: Vec<Option<Vec<SosTerm>>> = vec![None; nvars];
    for v in 0..nvars {
        let xv = MPoly::var(nvars, v)?;
        strict_vars[v] = certify_strict_pos_cone(&xv, hyps)?;
    }

    if let Some(cert) = try_power_diff_pos_mult(goal_poly, hyps, goal_strict, &strict_vars)? {
        return Ok(Some(cert));
    }

    let mut cands: Vec<(MPoly, Vec<SosTerm>)> = Vec::new();
    let mut push_cand = |p: MPoly, t: Vec<SosTerm>| {
        if !p.is_zero()
            && !p.is_constant()
            && p.total_degree() <= 4
            && !cands.iter().any(|(existing, _)| *existing == p)
        {
            cands.push((p, t));
        }
    };

    for (v, opt_t) in strict_vars.iter().enumerate() {
        if let Some(t) = opt_t {
            push_cand(MPoly::var(nvars, v)?, t.clone());
        }
    }

    let mut goal_vars = vec![false; nvars];
    for exp in goal_poly.terms().keys() {
        for (v, &e) in exp.iter().enumerate() {
            if e > 0 {
                goal_vars[v] = true;
            }
        }
    }
    for (hp, is_eq, _) in hyps {
        if *is_eq || hp.total_degree() < 2 {
            continue;
        }
        for v in 0..nvars {
            if !goal_vars[v] {
                continue;
            }
            let mut coef = MPoly::zero(nvars);
            for (exp, c) in hp.terms() {
                if exp[v] == 1 {
                    let mut rem = exp.clone();
                    rem[v] = 0;
                    if rem.iter().sum::<u32>() <= 1 {
                        coef.add_term(rem, c.clone());
                    }
                }
            }
            if !coef.is_zero() && !coef.is_constant() {
                if let Some(t) = certify_strict_pos_cone(&coef, hyps)? {
                    push_cand(coef.clone(), t);
                } else {
                    let neg_c = coef.neg();
                    if let Some(t) = certify_strict_pos_cone(&neg_c, hyps)? {
                        push_cand(neg_c, t);
                    }
                }
            }
        }
    }

    for (idx, (hp, is_eq, is_strict)) in hyps.iter().enumerate() {
        if !*is_eq && *is_strict && hp.total_degree() >= 1 && hp.total_degree() <= 2 {
            push_cand(
                hp.clone(),
                vec![SosTerm {
                    coeff: BigRat::one(),
                    hyp_mask: vec![idx],
                    poly: MPoly::one(nvars),
                }],
            );
        }
    }

    let pos_v_list: Vec<(usize, MPoly, Vec<SosTerm>)> = strict_vars
        .iter()
        .enumerate()
        .filter_map(|(v, ot)| {
            ot.as_ref()
                .and_then(|t| MPoly::var(nvars, v).ok().map(|p| (v, p, t.clone())))
        })
        .take(6)
        .collect();
    let mut triple_cands = 0usize;
    for i in 0..pos_v_list.len() {
        for j in (i + 1)..pos_v_list.len() {
            let pij = pos_v_list[i].1.mul(&pos_v_list[j].1);
            let tij = mul_sos_terms(&pos_v_list[i].2, &pos_v_list[j].2);
            push_cand(pij.clone(), tij.clone());
            for k in (j + 1)..pos_v_list.len() {
                if triple_cands >= 16 {
                    break;
                }
                push_cand(
                    pij.mul(&pos_v_list[k].1),
                    mul_sos_terms(&tij, &pos_v_list[k].2),
                );
                triple_cands += 1;
            }
        }
    }

    for (mult_poly, mult_terms) in &cands {
        let lifted = mult_poly.mul(goal_poly);
        if lifted.total_degree() > 6 {
            continue;
        }
        if let Some((eq_cofactors, mut prod_terms)) =
            try_putinar_ideal_and_sos(&lifted, hyps, goal_strict)?
        {
            if goal_strict && !sos_terms_strict_ok(&prod_terms, hyps) {
                promote_strict_monomial_squares(&mut prod_terms, hyps, nonneg_vars);
            }
            if !goal_strict || sos_terms_strict_ok(&prod_terms, hyps) {
                return Ok(Some(SosCert {
                    strategy: SosStrategy::PosMultPositivstellensatz,
                    nvars,
                    goal_strict,
                    kind: SosCertKind::PosMult {
                        mult_poly: mult_poly.clone(),
                        mult_terms: mult_terms.clone(),
                        eq_cofactors,
                        prod_terms,
                    },
                }));
            }
        }
    }

    // Strategy C: Nonnegative Difference-of-Squares cancellation (`!goal_strict`):
    // If `hyps[idx_a] = A >= 0`, `hyps[idx_b] = B >= 0`, and `scale * (A - B) == goal_poly` (`scale > 0`),
    // prove `M_pos * (A + B) * goal_poly >= 0` for `M_pos > 0` (`1` or any candidate in `cands`).
    if !goal_strict && !goal_poly.is_zero() {
        let Some((g_exp, g_coeff)) = goal_poly.terms().iter().next() else {
            return Ok(None);
        };
        let one_poly = MPoly::one(nvars);
        let one_terms = vec![SosTerm {
            coeff: BigRat::one(),
            hyp_mask: Vec::new(),
            poly: one_poly.clone(),
        }];
        for idx_a in 0..hyps.len() {
            if hyps[idx_a].1 || hyps[idx_a].0.is_zero() {
                continue;
            }
            for idx_b in 0..hyps.len() {
                if idx_a == idx_b || hyps[idx_b].1 || hyps[idx_b].0.is_zero() {
                    continue;
                }
                let diff = hyps[idx_a].0.sub(&hyps[idx_b].0);
                if diff.terms().len() != goal_poly.terms().len() {
                    continue;
                }
                let dc = diff.coeff(g_exp);
                if dc.is_zero() {
                    continue;
                }
                let Ok(scale) = g_coeff.div(&dc) else {
                    continue;
                };
                if !scale.is_pos() || diff.scale(&scale) != *goal_poly {
                    continue;
                }
                let sum_ab = hyps[idx_a].0.add(&hyps[idx_b].0);
                let base_ds = sum_ab.mul(goal_poly);
                let mut m_iter: Vec<(&MPoly, &[SosTerm])> = Vec::with_capacity(cands.len() + 1);
                m_iter.push((&one_poly, &one_terms));
                for (mp, mt) in &cands {
                    m_iter.push((mp, mt));
                }
                for (mult_poly, mult_terms) in m_iter {
                    let lifted = mult_poly.mul(&base_ds);
                    if lifted.total_degree() > 6 {
                        continue;
                    }
                    if let Some((eq_cofactors, prod_terms)) =
                        try_putinar_ideal_and_sos(&lifted, hyps, false)?
                    {
                        return Ok(Some(SosCert {
                            strategy: SosStrategy::PosMultPositivstellensatz,
                            nvars,
                            goal_strict: false,
                            kind: SosCertKind::DiffSqPosMult {
                                idx_a,
                                idx_b,
                                scale,
                                mult_poly: mult_poly.clone(),
                                mult_terms: mult_terms.to_vec(),
                                eq_cofactors,
                                prod_terms,
                            },
                        }));
                    }
                }
            }
        }
    }
    Ok(None)
}

// ---------------------------------------------------------------------------
// 8. Top-Level Portfolio Orchestrator for Polynomial Inequalities
// ---------------------------------------------------------------------------

pub fn lower_poly_hyp_or_goal(
    prop: &PropExpr,
    vars: &[String],
    env: &Env,
) -> Result<(MPoly, bool, bool), String> {
    let PropExpr::Rel(op, lhs, rhs) = prop else {
        return Err("expected relational inequality/equality".to_string());
    };
    let lp = expr_to_mpoly(lhs, vars, env)?;
    let rp = expr_to_mpoly(rhs, vars, env)?;
    match op {
        RelOp::Ge => Ok((lp.sub(&rp), false, false)),
        RelOp::Gt => Ok((lp.sub(&rp), false, true)),
        RelOp::Le => Ok((rp.sub(&lp), false, false)),
        RelOp::Lt => Ok((rp.sub(&lp), false, true)),
        RelOp::Eq => Ok((lp.sub(&rp), true, false)),
        RelOp::Neq => Err("'!=' cannot be lowered to polynomial inequality".to_string()),
    }
}

pub fn prove_or_refute_poly_ineq(
    vars: &[String],
    domain: Domain,
    hyps: &[(MPoly, bool, bool)],
    goal_poly: &MPoly,
    goal_strict: bool,
    prefer_refute: bool,
) -> Result<SosOutcome, String> {
    let nvars = vars.len();

    // Stage 0: Fast grid counterexample falsifier BEFORE spending SOS search budget!
    if let Some(cex) = find_poly_counterexample_grid(nvars, domain, hyps, goal_poly, goal_strict) {
        return Ok(SosOutcome::Counterexample(cex));
    }
    if prefer_refute {
        if let Some(cex) =
            find_poly_counterexample_deep(nvars, domain, hyps, goal_poly, goal_strict)
        {
            return Ok(SosOutcome::Counterexample(cex));
        }
    }

    // Strict inequality `P(x) > 0`: peel off an explicit positive constant `eps > 0`
    // (`P(x) = eps * 1^2 + (P(x) - eps)`) and prove `P(x) - eps >= 0` via the non-strict portfolio!
    if goal_strict {
        // Univariate exact Sturm-guided epsilon search (handles irrational minima & tiny eps down to ~10^-15!)
        if nvars == 1 && hyps.is_empty() {
            if let Ok(up) = goal_poly.to_univariate() {
                if !up.is_zero()
                    && up.degree() > 0
                    && up.degree() % 2 == 0
                    && up.leading_coeff().is_pos()
                    && up.sturm_total_real().is_ok_and(|st| st.count == 0)
                {
                    let c0 = goal_poly.const_term();
                    let mut eps = if c0.is_pos() && c0 < BigRat::one() {
                        c0
                    } else {
                        BigRat::one()
                    };
                    let four = BigRat::from_i64(4);
                    for _ in 0..24 {
                        let shifted_p = up.sub(&Poly::from_coeffs(vec![eps.clone()]));
                        if shifted_p.sturm_total_real().is_ok_and(|st| st.count == 0) {
                            let shifted_mp = goal_poly.sub(&MPoly::constant(1, eps.clone()));
                            if let Some(mut terms) = try_univariate_sos(&shifted_mp)? {
                                terms.push(SosTerm {
                                    coeff: eps,
                                    hyp_mask: Vec::new(),
                                    poly: MPoly::one(1),
                                });
                                return Ok(SosOutcome::Proved(SosCert {
                                    strategy: SosStrategy::UnivariateSos,
                                    nvars: 1,
                                    goal_strict: true,
                                    kind: SosCertKind::Direct { terms },
                                }));
                            }
                        }
                        eps = eps.div(&four)?;
                    }
                }
            }
        }

        let c0 = goal_poly.const_term();
        if c0.is_pos() {
            for &denom in &[
                2i64,
                4,
                16,
                64,
                256,
                1024,
                16_384,
                262_144,
                1_000_000,
                100_000_000,
            ] {
                let eps = c0.div(&BigRat::from_i64(denom))?;
                let shifted = goal_poly.sub(&MPoly::constant(nvars, eps.clone()));
                if find_poly_counterexample_grid(nvars, domain, hyps, &shifted, false).is_some() {
                    continue;
                }
                if let Ok(SosOutcome::Proved(mut sub_cert)) =
                    prove_or_refute_poly_ineq(vars, domain, hyps, &shifted, false, false)
                {
                    if let SosCertKind::Direct { ref mut terms } = sub_cert.kind {
                        terms.push(SosTerm {
                            coeff: eps,
                            hyp_mask: Vec::new(),
                            poly: MPoly::one(nvars),
                        });
                        sub_cert.goal_strict = true;
                        return Ok(SosOutcome::Proved(sub_cert));
                    }
                }
            }
        }
    }

    let check_strict_ok = |terms: &[SosTerm]| -> bool {
        if !goal_strict {
            return true;
        }
        terms.iter().any(|t| {
            t.coeff.is_pos()
                && t.poly.is_constant()
                && !t.poly.const_term().is_zero()
                && t.hyp_mask.iter().all(|&idx| {
                    hyps.get(idx)
                        .is_some_and(|(_, is_eq, is_strict)| !*is_eq && *is_strict)
                })
        })
    };

    let nonneg_vars = find_nonneg_var_hyps(nvars, domain, hyps);

    // Stage 1: Direct Orthant Cone (`all_coeffs_nonneg`)
    if let Some(terms) = try_orthant_cone(goal_poly, &nonneg_vars, hyps, goal_strict) {
        if check_strict_ok(&terms) {
            return Ok(SosOutcome::Proved(SosCert {
                strategy: SosStrategy::OrthantCone,
                nvars,
                goal_strict,
                kind: SosCertKind::Direct { terms },
            }));
        }
    }

    // Stage 2: Exact Univariate SOS (Yun square-free + Sturm + Gram SOS)
    if nvars == 1 {
        if let Some(terms) = try_univariate_sos(goal_poly)? {
            if check_strict_ok(&terms) {
                return Ok(SosOutcome::Proved(SosCert {
                    strategy: SosStrategy::UnivariateSos,
                    nvars,
                    goal_strict,
                    kind: SosCertKind::Direct { terms },
                }));
            }
        }
        // Stage 2b: Univariate Endpoint-Shifted Taylor Putinar SOS (v0.5.1)
        if let Some(terms) = try_univariate_shifted_taylor_sos(goal_poly, hyps)? {
            if check_strict_ok(&terms) {
                return Ok(SosOutcome::Proved(SosCert {
                    strategy: SosStrategy::PositivstellensatzCone,
                    nvars,
                    goal_strict,
                    kind: SosCertKind::Direct { terms },
                }));
            }
        }
    }

    // Stage 3: Unconstrained Multivariate Gram-Matrix SOS (Cauchy-Schwarz, 4-var AM-GM, Vasile Cirtoaje, Putnam!)
    if let Some(mut terms) = find_gram_sos(goal_poly)? {
        if goal_strict && !check_strict_ok(&terms) {
            promote_strict_monomial_squares(&mut terms, hyps, &nonneg_vars);
        }
        if check_strict_ok(&terms) {
            return Ok(SosOutcome::Proved(SosCert {
                strategy: SosStrategy::MultivariateSos,
                nvars,
                goal_strict,
                kind: SosCertKind::Direct { terms },
            }));
        }
    }

    // Stage 4: Symmetric & Cyclic Order Cone (Schur deg 3/4/5, Nesbitt, 3/4-var AM-GM, IMO 1983 P6!)
    if !goal_strict {
        if let Some(cert) = try_symmetric_order_cone(goal_poly, &nonneg_vars)? {
            return Ok(SosOutcome::Proved(cert));
        }
    }

    // Stage 5: Positivstellensatz Quadratic Module `s_0 + sum_i h_i * s_i`
    if let Some(terms) = try_positivstellensatz_linear_hyps(goal_poly, hyps)? {
        if check_strict_ok(&terms) {
            return Ok(SosOutcome::Proved(SosCert {
                strategy: SosStrategy::PositivstellensatzCone,
                nvars,
                goal_strict,
                kind: SosCertKind::Direct { terms },
            }));
        }
    }

    // Stage 5a': Direct Hypothesis-Residual Gram SOS (`g = SOS + c * h_i`, v0.5.1)
    if let Some(mut terms) = try_hyp_residual_sos(goal_poly, hyps, goal_strict)? {
        if goal_strict && !check_strict_ok(&terms) {
            promote_strict_monomial_squares(&mut terms, hyps, &nonneg_vars);
        }
        if check_strict_ok(&terms) {
            return Ok(SosOutcome::Proved(SosCert {
                strategy: SosStrategy::PositivstellensatzCone,
                nvars,
                goal_strict,
                kind: SosCertKind::Direct { terms },
            }));
        }
    }

    // Stage 5b: Exact Nonlinear Conic Combination & Putinar Ideal + Pairwise/Triple Positivstellensatz (v0.4)
    if let Some((eq_cofactors, mut terms)) =
        try_putinar_ideal_and_sos(goal_poly, hyps, goal_strict)?
    {
        if goal_strict && !check_strict_ok(&terms) {
            promote_strict_monomial_squares(&mut terms, hyps, &nonneg_vars);
        }
        if check_strict_ok(&terms) {
            let (strategy, kind) = if eq_cofactors.is_empty() {
                (
                    SosStrategy::PositivstellensatzCone,
                    SosCertKind::Direct { terms },
                )
            } else {
                (
                    SosStrategy::PutinarIdealSos,
                    SosCertKind::IdealDirect {
                        eq_cofactors,
                        terms,
                    },
                )
            };
            return Ok(SosOutcome::Proved(SosCert {
                strategy,
                nvars,
                goal_strict,
                kind,
            }));
        }
    }

    // Stage 5c: Positive-Multiplier Positivstellensatz (`M > 0`, `M * P >= 0` / `> 0`, v0.5)
    if let Some(cert) = try_pos_multiplier_sos(goal_poly, hyps, &nonneg_vars, goal_strict)? {
        return Ok(SosOutcome::Proved(cert));
    }

    // Stage 6: Artin Hilbert's 17th Problem Multiplier `(sum x_i^2) * P(x) == SOS` (Motzkin, Robinson!)
    if !goal_strict {
        if let Some(cert) = try_artin_hilbert17(goal_poly)? {
            return Ok(SosOutcome::Proved(cert));
        }
    }

    // Stage 7: Deep Sturm/Newton falsifier fallback for false off-grid theorems
    if !prefer_refute {
        if let Some(cex) =
            find_poly_counterexample_deep(nvars, domain, hyps, goal_poly, goal_strict)
        {
            return Ok(SosOutcome::Counterexample(cex));
        }
    }

    Err("SOS / Positivstellensatz / Artin portfolio could not synthesize an exact certificate".to_string())
}
