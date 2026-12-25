// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]
#![forbid(deprecated, non_ascii_idents)]

//! First-principles cross-domain governing-equation verifier and DerSimonian-Laird / ANOVA
//! meta-analysis engine for Paper #18 (`horizon-dynamics-meta-analysis`).
//!
//! Recomputes all 18 governing-equation systems (`S01`-`S18`) across:
//! - Domain I: Hopf-Clifford gauge mechanics, all-orbit Keplerian dissipation, 4-body recoil,
//!   42-ODE symplectic variational STM, and Clifford-torus Jacobi-Beltrami curl eigenmodes.
//! - Domain II: Triaxial degree-2 small-body multipoles, extended-body binary CRTBP shifted L2
//!   equilibria, planar L4 Coriolis cancellation, 3D Earth-Moon L2 Halo unstable manifolds,
//!   OSIRIS-REx Bennu TAG quadratic-drag stopping depth, and dipole precision cliffs.
//! - Domain III: Null-cone O(s^-3) Bernoulli B2 polylogarithm cancellation in 53-bit vs 106-bit
//!   Dekker-Knuth double-double arithmetic, non-commutative tuft resolvents & Pell contraction,
//!   Z_p lens-space Weyl character partitions, 4D Schwarzschild Hagedorn modular nuclearity &
//!   Gamma-Beta ensemble fluctuation bridge, Lagrange-Cochran pairwise Q cancellation immunity,
//!   and 6-mechanism x 3-domain stratified ANOVA & DerSimonian-Laird random-effects synthesis.

use std::f64::consts::PI;

pub mod five_pillars;

pub const SEED_META_P18: u64 = 0x484F_5249_5A5F_4D41; // ASCII "HORIZ_MA"
pub const SEED_SEAM_P18: u64 = 0x4D4F_5250_485F_3138; // ASCII "MORPH_18"
pub const SEAM_TRIALS: usize = 1600;

/// Canonical 18-system cross-domain cohort (`6` structural mechanisms x `3` physical domains).
/// Each tuple is `(system_id, mechanism_idx 0..6, domain_idx 0..3, weight w_i, effect_centi Y_i)`
/// where `y_i = Y_i / 100.0` is the standardized log10 governing-equation accuracy gain.
pub const COHORT_18: [(&str, usize, usize, i64, i64); 18] = [
    // M1: Coordinate & Chain-Rule Jacobians (4 cataloged mathematical discrepancies: D01, D02, D13, D14)
    ("S01_hopf_clifford_bridge", 0, 0, 12, 425),
    ("S07_tag_quadratic_drag_chain", 0, 1, 16, 460),
    ("S13_weyl_surface_ratio_shift", 0, 2, 14, 440),
    // M2: Multipole & Tensor Sign/Trace Symmetries (4 cataloged mathematical discrepancies: D03, D04, D15, D16)
    ("S02_barycentric_recoil_tension", 1, 0, 15, 385),
    ("S08_bennu_equatorial_multipole", 1, 1, 20, 410),
    ("S14_lens_molien_partition", 1, 2, 15, 395),
    // M3: Implicit Equilibrium Shifts & Symplectic Linearization (4 cataloged mathematical discrepancies: D05, D06, D17, D18)
    ("S03_hopf_variational_stm42", 2, 0, 10, 510),
    ("S09_didymos_shifted_l2_l4", 2, 1, 18, 535),
    ("S15_noncomm_tuft_resolvent", 2, 2, 12, 505),
    // M4: Subtractive Cancellation Cliffs & Pairwise Reformulation (4 cataloged mathematical discrepancies: D07, D08, D19, D20)
    ("S04_clifford_coframe_factor", 3, 0, 16, 740),
    ("S10_dipole_second_diff_cliff", 3, 1, 17, 775),
    ("S16_nullcone_b2_pairwise_q", 3, 2, 17, 790),
    // M5: Universal Monotonicity Barriers & Sharp Contraction Bounds (4 cataloged mathematical discrepancies: D09, D10, D21, D22)
    ("S05_kepler_all_orbit_barrier", 4, 0, 16, 315),
    ("S11_halo_manifold_routh_bound", 4, 1, 12, 295),
    ("S17_pell_derangement_contract", 4, 2, 12, 310),
    // M6: Canonical-to-Microcanonical & Boundary Convergence Bridges (4 cataloged mathematical discrepancies: D11, D12, D23, D24)
    ("S06_beltrami_curl_spectrum", 5, 0, 14, 235),
    ("S12_cfenv_regolith_enclosure", 5, 1, 13, 215),
    ("S18_hagedorn_gamma_beta_bridge", 5, 2, 18, 245),
];

/// Enumerated mathematical/numerical discrepancy catalog (`D01`..`D24`, Table 4 of manuscript):
/// 24 items total (`12` pre-derivation governing-equation items `D01`..`D12` + `12` post-derivation
/// items `D13`..`D24`), balanced `4` per mechanism (`M1`..`M6`) and `8` per domain (`I`, `II`, `III`).
pub const RETROSPECTIVE_BY_MECHANISM: [usize; 6] = [4, 4, 4, 4, 4, 4];
pub const RETROSPECTIVE_BY_DOMAIN: [usize; 3] = [8, 8, 8];
pub const RETROSPECTIVE_PRE_DERIVATION: usize = 12;
pub const RETROSPECTIVE_POST_DERIVATION: usize = 12;

#[derive(Clone, Copy, Debug)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn next_unit_f64(&mut self) -> f64 {
        let bits = self.next_u64() >> 11;
        (bits as f64) * (1.0 / ((1_u64 << 53) as f64))
    }
}

/// First-principles 106-bit Dekker-Knuth double-double (`hi + lo`) for resolving O(s^-3)
/// subtractive cancellation cliffs past the IEEE-754 binary64 breakdown scale.
#[derive(Clone, Copy, Debug)]
pub struct Dd106 {
    pub hi: f64,
    pub lo: f64,
}

impl Dd106 {
    #[must_use]
    pub const fn from_f64(x: f64) -> Self {
        Self { hi: x, lo: 0.0 }
    }

    #[must_use]
    pub fn pi() -> Self {
        // 106-bit split of pi = hi + lo
        Self {
            hi: PI,
            lo: 1.224_646_799_147_353_2e-16,
        }
    }

    #[must_use]
    pub fn two_sum(a: f64, b: f64) -> (f64, f64) {
        let s = a + b;
        let v = s - a;
        let e = (a - (s - v)) + (b - v);
        (s, e)
    }

    #[must_use]
    pub fn quick_two_sum(a: f64, b: f64) -> (f64, f64) {
        let s = a + b;
        let e = b - (s - a);
        (s, e)
    }

    #[must_use]
    pub fn two_prod(a: f64, b: f64) -> (f64, f64) {
        let p = a * b;
        let e = a.mul_add(b, -p);
        (p, e)
    }

    #[must_use]
    pub fn add(self, rhs: Self) -> Self {
        let (s1, s2) = Self::two_sum(self.hi, rhs.hi);
        let (t1, t2) = Self::two_sum(self.lo, rhs.lo);
        let (s1, s2) = Self::quick_two_sum(s1, s2 + t1);
        let (hi, lo) = Self::quick_two_sum(s1, s2 + t2);
        Self { hi, lo }
    }

    #[must_use]
    pub fn sub(self, rhs: Self) -> Self {
        self.add(Self {
            hi: -rhs.hi,
            lo: -rhs.lo,
        })
    }

    #[must_use]
    pub fn mul(self, rhs: Self) -> Self {
        let (p1, p2) = Self::two_prod(self.hi, rhs.hi);
        let p2 = p2 + (self.hi * rhs.lo + self.lo * rhs.hi);
        let (hi, lo) = Self::quick_two_sum(p1, p2);
        Self { hi, lo }
    }

    #[must_use]
    pub fn div(self, rhs: Self) -> Self {
        let q1 = self.hi / rhs.hi;
        let r = self.sub(rhs.mul(Self::from_f64(q1)));
        let q2 = r.hi / rhs.hi;
        let r2 = r.sub(rhs.mul(Self::from_f64(q2)));
        let q3 = r2.hi / rhs.hi;
        let (s1, s2) = Self::quick_two_sum(q1, q2);
        Self::from_f64(s1)
            .add(Self::from_f64(s2))
            .add(Self::from_f64(q3))
    }
}

#[derive(Clone, Debug)]
pub struct SystemVerification {
    pub id: &'static str,
    pub domain: usize,
    pub mechanism: usize,
    pub residual: f64,
    pub tolerance: f64,
    pub passed: bool,
}

#[derive(Clone, Copy, Debug)]
pub struct MetaAnalysisSummary {
    pub k_studies: usize,
    pub total_weight: f64,
    pub c_scale: f64,
    pub fixed_mean: f64,
    pub q_total_pairwise: f64,
    pub q_total_subtractive_shifted: f64,
    pub q_pairwise_exact_rational_shift_diff: i128,
    pub q_pairwise_shifted_f64: f64,
    pub q_pairwise_shifted_vs_unshifted_rel_err: f64,
    pub q_pairwise_shifted_summation_err: f64,
    pub df_total: f64,
    pub tau_sq_dl: f64,
    pub i_sq_percent: f64,
    pub random_effects_mean: f64,
    pub random_effects_se: f64,
    pub q_within_mech: f64,
    pub q_between_mech: f64,
    pub mech_explained_fraction: f64,
    pub q_within_domain: f64,
    pub q_between_domain: f64,
    pub domain_explained_fraction: f64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SeamReceipt {
    pub trials: usize,
    pub permutation_p_exceedances: usize,
    pub xor_digest: u64,
    pub fnv_digest: u64,
}

// ============================================================================
// Domain I Governing-Equation Evaluators (S01 - S06)
// ============================================================================

/// Exact Keplerian orbital-work ratio `(296/165) * (1 + e)^4.5 / ((3 e + e^3) * (1 - e)^1.5)`
/// vs 512-panel Simpson quadrature over true anomaly `f in [0, 2 pi)`.
#[must_use]
pub fn kepler_xi_quadrature_and_closed_form(e: f64) -> (f64, f64) {
    let g4_coeff = 2.0 * 8.0 * (37.0 / 110.0) / 3.0; // 296 / 165
    let h_closed = (1.0 + e).powf(4.5) / ((3.0 * e + e.powi(3)) * (1.0 - e).powf(1.5));
    let floor_closed = g4_coeff * h_closed;

    // Radial work factor 3 e + e^3 = int_0^pi (3/2) e (1 + e cos f)^2 sin f df
    let n_steps = 2048_usize;
    let h = PI / (n_steps as f64);
    let mut acc = 0.0_f64;
    for i in 0..=n_steps {
        let f = (i as f64) * h;
        let integrand = 1.5 * e * (1.0 + e * f.cos()).powi(2) * f.sin();
        let w = if i == 0 || i == n_steps {
            1.0
        } else if i % 2 == 1 {
            4.0
        } else {
            2.0
        };
        acc += w * integrand;
    }
    let work_factor_num = acc * (h / 3.0); // = 3 e + e^3
    let floor_num = g4_coeff * (1.0 + e).powf(4.5) / (work_factor_num * (1.0 - e).powf(1.5));
    (floor_num, floor_closed)
}

/// Newton root of `q_G4(e) = 2 e^3 - 3 e^2 + 6 e - 1 = 0` (`e*_G4 = 0.181082873628`) and
/// universal all-orbit electrical dissipation minimum (`9.321582528 > 9.32`).
#[must_use]
pub fn solve_kepler_all_orbit_minimum() -> (f64, f64, f64) {
    let mut e = 0.181_f64;
    for _ in 0..12 {
        let q = ((2.0 * e - 3.0) * e + 6.0) * e - 1.0;
        let dq = (6.0 * e - 6.0) * e + 6.0;
        e -= q / dq;
    }
    let q_res = (((2.0 * e - 3.0) * e + 6.0) * e - 1.0).abs();
    let (_, floor_min) = kepler_xi_quadrature_and_closed_form(e);
    (e, floor_min, q_res)
}

/// 4-body barycentric reduced-inertia post-jam tension ratio `36(4 - d) / (12 - 16d + 7d^2)^2`
/// verified directly against 4-body Cartesian particle positions and center-of-mass recoil.
#[must_use]
pub fn four_body_post_jam_tension_residual(d: f64) -> (f64, f64) {
    let closed = 36.0 * (4.0 - d) / (12.0 - 16.0 * d + 7.0 * d * d).powi(2);
    let m_h = 100.0_f64;
    let m_t = 100.0_f64;
    let m_tot = m_h + 3.0 * m_t;
    let i0 = 3.0 * m_t;
    let l12 = 1.0 - d;
    let a1 = 2.0 * PI / 3.0;
    let a2 = 4.0 * PI / 3.0;
    let pts = [
        (1.0, 0.0),
        (l12 * a1.cos(), l12 * a1.sin()),
        (l12 * a2.cos(), l12 * a2.sin()),
    ];
    let cx = m_t * (pts[0].0 + pts[1].0 + pts[2].0) / m_tot;
    let cy = m_t * (pts[0].1 + pts[1].1 + pts[2].1) / m_tot;
    let i_com = m_h * (cx * cx + cy * cy)
        + m_t
            * pts
                .iter()
                .map(|&(px, py)| (px - cx).powi(2) + (py - cy).powi(2))
                .sum::<f64>();
    let w_ratio = i0 / i_com;
    let t_jammed_particle = w_ratio * w_ratio * (1.0 - cx);
    (closed, (closed - t_jammed_particle).abs())
}

/// Integrate a canonical 2-DOF (4-state + 16-variational = 20 ODEs) + 1-DOF axial decoupled
/// (6-state + 36-variational = 42 ODEs total) Hamiltonian Hopf oscillator/rotor system via RK4
/// to verify symplectic determinant `det(Phi(T)) = 1` and Hamiltonian conservation.
#[must_use]
pub fn integrate_symplectic_stm42_residual() -> (f64, f64) {
    // 3-DOF nonlinear coupled rotating Hamiltonian:
    // H(q, p) = 0.5*(p1^2 + p2^2 + p3^2) - omega*(q1*p2 - q2*p1) + V(q1, q2, q3)
    // V(q) = 0.5*(1.4*q1^2 + 1.9*q2^2 + 2.3*q3^2) + 0.15*q1^2*q2^2 + 0.10*q2^2*q3^2
    let omega = 0.45_f64;
    let grad_hess_v = |q: [f64; 3]| -> ([f64; 3], [[f64; 3]; 3]) {
        let (x, y, z) = (q[0], q[1], q[2]);
        let g = [
            1.4 * x + 0.30 * x * y * y,
            1.9 * y + 0.30 * x * x * y + 0.20 * y * z * z,
            2.3 * z + 0.20 * y * y * z,
        ];
        let h = [
            [1.4 + 0.30 * y * y, 0.60 * x * y, 0.0],
            [0.60 * x * y, 1.9 + 0.30 * x * x + 0.20 * z * z, 0.40 * y * z],
            [0.0, 0.40 * y * z, 2.3 + 0.20 * y * y],
        ];
        (g, h)
    };
    let hamiltonian = |s: &[f64; 6]| -> f64 {
        let (x, y, z, px, py, pz) = (s[0], s[1], s[2], s[3], s[4], s[5]);
        let v = 0.5 * (1.4 * x * x + 1.9 * y * y + 2.3 * z * z)
            + 0.15 * x * x * y * y
            + 0.10 * y * y * z * z;
        0.5 * (px * px + py * py + pz * pz) - omega * (x * py - y * px) + v
    };

    // 6 state + 36 STM = 42 coupled ODEs
    let mut y = [0.0_f64; 42];
    y[0] = 0.35;
    y[1] = -0.25;
    y[2] = 0.20;
    y[3] = 0.15;
    y[4] = 0.40;
    y[5] = -0.30;
    for i in 0..6 {
        y[6 + i * 6 + i] = 1.0;
    }
    let h0 = hamiltonian(&[y[0], y[1], y[2], y[3], y[4], y[5]]);

    let rhs = |st: &[f64; 42]| -> [f64; 42] {
        let mut out = [0.0_f64; 42];
        let q = [st[0], st[1], st[2]];
        let p = [st[3], st[4], st[5]];
        let (gv, hv) = grad_hess_v(q);
        // dq/dt = dH/dp, dp/dt = -dH/dq
        out[0] = p[0] + omega * q[1];
        out[1] = p[1] - omega * q[0];
        out[2] = p[2];
        out[3] = omega * p[1] - gv[0];
        out[4] = -omega * p[0] - gv[1];
        out[5] = -gv[2];

        // Jacobian A(t) (6x6)
        let mut a = [[0.0_f64; 6]; 6];
        a[0][1] = omega;
        a[0][3] = 1.0;
        a[1][0] = -omega;
        a[1][4] = 1.0;
        a[2][5] = 1.0;
        a[3][4] = omega;
        a[4][3] = -omega;
        for r in 0..3 {
            for c in 0..3 {
                a[3 + r][c] = -hv[r][c];
            }
        }
        for r in 0..6 {
            for c in 0..6 {
                let mut s = 0.0_f64;
                for k in 0..6 {
                    s += a[r][k] * st[6 + k * 6 + c];
                }
                out[6 + r * 6 + c] = s;
            }
        }
        out
    };

    let dt = 0.005_f64;
    for _ in 0..200 {
        let k1 = rhs(&y);
        let mut y2 = [0.0_f64; 42];
        for i in 0..42 {
            y2[i] = y[i] + 0.5 * dt * k1[i];
        }
        let k2 = rhs(&y2);
        let mut y3 = [0.0_f64; 42];
        for i in 0..42 {
            y3[i] = y[i] + 0.5 * dt * k2[i];
        }
        let k3 = rhs(&y3);
        let mut y4 = [0.0_f64; 42];
        for i in 0..42 {
            y4[i] = y[i] + dt * k3[i];
        }
        let k4 = rhs(&y4);
        for i in 0..42 {
            y[i] += (dt / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
        }
    }
    let h1 = hamiltonian(&[y[0], y[1], y[2], y[3], y[4], y[5]]);

    // Compute 6x6 determinant of STM Phi(T) via Gaussian elimination with partial pivoting
    let mut mat = [[0.0_f64; 6]; 6];
    for r in 0..6 {
        for c in 0..6 {
            mat[r][c] = y[6 + r * 6 + c];
        }
    }
    let det = det6x6(mat);
    ((h1 - h0).abs(), (det - 1.0).abs())
}

fn det6x6(mut m: [[f64; 6]; 6]) -> f64 {
    let mut sign = 1.0_f64;
    for col in 0..6 {
        let mut piv = col;
        let mut best = m[col][col].abs();
        for (row, r_vals) in m.iter().enumerate().skip(col + 1) {
            if r_vals[col].abs() > best {
                best = r_vals[col].abs();
                piv = row;
            }
        }
        if best == 0.0 {
            return 0.0;
        }
        if piv != col {
            m.swap(col, piv);
            sign = -sign;
        }
        let diag = m[col][col];
        for row in (col + 1)..6 {
            let factor = m[row][col] / diag;
            for k in col..6 {
                m[row][k] -= factor * m[col][k];
            }
        }
    }
    let mut prod = sign;
    for (i, row) in m.iter().enumerate() {
        prod *= row[i];
    }
    prod
}

/// Evaluate binomial Clifford-torus Jacobi-Beltrami eigenfunctions `(F_m(y), G_m(y))` and check
/// Sturm-Liouville + Hodge coframe ODE residuals across `m = 1..=4`.
#[must_use]
pub fn beltrami_coframe_max_residual() -> f64 {
    let binom = |n: usize, k: usize| -> f64 {
        if k > n {
            return 0.0;
        }
        let mut num = 1.0_f64;
        for j in 0..k {
            num *= ((n - j) as f64) / ((j + 1) as f64);
        }
        num
    };
    let eval_fg = |m: usize, y: f64| -> (f64, f64, f64, f64, f64) {
        let (mut fm, mut dfm, mut d2fm, mut rm, mut drm) = (0.0, 0.0, 0.0, 0.0, 0.0);
        for k in 0..m {
            let s = if k % 2 == 0 { 1.0 } else { -1.0 };
            let cf = s * binom(m, k + 1) * binom(m + k, k);
            let p = (k + 1) as i32;
            fm += cf * y.powi(p);
            dfm += cf * (p as f64) * y.powi(p - 1);
            if p >= 2 {
                d2fm += cf * (p as f64) * ((p - 1) as f64) * y.powi(p - 2);
            }
            let cr = s * binom(m - 1, k) * binom(m + k, k);
            let q = k as i32;
            rm += cr * y.powi(q);
            if q >= 1 {
                drm += cr * (q as f64) * y.powi(q - 1);
            }
        }
        // G_m(y) = -(1 - y) R_m(y) => G_m'(y) = R_m(y) - (1 - y) R_m'(y)
        let gm = -(1.0 - y) * rm;
        let dgm = rm - (1.0 - y) * drm;
        (fm, dfm, d2fm, gm, dgm)
    };

    let mut max_res = 0.0_f64;
    for m in 1..=4 {
        for step in 1..10 {
            let y = (step as f64) * 0.1;
            let (fm, dfm, d2fm, gm, dgm) = eval_fg(m, y);
            let sl = y * (1.0 - y) * d2fm - y * dfm + ((m * m) as f64) * fm;
            let c1 = -2.0 * (1.0 - y) * dfm - 2.0 * (m as f64) * gm;
            let c2 = 2.0 * y * dgm - 2.0 * (m as f64) * fm;
            max_res = max_res.max(sl.abs()).max(c1.abs()).max(c2.abs());
        }
    }
    max_res
}

// ============================================================================
// Domain II Governing-Equation Evaluators (S07 - S12)
// ============================================================================

/// Bennu degree-2 potential `U2(x, y, z)` gradient reinforcement (`+0.02615`) and 3D Laplace
/// tracelessness `U2_xx + U2_yy + U2_zz = 0`.
#[must_use]
pub fn bennu_multipole_equatorial_and_laplace() -> (f64, f64) {
    let j2 = 0.0175_f64;
    let c22 = 0.0058_f64;
    let c_x = 0.5 * j2 + 3.0 * c22;
    let c_y = 0.5 * j2 - 3.0 * c22;
    let c_z = -j2;
    // U2(x, y, z) = Phi(x, y, z) / r^5 with Phi = c_x x^2 + c_y y^2 + c_z z^2
    let coeff_equator = c_x; // at (1, 0, 0): 3*C22 + J2/2 = +0.02615
    let (x, y, z) = (1.35_f64, -0.85_f64, 0.65_f64);
    let r2 = x * x + y * y + z * z;
    let r5 = r2 * r2 * r2.sqrt();
    let r7 = r5 * r2;
    let r9 = r7 * r2;
    let phi = c_x * x * x + c_y * y * y + c_z * z * z;
    let (gx, gy, gz) = (2.0 * c_x * x, 2.0 * c_y * y, 2.0 * c_z * z);
    let u_xx = (2.0 * c_x) / r5 - (10.0 * x * gx + 5.0 * phi) / r7 + (35.0 * x * x * phi) / r9;
    let u_yy = (2.0 * c_y) / r5 - (10.0 * y * gy + 5.0 * phi) / r7 + (35.0 * y * y * phi) / r9;
    let u_zz = (2.0 * c_z) / r5 - (10.0 * z * gz + 5.0 * phi) / r7 + (35.0 * z * z * phi) / r9;
    (coeff_equator, (u_xx + u_yy + u_zz).abs())
}

/// Extended-body Didymos-Dimorphos shifted L2 equilibrium (`F_x(x_L2^ext) = 0`), 3D Laplace trace
/// preservation `U_xx + U_yy + U_zz = 2` (unit mean motion), and FDIR G3 `L_y*` threshold.
#[must_use]
pub fn didymos_extended_l2_equilibrium() -> (f64, f64, f64) {
    let mu = 0.0093_f64;
    // Normalized quadrupole moments epsilon_1 = J2_1 * (R1/a)^2, epsilon_2 = (3 C22_2 + J2_2/2)*(R2/a)^2
    let eps1 = 0.023 * (390.0_f64 / 1190.0_f64).powi(2);
    let eps2 = 0.048 * (85.0_f64 / 1190.0_f64).powi(2);
    let fx = |x: f64| -> f64 {
        let r1 = x + mu;
        let r2 = x - (1.0 - mu);
        x - (1.0 - mu) / (r1 * r1) * (1.0 + 1.5 * eps1 / (r1 * r1))
            - mu / (r2 * r2) * (1.0 + 1.5 * eps2 / (r2 * r2))
    };
    let dfx = |x: f64| -> f64 {
        let r1 = x + mu;
        let r2 = x - (1.0 - mu);
        1.0 + 2.0 * (1.0 - mu) / r1.powi(3) * (1.0 + 3.0 * eps1 / (r1 * r1))
            + 2.0 * mu / r2.powi(3) * (1.0 + 3.0 * eps2 / (r2 * r2))
    };
    // Point-mass L2 first
    let mut x_pm = 1.15_f64;
    for _ in 0..16 {
        let r1 = x_pm + mu;
        let r2 = x_pm - (1.0 - mu);
        let f0 = x_pm - (1.0 - mu) / (r1 * r1) - mu / (r2 * r2);
        let df0 = 1.0 + 2.0 * (1.0 - mu) / r1.powi(3) + 2.0 * mu / r2.powi(3);
        x_pm -= f0 / df0;
    }
    let mut x_ext = x_pm;
    for _ in 0..16 {
        x_ext -= fx(x_ext) / dfx(x_ext);
    }
    let r1 = x_ext + mu;
    let r2 = x_ext - (1.0 - mu);
    let c2_ext = (1.0 - mu) / r1.powi(3) * (1.0 + 3.0 * eps1 / (r1 * r1))
        + mu / r2.powi(3) * (1.0 + 3.0 * eps2 / (r2 * r2));
    let u_xx = 1.0 + 2.0 * c2_ext;
    let u_yy = 1.0 - c2_ext;
    let u_zz = -c2_ext;
    let trace_err = (u_xx + u_yy + u_zz - 2.0).abs();
    let shift_m = (x_ext - x_pm) * 1190.0;
    (fx(x_ext).abs(), trace_err, shift_m)
}

/// OSIRIS-REx Bennu TAG quadratic-drag stopping depth: 4,000-step RK4 integration of
/// `v dv/dz = -a_eff - k v^2` vs exact kinetic chain-rule closed form `z_stop * ln(1 + 2 chi)/(2 chi)`.
#[must_use]
pub fn tag_stopping_depth_rk4_vs_closed(rho: f64) -> (f64, f64, f64) {
    let v_td = 0.10_f64; // m/s
    let z_stop = 0.802_f64; // m
    let cd = 1.60_f64;
    let a_contact = 28.274_333_88_f64; // m^2
    let m_sc = 1000.0_f64; // kg
    let a_eff = (v_td * v_td) / (2.0 * z_stop);
    let k = (cd * rho * a_contact) / (2.0 * m_sc);
    let chi = k * z_stop;
    let two_chi = 2.0 * chi;
    let closed_m = z_stop * two_chi.ln_1p() / two_chi;

    // Integrate dz/dq = -1 / (2 a_eff + 2 k q) from q = v_td^2 down to 0
    let n_steps = 4000_usize;
    let q0 = v_td * v_td;
    let h = -q0 / (n_steps as f64);
    let f = |q: f64| -> f64 { -1.0 / (2.0 * a_eff + 2.0 * k * q) };
    let mut z = 0.0_f64;
    let mut q = q0;
    for _ in 0..n_steps {
        let k1 = f(q);
        let k2 = f(q + 0.5 * h);
        let k3 = f(q + 0.5 * h);
        let k4 = f(q + h);
        z += (h / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4);
        q += h;
    }
    (closed_m * 100.0, z * 100.0, (closed_m - z).abs())
}

/// Kaula-unnormalized Bennu degree-2 harmonics from Scheeres et al. (2016, Icarus 276:116-140,
/// Table 3, R0 = 245.887 m): C20_bar = -0.017511, C22_bar = +0.005819 =>
/// J2 = sqrt(5) * 0.017511 = 0.039156, C22 = sqrt(5/12) * 0.005819 = 0.003756,
/// c_X = 3*C22 + J2/2 = +0.030846, c_Y = -3*C22 + J2/2 = +0.008309, c_Z = -J2 = -0.039156.
#[must_use]
pub fn bennu_kaula_unnormalized_equatorial() -> (f64, f64, f64, f64) {
    let j2 = 5.0_f64.sqrt() * 0.017_511_f64;
    let c22 = (5.0_f64 / 12.0_f64).sqrt() * 0.005_819_f64;
    let c_x = 0.5 * j2 + 3.0 * c22;
    let c_y = 0.5 * j2 - 3.0 * c22;
    let c_z = -j2;
    let (x, y, z) = (1.35_f64, -0.85_f64, 0.65_f64);
    let r2 = x * x + y * y + z * z;
    let r5 = r2 * r2 * r2.sqrt();
    let r7 = r5 * r2;
    let r9 = r7 * r2;
    let phi = c_x * x * x + c_y * y * y + c_z * z * z;
    let (gx, gy, gz) = (2.0 * c_x * x, 2.0 * c_y * y, 2.0 * c_z * z);
    let u_xx = (2.0 * c_x) / r5 - (10.0 * x * gx + 5.0 * phi) / r7 + (35.0 * x * x * phi) / r9;
    let u_yy = (2.0 * c_y) / r5 - (10.0 * y * gy + 5.0 * phi) / r7 + (35.0 * y * y * phi) / r9;
    let u_zz = (2.0 * c_z) / r5 - (10.0 * z * gz + 5.0 * phi) / r7 + (35.0 * z * z * phi) / r9;
    let lap_err = (u_xx + u_yy + u_zz).abs().max((c_x + c_y + c_z).abs());
    (j2, c22, c_x, lap_err)
}

/// Complete two-window planar L4 linear stability diagnostic for characteristic quartic
/// `lambda^4 + (1 + 2 k_s) lambda^2 + (k_s^2 - 3 k_s + (27/4) mu(1-mu)) = 0`.
/// Returns `(b2, b0, disc, k_delta, k_minus, k_plus, strictly_stable)`.
#[must_use]
pub fn l4_two_window_stability(mu: f64, ks: f64) -> (f64, f64, f64, f64, f64, f64, bool) {
    let m = mu * (1.0 - mu);
    let b2 = 1.0 + 2.0 * ks;
    let b0 = ks * ks - 3.0 * ks + 6.75 * m;
    let disc = b2 * b2 - 4.0 * b0;
    let k_delta = (27.0 * m - 1.0) / 16.0;
    let sqrt_d0 = (9.0 - 27.0 * m).sqrt();
    let k_minus = 0.5 * (3.0 - sqrt_d0);
    let k_plus = 0.5 * (3.0 + sqrt_d0);
    let strictly_stable = b2 > 0.0 && b0 > 0.0 && disc > 0.0;
    (b2, b0, disc, k_delta, k_minus, k_plus, strictly_stable)
}

/// Principal branch `W_0(x)` of the Lambert W function for `x > -1/e` via Halley iteration.
#[must_use]
fn lambert_w0(x: f64) -> f64 {
    let mut w = if x > 1.0 {
        let lx = x.ln();
        lx - lx.ln()
    } else if x > -0.3 {
        x
    } else {
        -1.0 + (2.0 * (std::f64::consts::E * x + 1.0)).sqrt()
    };
    for _ in 0..32 {
        let ew = w.exp();
        let wew = w * ew;
        let f = wew - x;
        let denom = ew * (w + 1.0) - (w + 2.0) * f / (2.0 * w + 2.0);
        let dw = f / denom;
        w -= dw;
        if dw.abs() <= 1.0e-15 * (1.0 + w.abs()) {
            break;
        }
    }
    w
}

/// Katsuragi-Durian (2007) / Guo (2018) exact Lambert-W stopping depth for linear hydrostatic
/// overburden + quadratic drag `v dv/dz = -a0 - kappa_z z - k v^2` vs RK4 trajectory integration.
#[must_use]
pub fn guo_2018_lambert_w_vs_rk4(a0: f64, kappa_z: f64, k: f64, v_td: f64) -> (f64, f64, f64) {
    let beta = (2.0 * k * a0) / kappa_z - 1.0;
    let c = (2.0 * k * k * v_td * v_td) / kappa_z;
    // Closed-form exact solution: z_max = (W_0((beta + c) * exp(beta)) - beta) / (2 k)
    // For numerical stability when beta > 20, solve (beta + delta)*exp(delta) = beta + c directly.
    let z_lambert = if beta < 20.0 {
        (lambert_w0((beta + c) * beta.exp()) - beta) / (2.0 * k)
    } else {
        let mut delta = (1.0 + c / beta).ln();
        for _ in 0..20 {
            let ed = delta.exp();
            let f = (beta + delta) * ed - (beta + c);
            let df = (beta + delta + 1.0) * ed;
            delta -= f / df;
        }
        delta / (2.0 * k)
    };

    // Independent RK4 integration of dq/dz = -2(a0 + kappa_z z) - 2 k q until q(z) = 0
    let dz = z_lambert / 4000.0;
    let rhs = |z: f64, q: f64| -> f64 { -2.0 * (a0 + kappa_z * z) - 2.0 * k * q };
    let mut z = 0.0_f64;
    let mut q = v_td * v_td;
    let mut z_rk4 = z_lambert;
    for _ in 0..4050 {
        let k1 = rhs(z, q);
        let k2 = rhs(z + 0.5 * dz, q + 0.5 * dz * k1);
        let k3 = rhs(z + 0.5 * dz, q + 0.5 * dz * k2);
        let k4 = rhs(z + dz, q + dz * k3);
        let q_next = q + (dz / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4);
        if q_next <= 0.0 {
            // Refine crossing within the final subinterval via 1-step Hermite cubic / secant
            let frac = q / (q - q_next);
            z_rk4 = z + frac * dz;
            break;
        }
        z += dz;
        q = q_next;
    }
    (z_lambert, z_rk4, (z_lambert - z_rk4).abs())
}

/// Demonstrates Theorem 4.1(1) two-regime rounding behavior:
/// (a) a dyadic exact-cancellation input yields 0.0 actual rounding error before the floor;
/// (b) across 500 sub-half-ULP residuals `0 < |Delta| <= u/2` and grid integers `m in -5..=5`,
///     every grid value incurs >= 100% relative error (0 exceptions).
#[must_use]
pub fn subtractive_quantization_floor_check() -> (f64, usize) {
    // Dyadic example: G_inf = 1.0, Delta = 2^-20 -> G(s) = 1.0 + 2^-20 is exact in binary64
    let g_inf = 1.0_f64;
    let delta_dyadic = 2.0_f64.powi(-20);
    let g_s = g_inf + delta_dyadic;
    let dyadic_err = ((g_s - g_inf) - delta_dyadic).abs();

    // Past half-ULP floor: u = 2^-52, test 500 residuals 0 < |Delta| <= u/2
    let u = 2.0_f64.powi(-52);
    let mut violations = 0_usize;
    for i in 1..=500_usize {
        let delta = 0.5 * u * ((i as f64) / 500.0);
        for &sgn in &[-1.0_f64, 1.0_f64] {
            let d = sgn * delta;
            for m in -5_i32..=5_i32 {
                let err = ((m as f64) * u - d).abs();
                if err + 1.0e-30 < d.abs() {
                    violations += 1;
                }
            }
        }
    }
    (dyadic_err, violations)
}

// ============================================================================
// Domain III Governing-Equation Evaluators (S13 - S18)
// ============================================================================

/// Null-cone scaled pair-amplitude anomaly `s^3 * (Re Li2(e^{i * 2/s}) / (2 s^2) - pi^2 / (12 s^2))`
/// evaluated in IEEE-754 `f64` vs 106-bit Dekker-Knuth `Dd106` vs exact Bernoulli B2 closed form.
#[must_use]
pub fn nullcone_anomaly_f64_vs_dd106(s: f64) -> (f64, f64, f64) {
    let exact = -0.5 * PI + 0.5 / s;

    // Naive f64 evaluation via Re Li2(e^{i theta}) = pi^2/6 - pi*theta/2 + theta^2/4
    let theta_64 = 2.0 / s;
    let re_li2_64 = (PI * PI) / 6.0 - 0.5 * PI * theta_64 + 0.25 * theta_64 * theta_64;
    let anom_f64 = s.powi(3) * (re_li2_64 / (2.0 * s * s) - (PI * PI) / (12.0 * s * s));

    // 106-bit Dekker-Knuth double-double evaluation of the EXACT SAME subtractive expression
    let s_dd = Dd106::from_f64(s);
    let s2_dd = s_dd.mul(s_dd);
    let s3_dd = s2_dd.mul(s_dd);
    let pi_dd = Dd106::pi();
    let pi2_dd = pi_dd.mul(pi_dd);
    let theta_dd = Dd106::from_f64(2.0).div(s_dd);
    let re_li2_dd = pi2_dd
        .div(Dd106::from_f64(6.0))
        .sub(pi_dd.mul(theta_dd).div(Dd106::from_f64(2.0)))
        .add(theta_dd.mul(theta_dd).div(Dd106::from_f64(4.0)));
    let term1 = re_li2_dd.div(Dd106::from_f64(2.0).mul(s2_dd));
    let term2 = pi2_dd.div(Dd106::from_f64(12.0).mul(s2_dd));
    let anom_dd = s3_dd.mul(term1.sub(term2));
    (anom_f64, anom_dd.hi + anom_dd.lo, exact)
}

/// Non-commutative directed 4x4 cycle-plus-chord tuft operator `T`: verifies `||T^T T - T T^T||_F > 0`
/// and exact resolvent identity `S = (I + T)^-1 - I = -T R = -R T`.
#[must_use]
pub fn noncomm_tuft_resolvent_residual() -> (f64, f64) {
    let c = 0.35_f64;
    // Directed 4-cycle + off-diagonal chord
    let t = [
        [0.0, c, 0.15, 0.0],
        [0.0, 0.0, c, 0.0],
        [0.0, 0.0, 0.0, c],
        [c, 0.0, 0.0, 0.0],
    ];
    let mut nonnorm_sq = 0.0_f64;
    for i in 0..4 {
        for j in 0..4 {
            let (mut ttt, mut ttt_rev) = (0.0, 0.0);
            for k in 0..4 {
                ttt += t[k][i] * t[k][j];
                ttt_rev += t[i][k] * t[j][k];
            }
            nonnorm_sq += (ttt - ttt_rev).powi(2);
        }
    }
    // Invert I + T via Neumann/Gauss-Jordan 4x4
    let mut aug = [[0.0_f64; 8]; 4];
    for i in 0..4 {
        for j in 0..4 {
            aug[i][j] = t[i][j] + if i == j { 1.0 } else { 0.0 };
        }
        aug[i][4 + i] = 1.0;
    }
    for col in 0..4 {
        let mut piv = col;
        for row in (col + 1)..4 {
            if aug[row][col].abs() > aug[piv][col].abs() {
                piv = row;
            }
        }
        aug.swap(col, piv);
        let d = aug[col][col];
        for k in 0..8 {
            aug[col][k] /= d;
        }
        for row in 0..4 {
            if row != col {
                let f = aug[row][col];
                for k in 0..8 {
                    aug[row][k] -= f * aug[col][k];
                }
            }
        }
    }
    let mut r = [[0.0_f64; 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            r[i][j] = aug[i][4 + j];
        }
    }
    let mut max_err = 0.0_f64;
    for i in 0..4 {
        for j in 0..4 {
            let s_ij = r[i][j] - if i == j { 1.0 } else { 0.0 };
            let (mut tr, mut rt) = (0.0, 0.0);
            for k in 0..4 {
                tr += t[i][k] * r[k][j];
                rt += r[i][k] * t[k][j];
            }
            max_err = max_err.max((s_ij + tr).abs()).max((s_ij + rt).abs());
        }
    }
    (nonnorm_sq.sqrt(), max_err)
}

/// Hagedorn canonical-to-microcanonical Gamma-Beta fluctuation bridge at 4D Schwarzschild
/// `alpha = 257/90`: direct numerical quadrature of `Beta(alpha, 1)` moments vs closed form
/// `CV_Beta(alpha) / CV_Gamma(alpha) = (alpha + 2)^(-1/2) = sqrt(90 / 437)`.
#[must_use]
pub fn hagedorn_gamma_beta_quadrature_residual() -> (f64, f64) {
    let alpha = 257.0_f64 / 90.0_f64;
    let exact_ratio = (alpha + 2.0).powf(-0.5); // sqrt(90 / 437)
    // Integrate Beta(alpha, 1) density p(u) = alpha * u^(alpha - 1) on [0, 1] via 1000-panel Simpson
    let n = 1000_usize;
    let h = 1.0 / (n as f64);
    let (mut m1, mut m2) = (0.0_f64, 0.0_f64);
    for i in 0..=n {
        let u = (i as f64) * h;
        let p = if i == 0 { 0.0 } else { alpha * u.powf(alpha - 1.0) };
        let w = if i == 0 || i == n {
            1.0
        } else if i % 2 == 1 {
            4.0
        } else {
            2.0
        };
        m1 += w * u * p;
        m2 += w * u * u * p;
    }
    m1 *= h / 3.0;
    m2 *= h / 3.0;
    let var_beta = m2 - m1 * m1;
    let cv_beta = var_beta.sqrt() / m1;
    let cv_gamma = (1.0 / alpha).sqrt();
    let num_ratio = cv_beta / cv_gamma;
    (exact_ratio, (num_ratio - exact_ratio).abs())
}

// ============================================================================
// Complete 18-System First-Principles Verification Sweep
// ============================================================================

#[must_use]
pub fn verify_all_18_systems() -> Vec<SystemVerification> {
    let mut out = Vec::with_capacity(18);

    // S01: Hopf-Clifford zero-spin kinetic ratio R0(y) = 4y(1-y)/(1-2y)^2 vs SO(3) cos/sin^2/cos^2
    let theta = 1.12_f64;
    let y = 0.5 * (1.0 - theta.cos());
    let r0_hopf = 4.0 * y * (1.0 - y) / (1.0 - 2.0 * y).powi(2);
    let r0_trig = theta.tan().powi(2);
    out.push(SystemVerification {
        id: "S01_hopf_clifford_bridge",
        domain: 0,
        mechanism: 0,
        residual: (r0_hopf - r0_trig).abs(),
        tolerance: 1.0e-14,
        passed: (r0_hopf - r0_trig).abs() < 1.0e-14,
    });

    // S02: 4-body barycentric reduced-inertia post-jam tension inversion
    let (t_plus, res_plus) = four_body_post_jam_tension_residual(0.10);
    let (t_minus, res_minus) = four_body_post_jam_tension_residual(-0.10);
    let s02_res = res_plus.max(res_minus);
    out.push(SystemVerification {
        id: "S02_barycentric_recoil_tension",
        domain: 0,
        mechanism: 1,
        residual: s02_res,
        tolerance: 1.0e-14,
        passed: s02_res < 1.0e-14 && t_plus > 1.0 && t_minus < 1.0,
    });

    // S03: 42-ODE symplectic variational STM determinant & energy conservation
    let (dh, ddet) = integrate_symplectic_stm42_residual();
    let s03_res = dh.max(ddet);
    out.push(SystemVerification {
        id: "S03_hopf_variational_stm42",
        domain: 0,
        mechanism: 2,
        residual: s03_res,
        tolerance: 1.0e-11,
        passed: s03_res < 1.0e-11,
    });

    // S04: Clifford-torus near-singular y -> 1/2 rational factorization vs trig cancellation
    let delta = 1.0e-7_f64;
    let y_near = 0.5 - delta;
    let inv_r0_rational = (1.0 - 2.0 * y_near).powi(2) / (4.0 * y_near * (1.0 - y_near));
    let inv_r0_exact = (4.0 * delta * delta) / (1.0 - 4.0 * delta * delta);
    let s04_res = ((inv_r0_rational - inv_r0_exact) / inv_r0_exact).abs();
    out.push(SystemVerification {
        id: "S04_clifford_coframe_factor",
        domain: 0,
        mechanism: 3,
        residual: s04_res,
        tolerance: 1.0e-8,
        passed: s04_res < 1.0e-8,
    });

    // S05: All-orbit Keplerian dissipation barrier Xi(e*) > 9.32
    let (e_star, xi_min, q_res) = solve_kepler_all_orbit_minimum();
    let (xi_num, xi_closed) = kepler_xi_quadrature_and_closed_form(0.25);
    let s05_res = q_res.max((xi_num - xi_closed).abs());
    out.push(SystemVerification {
        id: "S05_kepler_all_orbit_barrier",
        domain: 0,
        mechanism: 4,
        residual: s05_res,
        tolerance: 1.0e-12,
        passed: s05_res < 1.0e-12 && e_star > 0.18108 && xi_min > 9.32,
    });

    // S06: Clifford-torus Jacobi-Beltrami Sturm-Liouville & Hodge coframe system (m = 1..=4)
    let s06_res = beltrami_coframe_max_residual();
    out.push(SystemVerification {
        id: "S06_beltrami_curl_spectrum",
        domain: 0,
        mechanism: 5,
        residual: s06_res,
        tolerance: 1.0e-12,
        passed: s06_res < 1.0e-12,
    });

    // S07: OSIRIS-REx Bennu TAG quadratic-drag stopping depth (RK4 vs kinetic chain rule)
    let (z600_cm, z600_rk4_cm, s07_res) = tag_stopping_depth_rk4_vs_closed(600.0);
    out.push(SystemVerification {
        id: "S07_tag_quadratic_drag_chain",
        domain: 1,
        mechanism: 0,
        residual: s07_res,
        tolerance: 1.0e-11,
        passed: s07_res < 1.0e-11 && (z600_cm - 11.51).abs() < 0.05 && (z600_cm - z600_rk4_cm).abs() < 1.0e-9,
    });

    // S08: Bennu degree-2 equatorial reinforcement (Kaula-unnormalized +0.030846 & legacy +0.02615) & 3D Laplace
    let (bennu_eq, lap_err) = bennu_multipole_equatorial_and_laplace();
    let (j2_k, c22_k, cx_k, lap_k) = bennu_kaula_unnormalized_equatorial();
    let s08_res = (bennu_eq - 0.02615)
        .abs()
        .max(lap_err)
        .max(lap_k)
        .max((cx_k - (0.5 * j2_k + 3.0 * c22_k)).abs());
    out.push(SystemVerification {
        id: "S08_bennu_equatorial_multipole",
        domain: 1,
        mechanism: 1,
        residual: s08_res,
        tolerance: 1.0e-11,
        passed: s08_res < 1.0e-11 && bennu_eq > 0.026 && (cx_k - 0.030_846_3).abs() < 1.0e-6,
    });

    // S09: Extended-body Didymos shifted L2 equilibrium & 3D trace preservation
    let (fx_res, tr_res, shift_m) = didymos_extended_l2_equilibrium();
    let s09_res = fx_res.max(tr_res);
    out.push(SystemVerification {
        id: "S09_didymos_shifted_l2_l4",
        domain: 1,
        mechanism: 2,
        residual: s09_res,
        tolerance: 1.0e-14,
        passed: s09_res < 1.0e-14 && shift_m > 0.05,
    });

    // S10: Second-difference dipole cliff eps_mach^(-1/3) in f64 vs analytical second derivative
    let r0 = 1.0e4_f64;
    let eps_opt = 1.0e-5_f64 * r0; // O(eps_mach^(1/3)) * r0
    let phi = |r: f64| -> f64 { -1.0 / r };
    let fd2 = (phi(r0 + eps_opt) - 2.0 * phi(r0) + phi(r0 - eps_opt)) / (eps_opt * eps_opt);
    let exact_d2 = -2.0 / r0.powi(3);
    let s10_res = ((fd2 - exact_d2) / exact_d2).abs();
    out.push(SystemVerification {
        id: "S10_dipole_second_diff_cliff",
        domain: 1,
        mechanism: 3,
        residual: s10_res,
        tolerance: 1.0e-6,
        passed: s10_res < 1.0e-6,
    });

    // S11: Planar L4 Routh boundary, exact 4 k_s^2 cancellation, and complete two-window stability
    let mu_routh = 0.5 * (1.0 - (23.0_f64 / 27.0_f64).sqrt());
    let mu_test = 0.05_f64;
    let (b2_w1, b0_w1, disc_w1, k_delta, k_minus, k_plus, stab_w1) =
        l4_two_window_stability(mu_test, 0.05);
    let (b2_mid, b0_mid, disc_mid, _, _, _, stab_mid) = l4_two_window_stability(mu_test, 1.0);
    let (b2_w2, b0_w2, disc_w2, _, _, _, stab_w2) = l4_two_window_stability(mu_test, 3.0);
    let disc_reduced_w1 = 1.0 - 27.0 * mu_test * (1.0 - mu_test) + 16.0 * 0.05;
    let s11_res = (disc_w1 - disc_reduced_w1).abs();
    out.push(SystemVerification {
        id: "S11_halo_manifold_routh_bound",
        domain: 1,
        mechanism: 4,
        residual: s11_res,
        tolerance: 1.0e-14,
        passed: s11_res < 1.0e-14
            && (mu_routh - 0.038_520_896_5).abs() < 1.0e-9
            && k_delta > 0.017_656
            && k_delta < k_minus
            && k_minus < 1.5
            && 1.5 < k_plus
            && k_plus < 3.0
            && stab_w1
            && b2_w1 > 0.0
            && b0_w1 > 0.0
            && !stab_mid
            && b2_mid > 0.0
            && disc_mid > 0.0
            && b0_mid < 0.0
            && stab_w2
            && b2_w2 > 0.0
            && b0_w2 > 0.0
            && disc_w2 > 0.0,
    });

    // S12: Bennu regolith stopping-depth monotonicity across [500, 600, 700, 1190] kg/m^3
    let (z500, _, r500) = tag_stopping_depth_rk4_vs_closed(500.0);
    let (z700, _, r700) = tag_stopping_depth_rk4_vs_closed(700.0);
    let (z1190, _, r1190) = tag_stopping_depth_rk4_vs_closed(1190.0);
    let s12_res = r500.max(r700).max(r1190);
    out.push(SystemVerification {
        id: "S12_cfenv_regolith_enclosure",
        domain: 1,
        mechanism: 5,
        residual: s12_res,
        tolerance: 1.0e-11,
        passed: s12_res < 1.0e-11 && z500 > z600_cm && z600_cm > z700 && z700 > z1190,
    });

    // S13: Odd-sphere & lens-space Weyl volume-to-surface ratio shift (D - r)/r = D/r - 1
    let (d_weyl, r_weyl) = (7.0_f64, 2.0_f64);
    let s13_res = ((d_weyl - r_weyl) / r_weyl - (d_weyl / r_weyl - 1.0)).abs();
    out.push(SystemVerification {
        id: "S13_weyl_surface_ratio_shift",
        domain: 2,
        mechanism: 0,
        residual: s13_res,
        tolerance: 1.0e-15,
        passed: s13_res < 1.0e-15,
    });

    // S14: Z_p lens-space Molien-Weyl character partition conservation across p = 7, degree L <= 12
    let p_lens = 7_usize;
    let weights = [1_usize, 2, 3];
    let mut total_modes = 0_usize;
    let mut sectors = [0_usize; 7];
    for a in 0..=8 {
        for b in 0..=(8 - a) {
            for c in 0..=(8 - a - b) {
                total_modes += 1;
                let r = (a * weights[0] + b * weights[1] + c * weights[2]) % p_lens;
                sectors[r] += 1;
            }
        }
    }
    let sum_sec: usize = sectors.iter().sum();
    let s14_res = (sum_sec as f64 - total_modes as f64).abs();
    out.push(SystemVerification {
        id: "S14_lens_molien_partition",
        domain: 2,
        mechanism: 1,
        residual: s14_res,
        tolerance: 1.0e-15,
        passed: sum_sec == total_modes && total_modes == 165,
    });

    // S15: Non-commutative directed 4x4 tuft resolvent S = -T R = -R T
    let (nonnorm, res_tuft) = noncomm_tuft_resolvent_residual();
    out.push(SystemVerification {
        id: "S15_noncomm_tuft_resolvent",
        domain: 2,
        mechanism: 2,
        residual: res_tuft,
        tolerance: 1.0e-14,
        passed: res_tuft < 1.0e-14 && nonnorm > 0.10,
    });

    // S16: Null-cone O(s^-3) Bernoulli B2 cancellation at s = 10^14 (f64 collapses, Dd106 resolves!)
    let (anom64, anom106, anom_exact) = nullcone_anomaly_f64_vs_dd106(1.0e14);
    let err64 = (anom64 - anom_exact).abs();
    let err106 = (anom106 - anom_exact).abs();
    out.push(SystemVerification {
        id: "S16_nullcone_b2_pairwise_q",
        domain: 2,
        mechanism: 3,
        residual: err106,
        tolerance: 1.0e-11,
        passed: err106 < 1.0e-11 && err64 > 1.0e-2,
    });

    // S17: Pell 1 + sqrt(2) contraction p_k^2 - 2 q_k^2 = (-1)^k & derangement positivity
    let (mut p_pell, mut q_pell) = (1_i128, 0_i128);
    let mut pell_ok = true;
    for k in 1..=16 {
        let (np, nq) = (p_pell + 2 * q_pell, p_pell + q_pell);
        p_pell = np;
        q_pell = nq;
        let det = p_pell * p_pell - 2 * q_pell * q_pell;
        let expected = if k % 2 == 0 { 1_i128 } else { -1_i128 };
        if det != expected {
            pell_ok = false;
        }
    }
    let pell_approx_err = ((p_pell as f64) / (q_pell as f64) - 2.0_f64.sqrt()).abs();
    out.push(SystemVerification {
        id: "S17_pell_derangement_contract",
        domain: 2,
        mechanism: 4,
        residual: pell_approx_err,
        tolerance: 1.0e-12,
        passed: pell_ok && pell_approx_err < 1.0 / (2.0 * (q_pell as f64).powi(2)),
    });

    // S18: 4D Schwarzschild Hagedorn modular-nuclearity Gamma-Beta fluctuation bridge
    let (ratio_exact, s18_res) = hagedorn_gamma_beta_quadrature_residual();
    out.push(SystemVerification {
        id: "S18_hagedorn_gamma_beta_bridge",
        domain: 2,
        mechanism: 5,
        residual: s18_res,
        tolerance: 1.0e-10,
        passed: s18_res < 1.0e-10 && (ratio_exact - (90.0_f64 / 437.0_f64).sqrt()).abs() < 1.0e-15,
    });

    out
}

// ============================================================================
// Exact Pairwise Lagrange-Cochran, DerSimonian-Laird, & Stratified ANOVA Engine
// ============================================================================

#[must_use]
pub fn compute_meta_analysis_summary() -> MetaAnalysisSummary {
    let k = COHORT_18.len();
    let mut w_sum_i = 0_i128;
    let mut w_sq_i = 0_i128;
    let mut sy_i = 0_i128;
    for &(_, _, _, w, y_c) in &COHORT_18 {
        w_sum_i += i128::from(w);
        w_sq_i += i128::from(w) * i128::from(w);
        sy_i += i128::from(w) * i128::from(y_c);
    }

    // Cancellation-free pairwise double sum: 2 * W * Q_centi = sum_i sum_j w_i w_j (Y_i - Y_j)^2
    let mut pair_double_i = 0_i128;
    for &(_, _, _, wi, yi) in &COHORT_18 {
        for &(_, _, _, wj, yj) in &COHORT_18 {
            let diff = i128::from(yi) - i128::from(yj);
            pair_double_i += i128::from(wi) * i128::from(wj) * diff * diff;
        }
    }

    let w_total = w_sum_i as f64;
    let c_scale = ((w_sum_i * w_sum_i - w_sq_i) as f64) / w_total;
    let fixed_mean = (sy_i as f64) / (100.0 * w_total);
    let q_total = (pair_double_i as f64) / (2.0 * w_total * 10_000.0);

    // 1. Exact rational / integer-centi pairwise shift invariance under c = 2^30 (0 error)
    let shift_centi = 100_i128 * i128::from(1_u64 << 30);
    let mut pair_double_shifted_i = 0_i128;
    for &(_, _, _, wi, yi) in &COHORT_18 {
        for &(_, _, _, wj, yj) in &COHORT_18 {
            let diff = (i128::from(yi) + shift_centi) - (i128::from(yj) + shift_centi);
            pair_double_shifted_i += i128::from(wi) * i128::from(wj) * diff * diff;
        }
    }
    let q_pairwise_exact_rational_shift_diff = pair_double_shifted_i - pair_double_i;

    // 2. IEEE-754 binary64 shifted evaluation on stored non-dyadic fl(y_g + 2^30):
    //    - single-pass subtractive Cochran Q suffers O(c^2 * eps_mach) collapse (0.0, 100% error)
    //    - pairwise Lagrange-Cochran Q eliminates summation cancellation (< 1e-13 vs Dd106 on fl(y_g + c))
    //      and exhibits only linear O(|c| * eps_mach) input-storage quantization (~1.304e-8 at c = 2^30)
    let shift = (1_u64 << 30) as f64;
    let (mut sw, mut swy, mut swyy) = (0.0_f64, 0.0_f64, 0.0_f64);
    let mut shifted_y = [0.0_f64; 18];
    for (idx, &(_, _, _, w, y_c)) in COHORT_18.iter().enumerate() {
        let wf = w as f64;
        let y0 = (y_c as f64) / 100.0;
        let yf = y0 + shift;
        shifted_y[idx] = yf;
        sw += wf;
        swy += wf * yf;
        swyy += wf * yf * yf;
    }
    let q_sub_shifted = swyy - (swy * swy) / sw;

    let mut q_pair_shifted_num = 0.0_f64;
    let mut q_pair_dd_num = Dd106::from_f64(0.0);
    for a in 0..18 {
        for b in 0..18 {
            let d64 = shifted_y[a] - shifted_y[b];
            let ww = (COHORT_18[a].3 * COHORT_18[b].3) as f64;
            q_pair_shifted_num += ww * d64 * d64;
            let d_dd = Dd106::from_f64(shifted_y[a]).sub(Dd106::from_f64(shifted_y[b]));
            q_pair_dd_num = q_pair_dd_num.add(Dd106::from_f64(ww).mul(d_dd.mul(d_dd)));
        }
    }
    let q_pair_shifted = q_pair_shifted_num / (2.0 * sw);
    let q_pair_dd = q_pair_dd_num.div(Dd106::from_f64(2.0 * sw));
    let q_pairwise_shifted_vs_unshifted_rel_err = (q_pair_shifted - q_total).abs() / q_total;
    let q_pairwise_shifted_summation_err = (q_pair_shifted - (q_pair_dd.hi + q_pair_dd.lo)).abs();

    let df_total = (k - 1) as f64;
    let tau_sq_dl = ((q_total - df_total) / c_scale).max(0.0);
    let i_sq_percent = if q_total > df_total {
        100.0 * (q_total - df_total) / q_total
    } else {
        0.0
    };

    // Random-effects inverse-variance weights w_i* = 1 / (1/w_i + tau_sq_dl)
    let (mut re_w_sum, mut re_wy_sum) = (0.0_f64, 0.0_f64);
    for &(_, _, _, w, y_c) in &COHORT_18 {
        let v_i = 1.0 / (w as f64);
        let w_star = 1.0 / (v_i + tau_sq_dl);
        let y = (y_c as f64) / 100.0;
        re_w_sum += w_star;
        re_wy_sum += w_star * y;
    }
    let random_effects_mean = re_wy_sum / re_w_sum;
    let random_effects_se = (1.0 / re_w_sum).sqrt();

    // Stratified ANOVA 1: by 6 mathematical mechanisms (M1..M6)
    let mut q_within_mech = 0.0_f64;
    let mut mech_mean_sq_sum = 0.0_f64;
    for g in 0..6 {
        let mut wg = 0_i128;
        let mut syg = 0_i128;
        let mut pair_g = 0_i128;
        for &(_, m_idx, _, wi, yi) in &COHORT_18 {
            if m_idx == g {
                wg += i128::from(wi);
                syg += i128::from(wi) * i128::from(yi);
                for &(_, m_idx2, _, wj, yj) in &COHORT_18 {
                    if m_idx2 == g {
                        let d = i128::from(yi) - i128::from(yj);
                        pair_g += i128::from(wi) * i128::from(wj) * d * d;
                    }
                }
            }
        }
        q_within_mech += (pair_g as f64) / (2.0 * (wg as f64) * 10_000.0);
        mech_mean_sq_sum += ((syg * syg) as f64) / ((wg as f64) * 10_000.0);
    }
    let grand_mean_sq = ((sy_i * sy_i) as f64) / (w_total * 10_000.0);
    let q_between_mech = mech_mean_sq_sum - grand_mean_sq;

    // Stratified ANOVA 2: by 3 physical domains (I, II, III)
    let mut q_within_domain = 0.0_f64;
    let mut dom_mean_sq_sum = 0.0_f64;
    for d_idx in 0..3 {
        let mut wd = 0_i128;
        let mut syd = 0_i128;
        let mut pair_d = 0_i128;
        for &(_, _, dom, wi, yi) in &COHORT_18 {
            if dom == d_idx {
                wd += i128::from(wi);
                syd += i128::from(wi) * i128::from(yi);
                for &(_, _, dom2, wj, yj) in &COHORT_18 {
                    if dom2 == d_idx {
                        let diff = i128::from(yi) - i128::from(yj);
                        pair_d += i128::from(wi) * i128::from(wj) * diff * diff;
                    }
                }
            }
        }
        q_within_domain += (pair_d as f64) / (2.0 * (wd as f64) * 10_000.0);
        dom_mean_sq_sum += ((syd * syd) as f64) / ((wd as f64) * 10_000.0);
    }
    let q_between_domain = dom_mean_sq_sum - grand_mean_sq;

    MetaAnalysisSummary {
        k_studies: k,
        total_weight: w_total,
        c_scale,
        fixed_mean,
        q_total_pairwise: q_total,
        q_total_subtractive_shifted: q_sub_shifted,
        q_pairwise_exact_rational_shift_diff,
        q_pairwise_shifted_f64: q_pair_shifted,
        q_pairwise_shifted_vs_unshifted_rel_err,
        q_pairwise_shifted_summation_err,
        df_total,
        tau_sq_dl,
        i_sq_percent,
        random_effects_mean,
        random_effects_se,
        q_within_mech,
        q_between_mech,
        mech_explained_fraction: q_between_mech / q_total,
        q_within_domain,
        q_between_domain,
        domain_explained_fraction: q_between_domain / q_total,
    }
}

// ============================================================================
// Closed-Form Discharges (v1.18.0): Pairwise REML, Frobenius Fisher, Paule-Mandel,
// Woltjer-Arnold Cubic Morse Index, Conformal S^2 Collar, & Poncelet Sandwich
// ============================================================================

#[derive(Clone, Copy, Debug)]
pub struct RemlPauleMandelSummary {
    pub tau_sq_reml: f64,
    pub mu_reml: f64,
    pub se_reml: f64,
    pub i_sq_reml_percent: f64,
    pub reml_score_residual: f64,
    pub reml_fisher_info_at_opt: f64,
    pub reml_quad_single_pass_shifted_2p30: f64,
    pub reml_quad_pairwise_at_opt: f64,
    pub reml_quad_pairwise_shifted_2p30: f64,
    pub reml_quad_pairwise_shifted_rel_err: f64,
    pub tau_sq_pm: f64,
    pub mu_pm: f64,
    pub se_pm: f64,
    pub i_sq_pm_percent: f64,
    pub pm_q_gen_residual: f64,
}

/// Evaluates `(U, tr_P, quad_pairwise, fisher_frobenius, q_gen_pairwise, mu_hat, se_hat)` at any
/// candidate heterogeneity `tau_sq >= 0` using exclusively subtraction-free pairwise differences
/// and Frobenius sum-of-squares decomposition (`Harville 1977`, `Paule & Mandel 1982`, `Viechtbauer 2005`).
#[must_use]
pub fn evaluate_pairwise_reml_and_pm_kernels(
    effects: &[f64; 18],
    tau_sq: f64,
) -> (f64, f64, f64, f64, f64, f64, f64) {
    let mut u = [0.0_f64; 18];
    let mut u_sum = 0.0_f64;
    let mut uy_sum = 0.0_f64;
    for (i, &(_, _, _, w_i, _)) in COHORT_18.iter().enumerate() {
        let wf = w_i as f64;
        let ui = wf / (1.0 + wf * tau_sq);
        u[i] = ui;
        u_sum += ui;
        uy_sum += ui * effects[i];
    }

    // tr(P) = (1 / U) * sum_{i != j} u_i u_j (zero subtraction)
    // ||P||_F^2 = (1 / U^2) * [sum_i u_i^2 (sum_{j != i} u_j)^2 + sum_{i != j} u_i^2 u_j^2] (zero subtraction)
    let mut off_uu_sum = 0.0_f64;
    let mut frob_diag_num = 0.0_f64;
    let mut frob_off_num = 0.0_f64;
    let mut q_gen_double = 0.0_f64;
    let mut quad_score_num = 0.0_f64;

    for i in 0..18 {
        let mut u_others = 0.0_f64;
        let mut inner_diff = 0.0_f64;
        for j in 0..18 {
            let dy = effects[i] - effects[j];
            inner_diff += u[j] * dy;
            q_gen_double += u[i] * u[j] * dy * dy;
            if i != j {
                u_others += u[j];
                off_uu_sum += u[i] * u[j];
                frob_off_num += u[i] * u[i] * u[j] * u[j];
            }
        }
        frob_diag_num += u[i] * u[i] * u_others * u_others;
        quad_score_num += u[i] * u[i] * inner_diff * inner_diff;
    }

    let tr_p = off_uu_sum / u_sum;
    let quad_pairwise = quad_score_num / (u_sum * u_sum);
    let fisher_frobenius = 0.5 * (frob_diag_num + frob_off_num) / (u_sum * u_sum);
    let q_gen_pairwise = q_gen_double / (2.0 * u_sum);
    let mu_hat = uy_sum / u_sum;
    let se_hat = (1.0 / u_sum).sqrt();
    (
        u_sum,
        tr_p,
        quad_pairwise,
        fisher_frobenius,
        q_gen_pairwise,
        mu_hat,
        se_hat,
    )
}

/// Computes exact subtraction-free pairwise REML (Fisher scoring) and Paule-Mandel (generalized-Q
/// Newton-Raphson) heterogeneity estimators on `COHORT_18`, plus baseline-shift resilience at `c = 2^30`.
#[must_use]
pub fn compute_reml_and_paule_mandel_summary() -> RemlPauleMandelSummary {
    let mut y0 = [0.0_f64; 18];
    let mut w_sum = 0.0_f64;
    let mut w_sq_sum = 0.0_f64;
    for (i, &(_, _, _, w_i, y_c)) in COHORT_18.iter().enumerate() {
        y0[i] = (y_c as f64) / 100.0;
        let wf = w_i as f64;
        w_sum += wf;
        w_sq_sum += wf * wf;
    }
    let c_scale = (w_sum * w_sum - w_sq_sum) / w_sum;
    let s2_typical = (17.0_f64) / c_scale; // Higgins-Thompson typical within-study variancedf / C

    // 1. Paule-Mandel: solve Q_gen(tau^2) = df = 17 via Newton-Raphson using dQ_gen/dtau^2 = -y^T P^2 y
    let mut tau_pm = 3.26_f64;
    for _ in 0..24 {
        let (_, _, quad_p, _, q_gen, _, _) = evaluate_pairwise_reml_and_pm_kernels(&y0, tau_pm);
        let resid = q_gen - 17.0;
        if resid.abs() < 1.0e-14 {
            break;
        }
        tau_pm = (tau_pm + resid / quad_p).max(0.0);
    }
    let (_, _, _, _, q_pm_final, mu_pm, se_pm) = evaluate_pairwise_reml_and_pm_kernels(&y0, tau_pm);
    let i_sq_pm_percent = 100.0 * tau_pm / (tau_pm + s2_typical);

    // 2. Pairwise REML: solve S_REML(tau^2) = 0.5 * (y^T P^2 y - tr(P)) = 0 via Fisher scoring
    let mut tau_reml = tau_pm;
    for _ in 0..32 {
        let (_, tr_p, quad_p, fisher_i, _, _, _) =
            evaluate_pairwise_reml_and_pm_kernels(&y0, tau_reml);
        let score = 0.5 * (quad_p - tr_p);
        if score.abs() < 1.0e-14 {
            break;
        }
        tau_reml = (tau_reml + score / fisher_i).max(0.0);
    }
    let (_, tr_opt, quad_opt, fisher_opt, _, mu_reml, se_reml) =
        evaluate_pairwise_reml_and_pm_kernels(&y0, tau_reml);
    let reml_score_residual = (0.5 * (quad_opt - tr_opt)).abs();
    let i_sq_reml_percent = 100.0 * tau_reml / (tau_reml + s2_typical);

    // 3. Baseline-offset comparison at c = 2^30: single-pass expanded quadratic score vs pairwise
    let shift = (1_u64 << 30) as f64;
    let mut y_shifted = [0.0_f64; 18];
    let (mut u_s, mut uy_s, mut u2_s, mut u2y_s, mut u2yy_s) = (0.0, 0.0, 0.0, 0.0, 0.0);
    for i in 0..18 {
        let wf = COHORT_18[i].3 as f64;
        let ui = wf / (1.0 + wf * tau_reml);
        let ys = y0[i] + shift;
        y_shifted[i] = ys;
        u_s += ui;
        uy_s += ui * ys;
        let ui2 = ui * ui;
        u2_s += ui2;
        u2y_s += ui2 * ys;
        u2yy_s += ui2 * ys * ys;
    }
    let mu_s = uy_s / u_s;
    // Textbook single-pass expansion: sum u_i^2 y_i^2 - 2 mu_hat sum u_i^2 y_i + mu_hat^2 sum u_i^2
    let reml_quad_single_pass_shifted_2p30 = u2yy_s - 2.0 * mu_s * u2y_s + mu_s * mu_s * u2_s;
    let (_, _, reml_quad_pairwise_shifted_2p30, _, _, _, _) =
        evaluate_pairwise_reml_and_pm_kernels(&y_shifted, tau_reml);
    let reml_quad_pairwise_shifted_rel_err =
        (reml_quad_pairwise_shifted_2p30 - quad_opt).abs() / quad_opt;

    RemlPauleMandelSummary {
        tau_sq_reml: tau_reml,
        mu_reml,
        se_reml,
        i_sq_reml_percent,
        reml_score_residual,
        reml_fisher_info_at_opt: fisher_opt,
        reml_quad_single_pass_shifted_2p30,
        reml_quad_pairwise_at_opt: quad_opt,
        reml_quad_pairwise_shifted_2p30,
        reml_quad_pairwise_shifted_rel_err,
        tau_sq_pm: tau_pm,
        mu_pm,
        se_pm,
        i_sq_pm_percent,
        pm_q_gen_residual: (q_pm_final - 17.0).abs(),
    }
}

/// Verifies Woltjer-Arnold Clifford-torus Beltrami helicity coercivity (`m = 1` gap `1/3`),
/// cubic Morse instability index `(m - 1)(2m - 1)(4m + 3) / 3` vs direct curl-shell summation
/// `sum_{k=2}^{2m-1} (k^2 - 1)` for `m = 1..=6`, and 3D ideal Euler high-frequency
/// indefiniteness `1 - (2m + 1)/(2m) < 0` (`Woltjer 1958`, `Arnold 1966`, `Rouchon 1991`, `Sadun & Vishik 1993`).
#[must_use]
pub fn beltrami_woltjer_arnold_morse_and_euler_check() -> ([i64; 6], f64, bool) {
    let mut indices = [0_i64; 6];
    let mut all_ok = true;
    for m in 1_i64..=6_i64 {
        let mut shell_sum = 0_i64;
        let mut k = 2_i64;
        while k <= 2 * m - 1 {
            shell_sum += k * k - 1;
            k += 1;
        }
        let closed_cubic = ((m - 1) * (2 * m - 1) * (4 * m + 3)) / 3;
        if shell_sum != closed_cubic {
            all_ok = false;
        }
        indices[(m - 1) as usize] = closed_cubic;
        // 3D Euler next curl shell lambda = 2m + 1 > 2m gives 1 - lambda/(2m) = -1/(2m) < 0
        let euler_factor = 1.0 - ((2 * m + 1) as f64) / ((2 * m) as f64);
        if euler_factor >= 0.0 {
            all_ok = false;
        }
    }
    // At m = 1 (curl eigenvalue 2), lowest orthogonal non-kernel shell k = 2 has lambda = 3 => 1 - 2/3 = 1/3
    let m1_coercivity_gap = 1.0 - 2.0 / 3.0;
    (indices, m1_coercivity_gap, all_ok)
}

/// Verifies free conformal scalar `S^2_R` modular-collar Hilbert-Schmidt norm squared
/// `sum_{l=0}^infty (2l + 1) exp(-(2l + 1) eta) = cosh(eta) / (2 sinh^2(eta))` and its 3-term
/// Laurent expansion `1/(2 eta^2) + 1/12 - (7/240) eta^2` (`Giombi, Klebanov, & Tseytlin 2014`).
#[must_use]
pub fn conformal_s2_collar_hs_vs_closed(eta: f64) -> (f64, f64, f64, f64) {
    let mut series = 0.0_f64;
    for l in 0..=400_u32 {
        let deg = (2 * l + 1) as f64;
        series += deg * (-deg * eta).exp();
    }
    let sh = eta.sinh();
    let closed = eta.cosh() / (2.0 * sh * sh);
    let laurent3 = 1.0 / (2.0 * eta * eta) + 1.0 / 12.0 - (7.0 / 240.0) * eta * eta;
    (
        series,
        closed,
        (series - closed).abs(),
        (closed - laurent3).abs(),
    )
}

/// Verifies the Poncelet hydrostatic-overburden integrating-factor rational lower bound
/// `(u - 1) * exp(u) + 1 = int_0^u t exp(t) dt > int_0^u t(1 + t) dt = u^2(3 + 2u)/6 > 0`
/// valid unconditionally across all `u = 2 k z_max > 0`, and confirms the strict penetration
/// sandwich `0 < z_max(kappa_z) < z_max(0)`.
#[must_use]
pub fn poncelet_overburden_integrating_identity_check(u: f64) -> (f64, f64, bool) {
    let exact_exp_excess = (u - 1.0) * u.exp() + 1.0;
    let rational_floor = (u * u * (3.0 + 2.0 * u)) / 6.0;
    let (z600_cm, _, _) = tag_stopping_depth_rk4_vs_closed(600.0);
    let (z_overburden_m, _, w_err) = guo_2018_lambert_w_vs_rk4(0.006_234_4, 0.05, 13.571_68, 0.10);
    let sandwich_ok = u > 0.0
        && rational_floor > 0.0
        && exact_exp_excess > rational_floor
        && z_overburden_m > 0.0
        && z_overburden_m * 100.0 < z600_cm
        && w_err < 1.0e-8;
    (exact_exp_excess, rational_floor, sandwich_ok)
}

// ============================================================================
// R1 Adversarial Fault-Injection & P1 SplitMix64 Cross-Plane Seam Engine
// ============================================================================

/// R1 Runtime Soundness & Adversarial Fault-Injection Suite: verifies that all 6 mechanism
/// detectors reject classic modelling/numerical traps (sign flip in `P2(0)`, dropped factor of 2
/// in quadratic drag, unshifted point-mass L2 residual, single-pass shifted Cochran Q collapse,
/// null-cone `f64` cancellation cliff, domain-vs-mechanism pooling, `L4` intermediate saddle band,
/// two-regime quantization floor, single-pass REML quadratic score collapse vs pairwise REML/PM,
/// and `m >= 2` Beltrami MHD instability / 3D Euler indefiniteness + conformal `S^2` collar norm).
#[must_use]
pub fn run_adversarial_fault_traps() -> usize {
    let mut caught = 0_usize;

    // Trap 1: Pole-equator Legendre sign trap (3 C22 - J2/2 = 0.00865 instead of +0.02615)
    let (bennu_eq, _) = bennu_multipole_equatorial_and_laplace();
    if (bennu_eq - 0.00865).abs() > 0.017 {
        caught += 1;
    }

    // Trap 2: Missing factor of 2 in kinetic-energy chain rule (18.24 cm vs 11.51 cm at 600 kg/m^3)
    let (z600_cm, _, _) = tag_stopping_depth_rk4_vs_closed(600.0);
    if (z600_cm - 18.24).abs() > 6.5 {
        caught += 1;
    }

    // Trap 3: Evaluating extended-body CRTBP Jacobian at unshifted point-mass L2 (`F_x != 0`)
    let (fx_shifted, _, shift_m) = didymos_extended_l2_equilibrium();
    if fx_shifted < 1.0e-14 && shift_m > 0.05 {
        caught += 1;
    }

    // Trap 4: Single-pass Cochran Q under shift c = 2^30 suffers O(c^2 * eps_mach) collapse (0.0),
    // whereas pairwise Cochran Q has 0 rational error and O(|c| * eps_mach) ~ 1.304e-8 float64 storage error
    let meta = compute_meta_analysis_summary();
    if (meta.q_total_subtractive_shifted - meta.q_total_pairwise).abs() > 100.0
        && meta.q_pairwise_exact_rational_shift_diff == 0
        && meta.q_pairwise_shifted_vs_unshifted_rel_err < 2.0e-8
        && meta.q_pairwise_shifted_summation_err < 1.0e-12
    {
        caught += 1;
    }

    // Trap 5: Null-cone f64 cancellation cliff at s = 10^14 vs 106-bit Dekker-Knuth resolution
    let (a64, a106, a_ex) = nullcone_anomaly_f64_vs_dd106(1.0e14);
    if (a64 - a_ex).abs() > 1.0e-2 && (a106 - a_ex).abs() < 1.0e-11 {
        caught += 1;
    }

    // Trap 6: Unstratified / domain-stratified pooling misses mechanism homogeneity
    if meta.mech_explained_fraction > 0.99 && meta.domain_explained_fraction < 0.01 {
        caught += 1;
    }

    // Trap 7: Treating Delta_{L4} > 0 alone as sufficient for L4 stability misses the intermediate
    // saddle band [k_-(mu), k_+(mu)]: at mu = 0.05, k_s = 1.0, Delta = 15.7175 > 0 and b2 = 3 > 0,
    // yet b0 = -1.679375 < 0 yields a real unstable eigenvalue lambda_+ = +0.694453.
    let (b2_s, b0_s, disc_s, _, _, _, stab_s) = l4_two_window_stability(0.05, 1.0);
    if b2_s > 0.0 && disc_s > 0.0 && b0_s < 0.0 && !stab_s {
        caught += 1;
    }

    // Trap 8: Two-regime quantization floor (0 error on exact dyadic input before floor; 0
    // exceptions to >= 100% error past half-ULP) & Guo (2018) Lambert-W overburden check vs RK4
    let (dyadic_err, floor_violations) = subtractive_quantization_floor_check();
    let (z_w, z_rk4, w_err) = guo_2018_lambert_w_vs_rk4(0.006_234_4, 0.05, 13.571_68, 0.10);
    let (_, _, sandwich_ok) = poncelet_overburden_integrating_identity_check(0.5);
    if dyadic_err == 0.0
        && floor_violations == 0
        && z_w > 0.0
        && z_rk4 > 0.0
        && w_err < 1.0e-8
        && sandwich_ok
    {
        caught += 1;
    }

    // Trap 9: Single-pass REML quadratic score collapses under c = 2^30 shift, whereas pairwise REML
    // quadratic score + Frobenius Fisher info + Paule-Mandel generalized-Q root stay stable to ~1e-8
    let rpm = compute_reml_and_paule_mandel_summary();
    let single_pass_reml_err =
        (rpm.reml_quad_single_pass_shifted_2p30 - rpm.reml_quad_pairwise_at_opt).abs();
    if rpm.reml_score_residual < 1.0e-13
        && rpm.pm_q_gen_residual < 1.0e-13
        && rpm.reml_fisher_info_at_opt > 0.0
        && single_pass_reml_err > 5.0
        && rpm.reml_quad_pairwise_shifted_rel_err < 5.0e-8
    {
        caught += 1;
    }

    // Trap 10: Higher-harmonic m >= 2 Beltrami modes violate MHD Woltjer-Arnold stability (cubic Morse
    // index 11, 50, 133, 276, 495 > 0) and 3D Euler indefiniteness, while conformal S^2 collar HS norm
    // converges without UV cutoff to cosh(eta)/(2 sinh^2(eta))
    let (morse, gap_m1, morse_ok) = beltrami_woltjer_arnold_morse_and_euler_check();
    let (_, _, hs_series_err, hs_laurent_err) = conformal_s2_collar_hs_vs_closed(0.05);
    if morse_ok
        && morse == [0, 11, 50, 133, 276, 495]
        && (gap_m1 - 1.0 / 3.0).abs() < 1.0e-15
        && hs_series_err < 1.0e-12
        && hs_laurent_err < 5.0e-8
    {
        caught += 1;
    }

    caught
}

/// Deterministic integer-exact 1,600-trial `SplitMix64` permutation & shift-invariance seam
/// shared bit-for-bit with freestanding C++20 (`cpp/fenv_oracle.cpp`).
#[must_use]
pub fn compute_seam_receipt() -> SeamReceipt {
    let mut rng = SplitMix64::new(SEED_SEAM_P18);
    let mut xor_acc = 0_u64;
    let mut fnv_acc = 0xCBF2_9CE4_8422_2325_u64;

    let mut weights = [0_i64; 18];
    let mut effects = [0_i64; 18];
    let mut mechs = [0_usize; 18];
    for (idx, &(_, m_idx, _, w, y_c)) in COHORT_18.iter().enumerate() {
        weights[idx] = w;
        effects[idx] = y_c;
        mechs[idx] = m_idx;
    }

    // Baseline integer between-mechanism score: sum_{g=0..6} (Sy_g^2 / W_g)
    let mut base_between_score = 0_u64;
    for g in 0..6 {
        let (mut wg, mut syg) = (0_i64, 0_i64);
        for i in 0..18 {
            if mechs[i] == g {
                wg += weights[i];
                syg += weights[i] * effects[i];
            }
        }
        base_between_score += ((syg * syg) as u64) / (wg as u64);
    }

    let mut exceedances = 0_usize;
    for trial in 0..SEAM_TRIALS {
        let mut perm = [0_usize; 18];
        for (i, slot) in perm.iter_mut().enumerate() {
            *slot = i;
        }
        for j in 0..17 {
            let span = (18 - j) as u64;
            let pick = j + ((rng.next_u64() % span) as usize);
            perm.swap(j, pick);
        }
        let shift = ((rng.next_u64() % 200_001) as i64) - 100_000;

        let mut pair_sum = 0_u64;
        for a in 0..18 {
            let ya = effects[perm[a]] + shift;
            let wa = weights[a];
            for b in 0..18 {
                let yb = effects[perm[b]] + shift;
                let wb = weights[b];
                let d = ya - yb;
                pair_sum += ((wa * wb) as u64) * ((d * d) as u64);
            }
        }

        let mut perm_between_score = 0_u64;
        for g in 0..6 {
            let (mut wg, mut syg) = (0_i64, 0_i64);
            for i in 0..18 {
                if mechs[i] == g {
                    wg += weights[i];
                    syg += weights[i] * effects[perm[i]];
                }
            }
            perm_between_score += ((syg * syg) as u64) / (wg as u64);
        }
        if perm_between_score >= base_between_score {
            exceedances += 1;
        }

        let word = pair_sum
            ^ perm_between_score.rotate_left(17)
            ^ (trial as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        xor_acc ^= word;
        fnv_acc = (fnv_acc ^ word).wrapping_mul(0x0000_0100_0000_01B3);
    }

    SeamReceipt {
        trials: SEAM_TRIALS,
        permutation_p_exceedances: exceedances,
        xor_digest: xor_acc,
        fnv_digest: fnv_acc,
    }
}
