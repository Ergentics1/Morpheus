// SPDX-License-Identifier: MIT OR Apache-2.0
// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Zero-crate #![forbid(unsafe_code)] independent verifier for Horizon Synthesis Piece II (HS-II).
#![forbid(unsafe_code)]
#![forbid(deprecated, non_ascii_idents)]

use std::f64::consts::PI;

pub const SEED_PIECE2: u64 = 0x484F_5249_5A5F_5032; // ASCII "HORIZ_P2"
pub const SEED_SEAM: u64 = 0x4D4F_5250_485F_4853;   // ASCII "MORPH_HS"

// Bennu (101955) geophysical parameters:
// - GM = 4.892 m^3/s^2 (Scheeres et al., 2019, Nat. Astron. 3, 352-361)
// - R_mean = 246.0 m, Omega = 4.0627e-4 rad/s (Lauretta et al., 2019, Nature 568, 55-60)
// - Kaula 4pi-normalized degree-2 harmonics at R0 = 245.887 m from Scheeres et al. (2016, Icarus 276, Table 3):
//   C20_bar = -0.017511, C22_bar = +0.005819 -> unnormalized J2 = -sqrt(5)*C20_bar, C22 = sqrt(5/12)*C22_bar
pub const MU_BENNU: f64 = 4.892;
pub const R_BENNU: f64 = 246.0;
pub const R0_BENNU_HARMONIC: f64 = 245.887;
pub const C20_BAR_BENNU_2016: f64 = -0.017511;
pub const C22_BAR_BENNU_2016: f64 = 0.005819;
pub const OMEGA_BENNU: f64 = 4.0627e-4;
pub const SRP_ACCEL_REF: f64 = 1.007e-7;

pub fn j2_bennu_unnorm() -> f64 {
    -5.0_f64.sqrt() * C20_BAR_BENNU_2016
}

pub fn c22_bennu_unnorm() -> f64 {
    (5.0_f64 / 12.0_f64).sqrt() * C22_BAR_BENNU_2016
}

// Earth-Moon CRTBP constants
pub const MU_EM: f64 = 0.0121505856;
pub const DU_EM_KM: f64 = 384_400.0;
pub const TU_EM_DAYS: f64 = 4.342479;
pub const R_MOON_KM: f64 = 1_737.4;

#[derive(Clone, Debug)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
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

    pub fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }

    pub fn next_normal(&mut self) -> f64 {
        let u1 = self.next_f64().max(1e-15);
        let u2 = self.next_f64();
        (-2.0 * u1.ln()).sqrt() * (2.0 * PI * u2).cos()
    }
}

pub fn fnv1a64_u64(acc: u64, v: u64) -> u64 {
    let mut h = acc;
    for b in v.to_le_bytes() {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01B3);
    }
    h
}

pub fn quantize_i64(val: f64, scale: f64) -> u64 {
    (val * scale).round() as i64 as u64
}

#[derive(Clone, Debug)]
pub struct D1Result {
    pub ok: bool,
    pub j2_unnorm: f64,
    pub c22_unnorm: f64,
    pub c_eq_net: f64,
    pub beta_eq_600: f64,
    pub da_mono_600: f64,
    pub ratio_srp_mono_600: f64,
    pub r_eq_srp_mono: f64,
    pub da_full_600: f64,
    pub ratio_srp_full_600: f64,
    pub r_eq_srp_full: f64,
}

fn bennu_equatorial_radial_accel(r: f64, c_eq_net: f64, include_quadrupole: bool) -> f64 {
    let quad = if include_quadrupole {
        3.0 * c_eq_net * (R0_BENNU_HARMONIC / r).powi(2)
    } else {
        0.0
    };
    (MU_BENNU / (r * r)) * (1.0 + quad)
}

fn collinear_tidal_offset(r_center: f64, l_arm: f64, c_eq_net: f64, include_quadrupole: bool) -> f64 {
    let g_in = bennu_equatorial_radial_accel(r_center - l_arm, c_eq_net, include_quadrupole);
    let g_mid = bennu_equatorial_radial_accel(r_center, c_eq_net, include_quadrupole);
    let g_out = bennu_equatorial_radial_accel(r_center + l_arm, c_eq_net, include_quadrupole);
    (g_in + g_mid + g_out) / 3.0 - g_mid
}

fn solve_srp_crossover(l_arm: f64, c_eq_net: f64, include_quadrupole: bool) -> f64 {
    let mut lo = 500.0;
    let mut hi = 2_000.0;
    for _ in 0..80 {
        let mid = 0.5 * (lo + hi);
        if collinear_tidal_offset(mid, l_arm, c_eq_net, include_quadrupole) > SRP_ACCEL_REF {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    0.5 * (lo + hi)
}

pub fn gate_d1_bennu_triaxial() -> D1Result {
    // At phi = lambda = 0, P_2(0) = -1/2 => -J_2 P_2(0) = +J_2 / 2, reinforcing +3 C_22
    let j2_unnorm = j2_bennu_unnorm();
    let c22_unnorm = c22_bennu_unnorm();
    let c_eq_net = 3.0 * c22_unnorm + 0.5 * j2_unnorm;
    let r600 = 600.0;
    let l_triad = 100.0;
    let eps = l_triad / r600;
    let da_mono_closed = (MU_BENNU / (r600 * r600))
        * (2.0 * eps * eps)
        * (1.0 - eps * eps / 3.0)
        / ((1.0 - eps * eps).powi(2));
    let da_mono_600 = collinear_tidal_offset(r600, l_triad, c_eq_net, false);
    let da_full_600 = collinear_tidal_offset(r600, l_triad, c_eq_net, true);
    let r_eq_srp_mono = solve_srp_crossover(l_triad, c_eq_net, false);
    let r_eq_srp_full = solve_srp_crossover(l_triad, c_eq_net, true);
    let beta_eq_600 = 3.0 * c_eq_net * (R0_BENNU_HARMONIC / r600).powi(2);
    let ratio_srp_mono_600 = da_mono_600 / SRP_ACCEL_REF;
    let ratio_srp_full_600 = da_full_600 / SRP_ACCEL_REF;

    let ok = (j2_unnorm - 0.039155786354).abs() < 1e-11
        && (c22_unnorm - 0.003756148349).abs() < 1e-11
        && (c_eq_net - 0.030846338223).abs() < 1e-11
        && (beta_eq_600 - 0.015541520540).abs() < 1e-10
        && (da_mono_600 - da_mono_closed).abs() < 1e-18
        && (da_mono_600 - 7.9129856387e-7).abs() < 1e-12
        && (ratio_srp_mono_600 - 7.8580).abs() < 0.002
        && (r_eq_srp_mono - 997.0171).abs() < 0.01
        && (da_full_600 - 8.3447853394e-7).abs() < 1e-12
        && (ratio_srp_full_600 - 8.2868).abs() < 0.002
        && (r_eq_srp_full - 1_001.6638).abs() < 0.01;

    D1Result {
        ok,
        j2_unnorm,
        c22_unnorm,
        c_eq_net,
        beta_eq_600,
        da_mono_600,
        ratio_srp_mono_600,
        r_eq_srp_mono,
        da_full_600,
        ratio_srp_full_600,
        r_eq_srp_full,
    }
}

#[derive(Clone, Debug)]
pub struct D2Result {
    pub ok: bool,
    pub i_ret: f64,
    pub th_ret: f64,
    pub tj_ret: f64,
    pub i_ext: f64,
    pub th_ext: f64,
    pub tj_ext: f64,
    pub poly_err: f64,
}

fn eval_fdir_delta(d: f64) -> (f64, f64, f64) {
    let m_h = 100.0;
    let m_t = 100.0;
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
    let i_ratio = i_com / i0;
    let w_ratio = 1.0 / i_ratio;
    let proj_healthy = (pts[1].0 - cx) * a1.cos() + (pts[1].1 - cy) * a1.sin();
    let t_healthy = w_ratio * w_ratio * proj_healthy;
    let t_jammed = w_ratio * w_ratio * (1.0 - cx);
    (i_ratio, t_healthy, t_jammed)
}

pub fn gate_d2_theorem_g2_fdir() -> D2Result {
    let (i_ret, th_ret, tj_ret) = eval_fdir_delta(0.10);
    let (i_ext, th_ext, tj_ext) = eval_fdir_delta(-0.10);
    let mut poly_err = 0.0_f64;
    for d in [-0.20, -0.10, 0.0, 0.10, 0.20] {
        let (ir, _, _) = eval_fdir_delta(d);
        let cf = 1.0 - (4.0 / 3.0) * d + (7.0 / 12.0) * d * d;
        poly_err = poly_err.max((ir - cf).abs());
    }
    let ok = poly_err < 1e-14
        && (i_ret - 0.8725).abs() < 1e-12
        && (th_ret - 1.1986765).abs() < 1e-4
        && (tj_ret - 1.2807777).abs() < 1e-4
        && (tj_ext - 0.7898586).abs() < 1e-4;

    D2Result {
        ok,
        i_ret,
        th_ret,
        tj_ret,
        i_ext,
        th_ext,
        tj_ext,
        poly_err,
    }
}

#[derive(Clone, Debug)]
pub struct D3Result {
    pub ok: bool,
    pub mu_r0: f64,
    pub mu_r02: f64,
    pub pct_gain: f64,
    pub gascheau_lyap: f64,
    pub closure_err: f64,
    pub max_de: f64,
    pub kick_amp: f64,
}

fn run_fig8(kick_x: f64, n_periods: usize) -> ([f64; 6], [f64; 6], f64) {
    let x1_0 = 0.97000436;
    let y1_0 = -0.24308753;
    let vx3_0 = -0.93240737;
    let vy3_0 = -0.86473146;
    let t_fig8 = 6.32591398;

    let cbrt2 = 2.0_f64.cbrt();
    let w1 = 1.0 / (2.0 - cbrt2);
    let w0 = -cbrt2 * w1;
    let c_y = [0.5 * w1, 0.5 * (w0 + w1), 0.5 * (w0 + w1), 0.5 * w1];
    let d_y = [w1, w0, w1, 0.0];

    let mut q = [x1_0 + kick_x, y1_0, -x1_0, -y1_0, 0.0, 0.0];
    let mut p = [
        -0.5 * vx3_0,
        -0.5 * vy3_0,
        -0.5 * vx3_0,
        -0.5 * vy3_0,
        vx3_0,
        vy3_0,
    ];
    let total_t = (n_periods as f64) * t_fig8;
    let steps = (total_t / 0.002).round() as usize;
    let dt = total_t / (steps as f64);

    let energy = |qv: &[f64; 6], pv: &[f64; 6]| -> f64 {
        let ke = 0.5 * pv.iter().map(|v| v * v).sum::<f64>();
        let mut pe = 0.0;
        for i in 0..3 {
            for j in (i + 1)..3 {
                pe -= 1.0 / (qv[2 * i] - qv[2 * j]).hypot(qv[2 * i + 1] - qv[2 * j + 1]);
            }
        }
        ke + pe
    };

    let e0 = energy(&q, &p);
    let mut max_de = 0.0_f64;
    for _ in 0..steps {
        for s_idx in 0..4 {
            let cs = c_y[s_idx] * dt;
            for k in 0..6 {
                q[k] += cs * p[k];
            }
            let ds = d_y[s_idx] * dt;
            if ds != 0.0 {
                let mut acc = [0.0; 6];
                for i in 0..3 {
                    for j in (i + 1)..3 {
                        let dx = q[2 * j] - q[2 * i];
                        let dy = q[2 * j + 1] - q[2 * i + 1];
                        let r2 = dx * dx + dy * dy;
                        let inv_r3 = 1.0 / (r2 * r2.sqrt());
                        acc[2 * i] += dx * inv_r3;
                        acc[2 * i + 1] += dy * inv_r3;
                        acc[2 * j] -= dx * inv_r3;
                        acc[2 * j + 1] -= dy * inv_r3;
                    }
                }
                for k in 0..6 {
                    p[k] += ds * acc[k];
                }
            }
        }
        max_de = max_de.max((energy(&q, &p) - e0).abs());
    }
    (q, p, max_de)
}

pub fn gate_d3_l4_routh_and_figure8() -> D3Result {
    let mu_r0 = 0.5 * (1.0 - (1.0 - 4.0 / 27.0_f64).sqrt());
    let mu_r02 = 0.5 * (1.0 - (1.0 - 5.28 / 27.0_f64).sqrt());
    let pct_gain = (mu_r02 / mu_r0 - 1.0) * 100.0;
    let gascheau_lyap = 3.0_f64.powf(-0.25) / 2.0_f64.sqrt();

    let (q_nom, p_nom, max_de) = run_fig8(0.0, 2);
    let (q_pert, p_pert, _) = run_fig8(1e-4, 2);
    let x1_0 = 0.97000436;
    let y1_0 = -0.24308753;
    let vx3_0 = -0.93240737;
    let vy3_0 = -0.86473146;
    let closure_err = ((q_nom[0] - x1_0).powi(2)
        + (q_nom[1] - y1_0).powi(2)
        + (p_nom[4] - vx3_0).powi(2)
        + (p_nom[5] - vy3_0).powi(2))
    .sqrt();
    let mut diff2 = 0.0;
    for k in 0..6 {
        diff2 += (q_pert[k] - q_nom[k]).powi(2) + (p_pert[k] - p_nom[k]).powi(2);
    }
    let kick_amp = diff2.sqrt() / 1e-4;

    let ok = (mu_r02 - 0.051545865).abs() < 1e-6
        && (gascheau_lyap - 0.537284966).abs() < 1e-6
        && max_de < 1e-9
        && closure_err < 1e-4
        && kick_amp > 50.0;

    D3Result {
        ok,
        mu_r0,
        mu_r02,
        pct_gain,
        gascheau_lyap,
        closure_err,
        max_de,
        kick_amp,
    }
}

#[derive(Clone, Debug)]
pub struct D4Result {
    pub ok: bool,
    pub em_gamma2: f64,
    pub em_c2: f64,
    pub em_c3: f64,
    pub em_c4: f64,
    pub dx_x: f64,
    pub dx_y: f64,
    pub dgap_x: f64,
    pub dgap_y: f64,
    pub dgap_z: f64,
    pub dgap_eq: f64,
    pub didymos_l_y_star_m: f64,
    pub didymos_y_com_dist_m: f64,
    pub didymos_y_alt_m: f64,
    pub didymos_x_50m_alt_m: f64,
    pub max_eq_force_res: f64,
}

fn solve_gamma2(mu_val: f64) -> f64 {
    let mut g = 0.16_f64;
    for _ in 0..30 {
        let fg = (1.0 - mu_val) / ((1.0 + g).powi(2)) + mu_val / (g * g) - (1.0 - mu_val + g);
        let dfg = -2.0 * (1.0 - mu_val) / ((1.0 + g).powi(3)) - 2.0 * mu_val / (g * g * g) - 1.0;
        g -= fg / dfg;
    }
    g
}

fn triad_offsets(l_nd: f64, axis: u8) -> [(f64, f64, f64); 3] {
    match axis {
        0 => [(l_nd, 0.0, 0.0), (-l_nd, 0.0, 0.0), (0.0, 0.0, 0.0)],
        1 => [(0.0, l_nd, 0.0), (0.0, -l_nd, 0.0), (0.0, 0.0, 0.0)],
        2 => [(0.0, 0.0, l_nd), (0.0, 0.0, -l_nd), (0.0, 0.0, 0.0)],
        _ => {
            // Equal-polar-inertia planar equilateral triad (J_xx = J_yy = (1/3) L^2, J_xx + J_yy = (2/3) L^2)
            let r = l_nd * (2.0_f64 / 3.0_f64).sqrt();
            let s3 = 0.5 * 3.0_f64.sqrt();
            [(r, 0.0, 0.0), (-0.5 * r, s3 * r, 0.0), (-0.5 * r, -s3 * r, 0.0)]
        }
    }
}

fn force_and_hess_triad(x: f64, mu_val: f64, l_nd: f64, axis: u8) -> (f64, f64, f64, f64, f64) {
    let offs = triad_offsets(l_nd, axis);
    let mut fx = x;
    let mut uxx = 0.0;
    let mut uyy = 0.0;
    let mut uzz = 0.0;
    let mut uxy = 0.0;
    for (ox, oy, oz) in offs {
        for (m, sx) in [(1.0 - mu_val, -mu_val), (mu_val, 1.0 - mu_val)] {
            let dx = x + ox - sx;
            let dy = oy;
            let dz = oz;
            let r2 = dx * dx + dy * dy + dz * dz;
            let r = r2.sqrt();
            let r3 = r2 * r;
            let r5 = r3 * r2;
            let w = m / 3.0;
            fx -= w * dx / r3;
            uxx += w * (3.0 * dx * dx - r2) / r5;
            uyy += w * (3.0 * dy * dy - r2) / r5;
            uzz += w * (3.0 * dz * dz - r2) / r5;
            uxy += w * (3.0 * dx * dy) / r5;
        }
    }
    (fx, uxx, uyy, uzz, uxy)
}

fn solve_extended_l2_eq(mu_val: f64, l_nd: f64, axis: u8) -> (f64, f64, f64, f64, f64) {
    let mut x = 1.0 - mu_val + solve_gamma2(mu_val);
    for _ in 0..30 {
        let (fx, uxx, _, _, _) = force_and_hess_triad(x, mu_val, l_nd, axis);
        x -= fx / (1.0 + uxx);
    }
    let (fx, uxx, uyy, uzz, uxy) = force_and_hess_triad(x, mu_val, l_nd, axis);
    let oxx = 1.0 + uxx;
    let oyy = 1.0 + uyy;
    let bq = 4.0 - oxx - oyy;
    let cq = oxx * oyy - uxy * uxy;
    let wxy2 = 0.5 * (bq + (bq * bq - 4.0 * cq).sqrt());
    let wz2 = -uzz;
    (x, wxy2, wz2, wxy2 - wz2, fx.abs().max((uxx + uyy + uzz).abs()))
}

pub fn gate_d4_theorem_g3_didymos_l2() -> D4Result {
    let em_gamma2 = solve_gamma2(MU_EM);
    let em_c2 = MU_EM / em_gamma2.powi(3) + (1.0 - MU_EM) / (1.0 + em_gamma2).powi(3);
    let em_c3 = MU_EM / em_gamma2.powi(4) + (1.0 - MU_EM) / (1.0 + em_gamma2).powi(4);
    let em_c4 = MU_EM / em_gamma2.powi(5) + (1.0 - MU_EM) / (1.0 + em_gamma2).powi(5);

    // Analytic O(eps^2) sensitivity at true extended-body equilibrium F_x(x_L2_ext) = 0
    let oxx0 = 1.0 + 2.0 * em_c2;
    let oyy0 = 1.0 - em_c2;
    let bq0 = 4.0 - oxx0 - oyy0;
    let cq0 = oxx0 * oyy0;
    let disc0 = (bq0 * bq0 - 4.0 * cq0).sqrt();
    let dw_duxx = 0.5 * (-1.0 + (-2.0 * bq0 - 4.0 * oyy0) / (2.0 * disc0));
    let dw_duyy = 0.5 * (-1.0 + (-2.0 * bq0 - 4.0 * oxx0) / (2.0 * disc0));
    let analytic_sens = |c4_vec: (f64, f64, f64), dfx_c3: f64| -> (f64, f64) {
        let dx = -dfx_c3 * em_c3 / (1.0 + 2.0 * em_c2);
        let du_xx = c4_vec.0 * em_c4 - 6.0 * em_c3 * dx;
        let du_yy = c4_vec.1 * em_c4 + 3.0 * em_c3 * dx;
        let du_zz = c4_vec.2 * em_c4 + 3.0 * em_c3 * dx;
        let dwxy2 = dw_duxx * du_xx + dw_duyy * du_yy;
        let dwz2 = -du_zz;
        (dx, dwxy2 - dwz2)
    };
    let (dx_x, dgap_x) = analytic_sens((8.0, -4.0, -4.0), -2.0);
    let (dx_y, dgap_y) = analytic_sens((-4.0, 3.0, 1.0), 1.0);
    let (_, dgap_z) = analytic_sens((-4.0, 1.0, 3.0), 1.0);
    let (_, dgap_eq) = analytic_sens((2.0, -0.5, -1.5), -0.5);

    // Cross-check analytic O(eps^2) sensitivities against nonlinear extended-body equilibrium solver
    let (x0_em, _, _, gap0_em, res0) = solve_extended_l2_eq(MU_EM, 0.0, 0);
    let eps_fd = 1e-4;
    let (xx_em, _, _, gx_em, res_x) = solve_extended_l2_eq(MU_EM, eps_fd, 0);
    let (xy_em, _, _, gy_em, res_y) = solve_extended_l2_eq(MU_EM, eps_fd, 1);
    let (_, _, _, gz_em, res_z) = solve_extended_l2_eq(MU_EM, eps_fd, 2);
    let (_, _, _, geq_em, res_eq) = solve_extended_l2_eq(MU_EM, eps_fd, 3);
    let fd_ok = (((xx_em - x0_em) / (eps_fd * eps_fd)) - dx_x).abs() < 1e-3
        && (((xy_em - x0_em) / (eps_fd * eps_fd)) - dx_y).abs() < 1e-3
        && (((gx_em - gap0_em) / (eps_fd * eps_fd)) - dgap_x).abs() < 1e-2
        && (((gy_em - gap0_em) / (eps_fd * eps_fd)) - dgap_y).abs() < 1e-2
        && (((gz_em - gap0_em) / (eps_fd * eps_fd)) - dgap_z).abs() < 1e-2
        && (((geq_em - gap0_em) / (eps_fd * eps_fd)) - dgap_eq).abs() < 0.2;

    // Didymos-Dimorphos L2 simultaneous extended-body equilibrium F_x = 0 and Halo gap = 0
    let mu_dd = 0.0091;
    let r_dd = 1_190.0;
    let r_dim = 78.0;
    let mut lo = 0.0;
    let mut hi = 60.0;
    for _ in 0..80 {
        let mid = 0.5 * (lo + hi);
        if solve_extended_l2_eq(mu_dd, mid / r_dd, 1).3 > 0.0 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    let didymos_l_y_star_m = 0.5 * (lo + hi);
    let (xeq_dd_y, _, _, gap_dd_y, res_dd_y) =
        solve_extended_l2_eq(mu_dd, didymos_l_y_star_m / r_dd, 1);
    let didymos_y_com_dist_m = (xeq_dd_y - (1.0 - mu_dd)) * r_dd;
    let didymos_y_alt_m = didymos_y_com_dist_m.hypot(didymos_l_y_star_m) - r_dim;

    let (xeq_dd_x50, _, _, gap_dd_x50, res_dd_x50) =
        solve_extended_l2_eq(mu_dd, 50.0 / r_dd, 0);
    let didymos_x_50m_alt_m = ((xeq_dd_x50 - (1.0 - mu_dd)) * r_dd - 50.0) - r_dim;
    let max_eq_force_res = res0
        .max(res_x)
        .max(res_y)
        .max(res_z)
        .max(res_eq)
        .max(res_dd_y)
        .max(res_dd_x50);

    let ok = fd_ok
        && max_eq_force_res < 1e-12
        && (dgap_x - 3.2609).abs() < 1e-2
        && (dgap_y - (-215.7252)).abs() < 1e-2
        && (dgap_z - 212.4642).abs() < 1e-2
        && (dgap_eq - (-106.2321)).abs() < 1e-2
        && (didymos_l_y_star_m - 39.0693).abs() < 0.01
        && gap_dd_y.abs() < 1e-12
        && gap_dd_x50 > 0.285
        && (didymos_y_alt_m - 103.75).abs() < 0.1
        && (didymos_x_50m_alt_m - 62.13).abs() < 0.1;

    D4Result {
        ok,
        em_gamma2,
        em_c2,
        em_c3,
        em_c4,
        dx_x,
        dx_y,
        dgap_x,
        dgap_y,
        dgap_z,
        dgap_eq,
        didymos_l_y_star_m,
        didymos_y_com_dist_m,
        didymos_y_alt_m,
        didymos_x_50m_alt_m,
        max_eq_force_res,
    }
}

#[derive(Clone, Debug)]
pub struct R1Result {
    pub ok: bool,
    pub closure_nd: f64,
    pub symp_res: f64,
    pub lambda_u: f64,
    pub nu1: f64,
    pub nu2: f64,
    pub tau0_rp_km: f64,
    pub tau0_impacts: bool,
    pub safe_tau: f64,
    pub safe_rp_km: f64,
    pub safe_alt_km: f64,
    pub safe_cj: f64,
    pub safe_max_dcj: f64,
    pub safe_dv_l2_mps: f64,
    pub safe_dv_circ_mps: f64,
    pub sk_suppression: f64,
    pub sk_dv_mps: f64,
}

fn jacobi_em(st: &[f64; 6]) -> f64 {
    let [x, y, z, vx, vy, vz] = *st;
    let r1 = ((x + MU_EM).powi(2) + y * y + z * z).sqrt();
    let r2 = ((x - 1.0 + MU_EM).powi(2) + y * y + z * z).sqrt();
    x * x + y * y + 2.0 * (1.0 - MU_EM) / r1 + 2.0 * MU_EM / r2 - (vx * vx + vy * vy + vz * vz)
}

fn crtbp_deriv_6(st: &[f64; 6]) -> [f64; 6] {
    let [x, y, z, vx, vy, vz] = *st;
    let r1 = ((x + MU_EM).powi(2) + y * y + z * z).sqrt();
    let r2 = ((x - 1.0 + MU_EM).powi(2) + y * y + z * z).sqrt();
    let r1_3 = r1 * r1 * r1;
    let r2_3 = r2 * r2 * r2;
    let ax = 2.0 * vy + x - (1.0 - MU_EM) * (x + MU_EM) / r1_3 - MU_EM * (x - 1.0 + MU_EM) / r2_3;
    let ay = -2.0 * vx + y - (1.0 - MU_EM) * y / r1_3 - MU_EM * y / r2_3;
    let az = -(1.0 - MU_EM) * z / r1_3 - MU_EM * z / r2_3;
    [vx, vy, vz, ax, ay, az]
}

fn crtbp_deriv_42(st: &[f64; 42]) -> [f64; 42] {
    let s6 = [st[0], st[1], st[2], st[3], st[4], st[5]];
    let d6 = crtbp_deriv_6(&s6);
    let [x, y, z, _, _, _] = s6;
    let r1 = ((x + MU_EM).powi(2) + y * y + z * z).sqrt();
    let r2 = ((x - 1.0 + MU_EM).powi(2) + y * y + z * z).sqrt();

    let mut h = [[0.0; 3]; 3];
    for (m_, cx, r) in [(1.0 - MU_EM, -MU_EM, r1), (MU_EM, 1.0 - MU_EM, r2)] {
        let dv = [x - cx, y, z];
        let inv3 = 1.0 / (r * r * r);
        let inv5 = inv3 / (r * r);
        for i in 0..3 {
            for j in 0..3 {
                h[i][j] += m_ * (3.0 * dv[i] * dv[j] * inv5 - if i == j { inv3 } else { 0.0 });
            }
        }
    }
    h[0][0] += 1.0;
    h[1][1] += 1.0;

    let mut a = [[0.0; 6]; 6];
    for i in 0..3 {
        a[i][3 + i] = 1.0;
        for j in 0..3 {
            a[3 + i][j] = h[i][j];
        }
    }
    a[3][4] = 2.0;
    a[4][3] = -2.0;

    let mut out = [0.0; 42];
    out[..6].copy_from_slice(&d6);
    for i in 0..6 {
        for j in 0..6 {
            let mut s = 0.0;
            for k in 0..6 {
                s += a[i][k] * st[6 + 6 * k + j];
            }
            out[6 + 6 * i + j] = s;
        }
    }
    out
}

fn rk4_step_6(y: &[f64; 6], dt: f64) -> [f64; 6] {
    let k1 = crtbp_deriv_6(y);
    let mut tmp = [0.0; 6];
    for i in 0..6 {
        tmp[i] = y[i] + 0.5 * dt * k1[i];
    }
    let k2 = crtbp_deriv_6(&tmp);
    for i in 0..6 {
        tmp[i] = y[i] + 0.5 * dt * k2[i];
    }
    let k3 = crtbp_deriv_6(&tmp);
    for i in 0..6 {
        tmp[i] = y[i] + dt * k3[i];
    }
    let k4 = crtbp_deriv_6(&tmp);
    let mut out = [0.0; 6];
    for i in 0..6 {
        out[i] = y[i] + (dt / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
    }
    out
}

fn rk4_step_42(y: &[f64; 42], dt: f64) -> [f64; 42] {
    let k1 = crtbp_deriv_42(y);
    let mut tmp = [0.0; 42];
    for i in 0..42 {
        tmp[i] = y[i] + 0.5 * dt * k1[i];
    }
    let k2 = crtbp_deriv_42(&tmp);
    for i in 0..42 {
        tmp[i] = y[i] + 0.5 * dt * k2[i];
    }
    let k3 = crtbp_deriv_42(&tmp);
    for i in 0..42 {
        tmp[i] = y[i] + dt * k3[i];
    }
    let k4 = crtbp_deriv_42(&tmp);
    let mut out = [0.0; 42];
    for i in 0..42 {
        out[i] = y[i] + (dt / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
    }
    out
}

pub fn gate_r1_42ode_halo_and_elevated_wu() -> R1Result {
    let x0 = [1.1734236346, 0.0, 0.0800, 0.0, -0.1845292585, 0.0];
    let t_orb = 3.36106913;
    let n_steps = 2000usize;
    let dt = t_orb / (n_steps as f64);

    let mut y42 = [0.0; 42];
    y42[..6].copy_from_slice(&x0);
    for i in 0..6 {
        y42[6 + 6 * i + i] = 1.0;
    }

    let mut orb_states: Vec<(f64, [f64; 6], [[f64; 6]; 6])> = Vec::with_capacity(81);
    for step in 0..=n_steps {
        if step % 25 == 0 {
            let mut s6 = [0.0; 6];
            s6.copy_from_slice(&y42[..6]);
            let mut phi = [[0.0; 6]; 6];
            for i in 0..6 {
                for j in 0..6 {
                    phi[i][j] = y42[6 + 6 * i + j];
                }
            }
            orb_states.push(((step as f64) / (n_steps as f64), s6, phi));
        }
        if step < n_steps {
            y42 = rk4_step_42(&y42, dt);
        }
    }

    let closure_nd = (0..6).map(|i| (y42[i] - x0[i]).powi(2)).sum::<f64>().sqrt();
    let mut m = [[0.0; 6]; 6];
    for i in 0..6 {
        for j in 0..6 {
            m[i][j] = y42[6 + 6 * i + j];
        }
    }

    let om = [
        [0.0, -2.0, 0.0, 1.0, 0.0, 0.0],
        [2.0, 0.0, 0.0, 0.0, 1.0, 0.0],
        [0.0, 0.0, 0.0, 0.0, 0.0, 1.0],
        [-1.0, 0.0, 0.0, 0.0, 0.0, 0.0],
        [0.0, -1.0, 0.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, -1.0, 0.0, 0.0, 0.0],
    ];
    let mut mt_om = [[0.0; 6]; 6];
    for i in 0..6 {
        for j in 0..6 {
            for k in 0..6 {
                mt_om[i][j] += m[k][i] * om[k][j];
            }
        }
    }
    let mut symp_res = 0.0_f64;
    for i in 0..6 {
        for j in 0..6 {
            let mut v = 0.0;
            for k in 0..6 {
                v += mt_om[i][k] * m[k][j];
            }
            symp_res = symp_res.max((v - om[i][j]).abs());
        }
    }

    let mut vu = [1.0, 0.2, 0.1, 0.3, -0.2, 0.1];
    for _ in 0..40 {
        let mut nv = [0.0; 6];
        for i in 0..6 {
            for j in 0..6 {
                nv[i] += m[i][j] * vu[j];
            }
        }
        let nrm = nv.iter().map(|c| c * c).sum::<f64>().sqrt();
        for i in 0..6 {
            vu[i] = nv[i] / nrm;
        }
    }
    let mut m_vu = [0.0; 6];
    for i in 0..6 {
        for j in 0..6 {
            m_vu[i] += m[i][j] * vu[j];
        }
    }
    let lambda_u: f64 = (0..6).map(|i| m_vu[i] * vu[i]).sum();
    if vu[0] > 0.0 {
        for c in &mut vu {
            *c = -*c;
        }
    }

    let tr1: f64 = (0..6).map(|i| m[i][i]).sum();
    let nu1 = 0.5 * (lambda_u + 1.0 / lambda_u);
    let nu2 = 0.5 * (tr1 - 2.0 - 2.0 * nu1);

    let x_l2 = 1.0 - MU_EM + solve_gamma2(MU_EM);
    let c_l2 = jacobi_em(&[x_l2, 0.0, 0.0, 0.0, 0.0, 0.0]);
    let vu_kms = DU_EM_KM / (TU_EM_DAYS * 86_400.0);

    // Converged dt_w = 0.0005 keeps |dC_J| ~ 1.4e-5 through close lunar perilune passage
    let trace_wu = |st0: &[f64; 6], phi_t: &[[f64; 6]; 6]| -> (f64, bool, f64, f64, [f64; 6]) {
        let mut vt = [0.0; 6];
        for i in 0..6 {
            for j in 0..6 {
                vt[i] += phi_t[i][j] * vu[j];
            }
        }
        let vn = vt.iter().map(|c| c * c).sum::<f64>().sqrt();
        let mut st = [0.0; 6];
        for i in 0..6 {
            st[i] = st0[i] + 1e-4 * (vt[i] / vn);
        }
        let cj0 = jacobi_em(&st);
        let mut max_dcj = 0.0_f64;
        let mut min_r_km = 1e9_f64;
        let mut p_st = st;
        let dt_w = 0.0005;
        let max_steps = (3.0 * t_orb / dt_w) as usize;
        for _ in 1..max_steps {
            st = rk4_step_6(&st, dt_w);
            let rm = ((st[0] - 1.0 + MU_EM).powi(2) + st[1] * st[1] + st[2] * st[2]).sqrt() * DU_EM_KM;
            max_dcj = max_dcj.max((jacobi_em(&st) - cj0).abs());
            if rm < min_r_km {
                min_r_km = rm;
                p_st = st;
            }
            if rm < 600.0 {
                break;
            }
        }
        (min_r_km, min_r_km < R_MOON_KM, cj0, max_dcj, p_st)
    };

    let (tau0_rp_km, tau0_impacts, _, _, _) = trace_wu(&orb_states[0].1, &orb_states[0].2);
    let mut safe_tau = -1.0;
    let mut safe_rp_km = 1e9_f64;
    let mut safe_cj = 0.0;
    let mut safe_max_dcj = 0.0;
    let mut safe_p_st = [0.0; 6];
    for idx in (0..orb_states.len()).step_by(2) {
        let (frac, st_t, phi_t) = &orb_states[idx];
        let (rp_km, _, cj0, max_dcj, p_st) = trace_wu(st_t, phi_t);
        if (1_850.0..safe_rp_km).contains(&rp_km) {
            safe_rp_km = rp_km;
            safe_tau = *frac;
            safe_cj = cj0;
            safe_max_dcj = max_dcj;
            safe_p_st = p_st;
        }
    }

    let dx = safe_p_st[0] - (1.0 - MU_EM);
    let dy = safe_p_st[1];
    let dz = safe_p_st[2];
    let r_nd = (dx * dx + dy * dy + dz * dz).sqrt();
    let v_rot = (safe_p_st[3].powi(2) + safe_p_st[4].powi(2) + safe_p_st[5].powi(2)).sqrt();
    let v_in = ((safe_p_st[3] - dy).powi(2) + (safe_p_st[4] + dx).powi(2) + safe_p_st[5].powi(2)).sqrt();
    let v_circ = (MU_EM / r_nd).sqrt();
    let safe_dv_l2_mps = (v_rot - (v_rot * v_rot - (c_l2 - safe_cj)).sqrt()) * vu_kms * 1000.0;
    let safe_dv_circ_mps = (v_in - v_circ) * vu_kms * 1000.0;

    let mut wu_left = [1.0, 0.2, 0.1, 0.3, -0.2, 0.1];
    for _ in 0..40 {
        let mut nv = [0.0; 6];
        for i in 0..6 {
            for j in 0..6 {
                nv[i] += m[j][i] * wu_left[j];
            }
        }
        let nrm = nv.iter().map(|c| c * c).sum::<f64>().sqrt();
        for i in 0..6 {
            wu_left[i] = nv[i] / nrm;
        }
    }
    let wv_norm2 = wu_left[3].powi(2) + wu_left[4].powi(2) + wu_left[5].powi(2);
    let mut rng_sk = SplitMix64::new(SEED_PIECE2 ^ 0xF100E7);
    let mut st_free = x0;
    st_free[0] += 1e-6;
    let mut st_ctrl = st_free;

    for _ in 0..3 {
        for _ in 0..n_steps {
            st_free = rk4_step_6(&st_free, dt);
        }
    }
    let free_err_3orb = (0..6).map(|i| (st_free[i] - x0[i]).powi(2)).sum::<f64>().sqrt();

    let mut dv_total_nd = 0.0;
    let mut max_ctrl_err = 0.0_f64;
    for _ in 0..6 {
        for _ in 0..n_steps {
            st_ctrl = rk4_step_6(&st_ctrl, dt);
        }
        let mut proj = 0.0;
        for i in 0..6 {
            let dx_obs = (st_ctrl[i] - x0[i]) + 1e-7 * rng_sk.next_normal();
            proj += wu_left[i] * dx_obs;
        }
        let mut dv2 = 0.0;
        for k in 0..3 {
            let dvk = -proj * wu_left[3 + k] / wv_norm2;
            st_ctrl[3 + k] += dvk;
            dv2 += dvk * dvk;
        }
        dv_total_nd += dv2.sqrt();
        let pos_err = (0..3).map(|i| (st_ctrl[i] - x0[i]).powi(2)).sum::<f64>().sqrt();
        max_ctrl_err = max_ctrl_err.max(pos_err);
    }

    let sk_suppression = free_err_3orb / max_ctrl_err.max(1e-12);
    let sk_dv_mps = dv_total_nd * 1024.5;
    let safe_alt_km = safe_rp_km - R_MOON_KM;

    let ok = closure_nd < 1e-7
        && symp_res < 1e-9
        && (lambda_u - 746.7213).abs() < 0.01
        && (nu2 - 0.84093).abs() < 1e-4
        && tau0_impacts
        && (1_850.0..15_000.0).contains(&safe_rp_km)
        && safe_cj < c_l2
        && safe_max_dcj < 2e-5
        && (safe_dv_l2_mps - 11.43).abs() < 0.05
        && (safe_dv_circ_mps - 598.47).abs() < 0.5
        && sk_suppression > 100.0;

    R1Result {
        ok,
        closure_nd,
        symp_res,
        lambda_u,
        nu1,
        nu2,
        tau0_rp_km,
        tau0_impacts,
        safe_tau,
        safe_rp_km,
        safe_alt_km,
        safe_cj,
        safe_max_dcj,
        safe_dv_l2_mps,
        safe_dv_circ_mps,
        sk_suppression,
        sk_dv_mps,
    }
}

#[derive(Clone, Debug)]
pub struct P1Result {
    pub ok: bool,
    pub cent_pct: f64,
    pub drift_const: f64,
    pub drift_full: f64,
    pub sink_1190: f64,
    pub sink_600: f64,
    pub sink_500: f64,
    pub sink_700: f64,
    pub rk4_ode_err_m: f64,
    pub safe_cnt: usize,
    pub median_cm: f64,
    pub p95_cm: f64,
    pub lat_p95_m: f64,
    pub mc_digest: u64,
}

fn integrate_braking_ode_rk4_m(v_td: f64, z_stop: f64, k_drag: f64) -> f64 {
    // Governing ODE: v dv/dz = -a_eff - k v^2 => q = v^2 satisfies dq/dz = -2 a_eff - 2 k q,
    // so dz/dq = -1 / (2 a_eff + 2 k q) integrated from q = v_td^2 down to q = 0.
    let a_eff = (v_td * v_td) / (2.0 * z_stop);
    let n_steps = 2_000usize;
    let q0 = v_td * v_td;
    let dq = -q0 / (n_steps as f64);
    let f = |qv: f64| -> f64 { -1.0 / (2.0 * a_eff + 2.0 * k_drag * qv) };
    let mut q = q0;
    let mut z = 0.0;
    for _ in 0..n_steps {
        let k1 = f(q);
        let k2 = f(q + 0.5 * dq);
        let k3 = f(q + 0.5 * dq);
        let k4 = f(q + dq);
        z += (dq / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4);
        q += dq;
    }
    z
}

pub fn gate_p1_bennu_tag_mc200() -> P1Result {
    let lat_rad = 56.0_f64.to_radians();
    let h_drop = 100.0;
    let m_sc = 1_000.0;
    let c_d = 1.60;
    let a_contact = 28.27433388;
    let z_stop = 0.802;

    let g_surf = MU_BENNU / (R_BENNU * R_BENNU);
    let a_cent = OMEGA_BENNU * OMEGA_BENNU * R_BENNU * lat_rad.cos().powi(2);
    let cent_pct = (a_cent / g_surf) * 100.0;

    let v_init_down = (2.0 * g_surf * h_drop / 1.617).sqrt();
    let t_const = (-v_init_down + (v_init_down * v_init_down + 2.0 * g_surf * h_drop).sqrt()) / g_surf;
    let drift_const = 2.0
        * OMEGA_BENNU
        * lat_rad.cos()
        * (0.5 * v_init_down * t_const * t_const + (1.0 / 6.0) * g_surf * t_const.powi(3));

    let mut r_cur = R_BENNU + h_drop;
    let mut vr_cur = -v_init_down;
    let dt_d = 0.5;
    let mut drift_full = 0.0;
    let mut vx_lat = 0.0;
    while r_cur > R_BENNU {
        let g_loc = MU_BENNU / (r_cur * r_cur) - OMEGA_BENNU * OMEGA_BENNU * r_cur * lat_rad.cos().powi(2);
        let ax_cor = -2.0 * OMEGA_BENNU * lat_rad.cos() * vr_cur;
        r_cur += vr_cur * dt_d - 0.5 * g_loc * dt_d * dt_d;
        vr_cur -= g_loc * dt_d;
        drift_full += vx_lat * dt_d + 0.5 * ax_cor * dt_d * dt_d;
        vx_lat += ax_cor * dt_d;
    }

    // Exact solution of dq/dz = -2 a_eff - 2 k q: z_sink = z_stop * ln(1 + 2 chi) / (2 chi)
    let sink_cm = |rho: f64| -> (f64, f64) {
        let k_drag = 0.5 * c_d * rho * a_contact / m_sc;
        let chi = k_drag * z_stop;
        let two_chi = 2.0 * chi;
        (chi, 100.0 * z_stop * two_chi.ln_1p() / two_chi)
    };
    let (chi_1190, sink_1190) = sink_cm(1_190.0);
    let (chi_600, sink_600) = sink_cm(600.0);
    let (_, sink_500) = sink_cm(500.0);
    let (_, sink_700) = sink_cm(700.0);

    let k_drag_600 = 0.5 * c_d * 600.0 * a_contact / m_sc;
    let z_rk4_600_m = integrate_braking_ode_rk4_m(0.10, z_stop, k_drag_600);
    let rk4_ode_err_m = (z_rk4_600_m - 0.01 * sink_600).abs();

    let mut rng = SplitMix64::new(SEED_PIECE2);
    let n_mc = 200usize;
    let mut sinks = Vec::with_capacity(n_mc);
    let mut lat_errs = Vec::with_capacity(n_mc);
    let mut safe_cnt = 0usize;
    for _ in 0..n_mc {
        let rho_i = 500.0 + 200.0 * rng.next_f64();
        let v_td = (0.10 + 0.015 * rng.next_normal()).max(0.05);
        let z_scale = z_stop * (v_td / 0.10).powi(2);
        let chi_i = 0.5 * c_d * rho_i * a_contact * z_scale / m_sc;
        let two_chi_i = 2.0 * chi_i;
        let z_i = 100.0 * z_scale * two_chi_i.ln_1p() / two_chi_i;
        let lat_i = (0.35 * rng.next_normal()).hypot(0.35 * rng.next_normal());
        sinks.push(z_i);
        lat_errs.push(lat_i);
        if z_i < 35.0 && lat_i < 2.0 {
            safe_cnt += 1;
        }
    }
    let mc_digest = rng.next_u64();
    sinks.sort_by(|a, b| a.total_cmp(b));
    lat_errs.sort_by(|a, b| a.total_cmp(b));
    let median_cm = sinks[n_mc / 2];
    let p95_cm = sinks[(95 * n_mc) / 100];
    let lat_p95_m = lat_errs[(95 * n_mc) / 100];

    let ok = (cent_pct - 15.7).abs() < 0.2
        && (chi_1190 - 21.5876).abs() < 0.01
        && (sink_1190 - 7.0367).abs() < 0.01
        && (chi_600 - 10.8845).abs() < 0.01
        && (sink_600 - 11.5144).abs() < 0.01
        && (sink_500 - 13.0499).abs() < 0.01
        && (sink_700 - 10.3364).abs() < 0.01
        && rk4_ode_err_m < 1e-11
        && safe_cnt == n_mc
        && mc_digest == 0xAA33_CA84_9E87_E22B;

    P1Result {
        ok,
        cent_pct,
        drift_const,
        drift_full,
        sink_1190,
        sink_600,
        sink_500,
        sink_700,
        rk4_ode_err_m,
        safe_cnt,
        median_cm,
        p95_cm,
        lat_p95_m,
        mc_digest,
    }
}

#[derive(Clone, Debug)]
pub struct SeamReceipt {
    pub all_ok: bool,
    pub d1: D1Result,
    pub d2: D2Result,
    pub d3: D3Result,
    pub d4: D4Result,
    pub r1: R1Result,
    pub p1: P1Result,
    pub seam_xor: u64,
    pub seam_fnv: u64,
}

pub fn run_all_gates() -> SeamReceipt {
    let d1 = gate_d1_bennu_triaxial();
    let d2 = gate_d2_theorem_g2_fdir();
    let d3 = gate_d3_l4_routh_and_figure8();
    let d4 = gate_d4_theorem_g3_didymos_l2();
    let r1 = gate_r1_42ode_halo_and_elevated_wu();
    let p1 = gate_p1_bennu_tag_mc200();

    // Cross-plane deterministic seam over quantized certified invariants (matches C++20 FENV oracle to 0 bits)
    let mut rng = SplitMix64::new(SEED_SEAM);
    let tokens: [u64; 10] = [
        quantize_i64(d1.c_eq_net, 1e6),
        quantize_i64(d1.r_eq_srp_full, 1e2),
        quantize_i64(d2.i_ret, 1e6),
        quantize_i64(d2.tj_ret, 1e4),
        quantize_i64(d2.tj_ext, 1e4),
        quantize_i64(d3.mu_r02, 1e6),
        quantize_i64(d3.gascheau_lyap, 1e6),
        quantize_i64(d4.didymos_l_y_star_m, 1e2),
        quantize_i64(p1.sink_600, 1e2),
        p1.mc_digest,
    ];
    let mut seam_xor = 0u64;
    let mut seam_fnv = 0xCBF2_9CE4_8422_2325u64;
    for t in tokens {
        let mixed = t ^ rng.next_u64();
        seam_xor ^= mixed;
        seam_fnv = fnv1a64_u64(seam_fnv, mixed);
    }

    let all_ok = d1.ok && d2.ok && d3.ok && d4.ok && r1.ok && p1.ok;
    SeamReceipt {
        all_ok,
        d1,
        d2,
        d3,
        d4,
        r1,
        p1,
        seam_xor,
        seam_fnv,
    }
}
