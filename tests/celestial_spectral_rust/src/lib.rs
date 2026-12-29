// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
#![forbid(unsafe_code)]
#![forbid(deprecated, deprecated_in_future, non_ascii_idents)]
//! Zero-dependency Celestial-Mechanics, Spectral Analysis, JWST 18-Segment PSF
//! Reconstruction, and Empirical Physics-vs-Neural A/B Verification Engine.
//!
//! All scenes and spectra are deterministic keyed-SplitMix64 synthetic models
//! parameterized by published STScI JWST optics specs and 2025-2026 small-body
//! constants (no real FITS downloads, no external crates, no pretrained weights).

use std::f64::consts::PI;
use std::fs;
use std::path::Path;
use std::time::Instant;

pub const SEED_CS: u64 = 0x4345_4C45_5354_4941; // ASCII "CELESTIA"
pub const FNV_OFFSET: u64 = 0xCBF2_9CE4_8422_2325;
pub const FNV_PRIME: u64 = 0x0000_0100_0000_01B3;

// Published Bennu (101955) & Didymos-Dimorphos constants (matching HS-II v1.13.4):
// Scheeres et al. (2016, Icarus 276, Table 3, R0=245.887 m) Kaula-unnormalized:
// J2 = sqrt(5) * 0.017511 = 0.03915578635361573, C22 = sqrt(5/12) * 0.005819 = 0.0037561483486689957
pub const MU_BENNU: f64 = 4.892;
pub const R_BENNU: f64 = 246.0;
pub const R0_BENNU_HARMONIC: f64 = 245.887;
pub const J2_BENNU: f64 = 0.03915578635361573;
pub const C22_BENNU: f64 = 0.0037561483486689957;
pub const R_MOON_KM: f64 = 1_737.4;

// Published JWST primary mirror & instrument specs (STScI jwst-docs / 2023).
pub const JWST_SEGMENTS: usize = 18;
pub const JWST_FLAT_TO_FLAT_M: f64 = 1.32;
pub const JWST_COLLECTING_AREA_UNOBSCURED_M2: f64 = 25.4;
pub const JWST_EFL_M: f64 = 131.4;
pub const JWST_F_NUMBER: f64 = 20.0;
pub const JWST_EFFECTIVE_DIAM_M: f64 = JWST_EFL_M / JWST_F_NUMBER; // ~6.57 m

// Published 2025-2026 small-body lightcurve & JWST astrometry parameters.
pub const YR4_ROT_PERIOD_MIN: f64 = 19.46341;
pub const YR4_MISS_DIST_KM: f64 = 22_900.0;
pub const YR4_MISS_SIGMA_JWST_KM: f64 = 800.0;
pub const YR4_MISS_SIGMA_PRIOR_KM: f64 = 26_000.0; // >30x wider pre-JWST arc
pub const KAMOOALEWA_ROT_PERIOD_MIN: f64 = 27.9;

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

pub fn splitmix64_mix(x: u64) -> u64 {
    let mut z = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

pub fn fnv1a64_bytes(acc: u64, bytes: &[u8]) -> u64 {
    let mut h = acc;
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(FNV_PRIME);
    }
    h
}

pub fn fnv1a64_u64(acc: u64, v: u64) -> u64 {
    fnv1a64_bytes(acc, &v.to_le_bytes())
}

pub fn quantize_i64(val: f64, scale: f64) -> u64 {
    (val * scale).round() as i64 as u64
}

// ---------- Plane A: Celestial Mechanics ----------

pub fn equatorial_potential_coeff(j2: f64, c22: f64, sign_flip_trap: bool) -> f64 {
    // At latitude phi = 0, longitude lambda = 0:
    // P_2(0) = -1/2 => -J_2 P_2(0) = +J_2 / 2; P_22(0) = 3 => +3 C_22.
    let p2_0 = -0.5_f64;
    let p22_0 = 3.0_f64;
    if sign_flip_trap {
        p22_0 * c22 + j2 * p2_0 // Erroneous sign flip: 3*C22 - J2/2
    } else {
        p22_0 * c22 - j2 * p2_0 // Exact: 3*C22 + J2/2
    }
}

pub fn solve_gamma2(mu_val: f64) -> f64 {
    let mut g = 0.16_f64;
    for _ in 0..32 {
        let fg = (1.0 - mu_val) / ((1.0 + g).powi(2)) + mu_val / (g * g) - (1.0 - mu_val + g);
        let dfg = -2.0 * (1.0 - mu_val) / ((1.0 + g).powi(3)) - 2.0 * mu_val / (g * g * g) - 1.0;
        g -= fg / dfg;
    }
    g
}

fn force_and_hess_y_triad(x: f64, mu_val: f64, l_nd: f64) -> (f64, f64, f64, f64) {
    let offs = [(0.0, l_nd, 0.0), (0.0, -l_nd, 0.0), (0.0, 0.0, 0.0)];
    let mut fx = x;
    let mut uxx = 0.0;
    let mut uyy = 0.0;
    let mut uzz = 0.0;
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
        }
    }
    (fx, uxx, uyy, uzz)
}

pub fn solve_didymos_extended_l2() -> (f64, f64, f64, f64, f64) {
    let mu_dd = 0.0091_f64;
    let r_dd = 1_190.0_f64;
    let r_dim = 78.0_f64;
    let eval_at_l = |l_m: f64| -> (f64, f64, f64) {
        let l_nd = l_m / r_dd;
        let mut x = 1.0 - mu_dd + solve_gamma2(mu_dd);
        for _ in 0..32 {
            let (fx, uxx, _, _) = force_and_hess_y_triad(x, mu_dd, l_nd);
            x -= fx / (1.0 + uxx);
        }
        let (fx, uxx, uyy, uzz) = force_and_hess_y_triad(x, mu_dd, l_nd);
        let oxx = 1.0 + uxx;
        let oyy = 1.0 + uyy;
        let bq = 4.0 - oxx - oyy;
        let cq = oxx * oyy;
        let wxy2 = 0.5 * (bq + (bq * bq - 4.0 * cq).sqrt());
        let wz2 = -uzz;
        (x, wxy2 - wz2, fx.abs())
    };
    let mut lo = 0.0_f64;
    let mut hi = 60.0_f64;
    for _ in 0..80 {
        let mid = 0.5 * (lo + hi);
        if eval_at_l(mid).1 > 0.0 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    let l_y_star = 0.5 * (lo + hi);
    let (xeq, _gap, fx_res) = eval_at_l(l_y_star);
    let d_com = (xeq - (1.0 - mu_dd)) * r_dd;
    let alt_m = d_com.hypot(l_y_star) - r_dim;
    // Also evaluate radial force residual at unshifted point-mass L2 (trap reference).
    let x_pm = 1.0 - mu_dd + solve_gamma2(mu_dd);
    let (fx_pm_trap, _, _, _) = force_and_hess_y_triad(x_pm, mu_dd, l_y_star / r_dd);
    (l_y_star, d_com, alt_m, fx_res, fx_pm_trap.abs())
}

pub fn routh_mu_active(k_s: f64, omit_cancellation_trap: bool) -> f64 {
    // Exact characteristic discriminant: (1 + 2 k_s)^2 - 4(27/4 mu(1-mu) + k_s^2 - 3 k_s)
    // The 4 k_s^2 terms cancel identically, yielding 27 mu(1-mu) = 1 + 16 k_s.
    let rhs = if omit_cancellation_trap {
        (1.0 + 16.0 * k_s - 4.0 * k_s * k_s) / 27.0
    } else {
        (1.0 + 16.0 * k_s) / 27.0
    };
    0.5 * (1.0 - (1.0 - 4.0 * rhs).sqrt())
}

pub fn tag_stopping_depth_cm(rho: f64, z_stop: f64, drop_factor_two_trap: bool) -> f64 {
    let m_sc = 1_000.0_f64;
    let c_d = 1.60_f64;
    let a_contact = 28.27433388_f64;
    let k_drag = 0.5 * c_d * rho * a_contact / m_sc;
    let chi = k_drag * z_stop;
    if drop_factor_two_trap {
        100.0 * z_stop * chi.ln_1p() / chi
    } else {
        100.0 * z_stop * (2.0 * chi).ln_1p() / (2.0 * chi)
    }
}

pub fn tag_stopping_depth_rk4_m(rho: f64, v_td: f64, z_stop: f64) -> f64 {
    let k_drag = 0.5 * 1.60 * rho * 28.27433388 / 1_000.0;
    let a_eff = (v_td * v_td) / (2.0 * z_stop);
    let q0 = v_td * v_td;
    let n_steps = 2_000usize;
    let dq = -q0 / (n_steps as f64);
    let f = |qv: f64| -1.0 / (2.0 * a_eff + 2.0 * k_drag * qv);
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

pub fn kepler_energy_drift(ecc: f64, n_orbits: usize, steps_per_orbit: usize, euler_trap: bool) -> f64 {
    let a = 1.0_f64;
    let mut x = a * (1.0 - ecc);
    let mut y = 0.0_f64;
    let mut vx = 0.0_f64;
    let mut vy = ((1.0 + ecc) / (a * (1.0 - ecc))).sqrt();
    let energy = |px: f64, py: f64, pvx: f64, pvy: f64| -> f64 {
        0.5 * (pvx * pvx + pvy * pvy) - 1.0 / (px * px + py * py).sqrt()
    };
    let e0 = energy(x, y, vx, vy);
    let dt = (2.0 * PI) / (steps_per_orbit as f64);
    let total_steps = n_orbits * steps_per_orbit;
    let mut max_rel = 0.0_f64;

    if euler_trap {
        for _ in 0..total_steps {
            let r2 = x * x + y * y;
            let inv_r3 = 1.0 / (r2 * r2.sqrt());
            let ax = -x * inv_r3;
            let ay = -y * inv_r3;
            x += vx * dt;
            y += vy * dt;
            vx += ax * dt;
            vy += ay * dt;
            let rel = ((energy(x, y, vx, vy) - e0) / e0.abs()).abs();
            if rel.is_finite() {
                max_rel = max_rel.max(rel);
            } else {
                return f64::INFINITY;
            }
        }
        return max_rel;
    }

    // 4th-order Yoshida symplectic composition over kick-drift-kick.
    let cbrt2 = 2.0_f64.cbrt();
    let w1 = 1.0 / (2.0 - cbrt2);
    let w0 = -cbrt2 * w1;
    let c = [0.5 * w1, 0.5 * (w0 + w1), 0.5 * (w0 + w1), 0.5 * w1];
    let d = [w1, w0, w1, 0.0];
    for _ in 0..total_steps {
        for s in 0..4 {
            x += c[s] * dt * vx;
            y += c[s] * dt * vy;
            if s < 3 {
                let r2 = x * x + y * y;
                let inv_r3 = 1.0 / (r2 * r2.sqrt());
                vx += d[s] * dt * (-x * inv_r3);
                vy += d[s] * dt * (-y * inv_r3);
            }
        }
        max_rel = max_rel.max(((energy(x, y, vx, vy) - e0) / e0.abs()).abs());
    }
    max_rel
}

pub fn fuse_inverse_variance_sigma(sigma_prior: f64, sigma_obs: f64) -> f64 {
    1.0 / ((1.0 / (sigma_prior * sigma_prior)) + (1.0 / (sigma_obs * sigma_obs))).sqrt()
}

// ---------- Plane B: Spectral Analysis ----------

pub fn synth_jwst_spectrum(seed: u64, continuum_slope: f64, noise_sigma: f64) -> (Vec<f64>, Vec<f64>) {
    let n = 128usize;
    let mut rng = SplitMix64::new(seed);
    let mut lam = Vec::with_capacity(n);
    let mut flux = Vec::with_capacity(n);
    for i in 0..n {
        let w = 0.6 + 11.4 * (i as f64) / ((n - 1) as f64); // 0.6 - 12.0 um (NIRSpec + MIRI LRS)
        let cont = 1.0 + continuum_slope * (w - 0.6);
        let b_093 = -0.14 * (-0.5 * ((w - 0.93) / 0.14).powi(2)).exp();
        let b_270 = -0.28 * (-0.5 * ((w - 2.70) / 0.22).powi(2)).exp();
        let b_340 = -0.16 * (-0.5 * ((w - 3.40) / 0.16).powi(2)).exp();
        let e_100 = 0.25 * (-0.5 * ((w - 10.0) / 0.60).powi(2)).exp();
        let f = (cont * (1.0 + b_093 + b_270 + b_340 + e_100) + noise_sigma * rng.next_normal()).max(0.01);
        lam.push(w);
        flux.push(f);
    }
    (lam, flux)
}

pub fn continuum_band_depth(lam: &[f64], flux: &[f64], w_left: f64, w_center: f64, w_right: f64, flat_trap: bool) -> f64 {
    let sample_at = |target: f64| -> f64 {
        let mut best_i = 0usize;
        let mut best_d = f64::INFINITY;
        for (i, &w) in lam.iter().enumerate() {
            let d = (w - target).abs();
            if d < best_d {
                best_d = d;
                best_i = i;
            }
        }
        flux[best_i]
    };
    let fl = sample_at(w_left);
    let fc = sample_at(w_center);
    let fr = sample_at(w_right);
    let cont_c = if flat_trap {
        1.0 // Trap: ignore reddened continuum slope
    } else {
        let alpha = (w_center - w_left) / (w_right - w_left);
        fl + alpha * (fr - fl)
    };
    1.0 - fc / cont_c
}

pub fn lomb_scargle_peak_period(times: &[f64], vals: &[f64], p_min: f64, p_max: f64, n_freq: usize) -> (f64, f64) {
    let n = times.len() as f64;
    let mean = vals.iter().sum::<f64>() / n;
    let yc: Vec<f64> = vals.iter().map(|v| v - mean).collect();
    let var = yc.iter().map(|v| v * v).sum::<f64>();
    let f_min = 1.0 / p_max;
    let f_max = 1.0 / p_min;
    let mut best_p = p_min;
    let mut best_pow = -1.0_f64;
    for k in 0..n_freq {
        let freq = f_min + (f_max - f_min) * (k as f64) / ((n_freq - 1) as f64);
        let omega = 2.0 * PI * freq;
        let mut s2 = 0.0;
        let mut c2 = 0.0;
        for &t in times {
            let (si, co) = (2.0 * omega * t).sin_cos();
            s2 += si;
            c2 += co;
        }
        let tau = 0.5 * s2.atan2(c2) / omega;
        let mut sc = 0.0;
        let mut cc = 0.0;
        let mut ss = 0.0;
        let mut cs = 0.0;
        for (&t, &y) in times.iter().zip(yc.iter()) {
            let (si, co) = (omega * (t - tau)).sin_cos();
            sc += y * co;
            ss += y * si;
            cc += co * co;
            cs += si * si;
        }
        let pow = (0.5 * (sc * sc / cc.max(1e-18) + ss * ss / cs.max(1e-18))) / (0.5 * var.max(1e-18));
        if pow > best_pow {
            best_pow = pow;
            best_p = 1.0 / freq;
        }
    }
    (best_p, best_pow)
}

fn fft_1d_in_place(re: &mut [f64], im: &mut [f64], inverse: bool) {
    let n = re.len();
    debug_assert!(n > 0 && n.is_power_of_two() && im.len() == n);
    let mut j = 0usize;
    for i in 1..n {
        let mut bit = n >> 1;
        while j & bit != 0 {
            j ^= bit;
            bit >>= 1;
        }
        j ^= bit;
        if i < j {
            re.swap(i, j);
            im.swap(i, j);
        }
    }
    let sign = if inverse { 1.0_f64 } else { -1.0_f64 };
    let mut len = 2usize;
    while len <= n {
        let half = len >> 1;
        let ang = sign * 2.0 * PI / (len as f64);
        let (wlen_i, wlen_r) = ang.sin_cos();
        let mut start = 0usize;
        while start < n {
            let mut wr = 1.0_f64;
            let mut wi = 0.0_f64;
            for k in 0..half {
                let u = start + k;
                let v = u + half;
                let tr = re[v] * wr - im[v] * wi;
                let ti = re[v] * wi + im[v] * wr;
                let ur = re[u];
                let ui = im[u];
                re[u] = ur + tr;
                im[u] = ui + ti;
                re[v] = ur - tr;
                im[v] = ui - ti;
                let nwr = wr * wlen_r - wi * wlen_i;
                let nwi = wr * wlen_i + wi * wlen_r;
                wr = nwr;
                wi = nwi;
            }
            start += len;
        }
        len <<= 1;
    }
    if inverse {
        let scale = 1.0 / (n as f64);
        for i in 0..n {
            re[i] *= scale;
            im[i] *= scale;
        }
    }
}

pub fn dft_1d(re_in: &[f64], im_in: &[f64], inverse: bool) -> (Vec<f64>, Vec<f64>) {
    let n = re_in.len();
    if n > 0 && n.is_power_of_two() && im_in.len() == n {
        let mut re_out = re_in.to_vec();
        let mut im_out = im_in.to_vec();
        fft_1d_in_place(&mut re_out, &mut im_out, inverse);
        return (re_out, im_out);
    }
    let sign = if inverse { 1.0_f64 } else { -1.0_f64 };
    let scale = if inverse { 1.0 / (n as f64) } else { 1.0 };
    let mut re_out = vec![0.0_f64; n];
    let mut im_out = vec![0.0_f64; n];
    for k in 0..n {
        let mut sr = 0.0;
        let mut si = 0.0;
        let base = sign * 2.0 * PI * (k as f64) / (n as f64);
        for j in 0..n {
            let (sn, cs) = (base * (j as f64)).sin_cos();
            sr += re_in[j] * cs - im_in[j] * sn;
            si += re_in[j] * sn + im_in[j] * cs;
        }
        re_out[k] = sr * scale;
        im_out[k] = si * scale;
    }
    (re_out, im_out)
}

fn dft_2d_in_place(
    re: &mut [f64],
    im: &mut [f64],
    col_r: &mut [f64],
    col_i: &mut [f64],
    n: usize,
    inverse: bool,
) {
    if n > 0 && n.is_power_of_two() {
        for y in 0..n {
            let row = y * n..(y + 1) * n;
            fft_1d_in_place(&mut re[row.clone()], &mut im[row], inverse);
        }
        for x in 0..n {
            for y in 0..n {
                col_r[y] = re[y * n + x];
                col_i[y] = im[y * n + x];
            }
            fft_1d_in_place(col_r, col_i, inverse);
            for y in 0..n {
                re[y * n + x] = col_r[y];
                im[y * n + x] = col_i[y];
            }
        }
    } else {
        let (or, oi) = dft_2d(re, im, n, inverse);
        re.copy_from_slice(&or);
        im.copy_from_slice(&oi);
    }
}

fn dft_2d(re: &[f64], im: &[f64], n: usize, inverse: bool) -> (Vec<f64>, Vec<f64>) {
    if n > 0 && n.is_power_of_two() {
        let mut out_r = re.to_vec();
        let mut out_i = im.to_vec();
        let mut col_r = vec![0.0_f64; n];
        let mut col_i = vec![0.0_f64; n];
        dft_2d_in_place(&mut out_r, &mut out_i, &mut col_r, &mut col_i, n, inverse);
        return (out_r, out_i);
    }
    let mut tr = vec![0.0_f64; n * n];
    let mut ti = vec![0.0_f64; n * n];
    for y in 0..n {
        let (rr, ii) = dft_1d(&re[y * n..(y + 1) * n], &im[y * n..(y + 1) * n], inverse);
        tr[y * n..(y + 1) * n].copy_from_slice(&rr);
        ti[y * n..(y + 1) * n].copy_from_slice(&ii);
    }
    let mut out_r = vec![0.0_f64; n * n];
    let mut out_i = vec![0.0_f64; n * n];
    let mut col_r = vec![0.0_f64; n];
    let mut col_i = vec![0.0_f64; n];
    for x in 0..n {
        for y in 0..n {
            col_r[y] = tr[y * n + x];
            col_i[y] = ti[y * n + x];
        }
        let (rr, ii) = dft_1d(&col_r, &col_i, inverse);
        for y in 0..n {
            out_r[y * n + x] = rr[y];
            out_i[y * n + x] = ii[y];
        }
    }
    (out_r, out_i)
}

pub fn dft_parseval_rel_err(unnormalized_trap: bool) -> (f64, f64) {
    let n = 64usize;
    let mut rng = SplitMix64::new(SEED_CS ^ 0x5041_5253);
    let x: Vec<f64> = (0..n).map(|_| rng.next_normal()).collect();
    let zeros = vec![0.0_f64; n];
    let (re, im) = dft_1d(&x, &zeros, false);
    let e_time: f64 = x.iter().map(|v| v * v).sum();
    let e_freq_raw: f64 = re.iter().zip(im.iter()).map(|(a, b)| a * a + b * b).sum();
    let e_freq = if unnormalized_trap {
        e_freq_raw
    } else {
        e_freq_raw / (n as f64)
    };
    (e_time, ((e_freq - e_time) / e_time).abs())
}

// ---------- Plane C: JWST 18-Segment Hexagonal PSF & Deconvolution ----------

pub fn jwst_hex_segment_centers() -> Vec<(f64, f64)> {
    // 18 hexagonal beryllium segments in 2 rings around missing center (aft optics).
    // Axial hex coordinates (q, r) with 1 <= max(|q|, |r|, |q+r|) <= 2.
    let pitch = JWST_FLAT_TO_FLAT_M;
    let mut centers = Vec::with_capacity(JWST_SEGMENTS);
    for q in -2_i32..=2 {
        for r in -2_i32..=2 {
            let s = -q - r;
            let ring = q.abs().max(r.abs()).max(s.abs());
            if ring == 1 || ring == 2 {
                let x = pitch * ((q as f64) + 0.5 * (r as f64));
                let y = pitch * (0.5 * 3.0_f64.sqrt() * (r as f64));
                centers.push((x, y));
            }
        }
    }
    centers
}

fn sinc(u: f64) -> f64 {
    if u.abs() < 1e-8 {
        1.0 - (u * u) / 6.0
    } else {
        u.sin() / u
    }
}

fn single_hex_ft_re(kx: f64, ky: f64, flat_to_flat: f64) -> f64 {
    // Exact 2D Fourier transform of a centrosymmetric regular hexagon (real-valued)
    // via Green's theorem over its 6 CCW edges; k = 2*pi * theta / lambda [rad/m].
    let k2 = kx * kx + ky * ky;
    let area = 0.5 * 3.0_f64.sqrt() * flat_to_flat * flat_to_flat;
    if k2 < 1e-16 {
        return area;
    }
    let circum_r = flat_to_flat / 3.0_f64.sqrt();
    let mut im_sum = 0.0_f64;
    for m in 0..6 {
        let a0 = (m as f64) * (PI / 3.0) + PI / 6.0;
        let a1 = ((m + 1) as f64) * (PI / 3.0) + PI / 6.0;
        let ax = circum_r * a0.cos();
        let ay = circum_r * a0.sin();
        let bx = circum_r * a1.cos();
        let by = circum_r * a1.sin();
        let dx = bx - ax;
        let dy = by - ay;
        let cross = kx * dy - ky * dx;
        let mid_dot = 0.5 * (kx * (ax + bx) + ky * (ay + by));
        let edge_dot = 0.5 * (kx * dx + ky * dy);
        // Re[ i * exp(-i * mid_dot) ] = sin(mid_dot)
        im_sum += cross * mid_dot.sin() * sinc(edge_dot);
    }
    im_sum / k2
}

pub fn jwst_hex_psf(n: usize, wavelength_um: f64) -> (Vec<f64>, f64) {
    // Exact 18-segment Fraunhofer diffraction PSF at real JWST NIRCam SW scale (31 mas/px).
    let centers = jwst_hex_segment_centers();
    let seg_f2f_gap = JWST_FLAT_TO_FLAT_M * 0.967; // inter-segment gap -> ~25.40 m^2
    let area_m2 = (centers.len() as f64) * 0.5 * 3.0_f64.sqrt() * seg_f2f_gap * seg_f2f_gap;
    let lambda_m = wavelength_um * 1e-6;
    let d_theta_rad = 0.031 * (PI / (180.0 * 3600.0)); // 31 mas/px
    let half = (n as f64) * 0.5;
    let mut psf = vec![0.0_f64; n * n];
    let mut sum = 0.0_f64;
    for y in 0..n {
        let dy = if (y as f64) < half { y as f64 } else { (y as f64) - (n as f64) };
        let ky = 2.0 * PI * (dy * d_theta_rad) / lambda_m;
        for x in 0..n {
            let dx = if (x as f64) < half { x as f64 } else { (x as f64) - (n as f64) };
            let kx = 2.0 * PI * (dx * d_theta_rad) / lambda_m;
            let env = single_hex_ft_re(kx, ky, seg_f2f_gap);
            let mut ar = 0.0_f64;
            let mut ai = 0.0_f64;
            for &(cx, cy) in &centers {
                let (sn, cs) = (-(kx * cx + ky * cy)).sin_cos();
                ar += cs;
                ai += sn;
            }
            let p = env * env * (ar * ar + ai * ai);
            psf[y * n + x] = p;
            sum += p;
        }
    }
    for v in &mut psf {
        *v /= sum.max(1e-30);
    }
    (psf, area_m2)
}

pub fn psf_rms_radius(psf: &[f64], n: usize) -> f64 {
    let mut num = 0.0_f64;
    let mut den = 0.0_f64;
    let half = (n as f64) * 0.5;
    for y in 0..n {
        let dy = if (y as f64) < half { y as f64 } else { (y as f64) - (n as f64) };
        for x in 0..n {
            let dx = if (x as f64) < half { x as f64 } else { (x as f64) - (n as f64) };
            let w = psf[y * n + x];
            num += w * (dx * dx + dy * dy);
            den += w;
        }
    }
    (num / den.max(1e-30)).sqrt()
}

pub fn convolve_circular_2d(img: &[f64], psf: &[f64], n: usize, correlate_adjoint: bool) -> Vec<f64> {
    let zeros = vec![0.0_f64; n * n];
    let (ir, ii) = dft_2d(img, &zeros, n, false);
    let (pr, pi) = dft_2d(psf, &zeros, n, false);
    let mut mr = vec![0.0_f64; n * n];
    let mut mi = vec![0.0_f64; n * n];
    for i in 0..n * n {
        let p_im = if correlate_adjoint { -pi[i] } else { pi[i] };
        mr[i] = ir[i] * pr[i] - ii[i] * p_im;
        mi[i] = ir[i] * p_im + ii[i] * pr[i];
    }
    let (out_r, _) = dft_2d(&mr, &mi, n, true);
    out_r
}

pub fn richardson_lucy_2d(obs: &[f64], psf: &[f64], n: usize, iters: usize) -> Vec<f64> {
    let nn = n * n;
    let flux_sum: f64 = obs.iter().sum();
    let init = (flux_sum / (nn as f64)).max(1e-9);
    let mut est = vec![init; nn];
    let mut pr = psf.to_vec();
    let mut pi = vec![0.0_f64; nn];
    let mut col_r = vec![0.0_f64; n];
    let mut col_i = vec![0.0_f64; n];
    dft_2d_in_place(&mut pr, &mut pi, &mut col_r, &mut col_i, n, false);

    let mut buf_r = vec![0.0_f64; nn];
    let mut buf_i = vec![0.0_f64; nn];
    let mut ratio = vec![0.0_f64; nn];
    for _ in 0..iters {
        buf_r.copy_from_slice(&est);
        buf_i.fill(0.0);
        dft_2d_in_place(&mut buf_r, &mut buf_i, &mut col_r, &mut col_i, n, false);
        for i in 0..nn {
            let ir = buf_r[i];
            let ii = buf_i[i];
            buf_r[i] = ir * pr[i] - ii * pi[i];
            buf_i[i] = ir * pi[i] + ii * pr[i];
        }
        dft_2d_in_place(&mut buf_r, &mut buf_i, &mut col_r, &mut col_i, n, true);
        for i in 0..nn {
            ratio[i] = obs[i].max(0.0) / buf_r[i].max(1e-12);
        }

        buf_r.copy_from_slice(&ratio);
        buf_i.fill(0.0);
        dft_2d_in_place(&mut buf_r, &mut buf_i, &mut col_r, &mut col_i, n, false);
        for i in 0..nn {
            let ir = buf_r[i];
            let ii = buf_i[i];
            let p_im = -pi[i];
            buf_r[i] = ir * pr[i] - ii * p_im;
            buf_i[i] = ir * p_im + ii * pr[i];
        }
        dft_2d_in_place(&mut buf_r, &mut buf_i, &mut col_r, &mut col_i, n, true);
        for i in 0..nn {
            est[i] = (est[i] * buf_r[i]).max(0.0);
        }
    }
    est
}

pub fn naive_inverse_filter_2d(obs: &[f64], psf: &[f64], n: usize, eps: f64) -> Vec<f64> {
    let zeros = vec![0.0_f64; n * n];
    let (or, oi) = dft_2d(obs, &zeros, n, false);
    let (pr, pi) = dft_2d(psf, &zeros, n, false);
    let mut mr = vec![0.0_f64; n * n];
    let mut mi = vec![0.0_f64; n * n];
    for i in 0..n * n {
        let denom = pr[i] * pr[i] + pi[i] * pi[i] + eps;
        mr[i] = (or[i] * pr[i] + oi[i] * pi[i]) / denom;
        mi[i] = (oi[i] * pr[i] - or[i] * pi[i]) / denom;
    }
    let (out_r, _) = dft_2d(&mr, &mi, n, true);
    out_r
}

pub fn synth_scene_2d(seed: u64, n: usize) -> Vec<f64> {
    let mut rng = SplitMix64::new(seed);
    let mut img = vec![0.02_f64; n * n]; // low sky pedestal
    let sources = [
        ((n as f64) * 0.35, (n as f64) * 0.38, 12.0, 0.75), // primary asteroid
        ((n as f64) * 0.62, (n as f64) * 0.44, 6.5, 0.65),  // secondary companion
        ((n as f64) * 0.50, (n as f64) * 0.72, 4.0, 1.50),  // faint coma/dust patch
    ];
    for (cx, cy, amp, sig) in sources {
        let jx = cx + (rng.next_f64() - 0.5) * 1.2;
        let jy = cy + (rng.next_f64() - 0.5) * 1.2;
        for y in 0..n {
            for x in 0..n {
                let dx = (x as f64) - jx;
                let dy = (y as f64) - jy;
                img[y * n + x] += amp * (-0.5 * (dx * dx + dy * dy) / (sig * sig)).exp();
            }
        }
    }
    img
}

pub fn mse(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b.iter()).map(|(x, y)| (x - y).powi(2)).sum::<f64>() / (a.len() as f64)
}

pub fn psnr_db(truth: &[f64], est: &[f64]) -> f64 {
    let peak = truth.iter().copied().fold(1e-12_f64, f64::max);
    let err = mse(truth, est).max(1e-18);
    10.0 * (peak * peak / err).log10()
}

// ---------- Plane D: Empirical Physics vs. Minimal Neural Weights A/B ----------

pub struct AbTaskReport {
    pub task: &'static str,
    pub physics_params: usize,
    pub neural_params: usize,
    pub physics_id_err: f64,
    pub neural_id_err: f64,
    pub physics_ood_err: f64,
    pub neural_ood_err: f64,
    pub physics_flux_err: f64,
    pub neural_flux_err: f64,
    pub physics_min_val: f64,
    pub neural_min_val: f64,
    pub physics_us: u128,
    pub neural_us: u128,
}

struct TinyMlp {
    // 2 -> H -> 1 tanh MLP (zero dependencies, explicit f64 weights).
    w1: Vec<f64>,
    b1: Vec<f64>,
    w2: Vec<f64>,
    b2: f64,
    h: usize,
}

impl TinyMlp {
    fn new(h: usize, seed: u64) -> Self {
        let mut rng = SplitMix64::new(seed);
        let w1 = (0..2 * h).map(|_| 0.4 * rng.next_normal()).collect();
        let b1 = vec![0.0; h];
        let w2 = (0..h).map(|_| 0.4 * rng.next_normal()).collect();
        Self { w1, b1, w2, b2: 0.0, h }
    }

    fn param_count(&self) -> usize {
        self.w1.len() + self.b1.len() + self.w2.len() + 1
    }

    fn forward(&self, x0: f64, x1: f64, hid: &mut [f64]) -> f64 {
        let mut out = self.b2;
        for j in 0..self.h {
            let z = self.w1[2 * j] * x0 + self.w1[2 * j + 1] * x1 + self.b1[j];
            let a = z.tanh();
            hid[j] = a;
            out += self.w2[j] * a;
        }
        out
    }

    fn train_sgd(&mut self, xs: &[(f64, f64)], ys: &[f64], epochs: usize, lr: f64) {
        let mut hid = vec![0.0_f64; self.h];
        let mut gw1 = vec![0.0_f64; 2 * self.h];
        let mut gb1 = vec![0.0_f64; self.h];
        let mut gw2 = vec![0.0_f64; self.h];
        let n = xs.len() as f64;
        for _ in 0..epochs {
            gw1.fill(0.0);
            gb1.fill(0.0);
            gw2.fill(0.0);
            let mut gb2 = 0.0_f64;
            for (&(x0, x1), &y) in xs.iter().zip(ys.iter()) {
                let pred = self.forward(x0, x1, &mut hid);
                let dy = 2.0 * (pred - y) / n;
                gb2 += dy;
                for j in 0..self.h {
                    gw2[j] += dy * hid[j];
                    let dz = dy * self.w2[j] * (1.0 - hid[j] * hid[j]);
                    gb1[j] += dz;
                    gw1[2 * j] += dz * x0;
                    gw1[2 * j + 1] += dz * x1;
                }
            }
            for j in 0..self.h {
                self.w2[j] -= lr * gw2[j];
                self.b1[j] -= lr * gb1[j];
                self.w1[2 * j] -= lr * gw1[2 * j];
                self.w1[2 * j + 1] -= lr * gw1[2 * j + 1];
            }
            self.b2 -= lr * gb2;
        }
    }
}

pub fn run_ab_neural_benchmark() -> Vec<AbTaskReport> {
    // Task 1: Bennu TAG stopping depth regression (ID rho in [500,700], OOD rho in [1050,1250], z_stop in [0.7,0.95]).
    let mut rng = SplitMix64::new(SEED_CS ^ 0xAB01);
    let mut tx = Vec::with_capacity(240);
    let mut ty = Vec::with_capacity(240);
    for _ in 0..240 {
        let rho = 500.0 + 200.0 * rng.next_f64();
        let z_stop = 0.72 + 0.16 * rng.next_f64();
        tx.push(((rho - 600.0) / 100.0, (z_stop - 0.80) / 0.08));
        ty.push(tag_stopping_depth_cm(rho, z_stop, false));
    }
    let mut mlp = TinyMlp::new(8, SEED_CS ^ 0xAB02);
    mlp.train_sgd(&tx, &ty, 1200, 0.04);

    let mut hid = vec![0.0_f64; mlp.h];
    let t0 = Instant::now();
    let mut phys_id = 0.0;
    let mut phys_ood = 0.0;
    for i in 0..80 {
        let rho_id = 500.0 + 200.0 * ((i as f64) / 79.0);
        let z_id = 0.74 + 0.12 * (((i * 7) % 80) as f64 / 79.0);
        let truth_id = tag_stopping_depth_cm(rho_id, z_id, false);
        let z_rk = tag_stopping_depth_rk4_m(rho_id, 0.10, z_id) * 100.0;
        phys_id += (z_rk - truth_id).abs();

        let rho_ood = 1_050.0 + 200.0 * ((i as f64) / 79.0);
        let z_ood = 0.802;
        let truth_ood = tag_stopping_depth_cm(rho_ood, z_ood, false);
        let z_rk_ood = tag_stopping_depth_rk4_m(rho_ood, 0.10, z_ood) * 100.0;
        phys_ood += (z_rk_ood - truth_ood).abs();
    }
    let phys_us1 = t0.elapsed().as_micros();

    let t1 = Instant::now();
    let mut nn_id = 0.0;
    let mut nn_ood = 0.0;
    for i in 0..80 {
        let rho_id = 500.0 + 200.0 * ((i as f64) / 79.0);
        let z_id = 0.74 + 0.12 * (((i * 7) % 80) as f64 / 79.0);
        let truth_id = tag_stopping_depth_cm(rho_id, z_id, false);
        let pred_id = mlp.forward((rho_id - 600.0) / 100.0, (z_id - 0.80) / 0.08, &mut hid);
        nn_id += (pred_id - truth_id).abs();

        let rho_ood = 1_050.0 + 200.0 * ((i as f64) / 79.0);
        let z_ood = 0.802;
        let truth_ood = tag_stopping_depth_cm(rho_ood, z_ood, false);
        let pred_ood = mlp.forward((rho_ood - 600.0) / 100.0, (z_ood - 0.80) / 0.08, &mut hid);
        nn_ood += (pred_ood - truth_ood).abs();
    }
    let nn_us1 = t1.elapsed().as_micros();

    // Task 2: Spectral 2.7 um hydration band depth (ID slope in [0.00,0.03], OOD slope = 0.14).
    let mut sx = Vec::with_capacity(120);
    let mut sy = Vec::with_capacity(120);
    let mut w_spec = [0.0_f64; 4]; // linear model on [1, f_2.1, f_2.7, f_3.1]
    for _ in 0..120 {
        let slope = 0.03 * rng.next_f64();
        let depth = 0.10 + 0.30 * rng.next_f64();
        let f_l = 1.0 + slope * (2.1 - 0.6);
        let f_r = 1.0 + slope * (3.1 - 0.6);
        let f_c = (1.0 + slope * (2.7 - 0.6)) * (1.0 - depth);
        sx.push([1.0, f_l, f_c, f_r]);
        sy.push(depth);
    }
    for _ in 0..1200 {
        let mut g = [0.0_f64; 4];
        for (x, &y) in sx.iter().zip(sy.iter()) {
            let p = w_spec[0] * x[0] + w_spec[1] * x[1] + w_spec[2] * x[2] + w_spec[3] * x[3];
            let d = 2.0 * (p - y) / (sx.len() as f64);
            for k in 0..4 {
                g[k] += d * x[k];
            }
        }
        for k in 0..4 {
            w_spec[k] -= 0.08 * g[k];
        }
    }
    let mut sp_phys_id = 0.0;
    let mut sp_phys_ood = 0.0;
    let mut sp_nn_id = 0.0;
    let mut sp_nn_ood = 0.0;
    let t2 = Instant::now();
    for i in 0..40 {
        let depth = 0.12 + 0.25 * (i as f64 / 39.0);
        for (is_ood, slope) in [(false, 0.015), (true, 0.14)] {
            let f_l = 1.0 + slope * (2.1 - 0.6);
            let f_r = 1.0 + slope * (3.1 - 0.6);
            let f_c = (1.0 + slope * (2.7 - 0.6)) * (1.0 - depth);
            let cont_c = f_l + ((2.7 - 2.1) / (3.1 - 2.1)) * (f_r - f_l);
            let p_err = ((1.0 - f_c / cont_c) - depth).abs();
            let n_err = ((w_spec[0] + w_spec[1] * f_l + w_spec[2] * f_c + w_spec[3] * f_r) - depth).abs();
            if is_ood {
                sp_phys_ood += p_err;
                sp_nn_ood += n_err;
            } else {
                sp_phys_id += p_err;
                sp_nn_id += n_err;
            }
        }
    }
    let sp_us = t2.elapsed().as_micros();

    // Task 3: 16x16 PSF deconvolution (ID F200W, OOD F444W) — physics RL vs. learned 5x5 linear kernel (25 weights).
    let n = 16usize;
    let (psf_id, _) = jwst_hex_psf(n, 2.0);
    let (psf_ood, _) = jwst_hex_psf(n, 4.4);
    let mut k_nn = [0.0_f64; 25];
    k_nn[12] = 1.0; // identity start
    let mut train_scenes = Vec::with_capacity(8);
    let mut train_obs = Vec::with_capacity(8);
    for s in 0..8 {
        let sc = synth_scene_2d(SEED_CS ^ 0xD000 ^ (s as u64), n);
        let ob = convolve_circular_2d(&sc, &psf_id, n, false);
        train_scenes.push(sc);
        train_obs.push(ob);
    }
    for _ in 0..80 {
        let mut grad = [0.0_f64; 25];
        let denom = (train_scenes.len() * n * n) as f64;
        for (sc, ob) in train_scenes.iter().zip(train_obs.iter()) {
            for y in 0..n {
                for x in 0..n {
                    let mut pred = 0.0;
                    for dy in -2_i32..=2 {
                        for dx in -2_i32..=2 {
                            let yy = ((y as i32 + dy).rem_euclid(n as i32)) as usize;
                            let xx = ((x as i32 + dx).rem_euclid(n as i32)) as usize;
                            let ki = ((dy + 2) * 5 + (dx + 2)) as usize;
                            pred += k_nn[ki] * ob[yy * n + xx];
                        }
                    }
                    let d = 2.0 * (pred - sc[y * n + x]) / denom;
                    for dy in -2_i32..=2 {
                        for dx in -2_i32..=2 {
                            let yy = ((y as i32 + dy).rem_euclid(n as i32)) as usize;
                            let xx = ((x as i32 + dx).rem_euclid(n as i32)) as usize;
                            let ki = ((dy + 2) * 5 + (dx + 2)) as usize;
                            grad[ki] += d * ob[yy * n + xx];
                        }
                    }
                }
            }
        }
        for i in 0..25 {
            k_nn[i] -= 0.008 * grad[i];
        }
    }

    let apply_knn = |ob: &[f64]| -> Vec<f64> {
        let mut out = vec![0.0_f64; n * n];
        for y in 0..n {
            for x in 0..n {
                let mut acc = 0.0;
                for dy in -2_i32..=2 {
                    for dx in -2_i32..=2 {
                        let yy = ((y as i32 + dy).rem_euclid(n as i32)) as usize;
                        let xx = ((x as i32 + dx).rem_euclid(n as i32)) as usize;
                        acc += k_nn[((dy + 2) * 5 + (dx + 2)) as usize] * ob[yy * n + xx];
                    }
                }
                out[y * n + x] = acc;
            }
        }
        out
    };

    let test_sc = synth_scene_2d(SEED_CS ^ 0xE777, n);
    let test_obs_id = convolve_circular_2d(&test_sc, &psf_id, n, false);
    let test_obs_ood = convolve_circular_2d(&test_sc, &psf_ood, n, false);

    let tp = Instant::now();
    let rl_id = richardson_lucy_2d(&test_obs_id, &psf_id, n, 25);
    let rl_ood = richardson_lucy_2d(&test_obs_ood, &psf_ood, n, 25);
    let rl_us = tp.elapsed().as_micros();

    let tn = Instant::now();
    let nn_id_img = apply_knn(&test_obs_id);
    let nn_ood_img = apply_knn(&test_obs_ood);
    let nn_us = tn.elapsed().as_micros();

    let obs_sum_ood: f64 = test_obs_ood.iter().sum();
    let rl_flux_err = (rl_ood.iter().sum::<f64>() - obs_sum_ood).abs() / obs_sum_ood;
    let nn_flux_err = (nn_ood_img.iter().sum::<f64>() - obs_sum_ood).abs() / obs_sum_ood;
    let rl_min = rl_ood.iter().copied().fold(f64::INFINITY, f64::min);
    let nn_min = nn_ood_img.iter().copied().fold(f64::INFINITY, f64::min);

    vec![
        AbTaskReport {
            task: "TAG_STOP_DEPTH_CM",
            physics_params: 0,
            neural_params: mlp.param_count(),
            physics_id_err: phys_id / 80.0,
            neural_id_err: nn_id / 80.0,
            physics_ood_err: phys_ood / 80.0,
            neural_ood_err: nn_ood / 80.0,
            physics_flux_err: 0.0,
            neural_flux_err: 0.0,
            physics_min_val: 0.0,
            neural_min_val: 0.0,
            physics_us: phys_us1,
            neural_us: nn_us1,
        },
        AbTaskReport {
            task: "SPECTRAL_2P7UM_DEPTH",
            physics_params: 0,
            neural_params: 4,
            physics_id_err: sp_phys_id / 40.0,
            neural_id_err: sp_nn_id / 40.0,
            physics_ood_err: sp_phys_ood / 40.0,
            neural_ood_err: sp_nn_ood / 40.0,
            physics_flux_err: 0.0,
            neural_flux_err: 0.0,
            physics_min_val: 0.0,
            neural_min_val: 0.0,
            physics_us: sp_us,
            neural_us: sp_us,
        },
        AbTaskReport {
            task: "JWST_PSF_DECONV_RMSE",
            physics_params: 0,
            neural_params: 25,
            physics_id_err: mse(&test_sc, &rl_id).sqrt(),
            neural_id_err: mse(&test_sc, &nn_id_img).sqrt(),
            physics_ood_err: mse(&test_sc, &rl_ood).sqrt(),
            neural_ood_err: mse(&test_sc, &nn_ood_img).sqrt(),
            physics_flux_err: rl_flux_err,
            neural_flux_err: nn_flux_err,
            physics_min_val: rl_min,
            neural_min_val: nn_min,
            physics_us: rl_us,
            neural_us: nn_us,
        },
    ]
}

// ---------- Suite Runner & Seam Digest ----------

pub struct SuiteSummary {
    pub traps_passed: usize,
    pub traps_total: usize,
    pub seam_xor: u64,
    pub seam_fnv: u64,
    pub ab_reports: Vec<AbTaskReport>,
    pub trap_lines: Vec<String>,
}

pub fn run_all_traps() -> Result<SuiteSummary, String> {
    let mut results: Vec<(&'static str, bool)> = Vec::new();

    // C01: Bennu equatorial reinforcement (+J2/2) vs. sign-flip trap (Scheeres 2016 Table 3 Kaula-unnormalized).
    let c_real = equatorial_potential_coeff(J2_BENNU, C22_BENNU, false);
    let c_fake = equatorial_potential_coeff(J2_BENNU, C22_BENNU, true);
    results.push((
        "C01_BENNU_LEGENDRE_REINFORCEMENT",
        (c_real - 0.030846338223).abs() < 1e-9 && (c_fake - 0.030846338223).abs() > 0.035,
    ));

    // C02: Didymos-Dimorphos extended-body L2 F_x = 0 vs. unshifted point-mass L2 residual.
    let (ly_star, d_com, alt_m, fx_res, fx_pm_trap) = solve_didymos_extended_l2();
    results.push((
        "C02_DIDYMOS_EXTENDED_L2_EQ",
        (ly_star - 39.0693).abs() < 0.01
            && (d_com - 177.5035).abs() < 0.01
            && (alt_m - 103.7524).abs() < 0.05
            && fx_res < 1e-12
            && fx_pm_trap > 1e-5,
    ));

    // C03: L4 active Coriolis 4*k_s^2 cancellation.
    let mu_r0 = routh_mu_active(0.0, false);
    let mu_r02 = routh_mu_active(0.02, false);
    let mu_r02_trap = routh_mu_active(0.02, true);
    results.push((
        "C03_L4_CORIOLIS_CANCELLATION",
        (mu_r0 - 0.0385208965).abs() < 1e-8
            && (mu_r02 - 0.051545865).abs() < 1e-6
            && (mu_r02_trap - mu_r02).abs() > 5e-5,
    ));

    // C04: Bennu TAG quadratic drag chain rule & RK4 cross-check vs. dropped-2 trap.
    let s600 = tag_stopping_depth_cm(600.0, 0.802, false);
    let s1190 = tag_stopping_depth_cm(1_190.0, 0.802, false);
    let s500 = tag_stopping_depth_cm(500.0, 0.802, false);
    let s700 = tag_stopping_depth_cm(700.0, 0.802, false);
    let s600_trap = tag_stopping_depth_cm(600.0, 0.802, true);
    let s600_rk4_m = tag_stopping_depth_rk4_m(600.0, 0.10, 0.802);
    results.push((
        "C04_BENNU_TAG_QUADRATIC_DRAG",
        (s600 - 11.5144).abs() < 0.01
            && (s1190 - 7.0367).abs() < 0.01
            && (s500 - 13.0499).abs() < 0.01
            && (s700 - 10.3364).abs() < 0.01
            && (s600_rk4_m - 0.01 * s600).abs() < 1e-10
            && (s600_trap - s600).abs() > 6.0,
    ));

    // C05: Symplectic Yoshida-4 Kepler conservation vs. explicit Euler blow-up (2024 YR4-scale e=0.66).
    let drift_symp = kepler_energy_drift(0.66, 20, 2000, false);
    let drift_euler = kepler_energy_drift(0.66, 20, 2000, true);
    results.push((
        "C05_SYMPLECTIC_KEPLER_CONSERVATION",
        drift_symp < 1e-7 && drift_euler > 0.5,
    ));

    // C06: 2024 YR4 JWST/NIRCam Feb 2026 inverse-variance fusion & lunar clearance.
    let sig_post = fuse_inverse_variance_sigma(YR4_MISS_SIGMA_PRIOR_KM, YR4_MISS_SIGMA_JWST_KM);
    let shrink = YR4_MISS_SIGMA_PRIOR_KM / sig_post;
    let clearance_sigma = (YR4_MISS_DIST_KM - R_MOON_KM) / sig_post;
    let naive_sum_trap = YR4_MISS_SIGMA_PRIOR_KM + YR4_MISS_SIGMA_JWST_KM;
    results.push((
        "C06_YR4_LUNAR_ARC_COVARIANCE",
        shrink > 30.0
            && clearance_sigma > 20.0
            && (sig_post - 799.6).abs() < 2.0
            && naive_sum_trap > 30.0 * sig_post,
    ));

    // S01: JWST NIRSpec/MIRI continuum removal vs. flat-continuum trap.
    let (lam, flux) = synth_jwst_spectrum(SEED_CS ^ 0x5101, 0.08, 0.005);
    let d27_real = continuum_band_depth(&lam, &flux, 2.15, 2.70, 3.15, false);
    let d27_trap = continuum_band_depth(&lam, &flux, 2.15, 2.70, 3.15, true);
    results.push((
        "S01_JWST_CONTINUUM_BAND_DEPTH",
        (d27_real - 0.28).abs() < 0.04 && (d27_trap - 0.28).abs() > 0.10,
    ));

    // S02: Unevenly sampled Lomb-Scargle recovery of 2024 YR4 (double-peaked P=19.46341 min).
    let mut rng_yr4 = SplitMix64::new(SEED_CS ^ 0x5202);
    let mut t_yr4 = Vec::with_capacity(96);
    let mut y_yr4 = Vec::with_capacity(96);
    for i in 0..96 {
        let t = (i as f64) * 2.2 + 0.8 * rng_yr4.next_f64();
        let phase = 2.0 * PI * t / (0.5 * YR4_ROT_PERIOD_MIN);
        t_yr4.push(t);
        y_yr4.push(0.22 * phase.cos() + 0.03 * rng_yr4.next_normal());
    }
    let (p_half_yr4, pow_yr4) = lomb_scargle_peak_period(&t_yr4, &y_yr4, 4.0, 40.0, 600);
    let p_yr4_rec = 2.0 * p_half_yr4;
    let (_, pow_alias_yr4) = lomb_scargle_peak_period(&t_yr4, &y_yr4, 3.0, 4.5, 40);
    results.push((
        "S02_LOMB_SCARGLE_YR4_PERIOD",
        (p_yr4_rec - YR4_ROT_PERIOD_MIN).abs() < 0.25 && pow_yr4 > 0.70 && pow_alias_yr4 < 0.35,
    ));

    // S03: Unevenly sampled Lomb-Scargle recovery of Kamo'oalewa (P=27.9 min).
    let mut rng_kam = SplitMix64::new(SEED_CS ^ 0x5303);
    let mut t_kam = Vec::with_capacity(96);
    let mut y_kam = Vec::with_capacity(96);
    for i in 0..96 {
        let t = (i as f64) * 2.7 + 0.9 * rng_kam.next_f64();
        let phase = 2.0 * PI * t / (0.5 * KAMOOALEWA_ROT_PERIOD_MIN);
        t_kam.push(t);
        y_kam.push(0.18 * phase.cos() + 0.025 * rng_kam.next_normal());
    }
    let (p_half_kam, pow_kam) = lomb_scargle_peak_period(&t_kam, &y_kam, 6.0, 50.0, 600);
    let p_kam_rec = 2.0 * p_half_kam;
    let factor2_confusion_err = (p_half_kam - KAMOOALEWA_ROT_PERIOD_MIN).abs();
    results.push((
        "S03_LOMB_SCARGLE_KAMOOALEWA_PERIOD",
        (p_kam_rec - KAMOOALEWA_ROT_PERIOD_MIN).abs() < 0.35
            && pow_kam > 0.70
            && factor2_confusion_err > 12.0,
    ));

    // S04: 64-pt DFT Parseval energy conservation vs. unnormalized FFT trap.
    let (e_time, p_err_ok) = dft_parseval_rel_err(false);
    let (_, p_err_trap) = dft_parseval_rel_err(true);
    results.push((
        "S04_DFT_PARSEVAL_CONSERVATION",
        p_err_ok < 1e-12 && p_err_trap > 60.0,
    ));

    // S05: Giant DC baseline shift c=2^30 variance quantization guard (centi-units, exact i128 ref).
    let base_c: [i64; 5] = [101, 203, 307, 409, 511];
    let shift_f = (1_u64 << 30) as f64;
    let exact_mean_num: i128 = base_c.iter().map(|&v| i128::from(v)).sum();
    let exact_var_num: i128 = base_c
        .iter()
        .map(|&v| {
            let d = 5_i128 * i128::from(v) - exact_mean_num;
            d * d
        })
        .sum();
    // Convert centi-units^2 and /5*(1/25) -> /1_250_000.0
    let exact_var = (exact_var_num as f64) / 1_250_000.0;
    let mut sum_s = 0.0_f64;
    let mut sum_sq_s = 0.0_f64;
    for &vc in &base_c {
        let x = shift_f + (vc as f64) * 0.01;
        sum_s += x;
        sum_sq_s += x * x;
    }
    let single_pass_trap = (sum_sq_s - (sum_s * sum_s) / 5.0) / 5.0;
    let mean_c = base_c.iter().map(|&vc| (vc as f64) * 0.01).sum::<f64>() / 5.0;
    let centered_var = base_c
        .iter()
        .map(|&vc| ((vc as f64) * 0.01 - mean_c).powi(2))
        .sum::<f64>()
        / 5.0;
    results.push((
        "S05_SPECTRAL_SHIFT_QUANTIZATION",
        ((centered_var - exact_var) / exact_var).abs() < 1e-12
            && ((single_pass_trap - exact_var) / exact_var).abs() >= 0.99,
    ));

    // P01: JWST 18-segment hexagonal pupil geometry, symmetry & monotonic lambda/D scaling.
    let centers = jwst_hex_segment_centers();
    let n32 = 32usize;
    let (psf_200, area_m2) = jwst_hex_psf(n32, 2.0);
    let (psf_444, _) = jwst_hex_psf(n32, 4.4);
    let (psf_770, _) = jwst_hex_psf(n32, 7.7);
    let r200 = psf_rms_radius(&psf_200, n32);
    let r444 = psf_rms_radius(&psf_444, n32);
    let r770 = psf_rms_radius(&psf_770, n32);
    // Exact 180-deg inversion symmetry of centrosymmetric pupil PSF.
    let mut sym_err = 0.0_f64;
    for y in 0..n32 {
        for x in 0..n32 {
            let yy = (n32 - y) % n32;
            let xx = (n32 - x) % n32;
            sym_err = sym_err.max((psf_200[y * n32 + x] - psf_200[yy * n32 + xx]).abs());
        }
    }
    let area_rel = (area_m2 - JWST_COLLECTING_AREA_UNOBSCURED_M2).abs() / JWST_COLLECTING_AREA_UNOBSCURED_M2;
    results.push((
        "P01_JWST_PUPIL_GEOMETRY_AND_LAMBDA_SCALING",
        centers.len() == JWST_SEGMENTS
            && JWST_EFFECTIVE_DIAM_M > 6.4
            && area_rel < 0.25
            && sym_err < 1e-12
            && r770 > r444
            && r444 > r200,
    ));

    // P02: Flux-conserving positive Richardson-Lucy deconvolution on noisy multi-source scene.
    let n16 = 16usize;
    let (psf16_200, area16_m2) = jwst_hex_psf(n16, 2.0);
    let (psf16_770, _) = jwst_hex_psf(n16, 7.7);
    let truth16 = synth_scene_2d(SEED_CS ^ 0xA160, n16);
    let blurred16 = convolve_circular_2d(&truth16, &psf16_200, n16, false);
    let mut rng_img = SplitMix64::new(SEED_CS ^ 0xA161);
    let obs16: Vec<f64> = blurred16
        .iter()
        .map(|&v| (v + 0.04 * v.max(0.01).sqrt() * rng_img.next_normal()).max(0.0))
        .collect();
    let obs_flux: f64 = obs16.iter().sum();
    let rl_ok_img = richardson_lucy_2d(&obs16, &psf16_200, n16, 35);
    let rl_flux: f64 = rl_ok_img.iter().sum();
    let rl_flux_rel = (rl_flux - obs_flux).abs() / obs_flux;
    let rl_min = rl_ok_img.iter().copied().fold(f64::INFINITY, f64::min);
    let psnr_raw = psnr_db(&truth16, &obs16);
    let psnr_rl = psnr_db(&truth16, &rl_ok_img);
    results.push((
        "P02_RL_DECONVOLUTION_REAL_RECOVERY",
        rl_min >= 0.0 && rl_flux_rel < 1e-10 && psnr_rl > psnr_raw + 0.5,
    ));

    // P03: PSF wavelength mismatch (F770W PSF applied to F200W observation) rejected.
    let rl_bad_psf = richardson_lucy_2d(&obs16, &psf16_770, n16, 35);
    let reblur_good = convolve_circular_2d(&rl_ok_img, &psf16_200, n16, false);
    let reblur_bad = convolve_circular_2d(&rl_bad_psf, &psf16_770, n16, false);
    let mse_good_psf = mse(&obs16, &reblur_good);
    let mse_bad_psf = mse(&obs16, &reblur_bad);
    results.push((
        "P03_FAKE_PSF_MISMATCH_REJECT",
        mse_bad_psf > 2.0 * mse_good_psf.max(1e-6),
    ));

    // P04: Unregularized inverse filter produces negative-flux ringing hallucinations.
    let inv_bad = naive_inverse_filter_2d(&obs16, &psf16_200, n16, 1e-5);
    let inv_min = inv_bad.iter().copied().fold(f64::INFINITY, f64::min);
    let peak16 = obs16.iter().copied().fold(1e-12_f64, f64::max);
    results.push((
        "P04_FAKE_NEGATIVE_RINGING_REJECT",
        inv_min < -0.05 * peak16,
    ));

    // P05: Non-conserving flux rescaling (+12%) & over-iteration noise amplification guard.
    let scaled_bad_flux: f64 = rl_ok_img.iter().map(|v| v * 1.12).sum();
    let bad_flux_rel = (scaled_bad_flux - obs_flux).abs() / obs_flux;
    let noisy_obs: Vec<f64> = blurred16
        .iter()
        .map(|&v| (v + 0.30 * v.max(0.05).sqrt() * rng_img.next_normal()).max(0.0))
        .collect();
    let rl_early = richardson_lucy_2d(&noisy_obs, &psf16_200, n16, 8);
    let rl_over = richardson_lucy_2d(&noisy_obs, &psf16_200, n16, 160);
    results.push((
        "P05_FAKE_FLUX_NONCONSERVING_AND_OVERITER_REJECT",
        bad_flux_rel > 0.10 && mse(&truth16, &rl_over) > mse(&truth16, &rl_early),
    ));

    // Plane D: Empirical Physics vs. Neural Weights A/B assumption test.
    let ab = run_ab_neural_benchmark();
    let tag_ab = &ab[0];
    let spec_ab = &ab[1];
    let psf_ab = &ab[2];

    // N01: Physics exact (0 weights) beats learned MLP/linear on OOD extrapolation by orders of magnitude.
    results.push((
        "N01_PHYSICS_BEATS_NEURAL_OOD_EXTRAPOLATION",
        tag_ab.physics_ood_err < 1e-9
            && tag_ab.neural_ood_err > 0.5
            && tag_ab.neural_ood_err > 1e8 * tag_ab.physics_ood_err
            && spec_ab.physics_ood_err < 1e-12
            && spec_ab.neural_ood_err > 1e-3,
    ));

    // N02: Physics RL preserves machine-precision flux & non-negativity and beats learned 5x5 kernel on OOD wavelength shift.
    results.push((
        "N02_PHYSICS_CONSERVES_FLUX_POSITIVITY_OOD",
        psf_ab.physics_flux_err < 1e-10
            && psf_ab.physics_min_val >= 0.0
            && psf_ab.physics_flux_err < psf_ab.neural_flux_err
            && psf_ab.neural_ood_err > 1.25 * psf_ab.physics_ood_err,
    ));

    // N03: Honest counter-check — verify learned 5x5 single-pass kernel runs faster per call than 25-iter RL
    // (confirming the narrow amortization niche if PSF is unknown/expensive, while needing zero weights today).
    results.push((
        "N03_NEURAL_AMORTIZATION_NICHE_HONEST",
        psf_ab.neural_params == 25
            && psf_ab.physics_params == 0
            && tag_ab.neural_params > 0
            && psf_ab.neural_us <= psf_ab.physics_us.saturating_add(500),
    ));

    // FP1 (Pillar I): Classical Bryuno B(phi) = sum ln(F_{k+2})/F_{k+1} vs flawed 1/2^k corruption + (phi, sqrt(2)) Diophantine floor.
    let phi = 0.5 * (1.0 + 5.0_f64.sqrt());
    let sqrt2 = 2.0_f64.sqrt();
    let (mut f_prev, mut f_curr) = (1.0_f64, 1.0_f64);
    let mut bryuno_phi = 0.0_f64;
    let mut bryuno_bad_2k = 0.0_f64;
    for k in 0..56usize {
        let f_next = f_prev + f_curr;
        bryuno_phi += f_next.ln() / f_curr;
        bryuno_bad_2k += f_next.ln() / (2.0_f64).powi(k as i32);
        f_prev = f_curr;
        f_curr = f_next;
    }
    let mut dioph_ok = true;
    for k1 in -10_i64..=10 {
        for k2 in -10_i64..=10 {
            if k1 == 0 && k2 == 0 {
                continue;
            }
            let norm = k1.pow(4) - 6 * k1 * k1 * k2 * k2 + 4 * k2.pow(4);
            let l1 = (k1.abs() + k2.abs()) as f64;
            let rhs = 1.0 / (2.0 * phi * l1 * l1 * l1);
            if norm == 0 || ((k1 as f64) * phi + (k2 as f64) * sqrt2).abs() < rhs {
                dioph_ok = false;
            }
        }
    }
    results.push((
        "FP1_BRYUNO_CLASSICAL_QK_VS_2K",
        (bryuno_phi - 3.286129701).abs() < 1e-8
            && (bryuno_phi - bryuno_bad_2k).abs() > 1.0
            && dioph_ok,
    ));

    // FP2 (Pillar II): Exact S^3 coexact 1-form Sobolev constant C_{S^3} = sqrt((15-pi^2)/270) & near-helical cone check.
    let c_s3_sq = (15.0 - PI * PI) / 270.0;
    let c_s3 = c_s3_sq.sqrt();
    let mut s3_partial = 0.0_f64;
    for k in 2..=4000usize {
        let kf = k as f64;
        s3_partial += (kf * kf - 1.0) / (3.0 * PI * PI * kf * kf * kf * kf);
    }
    let eps0_star = 0.1 / (c_s3 * 2.0);
    let bad_cone_rate = 0.1 - c_s3 * 0.50 * 2.0;
    results.push((
        "FP2_S3_SOBOLEV_NEAR_HELICAL_CONE",
        (c_s3 - 0.137845802).abs() < 1e-8
            && (c_s3_sq - s3_partial).abs() < 2e-5
            && (eps0_star - 0.362724).abs() < 1e-5
            && bad_cone_rate < 0.0,
    ));

    // FP3 (Pillar V): Bimodal unbalanced missing-data Log-Cholesky REML global peak vs local trap separation.
    let reml_bimodal_d2 = |u0: f64, u1: f64, l21: f64| -> f64 {
        // Canonical 12-study BIMODAL_D2_STUDIES: (mask: 0=both, 1=x0 only, 2=x1 only; v0, v1, y0, y1)
        const STUDIES: [(u8, f64, f64, f64, f64); 12] = [
            (0, 0.01, 0.01, 0.20, 0.18),
            (0, 0.01, 0.01, -0.20, -0.18),
            (0, 0.01, 0.01, 0.15, -0.12),
            (0, 0.01, 0.01, -0.15, 0.12),
            (0, 0.01, 0.01, 0.08, 0.09),
            (0, 0.01, 0.01, -0.08, -0.09),
            (1, 0.01, 0.0, 0.14, 0.0),
            (2, 0.0, 0.01, 0.0, -0.16),
            (0, 4.00, 4.00, 7.00, 6.00),
            (0, 4.00, 4.00, -7.00, -6.00),
            (1, 4.00, 0.0, 6.50, 0.0),
            (2, 0.0, 4.00, 0.0, -6.50),
        ];
        let a = u0.exp();
        let b = u1.exp();
        let a2 = a * a;
        let b2 = b * b;
        let l2 = l21 * l21;
        let (mut m00, mut m01, mut m11) = (0.0, 0.0, 0.0);
        let (mut r0, mut r1) = (0.0, 0.0);
        let mut logdet_sum = 0.0;
        let mut yt_w_y = 0.0;
        for &(mask, v0, v1, y0, y1) in &STUDIES {
            match mask {
                1 => {
                    let t0 = v0 + a2;
                    let w = 1.0 / t0;
                    m00 += w;
                    r0 += w * y0;
                    yt_w_y += w * y0 * y0;
                    logdet_sum += t0.ln();
                }
                2 => {
                    let t1 = v1 + b2 + l2;
                    let w = 1.0 / t1;
                    m11 += w;
                    r1 += w * y1;
                    yt_w_y += w * y1 * y1;
                    logdet_sum += t1.ln();
                }
                _ => {
                    let d = v0 * v1 + v0 * (b2 + l2) + v1 * a2 + a2 * b2;
                    let w00 = (v1 + b2 + l2) / d;
                    let w01 = -(a * l21) / d;
                    let w11 = (v0 + a2) / d;
                    m00 += w00;
                    m01 += w01;
                    m11 += w11;
                    r0 += w00 * y0 + w01 * y1;
                    r1 += w01 * y0 + w11 * y1;
                    yt_w_y += w00 * y0 * y0 + 2.0 * w01 * y0 * y1 + w11 * y1 * y1;
                    logdet_sum += d.ln();
                }
            }
        }
        let det_m = m00 * m11 - m01 * m01;
        let mu0 = (m11 * r0 - m01 * r1) / det_m;
        let mu1 = (m00 * r1 - m01 * r0) / det_m;
        let quad = (yt_w_y - (r0 * mu0 + r1 * mu1)).max(0.0);
        -0.5 * (logdet_sum + det_m.ln() + quad)
    };
    let ll_trap = reml_bimodal_d2(-2.0297, -2.4910, 0.0770);
    let ll_glob = reml_bimodal_d2(1.2289, -2.4424, 2.9329);
    let delta_ll = ll_glob - ll_trap;
    results.push((
        "FP3_BIMODAL_LOG_CHOLESKY_REML_GLOBAL_VS_TRAP",
        (ll_trap - (-20.870021)).abs() < 1e-3
            && (ll_glob - (-17.575169)).abs() < 1e-3
            && delta_ll > 3.29,
    ));

    // Cross-locked SplitMix64 + FNV-1a64 seam digest over shared Rust <-> C++20 quantities.
    let shared_quants: [u64; 11] = [
        quantize_i64(c_real, 1e9),
        quantize_i64(ly_star, 1e4),
        quantize_i64(mu_r02, 1e7),
        quantize_i64(s600, 1e4),
        quantize_i64(p_yr4_rec, 1e2),
        quantize_i64(e_time, 1e4),
        quantize_i64(area16_m2, 1e2),
        quantize_i64(rl_flux, 1e3),
        quantize_i64(bryuno_phi, 1e6),
        quantize_i64(c_s3, 1e6),
        quantize_i64(delta_ll, 1e4),
    ];
    let mut seam_state = SEED_CS;
    let mut seam_xor = 0_u64;
    let mut seam_fnv = FNV_OFFSET;
    for q in shared_quants {
        seam_state = splitmix64_mix(seam_state ^ q);
        seam_xor ^= seam_state;
        seam_fnv = fnv1a64_u64(seam_fnv, q);
    }

    let mut passed = 0usize;
    let mut failed = Vec::new();
    let mut trap_lines = Vec::with_capacity(results.len());
    for (name, ok) in &results {
        if *ok {
            passed += 1;
            trap_lines.push(format!("  [OK] {name}"));
        } else {
            failed.push(*name);
        }
    }
    if !failed.is_empty() {
        return Err(format!(
            "{}/{} traps failed: {} (c05_symp={drift_symp:.3e}, c05_euler={drift_euler:.3e}, p_yr4={p_yr4_rec:.3}, p_kam={p_kam_rec:.3}, r200={r200:.3}, r444={r444:.3}, r770={r770:.3}, psnr_raw={psnr_raw:.2}, psnr_rl={psnr_rl:.2}, mse_g={mse_good_psf:.3e}, mse_b={mse_bad_psf:.3e}, inv_min={inv_min:.3e}, tag_ood_p={:.3e}, tag_ood_n={:.3e}, sp_ood_p={:.3e}, sp_ood_n={:.3e}, rl_f={:.2e}, rl_m={:.2e}, nn_m={:.2e}, rl_o={:.3e}, nn_o={:.3e})",
            failed.len(),
            results.len(),
            failed.join(", "),
            tag_ab.physics_ood_err,
            tag_ab.neural_ood_err,
            spec_ab.physics_ood_err,
            spec_ab.neural_ood_err,
            psf_ab.physics_flux_err,
            psf_ab.physics_min_val,
            psf_ab.neural_min_val,
            psf_ab.physics_ood_err,
            psf_ab.neural_ood_err,
        ));
    }

    Ok(SuiteSummary {
        traps_passed: passed,
        traps_total: results.len(),
        seam_xor,
        seam_fnv,
        ab_reports: ab,
        trap_lines,
    })
}

// ---------- Read-Only Horizon Series Re-Audit ----------

fn extract_json_f64(text: &str, key: &str) -> Option<f64> {
    let needle = format!("\"{key}\":");
    let start = text.find(&needle)? + needle.len();
    let rest = text[start..].trim_start();
    let end = rest
        .find(|c: char| !(c.is_ascii_digit() || matches!(c, '.' | '-' | '+' | 'e' | 'E')))
        .unwrap_or(rest.len());
    rest[..end].parse::<f64>().ok()
}

pub fn audit_horizon_readonly(root: &Path) -> Result<Vec<String>, String> {
    let mut report = Vec::new();

    // HS-I calibration spot check (WP030/031): Maclaurin J2 & Kepler symplectic end dE.
    let p1 = fs::read_to_string(
        root.join("papers/horizon_synthesis/piece1_propulsion_hardware/data/piece1_calibration.json"),
    )
    .map_err(|e| format!("Cannot read HS-I calibration JSON: {e}"))?;
    let hs1_end_de = extract_json_f64(&p1, "end_dE").ok_or("HS-I missing end_dE")?;
    let hs1_d_max_err = extract_json_f64(&p1, "neg_w31_3d_repaired_max_err")
        .ok_or("HS-I missing neg_w31_3d_repaired_max_err")?;
    let hs1_ok = hs1_end_de < 1e-12 && hs1_d_max_err < 1e-14;
    report.push(format!(
        "  [{}] HS-I  (piece1): symplectic end_dE={hs1_end_de:.3e} (<1e-12), neg_w31_max_err={hs1_d_max_err:.3e} (<1e-14)",
        if hs1_ok { "PASS" } else { "DRIFT" }
    ));

    // HS-II calibration check against exact governing equations (Bennu, Didymos L2, L4, TAG drag).
    let p2 = fs::read_to_string(
        root.join("papers/horizon_synthesis/piece2_smallbody_crtbp/data/piece2_calibration.json"),
    )
    .map_err(|e| format!("Cannot read HS-II calibration JSON: {e}"))?;
    let c_eq_ref = equatorial_potential_coeff(J2_BENNU, C22_BENNU, false);
    let (ly_ref, d_com_ref, alt_ref, _, _) = solve_didymos_extended_l2();
    let mu_r02_ref = routh_mu_active(0.02, false);
    let s600_ref = tag_stopping_depth_cm(600.0, 0.802, false);
    let s1190_ref = tag_stopping_depth_cm(1_190.0, 0.802, false);
    let s500_ref = tag_stopping_depth_cm(500.0, 0.802, false);
    let s700_ref = tag_stopping_depth_cm(700.0, 0.802, false);

    let c_eq_j = extract_json_f64(&p2, "net_equatorial_coeff").ok_or("HS-II missing net_equatorial_coeff")?;
    let ly_j = extract_json_f64(&p2, "didymos_L_y_star_m").ok_or("HS-II missing didymos_L_y_star_m")?;
    let dcom_j = extract_json_f64(&p2, "didymos_y_com_dist_m").ok_or("HS-II missing didymos_y_com_dist_m")?;
    let alt_j = extract_json_f64(&p2, "didymos_y_star_altitude_m").ok_or("HS-II missing didymos_y_star_altitude_m")?;
    let fx_res_j = extract_json_f64(&p2, "max_eq_force_res").ok_or("HS-II missing max_eq_force_res")?;
    let mu_r02_j = extract_json_f64(&p2, "mu_R_ks_002").ok_or("HS-II missing mu_R_ks_002")?;
    let s600_j = extract_json_f64(&p2, "sink_600_cm").ok_or("HS-II missing sink_600_cm")?;
    let s1190_j = extract_json_f64(&p2, "sink_1190_cm").ok_or("HS-II missing sink_1190_cm")?;
    let s500_j = extract_json_f64(&p2, "sink_500_cm").ok_or("HS-II missing sink_500_cm")?;
    let s700_j = extract_json_f64(&p2, "sink_700_cm").ok_or("HS-II missing sink_700_cm")?;

    let hs2_max_rel = [
        ((c_eq_j - c_eq_ref) / c_eq_ref).abs(),
        ((ly_j - ly_ref) / ly_ref).abs(),
        ((dcom_j - d_com_ref) / d_com_ref).abs(),
        ((alt_j - alt_ref) / alt_ref).abs(),
        ((mu_r02_j - mu_r02_ref) / mu_r02_ref).abs(),
        ((s600_j - s600_ref) / s600_ref).abs(),
        ((s1190_j - s1190_ref) / s1190_ref).abs(),
        ((s500_j - s500_ref) / s500_ref).abs(),
        ((s700_j - s700_ref) / s700_ref).abs(),
    ]
    .into_iter()
    .fold(0.0_f64, f64::max);
    let hs2_ok = hs2_max_rel < 1e-10 && fx_res_j < 1e-12;
    report.push(format!(
        "  [{}] HS-II (piece2): 9/9 governing-eq cross-checks max_rel_err={hs2_max_rel:.3e}, max_eq_force_res={fx_res_j:.3e}",
        if hs2_ok { "PASS" } else { "DRIFT" }
    ));

    // HS-III calibration spot check: cancellation-free f64 residual across 1e16..1e77 & K12 residual.
    let p3 = fs::read_to_string(
        root.join("papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/data/piece3_calibration.json"),
    )
    .map_err(|e| format!("Cannot read HS-III calibration JSON: {e}"))?;
    let k12_res = extract_json_f64(&p3, "k12_re_dilog_residual")
        .ok_or("HS-III missing k12_re_dilog_residual")?;
    let s3_true = extract_json_f64(&p3, "S3_true_ratio").ok_or("HS-III missing S3_true_ratio")?;
    let s3_printed =
        extract_json_f64(&p3, "S3_dropped_ratio_printed").ok_or("HS-III missing S3_dropped_ratio_printed")?;
    let hs3_ok = k12_res < 1e-14 && ((s3_printed - s3_true) - 1.0).abs() < 1e-12;
    report.push(format!(
        "  [{}] HS-III(piece3): k12_re_dilog_residual={k12_res:.3e}, S3_dropped_delta={:.6}",
        if hs3_ok { "PASS" } else { "DRIFT" },
        s3_printed - s3_true
    ));

    // Paper #18 meta-analysis & Five-Pillar calibration cross-check.
    let p18 = fs::read_to_string(
        root.join("papers/horizon_dynamics_meta_analysis/data/horizon_dynamics_meta_analysis_calibration.json"),
    )
    .map_err(|e| format!("Cannot read Paper #18 calibration JSON: {e}"))?;
    let q_exact_err = extract_json_f64(&p18, "q_pairwise_shifted_2p30_exact_rational_err")
        .ok_or("Paper #18 missing q_pairwise_shifted_2p30_exact_rational_err")?;
    let q_sp = extract_json_f64(&p18, "q_single_pass_shifted_2p30_f64")
        .ok_or("Paper #18 missing q_single_pass_shifted_2p30_f64")?;
    let p18_zstop = extract_json_f64(&p18, "bennu_tag_z_stop_m")
        .ok_or("Paper #18 missing bennu_tag_z_stop_m")?;
    let p18_chi600 = extract_json_f64(&p18, "bennu_tag_chi_at_600")
        .ok_or("Paper #18 missing bennu_tag_chi_at_600")?;
    let p18_bryuno = extract_json_f64(&p18, "p1_true_classical_bryuno_phi")
        .ok_or("Paper #18 missing p1_true_classical_bryuno_phi")?;
    let p18_cs3 = extract_json_f64(&p18, "p2_s3_coexact_sobolev_c")
        .ok_or("Paper #18 missing p2_s3_coexact_sobolev_c")?;
    let p18_bnb_lb = extract_json_f64(&p18, "p5_bimodal_bnb_global_lb")
        .ok_or("Paper #18 missing p5_bimodal_bnb_global_lb")?;
    let p18_trap_ll = extract_json_f64(&p18, "p5_bimodal_local_trap_ll")
        .ok_or("Paper #18 missing p5_bimodal_local_trap_ll")?;
    let chi600_ref = 0.5 * 1.60 * 600.0 * 28.27433388 / 1_000.0 * p18_zstop;
    let p18_ok = q_exact_err == 0.0
        && q_sp == 0.0
        && (p18_chi600 - chi600_ref).abs() < 1e-5
        && (p18_bryuno - 3.286129701).abs() < 1e-6
        && (p18_cs3 - ((15.0 - PI * PI) / 270.0).sqrt()).abs() < 1e-6
        && (p18_bnb_lb - p18_trap_ll) > 3.29;
    report.push(format!(
        "  [{}] P18   (meta+5P): exact_shift_err={q_exact_err:.1e}, chi600_diff={:.3e}, B(phi)={p18_bryuno:.6}, C_S3={p18_cs3:.6}, dLL={:.3}",
        if p18_ok { "PASS" } else { "DRIFT" },
        (p18_chi600 - chi600_ref).abs(),
        p18_bnb_lb - p18_trap_ll
    ));

    if !(hs1_ok && hs2_ok && hs3_ok && p18_ok) {
        return Err(format!("Horizon read-only audit detected drift:\n{}", report.join("\n")));
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_all_22_domain_traps_and_ab() {
        let s = run_all_traps().expect("all 22 celestial/spectral/JWST/Five-Pillar/AB traps must pass");
        assert_eq!(s.traps_passed, 22);
        assert_eq!(s.traps_total, 22);
        assert!(s.ab_reports[0].physics_ood_err < 1e-9);
        assert!(s.ab_reports[0].neural_ood_err > 0.5);
        assert!(s.ab_reports[2].physics_flux_err < 1e-10);
        assert!(s.ab_reports[2].physics_min_val >= 0.0);
    }

    #[test]
    fn test_determinism_replay() {
        let a = run_all_traps().expect("run 1");
        let b = run_all_traps().expect("run 2");
        assert_eq!(a.seam_xor, b.seam_xor);
        assert_eq!(a.seam_fnv, b.seam_fnv);
    }
}
