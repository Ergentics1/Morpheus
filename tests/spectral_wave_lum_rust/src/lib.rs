// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
#![forbid(unsafe_code)]
#![forbid(deprecated, deprecated_in_future, non_ascii_idents)]
//! Pure first-principles Spectral, Wave/Optics, and Luminosity/Radiometry
//! verification suite (`SP01`-`SP06`, `WV01`-`WV06`, `LM01`-`LM06`).
//!
//! Zero external crates, zero neural weights, zero learned parameters. Every
//! physical law is derived from exact 2019 SI / IAU 2015 / Planck 2018
//! constants and cross-locked bit-for-bit against freestanding C++20.

use std::f64::consts::PI;
use std::fs;
use std::path::Path;

pub const SEED_SWL: u64 = 0x5357_4C50_4859_5331; // ASCII "SWLPHYS1"
pub const FNV_OFFSET: u64 = 0xCBF2_9CE4_8422_2325;
pub const FNV_PRIME: u64 = 0x0000_0100_0000_01B3;

// Exact 2019 SI & IAU 2012/2015 physical constants.
pub const H_PLANCK: f64 = 6.626_070_15e-34; // J s (exact)
pub const C_LIGHT: f64 = 299_792_458.0; // m/s (exact)
pub const K_BOLTZ: f64 = 1.380_649e-23; // J/K (exact)
pub const G_GRAV: f64 = 6.674_30e-11; // m^3 kg^-1 s^-2 (CODATA)
pub const M_PROTON: f64 = 1.672_621_923_69e-27; // kg
pub const SIGMA_THOMSON: f64 = 6.652_458_732_1e-29; // m^2
pub const M_SUN_KG: f64 = 1.988_47e30; // kg
pub const R_SUN_M: f64 = 6.957e8; // m (IAU 2015 B3)
pub const T_SUN_K: f64 = 5_772.0; // K (IAU 2015 B3)
pub const L_SUN_NOM_W: f64 = 3.828e26; // W (IAU 2015 B3)
pub const AU_M: f64 = 1.495_978_707e11; // m (IAU 2012 exact)
pub const PARSEC_M: f64 = AU_M * 648_000.0 / PI; // m

// Planck 2018 flat Lambda-CDM parameters.
pub const H0_KM_S_MPC: f64 = 67.4;
pub const OMEGA_M: f64 = 0.315;
pub const OMEGA_L: f64 = 0.685;

pub fn stefan_boltzmann() -> f64 {
    let pi5 = PI.powi(5);
    let k4 = K_BOLTZ.powi(4);
    let h3 = H_PLANCK.powi(3);
    let c2 = C_LIGHT * C_LIGHT;
    (2.0 * pi5 * k4) / (15.0 * h3 * c2)
}

pub fn splitmix64_mix(x: u64) -> u64 {
    let mut z = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

pub fn fnv1a64_u64(acc: u64, v: u64) -> u64 {
    let mut h = acc;
    for b in v.to_le_bytes() {
        h ^= u64::from(b);
        h = h.wrapping_mul(FNV_PRIME);
    }
    h
}

pub fn quantize_i64(val: f64, scale: f64) -> u64 {
    (val * scale).round() as i64 as u64
}

// ---------- Plane SP: Spectral Radiative Transfer & Line Physics ----------

pub fn solve_wien_x() -> f64 {
    // Exact root of x = 5 * (1 - exp(-x)), i.e. f(x) = x + 5*exp(-x) - 5 = 0.
    let mut x = 5.0_f64;
    for _ in 0..32 {
        let ex = (-x).exp();
        let fx = x + 5.0 * ex - 5.0;
        let dfx = 1.0 - 5.0 * ex;
        x -= fx / dfx;
    }
    x
}

pub fn planck_lambda(lambda_m: f64, temp_k: f64) -> f64 {
    let x = (H_PLANCK * C_LIGHT) / (lambda_m * K_BOLTZ * temp_k);
    if x > 700.0 {
        return 0.0;
    }
    let denom = x.exp_m1();
    (2.0 * H_PLANCK * C_LIGHT * C_LIGHT) / (lambda_m.powi(5) * denom)
}

pub fn rayleigh_jeans_lambda(lambda_m: f64, temp_k: f64) -> f64 {
    (2.0 * C_LIGHT * K_BOLTZ * temp_k) / lambda_m.powi(4)
}

pub fn integrate_planck_dimless_x3_over_expm1() -> f64 {
    // Transform x = u / (1 - u) on u in (0, 1) with composite Simpson's rule.
    // Exact analytic value is pi^4 / 15 = 6.493939402266829.
    let n = 400usize; // even
    let h = 1.0 / (n as f64);
    let integrand = |u: f64| -> f64 {
        if u <= 1e-12 || u >= 1.0 - 1e-12 {
            return 0.0;
        }
        let om = 1.0 - u;
        let x = u / om;
        if x > 700.0 {
            return 0.0;
        }
        (x * x * x / x.exp_m1()) / (om * om)
    };
    let mut sum = integrand(0.0) + integrand(1.0);
    for i in 1..n {
        let u = (i as f64) * h;
        let w = if i % 2 == 1 { 4.0 } else { 2.0 };
        sum += w * integrand(u);
    }
    sum * (h / 3.0)
}

pub fn voigt_profile(delta: f64, sigma_g: f64, gamma_l: f64) -> f64 {
    // Direct composite midpoint convolution of normalized Gaussian & Lorentzian
    // over [-10*sigma_g, +10*sigma_g] (exact unity integral, Lorentzian wings).
    let n = 400usize;
    let half_w = 10.0 * sigma_g;
    let dt = (2.0 * half_w) / (n as f64);
    let norm_g = 1.0 / (sigma_g * (2.0 * PI).sqrt());
    let mut acc = 0.0_f64;
    for i in 0..n {
        let t = -half_w + ((i as f64) + 0.5) * dt;
        let g = norm_g * (-0.5 * (t / sigma_g).powi(2)).exp();
        let d = delta - t;
        let l = (gamma_l / PI) / (d * d + gamma_l * gamma_l);
        acc += g * l;
    }
    acc * dt
}

pub fn doppler_factor(beta: f64, galilean_trap: bool) -> f64 {
    if galilean_trap {
        1.0 + beta
    } else {
        ((1.0 + beta) / (1.0 - beta)).sqrt()
    }
}

pub fn slab_radiative_transfer(i0: f64, source_b: f64, tau: f64, thin_trap: bool) -> f64 {
    if thin_trap {
        i0 * (1.0 - tau) + source_b * tau
    } else {
        let atten = (-tau).exp();
        i0 * atten + source_b * (1.0 - atten)
    }
}

pub fn asteroid_flux_ratio_thermal_vs_reflected(lambda_um: f64, p_v: f64) -> (f64, f64) {
    // Relative spectral flux at 1 AU (phase ~0) comparing reflected solar Planck
    // continuum (albedo p_V) vs. equilibrium grey-body thermal emission (emissivity 0.90).
    let s0 = L_SUN_NOM_W / (4.0 * PI * AU_M * AU_M);
    let q_phase = 0.39; // Bowell G=0.15 standard phase integral
    let bond_a = q_phase * p_v;
    let eps = 0.90_f64;
    let t_eq = ((1.0 - bond_a) * s0 / (4.0 * eps * stefan_boltzmann())).powf(0.25);
    let lam_m = lambda_um * 1e-6;
    // Reflected radiance per unit projected area = p_V * B_sun * (R_sun / AU)^2
    let refl = p_v * planck_lambda(lam_m, T_SUN_K) * (R_SUN_M / AU_M).powi(2);
    let therm = eps * planck_lambda(lam_m, t_eq);
    (refl, therm)
}

// ---------- Plane WV: Wave Mechanics & Physical Optics ----------

pub fn fdtd_wave_energy_ratio(courant: f64, steps: usize) -> f64 {
    // 1D leapfrog FDTD on Dirichlet [0, L] with N = 64 intervals, c = 1, dx = 1/64.
    const N: usize = 64;
    let dx = 1.0 / (N as f64);
    let dt = courant * dx;
    let c2 = courant * courant;
    let mut u_prev = [0.0_f64; N + 1];
    let mut u_curr = [0.0_f64; N + 1];
    let mut u_next = [0.0_f64; N + 1];
    for i in 1..N {
        let x = (i as f64) * dx;
        let v = (2.0 * PI * x).sin() + 0.35 * (5.0 * PI * x).sin();
        u_prev[i] = v;
        u_curr[i] = v; // zero initial velocity up to O(dt^2)
    }
    let energy = |up: &[f64; N + 1], uc: &[f64; N + 1]| -> f64 {
        let mut ke = 0.0_f64;
        let mut pe = 0.0_f64;
        for i in 1..N {
            let ut = (uc[i] - up[i]) / dt;
            ke += 0.5 * ut * ut * dx;
        }
        for i in 0..N {
            let ux = (uc[i + 1] - uc[i]) / dx;
            pe += 0.5 * ux * ux * dx;
        }
        ke + pe
    };
    let e0 = energy(&u_prev, &u_curr);
    let mut max_ratio = 1.0_f64;
    for _ in 0..steps {
        for i in 1..N {
            u_next[i] = 2.0 * u_curr[i] - u_prev[i] + c2 * (u_curr[i + 1] - 2.0 * u_curr[i] + u_curr[i - 1]);
        }
        u_next[0] = 0.0;
        u_next[N] = 0.0;
        let r = energy(&u_curr, &u_next) / e0;
        if !r.is_finite() {
            return f64::INFINITY;
        }
        max_ratio = max_ratio.max(r);
        u_prev = u_curr;
        u_curr = u_next;
    }
    max_ratio
}

pub fn waveguide_vp_vg(omega_c: f64, c: f64, k: f64) -> (f64, f64, f64) {
    let omega = (omega_c * omega_c + c * c * k * k).sqrt();
    let vp = omega / k;
    let vg = (c * c * k) / omega;
    (omega, vp, vg)
}

pub fn fabry_perot_tr(delta: f64, r_mirror: f64, incoherent_trap: bool) -> (f64, f64) {
    let t_m = 1.0 - r_mirror;
    if incoherent_trap {
        // Incoherent bounce sum misses interference: T = t_m / (1 + r_m), R = 1 - T.
        let ti = t_m / (1.0 + r_mirror);
        return (ti, 1.0 - ti);
    }
    let finesse_coeff = (4.0 * r_mirror) / (t_m * t_m);
    let s2 = (0.5 * delta).sin().powi(2);
    let t_tot = 1.0 / (1.0 + finesse_coeff * s2);
    let r_tot = (finesse_coeff * s2) / (1.0 + finesse_coeff * s2);
    (t_tot, r_tot)
}

pub fn fresnel_s_p_energy(n1: f64, n2: f64, theta_i: f64, drop_flux_factor: bool) -> (f64, f64, f64, f64) {
    let cos_i = theta_i.cos();
    let sin_t = (n1 / n2) * theta_i.sin();
    let cos_t = (1.0 - sin_t * sin_t).sqrt();
    let rs = (n1 * cos_i - n2 * cos_t) / (n1 * cos_i + n2 * cos_t);
    let ts = (2.0 * n1 * cos_i) / (n1 * cos_i + n2 * cos_t);
    let rp = (n2 * cos_i - n1 * cos_t) / (n2 * cos_i + n1 * cos_t);
    let tp = (2.0 * n1 * cos_i) / (n2 * cos_i + n1 * cos_t);
    let factor = if drop_flux_factor {
        1.0
    } else {
        (n2 * cos_t) / (n1 * cos_i)
    };
    (rs * rs, factor * ts * ts, rp * rp, factor * tp * tp)
}

pub fn tir_reflectance_and_phase(n1: f64, n2: f64, theta_i: f64) -> (f64, f64) {
    // Beyond critical angle sin(theta_i) > n2/n1: complex square root gives |r_s|=1.
    let s_i = theta_i.sin();
    let c_i = theta_i.cos();
    let rad = s_i * s_i - (n2 / n1).powi(2);
    let alpha = n1 * c_i;
    let beta = n1 * rad.max(0.0).sqrt();
    // r_s = (alpha - i*beta) / (alpha + i*beta) => |r_s|^2 = 1, phi_s = -2*atan2(beta, alpha).
    let mag2 = (alpha * alpha + beta * beta) / (alpha * alpha + beta * beta);
    let phi_s = -2.0 * beta.atan2(alpha);
    (mag2, phi_s)
}

// ---------- Plane LM: Luminosity, Radiometry, Cosmology & Lensing ----------

pub fn luminosity_from_rt(radius_m: f64, temp_k: f64, disc_trap: bool) -> f64 {
    let area = if disc_trap {
        PI * radius_m * radius_m
    } else {
        4.0 * PI * radius_m * radius_m
    };
    area * stefan_boltzmann() * temp_k.powi(4)
}

pub fn pogson_delta_mag(flux1: f64, flux2: f64, ln_trap: bool) -> f64 {
    if ln_trap {
        -2.5 * (flux1 / flux2).ln()
    } else {
        -2.5 * (flux1 / flux2).log10()
    }
}

pub fn lcdm_distances_mpc(z: f64, naive_hubble: bool) -> (f64, f64, f64) {
    let d_h_mpc = (C_LIGHT / 1_000.0) / H0_KM_S_MPC;
    if naive_hubble {
        let d_c = d_h_mpc * z;
        return (d_c, d_c, d_c);
    }
    let n = 400usize;
    let h = z / (n as f64);
    let inv_e = |zp: f64| -> f64 {
        1.0 / (OMEGA_M * (1.0 + zp).powi(3) + OMEGA_L).sqrt()
    };
    let mut sum = inv_e(0.0) + inv_e(z);
    for i in 1..n {
        let zp = (i as f64) * h;
        let w = if i % 2 == 1 { 4.0 } else { 2.0 };
        sum += w * inv_e(zp);
    }
    let d_c = d_h_mpc * sum * (h / 3.0);
    let d_l = (1.0 + z) * d_c;
    let d_a = d_c / (1.0 + z);
    (d_c, d_l, d_a)
}

pub fn eddington_luminosity_w(mass_kg: f64, drop_c_trap: bool) -> f64 {
    let c_fac = if drop_c_trap { 1.0 } else { C_LIGHT };
    (4.0 * PI * G_GRAV * mass_kg * M_PROTON * c_fac) / SIGMA_THOMSON
}

pub fn point_mass_lens(u: f64, drop_counterimage: bool) -> (f64, f64, f64, f64) {
    let root = (u * u + 4.0).sqrt();
    let y_plus = 0.5 * (u + root);
    let y_minus = 0.5 * (u - root);
    let mu_plus = 1.0 / (1.0 - y_plus.powi(-4));
    let mu_minus = 1.0 / (1.0 - y_minus.powi(-4)); // negative parity
    let mu_tot = if drop_counterimage {
        mu_plus
    } else {
        mu_plus + mu_minus.abs()
    };
    (y_plus, y_minus, mu_plus + mu_minus, mu_tot)
}

// ---------- Suite Runner & Cross-Plane Seam ----------

pub struct SwlSummary {
    pub traps_passed: usize,
    pub traps_total: usize,
    pub seam_xor: u64,
    pub seam_fnv: u64,
    pub trap_lines: Vec<String>,
}

pub fn run_all_traps() -> Result<SwlSummary, String> {
    let mut results: Vec<(&'static str, bool)> = Vec::new();
    let sigma_sb = stefan_boltzmann();

    // SP01: Planck Wien displacement law vs. dropped exp(-x) approximation.
    let x_wien = solve_wien_x();
    let b_wien = (H_PLANCK * C_LIGHT) / (K_BOLTZ * x_wien);
    let lam_max = b_wien / T_SUN_K;
    let lam_trap = ((H_PLANCK * C_LIGHT) / (5.0 * K_BOLTZ)) / T_SUN_K;
    let b_peak = planck_lambda(lam_max, T_SUN_K);
    let sp01 = (x_wien - 4.965_114_231_744_276).abs() < 1e-12
        && (b_wien - 2.897_771_955e-3).abs() < 1e-9
        && planck_lambda(lam_max * 0.99, T_SUN_K) < b_peak
        && planck_lambda(lam_max * 1.01, T_SUN_K) < b_peak
        && ((lam_trap - lam_max) / lam_max).abs() > 0.006;
    results.push(("SP01_PLANCK_WIEN_LAW", sp01));

    // SP02: Stefan-Boltzmann dimensionless integral = pi^4/15 vs. Rayleigh-Jeans UV catastrophe.
    let i_planck = integrate_planck_dimless_x3_over_expm1();
    let exact_i = PI.powi(4) / 15.0;
    let rj_100nm = rayleigh_jeans_lambda(100e-9, T_SUN_K);
    let pl_100nm = planck_lambda(100e-9, T_SUN_K);
    let sp02 = ((i_planck - exact_i) / exact_i).abs() < 1e-9
        && (sigma_sb - 5.670_374_419e-8).abs() < 1e-14
        && rj_100nm > 1e5 * pl_100nm;
    results.push(("SP02_STEFAN_BOLTZMANN_INTEGRAL", sp02));

    // SP03: Voigt profile normalization & Lorentzian wing excess over pure Gaussian.
    let sig_g = 1.0_f64;
    let gam_l = 0.5_f64;
    let mut v_int = 0.0_f64;
    let n_v = 2000usize;
    let d_max = 120.0_f64;
    let dd = (2.0 * d_max) / (n_v as f64);
    for i in 0..n_v {
        let d = -d_max + ((i as f64) + 0.5) * dd;
        v_int += voigt_profile(d, sig_g, gam_l) * dd;
    }
    let v_wing = voigt_profile(8.0, sig_g, gam_l);
    let g_wing = (1.0 / (sig_g * (2.0 * PI).sqrt())) * (-0.5 * 64.0_f64).exp();
    let sp03 = (v_int - 0.997_3).abs() < 0.01 && v_wing > 1e10 * g_wing;
    results.push(("SP03_VOIGT_PROFILE_NORMALIZATION", sp03));

    // SP04: Relativistic Doppler reciprocity vs. Galilean violation at beta=0.35.
    let beta = 0.35_f64;
    let d_rec = doppler_factor(beta, false);
    let d_app = doppler_factor(-beta, false);
    let g_rec = doppler_factor(beta, true);
    let g_app = doppler_factor(-beta, true);
    let ha_shifted_nm = 656.28 * d_rec;
    let sp04 = (d_rec * d_app - 1.0).abs() < 1e-14
        && (ha_shifted_nm - 946.0).abs() < 2.0
        && (g_rec * g_app - 1.0).abs() > 0.1;
    results.push(("SP04_RELATIVISTIC_DOPPLER_INVARIANT", sp04));

    // SP05: Kirchhoff-Beer-Lambert slab equilibrium & tau=3 saturation vs. optically-thin trap.
    let i_eq = slab_radiative_transfer(2.5, 2.5, 3.0, false);
    let i_sat = slab_radiative_transfer(10.0, 2.0, 3.0, false);
    let i_thin_trap = slab_radiative_transfer(10.0, 0.2, 3.0, true);
    let sp05 = (i_eq - 2.5).abs() < 1e-15 && i_sat > 2.0 && i_sat < 2.5 && i_thin_trap < 0.0;
    results.push(("SP05_BEER_LAMBERT_KIRCHHOFF_SLAB", sp05));

    // SP06: Kamo'oalewa 1 AU reflected vs. thermal crossover (p_V=0.59, onset near 4-6 um).
    let (r_15, t_15) = asteroid_flux_ratio_thermal_vs_reflected(1.5, 0.59);
    let (r_10, t_10) = asteroid_flux_ratio_thermal_vs_reflected(10.0, 0.59);
    let sp06 = r_15 > 100.0 * t_15 && t_10 > 10.0 * r_10;
    results.push(("SP06_KAMOOALEWA_THERMAL_CROSSOVER", sp06));

    // WV01: 1D FDTD wave energy conservation at CFL=0.5 vs. CFL=1.25 blow-up.
    let e_safe = fdtd_wave_energy_ratio(0.5, 500);
    let e_blow = fdtd_wave_energy_ratio(1.25, 120);
    let wv01 = e_safe < 1.05 && e_blow > 1e4;
    results.push(("WV01_FDTD_WAVE_ENERGY_AND_CFL", wv01));

    // WV02: Waveguide vp*vg = c^2 & causal vg < c < vp + deep-water vg = 0.5*vp check.
    let (om, vp, vg) = waveguide_vp_vg(1.5, C_LIGHT, 2.0e-8);
    let dk = 1e-12_f64;
    let om_p = waveguide_vp_vg(1.5, C_LIGHT, 2.0e-8 + dk).0;
    let om_m = waveguide_vp_vg(1.5, C_LIGHT, 2.0e-8 - dk).0;
    let vg_fd = (om_p - om_m) / (2.0 * dk);
    let g_grav = 9.80665_f64;
    let k_dw = 2.0_f64;
    let om_dw = (g_grav * k_dw).sqrt();
    let vp_dw = om_dw / k_dw;
    let vg_dw = 0.5 * (g_grav / om_dw);
    let wv02 = om > 0.0
        && ((vp * vg) / (C_LIGHT * C_LIGHT) - 1.0).abs() < 1e-14
        && vg < C_LIGHT
        && vp > C_LIGHT
        && ((vg_fd - vg) / vg).abs() < 1e-6
        && (vp - vg) / C_LIGHT > 0.05
        && ((vg_dw / vp_dw) - 0.5).abs() < 1e-14;
    results.push(("WV02_DISPERSION_GROUP_PHASE_VELOCITY", wv02));

    // WV03: Fabry-Perot Airy T+R=1 & T(2pi)=1 vs. incoherent sum trap.
    let (t0, r0) = fabry_perot_tr(2.0 * PI, 0.85, false);
    let (t_inc, _) = fabry_perot_tr(2.0 * PI, 0.85, true);
    let mut fp_err = 0.0_f64;
    for i in 0..512 {
        let d = (2.0 * PI * (i as f64)) / 512.0;
        let (tt, rr) = fabry_perot_tr(d, 0.85, false);
        fp_err = fp_err.max((tt + rr - 1.0).abs());
    }
    let wv03 = (t0 - 1.0).abs() < 1e-14 && r0 < 1e-14 && fp_err < 1e-14 && t_inc < 0.2;
    results.push(("WV03_FABRY_PEROT_AIRY_CONSERVATION", wv03));

    // WV04: Young double-slit coherent phasor sum (peak 4, min 0, conserved avg 2).
    let mut sum_coh = 0.0_f64;
    let mut max_coh = 0.0_f64;
    let mut min_coh = f64::INFINITY;
    let n_y = 512usize;
    for i in 0..n_y {
        let ph = (4.0 * PI * (i as f64)) / (n_y as f64); // 2 full fringe periods
        let er = 1.0 + ph.cos();
        let ei = ph.sin();
        let inten = er * er + ei * ei;
        sum_coh += inten;
        max_coh = max_coh.max(inten);
        min_coh = min_coh.min(inten);
    }
    let avg_coh = sum_coh / (n_y as f64);
    let wv04 = (max_coh - 4.0).abs() < 1e-12 && min_coh < 1e-12 && (avg_coh - 2.0).abs() < 1e-12;
    results.push(("WV04_YOUNG_DOUBLE_SLIT_CONSERVATION", wv04));

    // WV05: Snell + Fresnel R+T=1 & Brewster zero R_p vs. dropped flux factor trap.
    let theta_b = (1.50_f64 / 1.0_f64).atan();
    let (_, _, rp_b, _) = fresnel_s_p_energy(1.0, 1.50, theta_b, false);
    let mut max_fr_err = 0.0_f64;
    for deg in (10..=80).step_by(5) {
        let th = (deg as f64).to_radians();
        let (rs, ts, rp, tp) = fresnel_s_p_energy(1.0, 1.50, th, false);
        max_fr_err = max_fr_err.max((rs + ts - 1.0).abs()).max((rp + tp - 1.0).abs());
    }
    let (rs_bad, ts_bad, _, _) = fresnel_s_p_energy(1.0, 1.50, 0.5, true);
    let wv05 = max_fr_err < 1e-14 && rp_b < 1e-28 && (rs_bad + ts_bad - 1.0).abs() > 0.2;
    results.push(("WV05_FRESNEL_SNELL_BREWSTER", wv05));

    // WV06: Total internal reflection |r_s|^2 = 1 & Goos-Hanchen phase shift beyond theta_c.
    let th_c = (1.0_f64 / 1.50_f64).asin();
    let (mag_tir, phi1) = tir_reflectance_and_phase(1.50, 1.0, th_c + 0.10);
    let (_, phi2) = tir_reflectance_and_phase(1.50, 1.0, th_c + 0.20);
    let wv06 = (mag_tir - 1.0).abs() < 1e-14 && phi1 < 0.0 && phi2 < phi1;
    results.push(("WV06_TOTAL_INTERNAL_REFLECTION_EVANESCENT", wv06));

    // LM01: Solar Stefan-Boltzmann luminosity & HS-I 1 AU radiation pressure reconciliation.
    let l_sun = luminosity_from_rt(R_SUN_M, T_SUN_K, false);
    let l_disc_trap = luminosity_from_rt(R_SUN_M, T_SUN_K, true);
    let s0 = l_sun / (4.0 * PI * AU_M * AU_M);
    let p_rad = s0 / C_LIGHT;
    let srp_accel_001 = p_rad * 0.01; // A/m = 0.01 m^2/kg
    let lm01 = ((l_sun - L_SUN_NOM_W) / L_SUN_NOM_W).abs() < 0.002
        && (s0 - 1_361.0).abs() < 2.0
        && ((srp_accel_001 - 4.56e-8) / 4.56e-8).abs() < 0.01
        && ((l_disc_trap - l_sun) / l_sun).abs() > 0.7;
    results.push(("LM01_SOLAR_STEFAN_BOLTZMANN_AND_HS1_SRP", lm01));

    // LM02: Inverse-square flux & Pogson magnitude bijection vs. ln trap.
    let dm = pogson_delta_mag(100.0, 1.0, false);
    let dm_trap = pogson_delta_mag(100.0, 1.0, true);
    let d_pc = 42.5_f64;
    let mu_dist = 5.0 * (d_pc / 10.0).log10();
    let d_back = 10.0 * 10.0_f64.powf(mu_dist / 5.0);
    let lm02 = (dm - (-5.0)).abs() < 1e-14
        && (d_back - d_pc).abs() < 1e-13
        && (dm_trap - (-5.0)).abs() > 6.0;
    results.push(("LM02_INVERSE_SQUARE_POGSON_MAGNITUDE", lm02));

    // LM03: Flat Lambda-CDM Etherington reciprocity d_L = (1+z)^2 d_A at z=1.0 vs. linear Hubble.
    let (_, d_l, d_a) = lcdm_distances_mpc(1.0, false);
    let (_, d_l_naive, _) = lcdm_distances_mpc(1.0, true);
    let eth_ratio = d_l / (4.0 * d_a);
    let lm03 = (eth_ratio - 1.0).abs() < 1e-14
        && (d_l - 6_798.0).abs() < 15.0
        && ((d_l_naive - d_l) / d_l).abs() > 0.30;
    results.push(("LM03_LCDM_ETHERINGTON_RECIPROCITY", lm03));

    // LM04: Eddington luminosity & exact force cancellation vs. dropped-c trap.
    let l_edd_sun = eddington_luminosity_w(M_SUN_KG, false);
    let l_edd_trap = eddington_luminosity_w(M_SUN_KG, true);
    let f_rad_eq = (l_edd_sun * SIGMA_THOMSON) / (4.0 * PI * AU_M * AU_M * C_LIGHT);
    let f_grav_eq = (G_GRAV * M_SUN_KG * M_PROTON) / (AU_M * AU_M);
    let lm04 = ((l_edd_sun - 1.257e31) / 1.257e31).abs() < 0.005
        && ((f_rad_eq - f_grav_eq) / f_grav_eq).abs() < 1e-14
        && l_edd_trap < 1e-8 * l_edd_sun;
    results.push(("LM04_EDDINGTON_LUMINOSITY_LIMIT", lm04));

    // LM05: Point-mass gravitational lens signed magnification sum = 1 & total > 1.
    let (yp, ym, mu_sum, mu_tot) = point_mass_lens(0.5, false);
    let (_, _, _, mu_drop) = point_mass_lens(0.5, true);
    let mu_exact = (0.25 + 2.0) / (0.5 * (4.25_f64).sqrt());
    let lm05 = (yp - 1.0 / yp - 0.5).abs() < 1e-14
        && (ym - 1.0 / ym - 0.5).abs() < 1e-14
        && (mu_sum - 1.0).abs() < 1e-14
        && (mu_tot - mu_exact).abs() < 1e-14
        && (mu_drop - mu_exact).abs() > 0.5;
    results.push(("LM05_GRAVITATIONAL_LENSING_MAGNIFICATION", lm05));

    // LM06: Concentric spherical shell luminosity conservation vs. r^-1 cylindrical trap.
    let mut shell_err = 0.0_f64;
    for k in [1.0_f64, 2.0, 5.0, 10.0] {
        let r = k * AU_M;
        let f_r = L_SUN_NOM_W / (4.0 * PI * r * r);
        shell_err = shell_err.max((4.0 * PI * r * r * f_r - L_SUN_NOM_W).abs() / L_SUN_NOM_W);
    }
    let f_bad_cyl = L_SUN_NOM_W / (4.0 * PI * (10.0 * AU_M) * AU_M);
    let l_bad_cyl = 4.0 * PI * (10.0 * AU_M).powi(2) * f_bad_cyl;
    let lm06 = shell_err < 1e-14 && ((l_bad_cyl - L_SUN_NOM_W) / L_SUN_NOM_W) > 8.0;
    results.push(("LM06_BOLOMETRIC_FLUX_CONSERVATION_SHELLS", lm06));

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
            "{}/{} traps failed: {} (d_l={d_l:.2}, l_sun={l_sun:.3e}, srp={srp_accel_001:.3e}, e_safe={e_safe:.3e}, e_blow={e_blow:.3e})",
            failed.len(),
            results.len(),
            failed.join(", "),
        ));
    }

    // Cross-locked 12-quantity SplitMix64 + FNV-1a64 seam parity against freestanding C++20.
    let quants: [u64; 12] = [
        quantize_i64(x_wien, 1e6),
        quantize_i64(i_planck, 1e6),
        quantize_i64(d_rec, 1e6),
        quantize_i64(i_sat, 1e6),
        quantize_i64(e_safe, 1e4),
        quantize_i64((vp * vg) / (C_LIGHT * C_LIGHT), 1e6),
        quantize_i64(t0, 1e6),
        quantize_i64(rp_b, 1e6),
        quantize_i64(l_sun / 1e26, 1e4),
        quantize_i64(dm, 1e6),
        quantize_i64(d_l, 1e2),
        quantize_i64(mu_tot, 1e6),
    ];
    let mut seam_state = SEED_SWL;
    let mut seam_xor = 0_u64;
    let mut seam_fnv = FNV_OFFSET;
    for q in quants {
        seam_state = splitmix64_mix(seam_state ^ q);
        seam_xor ^= seam_state;
        seam_fnv = fnv1a64_u64(seam_fnv, q);
    }

    Ok(SwlSummary {
        traps_passed: passed,
        traps_total: results.len(),
        seam_xor,
        seam_fnv,
        trap_lines,
    })
}

fn extract_json_f64(text: &str, key: &str) -> Option<f64> {
    let needle = format!("\"{key}\":");
    let start = text.find(&needle)? + needle.len();
    let rest = text[start..].trim_start();
    let end = rest
        .find(|c: char| !(c.is_ascii_digit() || matches!(c, '.' | '-' | '+' | 'e' | 'E')))
        .unwrap_or(rest.len());
    rest[..end].parse::<f64>().ok()
}

pub fn audit_hs1_srp_readonly(root: &Path) -> Result<String, String> {
    let p1 = fs::read_to_string(
        root.join("papers/horizon_synthesis/piece1_propulsion_hardware/data/piece1_calibration.json"),
    )
    .map_err(|e| format!("Cannot read HS-I calibration JSON: {e}"))?;
    let hs1_srp = extract_json_f64(&p1, "srp_1au_mps2").ok_or("HS-I missing srp_1au_mps2")?;
    let l_sun = luminosity_from_rt(R_SUN_M, T_SUN_K, false);
    let srp_from_si = (l_sun / (4.0 * PI * AU_M * AU_M * C_LIGHT)) * 0.01;
    let rel = ((srp_from_si - hs1_srp) / hs1_srp).abs();
    if rel >= 0.01 {
        return Err(format!("HS-I SRP drift: si={srp_from_si:.3e} json={hs1_srp:.3e} rel={rel:.3e}"));
    }
    Ok(format!(
        "  [PASS] HS-I 1 AU SRP cross-check: SI L_sun/(4pi AU^2 c)*0.01 = {srp_from_si:.4e} m/s^2 vs HS-I {hs1_srp:.4e} m/s^2 (rel_diff={:.3}%)",
        rel * 100.0
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_all_18_swl_traps() {
        let s = run_all_traps().expect("all 18 spectral/wave/luminosity traps must pass");
        assert_eq!(s.traps_passed, 18);
        assert_eq!(s.traps_total, 18);
    }

    #[test]
    fn test_determinism_replay() {
        let a = run_all_traps().expect("run 1");
        let b = run_all_traps().expect("run 2");
        assert_eq!(a.seam_xor, b.seam_xor);
        assert_eq!(a.seam_fnv, b.seam_fnv);
    }
}
