#![forbid(unsafe_code)]

//! Zero-crate Pure Rust independent verifier for Morpheus Horizon Synthesis Piece I (`HS-I`).
//!
//! Independently verifies all seven D/R/P gates matching `code/piece1_sim.py` and
//! `cpp/fenv_oracle.cpp`, including:
//! - `D1`: Cancellation-free Eq. (2.1) (`NEG-W31`), LEO evaluation-order loss (`NEG-W26`),
//!   and MacCullagh $O(\epsilon^4)$ correspondence bound ($\le 16\epsilon^4$).
//! - `D2`: Equilateral-pole Hopf holonomy (`-90 deg` physical, $\min d_{ij} = \sqrt{2-\sqrt{3}} L$),
//!   planar quadrupole-inertia duality (`NEG-W4`), and Theorem G1 kinetic wall & `K4` correspondence.
//! - `D3`: Safe-perigee `K9` unique global maximum $e^*_{\mathrm{opt}}$, `K8` $e^*_{50}$, `F35`,
//!   and WGS84 / Bennu mission sizing.
//! - `R1`: Open coupled 5-orbit planar 4-body RK4 (triad vs. circular null vs. Landis dumbbell).
//! - `R2`: Open coupled 5-orbit 3D oblate $J_2$ RK4 with subtracted $L = 0$ control, axial
//!   Noether conservation $J_z = L_z + S_z$, and `SO(3)` Rodrigues axis `[1, 1, -1]` (`NEG-W18`).
//! - `D4`: Theorem G4 universal dimensional cancellation, exact algebraic irrationals,
//!   Corollary 6.2 all-orbit cubic global minimum $e^*_{G4}$ ($> 9.32\times$), mechanical-hub
//!   `740/33` bypass, and tapered Zylon vs. 5-year Hall mass budget.
//! - `P1`: Keyed `SplitMix64` $N = 1{,}600$ RCT with exact `final_digest = 0x1156b7558c78243a`,
//!   reverse-order XOR invariance, and 3-plane `seam_xor` / `seam_fnv1a64` parity.

use std::f64::consts::PI;

pub const MU_E: f64 = 3.986_004_418e14;
pub const R_E: f64 = 6_378_137.0;
pub const J2_E: f64 = 1.082_626_68e-3;
pub const T_YR: f64 = 365.25 * 86_400.0;
pub const G0: f64 = 9.806_65;
pub const H_MIN: f64 = 600_000.0;
pub const R_P_SAFE: f64 = R_E + H_MIN;
pub const M_CRAFT: f64 = 1_000.0;
pub const L_REF: f64 = 20_000.0;
pub const L_SMALL: f64 = 100.0;
pub const ETA_ACT: f64 = 0.88;
pub const ETA_REG: f64 = 0.80;
pub const ETA_MECH_RT: f64 = 0.985;
pub const SIGMA_ALLOW: f64 = 1.16e9;
pub const RHO_ZYLON: f64 = 1_560.0;
pub const E_ZYLON: f64 = 270.0e9;
pub const MU_BENNU: f64 = 4.892;
pub const SRP_1AU: f64 = 4.56e-6;

pub const SEED_PIECE1: u64 = 0x484F_5249_5A5F_5031;
pub const EXPECTED_FINAL_DIGEST: u64 = 0x1156_B755_8C78_243A;
pub const EXPECTED_SEAM_XOR: u64 = 0x9D46_0E13_6751_4351;
pub const EXPECTED_SEAM_FNV: u64 = 0x47B7_CEA8_4862_9049;

const FNV_OFFSET: u64 = 0xCBF2_9CE4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01B3;

#[derive(Clone, Copy, Debug)]
pub struct C64 {
    pub re: f64,
    pub im: f64,
}

impl C64 {
    pub const fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }
    pub fn exp_i(theta: f64) -> Self {
        Self { re: theta.cos(), im: theta.sin() }
    }
    pub fn add(self, o: Self) -> Self {
        Self { re: self.re + o.re, im: self.im + o.im }
    }
    pub fn sub(self, o: Self) -> Self {
        Self { re: self.re - o.re, im: self.im - o.im }
    }
    pub fn mul(self, o: Self) -> Self {
        Self {
            re: self.re * o.re - self.im * o.im,
            im: self.re * o.im + self.im * o.re,
        }
    }
    pub fn scale(self, s: f64) -> Self {
        Self { re: self.re * s, im: self.im * s }
    }
    pub fn div_i(self) -> Self {
        Self { re: self.im, im: -self.re }
    }
    pub fn div(self, o: Self) -> Self {
        let d = o.re * o.re + o.im * o.im;
        Self {
            re: (self.re * o.re + self.im * o.im) / d,
            im: (self.im * o.re - self.re * o.im) / d,
        }
    }
    pub fn abs(self) -> f64 {
        self.re.hypot(self.im)
    }
    pub fn arg(self) -> f64 {
        self.im.atan2(self.re)
    }
}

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
}

pub fn mix64_tag(tag: u64, val: u64) -> u64 {
    let mut rng = SplitMix64::new(tag ^ val);
    rng.next_u64()
}

pub fn fnv1a64_u64(mut h: u64, val: u64) -> u64 {
    for shift in (0..64).step_by(8) {
        h ^= (val >> shift) & 0xFF;
        h = h.wrapping_mul(FNV_PRIME);
    }
    h
}

pub fn jacobi_to_rho(z1: C64, z2: C64) -> [C64; 3] {
    let rt2 = 2.0_f64.sqrt();
    let rt6 = 6.0_f64.sqrt();
    let a = z1.scale(1.0 / rt2);
    let b = z2.scale(1.0 / rt6);
    [a.add(b), a.scale(-1.0).add(b), b.scale(-2.0)]
}

pub fn wp030_chart(th0: f64, theta: f64, phi: f64, r_j: f64) -> [C64; 3] {
    let z1 = C64::exp_i(th0 + 0.5 * phi).scale(r_j * (0.5 * theta).cos());
    let z2 = C64::exp_i(th0 - 0.5 * phi).scale(r_j * (0.5 * theta).sin());
    jacobi_to_rho(z1, z2)
}

pub fn g4n_chart(th0: f64, beta: f64, chi: f64, r_j: f64) -> [C64; 3] {
    let wp = C64::exp_i(th0 + 0.5 * chi).scale(r_j * (0.5 * beta).cos());
    let wm = C64::exp_i(th0 - 0.5 * chi).scale(r_j * (0.5 * beta).sin());
    let rt2 = 2.0_f64.sqrt();
    jacobi_to_rho(wp.add(wm).scale(1.0 / rt2), wp.sub(wm).div_i().scale(1.0 / rt2))
}

#[derive(Debug)]
pub struct D1Result {
    pub pass: bool,
    pub exact_da_mps2: f64,
    pub neg_w31_3d_max_err: f64,
    pub maccullagh_max_c4: f64,
}

pub fn gate_d1() -> D1Result {
    let r0 = 7.0e6;
    let span = 100.0;
    let exact = -(MU_E / 3.0) * 2.0 * span * span * (3.0 * r0 * r0 - span * span)
        / (r0 * r0 * (r0 * r0 - span * span).powi(2));
    let naive_factored =
        -(MU_E / 3.0) * (1.0 / (r0 + span).powi(2) + 1.0 / (r0 - span).powi(2) - 2.0 / (r0 * r0));
    let naive_meansub =
        (-(MU_E / (r0 + span).powi(2)) - (MU_E / (r0 * r0)) - (MU_E / (r0 - span).powi(2))) / 3.0
            + MU_E / (r0 * r0);
    let err_fact = (naive_factored - exact).abs() / exact.abs();
    let err_mean = (naive_meansub - exact).abs() / exact.abs();

    let eps_list = [1e-5_f64, 1e-6, 1e-7, 1e-8, 5e-9];
    let mut sweep = [0.0_f64; 5];
    for (idx, &eps) in eps_list.iter().enumerate() {
        let ex_u = -(1.0 / 3.0) * 2.0 * eps * eps * (3.0 - eps * eps) / (1.0 - eps * eps).powi(2);
        let nv_u = -(1.0 / 3.0) * (1.0 / (1.0 + eps).powi(2) + 1.0 / (1.0 - eps).powi(2) - 2.0);
        sweep[idx] = (nv_u - ex_u).abs() / ex_u.abs();
    }

    // NEG-W31 exact 3D vector Eq. (2.1) verification
    let r_vec = [1.2_f64, -0.5, 0.7];
    let rhos = [[0.11, -0.07, 0.05], [-0.08, 0.09, -0.02], [-0.03, -0.02, -0.03]];
    let r2 = r_vec[0] * r_vec[0] + r_vec[1] * r_vec[1] + r_vec[2] * r_vec[2];
    let r3 = r2 * r2.sqrt();
    let mu_t = 1.7_f64;
    let mut da_direct = [0.0_f64; 3];
    let mut da_repaired = [0.0_f64; 3];
    for rho in &rhos {
        let rp = [r_vec[0] + rho[0], r_vec[1] + rho[1], r_vec[2] + rho[2]];
        let d2 = rp[0] * rp[0] + rp[1] * rp[1] + rp[2] * rp[2];
        let d3 = d2 * d2.sqrt();
        let dot = r_vec[0] * rho[0] + r_vec[1] * rho[1] + r_vec[2] * rho[2];
        let rho2 = rho[0] * rho[0] + rho[1] * rho[1] + rho[2] * rho[2];
        let s_a = (2.0 * dot + rho2) / r2;
        let alpha_a = 1.0 / (1.0 + s_a).sqrt();
        let coeff_rep =
            -(s_a * (1.0 + alpha_a + alpha_a * alpha_a)) / ((1.0 + s_a) * (1.0 + alpha_a));
        let inv_1ps32 = 1.0 / ((1.0 + s_a) * (1.0 + s_a).sqrt());
        for i in 0..3 {
            da_direct[i] += -(mu_t / 3.0) * (rp[i] / d3);
            da_repaired[i] += -(mu_t / (3.0 * r3)) * (coeff_rep * r_vec[i] + inv_1ps32 * rho[i]);
        }
    }
    let mut neg_w31_err = 0.0_f64;
    for i in 0..3 {
        da_direct[i] -= -mu_t * r_vec[i] / r3;
        neg_w31_err = neg_w31_err.max((da_direct[i] - da_repaired[i]).abs());
    }

    // s = 3 counterexample catching v0.4.0 Eq. (2.1) exponent misprint
    let s_chk = 3.0_f64;
    let a_chk = 0.5_f64;
    let lhs_chk = a_chk.powi(3) - 1.0;
    let rhs_rep = -s_chk * (1.0 + a_chk + a_chk * a_chk) / ((1.0 + s_chk) * (1.0 + a_chk));
    let rhs_bug =
        -s_chk * (1.0 + a_chk + a_chk * a_chk) / ((1.0 + s_chk).powf(1.5) * (1.0 + a_chk));

    let mut max_c4 = 0.0_f64;
    for &eps_c in &[1e-5_f64, 1e-3, 1e-2, 0.1, 0.25, 0.5] {
        let delta_c = 2.0 * eps_c * eps_c * (3.0 - eps_c * eps_c) / (1.0 - eps_c * eps_c).powi(2);
        let rem_c = delta_c - 6.0 * eps_c * eps_c;
        max_c4 = max_c4.max(rem_c / eps_c.powi(4));
    }

    // NEG-W32: 3D Eq. (2.2) MacCullagh positive-sign verification vs exact Eq. (2.1) at t = 1e-3
    let r_mag = r2.sqrt();
    let t_scale = 1.0e-3_f64;
    let mut q_mat = [[0.0_f64; 3]; 3];
    for rho in &rhos {
        for i in 0..3 {
            for j in 0..3 {
                q_mat[i][j] += rho[i] * rho[j];
            }
        }
    }
    let tr_q = q_mat[0][0] + q_mat[1][1] + q_mat[2][2];
    let rhat = [r_vec[0] / r_mag, r_vec[1] / r_mag, r_vec[2] / r_mag];
    let mut q_rhat = [0.0_f64; 3];
    for i in 0..3 {
        q_rhat[i] = q_mat[i][0] * rhat[0] + q_mat[i][1] * rhat[1] + q_mat[i][2] * rhat[2];
    }
    let rhat_q_rhat = rhat[0] * q_rhat[0] + rhat[1] * q_rhat[1] + rhat[2] * q_rhat[2];
    let mut da_quad_pos = [0.0_f64; 3];
    for i in 0..3 {
        da_quad_pos[i] = (3.0 * mu_t) / (2.0 * 3.0 * r_mag.powi(5))
            * ((tr_q - 5.0 * rhat_q_rhat) * r_vec[i] + 2.0 * r_mag * q_rhat[i]);
    }
    let mut da_exact_t = [0.0_f64; 3];
    for rho in &rhos {
        let dot = r_vec[0] * (t_scale * rho[0])
            + r_vec[1] * (t_scale * rho[1])
            + r_vec[2] * (t_scale * rho[2]);
        let rho2 = (t_scale * t_scale) * (rho[0] * rho[0] + rho[1] * rho[1] + rho[2] * rho[2]);
        let s_a = (2.0 * dot + rho2) / r2;
        let alpha_a = 1.0 / (1.0 + s_a).sqrt();
        let coeff_rep =
            -(s_a * (1.0 + alpha_a + alpha_a * alpha_a)) / ((1.0 + s_a) * (1.0 + alpha_a));
        let inv_1ps32 = 1.0 / ((1.0 + s_a) * (1.0 + s_a).sqrt());
        for i in 0..3 {
            da_exact_t[i] += -(mu_t / (3.0 * r3))
                * (coeff_rep * r_vec[i] + inv_1ps32 * (t_scale * rho[i]));
        }
    }
    let norm_quad = (da_quad_pos[0] * da_quad_pos[0]
        + da_quad_pos[1] * da_quad_pos[1]
        + da_quad_pos[2] * da_quad_pos[2])
        .sqrt();
    let mut err2_pos = 0.0_f64;
    let mut err2_neg = 0.0_f64;
    for i in 0..3 {
        let scaled = da_exact_t[i] / (t_scale * t_scale);
        err2_pos += (scaled - da_quad_pos[i]).powi(2);
        err2_neg += (scaled + da_quad_pos[i]).powi(2);
    }
    let neg_w32_relerr = err2_pos.sqrt() / norm_quad;
    let neg_w32_wrong_sign_relerr = err2_neg.sqrt() / norm_quad;

    let pass = (exact - (-3.320_286_896_6e-9)).abs() < 1e-18
        && (err_fact - 5.75e-8).abs() < 2e-9
        && (err_mean - 3.46e-7).abs() < 3e-9
        && (sweep[2] - 8.20e-3).abs() < 2e-5
        && (sweep[3] - 0.4803).abs() < 1e-3
        && sweep[4] == 1.0
        && neg_w31_err < 1e-15
        && (lhs_chk - rhs_rep).abs() < 1e-15
        && (lhs_chk - rhs_bug).abs() > 0.4
        && max_c4 <= 16.0 + 1e-12
        && neg_w32_relerr < 1.0e-3
        && neg_w32_wrong_sign_relerr > 1.99;

    D1Result {
        pass,
        exact_da_mps2: exact,
        neg_w31_3d_max_err: neg_w31_err,
        maccullagh_max_c4: max_c4,
    }
}

#[derive(Debug)]
pub struct D2Result {
    pub pass: bool,
    pub phys_g4n_deg: f64,
    pub min_d_g4n: f64,
    pub g1_ke_q95: f64,
    pub g1_max_num_err: f64,
}

pub fn gate_d2() -> D2Result {
    let rt2 = 2.0_f64.sqrt();
    let th = PI / 3.0;
    let p0 = wp030_chart(0.0, th, 0.0, rt2);
    let p1 = wp030_chart(-0.5 * th.cos() * 2.0 * PI, th, 2.0 * PI, rt2);
    let phys_paper_deg = p1[0].div(p0[0]).arg().to_degrees();

    let g0 = g4n_chart(0.0, th, 0.0, rt2);
    let g1 = g4n_chart(-0.5 * th.cos() * (-2.0 * PI), th, -2.0 * PI, rt2);
    let phys_g4n_deg = g1[0].div(g0[0]).arg().to_degrees();

    let mut min_d_paper = f64::INFINITY;
    let mut min_d_g4n = f64::INFINITY;
    for k in 0..3600 {
        let ang = 2.0 * PI * (k as f64) / 3600.0;
        let rp = wp030_chart(0.0, th, ang, rt2);
        let rg = g4n_chart(0.0, th, -ang, rt2);
        for &(i, j) in &[(0usize, 1usize), (1, 2), (0, 2)] {
            min_d_paper = min_d_paper.min(rp[i].sub(rp[j]).abs());
            min_d_g4n = min_d_g4n.min(rg[i].sub(rg[j]).abs());
        }
    }

    let r_chk = g4n_chart(0.37, 0.91, 1.23, rt2);
    let mut q_mass = C64::new(0.0, 0.0);
    let mut ixx = 0.0;
    let mut iyy = 0.0;
    let mut ixy = 0.0;
    for rk in &r_chk {
        q_mass = q_mass.add(rk.mul(*rk));
        ixx += rk.im * rk.im;
        iyy += rk.re * rk.re;
        ixy -= rk.re * rk.im;
    }
    let q_inertia = C64::new(ixx - iyy, 2.0 * ixy);
    let sign_sum_err = q_inertia.add(q_mass).abs();

    let mut max_g1_num_err = 0.0_f64;
    for &q in &[0.50_f64, 1.0 / rt2, 0.85, 0.95] {
        let b = PI - q.asin();
        let dt = 1e-6;
        let chi_dot = -2.0 / b.cos();
        let ra = g4n_chart(0.0, b, 0.3, rt2);
        let rb = g4n_chart(dt, b, 0.3 + chi_dot * dt, rt2);
        let mut sum_v2 = 0.0;
        for i in 0..3 {
            let v = rb[i].sub(ra[i]).scale(1.0 / dt);
            sum_v2 += v.re * v.re + v.im * v.im;
        }
        let ke_num = 0.5 * sum_v2;
        let ke_ex = (q * q) / (1.0 - q * q);
        max_g1_num_err = max_g1_num_err.max((ke_num - ke_ex).abs());
    }

    let g1_ke_q95 = 0.95 * 0.95 / (1.0 - 0.95 * 0.95);
    let pass = (phys_paper_deg - 90.0).abs() < 1e-12
        && (phys_g4n_deg + 90.0).abs() < 1e-12
        && min_d_paper < 1e-12
        && (min_d_g4n - (2.0 - 3.0_f64.sqrt()).sqrt()).abs() < 1e-6
        && sign_sum_err < 1e-14
        && max_g1_num_err < 1e-7;

    D2Result {
        pass,
        phys_g4n_deg,
        min_d_g4n,
        g1_ke_q95,
        g1_max_num_err: max_g1_num_err,
    }
}

#[derive(Debug)]
pub struct D3Result {
    pub pass: bool,
    pub k9_e_opt: f64,
    pub dv_yr_opt_20km_mps: f64,
    pub k8_e50_star: f64,
}

pub fn gate_d3() -> D3Result {
    let f_e = |e: f64| (3.0 * e + e.powi(3)) * (1.0 - e) / (1.0 + e).powi(3);
    let mut e_opt = 0.28_f64;
    for _ in 0..15 {
        let g = 3.0 - 12.0 * e_opt + 6.0 * e_opt.powi(2) - 4.0 * e_opt.powi(3) - e_opt.powi(4);
        let gp = -12.0 + 12.0 * e_opt - 12.0 * e_opt.powi(2) - 4.0 * e_opt.powi(3);
        e_opt -= g / gp;
    }
    let c3 = 2.0_f64.powf(-1.0 / 3.0);
    let e50 = (1.0 - c3) / (1.0 + c3);
    let f35_loss = ((1.0_f64 - 0.0275) / (1.0 + 0.0275)).powi(3);

    let pref_20km = T_YR * MU_E * L_REF * L_REF / (PI * R_P_SAFE.powi(4));
    let pref_100m = T_YR * MU_E * L_SMALL * L_SMALL / (PI * R_P_SAFE.powi(4));
    let dv_opt = pref_20km * f_e(e_opt);
    let dv_025 = pref_20km * f_e(0.25);
    let dv_040 = pref_20km * f_e(0.40);
    let dv_100m_mm = pref_100m * f_e(e_opt) * 1e3;

    let pass = (e_opt - 0.281_701_557_908_774_0).abs() < 1e-14
        && (dv_opt - 199.8882).abs() < 1e-3
        && (dv_025 - 198.5826).abs() < 1e-3
        && (dv_040 - 186.6844).abs() < 1e-3
        && (dv_100m_mm - 4.9972).abs() < 1e-3
        && (e50 - 0.115_013_331_951_115_8).abs() < 1e-14
        && (f35_loss - 0.847_858).abs() < 1e-5;

    D3Result {
        pass,
        k9_e_opt: e_opt,
        dv_yr_opt_20km_mps: dv_opt,
        k8_e50_star: e50,
    }
}

#[derive(Debug)]
pub struct R1Result {
    pub pass: bool,
    pub ecc_de_osc: f64,
    pub ecc_max_dj: f64,
    pub circ_de_tot: f64,
    pub landis_max_tumble_deg: f64,
}

pub fn gate_r1() -> R1Result {
    let mu = 1.0_f64;
    let span = 0.04_f64;
    let m_i = 1.0_f64;
    let m_tot = 3.0_f64;
    let r_j = 2.0_f64.sqrt() * span;

    let run_triad = |e0: f64| -> (f64, f64, f64, f64, f64) {
        let r0 = 1.0 - e0;
        let v0 = if e0 == 0.0 {
            let eq_rhos = g4n_chart(0.0, PI, PI, r_j);
            let mut ar = 0.0;
            for rk in &eq_rhos {
                let rx = r0 + rk.re;
                let ry = rk.im;
                ar += -mu * rx / (rx * rx + ry * ry).powf(1.5);
            }
            (-r0 * (ar / 3.0)).sqrt()
        } else {
            ((1.0 + e0) / (1.0 - e0)).sqrt()
        };
        let mut s = [r0, 0.0, 0.0, v0, 0.0];
        let steps_per_orb = 2000usize;
        let dt = 2.0 * PI / (steps_per_orb as f64);
        let e_init = 0.5 * m_tot * v0 * v0 - mu * m_tot / r0;
        let l_init = m_tot * r0 * v0;
        let p_init = (l_init / m_tot).powi(2) / mu;

        let forces_and_pot = |st: &[f64; 5]| -> (f64, f64, f64, f64) {
            let (x, y, vx, vy) = (st[0], st[1], st[2], st[3]);
            let r_mag = x.hypot(y);
            let theta_orb = y.atan2(x);
            let v_rad = (x * vx + y * vy) / r_mag;
            let q_signed = -0.85 * (8.0 * v_rad).tanh();
            let q_abs = q_signed.abs();
            let beta = PI - q_abs.max(1e-12).asin();
            let (th0, chi) = if q_signed >= 0.0 {
                (theta_orb, PI)
            } else {
                (theta_orb + 0.5 * PI, 0.0)
            };
            let rhos = g4n_chart(th0, beta, chi, r_j);
            let (mut ax, mut ay, mut tau_z, mut u_pot) = (0.0, 0.0, 0.0, 0.0);
            for rk in &rhos {
                let rx = x + rk.re;
                let ry = y + rk.im;
                let d2 = rx * rx + ry * ry;
                let d = d2.sqrt();
                let inv_d3 = 1.0 / (d2 * d);
                let fkx = -mu * m_i * rx * inv_d3;
                let fky = -mu * m_i * ry * inv_d3;
                ax += fkx / m_tot;
                ay += fky / m_tot;
                tau_z += rk.re * fky - rk.im * fkx;
                u_pot -= mu * m_i / d;
            }
            (ax, ay, tau_z, u_pot)
        };

        let deriv = |st: &[f64; 5]| -> [f64; 5] {
            let (ax, ay, tau_z, _) = forces_and_pot(st);
            [st[2], st[3], ax, ay, tau_z]
        };

        let (_, _, _, u_tot_0) = forces_and_pot(&s);
        let e_tot_0 = 0.5 * m_tot * v0 * v0 + u_tot_0;
        let (mut max_dl, mut max_dj, mut max_dp) = (0.0_f64, 0.0_f64, 0.0_f64);
        for _ in 0..(5 * steps_per_orb) {
            let k1 = deriv(&s);
            let mut s2 = [0.0; 5];
            for i in 0..5 {
                s2[i] = s[i] + 0.5 * dt * k1[i];
            }
            let k2 = deriv(&s2);
            let mut s3 = [0.0; 5];
            for i in 0..5 {
                s3[i] = s[i] + 0.5 * dt * k2[i];
            }
            let k3 = deriv(&s3);
            let mut s4 = [0.0; 5];
            for i in 0..5 {
                s4[i] = s[i] + dt * k3[i];
            }
            let k4 = deriv(&s4);
            for i in 0..5 {
                s[i] += (dt / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
            }
            let lv = m_tot * (s[0] * s[3] - s[1] * s[2]);
            let jv = lv + s[4];
            let pv = (lv / m_tot).powi(2) / mu;
            max_dl = max_dl.max((lv - l_init).abs());
            max_dj = max_dj.max((jv - l_init).abs());
            max_dp = max_dp.max((pv - p_init).abs());
        }
        let r_f = s[0].hypot(s[1]);
        let v2_f = s[2] * s[2] + s[3] * s[3];
        let e_osc = 0.5 * m_tot * v2_f - mu * m_tot / r_f;
        let (_, _, _, u_tot_f) = forces_and_pot(&s);
        let e_tot = 0.5 * m_tot * v2_f + u_tot_f;
        (e_osc - e_init, e_tot - e_tot_0, max_dl, max_dj, max_dp)
    };

    let (ecc_de_osc, ecc_de_tot, ecc_max_dl, ecc_max_dj, ecc_max_dp) = run_triad(0.20);
    let (_, circ_de_tot, _, circ_max_dj, _) = run_triad(0.0);

    // Landis 2-mass unassisted dumbbell control
    let e0 = 0.20_f64;
    let r0 = 1.0 - e0;
    let v0 = ((1.0 + e0) / (1.0 - e0)).sqrt();
    let mut sl = [r0, 0.0, 0.0, v0, 0.0, v0 / r0];
    let steps_per_orb = 2000usize;
    let dt = 2.0 * PI / (steps_per_orb as f64);
    let l_max = span;
    let l_min = 0.2 * span;
    let deriv_l = |st: &[f64; 6]| -> [f64; 6] {
        let (x, y, vx, vy, psi, psid) = (st[0], st[1], st[2], st[3], st[4], st[5]);
        let rm = x.hypot(y);
        let vr = (x * vx + y * vy) / rm;
        let th = (-8.0 * vr).tanh();
        let lv = 0.5 * (l_max + l_min) + 0.5 * (l_max - l_min) * th;
        let vt = (x * vy - y * vx) / rm;
        let vr_dot = (vt * vt) / rm - mu / (rm * rm);
        let ldot = -0.5 * (l_max - l_min) * 8.0 * (1.0 - th * th) * vr_dot;
        let (c, sn) = (psi.cos(), psi.sin());
        let (x1, y1) = (x + lv * c, y + lv * sn);
        let (x2, y2) = (x - lv * c, y - lv * sn);
        let d1 = x1.hypot(y1);
        let d2 = x2.hypot(y2);
        let (a1x, a1y) = (-mu * x1 / d1.powi(3), -mu * y1 / d1.powi(3));
        let (a2x, a2y) = (-mu * x2 / d2.powi(3), -mu * y2 / d2.powi(3));
        let (ax, ay) = (0.5 * (a1x + a2x), 0.5 * (a1y + a2y));
        let tau_over_i = ((a1y - a2y) * c - (a1x - a2x) * sn) / (2.0 * lv);
        let psidd = tau_over_i - 2.0 * (ldot / lv) * psid;
        [vx, vy, ax, ay, psid, psidd]
    };
    let mut max_rel_deg = 0.0_f64;
    for _ in 0..(5 * steps_per_orb) {
        let k1 = deriv_l(&sl);
        let mut s2 = [0.0; 6];
        for i in 0..6 {
            s2[i] = sl[i] + 0.5 * dt * k1[i];
        }
        let k2 = deriv_l(&s2);
        let mut s3 = [0.0; 6];
        for i in 0..6 {
            s3[i] = sl[i] + 0.5 * dt * k2[i];
        }
        let k3 = deriv_l(&s3);
        let mut s4 = [0.0; 6];
        for i in 0..6 {
            s4[i] = sl[i] + dt * k3[i];
        }
        let k4 = deriv_l(&s4);
        for i in 0..6 {
            sl[i] += (dt / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
        }
        let th_orb = sl[1].atan2(sl[0]);
        max_rel_deg = max_rel_deg.max((sl[4] - th_orb).to_degrees().abs());
    }

    let pass = ecc_de_osc > 0.025
        && ecc_max_dl < 1e-10
        && ecc_max_dj < 1e-10
        && ecc_max_dp < 1e-10
        && circ_de_tot.abs() < 1e-5
        && (ecc_de_tot / circ_de_tot.abs().max(1e-15)).abs() > 2000.0
        && circ_max_dj < 1e-10
        && max_rel_deg > 500.0;

    R1Result {
        pass,
        ecc_de_osc,
        ecc_max_dj,
        circ_de_tot,
        landis_max_tumble_deg: max_rel_deg,
    }
}

#[derive(Debug)]
pub struct R2Result {
    pub pass: bool,
    pub l0_i_end_deg: f64,
    pub l04_i_end_deg: f64,
    pub subtracted_di_shape_mdeg: f64,
    pub l04_max_djz: f64,
}

pub fn gate_r2() -> R2Result {
    let rx = [[1_i32, 0, 0], [0, 0, -1], [0, 1, 0]];
    let rz = [[0_i32, 1, 0], [-1, 0, 0], [0, 0, 1]];
    let mut rtot = [[0_i32; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            for k in 0..3 {
                rtot[i][j] += rx[i][k] * rz[k][j];
            }
        }
    }
    let v_true = [1_i32, 1, -1];
    let v_fig1 = [-1_i32, 1, -1];
    let mut img_true = [0_i32; 3];
    let mut img_fig1 = [0_i32; 3];
    for i in 0..3 {
        for j in 0..3 {
            img_true[i] += rtot[i][j] * v_true[j];
            img_fig1[i] += rtot[i][j] * v_fig1[j];
        }
    }

    let accel_j2 = |x: f64, y: f64, z: f64, k_j2: f64| -> [f64; 3] {
        let r2 = x * x + y * y + z * z;
        let r = r2.sqrt();
        let r3 = r2 * r;
        let f0 = -1.0 / r3;
        let c = -1.5 * k_j2 / (r2 * r3);
        let zz = (z * z) / r2;
        [
            (f0 + c * (1.0 - 5.0 * zz)) * x,
            (f0 + c * (1.0 - 5.0 * zz)) * y,
            (f0 + c * (3.0 - 5.0 * zz)) * z,
        ]
    };

    let run_3d = |k_j2: f64, span: f64| -> (f64, f64, f64) {
        let i0 = 45.0_f64.to_radians();
        let v0 = (1.0 + 1.5 * k_j2).sqrt();
        let mut s = [1.0, 0.0, 0.0, 0.0, v0 * i0.cos(), v0 * i0.sin(), 0.0];
        let steps_per_orb = 2000usize;
        let dt = 2.0 * PI / (steps_per_orb as f64);
        let m_tot = 3.0_f64;

        let lvec = |st: &[f64; 7]| -> [f64; 3] {
            [
                m_tot * (st[1] * st[5] - st[2] * st[4]),
                m_tot * (st[2] * st[3] - st[0] * st[5]),
                m_tot * (st[0] * st[4] - st[1] * st[3]),
            ]
        };

        let deriv = |st: &[f64; 7]| -> [f64; 7] {
            let (x, y, z, vx, vy, vz) = (st[0], st[1], st[2], st[3], st[4], st[5]);
            if span == 0.0 {
                let a = accel_j2(x, y, z, k_j2);
                return [vx, vy, vz, a[0], a[1], a[2], 0.0];
            }
            let r_mag = (x * x + y * y + z * z).sqrt();
            let ur = [x / r_mag, y / r_mag, z / r_mag];
            let hx = y * vz - z * vy;
            let hy = z * vx - x * vz;
            let hz = x * vy - y * vx;
            let hm = (hx * hx + hy * hy + hz * hz).sqrt();
            let uh = [hx / hm, hy / hm, hz / hm];
            let sgn = if z >= 0.0 { 1.0 } else { -1.0 };
            let c45 = 0.5_f64.sqrt();
            let d = [
                span * c45 * (ur[0] + sgn * uh[0]),
                span * c45 * (ur[1] + sgn * uh[1]),
                span * c45 * (ur[2] + sgn * uh[2]),
            ];
            let a0 = accel_j2(x, y, z, k_j2);
            let ap = accel_j2(x + d[0], y + d[1], z + d[2], k_j2);
            let am = accel_j2(x - d[0], y - d[1], z - d[2], k_j2);
            let tau_z = (d[0] * ap[1] - d[1] * ap[0]) + (-d[0] * am[1] + d[1] * am[0]);
            [
                vx,
                vy,
                vz,
                (a0[0] + ap[0] + am[0]) / 3.0,
                (a0[1] + ap[1] + am[1]) / 3.0,
                (a0[2] + ap[2] + am[2]) / 3.0,
                tau_z,
            ]
        };

        let l0 = lvec(&s);
        let (mut max_djz, mut max_djp) = (0.0_f64, 0.0_f64);
        for _ in 0..(5 * steps_per_orb) {
            let k1 = deriv(&s);
            let mut s2 = [0.0; 7];
            for i in 0..7 {
                s2[i] = s[i] + 0.5 * dt * k1[i];
            }
            let k2 = deriv(&s2);
            let mut s3 = [0.0; 7];
            for i in 0..7 {
                s3[i] = s[i] + 0.5 * dt * k2[i];
            }
            let k3 = deriv(&s3);
            let mut s4 = [0.0; 7];
            for i in 0..7 {
                s4[i] = s[i] + dt * k3[i];
            }
            let k4 = deriv(&s4);
            for i in 0..7 {
                s[i] += (dt / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
            }
            let lv = lvec(&s);
            max_djz = max_djz.max(((lv[2] + s[6]) - l0[2]).abs());
            max_djp = max_djp.max((lv[0] - l0[0]).hypot(lv[1] - l0[1]));
        }
        let lv = lvec(&s);
        let ln = (lv[0] * lv[0] + lv[1] * lv[1] + lv[2] * lv[2]).sqrt();
        let i_end = (lv[2] / ln).acos().to_degrees();
        (max_djz, max_djp, i_end)
    };

    let (_, sph_djp, _) = run_3d(0.0, 0.0);
    let (l0_djz, l0_djp, l0_i_end) = run_3d(0.05, 0.0);
    let (l04_djz, _, l04_i_end) = run_3d(0.05, 0.04);
    let earth_j2_scale = J2_E * (R_E / (R_P_SAFE / 0.75)).powi(2);

    let pass = img_true == v_true
        && img_fig1 != v_fig1
        && sph_djp < 1e-11
        && l0_djz < 1e-11
        && l04_djz < 1e-11
        && l0_djp > 3.08
        && (earth_j2_scale - 5.087_565e-4).abs() < 1e-8;

    R2Result {
        pass,
        l0_i_end_deg: l0_i_end,
        l04_i_end_deg: l04_i_end,
        subtracted_di_shape_mdeg: (l04_i_end - l0_i_end) * 1e3,
        l04_max_djz: l04_djz,
    }
}

#[derive(Debug)]
pub struct D4Result {
    pub pass: bool,
    pub ratio_floor: f64,
    pub e_g4_min: f64,
    pub universal_all_orbit_floor: f64,
    pub m_hw_mech_canon_kg: f64,
}

pub fn gate_d4() -> D4Result {
    let ecc = 0.25_f64;
    let a_orb = R_P_SAFE / (1.0 - ecc);
    let p_slr = R_P_SAFE * (1.0 + ecc);
    let t_orb = 2.0 * PI * (a_orb.powi(3) / MU_E).sqrt();
    let om_max = (MU_E * p_slr).sqrt() / (R_P_SAFE * R_P_SAFE);
    let w_spin = 2.0 * om_max;
    let m_tip = M_CRAFT / 3.0;
    let loss_elec = 1.0 / ETA_ACT - ETA_REG;
    let loss_mech = 1.0 - ETA_MECH_RT;

    let i0_canon = (2.0 / 3.0) * M_CRAFT * L_REF * L_REF;
    let r_eq_canon = (2.0 / 3.0_f64).sqrt() * L_REF;
    let i0_3arm = M_CRAFT * L_REF * L_REF;

    let p_orb_canon = 3.0 * MU_E * i0_canon * (3.0 * ecc + ecc.powi(3)) / (p_slr.powi(3) * t_orb);
    let p_orb_3arm = 3.0 * MU_E * i0_3arm * (3.0 * ecc + ecc.powi(3)) / (p_slr.powi(3) * t_orb);
    let ratio_floor = (loss_elec * i0_canon * w_spin.powi(3) / PI) / p_orb_canon;

    let c0_exact = 37_000.0 * 15.0_f64.sqrt() / 14_553.0;
    let q50_exact = 296_000.0 * 5.0_f64.sqrt() / 43_659.0;
    let mech_bypass_exact = 740.0 / 33.0;
    let mut e_g4_min = 0.18_f64;
    for _ in 0..15 {
        let qg = 2.0 * e_g4_min.powi(3) - 3.0 * e_g4_min.powi(2) + 6.0 * e_g4_min - 1.0;
        let qgp = 6.0 * e_g4_min.powi(2) - 6.0 * e_g4_min + 6.0;
        e_g4_min -= qg / qgp;
    }
    let h_g4_min = (1.0 + e_g4_min).powf(4.5)
        / ((3.0 * e_g4_min + e_g4_min.powi(3)) * (1.0 - e_g4_min).powf(1.5));
    let universal_all_orbit_floor = (2.0 * 8.0 * (37.0 / 110.0) / 3.0) * h_g4_min;

    let t_pk_canon_exact = m_tip * r_eq_canon * (2.0 * MU_E / R_P_SAFE.powi(3) + w_spin * w_spin);
    let t_pk_3arm_exact = m_tip * L_REF * (2.0 * MU_E / R_P_SAFE.powi(3) + w_spin * w_spin);
    let t_pk_wp031_printed = m_tip * L_REF * (3.0 * MU_E / R_P_SAFE.powi(3) + w_spin * w_spin);

    let lam_canon = RHO_ZYLON * (w_spin * r_eq_canon).powi(2) / (2.0 * SIGMA_ALLOW);
    let taper_canon = (lam_canon.exp() - 1.0) / lam_canon;
    let a_wire_canon = t_pk_canon_exact / SIGMA_ALLOW;
    let m_zylon_canon = RHO_ZYLON * a_wire_canon * (4.0 * r_eq_canon) * taper_canon;
    let m_hw_mech_canon = m_zylon_canon + 18.0 + 12.0 + 10.0 + 1.5;
    let strain_allow_pct = (SIGMA_ALLOW / E_ZYLON) * 100.0;

    let dv_5yr = 5.0 * (T_YR * MU_E * L_REF * L_REF / (PI * R_P_SAFE.powi(4)))
        * ((3.0 * ecc + ecc.powi(3)) * (1.0 - ecc) / (1.0 + ecc).powi(3));
    let ve = 1_600.0 * G0;
    let m_hall_wet = 30.0 + 1.15 * M_CRAFT * (1.0 - (-dv_5yr / ve).exp());
    let m_hall_dry = 30.0 + 1.15 * M_CRAFT * ((dv_5yr / ve).exp() - 1.0);

    let p_circ_50_canon = (0.5 / (PI * 0.75_f64.powf(1.5))) * i0_canon * w_spin.powi(3);
    let p_heat_50_canon = loss_elec * p_circ_50_canon;
    let p_heat_50_3arm = 1.5 * p_heat_50_canon;

    let pass = (p_orb_canon - 41.1877).abs() < 1e-3
        && (p_orb_3arm - 61.7815).abs() < 1e-3
        && (ratio_floor - c0_exact).abs() < 1e-13
        && (ratio_floor / 0.75_f64.powf(1.5) - q50_exact).abs() < 1e-13
        && (loss_elec / loss_mech - mech_bypass_exact).abs() < 1e-12
        && (e_g4_min - 0.181_082_873_627_752_1).abs() < 1e-14
        && universal_all_orbit_floor > 9.32
        && (p_heat_50_canon - 312.17).abs() < 0.1
        && (p_heat_50_3arm - 468.25).abs() < 0.1
        && (t_pk_3arm_exact - 54.74).abs() < 0.02
        && (t_pk_wp031_printed - 62.56).abs() < 0.02
        && (strain_allow_pct - 0.4296).abs() < 1e-3
        && (m_hall_wet - 100.52).abs() < 0.02
        && (m_hall_dry - 105.12).abs() < 0.02;

    D4Result {
        pass,
        ratio_floor,
        e_g4_min,
        universal_all_orbit_floor,
        m_hw_mech_canon_kg: m_hw_mech_canon,
    }
}

#[derive(Debug)]
pub struct P1Result {
    pub pass: bool,
    pub trials: usize,
    pub passed: usize,
    pub final_digest: u64,
    pub order_invariant_replay: bool,
    pub seam_xor: u64,
    pub seam_fnv: u64,
}

pub fn gate_p1() -> P1Result {
    let mut rng = SplitMix64::new(SEED_PIECE1);
    let n_trials = 1_600usize;
    let e_star = 0.281_701_557_908_774_0_f64;
    let f_peak = (3.0 * e_star + e_star.powi(3)) * (1.0 - e_star) / (1.0 + e_star).powi(3);
    let g4_coeff = 2.0 * 8.0 * (37.0 / 110.0) / 3.0;
    let inv_2p53 = 1.0 / ((1_u64 << 53) as f64);

    let mut ok_count = 0usize;
    let mut seam_xor = 0_u64;
    let mut seam_fnv = FNV_OFFSET;
    let mut raw: Vec<(u64, u64, u64, u64)> = Vec::with_capacity(n_trials);

    for idx in 0..n_trials {
        let u1 = rng.next_u64();
        let u2 = rng.next_u64();
        let e = 0.01 + 0.88 * (((u1 >> 11) as f64) * inv_2p53);
        let q = 0.05 + 0.85 * (((u2 >> 11) as f64) * inv_2p53);
        let f_val = (3.0 * e + e.powi(3)) * (1.0 - e) / (1.0 + e).powi(3);
        let slack_def = (1.0 - e).powf(-3.0) - 1.0;
        let rmax = (2.0 * (1.0 + q) / 3.0).sqrt();
        let h_g4 = (1.0 + e).powf(4.5) / ((3.0 * e + e.powi(3)) * (1.0 - e).powf(1.5));
        let g4_ratio = g4_coeff * h_g4 / (1.0 - q * q).powf(1.5);
        let k4_ok = if q <= 0.5 {
            let rem_k4 = (q * q) / (1.0 - q * q) - (q * q);
            rem_k4 >= 0.0 && rem_k4 <= (4.0 / 3.0) * q.powi(4) + 1e-15
        } else {
            true
        };
        let trial_ok = f_val <= f_peak + 1e-15
            && slack_def > 0.0
            && ((q <= 0.5) == (rmax <= 1.0 + 1e-15))
            && g4_ratio > 9.32
            && k4_ok;
        if trial_ok {
            ok_count += 1;
        }
        let pass_bit = if trial_ok { 1_u64 } else { 0_u64 };
        let tag = mix64_tag(idx as u64, u1 ^ u2 ^ (pass_bit << 63));
        seam_xor ^= tag;
        seam_fnv = fnv1a64_u64(seam_fnv, tag);
        raw.push((idx as u64, u1, u2, pass_bit));
    }

    let final_u64 = rng.next_u64();
    seam_xor ^= final_u64;
    seam_fnv = fnv1a64_u64(seam_fnv, final_u64);

    let mut rev_xor = 0_u64;
    for &(idx, u1, u2, pass_bit) in raw.iter().rev() {
        rev_xor ^= mix64_tag(idx, u1 ^ u2 ^ (pass_bit << 63));
    }
    rev_xor ^= final_u64;
    let order_inv = rev_xor == seam_xor;

    let pass = ok_count == n_trials
        && order_inv
        && final_u64 == EXPECTED_FINAL_DIGEST
        && seam_xor == EXPECTED_SEAM_XOR
        && seam_fnv == EXPECTED_SEAM_FNV;

    P1Result {
        pass,
        trials: n_trials,
        passed: ok_count,
        final_digest: final_u64,
        order_invariant_replay: order_inv,
        seam_xor,
        seam_fnv,
    }
}

#[derive(Debug)]
pub struct D5Result {
    pub pass: bool,
    pub fr_kepler_max_de: f64,
    pub fr_kepler_max_dlz: f64,
    pub fp32_naive_wipeouts: usize,
    pub fp32_max_naive_relerr: f64,
    pub fp32_max_factored_relerr: f64,
    pub r1_rk4_coarse_err: f64,
    pub r1_fr_coarse_err: f64,
    pub r1_fr_degradation: f64,
    pub thm42_dr_scale_ratio: f64,
    pub thm42_relerr_halving_ratio: f64,
}

pub fn gate_d5() -> D5Result {
    let cbrt2 = 2.0_f64.cbrt();
    let th_fr = 1.0 / (2.0 - cbrt2);
    let c_fr = [0.5 * th_fr, 0.5 * (1.0 - th_fr), 0.5 * (1.0 - th_fr), 0.5 * th_fr];
    let d_fr = [th_fr, 1.0 - 2.0 * th_fr, th_fr, 0.0];

    // 1. Forest-Ruth 4th-order symplectic on free Kepler (q = 0)
    let e0 = 0.20_f64;
    let mu = 1.0_f64;
    let (mut x, mut y) = (1.0 - e0, 0.0_f64);
    let (mut vx, mut vy) = (0.0_f64, ((1.0 + e0) / (1.0 - e0)).sqrt());
    let e_init = 0.5 * (vx * vx + vy * vy) - mu / x.hypot(y);
    let lz_init = x * vy - y * vx;
    let steps_orb = 2000usize;
    let dt = 2.0 * PI / (steps_orb as f64);
    let (mut fr_max_de, mut fr_max_dlz) = (0.0_f64, 0.0_f64);
    for _ in 0..(5 * steps_orb) {
        for j in 0..4 {
            x += c_fr[j] * dt * vx;
            y += c_fr[j] * dt * vy;
            if d_fr[j] != 0.0 {
                let r2 = x * x + y * y;
                let inv3 = 1.0 / (r2 * r2.sqrt());
                vx += d_fr[j] * dt * (-mu * x * inv3);
                vy += d_fr[j] * dt * (-mu * y * inv3);
            }
        }
        let ev = 0.5 * (vx * vx + vy * vy) - mu / x.hypot(y);
        let lv = x * vy - y * vx;
        fr_max_de = fr_max_de.max((ev - e_init).abs());
        fr_max_dlz = fr_max_dlz.max((lv - lz_init).abs());
    }
    let fr_end_de = ((0.5 * (vx * vx + vy * vy) - mu / x.hypot(y)) - e_init).abs();
    let fr_kepler_ok = fr_max_de < 1e-8 && fr_end_de < 1e-11 && fr_max_dlz < 1e-12;

    // 2. 1,024-triad native f32 naive subtraction vs 2nd-order factored multiplicative kernel
    let beta_q50 = 0.5_f64.asin();
    let c_b50 = (0.5 * beta_q50).cos();
    let s_b50 = (0.5 * beta_q50).sin();
    let rt2 = 2.0_f64.sqrt();
    let rt6 = 6.0_f64.sqrt();
    let mut fp32_wipeouts = 0usize;
    let mut fp32_max_naive = 0.0_f64;
    let mut fp32_max_fact = 0.0_f64;
    for k in 0..1024usize {
        let eps = 10.0_f64.powf(-5.0 + 4.0 * (k as f64) / 1023.0);
        let th = 2.0 * PI * (k as f64) / 1024.0;
        let (z1x, z1y) = (rt2 * c_b50 * th.cos(), rt2 * c_b50 * th.sin());
        let (z2x, z2y) = (rt2 * s_b50 * (-th).cos(), rt2 * s_b50 * (-th).sin());
        let (c1x, c1y) = (z1x / rt2, z1y / rt2);
        let (c2x, c2y) = (z2x / rt6, z2y / rt6);
        let rhos = [
            (eps * (c1x + c2x), eps * (c1y + c2y)),
            (eps * (-c1x + c2x), eps * (-c1y + c2y)),
            (eps * (-2.0 * c2x), eps * (-2.0 * c2y)),
        ];
        let (mut ex, mut ey) = (0.0_f64, 0.0_f64);
        for &(rx0, ry0) in &rhos {
            let s64 = 2.0 * rx0 + (rx0 * rx0 + ry0 * ry0);
            let al64 = 1.0 / (1.0 + s64).sqrt();
            let g64 = s64 * (1.0 + al64 + al64 * al64) / ((1.0 + s64) * (1.0 + al64));
            let inv3 = (1.0 + s64).powf(-1.5);
            ex += -(-g64 + inv3 * rx0) / 3.0;
            ey += -(inv3 * ry0) / 3.0;
        }
        let en = ex.hypot(ey);

        // Native f32 naive subtraction
        let (mut nx, mut ny) = (0.0_f32, 0.0_f32);
        for &(rx0, ry0) in &rhos {
            let rx = 1.0_f32 + (rx0 as f32);
            let ry = ry0 as f32;
            let r2 = rx * rx + ry * ry;
            let inv_r = 1.0_f32 / r2.sqrt();
            let inv_r3 = inv_r * inv_r * inv_r;
            nx -= rx * inv_r3;
            ny -= ry * inv_r3;
        }
        nx = nx / 3.0_f32 - (-1.0_f32);
        ny /= 3.0_f32;

        // Native f32 2nd-order factored multiplicative kernel
        let (mut fx, mut fy) = (0.0_f32, 0.0_f32);
        for &(rx0, ry0) in &rhos {
            let rx = rx0 as f32;
            let ry = ry0 as f32;
            let v = rx * rx + ry * ry;
            let s = 2.0_f32 * rx + v;
            let one_s = 1.0_f32 + s;
            let al = 1.0_f32 / one_s.sqrt();
            let one_a = 1.0_f32 + al;
            let denom = one_s * one_a;
            let g = s * (1.0_f32 + al + al * al) / denom;
            let num2 = (2.0_f32 * al + 1.0_f32) + 3.0_f32 * one_s * one_a * one_a;
            let g_rem = -(s * s * num2) / (2.0_f32 * denom * denom);
            fx += (1.5_f32 * v + g_rem) + g * rx;
            fy += g * ry;
        }
        fx /= 3.0_f32;
        fy /= 3.0_f32;

        let rn = ((nx as f64) - ex).hypot((ny as f64) - ey) / en;
        let rf = ((fx as f64) - ex).hypot((fy as f64) - ey) / en;
        if rn >= 0.5 {
            fp32_wipeouts += 1;
        }
        fp32_max_naive = fp32_max_naive.max(rn);
        fp32_max_fact = fp32_max_fact.max(rf);
    }
    let fp32_ok = fp32_wipeouts >= 250 && fp32_max_naive > 10.0 && fp32_max_fact < 5e-4;

    // 3. Separable Forest-Ruth vs non-autonomous RK4 on active R1 shape pumping
    let r_j_r1 = rt2 * 0.04;
    let r1_accel = |px: f64, py: f64, pvx: f64, pvy: f64| -> (f64, f64) {
        let rm = px.hypot(py);
        let th_orb = py.atan2(px);
        let v_rad = (px * pvx + py * pvy) / rm;
        let q_signed = -0.85 * (8.0 * v_rad).tanh();
        let beta = PI - q_signed.abs().max(1e-12).asin();
        let (th0, chi) = if q_signed >= 0.0 {
            (th_orb, PI)
        } else {
            (th_orb + 0.5 * PI, 0.0)
        };
        let rhos = g4n_chart(th0, beta, chi, r_j_r1);
        let (mut ax, mut ay) = (0.0_f64, 0.0_f64);
        for rk in &rhos {
            let rx = px + rk.re;
            let ry = py + rk.im;
            let d2 = rx * rx + ry * ry;
            let inv3 = 1.0 / (d2 * d2.sqrt());
            ax += -mu * rx * inv3 / 3.0;
            ay += -mu * ry * inv3 / 3.0;
        }
        (ax, ay)
    };
    let run_r1_de = |use_fr: bool, steps_per_orb: usize| -> f64 {
        let (mut hx, mut hy) = (1.0 - e0, 0.0_f64);
        let (mut hvx, mut hvy) = (0.0_f64, ((1.0 + e0) / (1.0 - e0)).sqrt());
        let hdt = 2.0 * PI / (steps_per_orb as f64);
        for _ in 0..(5 * steps_per_orb) {
            if use_fr {
                for j in 0..4 {
                    hx += c_fr[j] * hdt * hvx;
                    hy += c_fr[j] * hdt * hvy;
                    if d_fr[j] != 0.0 {
                        let (ax, ay) = r1_accel(hx, hy, hvx, hvy);
                        hvx += d_fr[j] * hdt * ax;
                        hvy += d_fr[j] * hdt * ay;
                    }
                }
            } else {
                let (ax1, ay1) = r1_accel(hx, hy, hvx, hvy);
                let (vx2, vy2) = (hvx + 0.5 * hdt * ax1, hvy + 0.5 * hdt * ay1);
                let (ax2, ay2) = r1_accel(hx + 0.5 * hdt * hvx, hy + 0.5 * hdt * hvy, vx2, vy2);
                let (vx3, vy3) = (hvx + 0.5 * hdt * ax2, hvy + 0.5 * hdt * ay2);
                let (ax3, ay3) = r1_accel(hx + 0.5 * hdt * vx2, hy + 0.5 * hdt * vy2, vx3, vy3);
                let (vx4, vy4) = (hvx + hdt * ax3, hvy + hdt * ay3);
                let (ax4, ay4) = r1_accel(hx + hdt * vx3, hy + hdt * vy3, vx4, vy4);
                hx += (hdt / 6.0) * (hvx + 2.0 * vx2 + 2.0 * vx3 + vx4);
                hy += (hdt / 6.0) * (hvy + 2.0 * vy2 + 2.0 * vy3 + vy4);
                hvx += (hdt / 6.0) * (ax1 + 2.0 * ax2 + 2.0 * ax3 + ax4);
                hvy += (hdt / 6.0) * (ay1 + 2.0 * ay2 + 2.0 * ay3 + ay4);
            }
        }
        (0.5 * (hvx * hvx + hvy * hvy) - mu / hx.hypot(hy) - e_init) * 3.0
    };
    let de_rk4_ref = run_r1_de(false, 2000);
    let r1_rk4_coarse_err = (run_r1_de(false, 400) - de_rk4_ref).abs();
    let r1_fr_coarse_err = (run_r1_de(true, 400) - de_rk4_ref).abs();
    let r1_fr_degradation = r1_fr_coarse_err / r1_rk4_coarse_err.max(1e-15);
    let split_ok = r1_rk4_coarse_err < 1e-6 && r1_fr_coarse_err > 5e-5 && r1_fr_degradation > 1000.0;

    // 4. Empirical Theorem 4.2 perturbed-orbit positive-gain & O(delta_p^2)/O(delta_p^3) scaling
    let run_thm42 = |l_val: f64| -> (f64, f64, f64, f64) {
        let ec = 0.25_f64;
        let q0 = 0.50_f64;
        let r_p = 1.0 - ec;
        let r_j_l = rt2 * l_val;
        let mut st = [r_p, 0.0, 0.0, ((1.0 + ec) / (1.0 - ec)).sqrt(), r_p, 0.0, 0.0, ((1.0 + ec) / (1.0 - ec)).sqrt()];
        let e_start = 0.5 * (st[2] * st[2] + st[3] * st[3]) - mu / st[0].hypot(st[1]);
        let n_steps = 2000usize;
        let h = 2.0 * PI / (n_steps as f64);
        let rhs = |s: &[f64; 8]| -> [f64; 8] {
            let r2_0 = s[0] * s[0] + s[1] * s[1];
            let inv3_0 = 1.0 / (r2_0 * r2_0.sqrt());
            let (a0x, a0y) = (-mu * s[0] * inv3_0, -mu * s[1] * inv3_0);
            let nu0 = s[1].atan2(s[0]);
            let q_signed = -q0 * nu0.sin();
            let beta = PI - q_signed.abs().max(1e-12).asin();
            let (th0, chi) = if q_signed >= 0.0 { (nu0, PI) } else { (nu0 + 0.5 * PI, 0.0) };
            let rhos = g4n_chart(th0, beta, chi, r_j_l);
            let (mut a1x, mut a1y) = (0.0_f64, 0.0_f64);
            for rk in &rhos {
                let px = s[4] + rk.re;
                let py = s[5] + rk.im;
                let d2 = px * px + py * py;
                let inv3 = 1.0 / (d2 * d2.sqrt());
                a1x += -mu * px * inv3 / 3.0;
                a1y += -mu * py * inv3 / 3.0;
            }
            [s[2], s[3], a0x, a0y, s[6], s[7], a1x, a1y]
        };
        let mut max_dr = 0.0_f64;
        for _ in 0..n_steps {
            let k1 = rhs(&st);
            let mut s2 = [0.0; 8];
            for i in 0..8 { s2[i] = st[i] + 0.5 * h * k1[i]; }
            let k2 = rhs(&s2);
            let mut s3 = [0.0; 8];
            for i in 0..8 { s3[i] = st[i] + 0.5 * h * k2[i]; }
            let k3 = rhs(&s3);
            let mut s4 = [0.0; 8];
            for i in 0..8 { s4[i] = st[i] + h * k3[i]; }
            let k4 = rhs(&s4);
            for i in 0..8 {
                st[i] += (h / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
            }
            max_dr = max_dr.max((st[4] - st[0]).hypot(st[5] - st[1]));
        }
        let e_end = 0.5 * (st[6] * st[6] + st[7] * st[7]) - mu / st[4].hypot(st[5]);
        let de_act = e_end - e_start;
        let kappa_sm = 3.0 * PI * q0 * ec * (4.0 + ec * ec) / (16.0 * (1.0 + ec).powi(3));
        let delta_p = rt2 * l_val / r_p;
        let de_pred = kappa_sm * delta_p * delta_p * (mu / r_p);
        (de_act, de_pred, -0.5 / e_end, max_dr)
    };
    let (da1, dp1, a1, dr1) = run_thm42(0.01);
    let (da2, dp2, a2, dr2) = run_thm42(0.005);
    let rel1 = (da1 - dp1).abs() / dp1;
    let rel2 = (da2 - dp2).abs() / dp2;
    let dr_ratio = dr1 / dr2;
    let rel_ratio = rel1 / rel2;
    let thm42_ok = da1 >= 0.5 * dp1
        && dp1 > 0.0
        && da2 >= 0.5 * dp2
        && dp2 > 0.0
        && a1 > 1.0
        && a2 > 1.0
        && (3.8..=4.2).contains(&dr_ratio)
        && (1.9..=2.2).contains(&rel_ratio);

    D5Result {
        pass: fr_kepler_ok && fp32_ok && split_ok && thm42_ok,
        fr_kepler_max_de: fr_max_de,
        fr_kepler_max_dlz: fr_max_dlz,
        fp32_naive_wipeouts: fp32_wipeouts,
        fp32_max_naive_relerr: fp32_max_naive,
        fp32_max_factored_relerr: fp32_max_fact,
        r1_rk4_coarse_err,
        r1_fr_coarse_err,
        r1_fr_degradation,
        thm42_dr_scale_ratio: dr_ratio,
        thm42_relerr_halving_ratio: rel_ratio,
    }
}
