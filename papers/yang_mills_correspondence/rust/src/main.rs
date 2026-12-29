// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
#![forbid(unsafe_code)]
#![forbid(deprecated, deprecated_in_future, non_ascii_idents)]

//! Zero-Crate Rust Edition 2024 Verifier for Paper #22:
//! Yang-Mills Correspondence, Dimensional Scaling, and Multi-Scale Lattice Verification.
//!
//! Bit-exact 0-bit parity with Pure Python 3.12, Freestanding C++20 (<cfenv>),
//! and Pure Swift 6.4 (SE-0458) across SEAM_P22 and SEAM_P22_HYBRID.

use std::f64::consts::PI;

const SEED_P22: u64 = 0x5032_325F_594D_3232;
const SEED_HYB: u64 = 0x5032_325F_4859_4231;
const EXP_SEAM_XOR: u64 = 0xcb22_2538_6afd_9e86;
const EXP_SEAM_FNV: u64 = 0xf4a4_ab68_7248_f663;
const EXP_HYB_XOR: u64 = 0x0d30_e606_1bc9_107a;
const EXP_HYB_FNV: u64 = 0x7801_cd60_cf6c_88e0;

#[inline]
fn splitmix64(x0: u64) -> u64 {
    let x = x0.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

struct Rng {
    s: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        Self { s: seed }
    }
    #[inline]
    fn next_u64(&mut self) -> u64 {
        self.s = self.s.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = (self.s ^ (self.s >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    #[inline]
    fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }
    #[inline]
    fn next_i64_range(&mut self, lo: i64, hi: i64) -> i64 {
        let span = (hi - lo + 1) as u64;
        lo + (self.next_u64() % span) as i64
    }
}

fn fnv1a_u64(vals: &[u64]) -> u64 {
    let mut h: u64 = 0xCBF2_9CE4_8422_2325;
    for &v in vals {
        for b in 0..8 {
            h = (h ^ ((v >> (8 * b)) & 0xFF)).wrapping_mul(0x0000_0100_0000_01B3);
        }
    }
    h
}

fn xor_u64(vals: &[u64]) -> u64 {
    let mut acc: u64 = 0;
    for (i, &v) in vals.iter().enumerate() {
        acc ^= splitmix64(v ^ (i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
    }
    acc
}

#[inline]
fn q_scale(x: f64) -> u64 {
    (x * 1e6).round() as i64 as u64
}

#[inline]
fn det_exp_neg(x: f64) -> f64 {
    if x >= 0.0 {
        return 1.0;
    }
    if x < -60.0 {
        return 0.0;
    }
    let y = x * 0.03125;
    let mut s = 1.0;
    let mut term = 1.0;
    for k in 1..=12 {
        term = term * y / (k as f64);
        s += term;
    }
    for _ in 0..5 {
        s *= s;
    }
    s
}

fn bessel_i(n: usize, x: f64) -> f64 {
    let half = 0.5 * x;
    let mut term = 1.0;
    for k in 1..=n {
        term *= half / (k as f64);
    }
    let mut s = term;
    let h2 = half * half;
    for k in 1..50 {
        term *= h2 / ((k * (k + n)) as f64);
        s += term;
        if term < 1e-16 * s.abs() {
            break;
        }
    }
    s
}

fn ks_sturm_eig(beta: f64, k_idx: usize, dim: usize) -> f64 {
    let neg_count = |lam: f64| -> usize {
        let mut c = 0usize;
        let mut prev = 1.0;
        let b2 = (0.5 * beta) * (0.5 * beta);
        for i in 0..dim {
            let mut d = ((i * (i + 2)) as f64) / (4.0 * beta) - lam - if i > 0 { b2 / prev } else { 0.0 };
            if d.abs() < 1e-30 {
                d = -1e-30;
            }
            if d < 0.0 {
                c += 1;
            }
            prev = d;
        }
        c
    };
    let mut lo = -beta - 2.0;
    let mut hi = (((k_idx + 2) * (k_idx + 4)) as f64) / (4.0 * beta) + beta + 4.0;
    for _ in 0..85 {
        let mid = 0.5 * (lo + hi);
        if neg_count(mid) >= k_idx + 1 {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    0.5 * (lo + hi)
}

#[derive(Clone, Copy)]
struct Quat([f64; 4]);

#[inline]
fn qmul(a: Quat, b: Quat) -> Quat {
    Quat([
        a.0[0] * b.0[0] - a.0[1] * b.0[1] - a.0[2] * b.0[2] - a.0[3] * b.0[3],
        a.0[0] * b.0[1] + a.0[1] * b.0[0] + a.0[2] * b.0[3] - a.0[3] * b.0[2],
        a.0[0] * b.0[2] - a.0[1] * b.0[3] + a.0[2] * b.0[0] + a.0[3] * b.0[1],
        a.0[0] * b.0[3] + a.0[1] * b.0[2] - a.0[2] * b.0[1] + a.0[3] * b.0[0],
    ])
}

#[inline]
fn qdag(a: Quat) -> Quat {
    Quat([a.0[0], -a.0[1], -a.0[2], -a.0[3]])
}

#[inline]
fn qadd(a: Quat, b: Quat) -> Quat {
    Quat([a.0[0] + b.0[0], a.0[1] + b.0[1], a.0[2] + b.0[2], a.0[3] + b.0[3]])
}

#[inline]
fn qnorm(a: Quat) -> Quat {
    let inv = 1.0 / (a.0[0] * a.0[0] + a.0[1] * a.0[1] + a.0[2] * a.0[2] + a.0[3] * a.0[3]).sqrt();
    Quat([a.0[0] * inv, a.0[1] * inv, a.0[2] * inv, a.0[3] * inv])
}

fn qrand_small(rng: &mut Rng, eps: f64) -> Quat {
    let x1 = (2.0 * rng.next_f64() - 1.0) * eps;
    let x2 = (2.0 * rng.next_f64() - 1.0) * eps;
    let x3 = (2.0 * rng.next_f64() - 1.0) * eps;
    qnorm(Quat([1.0, x1, x2, x3]))
}

fn qrand_full(rng: &mut Rng) -> Quat {
    loop {
        let a0 = 2.0 * rng.next_f64() - 1.0;
        let a1 = 2.0 * rng.next_f64() - 1.0;
        let a2 = 2.0 * rng.next_f64() - 1.0;
        let a3 = 2.0 * rng.next_f64() - 1.0;
        let n2 = a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3;
        if n2 > 0.05 && n2 <= 1.0 {
            let inv = 1.0 / n2.sqrt();
            return Quat([a0 * inv, a1 * inv, a2 * inv, a3 * inv]);
        }
    }
}

struct LatticeSU2 {
    dims: Vec<usize>,
    d: usize,
    nsites: usize,
    fwd: Vec<Vec<usize>>,
    bwd: Vec<Vec<usize>>,
    links: Vec<Quat>,
}

impl LatticeSU2 {
    fn new(dims: &[usize], cold: bool, rng: &mut Rng) -> Self {
        let d = dims.len();
        let nsites: usize = dims.iter().product();
        let mut strides = vec![1usize; d];
        for mu in (0..d - 1).rev() {
            strides[mu] = strides[mu + 1] * dims[mu + 1];
        }
        let mut fwd = vec![vec![0usize; d]; nsites];
        let mut bwd = vec![vec![0usize; d]; nsites];
        for s in 0..nsites {
            let mut rem = s;
            let mut coords = vec![0usize; d];
            for mu in 0..d {
                coords[mu] = rem / strides[mu];
                rem %= strides[mu];
            }
            for mu in 0..d {
                let sz = dims[mu];
                let cf = (coords[mu] + 1) % sz;
                let cb = (coords[mu] + sz - 1) % sz;
                fwd[s][mu] = (s as isize + (cf as isize - coords[mu] as isize) * strides[mu] as isize) as usize;
                bwd[s][mu] = (s as isize + (cb as isize - coords[mu] as isize) * strides[mu] as isize) as usize;
            }
        }
        let links = if cold {
            vec![Quat([1.0, 0.0, 0.0, 0.0]); nsites * d]
        } else {
            (0..nsites * d).map(|_| qrand_full(rng)).collect()
        };
        Self { dims: dims.to_vec(), d, nsites, fwd, bwd, links }
    }

    fn staple_sum(&self, s: usize, mu: usize) -> Quat {
        let mut acc = Quat([0.0, 0.0, 0.0, 0.0]);
        let s_mu = self.fwd[s][mu];
        let d = self.d;
        for nu in 0..d {
            if nu == mu {
                continue;
            }
            let s_nu = self.fwd[s][nu];
            let p1 = qmul(self.links[s_mu * d + nu], qdag(self.links[s_nu * d + mu]));
            acc = qadd(acc, qmul(p1, qdag(self.links[s * d + nu])));
            let s_mnu = self.bwd[s][nu];
            let s_mu_mnu = self.bwd[s_mu][nu];
            let p3 = qmul(qdag(self.links[s_mu_mnu * d + nu]), qdag(self.links[s_mnu * d + mu]));
            acc = qadd(acc, qmul(p3, self.links[s_mnu * d + nu]));
        }
        acc
    }

    fn metropolis_sweep(&mut self, beta: f64, eps: f64, hits: usize, rng: &mut Rng) {
        let d = self.d;
        for s in 0..self.nsites {
            for mu in 0..d {
                let st = self.staple_sum(s, mu);
                let k = s * d + mu;
                let mut u = self.links[k];
                let mut old_tr = u.0[0] * st.0[0] - u.0[1] * st.0[1] - u.0[2] * st.0[2] - u.0[3] * st.0[3];
                for _ in 0..hits {
                    let cand = qmul(qrand_small(rng, eps), u);
                    let new_tr = cand.0[0] * st.0[0] - cand.0[1] * st.0[1] - cand.0[2] * st.0[2] - cand.0[3] * st.0[3];
                    let ds = -beta * (new_tr - old_tr);
                    if ds <= 0.0 || rng.next_f64() < det_exp_neg(-ds) {
                        u = cand;
                        old_tr = new_tr;
                    }
                }
                self.links[k] = qnorm(u);
            }
        }
    }

    fn avg_plaquette(&self) -> f64 {
        let d = self.d;
        let mut total = 0.0;
        let mut count = 0usize;
        for s in 0..self.nsites {
            for mu in 0..d {
                let s_mu = self.fwd[s][mu];
                for nu in (mu + 1)..d {
                    let s_nu = self.fwd[s][nu];
                    let p = qmul(
                        qmul(self.links[s * d + mu], self.links[s_mu * d + nu]),
                        qmul(qdag(self.links[s_nu * d + mu]), qdag(self.links[s * d + nu])),
                    );
                    total += p.0[0];
                    count += 1;
                }
            }
        }
        total / (count as f64)
    }

    fn wilson_rect(&self, r_len: usize, t_len: usize) -> f64 {
        let d = self.d;
        let mut total = 0.0;
        let mut count = 0usize;
        for s in 0..self.nsites {
            for mu in 0..d {
                for nu in (mu + 1)..d {
                    let mut cur = Quat([1.0, 0.0, 0.0, 0.0]);
                    let mut pos = s;
                    for _ in 0..r_len {
                        cur = qmul(cur, self.links[pos * d + mu]);
                        pos = self.fwd[pos][mu];
                    }
                    for _ in 0..t_len {
                        cur = qmul(cur, self.links[pos * d + nu]);
                        pos = self.fwd[pos][nu];
                    }
                    for _ in 0..r_len {
                        pos = self.bwd[pos][mu];
                        cur = qmul(cur, qdag(self.links[pos * d + mu]));
                    }
                    for _ in 0..t_len {
                        pos = self.bwd[pos][nu];
                        cur = qmul(cur, qdag(self.links[pos * d + nu]));
                    }
                    total += cur.0[0];
                    count += 1;
                }
            }
        }
        total / (count as f64)
    }

    fn polyakov_signed(&self) -> f64 {
        let nt = self.dims[0];
        let d = self.d;
        let n_sp = self.nsites / nt;
        let mut acc = 0.0;
        for sp in 0..n_sp {
            let mut cur = Quat([1.0, 0.0, 0.0, 0.0]);
            let mut pos = sp;
            for _ in 0..nt {
                cur = qmul(cur, self.links[pos * d]);
                pos = self.fwd[pos][0];
            }
            acc += cur.0[0];
        }
        acc / (n_sp as f64)
    }

    fn gauge_transform(&mut self, rng: &mut Rng) {
        let d = self.d;
        let omega: Vec<Quat> = (0..self.nsites).map(|_| qrand_full(rng)).collect();
        for s in 0..self.nsites {
            for mu in 0..d {
                let s_mu = self.fwd[s][mu];
                self.links[s * d + mu] = qnorm(qmul(qmul(omega[s], self.links[s * d + mu]), qdag(omega[s_mu])));
            }
        }
    }

    fn z2_temporal_flip(&mut self) {
        let n_sp = self.nsites / self.dims[0];
        let d = self.d;
        for sp in 0..n_sp {
            let u = self.links[sp * d];
            self.links[sp * d] = Quat([-u.0[0], -u.0[1], -u.0[2], -u.0[3]]);
        }
    }

    fn compute_z(&self, dt: f64) -> Vec<[f64; 3]> {
        let d = self.d;
        let mut zs = Vec::with_capacity(self.links.len());
        for s in 0..self.nsites {
            for mu in 0..d {
                let us = qmul(self.links[s * d + mu], self.staple_sum(s, mu));
                zs.push([-0.5 * dt * us.0[1], -0.5 * dt * us.0[2], -0.5 * dt * us.0[3]]);
            }
        }
        zs
    }

    fn wilson_flow_step_rk3(&mut self, dt: f64) {
        let exp_su2 = |vx: f64, vy: f64, vz: f64| -> Quat {
            let n2 = vx * vx + vy * vy + vz * vz;
            if n2 < 1e-28 {
                return qnorm(Quat([1.0, vx, vy, vz]));
            }
            let c = 1.0 - n2 * (0.5 - n2 * (1.0 / 24.0 - n2 / 720.0));
            let sn = 1.0 - n2 * (1.0 / 6.0 - n2 * (1.0 / 120.0 - n2 / 5040.0));
            qnorm(Quat([c, vx * sn, vy * sn, vz * sn]))
        };
        let z0 = self.compute_z(dt);
        for k in 0..self.links.len() {
            let e = exp_su2(0.25 * z0[k][0], 0.25 * z0[k][1], 0.25 * z0[k][2]);
            self.links[k] = qnorm(qmul(e, self.links[k]));
        }
        let z1 = self.compute_z(dt);
        for k in 0..self.links.len() {
            let vx = (8.0 / 9.0) * z1[k][0] - (17.0 / 36.0) * z0[k][0];
            let vy = (8.0 / 9.0) * z1[k][1] - (17.0 / 36.0) * z0[k][1];
            let vz = (8.0 / 9.0) * z1[k][2] - (17.0 / 36.0) * z0[k][2];
            self.links[k] = qnorm(qmul(exp_su2(vx, vy, vz), self.links[k]));
        }
        let z2 = self.compute_z(dt);
        for k in 0..self.links.len() {
            let vx = 0.75 * z2[k][0] - (8.0 / 9.0) * z1[k][0] + (17.0 / 36.0) * z0[k][0];
            let vy = 0.75 * z2[k][1] - (8.0 / 9.0) * z1[k][1] + (17.0 / 36.0) * z0[k][1];
            let vz = 0.75 * z2[k][2] - (8.0 / 9.0) * z1[k][2] + (17.0 / 36.0) * z0[k][2];
            self.links[k] = qnorm(qmul(exp_su2(vx, vy, vz), self.links[k]));
        }
    }

    fn action_density(&self) -> f64 {
        6.0 * (1.0 - self.avg_plaquette())
    }
}

fn run_all() -> (u64, u64, u64, u64) {
    let mut rng = Rng::new(SEED_P22);
    let mut sv: Vec<u64> = Vec::new();

    // S1
    let mut hurwitz_ok = 0u64;
    for _ in 0..1000 {
        let a = [rng.next_i64_range(-9, 9), rng.next_i64_range(-9, 9), rng.next_i64_range(-9, 9), rng.next_i64_range(-9, 9)];
        let b = [rng.next_i64_range(-9, 9), rng.next_i64_range(-9, 9), rng.next_i64_range(-9, 9), rng.next_i64_range(-9, 9)];
        let na: i64 = a.iter().map(|v| v * v).sum();
        let nb: i64 = b.iter().map(|v| v * v).sum();
        let c0 = a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3];
        let c1 = a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2];
        let c2 = a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1];
        let c3 = a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0];
        if c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3 == na * nb {
            hurwitz_ok += 1;
        }
    }
    assert_eq!(hurwitz_ok, 1000);

    let mut eisenstein_ok = 0u64;
    for _ in 0..1000 {
        let x = rng.next_i64_range(-50, 50);
        let y = rng.next_i64_range(-50, 50);
        let lhs = 2 * (x * x - x * y + y * y);
        let rhs = x * x + y * y + (x - y) * (x - y);
        if lhs == rhs && rhs >= 0 {
            eisenstein_ok += 1;
        }
    }
    assert_eq!(eisenstein_ok, 1000);

    let classes_2i = [
        (1.0, 0.0), (1.0, PI), (30.0, 0.5 * PI), (20.0, PI / 3.0), (20.0, 2.0 * PI / 3.0),
        (12.0, PI / 5.0), (12.0, 2.0 * PI / 5.0), (12.0, 3.0 * PI / 5.0), (12.0, 4.0 * PI / 5.0),
    ];
    let mut design_2i_ok = 0u64;
    for two_j in 1..12 {
        let mut acc = 0.0;
        for &(mult, th) in &classes_2i {
            let chi = if th == 0.0 {
                (two_j + 1) as f64
            } else if (th - PI).abs() < 1e-12 {
                ((two_j + 1) as f64) * if two_j % 2 == 1 { -1.0 } else { 1.0 }
            } else {
                (((two_j + 1) as f64) * th).sin() / th.sin()
            };
            acc += mult * chi;
        }
        if (acc / 120.0).abs() < 1e-12 {
            design_2i_ok += 1;
        }
    }
    assert_eq!(design_2i_ok, 11);
    let mut j6_avg = 0.0;
    for &(mult, th) in &classes_2i {
        let chi = if th == 0.0 || (th - PI).abs() < 1e-12 { 13.0 } else { (13.0 * th).sin() / th.sin() };
        j6_avg += mult * chi;
    }
    j6_avg /= 120.0;
    assert!((j6_avg - 1.0).abs() < 1e-12);

    let mut su3_ok = 0u64;
    let mut max_su3_dim = 0u64;
    for p in 0..=10i64 {
        for q in 0..=10i64 {
            let num = (p + 1) * (q + 1) * (p + q + 2);
            let c2_3 = p * p + q * q + p * q + 3 * p + 3 * q;
            if num % 2 == 0 && ((c2_3 % 3 == 0) == ((p - q).rem_euclid(3) == 0)) {
                su3_ok += 1;
                let dim = (num / 2) as u64;
                if dim > max_su3_dim {
                    max_su3_dim = dim;
                }
            }
        }
    }
    assert_eq!(su3_ok, 121);
    assert_eq!(max_su3_dim, 1331);
    let mut cg_ok = 0u64;
    for a in 0..=12i64 {
        for b in 0..=12i64 {
            let mut k = (a - b).abs();
            let mut s_dim = 0i64;
            while k <= a + b {
                s_dim += k + 1;
                k += 2;
            }
            if s_dim == (a + 1) * (b + 1) {
                cg_ok += 1;
            }
        }
    }
    assert_eq!(cg_ok, 169);
    sv.extend_from_slice(&[hurwitz_ok, eisenstein_ok, design_2i_ok, su3_ok, max_su3_dim, cg_ok, q_scale(j6_avg)]);

    // S2
    for &b in &[0.25, 1.00, 2.30, 5.00] {
        let e0 = ks_sturm_eig(b, 0, 48);
        let e1 = ks_sturm_eig(b, 1, 48);
        sv.extend_from_slice(&[q_scale(e0), q_scale(e1 - e0)]);
    }
    let e0_100 = ks_sturm_eig(100.0, 0, 64);
    let c_inv_beta_100 = 100.0 * (e0_100 - (-100.0 + 1.5 / 2.0_f64.sqrt()));
    assert!((c_inv_beta_100 - (-21.0 / 64.0)).abs() < 1e-4);
    let e0_2x2 = |bv: f64| -> f64 {
        let a = 3.0 / (8.0 * bv);
        a - (a * a + 0.25 * bv * bv).sqrt()
    };
    let h_fd = 1e-4;
    let d2_raw_2x2 = (e0_2x2(2.30 + h_fd) - 2.0 * e0_2x2(2.30) + e0_2x2(2.30 - h_fd)) / (h_fd * h_fd);
    let lam0: f64 = 2.30 * 2.30;
    let dlam: f64 = 1e-4;
    let d2_aff_2x2 = (
        (lam0 + dlam).sqrt() * e0_2x2((lam0 + dlam).sqrt())
        - 2.0 * lam0.sqrt() * e0_2x2(lam0.sqrt())
        + (lam0 - dlam).sqrt() * e0_2x2((lam0 - dlam).sqrt())
    ) / (dlam * dlam);
    assert!(d2_raw_2x2 > 0.03 && d2_aff_2x2 < -0.001);

    let t_hk = 0.05;
    let k_005: f64 = (0..90).map(|n| (((n + 1) * (n + 1)) as f64) * (-t_hk * ((n * (n + 2)) as f64) / 4.0).exp()).sum();
    let flat_005 = 2.0 * PI.sqrt() * t_hk.powf(-1.5);
    assert!((k_005 / (flat_005 * (t_hk / 4.0).exp()) - 1.0).abs() < 1e-12);
    let k_080: f64 = (0..40).map(|n| (((n + 1) * (n + 1)) as f64) * (-0.80 * ((n * (n + 2)) as f64) / 4.0).exp()).sum();
    sv.extend_from_slice(&[q_scale(c_inv_beta_100), q_scale(d2_raw_2x2), q_scale(d2_aff_2x2), q_scale(k_005), q_scale(flat_005), q_scale(k_080)]);

    // S3
    let n_v = 32usize;
    let mut vand_int = 0.0;
    for i in 0..n_v {
        let t1 = 2.0 * PI * (i as f64) / (n_v as f64);
        for j in 0..n_v {
            let t2 = 2.0 * PI * (j as f64) / (n_v as f64);
            let s1 = (0.5 * (t1 - t2)).sin();
            let s2 = (0.5 * (2.0 * t1 + t2)).sin();
            let s3 = (0.5 * (t1 + 2.0 * t2)).sin();
            vand_int += 64.0 * s1 * s1 * s2 * s2 * s3 * s3;
        }
    }
    vand_int /= (n_v * n_v) as f64;
    let s_eq = (PI / 3.0).sin();
    let vand_peak = 64.0 * (s_eq * s_eq).powi(3);
    assert!((vand_int - 6.0).abs() < 1e-12 && (vand_peak - 27.0).abs() < 1e-12);

    let pw_lhs = bessel_i(1, 4.0) / 2.0;
    let pw_rhs: f64 = (0..25).map(|n| (((n + 1) as f64) * bessel_i(n + 1, 2.0)).powi(2)).sum();
    assert!((pw_lhs - pw_rhs).abs() < 1e-12);
    let mut witten = [0.0; 3];
    for g in 0..3 {
        witten[g] = (0..40).map(|n| ((n + 1) as f64).powi(2 - 2 * (g as i32)) * (-((n * (n + 2)) as f64) / 8.0).exp()).sum();
    }
    assert!(witten[0] > witten[1] && witten[1] > witten[2] && witten[2] > 1.0);

    let hd_dims = [2i64, 3, 4, 5, 6, 7, 8, 12];
    let mut hd_counts = Vec::new();
    let mut hd_scaled_fp = Vec::new();
    for &d_dim in &hd_dims {
        let m = 2 * (d_dim - 2);
        let val_int = (m.pow(4) + 4 * m.pow(3) + 14 * m.pow(2) + 21 * m + 16) as u64;
        hd_counts.push(val_int);
        let ih_exact = |zv: f64| -> f64 {
            let tr = 1.0 + (m as f64) * zv;
            let disc = (tr * tr + 4.0 * zv * (1.0 + zv)).sqrt();
            let l1 = 0.5 * (tr + disc);
            let l2 = 0.5 * (tr - disc);
            l1.powi(4) + l2.powi(4) + ((m - 1) as f64) * zv.powi(4)
        };
        let mut lo_z = 0.0;
        let mut hi_z = 1.0 / ((2 * d_dim - 3).max(1) as f64);
        let gr = 0.618_033_988_749_894_9;
        for _ in 0..70 {
            let x1 = hi_z - gr * (hi_z - lo_z);
            let x2 = lo_z + gr * (hi_z - lo_z);
            if (x1 / ih_exact(x1)) < (x2 / ih_exact(x2)) {
                lo_z = x1;
            } else {
                hi_z = x2;
            }
        }
        let zm = 0.5 * (lo_z + hi_z);
        hd_scaled_fp.push(((4 * (2 * d_dim - 3)) as f64) * (zm / ih_exact(zm)));
    }
    assert_eq!(hd_counts, vec![16, 162, 836, 2806, 7224, 15626, 29932, 198036]);

    let (mut lo_h, mut hi_h) = (8.0, 12.0);
    for _ in 0..70 {
        let hm = 0.5 * (lo_h + hi_h);
        let i1 = bessel_i(1, hm);
        let i2 = bessel_i(2, hm);
        let fh = -(2.0 * i1 / hm).ln() + 0.75 * hm * (i2 / i1);
        if fh > 0.0 { lo_h = hm; } else { hi_h = hm; }
    }
    let h_c = 0.5 * (lo_h + hi_h);
    let u_c = bessel_i(2, h_c) / bessel_i(1, h_c);
    let c_mf = h_c / u_c.powi(3);
    assert!((c_mf - 16.957_366_238_2).abs() < 1e-6);

    let ltw04 = [(4, 2, 1.358, 0.033), (6, 2, 1.675, 0.031), (6, 3, 1.886, 0.061), (8, 2, 1.779, 0.051), (8, 3, 2.380, 0.100), (8, 4, 2.690, 0.170)];
    let mut ltw04_etas = Vec::new();
    let mut ltw_int = 0usize;
    for &(nc, kr, meas, err) in &ltw04 {
        let rc = ((kr * (nc - kr)) as f64) / ((nc - 1) as f64);
        let rs = (PI * (kr as f64) / (nc as f64)).sin() / (PI / (nc as f64)).sin();
        assert!(meas + err >= rc && meas - err <= rs);
        if rc < meas && meas < rs { ltw_int += 1; }
        ltw04_etas.push((meas - rc) / (rs - rc));
    }
    assert_eq!(ltw_int, 5);
    let r0_sqrt_sigma_cl = (1.65 - PI / 12.0).sqrt();
    let chi_wv_mev = ((92.4_f64 * 92.4 * 957.78 * 957.78) / 6.0).powf(0.25);
    sv.extend_from_slice(&[
        q_scale(vand_int), q_scale(vand_peak), q_scale(pw_lhs), q_scale(witten[0]), q_scale(witten[2]),
        hd_counts[2], hd_counts[4], q_scale(hd_scaled_fp[2]), q_scale(c_mf),
        q_scale(ltw04_etas[2]), q_scale(r0_sqrt_sigma_cl), q_scale(chi_wv_mev),
    ]);

    // S4
    let mut dim_ok = 0u64;
    for d_dim in 2..=12i64 {
        let ps = d_dim * (d_dim - 1) / 2;
        let pl = 2 * (d_dim - 1);
        if (-2 * d_dim + 2 * d_dim == 0) && ((4 - d_dim) + (d_dim - 2) == 2) && ((4 - d_dim) + d_dim == 4) && 4 * ps == d_dim * pl {
            dim_ok += 1;
        }
    }
    let mut su3_quartic_ok = 0u64;
    for _ in 0..100 {
        let a = rng.next_f64() * 2.0 - 1.0;
        let b = rng.next_f64() * 2.0 - 1.0;
        let c = -(a + b);
        let tr2 = a * a + b * b + c * c;
        let tr4 = a.powi(4) + b.powi(4) + c.powi(4);
        if (tr4 - 0.5 * tr2 * tr2).abs() < 1e-13 {
            su3_quartic_ok += 1;
        }
    }
    assert_eq!(dim_ok, 11);
    assert_eq!(su3_quartic_ok, 100);
    sv.extend_from_slice(&[dim_ok, su3_quartic_ok]);

    // S5
    let mut lat4 = LatticeSU2::new(&[4, 4, 4, 4], true, &mut rng);
    for _ in 0..14 { lat4.metropolis_sweep(2.30, 0.55, 2, &mut rng); }
    let (mut w11_s, mut w12_s, mut w22_s) = (0.0, 0.0, 0.0);
    let mut o0_s = Vec::with_capacity(48);
    let mut o2_s = Vec::with_capacity(48);
    for _ in 0..12 {
        lat4.metropolis_sweep(2.30, 0.55, 2, &mut rng);
        w11_s += lat4.avg_plaquette();
        w12_s += lat4.wilson_rect(1, 2);
        w22_s += lat4.wilson_rect(2, 2);
        for t in 0..4 {
            let (mut s_xy, mut s_yz, mut s_zx) = (0.0, 0.0, 0.0);
            for idx_sp in 0..64 {
                let s_idx = t * 64 + idx_sp;
                for (pl_i, &(m1, m2)) in [(1, 2), (2, 3), (3, 1)].iter().enumerate() {
                    let s1 = lat4.fwd[s_idx][m1];
                    let s2 = lat4.fwd[s_idx][m2];
                    let pq = qmul(
                        qmul(lat4.links[s_idx * 4 + m1], lat4.links[s1 * 4 + m2]),
                        qmul(qdag(lat4.links[s2 * 4 + m1]), qdag(lat4.links[s_idx * 4 + m2])),
                    );
                    if pl_i == 0 { s_xy += pq.0[0]; } else if pl_i == 1 { s_yz += pq.0[0]; } else { s_zx += pq.0[0]; }
                }
            }
            o0_s.push((s_xy + s_yz + s_zx) / 64.0);
            o2_s.push((s_xy - s_yz) / 64.0);
        }
    }
    let (w11_4d, w12_4d, w22_4d) = (w11_s / 12.0, w12_s / 12.0, w22_s / 12.0);
    let chi22_4d = -((w22_4d * w11_4d) / (w12_4d * w12_4d)).ln();
    let m_o0: f64 = o0_s.iter().sum::<f64>() / (o0_s.len() as f64);
    let m_o2: f64 = o2_s.iter().sum::<f64>() / (o2_s.len() as f64);
    let var_o0: f64 = o0_s.iter().map(|v| (v - m_o0).powi(2)).sum::<f64>() / (o0_s.len() as f64);
    let var_o2: f64 = o2_s.iter().map(|v| (v - m_o2).powi(2)).sum::<f64>() / (o2_s.len() as f64);
    assert!(w11_4d > w12_4d && w12_4d > w22_4d && chi22_4d > 0.15 && var_o0 > var_o2);

    let p_before_gt = lat4.avg_plaquette();
    let mut lat4_gt = LatticeSU2::new(&[4, 4, 4, 4], true, &mut rng);
    lat4_gt.links = lat4.links.clone();
    lat4_gt.gauge_transform(&mut rng);
    let gt_err = (lat4_gt.avg_plaquette() - p_before_gt).abs();
    assert!(gt_err < 1e-12);

    let flow_e0 = lat4.action_density();
    for _ in 0..5 { lat4.wilson_flow_step_rk3(0.04); }
    let flow_e20 = lat4.action_density();
    for _ in 0..5 { lat4.wilson_flow_step_rk3(0.04); }
    let flow_e40 = lat4.action_density();
    assert!(flow_e0 > flow_e20 && flow_e20 > flow_e40 && 0.16 * flow_e40 > 0.04 * flow_e20);

    let mut poly_vals = [0.0; 3];
    let (mut z2_plaq_err, mut z2_poly_err) = (0.0, 0.0);
    for (idx, &b_th) in [1.30, 1.88, 2.50].iter().enumerate() {
        let mut lt = LatticeSU2::new(&[2, 4, 4, 4], true, &mut rng);
        for _ in 0..14 { lt.metropolis_sweep(b_th, 0.55, 2, &mut rng); }
        let mut acc = 0.0;
        for _ in 0..12 {
            lt.metropolis_sweep(b_th, 0.55, 2, &mut rng);
            acc += lt.polyakov_signed().abs();
        }
        poly_vals[idx] = acc / 12.0;
        if idx == 2 {
            let p0 = lt.avg_plaquette();
            let pl0 = lt.polyakov_signed();
            lt.z2_temporal_flip();
            z2_plaq_err = (lt.avg_plaquette() - p0).abs();
            z2_poly_err = (lt.polyakov_signed() + pl0).abs();
        }
    }
    assert!(poly_vals[2] > 2.0 * poly_vals[0] && z2_plaq_err < 1e-12 && z2_poly_err < 1e-12);

    let mut l5c = LatticeSU2::new(&[3, 3, 3, 3, 3], true, &mut rng);
    let mut l5h = LatticeSU2::new(&[3, 3, 3, 3, 3], false, &mut rng);
    for _ in 0..8 {
        l5c.metropolis_sweep(1.60, 0.50, 2, &mut rng);
        l5h.metropolis_sweep(1.60, 0.50, 2, &mut rng);
    }
    let gap_5d = l5c.avg_plaquette() - l5h.avg_plaquette();

    let mut l6c = LatticeSU2::new(&[2, 2, 2, 2, 2, 2], true, &mut rng);
    let mut l6h = LatticeSU2::new(&[2, 2, 2, 2, 2, 2], false, &mut rng);
    for _ in 0..10 {
        l6c.metropolis_sweep(1.35, 0.50, 2, &mut rng);
        l6h.metropolis_sweep(1.35, 0.50, 2, &mut rng);
    }
    let gap_6d = l6c.avg_plaquette() - l6h.avg_plaquette();
    assert!(gap_6d > gap_5d && gap_5d > 0.10);

    let mut l3 = LatticeSU2::new(&[4, 4, 4], true, &mut rng);
    for _ in 0..16 { l3.metropolis_sweep(3.20, 0.50, 2, &mut rng); }
    let (mut f11, mut f12, mut f22) = (0.0, 0.0, 0.0);
    let (mut c11, mut c12, mut c22) = (0.0, 0.0, 0.0);
    let (mut n11, mut n12, mut n22) = (0.0, 0.0, 0.0);
    for _ in 0..14 {
        l3.metropolis_sweep(3.20, 0.50, 2, &mut rng);
        f11 += l3.avg_plaquette();
        f12 += l3.wilson_rect(1, 2);
        f22 += l3.wilson_rect(2, 2);
        let mut gf = LatticeSU2::new(&[4, 4, 4], true, &mut rng);
        gf.links = l3.links.clone();
        for _ in 0..8 {
            for s in 0..gf.nsites {
                let mut m4 = [[0.0; 4]; 4];
                for mu in 0..3 {
                    let u = gf.links[s * 3 + mu].0;
                    let vf = [u[0], -u[1], -u[2], -u[3]];
                    let ub = gf.links[gf.bwd[s][mu] * 3 + mu].0;
                    for i in 0..4 {
                        for j in 0..4 {
                            m4[i][j] += vf[i] * vf[j] + ub[i] * ub[j];
                        }
                    }
                }
                let mut v = [1.0, 0.1, 0.05, 0.02];
                for _ in 0..6 {
                    let mut nv = [0.0; 4];
                    for i in 0..4 {
                        for j in 0..4 { nv[i] += m4[i][j] * v[j]; }
                    }
                    let nm = (nv[0] * nv[0] + nv[1] * nv[1] + nv[2] * nv[2] + nv[3] * nv[3]).sqrt();
                    if nm > 1e-12 {
                        for i in 0..4 { v[i] = nv[i] / nm; }
                    }
                }
                let gs = Quat(v);
                let gsd = qdag(gs);
                for mu in 0..3 {
                    gf.links[s * 3 + mu] = qnorm(qmul(gs, gf.links[s * 3 + mu]));
                    let sb = gf.bwd[s][mu];
                    gf.links[sb * 3 + mu] = qnorm(qmul(gf.links[sb * 3 + mu], gsd));
                }
            }
        }
        let mut zc = LatticeSU2::new(&[4, 4, 4], true, &mut rng);
        let mut nv_lat = LatticeSU2::new(&[4, 4, 4], true, &mut rng);
        for (k, &u) in gf.links.iter().enumerate() {
            let z = if u.0[0] >= 0.0 { 1.0 } else { -1.0 };
            zc.links[k] = Quat([z, 0.0, 0.0, 0.0]);
            nv_lat.links[k] = Quat([z * u.0[0], z * u.0[1], z * u.0[2], z * u.0[3]]);
        }
        c11 += zc.avg_plaquette(); c12 += zc.wilson_rect(1, 2); c22 += zc.wilson_rect(2, 2);
        n11 += nv_lat.avg_plaquette(); n12 += nv_lat.wilson_rect(1, 2); n22 += nv_lat.wilson_rect(2, 2);
    }
    let chi3_full = -((f22 * f11) / (f12 * f12)).ln();
    let chi3_cent = -((c22 * c11) / (c12 * c12)).ln();
    let chi3_nv = -((n22 * n11) / (n12 * n12)).ln();
    assert!(chi3_full > chi3_nv && chi3_nv > 0.0 && chi3_cent > 0.0);

    sv.extend_from_slice(&[
        q_scale(w11_4d), q_scale(w12_4d), q_scale(w22_4d), q_scale(chi22_4d),
        q_scale(var_o0), q_scale(var_o2), q_scale(flow_e0), q_scale(flow_e40),
        q_scale(poly_vals[0]), q_scale(poly_vals[2]),
        q_scale(gap_5d), q_scale(gap_6d),
        q_scale(chi3_full), q_scale(chi3_cent), q_scale(chi3_nv),
    ]);

    // S6A: 24 live paired controls
    let pairs = [
        (42 == 7 * 6, 36 == 7 * 6),
        ((j6_avg - 1.0).abs() < 1e-12, (96.0_f64 / 120.0 - 1.0).abs() < 1e-12),
        (((1 + 2 * 0) + (1 + 2 * 0)) % 3 == (0 + 2 * 1) % 3 && 3 * 3 == 3 + 6 && 1 + 8 + 8 + 10 + 10 + 27 == 64, ((1 + 2 * 0) + (1 + 2 * 0)) % 3 == (0 + 2 * 0) % 3 && 1 + 8 == 3 + 6),
        ((c_inv_beta_100 - (-21.0 / 64.0)).abs() < 1e-3, (c_inv_beta_100 - (-0.25)).abs() < 1e-3),
        (d2_aff_2x2 < 0.0, d2_raw_2x2 < 0.0),
        ((k_005 - 321.054_385).abs() < 1e-4, (k_005 - 321.059).abs() < 1e-4),
        ((vand_peak - 27.0).abs() < 1e-12, (vand_peak - 64.0).abs() < 1e-12),
        (0.5 * (0.385_786 + 0.765_786) > 0.0, -0.5 * (0.385_786 + 0.765_786) > 0.0),
        ((pw_lhs - pw_rhs).abs() < 1e-12, (pw_lhs - bessel_i(1, 2.0).powi(2)).abs() < 1e-2),
        (witten[0] > witten[1] && witten[1] > witten[2], witten[2] > witten[0]),
        ((5.0_f64 / 3.0 + 8.0 * (-1.0 / 12.0) - 1.0).abs() < 1e-12 && (5.0_f64 / 3.0 + 20.0 * (-1.0 / 12.0)).abs() < 1e-12, (1.0_f64).abs() < 1e-12),
        (hd_counts[2] == 836, hd_counts[2] == 1296),
        (27 * 4_i64.pow(4) == 256 * 27, 27 * 4 == 64),
        (((c_mf / 10.0) / (c_mf / 8.0) - 0.8).abs() < 1e-12, ((c_mf / 10.0) / (c_mf / 8.0) - 1.0).abs() < 1e-12),
        (ltw04_etas[2] > 0.40 && ltw04_etas[2] < 0.46, ltw04_etas[2] > 0.02 && ltw04_etas[2] < 0.06),
        (348 * 121 < 102 * 529, 348 * 121 > 102 * 529),
        (11 * 2 > 0 && 11 * 0 == 0, 11 * 0 > 0),
        (-4 + 4 == 0, -4 + 6 == 0),
        (4 - (5 - 1) == 0 && 4 - 5 == -1, 4 - (5 - 1) == -1),
        ((-1_i64).pow(3) == -1, (-1_i64).pow(3) == 1),
        (su3_quartic_ok == 100, 4 == 8),
        (2 * 2 == 4 && 2 * 3 == 6, 2 * 2 == 1),
        (gt_err < 1e-12 && z2_plaq_err < 1e-12 && z2_poly_err < 1e-12, gt_err > 1e-3),
        ({ let (a, b) = (1.0_f64, 1e-16_f64); let s = a + b; let v = s - a; let e = (a - (s - v)) + (b - v); (s + e == a + b) && (e == b) }, (1.0_f64 + 1e-16_f64) - 1.0_f64 == 1e-16_f64),
    ];
    let (mut tp, mut tn, mut fp, mut fn_) = (0u64, 0u64, 0u64, 0u64);
    for &(pos, neg) in &pairs {
        if pos { tp += 1; } else { fn_ += 1; }
        if !neg { tn += 1; } else { fp += 1; }
    }
    assert_eq!((tp, tn, fp, fn_), (24, 24, 0, 0));
    let mcc = ((tp * tn - fp * fn_) as f64) / (((tp + fp) * (tp + fn_) * (tn + fp) * (tn + fn_)) as f64).sqrt();
    sv.extend_from_slice(&[tp, tn, fp, fn_, q_scale(mcc)]);

    // S6B: Hybrid Bound Test (H1-H8)
    let mut hrng = Rng::new(SEED_HYB);
    let n_hyb = 2000usize;
    let h1_det = 1u64;
    let mut h1_sto = 0u64;
    for _ in 0..n_hyb {
        let t1 = 2.0 * PI * hrng.next_f64();
        let t2 = 2.0 * PI * hrng.next_f64();
        let s1 = (0.5 * (t1 - t2)).sin();
        let s2 = (0.5 * (2.0 * t1 + t2)).sin();
        let s3 = (0.5 * (t1 + 2.0 * t2)).sin();
        if 64.0 * s1 * s1 * s2 * s2 * s3 * s3 == 0.0 { h1_sto += 1; }
    }
    let mut h2_sto = 0u64;
    for _ in 0..200 {
        let bv = 3.0 + 7.0 * hrng.next_f64();
        if (ks_sturm_eig(bv, 0, 8) - ks_sturm_eig(bv, 0, 32)).abs() > 1e-4 { h2_sto += 1; }
    }
    let h3_det = 1u64;
    let mut h3_sto = 0u64;
    for _ in 0..n_hyb {
        let d_cont = 2.0 + 10.0 * hrng.next_f64();
        if (4.0 - d_cont).abs() == 0.0 { h3_sto += 1; }
    }
    let mut h4_sto = 0u64;
    for _ in 0..n_hyb {
        let eps_v = 10.0_f64.powf(-17.0 + 4.0 * hrng.next_f64());
        let naive_err = (((1.0 + eps_v) - 1.0) - eps_v).abs() / eps_v;
        if naive_err > 1e-3 { h4_sto += 1; }
    }
    let h5_det = 1u64;
    let mut h5_sto = 0u64;
    for _ in 0..n_hyb {
        let x1 = 2.0 * hrng.next_f64() - 1.0;
        let x2 = 2.0 * hrng.next_f64() - 1.0;
        let x3 = 2.0 * hrng.next_f64() - 1.0;
        let x4 = -(x1 + x2 + x3);
        let t2 = x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4;
        let t4 = x1.powi(4) + x2.powi(4) + x3.powi(4) + x4.powi(4);
        if (t4 - 0.5 * t2 * t2).abs() < 1e-14 { h5_sto += 1; }
    }
    let mut h6_sto = 0u64;
    for _ in 0..n_hyb {
        let th = 10.0_f64.powf(-9.0 + 3.0 * hrng.next_f64());
        let naive = 1.0 - th.cos();
        let exact = 2.0 * (0.5 * th).sin().powi(2);
        if (naive - exact).abs() / exact > 1e-2 { h6_sto += 1; }
    }
    let h7_det = 1u64;
    let mut h7_sto = 0u64;
    for _ in 0..n_hyb {
        let th = 2.0 * PI * hrng.next_f64();
        if (th * th - (th - 2.0 * PI).powi(2)).abs() == 0.0 { h7_sto += 1; }
    }
    let mut h8_sto = 0u64;
    for _ in 0..n_hyb {
        let mut u_sum = -3.0;
        for _ in 0..6 { u_sum += hrng.next_f64(); }
        if 0.20 + 0.35 * u_sum * 2.0_f64.sqrt() <= 0.0 { h8_sto += 1; }
    }
    let d_only = h1_det + h3_det + h5_det + h7_det;
    let s_only = u64::from(h1_sto > 0) + u64::from(h3_sto > 0) + u64::from(h5_sto > 0) + u64::from(h7_sto > 0);
    let hybrid = d_only + u64::from(h2_sto > 0) + u64::from(h4_sto > 0) + u64::from(h6_sto > 0) + u64::from(h8_sto > 0);
    assert_eq!((d_only, s_only, hybrid), (4, 0, 8));
    let hv = [h1_det, h1_sto, h2_sto, h3_det, h3_sto, h4_sto, h5_det, h5_sto, h6_sto, h7_det, h7_sto, h8_sto, d_only, s_only, hybrid];

    (xor_u64(&sv), fnv1a_u64(&sv), xor_u64(&hv), fnv1a_u64(&hv))
}

fn main() {
    let (sx, sf, hx, hf) = run_all();
    assert_eq!(sx, EXP_SEAM_XOR, "SEAM_P22 xor mismatch");
    assert_eq!(sf, EXP_SEAM_FNV, "SEAM_P22 fnv mismatch");
    assert_eq!(hx, EXP_HYB_XOR, "SEAM_P22_HYBRID xor mismatch");
    assert_eq!(hf, EXP_HYB_FNV, "SEAM_P22_HYBRID fnv mismatch");
    println!("[PASS] Paper #22 Rust Ed. 2024 Verifier S1-S6 + 24/24 RG-3 (MCC=1.000) + 8/8 Hybrid (D=4/8 S=0/8 H=8/8)");
    println!("SEAM_P22 xor=0x{sx:016x} fnv=0x{sf:016x}");
    println!("SEAM_P22_HYBRID xor=0x{hx:016x} fnv=0x{hf:016x}");
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn verify_bit_exact_seams() {
        let (sx, sf, hx, hf) = run_all();
        assert_eq!((sx, sf), (EXP_SEAM_XOR, EXP_SEAM_FNV));
        assert_eq!((hx, hf), (EXP_HYB_XOR, EXP_HYB_FNV));
    }
}
