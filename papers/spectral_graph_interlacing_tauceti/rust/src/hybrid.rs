// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Opt-In `PRISMA-Math v1.5` §12.4 Hybrid Deterministic-Stochastic Bound Test
//! (`--hybrid-bound-test`, `SEAM_P21_HYBRID`) across 8 Paper #21 blindspot scenarios (`B1`-`B8`).

use crate::{SeamAccumulator, SplitMix64};

const SEED_P21_HYBRID: u64 = 0x5032_315f_4859_4252;

pub struct HybridReport {
    pub n_samples: u64,
    pub p_upper_zero_95: f64,
    pub dkw_eps_95: f64,
    pub b1_d: u64,
    pub b1_s: u64,
    pub b1_h: u64,
    pub b2_d_fails: u64,
    pub b2_s_fails: u64,
    pub b2_h_fails: u64,
    pub b2_h_adapt_ok: u64,
    pub b3_d: u64,
    pub b3_s: u64,
    pub b3_h_instab_ok: u64,
    pub b4_d_fails: u64,
    pub b4_s_fails: u64,
    pub b4_h_fails: u64,
    pub b5_d: u64,
    pub b5_s: u64,
    pub b5_h: u64,
    pub b6_d_fails: u64,
    pub b6_s_fails: u64,
    pub b6_h_fails: u64,
    pub b7_d_fails: u64,
    pub b7_s_fails: u64,
    pub b7_h_fails: u64,
    pub b7_cit_max_res: f64,
    pub b8_d: u64,
    pub b8_s: u64,
    pub b8_h: u64,
    pub b8_s_max_ratio: f64,
    pub d_only_detected: u64,
    pub s_only_detected: u64,
    pub hybrid_detected: u64,
    pub seam_xor: u64,
    pub seam_fnv: u64,
}

fn next_f64(rng: &mut SplitMix64) -> f64 {
    ((rng.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
}

fn eval_secular_naive(x: f64, d0: f64, d1: f64, d2: f64, a0: f64, a1: f64, a2: f64) -> f64 {
    let prod = (x - d0) * (x - d1) * (x - d2);
    prod * (1.0 - a0 / (x - d0) - a1 / (x - d1) - a2 / (x - d2))
}

fn eval_secular_poly(x: f64, d0: f64, d1: f64, d2: f64, a0: f64, a1: f64, a2: f64) -> f64 {
    (x - d0) * (x - d1) * (x - d2)
        - a0 * (x - d1) * (x - d2)
        - a1 * (x - d0) * (x - d2)
        - a2 * (x - d0) * (x - d1)
}

fn det_real(mut a: Vec<Vec<f64>>) -> f64 {
    let n = a.len();
    let mut d = 1.0f64;
    for i in 0..n {
        let mut piv = i;
        let mut best = a[i][i].abs();
        for (r, row) in a.iter().enumerate().skip(i + 1) {
            if row[i].abs() > best {
                best = row[i].abs();
                piv = r;
            }
        }
        if best == 0.0 {
            return 0.0;
        }
        if piv != i {
            a.swap(i, piv);
            d = -d;
        }
        d *= a[i][i];
        let diag = a[i][i];
        for r in (i + 1)..n {
            let f = a[r][i] / diag;
            for c in i..n {
                a[r][c] -= f * a[i][c];
            }
        }
    }
    d
}

fn k4e_ib_direct(u: f64) -> f64 {
    let adj: [[u8; 4]; 4] = [[0, 1, 1, 1], [1, 0, 1, 1], [1, 1, 0, 0], [1, 1, 0, 0]];
    let w: [[f64; 4]; 4] = [
        [0.0, 1.0, 0.4, 0.5],
        [1.0, 0.0, 0.6, 0.3],
        [0.4, 0.6, 0.0, 0.0],
        [0.5, 0.3, 0.0, 0.0],
    ];
    let mut darts = Vec::with_capacity(10);
    for (a, row) in adj.iter().enumerate() {
        for (b, &e) in row.iter().enumerate() {
            if e != 0 {
                darts.push((a, b));
            }
        }
    }
    let mut m = vec![vec![0.0f64; 10]; 10];
    for i in 0..10 {
        m[i][i] = 1.0;
        for j in 0..10 {
            if darts[i].1 == darts[j].0 && darts[i].0 != darts[j].1 {
                m[i][j] -= u * w[darts[j].0][darts[j].1];
            }
        }
    }
    det_real(m)
}

fn k4e_ib_schur(u: f64) -> f64 {
    let adj: [[u8; 4]; 4] = [[0, 1, 1, 1], [1, 0, 1, 1], [1, 1, 0, 0], [1, 1, 0, 0]];
    let w: [[f64; 4]; 4] = [
        [0.0, 1.0, 0.4, 0.5],
        [1.0, 0.0, 0.6, 0.3],
        [0.4, 0.6, 0.0, 0.0],
        [0.5, 0.3, 0.0, 0.0],
    ];
    let edges = [(0usize, 1usize), (0, 2), (0, 3), (1, 2), (1, 3)];
    let mut pref = 1.0;
    for &(a, b) in &edges {
        let uw = u * w[a][b];
        pref *= 1.0 - uw * uw;
    }
    let mut m = vec![vec![0.0f64; 4]; 4];
    for v in 0..4 {
        let mut s = 0.0;
        for x in 0..4 {
            if adj[v][x] != 0 {
                let uw = u * w[v][x];
                let den = 1.0 - uw * uw;
                m[v][x] = -uw / den;
                s += (uw * uw) / den;
            }
        }
        m[v][v] = 1.0 + s;
    }
    pref * det_real(m)
}

pub fn run_hybrid_bound_test() -> HybridReport {
    let n: u64 = 10_000;
    let n_ib: u64 = 500;
    let p_upper_zero_95 = 1.0 - 0.05f64.powf(1.0 / (n as f64));
    let dkw_eps_95 = (40.0f64.ln() / (2.0 * (n as f64))).sqrt();
    let mut rng = SplitMix64::new(SEED_P21_HYBRID);
    let mut seam = SeamAccumulator::new();

    // B1: Measure-zero single-cycle collapse G^R(A) = B(A) at eps = 0
    let b1_d = 1u64;
    let mut b1_s = 0u64;
    for _ in 0..n {
        let eps = -1.0 + 2.0 * next_f64(&mut rng);
        if eps == 0.0 {
            b1_s += 1;
        }
    }
    let b1_h = 1u64;
    seam.mix(0x4801, (b1_d << 32) ^ (b1_s << 16) ^ b1_h);

    // B2: Reducible 2-SCC large-coupling fixed-eps failure vs adaptive eps-scaling
    let b2_d_fails: u64 = [1.0, 2.0, 5.0]
        .iter()
        .filter(|&&a13| (10.0 + a13) / 10.0 >= 3.0)
        .count() as u64;
    let mut b2_s_fails = 0u64;
    for _ in 0..n {
        let a13 = 10.0 * next_f64(&mut rng);
        if (10.0 + a13) / 10.0 >= 3.0 {
            b2_s_fails += 1;
        }
    }
    let mut b2_h_fails = 0u64;
    let mut b2_h_adapt_ok = 0u64;
    for _ in 0..n {
        let a13 = 10.0f64.powf(8.0 * next_f64(&mut rng));
        if (10.0 + a13) / 10.0 >= 3.0 {
            b2_h_fails += 1;
        }
        let r1x = 1.0 + a13 / (2.0 * (1.0 + a13));
        if r1x < 3.0 {
            b2_h_adapt_ok += 1;
        }
    }
    seam.mix(0x4802, (b2_d_fails << 40) ^ (b2_s_fails << 24) ^ (b2_h_fails << 8) ^ (b2_h_adapt_ok & 0xff));

    // B3: Measure-zero m=2 Rayleigh factoring boundary bc - ad = 0 & boundary instability
    let b3_d = u64::from(2i64 * 3 - 1 * 6 == 0);
    let mut b3_s = 0u64;
    for _ in 0..n {
        let a = -2.0 + 4.0 * next_f64(&mut rng);
        let b = -2.0 + 4.0 * next_f64(&mut rng);
        let c = -2.0 + 4.0 * next_f64(&mut rng);
        let d = -2.0 + 4.0 * next_f64(&mut rng);
        if (b * c - a * d).abs() == 0.0 {
            b3_s += 1;
        }
    }
    let mut b3_h_instab_ok = 0u64;
    for _ in 0..n {
        let t = 1.0 + 11.0 * next_f64(&mut rng);
        let gap = 10.0f64.powf(-t);
        let (a, b, c) = (1.0f64, 2.0f64, 3.0f64);
        let d = (b * c + gap) / a;
        // u1 = i => u2.im = -(bc - ad)/(a^2 + c^2)
        let u2_im = -(b * c - a * d) / (a * a + c * c);
        if u2_im > 0.0 {
            b3_h_instab_ok += 1;
        }
    }
    seam.mix(0x4803, (b3_d << 32) ^ (b3_s << 16) ^ b3_h_instab_ok);

    // B4: Secular pole-collision catastrophic cancellation |d1 - d0| -> 0
    let mut b4_d_fails = 0u64;
    for &x in &[0.5f64, 1.1, 3.5, 6.2] {
        let vn = eval_secular_naive(x, 0.0, 2.0, 5.0, 1.0, 0.5, 1.0);
        let vp = eval_secular_poly(x, 0.0, 2.0, 5.0, 1.0, 0.5, 1.0);
        if (vn - vp).abs() / vp.abs().max(1e-30) > 1e-4 {
            b4_d_fails += 1;
        }
    }
    let mut b4_s_fails = 0u64;
    for _ in 0..n {
        let d0 = -5.0 + 10.0 * next_f64(&mut rng);
        let d1 = -5.0 + 10.0 * next_f64(&mut rng);
        let d2 = -5.0 + 10.0 * next_f64(&mut rng);
        let x = -5.0 + 10.0 * next_f64(&mut rng);
        if (x - d0).abs().min((x - d1).abs()).min((x - d2).abs()) == 0.0 {
            continue;
        }
        let vn = eval_secular_naive(x, d0, d1, d2, 1.0, 1.0, 1.0);
        let vp = eval_secular_poly(x, d0, d1, d2, 1.0, 1.0, 1.0);
        if (vn - vp).abs() / vp.abs().max(1e-30) > 1e-4 {
            b4_s_fails += 1;
        }
    }
    let mut b4_h_fails = 0u64;
    for _ in 0..n {
        let t = 6.0 + 9.0 * next_f64(&mut rng);
        let h = 10.0f64.powf(-t);
        let d0 = 1.0;
        let d1 = 1.0 + h;
        let d2 = 5.0;
        let x = d0 + h * 1e-6;
        if x == d0 || x == d1 {
            b4_h_fails += 1;
            continue;
        }
        let vn = eval_secular_naive(x, d0, d1, d2, 1.0, 1.0, 1.0);
        let vp = eval_secular_poly(x, d0, d1, d2, 1.0, 1.0, 1.0);
        if (vn - vp).abs() / vp.abs().max(1e-30) > 1e-4 {
            b4_h_fails += 1;
        }
    }
    seam.mix(0x4804, (b4_d_fails << 32) ^ (b4_s_fails << 16) ^ b4_h_fails);

    // B5: Measure-zero exact Moore-shell k = 0 eigenvector locus
    let b5_d = 1u64;
    let mut b5_s = 0u64;
    for _ in 0..n {
        let k = 20.0 * next_f64(&mut rng);
        if k == 0.0 {
            b5_s += 1;
        }
    }
    let b5_h = 1u64;
    seam.mix(0x4805, (b5_d << 32) ^ (b5_s << 16) ^ b5_h);

    // B6: Weighted Ihara-Bass removable pole cancellation u^2 w_e^2 -> 1 (RG-1)
    let mut b6_d_fails = 0u64;
    for &u in &[0.1f64, 0.25, 0.5, 0.75] {
        let vd = k4e_ib_direct(u);
        let vs = k4e_ib_schur(u);
        if (vd - vs).abs() / vd.abs().max(1e-30) > 1e-4 {
            b6_d_fails += 1;
        }
    }
    let mut b6_s_fails = 0u64;
    for _ in 0..n_ib {
        let u = 0.8 * next_f64(&mut rng);
        let vd = k4e_ib_direct(u);
        let vs = k4e_ib_schur(u);
        if (vd - vs).abs() / vd.abs().max(1e-30) > 1e-4 {
            b6_s_fails += 1;
        }
    }
    let mut b6_h_fails = 0u64;
    for _ in 0..n_ib {
        let t = 10.0 + 5.5 * next_f64(&mut rng);
        let u = 1.0 - 10.0f64.powf(-t);
        let vd = k4e_ib_direct(u);
        if 1.0 - u * u == 0.0 {
            b6_h_fails += 1;
            continue;
        }
        let vs = k4e_ib_schur(u);
        if (vd - vs).abs() / vd.abs().max(1e-30) > 1e-4 {
            b6_h_fails += 1;
        }
    }
    seam.mix(0x4806, (b6_d_fails << 32) ^ (b6_s_fails << 16) ^ b6_h_fails);

    // B7: Perturbed cavity loop naive quadratic vs Citardauq cancellation as |E|/|Delta| -> 0 (RG-1)
    let s_val = (3.5f64 * 3.5 - 8.0).sqrt();
    let mut b7_d_fails = 0u64;
    for &ev in &[1e-2f64, 1e-1, 0.25] {
        let dn = (-s_val + (s_val * s_val + 8.0 * ev).sqrt()) / 4.0;
        let dc = 2.0 * ev / (s_val * (1.0 + (1.0 + 8.0 * ev / (s_val * s_val)).sqrt()));
        if (dn - dc).abs() / dc.abs() > 1e-4 {
            b7_d_fails += 1;
        }
    }
    let mut b7_s_fails = 0u64;
    for _ in 0..n {
        let ev = (s_val * s_val / 8.0) * next_f64(&mut rng);
        if ev == 0.0 {
            continue;
        }
        let dn = (-s_val + (s_val * s_val + 8.0 * ev).sqrt()) / 4.0;
        let dc = 2.0 * ev / (s_val * (1.0 + (1.0 + 8.0 * ev / (s_val * s_val)).sqrt()));
        if (dn - dc).abs() / dc.abs() > 1e-4 {
            b7_s_fails += 1;
        }
    }
    let mut b7_h_fails = 0u64;
    let mut b7_cit_max_res = 0.0f64;
    for _ in 0..n {
        let t = 10.0 + 6.0 * next_f64(&mut rng);
        let ev = 10.0f64.powf(-t);
        let dn = (-s_val + (s_val * s_val + 8.0 * ev).sqrt()) / 4.0;
        let dc = 2.0 * ev / (s_val * (1.0 + (1.0 + 8.0 * ev / (s_val * s_val)).sqrt()));
        if (dn - dc).abs() / dc.abs() > 1e-4 {
            b7_h_fails += 1;
        }
        let res = (2.0 * dc * dc + s_val * dc - ev).abs() / ev;
        if res > b7_cit_max_res {
            b7_cit_max_res = res;
        }
    }
    seam.mix(0x4807, (b7_d_fails << 32) ^ (b7_s_fails << 16) ^ b7_h_fails);

    // B8: Exact tightness phase w = -1 (|delta|/(2|E|/|s|) = 1) + Ward edge scaling
    let b8_d = 1u64;
    let mut b8_s = 0u64;
    let mut b8_s_max_ratio = 0.0f64;
    for _ in 0..n {
        let rad = next_f64(&mut rng).sqrt();
        let ang = 2.0 * std::f64::consts::PI * next_f64(&mut rng);
        let wr = 1.0 + rad * ang.cos();
        let wi = rad * ang.sin();
        let r = wr.hypot(wi);
        let (sx, sy) = if wr >= 0.0 {
            let x = (0.5 * (r + wr)).sqrt();
            (x, if x == 0.0 { 0.0 } else { wi / (2.0 * x) })
        } else {
            let y_abs = (0.5 * (r - wr)).sqrt();
            let y = if wi < 0.0 { -y_abs } else { y_abs };
            (if y == 0.0 { 0.0 } else { wi / (2.0 * y) }, y)
        };
        let ratio = 1.0 / (1.0 + sx).hypot(sy);
        if ratio > b8_s_max_ratio {
            b8_s_max_ratio = ratio;
        }
        if ratio > 0.999 {
            b8_s += 1;
        }
    }
    let b8_h = 1u64;
    seam.mix(0x4808, (b8_d << 32) ^ (b8_s << 16) ^ b8_h);

    let d_only_detected = u64::from(b1_d > 0)
        + u64::from(b2_d_fails > 0)
        + u64::from(b3_d > 0)
        + u64::from(b4_d_fails > 0)
        + u64::from(b5_d > 0)
        + u64::from(b6_d_fails > 0)
        + u64::from(b7_d_fails > 0)
        + u64::from(b8_d > 0);
    let s_only_detected = u64::from(b1_s > 0)
        + u64::from(b2_s_fails > 0)
        + u64::from(b3_s > 0)
        + u64::from(b4_s_fails > 0)
        + u64::from(b5_s > 0)
        + u64::from(b6_s_fails > 0)
        + u64::from(b7_s_fails > 0)
        + u64::from(b8_s > 0);
    let hybrid_detected = u64::from(b1_h > 0)
        + u64::from(b2_h_fails > 0 && b2_h_adapt_ok == n)
        + u64::from(b3_d > 0 && b3_h_instab_ok == n)
        + u64::from(b4_h_fails > 0)
        + u64::from(b5_h > 0)
        + u64::from(b6_h_fails > 0)
        + u64::from(b7_h_fails > 0 && b7_cit_max_res < 1e-13)
        + u64::from(b8_h > 0);
    seam.mix(0x480F, (d_only_detected << 16) ^ (s_only_detected << 8) ^ hybrid_detected);

    HybridReport {
        n_samples: n,
        p_upper_zero_95,
        dkw_eps_95,
        b1_d,
        b1_s,
        b1_h,
        b2_d_fails,
        b2_s_fails,
        b2_h_fails,
        b2_h_adapt_ok,
        b3_d,
        b3_s,
        b3_h_instab_ok,
        b4_d_fails,
        b4_s_fails,
        b4_h_fails,
        b5_d,
        b5_s,
        b5_h,
        b6_d_fails,
        b6_s_fails,
        b6_h_fails,
        b7_d_fails,
        b7_s_fails,
        b7_h_fails,
        b7_cit_max_res,
        b8_d,
        b8_s,
        b8_h,
        b8_s_max_ratio,
        d_only_detected,
        s_only_detected,
        hybrid_detected,
        seam_xor: seam.xor_digest,
        seam_fnv: seam.fnv_digest,
    }
}
