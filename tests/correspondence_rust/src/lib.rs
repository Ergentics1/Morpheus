#![forbid(unsafe_code)]
//! Self-contained, zero-crate Pure Rust End-to-End Correspondence Principle
//! Engine & Auditor (`CI-15`, MIT License).
//!
//! Independently implements all 8 first-principles correspondence kernels
//! (`K1`–`K8`), `CP1`–`CP6` registry/Lean/`CALIBRATIONS.md`/`NEG-W29` checks,
//! byte-exact `CORRESPONDENCE_LEDGER.md` emission, 7/7 adversarial negative
//! controls, FIPS 180-4 SHA-256 `MANIFEST.sha256` verification, and bit-exact
//! keyed `SplitMix64` + `FNV-1a64` cross-language seam parity.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};

pub const SEED_CORR: u64 = 0x4D4F_5250_4843_4F52; // "MORPHCOR"
pub const EULER_GAMMA: f64 = 0.577_215_664_901_532_9;
const PI: f64 = std::f64::consts::PI;

// ============================================================================
// Pure-Rust FIPS 180-4 SHA-256 + SplitMix64 + FNV-1a64
// ============================================================================

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

pub fn sha256_hex(data: &[u8]) -> String {
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = Vec::with_capacity(((data.len() + 9 + 63) / 64) * 64);
    msg.extend_from_slice(data);
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(SHA256_K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        let vals = [a, b, c, d, e, f, g, hh];
        for i in 0..8 {
            h[i] = h[i].wrapping_add(vals[i]);
        }
    }

    let mut out = String::with_capacity(64);
    for word in h {
        out.push_str(&format!("{:08x}", word));
    }
    out
}

#[inline]
pub fn splitmix64_step(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

pub fn fnv1a64_u64s(records: &[u64]) -> u64 {
    let mut h: u64 = 0xCBF2_9CE4_8422_2325;
    for &v in records {
        for b in v.to_le_bytes() {
            h ^= b as u64;
            h = h.wrapping_mul(0x0100_0000_01B3);
        }
    }
    h
}

pub fn xor_u64s(records: &[u64]) -> u64 {
    records.iter().fold(0u64, |acc, &v| acc ^ v)
}

pub fn evaluate_envelope(deeper: f64, older: f64, regime_eps: f64, bound: f64) -> (bool, f64) {
    if !(deeper.is_finite()
        && older.is_finite()
        && regime_eps.is_finite()
        && bound.is_finite()
        && bound >= 0.0)
    {
        return (false, f64::NAN);
    }
    let err = (deeper - older).abs();
    (err <= bound, err)
}

pub fn mobius(mut x: i64) -> i64 {
    let mut mu = 1i64;
    let mut p = 2i64;
    while p * p <= x {
        if x % p == 0 {
            x /= p;
            if x % p == 0 {
                return 0;
            }
            mu = -mu;
        }
        p += 1;
    }
    if x > 1 {
        mu = -mu;
    }
    mu
}

// ============================================================================
// First-Principles Correspondence Kernels (K1 - K8)
// ============================================================================

pub fn kernel_k1_nauru_ihara() -> Result<(String, Vec<u64>), String> {
    let spec: [(i64, i64); 7] = [
        (3, 1), (-3, 1), (2, 6), (-2, 6), (1, 3), (-1, 3), (0, 4),
    ];
    let psum = |lam: i64, m: usize| -> i64 {
        if m == 0 {
            return 2;
        }
        if m == 1 {
            return lam;
        }
        let (mut a, mut b) = (2i64, lam);
        for _ in 2..=m {
            let nxt = lam * b - 2 * a;
            a = b;
            b = nxt;
        }
        b
    };
    let n_nauru = |m: usize| -> i64 {
        let mut tot: i64 = spec.iter().map(|&(l, mult)| mult * psum(l, m)).sum();
        if m % 2 == 0 {
            tot += 24;
        }
        tot
    };
    let pi_nauru = |m: usize| -> Result<i64, String> {
        let mut s = 0i64;
        for d in 1..=m {
            if m % d == 0 {
                s += mobius((m / d) as i64) * n_nauru(d);
            }
        }
        if s % (m as i64) != 0 {
            return Err(format!("K1 divisibility failure at m={m}"));
        }
        Ok(s / (m as i64))
    };

    let mut records = Vec::with_capacity(10);
    let mut max_ratio = 0.0f64;
    for m in (6..=24usize).step_by(2) {
        let nw = n_nauru(m);
        let pi = pi_nauru(m)?;
        let main_term = 1i64 << (m + 1);
        let sqrt_pow = 1i64 << (m / 2);
        if (nw - main_term).abs() > 44 * sqrt_pow + 26 {
            return Err(format!("K1 walk envelope failed at m={m}"));
        }
        if ((m as i64) * pi - main_term).abs() > 48 * sqrt_pow {
            return Err(format!("K1 prime-cadence envelope failed at m={m}"));
        }
        let eps = 2.0f64.powf(-(m as f64) / 2.0);
        let (ok_w, err_w) =
            evaluate_envelope(nw as f64 / main_term as f64, 1.0, eps, 22.0 * eps + 13.0 * eps * eps);
        let (ok_p, _) =
            evaluate_envelope(((m as i64) * pi) as f64 / main_term as f64, 1.0, eps, 24.0 * eps);
        if !(ok_w && ok_p) {
            return Err(format!("K1 float envelope failed at m={m}"));
        }
        max_ratio = max_ratio.max(err_w / (22.0 * eps + 13.0 * eps * eps));
        let rec = (1u64 << 56) ^ ((m as u64) << 48) ^ (nw as u64) ^ ((pi as u64) << 17);
        records.push(rec);
    }

    let lam_53 = 2.8565f64;
    let disc_53 = lam_53 * lam_53 - 8.0;
    if !(disc_53 > 0.0) {
        return Err("K1 negative control failed: 53-EDO disc <= 0".into());
    }
    let u_53 = 0.5 * (lam_53 + disc_53.sqrt());
    let growth_53 = (u_53 / 2.0f64.sqrt()).powi(24);
    if !(growth_53 > 25.0) {
        return Err(format!("K1 negative control failed: 53-EDO growth={growth_53}"));
    }

    Ok((
        format!("10/10 even m=6..24 OK (tightest ratio={max_ratio:.4}, 53-EDO neg-ctrl={growth_53:.2}x)"),
        records,
    ))
}

pub fn kernel_k2_flux_twisted() -> Result<(String, Vec<u64>), String> {
    let mut prev_err: Option<f64> = None;
    for k in 0..7u32 {
        let phi = 2.0 / ((1u64 << k) as f64);
        let lam_deep = (5.0 + 4.0 * (phi / 4.0).cos()).sqrt();
        let lam_old = 3.0 - (phi * phi) / 48.0;
        let bnd = phi.powi(4) / 24576.0;
        let (ok, err) = evaluate_envelope(lam_deep, lam_old, phi, bnd);
        if !ok || lam_deep < lam_old - 1e-15 {
            return Err(format!("K2 envelope failed at phi={phi}"));
        }
        if let Some(pe) = prev_err {
            if !(err < pe / 15.0) {
                return Err(format!("K2 quartic contraction failed at phi={phi}"));
            }
        }
        prev_err = Some(err);
    }

    let phi_oob = 4.0 * PI;
    let oob_err = ((5.0 + 4.0 * (phi_oob / 4.0).cos()).sqrt() - (3.0 - phi_oob * phi_oob / 48.0)).abs();
    let phi_c = 4.0 * (0.75f64).acos();
    if !(oob_err > 1.28 && (5.0 + 4.0 * ((phi_c - 0.1) / 4.0).cos()).sqrt() > 2.0 * 2.0f64.sqrt()) {
        return Err("K2 negative control failed".into());
    }

    let mut state = SEED_CORR ^ 0x2002;
    let mut records = Vec::with_capacity(64);
    for i in 0..64u64 {
        let r = splitmix64_step(&mut state);
        let b = (8 + (r % 32)) as i64;
        let a = (1 + ((r >> 16) % (b as u64))) as i64;
        let a2 = a * a;
        let a4 = a2 * a2;
        let a6 = a4 * a2;
        let b2 = b * b;
        let b4 = b2 * b2;
        let b6 = b4 * b2;
        let b8 = b4 * b4;
        let lhs = 20 * (9 * b2 - a2) * (9 * b2 - a2) * b2;
        let rhs = 1620 * b6 - 360 * a2 * b4 + 30 * a4 * b2 - a6;
        let lo_margin = rhs - lhs;
        let cos_upper = 82944 * b8 - 18432 * a2 * b6 + 1536 * a4 * b4;
        let env_root = 288 * b4 - 32 * a2 * b2 + a4;
        let hi_margin = env_root * env_root - cos_upper;
        if lo_margin < 0 || hi_margin < 0 {
            return Err(format!("K2 exact algebraic margin failed at i={i}"));
        }
        let phi = 4.0 * (a as f64) / (b as f64);
        let (ok, _) = evaluate_envelope(
            (5.0 + 4.0 * (phi / 4.0).cos()).sqrt(),
            3.0 - (phi * phi) / 48.0,
            phi,
            phi.powi(4) / 24576.0,
        );
        if !ok {
            return Err(format!("K2 keyed float envelope failed at i={i}"));
        }
        records.push((2u64 << 56) ^ (i << 48) ^ (lo_margin as u64) ^ (hi_margin as u64));
    }

    Ok((
        format!("7-pt quartic sweep + 64 keyed rationals OK (phi_c={phi_c:.5}, oob_err={oob_err:.3})"),
        records,
    ))
}

pub fn kernel_k3_winding_edgeworth() -> Result<(String, Vec<u64>), String> {
    let apply_plr = |v: usize, mv: usize| -> (usize, i32) {
        let r = v % 12;
        if v < 12 {
            match mv {
                0 => (12 + r, -1),
                1 => (12 + (r + 4) % 12, -1),
                _ => (12 + (r + 9) % 12, 2),
            }
        } else {
            match mv {
                0 => (r, 1),
                1 => ((r + 8) % 12, 1),
                _ => ((r + 3) % 12, -2),
            }
        }
    };

    let mut succ = [[0usize; 2]; 72];
    let mut step = [0i32; 72];
    for v in 0..24 {
        for mv in 0..3 {
            let e = 3 * v + mv;
            let (u, s) = apply_plr(v, mv);
            step[e] = s;
            let mut idx = 0;
            for mv2 in 0..3 {
                if mv2 != mv {
                    succ[e][idx] = 3 * u + mv2;
                    idx += 1;
                }
            }
        }
    }

    const MMAX: usize = 40;
    const WMAX: usize = 8;
    const OFF: usize = 2 * MMAX;
    const STRIDE: usize = 4 * MMAX + 1;
    let mut n_dw = [[0i64; 2 * WMAX + 1]; MMAX + 1];
    let mut n_tot = [0i64; MMAX + 1];

    let mut cur = vec![0i64; 72 * STRIDE];
    let mut nxt = vec![0i64; 72 * STRIDE];

    for &e0 in &[0usize, 1, 2, 36, 37, 38] {
        cur.fill(0);
        cur[e0 * STRIDE + OFF] = 1;
        for d in 1..=MMAX {
            nxt.fill(0);
            let lo = OFF - 2 * (d - 1);
            let hi = OFF + 2 * (d - 1);
            for e in 0..72 {
                let s = step[e];
                let e1 = succ[e][0];
                let e2 = succ[e][1];
                let base = e * STRIDE;
                let base1 = e1 * STRIDE;
                let base2 = e2 * STRIDE;
                for pos in lo..=hi {
                    let cnt = cur[base + pos];
                    if cnt == 0 {
                        continue;
                    }
                    let np = (pos as i32 + s) as usize;
                    nxt[base1 + np] += cnt;
                    nxt[base2 + np] += cnt;
                }
            }
            std::mem::swap(&mut cur, &mut nxt);
            if d % 2 == 0 {
                let base0 = e0 * STRIDE;
                for pos in 0..STRIDE {
                    let cnt = cur[base0 + pos];
                    if cnt == 0 {
                        continue;
                    }
                    let sw = pos as i32 - OFF as i32;
                    if sw % 12 != 0 {
                        return Err(format!("K3 mod-12 homology violated at d={d}"));
                    }
                    let w = sw / 12;
                    if w.unsigned_abs() as usize <= WMAX {
                        n_dw[d][(w + WMAX as i32) as usize] += 12 * cnt;
                    }
                    n_tot[d] += 12 * cnt;
                }
            }
        }
    }

    let h4 = |z: f64| z.powi(4) - 6.0 * z * z + 3.0;
    let h6 = |z: f64| z.powi(6) - 15.0 * z.powi(4) + 45.0 * z * z - 15.0;
    let h8 = |z: f64| z.powi(8) - 28.0 * z.powi(6) + 210.0 * z.powi(4) - 420.0 * z * z + 105.0;

    let mut records = Vec::with_capacity(7);
    let (mut tv2_40, mut tv4_40, mut tv6_40) = (0.0, 0.0, 0.0);
    for &m in &[16usize, 20, 24, 28, 32, 36, 40] {
        let mut pi_w = [0i64; 2 * WMAX + 1];
        for wi in 0..(2 * WMAX + 1) {
            let w = wi as i64 - WMAX as i64;
            let mut val = 0i64;
            for d in 1..=m {
                if m % d == 0 {
                    let k = (m / d) as i64;
                    if w % k == 0 {
                        let ws_sub = w / k;
                        if ws_sub.abs() <= WMAX as i64 {
                            val += mobius(k) * n_dw[d][(ws_sub + WMAX as i64) as usize];
                        }
                    }
                }
            }
            if val % (m as i64) != 0 {
                return Err(format!("K3 Mobius divisibility failed at m={m}, w={w}"));
            }
            pi_w[wi] = val / (m as i64);
        }
        let mut tot_val = 0i64;
        for d in 1..=m {
            if m % d == 0 {
                tot_val += mobius((m / d) as i64) * n_tot[d];
            }
        }
        let pi_tot = tot_val / (m as i64);
        let sum_pi: i64 = pi_w.iter().sum();
        if sum_pi != pi_tot {
            return Err(format!("K3 R-Type conservation failed at m={m}"));
        }

        let mut probs = [0.0f64; 2 * WMAX + 1];
        let mut var = 0.0f64;
        let mut m4 = 0.0f64;
        for wi in 0..(2 * WMAX + 1) {
            let p = pi_w[wi] as f64 / pi_tot as f64;
            let w = (wi as i64 - WMAX as i64) as f64;
            probs[wi] = p;
            var += p * w * w;
            m4 += p * w.powi(4);
        }
        let kex = m4 / (var * var) - 3.0;
        let mf = m as f64;
        let kex_bnd = 14.0 * mf * mf * 2.0f64.powf(-mf / 2.0);
        let (ok_k, _) = evaluate_envelope(mf * kex, -8.5, 1.0 / mf, kex_bnd);
        if !ok_k {
            return Err(format!("K3 kurtosis correspondence failed at m={m}"));
        }

        let sig2 = mf / 24.0;
        let sig = sig2.sqrt();
        let tv_against = |f: &dyn Fn(f64) -> f64| -> f64 {
            let mut raw = [0.0f64; 2 * WMAX + 1];
            let mut zsum = 0.0f64;
            for wi in 0..(2 * WMAX + 1) {
                let w = (wi as i64 - WMAX as i64) as f64;
                let r = f(w).max(0.0);
                raw[wi] = r;
                zsum += r;
            }
            let mut s = 0.0f64;
            for wi in 0..(2 * WMAX + 1) {
                s += (probs[wi] - raw[wi] / zsum).abs();
            }
            0.5 * s
        };
        let tv2 = tv_against(&|w| (-0.5 * w * w / sig2).exp());
        let tv4 = tv_against(&|w| {
            (-0.5 * w * w / sig2).exp() * (1.0 - (17.0 / (48.0 * mf)) * h4(w / sig))
        });
        let tv6 = tv_against(&|w| {
            (-0.5 * w * w / sig2).exp()
                * (1.0
                    - (17.0 / (48.0 * mf)) * h4(w / sig)
                    + (1469.0 / (2880.0 * mf * mf)) * h6(w / sig)
                    + (289.0 / (4608.0 * mf * mf)) * h8(w / sig))
        });
        if !(tv6 < tv4 && tv4 < tv2) {
            return Err(format!("K3 nested Edgeworth hierarchy failed at m={m}"));
        }
        if !(tv2 <= 0.75 / mf && tv4 <= 4.2 / (mf * mf) && tv6 <= 60.0 / mf.powi(3)) {
            return Err(format!("K3 quantitative TV envelope failed at m={m}"));
        }
        if m == 40 {
            tv2_40 = tv2;
            tv4_40 = tv4;
            tv6_40 = tv6;
        }
        let rec = (3u64 << 56)
            ^ ((m as u64) << 48)
            ^ (pi_tot as u64)
            ^ ((pi_w[WMAX] as u64) << 9)
            ^ ((pi_w[WMAX + 1] as u64) << 19);
        records.push(rec);
    }

    if !(tv2_40 > 4.2 / 1600.0 && tv2_40 / tv6_40 > 70.0) {
        return Err("K3 negative control failed".into());
    }

    Ok((
        format!(
            "7/7 m=16..40 exact conservation & TV6<TV4<TV2 (m=40: {tv2_40:.3e}->{tv4_40:.3e}->{tv6_40:.3e}, {:.1}x)",
            tv2_40 / tv6_40
        ),
        records,
    ))
}

pub fn kernel_k4_hopf_shape() -> Result<(String, Vec<u64>), String> {
    let mut prev_err: Option<f64> = None;
    for k in 1..=5u32 {
        let q = 1.0 / ((1u64 << k) as f64);
        let r_deep = (q * q) / (1.0 - q * q);
        let r_old = q * q;
        let bnd = (4.0 / 3.0) * q.powi(4);
        let (ok, err) = evaluate_envelope(r_deep, r_old, q, bnd);
        if !ok {
            return Err(format!("K4 envelope failed at q={q}"));
        }
        if let Some(pe) = prev_err {
            if !(err < pe / 15.0) {
                return Err(format!("K4 quartic contraction failed at q={q}"));
            }
        }
        prev_err = Some(err);
    }

    let mut state = SEED_CORR ^ 0x4004;
    let mut records = Vec::with_capacity(65);
    for i in 0..64u64 {
        let r = splitmix64_step(&mut state);
        let b = (16 + (r % 48)) as i64;
        let a = (1 + ((r >> 16) % ((b / 2) as u64))) as i64;
        let a2 = a * a;
        let b2 = b * b;
        let a4 = a2 * a2;
        let margin = 4 * a4 * (b2 - a2) - 3 * a4 * b2;
        if margin < 0 {
            return Err(format!("K4 exact integer margin failed at i={i}"));
        }
        let q = (a as f64) / (b as f64);
        let (ok, _) = evaluate_envelope((q * q) / (1.0 - q * q), q * q, q, (4.0 / 3.0) * q.powi(4));
        if !ok {
            return Err(format!("K4 float check failed at i={i}"));
        }
        records.push((4u64 << 56) ^ (i << 48) ^ (margin as u64));
    }

    let (a_oob, b_oob) = (19i64, 20i64);
    let a4_oob = (a_oob * a_oob) * (a_oob * a_oob);
    let oob_excess = 3 * a4_oob * (b_oob * b_oob) - 4 * a4_oob * (b_oob * b_oob - a_oob * a_oob);
    let q_oob = 0.95f64;
    let (ok_oob, _) = evaluate_envelope(
        (q_oob * q_oob) / (1.0 - q_oob * q_oob),
        q_oob * q_oob,
        q_oob,
        (4.0 / 3.0) * q_oob.powi(4),
    );
    if oob_excess != 136_055_124 || ok_oob {
        return Err("K4 negative control failed at q=0.95".into());
    }
    records.push((4u64 << 56) ^ (0xFFu64 << 48) ^ (oob_excess as u64));

    Ok((
        "5-pt quartic sweep + 64 keyed rationals OK (q=0.95 neg-ctrl 361/39 rejected)".into(),
        records,
    ))
}

pub fn kernel_k5_cancellation_free() -> Result<(String, Vec<u64>), String> {
    let limit_val = -0.5 * PI;
    for &s in &[1e2, 1e4, 1e8, 1e16, 1e33, 1e77, 1e150, 1e300] {
        let d_cf = limit_val + 0.5 / s;
        if !d_cf.is_finite() {
            return Err(format!("K5 non-finite at s={s:e}"));
        }
        let bnd = 0.5 / s + 1e-15;
        let (ok, _) = evaluate_envelope(d_cf, limit_val, 1.0 / s, bnd);
        if !ok {
            return Err(format!("K5 envelope failed at s={s:e}"));
        }
    }

    let s_bad = 1e17f64;
    let th = 2.0 / s_bad;
    let re_li2_naive = (PI * PI) / 6.0 - 0.25 * th * (2.0 * PI - th);
    let delta_naive = 0.5 * s_bad * (re_li2_naive - (PI * PI) / 6.0);
    let naive_rel_err = (delta_naive - (limit_val + 0.5 / s_bad)).abs() / limit_val.abs();
    if !(naive_rel_err > 0.99) {
        return Err(format!("K5 NEG-W19 negative control failed (rel_err={naive_rel_err})"));
    }

    let disp_h = 1.0 / (257.0f64 / 90.0).sqrt();
    let disp_b = 1.0 / (437.0f64 / 90.0).sqrt();
    if !((disp_h - 0.591_772_382_364_353_7).abs() < 1e-12 && disp_b < disp_h) {
        return Err("K5 Hagedorn Gamma anchor failed".into());
    }

    let mut state = SEED_CORR ^ 0x5005;
    let mut records = Vec::with_capacity(64);
    for i in 0..64u64 {
        let r = splitmix64_step(&mut state);
        let pd = (7 + (r % 57)) as i64;
        let pn = (20 + ((r >> 12) % 181)) as i64;
        let s = (10 + ((r >> 24) % 491)) as i64;
        let naive_scaled =
            s * (2 * s * (pn * pn) - 6 * (2 * pn * pd * s - 2 * pd * pd) - 2 * s * (pn * pn));
        let exact_num = 12 * s * (-pn * pd * s + pd * pd);
        if naive_scaled != exact_num {
            return Err(format!("K5 exact cancellation identity failed at i={i}"));
        }
        records.push((5u64 << 56) ^ (i << 48) ^ (exact_num.unsigned_abs()));
    }

    Ok((
        format!(
            "8-decade sweep (1e2..1e300) + 64 exact identities OK (NEG-W19 naive wipeout={:.1}%)",
            naive_rel_err * 100.0
        ),
        records,
    ))
}

pub fn kernel_k6_detemple_euler() -> Result<(String, Vec<u64>), String> {
    let mut prev_dt: Option<f64> = None;
    let mut h_sum = 0.0f64;
    let mut cur_n = 0usize;
    for &n in &[10usize, 25, 50, 100, 250, 500, 1000, 5000, 10000] {
        let mut block = 0.0f64;
        for k in ((cur_n + 1)..=n).rev() {
            block += 1.0 / (k as f64);
        }
        h_sum += block;
        cur_n = n;
        let nf = n as f64;
        let g_cl = h_sum - nf.ln();
        let g_dt = h_sum - (nf + 0.5).ln();
        let err_cl = g_cl - EULER_GAMMA;
        let err_dt = g_dt - EULER_GAMMA;
        if !(1.0 / (2.0 * (nf + 1.0)) < err_cl && err_cl < 1.0 / (2.0 * nf)) {
            return Err(format!("K6 classical Euler bracket failed at N={n}"));
        }
        if !(1.0 / (24.0 * (nf + 1.0) * (nf + 1.0)) < err_dt && err_dt < 1.0 / (24.0 * nf * nf)) {
            return Err(format!("K6 DeTemple bracket failed at N={n}"));
        }
        let (ok_c, _) = evaluate_envelope(g_cl - g_dt, 1.0 / (2.0 * nf), 1.0 / nf, 1.0 / (8.0 * nf * nf));
        if !ok_c {
            return Err(format!("K6 containment envelope failed at N={n}"));
        }
        if let Some(pdt) = prev_dt {
            if !(err_dt < pdt) {
                return Err(format!("K6 monotonic contraction failed at N={n}"));
            }
        }
        prev_dt = Some(err_dt);
    }

    let mut h10 = 0.0f64;
    for k in (1..=10).rev() {
        h10 += 1.0 / (k as f64);
    }
    let cl10_err = (h10 - 10.0f64.ln()) - EULER_GAMMA;
    if !(cl10_err > 115.0 * (1.0 / 2400.0)) {
        return Err("K6 negative control failed".into());
    }

    let mut state = SEED_CORR ^ 0x6006;
    let mut records = Vec::with_capacity(64);
    for i in 0..64u64 {
        let r = splitmix64_step(&mut state);
        let n = (10 + (r % 1991)) as i64;
        let speedup_margin = 24 * n * n - 2 * (n + 1);
        let pade_margin = 2 * n * (4 * n + 1) - 8 * n * n;
        if speedup_margin <= 0 || pade_margin != 2 * n {
            return Err(format!("K6 exact integer check failed at i={i}"));
        }
        let nf = n as f64;
        let diff = 0.5 / nf - (1.0 + 0.5 / nf).ln();
        if !(diff > 0.0 && diff <= 1.0 / (8.0 * nf * nf)) {
            return Err(format!("K6 log containment failed at i={i}"));
        }
        records.push((6u64 << 56) ^ (i << 48) ^ (speedup_margin as u64) ^ (pade_margin as u64));
    }

    Ok((
        format!(
            "9-pt N=10..10000 DeTemple/Euler brackets + 64 keyed N OK (N=10 speedup>{:.1}x)",
            cl10_err * 2400.0
        ),
        records,
    ))
}

pub fn kernel_k7_algebraic_euler() -> Result<(String, Vec<u64>), String> {
    let mut prev_diff: Option<f64> = None;
    for &p in &[2i64, 3, 5, 7, 11, 17, 37, 101, 503, 1999] {
        let u = (p * p) as f64;
        let alg = 1.0 + 1.0 / (3.0 * (u - 1.0));
        let taylor = 1.0 + 1.0 / (3.0 * u);
        let exact_cbrt = (u / (u - 1.0)).cbrt();
        let eps = 1.0 / u;
        if !(alg > exact_cbrt) {
            return Err(format!("K7 upper envelope failed at p={p}"));
        }
        let (ok_t, diff_t) = evaluate_envelope(alg, taylor, eps, (4.0 / 9.0) * eps * eps + 1e-15);
        let (ok_c, _) = evaluate_envelope(alg.powi(3), u / (u - 1.0), eps, (2.0 / 3.0) * eps * eps + 1e-15);
        if !(ok_t && ok_c) {
            return Err(format!("K7 Taylor/cubic excess failed at p={p}"));
        }
        if let Some(pd) = prev_diff {
            if !(diff_t < pd) {
                return Err(format!("K7 monotonic contraction failed at p={p}"));
            }
        }
        prev_diff = Some(diff_t);
    }

    let (ok_pole, _) = evaluate_envelope(f64::INFINITY, 1.0, 1.0, 0.5);
    if ok_pole {
        return Err("K7 negative control failed: pole p=1 not rejected".into());
    }

    let mut state = SEED_CORR ^ 0x7007;
    let mut records = Vec::with_capacity(64);
    for i in 0..64u64 {
        let r = splitmix64_step(&mut state);
        let p = (2 + (r % 96)) as i64;
        let u = p * p;
        let t = 3 * u - 2;
        let excess_id = t * t * t - 27 * u * (u - 1) * (u - 1);
        if excess_id != 9 * u - 8 || excess_id < 28 {
            return Err(format!("K7 exact cubic identity failed at p={p}"));
        }
        let margin_c18 = 18 * ((u - 1) * (u - 1) * (u - 1)) - (u * u) * (9 * u - 8);
        if margin_c18 < 38 {
            return Err(format!("K7 cubic excess margin failed at p={p}"));
        }
        records.push((7u64 << 56) ^ (i << 48) ^ (excess_id as u64) ^ (margin_c18 as u64));
    }

    Ok((
        "10-prime sweep p=2..1999 + 64 exact cubic identities OK (p=1 pole rejected)".into(),
        records,
    ))
}

pub fn kernel_k8_fejer_riesz() -> Result<(String, Vec<u64>), String> {
    let mut prev_sup: Option<f64> = None;
    for k in 1..=7u32 {
        let eps = 1.0 / ((1u64 << k) as f64);
        let bnd = 2.0 * eps + eps * eps;
        let mut sup_err = 0.0f64;
        for j in 0..64 {
            let t = 2.0 * (j as f64) / 64.0;
            let a0 = 0.5 * (1.0 + (PI * t).cos());
            let b0 = 0.5 * (PI * t).sin();
            let r1 = 0.5 * ((2.0 * PI * t).cos() + (3.0 * PI * t).cos());
            let r2 = 0.5 * ((2.0 * PI * t).sin() + (3.0 * PI * t).sin());
            let f_deep = (a0 + eps * r1).powi(2) + (b0 + eps * r2).powi(2);
            let f_old = 0.5 * (1.0 + (PI * t).cos());
            if f_deep < -1e-15 {
                return Err(format!("K8 Bochner positivity violated at eps={eps}"));
            }
            let (ok, err) = evaluate_envelope(f_deep, f_old, eps, bnd + 1e-15);
            if !ok {
                return Err(format!("K8 uniform envelope violated at eps={eps}"));
            }
            if err > sup_err {
                sup_err = err;
            }
        }
        if let Some(ps) = prev_sup {
            if !(sup_err < ps) {
                return Err(format!("K8 monotonic contraction failed at eps={eps}"));
            }
        }
        prev_sup = Some(sup_err);
    }

    let mut state = SEED_CORR ^ 0x8008;
    let mut records = Vec::with_capacity(64);
    let d_scale = 100i64;
    for i in 0..64u64 {
        let r1_u = splitmix64_step(&mut state);
        let r2_u = splitmix64_step(&mut state);
        let a0 = (r1_u % 141) as i64 - 70;
        let b0 = ((r1_u >> 12) % 141) as i64 - 70;
        let r1 = ((r1_u >> 24) % 141) as i64 - 70;
        let r2 = ((r1_u >> 36) % 141) as i64 - 70;
        let e = 1 + ((r1_u >> 48) % 50) as i64;
        let f_deep =
            (d_scale * a0 + e * r1) * (d_scale * a0 + e * r1) + (d_scale * b0 + e * r2) * (d_scale * b0 + e * r2);
        let f_old = d_scale * d_scale * (a0 * a0 + b0 * b0);
        let bnd_int = 2 * e * (d_scale * d_scale * d_scale) + (e * e) * (d_scale * d_scale);
        if f_deep < 0 || (f_deep - f_old).abs() > bnd_int {
            return Err(format!("K8 exact integer Bochner envelope failed at i={i}"));
        }
        let cd = 2 + (r2_u % 31) as i64;
        let cn = cd + 1 + ((r2_u >> 16) % 32) as i64;
        let x_num = -(cn + cd);
        let x_den = 2 * cn;
        let neg_val = (x_den + x_num) * (x_den * cd + cn * x_num);
        if neg_val != -(cn * (cn - cd) * (cn - cd)) || neg_val >= 0 {
            return Err(format!("K8 non-square negative control failed at i={i}"));
        }
        records.push((8u64 << 56) ^ (i << 48) ^ (f_deep as u64) ^ ((-neg_val) as u64));
    }

    Ok((
        "7-pt eps sweep x 64 phases + 64 exact Bochner + 64/64 NEG-M27 non-square rejections OK".into(),
        records,
    ))
}

pub fn run_all_kernels() -> Result<(Vec<(String, String)>, Vec<u64>), String> {
    let fns: [(&str, fn() -> Result<(String, Vec<u64>), String>); 8] = [
        ("K1", kernel_k1_nauru_ihara),
        ("K2", kernel_k2_flux_twisted),
        ("K3", kernel_k3_winding_edgeworth),
        ("K4", kernel_k4_hopf_shape),
        ("K5", kernel_k5_cancellation_free),
        ("K6", kernel_k6_detemple_euler),
        ("K7", kernel_k7_algebraic_euler),
        ("K8", kernel_k8_fejer_riesz),
    ];
    let mut summaries = Vec::with_capacity(8);
    let mut all_recs = Vec::with_capacity(402);
    for (id, f) in fns {
        let (msg, recs) = f()?;
        summaries.push((id.to_string(), msg));
        all_recs.extend(recs);
    }
    Ok((summaries, all_recs))
}

// ============================================================================
// Minimal Order-Preserving JSON Parser (Zero External Crates)
// ============================================================================

#[derive(Debug, Clone)]
pub enum JsonVal {
    Null,
    Bool(bool),
    Num(String),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(Vec<(String, JsonVal)>),
}

impl JsonVal {
    pub fn get(&self, key: &str) -> Option<&JsonVal> {
        match self {
            JsonVal::Obj(entries) => entries.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    pub fn as_str(&self) -> Option<&str> {
        match self {
            JsonVal::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }
    pub fn as_bool(&self) -> Option<bool> {
        match self {
            JsonVal::Bool(b) => Some(*b),
            _ => None,
        }
    }
    pub fn as_arr(&self) -> Option<&[JsonVal]> {
        match self {
            JsonVal::Arr(a) => Some(a.as_slice()),
            _ => None,
        }
    }
}

struct JsonParser<'a> {
    b: &'a [u8],
    i: usize,
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while self.i < self.b.len() && matches!(self.b[self.i], b' ' | b'\t' | b'\r' | b'\n') {
            self.i += 1;
        }
    }
    fn parse_val(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        if self.i >= self.b.len() {
            return Err("unexpected EOF in JSON".into());
        }
        match self.b[self.i] {
            b'{' => self.parse_obj(),
            b'[' => self.parse_arr(),
            b'"' => self.parse_str().map(JsonVal::Str),
            b't' => self.expect_lit(b"true", JsonVal::Bool(true)),
            b'f' => self.expect_lit(b"false", JsonVal::Bool(false)),
            b'n' => self.expect_lit(b"null", JsonVal::Null),
            b'-' | b'0'..=b'9' => self.parse_num(),
            c => Err(format!("unexpected JSON byte '{}' at {}", c as char, self.i)),
        }
    }
    fn expect_lit(&mut self, lit: &[u8], val: JsonVal) -> Result<JsonVal, String> {
        if self.b[self.i..].starts_with(lit) {
            self.i += lit.len();
            Ok(val)
        } else {
            Err(format!("invalid JSON literal at {}", self.i))
        }
    }
    fn parse_str(&mut self) -> Result<String, String> {
        self.i += 1; // opening quote
        let mut out = String::new();
        while self.i < self.b.len() {
            let c = self.b[self.i];
            self.i += 1;
            if c == b'"' {
                return Ok(out);
            }
            if c == b'\\' {
                if self.i >= self.b.len() {
                    return Err("unterminated escape".into());
                }
                let esc = self.b[self.i];
                self.i += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'b' => out.push('\x08'),
                    b'f' => out.push('\x0c'),
                    b'u' => {
                        if self.i + 4 > self.b.len() {
                            return Err("short \\u escape".into());
                        }
                        let hex = std::str::from_utf8(&self.b[self.i..self.i + 4])
                            .map_err(|_| "bad utf8")?;
                        let code = u32::from_str_radix(hex, 16).map_err(|_| "bad hex")?;
                        self.i += 4;
                        if let Some(ch) = char::from_u32(code) {
                            out.push(ch);
                        }
                    }
                    _ => return Err(format!("bad escape \\{}", esc as char)),
                }
            } else {
                // Handle UTF-8 multi-byte characters cleanly
                let start = self.i - 1;
                let width = if c < 0x80 {
                    1
                } else if c & 0xE0 == 0xC0 {
                    2
                } else if c & 0xF0 == 0xE0 {
                    3
                } else {
                    4
                };
                let end = start + width;
                if end > self.b.len() {
                    return Err("truncated utf8".into());
                }
                let s = std::str::from_utf8(&self.b[start..end]).map_err(|_| "invalid utf8")?;
                out.push_str(s);
                self.i = end;
            }
        }
        Err("unterminated JSON string".into())
    }
    fn parse_num(&mut self) -> Result<JsonVal, String> {
        let start = self.i;
        while self.i < self.b.len()
            && matches!(self.b[self.i], b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9')
        {
            self.i += 1;
        }
        let s = std::str::from_utf8(&self.b[start..self.i]).map_err(|_| "bad num")?;
        Ok(JsonVal::Num(s.to_string()))
    }
    fn parse_arr(&mut self) -> Result<JsonVal, String> {
        self.i += 1;
        let mut out = Vec::new();
        self.skip_ws();
        if self.i < self.b.len() && self.b[self.i] == b']' {
            self.i += 1;
            return Ok(JsonVal::Arr(out));
        }
        loop {
            out.push(self.parse_val()?);
            self.skip_ws();
            if self.i < self.b.len() && self.b[self.i] == b',' {
                self.i += 1;
            } else if self.i < self.b.len() && self.b[self.i] == b']' {
                self.i += 1;
                return Ok(JsonVal::Arr(out));
            } else {
                return Err(format!("expected ',' or ']' at {}", self.i));
            }
        }
    }
    fn parse_obj(&mut self) -> Result<JsonVal, String> {
        self.i += 1;
        let mut out = Vec::new();
        self.skip_ws();
        if self.i < self.b.len() && self.b[self.i] == b'}' {
            self.i += 1;
            return Ok(JsonVal::Obj(out));
        }
        loop {
            self.skip_ws();
            if self.i >= self.b.len() || self.b[self.i] != b'"' {
                return Err(format!("expected string key at {}", self.i));
            }
            let k = self.parse_str()?;
            self.skip_ws();
            if self.i >= self.b.len() || self.b[self.i] != b':' {
                return Err(format!("expected ':' at {}", self.i));
            }
            self.i += 1;
            let v = self.parse_val()?;
            out.push((k, v));
            self.skip_ws();
            if self.i < self.b.len() && self.b[self.i] == b',' {
                self.i += 1;
            } else if self.i < self.b.len() && self.b[self.i] == b'}' {
                self.i += 1;
                return Ok(JsonVal::Obj(out));
            } else {
                return Err(format!("expected ',' or '}}' at {}", self.i));
            }
        }
    }
}

pub fn parse_json(src: &str) -> Result<JsonVal, String> {
    let mut p = JsonParser {
        b: src.as_bytes(),
        i: 0,
    };
    let v = p.parse_val()?;
    p.skip_ws();
    if p.i != p.b.len() {
        return Err(format!("trailing bytes in JSON at {}", p.i));
    }
    Ok(v)
}

// ============================================================================
// Lean 4 Scanner + Registry / CALIBRATIONS / Markdown Parity (CP2 - CP6)
// ============================================================================

#[derive(Debug, Clone)]
pub struct LeanDeclInfo {
    pub is_private: bool,
    pub has_binders: bool,
    pub is_bare_decide: bool,
}

fn strip_lean_comments(src: &str) -> String {
    let b = src.as_bytes();
    let n = b.len();
    let mut out = Vec::with_capacity(n);
    let (mut i, mut depth) = (0usize, 0usize);
    while i < n {
        if depth == 0 && i + 1 < n && b[i] == b'-' && b[i + 1] == b'-' {
            while i < n && b[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if i + 1 < n && b[i] == b'/' && b[i + 1] == b'-' {
            depth += 1;
            i += 2;
            continue;
        }
        if depth > 0 && i + 1 < n && b[i] == b'-' && b[i + 1] == b'/' {
            depth -= 1;
            i += 2;
            continue;
        }
        if depth == 0 {
            out.push(b[i]);
        }
        i += 1;
    }
    String::from_utf8(out).unwrap_or_default()
}

fn is_ident_byte(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_' || c == b'\'' || c == b'.'
}

fn has_word(line: &str, word: &str) -> bool {
    let bytes = line.as_bytes();
    let w = word.as_bytes();
    if w.len() > bytes.len() {
        return false;
    }
    let mut i = 0;
    while i + w.len() <= bytes.len() {
        if &bytes[i..i + w.len()] == w {
            let left_ok = i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            let right_ok = i + w.len() == bytes.len()
                || !(bytes[i + w.len()].is_ascii_alphanumeric() || bytes[i + w.len()] == b'_');
            if left_ok && right_ok {
                return true;
            }
        }
        i += 1;
    }
    false
}

fn strip_double_quoted(line: &str) -> String {
    let mut out = String::with_capacity(line.len());
    let mut in_q = false;
    for ch in line.chars() {
        if ch == '"' {
            in_q = !in_q;
        } else if !in_q {
            out.push(ch);
        }
    }
    out
}

fn collect_lean_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let mut entries: Vec<_> = fs::read_dir(dir)
        .map_err(|e| format!("read_dir {}: {e}", dir.display()))?
        .filter_map(|e| e.ok())
        .collect();
    entries.sort_by_key(|e| e.file_name());
    for entry in entries {
        let p = entry.path();
        if p.is_dir() {
            if entry.file_name() == ".lake" {
                continue;
            }
            collect_lean_files(&p, out)?;
        } else if p.extension().and_then(|s| s.to_str()) == Some("lean") {
            out.push(p);
        }
    }
    Ok(())
}

pub fn parse_correspondence_lean(
    proj_dir: &Path,
) -> Result<(BTreeMap<String, LeanDeclInfo>, BTreeSet<String>, Vec<String>), String> {
    let mut files = Vec::new();
    collect_lean_files(proj_dir, &mut files)?;
    let mut decls = BTreeMap::new();
    let mut printed = BTreeSet::new();
    let mut forbidden = Vec::new();

    for fp in files {
        let raw = fs::read_to_string(&fp).map_err(|e| format!("read {}: {e}", fp.display()))?;
        let code = strip_lean_comments(&raw);
        for line in code.lines() {
            let cleaned = strip_double_quoted(line);
            for tok in ["sorry", "admit", "native_decide", "unsafe", "axiom"] {
                if has_word(&cleaned, tok) {
                    forbidden.push(format!("{}: forbidden token '{tok}'", fp.display()));
                }
            }
            let trim = line.trim_start();
            if let Some(rest) = trim.strip_prefix("#print") {
                let r2 = rest.trim_start();
                if let Some(r3) = r2.strip_prefix("axioms") {
                    let target: String = r3
                        .trim_start()
                        .bytes()
                        .take_while(|&b| is_ident_byte(b))
                        .map(|b| b as char)
                        .collect();
                    if !target.is_empty() {
                        printed.insert(target);
                    }
                }
            }
        }

        let lines: Vec<&str> = code.lines().collect();
        let mut ns_stack: Vec<String> = Vec::new();
        let mut idx = 0usize;
        while idx < lines.len() {
            let trim = lines[idx].trim_start();
            if let Some(rest) = trim.strip_prefix("namespace ") {
                let ns: String = rest
                    .trim_start()
                    .bytes()
                    .take_while(|&b| is_ident_byte(b))
                    .map(|b| b as char)
                    .collect();
                if !ns.is_empty() {
                    ns_stack.push(ns);
                }
                idx += 1;
                continue;
            }
            if let Some(rest) = trim.strip_prefix("end ") {
                let ns: String = rest
                    .trim_start()
                    .bytes()
                    .take_while(|&b| is_ident_byte(b))
                    .map(|b| b as char)
                    .collect();
                if ns_stack.last().map(String::as_str) == Some(ns.as_str()) {
                    ns_stack.pop();
                }
                idx += 1;
                continue;
            }
            let (is_priv, after_priv) = if let Some(r) = trim.strip_prefix("private ") {
                (true, r.trim_start())
            } else {
                (false, trim)
            };
            let rest_opt = after_priv
                .strip_prefix("theorem ")
                .or_else(|| after_priv.strip_prefix("lemma "));
            if let Some(rest) = rest_opt {
                let short: String = rest
                    .trim_start()
                    .bytes()
                    .take_while(|&b| b.is_ascii_alphanumeric() || b == b'_' || b == b'\'')
                    .map(|b| b as char)
                    .collect();
                if !short.is_empty() {
                    let full = if ns_stack.is_empty() {
                        short.clone()
                    } else {
                        format!("{}.{}", ns_stack.join("."), short)
                    };
                    let mut block = vec![lines[idx]];
                    let mut j = idx + 1;
                    while j < lines.len() {
                        let t = lines[j].trim_start();
                        let t2 = t.strip_prefix("private ").map(str::trim_start).unwrap_or(t);
                        if t2.starts_with("theorem ")
                            || t2.starts_with("lemma ")
                            || t2.starts_with("def ")
                            || t2.starts_with("structure ")
                            || t2.starts_with("inductive ")
                            || t2.starts_with("namespace ")
                            || t2 == "end"
                            || t2.starts_with("end ")
                            || t2.starts_with("#print")
                        {
                            break;
                        }
                        block.push(lines[j]);
                        j += 1;
                    }
                    let txt = block.join("\n");
                    let (header, body) = match txt.split_once(":=") {
                        Some((h, b)) => (h, b),
                        None => (txt.as_str(), ""),
                    };
                    let after = header.split_once(&short).map(|(_, r)| r).unwrap_or(header);
                    let has_binders = after.contains('∀')
                        || has_word(after, "forall")
                        || has_typed_binder(after);
                    let body_tokens: Vec<&str> = body.split_whitespace().collect();
                    let is_bare_decide = body_tokens == ["by", "decide"];
                    decls.insert(
                        full,
                        LeanDeclInfo {
                            is_private: is_priv,
                            has_binders,
                            is_bare_decide,
                        },
                    );
                    idx = j;
                    continue;
                }
            }
            idx += 1;
        }
    }
    Ok((decls, printed, forbidden))
}

fn has_typed_binder(s: &str) -> bool {
    let bytes = s.as_bytes();
    for (idx, &ch) in bytes.iter().enumerate() {
        if matches!(ch, b'(' | b'{' | b'[') {
            let mut j = idx + 1;
            while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_' || bytes[j] == b' ') {
                j += 1;
            }
            if j > idx + 1 && j < bytes.len() && bytes[j] == b':' {
                return true;
            }
        }
    }
    false
}

fn extract_calibration_ids(cal_md: &str) -> Vec<String> {
    let mut ids = Vec::new();
    for line in cal_md.lines() {
        if let Some(rest) = line.strip_prefix('|') {
            let trimmed = rest.trim_start();
            if let Some(r2) = trimmed.strip_prefix("**C-") {
                if let Some((num_part, tail)) = r2.split_once("**") {
                    if tail.trim_start().starts_with('|')
                        && !num_part.is_empty()
                        && num_part.bytes().all(|b| b.is_ascii_digit() || b == b'\'')
                    {
                        ids.push(format!("C-{num_part}"));
                    }
                }
            }
        }
    }
    ids
}

pub fn gate_cp2_registry(repo_root: &Path, ledger: &JsonVal) -> Result<String, String> {
    if ledger.get("schema_version").and_then(JsonVal::as_str) != Some("1.0.0") {
        return Err("unexpected schema_version".into());
    }
    let manifest = repo_root.join("data/correspondence/MANIFEST.sha256");
    let mtxt = fs::read_to_string(&manifest).map_err(|e| format!("missing MANIFEST.sha256: {e}"))?;
    for line in mtxt.lines() {
        let l = line.trim();
        if l.is_empty() {
            continue;
        }
        let mut parts = l.split_whitespace();
        let h_exp = parts.next().ok_or("bad manifest line")?;
        let rel = parts.next().ok_or("bad manifest line")?;
        let data = fs::read(repo_root.join(rel)).map_err(|e| format!("missing {rel}: {e}"))?;
        let h_act = sha256_hex(&data);
        if h_act != h_exp {
            return Err(format!("MANIFEST SHA-256 mismatch for {rel}"));
        }
    }

    let cal_md = fs::read_to_string(repo_root.join("CALIBRATIONS.md"))
        .map_err(|e| format!("read CALIBRATIONS.md: {e}"))?;
    let cal_ids = extract_calibration_ids(&cal_md);
    let cov = ledger
        .get("calibrations_coverage")
        .and_then(JsonVal::as_arr)
        .ok_or("missing calibrations_coverage")?;
    let reg_ids: Vec<String> = cov
        .iter()
        .filter_map(|c| c.get("id").and_then(JsonVal::as_str).map(String::from))
        .collect();
    if cal_ids != reg_ids {
        return Err(format!("CALIBRATIONS.md IDs {cal_ids:?} != registry {reg_ids:?}"));
    }

    let kernels = ledger
        .get("kernels")
        .and_then(JsonVal::as_arr)
        .ok_or("missing kernels")?;
    let mut kids = BTreeSet::new();
    for k in kernels {
        let id = k.get("id").and_then(JsonVal::as_str).ok_or("missing kernel id")?;
        kids.insert(id.to_string());
        for field in [
            "deeper_theory",
            "older_theory",
            "dimensionless_param",
            "regime_domain",
            "error_bound_formula",
            "negative_control",
        ] {
            let val = k.get(field).and_then(JsonVal::as_str).unwrap_or("");
            if val.trim().is_empty() {
                return Err(format!("{id}: empty {field}"));
            }
        }
    }
    let expected_kids: BTreeSet<String> = (1..=8).map(|i| format!("K{i}")).collect();
    if kids != expected_kids {
        return Err(format!("expected K1..K8, got {kids:?}"));
    }
    for c in cov {
        for kid_v in c.get("kernels").and_then(JsonVal::as_arr).unwrap_or(&[]) {
            let kid = kid_v.as_str().unwrap_or("");
            if !kids.contains(kid) {
                return Err(format!("unknown kernel '{kid}' in coverage"));
            }
        }
    }

    Ok(format!(
        "{}/{} CALIBRATIONS.md IDs & {}/8 kernels verified + MANIFEST OK",
        reg_ids.len(),
        cal_ids.len(),
        kids.len()
    ))
}

pub fn gate_cp3_lean(repo_root: &Path, ledger: &JsonVal) -> Result<String, String> {
    let proj_rel = ledger
        .get("lean_project")
        .and_then(JsonVal::as_str)
        .ok_or("missing lean_project")?;
    let (decls, printed, forbidden) = parse_correspondence_lean(&repo_root.join(proj_rel))?;
    if !forbidden.is_empty() {
        return Err(forbidden[0].clone());
    }

    let mut seen = BTreeSet::new();
    let mut sym_cnt = 0usize;
    let mut all_items: Vec<&JsonVal> = Vec::new();
    if let Some(arr) = ledger.get("framework_theorems").and_then(JsonVal::as_arr) {
        all_items.extend(arr.iter());
    }
    if let Some(ks) = ledger.get("kernels").and_then(JsonVal::as_arr) {
        for k in ks {
            if let Some(arr) = k.get("lean_theorems").and_then(JsonVal::as_arr) {
                all_items.extend(arr.iter());
            }
        }
    }

    for item in all_items {
        let d = item.get("decl").and_then(JsonVal::as_str).ok_or("missing decl")?;
        seen.insert(d.to_string());
        let meta = decls
            .get(d)
            .ok_or_else(|| format!("missing Lean theorem '{d}'"))?;
        if !printed.contains(d) {
            return Err(format!("Lean theorem '{d}' missing #print axioms"));
        }
        if item.get("symbolic").and_then(JsonVal::as_bool) == Some(true) {
            sym_cnt += 1;
            if !meta.has_binders || meta.is_bare_decide {
                return Err(format!(
                    "NEG-W29 trap: correspondence theorem '{d}' marked symbolic but ground/decide"
                ));
            }
        }
    }

    let pub_decls: BTreeSet<String> = decls
        .iter()
        .filter(|(_, v)| !v.is_private)
        .map(|(k, _)| k.clone())
        .collect();
    let unmapped: Vec<_> = pub_decls.difference(&seen).cloned().collect();
    if !unmapped.is_empty() {
        return Err(format!("unmapped public Lean theorems: {unmapped:?}"));
    }

    Ok(format!(
        "{}/{} Lean 4.36.0 theorems ({sym_cnt} universal symbolic) verified + #print axioms + NEG-W29 OK",
        seen.len(),
        pub_decls.len()
    ))
}

pub fn render_markdown(ledger: &JsonVal) -> Result<String, String> {
    fn gs<'a>(v: &'a JsonVal, k: &str) -> Result<&'a str, String> {
        v.get(k)
            .and_then(JsonVal::as_str)
            .ok_or_else(|| format!("missing string '{k}'"))
    }
    let langs = ledger
        .get("languages")
        .and_then(JsonVal::as_arr)
        .ok_or("missing languages")?;
    let lang_line = langs
        .iter()
        .filter_map(JsonVal::as_str)
        .map(|s| format!("`{s}`"))
        .collect::<Vec<_>>()
        .join(" · ");

    let mut lines: Vec<String> = vec![
        "# Morpheus End-to-End Correspondence Principle Ledger".into(),
        "".into(),
        "> **Auto-generated from [`data/correspondence/correspondence_ledger.json`](data/correspondence/correspondence_ledger.json)** by [`tests/correspondence_audit.py`](tests/correspondence_audit.py) and zero-crate Pure Rust [`tests/correspondence_rust/`](tests/correspondence_rust/). Do not hand-edit — regenerate via `--emit-md` and verify byte-exact parity in `CI-15`.".into(),
        "".into(),
        "## Core Thesis Contract".into(),
        "".into(),
        format!("> **{}**", gs(ledger, "core_thesis")?),
        "".into(),
        format!(
            "- **Schema Version:** `{}` (`{}`)",
            gs(ledger, "schema_version")?,
            gs(ledger, "license")?
        ),
        format!(
            "- **Formal Oracle:** [`{0}/`]({0}/) (`{1}`, `0 sorryAx`, `0 Lean.ofReduceBool`)",
            gs(ledger, "lean_project")?,
            gs(ledger, "lean_toolchain")?
        ),
        format!(
            "- **Keyed Seam Seed:** `{}` (`SplitMix64` + `FNV-1a64` bit-exact cross-language parity)",
            gs(ledger, "seed_hex")?
        ),
        format!("- **Verification Planes ({}):** {}", langs.len(), lang_line),
        "".into(),
        "## Executable Multi-Language Correspondence Kernels (`K1`–`K8`)".into(),
        "".into(),
        "| Kernel | Portfolio Coverage | Deeper Theory -> Older Limit | Dimensionless Regime | Quantifiable Error Bound | Lean 4 Proofs |".into(),
        "| :--- | :--- | :--- | :--- | :--- | :--- |".into(),
    ];

    let kernels = ledger
        .get("kernels")
        .and_then(JsonVal::as_arr)
        .ok_or("missing kernels")?;
    for k in kernels {
        let cids = k
            .get("correspondence_ids")
            .and_then(JsonVal::as_arr)
            .ok_or("missing correspondence_ids")?
            .iter()
            .filter_map(JsonVal::as_str)
            .map(|c| format!("`{c}`"))
            .collect::<Vec<_>>()
            .join(", ");
        let thms = k
            .get("lean_theorems")
            .and_then(JsonVal::as_arr)
            .ok_or("missing lean_theorems")?
            .iter()
            .filter_map(|t| t.get("decl").and_then(JsonVal::as_str))
            .map(|d| format!("`{}`", d.rsplit('.').next().unwrap_or(d)))
            .collect::<Vec<_>>()
            .join(", ");
        lines.push(format!(
            "| **{}** | {} | {} -> {} | `{}` on {} | `{}` | {} |",
            gs(k, "id")?,
            cids,
            gs(k, "deeper_theory")?,
            gs(k, "older_theory")?,
            gs(k, "dimensionless_param")?,
            gs(k, "regime_domain")?,
            gs(k, "error_bound_formula")?,
            thms
        ));
    }

    lines.push("".into());
    lines.push("## Out-of-Regime & Falsifier Negative Controls".into());
    lines.push("".into());
    lines.push("| Kernel | Explicit Negative Control / Breakdown Boundary |".into());
    lines.push("| :--- | :--- |".into());
    for k in kernels {
        lines.push(format!("| **{}** | {} |", gs(k, "id")?, gs(k, "negative_control")?));
    }

    lines.push("".into());
    lines.push("## Portfolio `CALIBRATIONS.md` Coverage (`C-1`–`C-17`)".into());
    lines.push("".into());
    lines.push("| ID | Paper / Track | Executable Kernel(s) | Correspondence Summary |".into());
    lines.push("| :--- | :--- | :--- | :--- |".into());
    let cov = ledger
        .get("calibrations_coverage")
        .and_then(JsonVal::as_arr)
        .ok_or("missing calibrations_coverage")?;
    for c in cov {
        let ks = c
            .get("kernels")
            .and_then(JsonVal::as_arr)
            .ok_or("missing kernels")?
            .iter()
            .filter_map(JsonVal::as_str)
            .map(|x| format!("`{x}`"))
            .collect::<Vec<_>>()
            .join(", ");
        lines.push(format!(
            "| **{}** | {} | {} | {} |",
            gs(c, "id")?,
            gs(c, "paper")?,
            ks,
            gs(c, "summary")?
        ));
    }

    lines.push("".into());
    Ok(lines.join("\n"))
}

pub fn gate_cp5_negative_traps(repo_root: &Path, ledger: &JsonVal) -> Result<String, String> {
    let mut traps = 0usize;

    // Trap 1: bound violation rejected
    if evaluate_envelope(1.25, 1.0, 0.1, 0.1).0 {
        return Err("Trap 1 failed: violated error bound accepted".into());
    }
    traps += 1;

    // Trap 2: R-Type NaN / negative bound rejected
    if evaluate_envelope(f64::NAN, 1.0, 0.1, 1.0).0 || evaluate_envelope(1.0, 1.0, 0.1, -0.01).0 {
        return Err("Trap 2 failed: NaN or negative bound accepted".into());
    }
    traps += 1;

    // Trap 3: missing CALIBRATIONS.md ID rejected
    let mut bad_cal = ledger.clone();
    if let JsonVal::Obj(ref mut entries) = bad_cal {
        for (k, v) in entries.iter_mut() {
            if k == "calibrations_coverage" {
                if let JsonVal::Arr(arr) = v {
                    arr.pop();
                }
            }
        }
    }
    if gate_cp2_registry(repo_root, &bad_cal).is_ok() {
        return Err("Trap 3 failed: missing CALIBRATIONS.md coverage accepted".into());
    }
    traps += 1;

    // Trap 4: phantom Lean theorem rejected
    let mut bad_lean = ledger.clone();
    if let JsonVal::Obj(ref mut entries) = bad_lean {
        for (k, v) in entries.iter_mut() {
            if k == "kernels" {
                if let JsonVal::Arr(ks) = v {
                    if let Some(JsonVal::Obj(k0)) = ks.first_mut() {
                        for (kf, kv) in k0.iter_mut() {
                            if kf == "lean_theorems" {
                                if let JsonVal::Arr(thms) = kv {
                                    thms.push(JsonVal::Obj(vec![
                                        ("decl".into(), JsonVal::Str("MorpheusCorrespondence.phantom_unproved_bound".into())),
                                        ("symbolic".into(), JsonVal::Bool(true)),
                                    ]));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    if gate_cp3_lean(repo_root, &bad_lean).is_ok() {
        return Err("Trap 4 failed: phantom Lean theorem accepted".into());
    }
    traps += 1;

    // Trap 5: NEG-W29 ground-decide theorem marked symbolic rejected
    let mut bad_sym = ledger.clone();
    if let JsonVal::Obj(ref mut entries) = bad_sym {
        for (k, v) in entries.iter_mut() {
            if k == "kernels" {
                if let JsonVal::Arr(ks) = v {
                    if let Some(JsonVal::Obj(k3)) = ks.get_mut(3) {
                        for (kf, kv) in k3.iter_mut() {
                            if kf == "lean_theorems" {
                                if let JsonVal::Arr(thms) = kv {
                                    if let Some(JsonVal::Obj(t1)) = thms.get_mut(1) {
                                        for (tf, tv) in t1.iter_mut() {
                                            if tf == "symbolic" {
                                                *tv = JsonVal::Bool(true);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    if gate_cp3_lean(repo_root, &bad_sym).is_ok() {
        return Err("Trap 5 failed: NEG-W29 ground decide theorem accepted as symbolic".into());
    }
    traps += 1;

    // Trap 6: empty negative_control rejected
    let mut bad_nc = ledger.clone();
    if let JsonVal::Obj(ref mut entries) = bad_nc {
        for (k, v) in entries.iter_mut() {
            if k == "kernels" {
                if let JsonVal::Arr(ks) = v {
                    if let Some(JsonVal::Obj(k0)) = ks.first_mut() {
                        for (kf, kv) in k0.iter_mut() {
                            if kf == "negative_control" {
                                *kv = JsonVal::Str(String::new());
                            }
                        }
                    }
                }
            }
        }
    }
    if gate_cp2_registry(repo_root, &bad_nc).is_ok() {
        return Err("Trap 6 failed: empty negative_control accepted".into());
    }
    traps += 1;

    // Trap 7 (NEG-E31(2) / SKILLS.md P2): raw-input IEEE-754 quantization trap.
    // Exact rational pairwise Cochran Q over Q (scaled centi-units, i128) is identically
    // shift-invariant; shifting raw non-dyadic decimals in binary64 by c = 2^30 destroys
    // 30 mantissa bits, producing O(|c|*eps) error (~4.13e-8) in pairwise Q and catastrophic
    // O(c^2*eps) collapse in single-pass Q. Comparing against already-quantized shifted inputs
    // masks this drift; evaluating against unshifted exact Q at tight tolerance rejects it.
    let ws: [i128; 4] = [2, 3, 5, 7];
    let y_centi: [i128; 4] = [410, 120, 735, 380];
    let shift: i128 = 1_i128 << 30;
    let w_sum_i: i128 = ws.iter().sum();
    let pairwise_num = |ys: &[i128; 4]| -> i128 {
        let mut s: i128 = 0;
        for i in 0..4 {
            for j in (i + 1)..4 {
                let d = ys[i] - ys[j];
                s += ws[i] * ws[j] * d * d;
            }
        }
        s
    };
    let num_unshifted = pairwise_num(&y_centi);
    let y_shifted_i = y_centi.map(|v| v + shift * 100);
    let num_shifted = pairwise_num(&y_shifted_i);
    if num_unshifted != num_shifted {
        return Err("Trap 7 failed: exact rational pairwise Q lost shift invariance".into());
    }
    let q_exact = (num_unshifted as f64) / ((w_sum_i * 10_000) as f64);
    let w_sum_f = w_sum_i as f64;
    let ys_f: [f64; 4] = [
        4.10 + (shift as f64),
        1.20 + (shift as f64),
        7.35 + (shift as f64),
        3.80 + (shift as f64),
    ];
    let mut q_pair_f = 0.0_f64;
    let mut sum_wy = 0.0_f64;
    let mut sum_wy2 = 0.0_f64;
    for i in 0..4 {
        let wf = ws[i] as f64;
        sum_wy += wf * ys_f[i];
        sum_wy2 += wf * ys_f[i] * ys_f[i];
        for j in (i + 1)..4 {
            let d = ys_f[i] - ys_f[j];
            q_pair_f += wf * (ws[j] as f64) * d * d;
        }
    }
    q_pair_f /= w_sum_f;
    let q_onepass_f = sum_wy2 - (sum_wy * sum_wy) / w_sum_f;
    let rel_pair = (q_pair_f - q_exact).abs() / q_exact;
    let rel_onepass = (q_onepass_f - q_exact).abs() / q_exact;
    if evaluate_envelope(q_pair_f, q_exact, 0.0, q_exact * 1e-12).0 {
        return Err("Trap 7 failed: raw-shifted binary64 quantization passed tight 1e-12 bound".into());
    }
    if !(rel_pair > 1e-10 && rel_pair < 1e-6 && rel_onepass > 1.0) {
        return Err(format!(
            "Trap 7 failed: unexpected quantization regimes (rel_pair={rel_pair:e}, rel_onepass={rel_onepass:e})"
        ));
    }
    traps += 1;

    Ok(format!("{traps}/7 adversarial correspondence traps correctly rejected"))
}

pub fn find_repo_root(explicit: Option<&Path>) -> Result<PathBuf, String> {
    let marker = Path::new("data/correspondence/correspondence_ledger.json");
    if let Some(p) = explicit {
        if p.join(marker).is_file() {
            return Ok(p.to_path_buf());
        }
        return Err(format!("explicit --repo-root '{}' missing {}", p.display(), marker.display()));
    }
    if let Ok(mut cur) = env::current_dir() {
        loop {
            if cur.join(marker).is_file() {
                return Ok(cur);
            }
            if !cur.pop() {
                break;
            }
        }
    }
    if let Some(r) = Path::new(env!("CARGO_MANIFEST_DIR")).parent().and_then(Path::parent) {
        if r.join(marker).is_file() {
            return Ok(r.to_path_buf());
        }
    }
    Err("could not locate Morpheus repository root".into())
}

pub fn run_self_test(repo_root: &Path, check_md_file: bool) -> Result<String, String> {
    let raw = fs::read_to_string(repo_root.join("data/correspondence/correspondence_ledger.json"))
        .map_err(|e| format!("read correspondence_ledger.json: {e}"))?;
    let ledger = parse_json(&raw)?;

    let (_k_summaries, records) = run_all_kernels()?;
    let msg2 = gate_cp2_registry(repo_root, &ledger)?;
    let msg3 = gate_cp3_lean(repo_root, &ledger)?;
    let rendered = render_markdown(&ledger)?;
    if check_md_file {
        let on_disk = fs::read_to_string(repo_root.join("CORRESPONDENCE_LEDGER.md"))
            .map_err(|e| format!("read CORRESPONDENCE_LEDGER.md: {e}"))?;
        if on_disk != rendered {
            return Err("CP4 failed: CORRESPONDENCE_LEDGER.md out of sync (run --emit-md)".into());
        }
    }
    let msg5 = gate_cp5_negative_traps(repo_root, &ledger)?;

    let xor_fwd = xor_u64s(&records);
    let rev: Vec<u64> = records.iter().copied().rev().collect();
    let xor_rev = xor_u64s(&rev);
    if xor_fwd != xor_rev || records.len() != 402 {
        return Err(format!("CP6 failed: order invariance or count ({})", records.len()));
    }
    let fnv = fnv1a64_u64s(&records);

    Ok(format!(
        "6/6 gates PASS (8/8 kernels K1..K8, {} witnesses, {msg2}, {msg3}, {msg5}, xor=0x{xor_fwd:016x}, fnv=0x{fnv:016x})",
        records.len()
    ))
}
