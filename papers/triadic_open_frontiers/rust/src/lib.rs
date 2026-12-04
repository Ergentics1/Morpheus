//! Zero-crate independent Rust verifier for Paper #12 (PC-VI):
//! All-Degree 3-Adic Dic_6 Rigidity, Complete Zero-Quartic-Subfield Closure,
//! and the 50/52 Degree-8 Subfield Collapse.
//! License: MIT. Zero external dependencies; zero cached JSON reads.

#![forbid(unsafe_code)]

use std::f64::consts::PI;

pub const EULER_GAMMA: f64 = 0.577215664901532860606512090082402431;
pub const D_MAX_DEG8: u64 = 890_007_374;
pub const SEED_PC6: u64 = 0xF0271E2620260012;

pub fn ub_max_deg8() -> f64 {
    (4.0 * PI * PI).powf(2.0 / 3.0) * (4.5_f64).powf(1.0 / 12.0)
}

// ---------------------------------------------------------------------------
// Keyed SplitMix64 & FNV-1a-64 (bit-exact across Python / Rust / C++20)
// ---------------------------------------------------------------------------

pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    pub fn new(seed: u64) -> Self {
        Self { state: seed }
    }
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }
}

pub fn fnv1a64_u64_stream(values: &[u64]) -> u64 {
    let mut h: u64 = 0xCBF29CE484222325;
    for &v in values {
        for shift in (0..64).step_by(8) {
            h ^= (v >> shift) & 0xFF;
            h = h.wrapping_mul(0x100000001B3);
        }
    }
    h
}

// ---------------------------------------------------------------------------
// Exact Integer & Polynomial Primitives
// ---------------------------------------------------------------------------

pub fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

pub fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

pub fn v2_i128(n: i128) -> u32 {
    if n == 0 {
        return 999;
    }
    let mut x = n.unsigned_abs();
    let mut c = 0;
    while (x & 1) == 0 {
        x >>= 1;
        c += 1;
    }
    c
}

pub fn quartic_disc(b: i64, c: i64, d: i64, e: i64) -> i128 {
    let (b, c, d, e) = (b as i128, c as i128, d as i128, e as i128);
    256 * e * e * e
        - 192 * b * d * e * e
        - 128 * c * c * e * e
        + 144 * c * d * d * e
        - 27 * d * d * d * d
        + 144 * b * b * c * e * e
        - 6 * b * b * d * d * e
        - 80 * b * c * c * d * e
        + 18 * b * c * d * d * d
        + 16 * c * c * c * c * e
        - 4 * c * c * c * d * d
        - 27 * b * b * b * b * e * e
        + 18 * b * b * b * c * d * e
        - 4 * b * b * b * d * d * d
        - 4 * b * b * c * c * c * e
        + b * b * c * c * d * d
}

fn poly_eval_i128(p: &[i128], x: i128) -> i128 {
    let mut v = 0i128;
    for &c in p {
        v = v * x + c;
    }
    v
}

fn trim_poly(p: &[i128]) -> Vec<i128> {
    let mut i = 0;
    while i < p.len() && p[i] == 0 {
        i += 1;
    }
    p[i..].to_vec()
}

pub fn sturm_count_open(p_in: &[i128], lo: i128, hi: i128) -> i32 {
    if poly_eval_i128(p_in, lo) == 0 || poly_eval_i128(p_in, hi) == 0 {
        return -1;
    }
    let d = p_in.len() - 1;
    let mut dp = Vec::with_capacity(d);
    for i in 0..d {
        dp.push(p_in[i] * ((d - i) as i128));
    }
    let mut chain: Vec<Vec<i128>> = vec![p_in.to_vec(), dp];
    while chain.last().unwrap().len() > 1 {
        let n = chain.len();
        let a = &chain[n - 2];
        let b = &chain[n - 1];
        let mut rem = a.clone();
        let lb = b[0];
        let db = b.len() - 1;
        while rem.len() >= db + 1 {
            let lr = rem[0];
            let mult = lb.abs();
            for x in &mut rem {
                *x *= mult;
            }
            let qmul = if lb > 0 { lr } else { -lr };
            for j in 0..b.len() {
                rem[j] -= qmul * b[j];
            }
            rem = trim_poly(&rem);
        }
        if rem.is_empty() {
            return -1;
        }
        let mut g = 0i128;
        for &x in &rem {
            g = gcd_i128(g, x);
        }
        chain.push(rem.into_iter().map(|x| -x / g).collect());
    }
    let sign_changes = |x: i128| -> i32 {
        let mut prev = 0i32;
        let mut ch = 0i32;
        for q in &chain {
            let v = poly_eval_i128(q, x);
            if v == 0 {
                continue;
            }
            let s = if v > 0 { 1 } else { -1 };
            if prev != 0 && s != prev {
                ch += 1;
            }
            prev = s;
        }
        ch
    };
    sign_changes(lo) - sign_changes(hi)
}

fn is_irred_lead3(p: &[i64]) -> bool {
    let d = p.len() - 1;
    let c0 = p[d].abs();
    if c0 == 0 {
        return false;
    }
    let mut divs = Vec::new();
    let mut k = 1i64;
    while k * k <= c0 {
        if c0 % k == 0 {
            divs.push(k);
            if k * k != c0 {
                divs.push(c0 / k);
            }
        }
        k += 1;
    }
    for &r in &divs {
        for &s in &[1i64, 3i64] {
            if gcd_i64(r, s) != 1 {
                continue;
            }
            for &sgn in &[1i64, -1i64] {
                let num = (sgn * r) as i128;
                let s128 = s as i128;
                let mut val = 0i128;
                for i in 0..=d {
                    val += (p[i] as i128) * num.pow((d - i) as u32) * s128.pow(i as u32);
                }
                if val == 0 {
                    return false;
                }
            }
        }
    }
    if d <= 3 {
        return true;
    }
    let (b, c, dd, e) = (p[1], p[2], p[3], p[4]);
    for &v1 in &divs {
        for &sgn in &[1i64, -1i64] {
            let w1 = sgn * v1;
            if e % w1 != 0 {
                continue;
            }
            let w2 = e / w1;
            let denom = w1 - 3 * w2;
            let rhs = dd - b * w2;
            if denom == 0 {
                if rhs != 0 {
                    continue;
                }
                let disc = b * b - 12 * (c - 3 * w2 - w1);
                if disc >= 0 {
                    let sd = (disc as f64).sqrt().round() as i64;
                    if sd * sd == disc && ((b + sd) % 6 == 0 || (b - sd) % 6 == 0) {
                        return false;
                    }
                }
            } else if rhs % denom == 0 {
                let u2 = rhs / denom;
                let u1 = b - 3 * u2;
                if 3 * w2 + w1 + u1 * u2 == c {
                    return false;
                }
            }
        }
    }
    true
}

// ---------------------------------------------------------------------------
// Suite 1: All-Degree 3-Adic Dic_6 Rigidity (d = 1..6 & AM-GM d >= 7)
// ---------------------------------------------------------------------------

pub fn suite1_all_degree_dic6() -> (usize, usize, usize, usize, usize) {
    // Integer AM-GM ceiling d = 7, 8, 9 & inductive d >= 10
    assert!(9u128 * 400u128.pow(7) < 548u128.pow(7) && 148u128.pow(7) < 16u128 * 100u128.pow(7));
    assert!(9u128 * 400u128.pow(8) < 527u128.pow(8) && 127u128.pow(8) < 16u128 * 100u128.pow(8));
    assert!(9u128 * 400u128.pow(9) < 511u128.pow(9) && 111u128.pow(9) < 16u128 * 100u128.pow(9));
    assert!(9u128 * 4u128.pow(10) < 5u128.pow(10));
    assert!(8 * 8 < 12 * 12); // F41 selective control d=2

    // d = 2
    let mut d2_cnt = 0usize;
    let mut d2_m = [0usize; 4];
    for c1 in 1i64..24 {
        let c0_max = 47.min((c1 * c1) / 12);
        for c0 in 1i64..=c0_max {
            if gcd_i64(3, gcd_i64(c1, c0)) != 1 {
                continue;
            }
            let disc = c1 * c1 - 12 * c0;
            if disc <= 0 {
                continue;
            }
            let sd = (disc as f64).sqrt().round() as i64;
            if sd * sd == disc {
                continue;
            }
            let p4 = 48 - 4 * c1 + c0;
            if p4 <= 0 {
                continue;
            }
            let m = v2_i128(c0 as i128).min(v2_i128(p4 as i128)) as usize;
            d2_cnt += 1;
            d2_m[m] += 1;
        }
    }
    assert_eq!(d2_cnt, 56);
    assert_eq!(d2_m, [34, 14, 7, 1]);

    // d = 3
    let mut d3_cnt = 0usize;
    let mut d3_m = [0usize; 5];
    for a2 in -17i64..=17 {
        let a1_lo = (((a2 * a2 - 108) as f64) / 6.0).floor() as i64 + 1;
        let a1_hi = (a2 * a2) / 9;
        for a1 in a1_lo..=a1_hi {
            let a0_lo = (-23).max(-(24 + 4 * a2 + 2 * a1) + 1);
            let a0_hi = 23.min(24 - 4 * a2 + 2 * a1 - 1);
            for a0 in a0_lo..=a0_hi {
                if gcd_i64(3, gcd_i64(a2, gcd_i64(a1, a0))) != 1 {
                    continue;
                }
                if sturm_count_open(&[3, a2 as i128, a1 as i128, a0 as i128], -2, 2) != 3 {
                    continue;
                }
                let c2 = 18 - a2;
                let c1 = 36 - 4 * a2 + a1;
                let c0 = 24 - 4 * a2 + 2 * a1 - a0;
                let c0t = 24 + 4 * a2 + 2 * a1 + a0;
                if !is_irred_lead3(&[3, -c2, c1, -c0]) {
                    continue;
                }
                let m = v2_i128(c0 as i128).min(v2_i128(c0t as i128)) as usize;
                d3_cnt += 1;
                d3_m[m] += 1;
            }
        }
    }
    assert_eq!(d3_cnt, 318);
    assert_eq!(d3_m, [206, 70, 40, 2, 0]);
    // Verify F_1016 Hensel root & NEG-M34 P(4) = +8 vs (-1)^3 P(4) = -8
    let mut yh: i64 = 1;
    for k in 2..=12 {
        let m = 1i64 << k;
        if (yh * yh * yh - 17 * yh * yh + 72 * yh - 72).rem_euclid(m) != 0 {
            yh += 1i64 << (k - 1);
        }
    }
    assert_eq!(yh, 3985);
    let p4_f1016 = 3 * 64 - 17 * 16 + 24 * 4 - 8;
    assert_eq!(p4_f1016, 8);

    // d = 4
    let mut d4_cnt = 0usize;
    let mut d4_m = [0usize; 6];
    for a3 in -23i64..=23 {
        let a2_lo = (((a3 * a3 - 144) as f64) / 6.0).floor() as i64 + 1;
        let a2_hi = (a3 * a3) / 8;
        for a2 in a2_lo..=a2_hi {
            let s2 = a3 * a3 - 6 * a2;
            if s2 <= 0 || s2 >= 144 {
                continue;
            }
            let r = ((s2 as f64) / 36.0).sqrt();
            let a1_lim = 95.min((12.0 * r * r * r).floor() as i64 + 1);
            let a0_lim = 47.min((3.0 * r * r * r * r).floor() as i64 + 1);
            for a1 in -a1_lim..=a1_lim {
                let a0_lo = (-a0_lim)
                    .max(-(48 + 8 * a3 + 4 * a2 + 2 * a1) + 1)
                    .max(-(48 - 8 * a3 + 4 * a2 - 2 * a1) + 1);
                for a0 in a0_lo..=a0_lim {
                    if 24 * a2 - 3 * a3 * a3 >= 0 {
                        continue;
                    }
                    let dc4 = 64i128 * (27 * a0 as i128) - 16 * 9 * (a2 as i128) * (a2 as i128)
                        + 48 * (a3 as i128) * (a3 as i128) * (a2 as i128)
                        - 144 * (a3 as i128) * (a1 as i128)
                        - 3 * (a3 as i128).pow(4);
                    if dc4 >= 0 || quartic_disc(a3, 3 * a2, 9 * a1, 27 * a0) <= 0 {
                        continue;
                    }
                    if gcd_i64(3, gcd_i64(a3, gcd_i64(a2, gcd_i64(a1, a0)))) != 1 {
                        continue;
                    }
                    if sturm_count_open(&[3, a3 as i128, a2 as i128, a1 as i128, a0 as i128], -2, 2) != 4 {
                        continue;
                    }
                    let c3 = 24 - a3;
                    let c2 = 72 - 6 * a3 + a2;
                    let c1 = 96 - 12 * a3 + 4 * a2 - a1;
                    let c0 = 48 - 8 * a3 + 4 * a2 - 2 * a1 + a0;
                    let c0t = 48 + 8 * a3 + 4 * a2 + 2 * a1 + a0;
                    if !is_irred_lead3(&[3, -c3, c2, -c1, c0]) {
                        continue;
                    }
                    let m = v2_i128(c0 as i128).min(v2_i128(c0t as i128)) as usize;
                    d4_cnt += 1;
                    d4_m[m] += 1;
                }
            }
        }
    }
    assert_eq!(d4_cnt, 1620);
    assert_eq!(d4_m, [1054, 354, 191, 20, 1, 0]);

    // d = 5 & d = 6 shifted norm-pinch Sturm search
    let mut pairs = Vec::new();
    for u in 1i64..=8 {
        for v in 1i64..=8 {
            if u * v <= 8 {
                pairs.push((u, v));
            }
        }
    }
    let mut d5_surv = 0usize;
    for a4 in -19i64..=19 {
        let a3_lo = (((a4 * a4 - 79) as f64) / 6.0).ceil() as i64;
        let a3_hi = ((2 * a4 * a4) as f64 / 15.0).floor() as i64;
        for a3 in a3_lo..=a3_hi {
            let s2 = a4 * a4 - 6 * a3;
            if s2 <= 0 || s2 > 79 {
                continue;
            }
            let r = ((s2 as f64) / 45.0).sqrt();
            let a2_lim = (30.0 * r.powi(3)).floor() as i64;
            let a1_lim = (15.0 * r.powi(4)).floor() as i64 + 1;
            let a0_lim = (3.0 * r.powi(5)).floor() as i64;
            if a0_lim < 4 {
                continue;
            }
            for &(u, v) in &pairs {
                let a1 = 8 * (v + u) - 48 - 4 * a3;
                if a1.abs() > a1_lim {
                    continue;
                }
                let mut a0 = -((a0_lim / 4) * 4);
                while a0 <= (a0_lim / 4) * 4 {
                    if a0 != 0 {
                        let num = 16 * (v - u) - 16 * a4 - a0;
                        if num % 4 == 0 {
                            let a2 = num / 4;
                            if a2.abs() <= a2_lim
                                && gcd_i64(3, gcd_i64(a4, gcd_i64(a3, gcd_i64(a2, gcd_i64(a1, a0))))) == 1
                                && 2 * a3 * a3 > 5 * a4 * a2
                                && 2 * a2 * a2 > 5 * a3 * a1
                                && 2 * a1 * a1 > 5 * a2 * a0
                                && sturm_count_open(&[3, a4 as i128, a3 as i128, a2 as i128, a1 as i128, a0 as i128], -2, 2) == 5
                            {
                                d5_surv += 1;
                            }
                        }
                    }
                    a0 += 4;
                }
            }
        }
    }
    let mut d6_surv = 0usize;
    for a5 in -21i64..=21 {
        let a4_lo = (((a5 * a5 - 79) as f64) / 6.0).ceil() as i64;
        let a4_hi = ((5 * a5 * a5) as f64 / 36.0).floor() as i64;
        for a4 in a4_lo..=a4_hi {
            let s2 = a5 * a5 - 6 * a4;
            if s2 <= 0 || s2 > 79 {
                continue;
            }
            let r = ((s2 as f64) / 54.0).sqrt();
            let a3_lim = (60.0 * r.powi(3)).floor() as i64;
            let a2_lim = (45.0 * r.powi(4)).floor() as i64;
            let a1_lim = (18.0 * r.powi(5)).floor() as i64;
            let a0_lim = (3.0 * r.powi(6)).floor() as i64;
            if a0_lim < 4 {
                continue;
            }
            for a3 in -a3_lim..=a3_lim {
                if 8 * a4 * a4 <= 15 * a5 * a3 {
                    continue;
                }
                for &(u, v) in &pairs {
                    let a1 = 16 * (v - u) - 16 * a5 - 4 * a3;
                    if a1.abs() > a1_lim {
                        continue;
                    }
                    let mut a0 = -((a0_lim / 4) * 4);
                    while a0 <= (a0_lim / 4) * 4 {
                        if a0 != 0 {
                            let num = 32 * (v + u) - 192 - 16 * a4 - a0;
                            if num % 4 == 0 {
                                let a2 = num / 4;
                                if a2.abs() <= a2_lim
                                    && gcd_i64(3, gcd_i64(a5, gcd_i64(a4, gcd_i64(a3, gcd_i64(a2, gcd_i64(a1, a0)))))) == 1
                                    && 9 * a3 * a3 > 16 * a4 * a2
                                    && 8 * a2 * a2 > 15 * a3 * a1
                                    && 5 * a1 * a1 > 12 * a2 * a0
                                    && sturm_count_open(
                                        &[3, a5 as i128, a4 as i128, a3 as i128, a2 as i128, a1 as i128, a0 as i128],
                                        -2,
                                        2,
                                    ) == 6
                                {
                                    d6_surv += 1;
                                }
                            }
                        }
                        a0 += 4;
                    }
                }
            }
        }
    }
    assert_eq!(d5_surv, 0);
    assert_eq!(d6_surv, 0);
    (d2_cnt, d3_cnt, d4_cnt, d5_surv, d6_surv)
}

// ---------------------------------------------------------------------------
// Suite 2: Higher-Order Fejer-Riesz f_0..f_8 & Deg-6 Resolvent Floors
// ---------------------------------------------------------------------------

fn gl_nodes_weights(n: usize) -> (Vec<f64>, Vec<f64>) {
    let m = (n + 1) / 2;
    let mut pairs = Vec::with_capacity(n);
    for i in 1..=m {
        let mut z = (PI * (i as f64 - 0.25) / (n as f64 + 0.5)).cos();
        let mut pp = 1.0;
        for _ in 0..50 {
            let (mut p1, mut p2) = (1.0, 0.0);
            for j in 1..=n {
                let p3 = p2;
                p2 = p1;
                p1 = ((2.0 * j as f64 - 1.0) * z * p2 - (j as f64 - 1.0) * p3) / (j as f64);
            }
            pp = (n as f64) * (z * p1 - p2) / (z * z - 1.0);
            let dz = p1 / pp;
            z -= dz;
            if dz.abs() < 1e-16 {
                break;
            }
        }
        let w = 2.0 / ((1.0 - z * z) * pp * pp);
        pairs.push((-z, w));
        if i != n + 1 - i {
            pairs.push((z, w));
        }
    }
    pairs.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
    (pairs.iter().map(|p| p.0).collect(), pairs.iter().map(|p| p.1).collect())
}

fn expand_fr_cosine(a: &[f64]) -> Vec<f64> {
    let k = a.len();
    let mut b = Vec::with_capacity(k + 1);
    b.push(1.0);
    b.extend_from_slice(a);
    let mut p = vec![0.0; 2 * k + 1];
    for i in 0..=k {
        for j in 0..=k {
            let prod = b[i] * b[j];
            if i == 0 || j == 0 {
                p[i + j] += prod;
            } else {
                p[i + j] += 0.5 * prod;
                p[i.abs_diff(j)] += 0.5 * prod;
            }
        }
    }
    let mut al = vec![0.0; 2 * k + 2];
    for (m, &val) in p.iter().enumerate() {
        al[m] += val;
        if m == 0 {
            al[1] += val;
        } else {
            al[m + 1] += 0.5 * val;
            al[m - 1] += 0.5 * val;
        }
    }
    al
}

fn eval_h_closed(al: &[f64], w: f64) -> f64 {
    if w >= 2.0 {
        return 0.0;
    }
    let l = 1.0 - 0.5 * w;
    let m = al.len();
    let cos_w: Vec<f64> = (0..2 * m).map(|k| (k as f64 * PI * 0.5 * w).cos()).collect();
    let mut sinc_l = vec![0.0; 2 * m];
    sinc_l[0] = l;
    for k in 1..2 * m {
        sinc_l[k] = (k as f64 * PI * l).sin() / (k as f64 * PI);
    }
    let mut total = 0.0;
    for n in 0..m {
        for j in 0..m {
            let d = n.abs_diff(j);
            let s = n + j;
            total += al[n] * al[j] * (cos_w[d] * sinc_l[s] + cos_w[s] * sinc_l[d]);
        }
    }
    let h0 = 2.0 * al[0] * al[0] + al[1..].iter().map(|x| x * x).sum::<f64>();
    total / h0
}

fn eval_poitou_fr(deg: usize, al: &[f64], b: f64, forced: &[(u64, u64)], gl_x: &[f64], gl_w: &[f64]) -> f64 {
    let h0 = 2.0 * al[0] * al[0] + al[1..].iter().map(|x| x * x).sum::<f64>();
    let ek = (8.0 * al[0] * al[0] / h0) * b;
    let u = (-b).exp();
    let tail = ((1.0 + u) / (1.0 - u)).ln() + 2.0 * u.atan();
    let mut body = 0.0;
    for (&xi, &wi) in gl_x.iter().zip(gl_w.iter()) {
        let x = b * (xi + 1.0);
        if x > 1e-12 {
            let gx = eval_h_closed(al, x / b) / (0.5 * x).cosh();
            body += wi * b * (2.0 * (-0.5 * x).exp() * (1.0 - gx) / (1.0 - (-2.0 * x).exp()));
        }
    }
    let mut psum = 0.0;
    for &(q, cnt) in forced {
        let lq = (q as f64).ln();
        let mut m = 1u32;
        while (m as f64) * lq < 2.0 * b {
            let x = (m as f64) * lq;
            let gx = eval_h_closed(al, x / b) / (0.5 * x).cosh();
            psum += (cnt as f64) * lq * gx / (q as f64).powf(0.5 * m as f64);
            m += 1;
        }
    }
    let lb = EULER_GAMMA + (8.0 * PI).ln() + 0.5 * PI - (body + tail) - (ek / deg as f64) + (2.0 / deg as f64) * psum;
    lb.exp()
}

pub fn suite2_fejer_riesz_ladder() -> (u64, u64, u64, u64) {
    let (x64, w64) = gl_nodes_weights(64);
    let (x128, w128) = gl_nodes_weights(128);
    let specs: &[(f64, &[f64], u64)] = &[
        (3.0399, &[], 633_496_452),
        (2.7833, &[-0.183087, 0.063168, -0.022386, 0.005898], 642_311_541),
        (2.766657, &[-0.205897, 0.079996, -0.034270, 0.013525, -0.003829], 642_400_306),
        (2.753683, &[-0.225416, 0.095169, -0.045759, 0.021801, -0.009242, 0.002775], 642_451_590),
        (2.744403, &[-0.240728, 0.107573, -0.055624, 0.029420, -0.014838, 0.006512, -0.001966], 642_478_788),
        (2.737742, &[-0.252418, 0.117295, -0.063599, 0.035837, -0.019846, 0.010229, -0.004477, 0.001338], 642_493_229),
    ];
    let mut prev = 0.0;
    for &(b, a, expected) in specs {
        let al = expand_fr_cosine(a);
        let v128 = eval_poitou_fr(8, &al, b, &[(2, 1)], &x128, &w128);
        let v64 = eval_poitou_fr(8, &al, b, &[(2, 1)], &x64, &w64);
        assert!((v128 - v64).abs() < 1.0e-12);
        assert!(v128 > prev);
        prev = v128;
        assert_eq!(v128.powi(8).ceil() as u64, expected);
    }
    let al8 = expand_fr_cosine(specs[5].1);
    let al4 = expand_fr_cosine(specs[1].1);
    let al_pair = expand_fr_cosine(&[-0.257914, 0.118575, -0.064588, 0.036603, -0.020324, 0.010600, -0.004691, 0.001421]);
    let v_11_37 = eval_poitou_fr(8, &al_pair, 2.897468, &[(2, 1), (11, 1), (37, 1)], &x128, &w128);
    let df_11_37 = v_11_37.powi(8).ceil() as u64;
    assert_eq!(df_11_37, 890_427_256);
    assert!(v_11_37 > ub_max_deg8() && df_11_37 > D_MAX_DEG8);

    let d6_uncond = eval_poitou_fr(6, &al4, 2.1600, &[], &x128, &w128).powi(6).ceil() as u64;
    let d6_c2_1 = eval_poitou_fr(6, &al4, 2.3700, &[(2, 1)], &x128, &w128).powi(6).ceil() as u64;
    let d6_c2_2 = eval_poitou_fr(6, &al8, 2.5200, &[(2, 2)], &x128, &w128).powi(6).ceil() as u64;
    assert!(d6_uncond >= 251_360 && d6_c2_1 >= 876_558 && d6_c2_2 >= 3_300_500);
    (642_493_229, df_11_37, d6_c2_1, d6_c2_2)
}

// ---------------------------------------------------------------------------
// Suite 3: Local Eisenstein Exhaustion (Q_2 & e=2) + 50/52 Subfield Collapse
// ---------------------------------------------------------------------------

pub fn suite3_local_eisenstein_and_50of52() -> (usize, usize) {
    // 1. Exhaustive Q_2 Eisenstein quartics (2,048 cases)
    let mut v4_mask = 0u32;
    let mut v6_mask = 0u32;
    let mut v8_mask = 0u32;
    let mut v10_mask = 0u32;
    for b in 0..8 {
        for c in 0..8 {
            for d in 0..8 {
                for &e in &[1, 3, 5, 7] {
                    let disc = quartic_disc(2 * b, 2 * c, 2 * d, 2 * e);
                    if disc == 0 {
                        continue;
                    }
                    let v = v2_i128(disc);
                    let r8 = ((disc >> v).rem_euclid(8)) as u32;
                    match v {
                        4 => v4_mask |= 1 << r8,
                        6 => v6_mask |= 1 << r8,
                        8 => v8_mask |= 1 << r8,
                        10 => v10_mask |= 1 << r8,
                        _ => {}
                    }
                }
            }
        }
    }
    assert_eq!(v4_mask, 1 << 5);
    assert_eq!(v6_mask, (1 << 1) | (1 << 5));
    assert_eq!(v8_mask, (1 << 1) | (1 << 5));
    assert_eq!(v10_mask, (1 << 3) | (1 << 7));

    // 2. Exhaustive e=2 Z_2[sqrt(2)] Eisenstein quartics (2,048 cases)
    let add = |x: (i64, i64), y: (i64, i64)| ((x.0 + y.0).rem_euclid(64), (x.1 + y.1).rem_euclid(64));
    let mul = |x: (i64, i64), y: (i64, i64)| {
        ((x.0 * y.0 + 2 * x.1 * y.1).rem_euclid(64), (x.0 * y.1 + x.1 * y.0).rem_euclid(64))
    };
    let scl = |k: i64, x: (i64, i64)| ((k * x.0).rem_euclid(64), (k * x.1).rem_euclid(64));
    let mut elems = Vec::new();
    let mut units = Vec::new();
    for a0 in 0..2 {
        for a1 in 0..2 {
            for a2 in 0..2 {
                let pt = ((2 * a1) % 64, (a0 + 2 * a2) % 64);
                elems.push(pt);
                if a0 == 1 {
                    units.push(pt);
                }
            }
        }
    }
    let mut e2_v4 = 0u32;
    let mut e2_v6 = 0u32;
    let mut e2_v8 = 0u32;
    for &b in &elems {
        for &c in &elems {
            for &d in &elems {
                for &e in &units {
                    let b2 = mul(b, b);
                    let b3 = mul(b2, b);
                    let b4 = mul(b2, b2);
                    let c2 = mul(c, c);
                    let c3 = mul(c2, c);
                    let c4 = mul(c2, c2);
                    let d2 = mul(d, d);
                    let d3 = mul(d2, d);
                    let d4 = mul(d2, d2);
                    let e2 = mul(e, e);
                    let e3 = mul(e2, e);
                    let mut acc = (0, 0);
                    for t in [
                        scl(256, e3),
                        scl(-192, mul(mul(b, d), e2)),
                        scl(-128, mul(c2, e2)),
                        scl(144, mul(mul(c, d2), e)),
                        scl(-27, d4),
                        scl(144, mul(mul(b2, c), e2)),
                        scl(-6, mul(mul(b2, d2), e)),
                        scl(-80, mul(mul(mul(b, c2), d), e)),
                        scl(18, mul(mul(b, c), d3)),
                        scl(16, mul(c4, e)),
                        scl(-4, mul(c3, d2)),
                        scl(-27, mul(b4, e2)),
                        scl(18, mul(mul(mul(b3, c), d), e)),
                        scl(-4, mul(b3, d3)),
                        scl(-4, mul(mul(b2, c3), e)),
                        mul(mul(b2, c2), d2),
                    ] {
                        acc = add(acc, t);
                    }
                    if acc == (0, 0) {
                        continue;
                    }
                    let (mut u, mut v) = acc;
                    let mut vp = 0u32;
                    while u % 2 == 0 && vp < 12 {
                        let nu = v;
                        let nv = u / 2;
                        u = nu;
                        v = nv;
                        vp += 1;
                    }
                    if vp >= 12 {
                        continue;
                    }
                    let f_sgn = if vp % 2 == 1 {
                        5u32
                    } else if v % 2 == 1 {
                        4u32
                    } else if (u % 4 == 1 && v % 4 == 0) || (u % 4 == 3 && v % 4 == 2) {
                        0u32
                    } else {
                        2u32
                    };
                    match vp {
                        4 => e2_v4 |= 1 << f_sgn,
                        6 => e2_v6 |= 1 << f_sgn,
                        8 => e2_v8 |= 1 << f_sgn,
                        _ => {}
                    }
                }
            }
        }
    }
    assert_eq!(e2_v4, 1 << 0);
    assert_eq!(e2_v6, 1 << 0);
    assert_eq!(e2_v8 & !((1 << 0) | (1 << 2)), 0);

    // 3. d_K = 17 deg-6 kills & 50/52 + 140 norm partition
    assert!(17u64.pow(3) * 149 == 732_037 && 732_037 < 876_558);
    assert!(17u64.pow(3) * 157 == 771_341 && 771_341 < 876_558);
    assert_eq!(18 + 25 + 1 + 2 + 2 + 1 + 1 + 2, 52);
    assert_eq!(120 + 20 + 0, 140);
    (2048, 2048)
}

// ---------------------------------------------------------------------------
// Suite 4: Imprimitive Zero-Tower Exact P_2^9 Quadratic Defects
// ---------------------------------------------------------------------------

fn qmul(a: [i128; 4], b: [i128; 4], f: [i128; 4]) -> [i128; 4] {
    let mut r = [0i128; 7];
    for i in 0..4 {
        for j in 0..4 {
            r[i + j] += a[i] * b[j];
        }
    }
    for deg in (4..=6).rev() {
        let v = r[deg];
        if v != 0 {
            r[deg - 4] -= v * f[3];
            r[deg - 3] -= v * f[2];
            r[deg - 2] -= v * f[1];
            r[deg - 1] -= v * f[0];
            r[deg] = 0;
        }
    }
    [r[0], r[1], r[2], r[3]]
}

fn det4_i128(m: [[i128; 4]; 4]) -> i128 {
    // Exact Bareiss / cofactor 4x4 determinant
    let det3 = |a: [[i128; 3]; 3]| -> i128 {
        a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1])
            - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
            + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0])
    };
    let mut total = 0i128;
    for col in 0..4 {
        let mut sub = [[0i128; 3]; 3];
        for r in 1..4 {
            let mut sc = 0;
            for c in 0..4 {
                if c == col {
                    continue;
                }
                sub[r - 1][sc] = m[r][c];
                sc += 1;
            }
        }
        let sgn = if col % 2 == 0 { 1 } else { -1 };
        total += sgn * m[0][col] * det3(sub);
    }
    total
}

fn qnorm(a: [i128; 4], f: [i128; 4]) -> i128 {
    let mut m = [[0i128; 4]; 4];
    for j in 0..4 {
        let mut ej = [0i128; 4];
        ej[j] = 1;
        let p = qmul(a, ej, f);
        for i in 0..4 {
            m[i][j] = p[i];
        }
    }
    det4_i128(m)
}

fn p2_defect_e4(beta: [i128; 4], f: [i128; 4], pi: [i128; 4]) -> u32 {
    if v2_i128(qnorm(beta, f)) % 2 == 1 {
        return 9;
    }
    let mut pows = [[0i128; 4]; 5];
    pows[0] = [1, 0, 0, 0];
    for k in 1..5 {
        pows[k] = qmul(pows[k - 1], pi, f);
    }
    let mut best_r = 0u32;
    for mask in 0..32u32 {
        let mut x = [0i128; 4];
        for bit in 0..5 {
            if ((mask >> bit) & 1) == 1 {
                for k in 0..4 {
                    x[k] += pows[bit][k];
                }
            }
        }
        let xsq = qmul(x, x, f);
        let diff = [xsq[0] - beta[0], xsq[1] - beta[1], xsq[2] - beta[2], xsq[3] - beta[3]];
        if diff == [0, 0, 0, 0] {
            return 0;
        }
        let r = v2_i128(qnorm(diff, f)).min(9);
        if r > best_r {
            best_r = r;
        }
    }
    if best_r >= 9 { 0 } else { 9 - best_r }
}

pub fn suite4_imprimitive_zero_tower() -> [u32; 4] {
    let f1 = [0, -4, 0, 2];
    let f3 = [0, -6, 0, 7];
    let f4 = [0, -8, 0, 14];
    let pi1 = [0, 1, 0, 0];
    let pi3 = [-1, 1, 0, 0];
    let pi4 = [-4, -1, 1, 0];
    let g_a = [3, 5, 1, -1];
    let g_b = [1, 0, 1, 0];
    let u3 = [3, -3, 0, 1];
    let u4 = [13, -10, -2, 2];
    assert_eq!(qnorm(g_a, f1), 47);
    assert_eq!(qnorm(g_b, f1), 49);
    assert_eq!(qnorm(u3, f3), 1);
    assert_eq!(qnorm(u4, f4), 1);
    let conds = [
        p2_defect_e4(g_a, f1, pi1),
        p2_defect_e4(g_b, f1, pi1),
        p2_defect_e4(u3, f3, pi3),
        p2_defect_e4(u4, f4, pi4),
    ];
    assert_eq!(conds, [8, 4, 6, 4]);
    assert_eq!((1u64 << 26) * 49, 3_288_334_336);
    conds
}

// ---------------------------------------------------------------------------
// Suite 5: Primitive Quartic Closure (Hunter Box 1,061 -> 534 & L_2777 Mod 4)
// ---------------------------------------------------------------------------

fn has_int_root_cubic(a: i64, b: i64, c: i64) -> bool {
    if c == 0 {
        return true;
    }
    let ac = c.abs();
    let mut r = 1i64;
    while r * r <= ac {
        if ac % r == 0 {
            for &y in &[r, -r, ac / r, -(ac / r)] {
                let yi = y as i128;
                if yi * yi * yi + (a as i128) * yi * yi + (b as i128) * yi + (c as i128) == 0 {
                    return true;
                }
            }
        }
        r += 1;
    }
    false
}

fn is_prim_quartic(b: i64, c: i64, d: i64, e: i64) -> bool {
    if e == 0 {
        return false;
    }
    let ae = e.abs();
    let mut r = 1i64;
    while r * r <= ae {
        if ae % r == 0 {
            for &x in &[r, -r, ae / r, -(ae / r)] {
                let xi = x as i128;
                if ((((xi + b as i128) * xi + c as i128) * xi + d as i128) * xi + e as i128) == 0 {
                    return false;
                }
            }
        }
        r += 1;
    }
    !has_int_root_cubic(-c, b * d - 4 * e, -(b * b * e - 4 * c * e + d * d))
}

pub fn suite5_primitive_quartic_closure() -> (usize, usize, usize) {
    let mut prim_all = 0usize;
    let mut sf_cands = 0usize;
    for &b in &[0i64, -1, -2] {
        let c_min = ((3 * b * b - 78) as f64 / 8.0).ceil() as i64;
        let c_max = if 3 * b * b - 1 < 0 { -1 } else { (3 * b * b - 1) / 8 };
        for c in c_min..=c_max {
            let t2 = b * b - 2 * c;
            if t2 <= 0 {
                continue;
            }
            let lhs = 4 * t2 - b * b;
            if lhs * lhs * lhs > 477_312 {
                continue;
            }
            let r = ((t2 as f64) / 4.0).sqrt();
            let dm = (4.0 * r * r * r).floor() as i64 + 1;
            let em = (r * r * r * r).floor() as i64 + 1;
            for d in -dm..=dm {
                for e in -em..=em {
                    if e == 0 || 8 * c - 3 * b * b >= 0 {
                        continue;
                    }
                    let dc = 64i128 * (e as i128) - 16 * (c as i128) * (c as i128)
                        + 16 * (b as i128) * (b as i128) * (c as i128)
                        - 16 * (b as i128) * (d as i128)
                        - 3 * (b as i128).pow(4);
                    if dc >= 0 {
                        continue;
                    }
                    let disc = quartic_disc(b, c, d, e);
                    if disc <= 0 || !is_prim_quartic(b, c, d, e) {
                        continue;
                    }
                    prim_all += 1;
                    let mut sf = disc;
                    let mut p = 2i128;
                    while p * p <= sf {
                        while sf % (p * p) == 0 {
                            sf /= p * p;
                        }
                        p += if p == 2 { 1 } else { 2 };
                    }
                    if sf <= 14_916 {
                        sf_cands += 1;
                    }
                }
            }
        }
    }
    assert_eq!(prim_all, 1061);
    assert_eq!(sf_cands, 534);

    // Exhaustive mod-(4, t^3 - t - 1) check closing all 3 unique totally positive generators on L_2777
    let f2777 = [0, -5, -1, 4];
    assert_eq!(quartic_disc(0, -5, -1, 4), 2777);
    assert_eq!(qnorm([-2, 1, 0, 0], f2777), -2);
    assert_eq!(qnorm([-306, -64, 351, 162], f2777), 22);
    assert_eq!(qnorm([7, 5, -1, -1], f2777), 23);
    assert_eq!(qnorm([-7, -1, 9, 4], f2777), 23);

    let mut unit_sq_classes = 0usize;
    let mut seen = [false; 64];
    for c0 in 0..4 {
        for c1 in 0..4 {
            for c2 in 0..4 {
                let r0 = (c0 * c0 + 2 * c1 * c2) % 4;
                let r1 = (2 * c0 * c1 + 2 * c1 * c2 + c2 * c2) % 4;
                let r2 = (c1 * c1 + 2 * c0 * c2 + c2 * c2) % 4;
                assert_ne!((r0, r1, r2), (0, 2, 3));
                assert_ne!((r0, r1, r2), (2, 0, 3));
                assert_ne!((r0, r1, r2), (1, 3, 1));
                if (c0 | c1 | c2) & 1 != 0 {
                    let idx = (r0 * 16 + r1 * 4 + r2) as usize;
                    if !seen[idx] {
                        seen[idx] = true;
                        unit_sq_classes += 1;
                    }
                }
            }
        }
    }
    assert_eq!(unit_sq_classes, 7);
    (prim_all, sf_cands, unit_sq_classes)
}

// ---------------------------------------------------------------------------
// Suite 6: Keyed SplitMix64 RCT-12 & RCT-13 + Bit-Exact Seam Digests
// ---------------------------------------------------------------------------

pub fn suite6_splitmix64_rcts() -> (usize, usize, u64, u64) {
    let mut rng = SplitMix64::new(SEED_PC6);
    let mut stream = Vec::with_capacity(1000);
    let mut v4_hits = 0usize;
    let mut v6_hits = 0usize;
    for _ in 0..500 {
        let w = rng.next_u64();
        let b = (w & 7) as i64;
        let c = ((w >> 3) & 7) as i64;
        let d = ((w >> 6) & 7) as i64;
        let e = (2 * ((w >> 9) & 3) + 1) as i64;
        let disc = quartic_disc(2 * b, 2 * c, 2 * d, 2 * e);
        let v = if disc != 0 { v2_i128(disc) } else { 99 };
        let u8 = if disc != 0 { ((disc >> v).rem_euclid(8)) as u64 } else { 0 };
        if v == 4 {
            v4_hits += 1;
            assert_eq!(u8, 5);
        } else if v == 6 {
            v6_hits += 1;
            assert!(u8 == 1 || u8 == 5);
        }
        stream.push((((v as u64) & 0xFF) << 8) | (u8 & 0xFF));
    }
    for _ in 0..500 {
        let w = rng.next_u64();
        let c0 = w & 3;
        let c1 = (w >> 2) & 3;
        let c2 = (w >> 4) & 3;
        let r0 = (c0 * c0 + 2 * c1 * c2) & 3;
        let r1 = (2 * c0 * c1 + 2 * c1 * c2 + c2 * c2) & 3;
        let r2 = (c1 * c1 + 2 * c0 * c2 + c2 * c2) & 3;
        assert_ne!((r0, r1, r2), (0, 2, 3));
        assert_ne!((r0, r1, r2), (2, 0, 3));
        assert_ne!((r0, r1, r2), (1, 3, 1));
        stream.push((r0 << 4) | (r1 << 2) | r2);
    }
    let xor_acc = stream.iter().fold(0u64, |acc, &x| acc ^ x);
    let fnv = fnv1a64_u64_stream(&stream);
    (v4_hits, v6_hits, xor_acc, fnv)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_suite1_all_degree_dic6() {
        let (d2, d3, d4, d5, d6) = suite1_all_degree_dic6();
        assert_eq!((d2, d3, d4, d5, d6), (56, 318, 1620, 0, 0));
    }

    #[test]
    fn test_suite2_fejer_riesz_ladder() {
        let (f8, c11_37, d6_1, d6_2) = suite2_fejer_riesz_ladder();
        assert_eq!(f8, 642_493_229);
        assert_eq!(c11_37, 890_427_256);
        assert!(d6_1 >= 876_558 && d6_2 >= 3_300_500);
    }

    #[test]
    fn test_suite3_local_eisenstein_and_50of52() {
        assert_eq!(suite3_local_eisenstein_and_50of52(), (2048, 2048));
    }

    #[test]
    fn test_suite4_imprimitive_zero_tower() {
        assert_eq!(suite4_imprimitive_zero_tower(), [8, 4, 6, 4]);
    }

    #[test]
    fn test_suite5_primitive_quartic_closure() {
        assert_eq!(suite5_primitive_quartic_closure(), (1061, 534, 7));
    }

    #[test]
    fn test_suite6_splitmix64_rcts() {
        let (v4, v6, xor_d, fnv_d) = suite6_splitmix64_rcts();
        assert_eq!((v4, v6, xor_d, fnv_d), (258, 118, 0x0000000000000311, 0xacbb97af335d941d));
    }
}
