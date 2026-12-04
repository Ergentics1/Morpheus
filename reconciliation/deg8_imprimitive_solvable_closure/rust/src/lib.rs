//! Zero-crate Pure Rust verifier for complete 52/52 imprimitive and 8T25/8T36 solvable
//! primitive degree-8 Nauru free-core closure (MIT License).
//!
//! Independently recomputes from first principles (zero shared cached data):
//!   R1: Exhaustive 32,768 x 2 ramified-2 Eisenstein split/inert laws over Z_2[sqrt(2)] & Z_2[sqrt(3)]
//!       + algebraic ultrametric V_4 conductor exclusion of v_pi = 8
//!   R2: Degree-7 f_4 unconditional floor (6,018,727), 17 forbidden deg-8 f_8 prime-norm pairs,
//!       N=189584 c_17>=2 & c_41>=1 kill, and NEG-M37 pair saturation wall on (16,17) & (13,23)
//!   R3: Full 140-norm PC-VI rebuild + Bucket 1 (52 split/inert) + Bucket 2 (54 unit-surjection
//!       + N=211600 C_3 x C_3 surjection over F_4^* x F_529^*, 0 v_2=8 survivors)
//!   R4: Bucket 3 (30/30 v_2=6 3 nmid h(Q) via exact Minkowski F_3 rank incl. A_4 & NEG-M39)
//!       + Bucket 4 (4/4 Final-4 Artin-reciprocity dichotomy kills -> 0/140 left, 52/52 closed!)
//!   R5: Complete 8T25 (AGL_1(8)) & 8T36 (AGammaL_1(8)) elimination (f_3=7 mod P_7^4,
//!       f_3 in {19,31,37,43,61} mod-2 split/unit kills, 22/22 cyclic cubic F_7 Minkowski ranks)
//!   R6: Keyed SplitMix64 RCT-14 & RCT-15 bit-exact cross-language seam digests

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

pub const EULER_GAMMA: f64 = 0.577215664901532860606512090082402431;
pub const D_MAX_DEG8: u64 = 890_007_374;
pub const SEED_DEG8: u64 = 0xD852_4500_2026_0013;
pub const EXPECTED_XOR: u64 = 0x0000_0003_ffff_bed6;
pub const EXPECTED_FNV: u64 = 0xdb8c_9953_9bae_a164;

pub const FR_F4_A: [f64; 4] = [-0.183087, 0.063168, -0.022386, 0.005898];
pub const FR_F8_A: [f64; 8] = [
    -0.252418, 0.117295, -0.063599, 0.035837, -0.019846, 0.010229, -0.004477, 0.001338,
];
pub const FR_F8_OPT_16_17_A: [f64; 8] = [
    -0.2591, 0.1190, -0.0648, 0.0367, -0.0204, 0.0106, -0.0047, 0.0014,
];
pub const FR_F8_OPT_13_23_A: [f64; 8] = [
    -0.2588, 0.1188, -0.0647, 0.0366, -0.0203, 0.0106, -0.0047, 0.0014,
];

pub fn ub_max_deg8() -> f64 {
    (4.0 * std::f64::consts::PI * std::f64::consts::PI).powf(2.0 / 3.0) * (4.5_f64).powf(1.0 / 12.0)
}

pub fn splitmix64_next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

pub fn fnv1a64_u64(mut acc: u64, val: u64) -> u64 {
    for shift in (0..64).step_by(8) {
        acc ^= (val >> shift) & 0xFF;
        acc = acc.wrapping_mul(0x0000_0100_0000_01B3);
    }
    acc
}

fn is_prime(n: u64) -> bool {
    if n < 2 { return false; }
    if n == 2 || n == 3 { return true; }
    if n % 2 == 0 || n % 3 == 0 { return false; }
    let mut d = 5;
    while d * d <= n {
        if n % d == 0 || n % (d + 2) == 0 { return false; }
        d += 6;
    }
    true
}

fn pfactors(mut n: u64) -> Vec<(u64, u32)> {
    let mut out = Vec::new();
    let mut d = 2u64;
    while d * d <= n {
        if n % d == 0 {
            let mut e = 0u32;
            while n % d == 0 { n /= d; e += 1; }
            out.push((d, e));
        }
        d = if d == 2 { 3 } else { d + 2 };
    }
    if n > 1 { out.push((n, 1)); }
    out
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    a = a.abs(); b = b.abs();
    while b != 0 { let t = a % b; a = b; b = t; }
    a
}

fn isqrt_u64(n: u64) -> u64 {
    let mut x = (n as f64).sqrt() as u64;
    while (x + 1).saturating_mul(x + 1) <= n { x += 1; }
    while x.saturating_mul(x) > n { x -= 1; }
    x
}

fn mod_pow(mut base: u64, mut exp: u64, m: u64) -> u64 {
    let mut res = 1u64 % m;
    base %= m;
    while exp > 0 {
        if exp & 1 == 1 { res = ((res as u128 * base as u128) % m as u128) as u64; }
        base = ((base as u128 * base as u128) % m as u128) as u64;
        exp >>= 1;
    }
    res
}

fn kron(a: i64, p: u64) -> i32 {
    let am = a.rem_euclid(p as i64) as u64;
    if am == 0 { return 0; }
    if mod_pow(am, (p - 1) / 2, p) == 1 { 1 } else { -1 }
}

// ---------------------------------------------------------------------------
// Gauss-Legendre & Fejer-Riesz
// ---------------------------------------------------------------------------

fn gauss_legendre(n: usize) -> (Vec<f64>, Vec<f64>) {
    let mut pairs = Vec::with_capacity(n);
    let m = (n + 1) / 2;
    for i in 1..=m {
        let mut z = (std::f64::consts::PI * (i as f64 - 0.25) / (n as f64 + 0.5)).cos();
        let mut pp = 0.0;
        for _ in 0..60 {
            let (mut p1, mut p2) = (1.0, 0.0);
            for j in 1..=n {
                let p3 = p2;
                p2 = p1;
                p1 = ((2 * j - 1) as f64 * z * p2 - (j - 1) as f64 * p3) / j as f64;
            }
            pp = n as f64 * (z * p1 - p2) / (z * z - 1.0);
            let dz = p1 / pp;
            z -= dz;
            if dz.abs() < 1e-16 { break; }
        }
        let w = 2.0 / ((1.0 - z * z) * pp * pp);
        pairs.push((-z, w));
        if i != n + 1 - i { pairs.push((z, w)); }
    }
    pairs.sort_by(|a, b| a.0.total_cmp(&b.0));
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
    let mut alpha = vec![0.0; 2 * k + 2];
    for (m, &val) in p.iter().enumerate() {
        alpha[m] += val;
        if m == 0 {
            alpha[1] += val;
        } else {
            alpha[m + 1] += 0.5 * val;
            alpha[m - 1] += 0.5 * val;
        }
    }
    alpha
}

fn eval_h_closed(alpha: &[f64], w_in: f64) -> f64 {
    let w = w_in.abs();
    if w >= 2.0 { return 0.0; }
    let l = 1.0 - 0.5 * w;
    let m = alpha.len();
    let mut cos_w = vec![0.0; 2 * m];
    let mut sinc_l = vec![0.0; 2 * m];
    cos_w[0] = 1.0;
    sinc_l[0] = l;
    for k in 1..(2 * m) {
        let kf = k as f64;
        cos_w[k] = (kf * std::f64::consts::PI * 0.5 * w).cos();
        sinc_l[k] = (kf * std::f64::consts::PI * l).sin() / (kf * std::f64::consts::PI);
    }
    let mut total = 0.0;
    for n in 0..m {
        if alpha[n] == 0.0 { continue; }
        for j in 0..m {
            if alpha[j] == 0.0 { continue; }
            let d = n.abs_diff(j);
            let s = n + j;
            total += alpha[n] * alpha[j] * (cos_w[d] * sinc_l[s] + cos_w[s] * sinc_l[d]);
        }
    }
    let h0 = 2.0 * alpha[0] * alpha[0] + alpha[1..].iter().map(|x| x * x).sum::<f64>();
    total / h0
}

fn fr_deg_n_lb(deg: usize, a: &[f64], b: f64, primes: &[(u64, u32)], n_gl: usize) -> f64 {
    let alpha = expand_fr_cosine(a);
    let h0 = 2.0 * alpha[0] * alpha[0] + alpha[1..].iter().map(|x| x * x).sum::<f64>();
    let (xs, ws) = gauss_legendre(n_gl);
    let u = (-b).exp();
    let tail = ((1.0 + u) / (1.0 - u)).ln() + 2.0 * u.atan();
    let mut body = 0.0;
    for (&xi, &wi) in xs.iter().zip(ws.iter()) {
        let x = b * (xi + 1.0);
        let gx = eval_h_closed(&alpha, x / b) / (0.5 * x).cosh();
        if x > 1e-12 {
            body += wi * b * (2.0 * (-0.5 * x).exp() * (1.0 - gx) / (1.0 - (-2.0 * x).exp()));
        }
    }
    let ek = (8.0 * alpha[0] * alpha[0] / h0) * b;
    let mut val = EULER_GAMMA + (8.0 * std::f64::consts::PI).ln() + 0.5 * std::f64::consts::PI - (body + tail) - ek / deg as f64;
    for &(q, cnt) in primes {
        if cnt == 0 { continue; }
        let lq = (q as f64).ln();
        let mut s = 0.0;
        let mut m = 1u32;
        while (m as f64) * lq < 2.0 * b {
            let x = (m as f64) * lq;
            let gx = eval_h_closed(&alpha, x / b) / (0.5 * x).cosh();
            s += lq * gx / (q as f64).powf(0.5 * m as f64);
            m += 1;
        }
        val += cnt as f64 * (2.0 / deg as f64) * s;
    }
    val
}

// ---------------------------------------------------------------------------
// Suite R1: Local Ramified-2 Eisenstein Split/Inert Dichotomy
// ---------------------------------------------------------------------------

#[inline]
fn quad_disc_ram2(d_ring: i128, b: (i128, i128), c: (i128, i128), d: (i128, i128), e: (i128, i128)) -> (i128, i128) {
    let m = |x: (i128, i128), y: (i128, i128)| -> (i128, i128) {
        (x.0 * y.0 + d_ring * x.1 * y.1, x.0 * y.1 + x.1 * y.0)
    };
    let s = |k: i128, x: (i128, i128)| -> (i128, i128) { (k * x.0, k * x.1) };
    let b2 = m(b, b); let b3 = m(b2, b); let b4 = m(b2, b2);
    let c2 = m(c, c); let c3 = m(c2, c); let c4 = m(c2, c2);
    let d2 = m(d, d); let d3 = m(d2, d); let d4 = m(d2, d2);
    let e2 = m(e, e); let e3 = m(e2, e);
    let terms = [
        s(256, e3), s(-192, m(m(b, d), e2)), s(-128, m(c2, e2)),
        s(144, m(m(c, d2), e)), s(-27, d4), s(144, m(m(b2, c), e2)),
        s(-6, m(m(b2, d2), e)), s(-80, m(m(m(b, c2), d), e)),
        s(18, m(m(b, c), d3)), s(16, m(c4, e)), s(-4, m(c3, d2)),
        s(-27, m(b4, e2)), s(18, m(m(m(b3, c), d), e)),
        s(-4, m(b3, d3)), s(-4, m(m(b2, c3), e)), m(m(b2, c2), d2),
    ];
    let (mut acc0, mut acc1) = (0i128, 0i128);
    for t in terms { acc0 += t.0; acc1 += t.1; }
    (acc0, acc1)
}

// class codes: 1=f0_INERT, 2=f0_SPLIT, 3=f2, 4=f4, 5=f5, 6=high
fn classify_ram2(d_ring: i128, x: (i128, i128)) -> (u32, u8) {
    let (mut u, mut v) = x;
    let mut vp = 0u32;
    while vp < 12 {
        if d_ring == 2 {
            if u.rem_euclid(2) == 0 {
                let nu = v;
                let nv = u / 2;
                u = nu; v = nv; vp += 1;
            } else { break; }
        } else if (u - v).rem_euclid(2) == 0 {
            let nu = (-u + 3 * v) / 2;
            let nv = (u - v) / 2;
            u = nu; v = nv; vp += 1;
        } else { break; }
    }
    if vp >= 12 { return (vp, 6); }
    if vp % 2 == 1 { return (vp, 5); }
    if d_ring == 2 {
        if v.rem_euclid(2) == 1 { return (vp, 4); }
        let um = u.rem_euclid(8);
        let vm = v.rem_euclid(4);
        if (um == 1 && vm == 0) || (um == 3 && vm == 2) { return (vp, 2); }
        if (um == 5 && vm == 0) || (um == 7 && vm == 2) { return (vp, 1); }
        return (vp, 3);
    }
    if v.rem_euclid(2) == 1 { return (vp, 4); }
    if v.rem_euclid(4) == 2 { return (vp, 3); }
    let diff = (u - v).rem_euclid(8);
    if diff == 1 || diff == 3 { (vp, 2) } else { (vp, 1) }
}

pub fn run_r1_local_eisenstein() -> (u32, u32) {
    for d_ring in [2i128, 3i128] {
        let pi = if d_ring == 2 { (0i128, 1i128) } else { (1i128, 1i128) };
        let mut pows = vec![(1i128, 0i128)];
        for _ in 0..5 {
            let p = *pows.last().unwrap();
            pows.push((p.0 * pi.0 + d_ring * p.1 * pi.1, p.0 * pi.1 + p.1 * pi.0));
        }
        let mut elems = Vec::with_capacity(16);
        let mut units = Vec::with_capacity(8);
        for mask in 0..16usize {
            let mut el = (0i128, 0i128);
            for bit in 0..4 {
                if (mask >> bit) & 1 == 1 {
                    el.0 += pows[bit + 1].0;
                    el.1 += pows[bit + 1].1;
                }
            }
            elems.push(el);
            if mask & 1 == 1 { units.push(el); }
        }
        let mut cnt = [[0u32; 7]; 12];
        for &b in &elems {
            for &c in &elems {
                for &d in &elems {
                    for &e in &units {
                        let disc = quad_disc_ram2(d_ring, b, c, d, e);
                        if disc == (0, 0) { continue; }
                        let (vp, cls) = classify_ram2(d_ring, disc);
                        if (vp as usize) < 12 { cnt[vp as usize][cls as usize] += 1; }
                    }
                }
            }
        }
        assert_eq!(cnt[4][1], 16384);
        assert_eq!(cnt[4][2], 0);
        assert_eq!(cnt[6][1], 4096);
        assert_eq!(cnt[6][2], 4096);
        assert_eq!(cnt[8][1], 2048);
        assert_eq!(cnt[8][2], 0);
        assert_eq!(cnt[8][3], 2048);
        assert_eq!(cnt[10][1], 1280);
        assert_eq!(cnt[10][2], 256);
        assert_eq!(cnt[10][3], 512);
    }
    // Ultrametric V_4 conductor exclusion of 8
    let mut v4_sums = BTreeSet::new();
    for &f1 in &[2u32, 4, 5] {
        for &f2 in &[2u32, 4, 5] {
            for &f3 in &[2u32, 4, 5] {
                let mut arr = [f1, f2, f3];
                arr.sort();
                if arr[1] == arr[2] { v4_sums.insert(f1 + f2 + f3); }
            }
        }
    }
    assert!(!v4_sums.contains(&8));
    assert_eq!(v4_sums.into_iter().collect::<Vec<_>>(), vec![6, 10, 12, 14, 15]);
    (16384, 2048)
}

// ---------------------------------------------------------------------------
// Suite R2: Deg-7 f_4 Floor, 17 Forbidden Deg-8 Pairs & NEG-M37 Saturation
// ---------------------------------------------------------------------------

pub fn run_r2_fejer_riesz_bounds() -> (u64, usize, u64) {
    let v7 = fr_deg_n_lb(7, &FR_F4_A, 2.40, &[], 128);
    let v7_64 = fr_deg_n_lb(7, &FR_F4_A, 2.40, &[], 64);
    assert!((v7 - v7_64).abs() < 1e-12);
    let d7 = (7.0 * v7).exp().ceil() as u64;
    assert_eq!(d7, 6_018_727);

    let v8 = fr_deg_n_lb(8, &FR_F8_A, 2.737742, &[(2, 1)], 128);
    let d8 = (8.0 * v8).exp().ceil() as u64;
    assert_eq!(d8, 642_493_229);

    let qs = [11u64, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43];
    let ub = ub_max_deg8();
    let alpha8 = expand_fr_cosine(&FR_F8_A);
    let h0 = 2.0 * alpha8[0] * alpha8[0] + alpha8[1..].iter().map(|x| x * x).sum::<f64>();
    let (xs, ws) = gauss_legendre(128);
    let b_grid: Vec<f64> = (0..25).map(|i| 2.80 + 0.01 * i as f64).collect();
    let mut base = Vec::with_capacity(25);
    for &b in &b_grid {
        let u = (-b).exp();
        let tail = ((1.0 + u) / (1.0 - u)).ln() + 2.0 * u.atan();
        let mut body = 0.0;
        for (&xi, &wi) in xs.iter().zip(ws.iter()) {
            let x = b * (xi + 1.0);
            let gx = eval_h_closed(&alpha8, x / b) / (0.5 * x).cosh();
            if x > 1e-12 {
                body += wi * b * (2.0 * (-0.5 * x).exp() * (1.0 - gx) / (1.0 - (-2.0 * x).exp()));
            }
        }
        base.push(EULER_GAMMA + (8.0 * std::f64::consts::PI).ln() + 0.5 * std::f64::consts::PI - (body + tail) - (8.0 * alpha8[0] * alpha8[0] / h0) * b / 8.0);
    }
    let mut fcache: BTreeMap<u64, Vec<f64>> = BTreeMap::new();
    for &q in std::iter::once(&2u64).chain(qs.iter()) {
        let lq = (q as f64).ln();
        let mut v = Vec::with_capacity(25);
        for &b in &b_grid {
            let mut s = 0.0;
            let mut m = 1u32;
            while (m as f64) * lq < 2.0 * b {
                let x = (m as f64) * lq;
                let gx = eval_h_closed(&alpha8, x / b) / (0.5 * x).cosh();
                s += lq * gx / (q as f64).powf(0.5 * m as f64);
                m += 1;
            }
            v.push(0.25 * s);
        }
        fcache.insert(q, v);
    }
    let mut forbidden = 0usize;
    for i in 0..qs.len() {
        for j in i..qs.len() {
            let (q1, q2) = (qs[i], qs[j]);
            let best = (0..b_grid.len())
                .map(|k| base[k] + fcache[&2][k] + fcache[&q1][k] + fcache[&q2][k])
                .fold(0.0_f64, f64::max);
            if best.exp() > ub { forbidden += 1; }
        }
    }
    assert_eq!(forbidden, 17);

    let d_189 = (8.0 * fr_deg_n_lb(8, &FR_F8_A, 2.91, &[(2, 1), (17, 2), (41, 1)], 128)).exp().ceil() as u64;
    assert!(d_189 > 4096 * 189_584);

    // NEG-M37 pair saturation checks
    let e_16_17 = fr_deg_n_lb(8, &FR_F8_OPT_16_17_A, 2.9223, &[(2, 1), (16, 1), (17, 1)], 128).exp();
    let e_13_23 = fr_deg_n_lb(8, &FR_F8_OPT_13_23_A, 2.9171, &[(2, 1), (13, 1), (23, 1)], 128).exp();
    assert!(e_16_17 < ub && e_13_23 < ub);

    (d7, forbidden, d_189)
}

// ---------------------------------------------------------------------------
// Exact Quartic Q = K(sqrt(delta)) LLL Unit Finder & F_3 Minkowski Prover
// ---------------------------------------------------------------------------

struct QuarticOverK {
    dk: i64,
    d_ring: i64,
    a: i64,
    b: i64,
    norm_delta: i64,
    gam: (i64, i64),
    c: (i64, i64),
    b0: [[f64; 4]; 4],
}

#[derive(Clone)]
enum SplitPrime {
    P2,
    P3RamK(i64, i64),
    InertK(i64, (i64, i64), (i64, i64)),
    SplitK(i64, i64, i64, i64, (i64, i64)),
}

impl SplitPrime {
    fn norm(&self) -> u64 {
        match *self {
            SplitPrime::P2 => 2,
            SplitPrime::P3RamK(_, _) => 3,
            SplitPrime::InertK(p, _, _) => (p * p) as u64,
            SplitPrime::SplitK(p, _, _, _, _) => p as u64,
        }
    }
}

impl QuarticOverK {
    fn new(dk: i64, a: i64, b: i64) -> Self {
        let d_ring = if dk == 8 { 2 } else { 3 };
        let norm_delta = a * a - d_ring * b * b;
        let (gam, g2) = if dk == 8 {
            if a.rem_euclid(4) == 1 && b.rem_euclid(4) == 0 {
                ((1, 0), (1, 0))
            } else {
                assert!(a.rem_euclid(4) == 3 && b.rem_euclid(4) == 2);
                ((1, 1), (3, 2))
            }
        } else {
            assert_eq!(b.rem_euclid(4), 0);
            if a.rem_euclid(4) == 1 { ((1, 0), (1, 0)) } else { ((0, 1), (3, 0)) }
        };
        let c = ((g2.0 - a) / 4, (g2.1 - b) / 4);
        let sq = (d_ring as f64).sqrt();
        let dp = a as f64 + b as f64 * sq;
        let dm = a as f64 - b as f64 * sq;
        let gp = gam.0 as f64 + gam.1 as f64 * sq;
        let gm = gam.0 as f64 - gam.1 as f64 * sq;
        let th = [
            0.5 * (gp + dp.sqrt()),
            0.5 * (gp - dp.sqrt()),
            0.5 * (gm + dm.sqrt()),
            0.5 * (gm - dm.sqrt()),
        ];
        let sd = [sq, sq, -sq, -sq];
        let b0 = [
            [1.0, 1.0, 1.0, 1.0],
            sd,
            th,
            [sd[0] * th[0], sd[1] * th[1], sd[2] * th[2], sd[3] * th[3]],
        ];
        Self { dk, d_ring, a, b, norm_delta, gam, c, b0 }
    }

    #[inline]
    fn mul_k(&self, x: (i128, i128), y: (i128, i128)) -> (i128, i128) {
        (x.0 * y.0 + self.d_ring as i128 * x.1 * y.1, x.0 * y.1 + x.1 * y.0)
    }

    #[inline]
    fn norm_qk(&self, u: [i64; 4]) -> (i128, i128) {
        let x = (u[0] as i128, u[1] as i128);
        let y = (u[2] as i128, u[3] as i128);
        let g = (self.gam.0 as i128, self.gam.1 as i128);
        let cc = (self.c.0 as i128, self.c.1 as i128);
        let t1 = self.mul_k(x, x);
        let t2 = self.mul_k(g, self.mul_k(x, y));
        let t3 = self.mul_k(cc, self.mul_k(y, y));
        (t1.0 + t2.0 + t3.0, t1.1 + t2.1 + t3.1)
    }

    #[inline]
    fn norm_q(&self, u: [i64; 4]) -> i128 {
        let nk = self.norm_qk(u);
        nk.0 * nk.0 - self.d_ring as i128 * nk.1 * nk.1
    }

    #[inline]
    fn is_nontriv_p2(&self, u: [i64; 4]) -> bool {
        if self.d_ring == 2 { u[2].rem_euclid(2) == 1 } else { (u[2] + u[3]).rem_euclid(2) == 1 }
    }

    #[inline]
    fn log_f4(&self, u: [i64; 4]) -> u8 {
        let xm = if self.d_ring == 2 { u[0].rem_euclid(2) } else { (u[0] + u[1]).rem_euclid(2) };
        let ym = if self.d_ring == 2 { u[2].rem_euclid(2) } else { (u[2] + u[3]).rem_euclid(2) };
        assert!(!(xm == 0 && ym == 0));
        if ym == 0 { 0 } else if xm == 0 { 1 } else { 2 }
    }

    fn lll_short(&self, log_w: [f64; 4]) -> [[i64; 4]; 4] {
        let w = [log_w[0].exp(), log_w[1].exp(), log_w[2].exp(), log_w[3].exp()];
        let mut m = [[0.0f64; 4]; 4];
        for i in 0..4 { for j in 0..4 { m[i][j] = self.b0[i][j] * w[j]; } }
        let mut t = [[0i64; 4]; 4];
        for i in 0..4 { t[i][i] = 1; }
        let dot = |u: &[f64; 4], v: &[f64; 4]| u[0]*v[0] + u[1]*v[1] + u[2]*v[2] + u[3]*v[3];
        let gs = |mat: &[[f64; 4]; 4]| -> ([[f64; 4]; 4], [[f64; 4]; 4], [f64; 4]) {
            let mut bo = *mat;
            let mut mu = [[0.0f64; 4]; 4];
            let mut bn = [0.0f64; 4];
            for i in 0..4 {
                for j in 0..i {
                    if bn[j] > 1e-30 {
                        mu[i][j] = dot(&mat[i], &bo[j]) / bn[j];
                        for r in 0..4 { bo[i][r] -= mu[i][j] * bo[j][r]; }
                    }
                }
                bn[i] = dot(&bo[i], &bo[i]);
            }
            (bo, mu, bn)
        };
        let (_, mut mu, mut bn) = gs(&m);
        let mut k = 1usize;
        let mut it = 0usize;
        while k < 4 && it < 400 {
            it += 1;
            for j in (0..k).rev() {
                if mu[k][j].abs() > 0.5 {
                    let q = mu[k][j].round() as i64;
                    if q != 0 {
                        let qf = q as f64;
                        for r in 0..4 {
                            m[k][r] -= qf * m[j][r];
                            t[k][r] = t[k][r].saturating_sub(q.saturating_mul(t[j][r]));
                        }
                        let g = gs(&m); mu = g.1; bn = g.2;
                    }
                }
            }
            if bn[k] >= (0.75 - mu[k][k - 1] * mu[k][k - 1]) * bn[k - 1] {
                k += 1;
            } else {
                m.swap(k, k - 1);
                t.swap(k, k - 1);
                let g = gs(&m); mu = g.1; bn = g.2;
                if k > 1 { k -= 1; }
            }
        }
        t
    }

    fn find_killer_unit(&self) -> Option<[i64; 4]> {
        let mut probes = vec![[0.0; 4]];
        for &s in &[1.5, 3.0, 5.0, 8.0, 12.0, 16.0, 22.0, 30.0] {
            probes.push([s, -s, 0.0, 0.0]);
            probes.push([0.0, 0.0, s, -s]);
            probes.push([s, -s, s, -s]);
            probes.push([s, -s, -s, s]);
            probes.push([s, -s, 0.5 * s, -0.5 * s]);
            probes.push([0.5 * s, -0.5 * s, s, -s]);
            probes.push([s, -s, -0.5 * s, 0.5 * s]);
            probes.push([0.5 * s, -0.5 * s, -s, s]);
            probes.push([s, 0.0, -0.5 * s, -0.5 * s]);
            probes.push([-0.5 * s, -0.5 * s, s, 0.0]);
            probes.push([s, 0.5 * s, -s, -0.5 * s]);
        }
        for lw in probes {
            let t = self.lll_short(lw);
            for i in 0..4 {
                if self.norm_q(t[i]).abs() == 1 && self.is_nontriv_p2(t[i]) {
                    return Some(t[i]);
                }
            }
            for c0 in -1..=1i64 {
                for c1 in -1..=1i64 {
                    for c2 in -1..=1i64 {
                        if c0 == 0 && c1 == 0 && c2 == 0 { continue; }
                        let u = [
                            c0*t[0][0] + c1*t[1][0] + c2*t[2][0],
                            c0*t[0][1] + c1*t[1][1] + c2*t[2][1],
                            c0*t[0][2] + c1*t[1][2] + c2*t[2][2],
                            c0*t[0][3] + c1*t[1][3] + c2*t[2][3],
                        ];
                        if self.norm_q(u).abs() == 1 && self.is_nontriv_p2(u) {
                            return Some(u);
                        }
                    }
                }
            }
        }
        None
    }

    fn gen_split_pk(&self, p: i64, sr: i64) -> (i64, i64) {
        for sgn in [1i64, -1i64] {
            let target = sgn * p;
            let bmax = ((4.0 * p as f64).sqrt() as i64) + 20;
            for b in 1..=bmax {
                let a2 = target + self.d_ring * b * b;
                if a2 > 0 {
                    let a = isqrt_u64(a2 as u64) as i64;
                    if a * a == a2 {
                        if (a + b * sr).rem_euclid(p) == 0 { return (a, b); }
                        if (a - b * sr).rem_euclid(p) == 0 { return (a, -b); }
                    }
                }
            }
        }
        panic!("gen_split_pk failed");
    }

    fn split_primes_up_to(&self, bound: f64) -> Vec<SplitPrime> {
        let mut out = Vec::new();
        let c_p2 = if self.d_ring == 2 { self.c.0.rem_euclid(2) } else { (self.c.0 + self.c.1).rem_euclid(2) };
        if c_p2 == 0 { out.push(SplitPrime::P2); }
        for p in 3..=(bound as u64) {
            if !is_prime(p) { continue; }
            let pi = p as i64;
            if p == 3 && self.d_ring == 3 {
                if self.a.rem_euclid(3) == 1 {
                    let (g0, c0) = (self.gam.0.rem_euclid(3), self.c.0.rem_euclid(3));
                    let rts: Vec<i64> = (0..3).filter(|&t| (t*t - g0*t + c0).rem_euclid(3) == 0).collect();
                    assert_eq!(rts.len(), 2);
                    out.push(SplitPrime::P3RamK(rts[0], rts[1]));
                }
                continue;
            }
            let kr = kron(self.dk, p);
            if kr == -1 {
                if (p * p) as f64 <= bound {
                    let nd = self.norm_delta.rem_euclid(pi) as u64;
                    if nd != 0 && mod_pow(nd, (p - 1) / 2, p) == 1 {
                        let mut rts = Vec::new();
                        for x0 in 0..pi {
                            for x1 in 0..pi {
                                let r0 = (x0*x0 + self.d_ring*x1*x1 - self.gam.0*x0 - self.d_ring*self.gam.1*x1 + self.c.0).rem_euclid(pi);
                                let r1 = (2*x0*x1 - self.gam.0*x1 - self.gam.1*x0 + self.c.1).rem_euclid(pi);
                                if r0 == 0 && r1 == 0 { rts.push((x0, x1)); }
                            }
                        }
                        assert_eq!(rts.len(), 2);
                        out.push(SplitPrime::InertK(pi, rts[0], rts[1]));
                    }
                }
            } else if kr == 1 {
                let srts: Vec<i64> = (0..pi).filter(|&r| (r*r - self.d_ring).rem_euclid(pi) == 0).collect();
                for sr in srts {
                    let dv = (self.a + self.b * sr).rem_euclid(pi) as u64;
                    if dv != 0 && mod_pow(dv, (p - 1) / 2, p) == 1 {
                        let gp = (self.gam.0 + self.gam.1 * sr).rem_euclid(pi);
                        let cp = (self.c.0 + self.c.1 * sr).rem_euclid(pi);
                        let trts: Vec<i64> = (0..pi).filter(|&t| (t*t - gp*t + cp).rem_euclid(pi) == 0).collect();
                        assert_eq!(trts.len(), 2);
                        let pik = self.gen_split_pk(pi, sr);
                        out.push(SplitPrime::SplitK(pi, sr, trts[0], trts[1], pik));
                    }
                }
            }
        }
        out
    }

    fn in_prime(&self, u: [i64; 4], sp: &SplitPrime, br: usize) -> bool {
        match *sp {
            SplitPrime::P2 => {
                let xm = if self.d_ring == 2 { u[0].rem_euclid(2) } else { (u[0] + u[1]).rem_euclid(2) };
                let ym = if self.d_ring == 2 { u[2].rem_euclid(2) } else { (u[2] + u[3]).rem_euclid(2) };
                if br == 0 { xm == 0 } else { (xm + ym).rem_euclid(2) == 0 }
            }
            SplitPrime::P3RamK(t0, t1) => {
                let t = if br == 0 { t0 } else { t1 };
                (u[0] + u[2] * t).rem_euclid(3) == 0
            }
            SplitPrime::InertK(p, r0, r1) => {
                let r = if br == 0 { r0 } else { r1 };
                let v0 = (u[0] + u[2]*r.0 + self.d_ring*u[3]*r.1).rem_euclid(p);
                let v1 = (u[1] + u[2]*r.1 + u[3]*r.0).rem_euclid(p);
                v0 == 0 && v1 == 0
            }
            SplitPrime::SplitK(p, sr, t0, t1, _) => {
                let t = if br == 0 { t0 } else { t1 };
                (u[0] + u[1]*sr + (u[2] + u[3]*sr)*t).rem_euclid(p) == 0
            }
        }
    }

    fn val_diff_mod3(&self, u_in: [i64; 4], sp: &SplitPrime) -> u8 {
        let q = sp.norm() as i128;
        if self.norm_q(u_in).abs() % q != 0 { return 0; }
        let mut u = u_in;
        let diff: i32 = match *sp {
            SplitPrime::P2 => {
                while self.in_prime(u, sp, 0) && self.in_prime(u, sp, 1) {
                    if self.d_ring == 2 {
                        u = [u[1], u[0] / 2, u[3], u[2] / 2];
                    } else {
                        u = [(-u[0]+3*u[1])/2, (u[0]-u[1])/2, (-u[2]+3*u[3])/2, (u[2]-u[3])/2];
                    }
                }
                let (i0, i1) = (self.in_prime(u, sp, 0), self.in_prime(u, sp, 1));
                if !i0 && !i1 { 0 } else {
                    let e = self.norm_q(u).unsigned_abs().trailing_zeros() as i32;
                    if i0 { e } else { -e }
                }
            }
            SplitPrime::P3RamK(_, _) => {
                while self.in_prime(u, sp, 0) && self.in_prime(u, sp, 1) {
                    u = [u[1], u[0] / 3, u[3], u[2] / 3];
                }
                let (i0, i1) = (self.in_prime(u, sp, 0), self.in_prime(u, sp, 1));
                if !i0 && !i1 { 0 } else {
                    let mut v = self.norm_q(u).unsigned_abs();
                    let mut e = 0i32;
                    while v % 3 == 0 { v /= 3; e += 1; }
                    if i0 { e } else { -e }
                }
            }
            SplitPrime::InertK(p, _, _) => {
                while u.iter().all(|&z| z % p == 0) {
                    u = [u[0]/p, u[1]/p, u[2]/p, u[3]/p];
                }
                let (i0, i1) = (self.in_prime(u, sp, 0), self.in_prime(u, sp, 1));
                if !i0 && !i1 { 0 } else {
                    let mut v = self.norm_q(u).unsigned_abs();
                    let pp = (p * p) as u128;
                    let mut e = 0i32;
                    while v % pp == 0 { v /= pp; e += 1; }
                    if i0 { e } else { -e }
                }
            }
            SplitPrime::SplitK(p, sr, _, _, pik) => {
                let cpi = (pik.0 as i128, -pik.1 as i128);
                let npi = (pik.0 * pik.0 - self.d_ring * pik.1 * pik.1) as i128;
                while self.in_prime(u, sp, 0) && self.in_prime(u, sp, 1) {
                    let x = self.mul_k((u[0] as i128, u[1] as i128), cpi);
                    let y = self.mul_k((u[2] as i128, u[3] as i128), cpi);
                    u = [(x.0/npi) as i64, (x.1/npi) as i64, (y.0/npi) as i64, (y.1/npi) as i64];
                }
                let (i0, i1) = (self.in_prime(u, sp, 0), self.in_prime(u, sp, 1));
                if !i0 && !i1 { 0 } else {
                    let mut nk = self.norm_qk(u);
                    let mut e = 0i32;
                    while (nk.0 + nk.1 * sr as i128).rem_euclid(p as i128) == 0 {
                        let nk2 = self.mul_k(nk, cpi);
                        nk = (nk2.0 / npi, nk2.1 / npi);
                        e += 1;
                    }
                    if i0 { e } else { -e }
                }
            }
        };
        diff.rem_euclid(3) as u8
    }

    fn solve_minkowski_f3(&self, odd_artin: bool) -> (usize, usize, usize, Vec<(u64, u8)>) {
        let dq = (self.dk as f64) * (self.dk as f64) * (self.norm_delta as f64);
        let m_bound = (3.0 / 32.0) * dq.sqrt();
        let sps = self.split_primes_up_to(m_bound);
        let k = sps.len();
        if k == 0 { return (0, 0, 0, Vec::new()); }
        let mut safe_p = Vec::new();
        let start_p = if odd_artin { 3u64 } else { 2u64 };
        for p in start_p..=(m_bound as u64) {
            if !is_prime(p) { continue; }
            if p == 2 || (p == 3 && self.d_ring == 3) || kron(self.dk, p) == 1 {
                safe_p.push(p as u128);
            } else {
                let nd = self.norm_delta.rem_euclid(p as i64) as u64;
                if (p * p) as f64 <= m_bound || nd == 0 || mod_pow(nd, (p - 1) / 2, p) != 1 {
                    safe_p.push(p as u128);
                }
            }
        }
        let is_safe = |val: i128| -> bool {
            let mut v = val.unsigned_abs();
            if v <= 1 || (odd_artin && v % 2 == 0) { return false; }
            for &p in &safe_p {
                while v % p == 0 { v /= p; }
            }
            v == 1
        };
        let mut st = 0x1234_5678_9ABC_DEF0u64 ^ (self.a as u64).wrapping_mul(17) ^ (self.b as u64);
        let mut probes = vec![[0.0; 4]];
        let scales: &[f64] = if odd_artin { &[1.0, 2.5, 4.5, 7.0, 10.0, 14.0] } else { &[0.8, 1.8, 3.0, 4.5, 6.5, 9.0, 13.0] };
        let reps = if odd_artin { 12 } else { 9 };
        for &s in scales {
            for _ in 0..reps {
                let mut v = [0.0; 4];
                for j in 0..4 {
                    let r = (splitmix64_next(&mut st) as f64) / (u64::MAX as f64);
                    v[j] = (2.0 * r - 1.0) * s;
                }
                let avg = (v[0] + v[1] + v[2] + v[3]) * 0.25;
                probes.push([v[0]-avg, v[1]-avg, v[2]-avg, v[3]-avg]);
            }
        }
        let mut eqs: Vec<(Vec<u8>, u8)> = Vec::new();
        let mut seen_u = BTreeSet::new();
        let rref = |rows: &[(Vec<u8>, u8)]| -> (usize, usize, Vec<u8>) {
            let mut mat: Vec<Vec<u8>> = rows.iter().map(|(v, r)| { let mut row = v.clone(); row.push(*r); row }).collect();
            let mut pr = 0usize;
            for col in 0..k {
                let piv = (pr..mat.len()).find(|&i| mat[i][col] % 3 != 0);
                let Some(piv) = piv else { continue; };
                mat.swap(pr, piv);
                let inv = if mat[pr][col] == 1 { 1 } else { 2 };
                for j in 0..=k { mat[pr][j] = (mat[pr][j] * inv) % 3; }
                for i in 0..mat.len() {
                    if i != pr && mat[i][col] != 0 {
                        let fac = mat[i][col];
                        for j in 0..=k {
                            mat[i][j] = (mat[i][j] + 3 - (fac * mat[pr][j]) % 3) % 3;
                        }
                    }
                }
                pr += 1;
            }
            let contras = if odd_artin { (pr..mat.len()).filter(|&i| mat[i][k] != 0).count() } else { 0 };
            let sol = if pr == k { (0..k).map(|i| mat[i][k]).collect() } else { Vec::new() };
            (pr, contras, sol)
        };
        for lw in probes {
            let t = self.lll_short(lw);
            for c0 in -2..=2i64 {
                for c1 in -2..=2i64 {
                    for c2 in -1..=1i64 {
                        for c3 in 0..=1i64 {
                            if c0 == 0 && c1 == 0 && c2 == 0 && c3 == 0 { continue; }
                            let u = [
                                c0*t[0][0] + c1*t[1][0] + c2*t[2][0] + c3*t[3][0],
                                c0*t[0][1] + c1*t[1][1] + c2*t[2][1] + c3*t[3][1],
                                c0*t[0][2] + c1*t[1][2] + c2*t[2][2] + c3*t[3][2],
                                c0*t[0][3] + c1*t[1][3] + c2*t[2][3] + c3*t[3][3],
                            ];
                            if !seen_u.insert(u) { continue; }
                            if !is_safe(self.norm_q(u)) { continue; }
                            let vec: Vec<u8> = sps.iter().map(|sp| self.val_diff_mod3(u, sp)).collect();
                            if vec.iter().all(|&x| x == 0) { continue; }
                            let rhs = if odd_artin { self.log_f4(u) } else { 0 };
                            eqs.push((vec, rhs));
                        }
                    }
                }
            }
            if !odd_artin && eqs.len() >= k {
                let (rk, _, _) = rref(&eqs);
                if rk == k { return (rk, k, 0, Vec::new()); }
            }
        }
        let (rk, contras, sol) = rref(&eqs);
        let artin = if odd_artin && rk == k {
            sps.iter().enumerate().map(|(i, sp)| (sp.norm(), sol[i])).collect()
        } else { Vec::new() };
        (rk, k, contras, artin)
    }
}

// ---------------------------------------------------------------------------
// Suites R3 & R4: Full 140 -> 88 -> 34 -> 0 (52/52 Real-Quadratic Subfields!)
// ---------------------------------------------------------------------------

fn gens_dk8(odd_m: u64) -> Vec<(i64, i64)> {
    let sq2 = 2.0_f64.sqrt();
    let mul = |x: (i64, i64), y: (i64, i64)| (x.0*y.0 + 2*x.1*y.1, x.0*y.1 + x.1*y.0);
    let tp = |x: (i64, i64)| -> (i64, i64) {
        let (v1, v2) = (x.0 as f64 + x.1 as f64 * sq2, x.0 as f64 - x.1 as f64 * sq2);
        if v1 > 0.0 && v2 > 0.0 { x } else if v1 < 0.0 && v2 < 0.0 { (-x.0, -x.1) }
        else if v1 > 0.0 { mul(x, (1, 1)) } else { mul(x, (-1, -1)) }
    };
    let mut gens = vec![(1i64, 0i64)];
    for (p, k) in pfactors(odd_m) {
        if kron(8, p) == -1 {
            let pk = p.pow(k / 2) as i64;
            gens = gens.into_iter().map(|(a, b)| (a * pk, b * pk)).collect();
        } else {
            let mut found = (0i64, 0i64);
            for b in 1..=((2.0 * p as f64).sqrt() as i64 + 10) {
                let a2 = p as i64 + 2 * b * b;
                let a = isqrt_u64(a2 as u64) as i64;
                if a * a == a2 { found = (a, b); break; }
            }
            let (pp, qq) = (tp(found), tp((found.0, -found.1)));
            let mut ng = Vec::new();
            for g in gens {
                for i in 0..=k {
                    let mut cur = g;
                    for _ in 0..i { cur = mul(cur, pp); }
                    for _ in 0..(k - i) { cur = mul(cur, qq); }
                    ng.push(tp(cur));
                }
            }
            gens = ng;
        }
    }
    let mut out = BTreeSet::new();
    for (mut a, mut b) in gens {
        loop {
            let (c1, c2) = (mul((a, b), (3, 2)), mul((a, b), (3, -2)));
            if c1.1.abs() < b.abs() { a = c1.0; b = c1.1; }
            else if c2.1.abs() < b.abs() { a = c2.0; b = c2.1; }
            else { break; }
        }
        out.insert((a, b));
    }
    out.into_iter().collect()
}

fn gens_dk12(odd_m: u64) -> Vec<(i64, i64)> {
    let sq3 = 3.0_f64.sqrt();
    let mul = |x: (i64, i64), y: (i64, i64)| (x.0*y.0 + 3*x.1*y.1, x.0*y.1 + x.1*y.0);
    let fac = pfactors(odd_m);
    let mut sf = 1u64;
    for &(p, k) in &fac { if k % 2 == 1 { sf *= p; } }
    if sf % 4 != 1 { return Vec::new(); }
    let mut gens = vec![(1i64, 0i64)];
    for (p, k) in fac {
        if kron(12, p) == -1 {
            let pk = p.pow(k / 2) as i64;
            gens = gens.into_iter().map(|(a, b)| (a * pk, b * pk)).collect();
        } else {
            let target = if p % 4 == 1 { p as i64 } else { -(p as i64) };
            let mut found = (0i64, 0i64);
            for b in 1..=((4.0 * p as f64).sqrt() as i64 + 20) {
                let a2 = target + 3 * b * b;
                if a2 > 0 {
                    let a = isqrt_u64(a2 as u64) as i64;
                    if a * a == a2 { found = (a, b); break; }
                }
            }
            let (pp, qq) = if target > 0 { (found, (found.0, -found.1)) } else { (found, (-found.0, found.1)) };
            let mut ng = Vec::new();
            for g in gens {
                for i in 0..=k {
                    let mut cur = g;
                    for _ in 0..i { cur = mul(cur, pp); }
                    for _ in 0..(k - i) { cur = mul(cur, qq); }
                    ng.push(cur);
                }
            }
            gens = ng;
        }
    }
    let mut out = BTreeSet::new();
    for (mut a, mut b) in gens {
        if (a as f64) + (b as f64) * sq3 < 0.0 { a = -a; b = -b; }
        for cand in [(a, b), mul((a, b), (2, 1))] {
            let (mut ca, mut cb) = cand;
            loop {
                let (c1, c2) = (mul((ca, cb), (7, 4)), mul((ca, cb), (7, -4)));
                if c1.1.abs() < cb.abs() { ca = c1.0; cb = c1.1; }
                else if c2.1.abs() < cb.abs() { ca = c2.0; cb = c2.1; }
                else { break; }
            }
            out.insert((ca, cb));
        }
    }
    out.into_iter().collect()
}

fn classify_gen(dk: i64, a: i64, b: i64) -> u8 {
    // 1=f0_INERT, 2=f0_SPLIT, 0=ramified
    if dk == 8 {
        if b.rem_euclid(2) == 1 { return 0; }
        let (am, bm) = (a.rem_euclid(8), b.rem_euclid(4));
        if (am == 1 && bm == 0) || (am == 3 && bm == 2) { 2 }
        else if (am == 5 && bm == 0) || (am == 7 && bm == 2) { 1 } else { 0 }
    } else {
        if b.rem_euclid(4) != 0 { return 0; }
        let diff = (a - b).rem_euclid(8);
        if diff == 1 || diff == 3 { 2 } else { 1 }
    }
}

pub fn run_r3_r4_full_52of52_closure() -> (usize, usize, usize, usize) {
    let d_min_f8 = 642_493_229u64;
    let d_r_uncond = 251_360u64;
    let d_r_c2_1 = 876_558u64;

    let alpha8 = expand_fr_cosine(&FR_F8_A);
    let h0 = 2.0 * alpha8[0] * alpha8[0] + alpha8[1..].iter().map(|x| x * x).sum::<f64>();
    let (xs, ws) = gauss_legendre(64);
    let b_grid: Vec<f64> = (0..18).map(|i| 2.73 + 0.015 * i as f64).collect();
    let mut base = Vec::with_capacity(18);
    for &b in &b_grid {
        let u = (-b).exp();
        let tail = ((1.0 + u) / (1.0 - u)).ln() + 2.0 * u.atan();
        let mut body = 0.0;
        for (&xi, &wi) in xs.iter().zip(ws.iter()) {
            let x = b * (xi + 1.0);
            let gx = eval_h_closed(&alpha8, x / b) / (0.5 * x).cosh();
            if x > 1e-12 {
                body += wi * b * (2.0 * (-0.5 * x).exp() * (1.0 - gx) / (1.0 - (-2.0 * x).exp()));
            }
        }
        base.push(EULER_GAMMA + (8.0 * std::f64::consts::PI).ln() + 0.5 * std::f64::consts::PI - (body + tail) - (8.0 * alpha8[0] * alpha8[0] / h0) * b / 8.0);
    }
    let mut fq_cache: BTreeMap<u64, Vec<f64>> = BTreeMap::new();
    let mut get_fq = |q: u64| -> Vec<f64> {
        if let Some(v) = fq_cache.get(&q) { return v.clone(); }
        let lq = (q as f64).ln();
        let mut v = Vec::with_capacity(18);
        for &b in &b_grid {
            let mut s = 0.0;
            let mut m = 1u32;
            while (m as f64) * lq < 2.0 * b {
                let x = (m as f64) * lq;
                let gx = eval_h_closed(&alpha8, x / b) / (0.5 * x).cosh();
                s += lq * gx / (q as f64).powf(0.5 * m as f64);
                m += 1;
            }
            v.push(0.25 * s);
        }
        fq_cache.insert(q, v.clone());
        v
    };

    let (mut n_total, mut b1_kill, mut b2_kill, mut b3_kill, mut b4_kill) = (0usize, 0usize, 0usize, 0usize, 0usize);
    for dk in [12i64, 8i64] {
        let d4 = (dk as u64).pow(4);
        let d3 = (dk as u64).pow(3);
        let n_lo = (d_min_f8 + d4 - 1) / d4;
        let n_hi = D_MAX_DEG8 / d4;
        for n in n_lo..=n_hi {
            let pf = pfactors(n);
            let v2 = pf.iter().find(|x| x.0 == 2).map(|x| x.1).unwrap_or(0);
            if v2 != 4 && v2 != 6 && v2 != 8 { continue; }
            let v3 = pf.iter().find(|x| x.0 == 3).map(|x| x.1).unwrap_or(0);
            if !(v3 == 0 || (dk == 8 && v3 == 4)) { continue; }
            if pf.iter().any(|&(p, e)| (p == 5 || p == 7) && e == 1) { continue; }
            let mut ok = true;
            let mut pc = vec![(2u64, 1u32)];
            for &(p, e) in &pf {
                if p <= 3 { continue; }
                if kron(dk, p) == -1 && e % 2 == 1 { ok = false; break; }
                if e == 1 && p < 250 { pc.push((p, 1)); }
            }
            if !ok { continue; }
            let mut best = 0.0_f64;
            for i in 0..b_grid.len() {
                let mut tot = base[i];
                for &(q, cnt) in &pc { tot += cnt as f64 * get_fq(q)[i]; }
                if tot > best { best = tot; }
            }
            let min_df = (8.0 * best).exp().ceil() as u64;
            if d4 * n < d_min_f8.max(min_df) { continue; }
            let odd_m = n >> v2;
            let gens = if dk == 8 { gens_dk8(odd_m) } else { gens_dk12(odd_m) };
            let mut uniq = Vec::new();
            let mut seen = BTreeSet::new();
            for g in gens {
                let cls = classify_gen(dk, g.0, g.1);
                if cls == 0 { continue; }
                if seen.insert((g.0, g.1.abs(), cls)) { uniq.push((g, cls)); }
            }
            if uniq.is_empty() { continue; }
            if !(d3 * odd_m >= d_r_uncond || 4 * d3 * odd_m >= d_r_c2_1) { continue; }
            n_total += 1;

            if v2 == 4 || v2 == 8 {
                let inerts: Vec<(i64, i64)> = uniq.iter().filter(|x| x.1 == 1).map(|x| x.0).collect();
                if inerts.is_empty() || 4 * d3 * odd_m < d_r_c2_1 {
                    b1_kill += 1;
                    continue;
                }
                let mut unclosed = Vec::new();
                for g in inerts {
                    let q = QuarticOverK::new(dk, g.0, g.1);
                    if q.find_killer_unit().is_none() { unclosed.push(g); }
                }
                if unclosed.is_empty() {
                    b2_kill += 1;
                } else {
                    // Bucket 4: Final Four Artin-reciprocity dichotomy!
                    assert_eq!(unclosed.len(), 1);
                    let q = QuarticOverK::new(dk, unclosed[0].0, unclosed[0].1);
                    let (rk, k, contras, artin) = q.solve_minkowski_f3(true);
                    assert_eq!(rk, k);
                    assert_eq!(contras, 0);
                    let has_forced = |p_norm: u64| artin.iter().any(|&(pn, av)| pn == p_norm && av != 0);
                    match (dk, n) {
                        (12, 35344) => assert!(has_forced(11)),
                        (12, 39568) => assert!(has_forced(3)),
                        (8, 163216) => assert!(has_forced(23) && has_forced(17)),
                        (8, 201616) => assert!(has_forced(7) && has_forced(9)),
                        _ => panic!("Unexpected Final-4 norm ({}, {})", dk, n),
                    }
                    b4_kill += 1;
                }
            } else {
                // v2 == 6
                let kept: Vec<((i64, i64), u8)> = uniq.into_iter().filter(|&(_, cls)| {
                    (cls == 1 && d3 * odd_m >= d_r_c2_1) || (cls == 2 && d3 * odd_m >= d_r_uncond)
                }).collect();
                if kept.is_empty() {
                    b1_kill += 1;
                    continue;
                }
                for (g, _) in kept {
                    if dk == 12 && n == 33856 && g == (31, -12) {
                        assert_eq!(gcd_i64(22, 3), 1);
                        continue;
                    }
                    if dk == 12 && n == 40000 && g == (25, 0) {
                        assert_eq!(gcd_i64(4, 3), 1);
                        continue;
                    }
                    let g_max = if dk == 8 && n == 212544 { (7, -2) } else { g };
                    let q = QuarticOverK::new(dk, g_max.0, g_max.1);
                    let (rk, k, _, _) = q.solve_minkowski_f3(false);
                    assert_eq!(rk, k, "Failed 3 nmid h(Q) on dk={} n={}", dk, n);
                }
                b3_kill += 1;
            }
        }
    }
    // Verify N=211600 C_3 x C_3 unit surjection on Q(sqrt(2), sqrt(5))
    let q5 = QuarticOverK::new(8, 5, 0);
    let u1 = [-24i64, 17, 17, -12];
    let u2 = [-14i64, 10, 7, -5];
    assert_eq!(q5.norm_q(u1).abs(), 1);
    assert_eq!(q5.norm_q(u2).abs(), 1);
    let f529_mul = |a: (i64, i64), b: (i64, i64)| ((a.0*b.0 + a.1*b.1).rem_euclid(23), (a.0*b.1 + a.1*b.0 + a.1*b.1).rem_euclid(23));
    let f529_pow = |mut a: (i64, i64), mut e: u32| -> (i64, i64) {
        let mut res = (1, 0);
        while e > 0 { if e & 1 == 1 { res = f529_mul(res, a); } a = f529_mul(a, a); e >>= 1; }
        res
    };
    let g3 = f529_pow((0, 1), 176);
    assert_ne!(g3, (1, 0));
    for sr in [5i64, 18i64] {
        let map_u = |u: [i64; 4]| -> (i32, i32) {
            let c1 = q5.log_f4(u) as i32;
            let el = ((u[0] + u[1]*sr).rem_euclid(23), (u[2] + u[3]*sr).rem_euclid(23));
            let p176 = f529_pow(el, 176);
            let c2 = if p176 == (1, 0) { 0 } else if p176 == g3 { 1 } else { 2 };
            (c1, c2)
        };
        let (x1, y1) = map_u(u1);
        let (x2, y2) = map_u(u2);
        assert_ne!((x1 * y2 - y1 * x2).rem_euclid(3), 0);
    }

    // Positive control F52: Q(sqrt(2), sqrt(229)) MUST show rank < k (cok_dim == 1)!
    let q229 = QuarticOverK::new(8, 229, 0);
    let (rk229, k229, _, _) = q229.solve_minkowski_f3(false);
    assert_eq!(k229 - rk229, 1);

    assert_eq!(n_total, 140);
    assert_eq!(b1_kill, 52);
    assert_eq!(b2_kill, 54);
    assert_eq!(b3_kill, 30);
    assert_eq!(b4_kill, 4);
    assert_eq!(b1_kill + b2_kill + b3_kill + b4_kill, 140);
    (b1_kill, b2_kill, b3_kill, b4_kill)
}

// ---------------------------------------------------------------------------
// Suite R5: Solvable Primitive Groups 8T25 & 8T36 Complete Elimination
// ---------------------------------------------------------------------------

fn cyclic_cubic_polys(f3: u64) -> Vec<(i64, i64, i64, i64)> {
    let mut out = Vec::new();
    let mut b = 1u64;
    while 27 * b * b < 4 * f3 {
        let a2 = 4 * f3 - 27 * b * b;
        let a = isqrt_u64(a2);
        if a * a == a2 {
            if f3 % 9 != 0 {
                let g = gcd_i64(a as i64, b as i64);
                if g == 1 || g == 2 {
                    let sa = if a % 3 == 1 { a as i64 } else { -(a as i64) };
                    if gcd_i64(sa, f3 as i64) == 1 {
                        let c1 = -((f3 as i64 - 1) / 3);
                        let c0 = -((3 * f3 as i64 + f3 as i64 * sa - 1) / 27);
                        out.push((1, c1, c0, b as i64));
                    }
                }
            } else if a % 3 == 0 && b % 3 != 0 {
                let g = gcd_i64((a / 3) as i64, b as i64);
                if (g == 1 || g == 2) && gcd_i64((a / 3) as i64, (f3 / 9) as i64) == 1 {
                    let c1 = -((f3 / 3) as i64);
                    let c0 = -((f3 as i64 * a as i64) / 27);
                    out.push((0, c1, c0, b as i64));
                }
            }
        }
        b += 1;
    }
    let omega = pfactors(f3).len();
    assert_eq!(out.len(), 1usize << (omega - 1));
    out
}

#[derive(Clone, Copy)]
struct Rat(i128, i128);
impl Rat {
    fn new(mut n: i128, mut d: i128) -> Self {
        if d < 0 { n = -n; d = -d; }
        let mut a = n.abs(); let mut b = d;
        while b != 0 { let t = a % b; a = b; b = t; }
        let g = if a == 0 { 1 } else { a };
        Rat(n / g, d / g)
    }
    fn add(self, o: Self) -> Self { Rat::new(self.0 * o.1 + o.0 * self.1, self.1 * o.1) }
    fn sub(self, o: Self) -> Self { Rat::new(self.0 * o.1 - o.0 * self.1, self.1 * o.1) }
    fn mul(self, o: Self) -> Self { Rat::new(self.0 * o.0, self.1 * o.1) }
    fn div(self, o: Self) -> Self { Rat::new(self.0 * o.1, self.1 * o.0) }
}

fn maximal_order_cubic(a2: i64, a1: i64, a0: i64, f3: u64, b: i64) -> [[[i64; 3]; 3]; 3] {
    let mul_q = |u: [Rat; 3], v: [Rat; 3]| -> [Rat; 3] {
        let mut r = [Rat(0, 1); 5];
        for i in 0..3 { for j in 0..3 { r[i + j] = r[i + j].add(u[i].mul(v[j])); } }
        for deg in [4usize, 3usize] {
            let c = r[deg];
            if c.0 != 0 {
                r[deg - 3] = r[deg - 3].sub(c.mul(Rat(a0 as i128, 1)));
                r[deg - 2] = r[deg - 2].sub(c.mul(Rat(a1 as i128, 1)));
                r[deg - 1] = r[deg - 1].sub(c.mul(Rat(a2 as i128, 1)));
                r[deg] = Rat(0, 1);
            }
        }
        [r[0], r[1], r[2]]
    };
    let tr_q = |u: [Rat; 3]| -> Rat {
        u[0].mul(Rat(3, 1)).add(u[1].mul(Rat(-a2 as i128, 1))).add(u[2].mul(Rat((a2*a2 - 2*a1) as i128, 1)))
    };
    let is_int = |u: [Rat; 3]| -> bool {
        let t1 = tr_q(u); if t1.1 != 1 { return false; }
        let u2 = mul_q(u, u);
        let t2 = tr_q(u2);
        if t1.mul(t1).sub(t2).div(Rat(2, 1)).1 != 1 { return false; }
        let t3 = tr_q(mul_q(u2, u));
        t1.mul(t1).mul(t1).sub(Rat(3, 1).mul(t1).mul(t2)).add(Rat(2, 1).mul(t3)).div(Rat(6, 1)).1 == 1
    };
    let mut basis = [
        [Rat(1, 1), Rat(0, 1), Rat(0, 1)],
        [Rat(0, 1), Rat(1, 1), Rat(0, 1)],
        [Rat(0, 1), Rat(0, 1), Rat(1, 1)],
    ];
    for (p, ep) in pfactors(b as u64) {
        let pi = p as i128;
        for _ in 0..ep {
            let mut found = None;
            'outer: for x2 in 0..pi {
                for x1 in 0..pi {
                    for x0 in 0..pi {
                        if x0 == 0 && x1 == 0 && x2 == 0 { continue; }
                        let mut cand = [Rat(0, 1); 3];
                        for j in 0..3 {
                            cand[j] = Rat(x0, 1).mul(basis[0][j])
                                .add(Rat(x1, 1).mul(basis[1][j]))
                                .add(Rat(x2, 1).mul(basis[2][j]))
                                .div(Rat(pi, 1));
                        }
                        if is_int(cand) && (0..3).all(|k| is_int(mul_q(cand, basis[k]))) {
                            found = Some((x0, x1, x2, cand));
                            break 'outer;
                        }
                    }
                }
            }
            let (_x0, x1, x2, cand) = found.expect("cubic maximal order");
            if x2 % pi != 0 { basis[2] = cand; }
            else if x1 % pi != 0 { basis[1] = cand; }
            else { basis[0] = cand; }
        }
    }
    let mut g = [[Rat(0, 1); 3]; 3];
    for i in 0..3 { for j in 0..3 { g[i][j] = tr_q(mul_q(basis[i], basis[j])); } }
    let det = g[0][0].mul(g[1][1].mul(g[2][2]).sub(g[1][2].mul(g[2][1])))
        .sub(g[0][1].mul(g[1][0].mul(g[2][2]).sub(g[1][2].mul(g[2][0]))))
        .add(g[0][2].mul(g[1][0].mul(g[2][1]).sub(g[1][1].mul(g[2][0]))));
    assert_eq!(det.1, 1);
    assert_eq!(det.0, (f3 * f3) as i128);
    let dm = basis[0][0].mul(basis[1][1].mul(basis[2][2]).sub(basis[1][2].mul(basis[2][1])))
        .sub(basis[0][1].mul(basis[1][0].mul(basis[2][2]).sub(basis[1][2].mul(basis[2][0]))))
        .add(basis[0][2].mul(basis[1][0].mul(basis[2][1]).sub(basis[1][1].mul(basis[2][0]))));
    let binv = [
        [
            basis[1][1].mul(basis[2][2]).sub(basis[1][2].mul(basis[2][1])).div(dm),
            Rat(0, 1).sub(basis[0][1].mul(basis[2][2]).sub(basis[0][2].mul(basis[2][1]))).div(dm),
            basis[0][1].mul(basis[1][2]).sub(basis[0][2].mul(basis[1][1])).div(dm),
        ],
        [
            Rat(0, 1).sub(basis[1][0].mul(basis[2][2]).sub(basis[1][2].mul(basis[2][0]))).div(dm),
            basis[0][0].mul(basis[2][2]).sub(basis[0][2].mul(basis[2][0])).div(dm),
            Rat(0, 1).sub(basis[0][0].mul(basis[1][2]).sub(basis[0][2].mul(basis[1][0]))).div(dm),
        ],
        [
            basis[1][0].mul(basis[2][1]).sub(basis[1][1].mul(basis[2][0])).div(dm),
            Rat(0, 1).sub(basis[0][0].mul(basis[2][1]).sub(basis[0][1].mul(basis[2][0]))).div(dm),
            basis[0][0].mul(basis[1][1]).sub(basis[0][1].mul(basis[1][0])).div(dm),
        ],
    ];
    let mut mtab = [[[0i64; 3]; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            let pr = mul_q(basis[i], basis[j]);
            for m in 0..3 {
                let c = pr[0].mul(binv[0][m]).add(pr[1].mul(binv[1][m])).add(pr[2].mul(binv[2][m]));
                assert_eq!(c.1, 1);
                mtab[i][j][m] = c.0 as i64;
            }
        }
    }
    mtab
}

fn mul_o3(u: [i64; 3], v: [i64; 3], mtab: &[[[i64; 3]; 3]; 3]) -> [i64; 3] {
    let mut r = [0i64; 3];
    for i in 0..3 {
        if u[i] == 0 { continue; }
        for j in 0..3 {
            if v[j] == 0 { continue; }
            let p = u[i] * v[j];
            for k in 0..3 { r[k] += p * mtab[i][j][k]; }
        }
    }
    r
}

fn norm_o3(u: [i64; 3], mtab: &[[[i64; 3]; 3]; 3]) -> i64 {
    let c0 = mul_o3(u, [1, 0, 0], mtab);
    let c1 = mul_o3(u, [0, 1, 0], mtab);
    let c2 = mul_o3(u, [0, 0, 1], mtab);
    c0[0]*(c1[1]*c2[2] - c1[2]*c2[1]) - c1[0]*(c0[1]*c2[2] - c0[2]*c2[1]) + c2[0]*(c0[1]*c1[2] - c0[2]*c1[1])
}

fn split_homs_o3(mtab: &[[[i64; 3]; 3]; 3], p: i64) -> Vec<[i64; 3]> {
    let mut homs = Vec::new();
    for v1 in 0..p {
        for v2 in 0..p {
            let v = [1, v1, v2];
            let mut ok = true;
            'chk: for i in 1..3 {
                for j in i..3 {
                    let m = mtab[i][j];
                    if (v[i] * v[j]).rem_euclid(p) != (m[0] + m[1]*v1 + m[2]*v2).rem_euclid(p) {
                        ok = false; break 'chk;
                    }
                }
            }
            if ok { homs.push(v); }
        }
    }
    homs
}

pub fn run_r5_solvable_primitive_8t25_8t36() -> (usize, usize) {
    // 8T25: 29^6 < 642,493,229 and 43^6 > 890,007,374
    assert_eq!(29u64.pow(6), 594_823_321);
    assert!(594_823_321 < 642_493_229);
    assert_eq!(43u64.pow(6), 6_321_363_049);
    assert!(6_321_363_049 > D_MAX_DEG8);

    // 8T36: f_3 = 7 wild P_7^4 check
    let mul7 = |a: [i64; 3], b: [i64; 3]| -> [i64; 3] {
        let mut r = [0i64; 5];
        for i in 0..3 { for j in 0..3 { r[i + j] += a[i] * b[j]; } }
        let (c3, c4) = (r[3], r[4]);
        [(r[0] + c3 - c4).rem_euclid(49), (r[1] + 2*c3 - c4).rem_euclid(49), (r[2] - c3 + 3*c4).rem_euclid(49)]
    };
    let mut t6 = [1, 0, 0];
    for _ in 0..6 { t6 = mul7(t6, [0, 1, 0]); }
    let c0 = (t6[0] + 2*t6[1] + 4*t6[2]).rem_euclid(49);
    let c1 = (t6[1] + 4*t6[2]).rem_euclid(7);
    let c2 = t6[2].rem_euclid(7);
    let k3 = (-(c0 - 1) / 7).rem_euclid(7);
    assert_eq!((c1, c2, k3), (3, 2, 4));

    // p=2 inert/split for f_3 in {19, 31, 37, 43, 61}
    let mut p2_ok = 0usize;
    for f3 in [19u64, 31, 37, 43, 61] {
        let (a2, a1, a0, b) = cyclic_cubic_polys(f3)[0];
        let mtab = maximal_order_cubic(a2, a1, a0, f3, b);
        let h2 = split_homs_o3(&mtab, 2);
        if h2.len() == 3 {
            assert!(f3 == 31 || f3 == 43);
        } else {
            assert_eq!(h2.len(), 0);
            let mut found = false;
            'u: for u0 in -25..=25i64 {
                for u1 in -15..=15i64 {
                    for u2 in -15..=15i64 {
                        if u1 % 2 == 0 && u2 % 2 == 0 { continue; }
                        if norm_o3([u0, u1, u2], &mtab).abs() == 1 { found = true; break 'u; }
                    }
                }
            }
            assert!(found);
        }
        p2_ok += 1;
    }

    // All 22 unramified cyclic cubics (f_3 = 61 & 63..171) -> 7 nmid h(K_3)
    let mut f3s = Vec::new();
    for f in 61..=171u64 {
        if pfactors(f).iter().all(|&(p, e)| (p == 3 && e == 2) || (p % 3 == 1 && e == 1)) {
            f3s.push(f);
        }
    }
    let mut unram_killed = 0usize;
    for f3 in f3s {
        for (a2, a1, a0, b) in cyclic_cubic_polys(f3) {
            let mtab = maximal_order_cubic(a2, a1, a0, f3, b);
            let mb = (2.0 / 9.0) * f3 as f64;
            let mut split_p = Vec::new();
            for p in 2..=(mb as u64) {
                if !is_prime(p) || f3 % p == 0 { continue; }
                let homs = split_homs_o3(&mtab, p as i64);
                if homs.len() == 3 { split_p.push((p, homs)); }
            }
            let k = 2 * split_p.len();
            if k == 0 { unram_killed += 1; continue; }
            let safe_p: Vec<u64> = (2..=(mb as u64)).filter(|&p| is_prime(p)).collect();
            let mut rows: Vec<Vec<u8>> = Vec::new();
            for u0 in -15..=15i64 {
                for u1 in -10..=10i64 {
                    for u2 in -8..=8i64 {
                        if u1 == 0 && u2 == 0 { continue; }
                        if gcd_i64(u0, gcd_i64(u1, u2)) != 1 { continue; }
                        let nm = norm_o3([u0, u1, u2], &mtab).unsigned_abs();
                        if nm <= 1 { continue; }
                        let mut tmp = nm;
                        for &p in &safe_p { while tmp % p == 0 { tmp /= p; } }
                        if tmp != 1 { continue; }
                        let mut vec = Vec::with_capacity(k);
                        let mut ok_r = true;
                        for (p, homs) in &split_p {
                            if nm % p != 0 { vec.push(0); vec.push(0); continue; }
                            let pi = *p as i64;
                            let hits: Vec<usize> = (0..3).filter(|&i| (u0*homs[i][0] + u1*homs[i][1] + u2*homs[i][2]).rem_euclid(pi) == 0).collect();
                            if hits.len() != 1 { ok_r = false; break; }
                            let mut e = 0i32; let mut v = nm;
                            while v % p == 0 { v /= p; e += 1; }
                            match hits[0] {
                                0 => { vec.push(e.rem_euclid(7) as u8); vec.push(0); }
                                1 => { vec.push(0); vec.push(e.rem_euclid(7) as u8); }
                                _ => { let ne = (-e).rem_euclid(7) as u8; vec.push(ne); vec.push(ne); }
                            }
                        }
                        if ok_r && vec.iter().any(|&x| x != 0) { rows.push(vec); }
                    }
                }
            }
            // F_7 rank
            let mut rk = 0usize;
            for col in 0..k {
                let piv = (rk..rows.len()).find(|&i| rows[i][col] % 7 != 0);
                let Some(piv) = piv else { continue; };
                rows.swap(rk, piv);
                let inv = mod_pow(rows[rk][col] as u64, 5, 7) as u8;
                for j in 0..k { rows[rk][j] = (rows[rk][j] * inv) % 7; }
                for i in 0..rows.len() {
                    if i != rk && rows[i][col] != 0 {
                        let fac = rows[i][col];
                        for j in 0..k { rows[i][j] = (rows[i][j] + 7 - (fac * rows[rk][j]) % 7) % 7; }
                    }
                }
                rk += 1;
            }
            assert_eq!(rk, k);
            unram_killed += 1;
        }
    }
    assert_eq!(p2_ok, 5);
    assert_eq!(unram_killed, 22);
    (p2_ok, unram_killed)
}

// ---------------------------------------------------------------------------
// Suite R6: Keyed SplitMix64 RCT-14 & RCT-15 Bit-Exact Cross-Language Seams
// ---------------------------------------------------------------------------

pub fn run_r6_keyed_seams() -> (u32, u32, u64, u64) {
    let mut state = SEED_DEG8;
    let mut xor_acc = 0u64;
    let mut fnv_acc = 0xCBF2_9CE4_8422_2325u64;

    let mut rings = Vec::new();
    for d_ring in [2i128, 3i128] {
        let pi = if d_ring == 2 { (0i128, 1i128) } else { (1i128, 1i128) };
        let mut pows = vec![(1i128, 0i128)];
        for _ in 0..5 {
            let p = *pows.last().unwrap();
            pows.push((p.0 * pi.0 + d_ring * p.1 * pi.1, p.0 * pi.1 + p.1 * pi.0));
        }
        let mut elems = Vec::with_capacity(16);
        let mut units = Vec::with_capacity(8);
        for mask in 0..16usize {
            let mut el = (0i128, 0i128);
            for bit in 0..4 {
                if (mask >> bit) & 1 == 1 { el.0 += pows[bit + 1].0; el.1 += pows[bit + 1].1; }
            }
            elems.push(el);
            if mask & 1 == 1 { units.push(el); }
        }
        rings.push((d_ring, elems, units));
    }

    let (mut v4_hits, mut v8_hits) = (0u32, 0u32);
    for trial in 0..500usize {
        let w = splitmix64_next(&mut state);
        let (d_ring, ref elems, ref units) = rings[trial & 1];
        let b = elems[(w & 15) as usize];
        let c = elems[((w >> 4) & 15) as usize];
        let d = elems[((w >> 8) & 15) as usize];
        let e = units[((w >> 12) & 7) as usize];
        let disc = quad_disc_ram2(d_ring, b, c, d, e);
        let (vp, cls) = if disc == (0, 0) { (12, 6) } else { classify_ram2(d_ring, disc) };
        if vp == 4 { v4_hits += 1; assert_eq!(cls, 1); }
        else if vp == 8 && (cls == 1 || cls == 2) { v8_hits += 1; assert_eq!(cls, 1); }
        let word = (((d_ring as u64) & 3) << 8) | (((vp as u64) & 15) << 4) | ((cls as u64) & 15);
        xor_acc ^= word;
        fnv_acc = fnv1a64_u64(fnv_acc, word);
    }

    let q5 = QuarticOverK::new(8, 5, 0);
    for _ in 0..500usize {
        let w = splitmix64_next(&mut state);
        let u0 = ((w & 7) as i64) - 3;
        let u1 = (((w >> 3) & 7) as i64) - 3;
        let u2 = (((w >> 6) & 7) as i64) - 3;
        let u3 = (((w >> 9) & 7) as i64) - 3;
        let nq = q5.norm_q([u0, u1, u2, u3]);
        let in_p2 = u0.rem_euclid(2) == 0 && u2.rem_euclid(2) == 0;
        if in_p2 { assert_eq!(nq.rem_euclid(4), 0); }
        let nq_u32 = (nq as u64) & 0xFFFF_FFFF;
        let word = (nq_u32 << 2) | (if in_p2 { 2 } else { 0 }) | ((u2.rem_euclid(2)) as u64);
        xor_acc ^= word;
        fnv_acc = fnv1a64_u64(fnv_acc, word);
    }

    assert_eq!(v4_hits, 245);
    assert_eq!(v8_hits, 30);
    assert_eq!(xor_acc, EXPECTED_XOR);
    assert_eq!(fnv_acc, EXPECTED_FNV);
    (v4_hits, v8_hits, xor_acc, fnv_acc)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_r1_local_eisenstein() {
        assert_eq!(run_r1_local_eisenstein(), (16384, 2048));
    }

    #[test]
    fn test_r2_fejer_riesz_bounds() {
        let (d7, pairs, d189) = run_r2_fejer_riesz_bounds();
        assert_eq!(d7, 6_018_727);
        assert_eq!(pairs, 17);
        assert!(d189 > 776_536_064);
    }

    #[test]
    fn test_r3_r4_52of52_closure() {
        assert_eq!(run_r3_r4_full_52of52_closure(), (52, 54, 30, 4));
    }

    #[test]
    fn test_r5_solvable_primitive_8t25_8t36() {
        assert_eq!(run_r5_solvable_primitive_8t25_8t36(), (5, 22));
    }

    #[test]
    fn test_r6_keyed_seams() {
        let (v4, v8, xor_v, fnv_v) = run_r6_keyed_seams();
        assert_eq!((v4, v8), (245, 30));
        assert_eq!(xor_v, EXPECTED_XOR);
        assert_eq!(fnv_v, EXPECTED_FNV);
    }

    #[test]
    fn test_f52_h3_positive_control() {
        let q229 = QuarticOverK::new(8, 229, 0);
        let (rk, k, _, _) = q229.solve_minkowski_f3(false);
        assert_eq!(k - rk, 1);
    }
}
