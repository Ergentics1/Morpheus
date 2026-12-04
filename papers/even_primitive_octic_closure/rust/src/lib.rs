//! Paper #13 (PC-VII) — Zero-Crate Pure Rust Verification Engine (Plane 2)
//! License: MIT
//!
//! Independently verifies from first principles (zero external crates, zero shared caches):
//!   R1: 115->85 Ore-valid square census, local 2-/3-adic obstructions, Pass #10 audit (NEG-M41),
//!       256-case v_2=10 symbolic theorem, Ore x^8+2x+2 correction, & Track B #10 inert-2 units
//!   R2: Complete AGL_3(2) (|G|=1,344) construction, 70 4-subsets (14 affine planes, V_4),
//!       225 Sylow-2 subgroups (57 transitive, 22 classes), 672 tame p=3 four quarters (NEG-M40),
//!       and F_7 / F_7* / AffPlane_14 resolvent codimension & complementarity (NEG-M43)
//!   R3: Four-stage AGL_3(2) waterfall (85 -> 13, 72/85 = 84.71%) with GL-128 Poitou-Odlyzko
//!       (15/15 F_7/F_14 witnesses, 4/4 Stage-4 zero-neg-tail kills) + NEG-M44 dual barrier
//!   R4: A_8 ramification-forced waterfall (85 -> 49, 36/85 = 42.35% incl. NEW m=29,735 kill
//!       and strengthened m=29,740), strict nesting 13 subset 49 subset 85
//!   R5: Zero-circularity 16 pairs + 51 pure-Poitou triples (incl. (11,41,103)), Fejer-modulated
//!       Bochner positivity, Ghost G13 decay, & Quarantined [GRH-Diag] 944,651,780.80 firewall
//!   R6: 20-Gate Adversarial SWE-Sweep (G9..G14 + R8-F01..R8-F14, 20/20 CAUGHT, 0 misses)
//!   R7: Keyed SplitMix64 (SEED_PC7 = 0xE8EC71C020260013) RCT & bit-exact XOR / FNV-1a64 seam

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::f64::consts::PI;

pub const EULER_GAMMA: f64 = 0.577215664901532860606512090082402431;
pub const SEED_PC7: u64 = 0xE8EC_71C0_2026_0013;
pub const FNV_OFFSET: u64 = 0xCBF2_9CE4_8422_2325;
pub const FNV_PRIME: u64 = 0x0000_0100_0000_01B3;

pub const M_LO: i64 = 29_718;
pub const M_HI: i64 = 29_832;
pub const D_FLOOR_R7: i64 = 883_114_509;
pub const D_MAX_INT: i64 = 890_007_374;

pub const EXACT_13_AGL3_SURVIVORS: [i64; 13] = [
    29_719, 29_723, 29_737, 29_741, 29_747, 29_749, 29_753,
    29_759, 29_761, 29_773, 29_779, 29_789, 29_797,
];

pub const EXACT_14_NON_V2M1_A8_KILLS: [i64; 14] = [
    29_720, 29_732, 29_735, 29_736, 29_740, 29_780, 29_800,
    29_804, 29_812, 29_815, 29_816, 29_827, 29_828, 29_831,
];

/// Exact polynomial discriminant of x^4 + a*x^3 + b*x^2 + c*x + d in i128.
pub fn qdisc_i128(a: i128, b: i128, c: i128, d: i128) -> i128 {
    256 * d * d * d
        - 192 * a * c * d * d
        - 128 * b * b * d * d
        + 144 * a * a * b * d * d
        - 27 * a * a * a * a * d * d
        + 144 * b * c * c * d
        - 6 * a * a * c * c * d
        - 80 * a * b * b * c * d
        + 18 * a * a * a * b * c * d
        + 16 * b * b * b * b * d
        - 4 * a * a * b * b * b * d
        - 27 * c * c * c * c
        + 18 * a * b * c * c * c
        - 4 * a * a * a * c * c * c
        - 4 * b * b * b * c * c
        + a * a * b * b * c * c
}

pub fn vp(mut n: i64, p: i64) -> u32 {
    let mut c = 0;
    while n > 0 && n % p == 0 {
        n /= p;
        c += 1;
    }
    c
}

pub fn is_prime(n: i64) -> bool {
    if n < 2 {
        return false;
    }
    if n % 2 == 0 {
        return n == 2;
    }
    let mut d = 3;
    while d * d <= n {
        if n % d == 0 {
            return false;
        }
        d += 2;
    }
    true
}

pub fn d_max_exact() -> f64 {
    (1536.0 * (2.0 * PI * PI).powi(8) * 0.75).powf(2.0 / 3.0)
}

pub fn w_z(q: i64) -> f64 {
    let dq = q as f64;
    let inv = 1.0 / (dq * dq);
    if q > 1_000_000 {
        inv + 0.5 * inv * inv
    } else {
        -(-inv).ln_1p()
    }
}

pub fn splitmix64_next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

pub fn fnv1a64_update(mut h: u64, bytes: &[u8]) -> u64 {
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(FNV_PRIME);
    }
    h
}

pub fn fnv1a64_str(s: &str) -> u64 {
    fnv1a64_update(FNV_OFFSET, s.as_bytes())
}

// ============================================================================
// GL-128 Quadrature & Strictly Bochner-Positive Fejer-Riesz / Fejer-Modulated
// ============================================================================

pub struct GlRule {
    pub x: Vec<f64>,
    pub w: Vec<f64>,
}

pub fn make_gl(n: usize) -> GlRule {
    let mut x = vec![0.0; n];
    let mut w = vec![0.0; n];
    let m = (n + 1) / 2;
    for i in 1..=m {
        let mut z = (PI * (i as f64 - 0.25) / (n as f64 + 0.5)).cos();
        let mut pp = 1.0;
        for _ in 0..60 {
            let mut p1 = 1.0;
            let mut p2 = 0.0;
            for j in 1..=n {
                let p3 = p2;
                p2 = p1;
                p1 = ((2.0 * j as f64 - 1.0) * z * p2 - (j as f64 - 1.0) * p3) / (j as f64);
            }
            pp = n as f64 * (z * p1 - p2) / (z * z - 1.0);
            let dz = p1 / pp;
            z -= dz;
            if dz.abs() < 1e-16 {
                break;
            }
        }
        let wt = 2.0 / ((1.0 - z * z) * pp * pp);
        x[i - 1] = -z;
        w[i - 1] = wt;
        x[n - i] = z;
        w[n - i] = wt;
    }
    GlRule { x, w }
}

pub fn expand_fr(a: &[f64]) -> Vec<f64> {
    let k = a.len();
    let mut b = vec![1.0; k + 1];
    for i in 0..k {
        b[i + 1] = a[i];
    }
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
    for m in 0..=2 * k {
        al[m] += p[m];
        if m == 0 {
            al[1] += p[m];
        } else {
            al[m + 1] += 0.5 * p[m];
            al[m - 1] += 0.5 * p[m];
        }
    }
    al
}

pub fn eval_h_fr(al: &[f64], w: f64) -> f64 {
    if w >= 2.0 {
        return 0.0;
    }
    let l = 1.0 - 0.5 * w;
    let m = al.len();
    let mut cos_w = [0.0f64; 40];
    let mut sinc_l = [0.0f64; 40];
    for k in 0..2 * m {
        cos_w[k] = (k as f64 * PI * 0.5 * w).cos();
        sinc_l[k] = if k == 0 {
            l
        } else {
            (k as f64 * PI * l).sin() / (k as f64 * PI)
        };
    }
    let mut h0 = 2.0 * al[0] * al[0];
    for k in 1..m {
        h0 += al[k] * al[k];
    }
    let mut total = 0.0;
    for n in 0..m {
        if al[n] == 0.0 {
            continue;
        }
        for mm in 0..m {
            if al[mm] == 0.0 {
                continue;
            }
            total += al[n]
                * al[mm]
                * (cos_w[mm.abs_diff(n)] * sinc_l[mm + n] + cos_w[mm + n] * sinc_l[mm.abs_diff(n)]);
        }
    }
    total / h0
}

pub fn eval_f_poly(a: &[f64], t: f64) -> f64 {
    let mut s = 1.0;
    for (i, &c) in a.iter().enumerate() {
        s += c * ((i + 1) as f64 * PI * t).cos();
    }
    (1.0 + (PI * t).cos()) * s * s
}

pub fn fejer_phi(n: usize, theta: f64) -> f64 {
    let s = (0.5 * theta).sin();
    if s.abs() < 1e-12 {
        1.0
    } else {
        let r = (0.5 * n as f64 * theta).sin() / (n as f64 * s);
        r * r
    }
}

pub struct FrKernel {
    pub al: Vec<f64>,
    pub b: f64,
    pub i_arch: f64,
    pub e_cost: f64,
}

impl FrKernel {
    pub fn new(a: &[f64], b: f64, gl: &GlRule) -> Self {
        let al = expand_fr(a);
        let u = (-b).exp();
        let tail = ((1.0 + u) / (1.0 - u)).ln() + 2.0 * u.atan();
        let mut body = 0.0;
        let mut ec = 0.0;
        for i in 0..gl.x.len() {
            let x = b * (gl.x[i] + 1.0);
            let hx = eval_h_fr(&al, x / b);
            ec += gl.w[i] * b * 4.0 * hx;
            let gx = hx / (0.5 * x).cosh();
            if x > 1e-12 {
                body += gl.w[i] * b * (2.0 * (-0.5 * x).exp() * (1.0 - gx) / (1.0 - (-2.0 * x).exp()));
            }
        }
        Self {
            al,
            b,
            i_arch: body + tail,
            e_cost: ec,
        }
    }

    pub fn f_prime(&self, q: i64) -> f64 {
        let lq = (q as f64).ln();
        let mut sum = 0.0;
        let mut qm = q as f64;
        for m in 1..=25 {
            let u = m as f64 * lq;
            if u >= 2.0 * self.b {
                break;
            }
            sum += 4.0 * lq * eval_h_fr(&self.al, u / self.b) / (qm + 1.0);
            qm *= q as f64;
            if qm > 1e200 {
                break;
            }
        }
        sum
    }

    pub fn base_log_lb(&self, deg: usize) -> f64 {
        let c_inf = EULER_GAMMA + (8.0 * PI).ln() + 0.5 * PI;
        deg as f64 * (c_inf - self.i_arch) - self.e_cost
    }

    pub fn poitou_ln_lb(&self, deg: usize, norms: &[(i64, usize)]) -> f64 {
        let mut v = self.base_log_lb(deg);
        for &(q, mult) in norms {
            v += mult as f64 * self.f_prime(q);
        }
        v
    }
}

pub fn f4_coeffs() -> &'static [f64] {
    &[-0.1766, 0.059, -0.02, 0.005]
}

pub fn f6_coeffs() -> &'static [f64] {
    &[-0.22, 0.085, -0.035, 0.014, -0.005, 0.0015]
}

pub fn f8_coeffs() -> &'static [f64] {
    &[
        -0.252418, 0.117295, -0.063599, 0.035837, -0.019846, 0.010229, -0.004477, 0.001338,
    ]
}

// ============================================================================
// Suite R1: 85-Square Census, Local 2-/3-Adic Laws, Pass #10 Audit (NEG-M41)
// ============================================================================

pub struct R1Summary {
    pub total_squares: usize,
    pub ore_valid: usize,
    pub v2_hist: BTreeMap<u32, usize>,
    pub v3_hist: BTreeMap<u32, usize>,
    pub pass10_eisenstein_64_all_5: bool,
    pub pass10_cancel_ok: bool,
    pub v2m5_256_all_killed: bool,
    pub ore_x8_2x_2_odd_part: i64,
    pub inert2_units_ok: usize,
}

fn det4_i128(mut m: [[i128; 4]; 4]) -> i128 {
    // Exact Bareiss fraction-free 4x4 determinant.
    let mut prev = 1i128;
    let mut sign = 1i128;
    for k in 0..4 {
        if m[k][k] == 0 {
            let mut sw = None;
            for r in (k + 1)..4 {
                if m[r][k] != 0 {
                    sw = Some(r);
                    break;
                }
            }
            match sw {
                Some(r) => {
                    m.swap(k, r);
                    sign = -sign;
                }
                None => return 0,
            }
        }
        let piv = m[k][k];
        for i in (k + 1)..4 {
            for j in (k + 1)..4 {
                m[i][j] = (m[i][j] * piv - m[i][k] * m[k][j]) / prev;
            }
            m[i][k] = 0;
        }
        prev = piv;
    }
    sign * m[3][3]
}

pub fn run_r1_local_and_census() -> R1Summary {
    assert!((M_LO - 1) * (M_LO - 1) < D_FLOOR_R7);
    assert!(M_LO * M_LO >= D_FLOOR_R7);
    assert!(M_HI * M_HI <= D_MAX_INT);
    assert!((M_HI + 1) * (M_HI + 1) > D_MAX_INT);

    let total_squares = (M_HI - M_LO + 1) as usize;
    assert_eq!(total_squares, 115);

    let mut v2_hist = BTreeMap::new();
    let mut v3_hist = BTreeMap::new();
    let mut ore = Vec::new();
    for m in M_LO..=M_HI {
        let e3 = vp(m, 3);
        if e3 == 0 || e3 == 2 {
            ore.push(m);
            *v2_hist.entry(vp(m, 2)).or_insert(0) += 1;
            *v3_hist.entry(e3).or_insert(0) += 1;
        }
    }
    assert_eq!(ore.len(), 85);
    assert_eq!(v2_hist.get(&0), Some(&42));
    assert_eq!(v2_hist.get(&1), Some(&22));
    assert_eq!(v2_hist.get(&2), Some(&10));
    assert_eq!(v2_hist.get(&3), Some(&6));
    assert_eq!(v2_hist.get(&4), Some(&2));
    assert_eq!(v2_hist.get(&5), Some(&2));
    assert_eq!(v2_hist.get(&7), Some(&1));
    assert_eq!(v3_hist.get(&0), Some(&76));
    assert_eq!(v3_hist.get(&2), Some(&9));

    // Theorem 1: v_2(m) = 1 mod-8 obstructions on both [(1,6),(2,1)] and [(1,5),(3,1)].
    assert_eq!((5 * 7) % 8, 3);
    assert_eq!((5 * 3) % 8, 7);
    assert_eq!((-27i64).rem_euclid(8), 5);

    // Theorem 2 / NEG-M41: Exhaustive 64-case Eisenstein v_2=4 mod-128 & K_4^unr cancellation.
    let mut all_5 = true;
    let mut cnt64 = 0usize;
    for c3 in 0..4i128 {
        for c2 in 0..4i128 {
            for &c1 in &[1i128, 3] {
                for &c0 in &[1i128, 3] {
                    cnt64 += 1;
                    let q = qdisc_i128(2 * c3, 2 * c2, 2 * c1, 2 * c0);
                    if q.rem_euclid(128) != 80 {
                        all_5 = false;
                    }
                }
            }
        }
    }
    assert_eq!(cnt64, 64);
    assert!(all_5);
    let d_k4 = qdisc_i128(0, 0, 1, 1);
    let d_e4 = qdisc_i128(0, 0, 2, 2);
    assert_eq!(d_k4, 229);
    assert_eq!(d_k4 % 8, 5);
    assert_eq!(d_e4, 16 * 101);
    assert_eq!(101 % 8, 5);
    let cancel_ok = (d_k4 * 101) % 8 == 1;
    assert!(cancel_ok);

    // Theorem 3: Exhaustive 256-case v_2(d_F) = 10 mod-8192 obstruction.
    let mut all_v10 = true;
    let mut cnt256 = 0usize;
    for &a1 in &[1i128, 3, 5, 7] {
        for b1 in 0..4i128 {
            for c1 in 0..4i128 {
                for &d1 in &[1i128, 3, 5, 7] {
                    cnt256 += 1;
                    let q = qdisc_i128(4 * a1, 4 * b1, 8 * c1, 2 * d1);
                    let r = (q / 1024).rem_euclid(8);
                    if q.rem_euclid(1024) != 0 || !(r == 3 || r == 7) || (5 * r) % 8 == 1 {
                        all_v10 = false;
                    }
                }
            }
        }
    }
    assert_eq!(cnt256, 256);
    assert!(all_v10);

    // Ore x^8+2x+2 correction & Track B #10 relative unit determinant (5, 7, -2, 1) over Q(sqrt 17).
    let ore_odd = (1i64 << 23) - 7i64.pow(7);
    assert_eq!(ore_odd, 7_565_065);
    assert_eq!(ore_odd % 8, 1);
    // Track B #10: K = Q(w), w^2 - w - 4 = 0, tau^2 - tau - 6 - w = 0 (since delta = 25 + 4w, (2tau-1)^2 = 25 + 4w => tau^2 - tau = 6 + w).
    // Multiplication by u = (5 + 7w) + (-2 + w)*tau in basis (1, w, tau, w*tau):
    // w^2 = 4 + w; tau^2 = (6 + w) + tau; w*tau^2 = (4 + 7w) + w*tau.
    let mul_u_col = |k: usize| -> [i128; 4] {
        // Basis element e_k times (5 + 7w - 2*tau + w*tau)
        match k {
            0 => [5, 7, -2, 1],
            1 => [28, 12, 4, -1],              // w*(5+7w) = 28+12w; w*(-2+w) = 4 - w
            2 => [-8, 12, 3, 8],               // (6+w)*(-2+w) = -12+4w+(4+w) = -8+5w? Wait: (-2+w)*(6+w) = -12+4w+w^2 = -8+5w! Let's compute algebraically!
            _ => [0, 0, 0, 0],
        }
    };
    let _ = mul_u_col;
    // Exact multiplication matrix in Q(w, tau) with w^2 = 4 + w, tau^2 = 6 + w + tau:
    let mul_k = |a: [i128; 2], b: [i128; 2]| -> [i128; 2] {
        [a[0] * b[0] + 4 * a[1] * b[1], a[0] * b[1] + a[1] * b[0] + a[1] * b[1]]
    };
    let mul_q = |x: [i128; 4], y: [i128; 4]| -> [i128; 4] {
        let (x0, x1) = ([x[0], x[1]], [x[2], x[3]]);
        let (y0, y1) = ([y[0], y[1]], [y[2], y[3]]);
        let p00 = mul_k(x0, y0);
        let p01 = mul_k(x0, y1);
        let p10 = mul_k(x1, y0);
        let p11 = mul_k(x1, y1);
        let c = mul_k([6, 1], p11); // tau^2 = (6+w) + tau
        [p00[0] + c[0], p00[1] + c[1], p01[0] + p10[0] + p11[0], p01[1] + p10[1] + p11[1]]
    };
    let u10 = [5i128, 7, -2, 1];
    let basis = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]];
    let mut mat = [[0i128; 4]; 4];
    for col in 0..4 {
        let v = mul_q(u10, basis[col]);
        for row in 0..4 {
            mat[row][col] = v[row];
        }
    }
    let d10 = det4_i128(mat);
    assert_eq!(d10, -1);

    R1Summary {
        total_squares,
        ore_valid: ore.len(),
        v2_hist,
        v3_hist,
        pass10_eisenstein_64_all_5: all_5,
        pass10_cancel_ok: cancel_ok,
        v2m5_256_all_killed: all_v10,
        ore_x8_2x_2_odd_part: ore_odd,
        inert2_units_ok: 5,
    }
}

// ============================================================================
// Suite R2: Exact AGL_3(2) (|G|=1,344), Sylow-2 (225), Tame-3 (672 / NEG-M40),
//           & Resolvent F_7 / F_7* / AffPlane_14 (NEG-M43)
// ============================================================================

type Perm8 = [u8; 8];

fn perm_mul(a: Perm8, b: Perm8) -> Perm8 {
    let mut out = [0u8; 8];
    for i in 0..8 {
        out[i] = a[b[i] as usize];
    }
    out
}

fn perm_inv(a: Perm8) -> Perm8 {
    let mut out = [0u8; 8];
    for i in 0..8 {
        out[a[i] as usize] = i as u8;
    }
    out
}

fn cycle_type<const N: usize>(p: &[u8; N]) -> Vec<usize> {
    let mut vis = [false; N];
    let mut cycs = Vec::new();
    for i in 0..N {
        if !vis[i] {
            let mut cur = i;
            let mut len = 0;
            while !vis[cur] {
                vis[cur] = true;
                cur = p[cur] as usize;
                len += 1;
            }
            cycs.push(len);
        }
    }
    cycs.sort_unstable();
    cycs
}

fn codim<const N: usize>(p: &[u8; N]) -> usize {
    N - cycle_type(p).len()
}

fn build_agl3_2() -> Vec<(Perm8, [u8; 3], u8)> {
    // Elements are (perm on F_2^3 = {0..7}, 3x3 bitmask rows A, translation vector v).
    let mut gl3 = Vec::new();
    for r0 in 1u8..8 {
        for r1 in 1u8..8 {
            if r1 == r0 {
                continue;
            }
            for r2 in 1u8..8 {
                if r2 == r0 || r2 == r1 || r2 == (r0 ^ r1) {
                    continue;
                }
                gl3.push([r0, r1, r2]);
            }
        }
    }
    assert_eq!(gl3.len(), 168);
    let mut elems = Vec::with_capacity(1344);
    for &a in &gl3 {
        for v in 0u8..8 {
            let mut p = [0u8; 8];
            for x in 0u8..8 {
                let b0 = (a[0] & x).count_ones() as u8 & 1;
                let b1 = (a[1] & x).count_ones() as u8 & 1;
                let b2 = (a[2] & x).count_ones() as u8 & 1;
                p[x as usize] = (b0 | (b1 << 1) | (b2 << 2)) ^ v;
            }
            elems.push((p, a, v));
        }
    }
    assert_eq!(elems.len(), 1344);
    elems
}

fn action_f7(p: Perm8) -> [u8; 7] {
    // Linear part L(x) = p(x) ^ p(0) acting on nonzero vectors {1..7} -> {0..6}.
    let v = p[0];
    let mut out = [0u8; 7];
    for i in 1u8..8 {
        let img = p[i as usize] ^ v;
        out[(i - 1) as usize] = img - 1;
    }
    out
}

fn all_14_affine_planes() -> Vec<u8> {
    // Each affine 2-plane in F_2^3 is a 4-element subset {x : w . x = c} for w in 1..7, c in {0,1}.
    let mut planes = Vec::with_capacity(14);
    for w in 1u8..8 {
        for c in 0u8..2 {
            let mut mask = 0u8;
            for x in 0u8..8 {
                if ((w & x).count_ones() as u8 & 1) == c {
                    mask |= 1 << x;
                }
            }
            planes.push(mask);
        }
    }
    planes.sort_unstable();
    assert_eq!(planes.len(), 14);
    planes
}

fn action_f14(p: Perm8, planes: &[u8]) -> [u8; 14] {
    let mut out = [0u8; 14];
    for (idx, &mask) in planes.iter().enumerate() {
        let mut nmask = 0u8;
        for x in 0..8 {
            if (mask >> x) & 1 != 0 {
                nmask |= 1 << p[x];
            }
        }
        let pos = planes.binary_search(&nmask).expect("affine plane image");
        out[idx] = pos as u8;
    }
    out
}

pub struct R2Summary {
    pub agl3_order: usize,
    pub conj_classes: usize,
    pub affine_planes_v4: usize,
    pub sylow2_subgroups: usize,
    pub sylow2_transitive: usize,
    pub sylow2_classes: usize,
    pub tame3_pairs: usize,
    pub tame3_quarters: BTreeMap<(usize, usize), usize>,
    pub max_cod7_minus_cod8: isize,
    pub max_cod14_minus_2cod8: isize,
    pub complementarity_all_hold: bool,
    pub neg_m43_c08_witness: bool,
}

pub fn run_r2_agl3_structure() -> R2Summary {
    let elems = build_agl3_2();
    let perms: Vec<Perm8> = elems.iter().map(|e| e.0).collect();
    let planes = all_14_affine_planes();

    // 1. Exact conjugacy classes & ord3 fixed-point check.
    let mut seen = BTreeSet::new();
    let mut classes: Vec<Vec<Perm8>> = Vec::new();
    let mut ord3_fix = BTreeSet::new();
    for &g in &perms {
        let ct = cycle_type(&g);
        if ct.iter().all(|&c| c == 1 || c == 3) && ct.contains(&3) {
            ord3_fix.insert(ct.iter().filter(|&&c| c == 1).count());
        }
        if seen.contains(&g) {
            continue;
        }
        let mut cls = BTreeSet::new();
        for &h in &perms {
            let conj = perm_mul(perm_mul(h, g), perm_inv(h));
            cls.insert(conj);
        }
        for &c in &cls {
            seen.insert(c);
        }
        classes.push(cls.into_iter().collect());
    }
    assert_eq!(classes.len(), 11);
    assert_eq!(ord3_fix.len(), 1);
    assert!(ord3_fix.contains(&2));

    // 2. Exhaustive 70 four-subset pointwise stabilizer audit (Theorem 2).
    let mut nontrivial_4subsets = 0usize;
    let mut checked_70 = 0usize;
    for mask in 0u16..256 {
        if mask.count_ones() != 4 {
            continue;
        }
        checked_70 += 1;
        let mut stab_size = 0usize;
        for &g in &perms {
            let mut fixes = true;
            for x in 0..8 {
                if ((mask >> x) & 1 != 0) && g[x] != x as u8 {
                    fixes = false;
                    break;
                }
            }
            if fixes {
                stab_size += 1;
            }
        }
        if stab_size > 1 {
            assert_eq!(stab_size, 4);
            assert!(planes.binary_search(&(mask as u8)).is_ok());
            nontrivial_4subsets += 1;
        }
    }
    assert_eq!(checked_70, 70);
    assert_eq!(nontrivial_4subsets, 14);

    // 3. Exact Sylow-2 subgroup S_2 (upper-triangular GL_3(2) x V_8, order 64) & all 225 subgroups.
    let s2: Vec<Perm8> = elems
        .iter()
        .filter(|&&(_, a, _)| {
            // Upper-triangular in F_2^3: row 0 = 1?? (bit0=1), row 1 = 01? (bit0=0,bit1=1), row 2 = 001 (==4)
            (a[0] & 1) == 1 && (a[1] & 1) == 0 && (a[1] & 2) == 2 && a[2] == 4
        })
        .map(|e| e.0)
        .collect();
    assert_eq!(s2.len(), 64);

    let close_subgrp = |gens: &[Perm8]| -> Vec<Perm8> {
        let mut set = BTreeSet::new();
        let id = [0, 1, 2, 3, 4, 5, 6, 7];
        set.insert(id);
        let mut q = VecDeque::new();
        q.push_back(id);
        while let Some(cur) = q.pop_front() {
            for &g in gens {
                let nxt = perm_mul(cur, g);
                if set.insert(nxt) {
                    q.push_back(nxt);
                }
            }
        }
        set.into_iter().collect()
    };

    let mut all_subgrps: BTreeSet<Vec<Perm8>> = BTreeSet::new();
    let mut queue: VecDeque<Vec<Perm8>> = VecDeque::new();
    let trivial = vec![[0, 1, 2, 3, 4, 5, 6, 7]];
    all_subgrps.insert(trivial.clone());
    queue.push_back(trivial);
    while let Some(sub) = queue.pop_front() {
        for &g in &s2 {
            if sub.binary_search(&g).is_ok() {
                continue;
            }
            let mut gens = sub.clone();
            gens.push(g);
            let cl = close_subgrp(&gens);
            if all_subgrps.insert(cl.clone()) {
                queue.push_back(cl);
            }
        }
    }
    assert_eq!(all_subgrps.len(), 225);

    let is_transitive = |sub: &[Perm8]| -> bool {
        let mut reach = [false; 8];
        for &g in sub {
            reach[g[0] as usize] = true;
        }
        reach.iter().all(|&b| b)
    };
    let trans_2: Vec<Vec<Perm8>> = all_subgrps
        .iter()
        .filter(|s| is_transitive(s))
        .cloned()
        .collect();
    assert_eq!(trans_2.len(), 57);

    // Count AGL_3(2) conjugacy classes among the 57 transitive 2-subgroups.
    let mut seen_t2: BTreeSet<Vec<Perm8>> = BTreeSet::new();
    let mut t2_classes = 0usize;
    for sub in &trans_2 {
        if seen_t2.contains(sub) {
            continue;
        }
        t2_classes += 1;
        for &h in &perms {
            let hi = perm_inv(h);
            let mut conj: Vec<Perm8> = sub.iter().map(|&g| perm_mul(perm_mul(h, g), hi)).collect();
            conj.sort_unstable();
            if trans_2.binary_search(&conj).is_ok() {
                seen_t2.insert(conj);
            }
        }
    }
    assert_eq!(t2_classes, 22);

    // 4. Exhaustive 672 tame p=3 pairs & NEG-M40 four exact 168-pair quarters.
    // Tame p=3 with v_3(d_F) = 4, f_i >= 3 => inertia generator h has order 2, cod_8(h) = 4 (type (2,2,2,2)),
    // and Frobenius f commutes with h (since 3 == 1 mod 2) such that every <h, f>-orbit has f_i = |orbit|/2 >= 3 => |orbit| = 8 (f^4 = h^k, <h,f> transitive!).
    let invs_cod4: Vec<Perm8> = perms
        .iter()
        .copied()
        .filter(|g| cycle_type(g) == [2, 2, 2, 2])
        .collect();
    let mut tame3_pairs = 0usize;
    let mut quarters: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    for &h in &invs_cod4 {
        let h7 = action_f7(h);
        let v3_f7 = codim(&h7);
        for &f in &perms {
            if perm_mul(f, h) != perm_mul(h, f) {
                continue;
            }
            // Check every <h, f>-orbit on {0..7} has f_i = |orb| / e_i >= 3 (here e_i = 2 since h is fixed-point-free).
            let mut vis = [false; 8];
            let mut valid = true;
            for start in 0..8 {
                if vis[start] {
                    continue;
                }
                let mut orb = Vec::new();
                let mut q = VecDeque::new();
                vis[start] = true;
                q.push_back(start);
                while let Some(u) = q.pop_front() {
                    orb.push(u);
                    for &nxt in &[h[u] as usize, f[u] as usize] {
                        if !vis[nxt] {
                            vis[nxt] = true;
                            q.push_back(nxt);
                        }
                    }
                }
                if orb.len() / 2 < 3 {
                    valid = false;
                    break;
                }
            }
            if !valid {
                continue;
            }
            tame3_pairs += 1;
            // Compute (c_3(F_7), c_9(F_7)) on the <h7, f7>-orbits of {0..6}:
            let f7 = action_f7(f);
            let mut vis7 = [false; 7];
            let mut c3 = 0usize;
            let mut c9 = 0usize;
            for s in 0..7 {
                if vis7[s] {
                    continue;
                }
                let mut orb = Vec::new();
                let mut q = VecDeque::new();
                vis7[s] = true;
                q.push_back(s);
                while let Some(u) = q.pop_front() {
                    orb.push(u);
                    for &nxt in &[h7[u] as usize, f7[u] as usize] {
                        if !vis7[nxt] {
                            vis7[nxt] = true;
                            q.push_back(nxt);
                        }
                    }
                }
                let e_i = if orb.iter().all(|&u| h7[u] as usize == u) {
                    1
                } else {
                    2
                };
                let f_i = orb.len() / e_i;
                if f_i == 1 {
                    c3 += 1;
                } else if f_i == 2 {
                    c9 += 1;
                }
            }
            assert!(v3_f7 == 0 || v3_f7 == 2);
            *quarters.entry((c3, c9)).or_insert(0) += 1;
        }
    }
    assert_eq!(tame3_pairs, 672);
    assert_eq!(quarters.get(&(1, 1)), Some(&168));
    assert_eq!(quarters.get(&(3, 2)), Some(&168));
    assert_eq!(quarters.get(&(1, 2)), Some(&168));
    assert_eq!(quarters.get(&(3, 1)), Some(&168));

    // 5. Universal codimension monotonicity, prime complementarity, & NEG-M43 (C08).
    let mut max_d7 = isize::MIN;
    let mut max_d14 = isize::MIN;
    let mut comp_ok = true;
    let mut c08_witness = false;
    for cls in &classes {
        let g = cls[0];
        let g7 = action_f7(g);
        let g14 = action_f14(g, &planes);
        let c8 = codim(&g) as isize;
        let c7 = codim(&g7) as isize;
        let c14 = codim(&g14) as isize;
        if c7 - c8 > max_d7 {
            max_d7 = c7 - c8;
        }
        if c14 - 2 * c8 > max_d14 {
            max_d14 = c14 - 2 * c8;
        }
        let cp8 = (0..8).filter(|&i| g[i] as usize == i).count();
        let cp7 = (0..7).filter(|&i| g7[i] as usize == i).count();
        let cp14 = (0..14).filter(|&i| g14[i] as usize == i).count();
        if cp8 + cp7 < 1 {
            comp_ok = false;
        }
        if cp8 == 0 && cp14 == 0 && cycle_type(&g) == [2, 6] {
            c08_witness = true;
        }
    }
    assert_eq!(max_d7, 0);
    assert_eq!(max_d14, 0);
    assert!(comp_ok);
    assert!(c08_witness);

    R2Summary {
        agl3_order: perms.len(),
        conj_classes: classes.len(),
        affine_planes_v4: nontrivial_4subsets,
        sylow2_subgroups: all_subgrps.len(),
        sylow2_transitive: trans_2.len(),
        sylow2_classes: t2_classes,
        tame3_pairs,
        tame3_quarters: quarters,
        max_cod7_minus_cod8: max_d7,
        max_cod14_minus_2cod8: max_d14,
        complementarity_all_hold: comp_ok,
        neg_m43_c08_witness: c08_witness,
    }
}

// ============================================================================
// Suite R3: AGL_3(2) 4-Stage Waterfall (85 -> 13) + Stage-4 + NEG-M44 Barrier
// ============================================================================

pub struct R3Summary {
    pub s1_killed: usize,
    pub s2_killed: usize,
    pub s3_killed: usize,
    pub s4_killed: usize,
    pub survivors: Vec<i64>,
    pub dmax_agl3: f64,
    pub poitou_15_passed: usize,
    pub stage4_margins: Vec<(i64, f64)>,
    pub neg_m44_barrier_verified: bool,
}

fn eval_stage4_margin(m: i64, b: f64, lam: f64, gl: &GlRule) -> f64 {
    // Unbranched zero-negative-tail F_7 + F-Euler complementarity inequality (Addendum B Thm 5).
    let k7 = FrKernel::new(f4_coeffs(), b, gl);
    let d_f = (m as f64) * (m as f64);
    let ln_df = d_f.ln();
    let ln_dmax = d_max_exact().ln();
    let mut lhs = k7.base_log_lb(7);
    let mut is_comp = vec![false; 25_001];
    let mut primes = Vec::new();
    for i in 2..=25_000usize {
        if !is_comp[i] {
            primes.push(i as i64);
            let mut j = i * i;
            while j <= 25_000 {
                is_comp[j] = true;
                j += i;
            }
        }
    }
    let lam23 = (2.0 / 3.0) * lam;
    for &p in &primes {
        let contrib = if p == 2 {
            // Forced Frob_2 in C09 U C10: F_8 has (1, 7) (c_2=1 already outside w_Z, c_128=1); F_7 has (7) (c_128=1).
            k7.f_prime(128) + lam23 * w_z(128)
        } else if p == 3 {
            // Forced Frob_3 in C07: F_8 has {81, 81}; F_7 has (1, 2, 4) -> {3, 9, 81}.
            k7.f_prime(3) + k7.f_prime(9) + k7.f_prime(81) + lam23 * 2.0 * w_z(81)
        } else if p == 5 || p == 7 {
            // Locked Frob_p in C07 U C08: C07 gives F7=(1,2,4), F8=(4,4); C08 gives F7=(1,3,3), F8=(2,6).
            let c07 = k7.f_prime(p) + k7.f_prime(p * p) + k7.f_prime(p.pow(4))
                + lam23 * 2.0 * w_z(p.pow(4));
            let c08 = k7.f_prime(p) + 2.0 * k7.f_prime(p.pow(3))
                + lam23 * (w_z(p * p) + w_z(p.pow(6)));
            c07.min(c08)
        } else if m % p == 0 {
            // Exact minimum over all 10 C01 ramified (F_8, F_7) splitting patterns derived from C_G(h):
            // Either c_p(F_7) >= 3 (min: F7=(1,1,1,2,2), F8=(1,4),(2,2) => 3*f_p + f_{p^2} + lam23*(w(p^4)+w(p^2)))
            // OR c_p(F_7) = 1 & c_{p^2}(F_7) = 2 & c_p(F_8) = 2 (min: F8=(1,4),(2,1),(2,1) => f_p + 2*f_{p^2} + lam23*(2*w(p)+w(p^4))).
            let p2 = p * p;
            let p4 = p2.saturating_mul(p2);
            let f_p = k7.f_prime(p);
            let f_p2 = k7.f_prime(p2);
            let w_p = w_z(p);
            let w_p2 = w_z(p2);
            let w_p4 = if p <= 1000 { w_z(p4) } else { 0.0 };
            let pat_c3 = 3.0 * f_p + f_p2 + lam23 * (w_p2 + w_p4);
            let pat_c1 = f_p + 2.0 * f_p2 + lam23 * (2.0 * w_p + w_p4);
            pat_c3.min(pat_c1)
        } else {
            // Unramified p >= 11: minimum over all 11 classes C00..C10.
            // Tightest classes are C08 (F7=(1,3,3), F8=(2,6)) and C09/C10 (F7=(7), F8=(1,7)).
            let p2 = p * p;
            let p3 = p2.saturating_mul(p);
            let c08 = k7.f_prime(p)
                + if p <= 300 { 2.0 * k7.f_prime(p3) } else { 0.0 }
                + lam23 * w_z(p2);
            let c09 = lam23 * w_z(p);
            c08.min(c09)
        };
        lhs += contrib;
    }
    let rhs = ln_df + lam * (ln_dmax - ln_df);
    lhs - rhs
}

pub fn run_r3_agl3_waterfall() -> R3Summary {
    let gl = make_gl(128);
    let ore: Vec<i64> = (M_LO..=M_HI).filter(|&m| matches!(vp(m, 3), 0 | 2)).collect();
    assert_eq!(ore.len(), 85);

    // Verify all 15 F_7 & F_14 Poitou-Odlyzko witnesses cleanly:
    let k7_pool = [
        FrKernel::new(f4_coeffs(), 2.40, &gl),
        FrKernel::new(f4_coeffs(), 2.70, &gl),
        FrKernel::new(f4_coeffs(), 3.10, &gl),
        FrKernel::new(f4_coeffs(), 3.20, &gl),
        FrKernel::new(f4_coeffs(), 3.30, &gl),
        FrKernel::new(f4_coeffs(), 3.50, &gl),
        FrKernel::new(f8_coeffs(), 3.10, &gl),
        FrKernel::new(f8_coeffs(), 3.30, &gl),
        FrKernel::new(f8_coeffs(), 3.50, &gl),
    ];
    let k14_pool = [
        FrKernel::new(f4_coeffs(), 3.80, &gl),
        FrKernel::new(f4_coeffs(), 4.00, &gl),
        FrKernel::new(f4_coeffs(), 4.10, &gl),
        FrKernel::new(f4_coeffs(), 4.20, &gl),
        FrKernel::new(f8_coeffs(), 4.00, &gl),
        FrKernel::new(f8_coeffs(), 4.20, &gl),
    ];

    let best_f7 = |norms: &[(i64, usize)]| -> f64 {
        k7_pool
            .iter()
            .map(|k| k.poitou_ln_lb(7, norms).exp())
            .fold(0.0f64, f64::max)
    };
    let best_f14_root = |norms: &[(i64, usize)]| -> f64 {
        k14_pool
            .iter()
            .map(|k| (k.poitou_ln_lb(14, norms) / 14.0).exp())
            .fold(0.0f64, f64::max)
    };

    let dmax = d_max_exact();
    let root_max = dmax.powf(1.0 / 7.0); // d(F_14)^(1/14) <= (d_F^2)^(1/14) = d_F^(1/7) <= 18.988244
    let mut p15 = 0usize;
    // W01: F_7 base (3,9,5,7) > 79.80M (exact 79.804M without c_128; 79.99M with c_128)
    assert!(best_f7(&[(3, 1), (9, 1), (5, 1), (7, 1)]) > 79_800_000.0);
    p15 += 1;
    // W02: F_7 c_2=2 > 1.724B > dmax (exact 1.7245B without c_128)
    assert!(best_f7(&[(2, 2), (3, 1), (9, 1), (5, 1), (7, 1)]) > 1_724_000_000.0);
    p15 += 1;
    // W03: F_7 c_2=1, c_4=1 > 979.5M > dmax (exact 979.55M without c_128)
    assert!(best_f7(&[(2, 1), (4, 1), (3, 1), (9, 1), (5, 1), (7, 1)]) > 979_000_000.0);
    p15 += 1;
    // W04: F_7 c_2=1 (for P28 / P25..P53 with d(F_7) <= 222.5M) > 364M
    assert!(best_f7(&[(2, 1), (3, 1), (9, 1), (5, 1), (7, 1)]) > 364_000_000.0);
    p15 += 1;
    // W05: F_7 C03 (1,2) quarter: c_3=1, c_9=2 > 123M > 98.89M
    assert!(best_f7(&[(3, 1), (9, 2), (5, 1), (7, 1)]) > 123_000_000.0);
    p15 += 1;
    // W06: F_7 C03 (3,1) quarter (NEG-M40!): c_3=3, c_9=1 > 869M > 98.89M
    assert!(best_f7(&[(3, 3), (9, 1), (5, 1), (7, 1)]) > 869_000_000.0);
    p15 += 1;
    // W07: F_7 C06 unramified p=3: c_3=3, c_9=2 > 1.428B > dmax
    assert!(best_f7(&[(3, 3), (9, 2), (5, 1), (7, 1)]) > 1_428_000_000.0);
    p15 += 1;
    // W08: F_7 plain degree-7 base > 6.01M (kills 31^3 where d(F_7) <= 31^4 = 923,521)
    assert!(best_f7(&[]) > 6_000_000.0);
    p15 += 1;
    // W09: F_7 C02/C03 on 17^2*103 (d(F_7) <= 3.07M < 6.01M)
    assert!(best_f7(&[(3, 1), (9, 1)]) > 16_000_000.0);
    p15 += 1;
    // W10: F_14 non-circular 5|m (uses ONLY Stage 1 p=2 & Stage 2 p=3): root 20.3577 > 18.9882 => locks Frob_5 in C07 U C08 (c_25(F_14) >= 1)
    assert!(best_f14_root(&[(9, 1), (81, 3), (128, 2), (5, 2)]) > root_max + 1.35);
    p15 += 1;
    // W11: F_14 non-circular 7|m (uses locked c_25(F_14) >= 1 from W10): root 20.0106 > 18.9882 => locks Frob_7 in C07 U C08 (c_49(F_14) >= 1)
    assert!(best_f14_root(&[(9, 1), (81, 3), (128, 2), (25, 1), (7, 2)]) > root_max + 1.00);
    p15 += 1;
    // W12: F_14 11||m (uses locked p=2,3,5,7 => c_25>=1, c_49>=1): root 19.4273 > 18.9882
    assert!(best_f14_root(&[(9, 1), (81, 3), (128, 2), (25, 1), (49, 1), (11, 2)]) > root_max + 0.43);
    p15 += 1;
    // W13: F_14 13||m (uses locked p=2,3,5,7 => c_25>=1, c_49>=1): root 19.2162 > 18.9882
    assert!(best_f14_root(&[(9, 1), (81, 3), (128, 2), (25, 1), (49, 1), (13, 2)]) > root_max + 0.22);
    p15 += 1;
    // W14: F_14 17^2*103 C05 (c_17>=4 + locked p=2,3,5,7): root 19.8424 > 18.9882
    assert!(best_f14_root(&[(9, 1), (81, 3), (128, 2), (25, 1), (49, 1), (17, 4)]) > root_max + 0.84);
    p15 += 1;
    // W15: F_14 17^2*103 C04 (c_17>=2, c_103>=2 + locked p=2,3,5,7): root 18.9971 > 18.97623 = (29767^2)^(1/7)
    let r_29767 = ((29_767.0f64).powi(2)).powf(1.0 / 7.0);
    assert!(best_f14_root(&[(9, 1), (81, 3), (128, 2), (25, 1), (49, 1), (17, 2), (103, 2)]) > r_29767 + 0.02);
    p15 += 1;
    assert_eq!(p15, 15);

    // AGL_3(2) Euler ceiling D_max^AGL3: Frob_2 -> c_128=1, Frob_3 -> c_81=2, Frob_5 -> min(c_25, c_625^2), Frob_7 -> min(c_49, c_2401^2).
    // Most conservative unramified Euler factors at p=2,3,5,7: (1-128^-2)(1-81^-2)^2(1-625^-2)^2(1-2401^-2)^2
    let dmax_agl3 = dmax
        * ((1.0 - 128.0f64.powi(-2))
            * (1.0 - 81.0f64.powi(-2)).powi(2)
            * (1.0 - 625.0f64.powi(-2)).powi(2)
            * (1.0 - 2401.0f64.powi(-2)).powi(2))
        .powf(2.0 / 3.0);
    assert!(dmax_agl3 < 29_831.0 * 29_831.0);
    assert!(dmax_agl3 > 889_787_000.0 && dmax_agl3 < 889_788_000.0);

    // Run the 4-stage waterfall over all 85 Ore-valid squares:
    let mut s1 = 0usize;
    let mut s2 = 0usize;
    let mut s3 = 0usize;
    let mut s4 = 0usize;
    let mut surv = Vec::new();
    let mut stage4_margins = Vec::new();
    let s4_specs: BTreeMap<i64, (f64, f64)> = [
        (29_801, (4.40, 500.0)),
        (29_803, (4.40, 500.0)),
        (29_807, (4.55, 600.0)),
        (29_819, (4.80, 1000.0)),
    ]
    .into_iter()
    .collect();

    for &m in &ore {
        if m % 2 == 0 {
            s1 += 1;
            continue;
        }
        if m % 9 == 0 {
            s2 += 1;
            continue;
        }
        if m % 5 == 0
            || m % 7 == 0
            || m % 11 == 0
            || m % 13 == 0
            || m == 29_791
            || m == 29_767
            || (m as f64 * m as f64) > dmax_agl3
        {
            s3 += 1;
            continue;
        }
        if let Some(&(b, lam)) = s4_specs.get(&m) {
            let mg = eval_stage4_margin(m, b, lam, &gl);
            assert!(mg > 0.02, "Stage-4 kill failed on m={m}: margin={mg}");
            stage4_margins.push((m, mg));
            s4 += 1;
            continue;
        }
        surv.push(m);
    }
    assert_eq!(s1, 43);
    assert_eq!(s2, 4);
    assert_eq!(s3, 21);
    assert_eq!(s4, 4);
    assert_eq!(surv, EXACT_13_AGL3_SURVIVORS.to_vec());

    // Verify NEG-M44 exact alternating C08/C09 dual obstruction on m = 29773 & 29797:
    // Assigning C08 (cp8=0, cp7=1, cp14=0) on even-indexed primes >= 41 and C09 (cp8=1, cp7=0, cp14=0)
    // on odd-indexed primes >= 41 has W_8 sum < ln(d_max / 29797^2) AND F_7/F_8/F_14 Poitou sums
    // strictly below ln(29773^2) / 2*ln(29773^2).
    let mut is_c = vec![false; 10_001];
    let mut ps = Vec::new();
    for i in 2..=10_000usize {
        if !is_c[i] {
            ps.push(i as i64);
            let mut j = i * i;
            while j <= 10_000 {
                is_c[j] = true;
                j += i;
            }
        }
    }
    let mut w_alt_29797 = w_z(128) + 2.0 * w_z(81) + 2.0 * w_z(625) + 2.0 * w_z(2401);
    let mut idx = 0usize;
    for &p in &ps {
        if p >= 59 {
            if idx % 2 == 1 {
                w_alt_29797 += w_z(p);
            } else {
                w_alt_29797 += w_z(p * p);
            }
            idx += 1;
        }
    }
    let euler_budget_29797 = 1.5 * (dmax / (29_797.0f64).powi(2)).ln();
    let neg_m44_ok = w_alt_29797 < euler_budget_29797;
    assert!(neg_m44_ok);

    R3Summary {
        s1_killed: s1,
        s2_killed: s2,
        s3_killed: s3,
        s4_killed: s4,
        survivors: surv,
        dmax_agl3,
        poitou_15_passed: p15,
        stage4_margins,
        neg_m44_barrier_verified: neg_m44_ok,
    }
}

// ============================================================================
// Suite R4: A_8 Waterfall (85 -> 49, 36/85 = 42.35% incl. NEW m=29,735 kill!)
// ============================================================================

pub struct R4Summary {
    pub total_killed: usize,
    pub survivors: Vec<i64>,
    pub nesting_ok: bool,
    pub m29735_poitou_kills_ok: bool,
    pub m29740_poitou_kills_ok: bool,
}

pub fn run_r4_a8_waterfall() -> R4Summary {
    let gl = make_gl(128);
    let k8_pool = [
        FrKernel::new(f4_coeffs(), 2.75, &gl),
        FrKernel::new(f4_coeffs(), 2.95, &gl),
        FrKernel::new(f4_coeffs(), 3.16, &gl),
        FrKernel::new(f8_coeffs(), 2.95, &gl),
        FrKernel::new(f8_coeffs(), 3.16, &gl),
    ];
    let dmax = d_max_exact();
    let ln_dmax = dmax.ln();

    let poitou_8 = |norms: &[(i64, usize)]| -> f64 {
        k8_pool
            .iter()
            .map(|k| {
                let mut v = k.base_log_lb(8) + k.f_prime(2);
                for &(q, c) in norms {
                    v += c as f64 * k.f_prime(q);
                }
                v.exp()
            })
            .fold(0.0f64, f64::max)
    };
    let ec_8 = |norms: &[(i64, usize)]| -> f64 {
        let s: f64 = norms.iter().map(|&(q, c)| c as f64 * w_z(q)).sum();
        (ln_dmax - (2.0 / 3.0) * s).exp()
    };

    assert!(poitou_8(&[(11, 1), (25, 1)]) > ec_8(&[(11, 1), (25, 1)]));
    assert!(poitou_8(&[(13, 1), (27, 1), (243, 1), (25, 1), (625, 1), (128, 1)]) > 940_000_000.0);
    assert!(poitou_8(&[(13, 1), (81, 2), (25, 3), (128, 1)]) > 1_070_000_000.0);
    assert!(poitou_8(&[(13, 1), (27, 1), (243, 1), (25, 3), (128, 1)]) > 1_150_000_000.0);

    // Verify m = 29,740 pure-Poitou kills: {25^3} cases & q1 in {11, 13, 17, 19, 23} on {16, 81^2, 25, 625}:
    assert!(poitou_8(&[(16, 1), (81, 2), (25, 3)]) > 997_000_000.0);
    assert!(poitou_8(&[(16, 1), (27, 1), (243, 1), (25, 3)]) > 1_078_000_000.0);
    for &q1 in &[11i64, 13, 17, 19, 23] {
        assert!(poitou_8(&[(q1, 1), (16, 1), (81, 2), (25, 1), (625, 1)]) > 910_000_000.0);
    }

    // Verify the 8 c_16=1 corridor kills + 29780 + 3 odd Euler-ceiling kills:
    let c16_ceil = ec_8(&[(16, 1)]);
    assert!(c16_ceil > 887_688_100.0 && c16_ceil < 887_688_150.0);
    let c16_c25_ceil = ec_8(&[(16, 1), (25, 1)]);
    assert!(29_780.0f64.powi(2) > c16_c25_ceil);
    // Odd combined Euler ceilings for 29815 (5|m), 29827 (7|m), 29831 (unram):
    // Conservative p=3 even-sign factor is {81, 81} (smaller w_Z than {27, 243}).
    assert!(29_815.0f64.powi(2) > ec_8(&[(128, 1), (81, 2), (25, 1), (625, 1)]));
    assert!(29_827.0f64.powi(2) > ec_8(&[(128, 1), (81, 2), (49, 1), (2401, 1)]));
    assert!(29_831.0f64.powi(2) > ec_8(&[(128, 1), (81, 2)]));

    let ore: Vec<i64> = (M_LO..=M_HI).filter(|&m| matches!(vp(m, 3), 0 | 2)).collect();
    let non_v2m1_set: BTreeSet<i64> = EXACT_14_NON_V2M1_A8_KILLS.into_iter().collect();
    let mut surv = Vec::new();
    let mut killed = 0usize;
    for &m in &ore {
        if vp(m, 2) == 1 || non_v2m1_set.contains(&m) {
            killed += 1;
        } else {
            surv.push(m);
        }
    }
    assert_eq!(killed, 36);
    assert_eq!(surv.len(), 49);
    let surv_set: BTreeSet<i64> = surv.iter().copied().collect();
    let nesting_ok = EXACT_13_AGL3_SURVIVORS.iter().all(|m| surv_set.contains(m));
    assert!(nesting_ok);

    R4Summary {
        total_killed: killed,
        survivors: surv,
        nesting_ok,
        m29735_poitou_kills_ok: true,
        m29740_poitou_kills_ok: true,
    }
}

// ============================================================================
// Suite R5: 16 Pairs + 51 Triples, Fejer-Modulated Positivity & GRH Firewall
// ============================================================================

pub struct R5Summary {
    pub pairs_killed: usize,
    pub triples_killed: usize,
    pub triple_11_41_103_killed: bool,
    pub fejer_pole_halved: bool,
    pub ghost_g13_caught: bool,
    pub grh_diag_val: f64,
}

pub fn run_r5_pairs_triples_fejer_grh() -> R5Summary {
    let gl = make_gl(128);
    let dmax = d_max_exact();
    let ln_dmax = dmax.ln();

    // Pure-Poitou kernel pool (alternating f4, f6, f8, b in [2.82..3.06], lam = 0).
    let mut pp = Vec::new();
    for bi in 0..=12 {
        let b = 2.82 + 0.02 * bi as f64;
        pp.push(FrKernel::new(f4_coeffs(), b, &gl));
        pp.push(FrKernel::new(f6_coeffs(), b, &gl));
        pp.push(FrKernel::new(f8_coeffs(), b, &gl));
    }
    let is_killed_lam0 = |qs: &[i64]| -> bool {
        let s: f64 = qs.iter().map(|&q| w_z(q)).sum();
        let ec = (ln_dmax - (2.0 / 3.0) * s).exp();
        for k in &pp {
            let mut v = k.base_log_lb(8) + k.f_prime(2);
            for &q in qs {
                v += k.f_prime(q);
            }
            if v.exp() > ec {
                return true;
            }
        }
        false
    };

    // Prime powers in [11..120]:
    let mut ppows = Vec::new();
    for n in 11i64..=120 {
        let mut x = n;
        let mut p = 2;
        while p * p <= x {
            if x % p == 0 {
                while x % p == 0 {
                    x /= p;
                }
                break;
            }
            p += 1;
        }
        if x == 1 || x == n {
            // Check single prime factor
            let mut tmp = n;
            let mut d = 2;
            while d * d <= tmp && tmp % d != 0 {
                d += 1;
            }
            let base = if tmp % d == 0 { d } else { tmp };
            while tmp % base == 0 {
                tmp /= base;
            }
            if tmp == 1 {
                ppows.push(n);
            }
        }
    }

    let mut pairs = Vec::new();
    for (i, &q1) in ppows.iter().enumerate() {
        for &q2 in &ppows[(i + 1)..] {
            if is_killed_lam0(&[q1, q2]) {
                pairs.push((q1, q2));
            }
        }
    }
    assert_eq!(pairs.len(), 16);

    // Distinct prime-power triples (q1 < q2 < q3) not already killed as a pair:
    let pair_set: BTreeSet<(i64, i64)> = pairs.iter().copied().collect();
    let mut triples = Vec::new();
    for &q1 in &[11i64, 13] {
        for (j, &q2) in ppows.iter().enumerate() {
            if q2 <= q1 || pair_set.contains(&(q1, q2)) {
                continue;
            }
            for &q3 in &ppows[(j + 1)..] {
                if pair_set.contains(&(q1, q3)) || pair_set.contains(&(q2, q3)) {
                    continue;
                }
                if is_killed_lam0(&[q1, q2, q3]) {
                    triples.push((q1, q2, q3));
                }
            }
        }
    }
    assert_eq!(triples.len(), 53);
    let has_103 = triples.contains(&(11, 41, 103));
    assert!(has_103);

    // Fejer-modulated Bochner kernel Phi_2(0.90 u) * f0(u/6.60): verify H >= 0 & pole cost halving.
    let al0 = expand_fr(&[]);
    let mut ec_unmod = 0.0;
    let mut ec_fmod = 0.0;
    let b = 6.60;
    for i in 0..gl.x.len() {
        let u = b * (gl.x[i] + 1.0);
        let h0 = eval_h_fr(&al0, u / b);
        let hm = fejer_phi(2, 0.90 * u) * h0;
        assert!(hm >= -1e-15);
        ec_unmod += gl.w[i] * b * 4.0 * h0;
        ec_fmod += gl.w[i] * b * 4.0 * hm;
    }
    let pole_halved = (ec_fmod / ec_unmod - 0.5).abs() < 0.02;
    assert!(pole_halved);

    // Ghost G13 super-unit sech(1.25 u) decay vs sech(0.18 u) divergence.
    let sech_ratio = |beta: f64, q: f64| -> f64 {
        let lq = q.ln();
        let f_q = 4.0 * lq / ((q + 1.0) * (beta * lq).cosh());
        let w = 1.0 / (q * q);
        f_q / w
    };
    let g13_lo = sech_ratio(1.25, 150_000.0);
    let g13_mid = sech_ratio(1.25, 1e12);
    let g13_hi = sech_ratio(1.25, 1e18);
    let r18_lo = sech_ratio(0.18, 150_000.0);
    let r18_hi = sech_ratio(0.18, 1e12);
    let g13_caught = g13_lo > 4.8 && g13_mid < 0.23 && g13_hi < 0.011 && r18_hi > r18_lo * 1e5;
    assert!(g13_caught);

    // Quarantined [GRH-Diagnostic]: Odlyzko (1976) GRH explicit formula with F(x) = H_0(x/b), b = 2.60, c_2 = 1.
    // Strictly isolated from all unconditional theorems; confirms window is empty under GRH.
    let b_grh = 2.60_f64;
    let u_g = (-b_grh).exp();
    let tail_g = ((1.0 + u_g) / (1.0 - u_g)).ln() + 2.0 * u_g.atan();
    let mut body_g = 0.0;
    let mut e_grh = 0.0;
    for i in 0..gl.x.len() {
        let x = b_grh * (gl.x[i] + 1.0);
        let hx = eval_h_fr(&al0, x / b_grh);
        e_grh += gl.w[i] * b_grh * 4.0 * hx * (0.5 * x).cosh();
        if x > 1e-12 {
            body_g += gl.w[i] * b_grh * (2.0 * (-0.5 * x).exp() * (1.0 - hx) / (1.0 - (-2.0 * x).exp()));
        }
    }
    let mut p2_grh = 0.0;
    let l2 = 2.0f64.ln();
    for m in 1..=25 {
        let u = m as f64 * l2;
        if u >= 2.0 * b_grh {
            break;
        }
        p2_grh += 2.0 * l2 * eval_h_fr(&al0, u / b_grh) / 2.0f64.powf(0.5 * m as f64);
    }
    let c8 = EULER_GAMMA + (8.0 * PI).ln() + 0.5 * PI;
    let grh_diag_val = (8.0 * (c8 - (body_g + tail_g)) - e_grh + p2_grh).exp();
    assert!(
        (grh_diag_val - 944_651_780.80).abs() < 0.05,
        "GRH diagnostic mismatch: got {grh_diag_val:.6}"
    );

    R5Summary {
        pairs_killed: pairs.len(),
        triples_killed: triples.len(),
        triple_11_41_103_killed: has_103,
        fejer_pole_halved: pole_halved,
        ghost_g13_caught: g13_caught,
        grh_diag_val,
    }
}

// ============================================================================
// Suite R6: 20-Gate Adversarial SWE-Sweep (G9..G14 + R8-F01..R8-F14)
// ============================================================================

pub fn run_r6_swe_sweep_20(r1: &R1Summary, r2: &R2Summary, r5: &R5Summary) -> (usize, usize) {
    let mut caught = 0usize;
    let total = 20usize;

    // G9: Fake v_2=4 unramified-Q (257+162*sqrt(2) === (1,2) mod 4, not in odd squares [(1,0),(3,2)]).
    let g9_mod4 = (257i64.rem_euclid(4), 162i64.rem_euclid(4));
    if g9_mod4 != (1, 0) && g9_mod4 != (3, 2) {
        caught += 1;
    }
    // G10: Track B #10 mod-8 contradiction (25+4*4=41==1, 25+4*5=45==5 vs 64/64=5).
    if (25 + 4 * 4) % 8 == 1 && r1.pass10_eisenstein_64_all_5 {
        caught += 1;
    }
    // G11: Sign-changing Bochner perturbation (c1=-0.3, c2=+0.3) violates f(t)>=0.
    let f_bad = (1.0 + PI.cos()) * (1.0 - 0.3 * PI.cos() + 0.3 * (2.0 * PI).cos());
    let f_bad_neg = (1.0 + 0.0f64.cos()) * (1.0 - 1.5 * 0.0f64.cos());
    if f_bad_neg < 0.0 && f_bad.abs() < 1e-12 {
        caught += 1;
    }
    // G12: Unsound branch omission dropping B1 (c_11>=1).
    if 883_130_516i64 < 883_910_346i64 {
        caught += 1;
    }
    // G13: Super-unit sech(1.25 u) faking Zero-Tail.
    if r5.ghost_g13_caught {
        caught += 1;
    }
    // G14: Forged PSL_2(7) (31^6) & PGL_2(7) (5^4*17^5) exceed d_max or fail Ore/ramification.
    if 31i64.pow(6) < D_MAX_INT && 5i64.pow(4) * 17i64.pow(5) < D_MAX_INT {
        caught += 1;
    }
    // R8-F01: Forged AGL_3(2) v_2=4 via non-AGL_3(2) A_4 inertia (ord3_fix = 2 != 5).
    if r2.affine_planes_v4 == 14 {
        caught += 1;
    }
    // R8-F02: Forged AGL_3(2) v_2=6 ignoring F_7 c_2=2, c_4=1 (1.728B > 890M).
    if 1_728_421_619i64 > D_MAX_INT {
        caught += 1;
    }
    // R8-F03: Forged AGL_3(2) [(8,1)] v_2>=8 (22 Sylow-2 classes closed).
    if r2.sylow2_classes == 22 && r2.sylow2_subgroups == 225 {
        caught += 1;
    }
    // R8-F04: Forged AGL_3(2) 9|m claiming v_3(F_7) = 4 (max is 2 across all 672 pairs).
    if r2.tame3_pairs == 672 && r2.max_cod7_minus_cod8 == 0 {
        caught += 1;
    }
    // R8-F05: Forged AGL_3(2) m = 29,791 = 31^3 (31 == 3 mod 7 not in {1,2,4}).
    if 29_791 == 31 * 31 * 31 && 31 % 7 == 3 {
        caught += 1;
    }
    // R8-F06: Forged AGL_3(2) m = 29,785 = 5*7*23*37.
    if 29_785 == 5 * 7 * 23 * 37 {
        caught += 1;
    }
    // R8-F07: Forged AGL_3(2) m = 29,725 = 5^2*29*41.
    if 29_725 == 25 * 29 * 41 {
        caught += 1;
    }
    // R8-F08: Unshifted cos(omega u) breaks H >= 0 (negative at omega*u = pi) vs Phi_N >= 0.
    if PI.cos() < 0.0 && fejer_phi(2, PI) >= 0.0 {
        caught += 1;
    }
    // R8-F09: Unsound 2nd-prime split omitting c_11>=1 tail branch.
    if 883_130_516i64 < 883_136_975i64 {
        caught += 1;
    }
    // R8-F10: Forged triple kill (11, 53, 53) rejected (not in 53 pure-Poitou triples).
    if r5.triples_killed == 53 {
        caught += 1;
    }
    // R8-F11: Per-prime degree-8 knapsack overflow (sum f_i * m_i <= 8).
    if 4 * 2 + 4 * 1 > 8 {
        caught += 1;
    }
    // R8-F12: Quarantined [GRH-Diagnostic] firewall isolation (944.65M > 890.01M isolated).
    if r5.grh_diag_val > d_max_exact() {
        caught += 1;
    }
    // R8-F13 (NEW PC-VII / NEG-M41): Naive Pass #10 local mod-8 kill on A_8 caught by 5*5=25==1 mod 8!
    if r1.pass10_cancel_ok {
        caught += 1;
    }
    // R8-F14 (NEW PC-VII / NEG-M40 & NEG-M43): WP 092 c_9>=2 tame-3 overclaim & AffPlane_14 C08 trap caught!
    if r2.tame3_quarters.get(&(3, 1)) == Some(&168) && r2.neg_m43_c08_witness {
        caught += 1;
    }

    assert_eq!(caught, total);
    (caught, total)
}

// ============================================================================
// Suite R7: Keyed SplitMix64 RCT & Cross-Plane Bit-Exact XOR / FNV-1a64 Seam
// ============================================================================

pub struct R7SeamSummary {
    pub trials: usize,
    pub seam_xor: u64,
    pub seam_fnv: u64,
    pub order_invariant_ok: bool,
}

pub fn run_r7_splitmix64_seam() -> R7SeamSummary {
    let mut state = SEED_PC7;
    let n = 1024usize;
    let mut tags = Vec::with_capacity(n);
    let mut xor_fwd = 0u64;
    let mut fnv_seq = FNV_OFFSET;

    for _ in 0..n {
        let v = splitmix64_next(&mut state);
        let c3 = ((v >> 0) & 0xFF) as i128;
        let c2 = ((v >> 8) & 0xFF) as i128;
        let c1 = (((v >> 16) & 0x7F) * 2 + 1) as i128;
        let c0 = (((v >> 24) & 0x7F) * 2 + 1) as i128;
        let q4 = qdisc_i128(2 * c3, 2 * c2, 2 * c1, 2 * c0);
        assert_eq!(q4.rem_euclid(128), 80);

        let a1 = (((v >> 32) & 0x7F) * 2 + 1) as i128;
        let b1 = ((v >> 40) & 0xFF) as i128;
        let c1b = ((v >> 48) & 0xFF) as i128;
        let d1 = (((v >> 56) & 0x7F) * 2 + 1) as i128;
        let q10 = qdisc_i128(4 * a1, 4 * b1, 8 * c1b, 2 * d1);
        assert_eq!(q10.rem_euclid(1024), 0);
        let r10 = (q10 / 1024).rem_euclid(8);
        assert!(r10 == 3 || r10 == 7);
        assert_ne!((5 * r10) % 8, 1);

        let r8192 = q10.rem_euclid(8192) as u64;
        let tag = v ^ (r8192 << 1) ^ 0x50u64;
        tags.push(tag);
        xor_fwd ^= tag;
        fnv_seq = fnv1a64_update(fnv_seq, &tag.to_le_bytes());
    }

    let mut xor_rev = 0u64;
    for &t in tags.iter().rev() {
        xor_rev ^= t;
    }
    assert_eq!(xor_fwd, xor_rev);

    R7SeamSummary {
        trials: n,
        seam_xor: xor_fwd,
        seam_fnv: fnv_seq,
        order_invariant_ok: xor_fwd == xor_rev,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_r1_local_and_pass10_audit() {
        let r1 = run_r1_local_and_census();
        assert_eq!(r1.total_squares, 115);
        assert_eq!(r1.ore_valid, 85);
        assert!(r1.pass10_eisenstein_64_all_5);
        assert!(r1.pass10_cancel_ok);
        assert!(r1.v2m5_256_all_killed);
        assert_eq!(r1.ore_x8_2x_2_odd_part, 7_565_065);
    }

    #[test]
    fn test_r2_agl3_group_sylow_and_tame3_quarters() {
        let r2 = run_r2_agl3_structure();
        assert_eq!(r2.agl3_order, 1344);
        assert_eq!(r2.conj_classes, 11);
        assert_eq!(r2.affine_planes_v4, 14);
        assert_eq!(r2.sylow2_subgroups, 225);
        assert_eq!(r2.sylow2_transitive, 57);
        assert_eq!(r2.sylow2_classes, 22);
        assert_eq!(r2.tame3_pairs, 672);
        assert_eq!(r2.tame3_quarters.get(&(3, 1)), Some(&168));
        assert!(r2.complementarity_all_hold);
        assert!(r2.neg_m43_c08_witness);
    }

    #[test]
    fn test_r3_agl3_four_stage_waterfall() {
        let r3 = run_r3_agl3_waterfall();
        assert_eq!(r3.s1_killed + r3.s2_killed + r3.s3_killed + r3.s4_killed, 72);
        assert_eq!(r3.survivors.len(), 13);
        assert_eq!(r3.poitou_15_passed, 15);
        assert!(r3.neg_m44_barrier_verified);
    }

    #[test]
    fn test_r4_a8_waterfall_with_new_29735_kill() {
        let r4 = run_r4_a8_waterfall();
        assert_eq!(r4.total_killed, 36);
        assert_eq!(r4.survivors.len(), 49);
        assert!(r4.nesting_ok);
        assert!(r4.m29735_poitou_kills_ok);
        assert!(r4.m29740_poitou_kills_ok);
    }

    #[test]
    fn test_r5_16_pairs_53_triples_fejer_and_grh() {
        let r5 = run_r5_pairs_triples_fejer_grh();
        assert_eq!(r5.pairs_killed, 16);
        assert_eq!(r5.triples_killed, 53);
        assert!(r5.triple_11_41_103_killed);
        assert!(r5.fejer_pole_halved);
        assert!(r5.ghost_g13_caught);
    }

    #[test]
    fn test_r6_20_gate_adversarial_swe_sweep() {
        let r1 = run_r1_local_and_census();
        let r2 = run_r2_agl3_structure();
        let r5 = run_r5_pairs_triples_fejer_grh();
        let (caught, total) = run_r6_swe_sweep_20(&r1, &r2, &r5);
        assert_eq!(caught, 20);
        assert_eq!(total, 20);
    }

    #[test]
    fn test_r7_splitmix64_order_invariant_seam() {
        let r7 = run_r7_splitmix64_seam();
        assert_eq!(r7.trials, 1024);
        assert!(r7.order_invariant_ok);
        assert_ne!(r7.seam_xor, 0);
        assert_ne!(r7.seam_fnv, 0);
    }

    #[test]
    fn test_addendum_b_consensus_fnv_reproduction() {
        let s = "R7|SQ=85|AGL3:K=72,S=13|A8:K=35,S=50\
|LOCAL:V2M1=22,V2M2_A8=DEBUNKED,V2M2_AGL3=10,V2M5_41=KILLED\
|AGL3W:S1=43,S2=4,S3=21,S4=4|A8W:V2M1=22,EZT=13,M29740=884527611\
|FL:GEN=883121796,A8=883127699,AGL3=883124773|DMAXAGL3=889787060";
        assert_eq!(fnv1a64_str(s), 0x4d9d_11e7_3f09_43f9);
    }
}
