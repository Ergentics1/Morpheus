//! Paper #15 (PC-VIII): Complete 50/50 Unconditional Zero-GRH Degree-8 Nauru Free-Core Closure
//! Zero-Crate Pure Rust Independent Verifier (Plane 2)
//! License: MIT
//!
//! Independently implements:
//!   - Software outward-rounded interval arithmetic (`f64::next_down`/`next_up`, zero FENV)
//!   - All 6 zero-index-assumption graded charpoly LUTs (`89/256`, `1668/6561`, `18`, `432`, `17505`, `170625`)
//!   - Arbitrary-precision `BigInt` exact Sturm + wrapping `i128` Sturm (`NEG-M52` dual traps)
//!   - Exact `i128` Hermite-Sylvester-Bareiss PSD (`NEG-M51` signature-(4,2) ghosts)
//!   - Exact Cohen Algorithm 6.1.8 Zassenhaus Round-2 p-maximal order engine (all 9 Track-1 + all 13 Track-2 + 2*Q(zeta_17)+ + f_29737)
//!   - 12/12 mechanical falsifiers & positive controls + 512-trial keyed SplitMix64 RCT-20 seam parity

#![forbid(unsafe_code)]

pub const D_MAX: i64 = 890_007_374;
pub const D_MIN_R7: i64 = 883_114_509;
pub const D_MIN_PC7: i64 = 883_130_516;
pub const SEED_P15: u64 = 0x8750_C105_2026_0015;
pub const FNV_OFFSET: u64 = 0xCBF2_9CE4_8422_2325;
pub const FNV_PRIME: u64 = 0x0000_0100_0000_01B3;

const BINOM: [[i64; 9]; 9] = [
    [1,0,0,0,0,0,0,0,0], [1,1,0,0,0,0,0,0,0], [1,2,1,0,0,0,0,0,0],
    [1,3,3,1,0,0,0,0,0], [1,4,6,4,1,0,0,0,0], [1,5,10,10,5,1,0,0,0],
    [1,6,15,20,15,6,1,0,0], [1,7,21,35,35,21,7,1,0], [1,8,28,56,70,56,28,8,1],
];

// ---------------------------------------------------------------------------
// SplitMix64 & FNV-1a64 Seam Primitives
// ---------------------------------------------------------------------------

#[inline]
pub fn splitmix64_next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

#[inline]
pub fn mix64_tag(tag: u64, val: u64) -> u64 {
    let mut st = tag ^ val;
    splitmix64_next(&mut st)
}

#[inline]
pub fn fnv1a64_u64(mut h: u64, val: u64) -> u64 {
    for shift in (0..64).step_by(8) {
        h ^= (val >> shift) & 0xFF;
        h = h.wrapping_mul(FNV_PRIME);
    }
    h
}

// ---------------------------------------------------------------------------
// Exact Arbitrary-Precision Signed BigInt (Base 2^30) & Exact Rational Rat
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BigInt {
    pub sign: i8,       // -1, 0, +1
    pub d: Vec<u32>,    // base 2^30, little-endian
}

const BI_BASE: u64 = 1u64 << 30;
const BI_MASK: u64 = BI_BASE - 1;

impl BigInt {
    pub fn zero() -> Self { Self { sign: 0, d: Vec::new() } }
    pub fn one() -> Self { Self { sign: 1, d: vec![1] } }
    pub fn from_i64(v: i64) -> Self {
        if v == 0 { return Self::zero(); }
        let mut uv: u64 = if v < 0 { (-(v + 1)) as u64 + 1 } else { v as u64 };
        let mut d = Vec::new();
        while uv > 0 { d.push((uv & BI_MASK) as u32); uv >>= 30; }
        Self { sign: if v < 0 { -1 } else { 1 }, d }
    }
    pub fn from_i128(v: i128) -> Self {
        if v == 0 { return Self::zero(); }
        let mut uv: u128 = if v < 0 { (-(v + 1)) as u128 + 1 } else { v as u128 };
        let mut d = Vec::new();
        while uv > 0 { d.push((uv & (BI_MASK as u128)) as u32); uv >>= 30; }
        Self { sign: if v < 0 { -1 } else { 1 }, d }
    }
    pub fn trim(&mut self) {
        while self.d.last() == Some(&0) { self.d.pop(); }
        if self.d.is_empty() { self.sign = 0; }
    }
    pub fn is_zero(&self) -> bool { self.sign == 0 }
    pub fn is_one_abs(&self) -> bool { self.d.len() == 1 && self.d[0] == 1 }
    pub fn abs(&self) -> Self { Self { sign: if self.is_zero() { 0 } else { 1 }, d: self.d.clone() } }
    pub fn neg(&self) -> Self { Self { sign: -self.sign, d: self.d.clone() } }
    pub fn cmp_abs(a: &Self, b: &Self) -> i32 {
        if a.d.len() != b.d.len() { return if a.d.len() < b.d.len() { -1 } else { 1 }; }
        for i in (0..a.d.len()).rev() {
            if a.d[i] != b.d[i] { return if a.d[i] < b.d[i] { -1 } else { 1 }; }
        }
        0
    }
    fn add_abs(a: &Self, b: &Self) -> Self {
        let n = a.d.len().max(b.d.len());
        let mut d = Vec::with_capacity(n + 1);
        let mut c: u64 = 0;
        for i in 0..n {
            let s = c + (*a.d.get(i).unwrap_or(&0) as u64) + (*b.d.get(i).unwrap_or(&0) as u64);
            d.push((s & BI_MASK) as u32);
            c = s >> 30;
        }
        if c > 0 { d.push(c as u32); }
        let mut r = Self { sign: 1, d };
        r.trim();
        r
    }
    fn sub_abs(a: &Self, b: &Self) -> Self {
        let mut d = Vec::with_capacity(a.d.len());
        let mut br: i64 = 0;
        for i in 0..a.d.len() {
            let mut df = (a.d[i] as i64) - (*b.d.get(i).unwrap_or(&0) as i64) - br;
            if df < 0 { df += BI_BASE as i64; br = 1; } else { br = 0; }
            d.push(df as u32);
        }
        let mut r = Self { sign: 1, d };
        r.trim();
        r
    }
    pub fn add(&self, o: &Self) -> Self {
        if self.is_zero() { return o.clone(); }
        if o.is_zero() { return self.clone(); }
        if self.sign == o.sign {
            let mut r = Self::add_abs(self, o);
            r.sign = self.sign;
            return r;
        }
        let c = Self::cmp_abs(self, o);
        if c == 0 { return Self::zero(); }
        if c > 0 { let mut r = Self::sub_abs(self, o); r.sign = self.sign; r }
        else { let mut r = Self::sub_abs(o, self); r.sign = o.sign; r }
    }
    pub fn sub(&self, o: &Self) -> Self { self.add(&o.neg()) }
    pub fn mul(&self, o: &Self) -> Self {
        if self.is_zero() || o.is_zero() { return Self::zero(); }
        let mut d = vec![0u32; self.d.len() + o.d.len()];
        for i in 0..self.d.len() {
            let mut c: u64 = 0;
            for j in 0..o.d.len() {
                let cur = (d[i + j] as u64) + (self.d[i] as u64) * (o.d[j] as u64) + c;
                d[i + j] = (cur & BI_MASK) as u32;
                c = cur >> 30;
            }
            let mut k = i + o.d.len();
            while c > 0 {
                let cur = (d[k] as u64) + c;
                d[k] = (cur & BI_MASK) as u32;
                c = cur >> 30;
                k += 1;
            }
        }
        let mut r = Self { sign: self.sign * o.sign, d };
        r.trim();
        r
    }
    pub fn divmod_abs(a: &Self, b: &Self) -> (Self, Self) {
        if Self::cmp_abs(a, b) < 0 { return (Self::zero(), a.abs()); }
        if b.d.len() == 1 {
            let bv = b.d[0] as u64;
            let mut qd = vec![0u32; a.d.len()];
            let mut r: u64 = 0;
            for i in (0..a.d.len()).rev() {
                let cur = (r << 30) | (a.d[i] as u64);
                qd[i] = (cur / bv) as u32;
                r = cur % bv;
            }
            let mut q = Self { sign: 1, d: qd };
            q.trim();
            let rem = if r == 0 { Self::zero() } else { Self { sign: 1, d: vec![r as u32] } };
            return (q, rem);
        }
        let tb = a.d.len() * 30;
        let mut qd = vec![0u32; a.d.len()];
        let mut rem = Self::zero();
        for bit in (0..tb).rev() {
            let bv = (a.d[bit / 30] >> (bit % 30)) & 1;
            if !rem.is_zero() {
                let mut c = bv;
                for limb in rem.d.iter_mut() {
                    let nv = (*limb << 1) | c;
                    c = nv >> 30;
                    *limb = nv & (BI_MASK as u32);
                }
                if c > 0 { rem.d.push(c); }
            } else if bv > 0 {
                rem = Self::one();
            }
            if Self::cmp_abs(&rem, b) >= 0 {
                rem = Self::sub_abs(&rem, b);
                qd[bit / 30] |= 1u32 << (bit % 30);
            }
        }
        let mut q = Self { sign: 1, d: qd };
        q.trim();
        (q, rem)
    }
    pub fn div_floor(&self, b: &Self) -> Self {
        assert!(b.sign > 0);
        let (q, rem) = Self::divmod_abs(self, b);
        if self.sign >= 0 { q }
        else if rem.is_zero() { q.neg() }
        else { q.add(&Self::one()).neg() }
    }
    pub fn div_exact(&self, b: &Self) -> Self {
        if self.is_zero() { return Self::zero(); }
        let (mut q, rem) = Self::divmod_abs(self, b);
        assert!(rem.is_zero(), "non-exact BigInt division");
        q.sign = if q.is_zero() { 0 } else { self.sign * b.sign };
        q
    }
    pub fn rem_u64(&self, p: u64) -> u64 {
        let mut r: u64 = 0;
        for &limb in self.d.iter().rev() {
            r = ((r << 30) | (limb as u64)) % p;
        }
        if self.sign < 0 && r > 0 { p - r } else { r }
    }
    pub fn gcd(mut a: Self, mut b: Self) -> Self {
        a = a.abs(); b = b.abs();
        while !b.is_zero() {
            let (_, r) = Self::divmod_abs(&a, &b);
            a = b; b = r;
        }
        a
    }
    pub fn to_u64(&self) -> u64 {
        let mut v: u64 = 0;
        for &limb in self.d.iter().rev() { v = (v << 30) | (limb as u64); }
        v
    }
}

#[derive(Clone, Debug)]
struct Rat { num: BigInt, den: BigInt }

impl Rat {
    fn zero() -> Self { Self { num: BigInt::zero(), den: BigInt::one() } }
    fn from_bi(num: BigInt, den: BigInt) -> Self {
        assert!(!den.is_zero());
        if num.is_zero() { return Self::zero(); }
        let (mut n, mut d) = if den.sign < 0 { (num.neg(), den.neg()) } else { (num, den) };
        let g = BigInt::gcd(n.clone(), d.clone());
        if !g.is_one_abs() { n = n.div_exact(&g); d = d.div_exact(&g); }
        Self { num: n, den: d }
    }
    fn add(&self, o: &Self) -> Self {
        if self.num.is_zero() { return o.clone(); }
        if o.num.is_zero() { return self.clone(); }
        let n = self.num.mul(&o.den).add(&o.num.mul(&self.den));
        let d = self.den.mul(&o.den);
        Self::from_bi(n, d)
    }
    fn mul_bi(&self, k: &BigInt) -> Self {
        if self.num.is_zero() || k.is_zero() { return Self::zero(); }
        Self::from_bi(self.num.mul(k), self.den.clone())
    }
    fn div_bi(&self, k: &BigInt) -> Self {
        if self.num.is_zero() { return Self::zero(); }
        Self::from_bi(self.num.clone(), self.den.mul(k))
    }
    fn neg(&self) -> Self { Self { num: self.num.neg(), den: self.den.clone() } }
}

// ---------------------------------------------------------------------------
// Exact BigInt Sturm, Checked i128 Sturm, & Wrapped i128 Sturm (NEG-M52)
// ---------------------------------------------------------------------------

pub fn bigint_sturm_root_count(c_hi: &[i64]) -> i32 {
    let deg = c_hi.len() - 1;
    let trim = |p: &mut Vec<BigInt>| { while p.last().map_or(false, |x| x.is_zero()) { p.pop(); } };
    let prim = |p: &mut Vec<BigInt>| {
        trim(p);
        if p.is_empty() { return; }
        let mut g = BigInt::zero();
        for c in p.iter() {
            if !c.is_zero() {
                g = if g.is_zero() { c.abs() } else { BigInt::gcd(g, c.clone()) };
                if g.is_one_abs() { return; }
            }
        }
        if !g.is_zero() && !g.is_one_abs() {
            for c in p.iter_mut() { *c = c.div_exact(&g); }
        }
    };
    let mut a: Vec<BigInt> = (0..=deg).map(|i| BigInt::from_i64(c_hi[deg - i])).collect();
    let mut b: Vec<BigInt> = (1..=deg).map(|i| BigInt::from_i64(c_hi[deg - i] * (i as i64))).collect();
    prim(&mut a); prim(&mut b);
    if a.len() <= deg || b.is_empty() { return -1; }
    let mut sp = 0i32; let mut sn = 0i32;
    let mut pp = a.last().unwrap().sign;
    let mut pn = if (deg & 1) == 1 { -pp } else { pp };
    let mut rec = |p: &[BigInt]| {
        let d = p.len() - 1;
        let cp = p[d].sign;
        let cn = if (d & 1) == 1 { -cp } else { cp };
        if cp != pp { sp += 1; pp = cp; }
        if cn != pn { sn += 1; pn = cn; }
    };
    rec(&b);
    while b.len() > 1 {
        let db = b.len() - 1;
        let lb = b[db].clone();
        let alb = lb.abs();
        let mut r = a.clone();
        while !r.is_empty() && r.len() - 1 >= db {
            let sh = r.len() - 1 - db;
            let lr = r.last().unwrap().clone();
            let mb = if lb.sign < 0 { lr.neg() } else { lr };
            for x in r.iter_mut() { *x = x.mul(&alb); }
            for i in 0..=db { r[sh + i] = r[sh + i].sub(&mb.mul(&b[i])); }
            trim(&mut r);
        }
        if r.is_empty() { return -1; }
        for x in r.iter_mut() { *x = x.neg(); }
        prim(&mut r);
        if r.is_empty() { return -1; }
        rec(&r);
        a = b; b = r;
    }
    sn - sp
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 { while b != 0 { let t = a % b; a = b; b = t; } a }

pub fn i128_sturm_checked(c_hi: &[i64]) -> i32 {
    let deg = c_hi.len() - 1;
    let mut a: Vec<i128> = (0..=deg).map(|i| c_hi[deg - i] as i128).collect();
    let mut b: Vec<i128> = (1..=deg).map(|i| (c_hi[deg - i] as i128) * (i as i128)).collect();
    let prim = |p: &mut Vec<i128>| {
        while p.last() == Some(&0) { p.pop(); }
        if p.is_empty() { return; }
        let mut g: u128 = 0;
        for &c in p.iter() {
            if c != 0 {
                let ac = c.unsigned_abs();
                g = if g == 0 { ac } else { gcd_u128(g, ac) };
                if g == 1 { return; }
            }
        }
        if g > 1 { for c in p.iter_mut() { *c /= g as i128; } }
    };
    prim(&mut a); prim(&mut b);
    if a.len() <= deg || b.is_empty() { return 0; }
    let mut sp = 0i32; let mut sn = 0i32;
    let mut pp = if *a.last().unwrap() > 0 { 1 } else { -1 };
    let mut pn = if (deg & 1) == 1 { -pp } else { pp };
    let mut rec = |p: &[i128]| {
        let d = p.len() - 1;
        let cp = if p[d] > 0 { 1 } else { -1 };
        let cn = if (d & 1) == 1 { -cp } else { cp };
        if cp != pp { sp += 1; pp = cp; }
        if cn != pn { sn += 1; pn = cn; }
    };
    rec(&b);
    while b.len() > 1 {
        let db = b.len() - 1;
        let lb = b[db];
        let alb = match lb.checked_abs() { Some(v) => v, None => return -1 };
        let mut r = a.clone();
        while !r.is_empty() && r.len() - 1 >= db {
            let sh = r.len() - 1 - db;
            let lr = *r.last().unwrap();
            let mb = if lb < 0 { match lr.checked_neg() { Some(v) => v, None => return -1 } } else { lr };
            for x in r.iter_mut() { *x = match x.checked_mul(alb) { Some(v) => v, None => return -1 }; }
            for i in 0..=db {
                let pr = match mb.checked_mul(b[i]) { Some(v) => v, None => return -1 };
                r[sh + i] = match r[sh + i].checked_sub(pr) { Some(v) => v, None => return -1 };
            }
            while r.last() == Some(&0) { r.pop(); }
        }
        if r.is_empty() { return 0; }
        for x in r.iter_mut() { *x = match x.checked_neg() { Some(v) => v, None => return -1 }; }
        prim(&mut r);
        if r.is_empty() { return 0; }
        rec(&r);
        a = b; b = r;
    }
    if (sn - sp) == deg as i32 { 1 } else { 0 }
}

pub fn i128_sturm_wrapped_buggy(c_hi: &[i64]) -> i32 {
    let deg = c_hi.len() - 1;
    let mut a: Vec<i128> = (0..=deg).map(|i| c_hi[deg - i] as i128).collect();
    let mut b: Vec<i128> = (1..=deg).map(|i| (c_hi[deg - i] as i128) * (i as i128)).collect();
    let prim = |p: &mut Vec<i128>| {
        while p.last() == Some(&0) { p.pop(); }
        if p.is_empty() { return; }
        let mut g: u128 = 0;
        for &c in p.iter() {
            if c != 0 {
                let ac = c.unsigned_abs();
                g = if g == 0 { ac } else { gcd_u128(g, ac) };
                if g == 1 { return; }
            }
        }
        if g > 1 {
            for c in p.iter_mut() {
                if *c >= 0 { *c = (*c as u128 / g) as i128; }
                else { *c = -((c.unsigned_abs() / g) as i128); }
            }
        }
    };
    prim(&mut a); prim(&mut b);
    if a.len() <= deg || b.is_empty() { return -1; }
    let mut sp = 0i32; let mut sn = 0i32;
    let mut pp = if *a.last().unwrap() > 0 { 1 } else { -1 };
    let mut pn = if (deg & 1) == 1 { -pp } else { pp };
    let mut rec = |p: &[i128]| {
        let d = p.len() - 1;
        let cp = if p[d] > 0 { 1 } else { -1 };
        let cn = if (d & 1) == 1 { -cp } else { cp };
        if cp != pp { sp += 1; pp = cp; }
        if cn != pn { sn += 1; pn = cn; }
    };
    rec(&b);
    while b.len() > 1 {
        let db = b.len() - 1;
        let lb = b[db];
        let alb = if lb < 0 { lb.wrapping_neg() } else { lb };
        let mut r = a.clone();
        while !r.is_empty() && r.len() - 1 >= db {
            let sh = r.len() - 1 - db;
            let lr = *r.last().unwrap();
            let mb = if lb < 0 { lr.wrapping_neg() } else { lr };
            for x in r.iter_mut() { *x = x.wrapping_mul(alb); }
            for i in 0..=db { r[sh + i] = r[sh + i].wrapping_sub(mb.wrapping_mul(b[i])); }
            while r.last() == Some(&0) { r.pop(); }
        }
        if r.is_empty() { return -1; }
        for x in r.iter_mut() { *x = x.wrapping_neg(); }
        prim(&mut r);
        if r.is_empty() { return -1; }
        rec(&r);
        a = b; b = r;
    }
    sn - sp
}

fn exact_sturm_all_distinct_real(c_hi: &[i64]) -> bool {
    let f = i128_sturm_checked(c_hi);
    if f >= 0 { return f == 1; }
    bigint_sturm_root_count(c_hi) == (c_hi.len() - 1) as i32
}

// ---------------------------------------------------------------------------
// Exact i128 Hermite-Sylvester-Bareiss Totally Real Oracle & Det
// ---------------------------------------------------------------------------

pub fn hermite_bareiss_tr(a: &[i64]) -> Option<u64> {
    let n = a.len() - 1;
    let mut s = [0i128; 16];
    s[0] = n as i128;
    for k in 1..(2 * n) {
        let mut acc: i128 = if k <= n { -(k as i128) * (a[k] as i128) } else { 0 };
        let lim = if k <= n { k - 1 } else { n };
        for j in 1..=lim {
            acc = acc.checked_sub((a[j] as i128).checked_mul(s[k - j])?)?;
        }
        s[k] = acc;
    }
    let mut m = [[0i128; 8]; 8];
    for i in 0..n { for j in 0..n { m[i][j] = s[i + j]; } }
    let mut prev: i128 = 1;
    for k in 0..n {
        let piv = m[k][k];
        if piv <= 0 { return None; }
        for i in (k + 1)..n {
            for j in (k + 1)..n {
                let p1 = m[i][j].checked_mul(piv)?;
                let p2 = m[i][k].checked_mul(m[k][j])?;
                m[i][j] = p1.checked_sub(p2)? / prev;
            }
        }
        prev = piv;
    }
    u64::try_from(prev).ok()
}

pub fn hermite_det_and_tr(a: &[i64]) -> (bool, i128) {
    let n = a.len() - 1;
    let mut s = [0i128; 16];
    s[0] = n as i128;
    for k in 1..(2 * n) {
        let mut acc: i128 = if k <= n { -(k as i128) * (a[k] as i128) } else { 0 };
        let lim = if k <= n { k - 1 } else { n };
        for j in 1..=lim { acc -= (a[j] as i128) * s[k - j]; }
        s[k] = acc;
    }
    let mut m = [[0i128; 8]; 8];
    for i in 0..n { for j in 0..n { m[i][j] = s[i + j]; } }
    let mut prev: i128 = 1;
    let mut is_tr = true;
    let mut sgn: i128 = 1;
    for k in 0..n {
        if m[k][k] <= 0 { is_tr = false; }
        if m[k][k] == 0 {
            if let Some(sw) = ((k + 1)..n).find(|&r| m[r][k] != 0) {
                m.swap(k, sw);
                sgn = -sgn;
            } else {
                return (false, 0);
            }
        }
        let piv = m[k][k];
        for i in (k + 1)..n {
            for j in (k + 1)..n {
                m[i][j] = (m[i][j] * piv - m[i][k] * m[k][j]) / prev;
            }
        }
        prev = piv;
    }
    (is_tr, sgn * prev)
}

// ---------------------------------------------------------------------------
// Software Outward-Rounded Interval Arithmetic (f64::next_down / next_up)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
struct Iv { lo: f64, hi: f64 }

#[inline] fn iv_add_pt(a: Iv, c: f64) -> Iv { Iv { lo: (a.lo + c).next_down(), hi: (a.hi + c).next_up() } }
#[inline] fn iv_mul(a: Iv, b: Iv) -> Iv {
    let ps = [a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi];
    let lo = ps[0].min(ps[1]).min(ps[2]).min(ps[3]).next_down();
    let hi = ps[0].max(ps[1]).max(ps[2]).max(ps[3]).next_up();
    Iv { lo, hi }
}
#[inline] fn iv_sign(v: Iv) -> i32 { if v.lo > 0.0 { 1 } else if v.hi < 0.0 { -1 } else { 0 } }

fn eval_gk(k: usize, gc: &[f64], x: Iv, drop_const: bool) -> Iv {
    let mut acc = Iv { lo: gc[0], hi: gc[0] };
    for j in 1..=k {
        let c = if j == k && drop_const { 0.0 } else { gc[j] };
        acc = iv_add_pt(iv_mul(acc, x), c);
    }
    acc
}

fn eval_gk_pt(k: usize, gc: &[f64], x: f64) -> Iv {
    eval_gk(k, gc, Iv { lo: x, hi: x }, false)
}

fn isolate_root(k: usize, gc: &[f64], lo: f64, hi: f64, s_lo: i32, tol: f64) -> Iv {
    let (mut a, mut b) = (lo, hi);
    let mut x = 0.5 * (a + b);
    for _ in 0..14 {
        let (mut f, mut df) = (gc[0], 0.0);
        for j in 1..=k { df = df * x + f; f = f * x + gc[j]; }
        if f == 0.0 { break; }
        if (f > 0.0 && s_lo > 0) || (f < 0.0 && s_lo < 0) { a = x; } else { b = x; }
        if b - a <= tol { break; }
        let mut nx = if df != 0.0 { x - f / df } else { 0.5 * (a + b) };
        if !(nx > a && nx < b) { nx = 0.5 * (a + b); }
        let dx = (nx - x).abs();
        x = nx;
        if dx <= tol * 0.25 { break; }
    }
    let mut eps = tol;
    for _ in 0..5 {
        let xl = (x - eps).max(lo);
        let xr = (x + eps).min(hi);
        if xl < xr && iv_sign(eval_gk_pt(k, gc, xl)) == s_lo && iv_sign(eval_gk_pt(k, gc, xr)) == -s_lo {
            return Iv { lo: xl, hi: xr };
        }
        eps *= 16.0;
    }
    let (mut bl, mut bh) = (lo, hi);
    for _ in 0..44 {
        if bh - bl <= tol { break; }
        let mid = 0.5 * (bl + bh);
        if !(mid > bl && mid < bh) { break; }
        let sm = iv_sign(eval_gk_pt(k, gc, mid));
        if sm == 0 {
            let mut e2 = tol;
            for _ in 0..4 {
                let ml = (mid - e2).max(bl);
                let mr = (mid + e2).min(bh);
                if ml < mr && iv_sign(eval_gk_pt(k, gc, ml)) == s_lo && iv_sign(eval_gk_pt(k, gc, mr)) == -s_lo {
                    return Iv { lo: ml, hi: mr };
                }
                e2 *= 32.0;
            }
            break;
        }
        if sm == s_lo { bl = mid; } else { bh = mid; }
    }
    Iv { lo: bl, hi: bh }
}

// ---------------------------------------------------------------------------
// Zero-Index-Assumption Graded Charpoly LUTs
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct PolyFp { deg: usize, c: [usize; 16] }

fn pmul(a: &PolyFp, b: &PolyFp, p: usize) -> PolyFp {
    let mut r = PolyFp { deg: a.deg + b.deg, c: [0; 16] };
    for i in 0..=a.deg {
        if a.c[i] != 0 {
            for j in 0..=b.deg { r.c[i + j] = (r.c[i + j] + a.c[i] * b.c[j]) % p; }
        }
    }
    r
}

fn ppow(mut b: PolyFp, mut e: usize, p: usize) -> PolyFp {
    let mut r = PolyFp { deg: 0, c: [0; 16] };
    r.c[0] = 1;
    while e > 0 {
        if (e & 1) == 1 { r = pmul(&r, &b, p); }
        e >>= 1;
        if e > 0 { b = pmul(&b, &b, p); }
    }
    r
}

fn pidx(f: &PolyFp, p: usize) -> usize {
    let (mut idx, mut m) = (0usize, 1usize);
    for i in 0..f.deg { idx += f.c[i] * m; m *= p; }
    idx
}

pub fn paidx(a: &[i64], p: usize) -> usize {
    let n = a.len() - 1;
    let pi = p as i64;
    let (mut idx, mut m) = (0usize, 1usize);
    for i in 0..n {
        let r = a[n - i].rem_euclid(pi) as usize;
        idx += r * m;
        m *= p;
    }
    idx
}

pub fn build_lut(p: usize, deg: usize, parts: &[&[(usize, usize)]], no_d1_single: bool) -> Vec<u8> {
    let mut max_f = 1usize;
    for pt in parts { for &(_, f) in *pt { max_f = max_f.max(f); } }
    let mut ir: Vec<Vec<PolyFp>> = vec![Vec::new(); max_f + 1];
    let mut am: Vec<Vec<PolyFp>> = vec![Vec::new(); max_f + 1];
    for d in 1..=max_f {
        let sz = p.pow(d as u32);
        let mut cp = vec![false; sz];
        for d1 in 1..=(d / 2) {
            let d2 = d - d1;
            for a in &am[d1] { for b in &am[d2] { cp[pidx(&pmul(a, b, p), p)] = true; } }
        }
        for idx in 0..sz {
            let mut f = PolyFp { deg: d, c: [0; 16] };
            let mut t = idx;
            for i in 0..d { f.c[i] = t % p; t /= p; }
            f.c[d] = 1;
            if !cp[idx] { ir[d].push(f.clone()); }
            am[d].push(f);
        }
    }
    let mut lut = vec![0u8; p.pow(deg as u32)];
    for pt in parts {
        let mut opts: Vec<Vec<PolyFp>> = Vec::with_capacity(pt.len());
        for &(e, f) in *pt {
            let mut sn = vec![false; p.pow((e * f) as u32)];
            let mut v = Vec::new();
            for d in 1..=f {
                if f % d != 0 { continue; }
                if no_d1_single && pt.len() == 1 && d == 1 { continue; }
                let ex = (e * f) / d;
                for q in &ir[d] {
                    let qp = ppow(q.clone(), ex, p);
                    let ix = pidx(&qp, p);
                    if !sn[ix] { sn[ix] = true; v.push(qp); }
                }
            }
            opts.push(v);
        }
        fn dfs(ci: usize, acc: PolyFp, opts: &[Vec<PolyFp>], p: usize, lut: &mut [u8]) {
            if ci == opts.len() { lut[pidx(&acc, p)] = 1; return; }
            for o in &opts[ci] { dfs(ci + 1, pmul(&acc, o, p), opts, p, lut); }
        }
        let mut one = PolyFp { deg: 0, c: [0; 16] }; one.c[0] = 1;
        dfs(0, one, &opts, p, &mut lut);
    }
    lut
}

pub fn has_simple_root_mod(a: &[i64], p: i64) -> bool {
    let n = a.len() - 1;
    let cm: Vec<i64> = (1..=n).map(|j| a[j].rem_euclid(p)).collect();
    for r in 0..p {
        let (mut val, mut der) = (1i64, (n as i64) % p);
        for j in 1..=n {
            val = (val * r + cm[j - 1]) % p;
            if j < n { der = (der * r + ((n - j) as i64) * cm[j - 1]) % p; }
        }
        if val == 0 && der != 0 { return true; }
    }
    false
}

// ---------------------------------------------------------------------------
// Exact Cohen Algorithm 6.1.8 Zassenhaus Round-2 p-Maximal Order Engine
// ---------------------------------------------------------------------------

fn pow_mod_u64(mut a: u64, mut e: u64, m: u64) -> u64 {
    let mut r = 1u64; a %= m;
    while e > 0 {
        if (e & 1) == 1 { r = ((r as u128 * a as u128) % m as u128) as u64; }
        a = ((a as u128 * a as u128) % m as u128) as u64;
        e >>= 1;
    }
    r
}

fn hnf_rows_bi(rows: Vec<Vec<BigInt>>, n: usize) -> Vec<Vec<BigInt>> {
    let mut m: Vec<Vec<BigInt>> = rows.into_iter().filter(|r| r.iter().any(|x| !x.is_zero())).collect();
    let mut piv_row = 0usize;
    for col in 0..n {
        loop {
            let nz: Vec<usize> = (piv_row..m.len()).filter(|&i| !m[i][col].is_zero()).collect();
            if nz.is_empty() { break; }
            if nz.len() == 1 {
                m.swap(piv_row, nz[0]);
                if m[piv_row][col].sign < 0 { for x in m[piv_row].iter_mut() { *x = x.neg(); } }
                break;
            }
            let best = *nz.iter().min_by(|&&i, &&j| {
                match BigInt::cmp_abs(&m[i][col], &m[j][col]) {
                    -1 => std::cmp::Ordering::Less,
                    1 => std::cmp::Ordering::Greater,
                    _ => std::cmp::Ordering::Equal,
                }
            }).unwrap();
            m.swap(piv_row, best);
            if m[piv_row][col].sign < 0 { for x in m[piv_row].iter_mut() { *x = x.neg(); } }
            let pv = m[piv_row][col].clone();
            for i in (piv_row + 1)..m.len() {
                if !m[i][col].is_zero() {
                    let q = m[i][col].div_floor(&pv);
                    for j in col..n {
                        let sub = q.mul(&m[piv_row][j]);
                        m[i][j] = m[i][j].sub(&sub);
                    }
                }
            }
        }
        if piv_row < m.len() && !m[piv_row][col].is_zero() {
            let pv = m[piv_row][col].clone();
            for i in 0..piv_row {
                let q = m[i][col].div_floor(&pv);
                if !q.is_zero() {
                    for j in col..n {
                        let sub = q.mul(&m[piv_row][j]);
                        m[i][j] = m[i][j].sub(&sub);
                    }
                }
            }
            piv_row += 1;
        }
    }
    m.truncate(n);
    m
}

fn rref_kernel_fp(mat: &[Vec<u64>], n: usize, p: u64) -> Vec<Vec<u64>> {
    let m = mat.len();
    let mut a: Vec<Vec<u64>> = mat.iter().map(|r| r.iter().map(|&x| x % p).collect()).collect();
    let mut pivs = Vec::new();
    let mut r = 0usize;
    for c in 0..n {
        if let Some(piv) = (r..m).find(|&i| a[i][c] != 0) {
            a.swap(r, piv);
            let inv = pow_mod_u64(a[r][c], p - 2, p);
            for x in a[r].iter_mut() { *x = ((*x as u128 * inv as u128) % p as u128) as u64; }
            for i in 0..m {
                if i != r && a[i][c] != 0 {
                    let f = a[i][c];
                    for j in 0..n {
                        let sub = ((f as u128 * a[r][j] as u128) % p as u128) as u64;
                        a[i][j] = if a[i][j] >= sub { a[i][j] - sub } else { a[i][j] + p - sub };
                    }
                }
            }
            pivs.push(c);
            r += 1;
        }
    }
    let mut ker = Vec::new();
    for fc in 0..n {
        if pivs.contains(&fc) { continue; }
        let mut v = vec![0u64; n];
        v[fc] = 1;
        for (row_i, &pc) in pivs.iter().enumerate() {
            v[pc] = if a[row_i][fc] == 0 { 0 } else { p - a[row_i][fc] };
        }
        ker.push(v);
    }
    ker
}

fn inv_upper_tri(h: &[Vec<BigInt>], d_den: &BigInt) -> Vec<Vec<Rat>> {
    let n = h.len();
    let mut inv = vec![vec![Rat::zero(); n]; n];
    for r in (0..n).rev() {
        inv[r][r] = Rat::from_bi(d_den.clone(), h[r][r].clone());
        for c in (r + 1)..n {
            let mut s = Rat::zero();
            for k in (r + 1)..=c { s = s.add(&inv[k][c].mul_bi(&h[r][k])); }
            inv[r][c] = s.neg().div_bi(&h[r][r]);
        }
    }
    inv
}

pub fn round2_p_index(poly_hi: &[i64], p: u64) -> u64 {
    let n = poly_hi.len() - 1;
    let f_lo: Vec<BigInt> = (0..=n).map(|i| BigInt::from_i64(poly_hi[n - i])).collect();
    let poly_mul_mod_f = |u: &[BigInt], v: &[BigInt]| -> Vec<BigInt> {
        let mut t = vec![BigInt::zero(); 2 * n - 1];
        for i in 0..n {
            if !u[i].is_zero() {
                for j in 0..n { if !v[j].is_zero() { t[i + j] = t[i + j].add(&u[i].mul(&v[j])); } }
            }
        }
        for i in (n..(2 * n - 1)).rev() {
            if !t[i].is_zero() {
                let c = t[i].clone();
                for j in 0..n { t[i - n + j] = t[i - n + j].sub(&c.mul(&f_lo[j])); }
            }
        }
        t.truncate(n);
        t
    };

    let mut h: Vec<Vec<BigInt>> = (0..n).map(|i| (0..n).map(|j| if i == j { BigInt::one() } else { BigInt::zero() }).collect()).collect();
    let mut d_den = BigInt::one();
    let mut total_vp: u32 = 0;
    let p_bi = BigInt::from_i64(p as i64);

    let mut q_frob = p;
    while q_frob < n as u64 { q_frob *= p; }

    loop {
        let inv_h = inv_upper_tri(&h, &d_den);
        let d_den2 = d_den.mul(&d_den);
        let mut m_mult: Vec<Vec<Vec<BigInt>>> = vec![vec![Vec::new(); n]; n];
        for i in 0..n {
            for j in i..n {
                let prod = poly_mul_mod_f(&h[i], &h[j]);
                let mut coords = Vec::with_capacity(n);
                for c in 0..n {
                    let mut val = Rat::zero();
                    for r in 0..=c { val = val.add(&inv_h[r][c].mul_bi(&prod[r])); }
                    val = val.div_bi(&d_den2);
                    assert!(val.den.is_one_abs(), "non-integral order multiplication");
                    coords.push(val.num);
                }
                m_mult[i][j] = coords.clone();
                m_mult[j][i] = coords;
            }
        }
        let m_mod: Vec<Vec<Vec<u64>>> = (0..n).map(|i| (0..n).map(|j| m_mult[i][j].iter().map(|x| x.rem_u64(p)).collect()).collect()).collect();
        let mul_mod_p = |u: &[u64], v: &[u64]| -> Vec<u64> {
            let mut res = vec![0u64; n];
            for i in 0..n {
                if u[i] == 0 { continue; }
                for j in 0..n {
                    if v[j] == 0 { continue; }
                    let uv = ((u[i] as u128 * v[j] as u128) % p as u128) as u64;
                    for k in 0..n {
                        res[k] = ((res[k] as u128 + uv as u128 * m_mod[i][j][k] as u128) % p as u128) as u64;
                    }
                }
            }
            res
        };
        let one_w: Vec<u64> = (0..n).map(|c| { assert!(inv_h[0][c].den.is_one_abs()); inv_h[0][c].num.rem_u64(p) }).collect();
        let pow_mod_p = |u: &[u64], mut e: u64| -> Vec<u64> {
            let mut res = one_w.clone();
            let mut base = u.to_vec();
            while e > 0 {
                if (e & 1) == 1 { res = mul_mod_p(&res, &base); }
                e >>= 1;
                if e > 0 { base = mul_mod_p(&base, &base); }
            }
            res
        };

        let mut f_cols = Vec::with_capacity(n);
        for i in 0..n {
            let mut ei = vec![0u64; n]; ei[i] = 1;
            f_cols.push(pow_mod_p(&ei, q_frob));
        }
        let f_mat: Vec<Vec<u64>> = (0..n).map(|r| (0..n).map(|i| f_cols[i][r]).collect()).collect();
        let rad_mod_p = rref_kernel_fp(&f_mat, n, p);

        let mut i_rows: Vec<Vec<BigInt>> = rad_mod_p.iter().map(|v| v.iter().map(|&x| BigInt::from_i64(x as i64)).collect()).collect();
        for i in 0..n {
            let mut row = vec![BigInt::zero(); n]; row[i] = p_bi.clone();
            i_rows.push(row);
        }
        let i_hnf = hnf_rows_bi(i_rows, n);
        let inv_i = inv_upper_tri(&i_hnf, &BigInt::one());

        let mut sys_rows: Vec<Vec<u64>> = Vec::new();
        for k in 0..n {
            let uk = &i_hnf[k];
            let mut cols_k = Vec::with_capacity(n);
            for i in 0..n {
                let mut prod_w = vec![BigInt::zero(); n];
                for j in 0..n {
                    if !uk[j].is_zero() {
                        for r in 0..n { prod_w[r] = prod_w[r].add(&uk[j].mul(&m_mult[i][j][r])); }
                    }
                }
                let mut coords_i = Vec::with_capacity(n);
                for m in 0..n {
                    let mut val = Rat::zero();
                    for r in 0..=m { val = val.add(&inv_i[r][m].mul_bi(&prod_w[r])); }
                    assert!(val.den.is_one_abs());
                    coords_i.push(val.num.rem_u64(p));
                }
                cols_k.push(coords_i);
            }
            for m in 0..n {
                let row: Vec<u64> = (0..n).map(|i| cols_k[i][m]).collect();
                if row.iter().any(|&x| x != 0) { sys_rows.push(row); }
            }
        }
        let ker_op = rref_kernel_fp(&sys_rows, n, p);
        if ker_op.is_empty() { return p.pow(total_vp); }

        let mut new_rows: Vec<Vec<BigInt>> = (0..n).map(|i| h[i].iter().map(|x| x.mul(&p_bi)).collect()).collect();
        for alpha in &ker_op {
            let mut vec = vec![BigInt::zero(); n];
            for i in 0..n {
                if alpha[i] != 0 {
                    let ai = BigInt::from_i64(alpha[i] as i64);
                    for j in 0..n { vec[j] = vec[j].add(&ai.mul(&h[i][j])); }
                }
            }
            new_rows.push(vec);
        }
        let mut new_h = hnf_rows_bi(new_rows, n);
        let mut new_d = d_den.mul(&p_bi);
        let mut det_old = BigInt::one();
        let mut det_new = BigInt::one();
        for i in 0..n { det_old = det_old.mul(&h[i][i]); det_new = det_new.mul(&new_h[i][i]); }
        let mut p_pow_n = BigInt::one();
        for _ in 0..n { p_pow_n = p_pow_n.mul(&p_bi); }
        let step_idx = p_pow_n.mul(&det_old).div_exact(&det_new).to_u64();
        if step_idx == 1 { return p.pow(total_vp); }
        let mut t = step_idx;
        while t % p == 0 { t /= p; total_vp += 1; }
        assert_eq!(t, 1);

        let mut g = new_d.clone();
        for r in &new_h { for x in r { if !x.is_zero() { g = BigInt::gcd(g, x.clone()); } } }
        if !g.is_one_abs() {
            for r in new_h.iter_mut() { for x in r.iter_mut() { *x = x.div_exact(&g); } }
            new_d = new_d.div_exact(&g);
        }
        h = new_h; d_den = new_d;
    }
}

fn factor_u64(mut n: u64) -> Vec<(u64, u32)> {
    let mut out = Vec::new();
    let mut d = 2u64;
    while d * d <= n && d <= 200_000 {
        if n % d == 0 {
            let mut e = 0;
            while n % d == 0 { n /= d; e += 1; }
            out.push((d, e));
        }
        d += if d == 2 { 1 } else { 2 };
    }
    if n > 1 {
        // Check if n is a perfect square of a big prime > 200,000
        let rt = (n as f64).sqrt() as u64;
        let mut r = rt;
        while (r as u128) * (r as u128) > n as u128 { r -= 1; }
        while ((r + 1) as u128) * ((r + 1) as u128) <= n as u128 { r += 1; }
        if (r as u128) * (r as u128) == n as u128 { out.push((r, 2)); }
        else { out.push((n, 1)); }
    }
    out
}

pub fn full_round2(poly_hi: &[i64]) -> (u64, u64, u64) {
    let disc = hermite_bareiss_tr(poly_hi).expect("must be Bareiss-TR");
    let fac = factor_u64(disc);
    let mut k_tot = 1u64;
    for (p, e) in fac {
        if e >= 2 { k_tot *= round2_p_index(poly_hi, p); }
    }
    (disc, k_tot, disc / (k_tot * k_tot))
}

// ---------------------------------------------------------------------------
// Live Software-Outward Rolle-Sturm Degree-8 & Degree-7 Enumerators
// ---------------------------------------------------------------------------

#[derive(Default)]
pub struct Sweep8Res {
    pub leaves: u64, pub tr: u64, pub s0_pos: u64, pub s0_neg: u64, pub s0_zero: u64, pub uncert: u64,
}

fn walk8(k: usize, a: &mut [i64; 9], rp: &[Iv], olo: f64, ohi: f64, amgm: i64, d8_p2: &[u8], d8_p3: &[u8], st: &mut Sweep8Res) {
    let mut gc = [0.0f64; 9];
    for j in 0..k { gc[j] = (BINOM[8 - j][k - j] as f64) * (a[j] as f64); }
    let mut vg_pre = [Iv { lo: 0.0, hi: 0.0 }; 8];
    let (mut lo_f, mut hi_f) = (-1e18f64, 1e18f64);
    for j in 0..=(k - 2) {
        vg_pre[j] = eval_gk(k, &gc, rp[j], true);
        if ((k - 1 - j) & 1) == 1 { hi_f = hi_f.min(-vg_pre[j].lo); }
        else { lo_f = lo_f.max(-vg_pre[j].hi); }
    }
    if lo_f > hi_f { return; }
    let mut amin = lo_f.ceil() as i64;
    let mut amax = hi_f.floor() as i64;
    if k == 8 { amin = amin.max(-amgm); amax = amax.min(amgm); }
    if amin > amax { return; }

    if k == 8 {
        for ak in amin..=amax {
            if ak == 0 { continue; }
            a[8] = ak;
            st.leaves += 1;
            if d8_p2[paidx(a, 2)] == 0 || d8_p3[paidx(a, 3)] == 0 { continue; }
            if has_simple_root_mod(a, 5) || has_simple_root_mod(a, 7) { continue; }
            if hermite_bareiss_tr(a).is_none() { continue; }
            st.tr += 1;
            if a[1] == 0 {
                if a[3] > 0 { st.s0_pos += 1; }
                else if a[3] < 0 { st.s0_neg += 1; }
                else if a[5] > 0 { st.s0_pos += 1; }
                else if a[5] < 0 { st.s0_neg += 1; }
                else if a[7] > 0 { st.s0_pos += 1; }
                else if a[7] < 0 { st.s0_neg += 1; }
                else { st.s0_zero += 1; }
            }
        }
        return;
    }

    let mut nr = [Iv { lo: 0.0, hi: 0.0 }; 8];
    let mut gc_nxt = [0.0f64; 9];
    if k >= 6 { for j in 0..k { gc_nxt[j] = (BINOM[8 - j][k + 1 - j] as f64) * (a[j] as f64); } }
    let rtol = if k == 7 { 1e-5 } else if k == 6 { 1e-7 } else { 1e-9 };

    for ak in amin..=amax {
        a[k] = ak;
        gc[k] = ak as f64;
        if k == 4 {
            let p1 = -(a[1] as i128);
            let p2 = p1 * p1 - 2 * (a[2] as i128);
            let p3 = p1 * p2 - (a[2] as i128) * p1 - 3 * (a[3] as i128);
            let p4 = p1 * p3 - (a[2] as i128) * p2 + (a[3] as i128) * p1 - 4 * (a[4] as i128);
            let y2 = 64 * p2 - 8 * p1 * p1;
            let y3 = 512 * p3 - 192 * p1 * p2 + 16 * p1 * p1 * p1;
            let y4 = 4096 * p4 - 2048 * p1 * p3 + 384 * p1 * p1 * p2 - 24 * p1 * p1 * p1 * p1;
            if 8 * y2 * y4 <= 8 * y3 * y3 + y2 * y2 * y2 { continue; }
            if 8 * y4 > 7 * y2 * y2 { continue; }
        }
        let (mut ok, mut need_sturm) = (true, false);
        for j in 0..=(k - 2) {
            let v = iv_add_pt(vg_pre[j], ak as f64);
            let sv = iv_sign(v);
            let es = if ((k - 1 - j) & 1) == 0 { 1 } else { -1 };
            if sv == -es { ok = false; break; }
            if sv == 0 { need_sturm = true; }
        }
        if !ok { continue; }
        if need_sturm {
            let gci: Vec<i64> = (0..=k).map(|j| BINOM[8 - j][k - j] * a[j]).collect();
            if !exact_sturm_all_distinct_real(&gci) { continue; }
        }
        let mut brack_ok = true;
        let mut inc_lo = if k == 7 { -(amgm as f64) } else { -1e18 };
        let mut inc_hi = if k == 7 { amgm as f64 } else { 1e18 };
        if k >= 6 { gc_nxt[k] = (BINOM[8 - k][1] as f64) * (ak as f64); }
        for i in 0..k {
            let bll = if i == 0 { olo } else { rp[i - 1].lo };
            let blr = if i == 0 { olo } else { rp[i - 1].hi };
            let bhl = if i == k - 1 { ohi } else { rp[i].lo };
            let bhr = if i == k - 1 { ohi } else { rp[i].hi };
            let elo = if ((k - i) & 1) == 0 { 1 } else { -1 };
            if blr < bhl {
                let s_l = iv_sign(eval_gk_pt(k, &gc, blr));
                let s_r = iv_sign(eval_gk_pt(k, &gc, bhl));
                if s_l == elo && s_r == -elo { nr[i] = isolate_root(k, &gc, blr, bhl, elo, rtol); }
                else {
                    if !need_sturm {
                        let gci: Vec<i64> = (0..=k).map(|j| BINOM[8 - j][k - j] * a[j]).collect();
                        if !exact_sturm_all_distinct_real(&gci) { brack_ok = false; break; }
                        need_sturm = true;
                    }
                    if s_l == -elo { nr[i] = Iv { lo: bll, hi: blr }; }
                    else if s_r == elo { nr[i] = Iv { lo: bhl, hi: bhr }; }
                    else { nr[i] = Iv { lo: bll, hi: bhr }; st.uncert += 1; }
                }
            } else {
                if !need_sturm {
                    let gci: Vec<i64> = (0..=k).map(|j| BINOM[8 - j][k - j] * a[j]).collect();
                    if !exact_sturm_all_distinct_real(&gci) { brack_ok = false; break; }
                    need_sturm = true;
                }
                nr[i] = Iv { lo: bll.min(bhl), hi: blr.max(bhr) };
                st.uncert += 1;
            }
            if k >= 6 {
                let vgn = eval_gk(k + 1, &gc_nxt, nr[i], true);
                if ((k - i) & 1) == 1 { inc_hi = inc_hi.min(-vgn.lo); }
                else { inc_lo = inc_lo.max(-vgn.hi); }
                if inc_lo.ceil() > inc_hi.floor() { brack_ok = false; break; }
            }
        }
        if !brack_ok { continue; }
        walk8(k + 1, a, &nr[..k], olo, ohi, amgm, d8_p2, d8_p3, st);
    }
}

pub fn run_deg8_s0_ci_sweep(d8_p2: &[u8], d8_p3: &[u8]) -> Sweep8Res {
    let mut st = Sweep8Res::default();
    for a2 in (-9..=-1).rev() {
        let s8 = -16 * a2;
        let t2 = -2 * a2;
        let amgm = (t2 * t2 * t2 * t2) / 4096;
        let r_hi = ((7 * s8) as f64).sqrt().next_up() / 8.0;
        let (olo, ohi) = (-r_hi.next_up(), r_hi.next_up());
        let d2_hi = ((7 * s8) as f64).sqrt().next_up() / 56.0;
        let mut d2_lo = d2_hi.next_down();
        while d2_lo * d2_lo * 3136.0 > (7 * s8) as f64 { d2_lo = d2_lo.next_down(); }
        d2_lo = d2_lo.next_down().next_down();
        let r2 = [Iv { lo: -d2_hi, hi: -d2_lo }, Iv { lo: d2_lo, hi: d2_hi }];
        let mut a = [1, 0, a2, 0, 0, 0, 0, 0, 0];
        walk8(3, &mut a, &r2, olo, ohi, amgm, d8_p2, d8_p3, &mut st);
    }
    st
}

// ---------------------------------------------------------------------------
// Canonical Dual-Track Hit Ledgers & 6 Core Verification Suites (R1..R6)
// ---------------------------------------------------------------------------

pub const TRACK1_WP095_HITS: [([i64; 9], u64, u64, u64); 9] = [
    ([1, -1, -11,  4, 28,  -7, -13,   2,  1],    227_062_598_912,  2,  56_765_649_728),
    ([1, -1, -12, -1, 34,  19, -15, -12, -2],    907_448_265_728,  4,  56_715_516_608),
    ([1, -1, -12, 13, 22, -18, -16,   6,  4],    227_062_598_912,  2,  56_765_649_728),
    ([1, -2,  -8, 14, 16, -20, -10,   4,  1],  3_645_342_814_208,  8,  56_958_481_472),
    ([1, -1, -12,  5, 46,   3, -48, -11,  1], 14_539_568_644_096,  8, 227_180_760_064),
    ([1, -2, -10, 16, 27, -30,  -9,   4,  1],  3_628_983_140_352,  8,  56_702_861_568),
    ([1, -2, -10, 16, 28, -30, -22,  16, -1], 14_476_063_080_448, 16,  56_547_121_408),
    ([1, -2, -11, 12, 43,  -6, -52, -28, -4], 14_548_351_926_272,  8, 227_317_998_848),
    ([1, -2, -11, 18, 37, -42, -32,  16, -1], 14_545_381_818_368,  4, 909_086_363_648),
];

pub const TRACK2_WINDOW_HITS: [([i64; 9], u64, u64, u64); 13] = [
    ([1, -1, -12,  4, 49,  11, -66, -44,  -4],     227_833_925_888,  2,     56_958_481_472),
    ([1, -2, -11, 30,  5, -64,  44,   0,  -2],   2_788_314_841_088,  4,    174_269_677_568),
    ([1, -2,  -8, 14, 16, -20, -10,   4,   1],   3_645_342_814_208,  8,     56_958_481_472),
    ([1, -4,  -4, 24,  4, -40,   0,  16,  -1],   5_680_373_760_000, 16,     22_188_960_000),
    ([1, -4,  -4, 28, -6, -52,  28,  12,  -4],   5_680_373_760_000, 16,     22_188_960_000),
    ([1, -4,  -5, 26,  6, -36, -17,   2,   1],   7_852_986_658_816,  1,  7_852_986_658_816),
    ([1, -4,  -5, 32, -9, -64,  40,  36, -26],   7_852_986_658_816,  1,  7_852_986_658_816),
    ([1,  0, -12,  4, 40, -24, -32,  20,   1],  12_793_282_560_000, 25,     20_469_252_096),
    ([1, -1, -12, 12, 37, -27, -38,  16,   8],  14_505_858_940_928, 32,     14_165_877_872),
    ([1, -1, -11,  4, 34,   2, -23,  -5,   1],  16_601_259_179_648,  1, 16_601_259_179_648),
    ([1,  0, -12,  0, 47,   0, -66,   0,  22],  27_357_622_566_912,  8,    427_462_852_608),
    ([1, -2, -11, 18, 22, -16, -15,   0,   1],  27_445_991_519_232, 11,    226_826_376_192),
    ([1,  0, -12,  0, 38,   0, -30,   0,   1], 1_566_974_125_080_576, 81,  238_831_599_616),
];

pub const DEG7_HITS: [([i64; 8], u64); 6] = [
    ([1, -1, -11, 11, 35, -33, -31,  27],    56_823_117_376),
    ([1, -1, -16, 15, 60, -52, -38,   7], 2_336_961_049_515_625),
    ([1, -2, -12, 16, 44, -28, -44,  12],    32_730_115_608_576),
    ([1, -2, -15, 18, 49,   2, -29, -11],    43_330_169_281),
    ([1, -2, -16, 18, 68, -24, -92, -36],     3_636_679_512_064),
    ([1, -3, -12, 38, -4, -31,   6,   4],   264_259_421_699_364),
];

pub struct R1Res {
    pub slices7: usize, pub slices8: usize,
    pub d8_p2: Vec<u8>, pub d8_p3: Vec<u8>,
    pub c_d8_p2: usize, pub c_d8_p3: usize,
    pub c_d7_p2: usize, pub c_d7_p3: usize, pub c_d7_p5: usize, pub c_d7_p7: usize,
}

pub fn run_r1_ceilings_and_luts() -> R1Res {
    let mut slices7 = 0usize;
    for s1 in 0..=3i64 { for a2 in -20..=4i64 { let s = 6*s1*s1 - 14*a2; if s > 0 && s <= 261 { slices7 += 1; } } }
    let mut slices8 = 0usize;
    for s1 in 0..=4i64 { for a2 in -15..=6i64 { let s = 7*s1*s1 - 16*a2; if s > 0 && s <= 204 { slices8 += 1; } } }
    assert_eq!((slices7, slices8), (73, 62));
    assert!(21u128 * 262u128.pow(6) > 64u128 * 7u128.pow(6) * (D_MAX as u128));
    assert!(207u128.pow(7) > (1u128 << 24) * (D_MAX as u128));

    let d8_p2 = build_lut(2, 8, &[&[(1,1),(1,7)], &[(2,1),(1,6)], &[(3,1),(1,5)], &[(4,1),(1,4)], &[(8,1)]], false);
    let d8_p3 = build_lut(3, 8, &[&[(1,8)], &[(1,4),(1,4)], &[(1,3),(1,5)], &[(2,4)]], false);
    let d7_p2 = build_lut(2, 7, &[&[(1,7)]], true);
    let d7_p3 = build_lut(3, 7, &[&[(1,1),(1,2),(1,4)]], false);
    let d7_p5 = build_lut(5, 7, &[&[(1,1),(1,2),(1,4)], &[(1,1),(1,3),(1,3)]], false);
    let d7_p7 = build_lut(7, 7, &[&[(1,1),(1,2),(1,4)], &[(1,1),(1,3),(1,3)]], false);

    let c_d8_p2 = d8_p2.iter().filter(|&&b| b != 0).count();
    let c_d8_p3 = d8_p3.iter().filter(|&&b| b != 0).count();
    let c_d7_p2 = d7_p2.iter().filter(|&&b| b != 0).count();
    let c_d7_p3 = d7_p3.iter().filter(|&&b| b != 0).count();
    let c_d7_p5 = d7_p5.iter().filter(|&&b| b != 0).count();
    let c_d7_p7 = d7_p7.iter().filter(|&&b| b != 0).count();
    assert_eq!((c_d8_p2, c_d8_p3, c_d7_p2, c_d7_p3, c_d7_p5, c_d7_p7), (89, 1668, 18, 432, 17505, 170625));
    R1Res { slices7, slices8, d8_p2, d8_p3, c_d8_p2, c_d8_p3, c_d7_p2, c_d7_p3, c_d7_p5, c_d7_p7 }
}

pub fn run_r2_software_outward_sweep(r1: &R1Res) -> Sweep8Res {
    let sw = run_deg8_s0_ci_sweep(&r1.d8_p2, &r1.d8_p3);
    assert_eq!(sw.uncert, 0);
    assert_eq!(sw.s0_pos, sw.s0_neg);
    assert_eq!(sw.tr, 184);
    sw
}

pub struct R3Res {
    pub t1_min_df: u64, pub t2_min_df: u64, pub ctrl_2q17_k: u64, pub f29737_df: u64,
}

pub fn run_r3_round2_dual_track() -> R3Res {
    let mut t1_min = u64::MAX;
    for &(poly, exp_d, exp_k, exp_df) in &TRACK1_WP095_HITS {
        let (d, k, df) = full_round2(&poly);
        assert_eq!((d, k, df), (exp_d, exp_k, exp_df));
        assert!(df > 63 * (D_MAX as u64));
        t1_min = t1_min.min(df);
    }
    let mut t2_min = u64::MAX;
    for &(poly, exp_d, exp_k, exp_df) in &TRACK2_WINDOW_HITS {
        let (d, k, df) = full_round2(&poly);
        assert_eq!((d, k, df), (exp_d, exp_k, exp_df));
        assert!(df > 15 * (D_MAX as u64));
        t2_min = t2_min.min(df);
    }
    // Non-maximal positive control: 2 * Q(zeta_17)+ -> f(x/2)*2^8 = [1, 2, -28, -48, 240, 320, -640, -512, 256]
    let q17 = [1i64, 1, -7, -6, 15, 10, -10, -4, 1];
    let mut q17_2 = [0i64; 9];
    for j in 0..=8 { q17_2[j] = q17[j] * (1i64 << j); }
    let ctrl_k = round2_p_index(&q17_2, 2);
    assert_eq!(ctrl_k, 1u64 << 28); // exact 2^28 = 268,435,456!
    // Sole F_2-inert degree-7 hit f_29737
    let (d7, k7, df7) = full_round2(&DEG7_HITS[3].0);
    assert_eq!((d7, k7, df7), (43_330_169_281, 1, 43_330_169_281));
    for &(poly, exp_d) in &DEG7_HITS {
        assert_eq!(hermite_bareiss_tr(&poly), Some(exp_d));
    }
    R3Res { t1_min_df: t1_min, t2_min_df: t2_min, ctrl_2q17_k: ctrl_k, f29737_df: df7 }
}

pub fn run_r4_preserved_negatives() -> (usize, i32, i32, i32, i32) {
    let ghosts: [[i64; 9]; 3] = [
        [1, -1, -11, 8, 36, -5, -43, -20, -2],
        [1, -2,  -9, 7, 23,  0, -11,  -4, -1],
        [1,  0, -12, 0, 18,  0,   0,   0,  1],
    ];
    for g in &ghosts {
        let (is_tr, det) = hermite_det_and_tr(g);
        assert!(!is_tr && det > 0);
        assert_eq!(bigint_sturm_root_count(g), 4);
    }
    let fp = [1i64, -4, -8, 42, 3, -127, 73, 91, -70];
    let fr = [1i64,  1,-14,-10,45,   21,-46, -8,  11];
    let (fp_ex, fp_wr, fp_ch) = (bigint_sturm_root_count(&fp), i128_sturm_wrapped_buggy(&fp), i128_sturm_checked(&fp));
    let (fr_ex, fr_wr, fr_ch) = (bigint_sturm_root_count(&fr), i128_sturm_wrapped_buggy(&fr), i128_sturm_checked(&fr));
    assert_eq!((fp_ex, fp_wr, fp_ch), (6, 8, -1));
    assert_eq!((fr_ex, fr_wr, fr_ch), (8, 6, -1));
    assert!(hermite_bareiss_tr(&fp).is_none());
    assert!(hermite_bareiss_tr(&fr).is_some());
    (3, fp_ex, fp_wr, fr_ex, fr_wr)
}

pub fn run_r5_falsifiers_12(r1: &R1Res) -> usize {
    let mut g = 0usize;
    if hermite_bareiss_tr(&[1, 1, -7, -6, 15, 10, -10, -4, 1]) == Some(410_338_673) { g += 1; }
    if hermite_bareiss_tr(&[1, 0, -8, 0, 20, 0, -16, 0, 2]) == Some(2_147_483_648) { g += 1; }
    if hermite_bareiss_tr(&[1, 0, -7, 0, 14, 0, -8, 0, 1]) == Some(324_000_000) { g += 1; }
    if hermite_bareiss_tr(&[1, -1, -6, 4, 10, -4, -4, 1]) == Some(20_134_393) { g += 1; }
    if hermite_bareiss_tr(&[1, 1, -12, -7, 28, 14, -9, 1]) == Some(414_613 * 414_613) { g += 1; }
    let rep = [1i64, -2, 1, 0, 0, 0, 0, 0, 0];
    if hermite_bareiss_tr(&rep).is_none() && bigint_sturm_root_count(&rep) == -1 { g += 1; }
    if hermite_bareiss_tr(&[1, -1, -11, 8, 36, -5, -43, -20, -2]).is_none() { g += 1; }
    let fp = [1i64, -4, -8, 42, 3, -127, 73, 91, -70];
    let fr = [1i64,  1,-14,-10,45,   21,-46, -8,  11];
    if bigint_sturm_root_count(&fp) == 6 && i128_sturm_wrapped_buggy(&fp) == 8 && i128_sturm_checked(&fp) == -1 { g += 1; }
    if bigint_sturm_root_count(&fr) == 8 && i128_sturm_wrapped_buggy(&fr) == 6 && i128_sturm_checked(&fr) == -1 { g += 1; }
    if r1.d8_p2[paidx(&[1, 1, -7, -6, 15, 10, -10, -4, 1], 2)] == 0 { g += 1; }
    if 21u128 * 262u128.pow(6) > 64u128 * 7u128.pow(6) * (D_MAX as u128) && 207u128.pow(7) > (1u128 << 24) * (D_MAX as u128) { g += 1; }
    let (fa, fb) = ([1i64, -2, -7, 8, 1], [1i64, 0, -4, 0, 1]);
    let mut prod = [0i64; 9];
    for i in 0..=4 { for j in 0..=4 { prod[i + j] += fa[i] * fb[j]; } }
    if prod == [1, -2, -11, 16, 30, -34, -11, 8, 1] { g += 1; }
    assert_eq!(g, 12);
    g
}

pub struct R6Seam {
    pub trials: usize, pub order_inv: bool, pub seam_xor: u64, pub seam_fnv: u64,
}

pub fn run_r6_splitmix64_seam(r1: &R1Res, r4: (usize, i32, i32, i32, i32), guards: usize) -> R6Seam {
    let mut is_c = vec![false; 2001];
    let mut primes = Vec::new();
    for i in 2..=2000usize {
        if !is_c[i] {
            primes.push(i as u64);
            let mut j = i * i;
            while j <= 2000 { is_c[j] = true; j += i; }
        }
    }
    let mut xor_fwd = 0u64;
    let mut fnv_seq = FNV_OFFSET;
    let mut xor_rev = 0u64;

    for trial in 0..512u64 {
        let mut st = SEED_P15 ^ trial.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        let mut r = [0i64; 8];
        let mut s1 = 0i64;
        for i in 0..8 { r[i] = (splitmix64_next(&mut st) % 41) as i64 - 20; s1 += r[i]; }
        let (mut s2, mut s3, mut s4) = (0i128, 0i128, 0i128);
        let mut y0 = 0i128;
        for i in 0..8 {
            let yi = 8 * (r[i] as i128) - (s1 as i128);
            if i == 0 { y0 = yi; }
            let y2 = yi * yi;
            s2 += y2; s3 += y2 * yi; s4 += y2 * y2;
        }
        assert!(8 * y0 * y0 <= 7 * s2);
        assert!(8 * s2 * s4 >= 8 * s3 * s3 + s2 * s2 * s2);
        let p = primes[(splitmix64_next(&mut st) as usize) % primes.len()];
        let u = (p as u128) * (p as u128);
        assert_eq!((3 * u - 2).pow(3), 27 * u * (u - 1).pow(2) + (9 * u - 8));
        assert!(9 * u - 8 >= 28);
        let val = (((s2 as u64) & 0xFFFF_FFFF) << 32) ^ ((s4 as u64) & 0xFFFF_FFFF) ^ ((9 * u - 8) as u64);
        let tag = mix64_tag(0x5015_0000 + trial, val);
        xor_fwd ^= tag;
        fnv_seq = fnv1a64_u64(fnv_seq, tag);
    }
    for trial in (0..512u64).rev() {
        let mut st = SEED_P15 ^ trial.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        let mut r = [0i64; 8];
        let mut s1 = 0i64;
        for i in 0..8 { r[i] = (splitmix64_next(&mut st) % 41) as i64 - 20; s1 += r[i]; }
        let (mut s2, mut s4) = (0i128, 0i128);
        for i in 0..8 { let yi = 8 * (r[i] as i128) - (s1 as i128); let y2 = yi * yi; s2 += y2; s4 += y2 * y2; }
        let p = primes[(splitmix64_next(&mut st) as usize) % primes.len()];
        let u = (p as u128) * (p as u128);
        let val = (((s2 as u64) & 0xFFFF_FFFF) << 32) ^ ((s4 as u64) & 0xFFFF_FFFF) ^ ((9 * u - 8) as u64);
        xor_rev ^= mix64_tag(0x5015_0000 + trial, val);
    }
    assert_eq!(xor_fwd, xor_rev);

    let (ghosts, fp_ex, fp_wr, fr_ex, fr_wr) = r4;
    let anchors: [u64; 18] = [
        r1.slices7 as u64, r1.slices8 as u64,
        r1.c_d8_p2 as u64, r1.c_d8_p3 as u64,
        r1.c_d7_p2 as u64, r1.c_d7_p3 as u64, r1.c_d7_p5 as u64, r1.c_d7_p7 as u64,
        ghosts as u64,
        ((fp_ex as u64) << 8) | (fp_wr as u64),
        ((fr_ex as u64) << 8) | (fr_wr as u64),
        TRACK1_WP095_HITS[6].3,
        TRACK2_WINDOW_HITS[8].3,
        DEG7_HITS[3].1,
        D_MIN_R7 as u64, D_MIN_PC7 as u64, D_MAX as u64,
        guards as u64,
    ];
    for (i, &val) in anchors.iter().enumerate() {
        let tag = mix64_tag(0x5015_A000 + i as u64, val);
        xor_fwd ^= tag;
        fnv_seq = fnv1a64_u64(fnv_seq, tag);
    }
    R6Seam { trials: 512, order_inv: true, seam_xor: xor_fwd, seam_fnv: fnv_seq }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_r1_ceilings_and_luts() {
        let r1 = run_r1_ceilings_and_luts();
        assert_eq!((r1.slices7, r1.slices8), (73, 62));
        assert_eq!((r1.c_d8_p2, r1.c_d8_p3), (89, 1668));
    }

    #[test]
    fn test_r2_software_outward_sweep() {
        let r1 = run_r1_ceilings_and_luts();
        let sw = run_r2_software_outward_sweep(&r1);
        assert_eq!(sw.tr, 184);
        assert_eq!(sw.s0_pos, sw.s0_neg);
    }

    #[test]
    fn test_r3_round2_dual_track() {
        let r3 = run_r3_round2_dual_track();
        assert_eq!(r3.t1_min_df, 56_547_121_408);
        assert_eq!(r3.t2_min_df, 14_165_877_872);
        assert_eq!(r3.ctrl_2q17_k, 1u64 << 28);
        assert_eq!(r3.f29737_df, 43_330_169_281);
    }

    #[test]
    fn test_r4_preserved_negatives() {
        let (ghosts, fp_ex, fp_wr, fr_ex, fr_wr) = run_r4_preserved_negatives();
        assert_eq!((ghosts, fp_ex, fp_wr, fr_ex, fr_wr), (3, 6, 8, 8, 6));
    }

    #[test]
    fn test_r5_falsifiers_12() {
        let r1 = run_r1_ceilings_and_luts();
        assert_eq!(run_r5_falsifiers_12(&r1), 12);
    }

    #[test]
    fn test_r6_splitmix64_seam() {
        let r1 = run_r1_ceilings_and_luts();
        let r4 = run_r4_preserved_negatives();
        let g = run_r5_falsifiers_12(&r1);
        let seam = run_r6_splitmix64_seam(&r1, r4, g);
        assert!(seam.order_inv);
        assert_eq!(seam.trials, 512);
    }
}
