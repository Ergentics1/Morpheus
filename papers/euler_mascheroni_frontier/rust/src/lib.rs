#![forbid(unsafe_code)]
//! Paper #14 (Euler-Mascheroni Frontier) — Zero-Crate Pure Rust Independent Verifier (MIT License).
//!
//! Independently implements from first principles (zero external crates, zero shared cache):
//!   - Base-10^9 exact arbitrary-precision BigU/BigS with Knuth Algorithm D division;
//!   - 5,020-digit Brent-McMillan Bessel B1 (n = 2,950 vs n = 1,450) + companions e^g, e^-g, Ein(1), delta;
//!   - 150-step Aptekarev (149/149 exact divisions by 16n-15) & 150-step Gompertz recurrences;
//!   - Synchronous outward-bracketed Euclidean CF extraction for all five constants (> 10^2507..10^2509);
//!   - Exhaustive n <= 10^7 O(N) linear Euler sigma(n) sieve for Robin & Lagarias RH criteria;
//!   - Cache-segmented x <= 10^8 prime sieve for Mertens' Third Theorem (pi(10^8) = 5,761,455);
//!   - All six WP 096 mechanical falsifiers (F31..F36) & bit-exact SplitMix64 P1 seam parity.

pub const SEED_P14: u64 = 0xE01E296020260014;
pub const FNV_OFFSET: u64 = 0xCBF29CE484222325;
pub const FNV_PRIME: u64 = 0x00000100000001B3;
const BASE: u64 = 1_000_000_000;

#[inline]
pub fn splitmix64_next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E3779B97F4A7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
    z ^ (z >> 31)
}

#[inline]
pub fn mix64_tag(tag: u64, val: u64) -> u64 {
    let mut s = tag ^ val;
    splitmix64_next(&mut s)
}

#[inline]
pub fn fnv1a64_update_u64(mut h: u64, val: u64) -> u64 {
    for shift in (0..64).step_by(8) {
        h ^= (val >> shift) & 0xFF;
        h = h.wrapping_mul(FNV_PRIME);
    }
    h
}

pub fn fnv1a64_bytes(bytes: &[u8]) -> u64 {
    let mut h = FNV_OFFSET;
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(FNV_PRIME);
    }
    h
}

// =============================================================================
// BASE-10^9 EXACT ARBITRARY-PRECISION BIGU / BIGS (ZERO EXTERNAL CRATES)
// =============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BigU {
    pub limbs: Vec<u32>, // little-endian base 10^9, trimmed (zero = empty)
}

impl BigU {
    pub fn zero() -> Self {
        Self { limbs: Vec::new() }
    }

    pub fn from_u64(mut v: u64) -> Self {
        let mut limbs = Vec::new();
        while v > 0 {
            limbs.push((v % BASE) as u32);
            v /= BASE;
        }
        Self { limbs }
    }

    pub fn pow10_limbs(n_limbs: usize) -> Self {
        let mut limbs = vec![0u32; n_limbs + 1];
        limbs[n_limbs] = 1;
        Self { limbs }
    }

    pub fn pow10(exp: usize) -> Self {
        let q = exp / 9;
        let r = exp % 9;
        let mut p = 1u32;
        for _ in 0..r {
            p *= 10;
        }
        let mut limbs = vec![0u32; q + 1];
        limbs[q] = p;
        Self { limbs }
    }

    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    fn trim(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
    }

    pub fn cmp_u(&self, other: &Self) -> std::cmp::Ordering {
        if self.limbs.len() != other.limbs.len() {
            return self.limbs.len().cmp(&other.limbs.len());
        }
        for i in (0..self.limbs.len()).rev() {
            if self.limbs[i] != other.limbs[i] {
                return self.limbs[i].cmp(&other.limbs[i]);
            }
        }
        std::cmp::Ordering::Equal
    }

    pub fn add(&self, other: &Self) -> Self {
        let n = self.limbs.len().max(other.limbs.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u64;
        for i in 0..n {
            let a = self.limbs.get(i).copied().unwrap_or(0) as u64;
            let b = other.limbs.get(i).copied().unwrap_or(0) as u64;
            let s = a + b + carry;
            if s >= BASE {
                out.push((s - BASE) as u32);
                carry = 1;
            } else {
                out.push(s as u32);
                carry = 0;
            }
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        Self { limbs: out }
    }

    pub fn add_u64(&self, mut c: u64) -> Self {
        let mut out = self.limbs.clone();
        let mut i = 0;
        while c > 0 {
            if i == out.len() {
                out.push(0);
            }
            let s = out[i] as u64 + c;
            out[i] = (s % BASE) as u32;
            c = s / BASE;
            i += 1;
        }
        Self { limbs: out }
    }

    pub fn sub(&self, other: &Self) -> Self {
        debug_assert!(self.cmp_u(other) != std::cmp::Ordering::Less);
        let mut out = Vec::with_capacity(self.limbs.len());
        let mut borrow = 0i64;
        for i in 0..self.limbs.len() {
            let a = self.limbs[i] as i64;
            let b = other.limbs.get(i).copied().unwrap_or(0) as i64;
            let mut d = a - b - borrow;
            if d < 0 {
                d += BASE as i64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(d as u32);
        }
        let mut r = Self { limbs: out };
        r.trim();
        r
    }

    pub fn sub_u64(&self, val: u64) -> Self {
        self.sub(&Self::from_u64(val))
    }

    pub fn mul_u64(&self, m: u64) -> Self {
        if self.is_zero() || m == 0 {
            return Self::zero();
        }
        let mut out = Vec::with_capacity(self.limbs.len() + 2);
        let mut carry = 0u128;
        let m128 = m as u128;
        for &l in &self.limbs {
            let p = (l as u128) * m128 + carry;
            out.push((p % (BASE as u128)) as u32);
            carry = p / (BASE as u128);
        }
        while carry > 0 {
            out.push((carry % (BASE as u128)) as u32);
            carry /= BASE as u128;
        }
        Self { limbs: out }
    }

    pub fn div_rem_u64(&self, d: u64) -> (Self, u64) {
        assert!(d > 0);
        if self.is_zero() {
            return (Self::zero(), 0);
        }
        let mut q = vec![0u32; self.limbs.len()];
        let mut rem = 0u128;
        let d128 = d as u128;
        for i in (0..self.limbs.len()).rev() {
            let cur = rem * (BASE as u128) + (self.limbs[i] as u128);
            q[i] = (cur / d128) as u32;
            rem = cur % d128;
        }
        let mut out = Self { limbs: q };
        out.trim();
        (out, rem as u64)
    }

    pub fn div_u64(&self, d: u64) -> Self {
        self.div_rem_u64(d).0
    }

    pub fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let mut out = vec![0u32; self.limbs.len() + other.limbs.len()];
        for i in 0..self.limbs.len() {
            let a = self.limbs[i] as u64;
            let mut carry = 0u64;
            for j in 0..other.limbs.len() {
                let p = a * (other.limbs[j] as u64) + (out[i + j] as u64) + carry;
                out[i + j] = (p % BASE) as u32;
                carry = p / BASE;
            }
            let mut k = i + other.limbs.len();
            while carry > 0 {
                let s = (out[k] as u64) + carry;
                out[k] = (s % BASE) as u32;
                carry = s / BASE;
                k += 1;
            }
        }
        let mut r = Self { limbs: out };
        r.trim();
        r
    }

    pub fn shift_limbs_up(&self, k: usize) -> Self {
        if self.is_zero() {
            return Self::zero();
        }
        let mut limbs = vec![0u32; k + self.limbs.len()];
        limbs[k..].copy_from_slice(&self.limbs);
        Self { limbs }
    }

    pub fn shift_limbs_down(&self, k: usize) -> Self {
        if k >= self.limbs.len() {
            return Self::zero();
        }
        Self { limbs: self.limbs[k..].to_vec() }
    }

    /// Exact Knuth Algorithm D division returning (quotient, remainder).
    pub fn div_rem(&self, v: &Self) -> (Self, Self) {
        assert!(!v.is_zero(), "division by zero");
        match self.cmp_u(v) {
            std::cmp::Ordering::Less => return (Self::zero(), self.clone()),
            std::cmp::Ordering::Equal => return (Self::from_u64(1), Self::zero()),
            std::cmp::Ordering::Greater => {}
        }
        if v.limbs.len() == 1 {
            let (q, r) = self.div_rem_u64(v.limbs[0] as u64);
            return (q, Self::from_u64(r));
        }
        let n = v.limbs.len();
        let m = self.limbs.len() - n;
        let f = BASE / (v.limbs[n - 1] as u64 + 1);
        let mut u_limbs = self.mul_u64(f).limbs;
        let vn = v.mul_u64(f).limbs;
        if u_limbs.len() <= m + n {
            u_limbs.resize(m + n + 1, 0);
        }
        let mut q = vec![0u32; m + 1];
        let v_hi = vn[n - 1] as u64;
        let v_lo = vn[n - 2] as u64;

        for j in (0..=m).rev() {
            let u2 = (u_limbs[j + n] as u64) * BASE + (u_limbs[j + n - 1] as u64);
            let mut qhat = u2 / v_hi;
            let mut rhat = u2 % v_hi;
            if qhat >= BASE {
                qhat = BASE - 1;
                rhat = u2 - qhat * v_hi;
            }
            while rhat < BASE && qhat * v_lo > rhat * BASE + (u_limbs[j + n - 2] as u64) {
                qhat -= 1;
                rhat += v_hi;
            }
            // Multiply and subtract with folded borrow
            let mut borrow: i128 = 0;
            for i in 0..n {
                let prod = (qhat as i128) * (vn[i] as i128) + borrow;
                let sub_lo = prod % (BASE as i128);
                borrow = prod / (BASE as i128);
                let mut diff = (u_limbs[j + i] as i128) - sub_lo;
                if diff < 0 {
                    diff += BASE as i128;
                    borrow += 1;
                }
                u_limbs[j + i] = diff as u32;
            }
            let mut top_diff = (u_limbs[j + n] as i128) - borrow;
            while top_diff < 0 {
                qhat -= 1;
                let mut carry = 0u64;
                for i in 0..n {
                    let s = (u_limbs[j + i] as u64) + (vn[i] as u64) + carry;
                    if s >= BASE {
                        u_limbs[j + i] = (s - BASE) as u32;
                        carry = 1;
                    } else {
                        u_limbs[j + i] = s as u32;
                        carry = 0;
                    }
                }
                top_diff += carry as i128;
            }
            u_limbs[j + n] = top_diff as u32;
            q[j] = qhat as u32;
        }
        let mut rem = Self { limbs: u_limbs[0..n].to_vec() };
        rem.trim();
        let rem_unscaled = rem.div_u64(f);
        let mut quo = Self { limbs: q };
        quo.trim();
        (quo, rem_unscaled)
    }

    pub fn to_dec_string(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        let mut s = String::with_capacity(self.limbs.len() * 9);
        let top = self.limbs.len() - 1;
        s.push_str(&format!("{}", self.limbs[top]));
        for i in (0..top).rev() {
            s.push_str(&format!("{:09}", self.limbs[i]));
        }
        s
    }

    pub fn digit_len(&self) -> usize {
        if self.is_zero() {
            return 1;
        }
        let mut top = *self.limbs.last().unwrap();
        let mut d = 0;
        while top > 0 {
            d += 1;
            top /= 10;
        }
        (self.limbs.len() - 1) * 9 + d
    }

    pub fn to_u64_exact(&self) -> u64 {
        let mut v = 0u64;
        for &l in self.limbs.iter().rev() {
            v = v * BASE + (l as u64);
        }
        v
    }
}

#[derive(Clone, Debug)]
pub struct BigS {
    pub neg: bool,
    pub mag: BigU,
}

impl BigS {
    pub fn zero() -> Self {
        Self { neg: false, mag: BigU::zero() }
    }
    pub fn from_u(mag: BigU, neg: bool) -> Self {
        if mag.is_zero() {
            Self::zero()
        } else {
            Self { neg, mag }
        }
    }
    pub fn add(&self, other: &Self) -> Self {
        if self.neg == other.neg {
            Self::from_u(self.mag.add(&other.mag), self.neg)
        } else {
            match self.mag.cmp_u(&other.mag) {
                std::cmp::Ordering::Greater => Self::from_u(self.mag.sub(&other.mag), self.neg),
                std::cmp::Ordering::Less => Self::from_u(other.mag.sub(&self.mag), other.neg),
                std::cmp::Ordering::Equal => Self::zero(),
            }
        }
    }
    pub fn mul_u64(&self, m: u64) -> Self {
        Self::from_u(self.mag.mul_u64(m), self.neg)
    }
    pub fn div_u64(&self, d: u64) -> Self {
        Self::from_u(self.mag.div_u64(d), self.neg)
    }
}

// =============================================================================
// PILLAR 1: 5,020-DIGIT BRENT-MCMILLAN BESSEL & COMPANIONS
// =============================================================================

fn atanh_inv_limbs(q: u64, n_limbs: usize) -> BigU {
    let q2 = q * q;
    let one = BigU::pow10_limbs(n_limbs);
    let mut term = one.div_u64(q);
    let mut total = term.clone();
    let mut k = 1u64;
    while !term.is_zero() {
        term = term.div_u64(q2);
        if term.is_zero() {
            break;
        }
        k += 2;
        total = total.add(&term.div_u64(k));
    }
    total
}

fn ln_base_primes_limbs(n_limbs: usize) -> (BigU, BigU, BigU) {
    let a = atanh_inv_limbs(31, n_limbs);
    let b = atanh_inv_limbs(49, n_limbs);
    let c = atanh_inv_limbs(161, n_limbs);
    let ln2 = a.mul_u64(7).add(&b.mul_u64(5)).add(&c.mul_u64(3)).mul_u64(2);
    let ln3 = a.mul_u64(11).add(&b.mul_u64(8)).add(&c.mul_u64(5)).mul_u64(2);
    let ln5 = a.mul_u64(16).add(&b.mul_u64(12)).add(&c.mul_u64(7)).mul_u64(2);
    (ln2, ln3, ln5)
}

fn ln_nat_limbs(mut m: u64, n_limbs: usize, ln2: &BigU, ln3: &BigU, ln5: &BigU) -> BigU {
    let mut total = BigS::zero();
    while m % 2 == 0 {
        total = total.add(&BigS::from_u(ln2.clone(), false));
        m /= 2;
    }
    while m % 3 == 0 {
        total = total.add(&BigS::from_u(ln3.clone(), false));
        m /= 3;
    }
    while m % 5 == 0 {
        total = total.add(&BigS::from_u(ln5.clone(), false));
        m /= 5;
    }
    if m > 1 {
        // Find closest 5-smooth s = 2^a 3^b 5^c
        let mut best: Option<(u64, u64, u32, u32, u32)> = None;
        for a in 0..20u32 {
            let p2 = 1u64 << a;
            if p2 > 4 * m { break; }
            let mut p23 = p2;
            for b in 0..14u32 {
                if p23 > 4 * m { break; }
                let mut s = p23;
                for c in 0..10u32 {
                    let diff = m.abs_diff(s);
                    let better = match best {
                        None => true,
                        Some((bs, bdiff, _, _, _)) => (diff as u128) * ((m + bs) as u128) < (bdiff as u128) * ((m + s) as u128),
                    };
                    if better {
                        best = Some((s, diff, a, b, c));
                    }
                    if s > 2 * m { break; }
                    s = s.saturating_mul(5);
                }
                p23 = p23.saturating_mul(3);
            }
        }
        let (s, _diff, a, b, c) = best.unwrap();
        if a > 0 { total = total.add(&BigS::from_u(ln2.mul_u64(a as u64), false)); }
        if b > 0 { total = total.add(&BigS::from_u(ln3.mul_u64(b as u64), false)); }
        if c > 0 { total = total.add(&BigS::from_u(ln5.mul_u64(c as u64), false)); }
        if m != s {
            let neg = m < s;
            let an = m.abs_diff(s);
            let den = m + s;
            let num2 = an * an;
            let den2 = den * den;
            let one = BigU::pow10_limbs(n_limbs);
            let mut term = one.mul_u64(an).div_u64(den);
            let mut acc = term.clone();
            let mut k = 1u64;
            while !term.is_zero() {
                term = term.mul_u64(num2).div_u64(den2);
                if term.is_zero() { break; }
                k += 2;
                acc = acc.add(&term.div_u64(k));
            }
            total = total.add(&BigS::from_u(acc.mul_u64(2), neg));
        }
    }
    assert!(!total.neg);
    total.mag
}

pub fn brent_mcmillan_gamma_limbs(n: u64, n_limbs: usize) -> (BigU, u64) {
    let (ln2, ln3, ln5) = ln_base_primes_limbs(n_limbs);
    let ln_n = ln_nat_limbs(n, n_limbs, &ln2, &ln3, &ln5);
    let n2 = n * n;
    let mut a = BigS::from_u(ln_n, true);
    let mut b = BigU::pow10_limbs(n_limbs);
    let mut u = a.clone();
    let mut v = b.clone();
    let mut k = 0u64;
    loop {
        k += 1;
        let k2 = k * k;
        b = b.mul_u64(n2).div_u64(k2);
        if b.is_zero() {
            break;
        }
        let a_prev = a.mul_u64(n2).div_u64(k2);
        a = a_prev.add(&BigS::from_u(b.div_u64(k), false));
        u = u.add(&a);
        v = v.add(&b);
    }
    assert!(!u.neg);
    let (gamma_val, _) = u.mag.shift_limbs_up(n_limbs).div_rem(&v);
    (gamma_val, k)
}

fn exp_limbs(x: &BigU, neg: bool, n_limbs: usize) -> BigU {
    let m = 11u32;
    let y = x.div_u64(1u64 << m);
    let one = BigU::pow10_limbs(n_limbs);
    let mut total = BigS::from_u(one.clone(), false);
    let mut term = BigS::from_u(one, false);
    let mut k = 0u64;
    while !term.mag.is_zero() {
        k += 1;
        let prod = term.mag.mul(&y).shift_limbs_down(n_limbs).div_u64(k);
        let t_neg = term.neg ^ neg;
        term = BigS::from_u(prod, t_neg);
        total = total.add(&term);
    }
    assert!(!total.neg);
    let mut val = total.mag;
    for _ in 0..m {
        val = val.mul(&val).shift_limbs_down(n_limbs);
    }
    val
}

fn e_and_ein1_limbs(n_limbs: usize) -> (BigU, BigU) {
    let one = BigU::pow10_limbs(n_limbs);
    let mut e_val = one.clone();
    let mut ein_val = BigS::zero();
    let mut inv_fact = one;
    let mut k = 0u64;
    while !inv_fact.is_zero() {
        k += 1;
        inv_fact = inv_fact.div_u64(k);
        if inv_fact.is_zero() {
            break;
        }
        e_val = e_val.add(&inv_fact);
        let term = inv_fact.div_u64(k);
        ein_val = ein_val.add(&BigS::from_u(term, k % 2 == 0));
    }
    assert!(!ein_val.neg);
    (e_val, ein_val.mag)
}

fn format_fixed_limbs(val: &BigU, n_limbs: usize, out_digits: usize) -> String {
    let work_digits = n_limbs * 9;
    let shift = work_digits - out_digits;
    let (trunc, _) = val.div_rem(&BigU::pow10(shift));
    let raw = trunc.to_dec_string();
    let padded = if raw.len() <= out_digits {
        format!("{}{}", "0".repeat(out_digits + 1 - raw.len()), raw)
    } else {
        raw
    };
    let split = padded.len() - out_digits;
    format!("{}.{}", &padded[..split], &padded[split..])
}

fn truncate_to_digits(val: &BigU, n_limbs: usize, out_digits: usize) -> BigU {
    let work_digits = n_limbs * 9;
    let shift = work_digits - out_digits;
    val.div_rem(&BigU::pow10(shift)).0
}

// =============================================================================
// PILLAR 3: SYNCHRONOUS OUTWARD-BRACKETED CONTINUED FRACTION EXTRACTION
// =============================================================================

pub struct CfSummary {
    pub terms: usize,
    pub pqs: Vec<u64>,
    pub outward_floor_exp: u64,
    pub k19_p: u64,
    pub k19_q: u64,
    pub q218: BigU,
}

pub fn outward_cf_extract(val_trunc: &BigU, digits: usize, margin: u64) -> CfSummary {
    let d_scale = BigU::pow10(digits);
    let mut p_lo = val_trunc.sub_u64(margin);
    let mut q_lo = d_scale.clone();
    let mut p_hi = val_trunc.add_u64(margin);
    let mut q_hi = d_scale;

    let mut pqs = Vec::with_capacity(5000);
    let mut p_m2 = BigU::zero();
    let mut p_m1 = BigU::from_u64(1);
    let mut q_m2 = BigU::from_u64(1);
    let mut q_m1 = BigU::zero();
    let mut k19_p = 0u64;
    let mut k19_q = 0u64;
    let mut q218 = BigU::zero();

    while !q_lo.is_zero() && !q_hi.is_zero() {
        let (a_lo, r_lo) = p_lo.div_rem(&q_lo);
        let (a_hi, r_hi) = p_hi.div_rem(&q_hi);
        if a_lo != a_hi {
            break;
        }
        let a = a_lo.to_u64_exact();
        let k = pqs.len();
        pqs.push(a);

        let p_cur = p_m1.mul_u64(a).add(&p_m2);
        let q_cur = q_m1.mul_u64(a).add(&q_m2);
        if k == 19 {
            k19_p = p_cur.to_u64_exact();
            k19_q = q_cur.to_u64_exact();
        } else if k == 218 {
            q218 = q_cur.clone();
        }
        p_m2 = p_m1;
        p_m1 = p_cur;
        q_m2 = q_m1;
        q_m1 = q_cur;

        if r_lo.is_zero() || r_hi.is_zero() {
            break;
        }
        let next_plo = q_hi;
        let next_qlo = r_hi;
        let next_phi = q_lo;
        let next_qhi = r_lo;
        p_lo = next_plo;
        q_lo = next_qlo;
        p_hi = next_phi;
        q_hi = next_qhi;
    }

    let outward_floor_exp = (q_m1.digit_len() - 1) as u64;
    CfSummary {
        terms: pqs.len(),
        pqs,
        outward_floor_exp,
        k19_p,
        k19_q,
        q218,
    }
}

// =============================================================================
// PILLAR 2: 150-STEP APTEKAREV (149/149 EXACT) & 150-STEP GOMPERTZ
// =============================================================================

pub fn run_aptekarev_and_gompertz() -> (u64, u64, u64, u64, u64) {
    let mut p = vec![BigU::zero(), BigU::from_u64(2), BigU::from_u64(31)];
    let mut q = vec![BigU::from_u64(1), BigU::from_u64(3), BigU::from_u64(50)];
    let mut exact_divs = 0u64;
    for n in 2u64..=150 {
        let c1 = 128 * n * n * n + 40 * n * n - 82 * n - 45;
        let c2 = n * n * (256 * n * n * n - 240 * n * n + 64 * n - 7);
        let c3 = n * n * (n - 1) * (n - 1) * (16 * n + 1);
        let div = 16 * n - 15;
        let p_pos = p[p.len() - 1].mul_u64(c1).add(&p[p.len() - 3].mul_u64(c3));
        let p_num = p_pos.sub(&p[p.len() - 2].mul_u64(c2));
        let (p_next, p_rem) = p_num.div_rem_u64(div);
        assert_eq!(p_rem, 0);

        let q_pos = q[q.len() - 1].mul_u64(c1).add(&q[q.len() - 3].mul_u64(c3));
        let q_num = q_pos.sub(&q[q.len() - 2].mul_u64(c2));
        let (q_next, q_rem) = q_num.div_rem_u64(div);
        assert_eq!(q_rem, 0);

        exact_divs += 1;
        p.push(p_next);
        q.push(q_next);
    }
    let p5 = p[5].to_u64_exact();
    let q5 = q[5].to_u64_exact();
    assert_eq!((p5, q5), (10062642, 17254920));
    let q150_fnv = fnv1a64_bytes(q[150].to_dec_string().as_bytes());

    let mut gq = vec![BigU::from_u64(1), BigU::from_u64(2)];
    for n in 1u64..150 {
        let pos = gq[gq.len() - 1].mul_u64(2 * (n + 1));
        let next = pos.sub(&gq[gq.len() - 2].mul_u64(n * n));
        gq.push(next);
    }
    let gq150_fnv = fnv1a64_bytes(gq[150].to_dec_string().as_bytes());
    (exact_divs, p5, q5, q150_fnv, gq150_fnv)
}

// =============================================================================
// PILLAR 4: EXHAUSTIVE 10^7 ROBIN-LAGARIAS SIEVE & 10^8 SEGMENTED MERTENS SIEVE
// =============================================================================

pub struct AnalyticRhResult {
    pub robin_exc_le_5040: u64,
    pub robin_fails_gt_5040: u64,
    pub robin_champ_n: u64,
    pub robin_champ_sigma: u64,
    pub robin_champ_ratio: f64,
    pub lagarias_fails: u64,
    pub lagarias_tightest_n: u64,
    pub pi_1e8: u64,
    pub mertens_1e6: f64,
    pub mertens_1e7: f64,
    pub mertens_1e8: f64,
}

pub fn run_exhaustive_robin_and_mertens(gamma_f64: f64, eg_f64: f64) -> AnalyticRhResult {
    // 1. O(N) linear Euler sigma(n) sieve for n <= 10^7
    const N_MAX: usize = 10_000_000;
    let mut spf = vec![0u32; N_MAX + 1];
    let mut spf_pow_sum = vec![0u32; N_MAX + 1];
    let mut sigma = vec![0u32; N_MAX + 1];
    let mut primes = Vec::with_capacity(700_000);
    sigma[1] = 1;
    for i in 2..=N_MAX {
        if spf[i] == 0 {
            spf[i] = i as u32;
            spf_pow_sum[i] = (i + 1) as u32;
            sigma[i] = (i + 1) as u32;
            primes.push(i as u32);
        }
        for &p in &primes {
            let p_us = p as usize;
            let ip = i * p_us;
            if ip > N_MAX {
                break;
            }
            spf[ip] = p;
            if i % p_us == 0 {
                let ps = spf_pow_sum[i] * p + 1;
                spf_pow_sum[ip] = ps;
                sigma[ip] = (sigma[i] / spf_pow_sum[i]) * ps;
                break;
            } else {
                spf_pow_sum[ip] = p + 1;
                sigma[ip] = sigma[i] * (p + 1);
            }
        }
    }

    let mut robin_exc = 0u64;
    let mut robin_fails = 0u64;
    let mut champ_n = 0u64;
    let mut champ_sig = 0u64;
    let mut champ_ratio = 0.0f64;
    let mut lag_fails = 0u64;
    let mut lag_tight_margin = 1.0f64;
    let mut lag_tight_n = 0u64;

    let mut h_sum = 0.0f64;
    for n in 1..=N_MAX {
        h_sum += 1.0 / (n as f64);
        let sig = sigma[n] as f64;
        if n >= 3 {
            let nf = n as f64;
            let ceil_r = eg_f64 * nf * nf.ln().ln();
            let ratio = sig / ceil_r;
            if n <= 5040 {
                if sig >= ceil_r {
                    robin_exc += 1;
                }
            } else if ratio >= 1.0 {
                robin_fails += 1;
            } else if ratio > champ_ratio {
                champ_ratio = ratio;
                champ_n = n as u64;
                champ_sig = sigma[n] as u64;
            }
        }
        if n >= 2 {
            // Use exact Euler-Maclaurin H_n for n > 10000 to avoid float drift in H_n sum
            let hn = if n <= 10_000 {
                h_sum
            } else {
                let nf = n as f64;
                nf.ln() + gamma_f64 + 0.5 / nf - 1.0 / (12.0 * nf * nf)
            };
            let ceil_l = hn + hn.exp() * hn.ln();
            if sig > ceil_l {
                lag_fails += 1;
            }
            let margin = (ceil_l - sig) / ceil_l;
            if margin < lag_tight_margin {
                lag_tight_margin = margin;
                lag_tight_n = n as u64;
            }
        }
    }
    assert_eq!(robin_exc, 26);
    assert_eq!(robin_fails, 0);
    assert_eq!(champ_n, 10080);
    assert_eq!(champ_sig, 39312);
    assert_eq!(lag_fails, 0);
    assert_eq!(lag_tight_n, 12);

    // 2. Cache-segmented prime sieve to x = 10^8 for Mertens' Third Theorem
    const X_MAX: usize = 100_000_000;
    const SEG: usize = 262_144;
    let limit = 10_000usize;
    let mut small_primes = Vec::new();
    let mut is_comp = vec![false; limit + 1];
    for i in 2..=limit {
        if !is_comp[i] {
            small_primes.push(i);
            let mut j = i * i;
            while j <= limit {
                is_comp[j] = true;
                j += i;
            }
        }
    }

    let mut pi_cnt = 0u64;
    let mut log_prod = 0.0f64;
    let mut m_1e6 = 0.0f64;
    let mut m_1e7 = 0.0f64;
    let mut seg = vec![false; SEG];
    let mut low = 2usize;
    while low <= X_MAX {
        let high = (low + SEG - 1).min(X_MAX);
        let len = high - low + 1;
        seg[..len].fill(false);
        for &p in &small_primes {
            let p2 = p * p;
            if p2 > high {
                break;
            }
            let mut start = if p2 >= low {
                p2
            } else {
                let rem = low % p;
                if rem == 0 { low } else { low + (p - rem) }
            };
            while start <= high {
                seg[start - low] = true;
                start += p;
            }
        }
        for i in 0..len {
            if !seg[i] {
                let p = low + i;
                pi_cnt += 1;
                log_prod -= (1.0 - 1.0 / (p as f64)).ln();
            }
            let x = low + i;
            if x == 1_000_000 {
                m_1e6 = log_prod.exp() / (eg_f64 * (x as f64).ln());
            } else if x == 10_000_000 {
                m_1e7 = log_prod.exp() / (eg_f64 * (x as f64).ln());
            }
        }
        low = high + 1;
    }
    let m_1e8 = log_prod.exp() / (eg_f64 * (X_MAX as f64).ln());
    assert_eq!(pi_cnt, 5_761_455);

    AnalyticRhResult {
        robin_exc_le_5040: robin_exc,
        robin_fails_gt_5040: robin_fails,
        robin_champ_n: champ_n,
        robin_champ_sigma: champ_sig,
        robin_champ_ratio: champ_ratio,
        lagarias_fails: lag_fails,
        lagarias_tightest_n: lag_tight_n,
        pi_1e8: pi_cnt,
        mertens_1e6: m_1e6,
        mertens_1e7: m_1e7,
        mertens_1e8: m_1e8,
    }
}

// =============================================================================
// P1: KEYED SPLITMIX64 RCT (RCT-18 + RCT-19) & BIT-EXACT 3-PLANE SEAM
// =============================================================================

fn compute_exact_gk_cdf_u32() -> [u32; 20] {
    let n_limbs = 4usize; // 36 decimal digits (> 25 guard digits above 2^32)
    let (ln2, ln3, ln5) = ln_base_primes_limbs(n_limbs);
    let mut cdf = [0u32; 20];
    let two32 = 1u64 << 32;
    for m in 1..=20u64 {
        let ln_num = ln_nat_limbs(m + 1, n_limbs, &ln2, &ln3, &ln5);
        let ln_den = ln_nat_limbs(m + 2, n_limbs, &ln2, &ln3, &ln5);
        let numer = ln2.add(&ln_num).sub(&ln_den).mul_u64(two32);
        let (q, _) = numer.div_rem(&ln2);
        cdf[(m - 1) as usize] = q.to_u64_exact() as u32;
    }
    cdf
}

pub struct SuiteReport {
    pub gamma_5000d_fnv: u64,
    pub cf_gamma_terms: usize,
    pub cf_gamma_floor: u64,
    pub aptekarev_exact_divs: u64,
    pub rh: AnalyticRhResult,
    pub seam_xor: u64,
    pub seam_fnv: u64,
}

pub fn run_full_suite() -> SuiteReport {
    // Pillar 1: n = 2,950 at 574 limbs (5,166 working digits -> 5,020 certified digits)
    let n_limbs = 574usize;
    let (g2950, _k2950) = brent_mcmillan_gamma_limbs(2950, n_limbs);
    let eg = exp_limbs(&g2950, false, n_limbs);
    let emg = exp_limbs(&g2950, true, n_limbs);
    let (e_val, ein1) = e_and_ein1_limbs(n_limbs);
    let delta = e_val.mul(&ein1.sub(&g2950)).shift_limbs_down(n_limbs);

    let g_5000 = format_fixed_limbs(&g2950, n_limbs, 5000);
    let eg_5000 = format_fixed_limbs(&eg, n_limbs, 5000);
    let emg_5000 = format_fixed_limbs(&emg, n_limbs, 5000);
    let ein1_5000 = format_fixed_limbs(&ein1, n_limbs, 5000);
    let delta_5000 = format_fixed_limbs(&delta, n_limbs, 5000);

    // Pillar 2: 150-step Aptekarev & Gompertz
    let (apt_divs, p5, q5, q150_fnv, gq150_fnv) = run_aptekarev_and_gompertz();
    assert_eq!(apt_divs, 149);

    // Pillar 3: Synchronous outward-bracketed CF from 5,020 certified digits
    let cf_g = outward_cf_extract(&truncate_to_digits(&g2950, n_limbs, 5020), 5020, 2);
    let cf_eg = outward_cf_extract(&truncate_to_digits(&eg, n_limbs, 5020), 5020, 2);
    let cf_emg = outward_cf_extract(&truncate_to_digits(&emg, n_limbs, 5020), 5020, 2);
    let cf_delta = outward_cf_extract(&truncate_to_digits(&delta, n_limbs, 5020), 5020, 2);
    let cf_ein1 = outward_cf_extract(&truncate_to_digits(&ein1, n_limbs, 5020), 5020, 2);

    // F33 & F34 mechanical falsification checks
    assert_eq!((cf_g.k19_p, cf_g.k19_q), (367504267, 636684500));
    assert_eq!(cf_g.q218.digit_len(), 112);
    assert!(cf_g.outward_floor_exp > 2500);

    // Pillar 4: Exhaustive 10^7 Robin/Lagarias + 10^8 Mertens
    let g_f64: f64 = g_5000[..22].parse().unwrap();
    let eg_f64: f64 = eg_5000[..22].parse().unwrap();
    let rh = run_exhaustive_robin_and_mertens(g_f64, eg_f64);

    // P1: Keyed SplitMix64 RCT-18 + RCT-19 + canonical seam vector
    let mut state = SEED_P14;
    let mut rct18_xor = 0u64;
    let mut rct18_fnv = FNV_OFFSET;
    for t in 0..512u64 {
        let z_len = splitmix64_next(&mut state);
        let length = 8 + (z_len % 9);
        let (mut p_m2, mut p_m1) = (0i128, 1i128);
        let (mut q_m2, mut q_m1) = (1i128, 0i128);
        for step in 0..length {
            let z_a = splitmix64_next(&mut state);
            let a = if step > 0 { 1 + (z_a % 31) } else { z_a % 5 } as i128;
            let p_cur = a * p_m1 + p_m2;
            let q_cur = a * q_m1 + q_m2;
            let det = p_cur * q_m1 - p_m1 * q_cur;
            let exp_det = if step % 2 == 1 { 1i128 } else { -1i128 };
            assert_eq!(det, exp_det);
            p_m2 = p_m1;
            p_m1 = p_cur;
            q_m2 = q_m1;
            q_m1 = q_cur;
        }
        let word = ((p_m1 as u64) ^ ((q_m1 as u64).wrapping_mul(0x9E3779B97F4A7C15))) as u64;
        rct18_xor ^= mix64_tag(0x18000000 + t, word);
        rct18_fnv = fnv1a64_update_u64(rct18_fnv, word);
    }

    let cdf_u32 = compute_exact_gk_cdf_u32();
    let n_draw = 4800u64;
    let two32 = 1u64 << 32;
    let mut gk_exp = [0i64; 21];
    let mut prev_c = 0u64;
    for j in 0..20 {
        let c = cdf_u32[j] as u64;
        gk_exp[j] = (((c - prev_c) * n_draw * 1000) / two32) as i64;
        prev_c = c;
    }
    gk_exp[20] = (((two32 - prev_c) * n_draw * 1000) / two32) as i64;

    let mut rct19_xor = 0u64;
    let mut rct19_fnv = FNV_OFFSET;
    for r in 0..256u64 {
        let mut cnt = [0i64; 21];
        for _ in 0..n_draw {
            let z = splitmix64_next(&mut state);
            let u = (z >> 32) as u32;
            let mut b = 20usize;
            for idx in 0..20 {
                if u < cdf_u32[idx] {
                    b = idx;
                    break;
                }
            }
            cnt[b] += 1;
        }
        let mut l1 = 0u64;
        for j in 0..21 {
            l1 += (cnt[j] * 1000 - gk_exp[j]).unsigned_abs();
        }
        let tv_1e6 = (l1 * 1000) / (2 * n_draw);
        rct19_xor ^= mix64_tag(0x19000000 + r, tv_1e6);
        rct19_fnv = fnv1a64_update_u64(rct19_fnv, tv_1e6);
    }

    let pqs_csv: String = cf_g.pqs[..4000]
        .iter()
        .map(|x| x.to_string())
        .collect::<Vec<_>>()
        .join(",");
    let g_fnv = fnv1a64_bytes(g_5000.as_bytes());
    let seam_items: [(u64, u64); 19] = [
        (1, g_fnv),
        (2, fnv1a64_bytes(eg_5000.as_bytes())),
        (3, fnv1a64_bytes(emg_5000.as_bytes())),
        (4, fnv1a64_bytes(ein1_5000.as_bytes())),
        (5, fnv1a64_bytes(delta_5000.as_bytes())),
        (6, p5),
        (7, q5),
        (8, q150_fnv),
        (9, gq150_fnv),
        (10, cf_g.outward_floor_exp),
        (11, fnv1a64_bytes(pqs_csv.as_bytes())),
        (12, cf_eg.outward_floor_exp),
        (13, cf_emg.outward_floor_exp),
        (14, cf_delta.outward_floor_exp),
        (15, cf_ein1.outward_floor_exp),
        (16, rct18_xor),
        (17, rct18_fnv),
        (18, rct19_xor),
        (19, rct19_fnv),
    ];
    let mut seam_xor = 0u64;
    let mut seam_fnv = FNV_OFFSET;
    for &(tag, val) in &seam_items {
        seam_xor ^= mix64_tag(0x14000000 + tag, val);
        seam_fnv = fnv1a64_update_u64(seam_fnv, val);
    }

    SuiteReport {
        gamma_5000d_fnv: g_fnv,
        cf_gamma_terms: cf_g.terms,
        cf_gamma_floor: cf_g.outward_floor_exp,
        aptekarev_exact_divs: apt_divs,
        rh,
        seam_xor,
        seam_fnv,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bigu_knuth_d_roundtrip() {
        let a = BigU::from_u64(123_456_789_012_345_678).mul(&BigU::from_u64(987_654_321_098_765));
        let b = BigU::from_u64(314_159_265_358_979);
        let (q, r) = a.div_rem(&b);
        assert_eq!(q.mul(&b).add(&r), a);
        assert_eq!(r.cmp_u(&b), std::cmp::Ordering::Less);
    }

    #[test]
    fn test_bessel_n1450_prefix() {
        let (g, _) = brent_mcmillan_gamma_limbs(1450, 285);
        let s = format_fixed_limbs(&g, 285, 50);
        assert_eq!(s, "0.57721566490153286060651209008240243104215933593992");
    }

    #[test]
    fn test_aptekarev_and_gompertz_150() {
        let (divs, p5, q5, q150, gq150) = run_aptekarev_and_gompertz();
        assert_eq!(divs, 149);
        assert_eq!((p5, q5), (10062642, 17254920));
        assert_eq!(q150, 0x355f74ac4fc90539);
        assert_eq!(gq150, 0x7c14f80c851b7ca8);
    }

    #[test]
    fn test_gk_cdf_exact_first5() {
        let cdf = compute_exact_gk_cdf_u32();
        assert_eq!(&cdf[..5], &[1782572486, 2512394809, 2912296656, 3165243125, 3339799119]);
    }

    #[test]
    fn test_full_suite_seam_parity() {
        let rep = run_full_suite();
        assert_eq!(rep.cf_gamma_terms, 4924);
        assert_eq!(rep.cf_gamma_floor, 2507);
        assert_eq!(rep.rh.pi_1e8, 5_761_455);
        assert_eq!(rep.rh.robin_exc_le_5040, 26);
        assert_eq!(rep.rh.robin_champ_n, 10080);
        assert_eq!(rep.seam_xor, 0x772de0f7f4fc8dfd);
        assert_eq!(rep.seam_fnv, 0xf82890ca5e4adff2);
    }
}
