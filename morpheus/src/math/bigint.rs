// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Arbitrary-precision signed integers (base 2^32, zero external crates, zero panics).

use std::cmp::Ordering;
use std::fmt;

#[derive(Clone, Eq, PartialEq, Hash)]
pub struct BigInt {
    neg: bool,
    limbs: Vec<u32>,
}

impl BigInt {
    pub fn zero() -> Self {
        Self {
            neg: false,
            limbs: Vec::new(),
        }
    }

    pub fn one() -> Self {
        Self {
            neg: false,
            limbs: vec![1],
        }
    }

    pub fn from_i64(v: i64) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let neg = v < 0;
        let mag = v.unsigned_abs();
        let lo = mag as u32;
        let hi = (mag >> 32) as u32;
        let limbs = if hi == 0 { vec![lo] } else { vec![lo, hi] };
        Self { neg, limbs }
    }

    pub fn from_u64(v: u64) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let lo = v as u32;
        let hi = (v >> 32) as u32;
        let limbs = if hi == 0 { vec![lo] } else { vec![lo, hi] };
        Self { neg: false, limbs }
    }

    pub fn from_i128(v: i128) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let neg = v < 0;
        let mut mag = v.unsigned_abs();
        let mut limbs = Vec::new();
        while mag > 0 {
            limbs.push(mag as u32);
            mag >>= 32;
        }
        Self { neg, limbs }
    }

    pub fn parse_dec(s: &str) -> Result<Self, String> {
        let t = s.trim();
        if t.is_empty() {
            return Err("empty integer literal".to_string());
        }
        let (neg, digits) = if let Some(rest) = t.strip_prefix('-') {
            (true, rest)
        } else if let Some(rest) = t.strip_prefix('+') {
            (false, rest)
        } else {
            (false, t)
        };
        if digits.is_empty() {
            return Err(format!("invalid integer literal '{s}'"));
        }
        let mut acc = Self::zero();
        let mut chunk: u32 = 0;
        let mut mult: u32 = 1;
        for b in digits.bytes() {
            if b == b'_' {
                continue;
            }
            if !b.is_ascii_digit() {
                return Err(format!("invalid digit in integer literal '{s}'"));
            }
            chunk = chunk * 10 + u32::from(b - b'0');
            mult *= 10;
            if mult == 1_000_000_000 {
                acc.mul_add_u32(mult, chunk);
                chunk = 0;
                mult = 1;
            }
        }
        if mult > 1 {
            acc.mul_add_u32(mult, chunk);
        }
        if !acc.is_zero() {
            acc.neg = neg;
        }
        Ok(acc)
    }

    fn normalize(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
        if self.limbs.is_empty() {
            self.neg = false;
        }
    }

    fn mul_add_u32(&mut self, factor: u32, addend: u32) {
        let mut carry = u64::from(addend);
        for limb in &mut self.limbs {
            let prod = u64::from(*limb) * u64::from(factor) + carry;
            *limb = prod as u32;
            carry = prod >> 32;
        }
        if carry > 0 {
            self.limbs.push(carry as u32);
        }
        self.normalize();
    }

    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    pub fn is_one(&self) -> bool {
        !self.neg && self.limbs.len() == 1 && self.limbs[0] == 1
    }

    pub fn is_neg(&self) -> bool {
        self.neg && !self.limbs.is_empty()
    }

    pub fn is_pos(&self) -> bool {
        !self.neg && !self.limbs.is_empty()
    }

    pub fn signum(&self) -> i32 {
        if self.limbs.is_empty() {
            0
        } else if self.neg {
            -1
        } else {
            1
        }
    }

    pub fn neg(&self) -> Self {
        if self.limbs.is_empty() {
            Self::zero()
        } else {
            Self {
                neg: !self.neg,
                limbs: self.limbs.clone(),
            }
        }
    }

    pub fn abs(&self) -> Self {
        Self {
            neg: false,
            limbs: self.limbs.clone(),
        }
    }

    pub fn to_usize(&self) -> Option<usize> {
        if self.neg {
            return None;
        }
        match self.limbs.len() {
            0 => Some(0),
            1 => usize::try_from(self.limbs[0]).ok(),
            2 => {
                let v = u64::from(self.limbs[0]) | (u64::from(self.limbs[1]) << 32);
                usize::try_from(v).ok()
            }
            _ => None,
        }
    }

    pub fn to_i64(&self) -> Option<i64> {
        let mag: u64 = match self.limbs.len() {
            0 => 0,
            1 => u64::from(self.limbs[0]),
            2 => u64::from(self.limbs[0]) | (u64::from(self.limbs[1]) << 32),
            _ => return None,
        };
        if !self.neg {
            i64::try_from(mag).ok()
        } else if mag == (i64::MAX as u64) + 1 {
            Some(i64::MIN)
        } else {
            i64::try_from(mag).ok().map(|v| -v)
        }
    }

    fn cmp_mag(a: &[u32], b: &[u32]) -> Ordering {
        if a.len() != b.len() {
            return a.len().cmp(&b.len());
        }
        for i in (0..a.len()).rev() {
            if a[i] != b[i] {
                return a[i].cmp(&b[i]);
            }
        }
        Ordering::Equal
    }

    fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let n = a.len().max(b.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry: u64 = 0;
        for i in 0..n {
            let av = u64::from(a.get(i).copied().unwrap_or(0));
            let bv = u64::from(b.get(i).copied().unwrap_or(0));
            let sum = av + bv + carry;
            out.push(sum as u32);
            carry = sum >> 32;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        out
    }

    // Assumes a >= b in magnitude.
    fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(a.len());
        let mut borrow: i64 = 0;
        for i in 0..a.len() {
            let av = i64::from(a[i]);
            let bv = i64::from(b.get(i).copied().unwrap_or(0));
            let mut diff = av - bv - borrow;
            if diff < 0 {
                diff += 1i64 << 32;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(diff as u32);
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    fn mul_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        if a.is_empty() || b.is_empty() {
            return Vec::new();
        }
        let mut out = vec![0u32; a.len() + b.len()];
        for (i, &av) in a.iter().enumerate() {
            let mut carry: u64 = 0;
            let av64 = u64::from(av);
            for (j, &bv) in b.iter().enumerate() {
                let acc = u64::from(out[i + j]) + av64 * u64::from(bv) + carry;
                out[i + j] = acc as u32;
                carry = acc >> 32;
            }
            out[i + b.len()] = carry as u32;
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    pub fn bit_len(&self) -> usize {
        match self.limbs.last() {
            None => 0,
            Some(&top) => (self.limbs.len() - 1) * 32 + (32 - top.leading_zeros() as usize),
        }
    }

    fn get_bit_mag(a: &[u32], bit: usize) -> bool {
        let word = bit / 32;
        let offset = bit % 32;
        a.get(word).is_some_and(|&w| ((w >> offset) & 1) != 0)
    }

    fn set_bit_mag(a: &mut Vec<u32>, bit: usize) {
        let word = bit / 32;
        let offset = bit % 32;
        if a.len() <= word {
            a.resize(word + 1, 0);
        }
        a[word] |= 1u32 << offset;
    }

    fn shl1_add_bit_mag(a: &mut Vec<u32>, bit: bool) {
        let mut carry = u32::from(bit);
        for limb in a.iter_mut() {
            let next_carry = *limb >> 31;
            *limb = (*limb << 1) | carry;
            carry = next_carry;
        }
        if carry != 0 {
            a.push(carry);
        }
    }

    fn div_rem_mag(a: &[u32], b: &[u32]) -> Result<(Vec<u32>, Vec<u32>), String> {
        if b.is_empty() {
            return Err("integer division by zero".to_string());
        }
        match Self::cmp_mag(a, b) {
            Ordering::Less => return Ok((Vec::new(), a.to_vec())),
            Ordering::Equal => return Ok((vec![1], Vec::new())),
            Ordering::Greater => {}
        }
        let top_bits = (a.len() - 1) * 32 + (32 - a[a.len() - 1].leading_zeros() as usize);
        let mut q = Vec::new();
        let mut r = Vec::new();
        for bit in (0..top_bits).rev() {
            Self::shl1_add_bit_mag(&mut r, Self::get_bit_mag(a, bit));
            if Self::cmp_mag(&r, b) != Ordering::Less {
                r = Self::sub_mag(&r, b);
                Self::set_bit_mag(&mut q, bit);
            }
        }
        while q.last() == Some(&0) {
            q.pop();
        }
        while r.last() == Some(&0) {
            r.pop();
        }
        Ok((q, r))
    }

    fn div_rem_u32_mag(a: &[u32], d: u32) -> (Vec<u32>, u32) {
        let mut q = vec![0u32; a.len()];
        let mut rem: u64 = 0;
        let d64 = u64::from(d);
        for i in (0..a.len()).rev() {
            let cur = (rem << 32) | u64::from(a[i]);
            q[i] = (cur / d64) as u32;
            rem = cur % d64;
        }
        while q.last() == Some(&0) {
            q.pop();
        }
        (q, rem as u32)
    }

    pub fn add(&self, rhs: &Self) -> Self {
        if self.neg == rhs.neg {
            let mut out = Self {
                neg: self.neg,
                limbs: Self::add_mag(&self.limbs, &rhs.limbs),
            };
            out.normalize();
            out
        } else {
            match Self::cmp_mag(&self.limbs, &rhs.limbs) {
                Ordering::Equal => Self::zero(),
                Ordering::Greater => {
                    let mut out = Self {
                        neg: self.neg,
                        limbs: Self::sub_mag(&self.limbs, &rhs.limbs),
                    };
                    out.normalize();
                    out
                }
                Ordering::Less => {
                    let mut out = Self {
                        neg: rhs.neg,
                        limbs: Self::sub_mag(&rhs.limbs, &self.limbs),
                    };
                    out.normalize();
                    out
                }
            }
        }
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        self.add(&rhs.neg())
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        let mut out = Self {
            neg: self.neg ^ rhs.neg,
            limbs: Self::mul_mag(&self.limbs, &rhs.limbs),
        };
        out.normalize();
        out
    }

    /// Truncating quotient and remainder: a = q * b + r, sign(r) matches a, |r| < |b|.
    pub fn div_rem(&self, rhs: &Self) -> Result<(Self, Self), String> {
        let (q_mag, r_mag) = Self::div_rem_mag(&self.limbs, &rhs.limbs)?;
        let mut q = Self {
            neg: self.neg ^ rhs.neg,
            limbs: q_mag,
        };
        let mut r = Self {
            neg: self.neg,
            limbs: r_mag,
        };
        q.normalize();
        r.normalize();
        Ok((q, r))
    }

    /// Exact integer division (fails if remainder != 0).
    pub fn div_exact(&self, rhs: &Self) -> Result<Self, String> {
        let (q, r) = self.div_rem(rhs)?;
        if !r.is_zero() {
            return Err(format!("non-exact integer division: {self} / {rhs} rem {r}"));
        }
        Ok(q)
    }

    /// Non-negative Euclidean modulo (for m > 0, result in [0, m)).
    pub fn rem_euclid(&self, m: &Self) -> Result<Self, String> {
        if !m.is_pos() {
            return Err("modulus must be strictly positive".to_string());
        }
        let (_, r) = self.div_rem(m)?;
        if r.is_neg() {
            Ok(r.add(m))
        } else {
            Ok(r)
        }
    }

    pub fn pow_u32(&self, mut exp: u32) -> Self {
        let mut base = self.clone();
        let mut acc = Self::one();
        while exp > 0 {
            if (exp & 1) == 1 {
                acc = acc.mul(&base);
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul(&base);
            }
        }
        acc
    }

    pub fn gcd(&self, other: &Self) -> Self {
        let mut a = self.abs();
        let mut b = other.abs();
        while !b.is_zero() {
            let Ok((_, r)) = a.div_rem(&b) else {
                break;
            };
            a = b;
            b = r;
        }
        a
    }

    pub fn lcm(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let g = self.gcd(other);
        self.abs()
            .div_exact(&g)
            .unwrap_or_else(|_| self.abs())
            .mul(&other.abs())
    }

    /// Extended Euclidean algorithm: returns `(g, u, v)` with `g >= 0` and `u*self + v*other == g`.
    pub fn ext_gcd(&self, other: &Self) -> (Self, Self, Self) {
        let (mut old_r, mut r) = (self.clone(), other.clone());
        let (mut old_s, mut s) = (Self::one(), Self::zero());
        let (mut old_t, mut t) = (Self::zero(), Self::one());
        while !r.is_zero() {
            let Ok((q, rem)) = old_r.div_rem(&r) else {
                break;
            };
            old_r = r;
            r = rem;
            let ns = old_s.sub(&q.mul(&s));
            old_s = s;
            s = ns;
            let nt = old_t.sub(&q.mul(&t));
            old_t = t;
            t = nt;
        }
        if old_r.is_neg() {
            (old_r.neg(), old_s.neg(), old_t.neg())
        } else {
            (old_r, old_s, old_t)
        }
    }

    /// Exact deterministic primality test for small u64 witnesses (used for odd-prime descent).
    pub fn is_prime_u64(n: u64) -> bool {
        if n < 2 {
            return false;
        }
        if n == 2 || n == 3 {
            return true;
        }
        if n % 2 == 0 || n % 3 == 0 {
            return false;
        }
        let mut d = 5u64;
        while d.saturating_mul(d) <= n {
            if n % d == 0 || n % (d + 2) == 0 {
                return false;
            }
            d += 6;
        }
        true
    }

    /// For positive non-square `d`, finds `(p0, m, s)` such that `d = s^2 * (p0 * m)` with
    /// `p0` prime and `p0` not dividing `m`. Returns `None` if `d <= 1` or `d` is a perfect square.
    pub fn squarefree_odd_prime_factor(&self) -> Option<(u64, Self, Self)> {
        if !self.is_pos() || self.is_one() {
            return None;
        }
        let root = self.isqrt().ok()?;
        if root.mul(&root) == *self {
            return None;
        }
        // Trial-divide small primes up to 10_000 to strip square factors and find an odd-exponent prime.
        let mut rem = self.clone();
        let mut s = Self::one();
        let mut odd_p: Option<u64> = None;
        let mut cand = 2u64;
        while cand <= 10_000 {
            if Self::is_prime_u64(cand) {
                let p_big = Self::from_u64(cand);
                let mut exp = 0u32;
                while let Ok((q, r)) = rem.div_rem(&p_big) {
                    if r.is_zero() {
                        rem = q;
                        exp += 1;
                    } else {
                        break;
                    }
                }
                if exp >= 2 {
                    s = s.mul(&p_big.pow_u32(exp / 2));
                }
                if exp % 2 == 1 {
                    if odd_p.is_none() {
                        odd_p = Some(cand);
                    } else {
                        rem = rem.mul(&p_big);
                    }
                }
                if rem.is_one() {
                    break;
                }
            }
            cand += if cand == 2 { 1 } else { 2 };
        }
        if let Some(p0) = odd_p {
            // Re-verify exact factorization d == s^2 * p0 * rem and p0 ∤ rem
            let p_big = Self::from_u64(p0);
            let (_, r) = rem.div_rem(&p_big).ok()?;
            if !r.is_zero() && s.mul(&s).mul(&p_big).mul(&rem) == *self {
                return Some((p0, rem, s));
            }
        }
        // Fallback: if remaining `rem` itself is a small prime, use it with m = 1
        if let Some(u) = rem.to_usize().map(|v| v as u64) {
            if Self::is_prime_u64(u) && s.mul(&s).mul(&Self::from_u64(u)) == *self {
                return Some((u, Self::one(), s));
            }
        }
        None
    }

    /// Approximate conversion to f64 strictly for untrusted search heuristics (never in kernel).
    pub fn to_f64_approx(&self) -> f64 {
        let mut acc = 0.0f64;
        for &limb in self.limbs.iter().rev() {
            acc = acc * 4_294_967_296.0 + (limb as f64);
        }
        if self.neg { -acc } else { acc }
    }

    pub fn isqrt(&self) -> Result<Self, String> {
        if self.is_neg() {
            return Err("isqrt requires non-negative integer".to_string());
        }
        if self.is_zero() {
            return Ok(Self::zero());
        }
        let shift = self.bit_len().div_ceil(2);
        let mut x_limbs = Vec::new();
        Self::set_bit_mag(&mut x_limbs, shift);
        let mut x = Self {
            neg: false,
            limbs: x_limbs,
        };
        let two = Self::from_u64(2);
        loop {
            let (q, _) = self.div_rem(&x)?;
            let sum = x.add(&q);
            let (next, _) = sum.div_rem(&two)?;
            if next >= x {
                return Ok(x);
            }
            x = next;
        }
    }
}

impl Ord for BigInt {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.neg, other.neg) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => Self::cmp_mag(&self.limbs, &other.limbs),
            (true, true) => Self::cmp_mag(&other.limbs, &self.limbs),
        }
    }
}

impl PartialOrd for BigInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.limbs.is_empty() {
            return write!(f, "0");
        }
        if self.neg {
            write!(f, "-")?;
        }
        let mut cur = self.limbs.clone();
        let mut chunks: Vec<u32> = Vec::new();
        while !cur.is_empty() {
            let (q, r) = Self::div_rem_u32_mag(&cur, 1_000_000_000);
            chunks.push(r);
            cur = q;
        }
        if let Some(&top) = chunks.last() {
            write!(f, "{top}")?;
            for &c in chunks[..chunks.len() - 1].iter().rev() {
                write!(f, "{c:09}")?;
            }
        }
        Ok(())
    }
}

impl fmt::Debug for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}
