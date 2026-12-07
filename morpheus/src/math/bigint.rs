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
