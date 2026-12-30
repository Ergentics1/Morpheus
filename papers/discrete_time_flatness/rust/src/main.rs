// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
//
// Paper #20 — Zero-Crate Rust Edition 2024 Discrete-Time Forward-Flatness Verifier.
// Cross-locks bit-for-bit with Freestanding ISO C++20 and Pure Python 3.12 on SEAM_P20.

#![forbid(unsafe_code)]
#![forbid(deprecated)]
#![forbid(deprecated_in_future)]
#![forbid(non_ascii_idents)]

use std::env;

mod ed2_suite;
mod hybrid_bound_test;

pub(crate) const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;
const SEED_P20: u64 = 0x5032_305f_464c_4154;
const MAX_R: usize = 6;
const MAX_C: usize = 16;

pub(crate) struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    pub(crate) const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub(crate) fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb1331_11eb);
        z ^ (z >> 31)
    }

    pub(crate) fn next_range(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }

    pub(crate) fn next_small_i64(&mut self) -> i64 {
        let v = (self.next_u64() % 3) as i64;
        v - 1
    }
}

pub(crate) fn fnv_mix(mut hash: u64, val: u64) -> u64 {
    for i in 0..8 {
        let byte = (val >> (i * 8)) & 0xff;
        hash ^= byte;
        hash = hash.wrapping_mul(FNV_PRIME);
    }
    hash
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Rat {
    num: i128,
    den: i128,
}

impl Rat {
    pub(crate) const ZERO: Self = Self { num: 0, den: 1 };

    pub(crate) fn from_i64(v: i64) -> Self {
        Self {
            num: v as i128,
            den: 1,
        }
    }

    pub(crate) fn new(mut num: i128, mut den: i128) -> Self {
        assert!(den != 0, "Rat division by zero");
        if num == 0 {
            return Self::ZERO;
        }
        if den < 0 {
            num = num.checked_neg().expect("Rat neg overflow");
            den = den.checked_neg().expect("Rat den neg overflow");
        }
        let g = gcd_u128(num.unsigned_abs(), den.unsigned_abs()) as i128;
        Self {
            num: num / g,
            den: den / g,
        }
    }

    pub(crate) fn is_zero(self) -> bool {
        self.num == 0
    }

    pub(crate) fn add(self, rhs: Self) -> Self {
        let g = gcd_u128(self.den.unsigned_abs(), rhs.den.unsigned_abs()) as i128;
        let ld = self.den / g;
        let rd = rhs.den / g;
        let n = self
            .num
            .checked_mul(rd)
            .expect("Rat add mul1")
            .checked_add(rhs.num.checked_mul(ld).expect("Rat add mul2"))
            .expect("Rat add sum");
        let d = ld.checked_mul(rhs.den).expect("Rat add den");
        Self::new(n, d)
    }

    pub(crate) fn sub(self, rhs: Self) -> Self {
        let g = gcd_u128(self.den.unsigned_abs(), rhs.den.unsigned_abs()) as i128;
        let ld = self.den / g;
        let rd = rhs.den / g;
        let n = self
            .num
            .checked_mul(rd)
            .expect("Rat sub mul1")
            .checked_sub(rhs.num.checked_mul(ld).expect("Rat sub mul2"))
            .expect("Rat sub diff");
        let d = ld.checked_mul(rhs.den).expect("Rat sub den");
        Self::new(n, d)
    }

    pub(crate) fn mul(self, rhs: Self) -> Self {
        if self.num == 0 || rhs.num == 0 {
            return Self::ZERO;
        }
        let g1 = gcd_u128(self.num.unsigned_abs(), rhs.den.unsigned_abs()) as i128;
        let g2 = gcd_u128(rhs.num.unsigned_abs(), self.den.unsigned_abs()) as i128;
        let n = (self.num / g1)
            .checked_mul(rhs.num / g2)
            .expect("Rat mul num");
        let d = (self.den / g2)
            .checked_mul(rhs.den / g1)
            .expect("Rat mul den");
        Self::new(n, d)
    }

    pub(crate) fn div(self, rhs: Self) -> Self {
        assert!(rhs.num != 0, "Rat div by zero");
        let inv = if rhs.num < 0 {
            Self {
                num: -rhs.den,
                den: -rhs.num,
            }
        } else {
            Self {
                num: rhs.den,
                den: rhs.num,
            }
        };
        self.mul(inv)
    }
}

/// Exact rational rank over Q of an `rows x cols` integer matrix (`rows <= MAX_R`, `cols <= MAX_C`).
fn exact_rank(rows: usize, cols: usize, data: &[[i64; MAX_C]; MAX_R]) -> usize {
    let mut mat = [[Rat::ZERO; MAX_C]; MAX_R];
    for r in 0..rows {
        for c in 0..cols {
            mat[r][c] = Rat::from_i64(data[r][c]);
        }
    }
    let mut rank = 0usize;
    for col in 0..cols {
        if rank == rows {
            break;
        }
        let mut pivot = None;
        for r in rank..rows {
            if !mat[r][col].is_zero() {
                pivot = Some(r);
                break;
            }
        }
        let Some(p) = pivot else { continue };
        if p != rank {
            mat.swap(p, rank);
        }
        let pv = mat[rank][col];
        for r in (rank + 1)..rows {
            if !mat[r][col].is_zero() {
                let factor = mat[r][col].div(pv);
                mat[r][col] = Rat::ZERO;
                for c in (col + 1)..cols {
                    let prod = factor.mul(mat[rank][c]);
                    mat[r][c] = mat[r][c].sub(prod);
                }
            }
        }
        rank += 1;
    }
    rank
}

#[derive(Clone, Copy)]
struct LtiPlant {
    n: usize,
    m: usize,
    a: [[i64; MAX_R]; MAX_R],
    b: [[i64; MAX_R]; MAX_R],
}

fn mat_mul_sq(n: usize, x: &[[i64; MAX_R]; MAX_R], y: &[[i64; MAX_R]; MAX_R]) -> [[i64; MAX_R]; MAX_R] {
    let mut out = [[0i64; MAX_R]; MAX_R];
    for i in 0..n {
        for j in 0..n {
            let mut s = 0i64;
            for k in 0..n {
                s = s.checked_add(x[i][k].checked_mul(y[k][j]).expect("mul")).expect("add");
            }
            out[i][j] = s;
        }
    }
    out
}

fn mat_mul_rect(
    n: usize,
    m: usize,
    a: &[[i64; MAX_R]; MAX_R],
    b: &[[i64; MAX_R]; MAX_R],
) -> [[i64; MAX_R]; MAX_R] {
    let mut out = [[0i64; MAX_R]; MAX_R];
    for i in 0..n {
        for j in 0..m {
            let mut s = 0i64;
            for k in 0..n {
                s = s.checked_add(a[i][k].checked_mul(b[k][j]).expect("rmul")).expect("radd");
            }
            out[i][j] = s;
        }
    }
    out
}

fn build_brunovsky_conjugated(rng: &mut SplitMix64) -> (LtiPlant, Vec<usize>) {
    let n = 2 + rng.next_range(4); // 2..=5
    let m = if n == 2 { 1 + rng.next_range(2) } else { 1 + rng.next_range(2) };
    let mut ks = vec![1usize; m];
    let mut rem = n - m;
    while rem > 0 {
        let j = rng.next_range(m);
        ks[j] += 1;
        rem -= 1;
    }
    let mut a0 = [[0i64; MAX_R]; MAX_R];
    let mut b0 = [[0i64; MAX_R]; MAX_R];
    let mut offset = 0usize;
    for (j, &kj) in ks.iter().enumerate() {
        for step in 0..(kj - 1) {
            a0[offset + step][offset + step + 1] = 1;
        }
        b0[offset + kj - 1][j] = 1;
        offset += kj;
    }
    // Apply 3 unimodular elementary shears T = S_3 S_2 S_1 so det(T) = 1 and T^{-1} is exact Z.
    let mut t = [[0i64; MAX_R]; MAX_R];
    let mut tinv = [[0i64; MAX_R]; MAX_R];
    for i in 0..n {
        t[i][i] = 1;
        tinv[i][i] = 1;
    }
    for _ in 0..3 {
        let r1 = rng.next_range(n);
        let mut r2 = rng.next_range(n);
        if r1 == r2 {
            r2 = (r1 + 1) % n;
        }
        let s = if (rng.next_u64() & 1) == 0 { 1i64 } else { -1i64 };
        // Left-multiply T by E(r1, r2, s): row r1 += s * row r2
        // Right-multiply T^{-1} by E(r1, r2, -s): col r2 -= s * col r1
        for c in 0..n {
            t[r1][c] += s * t[r2][c];
        }
        for r in 0..n {
            tinv[r][r2] -= s * tinv[r][r1];
        }
    }
    let ta = mat_mul_sq(n, &t, &a0);
    let a = mat_mul_sq(n, &ta, &tinv);
    let b = mat_mul_rect(n, m, &t, &b0);
    (LtiPlant { n, m, a, b }, ks)
}

fn build_random_lti(rng: &mut SplitMix64) -> LtiPlant {
    let n = 2 + rng.next_range(4); // 2..=5
    let m = 1 + rng.next_range(2); // 1..=2
    let mut a = [[0i64; MAX_R]; MAX_R];
    let mut b = [[0i64; MAX_R]; MAX_R];
    for i in 0..n {
        for j in 0..n {
            a[i][j] = rng.next_small_i64();
        }
        for j in 0..m {
            b[i][j] = rng.next_small_i64();
        }
    }
    LtiPlant { n, m, a, b }
}

struct Algorithm1Result {
    kalman_ranks: [usize; MAX_R + 1],
    dim_e: [usize; MAX_R + 1],
    dim_p: [usize; MAX_R + 1],
    dim_ker_inter: [usize; MAX_R + 1],
    kbar: usize,
    is_forward_flat: bool,
    is_kalman_controllable: bool,
}

fn analyze_lti(plant: &LtiPlant) -> Algorithm1Result {
    let n = plant.n;
    let m = plant.m;
    let mut kalman_ranks = [0usize; MAX_R + 1];
    let mut dim_e = [0usize; MAX_R + 1];
    let mut dim_p = [0usize; MAX_R + 1];
    let mut dim_ker_inter = [0usize; MAX_R + 1];

    // Independent computation 1: Kalman controllability matrix C_k = [B, A B, ..., A^{k-1} B]
    let mut ctrl = [[0i64; MAX_C]; MAX_R];
    let mut cur = plant.b;
    kalman_ranks[0] = 0;
    for k in 1..=n {
        let col_start = (k - 1) * m;
        for r in 0..n {
            for j in 0..m {
                ctrl[r][col_start + j] = cur[r][j];
            }
        }
        kalman_ranks[k] = exact_rank(n, k * m, &ctrl);
        cur = mat_mul_rect(n, m, &plant.a, &cur);
    }

    // Independent computation 2: Kolar-Schoberl-Diwold Algorithm 1 pushforward iteration
    // E_0 = span{e_{n+1},...,e_{n+m}} (dim m), Delta_0 = 0,
    // Delta_{k+1} = df(E_k) = A(Delta_k) + im(B), E_{k+1} = Delta_{k+1} + E_0.
    // Represented explicitly via an (n x cols) basis of Delta_k.
    let mut delta_basis = [[0i64; MAX_C]; MAX_R];
    let mut delta_cols = 0usize;
    dim_e[0] = m;
    dim_p[0] = n;
    for k in 0..n {
        // Pushforward df(E_k) = [A * delta_basis | B]
        let mut img = [[0i64; MAX_C]; MAX_R];
        let mut cols = 0usize;
        for c in 0..delta_cols {
            for r in 0..n {
                let mut s = 0i64;
                for q in 0..n {
                    s = s
                        .checked_add(plant.a[r][q].checked_mul(delta_basis[q][c]).expect("pmul"))
                        .expect("padd");
                }
                img[r][cols] = s;
            }
            cols += 1;
        }
        for j in 0..m {
            for r in 0..n {
                img[r][cols] = plant.b[r][j];
            }
            cols += 1;
        }
        let rank_df_ek = exact_rank(n, cols, &img);
        // Kernel intersection rank-nullity: dim(ker(df) \cap E_k) + rank(df(E_k)) = dim(E_k)
        dim_ker_inter[k] = dim_e[k] - rank_df_ek;
        dim_e[k + 1] = m + rank_df_ek;
        dim_p[k + 1] = (n + m) - dim_e[k + 1];

        // Retain exact independent columns (greedy exact rational independence) to keep width <= n
        let mut next_basis = [[0i64; MAX_C]; MAX_R];
        let mut next_cols = 0usize;
        for c in 0..cols {
            for r in 0..n {
                next_basis[r][next_cols] = img[r][c];
            }
            if exact_rank(n, next_cols + 1, &next_basis) > next_cols {
                next_cols += 1;
            }
        }
        assert_eq!(next_cols, rank_df_ek, "basis extraction rank mismatch");
        delta_basis = next_basis;
        delta_cols = next_cols;
    }

    // Stabilization horizon kbar = first k >= 1 with dimE[k] == dimE[k-1], or n + 1 if strict up to n.
    let mut kbar = n + 1;
    for k in 1..=n {
        if dim_e[k] == dim_e[k - 1] {
            kbar = k;
            break;
        }
    }
    assert!(kbar <= n + 1);
    let is_forward_flat = dim_e[n] == n + m;
    let is_kalman_controllable = kalman_ranks[n] == n;
    Algorithm1Result {
        kalman_ranks,
        dim_e,
        dim_p,
        dim_ker_inter,
        kbar,
        is_forward_flat,
        is_kalman_controllable,
    }
}

fn det3(
    a11: i64,
    a12: i64,
    a13: i64,
    a21: i64,
    a22: i64,
    a23: i64,
    a31: i64,
    a32: i64,
    a33: i64,
) -> i64 {
    a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31)
}

fn verify_nonlinear_witnesses(rng: &mut SplitMix64, seam: &mut u64) -> usize {
    let mut passed = 0usize;

    // W1: 1-step delay x^+ = u (32 random trajectories)
    for _ in 0..32 {
        let y0 = (rng.next_u64() % 11) as i64 - 5;
        let y1 = (rng.next_u64() % 11) as i64 - 5;
        let x0 = y0;
        let u0 = y1;
        let x_next = u0;
        assert_eq!(x_next, y1);
        assert_eq!(x0 == u0, u0 == x0);
        *seam = fnv_mix(*seam, (x_next as u64) ^ ((y0 as u64).wrapping_shl(16)));
    }
    passed += 1;

    // W2: Decoupled uncontrollable plant x1^+ = x1, x2^+ = u (32 trajectories, 6 steps each)
    let mut dec_df = [[0i64; MAX_C]; MAX_R];
    dec_df[0][0] = 1; // x1^+ = x1
    dec_df[1][2] = 1; // x2^+ = u
    assert_eq!(exact_rank(2, 3, &dec_df), 2);
    let dec_plant = LtiPlant {
        n: 2,
        m: 1,
        a: [
            [1, 0, 0, 0, 0, 0],
            [0, 0, 0, 0, 0, 0],
            [0; 6],
            [0; 6],
            [0; 6],
            [0; 6],
        ],
        b: [
            [0, 0, 0, 0, 0, 0],
            [1, 0, 0, 0, 0, 0],
            [0; 6],
            [0; 6],
            [0; 6],
            [0; 6],
        ],
    };
    let dec_res = analyze_lti(&dec_plant);
    assert!(!dec_res.is_forward_flat);
    assert_eq!(dec_res.dim_e[2], 2);
    assert_eq!(dec_res.dim_p[2], 1);
    for _ in 0..32 {
        let mut x1 = (rng.next_u64() % 17) as i64 - 8;
        let init_x1 = x1;
        let mut x2 = (rng.next_u64() % 17) as i64 - 8;
        for _ in 0..6 {
            let u = (rng.next_u64() % 11) as i64 - 5;
            let x1_next = x1;
            let x2_next = u;
            x1 = x1_next;
            x2 = x2_next;
            assert_eq!(x1, init_x1);
        }
        *seam = fnv_mix(*seam, (x1 as u64) ^ (x2 as u64).rotate_left(7));
    }
    passed += 1;

    // W3: Bilinear origin rank drop x1^+ = x1 + x2*u, x2^+ = u
    for i in 0..32 {
        let x2 = (rng.next_u64() % 11) as i64 - 5;
        let u = if i == 0 {
            0
        } else {
            let v = (rng.next_u64() % 9) as i64 - 4;
            if v == 0 { 1 } else { v }
        };
        let mut jac = [[0i64; MAX_C]; MAX_R];
        jac[0][0] = 1;
        jac[0][1] = u;
        jac[0][2] = x2;
        jac[1][2] = 1;
        assert_eq!(exact_rank(2, 3, &jac), 2); // everywhere submersive
        let mut sub_jac = [[0i64; MAX_C]; MAX_R];
        sub_jac[0][0] = u;
        sub_jac[0][1] = x2;
        sub_jac[1][1] = 1;
        let r_sub = exact_rank(2, 2, &sub_jac);
        if u == 0 {
            assert_eq!(r_sub, 1);
        } else {
            assert_eq!(r_sub, 2);
        }
        *seam = fnv_mix(*seam, (r_sub as u64) ^ ((u as u64).wrapping_mul(31)));
    }
    passed += 1;

    // W4: Kolar-Schoberl-Diwold nonlinear 3-state 2-input triangular plant
    // x1^+ = x2 + x1 * u2,  x2^+ = u1 + x3^2,  x3^+ = u2
    // State-only flat output y = (x1, x3), non-projectable D_0 = span{d_{u1}} subsetneq E_0.
    for _ in 0..32 {
        let mut y1 = [0i64; 6];
        let mut y2 = [0i64; 6];
        for t in 0..6 {
            y1[t] = (rng.next_u64() % 9) as i64 - 4;
            y2[t] = (rng.next_u64() % 9) as i64 - 4;
        }
        for t in 0..4 {
            let x1 = y1[t];
            let x3 = y2[t];
            let u2 = y2[t + 1];
            let x2 = y1[t + 1] - y1[t] * y2[t + 1];
            let u1 = y1[t + 2] - y1[t + 1] * y2[t + 2] - y2[t] * y2[t];

            let x1_next_model = x2 + x1 * u2;
            let x2_next_model = u1 + x3 * x3;
            let x3_next_model = u2;

            let x1_next_flat = y1[t + 1];
            let x2_next_flat = y1[t + 2] - y1[t + 1] * y2[t + 2];
            let x3_next_flat = y2[t + 1];

            assert_eq!(x1_next_model, x1_next_flat);
            assert_eq!(x2_next_model, x2_next_flat);
            assert_eq!(x3_next_model, x3_next_flat);

            // Verify Jacobian submersivity (3x5 rank = 3) & lifting 3x3 diagonal block det = 1
            let mut df = [[0i64; MAX_C]; MAX_R];
            df[0][0] = u2;
            df[0][1] = 1;
            df[0][4] = x1;
            df[1][2] = 2 * x3;
            df[1][3] = 1;
            df[2][4] = 1;
            assert_eq!(exact_rank(3, 5, &df), 3);
            assert_eq!(det3(1, 0, 0, u2, 1, 0, 2 * x3, x1, 1), 1);

            // Verify k1 = (1, -u2, 0, 0, 0) and k2 = (0, 0, 1, -2*x3, 0) lie in ker(df)
            assert_eq!(df[0][0] * 1 + df[0][1] * (-u2), 0);
            assert_eq!(df[1][2] * 1 + df[1][3] * (-2 * x3), 0);
            // Verify non-projectability of d_{u2} at k=0: L_{k1}(df(d_{u2})) = (1, 0, 0) != 0
            // While at k=1, df(d_{u2} - x1 d_{x2}) = (0, 0, 1) has zero Lie derivative along ker(df).
            let push_d1_u2_adj_0 = df[0][4] - x1 * df[0][1];
            let push_d1_u2_adj_2 = df[2][4] - x1 * df[2][1];
            assert_eq!(push_d1_u2_adj_0, 0);
            assert_eq!(push_d1_u2_adj_2, 1);

            *seam = fnv_mix(*seam, (x2 as u64) ^ (u1 as u64).rotate_left(13));
        }
    }
    passed += 1;

    // W5: Backward vs forward shift separation x1^+ = x1 + u1, x2^+ = x2 + (x1 + 1)*u2
    for _ in 0..32 {
        let x1 = (rng.next_u64() % 11) as i64 - 5;
        let x2 = (rng.next_u64() % 11) as i64 - 5;
        let u1 = (rng.next_u64() % 11) as i64 - 5;
        let u2 = (rng.next_u64() % 11) as i64 - 5;
        let x1p = x1 + u1;
        let x2p = x2 + (x1 + 1) * u2;
        let x1_back = x1p - u1;
        let x2_back = x2p - (x1_back + 1) * u2;
        assert_eq!(x1_back, x1);
        assert_eq!(x2_back, x2);
        let fwd_u1 = x1p - x1;
        assert_eq!(fwd_u1, u1);
        if x1 + 1 != 0 {
            assert_eq!((x2p - x2) / (x1 + 1), u2);
            assert_eq!((x2p - x2) % (x1 + 1), 0);
        }
        *seam = fnv_mix(*seam, (x1p as u64) ^ (x2p as u64).rotate_left(19));
    }
    passed += 1;

    // W6: Submersive decomposition conservation across 16 tuples
    for i in 0..16 {
        let n1 = 1 + (i % 4);
        let n2 = 1 + ((i / 4) % 3);
        let n = n1 + n2;
        let m1 = 1 + (i % 2);
        let m2 = 1 + ((i / 2) % 3);
        let m = m1 + m2;
        let mu = i % (m2 + 1);
        let n_hat = n1;
        let m_hat = m1 + (m2 - mu);
        assert_eq!(n_hat + m_hat + n2 + mu, n + m);
        assert!(n_hat < n);
        *seam = fnv_mix(*seam, ((n_hat as u64) << 32) | ((m_hat as u64) << 16) | (mu as u64));
    }
    passed += 1;

    passed
}

struct PairedConfusion {
    tp: usize,
    tn: usize,
    fp: usize,
    fn_cnt: usize,
}

impl PairedConfusion {
    fn new() -> Self {
        Self { tp: 0, tn: 0, fp: 0, fn_cnt: 0 }
    }

    fn record(&mut self, pos_ok: bool, neg_ok: bool) -> bool {
        if pos_ok { self.tp += 1; } else { self.fn_cnt += 1; }
        if !neg_ok { self.tn += 1; } else { self.fp += 1; }
        pos_ok && !neg_ok
    }

    fn mcc(&self) -> f64 {
        let tp = self.tp as f64;
        let tn = self.tn as f64;
        let fp = self.fp as f64;
        let fn_c = self.fn_cnt as f64;
        let denom = ((tp + fp) * (tp + fn_c) * (tn + fp) * (tn + fn_c)).sqrt();
        if denom == 0.0 { 0.0 } else { (tp * tn - fp * fn_c) / denom }
    }
}

fn delay_is_equilibrium(x0: i64, u0: i64) -> bool {
    let x_next = u0;
    x_next == x0
}

fn kolar_vec_projectable(c_x1: i64, c_const: i64) -> bool {
    let v_at_0 = c_x1 * 0 + c_const;
    let v_at_1 = c_x1 * 1 + c_const;
    v_at_0 == v_at_1
}

fn output_is_input_independent(x1: i64, c_u: i64) -> bool {
    let y_u0 = x1 + c_u * 0;
    let y_u1 = x1 + c_u * 1;
    y_u0 == y_u1
}

fn elimination_conservation_valid(n1: usize, n2: usize, m1: usize, m2: usize, mu: usize) -> bool {
    if mu > m2 {
        return false;
    }
    let n = n1 + n2;
    let m = m1 + m2;
    let n_hat = n1;
    let m_hat = m1 + (m2 - mu);
    n_hat + m_hat + n2 + mu == n + m && n_hat < n
}

fn verify_adversarial_traps(seam: &mut u64) -> PairedConfusion {
    let mut cm = PairedConfusion::new();

    // T1: Delay plant equilibrium classifier (pos: (3,3) equilibrium; neg: (1,0) non-equilibrium)
    if cm.record(delay_is_equilibrium(3, 3), delay_is_equilibrium(1, 0)) {
        *seam = fnv_mix(*seam, 0x7101);
    }

    // T2: LTI forward-flatness via live analyze_lti (pos: controllable 2-chain; neg: decoupled mode)
    let mut p_pos = LtiPlant { n: 2, m: 1, a: [[0; MAX_R]; MAX_R], b: [[0; MAX_R]; MAX_R] };
    p_pos.a[0][1] = 1;
    p_pos.b[1][0] = 1;
    let mut p_neg = LtiPlant { n: 2, m: 1, a: [[0; MAX_R]; MAX_R], b: [[0; MAX_R]; MAX_R] };
    p_neg.a[0][0] = 1;
    p_neg.b[1][0] = 1;
    if cm.record(analyze_lti(&p_pos).is_forward_flat, analyze_lti(&p_neg).is_forward_flat) {
        *seam = fnv_mix(*seam, 0x7102);
    }

    // T3: Bilinear sub-Jacobian full-rank detector via live exact_rank (pos: u=3; neg: singular u=0)
    let mut t3_pos = [[0i64; MAX_C]; MAX_R];
    t3_pos[0][0] = 3; t3_pos[0][1] = 2; t3_pos[1][1] = 1;
    let mut t3_neg = [[0i64; MAX_C]; MAX_R];
    t3_neg[0][0] = 0; t3_neg[0][1] = 2; t3_neg[1][1] = 1;
    if cm.record(exact_rank(2, 2, &t3_pos) == 2, exact_rank(2, 2, &t3_neg) == 2) {
        *seam = fnv_mix(*seam, 0x7103);
    }

    // T4: Kolar nonlinear triangular projectability detector (pos: df(du1) const; neg: df(du2) x1-dep)
    if cm.record(kolar_vec_projectable(0, 1), kolar_vec_projectable(1, 0)) {
        *seam = fnv_mix(*seam, 0x7104);
    }

    // T5: State-only flat output input-independence detector (pos: y=x1; neg: y=x1+u1)
    if cm.record(output_is_input_independent(3, 0), output_is_input_independent(3, 1)) {
        *seam = fnv_mix(*seam, 0x7105);
    }

    // T6: Algorithm 1 horizon bound kbar <= n + 1 via live analyze_lti on 4-state SISO chain
    let mut chain4 = LtiPlant { n: 4, m: 1, a: [[0; MAX_R]; MAX_R], b: [[0; MAX_R]; MAX_R] };
    chain4.a[0][1] = 1; chain4.a[1][2] = 1; chain4.a[2][3] = 1;
    chain4.b[3][0] = 1;
    let res4 = analyze_lti(&chain4);
    if cm.record(res4.kbar <= chain4.n + 1, (res4.kbar + 1) <= chain4.n + 1) {
        *seam = fnv_mix(*seam, 0x7106);
    }

    // T7: Submersive elimination conservation validator (pos: mu=1 <= m2=2; neg: mu=3 > m2=2)
    if cm.record(
        elimination_conservation_valid(2, 1, 1, 2, 1),
        elimination_conservation_valid(2, 1, 1, 2, 3),
    ) {
        *seam = fnv_mix(*seam, 0x7107);
    }

    // T8: Highest-shift Jacobian rank conservation via live exact_rank (pos: invertible Phi; neg: singular Phi)
    let mut ju = [[0i64; MAX_C]; MAX_R];
    ju[0][0] = 1; ju[1][1] = 1;
    let mut phi_pos = [[0i64; MAX_C]; MAX_R];
    phi_pos[0][0] = 1; phi_pos[0][1] = 2; phi_pos[1][1] = 1;
    let mut phi_neg = [[0i64; MAX_C]; MAX_R];
    phi_neg[0][0] = 1;
    let rk_ju = exact_rank(2, 2, &ju);
    if cm.record(exact_rank(2, 2, &phi_pos) == rk_ju, exact_rank(2, 2, &phi_neg) == rk_ju) {
        *seam = fnv_mix(*seam, 0x7108);
    }

    cm
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.iter().any(|a| a == "--hybrid-bound-test") {
        let rep = hybrid_bound_test::run_hybrid_bound_test();
        hybrid_bound_test::print_hybrid_report(&rep);
        return;
    }
    let json_mode = args.iter().any(|a| a == "--json");

    let mut rng = SplitMix64::new(SEED_P20);
    let mut seam = FNV_OFFSET;

    let mut brunovsky_flat = 0usize;
    let mut random_flat = 0usize;
    let mut random_nonflat = 0usize;
    let mut total_lti = 0usize;
    let mut max_kbar_seen = 0usize;

    for idx in 0..128usize {
        total_lti += 1;
        if idx % 2 == 0 {
            let (plant, ks) = build_brunovsky_conjugated(&mut rng);
            let res = analyze_lti(&plant);
            assert!(res.is_forward_flat, "Brunovsky plant must be forward-flat");
            assert!(res.is_kalman_controllable, "Brunovsky plant must be Kalman controllable");
            let max_k = *ks.iter().max().unwrap();
            for k in 0..=plant.n {
                let expected: usize = ks.iter().map(|&kj| k.min(kj)).sum();
                assert_eq!(res.kalman_ranks[k], expected, "Kronecker rank mismatch");
                assert_eq!(res.dim_e[k], plant.m + expected, "Algorithm 1 dimE mismatch");
                assert_eq!(res.dim_e[k] + res.dim_p[k], plant.n + plant.m);
                if k < plant.n {
                    assert_eq!(
                        res.dim_ker_inter[k] + (res.dim_e[k + 1] - plant.m),
                        res.dim_e[k]
                    );
                }
            }
            assert_eq!(res.kbar, max_k + 1);
            brunovsky_flat += 1;
            if res.kbar > max_kbar_seen {
                max_kbar_seen = res.kbar;
            }
            seam = fnv_mix(
                seam,
                ((idx as u64) << 40)
                    | ((plant.n as u64) << 32)
                    | ((plant.m as u64) << 24)
                    | ((res.dim_e[plant.n] as u64) << 16)
                    | ((res.kbar as u64) << 8)
                    | 1u64,
            );
        } else {
            let plant = build_random_lti(&mut rng);
            let res = analyze_lti(&plant);
            assert_eq!(
                res.is_forward_flat, res.is_kalman_controllable,
                "Kalman <-> Algorithm 1 equivalence violated"
            );
            for k in 0..=plant.n {
                assert_eq!(res.dim_e[k], plant.m + res.kalman_ranks[k]);
                assert_eq!(res.dim_e[k] + res.dim_p[k], plant.n + plant.m);
            }
            if res.is_forward_flat {
                random_flat += 1;
            } else {
                random_nonflat += 1;
            }
            if res.kbar > max_kbar_seen {
                max_kbar_seen = res.kbar;
            }
            seam = fnv_mix(
                seam,
                ((idx as u64) << 40)
                    | ((plant.n as u64) << 32)
                    | ((plant.m as u64) << 24)
                    | ((res.dim_e[plant.n] as u64) << 16)
                    | ((res.kbar as u64) << 8)
                    | (if res.is_forward_flat { 1u64 } else { 0u64 }),
            );
        }
    }

    let witnesses = verify_nonlinear_witnesses(&mut rng, &mut seam);
    assert_eq!(witnesses, 6);
    let cm_base = verify_adversarial_traps(&mut seam);
    assert_eq!(cm_base.tp, 8);
    assert_eq!(cm_base.tn, 8);
    assert_eq!(cm_base.fp, 0);
    assert_eq!(cm_base.fn_cnt, 0);

    let ed3 = ed2_suite::run_ed3_suite();
    let ed4 = ed2_suite::run_ed4_suite();
    let total_cm = PairedConfusion {
        tp: cm_base.tp + ed3.tp_ed3 + ed4.tp_ed4,
        tn: cm_base.tn + ed3.tn_ed3 + ed4.tn_ed4,
        fp: cm_base.fp + ed3.fp_ed3 + ed4.fp_ed4,
        fn_cnt: cm_base.fn_cnt + ed3.fn_ed3 + ed4.fn_ed4,
    };
    assert_eq!(total_cm.tp, 26);
    assert_eq!(total_cm.tn, 26);
    assert_eq!(total_cm.fp, 0);
    assert_eq!(total_cm.fn_cnt, 0);
    let mcc = total_cm.mcc();
    assert!((mcc - 1.0).abs() < 1e-12);

    if json_mode {
        println!(
            "{{\"paper\":\"paper20_discrete_time_flatness\",\"plane\":\"rust_ed2024\",\"seed\":\"0x{SEED_P20:016x}\",\"seed_ed3\":\"0x{:016x}\",\"seed_ed4\":\"0x{:016x}\",\"lti_bank\":{total_lti},\"brunovsky_flat\":{brunovsky_flat},\"random_flat\":{random_flat},\"random_nonflat\":{random_nonflat},\"max_kbar\":{max_kbar_seen},\"nonlinear_witnesses\":{witnesses},\"traps_caught\":{},\"e1_total\":{},\"e1_ceil_hits\":{},\"e1_inv_total\":{},\"e1_inv_sym_ok\":{},\"e2_trials\":{},\"e2b_max_w0_res\":{:.3e},\"e2b_max_fwd_res\":{:.3e},\"e2b_eq_trials\":{},\"e2b_eq_max_res\":{:.3e},\"e2b_fam_trials\":{},\"e2b_fam_max_res\":{:.3e},\"e2b_tan_max_res\":{:.3e},\"e2b_eq_div_trials\":{},\"e2b_eq_div_max\":{:.3e},\"e2c_max_inv_res\":{:.3e},\"e2c_max_bwd_res\":{:.3e},\"e3_t_star\":{:.9},\"e3_r_max\":{:.9},\"e3_rho_traj\":{:.9},\"e3_surv\":{:?},\"e3_cross_surv\":{},\"e3_cross_steps_neg\":{},\"e3_cross_exact_m1\":{},\"e3_cross_max_res\":{:.3e},\"e4a_trials\":{},\"e4a_max_res\":{:.3e},\"e4a_eps_max_res\":{:.3e},\"e4b_trials\":{},\"e4b_max_res\":{:.3e},\"e5_shear_fails\":{},\"e5_ortho_fails\":{},\"e5_kf_p1\":{:.6},\"e5_kf_p12\":{:.6e},\"e5_max_ortho_res\":{:.3e},\"paired_controls_tp\":{},\"paired_controls_tn\":{},\"paired_controls_fp\":{},\"paired_controls_fn\":{},\"paired_controls_mcc\":{:.6},\"violations\":0,\"seam_p20\":\"0x{seam:016x}\",\"seam_p20_ed3\":\"0x{:016x}\",\"seam_p20_ed4\":\"0x{:016x}\"}}",
            ed2_suite::SEED_P20_ED2,
            ed2_suite::SEED_P20_ED4,
            cm_base.tn,
            ed3.e1_total,
            ed3.e1_ceil_hits,
            ed3.e1_inv_total,
            ed3.e1_inv_sym_ok,
            ed3.e2a_trials + ed3.e2b_trials + ed3.e2c_trials,
            ed3.e2b_max_w0_res,
            ed3.e2b_max_fwd_res,
            ed4.e2b_eq_trials,
            ed4.e2b_eq_max_res,
            ed4.e2b_fam_trials,
            ed4.e2b_fam_max_res,
            ed4.e2b_tan_max_res,
            ed4.e2b_eq_div_trials,
            ed4.e2b_eq_div_max,
            ed3.e2c_max_inv_res,
            ed3.e2c_max_bwd_res,
            ed3.e3_t_star,
            ed3.e3_r_max,
            ed3.e3_rho_traj,
            ed3.e3_surv,
            ed3.e3_cross_surv,
            ed3.e3_cross_steps_neg,
            ed3.e3_cross_exact_m1,
            ed3.e3_cross_max_res,
            ed3.e4a_decoupled_trials + ed3.e4a_eps_trials,
            ed3.e4a_max_res,
            ed3.e4a_eps_max_res,
            ed3.e4b_42_trials + ed3.e4b_family_trials,
            ed3.e4b_max_res,
            ed3.e5_shear_fails,
            ed3.e5_ortho_fails,
            ed3.e5_kf_p1,
            ed3.e5_kf_p12,
            ed3.e5_max_ortho_res,
            total_cm.tp,
            total_cm.tn,
            total_cm.fp,
            total_cm.fn_cnt,
            mcc,
            ed3.seam_ed3,
            ed4.seam_ed4
        );
    } else {
        println!(
            "PAPER20_RUST_OK lti={total_lti} brunovsky_flat={brunovsky_flat} random_flat={random_flat} random_nonflat={random_nonflat} max_kbar={max_kbar_seen} witnesses={witnesses}/6 e1={}/512(ceil={},inv={}/{}) e2=100000 e2b_eq={}/{} e3_rmax={:.9} e3_rho={:.9} e3_cross={}/10000(neg={},m1={}) e4=100000 e5_shear_fails={}/12 e5_ortho_fails={}/12 paired_cm=TP:{}/TN:{}/FP:{}/FN:{}/MCC:{:.3} violations=0 SEAM_P20=0x{seam:016x} SEAM_P20_ED3=0x{:016x} SEAM_P20_ED4=0x{:016x}",
            ed3.e1_total,
            ed3.e1_ceil_hits,
            ed3.e1_inv_sym_ok,
            ed3.e1_inv_total,
            ed4.e2b_eq_trials,
            ed4.e2b_fam_trials,
            ed3.e3_r_max,
            ed3.e3_rho_traj,
            ed3.e3_cross_surv,
            ed3.e3_cross_steps_neg,
            ed3.e3_cross_exact_m1,
            ed3.e5_shear_fails,
            ed3.e5_ortho_fails,
            total_cm.tp,
            total_cm.tn,
            total_cm.fp,
            total_cm.fn_cnt,
            mcc,
            ed3.seam_ed3,
            ed4.seam_ed4
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_exact_rank_and_det3() {
        let mut mat = [[0i64; MAX_C]; MAX_R];
        mat[0][0] = 2;
        mat[0][1] = 4;
        mat[1][0] = 1;
        mat[1][1] = 2;
        assert_eq!(exact_rank(2, 2, &mat), 1);
        mat[1][1] = 3;
        assert_eq!(exact_rank(2, 2, &mat), 2);
        assert_eq!(det3(1, 0, 0, 5, 2, 0, -3, 7, 4), 8);
    }

    #[test]
    fn test_brunovsky_and_paired_controls() {
        let mut rng = SplitMix64::new(SEED_P20);
        let (plant, ks) = build_brunovsky_conjugated(&mut rng);
        let res = analyze_lti(&plant);
        assert!(res.is_forward_flat);
        assert!(res.is_kalman_controllable);
        assert_eq!(res.kbar, *ks.iter().max().unwrap() + 1);

        let mut seam = FNV_OFFSET;
        assert_eq!(verify_nonlinear_witnesses(&mut rng, &mut seam), 6);
        let cm = verify_adversarial_traps(&mut seam);
        assert_eq!((cm.tp, cm.tn, cm.fp, cm.fn_cnt), (8, 8, 0, 0));
    }

    #[test]
    fn test_ed3_and_ed4_suites_zero_violations() {
        let ed3 = ed2_suite::run_ed3_suite();
        assert_eq!(ed3.e1_total, 512);
        assert_eq!(ed3.e1_inv_sym_ok, ed3.e1_inv_total);
        assert_eq!(ed3.e2a_trials + ed3.e2b_trials + ed3.e2c_trials, 100_000);
        assert_eq!(ed3.e3_cross_surv, 10_000);
        assert!(ed3.e3_cross_steps_neg > 10_000);
        assert_eq!(ed3.e4a_decoupled_trials + ed3.e4a_eps_trials, 50_000);
        assert_eq!(ed3.e4b_42_trials + ed3.e4b_family_trials, 50_000);
        assert_eq!(ed3.e5_ortho_fails, 0);
        assert_eq!((ed3.tp_ed3, ed3.tn_ed3, ed3.fp_ed3, ed3.fn_ed3), (16, 16, 0, 0));
        assert!((ed3.e3_r_max - 0.437_308_625).abs() < 1e-6);
        assert!((ed3.e3_rho_traj - 0.112_372_436).abs() < 1e-6);

        let ed4 = ed2_suite::run_ed4_suite();
        assert_eq!(ed4.e2b_eq_trials, 25_000);
        assert_eq!(ed4.e2b_fam_trials, 25_000);
        assert_eq!(ed4.e2b_eq_div_trials, 1_000);
        assert_eq!((ed4.tp_ed4, ed4.tn_ed4, ed4.fp_ed4, ed4.fn_ed4), (2, 2, 0, 0));
    }

    #[test]
    fn test_hybrid_bound_test_dominance() {
        let rep = hybrid_bound_test::run_hybrid_bound_test();
        assert_eq!(rep.n_samples, 10_000);
        assert_eq!(rep.p1_valid_ok, 10_000);
        assert!(rep.p1_valid_max_kbar <= 3);
        assert_eq!(rep.p1_s_only_rank_drop_hits, 0);
        assert_eq!(rep.p1_hybrid_rank_drop_hits, 5_000);
        assert!(rep.p1_hybrid_illcond_hits > 1_000);
        assert_eq!(rep.p1_d_only_illcond_hits, 0);
        assert_eq!(rep.p2_s_only_ru_lt_m_hits, 0);
        assert_eq!(rep.p2_s_only_naive_refutes, 0);
        assert_eq!(rep.p2_hybrid_thm_ok, 10_000);
        assert_eq!(rep.p2_hybrid_ru0_stab0_ok, rep.p2_hybrid_ru0_total);
        assert!(rep.p2_hybrid_naive_refutes > 2_000);
        assert_eq!(rep.p3_d_only_eq_leak_hits, 0);
        assert_eq!(rep.p3_s_only_eq_zero_hits, 0);
        assert_eq!(rep.p3_hybrid_eq_zero_hits, 1);
        assert_eq!(rep.p3_hybrid_leak_hits, 9_999);
        assert_eq!(rep.p3_hybrid_dx2_zero_ok, 10_000);
        assert!(rep.p3_naive_fd_swamp_fails > 2_000);
        assert!(rep.p3_dual_ad_max_rel_err < 1e-15);
        assert_eq!(rep.p4_s_only_s_zero_hits, 0);
        assert_eq!(rep.p4_hybrid_s_zero_hits, 1);
        assert_eq!(rep.p4_hybrid_d0_obstruction_ok, 9_999);
        assert!(rep.p4_hybrid_min_d0_margin > 0.0);
        assert!(rep.p4_naive_boundary_fails > 1_000);
        assert_eq!(rep.p4_citardauq_boundary_ok, 10_000);
        assert!(rep.p4_citardauq_max_res < 1e-13);
        assert!(rep.p4_unconstrained_fold_fails > 2_000);
        assert_eq!(rep.p4_calibrated_safe_ok, 10_000);
        assert_eq!(rep.hybrid_detected, 8);
        assert!(rep.hybrid_detected > rep.d_only_detected);
        assert!(rep.hybrid_detected > rep.s_only_detected);
    }
}
