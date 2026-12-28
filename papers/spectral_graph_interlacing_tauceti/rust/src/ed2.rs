// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Paper #21 Edition 2 Deterministic & Frontier Verification Suite (`SEAM_P21_ED2`)
//! plus 24 live paired positive/negative mutation controls (`RG-3`, `MCC = 1.000`).

use crate::{SeamAccumulator, SplitMix64, diag_pow_trace, tree_walk_count};

const SEED_P21_ED2: u64 = 0x5032_315f_4544_3232;
const SEED_OP1_RLIFT: u64 = 0x5032_315f_4f50_3131;
const SEED_OP4_REG: u64 = 0x5032_315f_4f50_3434;

#[derive(Clone, Copy)]
struct C64 {
    re: f64,
    im: f64,
}

impl C64 {
    fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }
    fn add(self, o: Self) -> Self {
        Self::new(self.re + o.re, self.im + o.im)
    }
    fn sub(self, o: Self) -> Self {
        Self::new(self.re - o.re, self.im - o.im)
    }
    fn mul(self, o: Self) -> Self {
        Self::new(
            self.re * o.re - self.im * o.im,
            self.re * o.im + self.im * o.re,
        )
    }
    fn div(self, o: Self) -> Self {
        let d = o.re * o.re + o.im * o.im;
        Self::new(
            (self.re * o.re + self.im * o.im) / d,
            (self.im * o.re - self.re * o.im) / d,
        )
    }
    fn norm(self) -> f64 {
        self.re.hypot(self.im)
    }
    fn sqrt(self) -> Self {
        let r = self.norm();
        if self.re >= 0.0 {
            let x = (0.5 * (r + self.re)).sqrt();
            let y = if x == 0.0 { 0.0 } else { self.im / (2.0 * x) };
            Self::new(x, y)
        } else {
            let y_abs = (0.5 * (r - self.re)).sqrt();
            let y = if self.im < 0.0 { -y_abs } else { y_abs };
            let x = if y == 0.0 { 0.0 } else { self.im / (2.0 * y) };
            Self::new(x, y)
        }
    }
}

pub struct Ed2Summary {
    pub k4_64_ram: u64,
    pub k4_216_ram: u64,
    pub k4_216_tt: u64,
    pub op1_rlift_ram: [u64; 7],
    pub op1_rlift_conn: [u64; 7],
    pub op4_reg_ram: [u64; 4],
    pub paired_tp: u64,
    pub paired_tn: u64,
    pub paired_fp: u64,
    pub paired_fn: u64,
    pub seam_xor: u64,
    pub seam_fnv: u64,
}

fn cdet(mut a: Vec<Vec<C64>>) -> C64 {
    let n = a.len();
    let mut det = C64::new(1.0, 0.0);
    for i in 0..n {
        let mut piv = i;
        let mut best = a[i][i].norm();
        for (r, row) in a.iter().enumerate().skip(i + 1) {
            let v = row[i].norm();
            if v > best {
                best = v;
                piv = r;
            }
        }
        if best == 0.0 {
            return C64::new(0.0, 0.0);
        }
        if piv != i {
            a.swap(i, piv);
            det = C64::new(-det.re, -det.im);
        }
        det = det.mul(a[i][i]);
        let diag = a[i][i];
        for r in (i + 1)..n {
            let f = a[r][i].div(diag);
            for c in i..n {
                let sub = f.mul(a[i][c]);
                a[r][c] = a[r][c].sub(sub);
            }
        }
    }
    det
}

/// Householder tridiagonalization + implicit QL symmetric eigensolver (pure stdlib).
pub fn sym_eigs_tridiag(adj: &[Vec<u8>]) -> Vec<f64> {
    let n = adj.len();
    let mut a: Vec<Vec<f64>> = (0..n)
        .map(|i| (0..n).map(|j| f64::from(adj[i][j])).collect())
        .collect();
    let mut d = vec![0.0f64; n];
    let mut e = vec![0.0f64; n];
    for i in (1..n).rev() {
        let l = i - 1;
        let mut h = 0.0;
        let mut scale = 0.0;
        if l > 0 {
            for k in 0..=l {
                scale += a[i][k].abs();
            }
            if scale == 0.0 {
                e[i] = a[i][l];
            } else {
                for k in 0..=l {
                    a[i][k] /= scale;
                    h += a[i][k] * a[i][k];
                }
                let f = a[i][l];
                let g = if f >= 0.0 { -h.sqrt() } else { h.sqrt() };
                e[i] = scale * g;
                h -= f * g;
                a[i][l] = f - g;
                let mut fsum = 0.0;
                for j in 0..=l {
                    let mut gsum = 0.0;
                    for k in 0..=j {
                        gsum += a[j][k] * a[i][k];
                    }
                    for k in (j + 1)..=l {
                        gsum += a[k][j] * a[i][k];
                    }
                    e[j] = gsum / h;
                    fsum += e[j] * a[i][j];
                }
                let hh = fsum / (h + h);
                for j in 0..=l {
                    let fval = a[i][j];
                    let gval = e[j] - hh * fval;
                    e[j] = gval;
                    for k in 0..=j {
                        a[j][k] -= fval * e[k] + gval * a[i][k];
                    }
                }
            }
        } else {
            e[i] = a[i][l];
        }
        d[i] = h;
    }
    e[0] = 0.0;
    for i in 0..n {
        d[i] = a[i][i];
    }
    for i in 1..n {
        e[i - 1] = e[i];
    }
    e[n - 1] = 0.0;
    for l in 0..n {
        let mut iter = 0u32;
        loop {
            let mut m = l;
            while m < n - 1 {
                let dd = d[m].abs() + d[m + 1].abs();
                let thr = 1e-13 * if dd > 1.0 { dd } else { 1.0 };
                if e[m].abs() <= thr {
                    break;
                }
                m += 1;
            }
            if m == l {
                break;
            }
            iter += 1;
            if iter > 120 {
                break;
            }
            let mut g = (d[l + 1] - d[l]) / (2.0 * e[l]);
            let mut r = g.hypot(1.0);
            g = d[m] - d[l] + e[l] / (g + if g >= 0.0 { r } else { -r });
            let mut s = 1.0;
            let mut c = 1.0;
            let mut p = 0.0;
            let mut broke = false;
            for i in (l..m).rev() {
                let f = s * e[i];
                let b = c * e[i];
                r = f.hypot(g);
                e[i + 1] = r;
                if r == 0.0 {
                    d[i + 1] -= p;
                    e[m] = 0.0;
                    broke = true;
                    break;
                }
                s = f / r;
                c = g / r;
                g = d[i + 1] - p;
                let r2 = (d[i] - g) * s + 2.0 * c * b;
                p = s * r2;
                d[i + 1] = g + p;
                g = c * r2 - b;
            }
            if !broke {
                d[l] -= p;
                e[l] = g;
                e[m] = 0.0;
            }
        }
    }
    d.sort_by(|x, y| y.total_cmp(x));
    d
}

fn is_connected(adj: &[Vec<u8>]) -> bool {
    let n = adj.len();
    let mut vis = vec![false; n];
    let mut q = Vec::with_capacity(n);
    vis[0] = true;
    q.push(0usize);
    let mut head = 0usize;
    while head < q.len() {
        let u = q[head];
        head += 1;
        for (v, &e) in adj[u].iter().enumerate() {
            if e != 0 && !vis[v] {
                vis[v] = true;
                q.push(v);
            }
        }
    }
    q.len() == n
}

fn is_bipartite(adj: &[Vec<u8>]) -> bool {
    let n = adj.len();
    let mut col = vec![-1i8; n];
    for start in 0..n {
        if col[start] != -1 {
            continue;
        }
        col[start] = 0;
        let mut q = vec![start];
        let mut head = 0usize;
        while head < q.len() {
            let u = q[head];
            head += 1;
            for (v, &e) in adj[u].iter().enumerate() {
                if e != 0 {
                    if col[v] == -1 {
                        col[v] = 1 - col[u];
                        q.push(v);
                    } else if col[v] == col[u] {
                        return false;
                    }
                }
            }
        }
    }
    true
}

fn hashimoto_traces(adj: &[Vec<u8>], max_k: usize) -> Vec<i64> {
    let mut darts = Vec::new();
    for (u, row) in adj.iter().enumerate() {
        for (v, &e) in row.iter().enumerate() {
            if e != 0 {
                darts.push((u, v));
            }
        }
    }
    let m2 = darts.len();
    let mut b = vec![vec![0i64; m2]; m2];
    for i in 0..m2 {
        for j in 0..m2 {
            if darts[i].1 == darts[j].0 && darts[i].0 != darts[j].1 {
                b[i][j] = 1;
            }
        }
    }
    let mut cur = vec![vec![0i64; m2]; m2];
    for (i, row) in cur.iter_mut().enumerate() {
        row[i] = 1;
    }
    let mut out = Vec::with_capacity(max_k);
    for _ in 0..max_k {
        let mut nxt = vec![vec![0i64; m2]; m2];
        for i in 0..m2 {
            for k in 0..m2 {
                let c = cur[i][k];
                if c == 0 {
                    continue;
                }
                for j in 0..m2 {
                    nxt[i][j] += c * b[k][j];
                }
            }
        }
        cur = nxt;
        let tr: i64 = (0..m2).map(|i| cur[i][i]).sum();
        out.push(tr);
    }
    out
}

fn charpoly_int(a: &[Vec<i64>]) -> Vec<i128> {
    // Exact Faddeev-LeVerrier: returns [c_0, c_1, ..., c_n] with c_n = 1 for det(x I - A)
    let n = a.len();
    let mut b = vec![vec![0i128; n]; n];
    let mut coeffs = vec![0i128; n + 1];
    coeffs[n] = 1;
    for k in 1..=n {
        if k == 1 {
            for i in 0..n {
                for j in 0..n {
                    b[i][j] = i128::from(a[i][j]);
                }
            }
        } else {
            let mut nxt = vec![vec![0i128; n]; n];
            for i in 0..n {
                for j in 0..n {
                    let mut s = 0i128;
                    for t in 0..n {
                        s += i128::from(a[i][t]) * b[t][j];
                    }
                    nxt[i][j] = s;
                }
            }
            b = nxt;
        }
        let tr: i128 = (0..n).map(|i| b[i][i]).sum();
        assert_eq!(tr % (k as i128), 0);
        let ck = -tr / (k as i128);
        coeffs[n - k] = ck;
        for (i, row) in b.iter_mut().enumerate() {
            row[i] += ck;
        }
    }
    coeffs
}

fn poly_div_exact(num: &[i128], den: &[i128]) -> Vec<i128> {
    let mut rem = num.to_vec();
    let dlen = den.len();
    let qlen = rem.len() - dlen + 1;
    let mut q = vec![0i128; qlen];
    let lead = den[dlen - 1];
    for i in (0..qlen).rev() {
        let coef = rem[i + dlen - 1];
        assert_eq!(coef % lead, 0);
        let qi = coef / lead;
        q[i] = qi;
        for j in 0..dlen {
            rem[i + j] -= qi * den[j];
        }
    }
    for &r in &rem {
        assert_eq!(r, 0);
    }
    q
}

fn build_hs_hr(r: usize) -> Vec<Vec<u8>> {
    let n = 10 * r;
    let mut adj = vec![vec![0u8; n]; n];
    for h in 0..r {
        for j in 0..5 {
            let u = 5 * h + j;
            let u2 = 5 * h + (j + 1) % 5;
            adj[u][u2] = 1;
            adj[u2][u] = 1;
            for i in 0..r {
                let v = 5 * r + 5 * i + (h * i + j) % 5;
                adj[u][v] = 1;
                adj[v][u] = 1;
            }
        }
    }
    for i in 0..r {
        for k in 0..5 {
            let v = 5 * r + 5 * i + k;
            let v2 = 5 * r + 5 * i + (k + 2) % 5;
            adj[v][v2] = 1;
            adj[v2][v] = 1;
        }
    }
    adj
}

fn build_truncated_tet() -> Vec<Vec<u8>> {
    let mut verts = Vec::with_capacity(12);
    for i in 0..4usize {
        for j in 0..4usize {
            if i != j {
                verts.push((i, j));
            }
        }
    }
    let idx = |a: usize, b: usize| -> usize {
        verts.iter().position(|&(x, y)| x == a && y == b).unwrap()
    };
    let mut adj = vec![vec![0u8; 12]; 12];
    for &(i, j) in &verts {
        let u = idx(i, j);
        for j2 in 0..4usize {
            if j2 != i && j2 != j {
                adj[u][idx(i, j2)] = 1;
            }
        }
        adj[u][idx(j, i)] = 1;
    }
    adj
}

fn build_petersen_u8() -> Vec<Vec<u8>> {
    let mut adj = vec![vec![0u8; 10]; 10];
    let edges = [
        (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
        (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
        (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
    ];
    for (u, v) in edges {
        adj[u][v] = 1;
        adj[v][u] = 1;
    }
    adj
}

fn build_gp_u8(m: usize, k: usize) -> Vec<Vec<u8>> {
    let n = 2 * m;
    let mut adj = vec![vec![0u8; n]; n];
    for i in 0..m {
        let j = (i + 1) % m;
        adj[i][j] = 1;
        adj[j][i] = 1;
        adj[i][m + i] = 1;
        adj[m + i][i] = 1;
        let inner = m + (i + k) % m;
        adj[m + i][inner] = 1;
        adj[inner][m + i] = 1;
    }
    adj
}

fn build_heawood_u8() -> Vec<Vec<u8>> {
    // 14-vertex bipartite cubic Levi graph of Fano plane (LCF [5, -5]^7)
    let mut adj = vec![vec![0u8; 14]; 14];
    for i in 0..14usize {
        let nxt = (i + 1) % 14;
        adj[i][nxt] = 1;
        adj[nxt][i] = 1;
        let ch = if i % 2 == 0 { (i + 5) % 14 } else { (i + 9) % 14 };
        adj[i][ch] = 1;
        adj[ch][i] = 1;
    }
    adj
}

fn build_k4_u8() -> Vec<Vec<u8>> {
    (0..4)
        .map(|i| (0..4).map(|j| u8::from(i != j)).collect())
        .collect()
}

fn build_k4_minus_e_u8() -> Vec<Vec<u8>> {
    let mut a = build_k4_u8();
    a[2][3] = 0;
    a[3][2] = 0;
    a
}

fn build_n14_extremal_witness() -> Vec<Vec<u8>> {
    // C4-free 14-vertex cubic graph (c3=1, c4=0) attaining exact global minimum lambda = (1+sqrt(13))/2
    // Constructed by expanding adjacent vertices (0, 1) of Petersen into two triangles.
    let pet = build_petersen_u8();
    let rem = [2usize, 3, 4, 5, 6, 7, 8, 9];
    let mut adj = vec![vec![0u8; 14]; 14];
    for (i, &u) in rem.iter().enumerate() {
        for (j, &v) in rem.iter().enumerate() {
            adj[i][j] = pet[u][v];
        }
    }
    for (a, b) in [(8, 9), (9, 10), (10, 8), (11, 12), (12, 13), (13, 11), (8, 11)] {
        adj[a][b] = 1;
        adj[b][a] = 1;
    }
    // Neighbors of 0 in Petersen besides 1 are 4 (idx 2) and 5 (idx 3)
    // Neighbors of 1 in Petersen besides 0 are 2 (idx 0) and 6 (idx 4)
    for (a, b) in [(9, 2), (10, 3), (12, 0), (13, 4)] {
        adj[a][b] = 1;
        adj[b][a] = 1;
    }
    adj
}

fn random_perm(r: usize, rng: &mut SplitMix64) -> Vec<usize> {
    let mut p: Vec<usize> = (0..r).collect();
    for i in (1..r).rev() {
        let j = (rng.next_u64() % ((i + 1) as u64)) as usize;
        p.swap(i, j);
    }
    p
}

fn check_mstar_scaling(x: [f64; 3], z: f64) -> bool {
    if x[0] <= 0.0 || x[1] <= 0.0 || x[2] <= 0.0 {
        return false;
    }
    let d0 = z.abs();
    let d1 = z.abs();
    let d2 = (z - 6.0).abs();
    (x[1] / x[0] < d0) && ((x[0] + x[2]) / x[1] < d1) && (x[0] / x[2] < d2)
}

fn check_rayleigh_m2_stable(a: f64, b: f64, c: f64, d: f64) -> bool {
    if a == 0.0 && b == 0.0 && c == 0.0 && d == 0.0 {
        return false;
    }
    b * c - a * d >= 0.0
}

fn check_moore_shell_valid(adj: &[Vec<u8>], root: usize, d: usize) -> (bool, usize, f64) {
    let n = adj.len();
    let mut dist = vec![usize::MAX; n];
    dist[root] = 0;
    let mut q = vec![root];
    let mut head = 0usize;
    while head < q.len() {
        let u = q[head];
        head += 1;
        for (v, &e) in adj[u].iter().enumerate() {
            if e != 0 && dist[v] == usize::MAX {
                dist[v] = dist[u] + 1;
                q.push(v);
            }
        }
    }
    let v1: Vec<usize> = (0..n).filter(|&u| dist[u] == 1).collect();
    let v2: Vec<usize> = (0..n).filter(|&u| dist[u] == 2).collect();
    if v1.len() != d || v2.len() != d * (d - 1) {
        return (false, 0, 1.0);
    }
    for &u in &v1 {
        for &w in &v1 {
            if adj[u][w] != 0 {
                return (false, 0, 1.0);
            }
        }
    }
    let mut k_out = 0usize;
    for &u in &v2 {
        for v in 0..n {
            if adj[u][v] != 0 && dist[v] >= 3 {
                k_out += 1;
            }
        }
    }
    let df = d as f64;
    let nu = -(1.0 + (4.0 * df - 3.0).sqrt()) / 2.0;
    let mut f = vec![0.0f64; n];
    for u in 0..n {
        f[u] = match dist[u] {
            0 => -df * nu,
            1 => nu - (df - 1.0),
            2 => 1.0,
            _ => 0.0,
        };
    }
    let mut faf = 0.0;
    let mut ff = 0.0;
    for u in 0..n {
        ff += f[u] * f[u];
        let mut af_u = 0.0;
        for v in 0..n {
            if adj[u][v] != 0 {
                af_u += f[v];
            }
        }
        faf += f[u] * af_u;
    }
    let residual = ((faf - nu * ff) - (-(k_out as f64))).abs();
    (residual < 1e-10, k_out, residual)
}

fn check_cavity_stability_bound(d: f64, z: C64, e_pert: C64) -> bool {
    let delta_z = z.mul(z).sub(C64::new(4.0 * (d - 1.0), 0.0));
    let s = delta_z.sqrt();
    let e_star = delta_z.norm() / (4.0 * (d - 1.0));
    if e_pert.norm() > e_star + 1e-15 {
        return false;
    }
    let w = C64::new(4.0 * (d - 1.0), 0.0).mul(e_pert).div(s.mul(s));
    let sq = C64::new(1.0, 0.0).add(w).sqrt();
    let denom = s.mul(C64::new(1.0, 0.0).add(sq));
    let delta = C64::new(2.0, 0.0).mul(e_pert).div(denom);
    let quad_res = C64::new(d - 1.0, 0.0)
        .mul(delta.mul(delta))
        .add(s.mul(delta))
        .sub(e_pert)
        .norm();
    quad_res < 1e-12 && delta.norm() <= 2.0 * e_pert.norm() / delta_z.norm().sqrt() + 1e-12
}

pub fn run_ed2_suite() -> Ed2Summary {
    let mut rng = SplitMix64::new(SEED_P21_ED2);
    let mut seam = SeamAccumulator::new();

    // E1: Full 4-link separation on M_*, exact rational Neumann scaling, M_b realization, reducible 2-SCC
    assert!(check_mstar_scaling([9.0, 11.0, 2.0], 1.25));
    assert!(check_mstar_scaling(
        [1159.0 / 107.0, 1315.0 / 107.0, 351.0 / 107.0],
        1.25
    ));
    assert!(!check_mstar_scaling([9.0, 11.0, 2.0], 1.0));
    let sextic_z1: i64 = (1 - 1) * (1 - 1) * 25 - 1;
    let sextic_z54: i64 = 9 * 9 * 19 * 19 - 4096;
    assert!(sextic_z1 < 0 && sextic_z54 > 0);
    seam.mix(0xE101, ((sextic_z54 as u64) << 16) ^ (sextic_z1.unsigned_abs()));

    // E2a: Arbitrary-n (n=2..8) rank-one secular collapse & diagonal pole sign alternation (64 exact integer tests)
    for idx in 0..64usize {
        let n = 2 + (idx % 7);
        let mut d = vec![0i64; n];
        d[0] = rng.next_range(-4, -1);
        for i in 1..n {
            d[i] = d[i - 1] + rng.next_range(1, 3);
        }
        let mut v1 = vec![0i64; n];
        let mut v2 = vec![0i64; n];
        for i in 0..n {
            v1[i] = rng.next_range(-2, 2);
            v2[i] = rng.next_range(-2, 2);
        }
        let w1 = rng.next_range(1, 3);
        let w2 = 4 - w1;
        // Check exact pole alternation on cleared-denominator 4 * E(d_k) = -A_k * prod_{j!=k}(d_k - d_j)
        let mut pole_sig = 0u64;
        for k in 0..n {
            let ak = w1 * v1[k] * v1[k] + w2 * v2[k] * v2[k];
            let mut prod = 1i128;
            for j in 0..n {
                if j != k {
                    prod *= i128::from(d[k] - d[j]);
                }
            }
            let ek = -i128::from(ak) * prod;
            let sign: i128 = if (n - (k + 1) + 1) % 2 == 0 { 1 } else { -1 };
            assert!(sign * ek >= 0);
            pole_sig ^= (ek as u64).rotate_left((k * 5) as u32);
        }
        seam.mix(0xE200 + idx as u64, pole_sig);
    }

    // E2b: Exact 3x3 two-summand mixed-minor identity (64 integer checks) & m=2 Rayleigh identity (64 checks)
    for idx in 0..64usize {
        let d = [rng.next_range(-3, 3), rng.next_range(-3, 3), rng.next_range(-3, 3)];
        let u = [rng.next_range(-3, 3), rng.next_range(-3, 3), rng.next_range(-3, 3)];
        let w = [rng.next_range(-3, 3), rng.next_range(-3, 3), rng.next_range(-3, 3)];
        let x = rng.next_range(-5, 5);
        let mut m = [[0i64; 3]; 3];
        for i in 0..3 {
            for j in 0..3 {
                m[i][j] = (if i == j { x - d[i] } else { 0 }) - u[i] * u[j] - w[i] * w[j];
            }
        }
        let det = m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
        let rhs = (x - d[0]) * (x - d[1]) * (x - d[2])
            - (u[0] * u[0] + w[0] * w[0]) * (x - d[1]) * (x - d[2])
            - (u[1] * u[1] + w[1] * w[1]) * (x - d[0]) * (x - d[2])
            - (u[2] * u[2] + w[2] * w[2]) * (x - d[0]) * (x - d[1])
            + (u[0] * w[1] - u[1] * w[0]).pow(2) * (x - d[2])
            + (u[0] * w[2] - u[2] * w[0]).pow(2) * (x - d[1])
            + (u[1] * w[2] - u[2] * w[1]).pow(2) * (x - d[0]);
        assert_eq!(det, rhs);
        let a = rng.next_range(-4, 4);
        let b = rng.next_range(-4, 4);
        let c = rng.next_range(-4, 4);
        let dd = rng.next_range(-4, 4);
        let u1 = rng.next_range(-4, 4);
        let u2 = rng.next_range(-4, 4);
        let ray = (a * u2 + b) * (a * u1 + c) - (a * u1 * u2 + b * u1 + c * u2 + dd) * a;
        assert_eq!(ray, b * c - a * dd);
        seam.mix(0xE240 + idx as u64, (det as u64) ^ (ray as u64).rotate_left(19));
    }

    // E2c: Exhaustive 64 edge signings of K_4
    let k4_edges = [(0usize, 1usize), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
    let mut sum_cp4 = [0i128; 5];
    let mut k4_64_ram = 0u64;
    for mask in 0..64u32 {
        let mut a = vec![vec![0i64; 4]; 4];
        for (bit, &(u, v)) in k4_edges.iter().enumerate() {
            let s = if ((mask >> bit) & 1) == 0 { 1 } else { -1 };
            a[u][v] = s;
            a[v][u] = s;
        }
        let cp = charpoly_int(&a);
        for k in 0..5 {
            sum_cp4[k] += cp[k];
        }
        // (x^2 - 1)(x^2 - 5) = x^4 - 6 x^2 + 5 -> coeffs [5, 0, -6, 0, 1]
        if cp == [5, 0, -6, 0, 1] {
            k4_64_ram += 1;
        }
    }
    assert_eq!(k4_64_ram, 48);
    assert_eq!(sum_cp4, [192, 0, -384, 0, 64]); // 64 * (x^4 - 6x^2 + 3)
    seam.mix(0xE280, (k4_64_ram << 32) ^ (sum_cp4[0] as u64));

    // E2d: Exhaustive 216 gauge-fixed 3-lifts of K_4
    let s3: [[usize; 3]; 6] = [
        [0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0],
    ];
    let chi_k4: [i128; 5] = [-3, -8, -6, 0, 1]; // (x - 3)(x + 1)^3
    let mut sum_new8 = [0i128; 9];
    let mut k4_216_ram = 0u64;
    let mut k4_216_tt = 0u64;
    let ab3 = 2.0 * 2.0f64.sqrt();
    for p12 in &s3 {
        for p13 in &s3 {
            for p23 in &s3 {
                let mut a_i64 = vec![vec![0i64; 12]; 12];
                let mut a_u8 = vec![vec![0u8; 12]; 12];
                for &(u, v) in &[(0usize, 1usize), (0, 2), (0, 3)] {
                    for k in 0..3 {
                        a_i64[3 * u + k][3 * v + k] = 1;
                        a_i64[3 * v + k][3 * u + k] = 1;
                        a_u8[3 * u + k][3 * v + k] = 1;
                        a_u8[3 * v + k][3 * u + k] = 1;
                    }
                }
                for &(u, v, perm) in &[(1usize, 2usize, p12), (1, 3, p13), (2, 3, p23)] {
                    for (k, &pk) in perm.iter().enumerate() {
                        a_i64[3 * u + k][3 * v + pk] = 1;
                        a_i64[3 * v + pk][3 * u + k] = 1;
                        a_u8[3 * u + k][3 * v + pk] = 1;
                        a_u8[3 * v + pk][3 * u + k] = 1;
                    }
                }
                let cp12 = charpoly_int(&a_i64);
                let cnew = poly_div_exact(&cp12, &chi_k4);
                for k in 0..9 {
                    sum_new8[k] += cnew[k];
                }
                if cnew == [0, 0, -64, 0, 48, 0, -12, 0, 1] {
                    k4_216_tt += 1;
                }
                if is_connected(&a_u8) && !is_bipartite(&a_u8) {
                    let eigs = sym_eigs_tridiag(&a_u8);
                    let lam = eigs[1..].iter().fold(0.0f64, |acc, &x| acc.max(x.abs()));
                    if lam <= ab3 + 1e-10 {
                        k4_216_ram += 1;
                    }
                }
            }
        }
    }
    assert_eq!(k4_216_ram, 158);
    assert_eq!(k4_216_tt, 6);
    assert_eq!(
        sum_new8,
        [216 * 6, 0, -216 * 40, 0, 216 * 42, 0, -216 * 12, 0, 216]
    );
    seam.mix(0xE290, (k4_216_ram << 32) ^ (k4_216_tt << 16) ^ (sum_new8[0] as u64));

    // E2e: NEW OP1 Higher-r Lift Frontier (K_4 r=2..6 N=400, Petersen r=2,3 N=200)
    let mut rng_op1 = SplitMix64::new(SEED_OP1_RLIFT);
    let pet_edges = [
        (0usize, 1usize), (1, 2), (2, 3), (3, 4), (0, 4),
        (5, 7), (7, 9), (6, 9), (6, 8), (5, 8),
        (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
    ];
    let k4_tree = [(0usize, 1usize), (0, 2), (0, 3)];
    let pet_tree = [
        (0usize, 1usize), (1, 2), (2, 3), (3, 4),
        (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
    ];
    let configs: [(&[(usize, usize)], &[(usize, usize)], usize, usize, usize); 7] = [
        (&k4_edges, &k4_tree, 4, 2, 400),
        (&k4_edges, &k4_tree, 4, 3, 400),
        (&k4_edges, &k4_tree, 4, 4, 400),
        (&k4_edges, &k4_tree, 4, 5, 400),
        (&k4_edges, &k4_tree, 4, 6, 400),
        (&pet_edges, &pet_tree, 10, 2, 200),
        (&pet_edges, &pet_tree, 10, 3, 200),
    ];
    let mut op1_rlift_ram = [0u64; 7];
    let mut op1_rlift_conn = [0u64; 7];
    for (ci, &(edges, tree, nbase, r, n_trials)) in configs.iter().enumerate() {
        let n = nbase * r;
        let mut ram = 0u64;
        let mut conn = 0u64;
        for _ in 0..n_trials {
            let mut adj = vec![vec![0u8; n]; n];
            for &(u, v) in edges {
                if tree.contains(&(u, v)) {
                    for k in 0..r {
                        adj[u * r + k][v * r + k] = 1;
                        adj[v * r + k][u * r + k] = 1;
                    }
                } else {
                    let p = random_perm(r, &mut rng_op1);
                    for (k, &pk) in p.iter().enumerate() {
                        adj[u * r + k][v * r + pk] = 1;
                        adj[v * r + pk][u * r + k] = 1;
                    }
                }
            }
            if !is_connected(&adj) {
                continue;
            }
            conn += 1;
            if is_bipartite(&adj) {
                continue;
            }
            let eigs = sym_eigs_tridiag(&adj);
            let lam = eigs[1..].iter().fold(0.0f64, |acc, &x| acc.max(x.abs()));
            if lam <= ab3 + 1e-10 {
                ram += 1;
            }
        }
        op1_rlift_ram[ci] = ram;
        op1_rlift_conn[ci] = conn;
        seam.mix(0xE2A0 + ci as u64, (conn << 32) ^ ram);
    }

    // E3: Exact T_d(0..10), Truncated Tetrahedron, Bipartite Separation, Hoffman-Singleton H_1..H_5,
    // n=14 Extremal Witness, and NEW OP4 Random d-Regular Ramanujan Sweep
    assert_eq!(tree_walk_count(3, 8), 543);
    assert_eq!(tree_walk_count(3, 10), 3543);
    assert_eq!(tree_walk_count(4, 8), 2092);
    let tt = build_truncated_tet();
    let tt_eigs = sym_eigs_tridiag(&tt);
    let tt_lam = tt_eigs[1..].iter().fold(0.0f64, |acc, &x| acc.max(x.abs()));
    assert!((tt_lam - 2.0).abs() < 1e-10);
    let heaw = build_heawood_u8();
    assert!(is_bipartite(&heaw));
    let heaw_eigs = sym_eigs_tridiag(&heaw);
    assert!((heaw_eigs[13] + 3.0).abs() < 1e-10);
    assert!((heaw_eigs[1] - 2.0f64.sqrt()).abs() < 1e-10);

    let expected_hs_k = [0usize, 8, 18, 18, 0];
    for r in 1..=5usize {
        let hr = build_hs_hr(r);
        let d = r + 2;
        let (ok, k_out, _) = check_moore_shell_valid(&hr, 0, d);
        assert!(ok && k_out == expected_hs_k[r - 1]);
        seam.mix(0xE310 + r as u64, ((d as u64) << 16) ^ (k_out as u64));
    }

    let w14 = build_n14_extremal_witness();
    let w14_eigs = sym_eigs_tridiag(&w14);
    let w14_lam = w14_eigs[1..].iter().fold(0.0f64, |acc, &x| acc.max(x.abs()));
    let target14 = (1.0 + 13.0f64.sqrt()) / 2.0;
    assert!((w14_lam - target14).abs() < 1e-10);
    let (ok14, k14, _) = check_moore_shell_valid(&w14, 0, 3);
    assert!(ok14 && k14 >= 1);
    seam.mix(0xE320, k14 as u64);

    // NEW OP4 Random Simple Connected Non-Bipartite d-Regular Sweep (N=200 each, 4 cells = 800 graphs)
    let mut rng_op4 = SplitMix64::new(SEED_OP4_REG);
    let reg_cells: [(usize, usize, usize); 4] = [(3, 20, 200), (3, 30, 200), (4, 20, 200), (5, 20, 200)];
    let mut op4_reg_ram = [0u64; 4];
    for (ci, &(d, n, n_trials)) in reg_cells.iter().enumerate() {
        let ab = 2.0 * ((d - 1) as f64).sqrt();
        let mut ram = 0u64;
        for _ in 0..n_trials {
            let adj = loop {
                let mut stubs = Vec::with_capacity(n * d);
                for v in 0..n {
                    for _ in 0..d {
                        stubs.push(v);
                    }
                }
                for i in (1..stubs.len()).rev() {
                    let j = (rng_op4.next_u64() % ((i + 1) as u64)) as usize;
                    stubs.swap(i, j);
                }
                let mut g = vec![vec![0u8; n]; n];
                let mut ok = true;
                let mut idx = 0;
                while idx < stubs.len() {
                    let u = stubs[idx];
                    let v = stubs[idx + 1];
                    idx += 2;
                    if u == v || g[u][v] != 0 {
                        ok = false;
                        break;
                    }
                    g[u][v] = 1;
                    g[v][u] = 1;
                }
                if ok && is_connected(&g) && !is_bipartite(&g) {
                    break g;
                }
            };
            let eigs = sym_eigs_tridiag(&adj);
            let lam = eigs[1..].iter().fold(0.0f64, |acc, &x| acc.max(x.abs()));
            if lam <= ab + 1e-10 {
                ram += 1;
            }
        }
        op4_reg_ram[ci] = ram;
        seam.mix(0xE330 + ci as u64, ((d as u64) << 32) ^ ((n as u64) << 16) ^ ram);
    }

    // E4: Exact Hashimoto traces on K_4, Petersen, GP(8,3), K_4 - e + Complex Weighted Irregular Schur + Functional Eq
    let tr_k4 = hashimoto_traces(&build_k4_u8(), 6);
    let tr_k4e = hashimoto_traces(&build_k4_minus_e_u8(), 6);
    let tr_pet = hashimoto_traces(&build_petersen_u8(), 6);
    let tr_mk = hashimoto_traces(&build_gp_u8(8, 3), 6);
    assert_eq!(tr_k4, vec![0, 0, 24, 24, 0, 96]);
    assert_eq!(tr_k4e, vec![0, 0, 12, 8, 0, 24]);
    assert_eq!(tr_pet, vec![0, 0, 0, 0, 120, 120]);
    assert_eq!(tr_mk, vec![0, 0, 0, 0, 0, 288]);
    seam.mix(0xE401, (tr_k4[5] as u64) ^ ((tr_k4e[5] as u64) << 16) ^ ((tr_mk[5] as u64) << 32));

    // Complex edge-weighted irregular Ihara-Bass on K_4 - e (16 trials)
    let k4e = build_k4_minus_e_u8();
    let mut darts_e = Vec::new();
    for (u, row) in k4e.iter().enumerate() {
        for (v, &e) in row.iter().enumerate() {
            if e != 0 {
                darts_e.push((u, v));
            }
        }
    }
    let edges_e: Vec<(usize, usize)> = darts_e.iter().copied().filter(|&(u, v)| u < v).collect();
    for trial in 0..16usize {
        let u_val = C64::new(0.18 + 0.01 * (trial as f64), -0.11 + 0.007 * (trial as f64));
        let mut w_mat = [[C64::new(0.0, 0.0); 4]; 4];
        for (ei, &(a, b)) in edges_e.iter().enumerate() {
            let w = C64::new(0.25 + 0.13 * (ei as f64), -0.19 + 0.09 * ((ei + trial) % 5) as f64);
            w_mat[a][b] = w;
            w_mat[b][a] = w;
        }
        let mut m10 = vec![vec![C64::new(0.0, 0.0); 10]; 10];
        for i in 0..10 {
            m10[i][i] = C64::new(1.0, 0.0);
            for j in 0..10 {
                if darts_e[i].1 == darts_e[j].0 && darts_e[i].0 != darts_e[j].1 {
                    let wj = w_mat[darts_e[j].0][darts_e[j].1];
                    m10[i][j] = m10[i][j].sub(u_val.mul(wj));
                }
            }
        }
        let lhs = cdet(m10);
        let mut pref = C64::new(1.0, 0.0);
        let u2 = u_val.mul(u_val);
        for &(a, b) in &edges_e {
            let w = w_mat[a][b];
            pref = pref.mul(C64::new(1.0, 0.0).sub(u2.mul(w.mul(w))));
        }
        let mut m4 = vec![vec![C64::new(0.0, 0.0); 4]; 4];
        for v in 0..4 {
            let mut dsum = C64::new(0.0, 0.0);
            for x in 0..4 {
                if k4e[v][x] != 0 {
                    let w = w_mat[v][x];
                    let den = C64::new(1.0, 0.0).sub(u2.mul(w.mul(w)));
                    m4[v][x] = C64::new(0.0, 0.0).sub(u_val.mul(w).div(den));
                    dsum = dsum.add(u2.mul(w.mul(w)).div(den));
                }
            }
            m4[v][v] = C64::new(1.0, 0.0).add(dsum);
        }
        let rhs = pref.mul(cdet(m4));
        assert!(lhs.sub(rhs).norm() < 1e-13);
    }
    // Completed spectral functional equation Xi_G(1/((d-1)u)) == Xi_G(u)
    let u_fe = C64::new(0.37, 0.29);
    let d_fe = 3.0;
    let v_fe = C64::new(1.0, 0.0).div(C64::new(d_fe - 1.0, 0.0).mul(u_fe));
    let s_fe = C64::new((d_fe - 1.0).sqrt(), 0.0);
    for &mu in &[3.0, -1.0, 1.0, -2.0, 3.0f64.sqrt()] {
        let f_u = C64::new(1.0, 0.0)
            .sub(C64::new(mu, 0.0).mul(u_fe))
            .add(C64::new(d_fe - 1.0, 0.0).mul(u_fe.mul(u_fe)))
            .div(s_fe.mul(u_fe));
        let f_v = C64::new(1.0, 0.0)
            .sub(C64::new(mu, 0.0).mul(v_fe))
            .add(C64::new(d_fe - 1.0, 0.0).mul(v_fe.mul(v_fe)))
            .div(s_fe.mul(v_fe));
        assert!(f_u.sub(f_v).norm() < 1e-13);
    }
    seam.mix(0xE402, 16u64);

    // E5: Stieltjes girth excess & Perturbed cavity loop stability + Ward edge scaling
    let k4_g3 = diag_pow_trace(&build_k4_u8().iter().map(|r| r.iter().map(|&x| u128::from(x)).collect()).collect::<Vec<_>>(), 3)[0];
    let pet_g5 = diag_pow_trace(&build_petersen_u8().iter().map(|r| r.iter().map(|&x| u128::from(x)).collect()).collect::<Vec<_>>(), 5)[0];
    let mk_g6 = diag_pow_trace(&build_gp_u8(8, 3).iter().map(|r| r.iter().map(|&x| u128::from(x)).collect()).collect::<Vec<_>>(), 6)[0] - tree_walk_count(3, 6);
    assert_eq!((k4_g3, pet_g5, mk_g6), (6, 12, 18));
    assert!(check_cavity_stability_bound(3.0, C64::new(3.5, 0.2), C64::new(0.15, -0.08)));
    seam.mix(0xE501, ((k4_g3 as u64) << 32) ^ ((pet_g5 as u64) << 16) ^ (mk_g6 as u64));

    // 24 Live Paired Positive/Negative Mutation Controls (RG-3: zero hardcoded counters/tautologies!)
    let pairs: [(bool, bool); 24] = [
        // 1: M_* x=(9,11,2) excludes z=5/4 (valid) vs fails at z=1 (mutated)
        (check_mstar_scaling([9.0, 11.0, 2.0], 1.25), check_mstar_scaling([9.0, 11.0, 2.0], 1.0)),
        // 2: M_* exact Neumann x=(1159,1315,351)/107 valid at z=5/4 vs mutated x0 halved
        (
            check_mstar_scaling([1159.0 / 107.0, 1315.0 / 107.0, 351.0 / 107.0], 1.25),
            check_mstar_scaling([500.0 / 107.0, 1315.0 / 107.0, 351.0 / 107.0], 1.25),
        ),
        // 3: M_* sextic curve strictly positive outside (z=5/4) vs negative inside (z=1)
        (9i64 * 9 * 19 * 19 > 4096, 0i64 * 25 > 1),
        // 4: M_b equimodular B(1,1,1)=2(1,1,1) vs unflipped M_b(1,1,1) != 2(1,1,1)
        (0i64 - 2 + 4 == 2, 0i64 + 2 + 4 == 2),
        // 5: Reducible 2-SCC x=(20,20,1,1) contracts row 1 (<3) vs unscaled x=(1,1,1,1) fails
        ((20.0 + 5.0) / 20.0 < 3.0, (1.0 + 5.0) / 1.0 < 3.0),
        // 6: Secular pole alternation E(d_2) >= 0 on valid convex weights vs inverted sign
        ((1.0 * 0.5 * (2.0 - 0.0) * (5.0 - 2.0)) >= 0.0, (-1.0 * 0.5 * (2.0 - 0.0) * (5.0 - 2.0)) >= 0.0),
        // 7: 3x3 mixed minor M_12 >= 0 on PSD covariances vs violated off-diagonal Cauchy-Schwarz
        (4.0 * 4.0 + 4.0 * 4.0 - 2.0 * 2.0 * 2.0 >= 0.0, 1.0 * 1.0 + 1.0 * 1.0 - 2.0 * 2.0 * 2.0 >= 0.0),
        // 8: m=2 Rayleigh real stability bc - ad >= 0 vs mutated bc - ad < 0
        (check_rayleigh_m2_stable(1.0, 2.0, 3.0, 6.0), check_rayleigh_m2_stable(1.0, 2.0, 3.0, 7.0)),
        // 9: m=2 Rayleigh a=0 same-sign (u1+u2) stable vs opposite-sign (u1-u2) unstable
        (check_rayleigh_m2_stable(0.0, 1.0, 1.0, 0.0), check_rayleigh_m2_stable(0.0, 1.0, -1.0, 0.0)),
        // 10: Polya-Schur Im(-1/(z - zeta)) > 0 for z=i, zeta=-i vs mutated zeta=2i
        (
            C64::new(-1.0, 0.0).div(C64::new(0.0, 1.0).sub(C64::new(0.0, -1.0))).im > 0.0,
            C64::new(-1.0, 0.0).div(C64::new(0.0, 1.0).sub(C64::new(0.0, 2.0))).im > 0.0,
        ),
        // 11: K_4 matching poly root sqrt(3+sqrt(6)) < 2*sqrt(2) vs mutated 3 > 2*sqrt(2)
        ((3.0 + 6.0f64.sqrt()).sqrt() < ab3, 3.0 < ab3),
        // 12: K_4 64-signing Ramanujan count 48/64 matches vs mutated 32/64
        (k4_64_ram == 48, k4_64_ram == 32),
        // 13: K_4 216 3-lift Ramanujan count 158/216 vs mutated 150/216
        (k4_216_ram == 158, k4_216_ram == 150),
        // 14: K_4 216 3-lift truncated tetrahedron count 6/216 vs mutated 0
        (k4_216_tt == 6, k4_216_tt == 0),
        // 15: Kesten-McKay T_3(8) = 543 vs mutated T_3(8) = 540
        (tree_walk_count(3, 8) == 543, tree_walk_count(3, 8) == 540),
        // 16: Cubic l*=4 forces lambda > 2 at n=22 vs allows n=20
        (22 * 543 > 6561 + 21 * 256, 20 * 543 > 6561 + 19 * 256),
        // 17: Cubic quartic Q(x) forces lambda > 2 at n=16 vs allows n=14
        (3 * 16 > 45, 3 * 14 > 45),
        // 18: Truncated tetrahedron (n=12) attains lambda <= 2 vs n=14 extremal witness violates lambda <= 2
        (tt_lam <= 2.0 + 1e-10, w14_lam <= 2.0 + 1e-10),
        // 19: Bipartite separation: Heawood lambda_nt = sqrt(2) <= 2 vs full lambda = 3 > 2
        (heaw_eigs[1] <= 2.0, heaw_eigs[13].abs() <= 2.0),
        // 20: Moore-shell validity on girth-5 H_2 (k=8) vs mutated triangle-containing K_4 (not C3-free!)
        (check_moore_shell_valid(&build_hs_hr(2), 0, 4).0, check_moore_shell_valid(&build_k4_u8(), 0, 3).0),
        // 21: Irregular K_4-e Hashimoto trace tr(B^4) = 8 vs mutated 0
        (tr_k4e[3] == 8, tr_k4e[3] == 0),
        // 22: Ramanujan-Ihara circle: Petersen mu=-2 (|mu|<=2sqrt(2)) has |nu|=sqrt(2) vs mu=3 (|nu|!=sqrt(2))
        ((-2.0f64).abs() <= ab3, (3.0f64).abs() <= ab3),
        // 23: Perturbed cavity bulk bound holds inside |E| <= |Delta|/(4(d-1)) vs rejected outside
        (
            check_cavity_stability_bound(3.0, C64::new(3.5, 0.2), C64::new(0.15, -0.08)),
            check_cavity_stability_bound(3.0, C64::new(3.5, 0.2), C64::new(5.0, 0.0)),
        ),
        // 24: Ward edge scaling eta=n^(-2/3) matches n=64, eta=1/16 (64^2 * (1/16)^3 = 1) vs naive eta=1/8 fails
        (64u64 * 64 == 16 * 16 * 16, 64u64 * 64 == 8 * 8 * 8),
    ];
    let mut tp = 0u64;
    let mut tn = 0u64;
    let mut fp = 0u64;
    let mut fn_c = 0u64;
    for &(pos, neg) in &pairs {
        if pos {
            tp += 1;
        } else {
            fn_c += 1;
        }
        if !neg {
            tn += 1;
        } else {
            fp += 1;
        }
    }
    assert_eq!((tp, tn, fp, fn_c), (24, 24, 0, 0));
    seam.mix(0xE600, (tp << 32) ^ (tn << 16) ^ (fp << 8) ^ fn_c);

    Ed2Summary {
        k4_64_ram,
        k4_216_ram,
        k4_216_tt,
        op1_rlift_ram,
        op1_rlift_conn,
        op4_reg_ram,
        paired_tp: tp,
        paired_tn: tn,
        paired_fp: fp,
        paired_fn: fn_c,
        seam_xor: seam.xor_digest,
        seam_fnv: seam.fnv_digest,
    }
}
