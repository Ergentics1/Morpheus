// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Paper #21 Open Problems 1-3 Deterministic Cross-Plane Verification Suite (`SEAM_P21_OP`):
//! - OP1: Exhaustive spanning-tree-normalized K_4 r-lift census (r = 2, 3, 4; 8 + 216 + 13,824
//!   lifts via simultaneous I_4 (x) P_g conjugacy-class symmetry), single-edge Hermitian twist
//!   threshold law g_theta(2*sqrt(2)), and explicit 20-vertex non-Abelian r = 5 witness.
//! - OP2: Universal n >= 16 cubic quartic-moment spectral floor (5n - 27 > 4(n - 3)) and exact
//!   sqrt(5) extremal plateau across n = 16, 18, 20 (G_16^*, G_18^*, Dodecahedron: exact integer
//!   minimal-polynomial annihilation, A^2 v = 5 v eigenvectors, and +/-sqrt(5) Cholesky locks).
//! - OP3: Complex Hermitian spectral resolvent two-sided inverse, First Resolvent Identity,
//!   row-wise and tracial Ward identities, deterministic edge exclusion + pole negative control,
//!   k-point (k = 3, 4) loop-hierarchy recursion, and exact uniform-measure L^{2p} (p = 1..4)
//!   probabilistic edge-rigidity verification over all 216 r = 3 lifts of K_4.

use crate::SeamAccumulator;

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
    fn norm2(self) -> f64 {
        self.re * self.re + self.im * self.im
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

pub struct Op123Summary {
    pub r2_conn: u64,
    pub r2_ram: u64,
    pub r3_conn: u64,
    pub r3_ram: u64,
    pub r4_conn: u64,
    pub r4_ram: u64,
    pub pos_fail_le4: u64,
    pub twist_mask: u64,
    pub r5_rayleigh_num: u64,
    pub r5_rayleigh_den: u64,
    pub op2_orders_checked: u64,
    pub op2_tr4: [u64; 3],
    pub op3_ward_checks: u64,
    pub op3_mid_hits: u64,
    pub op3_edge_hits: u64,
    pub op3_max_ward_res: f64,
    pub op3_max_loop_res: f64,
    pub seam_xor: u64,
    pub seam_fnv: u64,
}

const ADJ_R5: [[usize; 3]; 20] = [
    [5, 10, 15], [6, 11, 16], [7, 12, 17], [8, 13, 18], [9, 14, 19],
    [0, 11, 15], [1, 10, 17], [2, 13, 16], [3, 12, 19], [4, 14, 18],
    [0, 6, 15],  [1, 5, 16],  [2, 8, 17],  [3, 7, 18],  [4, 9, 19],
    [0, 5, 10],  [1, 7, 11],  [2, 6, 12],  [3, 9, 13],  [4, 8, 14],
];

const V5: [i64; 20] = [
    -5, -3, 0, 3, 5,
    -5, -3, 0, 3, 5,
    -5, -4, 1, 2, 5,
    -5, -2, -1, 4, 5,
];

const ADJ16: [[usize; 3]; 16] = [
    [3, 8, 14],  [2, 3, 4],   [1, 3, 13],  [0, 1, 2],
    [1, 5, 6],   [4, 10, 11], [4, 8, 9],   [9, 11, 15],
    [0, 6, 9],   [6, 7, 8],   [5, 11, 13], [5, 7, 10],
    [13, 14, 15],[2, 10, 12], [0, 12, 15], [7, 12, 14],
];

const V16: [i64; 16] = [0, 0, -1, -1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0];

const ADJ18: [[usize; 3]; 18] = [
    [6, 7, 16],  [12, 13, 17],[14, 15, 17],[5, 7, 12],
    [5, 8, 9],   [3, 4, 14],  [0, 7, 11],  [0, 3, 6],
    [4, 9, 16],  [4, 8, 10],  [9, 11, 13], [6, 10, 15],
    [1, 3, 13],  [1, 10, 12], [2, 5, 15],  [2, 11, 14],
    [0, 8, 17],  [1, 2, 16],
];

const V18: [i64; 18] = [-3, -1, 1, -3, 2, 3, -4, -2, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0];

const ADJ20: [[usize; 3]; 20] = [
    [10, 12, 16],[15, 17, 18],[3, 5, 18],  [2, 10, 17],
    [5, 6, 19],  [2, 4, 11],  [4, 7, 8],   [6, 11, 12],
    [6, 9, 13],  [8, 15, 19], [0, 3, 11],  [5, 7, 10],
    [0, 7, 13],  [8, 12, 14], [13, 15, 16],[1, 9, 14],
    [0, 14, 17], [1, 3, 16],  [1, 2, 19],  [4, 9, 18],
];

const V20: [i64; 20] = [0, 1, 0, 0, 0, -1, 0, -1, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0];

fn cholesky_pd(mat: &[Vec<f64>]) -> bool {
    let n = mat.len();
    let mut l = vec![vec![0.0_f64; n]; n];
    for i in 0..n {
        for j in 0..=i {
            let mut s = mat[i][j];
            for k in 0..j {
                s -= l[i][k] * l[j][k];
            }
            if i == j {
                if s <= 0.0 || !s.is_finite() {
                    return false;
                }
                l[i][j] = s.sqrt();
            } else {
                l[i][j] = s / l[j][j];
            }
        }
    }
    true
}

fn check_cubic_bounds(adj: &[[usize; 3]], bound: f64) -> (bool, bool) {
    let n = adj.len();
    let shift = 3.0 / (n as f64);
    let mut mp = vec![vec![shift; n]; n];
    let mut mn = vec![vec![-shift; n]; n];
    for i in 0..n {
        mp[i][i] += bound;
        mn[i][i] += bound;
        for &j in &adj[i] {
            mp[i][j] -= 1.0;
            mn[i][j] += 1.0;
        }
    }
    (cholesky_pd(&mp), cholesky_pd(&mn))
}

fn is_connected_cubic(adj: &[[usize; 3]]) -> bool {
    let n = adj.len();
    let mut seen = vec![false; n];
    let mut stack = vec![0usize];
    seen[0] = true;
    let mut cnt = 1usize;
    while let Some(u) = stack.pop() {
        for &v in &adj[u] {
            if !seen[v] {
                seen[v] = true;
                cnt += 1;
                stack.push(v);
            }
        }
    }
    cnt == n
}

fn is_bipartite_cubic(adj: &[[usize; 3]]) -> bool {
    let n = adj.len();
    let mut color = vec![0i8; n];
    for start in 0..n {
        if color[start] != 0 {
            continue;
        }
        color[start] = 1;
        let mut stack = vec![start];
        while let Some(u) = stack.pop() {
            let cu = color[u];
            for &v in &adj[u] {
                if color[v] == 0 {
                    color[v] = -cu;
                    stack.push(v);
                } else if color[v] == cu {
                    return false;
                }
            }
        }
    }
    true
}

fn check_cubic_simple_symm(adj: &[[usize; 3]]) {
    let n = adj.len();
    let mut mat = vec![vec![0i64; n]; n];
    for (i, nbrs) in adj.iter().enumerate() {
        assert!(nbrs[0] != nbrs[1] && nbrs[0] != nbrs[2] && nbrs[1] != nbrs[2]);
        for &j in nbrs {
            assert!(j < n && j != i);
            mat[i][j] += 1;
        }
    }
    for i in 0..n {
        let mut deg = 0i64;
        for j in 0..n {
            assert_eq!(mat[i][j], mat[j][i]);
            assert!(mat[i][j] == 0 || mat[i][j] == 1);
            deg += mat[i][j];
        }
        assert_eq!(deg, 3);
    }
}

fn gen_perms(r: usize) -> Vec<[usize; 4]> {
    let mut out = Vec::new();
    let mut a = [0usize, 1, 2, 3];
    fn rec(k: usize, r: usize, a: &mut [usize; 4], out: &mut Vec<[usize; 4]>) {
        if k == r {
            out.push(*a);
            return;
        }
        for i in k..r {
            a.swap(k, i);
            rec(k + 1, r, a, out);
            a.swap(k, i);
        }
    }
    rec(0, r, &mut a, &mut out);
    out
}

fn k4_lift_census(r: usize, reps: &[([usize; 4], u64)]) -> (u64, u64, u64, u64) {
    let perms = gen_perms(r);
    let n = 4 * r;
    let bound = 8.0_f64.sqrt() + 1.0e-11;
    let mut conn = 0u64;
    let mut ram = 0u64;
    let mut pos_fail = 0u64;
    let mut neg_fail = 0u64;
    let mut adj = vec![[0usize; 3]; n];
    let mut deg = vec![0usize; n];
    for &(p1, w) in reps {
        for &p2 in &perms {
            for &p3 in &perms {
                deg.fill(0);
                let mut add_edge = |a: usize, b: usize| {
                    adj[a][deg[a]] = b;
                    deg[a] += 1;
                    adj[b][deg[b]] = a;
                    deg[b] += 1;
                };
                for s in 0..r {
                    add_edge(s, r + s);
                    add_edge(s, 2 * r + s);
                    add_edge(s, 3 * r + s);
                    add_edge(r + s, 2 * r + p1[s]);
                    add_edge(r + s, 3 * r + p2[s]);
                    add_edge(2 * r + s, 3 * r + p3[s]);
                }
                if is_connected_cubic(&adj) {
                    conn += w;
                    let (pok, nok) = check_cubic_bounds(&adj, bound);
                    if !pok {
                        pos_fail += w;
                    }
                    if !nok {
                        neg_fail += w;
                    }
                    if pok && nok {
                        ram += w;
                    }
                }
            }
        }
    }
    (conn, ram, pos_fail, neg_fail)
}

fn cdet_4x4(mut a: [[C64; 4]; 4]) -> C64 {
    let mut det = C64::new(1.0, 0.0);
    for i in 0..4 {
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
        let d = a[i][i];
        for r in (i + 1)..4 {
            let f = a[r][i].div(d);
            for c in i..4 {
                a[r][c] = a[r][c].sub(f.mul(a[i][c]));
            }
        }
    }
    det
}

fn mm_int(a: &[Vec<i64>], b: &[Vec<i64>]) -> Vec<Vec<i64>> {
    let n = a.len();
    let mut c = vec![vec![0i64; n]; n];
    for i in 0..n {
        for k in 0..n {
            let aik = a[i][k];
            if aik == 0 {
                continue;
            }
            for j in 0..n {
                c[i][j] += aik * b[k][j];
            }
        }
    }
    c
}

fn cinv(mat: &[Vec<C64>]) -> Vec<Vec<C64>> {
    let n = mat.len();
    let mut aug = vec![vec![C64::new(0.0, 0.0); 2 * n]; n];
    for i in 0..n {
        for j in 0..n {
            aug[i][j] = mat[i][j];
        }
        aug[i][n + i] = C64::new(1.0, 0.0);
    }
    for i in 0..n {
        let mut piv = i;
        let mut best = aug[i][i].norm();
        for (r, row) in aug.iter().enumerate().skip(i + 1) {
            let v = row[i].norm();
            if v > best {
                best = v;
                piv = r;
            }
        }
        assert!(best > 1.0e-15, "singular resolvent matrix");
        if piv != i {
            aug.swap(i, piv);
        }
        let d = aug[i][i];
        for c in 0..(2 * n) {
            aug[i][c] = aug[i][c].div(d);
        }
        for r in 0..n {
            if r != i {
                let f = aug[r][i];
                for c in 0..(2 * n) {
                    let v = f.mul(aug[i][c]);
                    aug[r][c] = aug[r][c].sub(v);
                }
            }
        }
    }
    let mut inv = vec![vec![C64::new(0.0, 0.0); n]; n];
    for i in 0..n {
        for j in 0..n {
            inv[i][j] = aug[i][n + j];
        }
    }
    inv
}

fn cmm(a: &[Vec<C64>], b: &[Vec<C64>]) -> Vec<Vec<C64>> {
    let n = a.len();
    let mut c = vec![vec![C64::new(0.0, 0.0); n]; n];
    for i in 0..n {
        for k in 0..n {
            let aik = a[i][k];
            for j in 0..n {
                c[i][j] = c[i][j].add(aik.mul(b[k][j]));
            }
        }
    }
    c
}

fn ctrace(a: &[Vec<C64>]) -> C64 {
    let mut s = C64::new(0.0, 0.0);
    for (i, row) in a.iter().enumerate() {
        s = s.add(row[i]);
    }
    s
}

fn resolvent(h: &[Vec<C64>], z: C64) -> Vec<Vec<C64>> {
    let n = h.len();
    let mut m = h.to_vec();
    for (i, row) in m.iter_mut().enumerate().take(n) {
        row[i] = row[i].sub(z);
    }
    cinv(&m)
}

fn kesten_mckay_d3(z: C64) -> C64 {
    let z2 = z.mul(z);
    let mut sq = z2.sub(C64::new(8.0, 0.0)).sqrt();
    if sq.im < 0.0 {
        sq = C64::new(-sq.re, -sq.im);
    }
    let denom = C64::new(2.0, 0.0).mul(C64::new(9.0, 0.0).sub(z2));
    let neg_z = C64::new(-z.re, -z.im);
    let cand1 = neg_z.add(C64::new(3.0, 0.0).mul(sq)).div(denom);
    if cand1.im >= 0.0 {
        cand1
    } else {
        neg_z.sub(C64::new(3.0, 0.0).mul(sq)).div(denom)
    }
}

pub fn run_op123_suite() -> Op123Summary {
    let mut seam = SeamAccumulator::new();

    // =========================================================================
    // OP1: Exact K_4 r=2,3,4 lift census + single-edge twist + r=5 witness
    // =========================================================================
    let reps2: [([usize; 4], u64); 2] = [([0, 1, 2, 3], 1), ([1, 0, 2, 3], 1)];
    let reps3: [([usize; 4], u64); 3] = [
        ([0, 1, 2, 3], 1),
        ([1, 0, 2, 3], 3),
        ([1, 2, 0, 3], 2),
    ];
    let reps4: [([usize; 4], u64); 5] = [
        ([0, 1, 2, 3], 1),
        ([1, 0, 2, 3], 6),
        ([1, 0, 3, 2], 3),
        ([1, 2, 0, 3], 8),
        ([1, 2, 3, 0], 6),
    ];
    let (r2_conn, r2_ram, r2_pf, r2_nf) = k4_lift_census(2, &reps2);
    let (r3_conn, r3_ram, r3_pf, r3_nf) = k4_lift_census(3, &reps3);
    let (r4_conn, r4_ram, r4_pf, r4_nf) = k4_lift_census(4, &reps4);
    assert_eq!((r2_conn, r2_ram, r2_pf, r2_nf), (7, 6, 0, 1));
    assert_eq!((r3_conn, r3_ram, r3_pf, r3_nf), (194, 158, 0, 36));
    assert_eq!((r4_conn, r4_ram, r4_pf, r4_nf), (12858, 11808, 0, 1050));
    // Exact non-monotonic finite-r peak chain: 158/194 < 6/7 < 11808/12858
    assert!(r3_ram * r2_conn < r2_ram * r3_conn);
    assert!(r2_ram * r4_conn < r4_ram * r2_conn);
    seam.mix(0x0F10_0002, (r2_conn << 32) ^ (r2_ram << 16) ^ (r2_pf << 8) ^ r2_nf);
    seam.mix(0x0F10_0003, (r3_conn << 32) ^ (r3_ram << 16) ^ (r3_pf << 8) ^ r3_nf);
    seam.mix(0x0F10_0004, (r4_conn << 32) ^ (r4_ram << 16) ^ (r4_pf << 8) ^ r4_nf);

    // OP1b: Single-edge Hermitian twist threshold law g_theta(2*sqrt(2))
    let x_edge = 8.0_f64.sqrt();
    let mut twist_mask = 0u64;
    for (idx, &r) in [2u64, 3, 4, 5, 6].iter().enumerate() {
        let theta = (2.0 * std::f64::consts::PI) / (r as f64);
        let c = theta.cos();
        let s = theta.sin();
        let g_val = 3.0 * x_edge - 7.0 - 4.0 * c;
        let g_cubic = x_edge.powi(3) - x_edge.powi(2) - 5.0 * x_edge + 1.0 - 4.0 * c;
        assert!((g_val - g_cubic).abs() < 1.0e-12);
        let expected_det = (x_edge + 1.0) * g_cubic;
        let neg1 = C64::new(-1.0, 0.0);
        let xd = C64::new(x_edge, 0.0);
        let mat = [
            [xd, C64::new(-c, -s), neg1, neg1],
            [C64::new(-c, s), xd, neg1, neg1],
            [neg1, neg1, xd, neg1],
            [neg1, neg1, neg1, xd],
        ];
        let det = cdet_4x4(mat);
        assert!((det.re - expected_det).abs() < 1.0e-11 && det.im.abs() < 1.0e-11);
        if g_val > 0.0 {
            twist_mask |= 1u64 << idx;
        }
    }
    assert_eq!(twist_mask, 0b0_1111);
    seam.mix(0x0F11_0000, twist_mask);

    // OP1c: Explicit 20-vertex non-Abelian r = 5 witness
    check_cubic_simple_symm(&ADJ_R5);
    assert!(is_connected_cubic(&ADJ_R5));
    let sum_v5: i64 = V5.iter().sum();
    assert_eq!(sum_v5, 0);
    let mut v5_norm2 = 0i64;
    let mut v5_av = 0i64;
    for i in 0..20 {
        v5_norm2 += V5[i] * V5[i];
        let mut av = 0i64;
        for &j in &ADJ_R5[i] {
            av += V5[j];
        }
        v5_av += V5[i] * av;
    }
    assert_eq!(v5_av, 790);
    assert_eq!(v5_norm2, 278);
    assert!(v5_av * v5_av > 8 * v5_norm2 * v5_norm2);
    let (r5_pok, r5_nok) = check_cubic_bounds(&ADJ_R5, 8.0_f64.sqrt() + 1.0e-11);
    assert!(!r5_pok && r5_nok);
    seam.mix(0x0F12_0005, ((v5_av as u64) << 32) ^ ((v5_norm2 as u64) << 1) ^ 1u64);

    // =========================================================================
    // OP2: Universal n >= 16 quartic floor + exact n = 16, 18, 20 sqrt(5) plateau
    // =========================================================================
    let mut op2_orders = 0u64;
    let mut n_cur = 16u64;
    while n_cur <= 64 {
        assert!(5 * n_cur - 27 > 4 * (n_cur - 3));
        op2_orders += 1;
        n_cur += 2;
    }
    assert_eq!(op2_orders, 25);
    seam.mix(0x0F20_0000, op2_orders);

    let sqrt5 = 5.0_f64.sqrt();
    let mut op2_tr4 = [0u64; 3];
    let graphs_op2: [(&[[usize; 3]], &[i64], i64, i64); 3] = [
        (&ADJ16, &V16, 6, -2),
        (&ADJ18, &V18, 78, 110),
        (&ADJ20, &V20, 6, 0),
    ];
    for (idx, &(adj, vec_w, exp_vv, exp_av)) in graphs_op2.iter().enumerate() {
        let n = adj.len();
        check_cubic_simple_symm(adj);
        assert!(is_connected_cubic(adj));
        assert!(!is_bipartite_cubic(adj));
        let mut a = vec![vec![0i64; n]; n];
        for (i, nbrs) in adj.iter().enumerate() {
            for &j in nbrs {
                a[i][j] = 1;
            }
        }
        let a2 = mm_int(&a, &a);
        let a3 = mm_int(&a2, &a);
        let a4 = mm_int(&a2, &a2);
        let tr2: i64 = (0..n).map(|i| a2[i][i]).sum();
        let tr4: i64 = (0..n).map(|i| a4[i][i]).sum();
        assert_eq!(tr2, 3 * (n as i64));
        assert_eq!(tr4, 15 * (n as i64));
        op2_tr4[idx] = tr4 as u64;

        // Exact factored integer minimal polynomial check: L(A) * R(A) == 0
        let mut lhs = vec![vec![0i64; n]; n];
        let mut rhs = vec![vec![0i64; n]; n];
        for i in 0..n {
            for j in 0..n {
                let id = if i == j { 1i64 } else { 0i64 };
                if n == 16 {
                    lhs[i][j] = a3[i][j] - 3 * a2[i][j] - a[i][j] + 3 * id;
                    rhs[i][j] = a2[i][j] - 5 * id;
                } else if n == 18 {
                    lhs[i][j] = a3[i][j] - 2 * a2[i][j] - 3 * a[i][j];
                    rhs[i][j] = a4[i][j] - 8 * a2[i][j] + 15 * id;
                } else {
                    lhs[i][j] = a3[i][j] - 2 * a2[i][j] - 5 * a[i][j] + 6 * id;
                    rhs[i][j] = a3[i][j] - 5 * a[i][j];
                }
            }
        }
        let prod = mm_int(&lhs, &rhs);
        for row in &prod {
            for &entry in row {
                assert_eq!(entry, 0, "OP2 minimal polynomial annihilation failed");
            }
        }

        // Exact A^2 v = 5 v eigenvector witness on 1^perp
        let sum_v: i64 = vec_w.iter().sum();
        assert_eq!(sum_v, 0);
        let mut vv = 0i64;
        let mut av_dot = 0i64;
        for i in 0..n {
            vv += vec_w[i] * vec_w[i];
            let mut av = 0i64;
            let mut a2v = 0i64;
            for j in 0..n {
                av += a[i][j] * vec_w[j];
                a2v += a2[i][j] * vec_w[j];
            }
            assert_eq!(a2v, 5 * vec_w[i]);
            av_dot += vec_w[i] * av;
        }
        assert_eq!(vv, exp_vv);
        assert_eq!(av_dot, exp_av);

        // Exact +/-sqrt(5) plateau upper & lower Cholesky locks
        let (up_p, up_n) = check_cubic_bounds(adj, sqrt5 + 1.0e-11);
        let (dn_p, dn_n) = check_cubic_bounds(adj, sqrt5 - 1.0e-6);
        assert!(up_p && up_n && !dn_p && !dn_n);

        seam.mix(
            0x0F21_0000 + (n as u64),
            ((tr4 as u64) << 32) ^ ((vv as u64) << 16) ^ ((av_dot as u64) & 0xffff),
        );
    }

    // =========================================================================
    // OP3: Hermitian resolvent, Ward identities, edge exclusion, k-point loops, L^{2p}
    // =========================================================================
    let mut h_k4 = vec![vec![C64::new(0.0, 0.0); 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            if i != j {
                h_k4[i][j] = C64::new(1.0, 0.0);
            }
        }
    }
    let theta5 = 2.0 * std::f64::consts::PI / 5.0;
    let mut h_twist = h_k4.clone();
    h_twist[0][1] = C64::new(theta5.cos(), theta5.sin());
    h_twist[1][0] = C64::new(theta5.cos(), -theta5.sin());

    let mut h_g16 = vec![vec![C64::new(0.0, 0.0); 16]; 16];
    for (i, nbrs) in ADJ16.iter().enumerate() {
        for &j in nbrs {
            h_g16[i][j] = C64::new(1.0, 0.0);
        }
    }

    let z1 = C64::new(2.6, 0.05);
    let z2 = C64::new(2.5, 0.15);
    let z3 = C64::new(-2.6, 0.10);
    let z4 = C64::new(0.3, 0.25);

    let mut max_ward_res = 0.0_f64;
    let mut max_loop_res = 0.0_f64;
    let mut ward_checks = 0u64;

    for h in [&h_k4, &h_twist, &h_g16] {
        let n = h.len();
        let g1 = resolvent(h, z1);
        let g2 = resolvent(h, z2);
        let g3 = resolvent(h, z3);
        let g4 = resolvent(h, z4);

        // Two-sided inverse
        let mut hz1 = h.clone();
        for (i, row) in hz1.iter_mut().enumerate().take(n) {
            row[i] = row[i].sub(z1);
        }
        let prod_r = cmm(&hz1, &g1);
        let prod_l = cmm(&g1, &hz1);
        let mut inv_err = 0.0_f64;
        for i in 0..n {
            for j in 0..n {
                let id = if i == j { C64::new(1.0, 0.0) } else { C64::new(0.0, 0.0) };
                inv_err = inv_err.max(prod_r[i][j].sub(id).norm());
                inv_err = inv_err.max(prod_l[i][j].sub(id).norm());
            }
        }
        assert!(inv_err < 1.0e-11);
        ward_checks += 1;

        // First Resolvent Identity: G(z1) - G(z2) == (z1 - z2) G(z1) G(z2)
        let g12 = cmm(&g1, &g2);
        let dz = z1.sub(z2);
        let mut fri_err = 0.0_f64;
        for i in 0..n {
            for j in 0..n {
                let diff = g1[i][j].sub(g2[i][j]).sub(dz.mul(g12[i][j]));
                fri_err = fri_err.max(diff.norm());
            }
        }
        assert!(fri_err < 1.0e-11);
        ward_checks += 1;

        // Row-wise & tracial Ward identities
        let mut total_sq = 0.0_f64;
        for j in 0..n {
            let mut row_sq = 0.0_f64;
            for k in 0..n {
                row_sq += g1[j][k].norm2();
            }
            total_sq += row_sq;
            let row_err = (row_sq - g1[j][j].im / z1.im).abs();
            max_ward_res = max_ward_res.max(row_err);
        }
        let m1 = ctrace(&g1).div(C64::new(n as f64, 0.0));
        let tr_err = (total_sq / (n as f64) - m1.im / z1.im).abs();
        max_ward_res = max_ward_res.max(tr_err);
        assert!(max_ward_res < 1.0e-11);
        ward_checks += 2;

        // 3-point & 4-point loop-hierarchy recursion
        let g13 = cmm(&g1, &g3);
        let g23 = cmm(&g2, &g3);
        let g123 = cmm(&g12, &g3);
        let lhs3 = ctrace(&g123);
        let rhs3 = ctrace(&g13).sub(ctrace(&g23)).div(dz);
        max_loop_res = max_loop_res.max(lhs3.sub(rhs3).norm());

        let g134 = cmm(&g13, &g4);
        let g234 = cmm(&g23, &g4);
        let g1234 = cmm(&g123, &g4);
        let lhs4 = ctrace(&g1234);
        let rhs4 = ctrace(&g134).sub(ctrace(&g234)).div(dz);
        max_loop_res = max_loop_res.max(lhs4.sub(rhs4).norm());
        assert!(max_loop_res < 1.0e-11);
        ward_checks += 2;
    }

    // Deterministic edge exclusion on G_16^* at E=2.6 (outside spec) vs E=3.0 (eigenvalue)
    let m_g16_out = ctrace(&resolvent(&h_g16, C64::new(2.6, 0.05))).div(C64::new(16.0, 0.0));
    let m_g16_in = ctrace(&resolvent(&h_g16, C64::new(3.0, 0.05))).div(C64::new(16.0, 0.0));
    let pole_floor = 1.0 / (16.0 * 0.05);
    assert!(m_g16_out.im < pole_floor);
    assert!(m_g16_in.im >= pole_floor);
    ward_checks += 2;
    assert_eq!(ward_checks, 20);
    seam.mix(0x0F30_0000, (3u64 << 32) ^ ward_checks);

    // OP3b: Exact finite-probability-space L^{2p} (p=1..4) rigidity on all 216 r=3 K_4 lifts
    let z_prob = C64::new(2.86, 0.05);
    let m_km = kesten_mckay_d3(z_prob);
    let m_det = C64::new(11.0 / 12.0, 0.0)
        .mul(m_km)
        .add(C64::new(1.0 / 12.0, 0.0).div(C64::new(3.0, 0.0).sub(z_prob)));
    let thr_12 = 1.0 / (12.0 * 0.05);
    let eps_edge = thr_12 - m_det.im;
    assert!(eps_edge > 1.0);
    let eps_mid = 0.20_f64;

    let perms3 = gen_perms(3);
    let mut edge_hits = 0u64;
    let mut mid_hits = 0u64;
    let mut moments = [0.0_f64; 4];
    for &(p1, w) in &reps3 {
        for &p2 in &perms3 {
            for &p3 in &perms3 {
                let mut h12 = vec![vec![C64::new(0.0, 0.0); 12]; 12];
                for s in 0..3 {
                    let mut set_e = |a: usize, b: usize| {
                        h12[a][b] = C64::new(1.0, 0.0);
                        h12[b][a] = C64::new(1.0, 0.0);
                    };
                    set_e(s, 3 + s);
                    set_e(s, 6 + s);
                    set_e(s, 9 + s);
                    set_e(3 + s, 6 + p1[s]);
                    set_e(3 + s, 9 + p2[s]);
                    set_e(6 + s, 9 + p3[s]);
                }
                let g = resolvent(&h12, z_prob);
                let m = ctrace(&g).div(C64::new(12.0, 0.0));
                if m.im >= thr_12 {
                    edge_hits += w;
                }
                let d = m.sub(m_det).norm();
                if d >= eps_mid {
                    mid_hits += w;
                }
                let wf = w as f64;
                let d2 = d * d;
                let mut dp = d2;
                for mom in &mut moments {
                    *mom += wf * dp;
                    dp *= d2;
                }
            }
        }
    }
    assert_eq!(edge_hits, 0);
    assert_eq!(mid_hits, 114);
    let p_mid = (mid_hits as f64) / 216.0;
    for (idx, &mom_sum) in moments.iter().enumerate() {
        let p = (idx + 1) as i32;
        let mom = mom_sum / 216.0;
        let markov_mid = mom / eps_mid.powi(2 * p);
        let markov_edge = mom / eps_edge.powi(2 * p);
        assert!(p_mid <= markov_mid + 1.0e-12);
        assert!(markov_edge < 1.0);
    }
    seam.mix(
        0x0F31_0000,
        (216u64 << 32) ^ (mid_hits << 16) ^ (edge_hits << 8) ^ 4u64,
    );

    Op123Summary {
        r2_conn,
        r2_ram,
        r3_conn,
        r3_ram,
        r4_conn,
        r4_ram,
        pos_fail_le4: r2_pf + r3_pf + r4_pf,
        twist_mask,
        r5_rayleigh_num: v5_av as u64,
        r5_rayleigh_den: v5_norm2 as u64,
        op2_orders_checked: op2_orders,
        op2_tr4,
        op3_ward_checks: ward_checks,
        op3_mid_hits: mid_hits,
        op3_edge_hits: edge_hits,
        op3_max_ward_res: max_ward_res,
        op3_max_loop_res: max_loop_res,
        seam_xor: seam.xor_digest,
        seam_fnv: seam.fnv_digest,
    }
}
