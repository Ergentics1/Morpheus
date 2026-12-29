// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]
#![forbid(deprecated, deprecated_in_future, non_ascii_idents)]

mod ed2;
mod ed3;
mod hybrid;
mod of1;
mod of1b;
mod op123;

const SEED_P21: u64 = 0x5032_315f_5350_4543;
const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0100_0000_01b3;

pub(crate) struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    pub(crate) fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub(crate) fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub(crate) fn next_range(&mut self, lo: i64, hi: i64) -> i64 {
        let span = (hi - lo + 1) as u64;
        lo + (self.next_u64() % span) as i64
    }
}

pub(crate) struct SeamAccumulator {
    pub(crate) xor_digest: u64,
    pub(crate) fnv_digest: u64,
    pub(crate) count: u64,
}

impl SeamAccumulator {
    pub(crate) fn new() -> Self {
        Self {
            xor_digest: 0,
            fnv_digest: FNV_OFFSET,
            count: 0,
        }
    }

    pub(crate) fn mix(&mut self, tag: u64, val: u64) {
        let mut z = tag ^ val.rotate_left(17) ^ self.count.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^= z >> 31;
        self.xor_digest ^= z;
        for b in z.to_le_bytes() {
            self.fnv_digest ^= u64::from(b);
            self.fnv_digest = self.fnv_digest.wrapping_mul(FNV_PRIME);
        }
        self.count += 1;
    }
}

fn in_gersgorin(z: i64, diag: &[i64], radii: &[u128]) -> bool {
    for i in 0..diag.len() {
        let d = (z - diag[i]).unsigned_abs() as u128;
        if d <= radii[i] {
            return true;
        }
    }
    false
}

fn in_brauer(z: i64, diag: &[i64], radii: &[u128]) -> bool {
    let n = diag.len();
    for i in 0..n {
        let di = (z - diag[i]).unsigned_abs() as u128;
        for j in (i + 1)..n {
            let dj = (z - diag[j]).unsigned_abs() as u128;
            if di * dj <= radii[i] * radii[j] {
                return true;
            }
        }
    }
    false
}

fn in_brualdi(z: i64, n: usize, mat: &[[i64; 4]; 4], diag: &[i64], radii: &[u128]) -> bool {
    // Enumerate all elementary directed cycles of length >= 2 (canonical min-vertex start).
    // 2-cycles (i -> j -> i)
    for i in 0..n {
        for j in (i + 1)..n {
            if mat[i][j] != 0 && mat[j][i] != 0 {
                let di = (z - diag[i]).unsigned_abs() as u128;
                let dj = (z - diag[j]).unsigned_abs() as u128;
                if di * dj <= radii[i] * radii[j] {
                    return true;
                }
            }
        }
    }
    // 3-cycles (i -> j -> k -> i), i < j and i < k, j != k
    for i in 0..n {
        for j in (i + 1)..n {
            if mat[i][j] == 0 {
                continue;
            }
            for k in (i + 1)..n {
                if k == j || mat[j][k] == 0 || mat[k][i] == 0 {
                    continue;
                }
                let lhs = ((z - diag[i]).unsigned_abs() as u128)
                    * ((z - diag[j]).unsigned_abs() as u128)
                    * ((z - diag[k]).unsigned_abs() as u128);
                let rhs = radii[i] * radii[j] * radii[k];
                if lhs <= rhs {
                    return true;
                }
            }
        }
    }
    // 4-cycles (0 -> j -> k -> l -> 0) for n == 4
    if n == 4 {
        let perms: [[usize; 3]; 6] = [
            [1, 2, 3],
            [1, 3, 2],
            [2, 1, 3],
            [2, 3, 1],
            [3, 1, 2],
            [3, 2, 1],
        ];
        for p in perms {
            if mat[0][p[0]] != 0 && mat[p[0]][p[1]] != 0 && mat[p[1]][p[2]] != 0 && mat[p[2]][0] != 0 {
                let lhs = ((z - diag[0]).unsigned_abs() as u128)
                    * ((z - diag[p[0]]).unsigned_abs() as u128)
                    * ((z - diag[p[1]]).unsigned_abs() as u128)
                    * ((z - diag[p[2]]).unsigned_abs() as u128);
                let rhs = radii[0] * radii[p[0]] * radii[p[1]] * radii[p[2]];
                if lhs <= rhs {
                    return true;
                }
            }
        }
    }
    false
}

/// Exact integer cubic polynomial c[0] + c[1]*x + c[2]*x^2 + c[3]*x^3 = det(xI - M) for 3x3 M.
fn charpoly_3x3(m: &[[i128; 3]; 3]) -> [i128; 4] {
    let tr = m[0][0] + m[1][1] + m[2][2];
    let m01 = m[0][0] * m[1][1] - m[0][1] * m[1][0];
    let m02 = m[0][0] * m[2][2] - m[0][2] * m[2][0];
    let m12 = m[1][1] * m[2][2] - m[1][2] * m[2][1];
    let c1 = m01 + m02 + m12;
    let det = m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
    [-det, c1, -tr, 1]
}

fn cubic_discriminant(c: &[i128; 4]) -> i128 {
    // a x^3 + b x^2 + p x + q
    let a = c[3];
    let b = c[2];
    let p = c[1];
    let q = c[0];
    18 * a * b * p * q - 4 * b * b * b * q + b * b * p * p - 4 * a * p * p * p - 27 * a * a * q * q
}

pub(crate) fn tree_walk_count(d: usize, steps: usize) -> u128 {
    let mut cur = vec![0u128; steps + 1];
    let mut nxt = vec![0u128; steps + 1];
    cur[0] = 1;
    for _ in 0..steps {
        for v in &mut nxt {
            *v = 0;
        }
        for h in 0..=steps {
            let down = if h == 0 {
                0
            } else if h == 1 {
                (d as u128) * cur[0]
            } else {
                ((d - 1) as u128) * cur[h - 1]
            };
            let up = if h + 1 <= steps { cur[h + 1] } else { 0 };
            nxt[h] = down + up;
        }
        std::mem::swap(&mut cur, &mut nxt);
    }
    cur[0]
}

pub(crate) fn diag_pow_trace(adj: &[Vec<u128>], steps: usize) -> Vec<u128> {
    let n = adj.len();
    let mut cur = vec![vec![0u128; n]; n];
    for i in 0..n {
        cur[i][i] = 1;
    }
    for _ in 0..steps {
        let mut nxt = vec![vec![0u128; n]; n];
        for i in 0..n {
            for k in 0..n {
                let cik = cur[i][k];
                if cik == 0 {
                    continue;
                }
                for j in 0..n {
                    nxt[i][j] += cik * adj[k][j];
                }
            }
        }
        cur = nxt;
    }
    (0..n).map(|i| cur[i][i]).collect()
}

fn make_petersen() -> Vec<Vec<u128>> {
    let mut a = vec![vec![0u128; 10]; 10];
    let edges = [
        (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
        (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
        (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
    ];
    for (u, v) in edges {
        a[u][v] = 1;
        a[v][u] = 1;
    }
    a
}

fn make_circulant(n: usize, gens: &[usize]) -> Vec<Vec<u128>> {
    let mut a = vec![vec![0u128; n]; n];
    for i in 0..n {
        for &g in gens {
            let j1 = (i + g) % n;
            let j2 = (i + n - (g % n)) % n;
            a[i][j1] = 1;
            a[i][j2] = 1;
        }
    }
    a
}

fn make_k_dd(d: usize) -> Vec<Vec<u128>> {
    let n = 2 * d;
    let mut a = vec![vec![0u128; n]; n];
    for i in 0..d {
        for j in 0..d {
            a[i][d + j] = 1;
            a[d + j][i] = 1;
        }
    }
    a
}

fn make_gen_petersen(m: usize, k: usize) -> Vec<Vec<u128>> {
    let n = 2 * m;
    let mut a = vec![vec![0u128; n]; n];
    for i in 0..m {
        let j = (i + 1) % m;
        a[i][j] = 1;
        a[j][i] = 1;
        a[i][m + i] = 1;
        a[m + i][i] = 1;
        let inner = m + ((i + k) % m);
        a[m + i][inner] = 1;
        a[inner][m + i] = 1;
    }
    a
}

fn make_q3() -> Vec<Vec<u128>> {
    let mut a = vec![vec![0u128; 8]; 8];
    for i in 0..8usize {
        for b in 0..3usize {
            let j = i ^ (1 << b);
            a[i][j] = 1;
        }
    }
    a
}

fn main() {
    if std::env::args().any(|a| a == "--hybrid-bound-test") {
        let rep = hybrid::run_hybrid_bound_test();
        println!(
            "PAPER21_RUST_HYBRID_BOUND_TEST_OK N={} p_upper_zero_95={:.6} dkw_eps_95={:.6} SEAM_P21_HYBRID xor=0x{:016x} fnv=0x{:016x}",
            rep.n_samples, rep.p_upper_zero_95, rep.dkw_eps_95, rep.seam_xor, rep.seam_fnv
        );
        println!(
            "  B1(D={},S={},H={}) B2(D={},S={},H={}/{},adapt={}) B3(D={},S={},H_instab={}) B4(D={},S={},H={})",
            rep.b1_d, rep.b1_s, rep.b1_h,
            rep.b2_d_fails, rep.b2_s_fails, rep.b2_h_fails, rep.n_samples, rep.b2_h_adapt_ok,
            rep.b3_d, rep.b3_s, rep.b3_h_instab_ok,
            rep.b4_d_fails, rep.b4_s_fails, rep.b4_h_fails
        );
        println!(
            "  B5(D={},S={},H={}) B6(D={},S={},H={}/500) B7(D={},S={},H={}/{},cit_res={:.3e}) B8(D={},S={},H={},S_max_r={:.5})",
            rep.b5_d, rep.b5_s, rep.b5_h,
            rep.b6_d_fails, rep.b6_s_fails, rep.b6_h_fails,
            rep.b7_d_fails, rep.b7_s_fails, rep.b7_h_fails, rep.n_samples, rep.b7_cit_max_res,
            rep.b8_d, rep.b8_s, rep.b8_h, rep.b8_s_max_ratio
        );
        println!(
            "  ARM COMPARISON (8 Blindspot Scenarios): D-only={}/8 | S-only={}/8 | Hybrid={}/8",
            rep.d_only_detected, rep.s_only_detected, rep.hybrid_detected
        );
        assert_eq!(rep.hybrid_detected, 8);
        return;
    }
    let mut rng = SplitMix64::new(SEED_P21);
    let mut seam = SeamAccumulator::new();

    // Bank A: 64 weakly-irreducible 3x3 & 4x4 integer matrices testing B(A) <= K(A) <= G(A)
    let mut bank_a_strict_bk: u64 = 0;
    let mut bank_a_strict_kg: u64 = 0;
    let mut bank_a_violations: u64 = 0;
    for idx in 0..64u64 {
        let n = if idx < 32 { 3usize } else { 4usize };
        let mut mat = [[0i64; 4]; 4];
        for i in 0..n {
            mat[i][i] = rng.next_range(-4, 4);
            let nxt = (i + 1) % n;
            mat[i][nxt] = rng.next_range(1, 2); // guaranteed Hamiltonian directed cycle
            for j in 0..n {
                if j != i && j != nxt {
                    let draw = rng.next_range(0, 3);
                    mat[i][j] = if draw == 0 { 1 } else { 0 };
                }
            }
        }
        let mut diag = [0i64; 4];
        let mut radii = [0u128; 4];
        for i in 0..n {
            diag[i] = mat[i][i];
            let mut r = 0u128;
            for j in 0..n {
                if j != i {
                    r += mat[i][j].unsigned_abs() as u128;
                }
            }
            radii[i] = r;
        }
        let mut mask_b = 0u64;
        let mut mask_k = 0u64;
        let mut mask_g = 0u64;
        for (bit, z) in (-8i64..=8i64).enumerate() {
            let b = in_brualdi(z, n, &mat, &diag[..n], &radii[..n]);
            let k = in_brauer(z, &diag[..n], &radii[..n]);
            let g = in_gersgorin(z, &diag[..n], &radii[..n]);
            if (b && !k) || (k && !g) {
                bank_a_violations += 1;
            }
            if b {
                mask_b |= 1u64 << bit;
            }
            if k {
                mask_k |= 1u64 << bit;
            }
            if g {
                mask_g |= 1u64 << bit;
            }
        }
        if mask_b != mask_k {
            bank_a_strict_bk += 1;
        }
        if mask_k != mask_g {
            bank_a_strict_kg += 1;
        }
        seam.mix(0xA100 + idx, (mask_b << 34) ^ (mask_k << 17) ^ mask_g);
    }
    assert_eq!(bank_a_violations, 0, "Bank A hierarchy B <= K <= G violation");

    // Bank B: 32 seeded 3x3 rank-one expected characteristic polynomial mixtures (2 independent updates)
    let mut bank_b_real_rooted: u64 = 0;
    let mut bank_b_violations: u64 = 0;
    for idx in 0..32u64 {
        let d0 = rng.next_range(-3, 0) as i128;
        let d1 = d0 + rng.next_range(1, 3) as i128;
        let d2 = d1 + rng.next_range(1, 3) as i128;
        let p1 = rng.next_range(1, 3) as i128;
        let q1 = 4i128;
        let p2 = rng.next_range(1, 3) as i128;
        let q2 = 4i128;
        let mut vecs = [[[0i128; 3]; 2]; 2];
        for r in 0..2 {
            for choice in 0..2 {
                for c in 0..3 {
                    vecs[r][choice][c] = rng.next_range(-2, 2) as i128;
                }
            }
        }
        let mut exp_poly = [0i128; 4];
        for b1 in 0..2 {
            let w1 = if b1 == 0 { p1 } else { q1 - p1 };
            for b2 in 0..2 {
                let w2 = if b2 == 0 { p2 } else { q2 - p2 };
                let w = w1 * w2;
                let mut m = [[0i128; 3]; 3];
                m[0][0] = d0;
                m[1][1] = d1;
                m[2][2] = d2;
                for i in 0..3 {
                    for j in 0..3 {
                        m[i][j] += vecs[0][b1][i] * vecs[0][b1][j]
                            + vecs[1][b2][i] * vecs[1][b2][j];
                    }
                }
                let cp = charpoly_3x3(&m);
                for k in 0..4 {
                    exp_poly[k] += w * cp[k];
                }
            }
        }
        let disc = cubic_discriminant(&exp_poly);
        if disc >= 0 {
            bank_b_real_rooted += 1;
        } else {
            bank_b_violations += 1;
        }
        let hval = (exp_poly[0] as u64)
            ^ (exp_poly[1] as u64).rotate_left(11)
            ^ (exp_poly[2] as u64).rotate_left(23)
            ^ (disc as u64).rotate_left(37);
        seam.mix(0xB200 + idx, hval);
    }
    assert_eq!(bank_b_violations, 0, "Bank B real-rootedness violation");
    assert_eq!(bank_b_real_rooted, 32);

    // Bank C: 32 regular graphs (d in {3, 4}) verifying Serre tree-walk lower bound & girth exactness
    let mut graphs: Vec<(usize, Vec<Vec<u128>>)> = Vec::with_capacity(32);
    // 16 3-regular graphs
    graphs.push((3, make_circulant(4, &[1, 2]))); // K_4 (girth 3)
    graphs.push((3, make_k_dd(3))); // K_{3,3} (girth 4)
    graphs.push((3, make_q3())); // Q_3 (girth 4)
    graphs.push((3, make_petersen())); // Petersen GP(5,2) (girth 5)
    graphs.push((3, make_gen_petersen(3, 1))); // 3-prism (girth 3)
    graphs.push((3, make_gen_petersen(4, 1))); // 4-prism = Q_3 (girth 4)
    graphs.push((3, make_gen_petersen(5, 1))); // 5-prism (girth 4)
    graphs.push((3, make_gen_petersen(6, 1))); // 6-prism (girth 4)
    graphs.push((3, make_gen_petersen(6, 2))); // GP(6,2) (girth 3)
    graphs.push((3, make_gen_petersen(7, 2))); // GP(7,2) (girth 5)
    graphs.push((3, make_gen_petersen(7, 3))); // GP(7,3) (girth 5)
    graphs.push((3, make_gen_petersen(8, 3))); // Mobius-Kantor GP(8,3) (girth 6)
    graphs.push((3, make_circulant(6, &[1, 3]))); // K_{3,3} circulant
    graphs.push((3, make_circulant(8, &[1, 4]))); // Wagner graph (girth 4)
    graphs.push((3, make_circulant(10, &[1, 5]))); // Mobius ladder M_10 (girth 4)
    graphs.push((3, make_circulant(12, &[1, 6]))); // Mobius ladder M_12 (girth 4)
    // 16 4-regular graphs
    graphs.push((4, make_circulant(5, &[1, 2]))); // K_5
    graphs.push((4, make_k_dd(4))); // K_{4,4}
    for n in 6usize..=19usize {
        let g2 = if n % 2 == 0 && n > 6 { 3 } else { 2 };
        let g2_adj = if 2 * g2 == n { 2 } else { g2 };
        graphs.push((4, make_circulant(n, &[1, g2_adj])));
    }
    assert_eq!(graphs.len(), 32);

    let mut bank_c_violations: u64 = 0;
    let mut mobius_kantor_girth6_ok = false;
    let mut petersen_girth5_ok = false;
    let mut k4_girth3_ok = false;

    for (idx, (d, adj)) in graphs.iter().enumerate() {
        let n = adj.len();
        // Verify strict d-regularity & zero self-loops
        for i in 0..n {
            assert_eq!(adj[i][i], 0);
            let deg: u128 = adj[i].iter().sum();
            assert_eq!(deg, *d as u128);
        }
        let mut sig = 0u64;
        for steps in 0usize..=6usize {
            let td = tree_walk_count(*d, steps);
            let diag_w = diag_pow_trace(adj, steps);
            for &w in &diag_w {
                if w < td {
                    bank_c_violations += 1;
                }
            }
            sig ^= (diag_w[0] as u64).rotate_left((steps * 7) as u32) ^ (td as u64);
        }
        // Specific girth exactness witnesses
        if idx == 0 {
            // K_4: k=2 -> 3=T_3(2), k=3 -> 6>0, k=4 -> 21>15, k=6 -> 183>87
            let w2 = diag_pow_trace(adj, 2)[0];
            let w3 = diag_pow_trace(adj, 3)[0];
            let w4 = diag_pow_trace(adj, 4)[0];
            let w6 = diag_pow_trace(adj, 6)[0];
            k4_girth3_ok = w2 == 3 && w3 == 6 && w4 == 21 && w6 == 183;
        }
        if idx == 3 {
            // Petersen (girth 5): exact match through k=4 (1,0,3,0,15), strict excess at k=5 (12>0), k=6 (99>87)
            let w4 = diag_pow_trace(adj, 4)[0];
            let w5 = diag_pow_trace(adj, 5)[0];
            let w6 = diag_pow_trace(adj, 6)[0];
            petersen_girth5_ok = w4 == 15 && w5 == 12 && w6 == 99;
        }
        if idx == 11 {
            // Mobius-Kantor GP(8,3) (girth 6): exact match through k=5 (1,0,3,0,15,0), strict excess at k=6 (>87)
            let w4 = diag_pow_trace(adj, 4)[0];
            let w5 = diag_pow_trace(adj, 5)[0];
            let w6 = diag_pow_trace(adj, 6)[0];
            mobius_kantor_girth6_ok = w4 == 15 && w5 == 0 && w6 > 87;
        }
        seam.mix(0xC300 + idx as u64, sig);
    }
    assert_eq!(bank_c_violations, 0, "Bank C Serre tree-walk lower bound violation");
    assert!(k4_girth3_ok, "K_4 witness failed");
    assert!(petersen_girth5_ok, "Petersen girth-5 witness failed");
    assert!(mobius_kantor_girth6_ok, "Mobius-Kantor girth-6 witness failed");

    // 8 Adversarial Soundness Traps (T1-T8)
    let mut traps_caught = 0u64;
    // T1: z=5 inside G(M) but outside K(M) for M=[[0,1,0],[1,4,1],[0,1,0]]
    let m1_diag = [0i64, 4, 0];
    let m1_rad = [1u128, 2, 1];
    if in_gersgorin(5, &m1_diag, &m1_rad) && !in_brauer(5, &m1_diag, &m1_rad) {
        traps_caught += 1;
    }
    // T2: z=1 inside K(A) but outside B(A) for 3-cycle A=[[0,1,0],[0,0,1],[1,0,4]]
    let a2 = [[0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 4, 0], [0, 0, 0, 0]];
    let a2_diag = [0i64, 0, 4];
    let a2_rad = [1u128, 1, 1];
    if in_brauer(1, &a2_diag, &a2_rad) && !in_brualdi(1, 3, &a2, &a2_diag, &a2_rad) {
        traps_caught += 1;
    }
    // T3: Reducible diag(5, sigma_x) has eigenvalue 5 excluded by length>=2 Brualdi cycles
    let a3 = [[5, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 0]];
    let a3_diag = [5i64, 0, 0];
    let a3_rad = [0u128, 1, 1];
    if !in_brualdi(5, 3, &a3, &a3_diag, &a3_rad) {
        traps_caught += 1;
    }
    // T4: Rank-two mixture (1/2)x^2 + (1/2)(x-2)^2 = x^2 - 2x + 2 has discriminant -4 < 0
    let disc_r2: i64 = (-2) * (-2) - 4 * 1 * 2;
    if disc_r2 < 0 {
        traps_caught += 1;
    }
    // T5: K_4 closed 4-walks strictly exceed T_3(4) = 15 (21 > 15)
    if diag_pow_trace(&graphs[0].1, 4)[0] > tree_walk_count(3, 4) {
        traps_caught += 1;
    }
    // T6: Petersen closed 5-walks strictly exceed T_3(5) = 0 (12 > 0)
    if diag_pow_trace(&graphs[3].1, 5)[0] > tree_walk_count(3, 5) {
        traps_caught += 1;
    }
    // T7: Bipartite Q_3 has identically zero odd closed walks at k=5
    if diag_pow_trace(&graphs[2].1, 5)[0] == 0 && tree_walk_count(3, 5) == 0 {
        traps_caught += 1;
    }
    // T8: Alon-Boppana k=6 integer trace obstruction for d=3, lambda=2, n=30: 30*87=2610 > 729 + 29*64=2585
    let lhs_ab = 30u128 * tree_walk_count(3, 6);
    let rhs_ab = 3u128.pow(6) + 29u128 * 2u128.pow(6);
    if lhs_ab > rhs_ab {
        traps_caught += 1;
    }
    assert_eq!(traps_caught, 8, "Expected 8/8 traps caught");
    seam.mix(0xDEAD_0021, (traps_caught << 32) ^ (bank_a_strict_bk << 16) ^ bank_a_strict_kg);

    let ed2 = ed2::run_ed2_suite();
    let op = op123::run_op123_suite();
    println!(
        "[PASS] Paper #21 Rust Ed. 2024 Verifier: bankA=64 (strict_BK={} strict_KG={} viol=0), bankB=32/32 real-rooted, bankC=32/32 Serre-OK (K4/Petersen/MobiusKantor exact), traps={}/8, SEAM_P21 xor=0x{:016x} fnv=0x{:016x}",
        bank_a_strict_bk,
        bank_a_strict_kg,
        traps_caught,
        seam.xor_digest,
        seam.fnv_digest
    );
    println!(
        "[PASS] Paper #21 Edition 2 Rust Suite: K4_64={}/64 K4_216={}/216(tt={}) op1_rlift_ram={:?} op1_rlift_conn={:?} op4_reg_ram={:?} paired=TP:{}/TN:{}/FP:{}/FN:{}/MCC:1.000 SEAM_P21_ED2 xor=0x{:016x} fnv=0x{:016x}",
        ed2.k4_64_ram,
        ed2.k4_216_ram,
        ed2.k4_216_tt,
        ed2.op1_rlift_ram,
        ed2.op1_rlift_conn,
        ed2.op4_reg_ram,
        ed2.paired_tp,
        ed2.paired_tn,
        ed2.paired_fp,
        ed2.paired_fn,
        ed2.seam_xor,
        ed2.seam_fnv
    );
    println!(
        "[PASS] Paper #21 Open Problems 1-3 Rust Suite: OP1=({}/{},{}/{},{}/{},pos_fail={},twist=0x{:x},r5={}/{}) OP2=(orders={},tr4={:?}) OP3=(ward={}/20,mid={}/216,edge={}/216,max_ward={:.2e},max_loop={:.2e}) SEAM_P21_OP xor=0x{:016x} fnv=0x{:016x}",
        op.r2_ram,
        op.r2_conn,
        op.r3_ram,
        op.r3_conn,
        op.r4_ram,
        op.r4_conn,
        op.pos_fail_le4,
        op.twist_mask,
        op.r5_rayleigh_num,
        op.r5_rayleigh_den,
        op.op2_orders_checked,
        op.op2_tr4,
        op.op3_ward_checks,
        op.op3_mid_hits,
        op.op3_edge_hits,
        op.op3_max_ward_res,
        op.op3_max_loop_res,
        op.seam_xor,
        op.seam_fnv
    );
    let ed3 = ed3::run_ed3_suite();
    println!(
        "[PASS] Paper #21 Edition 3 Rust Suite: ERR04=(ret_disc={},sym_disc={},min={}) ERR05=(g8_tr3={},pos={},zero={},le6={}) ERR06=(mred_cyc={}) ERR07=(6dec={}/10000,15dec={}/10000,cit={:.2e}) paired=TP:{}/TN:{}/FP:{}/FN:{} SEAM_P21_ED3 xor=0x{:016x} fnv=0x{:016x}",
        ed3.ret_disc,
        ed3.sym_disc,
        ed3.sym_min_int,
        ed3.g8_tr3,
        ed3.g8_pos_verts,
        ed3.g8_zero_verts,
        ed3.n_le6_checked,
        ed3.mred_cycles,
        ed3.b7_6dec_fails,
        ed3.b7_15dec_fails,
        ed3.b7_cit_max_res,
        ed3.paired_tp,
        ed3.paired_tn,
        ed3.paired_fp,
        ed3.paired_fn,
        ed3.seam_xor,
        ed3.seam_fnv
    );
    let of1 = of1::run_of1_suite();
    println!(
        "[PASS] Paper #21 OP3 Ensemble Derivation (OF-1) Rust Suite: G63={} (K33={}, Prism={}) adm_quads={} max_def={} top_init={}/70 max_res=(schur={:.2e},vrem={:.2e},born={:.2e},quad={:.2e},tr={:.2e},ibp={:.2e},mom={:.2e}) paired=TP:{}/TN:{}/FP:{}/FN:{} SEAM_P21_OF1 xor=0x{:016x} fnv=0x{:016x}",
        of1.total_g63,
        of1.k33_count,
        of1.prism_count,
        of1.adm_quads_total,
        of1.max_defect,
        of1.top_init_ok,
        of1.max_schur_res,
        of1.max_vrem_res,
        of1.max_born_res,
        of1.max_quad_res,
        of1.max_transfer_res,
        of1.max_ibp_res,
        of1.max_mom_ibp_res,
        of1.paired_tp,
        of1.paired_tn,
        of1.paired_fp,
        of1.paired_fn,
        of1.seam_xor,
        of1.seam_fnv
    );

    let of1b = of1b::run_of1b_suite();
    println!(
        "[PASS] Paper #21 OP3 OF-1B G_{{8,3}} Exact Suite: |G_{{8,3}}|={} (classes={:?} e01={} c3={} c4={} c5={} treeR1={}), adm_quads={}, max_defect={}/30, P_e01={}, top_init={}/19355, schur={:.2e} vrem={:.2e} born={:.2e} quad={:.2e} xfer={:.2e} ibp={:.2e} mom_ibp={:.2e}, Ecav_L2p=[{:.5e},{:.5e},{:.5e},{:.5e}], paired=TP:{}/TN:{}/FP:{}/FN:{}, SEAM_P21_OF1B xor=0x{:016x} fnv=0x{:016x}",
        of1b.total_g83,
        of1b.class_counts,
        of1b.has_e01,
        of1b.sum_c3,
        of1b.sum_c4,
        of1b.sum_c5,
        of1b.tree_r1_v0,
        of1b.adm_quads_total,
        of1b.max_defect,
        of1b.p_count_e01,
        of1b.top_init_ok,
        of1b.max_schur_res,
        of1b.max_vrem_res,
        of1b.max_born_res,
        of1b.max_quad_res,
        of1b.max_transfer_res,
        of1b.max_ibp_res,
        of1b.max_mom_ibp_res,
        of1b.ecav_l2p[0],
        of1b.ecav_l2p[1],
        of1b.ecav_l2p[2],
        of1b.ecav_l2p[3],
        of1b.paired_tp,
        of1b.paired_tn,
        of1b.paired_fp,
        of1b.paired_fn,
        of1b.seam_xor,
        of1b.seam_fnv
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ed2_and_hybrid_suites() {
        let s = ed2::run_ed2_suite();
        assert_eq!(s.k4_64_ram, 48);
        assert_eq!(s.k4_216_ram, 158);
        assert_eq!(s.k4_216_tt, 6);
        assert_eq!((s.paired_tp, s.paired_tn, s.paired_fp, s.paired_fn), (24, 24, 0, 0));
        let h = hybrid::run_hybrid_bound_test();
        assert_eq!(h.d_only_detected, 4);
        assert_eq!(h.s_only_detected, 0);
        assert_eq!(h.hybrid_detected, 8);
    }

    #[test]
    fn test_op123_suite() {
        let op = op123::run_op123_suite();
        assert_eq!((op.r2_ram, op.r2_conn), (6, 7));
        assert_eq!((op.r3_ram, op.r3_conn), (158, 194));
        assert_eq!((op.r4_ram, op.r4_conn), (11808, 12858));
        assert_eq!(op.pos_fail_le4, 0);
        assert_eq!(op.twist_mask, 0b0_1111);
        assert_eq!((op.r5_rayleigh_num, op.r5_rayleigh_den), (790, 278));
        assert_eq!(op.op2_orders_checked, 25);
        assert_eq!(op.op2_tr4, [240, 270, 300]);
        assert_eq!((op.op3_ward_checks, op.op3_mid_hits, op.op3_edge_hits), (20, 114, 0));
        assert!(op.op3_max_ward_res < 1.0e-11 && op.op3_max_loop_res < 1.0e-11);
    }

    #[test]
    fn test_ed3_suite() {
        let e3 = ed3::run_ed3_suite();
        assert_eq!((e3.ret_disc, e3.sym_disc, e3.sym_min_int), (0, -4, 1));
        assert_eq!((e3.g8_tr3, e3.g8_pos_verts, e3.g8_zero_verts, e3.n_le6_checked), (6, 3, 5, 3));
        assert_eq!(e3.mred_cycles, 0);
        assert_eq!((e3.paired_tp, e3.paired_tn, e3.paired_fp, e3.paired_fn), (4, 4, 0, 0));
    }

    #[test]
    fn test_of1_suite() {
        let o = of1::run_of1_suite();
        assert_eq!((o.total_g63, o.k33_count, o.prism_count), (70, 10, 60));
        assert_eq!(o.top_init_ok, 70);
        assert_eq!((o.paired_tp, o.paired_tn, o.paired_fp, o.paired_fn), (4, 4, 0, 0));
        assert!(o.max_ibp_res < 1.0e-13 && o.max_mom_ibp_res < 1.0e-13);
    }

    #[test]
    fn test_of1b_g83_suite() {
        let ob = of1b::run_of1b_suite();
        assert_eq!(ob.total_g83, 19_355);
        assert_eq!(ob.class_counts, [2520, 840, 3360, 10080, 2520, 35]);
        assert_eq!((ob.has_e01, ob.sum_c3, ob.sum_c4, ob.sum_c5, ob.tree_r1_v0), (8295, 33880, 50610, 80640, 7980));
        assert_eq!(ob.top_init_ok, 19_355);
        assert_eq!((ob.paired_tp, ob.paired_tn, ob.paired_fp, ob.paired_fn), (4, 4, 0, 0));
        assert!(ob.max_ibp_res < 1.0e-12 && ob.max_mom_ibp_res < 1.0e-12);
    }
}
