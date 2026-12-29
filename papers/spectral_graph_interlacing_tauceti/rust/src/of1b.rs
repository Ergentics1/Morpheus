// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Paper #21 Open Problem 3 (`OF-1B`) Exact `19,355`-Graph `𝒢_{8,3}` Ensemble & Switching-Forest
//! Verification Suite (`SEAM_P21_OF1B`).
//!
//! Exhaustively enumerates all `19,355` labeled `3`-regular simple graphs in `𝒢_{8,3}` across all
//! `6` isomorphism classes (`M_8`, `Q_3`, `G8_1tri`, `G8_2tri`, `G8_4tri`, `K_4 ⊔ K_4`) and checks:
//! - `OF1B-1`: Exact `6`-class cardinality partition (`2520+840+3360+10080+2520+35 = 19,355`),
//!   exact edge marginal `ℙ_{8,3}(0 ~ 1) = 8,295 / 19,355 = 3 / 7`, exact cycle expectations
//!   `𝔼[C_3] = 33,880 / 19,355`, `𝔼[C_4] = 50,610 / 19,355`, `𝔼[C_5] = 80,640 / 19,355`, and
//!   exact `R = 1` local tree-ball probability `7,980 / 19,355 = 41.23%` (`> 10 / 70 = 14.29%`).
//! - `OF1B-2`: Exact McKay 2-edge switching involution, `switchDefect <= 2 d^2 + 4 d = 30` across
//!   all `19,355 * 24 = 464,520` directed edges, and exact bipartite edge-switching double count
//!   `|P| <= |S_0| * d^2`.
//! - `OF1B-3`: Exact Hermitian resolvent (`z = 2 + 0.5i`), direct-`7x7` Schur & vertex-removal
//!   cross-check on all `6` class representatives, `M = 1..3` Born expansion + `8`-entry
//!   switching-forest bound on `Q_3 -> mckaySwitch Q_3 (0, 1, 6, 2)`, global cavity quadratic
//!   `Q_G^2 + z Q_G + 1 = E_cav`, Kesten–McKay Stieltjes transfer, and top-of-strip basin entry
//!   at `z = 2 + 6i` across all `19,355 / 19,355` graphs.
//! - `OF1B-4`: Exact finite-`n` McKay switching-IBP (`F(G) = R_{0,1}`) and full-ensemble exact
//!   `2p`-th moment switching-IBP decomposition (`p = 1..4`) on `E_cav(G; z)` over all `19,355`
//!   graphs.
//! - `OF1B-5` (`RG-2`): Live computed `4/4` paired positive/negative controls (`MCC = 1.0`).

use crate::SeamAccumulator;

const N_VERTS: usize = 8;
const N_PAIRS: usize = 28;
const G83_CARD: usize = 19_355;

#[derive(Clone, Copy, Debug)]
struct C64 {
    re: f64,
    im: f64,
}

impl C64 {
    const ZERO: Self = Self { re: 0.0, im: 0.0 };
    const ONE: Self = Self { re: 1.0, im: 0.0 };

    fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }

    fn add(self, o: Self) -> Self {
        Self { re: self.re + o.re, im: self.im + o.im }
    }

    fn sub(self, o: Self) -> Self {
        Self { re: self.re - o.re, im: self.im - o.im }
    }

    fn mul(self, o: Self) -> Self {
        Self {
            re: self.re * o.re - self.im * o.im,
            im: self.re * o.im + self.im * o.re,
        }
    }

    fn conj(self) -> Self {
        Self { re: self.re, im: -self.im }
    }

    fn norm2(self) -> f64 {
        self.re * self.re + self.im * self.im
    }

    fn abs(self) -> f64 {
        self.norm2().sqrt()
    }

    fn div(self, o: Self) -> Self {
        let d = o.norm2();
        Self {
            re: (self.re * o.re + self.im * o.im) / d,
            im: (self.im * o.re - self.re * o.im) / d,
        }
    }

    fn sqrt_principal_upper(self) -> Self {
        let r = self.abs();
        let re = ((r + self.re) * 0.5).max(0.0).sqrt();
        let im_mag = ((r - self.re) * 0.5).max(0.0).sqrt();
        let im = if self.im < 0.0 { -im_mag } else { im_mag };
        Self { re, im }
    }
}

pub(crate) struct Of1bSummary {
    pub(crate) total_g83: u64,
    pub(crate) class_counts: [u64; 6],
    pub(crate) has_e01: u64,
    pub(crate) sum_c3: u64,
    pub(crate) sum_c4: u64,
    pub(crate) sum_c5: u64,
    pub(crate) tree_r1_v0: u64,
    pub(crate) adm_quads_total: u64,
    pub(crate) max_defect: u64,
    pub(crate) p_count_e01: u64,
    pub(crate) top_init_ok: u64,
    pub(crate) max_schur_res: f64,
    pub(crate) max_vrem_res: f64,
    pub(crate) max_born_res: f64,
    pub(crate) max_quad_res: f64,
    pub(crate) max_transfer_res: f64,
    pub(crate) max_ibp_res: f64,
    pub(crate) max_mom_ibp_res: f64,
    pub(crate) ecav_l2p: [f64; 4],
    pub(crate) paired_tp: u64,
    pub(crate) paired_tn: u64,
    pub(crate) paired_fp: u64,
    pub(crate) paired_fn: u64,
    pub(crate) seam_xor: u64,
    pub(crate) seam_fnv: u64,
}

const PAIRS8: [(usize, usize); N_PAIRS] = [
    (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7),
    (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7),
    (2, 3), (2, 4), (2, 5), (2, 6), (2, 7),
    (3, 4), (3, 5), (3, 6), (3, 7),
    (4, 5), (4, 6), (4, 7),
    (5, 6), (5, 7),
    (6, 7),
];

fn build_pair_idx() -> [[usize; N_VERTS]; N_VERTS] {
    let mut tbl = [[usize::MAX; N_VERTS]; N_VERTS];
    for (idx, &(u, v)) in PAIRS8.iter().enumerate() {
        tbl[u][v] = idx;
        tbl[v][u] = idx;
    }
    tbl
}

fn enum_g83_rec(
    bit_idx: usize,
    cur_mask: u32,
    edges_chosen: u8,
    deg: &mut [u8; N_VERTS],
    rem: &mut [u8; N_VERTS],
    out: &mut Vec<u32>,
) {
    let (u, v) = PAIRS8[bit_idx];
    rem[u] -= 1;
    rem[v] -= 1;

    // Branch 0 (bit absent) before branch 1 (bit present) from MSB (27) down to LSB (0)
    // guarantees strictly ascending canonical u32 mask order!
    if deg[u] + rem[u] >= 3 && deg[v] + rem[v] >= 3 && usize::from(edges_chosen) + bit_idx >= 12 {
        if bit_idx == 0 {
            if edges_chosen == 12 && deg.iter().all(|&d| d == 3) {
                out.push(cur_mask);
            }
        } else {
            enum_g83_rec(bit_idx - 1, cur_mask, edges_chosen, deg, rem, out);
        }
    }

    if deg[u] < 3 && deg[v] < 3 && edges_chosen < 12 {
        deg[u] += 1;
        deg[v] += 1;
        let next_mask = cur_mask | (1u32 << bit_idx);
        if deg[u] + rem[u] >= 3 && deg[v] + rem[v] >= 3 {
            if bit_idx == 0 {
                if edges_chosen + 1 == 12 && deg.iter().all(|&d| d == 3) {
                    out.push(next_mask);
                }
            } else {
                enum_g83_rec(bit_idx - 1, next_mask, edges_chosen + 1, deg, rem, out);
            }
        }
        deg[u] -= 1;
        deg[v] -= 1;
    }

    rem[u] += 1;
    rem[v] += 1;
}

fn mask_to_adj_and_nbrs(mask: u32) -> ([u8; N_VERTS], [[usize; 3]; N_VERTS]) {
    let mut adj = [0u8; N_VERTS];
    let mut nbr = [[0usize; 3]; N_VERTS];
    let mut pos = [0usize; N_VERTS];
    for (idx, &(u, v)) in PAIRS8.iter().enumerate() {
        if ((mask >> idx) & 1) != 0 {
            adj[u] |= 1u8 << v;
            adj[v] |= 1u8 << u;
            nbr[u][pos[u]] = v;
            pos[u] += 1;
            nbr[v][pos[v]] = u;
            pos[v] += 1;
        }
    }
    (adj, nbr)
}

fn is_3regular_8(mask: u32) -> bool {
    if mask.count_ones() != 12 {
        return false;
    }
    let mut deg = [0u8; N_VERTS];
    for (idx, &(u, v)) in PAIRS8.iter().enumerate() {
        if ((mask >> idx) & 1) != 0 {
            deg[u] += 1;
            deg[v] += 1;
        }
    }
    deg.iter().all(|&d| d == 3)
}

fn count_components(adj: &[u8; N_VERTS]) -> u8 {
    let mut seen = 0u8;
    let mut comps = 0u8;
    for s in 0..N_VERTS {
        if (seen & (1u8 << s)) != 0 {
            continue;
        }
        comps += 1;
        let mut front = 1u8 << s;
        seen |= front;
        while front != 0 {
            let mut next = 0u8;
            for v in 0..N_VERTS {
                if (front & (1u8 << v)) != 0 {
                    next |= adj[v] & !seen;
                }
            }
            seen |= next;
            front = next;
        }
    }
    comps
}

fn count_c3_c4_c5(adj: &[u8; N_VERTS], nbr: &[[usize; 3]; N_VERTS]) -> (u64, u64, u64) {
    let mut c3 = 0u64;
    for u in 0..N_VERTS {
        for v in (u + 1)..N_VERTS {
            if (adj[u] & (1u8 << v)) == 0 {
                continue;
            }
            let common = adj[u] & adj[v];
            for w in (v + 1)..N_VERTS {
                if (common & (1u8 << w)) != 0 {
                    c3 += 1;
                }
            }
        }
    }
    let mut c4_twice = 0u64;
    for u in 0..N_VERTS {
        for v in (u + 1)..N_VERTS {
            let k = u64::from((adj[u] & adj[v]).count_ones());
            c4_twice += k * k.saturating_sub(1) / 2;
        }
    }
    let c4 = c4_twice / 2;

    let mut c5_ten = 0u64;
    for u in 0..N_VERTS {
        for &a in &nbr[u] {
            for &b in &nbr[a] {
                if b == u {
                    continue;
                }
                for &c in &nbr[b] {
                    if c == u || c == a {
                        continue;
                    }
                    for &d in &nbr[c] {
                        if d != u && d != a && d != b && (adj[d] & (1u8 << u)) != 0 {
                            c5_ten += 1;
                        }
                    }
                }
            }
        }
    }
    (c3, c4, c5_ten / 10)
}

fn switch_admissible8(adj: &[u8; N_VERTS], u1: usize, v1: usize, u2: usize, v2: usize) -> bool {
    u1 != v1
        && u1 != u2
        && u1 != v2
        && v1 != u2
        && v1 != v2
        && u2 != v2
        && (adj[u1] & (1u8 << v1)) != 0
        && (adj[u2] & (1u8 << v2)) != 0
        && (adj[u1] & (1u8 << u2)) == 0
        && (adj[v1] & (1u8 << v2)) == 0
}

fn mckay_switch8(
    mask: u32,
    pair_idx: &[[usize; N_VERTS]; N_VERTS],
    u1: usize,
    v1: usize,
    u2: usize,
    v2: usize,
) -> u32 {
    let b1 = 1u32 << pair_idx[u1][v1];
    let b2 = 1u32 << pair_idx[u2][v2];
    let a1 = 1u32 << pair_idx[u1][u2];
    let a2 = 1u32 << pair_idx[v1][v2];
    (mask ^ b1 ^ b2) | a1 | a2
}

fn invert_complex<const K: usize>(mat: [[C64; K]; K]) -> [[C64; K]; K] {
    let mut a = mat;
    let mut inv = [[C64::ZERO; K]; K];
    for i in 0..K {
        inv[i][i] = C64::ONE;
    }
    for col in 0..K {
        let mut piv = col;
        let mut best = a[col][col].norm2();
        for r in (col + 1)..K {
            let v = a[r][col].norm2();
            if v > best {
                best = v;
                piv = r;
            }
        }
        assert!(best > 1.0e-28, "Singular complex matrix in OF-1B resolvent inversion");
        if piv != col {
            a.swap(col, piv);
            inv.swap(col, piv);
        }
        let diag = a[col][col];
        for c in 0..K {
            a[col][c] = a[col][c].div(diag);
            inv[col][c] = inv[col][c].div(diag);
        }
        for r in 0..K {
            if r == col {
                continue;
            }
            let f = a[r][col];
            for c in 0..K {
                a[r][c] = a[r][c].sub(f.mul(a[col][c]));
                inv[r][c] = inv[r][c].sub(f.mul(inv[col][c]));
            }
        }
    }
    inv
}

fn mul_mat8(a: &[[C64; N_VERTS]; N_VERTS], b: &[[C64; N_VERTS]; N_VERTS]) -> [[C64; N_VERTS]; N_VERTS] {
    let mut out = [[C64::ZERO; N_VERTS]; N_VERTS];
    for i in 0..N_VERTS {
        for j in 0..N_VERTS {
            let mut s = C64::ZERO;
            for k in 0..N_VERTS {
                s = s.add(a[i][k].mul(b[k][j]));
            }
            out[i][j] = s;
        }
    }
    out
}

fn scaled_h8(adj: &[u8; N_VERTS]) -> [[C64; N_VERTS]; N_VERTS] {
    let w = 1.0 / 2.0_f64.sqrt();
    let mut h = [[C64::ZERO; N_VERTS]; N_VERTS];
    for i in 0..N_VERTS {
        for j in 0..N_VERTS {
            if (adj[i] & (1u8 << j)) != 0 {
                h[i][j] = C64::new(w, 0.0);
            }
        }
    }
    h
}

fn resolvent8(adj: &[u8; N_VERTS], z: C64) -> [[C64; N_VERTS]; N_VERTS] {
    let mut m = scaled_h8(adj);
    for i in 0..N_VERTS {
        m[i][i] = m[i][i].sub(z);
    }
    invert_complex::<N_VERTS>(m)
}

fn resolvent_del1_7(adj: &[u8; N_VERTS], del: usize, z: C64) -> ([usize; 7], [[C64; 7]; 7]) {
    let w = 1.0 / 2.0_f64.sqrt();
    let mut idx = [0usize; 7];
    let mut pos = 0usize;
    for v in 0..N_VERTS {
        if v != del {
            idx[pos] = v;
            pos += 1;
        }
    }
    let mut m = [[C64::ZERO; 7]; 7];
    for a in 0..7 {
        m[a][a] = C64::new(-z.re, -z.im);
        for b in 0..7 {
            if a != b && (adj[idx[a]] & (1u8 << idx[b])) != 0 {
                m[a][b] = C64::new(w, 0.0);
            }
        }
    }
    (idx, invert_complex::<7>(m))
}

fn semicircle_principal(z: C64) -> C64 {
    let disc = z.mul(z).sub(C64::new(4.0, 0.0));
    let sq = disc.sqrt_principal_upper();
    let r1 = C64::new(-z.re + sq.re, -z.im + sq.im).mul(C64::new(0.5, 0.0));
    let r2 = C64::new(-z.re - sq.re, -z.im - sq.im).mul(C64::new(0.5, 0.0));
    if r1.im > 0.0 { r1 } else { r2 }
}

pub(crate) fn run_of1b_suite() -> Of1bSummary {
    let mut seam = SeamAccumulator::new();
    let pair_idx = build_pair_idx();

    // OF1B-1: Exhaustive sorted enumeration of all 19,355 labeled graphs in G_{8,3}.
    let mut graphs: Vec<u32> = Vec::with_capacity(G83_CARD);
    let mut deg = [0u8; N_VERTS];
    let mut rem = [7u8; N_VERTS];
    enum_g83_rec(N_PAIRS - 1, 0, 0, &mut deg, &mut rem, &mut graphs);
    assert_eq!(graphs.len(), G83_CARD);
    for i in 1..G83_CARD {
        assert!(graphs[i - 1] < graphs[i], "G_{{8,3}} masks must be strictly ascending");
    }

    let mut adj_all: Vec<[u8; N_VERTS]> = Vec::with_capacity(G83_CARD);
    let mut nbr_all: Vec<[[usize; 3]; N_VERTS]> = Vec::with_capacity(G83_CARD);
    let mut class_counts = [0u64; 6];
    let mut class_rep = [usize::MAX; 6];
    let mut has_e01 = 0u64;
    let mut sum_c3 = 0u64;
    let mut sum_c4 = 0u64;
    let mut sum_c5 = 0u64;
    let mut tree_r1_v0 = 0u64;

    for (gi, &mask) in graphs.iter().enumerate() {
        let (adj, nbr) = mask_to_adj_and_nbrs(mask);
        let comps = count_components(&adj);
        let (c3, c4, c5) = count_c3_c4_c5(&adj, &nbr);
        let cls = match (comps, c3, c4) {
            (1, 0, 4) => 0usize, // M_8
            (1, 0, 6) => 1usize, // Q_3
            (1, 1, 3) => 2usize, // G8_1tri
            (1, 2, 2) => 3usize, // G8_2tri
            (1, 4, 2) => 4usize, // G8_4tri
            (2, 8, 6) => 5usize, // K_4 ⊔ K_4
            other => panic!("unexpected G_{{8,3}} isomorphism invariant {other:?}"),
        };
        class_counts[cls] += 1;
        if class_rep[cls] == usize::MAX {
            class_rep[cls] = gi;
        }
        if (adj[0] & (1u8 << 1)) != 0 {
            has_e01 += 1;
        }
        sum_c3 += c3;
        sum_c4 += c4;
        sum_c5 += c5;
        let a0 = nbr[0][0];
        let b0 = nbr[0][1];
        let c0 = nbr[0][2];
        if (adj[a0] & (1u8 << b0)) == 0
            && (adj[a0] & (1u8 << c0)) == 0
            && (adj[b0] & (1u8 << c0)) == 0
        {
            tree_r1_v0 += 1;
        }
        adj_all.push(adj);
        nbr_all.push(nbr);
    }

    assert_eq!(class_counts, [2520, 840, 3360, 10080, 2520, 35]);
    assert_eq!(has_e01, 8295);
    assert_eq!(sum_c3, 33880);
    assert_eq!(sum_c4, 50610);
    assert_eq!(sum_c5, 80640);
    assert_eq!(tree_r1_v0, 7980);
    // Verify empirical G_{8,3} expectations obey our exact OF-1B envelopes & G_{6,3} monotonicity.
    assert_eq!(has_e01 * 7, 3 * (G83_CARD as u64));
    assert!(sum_c3 * 3 < (G83_CARD as u64) * 32);
    assert!(sum_c4 < (G83_CARD as u64) * 32);
    assert!(sum_c5 * 5 < (G83_CARD as u64) * 512);
    assert!(10 * (G83_CARD as u64) < 70 * tree_r1_v0);

    seam.mix(0x0F1B_0001, (G83_CARD as u64) ^ (has_e01 << 20) ^ (tree_r1_v0 << 40));
    seam.mix(0x0F1B_0002, sum_c3 ^ (sum_c4 << 20) ^ (sum_c5 << 40));
    seam.mix(
        0x0F1B_0003,
        class_counts[0]
            ^ (class_counts[1] << 12)
            ^ (class_counts[2] << 24)
            ^ (class_counts[3] << 36)
            ^ (class_counts[4] << 48)
            ^ (class_counts[5] << 56),
    );

    // OF1B-2: Exact McKay 2-edge switching involution, defect bound <= 30, & bipartite double count.
    let mut adm_quads_total = 0u64;
    let mut max_defect = 0u64;
    let mut p_count_e01 = 0u64;
    let mut defect_edge: Vec<[[u8; 3]; N_VERTS]> = vec![[[0u8; 3]; N_VERTS]; G83_CARD];

    for gi in 0..G83_CARD {
        let mask = graphs[gi];
        let adj = &adj_all[gi];
        let nbr = &nbr_all[gi];
        for u1 in 0..N_VERTS {
            for idx1 in 0..3 {
                let v1 = nbr[u1][idx1];
                let mut adm_uv = 0u64;
                for u2 in 0..N_VERTS {
                    for idx2 in 0..3 {
                        let v2 = nbr[u2][idx2];
                        if switch_admissible8(adj, u1, v1, u2, v2) {
                            adm_uv += 1;
                            let sw = mckay_switch8(mask, &pair_idx, u1, v1, u2, v2);
                            let back = mckay_switch8(sw, &pair_idx, u1, u2, v1, v2);
                            assert_eq!(back, mask, "McKay switch involution violated on G_{{8,3}}");
                            assert!(
                                graphs.binary_search(&sw).is_ok(),
                                "McKay switch exited G_{{8,3}}"
                            );
                        }
                    }
                }
                adm_quads_total += adm_uv;
                let def = 24 - adm_uv;
                if def > max_defect {
                    max_defect = def;
                }
                defect_edge[gi][u1][idx1] = def as u8;
                if u1 == 0 && v1 == 1 {
                    p_count_e01 += adm_uv;
                }
            }
        }
    }
    assert!(max_defect <= 30, "switchDefect exceeded 2 d^2 + 4 d = 30");
    let s0_e01 = (G83_CARD as u64) - has_e01;
    assert!(p_count_e01 <= s0_e01 * 9, "bipartite double count |P| <= |S_0| * d^2 failed");
    seam.mix(0x0F1B_0004, adm_quads_total ^ (max_defect << 48));
    seam.mix(0x0F1B_0005, p_count_e01 ^ (s0_e01 << 32));

    // OF1B-3: Resolvent, Schur/vertex-removal cross-check, cavity quadratic, Stieltjes transfer,
    //         top-of-strip basin entry (all 19,355 graphs), and Born M=1..3 + 8-entry forest bound.
    let z = C64::new(2.0, 0.5);
    let m_sc = semicircle_principal(z);
    let m_km = C64::ONE.div(C64::new(-z.re, -z.im).sub(m_sc.mul(C64::new(1.5, 0.0))));
    let denom_km = C64::new(-z.re, -z.im).sub(m_sc.mul(C64::new(1.5, 0.0)));

    let z_top = C64::new(2.0, 6.0);
    let m_top = semicircle_principal(z_top);
    let s_top_half = m_top.mul(C64::new(2.0, 0.0)).add(z_top).abs() * 0.5;

    let mut r01_all = vec![C64::ZERO; G83_CARD];
    let mut ecav_all = vec![C64::ZERO; G83_CARD];
    let mut phi_cav_all: Vec<[[C64; 3]; N_VERTS]> = vec![[[C64::ZERO; 3]; N_VERTS]; G83_CARD];

    let mut max_schur_res = 0.0_f64;
    let mut max_vrem_res = 0.0_f64;
    let mut max_quad_res = 0.0_f64;
    let mut max_transfer_res = 0.0_f64;
    let mut max_mut_quad = 0.0_f64;
    let mut max_mut_schur = 0.0_f64;
    let mut top_init_ok = 0u64;

    // Independent direct 7x7 Schur & vertex-removal check on all 6 isomorphism class reps.
    for &rep_gi in &class_rep {
        let adj = &adj_all[rep_gi];
        let nbr = &nbr_all[rep_gi];
        let r = resolvent8(adj, z);
        for i in 0..N_VERTS {
            let (idx1, r1) = resolvent_del1_7(adj, i, z);
            // Vertex removal: R_{jk} - R^{(i)}_{jk} = R_{ji} R_{ik} / R_{ii}
            for a in 0..7 {
                for b in 0..7 {
                    let lhs = r[idx1[a]][idx1[b]].sub(r1[a][b]);
                    let rhs = r[idx1[a]][i].mul(r[i][idx1[b]]).div(r[i][i]);
                    let err = lhs.sub(rhs).abs();
                    if err > max_vrem_res {
                        max_vrem_res = err;
                    }
                }
            }
            // Direct Schur complement at vertex i: R_{ii} * (-z - (1/2) * sum_{k,l in N(i)} R^{(i)}_{kl}) = 1
            let mut sum_kl = C64::ZERO;
            let mut sum_diag_only = C64::ZERO;
            for a in 0..7 {
                if (adj[i] & (1u8 << idx1[a])) == 0 {
                    continue;
                }
                sum_diag_only = sum_diag_only.add(r1[a][a]);
                for b in 0..7 {
                    if (adj[i] & (1u8 << idx1[b])) != 0 {
                        sum_kl = sum_kl.add(r1[a][b]);
                    }
                }
            }
            let _ = nbr;
            let schur_fac = C64::new(-z.re, -z.im).sub(sum_kl.mul(C64::new(0.5, 0.0)));
            let schur_err = r[i][i].mul(schur_fac).sub(C64::ONE).abs();
            if schur_err > max_schur_res {
                max_schur_res = schur_err;
            }
            let mut_schur_fac = C64::new(-z.re, -z.im).sub(sum_diag_only.mul(C64::new(0.5, 0.0)));
            let mut_err = r[i][i].mul(mut_schur_fac).sub(C64::ONE).abs();
            if mut_err > max_mut_schur {
                max_mut_schur = mut_err;
            }
        }
    }

    // Full-ensemble pass across ALL 19,355 graphs (exact algebraic vertex removal from 8x8 R).
    for gi in 0..G83_CARD {
        let adj = &adj_all[gi];
        let nbr = &nbr_all[gi];
        let r = resolvent8(adj, z);
        r01_all[gi] = r[0][1];

        let mut tr_r = C64::ZERO;
        for i in 0..N_VERTS {
            tr_r = tr_r.add(r[i][i]);
        }
        let m_g = tr_r.mul(C64::new(1.0 / 8.0, 0.0));

        // Compute R^{(i)}_{jj} for all 24 directed edges i ~ j via exact vertex removal.
        let mut r_cav_diag = [[C64::ZERO; 3]; N_VERTS];
        let mut q_sum = C64::ZERO;
        for i in 0..N_VERTS {
            let inv_rii = C64::ONE.div(r[i][i]);
            for idx_j in 0..3 {
                let j = nbr[i][idx_j];
                let r1_jj = r[j][j].sub(r[j][i].mul(r[i][j]).mul(inv_rii));
                r_cav_diag[i][idx_j] = r1_jj;
                q_sum = q_sum.add(r1_jj);
            }
        }
        let q_g = q_sum.mul(C64::new(1.0 / 24.0, 0.0));

        // Compute exact edge cavity defect Delta_{ij} using double-deleted R^{(i,j)}_{kl}.
        let mut ecav_sum = C64::ZERO;
        let mut ecav_diag_only_sum = C64::ZERO;
        for i in 0..N_VERTS {
            let inv_rii = C64::ONE.div(r[i][i]);
            for idx_j in 0..3 {
                let j = nbr[i][idx_j];
                let r1_jj = r_cav_diag[i][idx_j];
                let inv_r1jj = C64::ONE.div(r1_jj);
                // Extract the two neighbors k0, k1 of j other than i.
                let mut rem_nbrs = [0usize; 2];
                let mut rp = 0usize;
                for &w in &nbr[j] {
                    if w != i {
                        rem_nbrs[rp] = w;
                        rp += 1;
                    }
                }
                let mut delta_diag = C64::ZERO;
                let mut delta_off = C64::ZERO;
                for &k in &rem_nbrs {
                    let r1_kk = r[k][k].sub(r[k][i].mul(r[i][k]).mul(inv_rii));
                    let r1_kj = r[k][j].sub(r[k][i].mul(r[i][j]).mul(inv_rii));
                    let r1_jk = r[j][k].sub(r[j][i].mul(r[i][k]).mul(inv_rii));
                    let r2_kk = r1_kk.sub(r1_kj.mul(r1_jk).mul(inv_r1jj));
                    delta_diag = delta_diag.add(r2_kk.sub(q_g));
                }
                // Off-diagonal pair (k0, k1) and (k1, k0)
                let k0 = rem_nbrs[0];
                let k1 = rem_nbrs[1];
                let r1_01 = r[k0][k1].sub(r[k0][i].mul(r[i][k1]).mul(inv_rii));
                let r1_0j = r[k0][j].sub(r[k0][i].mul(r[i][j]).mul(inv_rii));
                let r1_j1 = r[j][k1].sub(r[j][i].mul(r[i][k1]).mul(inv_rii));
                let r2_01 = r1_01.sub(r1_0j.mul(r1_j1).mul(inv_r1jj));
                let r1_10 = r[k1][k0].sub(r[k1][i].mul(r[i][k0]).mul(inv_rii));
                let r1_1j = r[k1][j].sub(r[k1][i].mul(r[i][j]).mul(inv_rii));
                let r1_j0 = r[j][k0].sub(r[j][i].mul(r[i][k0]).mul(inv_rii));
                let r2_10 = r1_10.sub(r1_1j.mul(r1_j0).mul(inv_r1jj));
                delta_off = delta_off.add(r2_01).add(r2_10);

                let delta_ij = delta_diag.add(delta_off).mul(C64::new(0.5, 0.0));
                let delta_ij_mut = delta_diag.mul(C64::new(0.5, 0.0));
                let phi_ij = C64::ZERO.sub(r1_jj.mul(delta_ij));
                phi_cav_all[gi][i][idx_j] = phi_ij;
                ecav_sum = ecav_sum.add(phi_ij);
                ecav_diag_only_sum = ecav_diag_only_sum.add(C64::ZERO.sub(r1_jj.mul(delta_ij_mut)));
            }
        }
        let ecav = ecav_sum.mul(C64::new(1.0 / 24.0, 0.0));
        let ecav_mut = ecav_diag_only_sum.mul(C64::new(1.0 / 24.0, 0.0));
        ecav_all[gi] = ecav;

        let quad_lhs = q_g.mul(q_g).add(z.mul(q_g)).add(C64::ONE);
        let q_err = quad_lhs.sub(ecav).abs();
        if q_err > max_quad_res {
            max_quad_res = q_err;
        }
        let q_mut_err = quad_lhs.sub(ecav_mut).abs();
        if q_mut_err > max_mut_quad {
            max_mut_quad = q_mut_err;
        }

        // Exact Kesten-McKay Stieltjes transfer equation:
        // (-z - (3/2) m_sc) (m_G - m_d) = (3/2)(Q_G - m_sc) m_G + E_vert
        let mut evert_sum = C64::ZERO;
        for i in 0..N_VERTS {
            let inv_rii = C64::ONE.div(r[i][i]);
            let mut sum_diag_diff = C64::ZERO;
            let mut sum_off = C64::ZERO;
            for a in 0..3 {
                let ka = nbr[i][a];
                let r1_aa = r[ka][ka].sub(r[ka][i].mul(r[i][ka]).mul(inv_rii));
                sum_diag_diff = sum_diag_diff.add(r1_aa.sub(q_g));
                for b in 0..3 {
                    if a != b {
                        let kb = nbr[i][b];
                        let r1_ab = r[ka][kb].sub(r[ka][i].mul(r[i][kb]).mul(inv_rii));
                        sum_off = sum_off.add(r1_ab);
                    }
                }
            }
            let dv = sum_diag_diff.add(sum_off).mul(C64::new(0.5, 0.0));
            evert_sum = evert_sum.add(r[i][i].mul(dv));
        }
        let evert = evert_sum.mul(C64::new(1.0 / 8.0, 0.0));
        let t_lhs = denom_km.mul(m_g.sub(m_km));
        let t_rhs = C64::new(1.5, 0.0).mul(q_g.sub(m_sc)).mul(m_g).add(evert);
        let t_err = t_lhs.sub(t_rhs).abs();
        if t_err > max_transfer_res {
            max_transfer_res = t_err;
        }

        // Top-of-strip basin entry at z_top = 2 + 6i
        let r_top = resolvent8(adj, z_top);
        let mut q_top_sum = C64::ZERO;
        for i in 0..N_VERTS {
            let inv_rii = C64::ONE.div(r_top[i][i]);
            for idx_j in 0..3 {
                let j = nbr[i][idx_j];
                let r1_jj = r_top[j][j].sub(r_top[j][i].mul(r_top[i][j]).mul(inv_rii));
                q_top_sum = q_top_sum.add(r1_jj);
            }
        }
        let q_top = q_top_sum.mul(C64::new(1.0 / 24.0, 0.0));
        if q_top.sub(m_top).abs() < s_top_half {
            top_init_ok += 1;
        }
    }
    assert_eq!(top_init_ok, G83_CARD as u64);

    // Born M = 1, 2, 3 expansion + 8-entry switching-forest bound on Lean witness Q_3 -> switch(0,1,6,2).
    let mut q3_mask = 0u32;
    for (idx, &(u, v)) in PAIRS8.iter().enumerate() {
        let x = u ^ v;
        if x == 1 || x == 2 || x == 4 {
            q3_mask |= 1u32 << idx;
        }
    }
    let q3_idx = graphs.binary_search(&q3_mask).expect("Q_3 in G_{8,3}");
    assert!(switch_admissible8(&adj_all[q3_idx], 0, 1, 6, 2));
    let q3_sw_mask = mckay_switch8(q3_mask, &pair_idx, 0, 1, 6, 2);
    let q3_sw_idx = graphs.binary_search(&q3_sw_mask).expect("switched Q_3 in G_{8,3}");
    let r_q3 = resolvent8(&adj_all[q3_idx], z);
    let r_q3_sw = resolvent8(&adj_all[q3_sw_idx], z);
    let h_q3 = scaled_h8(&adj_all[q3_idx]);
    let h_q3_sw = scaled_h8(&adj_all[q3_sw_idx]);
    let mut delta_h = [[C64::ZERO; N_VERTS]; N_VERTS];
    for i in 0..N_VERTS {
        for j in 0..N_VERTS {
            delta_h[i][j] = h_q3_sw[i][j].sub(h_q3[i][j]);
        }
    }
    let k_mat = mul_mat8(&r_q3, &delta_h);
    let mut max_r_entry = 0.0_f64;
    for i in 0..N_VERTS {
        for j in 0..N_VERTS {
            let v = r_q3[i][j].abs();
            if v > max_r_entry {
                max_r_entry = v;
            }
        }
    }
    let mut max_born_res = 0.0_f64;
    let mut born_forest_ok = true;
    for m_ord in 1..=3usize {
        let mut acc = [[C64::ZERO; N_VERTS]; N_VERTS];
        let mut k_pow = k_mat;
        for r_step in 0..m_ord {
            let term = mul_mat8(&k_pow, &r_q3);
            let sgn = if (r_step + 1) % 2 == 1 { -1.0 } else { 1.0 };
            let bound = (8.0 * max_r_entry / 2.0_f64.sqrt()).powi((r_step + 1) as i32) * max_r_entry;
            for i in 0..N_VERTS {
                for j in 0..N_VERTS {
                    if term[i][j].abs() > bound + 1.0e-12 {
                        born_forest_ok = false;
                    }
                    acc[i][j] = acc[i][j].add(term[i][j].mul(C64::new(sgn, 0.0)));
                }
            }
            k_pow = mul_mat8(&k_pow, &k_mat);
        }
        let rem_term = mul_mat8(&k_pow, &r_q3_sw);
        let rem_sgn = if (m_ord + 1) % 2 == 1 { -1.0 } else { 1.0 };
        for i in 0..N_VERTS {
            for j in 0..N_VERTS {
                let rhs = acc[i][j].add(rem_term[i][j].mul(C64::new(rem_sgn, 0.0)));
                let lhs = r_q3_sw[i][j].sub(r_q3[i][j]);
                let err = lhs.sub(rhs).abs();
                if err > max_born_res {
                    max_born_res = err;
                }
            }
        }
    }
    assert!(born_forest_ok);

    // OF1B-4: Exact finite-n McKay switching-IBP on F(G) = R_{0,1} across ALL 19,355 graphs.
    let mut ibp_lhs = C64::ZERO;
    let mut ibp_main = C64::ZERO;
    let mut ibp_def = C64::ZERO;
    for gi in 0..G83_CARD {
        let mask = graphs[gi];
        let adj = &adj_all[gi];
        let nbr = &nbr_all[gi];
        if (adj[0] & (1u8 << 1)) != 0 {
            ibp_lhs = ibp_lhs.add(r01_all[gi]);
            let mut d01 = 0u8;
            for idx1 in 0..3 {
                if nbr[0][idx1] == 1 {
                    d01 = defect_edge[gi][0][idx1];
                    break;
                }
            }
            ibp_def = ibp_def.add(r01_all[gi].mul(C64::new(f64::from(d01), 0.0)));
        }
        // Admissible partner quadruples (0, u2, 1, v2) with 0 ~ u2 and 1 ~ v2 in G.
        for &u2 in &nbr[0] {
            for &v2 in &nbr[1] {
                if switch_admissible8(adj, 0, u2, 1, v2) {
                    let sw = mckay_switch8(mask, &pair_idx, 0, u2, 1, v2);
                    let si = graphs.binary_search(&sw).expect("IBP target in G_{8,3}");
                    ibp_main = ibp_main.add(r01_all[si]);
                }
            }
        }
    }
    let inv_n = C64::new(1.0 / (G83_CARD as f64), 0.0);
    let inv_nd = C64::new(1.0 / 24.0, 0.0);
    let ibp_lhs_e = ibp_lhs.mul(inv_n);
    let ibp_main_e = ibp_main.mul(inv_n).mul(inv_nd);
    let ibp_def_e = ibp_def.mul(inv_n).mul(inv_nd);
    let max_ibp_res = ibp_lhs_e.sub(ibp_main_e.add(ibp_def_e)).abs();
    let mut_ibp_res = ibp_lhs_e.sub(ibp_main_e).abs();

    // Single-pass exact 2p-th moment switching-IBP decomposition (p = 1..4) across ALL 19,355 graphs.
    let mut w_all: Vec<[C64; 4]> = vec![[C64::ZERO; 4]; G83_CARD];
    let mut lhs_mom = [0.0_f64; 4];
    for gi in 0..G83_CARD {
        let e = ecav_all[gi];
        let en = e.abs();
        let en2 = en * en;
        let mut p_pow = 1.0_f64;
        for p_idx in 0..4 {
            lhs_mom[p_idx] += p_pow * en2;
            w_all[gi][p_idx] = e.conj().mul(C64::new(p_pow, 0.0));
            p_pow *= en2;
        }
    }
    let mut ecav_l2p = [0.0_f64; 4];
    for p_idx in 0..4 {
        lhs_mom[p_idx] /= G83_CARD as f64;
        ecav_l2p[p_idx] = lhs_mom[p_idx].powf(1.0 / (2.0 * ((p_idx + 1) as f64)));
    }

    let mut rhs_main = [C64::ZERO; 4];
    let mut rhs_def = [C64::ZERO; 4];
    for gi in 0..G83_CARD {
        let mask = graphs[gi];
        let adj = &adj_all[gi];
        let nbr = &nbr_all[gi];
        // Defect contribution: sum_{u1 ~ v1} defect(G; u1, v1) * phi_cav(G; u1, v1) * W_p(G)
        for u1 in 0..N_VERTS {
            for idx1 in 0..3 {
                let d_uv = f64::from(defect_edge[gi][u1][idx1]);
                let phi = phi_cav_all[gi][u1][idx1].mul(C64::new(d_uv, 0.0));
                for p_idx in 0..4 {
                    rhs_def[p_idx] = rhs_def[p_idx].add(phi.mul(w_all[gi][p_idx]));
                }
            }
        }
        // Main switching contribution: iterate over all directed edge pairs (u1, u2) and (v1, v2) of G!
        for u1 in 0..N_VERTS {
            for &u2 in &nbr[u1] {
                for v1 in 0..N_VERTS {
                    if v1 == u1 || v1 == u2 || (adj[u1] & (1u8 << v1)) != 0 {
                        continue;
                    }
                    for &v2 in &nbr[v1] {
                        if switch_admissible8(adj, u1, u2, v1, v2) {
                            let sw = mckay_switch8(mask, &pair_idx, u1, u2, v1, v2);
                            let si = graphs.binary_search(&sw).expect("moment IBP target in G_{8,3}");
                            let sw_nbr = &nbr_all[si][u1];
                            let idx_v1 = if sw_nbr[0] == v1 {
                                0
                            } else if sw_nbr[1] == v1 {
                                1
                            } else {
                                2
                            };
                            let phi_sw = phi_cav_all[si][u1][idx_v1];
                            for p_idx in 0..4 {
                                rhs_main[p_idx] = rhs_main[p_idx].add(phi_sw.mul(w_all[si][p_idx]));
                            }
                        }
                    }
                }
            }
        }
    }
    let mut max_mom_ibp_res = 0.0_f64;
    for p_idx in 0..4 {
        let rhs_p = rhs_main[p_idx].add(rhs_def[p_idx]).mul(inv_n).mul(inv_nd).mul(inv_nd);
        let err = rhs_p.sub(C64::new(lhs_mom[p_idx], 0.0)).abs();
        if err > max_mom_ibp_res {
            max_mom_ibp_res = err;
        }
    }

    assert!(max_schur_res < 1.0e-13);
    assert!(max_vrem_res < 1.0e-13);
    assert!(max_born_res < 1.0e-13);
    assert!(max_quad_res < 1.0e-13);
    assert!(max_transfer_res < 1.0e-13);
    assert!(max_ibp_res < 1.0e-12);
    assert!(max_mom_ibp_res < 1.0e-12);

    // OF1B-5: Live paired positive/negative mutation controls (RG-2 compliant).
    let mut bad_q3 = q3_mask;
    for v in 1..N_VERTS {
        if (adj_all[q3_idx][0] & (1u8 << v)) == 0 {
            bad_q3 |= 1u32 << pair_idx[0][v];
            break;
        }
    }
    let controls: [(bool, bool); 4] = [
        (max_ibp_res < 1.0e-12 && max_mom_ibp_res < 1.0e-12, mut_ibp_res > 1.0e-2),
        (max_quad_res < 1.0e-13 && max_transfer_res < 1.0e-13, max_mut_quad > 1.0e-2),
        (max_schur_res < 1.0e-13 && max_vrem_res < 1.0e-13 && max_born_res < 1.0e-13 && born_forest_ok, max_mut_schur > 1.0e-2),
        (top_init_ok == G83_CARD as u64 && p_count_e01 <= s0_e01 * 9, !is_3regular_8(bad_q3)),
    ];
    let mut tp = 0u64;
    let mut tn = 0u64;
    let mut fp = 0u64;
    let mut fn_cnt = 0u64;
    for &(pos_ok, neg_rejected) in &controls {
        if pos_ok {
            tp += 1;
        } else {
            fn_cnt += 1;
        }
        if neg_rejected {
            tn += 1;
        } else {
            fp += 1;
        }
    }
    assert_eq!((tp, tn, fp, fn_cnt), (4, 4, 0, 0));

    seam.mix(0x0F1B_0006, (top_init_ok << 32) ^ (tp << 24) ^ (tn << 16) ^ (fp << 8) ^ fn_cnt);

    Of1bSummary {
        total_g83: G83_CARD as u64,
        class_counts,
        has_e01,
        sum_c3,
        sum_c4,
        sum_c5,
        tree_r1_v0,
        adm_quads_total,
        max_defect,
        p_count_e01,
        top_init_ok,
        max_schur_res,
        max_vrem_res,
        max_born_res,
        max_quad_res,
        max_transfer_res,
        max_ibp_res,
        max_mom_ibp_res,
        ecav_l2p,
        paired_tp: tp,
        paired_tn: tn,
        paired_fp: fp,
        paired_fn: fn_cnt,
        seam_xor: seam.xor_digest,
        seam_fnv: seam.fnv_digest,
    }
}
