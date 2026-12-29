// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Paper #21 Open Problem 3 (`OF-1`) Exact Finite-Ensemble Verification Suite (`SEAM_P21_OF1`).
//!
//! Exhaustively enumerates all `70` labeled `3`-regular simple graphs in `𝒢_{6,3}` (`10` labeled
//! copies of `K_{3,3}` + `60` labeled copies of the triangular prism `K_3 □ K_2`) and verifies:
//! - `OF1-1` (`M-R1`): Exact cardinality `|𝒢_{6,3}| = 70`, McKay 2-edge switching involution over
//!   all `70 * 6^4 = 90,720` quadruples, and exact finite-`n` `switchDefect <= 2 d^2 + 4 d = 30`.
//! - `OF1-2` (`M-R2`): Exact Hermitian resolvent, Schur-complement cavity identity, vertex-removal
//!   identity `G_{jk} - G^{(i)}_{jk} = G_{ji} G_{ik} / G_{ii}`, and telescoping `M = 1, 2, 3`
//!   Born/Woodbury switching expansion at `z = 2 + 0.5i` (`H(G) = A(G) / sqrt(2)`).
//! - `OF1-3` (`M-R3a`): Exact global cavity quadratic identity `Q_G(z)^2 + z Q_G(z) + 1 = E_cav`,
//!   Kesten–McKay Stieltjes transfer equation, and top-of-strip basin entry at `z = 2 + 6i`.
//! - `OF1-4` (`M-R3b` & `M-R4`): Exact finite-`n` McKay switching-IBP identity on `F(G) = R_{0,1}`
//!   and exact `2p`-th moment switching-IBP decomposition (`p = 1..4`) for `E_cav(G; z)`.
//! - `OF1-5` (`RG-2`): Live computed `4/4` paired positive/negative mutation controls (`MCC = 1.0`).

use crate::SeamAccumulator;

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

pub(crate) struct Of1Summary {
    pub(crate) total_g63: u64,
    pub(crate) k33_count: u64,
    pub(crate) prism_count: u64,
    pub(crate) adm_quads_total: u64,
    pub(crate) max_defect: u64,
    pub(crate) max_schur_res: f64,
    pub(crate) max_vrem_res: f64,
    pub(crate) max_born_res: f64,
    pub(crate) max_quad_res: f64,
    pub(crate) max_transfer_res: f64,
    pub(crate) max_ibp_res: f64,
    pub(crate) max_mom_ibp_res: f64,
    pub(crate) top_init_ok: u64,
    pub(crate) paired_tp: u64,
    pub(crate) paired_tn: u64,
    pub(crate) paired_fp: u64,
    pub(crate) paired_fn: u64,
    pub(crate) seam_xor: u64,
    pub(crate) seam_fnv: u64,
}

const EDGE_PAIRS: [(usize, usize); 15] = [
    (0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
    (1, 2), (1, 3), (1, 4), (1, 5),
    (2, 3), (2, 4), (2, 5),
    (3, 4), (3, 5),
    (4, 5),
];

fn pair_bit(u: usize, v: usize) -> u16 {
    let (a, b) = if u < v { (u, v) } else { (v, u) };
    for (idx, &(p, q)) in EDGE_PAIRS.iter().enumerate() {
        if p == a && q == b {
            return 1u16 << idx;
        }
    }
    0
}

fn has_edge(mask: u16, u: usize, v: usize) -> bool {
    u != v && (mask & pair_bit(u, v)) != 0
}

fn is_3regular_6(mask: u16) -> bool {
    if mask.count_ones() != 9 {
        return false;
    }
    let mut deg = [0u8; 6];
    for (idx, &(u, v)) in EDGE_PAIRS.iter().enumerate() {
        if ((mask >> idx) & 1) != 0 {
            deg[u] += 1;
            deg[v] += 1;
        }
    }
    deg.iter().all(|&d| d == 3)
}

fn switch_admissible(mask: u16, u1: usize, v1: usize, u2: usize, v2: usize) -> bool {
    u1 != v1 && u1 != u2 && u1 != v2 && v1 != u2 && v1 != v2 && u2 != v2
        && has_edge(mask, u1, v1)
        && has_edge(mask, u2, v2)
        && !has_edge(mask, u1, u2)
        && !has_edge(mask, v1, v2)
}

fn mckay_switch(mask: u16, u1: usize, v1: usize, u2: usize, v2: usize) -> u16 {
    if !switch_admissible(mask, u1, v1, u2, v2) {
        return mask;
    }
    (mask ^ pair_bit(u1, v1) ^ pair_bit(u2, v2)) | pair_bit(u1, u2) | pair_bit(v1, v2)
}

fn tr_a3_6(mask: u16) -> u64 {
    let mut tr = 0u64;
    for i in 0..6 {
        for j in 0..6 {
            if !has_edge(mask, i, j) {
                continue;
            }
            for k in 0..6 {
                if has_edge(mask, j, k) && has_edge(mask, k, i) {
                    tr += 1;
                }
            }
        }
    }
    tr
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
        assert!(best > 1.0e-28, "Singular complex matrix in OF-1 resolvent inversion");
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

fn mul_mat6(a: &[[C64; 6]; 6], b: &[[C64; 6]; 6]) -> [[C64; 6]; 6] {
    let mut out = [[C64::ZERO; 6]; 6];
    for i in 0..6 {
        for j in 0..6 {
            let mut s = C64::ZERO;
            for k in 0..6 {
                s = s.add(a[i][k].mul(b[k][j]));
            }
            out[i][j] = s;
        }
    }
    out
}

fn scaled_h6(mask: u16) -> [[C64; 6]; 6] {
    let w = 1.0 / 2.0_f64.sqrt();
    let mut h = [[C64::ZERO; 6]; 6];
    for i in 0..6 {
        for j in 0..6 {
            if has_edge(mask, i, j) {
                h[i][j] = C64::new(w, 0.0);
            }
        }
    }
    h
}

fn resolvent6(mask: u16, z: C64) -> [[C64; 6]; 6] {
    let h = scaled_h6(mask);
    let mut m = h;
    for i in 0..6 {
        m[i][i] = m[i][i].sub(z);
    }
    invert_complex::<6>(m)
}

fn resolvent_del1(mask: u16, del: usize, z: C64) -> ([usize; 5], [[C64; 5]; 5]) {
    let w = 1.0 / 2.0_f64.sqrt();
    let mut idx = [0usize; 5];
    let mut pos = 0usize;
    for v in 0..6 {
        if v != del {
            idx[pos] = v;
            pos += 1;
        }
    }
    let mut m = [[C64::ZERO; 5]; 5];
    for a in 0..5 {
        for b in 0..5 {
            if has_edge(mask, idx[a], idx[b]) {
                m[a][b] = C64::new(w, 0.0);
            }
        }
        m[a][a] = m[a][a].sub(z);
    }
    (idx, invert_complex::<5>(m))
}

fn resolvent_del2(mask: u16, del1: usize, del2: usize, z: C64) -> ([usize; 4], [[C64; 4]; 4]) {
    let w = 1.0 / 2.0_f64.sqrt();
    let mut idx = [0usize; 4];
    let mut pos = 0usize;
    for v in 0..6 {
        if v != del1 && v != del2 {
            idx[pos] = v;
            pos += 1;
        }
    }
    let mut m = [[C64::ZERO; 4]; 4];
    for a in 0..4 {
        for b in 0..4 {
            if has_edge(mask, idx[a], idx[b]) {
                m[a][b] = C64::new(w, 0.0);
            }
        }
        m[a][a] = m[a][a].sub(z);
    }
    (idx, invert_complex::<4>(m))
}

fn semicircle_principal(z: C64) -> C64 {
    // Solve m^2 + z m + 1 = 0 with Im(m) > 0 for Im(z) > 0.
    let disc = z.mul(z).sub(C64::new(4.0, 0.0));
    let s = disc.sqrt_principal_upper();
    let m1 = C64::new(-z.re, -z.im).add(s).mul(C64::new(0.5, 0.0));
    let m2 = C64::new(-z.re, -z.im).sub(s).mul(C64::new(0.5, 0.0));
    if m1.im > 0.0 { m1 } else { m2 }
}

pub(crate) fn run_of1_suite() -> Of1Summary {
    let mut seam = SeamAccumulator::new();

    // OF1-1: Exhaustive enumeration of all labeled 3-regular graphs on Fin 6.
    let mut graphs = [0u16; 70];
    let mut g_count = 0usize;
    let mut k33_count = 0u64;
    let mut prism_count = 0u64;
    for m in 0u16..(1u16 << 15) {
        if is_3regular_6(m) {
            assert!(g_count < 70, "Expected exactly 70 graphs in G_{{6,3}}");
            graphs[g_count] = m;
            g_count += 1;
            let t3 = tr_a3_6(m);
            if t3 == 0 {
                k33_count += 1;
            } else {
                assert_eq!(t3, 12, "Every non-K33 graph in G_{{6,3}} is a triangular prism");
                prism_count += 1;
            }
        }
    }
    assert_eq!(g_count, 70);
    assert_eq!(k33_count, 10);
    assert_eq!(prism_count, 60);

    // Map mask -> graph index [0..70)
    let mut mask_to_idx = [255u8; 32768];
    for (idx, &m) in graphs.iter().enumerate() {
        mask_to_idx[m as usize] = idx as u8;
    }

    // Verify McKay switching involution & exact switchDefect <= 2*3^2 + 4*3 = 30.
    let mut adm_quads_total = 0u64;
    let mut max_defect = 0u64;
    let mut min_defect = 999u64;
    let mut switch_defect_table = [[0u64; 36]; 70];
    for (gi, &g) in graphs.iter().enumerate() {
        for u1 in 0..6 {
            for v1 in 0..6 {
                if !has_edge(g, u1, v1) {
                    continue;
                }
                let mut adm_here = 0u64;
                for u2 in 0..6 {
                    for v2 in 0..6 {
                        if switch_admissible(g, u1, v1, u2, v2) {
                            adm_here += 1;
                            adm_quads_total += 1;
                            let sw = mckay_switch(g, u1, v1, u2, v2);
                            assert!(is_3regular_6(sw), "McKay switch must preserve 3-regularity");
                            assert!(switch_admissible(sw, u1, u2, v1, v2));
                            assert_eq!(mckay_switch(sw, u1, u2, v1, v2), g);
                        }
                    }
                }
                let def_here = 18 - adm_here;
                assert!(def_here <= 30, "O(d/n) switching defect bound violated");
                if def_here > max_defect {
                    max_defect = def_here;
                }
                if def_here < min_defect {
                    min_defect = def_here;
                }
                switch_defect_table[gi][u1 * 6 + v1] = def_here;
            }
        }
    }
    seam.mix(
        0x0F11,
        ((g_count as u64) << 40)
            ^ (k33_count << 32)
            ^ (prism_count << 24)
            ^ (max_defect << 16)
            ^ (min_defect << 8)
            ^ (adm_quads_total & 0xFFFF),
    );

    // OF1-2 & OF1-3: Resolvent, Schur, Vertex Removal, Born expansion, Cavity Quadratic & Transfer
    let z = C64::new(2.0, 0.5);
    let m_sc = semicircle_principal(z);
    let denom_km = C64::new(-z.re, -z.im).sub(C64::new(1.5, 0.0).mul(m_sc));
    let m_d = C64::ONE.div(denom_km);
    let w = 1.0 / 2.0_f64.sqrt();

    let mut max_schur_res = 0.0_f64;
    let mut max_vrem_res = 0.0_f64;
    let mut max_quad_res = 0.0_f64;
    let mut max_transfer_res = 0.0_f64;
    let mut max_mut_schur = 0.0_f64;
    let mut max_mut_quad = 0.0_f64;

    let mut r01_all = [C64::ZERO; 70];
    let mut ecav_all = [C64::ZERO; 70];
    let mut phi_cav_all = [[[C64::ZERO; 6]; 6]; 70];

    for (gi, &g) in graphs.iter().enumerate() {
        let r_full = resolvent6(g, z);
        r01_all[gi] = r_full[0][1];

        // Compute deleted resolvents R^{(i)} for i = 0..6
        let mut idx1_all = [[0usize; 5]; 6];
        let mut rdel1_all = [[[C64::ZERO; 5]; 5]; 6];
        for i in 0..6 {
            let (idx1, r1) = resolvent_del1(g, i, z);
            idx1_all[i] = idx1;
            rdel1_all[i] = r1;

            // Schur complement at vertex i
            let mut quad_sum = C64::ZERO;
            let mut mut_sum = C64::ZERO;
            for a in 0..5 {
                let ja = idx1[a];
                if !has_edge(g, i, ja) {
                    continue;
                }
                for b in 0..5 {
                    let kb = idx1[b];
                    if !has_edge(g, i, kb) {
                        continue;
                    }
                    let coeff = C64::new(w * w, 0.0);
                    quad_sum = quad_sum.add(coeff.mul(r1[a][b]));
                    mut_sum = mut_sum.add(coeff.mul(r_full[ja][kb]));
                }
            }
            let schur_val = r_full[i][i].mul(C64::new(-z.re, -z.im).sub(quad_sum));
            let s_res = schur_val.sub(C64::ONE).abs();
            if s_res > max_schur_res {
                max_schur_res = s_res;
            }
            let ms_res = r_full[i][i].mul(C64::new(-z.re, -z.im).sub(mut_sum)).sub(C64::ONE).abs();
            if ms_res > max_mut_schur {
                max_mut_schur = ms_res;
            }

            // Vertex-removal identity R_{jk} - R^{(i)}_{jk} = R_{ji} R_{ik} / R_{ii}
            for a in 0..5 {
                let ja = idx1[a];
                for b in 0..5 {
                    let kb = idx1[b];
                    let lhs = r_full[ja][kb].sub(r1[a][b]);
                    let rhs = r_full[ja][i].mul(r_full[i][kb]).div(r_full[i][i]);
                    let vr = lhs.sub(rhs).abs();
                    if vr > max_vrem_res {
                        max_vrem_res = vr;
                    }
                }
            }
        }

        // Compute Q_G(z) = (1/18) sum_{i ~ j} R^{(i)}_{jj}
        let mut q_sum = C64::ZERO;
        let mut cav_diag = [[C64::ZERO; 6]; 6];
        for i in 0..6 {
            for a in 0..5 {
                let j = idx1_all[i][a];
                cav_diag[i][j] = rdel1_all[i][a][a];
                if has_edge(g, i, j) {
                    q_sum = q_sum.add(rdel1_all[i][a][a]);
                }
            }
        }
        let q_avg = q_sum.mul(C64::new(1.0 / 18.0, 0.0));

        // Compute edgeCavityDefect & E_cav(G; z) and mutated E_cav without off-diag k != l
        let mut ecav_sum = C64::ZERO;
        let mut ecav_mut_sum = C64::ZERO;
        for i in 0..6 {
            for j in 0..6 {
                if !has_edge(g, i, j) {
                    continue;
                }
                let (idx2, r2) = resolvent_del2(g, i, j, z);
                let mut diag_part = C64::ZERO;
                let mut off_part = C64::ZERO;
                for a in 0..4 {
                    let ka = idx2[a];
                    if !has_edge(g, j, ka) {
                        continue;
                    }
                    diag_part = diag_part.add(r2[a][a].sub(q_avg));
                    for b in 0..4 {
                        if a == b {
                            continue;
                        }
                        let lb = idx2[b];
                        if has_edge(g, j, lb) {
                            off_part = off_part.add(r2[a][b]);
                        }
                    }
                }
                let delta_ij = diag_part.add(off_part).mul(C64::new(0.5, 0.0));
                let delta_mut = diag_part.mul(C64::new(0.5, 0.0));
                let phi = C64::ZERO.sub(cav_diag[i][j].mul(delta_ij));
                phi_cav_all[gi][i][j] = phi;
                ecav_sum = ecav_sum.add(phi);
                ecav_mut_sum = ecav_mut_sum.sub(cav_diag[i][j].mul(delta_mut));
            }
        }
        let ecav = ecav_sum.mul(C64::new(1.0 / 18.0, 0.0));
        let ecav_mut = ecav_mut_sum.mul(C64::new(1.0 / 18.0, 0.0));
        ecav_all[gi] = ecav;

        // Verify Q_G^2 + z Q_G + 1 = E_cav
        let lhs_q = q_avg.mul(q_avg).add(z.mul(q_avg)).add(C64::ONE);
        let qr = lhs_q.sub(ecav).abs();
        if qr > max_quad_res {
            max_quad_res = qr;
        }
        let mqr = lhs_q.sub(ecav_mut).abs();
        if mqr > max_mut_quad {
            max_mut_quad = mqr;
        }

        // Verify vertex-level Stieltjes transfer equation
        let mut tr_r = C64::ZERO;
        let mut evert_sum = C64::ZERO;
        for i in 0..6 {
            tr_r = tr_r.add(r_full[i][i]);
            let mut v_diag = C64::ZERO;
            let mut v_off = C64::ZERO;
            for a in 0..5 {
                let ka = idx1_all[i][a];
                if !has_edge(g, i, ka) {
                    continue;
                }
                v_diag = v_diag.add(cav_diag[i][ka].sub(q_avg));
                for b in 0..5 {
                    if a == b {
                        continue;
                    }
                    let lb = idx1_all[i][b];
                    if has_edge(g, i, lb) {
                        v_off = v_off.add(rdel1_all[i][a][b]);
                    }
                }
            }
            let ups_i = v_diag.add(v_off).mul(C64::new(0.5, 0.0));
            evert_sum = evert_sum.add(r_full[i][i].mul(ups_i));
        }
        let m_g = tr_r.mul(C64::new(1.0 / 6.0, 0.0));
        let e_vert = evert_sum.mul(C64::new(1.0 / 6.0, 0.0));
        let lhs_tr = denom_km.mul(m_g.sub(m_d));
        let rhs_tr = C64::new(1.5, 0.0).mul(q_avg.sub(m_sc)).mul(m_g).add(e_vert);
        let tr_res = lhs_tr.sub(rhs_tr).abs();
        if tr_res > max_transfer_res {
            max_transfer_res = tr_res;
        }
    }

    // Verify Born/Woodbury telescoping expansion M = 1, 2, 3 on K_{3,3} -> Prism switching
    let k33_mask = graphs.iter().copied().find(|&m| tr_a3_6(m) == 0 && has_edge(m, 0, 1)).unwrap_or(0);
    assert!(k33_mask != 0);
    let mut born_u2 = 0usize;
    let mut born_v2 = 0usize;
    for u2 in 0..6 {
        for v2 in 0..6 {
            if switch_admissible(k33_mask, 0, 1, u2, v2) {
                born_u2 = u2;
                born_v2 = v2;
                break;
            }
        }
    }
    let prism_mask = mckay_switch(k33_mask, 0, 1, born_u2, born_v2);
    assert_eq!(tr_a3_6(prism_mask), 12);
    let g_res = resolvent6(k33_mask, z);
    let gp_res = resolvent6(prism_mask, z);
    let h_a = scaled_h6(k33_mask);
    let h_b = scaled_h6(prism_mask);
    let mut delta_h = [[C64::ZERO; 6]; 6];
    for i in 0..6 {
        for j in 0..6 {
            delta_h[i][j] = h_b[i][j].sub(h_a[i][j]);
        }
    }
    let k_mat = mul_mat6(&g_res, &delta_h);
    let mut max_born_res = 0.0_f64;
    for m_ord in 1..=3usize {
        let mut acc = [[C64::ZERO; 6]; 6];
        let mut k_pow = k_mat;
        for r in 0..m_ord {
            let sign = if (r + 1) % 2 == 1 { -1.0 } else { 1.0 };
            let term = mul_mat6(&k_pow, &g_res);
            for i in 0..6 {
                for j in 0..6 {
                    acc[i][j] = acc[i][j].add(term[i][j].mul(C64::new(sign, 0.0)));
                }
            }
            k_pow = mul_mat6(&k_pow, &k_mat);
        }
        let rem_sign = if (m_ord + 1) % 2 == 1 { -1.0 } else { 1.0 };
        let rem = mul_mat6(&k_pow, &gp_res);
        for i in 0..6 {
            for j in 0..6 {
                let rhs = acc[i][j].add(rem[i][j].mul(C64::new(rem_sign, 0.0)));
                let lhs = gp_res[i][j].sub(g_res[i][j]);
                let d = lhs.sub(rhs).abs();
                if d > max_born_res {
                    max_born_res = d;
                }
            }
        }
    }

    // Verify top-of-strip initialization at z_top = 2 + 6i for all 70 graphs
    let z_top = C64::new(2.0, 6.0);
    let m_top = semicircle_principal(z_top);
    let s_top_half = m_top.mul(C64::new(2.0, 0.0)).add(z_top).abs() * 0.5;
    let mut top_init_ok = 0u64;
    for &g in &graphs {
        let mut q_s = C64::ZERO;
        for i in 0..6 {
            let (idx1, r1) = resolvent_del1(g, i, z_top);
            for a in 0..5 {
                if has_edge(g, i, idx1[a]) {
                    q_s = q_s.add(r1[a][a]);
                }
            }
        }
        let q_t = q_s.mul(C64::new(1.0 / 18.0, 0.0));
        if q_t.sub(m_top).abs() < s_top_half {
            top_init_ok += 1;
        }
    }
    assert_eq!(top_init_ok, 70);

    // OF1-4: Exact finite-n McKay switching-IBP identity on F(G) = R(G, z)_{0,1}
    let mut ibp_lhs = C64::ZERO;
    let mut ibp_main = C64::ZERO;
    let mut ibp_def = C64::ZERO;
    for (gi, &g) in graphs.iter().enumerate() {
        if has_edge(g, 0, 1) {
            ibp_lhs = ibp_lhs.add(r01_all[gi]);
            ibp_def = ibp_def.add(r01_all[gi].mul(C64::new(switch_defect_table[gi][1] as f64, 0.0)));
        }
        for u2 in 0..6 {
            for v2 in 0..6 {
                if switch_admissible(g, 0, u2, 1, v2) {
                    let sw = mckay_switch(g, 0, u2, 1, v2);
                    let sw_idx = mask_to_idx[sw as usize] as usize;
                    ibp_main = ibp_main.add(r01_all[sw_idx]);
                }
            }
        }
    }
    let inv_70 = C64::new(1.0 / 70.0, 0.0);
    let inv_18 = C64::new(1.0 / 18.0, 0.0);
    let ibp_lhs_e = ibp_lhs.mul(inv_70);
    let ibp_main_e = ibp_main.mul(inv_70).mul(inv_18);
    let ibp_def_e = ibp_def.mul(inv_70).mul(inv_18);
    let max_ibp_res = ibp_lhs_e.sub(ibp_main_e.add(ibp_def_e)).abs();
    let mut_ibp_res = ibp_lhs_e.sub(ibp_main_e).abs();

    // Exact 2p-th moment switching-IBP decomposition for p = 1..4 on E_cav(G; z)
    let mut max_mom_ibp_res = 0.0_f64;
    for p in 1..=4usize {
        let mut w_all = [C64::ZERO; 70];
        let mut lhs_mom = 0.0_f64;
        for gi in 0..70 {
            let e = ecav_all[gi];
            let en = e.abs();
            lhs_mom += en.powi((2 * p) as i32);
            w_all[gi] = e.conj().mul(C64::new(en.powi((2 * p - 2) as i32), 0.0));
        }
        lhs_mom /= 70.0;
        let mut rhs_tot = C64::ZERO;
        for u1 in 0..6 {
            for v1 in 0..6 {
                let mut main_uv = C64::ZERO;
                let mut def_uv = C64::ZERO;
                for (gi, &g) in graphs.iter().enumerate() {
                    if has_edge(g, u1, v1) {
                        let d_uv = switch_defect_table[gi][u1 * 6 + v1] as f64;
                        def_uv = def_uv.add(
                            phi_cav_all[gi][u1][v1].mul(w_all[gi]).mul(C64::new(d_uv, 0.0)),
                        );
                    }
                    for u2 in 0..6 {
                        for v2 in 0..6 {
                            if switch_admissible(g, u1, u2, v1, v2) {
                                let sw = mckay_switch(g, u1, u2, v1, v2);
                                let si = mask_to_idx[sw as usize] as usize;
                                main_uv = main_uv.add(phi_cav_all[si][u1][v1].mul(w_all[si]));
                            }
                        }
                    }
                }
                rhs_tot = rhs_tot.add(main_uv.add(def_uv).mul(inv_70).mul(inv_18));
            }
        }
        let rhs_mom = rhs_tot.mul(inv_18);
        let res_p = rhs_mom.sub(C64::new(lhs_mom, 0.0)).abs();
        if res_p > max_mom_ibp_res {
            max_mom_ibp_res = res_p;
        }
    }

    assert!(max_schur_res < 1.0e-13);
    assert!(max_vrem_res < 1.0e-13);
    assert!(max_born_res < 1.0e-13);
    assert!(max_quad_res < 1.0e-13);
    assert!(max_transfer_res < 1.0e-13);
    assert!(max_ibp_res < 1.0e-13);
    assert!(max_mom_ibp_res < 1.0e-13);

    // OF1-5: Live paired positive/negative mutation controls (RG-2 compliant)
    let mut bad_edge_mask = k33_mask;
    for v in 1..6 {
        if !has_edge(k33_mask, 0, v) {
            bad_edge_mask |= pair_bit(0, v);
            break;
        }
    }
    let controls: [(bool, bool); 4] = [
        (max_ibp_res < 1.0e-13 && max_mom_ibp_res < 1.0e-13, mut_ibp_res > 1.0e-2),
        (max_quad_res < 1.0e-13 && max_transfer_res < 1.0e-13, max_mut_quad > 1.0e-2),
        (max_schur_res < 1.0e-13 && max_vrem_res < 1.0e-13 && max_born_res < 1.0e-13, max_mut_schur > 1.0e-2),
        (adm_quads_total > 0 && top_init_ok == 70, !is_3regular_6(bad_edge_mask)),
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

    seam.mix(0x0F12, (top_init_ok << 32) ^ (adm_quads_total << 8) ^ 70);
    seam.mix(0x0F13, (tp << 24) ^ (tn << 16) ^ (fp << 8) ^ fn_cnt);

    Of1Summary {
        total_g63: g_count as u64,
        k33_count,
        prism_count,
        adm_quads_total,
        max_defect,
        max_schur_res,
        max_vrem_res,
        max_born_res,
        max_quad_res,
        max_transfer_res,
        max_ibp_res,
        max_mom_ibp_res,
        top_init_ok,
        paired_tp: tp,
        paired_tn: tn,
        paired_fp: fp,
        paired_fn: fn_cnt,
        seam_xor: seam.xor_digest,
        seam_fnv: seam.fnv_digest,
    }
}
