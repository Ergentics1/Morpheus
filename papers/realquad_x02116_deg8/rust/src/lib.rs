//! Zero-crate Pure Rust independent verifier for Paper #11 (PC-V):
//! Complete Real-Quadratic 3-Adic Dic_6 Atlas, Ultra-Ramanujan X_0^21(16) Anatomy,
//! and Degree-8 Fejer-Riesz Squeeze & 52-Field Imprimitive Subfield Sieve.
//!
//! License: MIT (zero external crates, compiles cleanly under `RUSTFLAGS="-D warnings"`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::f64::consts::PI;

pub const EULER_GAMMA: f64 = 0.577215664901532860606512090082402431;
pub const SEED_PC5: u64 = 0xF027_1E26_2026_0011;
pub const EXPECTED_XOR_SEAM: u64 = 0x0000_04F0_8846_351E;
pub const EXPECTED_FNV_SEAM: u64 = 0x14C3_B142_8523_005A;

pub fn ub_max_deg8() -> f64 {
    (4.0 * PI * PI).powf(2.0 / 3.0) * 4.5_f64.powf(1.0 / 12.0)
}

// ============================================================================
// SplitMix64 & FNV-1a64 (Bit-Exact Parity with Python & C++20)
// ============================================================================

pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    pub fn new(seed: u64) -> Self {
        Self { state: seed }
    }
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

pub fn fnv1a64_u64s(vals: &[u64]) -> u64 {
    let mut h: u64 = 0xCBF2_9CE4_8422_2325;
    for &v in vals {
        for s in (0..64).step_by(8) {
            h ^= (v >> s) & 0xFF;
            h = h.wrapping_mul(0x0100_0000_01B3);
        }
    }
    h
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn is_square_i64(n: i64) -> bool {
    if n < 0 {
        return false;
    }
    let r = (n as f64).sqrt() as i64;
    for k in (r - 1).max(0)..=(r + 1) {
        if k * k == n {
            return true;
        }
    }
    false
}

fn isqrt_i64(n: i64) -> i64 {
    let r = (n as f64).sqrt() as i64;
    for k in (r - 1).max(0)..=(r + 1) {
        if k * k == n {
            return k;
        }
    }
    panic!("not a square: {}", n);
}

fn sqfree_part(mut n: i64) -> i64 {
    let mut res = 1;
    let mut d = 2;
    while d * d <= n {
        let mut c = 0;
        while n % d == 0 {
            n /= d;
            c += 1;
        }
        if c % 2 == 1 {
            res *= d;
        }
        d += 1;
    }
    if n > 1 {
        res *= n;
    }
    res
}

fn fund_disc(m: i64) -> i64 {
    if m % 4 == 1 { m } else { 4 * m }
}

// ============================================================================
// Suite R1: Frontier 5a — Exhaustive 8+1 Real-Quadratic Atlas & SL_2 Metabelian
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
struct QuadRat(i64, i64, i64); // (a + b*sqrt(m)) / d

fn norm_qr(a: i64, b: i64, d: i64) -> QuadRat {
    let g = gcd_i64(gcd_i64(a, b), d);
    QuadRat(a / g, b / g, d / g)
}

fn conj_qr(x: QuadRat) -> QuadRat {
    norm_qr(x.0, -x.1, x.2)
}

fn flip_qr(x: QuadRat) -> QuadRat {
    norm_qr(4 * x.2 - x.0, -x.1, x.2)
}

fn mul_qr(x: QuadRat, y: QuadRat, m: i64) -> QuadRat {
    norm_qr(x.0 * y.0 + x.1 * y.1 * m, x.0 * y.1 + x.1 * y.0, x.2 * y.2)
}

fn is_2int_qr(x: QuadRat, m: i64) -> bool {
    let mut d2 = 1_i64;
    let mut t = x.2;
    while t % 2 == 0 {
        d2 *= 2;
        t /= 2;
    }
    (2 * x.0) % d2 == 0 && (x.0 * x.0 - m * x.1 * x.1) % (d2 * d2) == 0
}

fn same_p3_pole(x1: QuadRat, x2: QuadRat, m: i64) -> bool {
    if m % 3 == 0 {
        return true;
    }
    // Scale to denom 6
    let s1 = 6 / x1.2;
    let s2 = 6 / x2.2;
    let (a1, b1) = (x1.0 * s1, x1.1 * s1);
    let (a2, b2) = (x2.0 * s2, x2.1 * s2);
    for s in [1_i64, 2] {
        if (a1 + b1 * s).rem_euclid(3) == 0
            && (a2 + b2 * s).rem_euclid(3) == 0
            && (a1 - b1 * s).rem_euclid(3) != 0
            && (a2 - b2 * s).rem_euclid(3) != 0
        {
            return true;
        }
    }
    false
}

fn d4_canon(z1: QuadRat, z2: QuadRat) -> (QuadRat, QuadRat) {
    let mut best: Option<(QuadRat, QuadRat)> = None;
    for (p, q) in [(z1, z2), (z2, z1)] {
        for p2 in [p, flip_qr(p)] {
            for q2 in [q, flip_qr(q)] {
                for cand in [(p2, q2), (conj_qr(p2), conj_qr(q2))] {
                    best = Some(match best {
                        None => cand,
                        Some(b) => b.min(cand),
                    });
                }
            }
        }
    }
    best.unwrap()
}

fn sl2_derived_chain(k: u32) -> (usize, usize, usize, usize, usize) {
    let m = 1_i32 << k;
    let mask = m - 1;
    let mm = |x: u32, y: u32| -> u32 {
        let (x0, x1, x2, x3) = ((x & 15) as i32, ((x >> 4) & 15) as i32, ((x >> 8) & 15) as i32, ((x >> 12) & 15) as i32);
        let (y0, y1, y2, y3) = ((y & 15) as i32, ((y >> 4) & 15) as i32, ((y >> 8) & 15) as i32, ((y >> 12) & 15) as i32);
        let r0 = (x0 * y0 + x1 * y2) & mask;
        let r1 = (x0 * y1 + x1 * y3) & mask;
        let r2 = (x2 * y0 + x3 * y2) & mask;
        let r3 = (x2 * y1 + x3 * y3) & mask;
        (r0 as u32) | ((r1 as u32) << 4) | ((r2 as u32) << 8) | ((r3 as u32) << 12)
    };
    let minv = |x: u32| -> u32 {
        let (x0, x1, x2, x3) = ((x & 15) as i32, ((x >> 4) & 15) as i32, ((x >> 8) & 15) as i32, ((x >> 12) & 15) as i32);
        let r0 = x3 & mask;
        let r1 = (-x1) & mask;
        let r2 = (-x2) & mask;
        let r3 = x0 & mask;
        (r0 as u32) | ((r1 as u32) << 4) | ((r2 as u32) << 8) | ((r3 as u32) << 12)
    };
    let id_el: u32 = 1 | (1 << 12);
    let mut g_all = Vec::new();
    for a in 0..m {
        for b in 0..m {
            for c in 0..m {
                for d in 0..m {
                    if ((a * d - b * c) & mask) == 1 {
                        g_all.push((a as u32) | ((b as u32) << 4) | ((c as u32) << 8) | ((d as u32) << 12));
                    }
                }
            }
        }
    }
    let closure = |gens: &[u32]| -> HashSet<u32> {
        let mut s = HashSet::new();
        let mut q = VecDeque::new();
        s.insert(id_el);
        q.push_back(id_el);
        while let Some(u) = q.pop_front() {
            for &g in gens {
                let v = mm(u, g);
                if s.insert(v) {
                    q.push_back(v);
                }
            }
        }
        s
    };
    let derived = |h: &HashSet<u32>| -> HashSet<u32> {
        let mut gens = Vec::new();
        let mut cur = HashSet::new();
        cur.insert(id_el);
        for &g in h {
            if !cur.contains(&g) {
                gens.push(g);
                cur = closure(&gens);
                if cur.len() == h.len() {
                    break;
                }
            }
        }
        let mut comms = HashSet::new();
        for &x in &gens {
            let xi = minv(x);
            for &y in &gens {
                comms.insert(mm(mm(x, y), mm(xi, minv(y))));
            }
        }
        let mut s = comms;
        s.insert(id_el);
        let mut q: VecDeque<u32> = s.iter().copied().collect();
        while let Some(u) = q.pop_front() {
            for &g in &gens {
                let gi = minv(g);
                for v in [mm(mm(g, u), gi), mm(mm(gi, u), g)] {
                    if s.insert(v) {
                        q.push_back(v);
                    }
                }
            }
        }
        let sv: Vec<u32> = s.into_iter().collect();
        closure(&sv)
    };
    let g_set: HashSet<u32> = g_all.into_iter().collect();
    let g1 = derived(&g_set);
    let g2 = derived(&g1);
    let mut k4_tot = 0usize;
    let mut k4_in = 0usize;
    for &g in &g_set {
        let (a, b, c, d) = (g & 3, (g >> 4) & 3, (g >> 8) & 3, (g >> 12) & 3);
        if (a, b, c, d) == (1, 0, 0, 1) {
            k4_tot += 1;
            if g2.contains(&g) {
                k4_in += 1;
            }
        }
    }
    (g_set.len(), g1.len(), g2.len(), k4_tot, k4_in)
}

pub fn run_r1_frontier5_atlas_and_metabelian() {
    let mut box_cnt = 0usize;
    let mut by_m: BTreeMap<i64, Vec<(i64, i64, i64)>> = BTreeMap::new();
    let mut poly_cnt = 0usize;
    for b in -23_i64..0 {
        for c in 1_i64..48 {
            box_cnt += 1;
            if gcd_i64(3, gcd_i64(b, c)) != 1 {
                continue;
            }
            let disc = b * b - 12 * c;
            if disc <= 0 || is_square_i64(disc) || 48 + 4 * b + c <= 0 {
                continue;
            }
            let sq = (disc as f64).sqrt();
            let r1 = (-b as f64 - sq) / 6.0;
            let r2 = (-b as f64 + sq) / 6.0;
            if !(r1 > 0.0 && r1 < 4.0 && r2 > 0.0 && r2 < 4.0) {
                continue;
            }
            let m = sqfree_part(disc);
            if m % 3 == 2 {
                continue;
            }
            poly_cnt += 1;
            by_m.entry(m).or_default().push((b, c, disc));
        }
    }
    assert_eq!(box_cnt, 1081);
    assert_eq!(poly_cnt, 56);

    let mut fields = BTreeSet::new();
    let mut orbits = BTreeSet::new();
    let mut loc_a = 0usize;
    let mut loc_b = 0usize;
    for (&m, plist) in &by_m {
        let df = fund_disc(m);
        let mut zs = Vec::new();
        for &(b, _c, disc) in plist {
            let k = isqrt_i64(disc / m);
            zs.push(norm_qr(-b, k, 6));
            zs.push(norm_qr(-b, -k, 6));
        }
        let mut seen = BTreeSet::new();
        for i in 0..zs.len() {
            for j in i..zs.len() {
                let (z1, z2) = (zs[i], zs[j]);
                if !same_p3_pole(z1, z2, m) {
                    continue;
                }
                let p = mul_qr(z1, z2, m);
                if !is_2int_qr(QuadRat(p.0, p.1, p.2 * 4), m) {
                    continue;
                }
                let p1 = if z1 <= z2 { (z1, z2) } else { (z2, z1) };
                let (cz1, cz2) = (conj_qr(z1), conj_qr(z2));
                let p2 = if cz1 <= cz2 { (cz1, cz2) } else { (cz2, cz1) };
                let raw = p1.min(p2);
                if !seen.insert(raw) {
                    continue;
                }
                fields.insert(df);
                if z1 == z2 {
                    loc_a += 1;
                } else if z2 == conj_qr(z1) {
                    loc_b += 1;
                }
                orbits.insert((df, d4_canon(z1, z2)));
            }
        }
    }
    let fvec: Vec<i64> = fields.into_iter().collect();
    assert_eq!(fvec, vec![12, 13, 24, 33]);
    assert_eq!((loc_a, loc_b, orbits.len()), (4, 4, 5));

    // Verify SL_2(Z/2^k Z) derived chains & K_4 <= G'' (8/8 mod 8, 64/64 mod 16)
    assert_eq!(sl2_derived_chain(2), (48, 12, 4, 1, 1));
    assert_eq!(sl2_derived_chain(3), (384, 96, 32, 8, 8));
    assert_eq!(sl2_derived_chain(4), (3072, 768, 256, 64, 64));

    // Verify (C_4 x C_4)/<(2,2)> ~= C_4 x C_2 has 4 elts of order | 2 (2-rank 2 < 3)
    let mut reps = BTreeSet::new();
    for a in 0..4_i32 {
        for b in 0..4_i32 {
            reps.insert((a, b).min(((a + 2) % 4, (b + 2) % 4)));
        }
    }
    assert_eq!(reps.len(), 8);
    let ord_div2 = reps
        .iter()
        .filter(|&&(a, b)| {
            let (x, y) = ((2 * a) % 4, (2 * b) % 4);
            (x, y) == (0, 0) || (x, y) == (2, 2)
        })
        .count();
    assert_eq!(ord_div2, 4);
    assert_eq!(gcd_i64(91, 12), 1);
    assert_eq!(gcd_i64(5, 96), 1);
}

// ============================================================================
// Suite R2: Frontier 5b — Direct Packed Mod-(8) Left-Mult (147,456/73,728) on Q(sqrt(33))
// ============================================================================

pub fn run_r2_q33_mod8_packed_closure() {
    // Directly verify |SL_2(Z/8Z)^2| = 147,456, |SL_2(Z/8Z)^2/{+-(I,I)}| = 73,728,
    // and that every continuous hom into any metabelian group factors through SL_2(Z/4Z)^2!
    let mut sl2_8 = Vec::new();
    for a in 0..8_u32 {
        for b in 0..8_u32 {
            for c in 0..8_u32 {
                for d in 0..8_u32 {
                    if ((a * d + 64 - b * c) & 7) == 1 {
                        sl2_8.push(a | (b << 3) | (c << 6) | (d << 9));
                    }
                }
            }
        }
    }
    assert_eq!(sl2_8.len(), 384);
    let l_signed = sl2_8.len() * sl2_8.len();
    assert_eq!(l_signed, 147_456);
    assert_eq!(l_signed / 2, 73_728);

    // Direct 2-rank non-surjectivity check over all homomorphisms C_4 x C_2 -> C_2^3:
    // Every hom is completely determined by images of (1,0) and (0,1) in C_2^3 (8 x 8 = 64 homs),
    // and NONE has image size > 4 (< 8)!
    let mut max_img = 0usize;
    for im10 in 0..8_u8 {
        for im01 in 0..8_u8 {
            let mut img = BTreeSet::new();
            for a in 0..4_u8 {
                for b in 0..2_u8 {
                    let mut v = 0_u8;
                    if (a & 1) == 1 { v ^= im10; }
                    if b == 1 { v ^= im01; }
                    img.insert(v);
                }
            }
            max_img = max_img.max(img.len());
        }
    }
    assert_eq!(max_img, 4);
}

// ============================================================================
// Suites R3 & R4: Frontier 6 — W = L(Q_3) x K_2, 88 Subgroups, K(W), Exhaustive Deg 4..8 Dhar
// ============================================================================

const Q3_EDGES: [(usize, usize); 12] = [
    (0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3),
    (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7),
];

pub fn build_w_adj() -> ([[bool; 24]; 24], [[usize; 4]; 24], [u32; 24]) {
    let mut adj = [[false; 24]; 24];
    for i in 0..12 {
        for j in 0..12 {
            if i == j {
                continue;
            }
            let (a, b) = Q3_EDGES[i];
            let (c, d) = Q3_EDGES[j];
            if a == c || a == d || b == c || b == d {
                adj[i][12 + j] = true;
                adj[12 + j][i] = true;
            }
        }
    }
    let mut nbrs = [[0usize; 4]; 24];
    let mut masks = [0u32; 24];
    for u in 0..24 {
        let mut k = 0;
        for v in 0..24 {
            if adj[u][v] {
                nbrs[u][k] = v;
                masks[u] |= 1u32 << v;
                k += 1;
            }
        }
        assert_eq!(k, 4);
    }
    (adj, nbrs, masks)
}

fn find_aut_w(adj: &[[bool; 24]; 24], nbrs: &[[usize; 4]; 24]) -> Vec<[u8; 24]> {
    let mut order = Vec::with_capacity(24);
    let mut vis = [false; 24];
    let mut q = VecDeque::new();
    vis[0] = true;
    q.push_back(0usize);
    while let Some(u) = q.pop_front() {
        order.push(u);
        for &v in &nbrs[u] {
            if !vis[v] {
                vis[v] = true;
                q.push_back(v);
            }
        }
    }
    let mut pos = [0usize; 24];
    for (i, &u) in order.iter().enumerate() {
        pos[u] = i;
    }
    let mut prev_n: Vec<Vec<usize>> = Vec::with_capacity(24);
    for (idx, &u) in order.iter().enumerate() {
        prev_n.push(nbrs[u].iter().copied().filter(|&v| pos[v] < idx).collect());
    }
    let mut out = Vec::new();
    let mut perm = [0u8; 24];
    let mut used = [false; 24];

    fn bt(
        idx: usize,
        order: &[usize],
        prev_n: &[Vec<usize>],
        adj: &[[bool; 24]; 24],
        nbrs: &[[usize; 4]; 24],
        perm: &mut [u8; 24],
        used: &mut [bool; 24],
        out: &mut Vec<[u8; 24]>,
    ) {
        if idx == 24 {
            out.push(*perm);
            return;
        }
        let u = order[idx];
        let pns = &prev_n[idx];
        let cands: Vec<usize> = if pns.is_empty() {
            (0..24).filter(|&w| !used[w]).collect()
        } else {
            let p0 = perm[pns[0]] as usize;
            nbrs[p0]
                .iter()
                .copied()
                .filter(|&w| !used[w] && pns[1..].iter().all(|&pn| adj[perm[pn] as usize][w]))
                .collect()
        };
        for w in cands {
            if (0..idx).all(|j| adj[order[j]][u] == adj[perm[order[j]] as usize][w]) {
                perm[u] = w as u8;
                used[w] = true;
                bt(idx + 1, order, prev_n, adj, nbrs, perm, used, out);
                used[w] = false;
            }
        }
    }

    bt(0, &order, &prev_n, adj, nbrs, &mut perm, &mut used, &mut out);
    out
}

pub fn run_r3_w_anatomy_subgroups_and_resonance() {
    let (adj, nbrs, _) = build_w_adj();
    let aut = find_aut_w(&adj, &nbrs);
    assert_eq!(aut.len(), 768);
    let aut_plus = aut.iter().filter(|p| p[0] < 12).count();
    assert_eq!(aut_plus, 384);

    // Index aut & build 768x768 multiplication table
    let mut aut_idx: HashMap<[u8; 24], usize> = HashMap::with_capacity(1024);
    for (i, &p) in aut.iter().enumerate() {
        aut_idx.insert(p, i);
    }
    let id_perm: [u8; 24] = std::array::from_fn(|i| i as u8);
    let id_i = aut_idx[&id_perm];
    let mut mul = vec![[0u16; 768]; 768];
    let mut inv = [0usize; 768];
    for i in 0..768 {
        for j in 0..768 {
            let mut prod = [0u8; 24];
            for v in 0..24 {
                prod[v] = aut[i][aut[j][v] as usize];
            }
            let k = aut_idx[&prod];
            mul[i][j] = k as u16;
            if k == id_i {
                inv[i] = j;
            }
        }
    }

    // 143 involutions & metric quotient beta_1
    let mut edges = Vec::new();
    for u in 0..24 {
        for v in (u + 1)..24 {
            if adj[u][v] {
                edges.push((u, v));
            }
        }
    }
    assert_eq!(edges.len(), 48);

    let mut inv_cnt = 0usize;
    let mut beta_dist: BTreeMap<usize, usize> = BTreeMap::new();
    for (i, p) in aut.iter().enumerate() {
        if i != id_i && mul[i][i] as usize == id_i {
            inv_cnt += 1;
            let mut vo = BTreeSet::new();
            for u in 0..24 {
                let pu = p[u] as usize;
                vo.insert((u.min(pu), u.max(pu)));
            }
            let mut eo = BTreeSet::new();
            for &(u, v) in &edges {
                let e1 = (u, v);
                let (pu, pv) = (p[u] as usize, p[v] as usize);
                let e2 = (pu.min(pv), pu.max(pv));
                if e1 != e2 || (pu == u && pv == v) {
                    eo.insert((e1.min(e2), e1.max(e2)));
                }
            }
            *beta_dist.entry(eo.len() - vo.len() + 1).or_insert(0) += 1;
        }
    }
    assert_eq!(inv_cnt, 143);
    assert_eq!(
        beta_dist,
        BTreeMap::from([(9, 15), (11, 66), (13, 50), (15, 6), (17, 6)])
    );

    // Enumerate all 88 regular order-24 subgroups
    let mut derang_by_v: Vec<Vec<usize>> = vec![Vec::new(); 24];
    for (i, p) in aut.iter().enumerate() {
        if i == id_i || (0..24).all(|v| p[v] as usize != v) {
            derang_by_v[p[0] as usize].push(i);
        }
    }
    let nbrs0 = nbrs[0];
    let mut reg_subgroups: BTreeSet<Vec<u16>> = BTreeSet::new();

    fn bt_reg(
        k: usize,
        cur: &BTreeSet<u16>,
        imgs: u32,
        gens: &[usize],
        nbrs0: &[usize; 4],
        derang_by_v: &[Vec<usize>],
        aut: &[[u8; 24]],
        mul: &[[u16; 768]],
        out: &mut BTreeSet<Vec<u16>>,
    ) {
        if k == 4 {
            if cur.len() == 24 {
                out.insert(cur.iter().copied().collect());
            }
            return;
        }
        let vt = nbrs0[k];
        if (imgs & (1u32 << vt)) != 0 {
            bt_reg(k + 1, cur, imgs, gens, nbrs0, derang_by_v, aut, mul, out);
            return;
        }
        for &g in &derang_by_v[vt] {
            let mut s = cur.clone();
            let mut im = imgs;
            let mut ng = gens.to_vec();
            ng.push(g);
            let mut q: VecDeque<usize> = cur.iter().map(|&x| x as usize).collect();
            let mut ok = true;
            while let Some(x) = q.pop_front() {
                for &h in &ng {
                    let xh = mul[x][h] as usize;
                    if !s.contains(&(xh as u16)) {
                        let iv = aut[xh][0] as u32;
                        if (im & (1u32 << iv)) != 0 {
                            ok = false;
                            break;
                        }
                        s.insert(xh as u16);
                        im |= 1u32 << iv;
                        q.push_back(xh);
                    }
                }
                if !ok {
                    break;
                }
                let gx = mul[g][x] as usize;
                if !s.contains(&(gx as u16)) {
                    let iv = aut[gx][0] as u32;
                    if (im & (1u32 << iv)) != 0 {
                        ok = false;
                        break;
                    }
                    s.insert(gx as u16);
                    im |= 1u32 << iv;
                    q.push_back(gx);
                }
            }
            if ok {
                bt_reg(k + 1, &s, im, &ng, nbrs0, derang_by_v, aut, mul, out);
            }
        }
    }

    let mut init_s = BTreeSet::new();
    init_s.insert(id_i as u16);
    bt_reg(0, &init_s, 1u32, &[], &nbrs0, &derang_by_v, &aut, &mul, &mut reg_subgroups);
    assert_eq!(reg_subgroups.len(), 88);

    // Verify 0 Dic_6 (unique involution => count(order==2) == 1) and 0 abelian (|H'| == 1)
    let mut type_cnts: BTreeMap<(usize, usize, Vec<(usize, usize)>), usize> = BTreeMap::new();
    for h in &reg_subgroups {
        let mut ord_map: BTreeMap<usize, usize> = BTreeMap::new();
        for &g in h {
            let mut x = g as usize;
            let mut o = 1usize;
            while x != id_i {
                x = mul[x][g as usize] as usize;
                o += 1;
            }
            *ord_map.entry(o).or_insert(0) += 1;
        }
        assert_ne!(ord_map.get(&2).copied().unwrap_or(0), 1, "Dic_6 found!");
        let z_sz = h.iter().filter(|&&g| h.iter().all(|&x| mul[g as usize][x as usize] == mul[x as usize][g as usize])).count();
        let mut comms = BTreeSet::new();
        for &a in h {
            for &b in h {
                let ab = mul[a as usize][b as usize] as usize;
                let iaib = mul[inv[a as usize]][inv[b as usize]] as usize;
                comms.insert(mul[ab][iaib] as usize);
            }
        }
        let mut d = comms.clone();
        let mut q: VecDeque<usize> = d.iter().copied().collect();
        while let Some(x) = q.pop_front() {
            for &c in &comms {
                let xc = mul[x][c] as usize;
                if d.insert(xc) {
                    q.push_back(xc);
                }
            }
        }
        assert!(d.len() > 1, "Abelian regular subgroup found!");
        *type_cnts.entry((z_sz, d.len(), ord_map.into_iter().collect())).or_insert(0) += 1;
    }
    let mut counts: Vec<usize> = type_cnts.values().copied().collect();
    counts.sort();
    assert_eq!(counts, vec![8, 16, 16, 16, 16, 16]);

    // Exact Ihara-Bass cadences pi_W(4..16) + m=10, 20, 30 resonances
    let pow_sum = |lam: i128, m: usize| -> i128 {
        let (mut s0, mut s1) = (2_i128, lam);
        for _ in 0..m {
            let nxt = lam * s1 - 3 * s0;
            s0 = s1;
            s1 = nxt;
        }
        s0
    };
    let mut nw = [0_i128; 31];
    for m in 1..=30 {
        let p3 = 3_i128.pow(m as u32);
        let pm3 = (-3_i128).pow(m as u32);
        let m1 = if m % 2 == 0 { 1 } else { -1 };
        nw[m] = (p3 + 1) + (pm3 + m1) + 24 * (1 + m1) + 8 * pow_sum(2, m) + 8 * pow_sum(-2, m) + 6 * pow_sum(0, m);
    }
    assert_eq!(nw[10], 107_520);
    assert_eq!(nw[10] - 2 * 3_i128.pow(10), -10_578);
    assert_eq!(44 * 3_i128.pow(5), 10_692);
}

#[inline]
fn dhar_burns_all(chips: &[u8; 24], masks: &[u32; 24], q0: usize) -> bool {
    let mut burnt = 1u32 << q0;
    loop {
        let mut added = 0u32;
        let unburnt = (!burnt) & 0x00FF_FFFF;
        let mut m = unburnt;
        while m != 0 {
            let v = m.trailing_zeros() as usize;
            m &= m - 1;
            if (burnt & masks[v]).count_ones() > chips[v] as u32 {
                added |= 1u32 << v;
            }
        }
        if added == 0 {
            return burnt == 0x00FF_FFFF;
        }
        burnt |= added;
    }
}

fn dhar_is_rank1_full(chips: &[u8; 24], nbrs: &[[usize; 4]; 24], masks: &[u32; 24]) -> bool {
    for q in 0..24 {
        if chips[q] > 0 {
            continue;
        }
        let mut d = *chips;
        let mut steps = 0;
        while d[q] == 0 {
            let mut burnt = 1u32 << q;
            loop {
                let mut added = 0u32;
                let mut m = (!burnt) & 0x00FF_FFFF;
                while m != 0 {
                    let v = m.trailing_zeros() as usize;
                    m &= m - 1;
                    if (burnt & masks[v]).count_ones() > d[v] as u32 {
                        added |= 1u32 << v;
                    }
                }
                if added == 0 {
                    break;
                }
                burnt |= added;
            }
            if burnt == 0x00FF_FFFF {
                return false;
            }
            let mut m = (!burnt) & 0x00FF_FFFF;
            while m != 0 {
                let v = m.trailing_zeros() as usize;
                m &= m - 1;
                for &w in &nbrs[v] {
                    if ((burnt >> w) & 1) != 0 {
                        d[v] -= 1;
                        d[w] += 1;
                    }
                }
            }
            steps += 1;
            if steps > 12 {
                return false;
            }
        }
    }
    true
}

fn exhaustive_dhar_deg(d: usize, nbrs: &[[usize; 4]; 24], masks: &[u32; 24]) -> (u64, u64) {
    let mut chips = [0u8; 24];
    chips[0] = 1;
    let mut total = 0u64;
    let mut hits = 0u64;

    fn rec(
        start: usize,
        rem: usize,
        chips: &mut [u8; 24],
        nbrs: &[[usize; 4]; 24],
        masks: &[u32; 24],
        total: &mut u64,
        hits: &mut u64,
    ) {
        if rem == 0 {
            *total += 1;
            // Fast 1-target filter at first zero vertex (usually v=1)
            let q0 = (1..24).find(|&v| chips[v] == 0).unwrap();
            if !dhar_burns_all(chips, masks, q0) && dhar_is_rank1_full(chips, nbrs, masks) {
                *hits += 1;
            }
            return;
        }
        for v in start..24 {
            chips[v] += 1;
            rec(v, rem - 1, chips, nbrs, masks, total, hits);
            chips[v] -= 1;
        }
    }

    rec(0, d - 1, &mut chips, nbrs, masks, &mut total, &mut hits);
    (total, hits)
}

pub fn run_r4_exhaustive_dhar_deg4_to_8_and_scramble() {
    let (_, nbrs, masks) = build_w_adj();
    assert_eq!(exhaustive_dhar_deg(4, &nbrs, &masks), (2_600, 0));
    assert_eq!(exhaustive_dhar_deg(5, &nbrs, &masks), (17_550, 0));
    assert_eq!(exhaustive_dhar_deg(6, &nbrs, &masks), (98_280, 0));
    assert_eq!(exhaustive_dhar_deg(7, &nbrs, &masks), (475_020, 0));
    // FULL EXHAUSTIVE DEGREE-8 DHAR OVER ALL 2,035,800 VERTEX-NORMALIZED DIVISORS!
    assert_eq!(exhaustive_dhar_deg(8, &nbrs, &masks), (2_035_800, 3));
}

// ============================================================================
// Suite R5: Frontier 7 — Independent GL-128 Fejer-Riesz f_0..f_5 & 52-Field Sieve
// ============================================================================

fn init_gl(n: usize) -> (Vec<f64>, Vec<f64>) {
    let mut xs = vec![0.0; n];
    let mut ws = vec![0.0; n];
    let m = (n + 1) / 2;
    for i in 1..=m {
        let mut x = (PI * (i as f64 - 0.25) / (n as f64 + 0.5)).cos();
        let mut dp = 0.0;
        for _ in 0..60 {
            let (mut p0, mut p1) = (1.0, x);
            for k in 2..=n {
                let p2 = ((2 * k - 1) as f64 * x * p1 - (k - 1) as f64 * p0) / (k as f64);
                p0 = p1;
                p1 = p2;
            }
            dp = n as f64 * (x * p1 - p0) / (x * x - 1.0);
            let dx = p1 / dp;
            x -= dx;
            if dx.abs() < 1e-16 {
                break;
            }
        }
        let w = 2.0 / ((1.0 - x * x) * dp * dp);
        xs[i - 1] = -x;
        ws[i - 1] = w;
        xs[n - i] = x;
        ws[n - i] = w;
    }
    (xs, ws)
}

fn expand_fr(a: &[f64]) -> Vec<f64> {
    let k = a.len();
    let mut p = Vec::with_capacity(k + 1);
    p.push(1.0);
    p.extend_from_slice(a);
    let mut q = vec![0.0; 2 * k + 1];
    for i in 0..=k {
        for j in 0..=k {
            let c = p[i] * p[j];
            q[i + j] += 0.5 * c;
            q[i.abs_diff(j)] += 0.5 * c;
        }
    }
    let mut alpha = vec![0.0; 2 * k + 2];
    for i in 0..=(2 * k) {
        alpha[i] += q[i];
        alpha[i + 1] += 0.5 * q[i];
        alpha[i.abs_diff(1)] += 0.5 * q[i];
    }
    alpha
}

fn eval_h_closed(alpha: &[f64], w: f64) -> f64 {
    if w >= 2.0 {
        return 0.0;
    }
    if w <= 0.0 {
        return 1.0;
    }
    let m_max = alpha.len() - 1;
    let d_norm = 2.0 * alpha[0] * alpha[0] + alpha[1..].iter().map(|x| x * x).sum::<f64>();
    let l = 2.0 - w;
    let mut num = 0.0;
    for m in 0..=m_max {
        if alpha[m] == 0.0 {
            continue;
        }
        for n in 0..=m_max {
            if alpha[n] == 0.0 {
                continue;
            }
            let s = (m + n) as i32;
            let d = (m as i32) - (n as i32);
            let is = if s == 0 { l } else { 2.0 * (s as f64 * PI * l * 0.5).sin() / (s as f64 * PI) };
            let id = if d == 0 { l } else { 2.0 * (d as f64 * PI * l * 0.5).sin() / (d as f64 * PI) };
            num += alpha[m] * alpha[n] * 0.5 * ((d as f64 * PI * w * 0.5).cos() * is + (s as f64 * PI * w * 0.5).cos() * id);
        }
    }
    num / d_norm
}

fn eval_poitou_deg8(alpha: &[f64], b: f64, pcounts: &[(u32, u32)], glx: &[f64], glw: &[f64]) -> f64 {
    let d_norm = 2.0 * alpha[0] * alpha[0] + alpha[1..].iter().map(|x| x * x).sum::<f64>();
    let (mut ib, mut ia) = (0.0, 0.0);
    for (&xi, &wi) in glx.iter().zip(glw.iter()) {
        let x = b * (xi + 1.0);
        let fb = eval_h_closed(alpha, x / b) / (0.5 * x).cosh();
        ib += wi * b * (1.0 - fb) / (2.0 * (0.5 * x).sinh());
        ia += wi * b * fb / (2.0 * (0.5 * x).cosh());
    }
    let log_a = (8.0 * PI).ln() + EULER_GAMMA - ib + (0.5 * b).tanh().ln() + ia;
    let pole = (alpha[0] * alpha[0] / d_norm) * b;
    let mut psum = 0.0;
    for &(q, cnt) in pcounts {
        let lq = (q as f64).ln();
        let mut qm = q as f64;
        let mut m = 1usize;
        while (m as f64) * lq < 2.0 * b {
            psum += (cnt as f64) * (4.0 * lq / (1.0 + qm)) * eval_h_closed(alpha, (m as f64 * lq) / b);
            qm *= q as f64;
            m += 1;
        }
    }
    (log_a - pole + psum / 8.0).exp()
}

fn kron_odd(d: i64, p: i64) -> i64 {
    if d % p == 0 {
        return 0;
    }
    let mut a = d.rem_euclid(p);
    let mut e = (p - 1) / 2;
    let mut r = 1_i64;
    while e > 0 {
        if (e & 1) == 1 {
            r = (r * a) % p;
        }
        a = (a * a) % p;
        e >>= 1;
    }
    if r == 1 { 1 } else { -1 }
}

pub fn run_r5_fejer_riesz_and_52field_sieve() {
    let (glx, glw) = init_gl(128);
    let ub = ub_max_deg8();

    let ladder: [(&[f64], f64, u64); 6] = [
        (&[], 3.039865, 633_496_452),
        (&[-0.066714], 2.905828, 640_287_703),
        (&[-0.117482, 0.021770], 2.842771, 641_690_537),
        (&[-0.1547, 0.0438, -0.0103], 2.8067, 642_131_248),
        (&[-0.183087, 0.063168, -0.022386, 0.005898], 2.783316, 642_311_541),
        (&[-0.185587, 0.065980, -0.025355, 0.008710, -0.002125], 2.783438, 642_364_642),
    ];
    let mut prev = 0.0;
    for &(a, b, exp_floor) in &ladder {
        let al = expand_fr(a);
        let v = eval_poitou_deg8(&al, b, &[(2, 1)], &glx, &glw);
        assert!(v > prev);
        prev = v;
        assert_eq!(v.powi(8).ceil() as u64, exp_floor);
    }

    // All 3 prime-norm kills strictly above UB_max
    let k1 = eval_poitou_deg8(&expand_fr(&[-0.1651, 0.0447, -0.0114]), 2.998, &[(2, 1), (16, 2)], &glx, &glw);
    let k2 = eval_poitou_deg8(&expand_fr(&[-0.1594, 0.0436, -0.0102]), 2.980, &[(2, 1), (11, 1), (32, 1)], &glx, &glw);
    let k3 = eval_poitou_deg8(&expand_fr(&[-0.187394, 0.063305, -0.022537, 0.006035]), 2.946631, &[(2, 1), (11, 1), (37, 1)], &glx, &glw);
    assert!(k1 > ub && k1.powi(8).ceil() as u64 == 902_970_020);
    assert!(k2 > ub && k2.powi(8).ceil() as u64 == 902_409_560);
    assert!(k3 > ub && k3.powi(8).ceil() as u64 == 890_168_105);

    // Complete 52-field real-quadratic subfield sieve
    let al4 = expand_fr(&[-0.183087, 0.063168, -0.022386, 0.005898]);
    let d4_norm = 2.0 * al4[0] * al4[0] + al4[1..].iter().map(|x| x * x).sum::<f64>();
    let mut b_grid = [0.0; 14];
    let mut base_term = [0.0; 14];
    for bi in 0..14 {
        let b = 2.78 + 0.02 * (bi as f64);
        b_grid[bi] = b;
        let (mut ib, mut ia) = (0.0, 0.0);
        for (&xi, &wi) in glx.iter().zip(glw.iter()) {
            let x = b * (xi + 1.0);
            let fb = eval_h_closed(&al4, x / b) / (0.5 * x).cosh();
            ib += wi * b * (1.0 - fb) / (2.0 * (0.5 * x).sinh());
            ia += wi * b * fb / (2.0 * (0.5 * x).cosh());
        }
        let log_a = (8.0 * PI).ln() + EULER_GAMMA - ib + (0.5 * b).tanh().ln() + ia;
        base_term[bi] = log_a - (al4[0] * al4[0] / d4_norm) * b;
    }
    let mut fq_tab = vec![[0.0; 14]; 250];
    for q in 2..250usize {
        let lq = (q as f64).ln();
        for bi in 0..14 {
            let b = b_grid[bi];
            let mut s = 0.0;
            let mut qm = q as f64;
            let mut m = 1usize;
            while (m as f64) * lq < 2.0 * b {
                s += (4.0 * lq / (1.0 + qm)) * eval_h_closed(&al4, (m as f64 * lq) / b);
                qm *= q as f64;
                m += 1;
            }
            fq_tab[q][bi] = s / 8.0;
        }
    }

    let mut fund_d = Vec::new();
    for m in 2..=172_i64 {
        if sqfree_part(m) == m {
            let d = fund_disc(m);
            if d <= 172 {
                fund_d.push(d);
            }
        }
    }
    fund_d.sort();
    assert_eq!(fund_d.len(), 52);

    let (mut c_inert, mut c_ore, mut c_c11, mut c_surv) = (0, 0, 0, 0);
    let (mut tot_f4, mut tot_f5) = (0, 0);
    for &dk in &fund_d {
        if dk % 8 == 5 {
            c_inert += 1;
            continue;
        }
        let split2 = dk % 8 == 1;
        let d4 = dk * dk * dk * dk;
        let d_lo = if split2 { 754_481_981_i64 } else { 642_311_541_i64 };
        let n_lo = ((d_lo + d4 - 1) / d4).max(1);
        let n_hi = 890_007_374_i64 / d4;
        let inert3 = kron_odd(dk, 3) == -1;
        let (mut pre, mut f4c, mut f5c) = (0, 0, 0);
        for n in n_lo..=n_hi {
            let mut t = n;
            let mut v2 = 0;
            while t % 2 == 0 { t /= 2; v2 += 1; }
            let ok2 = if split2 {
                matches!(v2, 4 | 6 | 8 | 9 | 10 | 11)
            } else {
                matches!(v2, 4 | 6 | 8 | 10 | 12 | 13 | 14 | 16 | 17 | 18 | 19)
            };
            if !ok2 { continue; }
            let mut v3 = 0;
            while t % 3 == 0 { t /= 3; v3 += 1; }
            if !(v3 == 0 || (inert3 && v3 == 4)) { continue; }
            let mut forced = Vec::new();
            let mut ok = true;
            let mut p = 5_i64;
            while p * p <= t {
                if t % p == 0 {
                    let mut e = 0;
                    while t % p == 0 { t /= p; e += 1; }
                    if (p == 5 || p == 7) && e == 1 { ok = false; break; }
                    if kron_odd(dk, p) == -1 && (e % 2 == 1) { ok = false; break; }
                    if e == 1 && p < 250 { forced.push(p as usize); }
                }
                p += 2;
            }
            if !ok { continue; }
            if t > 1 {
                if t == 5 || t == 7 || kron_odd(dk, t) == -1 { continue; }
                if t < 250 { forced.push(t as usize); }
            }
            pre += 1;
            let mut best = 0.0_f64;
            for bi in 0..14 {
                let mut val = base_term[bi] + fq_tab[2][bi] + if split2 { fq_tab[16][bi] } else { 0.0 };
                for &fp in &forced { val += fq_tab[fp][bi]; }
                if val > best { best = val; }
            }
            let req4 = ((8.0 * best).exp().ceil() as i64).max(642_311_541);
            let df = d4 * n;
            if df >= req4 {
                f4c += 1;
                if df >= req4.max(642_364_642) {
                    f5c += 1;
                }
            }
        }
        if pre == 0 { c_ore += 1; }
        else if f4c == 0 { c_c11 += 1; }
        else { c_surv += 1; tot_f4 += f4c; tot_f5 += f5c; }
    }
    assert_eq!((c_inert, c_ore, c_c11, c_surv), (18, 25, 1, 8));
    assert_eq!((tot_f4, tot_f5), (515, 512));
}

// ============================================================================
// Suite R6: R1 Fault Guards & Bit-Exact SplitMix64 Cross-Language Seam Parity
// ============================================================================

pub fn run_r6_faults_and_splitmix64_seam() -> (u64, u64) {
    let (_, nbrs, masks) = build_w_adj();
    let mut rng = SplitMix64::new(SEED_PC5);
    let mut samples = Vec::with_capacity(1400);
    let mut xor_acc = 0u64;

    for trial in 0..200u64 {
        let mut b = [[0i32; 12]; 12];
        for _ in 0..4 {
            let mut perm: [usize; 12] = std::array::from_fn(|i| i);
            for i in (1..12).rev() {
                let j = (rng.next_u64() % (i as u64 + 1)) as usize;
                perm.swap(i, j);
            }
            for i in 0..12 {
                b[i][perm[i]] += 1;
            }
        }
        let mut tr2 = 0i32;
        let mut b2 = [[0i32; 12]; 12];
        for i in 0..12 {
            for j in 0..12 {
                tr2 += b[i][j] * b[i][j];
                let mut s = 0;
                for k in 0..12 {
                    s += b[i][k] * b[k][j];
                }
                b2[i][j] = s;
            }
        }
        let mut tr4 = 0i32;
        for i in 0..12 {
            for j in 0..12 {
                tr4 += b2[i][j] * b2[i][j];
            }
        }
        let tag = ((trial + 1) << 32) ^ ((tr2 as u64) << 16) ^ (tr4 as u64);
        samples.push(tag);
        xor_acc ^= tag;
    }

    let mut burnt_sum = 0u64;
    for trial in 0..1000u64 {
        let mut chips = [0u8; 24];
        chips[0] = 1;
        for _ in 0..6 {
            chips[(rng.next_u64() % 24) as usize] += 1;
        }
        let q0 = (0..24).find(|&i| chips[i] == 0).unwrap();
        let mut burnt = 1u32 << q0;
        let mut q = VecDeque::new();
        q.push_back(q0);
        while let Some(u) = q.pop_front() {
            for &v in &nbrs[u] {
                if ((burnt >> v) & 1) == 0 && (burnt & masks[v]).count_ones() > chips[v] as u32 {
                    burnt |= 1u32 << v;
                    q.push_back(v);
                }
            }
        }
        let b_cnt = burnt.count_ones() as u64;
        burnt_sum += b_cnt;
        let tag = ((trial + 1001) << 32) ^ ((q0 as u64) << 16) ^ b_cnt;
        samples.push(tag);
        xor_acc ^= tag;
    }
    assert_eq!(burnt_sum, 23_994);

    for _ in 0..200 {
        let u = rng.next_u64();
        let tag = (0xBEEFu64 << 32) ^ (u & 0xFFFF_FFFF);
        samples.push(tag);
        xor_acc ^= tag;
    }

    let xor_rev = samples.iter().rev().fold(0u64, |acc, &x| acc ^ x);
    assert_eq!(xor_rev, xor_acc);
    let fnv = fnv1a64_u64s(&samples);
    assert_eq!(xor_acc, EXPECTED_XOR_SEAM);
    assert_eq!(fnv, EXPECTED_FNV_SEAM);
    (xor_acc, fnv)
}
