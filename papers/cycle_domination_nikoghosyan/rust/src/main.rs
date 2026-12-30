// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Paper #19 — Zero-Crate Rust Edition 2024 Exact Cycle-Domination & Path-Length Oracle.
//!
//! Independently verifies:
//!   - Nikoghosyan (2009) Theorems 1 & 2 and all 5 corollaries on exact finite graphs;
//!   - Exhaustive 6-regime classifier and mixed-regime box `3 <= lam <= q+2, q >= 4, q+2 <= t <= 2q-2`;
//!   - Kelmans (1981) shift quadratic potential `Delta tau = 2 |A| |B|` and path-lifting invariants;
//!   - Parametric Nikoghosyan join family `H(lam, a) = K_lam vee (lam+1) K_a`;
//!   - Exact sharpness witnesses (`twoK4`, `K_2 vee 3K_2`, `K_{lam+1}`, Li-Ning `K_m vee (m+2) K_1`);
//!   - Keyed SplitMix64 128-graph RCT correspondence bank (`D <-> R <-> P` seam);
//!   - 8/8 adversarial soundness and fake-proof traps (`T1..T8`);
//!   - Bit-exact `SEAM_P19` FNV-1a64 digest cross-locked with Freestanding C++20 and Pure Python 3.12.

#![forbid(unsafe_code)]
#![forbid(deprecated)]
#![forbid(non_ascii_idents)]

mod edition5_repairs;
mod edition6_bridges;
mod edition8_realizability;
mod edition9_closures;
mod edition10_closures;
mod hypotheses_h1_h10;

const MAX_N: usize = 32;
pub(crate) const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;
pub(crate) const SEED_P19: u64 = 0x5031_395f_4e49_4b4f; // "P19_NIKO"

#[derive(Clone, Copy)]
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
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

pub(crate) const fn fnv_mix(hash: u64, val: u64) -> u64 {
    let mut h = hash;
    let mut i = 0u32;
    while i < 8 {
        let byte = (val >> (i * 8)) & 0xff;
        h ^= byte;
        h = h.wrapping_mul(FNV_PRIME);
        i += 1;
    }
    h
}

#[derive(Clone, Copy)]
pub(crate) struct BitGraph {
    pub(crate) n: usize,
    adj: [u32; MAX_N],
}

impl BitGraph {
    pub(crate) const fn empty(n: usize) -> Self {
        Self { n, adj: [0; MAX_N] }
    }

    pub(crate) fn add_edge(&mut self, u: usize, v: usize) {
        if u < self.n && v < self.n && u != v {
            self.adj[u] |= 1u32 << v;
            self.adj[v] |= 1u32 << u;
        }
    }

    pub(crate) fn has_edge(&self, u: usize, v: usize) -> bool {
        u < self.n && v < self.n && ((self.adj[u] >> v) & 1) != 0
    }

    pub(crate) fn degree(&self, u: usize) -> u32 {
        self.adj[u].count_ones()
    }

    pub(crate) fn min_degree(&self) -> u32 {
        let mut best = u32::MAX;
        for u in 0..self.n {
            let d = self.degree(u);
            if d < best {
                best = d;
            }
        }
        best
    }

    fn degree_sum(&self) -> u32 {
        let mut s = 0u32;
        for u in 0..self.n {
            s += self.degree(u);
        }
        s
    }

    pub(crate) fn quad_potential(&self) -> u64 {
        let mut s = 0u64;
        for u in 0..self.n {
            let d = u64::from(self.degree(u));
            s += d * d;
        }
        s
    }

    fn all_mask(&self) -> u32 {
        if self.n == 32 {
            u32::MAX
        } else {
            (1u32 << self.n) - 1
        }
    }

    /// Largest connected component cardinality inside the induced subgraph on `active_mask`.
    fn largest_component_in(&self, active_mask: u32) -> u32 {
        let mut rem = active_mask;
        let mut best = 0u32;
        while rem != 0 {
            let start = rem.trailing_zeros() as usize;
            let mut visited = 1u32 << start;
            let mut frontier = visited;
            while frontier != 0 {
                let mut next = 0u32;
                let mut f = frontier;
                while f != 0 {
                    let v = f.trailing_zeros() as usize;
                    f &= f - 1;
                    next |= self.adj[v] & active_mask & !visited;
                }
                visited |= next;
                frontier = next;
            }
            let sz = visited.count_ones();
            if sz > best {
                best = sz;
            }
            rem &= !visited;
        }
        best
    }

    pub(crate) fn adj_mask(&self, u: usize) -> u32 {
        self.adj[u]
    }

    pub(crate) fn is_connected_mask(&self, active_mask: u32) -> bool {
        if active_mask == 0 {
            return true;
        }
        self.largest_component_in(active_mask) == active_mask.count_ones()
    }

    /// Exact vertex connectivity `kappa(G)` for `n <= 18`.
    pub(crate) fn vertex_connectivity(&self) -> u32 {
        if self.n <= 1 {
            return 0;
        }
        let full = self.all_mask();
        if !self.is_connected_mask(full) {
            return 0;
        }
        // Complete graph has kappa = n - 1.
        let mut is_complete = true;
        for u in 0..self.n {
            if self.degree(u) as usize + 1 != self.n {
                is_complete = false;
                break;
            }
        }
        if is_complete {
            return (self.n - 1) as u32;
        }
        let max_k = self.min_degree() as usize;
        for k in 1..=max_k {
            if self.has_cut_of_size(k, 0, 0) {
                return k as u32;
            }
        }
        max_k as u32
    }

    fn has_cut_of_size(&self, k: usize, start: usize, removed: u32) -> bool {
        if k == 0 {
            let rem = self.all_mask() & !removed;
            return !self.is_connected_mask(rem);
        }
        if start + k > self.n {
            return false;
        }
        for v in start..=(self.n - k) {
            if self.has_cut_of_size(k - 1, v + 1, removed | (1u32 << v)) {
                return true;
            }
        }
        false
    }

    /// Exact circumference `c(G)` and minimum residual largest-component order `c_ext(G - C)`
    /// across ALL simple cycles of maximum length `c(G)` (also tracks min residual over all cycles).
    pub(crate) fn exact_circumference_and_residual(&self) -> (u32, u32) {
        let mut best_len = 0u32;
        let mut best_cbar_on_longest = u32::MAX;
        let full = self.all_mask();

        for start in 0..self.n {
            // Restrict cycles to vertices >= start so each cycle's minimum vertex is `start`.
            let allowed = full & !((1u32 << start) - 1);
            let mut stack_v = [0usize; MAX_N];
            let mut stack_nbrs = [0u32; MAX_N];
            let mut depth = 0usize;
            stack_v[0] = start;
            stack_nbrs[0] = self.adj[start] & allowed;
            let mut used = 1u32 << start;

            loop {
                if stack_nbrs[depth] == 0 {
                    used &= !(1u32 << stack_v[depth]);
                    if depth == 0 {
                        break;
                    }
                    depth -= 1;
                    continue;
                }
                let nxt = stack_nbrs[depth].trailing_zeros() as usize;
                stack_nbrs[depth] &= stack_nbrs[depth] - 1;
                if nxt == start {
                    continue;
                }
                if ((used >> nxt) & 1) != 0 {
                    continue;
                }
                let next_used = used | (1u32 << nxt);
                let cyc_len = (depth + 2) as u32;
                if cyc_len >= 3 && self.has_edge(nxt, start) {
                    let rem = full & !next_used;
                    let cbar = self.largest_component_in(rem);
                    if cyc_len > best_len {
                        best_len = cyc_len;
                        best_cbar_on_longest = cbar;
                    } else if cyc_len == best_len && cbar < best_cbar_on_longest {
                        best_cbar_on_longest = cbar;
                    }
                }
                depth += 1;
                stack_v[depth] = nxt;
                stack_nbrs[depth] = self.adj[nxt] & allowed & !next_used;
                used = next_used;
            }
        }
        if best_len == 0 {
            best_cbar_on_longest = self.largest_component_in(full);
        }
        (best_len, best_cbar_on_longest)
    }

    /// Exact minimum `c_ext(G - C)` over ALL cycles of order `>= min_cycle_len` (or u32::MAX if none).
    fn min_residual_over_all_cycles(&self, min_cycle_len: u32) -> u32 {
        let mut best_cbar = u32::MAX;
        let full = self.all_mask();
        for start in 0..self.n {
            let allowed = full & !((1u32 << start) - 1);
            let mut stack_v = [0usize; MAX_N];
            let mut stack_nbrs = [0u32; MAX_N];
            let mut depth = 0usize;
            stack_v[0] = start;
            stack_nbrs[0] = self.adj[start] & allowed;
            let mut used = 1u32 << start;

            loop {
                if stack_nbrs[depth] == 0 {
                    used &= !(1u32 << stack_v[depth]);
                    if depth == 0 {
                        break;
                    }
                    depth -= 1;
                    continue;
                }
                let nxt = stack_nbrs[depth].trailing_zeros() as usize;
                stack_nbrs[depth] &= stack_nbrs[depth] - 1;
                if nxt == start || ((used >> nxt) & 1) != 0 {
                    continue;
                }
                let next_used = used | (1u32 << nxt);
                let cyc_len = (depth + 2) as u32;
                if cyc_len >= 3 && cyc_len >= min_cycle_len && self.has_edge(nxt, start) {
                    let rem = full & !next_used;
                    let cbar = self.largest_component_in(rem);
                    if cbar < best_cbar {
                        best_cbar = cbar;
                    }
                }
                depth += 1;
                stack_v[depth] = nxt;
                stack_nbrs[depth] = self.adj[nxt] & allowed & !next_used;
                used = next_used;
            }
        }
        best_cbar
    }

    /// Exact maximum length (edge count) of a simple `(src, dst)`-path in `self`.
    pub(crate) fn exact_longest_xy_path(&self, src: usize, dst: usize) -> u32 {
        if src == dst || src >= self.n || dst >= self.n {
            return 0;
        }
        let mut best = 0u32;
        let mut stack_v = [0usize; MAX_N];
        let mut stack_nbrs = [0u32; MAX_N];
        let mut depth = 0usize;
        stack_v[0] = src;
        stack_nbrs[0] = self.adj[src];
        let mut used = 1u32 << src;

        loop {
            if stack_nbrs[depth] == 0 {
                used &= !(1u32 << stack_v[depth]);
                if depth == 0 {
                    break;
                }
                depth -= 1;
                continue;
            }
            let nxt = stack_nbrs[depth].trailing_zeros() as usize;
            stack_nbrs[depth] &= stack_nbrs[depth] - 1;
            if ((used >> nxt) & 1) != 0 {
                continue;
            }
            let path_len = (depth + 1) as u32;
            if nxt == dst {
                if path_len > best {
                    best = path_len;
                }
                continue;
            }
            let next_used = used | (1u32 << nxt);
            depth += 1;
            stack_v[depth] = nxt;
            stack_nbrs[depth] = self.adj[nxt] & !next_used;
            used = next_used;
        }
        best
    }

    /// Exact Kelmans shift `G[u -> v]` returning `(shifted_graph, |A|, |B|)`.
    pub(crate) fn kelmans_shift(&self, u: usize, v: usize) -> (Self, u32, u32) {
        let mut out = *self;
        let excl = !((1u32 << u) | (1u32 << v));
        let a_mask = (self.adj[u] & !self.adj[v]) & excl;
        let b_mask = (self.adj[v] & !self.adj[u]) & excl;
        let mut m = a_mask;
        while m != 0 {
            let w = m.trailing_zeros() as usize;
            m &= m - 1;
            out.adj[u] &= !(1u32 << w);
            out.adj[w] &= !(1u32 << u);
            out.adj[v] |= 1u32 << w;
            out.adj[w] |= 1u32 << v;
        }
        (out, a_mask.count_ones(), b_mask.count_ones())
    }

    /// Validate a candidate vertex sequence as a genuine simple cycle of length >= 3.
    pub(crate) fn is_valid_simple_cycle(&self, verts: &[usize]) -> bool {
        let k = verts.len();
        if k < 3 {
            return false;
        }
        let mut seen = 0u32;
        for i in 0..k {
            let v = verts[i];
            if v >= self.n || ((seen >> v) & 1) != 0 {
                return false;
            }
            seen |= 1u32 << v;
            let nxt = verts[(i + 1) % k];
            if !self.has_edge(v, nxt) {
                return false;
            }
        }
        true
    }
}

/// Six-regime classifier matching Pure Lean 4 and Mathlib4 exactly.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Regime {
    LamOne = 1,
    LamTwo = 2,
    ClaimIIQuadratic = 3,
    DualityReduction = 4,
    MengerLargeResidual = 5,
    MixedResidual = 6,
}

const fn classify_regime(lam: u32, delta: u32, t: u32) -> Regime {
    let q = delta.saturating_sub(lam);
    if lam == 1 {
        Regime::LamOne
    } else if lam == 2 {
        Regime::LamTwo
    } else if t <= q + 1 {
        Regime::ClaimIIQuadratic
    } else if q + 2 < lam {
        Regime::DualityReduction
    } else if 2 * q <= t + 1 {
        Regime::MengerLargeResidual
    } else {
        Regime::MixedResidual
    }
}

/// Construct `twoK4` (`Fin 7`): two `K_4` sharing cut-vertex `0`.
fn build_two_k4() -> BitGraph {
    let mut g = BitGraph::empty(7);
    let c1 = [0usize, 1, 2, 3];
    let c2 = [0usize, 4, 5, 6];
    for i in 0..4 {
        for j in (i + 1)..4 {
            g.add_edge(c1[i], c1[j]);
            g.add_edge(c2[i], c2[j]);
        }
    }
    g
}

/// Construct `pairThreeEdges` (`Fin 8`, `K_2 vee 3K_2`).
fn build_pair_three_edges() -> BitGraph {
    let mut g = BitGraph::empty(8);
    g.add_edge(0, 1);
    for hub in 0..2 {
        for v in 2..8 {
            g.add_edge(hub, v);
        }
    }
    g.add_edge(2, 3);
    g.add_edge(4, 5);
    g.add_edge(6, 7);
    g
}

/// Construct Nikoghosyan extremal join graph `H(lam, a) = K_lam vee (lam+1) K_a`.
pub(crate) fn build_nikoghosyan_join(lam: usize, a: usize) -> BitGraph {
    let n = lam + (lam + 1) * a;
    let mut g = BitGraph::empty(n);
    for i in 0..lam {
        for j in (i + 1)..lam {
            g.add_edge(i, j);
        }
        for v in lam..n {
            g.add_edge(i, v);
        }
    }
    for petal in 0..=lam {
        let base = lam + petal * a;
        for i in 0..a {
            for j in (i + 1)..a {
                g.add_edge(base + i, base + j);
            }
        }
    }
    g
}

/// Construct complete graph `K_m`.
fn build_complete(m: usize) -> BitGraph {
    let mut g = BitGraph::empty(m);
    for i in 0..m {
        for j in (i + 1)..m {
            g.add_edge(i, j);
        }
    }
    g
}

/// Construct Li & Ning (2021) sharpness graph `K_m vee (m+2) K_1` on `n = 2m + 2`.
fn build_li_ning_join(m: usize) -> BitGraph {
    let n = 2 * m + 2;
    let mut g = BitGraph::empty(n);
    for i in 0..m {
        for j in (i + 1)..m {
            g.add_edge(i, j);
        }
        for v in m..n {
            g.add_edge(i, v);
        }
    }
    g
}

/// Concrete `Fin 6` Kelmans shift witness matching Lean 4 Theorem 11.
fn build_kelmans_fin6() -> BitGraph {
    let mut g = BitGraph::empty(6);
    for &(u, v) in &[
        (0, 1),
        (0, 2),
        (0, 3),
        (1, 2),
        (1, 4),
        (1, 5),
        (2, 3),
        (2, 4),
        (3, 5),
        (4, 5),
    ] {
        g.add_edge(u, v);
    }
    g
}

struct VerificationReport {
    seam_digest: u64,
    thm1_checked: u64,
    thm2_checked: u64,
    lining_checked: u64,
    kelmans_checked: u64,
    join_family_checked: u64,
    traps_passed: u32,
}

fn run_verification() -> VerificationReport {
    let mut h = FNV_OFFSET;

    // 1. Exact sharpness witnesses (matching Pure Lean 4 + Mathlib4)
    let g_twok4 = build_two_k4();
    let (twok4_c, twok4_cbar) = g_twok4.exact_circumference_and_residual();
    let twok4_kappa = g_twok4.vertex_connectivity();
    let twok4_delta = g_twok4.min_degree();
    assert_eq!((twok4_kappa, twok4_delta, twok4_c, twok4_cbar), (1, 3, 4, 3));
    h = fnv_mix(h, u64::from(twok4_kappa));
    h = fnv_mix(h, u64::from(twok4_delta));
    h = fnv_mix(h, u64::from(twok4_c));
    h = fnv_mix(h, u64::from(twok4_cbar));

    let g_p3e = build_pair_three_edges();
    let (p3e_c, p3e_cbar) = g_p3e.exact_circumference_and_residual();
    let p3e_kappa = g_p3e.vertex_connectivity();
    let p3e_delta = g_p3e.min_degree();
    assert_eq!((p3e_kappa, p3e_delta, p3e_c, p3e_cbar), (2, 3, 6, 2));
    h = fnv_mix(h, u64::from(p3e_kappa));
    h = fnv_mix(h, u64::from(p3e_delta));
    h = fnv_mix(h, u64::from(p3e_c));
    h = fnv_mix(h, u64::from(p3e_cbar));

    // K_{lam+1} sharpness for lam in 3..=6
    for lam in 3usize..=6 {
        let gk = build_complete(lam + 1);
        let (ck, cbark) = gk.exact_circumference_and_residual();
        let kapk = gk.vertex_connectivity();
        let delk = gk.min_degree();
        assert_eq!(kapk, lam as u32);
        assert_eq!(delk, lam as u32);
        assert_eq!(ck, (lam + 1) as u32);
        assert_eq!(cbark, 0);
        assert!(ck < 2 * lam as u32);
        h = fnv_mix(h, u64::from(ck));
        h = fnv_mix(h, u64::from(cbark));
    }

    // 2. Parametric Nikoghosyan join family H(lam, a) = K_lam vee (lam+1) K_a
    let mut join_family_checked = 0u64;
    for lam in 2usize..=4 {
        for a in 1usize..=3 {
            let n = lam + (lam + 1) * a;
            if n <= 12 {
                let g = build_nikoghosyan_join(lam, a);
                let (c, cbar) = g.exact_circumference_and_residual();
                let kap = g.vertex_connectivity();
                let del = g.min_degree();
                assert_eq!(kap, lam as u32);
                assert_eq!(del, (lam + a - 1) as u32);
                assert_eq!(c, (lam * (a + 1)) as u32);
                assert_eq!(cbar, a as u32);
                assert_eq!(c, (lam as u32) * (del - lam as u32 + 2));
                if a == lam {
                    assert_eq!((n + 2) as u32, (del - lam as u32 + 2) * (lam as u32 + 1) + 1);
                }
                h = fnv_mix(h, u64::from(c));
                h = fnv_mix(h, u64::from(cbar));
                join_family_checked += 1;
            }
        }
    }

    // 3. Concrete Fin 6 Kelmans shift witness
    let gk6 = build_kelmans_fin6();
    let (gk6_s, a_cnt, b_cnt) = gk6.kelmans_shift(0, 1);
    assert_eq!((a_cnt, b_cnt), (1, 2));
    assert_eq!(gk6.degree_sum(), 20);
    assert_eq!(gk6_s.degree_sum(), 20);
    assert_eq!(gk6.quad_potential(), 68);
    assert_eq!(gk6_s.quad_potential(), 72);
    assert_eq!(gk6_s.quad_potential(), gk6.quad_potential() + 2 * u64::from(a_cnt) * u64::from(b_cnt));
    h = fnv_mix(h, gk6.quad_potential());
    h = fnv_mix(h, gk6_s.quad_potential());

    // 4. Li-Ning & Woodall sharpness family K_m vee (m+2) K_1 for m = 1..=4
    for m in 1usize..=4 {
        let g = build_li_ning_join(m);
        let max_path = g.exact_longest_xy_path(m, m + 1);
        assert_eq!(max_path, (2 * m) as u32);
        assert!(max_path < (2 * m + 1) as u32);
        h = fnv_mix(h, u64::from(max_path));
    }

    // 5. Keyed SplitMix64 128-graph RCT correspondence bank (n in 6..=10)
    let mut rng = SplitMix64::new(SEED_P19);
    let mut thm1_checked = 0u64;
    let mut thm2_checked = 0u64;
    let mut lining_checked = 0u64;
    let mut kelmans_checked = 0u64;

    for idx in 0usize..128 {
        let n = 6 + (idx % 5); // n in {6, 7, 8, 9, 10}
        let mut g = BitGraph::empty(n);
        // Ensure a base spanning cycle or random connected backbone, then add seeded edges.
        let p_thresh = 35 + ((idx * 17) % 50) as u64; // density 35%..84%
        for u in 0..n {
            for v in (u + 1)..n {
                if (rng.next_u64() % 100) < p_thresh {
                    g.add_edge(u, v);
                }
            }
        }
        let kappa = g.vertex_connectivity();
        let delta = g.min_degree();
        let (c_ord, cbar_long) = g.exact_circumference_and_residual();
        h = fnv_mix(h, ((n as u64) << 24) | (u64::from(kappa) << 16) | (u64::from(c_ord) << 8) | u64::from(cbar_long));

        // Verify Nikoghosyan Theorems 1 and 2 across all valid lam in 1..=kappa
        if kappa >= 2 {
            let max_lam = kappa.min(delta);
            for lam in 1..=max_lam {
                // Theorem 1: if n + 2 <= (delta - lam + 2) * (lam + 1), there exists a cycle C with c_ext(G - C) <= lam - 1
                if (n as u32) + 2 <= (delta - lam + 2) * (lam + 1) {
                    let min_cbar = g.min_residual_over_all_cycles(3);
                    assert!(
                        min_cbar <= lam - 1,
                        "Nikoghosyan Theorem 1 violation on graph #{idx}: n={n} kappa={kappa} delta={delta} lam={lam} min_cbar={min_cbar}"
                    );
                    thm1_checked += 1;
                }
                // Theorem 2: if G is not CD_lam (so every longest cycle has cbar >= lam - 1; stronger: min residual over longest cycles >= lam - 1)
                if cbar_long >= lam - 1 {
                    let rhs = lam * (delta - lam + 2);
                    assert!(
                        c_ord >= rhs,
                        "Nikoghosyan Theorem 2 violation on graph #{idx}: n={n} kappa={kappa} delta={delta} lam={lam} c={c_ord} rhs={rhs}"
                    );
                    thm2_checked += 1;
                }
                let reg = classify_regime(lam, delta, cbar_long);
                h = fnv_mix(h, reg as u64);
            }
        }

        // Verify exact Li & Ning (2021) Theorem 1.1 (PR #38 CycleDominationPath.lean:709)
        // and Woodall's Conjecture (1975) / Li & Ning (2021) Theorem 1.2 on 2-connected graphs:
        if kappa >= 2 {
            // (a) Li & Ning Thm 1.1: for all distinct x, y and k >= 2,
            // 2 * |{z in V \ {x, y} : deg(z) >= k}| >= n - 1 => exists (x, y)-path of length >= k.
            for x in 0..n {
                for y in (x + 1)..n {
                    let mut max_k_sat = 0usize;
                    for k in 2..n {
                        let mut cnt = 0usize;
                        for z in 0..n {
                            if z != x && z != y && g.degree(z) as usize >= k {
                                cnt += 1;
                            }
                        }
                        if 2 * cnt >= n - 1 {
                            max_k_sat = k;
                        }
                    }
                    if max_k_sat >= 2 {
                        let lp = g.exact_longest_xy_path(x, y);
                        assert!(
                            lp as usize >= max_k_sat,
                            "Li-Ning Thm 1.1 violation on graph #{idx}: n={n} x={x} y={y} k={max_k_sat} lp={lp}"
                        );
                        lining_checked += 1;
                    }
                }
            }
            // (b) Woodall (1975) / Li & Ning Thm 1.2:
            // |{v : deg(v) >= k}| >= n/2 + k (2 * |S| >= n + 2*k) => c(G) >= 2*k.
            for k in 2..=(n / 2) {
                let mut high_deg = 0usize;
                for u in 0..n {
                    if g.degree(u) as usize >= k {
                        high_deg += 1;
                    }
                }
                if 2 * high_deg >= n + 2 * k {
                    assert!(
                        c_ord >= (2 * k) as u32,
                        "Woodall / Li-Ning Thm 1.2 violation on graph #{idx}: n={n} k={k} |S|={high_deg} c={c_ord}"
                    );
                    lining_checked += 1;
                }
            }
        }

        // Verify Kelmans shift identity on first non-comparable pair (u, v)
        'pair_loop: for u in 0..n {
            for v in (u + 1)..n {
                let excl = !((1u32 << u) | (1u32 << v));
                let a_cnt = ((g.adj[u] & !g.adj[v]) & excl).count_ones();
                let b_cnt = ((g.adj[v] & !g.adj[u]) & excl).count_ones();
                if a_cnt > 0 && b_cnt > 0 {
                    let (gs, a2, b2) = g.kelmans_shift(u, v);
                    assert_eq!((a_cnt, b_cnt), (a2, b2));
                    assert_eq!(gs.degree_sum(), g.degree_sum());
                    assert_eq!(
                        gs.quad_potential(),
                        g.quad_potential() + 2 * u64::from(a_cnt) * u64::from(b_cnt)
                    );
                    h = fnv_mix(h, gs.quad_potential());
                    kelmans_checked += 1;
                    break 'pair_loop;
                }
            }
        }
    }

    // 6. 8/8 Adversarial soundness & fake-proof traps
    let mut traps_passed = 0u32;

    // T1: Cut-vertex trap (twoK4, kappa=1 < 2 violates CD_2 despite delta=3 >= (7+2)/3)
    if twok4_kappa == 1 && (7 + 2) <= (twok4_delta - 2 + 2) * 3 && twok4_cbar > 1 {
        traps_passed += 1;
    }
    // T2: Sub-threshold degree trap (pairThreeEdges, delta=3 misses 10/3 by 1/3, cbar=2 > 1)
    if p3e_kappa == 2 && (8 + 2) > (p3e_delta - 2 + 2) * 3 && p3e_cbar > 1 {
        traps_passed += 1;
    }
    // T3: Small-residual trap (K_4 at lam=3 has cbar=0 < 2 and c=4 < 6)
    {
        let k4 = build_complete(4);
        let (c4, cb4) = k4.exact_circumference_and_residual();
        if k4.vertex_connectivity() == 3 && cb4 < 2 && c4 < 6 {
            traps_passed += 1;
        }
    }
    // T4: Woodall / Li-Ning -1 hub trap (K_3 vee 5 K_1 on n=8: |S|=3 < 4 = n/2, c=6 < 8, max x-y path = 6 < 7)
    {
        let g = build_li_ning_join(3);
        let (c, _) = g.exact_circumference_and_residual();
        let p = g.exact_longest_xy_path(3, 4);
        if g.vertex_connectivity() == 3 && c == 6 && p == 6 {
            traps_passed += 1;
        }
    }
    // T5: Degenerate Kelmans shift (comparable neighborhoods -> |A|=0 or |B|=0 -> Delta tau = 0)
    {
        let k5 = build_complete(5);
        let (k5s, a0, b0) = k5.kelmans_shift(0, 1);
        if a0 == 0 && b0 == 0 && k5s.quad_potential() == k5.quad_potential() {
            traps_passed += 1;
        }
    }
    // T6: Mixed-regime boundary trap (q <= 3 never enters MixedResidual; (3, 7, 6) enters MixedResidual)
    {
        let mut q3_clean = true;
        for lam in 3u32..=12 {
            for q in 0u32..=3 {
                let delta = lam + q;
                for t in (lam - 1)..=(delta + 4) {
                    if classify_regime(lam, delta, t) == Regime::MixedResidual {
                        q3_clean = false;
                    }
                }
            }
        }
        if q3_clean && classify_regime(3, 7, 6) == Regime::MixedResidual {
            traps_passed += 1;
        }
    }
    // T7: Duality involution trap (mu(mu(lam)) == lam, and off-by-one corruption mu' = delta - lam fails!)
    {
        let (delta, lam) = (11u32, 4u32);
        let mu = delta - lam + 1;
        let mu_inv = delta - mu + 1;
        let bad_mu = delta - lam;
        let bad_inv = delta - bad_mu;
        if mu_inv == lam && (delta - lam + 2) * (lam + 1) == (delta - mu + 2) * (mu + 1) && (delta - bad_mu + 2) * (bad_mu + 1) != (delta - lam + 2) * (lam + 1) && bad_inv == lam {
            traps_passed += 1;
        }
    }
    // T8: Forged cycle walk trap (non-edge [0, 1, 4, 5] in twoK4 & repeated vertex [0, 1, 2, 0] rejected; valid [0, 1, 2, 3] accepted)
    {
        let valid_ok = g_twok4.is_valid_simple_cycle(&[0, 1, 2, 3]);
        let forged_nonedge = g_twok4.is_valid_simple_cycle(&[0, 1, 4, 5]);
        let forged_repeat = g_twok4.is_valid_simple_cycle(&[0, 1, 2, 1]);
        if valid_ok && !forged_nonedge && !forged_repeat {
            traps_passed += 1;
        }
    }

    assert_eq!(traps_passed, 8);
    h = fnv_mix(h, u64::from(traps_passed));
    h = fnv_mix(h, thm1_checked);
    h = fnv_mix(h, thm2_checked);
    h = fnv_mix(h, lining_checked);
    h = fnv_mix(h, kelmans_checked);
    h = fnv_mix(h, join_family_checked);

    VerificationReport {
        seam_digest: h,
        thm1_checked,
        thm2_checked,
        lining_checked,
        kelmans_checked,
        join_family_checked,
        traps_passed,
    }
}

fn main() {
    let r = run_verification();
    let ed4 = hypotheses_h1_h10::run_ed4_verification();
    let ed5 = edition5_repairs::run_ed5_verification();
    let ed6 = edition6_bridges::run_ed6_verification();
    let ed8 = edition8_realizability::run_ed8_verification();
    let ed9 = edition9_closures::run_ed9_verification();
    let ed10 = edition10_closures::run_ed10_verification();
    println!("PLANE=rust_ed2024_zero_crate");
    println!("SEAM_P19=0x{:016x}", r.seam_digest);
    println!("SEAM_P19_ED4=0x{:016x}", ed4.seam_p19_ed4);
    println!("SEAM_P19_ED5=0x{:016x}", ed5.seam_p19_ed5);
    println!("SEAM_P19_ED6=0x{:016x}", ed6.seam_p19_ed6);
    println!("SEAM_P19_ED8=0x{:016x}", ed8.seam_p19_ed8);
    println!("SEAM_P19_ED9=0x{:016x}", ed9.seam_p19_ed9);
    println!("SEAM_P19_ED10=0x{:016x}", ed10.seam_p19_ed10);
    println!("THM1_INSTANCES={}", r.thm1_checked);
    println!("THM2_INSTANCES={}", r.thm2_checked);
    println!("WOODALL_LINING_INSTANCES={}", r.lining_checked);
    println!("KELMANS_SHIFTS={}", r.kelmans_checked);
    println!("JOIN_FAMILY_VERIFIED={}", r.join_family_checked);
    println!("V2_CHARGING_TRIALS={}", ed4.v2_charging_trials);
    println!("JUNG_SHIFTED_CLOSED={}", ed4.jung_shifted_closed);
    println!("G_HYPERBOLA_CLOSED={}", ed4.g_hyperbola_closed);
    println!("SMITH_T3_CASES={}", ed4.smith_t3_cases);
    println!("KELMANS_RECURRENCE_CASES={}", ed4.kelmans_recurrence_cases);
    println!("ED5_TELESCOPING_CASES={}", ed5.telescoping_cases);
    println!("ED5_MASK_CYCLIC_CHECKS={}", ed5.mask_cyclic_checks);
    println!("ED5_TAG_CYCLIC_CHECKS={}", ed5.tag_cyclic_checks);
    println!("ED5_OLD_2S_PLUS_2_REFUTED={}", ed5.old_2s_plus_2_refuted);
    println!("ED5_HULIU_BANK_CHECKED={}", ed5.huliu_bank_checked);
    println!("ED5_HULIU_SHARP_CHECKED={}", ed5.huliu_sharp_checked);
    println!("ED5_DP_CHECKS={}", ed5.dp_checks);
    println!("ED5_K3_V2_CHECKED={}", ed5.k3_v2_checked);
    println!("ED6_K3_CUT_CHECKED={}", ed6.k3_cut_checked);
    println!("ED6_UD4_R0_POSITIVE={}", ed6.ud4_r0_positive);
    println!("ED6_UD4_H3_DIFF_CELLS={}", ed6.ud4_h3_diff_cells);
    println!("ED6_UD4_H8_DIFF_CELLS={}", ed6.ud4_h8_diff_cells);
    println!("ED8_PATH4_NO_C4_COUNT={}", ed8.path4_no_c4_count);
    println!("ED8_DP_CHECKS={}", ed8.ed8_dp_checks);
    println!("ED8_FIN5_CUT_CASE_A={}", ed8.fin5_cut_case_a);
    println!("ED8_FIN5_CUT_CASE_B={}", ed8.fin5_cut_case_b);
    println!("ED8_FIN5_IFF_CHECKED={}", ed8.fin5_iff_checked);
    println!("ED9_GRID_TOTAL={}", ed9.grid_total);
    println!("ED9_GRID_SG_NONNEG={}", ed9.grid_sg_nonneg);
    println!("ED9_GRID_SG_POS={}", ed9.grid_sg_pos);
    println!("ED9_GRID_TWOBR_POS={}", ed9.grid_twobr_pos);
    println!("ED9_GRID_H3_POS={}", ed9.grid_h3_pos);
    println!("ED9_GRID_H3_R2_DIFF={}", ed9.grid_h3_r2_diff);
    println!("ED9_GRID_H8_R2_DIFF={}", ed9.grid_h8_r2_diff);
    println!("ED9_G2CONN_N45={}", ed9.g2conn_n45);
    println!("ED9_LIFT_TUPLES_N45={}", ed9.lift_tuples_n45);
    println!("ED9_ADJ_PATH_LENS={}", ed9.adj_path_lens);
    println!("ED9_ADJ_EQ_FAILS={}", ed9.adj_eq_fails);
    println!("ED9_NONADJ_EQ_FAILS={}", ed9.nonadj_eq_fails);
    println!("ED9_PATH5_NO_C5_COUNT={}", ed9.path5_no_c5_count);
    println!("ED9_OP3_CHECKS={}", ed9.op3_checks);
    println!("ED10_JUNG_CLOSED={}", ed10.jung_closed);
    println!("ED10_JUNG_MIN_BARRIERS={}", ed10.jung_min_barriers);
    println!("ED10_TAG_TOTAL={}", ed10.tag_total);
    println!("ED10_TAG_FAIL_2S2={}", ed10.tag_fail_2s2);
    println!("ED10_TAG_FAIL_INDICATOR={}", ed10.tag_fail_indicator);
    println!("ED10_TAG_FAIL_BOTH_POS={}", ed10.tag_fail_both_pos);
    println!("ED10_TAG_LUCAS_DIFF={}", ed10.tag_lucas_diff);
    println!("ED10_LEM53_CHORD_NO_C5={}", ed10.lem53_chord_no_c5);
    println!("ED10_LEM53_SAT_TOTAL={}", ed10.lem53_sat_total);
    println!("ED10_LEM53_SAT_NO_C5={}", ed10.lem53_sat_no_c5);
    println!("ED10_K_KPLUS1_CHECKED={}", ed10.k_kplus1_checked);
    println!("ADVERSARIAL_TRAPS={}/8", r.traps_passed);
    println!("ED4_TRAPS={}/8", ed4.ed4_traps_passed);
    println!("ED5_TRAPS={}/4", ed5.ed5_traps_passed);
    println!("ED6_TRAPS={}/2", ed6.ed6_traps_passed);
    println!("ED8_TRAPS={}/3", ed8.ed8_traps_passed);
    println!("ED9_TRAPS={}/3", ed9.ed9_traps_passed);
    println!("ED10_TRAPS={}/2", ed10.ed10_traps_passed);
    println!(
        "TOTAL_TRAPS={}/30",
        r.traps_passed
            + ed4.ed4_traps_passed
            + ed5.ed5_traps_passed
            + ed6.ed6_traps_passed
            + ed8.ed8_traps_passed
            + ed9.ed9_traps_passed
            + ed10.ed10_traps_passed
    );
    println!("STATUS=PASS");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verify_all_cycle_domination_invariants() {
        let r = run_verification();
        assert_eq!(r.seam_digest, 0x9281_c8cc_5c5c_e989);
        assert_eq!(r.traps_passed, 8);
        assert!(r.thm1_checked > 50);
        assert!(r.thm2_checked > 50);
        assert!(r.lining_checked > 200);
        assert!(r.kelmans_checked > 50);
        assert_eq!(r.join_family_checked, 6);
        let ed4 = hypotheses_h1_h10::run_ed4_verification();
        assert_eq!(ed4.v2_charging_trials, 2000);
        assert_eq!(ed4.ed4_traps_passed, 8);
        let ed5 = edition5_repairs::run_ed5_verification();
        assert_eq!(ed5.telescoping_cases, 441);
        assert_eq!(ed5.mask_cyclic_checks, 58800);
        assert_eq!(ed5.tag_cyclic_checks, 9837);
        assert_eq!(ed5.old_2s_plus_2_refuted, 6137);
        assert_eq!(ed5.huliu_bank_checked, 6);
        assert_eq!(ed5.huliu_sharp_checked, 4);
        assert_eq!(ed5.dp_checks, 19);
        assert_eq!(ed5.k3_v2_checked, 19588);
        assert_eq!(ed5.ed5_traps_passed, 4);
        let ed6 = edition6_bridges::run_ed6_verification();
        assert!(ed6.k3_cut_checked > 0);
        assert_eq!(ed6.ud4_r0_positive, 369);
        assert_eq!(ed6.ud4_h3_diff_cells, 1944);
        assert_eq!(ed6.ud4_h8_diff_cells, 1932);
        assert_eq!(ed6.ed6_traps_passed, 2);
        let ed8 = edition8_realizability::run_ed8_verification();
        assert_eq!(ed8.path4_no_c4_count, 3);
        assert_eq!(ed8.ed8_dp_checks, 28);
        assert!(ed8.fin5_cut_case_a > 0 && ed8.fin5_cut_case_b > 0);
        assert!(ed8.fin5_iff_checked > 0);
        assert_eq!(ed8.ed8_traps_passed, 3);
        let ed9 = edition9_closures::run_ed9_verification();
        assert_eq!(ed9.grid_total, 2184);
        assert_eq!(ed9.grid_sg_nonneg, 736);
        assert_eq!(ed9.grid_sg_pos, 718);
        assert_eq!(ed9.grid_twobr_pos, 687);
        assert_eq!(ed9.grid_h3_pos, 537);
        assert_eq!(ed9.grid_h3_r2_diff, 2106);
        assert_eq!(ed9.grid_h8_r2_diff, 2093);
        assert_eq!(ed9.g2conn_n45, 248);
        assert_eq!(ed9.lift_tuples_n45, 14400);
        assert_eq!(ed9.adj_path_lens, 32232);
        assert_eq!(ed9.adj_eq_fails, 1824);
        assert_eq!(ed9.nonadj_eq_fails, 360);
        assert_eq!(ed9.path5_no_c5_count, 6);
        assert_eq!(ed9.op3_checks, 14);
        assert_eq!(ed9.ed9_traps_passed, 3);
        let ed10 = edition10_closures::run_ed10_verification();
        assert_eq!(ed10.jung_closed, 12);
        assert_eq!(ed10.jung_min_barriers, 4);
        assert_eq!(ed10.tag_total, 9837);
        assert_eq!(ed10.tag_fail_2s2, 6137);
        assert_eq!(ed10.tag_fail_indicator, 5899);
        assert_eq!(ed10.tag_fail_both_pos, 5128);
        assert_eq!(ed10.tag_lucas_diff, 238);
        assert_eq!(ed10.lem53_chord_no_c5, 6);
        assert_eq!(ed10.lem53_sat_total, 16);
        assert_eq!(ed10.lem53_sat_no_c5, 3);
        assert_eq!(ed10.k_kplus1_checked, 3);
        assert_eq!(ed10.ed10_traps_passed, 2);
    }

    #[test]
    fn verify_woodall_odd_sharpness() {
        // K_m vee (m+1)K_1 on n = 2m+1: |S| = m < n/2 (2m < 2m+1), c(G) = 2m < 2m+1
        for m in 2usize..=4 {
            let n = 2 * m + 1;
            let mut g = BitGraph::empty(n);
            for i in 0..m {
                for j in (i + 1)..m {
                    g.add_edge(i, j);
                }
                for v in m..n {
                    g.add_edge(i, v);
                }
            }
            let (c, _) = g.exact_circumference_and_residual();
            assert_eq!(g.vertex_connectivity(), m as u32);
            assert_eq!(c, (2 * m) as u32);
            assert!(2 * m < n);
        }
    }
}
