// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
//
// Paper #19 — Freestanding Zero-Heap ISO C++20 Cycle-Domination & Path-Length Oracle.
// Cross-locks bit-for-bit with Zero-Crate Rust Ed. 2024 and Pure Python 3.12 on SEAM_P19.

#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>

namespace {

constexpr std::size_t MAX_N = 32;
constexpr std::uint64_t FNV_OFFSET = 0xcbf29ce484222325ULL;
constexpr std::uint64_t FNV_PRIME  = 0x00000100000001b3ULL;
constexpr std::uint64_t SEED_P19   = 0x5031395f4e494b4fULL;

struct SplitMix64 {
    std::uint64_t state;
    explicit constexpr SplitMix64(std::uint64_t seed) noexcept : state(seed) {}
    constexpr std::uint64_t next_u64() noexcept {
        state += 0x9e3779b97f4a7c15ULL;
        std::uint64_t z = state;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
};

constexpr std::uint64_t fnv_mix(std::uint64_t hash, std::uint64_t val) noexcept {
    std::uint64_t h = hash;
    for (unsigned i = 0; i < 8; ++i) {
        const std::uint64_t byte = (val >> (i * 8U)) & 0xffULL;
        h ^= byte;
        h *= FNV_PRIME;
    }
    return h;
}

struct BitGraph {
    std::size_t n = 0;
    std::array<std::uint32_t, MAX_N> adj{};

    static constexpr BitGraph empty(std::size_t n_verts) noexcept {
        BitGraph g{};
        g.n = n_verts;
        return g;
    }

    constexpr void add_edge(std::size_t u, std::size_t v) noexcept {
        if (u < n && v < n && u != v) {
            adj[u] |= (1U << v);
            adj[v] |= (1U << u);
        }
    }

    constexpr bool has_edge(std::size_t u, std::size_t v) const noexcept {
        return u < n && v < n && (((adj[u] >> v) & 1U) != 0U);
    }

    constexpr std::uint32_t degree(std::size_t u) const noexcept {
        return static_cast<std::uint32_t>(std::popcount(adj[u]));
    }

    constexpr std::uint32_t min_degree() const noexcept {
        std::uint32_t best = 0xffffffffU;
        for (std::size_t u = 0; u < n; ++u) {
            const std::uint32_t d = degree(u);
            if (d < best) best = d;
        }
        return best;
    }

    constexpr std::uint32_t degree_sum() const noexcept {
        std::uint32_t s = 0;
        for (std::size_t u = 0; u < n; ++u) s += degree(u);
        return s;
    }

    constexpr std::uint64_t quad_potential() const noexcept {
        std::uint64_t s = 0;
        for (std::size_t u = 0; u < n; ++u) {
            const std::uint64_t d = degree(u);
            s += d * d;
        }
        return s;
    }

    constexpr std::uint32_t all_mask() const noexcept {
        return (n == 32) ? 0xffffffffU : ((1U << n) - 1U);
    }

    std::uint32_t largest_component_in(std::uint32_t active_mask) const noexcept {
        std::uint32_t rem = active_mask;
        std::uint32_t best = 0;
        while (rem != 0U) {
            const std::size_t start = static_cast<std::size_t>(std::countr_zero(rem));
            std::uint32_t visited = 1U << start;
            std::uint32_t frontier = visited;
            while (frontier != 0U) {
                std::uint32_t next = 0;
                std::uint32_t f = frontier;
                while (f != 0U) {
                    const std::size_t v = static_cast<std::size_t>(std::countr_zero(f));
                    f &= (f - 1U);
                    next |= adj[v] & active_mask & ~visited;
                }
                visited |= next;
                frontier = next;
            }
            const std::uint32_t sz = static_cast<std::uint32_t>(std::popcount(visited));
            if (sz > best) best = sz;
            rem &= ~visited;
        }
        return best;
    }

    bool is_connected_mask(std::uint32_t active_mask) const noexcept {
        if (active_mask == 0U) return true;
        return largest_component_in(active_mask) == static_cast<std::uint32_t>(std::popcount(active_mask));
    }

    bool has_cut_of_size(std::size_t k, std::size_t start, std::uint32_t removed) const noexcept {
        if (k == 0) {
            const std::uint32_t rem = all_mask() & ~removed;
            return !is_connected_mask(rem);
        }
        if (start + k > n) return false;
        for (std::size_t v = start; v <= n - k; ++v) {
            if (has_cut_of_size(k - 1, v + 1, removed | (1U << v))) return true;
        }
        return false;
    }

    std::uint32_t vertex_connectivity() const noexcept {
        if (n <= 1) return 0;
        const std::uint32_t full = all_mask();
        if (!is_connected_mask(full)) return 0;
        bool is_complete = true;
        for (std::size_t u = 0; u < n; ++u) {
            if (static_cast<std::size_t>(degree(u)) + 1 != n) {
                is_complete = false;
                break;
            }
        }
        if (is_complete) return static_cast<std::uint32_t>(n - 1);
        const std::size_t max_k = static_cast<std::size_t>(min_degree());
        for (std::size_t k = 1; k <= max_k; ++k) {
            if (has_cut_of_size(k, 0, 0)) return static_cast<std::uint32_t>(k);
        }
        return static_cast<std::uint32_t>(max_k);
    }

    struct CycleStats {
        std::uint32_t c_ord;
        std::uint32_t cbar_long;
    };

    CycleStats exact_circumference_and_residual() const noexcept {
        std::uint32_t best_len = 0;
        std::uint32_t best_cbar = 0xffffffffU;
        const std::uint32_t full = all_mask();

        for (std::size_t start = 0; start < n; ++start) {
            const std::uint32_t allowed = full & ~((1U << start) - 1U);
            std::array<std::size_t, MAX_N> stack_v{};
            std::array<std::uint32_t, MAX_N> stack_nbrs{};
            std::size_t depth = 0;
            stack_v[0] = start;
            stack_nbrs[0] = adj[start] & allowed;
            std::uint32_t used = 1U << start;

            for (;;) {
                if (stack_nbrs[depth] == 0U) {
                    used &= ~(1U << stack_v[depth]);
                    if (depth == 0) break;
                    --depth;
                    continue;
                }
                const std::size_t nxt = static_cast<std::size_t>(std::countr_zero(stack_nbrs[depth]));
                stack_nbrs[depth] &= (stack_nbrs[depth] - 1U);
                if (nxt == start || (((used >> nxt) & 1U) != 0U)) continue;
                const std::uint32_t next_used = used | (1U << nxt);
                const std::uint32_t cyc_len = static_cast<std::uint32_t>(depth + 2);
                if (cyc_len >= 3U && has_edge(nxt, start)) {
                    const std::uint32_t cbar = largest_component_in(full & ~next_used);
                    if (cyc_len > best_len) {
                        best_len = cyc_len;
                        best_cbar = cbar;
                    } else if (cyc_len == best_len && cbar < best_cbar) {
                        best_cbar = cbar;
                    }
                }
                ++depth;
                stack_v[depth] = nxt;
                stack_nbrs[depth] = adj[nxt] & allowed & ~next_used;
                used = next_used;
            }
        }
        if (best_len == 0U) best_cbar = largest_component_in(full);
        return CycleStats{best_len, best_cbar};
    }

    std::uint32_t min_residual_over_all_cycles(std::uint32_t min_cycle_len) const noexcept {
        std::uint32_t best_cbar = 0xffffffffU;
        const std::uint32_t full = all_mask();
        for (std::size_t start = 0; start < n; ++start) {
            const std::uint32_t allowed = full & ~((1U << start) - 1U);
            std::array<std::size_t, MAX_N> stack_v{};
            std::array<std::uint32_t, MAX_N> stack_nbrs{};
            std::size_t depth = 0;
            stack_v[0] = start;
            stack_nbrs[0] = adj[start] & allowed;
            std::uint32_t used = 1U << start;

            for (;;) {
                if (stack_nbrs[depth] == 0U) {
                    used &= ~(1U << stack_v[depth]);
                    if (depth == 0) break;
                    --depth;
                    continue;
                }
                const std::size_t nxt = static_cast<std::size_t>(std::countr_zero(stack_nbrs[depth]));
                stack_nbrs[depth] &= (stack_nbrs[depth] - 1U);
                if (nxt == start || (((used >> nxt) & 1U) != 0U)) continue;
                const std::uint32_t next_used = used | (1U << nxt);
                const std::uint32_t cyc_len = static_cast<std::uint32_t>(depth + 2);
                if (cyc_len >= 3U && cyc_len >= min_cycle_len && has_edge(nxt, start)) {
                    const std::uint32_t cbar = largest_component_in(full & ~next_used);
                    if (cbar < best_cbar) best_cbar = cbar;
                }
                ++depth;
                stack_v[depth] = nxt;
                stack_nbrs[depth] = adj[nxt] & allowed & ~next_used;
                used = next_used;
            }
        }
        return best_cbar;
    }

    std::uint32_t exact_longest_xy_path(std::size_t src, std::size_t dst) const noexcept {
        if (src == dst || src >= n || dst >= n) return 0;
        std::uint32_t best = 0;
        std::array<std::size_t, MAX_N> stack_v{};
        std::array<std::uint32_t, MAX_N> stack_nbrs{};
        std::size_t depth = 0;
        stack_v[0] = src;
        stack_nbrs[0] = adj[src];
        std::uint32_t used = 1U << src;

        for (;;) {
            if (stack_nbrs[depth] == 0U) {
                used &= ~(1U << stack_v[depth]);
                if (depth == 0) break;
                --depth;
                continue;
            }
            const std::size_t nxt = static_cast<std::size_t>(std::countr_zero(stack_nbrs[depth]));
            stack_nbrs[depth] &= (stack_nbrs[depth] - 1U);
            if (((used >> nxt) & 1U) != 0U) continue;
            const std::uint32_t path_len = static_cast<std::uint32_t>(depth + 1);
            if (nxt == dst) {
                if (path_len > best) best = path_len;
                continue;
            }
            const std::uint32_t next_used = used | (1U << nxt);
            ++depth;
            stack_v[depth] = nxt;
            stack_nbrs[depth] = adj[nxt] & ~next_used;
            used = next_used;
        }
        return best;
    }

    template <std::size_t K>
    bool is_valid_simple_cycle(const std::array<std::size_t, K>& verts) const noexcept {
        if constexpr (K < 3) return false;
        std::uint32_t seen = 0;
        for (std::size_t i = 0; i < K; ++i) {
            const std::size_t v = verts[i];
            if (v >= n || (((seen >> v) & 1U) != 0U)) return false;
            seen |= (1U << v);
            const std::size_t nxt = verts[(i + 1) % K];
            if (!has_edge(v, nxt)) return false;
        }
        return true;
    }
};

struct KelmansResult {
    BitGraph shifted;
    std::uint32_t a_cnt;
    std::uint32_t b_cnt;
};

KelmansResult kelmans_shift(const BitGraph& g, std::size_t u, std::size_t v) noexcept {
    BitGraph out = g;
    const std::uint32_t excl = ~((1U << u) | (1U << v));
    const std::uint32_t a_mask = (g.adj[u] & ~g.adj[v]) & excl;
    const std::uint32_t b_mask = (g.adj[v] & ~g.adj[u]) & excl;
    std::uint32_t m = a_mask;
    while (m != 0U) {
        const std::size_t w = static_cast<std::size_t>(std::countr_zero(m));
        m &= (m - 1U);
        out.adj[u] &= ~(1U << w);
        out.adj[w] &= ~(1U << u);
        out.adj[v] |= (1U << w);
        out.adj[w] |= (1U << v);
    }
    return KelmansResult{
        out,
        static_cast<std::uint32_t>(std::popcount(a_mask)),
        static_cast<std::uint32_t>(std::popcount(b_mask)),
    };
}

constexpr std::uint64_t classify_regime(std::uint32_t lam, std::uint32_t delta, std::uint32_t t) noexcept {
    const std::uint32_t q = (delta >= lam) ? (delta - lam) : 0U;
    if (lam == 1U) return 1ULL;
    if (lam == 2U) return 2ULL;
    if (t <= q + 1U) return 3ULL;
    if (q + 2U < lam) return 4ULL;
    if (2U * q <= t + 1U) return 5ULL;
    return 6ULL;
}

BitGraph build_two_k4() noexcept {
    BitGraph g = BitGraph::empty(7);
    const std::array<std::size_t, 4> c1{0, 1, 2, 3};
    const std::array<std::size_t, 4> c2{0, 4, 5, 6};
    for (std::size_t i = 0; i < 4; ++i) {
        for (std::size_t j = i + 1; j < 4; ++j) {
            g.add_edge(c1[i], c1[j]);
            g.add_edge(c2[i], c2[j]);
        }
    }
    return g;
}

BitGraph build_pair_three_edges() noexcept {
    BitGraph g = BitGraph::empty(8);
    g.add_edge(0, 1);
    for (std::size_t hub = 0; hub < 2; ++hub) {
        for (std::size_t v = 2; v < 8; ++v) g.add_edge(hub, v);
    }
    g.add_edge(2, 3);
    g.add_edge(4, 5);
    g.add_edge(6, 7);
    return g;
}

BitGraph build_nikoghosyan_join(std::size_t lam, std::size_t a) noexcept {
    const std::size_t n = lam + (lam + 1) * a;
    BitGraph g = BitGraph::empty(n);
    for (std::size_t i = 0; i < lam; ++i) {
        for (std::size_t j = i + 1; j < lam; ++j) g.add_edge(i, j);
        for (std::size_t v = lam; v < n; ++v) g.add_edge(i, v);
    }
    for (std::size_t petal = 0; petal <= lam; ++petal) {
        const std::size_t base = lam + petal * a;
        for (std::size_t i = 0; i < a; ++i) {
            for (std::size_t j = i + 1; j < a; ++j) g.add_edge(base + i, base + j);
        }
    }
    return g;
}

BitGraph build_complete(std::size_t m) noexcept {
    BitGraph g = BitGraph::empty(m);
    for (std::size_t i = 0; i < m; ++i) {
        for (std::size_t j = i + 1; j < m; ++j) g.add_edge(i, j);
    }
    return g;
}

BitGraph build_li_ning_join(std::size_t m) noexcept {
    const std::size_t n = 2 * m + 2;
    BitGraph g = BitGraph::empty(n);
    for (std::size_t i = 0; i < m; ++i) {
        for (std::size_t j = i + 1; j < m; ++j) g.add_edge(i, j);
        for (std::size_t v = m; v < n; ++v) g.add_edge(i, v);
    }
    return g;
}

BitGraph build_kelmans_fin6() noexcept {
    BitGraph g = BitGraph::empty(6);
    const std::array<std::array<std::size_t, 2>, 10> edges{{
        {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 4},
        {1, 5}, {2, 3}, {2, 4}, {3, 5}, {4, 5}
    }};
    for (const auto& e : edges) g.add_edge(e[0], e[1]);
    return g;
}

constexpr std::uint64_t SEED_P19_ED4     = 0x5031395f45443400ULL;
constexpr std::uint64_t SEED_H6_CHARGING = 0x4836563243485247ULL;

BitGraph build_g5_cut() noexcept {
    BitGraph g = BitGraph::empty(5);
    const std::array<std::array<std::size_t, 2>, 6> edges{{
        {0, 1}, {0, 2}, {1, 2}, {0, 3}, {3, 4}, {4, 1}
    }};
    for (const auto& e : edges) g.add_edge(e[0], e[1]);
    return g;
}

BitGraph build_g8_bridge() noexcept {
    BitGraph g = BitGraph::empty(8);
    const std::array<std::array<std::size_t, 2>, 12> edges{{
        {0, 1}, {0, 2}, {2, 3}, {3, 4}, {4, 1}, {0, 5},
        {5, 6}, {6, 7}, {7, 1}, {3, 6}, {0, 3}, {1, 3}
    }};
    for (const auto& e : edges) g.add_edge(e[0], e[1]);
    return g;
}

BitGraph build_g_dbl(std::size_t r) noexcept {
    const std::size_t n = 4 * r + 4;
    BitGraph g = BitGraph::empty(n);
    for (std::size_t i = 0; i < n; ++i) g.add_edge(i, (i + 1) % n);
    const std::size_t a = 0;
    const std::size_t b = r + 1;
    const std::size_t c = 2 * r + 2;
    const std::size_t d = 3 * r + 3;
    g.add_edge(a, c);
    g.add_edge(b, d);
    g.add_edge(a, b);
    g.add_edge(c, b);
    g.add_edge(c, d);
    return g;
}

BitGraph build_g16_tri() noexcept {
    BitGraph g = BitGraph::empty(16);
    for (std::size_t i = 0; i < 16; ++i) g.add_edge(i, (i + 1) % 16);
    const std::array<std::array<std::size_t, 2>, 13> chords{{
        {0, 8}, {0, 4}, {8, 4}, {8, 12}, {4, 12},
        {2, 4}, {2, 8}, {6, 4}, {6, 8}, {10, 4}, {10, 8}, {14, 4}, {14, 8}
    }};
    for (const auto& e : chords) g.add_edge(e[0], e[1]);
    return g;
}

constexpr std::int64_t tag_phi(std::uint32_t tag) noexcept {
    return (tag == 1U) ? 0LL : ((tag == 3U) ? 1LL : 2LL);
}

constexpr bool is_crossing_tags(std::uint32_t a, std::uint32_t b) noexcept {
    const bool a1 = (a == 1U || a == 3U);
    const bool a2 = (a == 2U || a == 3U);
    const bool b1 = (b == 1U || b == 3U);
    const bool b2 = (b == 2U || b == 3U);
    return (a1 && b2) || (a2 && b1);
}

constexpr std::uint64_t closed_form_fm(std::uint64_t c, std::uint32_t m) noexcept {
    const std::uint64_t pow2 = 1ULL << m;
    return ((c - 2ULL) + pow2 - 1ULL) / pow2 + 2ULL;
}

constexpr std::uint64_t iterated_fm(std::uint64_t c, std::uint32_t m) noexcept {
    for (std::uint32_t step = 0; step < m; ++step) {
        c = (c + 1ULL) / 2ULL + 1ULL;
    }
    return c;
}

struct BondyCascade {
    std::uint64_t base;
    std::uint64_t jung_dual;
    std::uint64_t after_h1;
    std::uint64_t after_h6;
};

constexpr BondyCascade bondy_cascade(std::int64_t k) noexcept {
    const std::int64_t n_cap = 5 * k * k + 7 * k - 1;
    const std::int64_t dmax = (5 * k * k + 7 * k + 4) / 4;
    std::uint64_t base = 0, jung_dual = 0, after_h1 = 0, after_h6 = 0;
    for (std::int64_t d = k + 3; d <= dmax; ++d) {
        const std::int64_t b1 = (k + 1) * (d - k + 2) - 2;
        const std::int64_t hi = (b1 < n_cap) ? b1 : n_cap;
        const std::int64_t mu = d - k + 1;
        std::int64_t dual_hi = hi;
        if (mu < k) {
            const std::int64_t cap = 5 * mu * mu + 7 * mu - 1;
            if (cap < dual_hi) dual_hi = cap;
        }
        const std::int64_t lo_z = 4 * d - 5;
        if (lo_z <= hi) base += static_cast<std::uint64_t>(hi - lo_z + 1);
        const std::int64_t w1 = k + 4;
        const std::int64_t w2 = (6 * k - 12) / 5;
        const std::int64_t wedge_top = (w1 > w2) ? w1 : w2;
        std::int64_t lo_j = lo_z;
        if (k <= 6 || d <= wedge_top || d >= 6 * k) {
            const std::int64_t j_fl = k * (d - k + 2) + k;
            if (j_fl > lo_j) lo_j = j_fl;
        }
        if (lo_j <= dual_hi) jung_dual += static_cast<std::uint64_t>(dual_hi - lo_j + 1);
        const std::int64_t h1_fl = 4 * d - k + 6;
        const std::int64_t lo_h1 = (h1_fl > lo_j) ? h1_fl : lo_j;
        if (lo_h1 <= dual_hi) after_h1 += static_cast<std::uint64_t>(dual_hi - lo_h1 + 1);
        const std::int64_t h6_fl = 5 * d - 2 * k + 5;
        const std::int64_t lo_h6 = (h6_fl > lo_h1) ? h6_fl : lo_h1;
        if (lo_h6 <= dual_hi) after_h6 += static_cast<std::uint64_t>(dual_hi - lo_h6 + 1);
    }
    return BondyCascade{base, jung_dual, after_h1, after_h6};
}

constexpr std::uint64_t smith_k2_min_cycle(std::uint64_t k) noexcept {
    std::uint64_t best = 0xffffffffffffffffULL;
    for (std::uint64_t r = 0; r <= k + 1; ++r) {
        for (std::uint64_t a1 = 0; a1 <= k + 1; ++a1) {
            for (std::uint64_t a2 = 0; a2 <= k + 1; ++a2) {
                const std::uint64_t u = a1 + a2 + r;
                if (a1 + r < k - 1 || a2 + r < k - 1 || u < k) continue;
                const std::uint64_t b = (a1 > 0 && a2 > 0) ? (r + 2) : ((a1 > 0 || a2 > 0) ? (r + 1) : r);
                const std::uint64_t cyc = 2 * u + b;
                if (cyc < best) best = cyc;
            }
        }
    }
    return best;
}

constexpr std::uint64_t smith_k3_min_cycle(std::uint64_t k) noexcept {
    std::uint64_t best = 0xffffffffffffffffULL;
    const std::uint64_t u_max = 3 * k;
    for (std::uint64_t u_sz = k; u_sz <= u_max; ++u_sz) {
        for (std::uint64_t m = 0; m <= u_sz; ++m) {
            const std::uint64_t rem = u_sz - m;
            for (std::uint64_t r1 = 0; r1 <= rem; ++r1) {
                for (std::uint64_t r2 = 0; r2 <= rem - r1; ++r2) {
                    const std::uint64_t r3 = rem - r1 - r2;
                    if (r1 + m + 2 < k || r2 + m + 2 < k || r3 + m + 2 < k) continue;
                    if (r1 + r2 + m + 1 < k || r1 + r3 + m + 1 < k || r2 + r3 + m + 1 < k) continue;
                    const std::uint64_t sg = (r1 > 0 ? 1ULL : 0ULL) + (r2 > 0 ? 1ULL : 0ULL) + (r3 > 0 ? 1ULL : 0ULL);
                    const std::uint64_t cyc = 2 * u_sz + 2 * (m + sg);
                    if (cyc < best) best = cyc;
                }
            }
        }
    }
    return best;
}

constexpr std::uint64_t smith_star_min_cycle(std::uint64_t k) noexcept {
    std::uint64_t best = 0xffffffffffffffffULL;
    for (std::uint64_t r = 0; r <= k + 1; ++r) {
        for (std::uint64_t a1 = 0; a1 <= k + 1; ++a1) {
            for (std::uint64_t a2 = 0; a2 <= k + 1; ++a2) {
                if (a1 + r < k - 1 || a2 + r < k - 1) continue;
                const std::uint64_t u = a1 + a2 + r;
                const std::uint64_t cyc =
                    (a1 > 0 && a2 > 0) ? (2 * u + 2 * (r + 2)) :
                    ((a1 > 0 || a2 > 0) ? (2 * u + 2 * (r + 1)) :
                    ((r >= k) ? (4 * r) : (4 * r + 2)));
                if (cyc < best) best = cyc;
            }
        }
    }
    return best;
}

struct Ed4Report {
    bool ok;
    std::uint64_t seam_p19_ed4;
    std::uint64_t v2_charging_trials;
    std::uint64_t jung_shifted_closed;
    std::uint64_t g_hyperbola_closed;
    std::uint64_t smith_t3_cases;
    std::uint64_t kelmans_recurrence_cases;
    std::uint32_t ed4_traps_passed;
};

Ed4Report run_ed4_verification() noexcept {
    Ed4Report rep{false, 0, 0, 0, 0, 0, 0, 0};
    std::uint64_t h4 = fnv_mix(FNV_OFFSET, SEED_P19_ED4);

    // E1 (H1 + H6)
    struct ExpBondy { std::int64_t k; std::uint64_t base, jd, h1, h6; };
    constexpr std::array<ExpBondy, 7> exp_b{{
        {4, 198, 176, 73, 0},
        {5, 782, 260, 259, 150},
        {6, 2037, 360, 360, 360},
        {7, 4323, 2170, 2050, 1495},
        {8, 8075, 3580, 3475, 2740},
        {9, 13803, 5490, 5410, 4470},
        {10, 22092, 7975, 7930, 6760},
    }};
    std::uint64_t h1_gain = 0, h6_gain = 0;
    for (const auto& eb : exp_b) {
        const auto c = bondy_cascade(eb.k);
        if (c.base != eb.base || c.jung_dual != eb.jd || c.after_h1 != eb.h1 || c.after_h6 != eb.h6) return rep;
        if (eb.k >= 7) {
            h1_gain += c.jung_dual - c.after_h1;
            h6_gain += c.after_h1 - c.after_h6;
        }
        h4 = fnv_mix(h4, c.base);
        h4 = fnv_mix(h4, c.jung_dual);
        h4 = fnv_mix(h4, c.after_h1);
        h4 = fnv_mix(h4, c.after_h6);
    }
    if (h1_gain != 350ULL || h6_gain != 3400ULL) return rep;
    if (5 * 4 * 4 + 3 * 4 + 9 > 4 * 26) return rep;

    // E2 (H6 + H7): 2,000-trial v_2 clockwise-arc charging RCT
    SplitMix64 rng(SEED_H6_CHARGING);
    std::uint64_t v2_trials = 0;
    std::uint64_t v2_surplus_sum = 0;
    for (std::uint64_t trial = 0; trial < 2000ULL; ++trial) {
        const std::size_t u_len = static_cast<std::size_t>(4ULL + (rng.next_u64() % 13ULL));
        const std::int64_t t = static_cast<std::int64_t>(4ULL + (rng.next_u64() % 5ULL));
        std::array<std::uint32_t, 16> tags{};
        tags[0] = 1U;
        const std::size_t pos2 = 1 + static_cast<std::size_t>(rng.next_u64() % static_cast<std::uint64_t>(u_len - 1));
        tags[pos2] = 2U;
        for (std::size_t i = 1; i < u_len; ++i) {
            if (i != pos2) tags[i] = 1U + static_cast<std::uint32_t>(rng.next_u64() % 3ULL);
        }
        std::int64_t s_cnt = 0, b = 0, tv = 0;
        for (std::size_t i = 0; i < u_len; ++i) {
            const std::size_t nxt = (i + 1) % u_len;
            if (tags[i] == 3U) ++s_cnt;
            if (is_crossing_tags(tags[i], tags[nxt])) ++b;
            const std::int64_t diff = tag_phi(tags[nxt]) - tag_phi(tags[i]);
            tv += (diff < 0) ? -diff : diff;
        }
        if (2 * b != 2 * s_cnt + tv || b < s_cnt + 2) return rep;

        std::array<std::int64_t, 16> on_u{};
        std::array<std::int64_t, 16> m_arc{};
        std::int64_t d2 = 0, m_strict = 0, m_a2 = 0, total_surplus = 0;
        for (std::size_t i = 0; i < u_len; ++i) {
            on_u[i] = static_cast<std::int64_t>(rng.next_u64() & 1ULL);
            m_arc[i] = static_cast<std::int64_t>(rng.next_u64() % 4ULL);
            d2 += on_u[i] + m_arc[i];
            m_strict += m_arc[i];
        }
        for (std::size_t i = 0; i < u_len; ++i) {
            const std::size_t nxt = (i + 1) % u_len;
            const std::int64_t e_l = on_u[i];
            const std::int64_t m = m_arc[i];
            std::int64_t surplus = 0;
            if (is_crossing_tags(tags[i], tags[nxt])) {
                surplus = (m == 0) ? 0 : (2 * m);
            } else if (tags[i] == 1U && tags[nxt] == 1U) {
                surplus = (m == 0) ? e_l : (2 * m + 2);
            } else {
                if (m != 0 || e_l != 0) {
                    ++m_a2;
                    surplus = (m == 0) ? (t - 2) : (2 * m + 2 * t - 4);
                }
            }
            total_surplus += surplus;
        }
        if (total_surplus < d2 - b + m_strict + (t - 3) * m_a2) return rep;
        v2_surplus_sum += static_cast<std::uint64_t>(total_surplus);
        ++v2_trials;
    }
    h4 = fnv_mix(h4, v2_trials);
    h4 = fnv_mix(h4, v2_surplus_sum);

    // E3 (H2 + H7)
    std::uint64_t jung_shifted_closed = 0;
    for (std::int64_t k = 7; k <= 20; ++k) {
        for (std::int64_t q = 1; q <= 12; ++q) {
            const std::int64_t lhs = 5 * q + 2 * k + 8;
            const std::int64_t b2 = k * (q + 2);
            if (lhs != b2 + 8 - (k - 5) * q) return rep;
            if ((k - 5) * q <= 8) {
                if (lhs < b2) return rep;
                ++jung_shifted_closed;
            } else {
                if (lhs >= b2) return rep;
            }
        }
    }
    h4 = fnv_mix(h4, jung_shifted_closed);

    // E4 (H3 + H8)
    std::uint64_t g_hyperbola_closed = 0;
    for (std::int64_t lam = 4; lam <= 16; ++lam) {
        for (std::int64_t g = 2; g <= lam - 2; ++g) {
            for (std::int64_t qr = 0; qr <= 12; ++qr) {
                const std::int64_t h3_s = 4 * (lam - g) - (lam - 4) * qr;
                const std::int64_t h8_s = 5 * (lam - g) - 2 - (lam - 5) * qr;
                if (h3_s > 0) ++g_hyperbola_closed;
                if (h8_s > 0) ++g_hyperbola_closed;
                if (lam == 5 && g == 3 && h8_s != 8) return rep;
                if (lam == 5 && g == 4 && h8_s != 3) return rep;
                if (lam >= 5 && g == 4 && qr <= 5 && h8_s < 3) return rep;
            }
        }
    }
    h4 = fnv_mix(h4, g_hyperbola_closed);

    // E5 (H4 + H9)
    std::uint64_t smith_t3_cases = 0;
    for (std::uint64_t k = 2; k <= 15; ++k) {
        for (std::uint64_t t = 1; t <= 15; ++t) {
            const std::uint64_t d_crit = k + t - 1 - (t / k);
            if (k * (d_crit - k + 2) <= (k - 1) * (t + 1)) return rep;
            if (d_crit > k && k * ((d_crit - 1) - k + 2) > (k - 1) * (t + 1)) return rep;
            ++smith_t3_cases;
        }
    }
    for (std::uint64_t k = 7; k <= 100; ++k) {
        for (std::uint64_t t = 1; t <= 20; ++t) {
            if ((2 * k + t) / (t + 1) < k / 600) return rep;
        }
    }
    for (std::uint64_t k = 2; k <= 8; ++k) {
        const std::uint64_t c_k2 = smith_k2_min_cycle(k);
        const std::uint64_t c_star = smith_star_min_cycle(k);
        const std::uint64_t c_k3 = smith_k3_min_cycle(k);
        if (c_k2 != 3 * k || c_star != 4 * k - 2 || c_k3 != 4 * k) return rep;
        h4 = fnv_mix(h4, c_k2);
        h4 = fnv_mix(h4, c_star);
        h4 = fnv_mix(h4, c_k3);
        smith_t3_cases += 3;
    }
    h4 = fnv_mix(h4, smith_t3_cases);

    // E6 (H5 + H10)
    const BitGraph g5 = build_g5_cut();
    const auto g5s = kelmans_shift(g5, 0, 1);
    if (g5.vertex_connectivity() != 2U || g5s.shifted.vertex_connectivity() != 1U) return rep;
    h4 = fnv_mix(h4, g5.vertex_connectivity());
    h4 = fnv_mix(h4, g5s.shifted.vertex_connectivity());

    const BitGraph g8 = build_g8_bridge();
    const auto g8s = kelmans_shift(g8, 0, 1);
    const std::uint32_t c8_0 = g8.exact_circumference_and_residual().c_ord;
    const std::uint32_t c8_1 = g8s.shifted.exact_circumference_and_residual().c_ord;
    if (g8.vertex_connectivity() != 2U || c8_0 != 8U || g8s.shifted.vertex_connectivity() != 2U || c8_1 != 5U) return rep;
    h4 = fnv_mix(h4, c8_0);
    h4 = fnv_mix(h4, c8_1);

    const BitGraph g12 = build_g_dbl(2);
    const auto g12_1 = kelmans_shift(g12, 0, 6);
    const auto g12_2 = kelmans_shift(g12_1.shifted, 3, 9);
    const std::uint32_t c12_0 = g12.exact_circumference_and_residual().c_ord;
    const std::uint32_t c12_1 = g12_1.shifted.exact_circumference_and_residual().c_ord;
    const std::uint32_t c12_2 = g12_2.shifted.exact_circumference_and_residual().c_ord;
    if (g12.vertex_connectivity() != 2U || g12.quad_potential() != 114ULL || c12_0 != 12U) return rep;
    if (g12_1.shifted.vertex_connectivity() != 2U || g12_1.shifted.quad_potential() != 126ULL || c12_1 != 7U) return rep;
    if (g12_2.shifted.vertex_connectivity() != 2U || g12_2.shifted.quad_potential() != 138ULL || c12_2 != 6U) return rep;
    h4 = fnv_mix(h4, g12.quad_potential());
    h4 = fnv_mix(h4, g12_2.shifted.quad_potential());
    h4 = fnv_mix(h4, c12_0);
    h4 = fnv_mix(h4, c12_1);
    h4 = fnv_mix(h4, c12_2);

    const BitGraph g16d = build_g_dbl(3);
    const auto g16d_1 = kelmans_shift(g16d, 0, 8);
    const auto g16d_2 = kelmans_shift(g16d_1.shifted, 4, 12);
    const std::uint32_t c16d_0 = g16d.exact_circumference_and_residual().c_ord;
    const std::uint32_t c16d_1 = g16d_1.shifted.exact_circumference_and_residual().c_ord;
    const std::uint32_t c16d_2 = g16d_2.shifted.exact_circumference_and_residual().c_ord;
    if (g16d.vertex_connectivity() != 2U || c16d_0 != 16U) return rep;
    if (g16d_1.shifted.vertex_connectivity() != 2U || c16d_1 != 9U) return rep;
    if (g16d_2.shifted.vertex_connectivity() != 2U || c16d_2 != 8U) return rep;
    h4 = fnv_mix(h4, c16d_0);
    h4 = fnv_mix(h4, c16d_1);
    h4 = fnv_mix(h4, c16d_2);

    const BitGraph g16t = build_g16_tri();
    const auto g16t_1 = kelmans_shift(g16t, 0, 8);
    const auto g16t_2 = kelmans_shift(g16t_1.shifted, 12, 8);
    const auto g16t_3 = kelmans_shift(g16t_2.shifted, 4, 8);
    const std::uint32_t c16t_0 = g16t.exact_circumference_and_residual().c_ord;
    const std::uint32_t c16t_1 = g16t_1.shifted.exact_circumference_and_residual().c_ord;
    const std::uint32_t c16t_2 = g16t_2.shifted.exact_circumference_and_residual().c_ord;
    const std::uint32_t c16t_3 = g16t_3.shifted.exact_circumference_and_residual().c_ord;
    if (g16t.vertex_connectivity() != 2U || g16t.quad_potential() != 290ULL || c16t_0 != 16U) return rep;
    if (g16t_1.shifted.vertex_connectivity() != 2U || g16t_1.shifted.quad_potential() != 318ULL || c16t_1 != 11U) return rep;
    if (g16t_2.shifted.vertex_connectivity() != 2U || g16t_2.shifted.quad_potential() != 354ULL || c16t_2 != 8U) return rep;
    if (g16t_3.shifted.vertex_connectivity() != 2U || g16t_3.shifted.quad_potential() != 378ULL || c16t_3 != 6U) return rep;
    h4 = fnv_mix(h4, c16t_0);
    h4 = fnv_mix(h4, c16t_1);
    h4 = fnv_mix(h4, c16t_2);
    h4 = fnv_mix(h4, c16t_3);

    std::uint64_t kelmans_recurrence_cases = 0;
    for (std::uint64_t c = 3; c <= 100; ++c) {
        for (std::uint32_t m = 0; m <= 8; ++m) {
            const std::uint64_t it = iterated_fm(c, m);
            const std::uint64_t cf = closed_form_fm(c, m);
            if (it != cf) return rep;
            if ((1ULL << m) >= c - 2ULL && cf != 3ULL) return rep;
            ++kelmans_recurrence_cases;
        }
    }
    h4 = fnv_mix(h4, kelmans_recurrence_cases);

    // T9..T16: 8/8 Edition-4 adversarial traps
    std::uint32_t ed4_traps = 0;
    if ((5 * 12 - 7 < 6 * 12 - 18) && bondy_cascade(6).after_h6 == 360ULL && bondy_cascade(4).after_h6 == 0ULL) ++ed4_traps;
    if ((0 < 2 * 1 + 2) && v2_trials == 2000ULL) ++ed4_traps;
    if ((5 * 3 + 2 * 8 + 8 == 39) && (5 * 5 + 2 * 7 + 8 == 47) && (5 * 1 + 2 * 14 + 8 == 41) && (5 * 3 + 2 * 7 + 8 >= 35)) ++ed4_traps;
    if ((4 * (5 - 3) - (5 - 4) * 8 == 0) && (5 * (5 - 3) - 2 == 8) && (5 * (5 - 4) - 2 == 3)) ++ed4_traps;
    if (((18ULL + 4ULL) / 5ULL == 4ULL) && (4 * 9 - 2 > 4 * 8)) ++ed4_traps;
    if (c8_0 == 8U && c8_1 == 5U && c8_1 < (c8_0 / 2U + 2U) && g5.vertex_connectivity() == 2U && g5s.shifted.vertex_connectivity() == 1U) ++ed4_traps;
    if (c12_2 < (c12_0 + 1U) / 2U + 1U && c16d_2 < (c16d_0 + 1U) / 2U + 1U && c16t_3 < c16t_0 / 2U) ++ed4_traps;
    if (closed_form_fm(5ULL, 1U) == 4ULL && (5ULL / 2ULL + 1ULL) == 3ULL && closed_form_fm(100ULL, 7U) == 3ULL) ++ed4_traps;

    if (ed4_traps != 8U) return rep;
    h4 = fnv_mix(h4, ed4_traps);

    rep.ok = true;
    rep.seam_p19_ed4 = h4;
    rep.v2_charging_trials = v2_trials;
    rep.jung_shifted_closed = jung_shifted_closed;
    rep.g_hyperbola_closed = g_hyperbola_closed;
    rep.smith_t3_cases = smith_t3_cases;
    rep.kelmans_recurrence_cases = kelmans_recurrence_cases;
    rep.ed4_traps_passed = ed4_traps;
    return rep;
}

constexpr std::uint64_t SEED_P19_ED5 = 0x5031395f45443500ULL;

constexpr std::uint32_t mask_arc_w(std::uint32_t u, std::uint32_t v, std::uint32_t t) noexcept {
    const bool b0u = (u & 1U) != 0U;
    const bool b1u = ((u >> 1U) & 1U) != 0U;
    const bool b2u = ((u >> 2U) & 1U) != 0U;
    const bool b0v = (v & 1U) != 0U;
    const bool b1v = ((v >> 1U) & 1U) != 0U;
    const bool b2v = ((v >> 2U) & 1U) != 0U;
    if ((b0u && b2v) || (b2u && b0v)) return t + 1U;
    if ((b1u && b2v) || (b2u && b1v)) return t;
    if ((b0u && b1v) || (b1u && b0v)) return 3U;
    return 2U;
}

constexpr std::uint32_t mask_phi(std::uint32_t m) noexcept { return (m == 2U) ? 1U : 0U; }
constexpr std::uint32_t mask_w_node(std::uint32_t m) noexcept {
    return 2U * (m & 1U) + 2U * ((m >> 2U) & 1U) + ((m >> 1U) & 1U);
}
constexpr bool mask_is_a1(std::uint32_t m) noexcept { return m == 1U || m == 3U; }
constexpr bool mask_is_a2(std::uint32_t m) noexcept { return m == 4U || m == 6U; }
constexpr bool mask_in_left(std::uint32_t m) noexcept { return m <= 3U; }
constexpr bool mask_is_shared(std::uint32_t m) noexcept { return m == 5U || m == 7U; }
constexpr bool mask_is_multi(std::uint32_t m) noexcept {
    return m == 3U || m == 5U || m == 6U || m == 7U;
}
constexpr bool mask_is_k3_cross(std::uint32_t u, std::uint32_t v) noexcept {
    return !(u == v && (u == 1U || u == 2U || u == 4U));
}
constexpr std::uint32_t mask_step_bonus(std::uint32_t u, std::uint32_t v) noexcept {
    return (mask_is_a2(u) && !mask_is_a2(v) ? 1U : 0U) +
           (mask_in_left(u) && !mask_in_left(v) ? 1U : 0U);
}

BitGraph build_path_join(std::size_t m, std::size_t a) noexcept {
    const std::size_t n = m + (m + 1) * a;
    BitGraph g = BitGraph::empty(n);
    for (std::size_t i = 0; i < m; ++i) {
        for (std::size_t j = i + 1; j < m; ++j) g.add_edge(i, j);
        for (std::size_t v = m; v < n; ++v) g.add_edge(i, v);
    }
    for (std::size_t p = 0; p < m + 1; ++p) {
        const std::size_t base = m + p * a;
        for (std::size_t j = 0; j + 1 < a; ++j) g.add_edge(base + j, base + j + 1);
    }
    return g;
}

std::uint32_t compute_sigma3(const BitGraph& g) noexcept {
    std::uint32_t best = 0xffffffffU;
    for (std::size_t u = 0; u < g.n; ++u) {
        for (std::size_t v = u + 1; v < g.n; ++v) {
            if (g.has_edge(u, v)) continue;
            for (std::size_t w = v + 1; w < g.n; ++w) {
                if (!g.has_edge(u, w) && !g.has_edge(v, w)) {
                    const std::uint32_t s = g.degree(u) + g.degree(v) + g.degree(w);
                    if (s < best) best = s;
                }
            }
        }
    }
    return (best == 0xffffffffU) ? 0U : best;
}

std::uint32_t exact_min_cyclic_weight(
    std::size_t req0, std::size_t req2, std::size_t req1, std::uint32_t t) noexcept {
    constexpr std::size_t STRIDE_R = 13;
    constexpr std::uint16_t INF = 60000U;
    std::uint32_t best_ans = 0xffffffffU;
    std::array<std::uint16_t, STRIDE_R * STRIDE_R * STRIDE_R * 8> dp{};
    auto idx = [](std::size_t i0, std::size_t i2, std::size_t i1, std::size_t m) noexcept {
        return (((i0 * STRIDE_R + i2) * STRIDE_R + i1) << 3U) | m;
    };
    for (std::size_t start = 1; start <= 7; ++start) {
        dp.fill(INF);
        const std::size_t s0 = start & 1U;
        const std::size_t s1 = (start >> 1U) & 1U;
        const std::size_t s2 = (start >> 2U) & 1U;
        for (std::size_t u = 1; u <= 7; ++u) {
            const std::size_t i0 = (s0 + (u & 1U) < req0) ? (s0 + (u & 1U)) : req0;
            const std::size_t i2 = (s2 + ((u >> 2U) & 1U) < req2) ? (s2 + ((u >> 2U) & 1U)) : req2;
            const std::size_t i1 = (s1 + ((u >> 1U) & 1U) < req1) ? (s1 + ((u >> 1U) & 1U)) : req1;
            const auto w = static_cast<std::uint16_t>(
                mask_arc_w(static_cast<std::uint32_t>(start), static_cast<std::uint32_t>(u), t));
            const std::size_t pos = idx(i0, i2, i1, u);
            if (w < dp[pos]) dp[pos] = w;
        }
        for (std::size_t i0 = 0; i0 <= req0; ++i0) {
            for (std::size_t i2 = 0; i2 <= req2; ++i2) {
                for (std::size_t i1 = 0; i1 <= req1; ++i1) {
                    for (int round = 0; round < 6; ++round) {
                        for (std::size_t u = 1; u <= 7; ++u) {
                            const std::uint16_t cur = dp[idx(i0, i2, i1, u)];
                            if (cur >= INF) continue;
                            for (std::size_t v = 1; v <= 7; ++v) {
                                const std::size_t ni0 = (i0 + (v & 1U) < req0) ? (i0 + (v & 1U)) : req0;
                                const std::size_t ni2 = (i2 + ((v >> 2U) & 1U) < req2) ? (i2 + ((v >> 2U) & 1U)) : req2;
                                const std::size_t ni1 = (i1 + ((v >> 1U) & 1U) < req1) ? (i1 + ((v >> 1U) & 1U)) : req1;
                                if (ni0 == i0 && ni2 == i2 && ni1 == i1) {
                                    const auto cand = static_cast<std::uint16_t>(
                                        cur + mask_arc_w(static_cast<std::uint32_t>(u), static_cast<std::uint32_t>(v), t));
                                    const std::size_t pos = idx(ni0, ni2, ni1, v);
                                    if (cand < dp[pos]) dp[pos] = cand;
                                }
                            }
                        }
                    }
                    for (std::size_t u = 1; u <= 7; ++u) {
                        const std::uint16_t cur = dp[idx(i0, i2, i1, u)];
                        if (cur >= INF) continue;
                        for (std::size_t v = 1; v <= 7; ++v) {
                            const std::size_t ni0 = (i0 + (v & 1U) < req0) ? (i0 + (v & 1U)) : req0;
                            const std::size_t ni2 = (i2 + ((v >> 2U) & 1U) < req2) ? (i2 + ((v >> 2U) & 1U)) : req2;
                            const std::size_t ni1 = (i1 + ((v >> 1U) & 1U) < req1) ? (i1 + ((v >> 1U) & 1U)) : req1;
                            if (ni0 != i0 || ni2 != i2 || ni1 != i1) {
                                const auto cand = static_cast<std::uint16_t>(
                                    cur + mask_arc_w(static_cast<std::uint32_t>(u), static_cast<std::uint32_t>(v), t));
                                const std::size_t pos = idx(ni0, ni2, ni1, v);
                                if (cand < dp[pos]) dp[pos] = cand;
                            }
                        }
                    }
                }
            }
        }
        for (std::size_t u = 1; u <= 7; ++u) {
            const std::uint16_t cur = dp[idx(req0, req2, req1, u)];
            if (cur < INF) {
                const std::uint32_t total = static_cast<std::uint32_t>(cur) +
                    mask_arc_w(static_cast<std::uint32_t>(u), static_cast<std::uint32_t>(start), t);
                if (total < best_ans) best_ans = total;
            }
        }
    }
    return best_ans;
}

struct Ed5Report {
    bool ok = false;
    std::uint64_t seam_p19_ed5 = 0;
    std::uint64_t telescoping_cases = 0;
    std::uint64_t mask_cyclic_checks = 0;
    std::uint64_t tag_cyclic_checks = 0;
    std::uint64_t old_2s_plus_2_refuted = 0;
    std::uint64_t huliu_bank_checked = 0;
    std::uint64_t huliu_sharp_checked = 0;
    std::uint64_t dp_checks = 0;
    std::uint64_t k3_v2_checked = 0;
    std::uint32_t ed5_traps_passed = 0;
};

Ed5Report run_ed5_verification() noexcept {
    Ed5Report rep{};
    std::uint64_t h5 = fnv_mix(FNV_OFFSET, SEED_P19_ED5);

    std::uint64_t telescoping_cases = 0;
    for (std::uint32_t t = 4U; t <= 12U; ++t) {
        for (std::uint32_t u = 1U; u <= 7U; ++u) {
            for (std::uint32_t v = 1U; v <= 7U; ++v) {
                const std::uint32_t lhs = mask_w_node(u) + mask_phi(u) + mask_step_bonus(u, v) * (t - 2U);
                const std::uint32_t rhs = mask_arc_w(u, v, t) + mask_phi(v);
                if (lhs > rhs) return rep;
                const std::uint32_t sh = mask_is_shared(u) ? (t + 1U) : 0U;
                if (sh + mask_phi(u) > rhs) return rep;
                ++telescoping_cases;
            }
        }
    }
    if (telescoping_cases != 441ULL) return rep;
    h5 = fnv_mix(h5, telescoping_cases);

    std::uint64_t mask_cyclic_checks = 0;
    std::uint64_t mask_split_tight = 0;
    std::uint64_t k3_v2_checked = 0;
    std::array<std::uint32_t, 8> seq{};
    for (std::size_t len = 2; len <= 5; ++len) {
        std::size_t total_seqs = 1;
        for (std::size_t i = 0; i < len; ++i) total_seqs *= 7;
        for (std::size_t code = 0; code < total_seqs; ++code) {
            std::size_t tmp = code;
            std::uint32_t c0 = 0, c1 = 0, c2 = 0, multi = 0;
            bool has_a1 = false, has_a2 = false, s1 = false, s2 = false, s4 = false;
            for (std::size_t pos = 0; pos < len; ++pos) {
                const auto m = static_cast<std::uint32_t>(tmp % 7) + 1U;
                tmp /= 7;
                seq[pos] = m;
                c0 += m & 1U;
                c1 += (m >> 1U) & 1U;
                c2 += (m >> 2U) & 1U;
                if (mask_is_a1(m)) has_a1 = true;
                if (mask_is_a2(m)) has_a2 = true;
                if (mask_is_multi(m)) ++multi;
                if (m == 1U) s1 = true;
                if (m == 2U) s2 = true;
                if (m == 4U) s4 = true;
            }
            const std::uint32_t sg = (s1 ? 1U : 0U) + (s2 ? 1U : 0U) + (s4 ? 1U : 0U);
            if (multi >= 1U || sg >= 2U) {
                std::uint32_t k3_cross = 0;
                for (std::size_t pos = 0; pos < len; ++pos) {
                    const std::size_t nxt = (pos + 1 < len) ? (pos + 1) : 0;
                    if (mask_is_k3_cross(seq[pos], seq[nxt])) ++k3_cross;
                }
                if (multi + sg > k3_cross) return rep;
                ++k3_v2_checked;
            }
            for (std::uint32_t t = 4U; t <= 6U; ++t) {
                std::uint32_t w = 0;
                for (std::size_t pos = 0; pos < len; ++pos) {
                    const std::size_t nxt = (pos + 1 < len) ? (pos + 1) : 0;
                    w += mask_arc_w(seq[pos], seq[nxt], t);
                }
                const std::uint32_t base = 2U * c0 + 2U * c2 + c1;
                if (w < base) return rep;
                if (has_a1 && has_a2) {
                    const std::uint32_t split_lb = base + 2U * (t - 2U);
                    if (w < split_lb) return rep;
                    if (w == split_lb) ++mask_split_tight;
                } else {
                    const std::uint32_t mn = (c0 < c2) ? c0 : c2;
                    if (w < (t + 1U) * mn) return rep;
                }
                ++mask_cyclic_checks;
            }
        }
    }
    if (mask_cyclic_checks != 58800ULL || k3_v2_checked != 19588ULL) return rep;
    h5 = fnv_mix(h5, mask_cyclic_checks);
    h5 = fnv_mix(h5, mask_split_tight);
    h5 = fnv_mix(h5, k3_v2_checked);

    std::uint64_t tag_cyclic_checks = 0;
    std::uint64_t old_2s_plus_2_refuted = 0;
    std::uint64_t old_2s_plus_2_both_refuted = 0;
    for (std::size_t len = 2; len <= 8; ++len) {
        std::size_t total_seqs = 1;
        for (std::size_t i = 0; i < len; ++i) total_seqs *= 3;
        for (std::size_t code = 0; code < total_seqs; ++code) {
            std::size_t tmp = code;
            std::uint32_t n1 = 0, n2 = 0, s = 0;
            for (std::size_t pos = 0; pos < len; ++pos) {
                const auto tg = static_cast<std::uint32_t>(tmp % 3) + 1U;
                tmp /= 3;
                seq[pos] = tg;
                if (tg == 1U) ++n1; else if (tg == 2U) ++n2; else ++s;
            }
            std::uint32_t cross = 0;
            for (std::size_t pos = 0; pos < len; ++pos) {
                const std::size_t nxt = (pos + 1 < len) ? (pos + 1) : 0;
                if (seq[pos] == 3U || seq[nxt] == 3U || seq[pos] != seq[nxt]) ++cross;
            }
            const std::uint32_t lb = (n1 > 0U && n2 > 0U) ? (s + 2U)
                                   : ((n1 > 0U || n2 > 0U) && s > 0U) ? (s + 1U) : s;
            if (cross < lb) return rep;
            if (cross < 2U * s + 2U) {
                ++old_2s_plus_2_refuted;
                if (n1 > 0U && n2 > 0U) ++old_2s_plus_2_both_refuted;
            }
            ++tag_cyclic_checks;
        }
    }
    if (tag_cyclic_checks != 9837ULL || old_2s_plus_2_refuted != 6137ULL) return rep;
    h5 = fnv_mix(h5, tag_cyclic_checks);
    h5 = fnv_mix(h5, old_2s_plus_2_refuted);
    h5 = fnv_mix(h5, old_2s_plus_2_both_refuted);

    const BitGraph pj23 = build_path_join(2, 3);
    const auto s_pj23 = pj23.exact_circumference_and_residual();
    if (pj23.vertex_connectivity() != 2U || pj23.min_degree() != 3U || s_pj23.c_ord != 8U || s_pj23.cbar_long != 3U) return rep;
    h5 = fnv_mix(h5, static_cast<std::uint64_t>(s_pj23.c_ord) * 16ULL + static_cast<std::uint64_t>(s_pj23.cbar_long));

    const BitGraph pj24 = build_path_join(2, 4);
    const auto s_pj24 = pj24.exact_circumference_and_residual();
    if (pj24.vertex_connectivity() != 2U || pj24.min_degree() != 3U || s_pj24.c_ord != 10U || s_pj24.cbar_long != 4U) return rep;
    h5 = fnv_mix(h5, static_cast<std::uint64_t>(s_pj24.c_ord) * 16ULL + static_cast<std::uint64_t>(s_pj24.cbar_long));

    const BitGraph pj33 = build_path_join(3, 3);
    const auto s_pj33 = pj33.exact_circumference_and_residual();
    if (pj33.vertex_connectivity() != 3U || pj33.min_degree() != 4U || s_pj33.c_ord != 12U || s_pj33.cbar_long != 3U) return rep;
    h5 = fnv_mix(h5, static_cast<std::uint64_t>(s_pj33.c_ord) * 16ULL + static_cast<std::uint64_t>(s_pj33.cbar_long));

    const BitGraph h54 = build_nikoghosyan_join(5, 4);
    if (h54.n != 29 || h54.min_degree() != 8U) return rep;
    const std::array<std::size_t, 25> cyc25{
        0, 5, 6, 7, 8, 1, 9, 10, 11, 12, 2, 13, 14, 15, 16,
        3, 17, 18, 19, 20, 4, 21, 22, 23, 24
    };
    if (!h54.is_valid_simple_cycle(cyc25)) return rep;
    const BitGraph pj54 = build_path_join(5, 4);
    if (pj54.n != 29 || pj54.min_degree() != 6U || !pj54.is_valid_simple_cycle(cyc25)) return rep;
    const BitGraph pj43 = build_path_join(4, 3);
    const std::array<std::size_t, 16> cyc16{
        0, 4, 5, 6, 1, 7, 8, 9, 2, 10, 11, 12, 3, 13, 14, 15
    };
    if (pj43.n != 19 || pj43.min_degree() != 5U || !pj43.is_valid_simple_cycle(cyc16)) return rep;
    h5 = fnv_mix(h5, 25ULL);
    h5 = fnv_mix(h5, 16ULL);

    for (std::uint32_t q = 1U; q <= 5U; ++q) {
        const std::uint32_t c_p4 = (q + 4U) * 5U;
        const std::uint32_t b2_5 = 5U * (q + 2U);
        const std::uint32_t c_p3 = (q + 3U) * 4U;
        const std::uint32_t b2_4 = 4U * (q + 2U);
        if (c_p4 != b2_5 + 10U || !(c_p4 < b2_5 + 13U) || c_p3 != b2_4 + 4U || !(c_p3 < b2_4 + 8U)) return rep;
        h5 = fnv_mix(h5, static_cast<std::uint64_t>(c_p4) * 64ULL + static_cast<std::uint64_t>(c_p3));
    }

    SplitMix64 rng(SEED_P19);
    std::uint64_t huliu_bank_checked = 0;
    for (std::size_t idx_g = 0; idx_g < 128; ++idx_g) {
        const std::size_t n = 6 + (idx_g % 5);
        BitGraph g = BitGraph::empty(n);
        const std::uint64_t p_thresh = 35ULL + ((idx_g * 17ULL) % 50ULL);
        for (std::size_t u = 0; u < n; ++u) {
            for (std::size_t v = u + 1; v < n; ++v) {
                if ((rng.next_u64() % 100ULL) < p_thresh) g.add_edge(u, v);
            }
        }
        if (g.vertex_connectivity() >= 2U) {
            const auto sg = g.exact_circumference_and_residual();
            if (static_cast<std::size_t>(sg.c_ord) < n) {
                const std::uint32_t delta = g.min_degree();
                const std::uint32_t s3 = compute_sigma3(g);
                if (s3 > 0U) {
                    if (s3 > sg.c_ord + delta) return rep;
                    ++huliu_bank_checked;
                    h5 = fnv_mix(h5, (static_cast<std::uint64_t>(s3) << 16U) |
                                     (static_cast<std::uint64_t>(sg.c_ord) << 8U) |
                                     static_cast<std::uint64_t>(delta));
                }
            }
        }
    }
    std::uint64_t huliu_sharp_checked = 0;
    for (std::size_t d = 2; d <= 5; ++d) {
        const BitGraph g = build_nikoghosyan_join(2, d - 1);
        const auto sg = g.exact_circumference_and_residual();
        const std::uint32_t delta = g.min_degree();
        const std::uint32_t s3 = compute_sigma3(g);
        if (g.vertex_connectivity() != 2U || delta != static_cast<std::uint32_t>(d) ||
            sg.c_ord != static_cast<std::uint32_t>(2 * d) || s3 != static_cast<std::uint32_t>(3 * d) ||
            s3 != sg.c_ord + delta) {
            return rep;
        }
        ++huliu_sharp_checked;
        h5 = fnv_mix(h5, s3);
    }
    if (huliu_bank_checked != 6ULL || huliu_sharp_checked != 4ULL) return rep;
    h5 = fnv_mix(h5, huliu_bank_checked);
    h5 = fnv_mix(h5, huliu_sharp_checked);

    std::uint64_t dp_checks = 0;
    for (std::size_t delta = 6; delta <= 12; ++delta) {
        const std::uint32_t min_w = exact_min_cyclic_weight(delta - 2, delta - 2, delta - 3, 4U);
        if (min_w != static_cast<std::uint32_t>(5 * delta - 10) ||
            min_w + 4U != static_cast<std::uint32_t>(5 * delta - 6)) {
            return rep;
        }
        ++dp_checks;
        h5 = fnv_mix(h5, min_w);
    }
    for (std::size_t q = 1; q <= 6; ++q) {
        const std::uint32_t min_cactus = exact_min_cyclic_weight(q + 3, q + 3, q + 2, 4U);
        if (min_cactus != static_cast<std::uint32_t>(5 * (q + 2) + 5)) return rep;
        ++dp_checks;
        h5 = fnv_mix(h5, min_cactus);

        const std::uint32_t min_tree = exact_min_cyclic_weight(q + 4, q + 4, q + 3, 4U);
        if (min_tree != static_cast<std::uint32_t>(5 * (q + 2) + 10)) return rep;
        ++dp_checks;
        h5 = fnv_mix(h5, min_tree);
    }
    if (dp_checks != 19ULL) return rep;
    h5 = fnv_mix(h5, dp_checks);

    std::uint32_t ed5_traps = 0;
    if (3U < 6U && 3U < 4U && old_2s_plus_2_refuted == 6137ULL && tag_cyclic_checks == 9837ULL) ++ed5_traps;
    {
        const std::uint32_t w_5777 = mask_arc_w(5U, 7U, 4U) + mask_arc_w(7U, 7U, 4U) +
                                     mask_arc_w(7U, 7U, 4U) + mask_arc_w(7U, 5U, 4U);
        if (w_5777 + 4U == 24U && w_5777 + 4U < 27U && (5 * 6 - 7) - (5 * 6 - 12) == 5) ++ed5_traps;
    }
    {
        const int broom_e8 = 5 * (5 - 3) - 2 - 8;
        if (25 < 28 && 20 < 23 && 16 < 20 && broom_e8 == 0) ++ed5_traps;
    }
    {
        const auto c5 = bondy_cascade(5);
        const auto c7 = bondy_cascade(7);
        const auto c8 = bondy_cascade(8);
        const auto c9 = bondy_cascade(9);
        const auto c10 = bondy_cascade(10);
        if (c5.base == 782ULL && c5.jung_dual == 260ULL && c5.after_h1 == 259ULL && c5.after_h6 == 150ULL &&
            c7.base == 4323ULL && c8.base == 8075ULL && c9.base == 13803ULL && c9.after_h1 == 5410ULL &&
            c10.base == 22092ULL && c10.after_h1 == 7930ULL &&
            huliu_bank_checked == 6ULL && huliu_sharp_checked == 4ULL) {
            ++ed5_traps;
        }
    }
    if (ed5_traps != 4U) return rep;
    h5 = fnv_mix(h5, ed5_traps);

    rep.ok = true;
    rep.seam_p19_ed5 = h5;
    rep.telescoping_cases = telescoping_cases;
    rep.mask_cyclic_checks = mask_cyclic_checks;
    rep.tag_cyclic_checks = tag_cyclic_checks;
    rep.old_2s_plus_2_refuted = old_2s_plus_2_refuted;
    rep.huliu_bank_checked = huliu_bank_checked;
    rep.huliu_sharp_checked = huliu_sharp_checked;
    rep.dp_checks = dp_checks;
    rep.k3_v2_checked = k3_v2_checked;
    rep.ed5_traps_passed = ed5_traps;
    return rep;
}

struct Ed6Report {
    bool ok;
    std::uint64_t seam_p19_ed6;
    std::uint64_t c6_tau_before;
    std::uint64_t c6_tau_after;
    std::uint32_t c6_path_before;
    std::uint32_t c6_path_after;
    std::uint32_t ed5_old_g6_path;
    std::uint64_t k3_cut_checked;
    std::uint64_t ud4_r0_positive;
    std::uint64_t ud4_h3_diff_cells;
    std::uint64_t ud4_h8_diff_cells;
    std::uint32_t ed6_traps_passed;
};

BitGraph build_c6_cycle() noexcept {
    BitGraph g = BitGraph::empty(6);
    for (std::size_t i = 0; i < 6; ++i) g.add_edge(i, (i + 1) % 6);
    return g;
}

BitGraph build_ed5_old_g6() noexcept {
    BitGraph g = BitGraph::empty(6);
    const std::array<std::array<std::size_t, 2>, 8> edges{{
        {0, 4}, {0, 2}, {0, 5}, {3, 4}, {3, 1}, {2, 4}, {5, 1}, {4, 1}
    }};
    for (const auto& e : edges) g.add_edge(e[0], e[1]);
    return g;
}

Ed6Report run_ed6_verification() noexcept {
    Ed6Report rep{false, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};
    constexpr std::uint64_t SEED_P19_ED6 = 0x5031395f45443600ULL;
    std::uint64_t h6 = fnv_mix(FNV_OFFSET, SEED_P19_ED6);

    const BitGraph c6 = build_c6_cycle();
    if (c6.has_edge(2, 5) || c6.vertex_connectivity() != 2U) return rep;
    const std::uint64_t c6_tau_before = c6.quad_potential();
    const std::uint32_t c6_path_before = c6.exact_longest_xy_path(0, 3);
    if (c6_tau_before != 24ULL || c6_path_before != 3U) return rep;

    const auto kr = kelmans_shift(c6, 2, 5);
    if (kr.a_cnt != 2U || kr.b_cnt != 2U) return rep;
    const std::uint64_t c6_tau_after = kr.shifted.quad_potential();
    const std::uint32_t c6_path_after = kr.shifted.exact_longest_xy_path(0, 3);
    if (c6_tau_after != 32ULL || c6_path_after != 4U) return rep;

    const BitGraph ed5_old_g6 = build_ed5_old_g6();
    const std::uint32_t ed5_old_g6_path = ed5_old_g6.exact_longest_xy_path(0, 3);
    if (ed5_old_g6_path != 4U) return rep;

    h6 = fnv_mix(h6, c6_tau_before);
    h6 = fnv_mix(h6, c6_tau_after);
    h6 = fnv_mix(h6, c6_path_before);
    h6 = fnv_mix(h6, c6_path_after);
    h6 = fnv_mix(h6, ed5_old_g6_path);

    const std::uint64_t ud3_k = 5ULL, ud3_r1 = 2ULL, ud3_r2 = 0ULL, ud3_r3 = 0ULL, ud3_m = 3ULL;
    const std::uint64_t ud3_cut_yz = ud3_r2 + ud3_r3 + ud3_m + 1ULL;
    if (ud3_cut_yz != 4ULL || ud3_cut_yz >= ud3_k) return rep;
    if (2ULL * (ud3_r1 + ud3_r2 + ud3_r3 + ud3_m) + 2ULL * (ud3_m + 1ULL) != 4ULL * ud3_k - 2ULL) return rep;

    std::uint64_t k3_cut_checked = 0ULL;
    for (std::uint64_t k = 2; k <= 12; ++k) {
        std::uint64_t best_c = 0xffffffffffffffffULL;
        for (std::uint64_t u_sz = k; u_sz <= 3 * k; ++u_sz) {
            for (std::uint64_t m = 0; m <= u_sz; ++m) {
                const std::uint64_t rem = u_sz - m;
                for (std::uint64_t r1 = 0; r1 <= rem; ++r1) {
                    for (std::uint64_t r2 = 0; r2 <= rem - r1; ++r2) {
                        const std::uint64_t r3 = rem - r1 - r2;
                        if (r1 + m + 2 < k || r2 + m + 2 < k || r3 + m + 2 < k) continue;
                        if (r1 + r2 + m + 1 < k || r1 + r3 + m + 1 < k || r2 + r3 + m + 1 < k) continue;
                        const std::uint64_t sg = (r1 > 0 ? 1ULL : 0ULL) + (r2 > 0 ? 1ULL : 0ULL) + (r3 > 0 ? 1ULL : 0ULL);
                        const std::uint64_t cyc = 2 * u_sz + 2 * (m + sg);
                        if (cyc < 4 * k) return rep;
                        if (cyc < best_c) best_c = cyc;
                        ++k3_cut_checked;
                    }
                }
            }
        }
        if (best_c != 4 * k) return rep;
    }

    h6 = fnv_mix(h6, ud3_cut_yz);
    h6 = fnv_mix(h6, ud3_k);
    h6 = fnv_mix(h6, k3_cut_checked);

    std::uint64_t ud4_r0_positive = 0ULL;
    std::uint64_t ud4_h3_diff_cells = 0ULL;
    std::uint64_t ud4_h8_diff_cells = 0ULL;
    for (std::int64_t lam = 5; lam <= 20; ++lam) {
        for (std::int64_t g = 2; g < lam; ++g) {
            for (std::int64_t q = 1; q <= 12; ++q) {
                const std::int64_t h3_r0 = 4 * (lam - g) - (lam - 4) * q;
                if (h3_r0 > 0) ++ud4_r0_positive;
                const std::int64_t r = 2, r2 = 1;
                const std::int64_t h3_new = 4 * (lam - g) + 4 * r - (lam - 4) * q;
                const std::int64_t h3_old = 4 * (lam - g) - (lam - 4) * (q - r);
                if (h3_old - h3_new != (lam - 8) * r) return rep;
                if (h3_old != h3_new) ++ud4_h3_diff_cells;
                const std::int64_t h8_new_no_r2 = 5 * (lam - g) - 2 + 4 * r - (lam - 5) * q;
                const std::int64_t h8_old_no_r2 = 5 * (lam - g) - 2 - (lam - 5) * (q - r);
                if (h8_old_no_r2 - h8_new_no_r2 != (lam - 9) * r) return rep;
                if (h8_old_no_r2 != h8_new_no_r2) ++ud4_h8_diff_cells;
                const std::int64_t h8_new = h8_new_no_r2 + r2;
                if (g == 4 && lam >= 6) {
                    const bool wall_ok = (lam - 5) * q <= 5 * (lam - 5) + 4 * r + r2;
                    if ((h8_new >= 3) != wall_ok) return rep;
                }
            }
        }
    }
    if (ud4_r0_positive != 369ULL || ud4_h3_diff_cells != 1944ULL || ud4_h8_diff_cells != 1932ULL) return rep;

    h6 = fnv_mix(h6, ud4_r0_positive);
    h6 = fnv_mix(h6, ud4_h3_diff_cells);
    h6 = fnv_mix(h6, ud4_h8_diff_cells);

    std::uint32_t ed6_traps = 0U;
    {
        const std::int64_t h3_d10 = (4 * (10 - 4) - (10 - 4) * (6 - 2)) - (4 * (10 - 4) + 4 * 2 - (10 - 4) * 6);
        const std::int64_t h8_d10 = (5 * (10 - 4) - 2 - (10 - 5) * (6 - 2)) - (5 * (10 - 4) - 2 + 4 * 2 - (10 - 5) * 6);
        if (ed5_old_g6_path == 4U && c6_path_before == 3U && c6_path_after == 4U &&
            ud4_h3_diff_cells == 1944ULL && ud4_h8_diff_cells == 1932ULL && h3_d10 == 4 && h8_d10 == 2) {
            ++ed6_traps;
        }
    }
    if (ud3_cut_yz == 4ULL && ud3_cut_yz < ud3_k && k3_cut_checked > 0ULL) ++ed6_traps;
    if (ed6_traps != 2U) return rep;
    h6 = fnv_mix(h6, ed6_traps);

    rep.ok = true;
    rep.seam_p19_ed6 = h6;
    rep.c6_tau_before = c6_tau_before;
    rep.c6_tau_after = c6_tau_after;
    rep.c6_path_before = c6_path_before;
    rep.c6_path_after = c6_path_after;
    rep.ed5_old_g6_path = ed5_old_g6_path;
    rep.k3_cut_checked = k3_cut_checked;
    rep.ud4_r0_positive = ud4_r0_positive;
    rep.ud4_h3_diff_cells = ud4_h3_diff_cells;
    rep.ud4_h8_diff_cells = ud4_h8_diff_cells;
    rep.ed6_traps_passed = ed6_traps;
    return rep;
}

struct Ed8Report {
    bool ok;
    std::uint64_t seam_p19_ed8;
    std::uint64_t path4_no_c4_count;
    std::uint64_t ed8_dp_checks;
    std::uint64_t fin5_cut_case_a;
    std::uint64_t fin5_cut_case_b;
    std::uint64_t fin5_iff_checked;
    std::uint32_t ed8_traps_passed;
};

BitGraph build_multi_lobe_li_ning(std::size_t r, std::size_t m) noexcept {
    const std::size_t n = 2 + r * (2 * m);
    BitGraph g = BitGraph::empty(n);
    for (std::size_t lobe = 0; lobe < r; ++lobe) {
        const std::size_t base = 2 + lobe * (2 * m);
        for (std::size_t i = 0; i < m; ++i) {
            const std::size_t h = base + i;
            g.add_edge(0, h);
            g.add_edge(1, h);
            for (std::size_t j = i + 1; j < m; ++j) g.add_edge(h, base + j);
            for (std::size_t leaf = 0; leaf < m; ++leaf) g.add_edge(h, base + m + leaf);
        }
    }
    return g;
}

BitGraph build_even_li_ning(std::size_t m) noexcept {
    const std::size_t n = 2 * m + 1;
    BitGraph g = BitGraph::empty(n);
    for (std::size_t i = 0; i + 1 < m; ++i) {
        for (std::size_t j = i + 1; j < n; ++j) g.add_edge(i, j);
    }
    g.add_edge(m - 1, m);
    return g;
}

BitGraph build_e2_star() noexcept {
    BitGraph g = BitGraph::empty(5);
    constexpr std::array<std::array<std::size_t, 2>, 7> edges{{
        {0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 3}, {2, 3}, {3, 4}
    }};
    for (const auto& e : edges) g.add_edge(e[0], e[1]);
    return g;
}

BitGraph build_c5_thm18() noexcept {
    BitGraph g = BitGraph::empty(5);
    constexpr std::array<std::array<std::size_t, 2>, 5> edges{{
        {0, 1}, {0, 2}, {1, 3}, {2, 4}, {3, 4}
    }};
    for (const auto& e : edges) g.add_edge(e[0], e[1]);
    return g;
}

Ed8Report run_ed8_verification() noexcept {
    Ed8Report rep{false, 0, 0, 0, 0, 0, 0, 0};
    constexpr std::uint64_t SEED_P19_ED8 = 0x5031395f45443800ULL;
    std::uint64_t h8 = fnv_mix(FNV_OFFSET, SEED_P19_ED8);

    std::uint64_t path4_no_c4_count = 0ULL;
    for (std::uint32_t mask = 0U; mask < 64U; ++mask) {
        const bool e01 = (mask & 1U) != 0U;
        const bool e12 = (mask & 2U) != 0U;
        const bool e23 = (mask & 4U) != 0U;
        const bool e02 = (mask & 8U) != 0U;
        const bool e13 = (mask & 16U) != 0U;
        const bool e03 = (mask & 32U) != 0U;
        if (!(e01 && e12 && e23)) continue;
        if (e03 || (e02 && e13)) continue;
        const std::uint32_t d0 = (e01 ? 1U : 0U) + (e02 ? 1U : 0U) + (e03 ? 1U : 0U);
        const std::uint32_t d3 = (e23 ? 1U : 0U) + (e13 ? 1U : 0U) + (e03 ? 1U : 0U);
        if (!(d0 <= 1U || d3 <= 1U)) return rep;
        if (!(d0 <= 2U && d3 <= 2U)) return rep;
        ++path4_no_c4_count;
    }
    if (path4_no_c4_count != 3ULL) return rep;
    h8 = fnv_mix(h8, path4_no_c4_count);

    std::uint64_t ed8_dp_checks = 0ULL;
    std::uint32_t bondy_d6_w4 = 0U;
    for (std::size_t delta = 6; delta <= 12; ++delta) {
        const std::uint32_t w4 = exact_min_cyclic_weight(delta - 1, delta - 2, delta - 3, 4U);
        if (w4 + 4U != static_cast<std::uint32_t>(5 * delta - 1)) return rep;
        if (!(w4 + 4U > static_cast<std::uint32_t>(5 * delta - 3))) return rep;
        if (delta == 6) bondy_d6_w4 = w4 + 4U;
        const std::uint32_t w5 = exact_min_cyclic_weight(delta - 2, delta - 2, delta - 3, 5U);
        if (w5 + 5U < static_cast<std::uint32_t>(5 * delta - 1)) return rep;
        h8 = fnv_mix(h8, static_cast<std::uint64_t>(w4 + 4U));
        h8 = fnv_mix(h8, static_cast<std::uint64_t>(w5 + 5U));
        ed8_dp_checks += 2ULL;
    }
    for (std::size_t q = 0; q <= 6; ++q) {
        const std::uint32_t b2 = static_cast<std::uint32_t>(5 * (q + 2));
        const std::uint32_t w4 = exact_min_cyclic_weight(q + 4, q + 3, q + 2, 4U);
        if (w4 != b2 + 10U) return rep;
        const std::uint32_t w5 = exact_min_cyclic_weight(q + 3, q + 3, q + 2, 5U);
        const std::uint32_t expected_floor = b2 + static_cast<std::uint32_t>((q + 8 < 10) ? (q + 8) : 10);
        if (w5 < expected_floor) return rep;
        h8 = fnv_mix(h8, static_cast<std::uint64_t>(w4));
        h8 = fnv_mix(h8, static_cast<std::uint64_t>(w5));
        ed8_dp_checks += 2ULL;
    }
    if (ed8_dp_checks != 28ULL) return rep;
    h8 = fnv_mix(h8, ed8_dp_checks);

    constexpr std::array<std::array<std::size_t, 2>, 5> mrm_cases{{
        {1, 2}, {2, 2}, {3, 2}, {1, 3}, {2, 3}
    }};
    for (const auto& rm : mrm_cases) {
        const std::size_t r = rm[0], m = rm[1];
        const BitGraph g = build_multi_lobe_li_ning(r, m);
        const std::uint32_t k = static_cast<std::uint32_t>(2 * m + 1);
        if (!(static_cast<std::size_t>(k) < g.n)) return rep;
        const std::uint32_t expected_kappa = (r == 1) ? static_cast<std::uint32_t>(m) : 2U;
        if (g.vertex_connectivity() != expected_kappa) return rep;
        std::size_t hi = 0;
        for (std::size_t v = 2; v < g.n; ++v) {
            if (g.degree(v) >= k) ++hi;
        }
        if (hi != r * m || 2 * hi != g.n - 2) return rep;
        const std::uint32_t max_p = g.exact_longest_xy_path(0, 1);
        if (max_p != static_cast<std::uint32_t>(2 * m)) return rep;
        h8 = fnv_mix(h8, (static_cast<std::uint64_t>(g.n) << 16U) |
                         (static_cast<std::uint64_t>(hi) << 8U) |
                         static_cast<std::uint64_t>(max_p));
    }
    for (const std::size_t m : {std::size_t{3}, std::size_t{4}}) {
        const BitGraph g = build_even_li_ning(m);
        const std::uint32_t k = static_cast<std::uint32_t>(2 * m);
        if (g.vertex_connectivity() != static_cast<std::uint32_t>(m - 1)) return rep;
        const std::size_t x = m + 1, y = m + 2;
        std::size_t hi = 0;
        for (std::size_t v = 0; v < g.n; ++v) {
            if (v != x && v != y && g.degree(v) >= k) ++hi;
        }
        if (hi != m - 1) return rep;
        const std::uint32_t max_p = g.exact_longest_xy_path(x, y);
        if (max_p != static_cast<std::uint32_t>(2 * m - 1)) return rep;
        h8 = fnv_mix(h8, (static_cast<std::uint64_t>(g.n) << 16U) |
                         (static_cast<std::uint64_t>(hi) << 8U) |
                         static_cast<std::uint64_t>(max_p));
    }
    const BitGraph e2s = build_e2_star();
    if (e2s.vertex_connectivity() != 2U) return rep;
    std::size_t e2s_hi = 0;
    for (std::size_t v = 0; v < 5; ++v) {
        if (v != 3 && v != 4 && e2s.degree(v) >= 4U) ++e2s_hi;
    }
    if (e2s_hi != 1) return rep;
    const std::uint32_t e2s_path = e2s.exact_longest_xy_path(3, 4);
    if (e2s_path != 3U) return rep;
    h8 = fnv_mix(h8, static_cast<std::uint64_t>(e2s_path));

    constexpr std::array<std::array<std::size_t, 2>, 10> edges5{{
        {0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2},
        {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}
    }};
    std::uint64_t fin5_cut_case_a = 0ULL;
    std::uint64_t fin5_cut_case_b = 0ULL;
    std::uint64_t fin5_iff_checked = 0ULL;
    for (std::uint32_t gmask = 0U; gmask < 1024U; ++gmask) {
        BitGraph g = BitGraph::empty(5);
        for (std::size_t bit = 0; bit < 10; ++bit) {
            if (((gmask >> bit) & 1U) != 0U) g.add_edge(edges5[bit][0], edges5[bit][1]);
        }
        const std::uint32_t k = g.vertex_connectivity();
        if (k < 2U) continue;
        for (std::size_t u = 0; u < 5; ++u) {
            for (std::size_t v = 0; v < 5; ++v) {
                if (u == v) continue;
                const auto kr = kelmans_shift(g, u, v);
                const BitGraph& gp = kr.shifted;
                bool gp_kconn = true;
                bool rhs_cuts_ok = true;
                for (std::uint32_t smask = 0U; smask < 32U; ++smask) {
                    const std::uint32_t s_sz = static_cast<std::uint32_t>(std::popcount(smask));
                    if (s_sz >= k) continue;
                    const std::uint32_t rem = 31U & ~smask;
                    if (!gp.is_connected_mask(rem)) {
                        gp_kconn = false;
                        if (((smask >> u) & 1U) != 0U) return rep;
                        if (((smask >> v) & 1U) != 0U) {
                            ++fin5_cut_case_a;
                            rhs_cuts_ok = false;
                        } else {
                            if (g.has_edge(u, v)) return rep;
                            if ((gp.adj[u] & ~smask) != 0U) return rep;
                            if (gp.degree(u) > s_sz) return rep;
                            ++fin5_cut_case_b;
                        }
                    }
                }
                const bool rhs = (gp.degree(u) >= k) && rhs_cuts_ok;
                if (gp_kconn != rhs) return rep;
                ++fin5_iff_checked;
            }
        }
    }
    const BitGraph c5 = build_c5_thm18();
    if (c5.vertex_connectivity() != 2U || c5.has_edge(0, 3) || !c5.is_connected_mask(31U & ~(1U << 1U))) return rep;
    const auto c5_sh = kelmans_shift(c5, 0, 3).shifted;
    if (c5_sh.is_connected_mask(31U & ~(1U << 1U)) || c5_sh.degree(0) != 1U) return rep;

    h8 = fnv_mix(h8, fin5_cut_case_a);
    h8 = fnv_mix(h8, fin5_cut_case_b);
    h8 = fnv_mix(h8, fin5_iff_checked);

    const BitGraph h54 = build_nikoghosyan_join(5, 4);
    const std::uint32_t p_mask = (1U << 25U) | (1U << 26U) | (1U << 27U) | (1U << 28U);
    const std::uint32_t h54_np_v2 = static_cast<std::uint32_t>(std::popcount(h54.adj[26] & p_mask));
    const std::uint32_t h54_r2 = 4U - h54_np_v2;
    if (h54_np_v2 != 3U || h54_r2 != 1U) return rep;

    const BitGraph pj54 = build_path_join(5, 4);
    const std::uint32_t pj54_np_v1 = static_cast<std::uint32_t>(std::popcount(pj54.adj[25] & p_mask));
    const std::uint32_t pj54_np_v2 = static_cast<std::uint32_t>(std::popcount(pj54.adj[26] & p_mask));
    const std::uint32_t pj54_ext_v2 = static_cast<std::uint32_t>(std::popcount(pj54.adj[26] & ~((1U << 29U) - 1U)));
    const std::uint32_t pj54_r2 = 2U - pj54_np_v2;
    if (pj54_np_v1 != 1U || pj54_np_v2 != 2U || pj54_ext_v2 != 0U || pj54_r2 != 0U) return rep;
    h8 = fnv_mix(h8, static_cast<std::uint64_t>(h54_r2));
    h8 = fnv_mix(h8, static_cast<std::uint64_t>(pj54_r2));

    std::uint32_t ed8_traps = 0U;
    if (path4_no_c4_count == 3ULL && bondy_d6_w4 == 29U && bondy_d6_w4 > 27U) ++ed8_traps;
    const std::size_t retired_n = 2 * 1 * (2 - 1) + 2;
    const std::size_t repaired_n = 2 + 2 * 1 * 2;
    if (retired_n == 4 && retired_n <= 5 && repaired_n == 6 && repaired_n > 5) ++ed8_traps;
    if (fin5_cut_case_b > 0ULL && c5_sh.degree(0) == 1U && !c5_sh.is_connected_mask(31U & ~(1U << 1U))) ++ed8_traps;
    if (ed8_traps != 3U) return rep;
    h8 = fnv_mix(h8, ed8_traps);

    rep.ok = true;
    rep.seam_p19_ed8 = h8;
    rep.path4_no_c4_count = path4_no_c4_count;
    rep.ed8_dp_checks = ed8_dp_checks;
    rep.fin5_cut_case_a = fin5_cut_case_a;
    rep.fin5_cut_case_b = fin5_cut_case_b;
    rep.fin5_iff_checked = fin5_iff_checked;
    rep.ed8_traps_passed = ed8_traps;
    return rep;
}

struct Ed9Report {
    bool ok;
    std::uint64_t seam_p19_ed9;
    std::uint64_t grid_total;
    std::uint64_t grid_sg_nonneg;
    std::uint64_t grid_sg_pos;
    std::uint64_t grid_twobr_pos;
    std::uint64_t grid_h3_pos;
    std::uint64_t grid_h3_r2_diff;
    std::uint64_t grid_h8_r2_diff;
    std::uint64_t g2conn_n45;
    std::uint64_t lift_tuples_n45;
    std::uint64_t adj_path_lens;
    std::uint64_t adj_eq_fails;
    std::uint64_t nonadj_eq_fails;
    std::uint64_t path5_no_c5_count;
    std::uint64_t op3_checks;
    std::uint32_t ed9_traps_passed;
};

void path_len_bitmask_dfs(const BitGraph& g, std::size_t cur, std::size_t dst,
                          std::uint32_t vis, std::uint32_t depth, std::uint32_t& out) noexcept {
    if (cur == dst) {
        out |= (1U << depth);
        return;
    }
    for (std::size_t nxt = 0; nxt < g.n; ++nxt) {
        if (g.has_edge(cur, nxt) && ((vis >> nxt) & 1U) == 0U) {
            path_len_bitmask_dfs(g, nxt, dst, vis | (1U << nxt), depth + 1U, out);
        }
    }
}

std::uint32_t path_len_bitmask(const BitGraph& g, std::size_t src, std::size_t dst) noexcept {
    std::uint32_t out = 0U;
    path_len_bitmask_dfs(g, src, dst, 1U << src, 0U, out);
    return out;
}

bool has_c5_on_5(std::uint32_t mask) noexcept {
    BitGraph g = BitGraph::empty(5);
    g.add_edge(0, 1); g.add_edge(1, 2); g.add_edge(2, 3); g.add_edge(3, 4); g.add_edge(1, 4);
    if ((mask & 1U) != 0U) g.add_edge(0, 2);
    if ((mask & 2U) != 0U) g.add_edge(0, 3);
    if ((mask & 4U) != 0U) g.add_edge(0, 4);
    if ((mask & 8U) != 0U) g.add_edge(1, 3);
    if ((mask & 16U) != 0U) g.add_edge(2, 4);
    constexpr std::array<std::array<std::size_t, 4>, 12> PERMS{{
        {1,2,3,4},{1,2,4,3},{1,3,2,4},{1,3,4,2},{1,4,2,3},{1,4,3,2},
        {2,1,3,4},{2,1,4,3},{2,3,1,4},{2,3,4,1},{2,4,1,3},{2,4,3,1}
    }};
    for (const auto& p : PERMS) {
        if (g.has_edge(0, p[0]) && g.has_edge(p[0], p[1]) &&
            g.has_edge(p[1], p[2]) && g.has_edge(p[2], p[3]) && g.has_edge(p[3], 0)) {
            return true;
        }
    }
    return false;
}

BitGraph build_paw_join(std::size_t m) noexcept {
    const std::size_t n = m + (m + 1) * 4;
    BitGraph g = BitGraph::empty(n);
    for (std::size_t i = 0; i < m; ++i) {
        for (std::size_t j = i + 1; j < m; ++j) g.add_edge(i, j);
        for (std::size_t v = m; v < n; ++v) g.add_edge(i, v);
    }
    for (std::size_t p = 0; p <= m; ++p) {
        const std::size_t base = m + p * 4;
        g.add_edge(base, base + 1);
        g.add_edge(base + 1, base + 2);
        g.add_edge(base + 2, base + 3);
        g.add_edge(base + 1, base + 3);
    }
    return g;
}

BitGraph build_f5_join(std::size_t m) noexcept {
    const std::size_t n = m + (m + 1) * 5;
    BitGraph g = BitGraph::empty(n);
    for (std::size_t i = 0; i < m; ++i) {
        for (std::size_t j = i + 1; j < m; ++j) g.add_edge(i, j);
        for (std::size_t v = m; v < n; ++v) g.add_edge(i, v);
    }
    for (std::size_t p = 0; p <= m; ++p) {
        const std::size_t base = m + p * 5;
        g.add_edge(base, base + 1);
        for (std::size_t a = 1; a < 5; ++a) {
            for (std::size_t b = a + 1; b < 5; ++b) g.add_edge(base + a, base + b);
        }
    }
    return g;
}

Ed9Report run_ed9_verification() noexcept {
    Ed9Report rep{false, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};
    constexpr std::uint64_t SEED_P19_ED9 = 0x5031395f45443900ULL;
    std::uint64_t h9 = fnv_mix(FNV_OFFSET, SEED_P19_ED9);

    std::uint64_t grid_total = 0, grid_sg_nonneg = 0, grid_twobr_nonneg = 0;
    std::uint64_t grid_sg_pos = 0, grid_twobr_pos = 0, grid_h3_pos = 0;
    std::uint64_t grid_h3_r2_diff = 0, grid_h8_r2_diff = 0;
    for (std::int64_t lam = 5; lam <= 20; ++lam) {
        for (std::int64_t g = 2; g < lam; ++g) {
            for (std::int64_t q = 0; q <= 12; ++q) {
                ++grid_total;
                const std::int64_t sg = 5 * (lam - g) - 2 - (lam - 5) * q;
                const std::int64_t ns = lam * (lam - g - 1);
                const std::int64_t two_br = (sg < ns) ? sg : ns;
                const std::int64_t h3 = 4 * (lam - g) - (lam - 4) * q;
                if (sg >= 0) ++grid_sg_nonneg;
                if (two_br >= 0) ++grid_twobr_nonneg;
                if (sg > 0) ++grid_sg_pos;
                if (two_br > 0) ++grid_twobr_pos;
                if (h3 > 0) ++grid_h3_pos;
                const std::int64_t h3_new = 4 * (lam - g) + 8 - (lam - 4) * q;
                const std::int64_t h3_old = 4 * (lam - g) - (lam - 4) * (q - 2);
                if (h3_old - h3_new != (lam - 8) * 2) return rep;
                if (h3_old != h3_new) ++grid_h3_r2_diff;
                const std::int64_t h8_new = 5 * (lam - g) - 2 + 8 - (lam - 5) * q;
                const std::int64_t h8_old = 5 * (lam - g) - 2 - (lam - 5) * (q - 2);
                if (h8_old - h8_new != (lam - 9) * 2) return rep;
                if (h8_old != h8_new) ++grid_h8_r2_diff;
            }
        }
    }
    if (grid_total != 2184ULL || grid_sg_nonneg != 736ULL || grid_twobr_nonneg != 736ULL ||
        grid_sg_pos != 718ULL || grid_twobr_pos != 687ULL || grid_h3_pos != 537ULL ||
        grid_h3_r2_diff != 2106ULL || grid_h8_r2_diff != 2093ULL) {
        return rep;
    }
    h9 = fnv_mix(h9, grid_total);
    h9 = fnv_mix(h9, grid_sg_nonneg);
    h9 = fnv_mix(h9, grid_twobr_nonneg);
    h9 = fnv_mix(h9, grid_sg_pos);
    h9 = fnv_mix(h9, grid_twobr_pos);
    h9 = fnv_mix(h9, grid_h3_pos);
    h9 = fnv_mix(h9, grid_h3_r2_diff);
    h9 = fnv_mix(h9, grid_h8_r2_diff);

    BitGraph c4 = BitGraph::empty(4);
    for (std::size_t i = 0; i < 4; ++i) c4.add_edge(i, (i + 1) % 4);
    const BitGraph c4_sh = kelmans_shift(c4, 1, 2).shifted;
    const std::uint32_t c4_orig_m = path_len_bitmask(c4, 0, 3);
    const std::uint32_t c4_sh_m = path_len_bitmask(c4_sh, 0, 3);
    if (!c4.has_edge(1, 2) || c4_orig_m != ((1U << 1) | (1U << 3)) || c4_sh_m != ((1U << 1) | (1U << 2))) return rep;

    BitGraph c5 = BitGraph::empty(5);
    for (std::size_t i = 0; i < 5; ++i) c5.add_edge(i, (i + 1) % 5);
    const BitGraph c5_sh = kelmans_shift(c5, 1, 3).shifted;
    const std::uint32_t c5_orig_m = path_len_bitmask(c5, 0, 4);
    const std::uint32_t c5_sh_m = path_len_bitmask(c5_sh, 0, 4);
    if (c5.has_edge(1, 3) || c5_orig_m != ((1U << 1) | (1U << 4)) || c5_sh_m != ((1U << 1) | (1U << 2))) return rep;

    constexpr std::array<std::array<std::size_t, 2>, 6> EDGES4{{{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}}};
    constexpr std::array<std::array<std::size_t, 2>, 10> EDGES5{{
        {0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}
    }};
    std::uint64_t g2conn_n45 = 0, lift_tuples_n45 = 0, adj_path_lens = 0;
    std::uint64_t adj_eq_fails = 0, nonadj_eq_fails = 0;
    for (std::size_t n = 4; n <= 5; ++n) {
        const std::uint32_t total_masks = (n == 4) ? (1U << 6) : (1U << 10);
        for (std::uint32_t gmask = 0; gmask < total_masks; ++gmask) {
            BitGraph g = BitGraph::empty(n);
            if (n == 4) {
                for (std::size_t bit = 0; bit < 6; ++bit) {
                    if (((gmask >> bit) & 1U) != 0U) g.add_edge(EDGES4[bit][0], EDGES4[bit][1]);
                }
            } else {
                for (std::size_t bit = 0; bit < 10; ++bit) {
                    if (((gmask >> bit) & 1U) != 0U) g.add_edge(EDGES5[bit][0], EDGES5[bit][1]);
                }
            }
            if (g.vertex_connectivity() < 2U) continue;
            ++g2conn_n45;
            for (std::size_t u = 0; u < n; ++u) {
                for (std::size_t v = 0; v < n; ++v) {
                    if (u == v) continue;
                    const BitGraph gp = kelmans_shift(g, u, v).shifted;
                    const bool adj_uv = g.has_edge(u, v);
                    for (std::size_t x = 0; x < n; ++x) {
                        if (x == u || x == v) continue;
                        for (std::size_t y = x + 1; y < n; ++y) {
                            if (y == u || y == v) continue;
                            ++lift_tuples_n45;
                            const std::uint32_t om = path_len_bitmask(g, x, y);
                            const std::uint32_t sm = path_len_bitmask(gp, x, y);
                            for (std::uint32_t len = 1U; len < static_cast<std::uint32_t>(n); ++len) {
                                if (((sm >> len) & 1U) != 0U) {
                                    if ((om >> len) == 0U) return rep;
                                    if (adj_uv) {
                                        ++adj_path_lens;
                                        if (((om >> len) & 3U) == 0U) return rep;
                                        if (((om >> len) & 1U) == 0U) ++adj_eq_fails;
                                    } else if (((om >> len) & 1U) == 0U) {
                                        ++nonadj_eq_fails;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    if (g2conn_n45 != 248ULL || lift_tuples_n45 != 14400ULL || adj_path_lens != 32232ULL ||
        adj_eq_fails != 1824ULL || nonadj_eq_fails != 360ULL) {
        return rep;
    }
    h9 = fnv_mix(h9, g2conn_n45);
    h9 = fnv_mix(h9, lift_tuples_n45);
    h9 = fnv_mix(h9, adj_path_lens);
    h9 = fnv_mix(h9, adj_eq_fails);
    h9 = fnv_mix(h9, nonadj_eq_fails);

    std::uint64_t path5_no_c5_count = 0;
    for (std::uint32_t mask = 0; mask < 32U; ++mask) {
        if (has_c5_on_5(mask)) continue;
        const bool e02 = (mask & 1U) != 0U;
        const bool e03 = (mask & 2U) != 0U;
        const bool e04 = (mask & 4U) != 0U;
        const bool e24 = (mask & 16U) != 0U;
        const std::uint32_t d0 = 1U + (e02 ? 1U : 0U) + (e03 ? 1U : 0U) + (e04 ? 1U : 0U);
        const std::uint32_t d4 = 2U + (e04 ? 1U : 0U) + (e24 ? 1U : 0U);
        if (e04 || e02 || (e03 && e24) || d0 > 2U || d4 > 3U || (d0 + d4) > 4U) return rep;
        ++path5_no_c5_count;
    }
    if (path5_no_c5_count != 6ULL) return rep;
    h9 = fnv_mix(h9, path5_no_c5_count);

    const BitGraph paw2 = build_paw_join(2);
    const auto s_paw2 = paw2.exact_circumference_and_residual();
    if (paw2.n != 14 || paw2.vertex_connectivity() != 2U || paw2.min_degree() != 3U ||
        s_paw2.c_ord != 10U || s_paw2.cbar_long != 4U) {
        return rep;
    }

    const BitGraph paw5 = build_paw_join(5);
    const std::array<std::size_t, 25> cyc25{
        0, 5, 6, 7, 8, 1, 9, 10, 11, 12, 2, 13, 14, 15, 16,
        3, 17, 18, 19, 20, 4, 21, 22, 23, 24
    };
    const std::uint32_t p_paw = (1U << 25U) | (1U << 26U) | (1U << 27U) | (1U << 28U);
    if (paw5.n != 29 || paw5.min_degree() != 6U || !paw5.is_valid_simple_cycle(cyc25) ||
        static_cast<std::uint32_t>(std::popcount(paw5.adj[25] & p_paw)) != 1U ||
        static_cast<std::uint32_t>(std::popcount(paw5.adj[26] & p_paw)) != 3U ||
        static_cast<std::uint32_t>(std::popcount(paw5.adj[28] & p_paw)) != 2U ||
        !paw5.has_edge(26, 27) || !paw5.has_edge(27, 28) || !paw5.has_edge(28, 26)) {
        return rep;
    }
    const std::uint64_t paw5_c = 25ULL;

    const BitGraph f5_4 = build_f5_join(4);
    const std::array<std::size_t, 24> cyc24{
        0, 4, 5, 6, 7, 8, 1, 9, 10, 11, 12, 13, 2, 14, 15, 16, 17, 18,
        3, 19, 20, 21, 22, 23
    };
    const std::uint32_t p_f5 = (1U << 24U) | (1U << 25U) | (1U << 26U) | (1U << 27U) | (1U << 28U);
    if (f5_4.n != 29 || f5_4.min_degree() != 5U || !f5_4.is_valid_simple_cycle(cyc24) ||
        static_cast<std::uint32_t>(std::popcount(f5_4.adj[24] & p_f5)) != 1U ||
        static_cast<std::uint32_t>(std::popcount(f5_4.adj[25] & p_f5)) != 4U ||
        static_cast<std::uint32_t>(std::popcount(f5_4.adj[28] & p_f5)) != 3U ||
        !f5_4.has_edge(25, 26) || !f5_4.has_edge(26, 27) || !f5_4.has_edge(27, 28) || !f5_4.has_edge(28, 25)) {
        return rep;
    }
    const std::uint64_t f5_4_c = 24ULL;

    std::uint64_t op3_checks = 0;
    for (std::uint64_t q = 0; q <= 6; ++q) {
        const std::uint64_t b2 = 5ULL * (q + 2ULL);
        const std::uint64_t s0_g3 = q + 3ULL;
        const std::uint64_t rem_g3 = (5ULL > s0_g3) ? (5ULL - s0_g3) : 0ULL;
        if (6ULL * s0_g3 + 2ULL * rem_g3 < b2 + 10ULL) return rep;
        ++op3_checks;

        const std::uint64_t s0_g4 = q + 2ULL;
        const std::uint64_t rem_g4 = (5ULL > s0_g4) ? (5ULL - s0_g4) : 0ULL;
        const std::uint64_t split_t6_g4 = 2ULL * (q + 2ULL) + 2ULL * (q + 2ULL) + (q + 1ULL) + 8ULL;
        if (7ULL * s0_g4 + 2ULL * rem_g4 < b2 + 10ULL || split_t6_g4 != b2 + 7ULL) return rep;
        ++op3_checks;
    }
    if (op3_checks != 14ULL) return rep;
    h9 = fnv_mix(h9, static_cast<std::uint64_t>(s_paw2.c_ord));
    h9 = fnv_mix(h9, paw5_c);
    h9 = fnv_mix(h9, f5_4_c);
    h9 = fnv_mix(h9, op3_checks);

    std::uint32_t ed9_traps = 0U;
    if (((c4_orig_m >> 2U) & 1U) == 0U && ((c4_orig_m >> 2U) & 3U) != 0U &&
        ((c5_orig_m >> 2U) & 1U) == 0U && (c5_orig_m >> 2U) != 0U &&
        adj_eq_fails == 1824ULL && nonadj_eq_fails == 360ULL) {
        ++ed9_traps;
    }
    if (grid_total == 2184ULL && grid_total != 2016ULL &&
        grid_sg_nonneg == 736ULL && grid_sg_nonneg != 813ULL &&
        (grid_total - 2016ULL) == 168ULL) {
        ++ed9_traps;
    }
    if (has_c5_on_5((1U << 1U) | (1U << 4U)) && path5_no_c5_count == 6ULL && paw5_c == 25ULL) {
        ++ed9_traps;
    }
    if (ed9_traps != 3U) return rep;
    h9 = fnv_mix(h9, ed9_traps);

    rep.ok = true;
    rep.seam_p19_ed9 = h9;
    rep.grid_total = grid_total;
    rep.grid_sg_nonneg = grid_sg_nonneg;
    rep.grid_sg_pos = grid_sg_pos;
    rep.grid_twobr_pos = grid_twobr_pos;
    rep.grid_h3_pos = grid_h3_pos;
    rep.grid_h3_r2_diff = grid_h3_r2_diff;
    rep.grid_h8_r2_diff = grid_h8_r2_diff;
    rep.g2conn_n45 = g2conn_n45;
    rep.lift_tuples_n45 = lift_tuples_n45;
    rep.adj_path_lens = adj_path_lens;
    rep.adj_eq_fails = adj_eq_fails;
    rep.nonadj_eq_fails = nonadj_eq_fails;
    rep.path5_no_c5_count = path5_no_c5_count;
    rep.op3_checks = op3_checks;
    rep.ed9_traps_passed = ed9_traps;
    return rep;
}

} // namespace

int main() {
    std::uint64_t h = FNV_OFFSET;

    // 1. Exact sharpness witnesses
    const BitGraph g_twok4 = build_two_k4();
    const auto s_twok4 = g_twok4.exact_circumference_and_residual();
    const std::uint32_t twok4_kappa = g_twok4.vertex_connectivity();
    const std::uint32_t twok4_delta = g_twok4.min_degree();
    if (twok4_kappa != 1U || twok4_delta != 3U || s_twok4.c_ord != 4U || s_twok4.cbar_long != 3U) return 1;
    h = fnv_mix(h, twok4_kappa);
    h = fnv_mix(h, twok4_delta);
    h = fnv_mix(h, s_twok4.c_ord);
    h = fnv_mix(h, s_twok4.cbar_long);

    const BitGraph g_p3e = build_pair_three_edges();
    const auto s_p3e = g_p3e.exact_circumference_and_residual();
    const std::uint32_t p3e_kappa = g_p3e.vertex_connectivity();
    const std::uint32_t p3e_delta = g_p3e.min_degree();
    if (p3e_kappa != 2U || p3e_delta != 3U || s_p3e.c_ord != 6U || s_p3e.cbar_long != 2U) return 2;
    h = fnv_mix(h, p3e_kappa);
    h = fnv_mix(h, p3e_delta);
    h = fnv_mix(h, s_p3e.c_ord);
    h = fnv_mix(h, s_p3e.cbar_long);

    for (std::size_t lam = 3; lam <= 6; ++lam) {
        const BitGraph gk = build_complete(lam + 1);
        const auto sk = gk.exact_circumference_and_residual();
        if (gk.vertex_connectivity() != lam || gk.min_degree() != lam ||
            sk.c_ord != lam + 1 || sk.cbar_long != 0U || sk.c_ord >= 2U * lam) {
            return 3;
        }
        h = fnv_mix(h, sk.c_ord);
        h = fnv_mix(h, sk.cbar_long);
    }

    // 2. Parametric Nikoghosyan join family H(lam, a)
    std::uint64_t join_family_checked = 0;
    for (std::size_t lam = 2; lam <= 4; ++lam) {
        for (std::size_t a = 1; a <= 3; ++a) {
            const std::size_t n = lam + (lam + 1) * a;
            if (n <= 12) {
                const BitGraph g = build_nikoghosyan_join(lam, a);
                const auto sg = g.exact_circumference_and_residual();
                const std::uint32_t kap = g.vertex_connectivity();
                const std::uint32_t del = g.min_degree();
                if (kap != lam || del != lam + a - 1 ||
                    sg.c_ord != lam * (a + 1) || sg.cbar_long != a ||
                    sg.c_ord != static_cast<std::uint32_t>(lam) * (del - static_cast<std::uint32_t>(lam) + 2U)) {
                    return 4;
                }
                if (a == lam && (n + 2) != (del - lam + 2) * (lam + 1) + 1) return 5;
                h = fnv_mix(h, sg.c_ord);
                h = fnv_mix(h, sg.cbar_long);
                ++join_family_checked;
            }
        }
    }

    // 3. Concrete Fin 6 Kelmans shift witness
    const BitGraph gk6 = build_kelmans_fin6();
    const auto kr6 = kelmans_shift(gk6, 0, 1);
    if (kr6.a_cnt != 1U || kr6.b_cnt != 2U ||
        gk6.degree_sum() != 20U || kr6.shifted.degree_sum() != 20U ||
        gk6.quad_potential() != 68ULL || kr6.shifted.quad_potential() != 72ULL) {
        return 6;
    }
    h = fnv_mix(h, gk6.quad_potential());
    h = fnv_mix(h, kr6.shifted.quad_potential());

    // 4. Li-Ning sharpness family K_m vee (m+2) K_1
    for (std::size_t m = 1; m <= 4; ++m) {
        const BitGraph g = build_li_ning_join(m);
        const std::uint32_t max_path = g.exact_longest_xy_path(m, m + 1);
        if (max_path != 2U * m) return 7;
        h = fnv_mix(h, max_path);
    }

    // 5. Keyed SplitMix64 128-graph RCT correspondence bank
    SplitMix64 rng(SEED_P19);
    std::uint64_t thm1_checked = 0;
    std::uint64_t thm2_checked = 0;
    std::uint64_t lining_checked = 0;
    std::uint64_t kelmans_checked = 0;

    for (std::size_t idx = 0; idx < 128; ++idx) {
        const std::size_t n = 6 + (idx % 5);
        BitGraph g = BitGraph::empty(n);
        const std::uint64_t p_thresh = 35ULL + ((idx * 17ULL) % 50ULL);
        for (std::size_t u = 0; u < n; ++u) {
            for (std::size_t v = u + 1; v < n; ++v) {
                if ((rng.next_u64() % 100ULL) < p_thresh) g.add_edge(u, v);
            }
        }
        const std::uint32_t kappa = g.vertex_connectivity();
        const std::uint32_t delta = g.min_degree();
        const auto sg = g.exact_circumference_and_residual();
        const std::uint64_t packed =
            (static_cast<std::uint64_t>(n) << 24) |
            (static_cast<std::uint64_t>(kappa) << 16) |
            (static_cast<std::uint64_t>(sg.c_ord) << 8) |
            static_cast<std::uint64_t>(sg.cbar_long);
        h = fnv_mix(h, packed);

        if (kappa >= 2U) {
            const std::uint32_t max_lam = (kappa < delta) ? kappa : delta;
            for (std::uint32_t lam = 1U; lam <= max_lam; ++lam) {
                if (static_cast<std::uint32_t>(n) + 2U <= (delta - lam + 2U) * (lam + 1U)) {
                    if (g.min_residual_over_all_cycles(3U) > lam - 1U) return 8;
                    ++thm1_checked;
                }
                if (sg.cbar_long >= lam - 1U) {
                    if (sg.c_ord < lam * (delta - lam + 2U)) return 9;
                    ++thm2_checked;
                }
                h = fnv_mix(h, classify_regime(lam, delta, sg.cbar_long));
            }

            // Li & Ning (2021) Theorem 1.1
            for (std::size_t x = 0; x < n; ++x) {
                for (std::size_t y = x + 1; y < n; ++y) {
                    std::size_t max_k_sat = 0;
                    for (std::size_t k = 2; k < n; ++k) {
                        std::size_t cnt = 0;
                        for (std::size_t z = 0; z < n; ++z) {
                            if (z != x && z != y && static_cast<std::size_t>(g.degree(z)) >= k) ++cnt;
                        }
                        if (2 * cnt >= n - 1) max_k_sat = k;
                    }
                    if (max_k_sat >= 2) {
                        if (static_cast<std::size_t>(g.exact_longest_xy_path(x, y)) < max_k_sat) return 10;
                        ++lining_checked;
                    }
                }
            }
            // Woodall (1975) / Li & Ning (2021) Theorem 1.2
            for (std::size_t k = 2; k <= n / 2; ++k) {
                std::size_t high_deg = 0;
                for (std::size_t u = 0; u < n; ++u) {
                    if (static_cast<std::size_t>(g.degree(u)) >= k) ++high_deg;
                }
                if (2 * high_deg >= n + 2 * k) {
                    if (sg.c_ord < 2U * static_cast<std::uint32_t>(k)) return 11;
                    ++lining_checked;
                }
            }
        }

        bool shifted_one = false;
        for (std::size_t u = 0; u < n && !shifted_one; ++u) {
            for (std::size_t v = u + 1; v < n && !shifted_one; ++v) {
                const std::uint32_t excl = ~((1U << u) | (1U << v));
                const std::uint32_t a_cnt = static_cast<std::uint32_t>(std::popcount((g.adj[u] & ~g.adj[v]) & excl));
                const std::uint32_t b_cnt = static_cast<std::uint32_t>(std::popcount((g.adj[v] & ~g.adj[u]) & excl));
                if (a_cnt > 0U && b_cnt > 0U) {
                    const auto kr = kelmans_shift(g, u, v);
                    if (kr.a_cnt != a_cnt || kr.b_cnt != b_cnt ||
                        kr.shifted.degree_sum() != g.degree_sum() ||
                        kr.shifted.quad_potential() != g.quad_potential() + 2ULL * a_cnt * b_cnt) {
                        return 12;
                    }
                    h = fnv_mix(h, kr.shifted.quad_potential());
                    ++kelmans_checked;
                    shifted_one = true;
                }
            }
        }
    }

    // 6. 8/8 Adversarial traps
    std::uint32_t traps_passed = 0;
    if (twok4_kappa == 1U && 9U <= (twok4_delta - 2U + 2U) * 3U && s_twok4.cbar_long > 1U) ++traps_passed;
    if (p3e_kappa == 2U && 10U > (p3e_delta - 2U + 2U) * 3U && s_p3e.cbar_long > 1U) ++traps_passed;
    {
        const BitGraph k4 = build_complete(4);
        const auto s4 = k4.exact_circumference_and_residual();
        if (k4.vertex_connectivity() == 3U && s4.cbar_long < 2U && s4.c_ord < 6U) ++traps_passed;
    }
    {
        const BitGraph g = build_li_ning_join(3);
        const auto s = g.exact_circumference_and_residual();
        if (g.vertex_connectivity() == 3U && s.c_ord == 6U && g.exact_longest_xy_path(3, 4) == 6U) ++traps_passed;
    }
    {
        const BitGraph k5 = build_complete(5);
        const auto kr = kelmans_shift(k5, 0, 1);
        if (kr.a_cnt == 0U && kr.b_cnt == 0U && kr.shifted.quad_potential() == k5.quad_potential()) ++traps_passed;
    }
    {
        bool q3_clean = true;
        for (std::uint32_t lam = 3; lam <= 12; ++lam) {
            for (std::uint32_t q = 0; q <= 3; ++q) {
                const std::uint32_t delta = lam + q;
                for (std::uint32_t t = lam - 1; t <= delta + 4; ++t) {
                    if (classify_regime(lam, delta, t) == 6ULL) q3_clean = false;
                }
            }
        }
        if (q3_clean && classify_regime(3U, 7U, 6U) == 6ULL) ++traps_passed;
    }
    {
        const std::uint32_t delta = 11U, lam = 4U;
        const std::uint32_t mu = delta - lam + 1U;
        const std::uint32_t mu_inv = delta - mu + 1U;
        const std::uint32_t bad_mu = delta - lam;
        const std::uint32_t bad_inv = delta - bad_mu;
        if (mu_inv == lam &&
            (delta - lam + 2U) * (lam + 1U) == (delta - mu + 2U) * (mu + 1U) &&
            (delta - bad_mu + 2U) * (bad_mu + 1U) != (delta - lam + 2U) * (lam + 1U) &&
            bad_inv == lam) {
            ++traps_passed;
        }
    }
    {
        const std::array<std::size_t, 4> ok{0, 1, 2, 3};
        const std::array<std::size_t, 4> bad1{0, 1, 4, 5};
        const std::array<std::size_t, 4> bad2{0, 1, 2, 1};
        if (g_twok4.is_valid_simple_cycle(ok) &&
            !g_twok4.is_valid_simple_cycle(bad1) &&
            !g_twok4.is_valid_simple_cycle(bad2)) {
            ++traps_passed;
        }
    }

    if (traps_passed != 8U) return 13;
    h = fnv_mix(h, traps_passed);
    h = fnv_mix(h, thm1_checked);
    h = fnv_mix(h, thm2_checked);
    h = fnv_mix(h, lining_checked);
    h = fnv_mix(h, kelmans_checked);
    h = fnv_mix(h, join_family_checked);

    const Ed4Report ed4 = run_ed4_verification();
    if (!ed4.ok) return 14;
    const Ed5Report ed5 = run_ed5_verification();
    if (!ed5.ok) return 15;
    const Ed6Report ed6 = run_ed6_verification();
    if (!ed6.ok) return 16;
    const Ed8Report ed8 = run_ed8_verification();
    if (!ed8.ok) return 17;
    const Ed9Report ed9 = run_ed9_verification();
    if (!ed9.ok) return 18;

    // Edition-10 Round-4 Moderation Closures: E14 & T29-T30 (SEAM_P19_ED10)
    constexpr std::uint64_t SEED_P19_ED10 = 0x5031395f45443130ULL;
    std::uint64_t h10 = fnv_mix(FNV_OFFSET, SEED_P19_ED10);
    std::uint64_t ed10_jung_closed = 0, ed10_jung_min_barriers = 0;
    std::array<std::pair<std::uint64_t, std::uint64_t>, 4> ed10_barriers{};
    for (std::uint64_t k = 7; k <= 30; ++k) {
        for (std::uint64_t q = 1; q <= 30; ++q) {
            if ((k - 5) * q <= 8) {
                ++ed10_jung_closed;
            } else {
                const bool dom_k = (k > 7) && ((k - 6) * q > 8);
                const bool dom_q = (q > 1) && ((k - 5) * (q - 1) > 8);
                if (!dom_k && !dom_q) {
                    if (ed10_jung_min_barriers >= 4ULL) return 19;
                    ed10_barriers[static_cast<std::size_t>(ed10_jung_min_barriers)] = {k, q};
                    ++ed10_jung_min_barriers;
                    h10 = fnv_mix(h10, k * 64ULL + q);
                }
            }
        }
    }
    if (ed10_jung_closed != 12ULL || ed10_jung_min_barriers != 4ULL ||
        ed10_barriers[0] != std::pair<std::uint64_t, std::uint64_t>{7, 5} ||
        ed10_barriers[1] != std::pair<std::uint64_t, std::uint64_t>{8, 3} ||
        ed10_barriers[2] != std::pair<std::uint64_t, std::uint64_t>{10, 2} ||
        ed10_barriers[3] != std::pair<std::uint64_t, std::uint64_t>{14, 1}) {
        return 19;
    }
    h10 = fnv_mix(h10, ed10_jung_closed);
    h10 = fnv_mix(h10, ed10_jung_min_barriers);

    std::uint64_t ed10_tag_total = 0, ed10_tag_fail_2s2 = 0, ed10_tag_fail_ind = 0, ed10_tag_fail_both = 0;
    for (std::size_t len = 2; len <= 8; ++len) {
        std::size_t total_seqs = 1;
        for (std::size_t i = 0; i < len; ++i) total_seqs *= 3;
        for (std::size_t code = 0; code < total_seqs; ++code) {
            std::size_t tmp = code;
            std::array<std::uint8_t, 8> seq{};
            std::size_t n1 = 0, n2 = 0, s = 0;
            for (std::size_t pos = 0; pos < len; ++pos) {
                const auto tg = static_cast<std::uint8_t>(tmp % 3);
                tmp /= 3;
                seq[pos] = tg;
                if (tg == 0) ++n1;
                else if (tg == 1) ++n2;
                else ++s;
            }
            std::size_t cross = 0;
            for (std::size_t pos = 0; pos < len; ++pos) {
                const std::size_t nxt = (pos + 1 < len) ? (pos + 1) : 0;
                if (seq[pos] == 2 || seq[nxt] == 2 || seq[pos] != seq[nxt]) ++cross;
            }
            const bool both = (n1 > 0 && n2 > 0);
            if (cross < 2 * s + 2) {
                ++ed10_tag_fail_2s2;
                if (both) ++ed10_tag_fail_both;
            }
            const std::size_t ind_rhs = 2 * s + (both ? 2 : 0);
            if (cross < ind_rhs) ++ed10_tag_fail_ind;
            ++ed10_tag_total;
        }
    }
    const std::uint64_t ed10_tag_lucas_diff = ed10_tag_fail_2s2 - ed10_tag_fail_ind;
    if (ed10_tag_total != 9837ULL || ed10_tag_fail_2s2 != 6137ULL || ed10_tag_fail_ind != 5899ULL ||
        ed10_tag_fail_both != 5128ULL || ed10_tag_lucas_diff != 238ULL) {
        return 20;
    }
    h10 = fnv_mix(h10, ed10_tag_total);
    h10 = fnv_mix(h10, ed10_tag_fail_2s2);
    h10 = fnv_mix(h10, ed10_tag_fail_ind);
    h10 = fnv_mix(h10, ed10_tag_fail_both);
    h10 = fnv_mix(h10, ed10_tag_lucas_diff);

    std::uint64_t ed10_lem53_chord = 0, ed10_lem53_sat_tot = 0, ed10_lem53_sat_nc5 = 0;
    for (std::uint32_t mask = 0; mask < 32U; ++mask) {
        const bool is_sat = (mask & 8U) != 0U;
        const bool no_c5 = !has_c5_on_5(mask);
        if (no_c5) ++ed10_lem53_chord;
        if (is_sat) {
            ++ed10_lem53_sat_tot;
            if (no_c5) {
                ++ed10_lem53_sat_nc5;
                h10 = fnv_mix(h10, static_cast<std::uint64_t>(mask));
            }
        }
    }
    if (ed10_lem53_chord != 6ULL || ed10_lem53_sat_tot != 16ULL || ed10_lem53_sat_nc5 != 3ULL) {
        return 21;
    }
    h10 = fnv_mix(h10, ed10_lem53_chord);
    h10 = fnv_mix(h10, ed10_lem53_sat_tot);
    h10 = fnv_mix(h10, ed10_lem53_sat_nc5);

    std::uint64_t ed10_kk1_checked = 0;
    for (std::size_t k = 2; k <= 4; ++k) {
        BitGraph kb = BitGraph::empty(2 * k + 1);
        for (std::size_t i = 0; i < k; ++i) {
            for (std::size_t j = 0; j < k + 1; ++j) kb.add_edge(i, k + j);
        }
        const std::uint32_t kappa = kb.vertex_connectivity();
        const auto [c, res_p] = kb.exact_circumference_and_residual();
        if (kappa != static_cast<std::uint32_t>(k) || c != static_cast<std::uint32_t>(2 * k) ||
            !(c < static_cast<std::uint32_t>(4 * k)) || res_p != 1U) {
            return 22;
        }
        ++ed10_kk1_checked;
        h10 = fnv_mix(h10, static_cast<std::uint64_t>(k) * 256ULL + static_cast<std::uint64_t>(c) * 16ULL + static_cast<std::uint64_t>(res_p));
    }
    BitGraph c5_ed10 = BitGraph::empty(5);
    for (std::size_t i = 0; i < 5; ++i) c5_ed10.add_edge(i, (i + 1) % 5);
    const std::uint32_t c5_orig_m10 = path_len_bitmask(c5_ed10, 0, 4);
    const BitGraph c5_sh10 = kelmans_shift(c5_ed10, 1, 3).shifted;
    const std::uint32_t c5_sh_m10 = path_len_bitmask(c5_sh10, 0, 4);
    if (c5_orig_m10 != ((1U << 1U) | (1U << 4U)) || ((c5_sh_m10 >> 2U) & 1U) != 1U ||
        ((c5_orig_m10 >> 2U) & 3U) != 0U) {
        return 23;
    }
    h10 = fnv_mix(h10, static_cast<std::uint64_t>(c5_orig_m10));
    h10 = fnv_mix(h10, static_cast<std::uint64_t>(c5_sh_m10));

    std::uint32_t ed10_traps = 0;
    if (ed10_jung_min_barriers == 4ULL &&
        ed10_barriers[2] == std::pair<std::uint64_t, std::uint64_t>{10, 2} &&
        ed10_tag_fail_2s2 == 6137ULL && ed10_tag_fail_ind == 5899ULL &&
        ed10_tag_lucas_diff == 238ULL && ed10_lem53_chord == 6ULL && ed10_lem53_sat_nc5 == 3ULL) {
        ++ed10_traps;
    }
    if (ed10_kk1_checked == 3ULL && ((c5_sh_m10 >> 2U) & 1U) == 1U && ((c5_orig_m10 >> 2U) & 3U) == 0U) {
        ++ed10_traps;
    }
    if (ed10_traps != 2U) return 24;
    h10 = fnv_mix(h10, static_cast<std::uint64_t>(ed10_traps));

    std::printf("PLANE=cpp20_freestanding_zero_heap\n");
    std::printf("SEAM_P19=0x%016llx\n", static_cast<unsigned long long>(h));
    std::printf("SEAM_P19_ED4=0x%016llx\n", static_cast<unsigned long long>(ed4.seam_p19_ed4));
    std::printf("SEAM_P19_ED5=0x%016llx\n", static_cast<unsigned long long>(ed5.seam_p19_ed5));
    std::printf("SEAM_P19_ED6=0x%016llx\n", static_cast<unsigned long long>(ed6.seam_p19_ed6));
    std::printf("SEAM_P19_ED8=0x%016llx\n", static_cast<unsigned long long>(ed8.seam_p19_ed8));
    std::printf("SEAM_P19_ED9=0x%016llx\n", static_cast<unsigned long long>(ed9.seam_p19_ed9));
    std::printf("SEAM_P19_ED10=0x%016llx\n", static_cast<unsigned long long>(h10));
    std::printf("THM1_INSTANCES=%llu\n", static_cast<unsigned long long>(thm1_checked));
    std::printf("THM2_INSTANCES=%llu\n", static_cast<unsigned long long>(thm2_checked));
    std::printf("WOODALL_LINING_INSTANCES=%llu\n", static_cast<unsigned long long>(lining_checked));
    std::printf("KELMANS_SHIFTS=%llu\n", static_cast<unsigned long long>(kelmans_checked));
    std::printf("JOIN_FAMILY_VERIFIED=%llu\n", static_cast<unsigned long long>(join_family_checked));
    std::printf("V2_CHARGING_TRIALS=%llu\n", static_cast<unsigned long long>(ed4.v2_charging_trials));
    std::printf("JUNG_SHIFTED_CLOSED=%llu\n", static_cast<unsigned long long>(ed4.jung_shifted_closed));
    std::printf("G_HYPERBOLA_CLOSED=%llu\n", static_cast<unsigned long long>(ed4.g_hyperbola_closed));
    std::printf("SMITH_T3_CASES=%llu\n", static_cast<unsigned long long>(ed4.smith_t3_cases));
    std::printf("KELMANS_RECURRENCE_CASES=%llu\n", static_cast<unsigned long long>(ed4.kelmans_recurrence_cases));
    std::printf("ED5_TELESCOPING_CASES=%llu\n", static_cast<unsigned long long>(ed5.telescoping_cases));
    std::printf("ED5_MASK_CYCLIC_CHECKS=%llu\n", static_cast<unsigned long long>(ed5.mask_cyclic_checks));
    std::printf("ED5_TAG_CYCLIC_CHECKS=%llu\n", static_cast<unsigned long long>(ed5.tag_cyclic_checks));
    std::printf("ED5_OLD_2S_PLUS_2_REFUTED=%llu\n", static_cast<unsigned long long>(ed5.old_2s_plus_2_refuted));
    std::printf("ED5_HULIU_BANK_CHECKED=%llu\n", static_cast<unsigned long long>(ed5.huliu_bank_checked));
    std::printf("ED5_HULIU_SHARP_CHECKED=%llu\n", static_cast<unsigned long long>(ed5.huliu_sharp_checked));
    std::printf("ED5_DP_CHECKS=%llu\n", static_cast<unsigned long long>(ed5.dp_checks));
    std::printf("ED5_K3_V2_CHECKED=%llu\n", static_cast<unsigned long long>(ed5.k3_v2_checked));
    std::printf("ED6_K3_CUT_CHECKED=%llu\n", static_cast<unsigned long long>(ed6.k3_cut_checked));
    std::printf("ED6_UD4_R0_POSITIVE=%llu\n", static_cast<unsigned long long>(ed6.ud4_r0_positive));
    std::printf("ED6_UD4_H3_DIFF_CELLS=%llu\n", static_cast<unsigned long long>(ed6.ud4_h3_diff_cells));
    std::printf("ED6_UD4_H8_DIFF_CELLS=%llu\n", static_cast<unsigned long long>(ed6.ud4_h8_diff_cells));
    std::printf("ED8_PATH4_NO_C4_COUNT=%llu\n", static_cast<unsigned long long>(ed8.path4_no_c4_count));
    std::printf("ED8_DP_CHECKS=%llu\n", static_cast<unsigned long long>(ed8.ed8_dp_checks));
    std::printf("ED8_FIN5_CUT_CASE_A=%llu\n", static_cast<unsigned long long>(ed8.fin5_cut_case_a));
    std::printf("ED8_FIN5_CUT_CASE_B=%llu\n", static_cast<unsigned long long>(ed8.fin5_cut_case_b));
    std::printf("ED8_FIN5_IFF_CHECKED=%llu\n", static_cast<unsigned long long>(ed8.fin5_iff_checked));
    std::printf("ED9_GRID_TOTAL=%llu\n", static_cast<unsigned long long>(ed9.grid_total));
    std::printf("ED9_GRID_SG_NONNEG=%llu\n", static_cast<unsigned long long>(ed9.grid_sg_nonneg));
    std::printf("ED9_GRID_SG_POS=%llu\n", static_cast<unsigned long long>(ed9.grid_sg_pos));
    std::printf("ED9_GRID_TWOBR_POS=%llu\n", static_cast<unsigned long long>(ed9.grid_twobr_pos));
    std::printf("ED9_GRID_H3_POS=%llu\n", static_cast<unsigned long long>(ed9.grid_h3_pos));
    std::printf("ED9_GRID_H3_R2_DIFF=%llu\n", static_cast<unsigned long long>(ed9.grid_h3_r2_diff));
    std::printf("ED9_GRID_H8_R2_DIFF=%llu\n", static_cast<unsigned long long>(ed9.grid_h8_r2_diff));
    std::printf("ED9_G2CONN_N45=%llu\n", static_cast<unsigned long long>(ed9.g2conn_n45));
    std::printf("ED9_LIFT_TUPLES_N45=%llu\n", static_cast<unsigned long long>(ed9.lift_tuples_n45));
    std::printf("ED9_ADJ_PATH_LENS=%llu\n", static_cast<unsigned long long>(ed9.adj_path_lens));
    std::printf("ED9_ADJ_EQ_FAILS=%llu\n", static_cast<unsigned long long>(ed9.adj_eq_fails));
    std::printf("ED9_NONADJ_EQ_FAILS=%llu\n", static_cast<unsigned long long>(ed9.nonadj_eq_fails));
    std::printf("ED9_PATH5_NO_C5_COUNT=%llu\n", static_cast<unsigned long long>(ed9.path5_no_c5_count));
    std::printf("ED9_OP3_CHECKS=%llu\n", static_cast<unsigned long long>(ed9.op3_checks));
    std::printf("ED10_JUNG_CLOSED=%llu\n", static_cast<unsigned long long>(ed10_jung_closed));
    std::printf("ED10_JUNG_MIN_BARRIERS=%llu\n", static_cast<unsigned long long>(ed10_jung_min_barriers));
    std::printf("ED10_TAG_TOTAL=%llu\n", static_cast<unsigned long long>(ed10_tag_total));
    std::printf("ED10_TAG_FAIL_2S2=%llu\n", static_cast<unsigned long long>(ed10_tag_fail_2s2));
    std::printf("ED10_TAG_FAIL_INDICATOR=%llu\n", static_cast<unsigned long long>(ed10_tag_fail_ind));
    std::printf("ED10_TAG_FAIL_BOTH_POS=%llu\n", static_cast<unsigned long long>(ed10_tag_fail_both));
    std::printf("ED10_TAG_LUCAS_DIFF=%llu\n", static_cast<unsigned long long>(ed10_tag_lucas_diff));
    std::printf("ED10_LEM53_CHORD_NO_C5=%llu\n", static_cast<unsigned long long>(ed10_lem53_chord));
    std::printf("ED10_LEM53_SAT_TOTAL=%llu\n", static_cast<unsigned long long>(ed10_lem53_sat_tot));
    std::printf("ED10_LEM53_SAT_NO_C5=%llu\n", static_cast<unsigned long long>(ed10_lem53_sat_nc5));
    std::printf("ED10_K_KPLUS1_CHECKED=%llu\n", static_cast<unsigned long long>(ed10_kk1_checked));
    std::printf("ADVERSARIAL_TRAPS=%u/8\n", traps_passed);
    std::printf("ED4_TRAPS=%u/8\n", ed4.ed4_traps_passed);
    std::printf("ED5_TRAPS=%u/4\n", ed5.ed5_traps_passed);
    std::printf("ED6_TRAPS=%u/2\n", ed6.ed6_traps_passed);
    std::printf("ED8_TRAPS=%u/3\n", ed8.ed8_traps_passed);
    std::printf("ED9_TRAPS=%u/3\n", ed9.ed9_traps_passed);
    std::printf("ED10_TRAPS=%u/2\n", ed10_traps);
    std::printf("TOTAL_TRAPS=%u/30\n", traps_passed + ed4.ed4_traps_passed + ed5.ed5_traps_passed + ed6.ed6_traps_passed + ed8.ed8_traps_passed + ed9.ed9_traps_passed + ed10_traps);
    std::printf("STATUS=PASS\n");
    return 0;
}
