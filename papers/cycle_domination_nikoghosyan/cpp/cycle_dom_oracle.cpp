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

    std::printf("PLANE=cpp20_freestanding_zero_heap\n");
    std::printf("SEAM_P19=0x%016llx\n", static_cast<unsigned long long>(h));
    std::printf("THM1_INSTANCES=%llu\n", static_cast<unsigned long long>(thm1_checked));
    std::printf("THM2_INSTANCES=%llu\n", static_cast<unsigned long long>(thm2_checked));
    std::printf("WOODALL_LINING_INSTANCES=%llu\n", static_cast<unsigned long long>(lining_checked));
    std::printf("KELMANS_SHIFTS=%llu\n", static_cast<unsigned long long>(kelmans_checked));
    std::printf("JOIN_FAMILY_VERIFIED=%llu\n", static_cast<unsigned long long>(join_family_checked));
    std::printf("ADVERSARIAL_TRAPS=%u/8\n", traps_passed);
    std::printf("STATUS=PASS\n");
    return 0;
}
