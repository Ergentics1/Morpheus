// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

#include <array>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>

namespace {

constexpr std::uint64_t SEED_P21 = 0x5032315f53504543ULL;
constexpr std::uint64_t FNV_OFFSET = 0xcbf29ce484222325ULL;
constexpr std::uint64_t FNV_PRIME = 0x0100000001b3ULL;
constexpr std::size_t MAX_N = 20;

__extension__ using u128 = unsigned __int128;
__extension__ using i128 = __int128;

constexpr std::uint64_t rotl64(std::uint64_t x, unsigned r) {
  return (r == 0U) ? x : ((x << r) | (x >> (64U - r)));
}

struct SplitMix64 {
  std::uint64_t state;
  explicit SplitMix64(std::uint64_t s) : state(s) {}
  std::uint64_t next_u64() {
    state += 0x9e3779b97f4a7c15ULL;
    std::uint64_t z = state;
    z = (z ^ (z >> 30U)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27U)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31U);
  }
  std::int64_t next_range(std::int64_t lo, std::int64_t hi) {
    const std::uint64_t span = static_cast<std::uint64_t>(hi - lo + 1);
    return lo + static_cast<std::int64_t>(next_u64() % span);
  }
};

struct SeamAccumulator {
  std::uint64_t xor_digest = 0ULL;
  std::uint64_t fnv_digest = FNV_OFFSET;
  std::uint64_t count = 0ULL;

  void mix(std::uint64_t tag, std::uint64_t val) {
    std::uint64_t z = tag ^ rotl64(val, 17U) ^ (count * 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30U)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27U)) * 0x94d049bb133111ebULL;
    z ^= (z >> 31U);
    xor_digest ^= z;
    for (unsigned i = 0U; i < 8U; ++i) {
      const std::uint8_t b = static_cast<std::uint8_t>((z >> (8U * i)) & 0xffULL);
      fnv_digest ^= static_cast<std::uint64_t>(b);
      fnv_digest *= FNV_PRIME;
    }
    count += 1ULL;
  }
};

u128 abs_diff_u128(std::int64_t a, std::int64_t b) {
  const i128 diff = static_cast<i128>(a) - static_cast<i128>(b);
  return (diff < 0) ? static_cast<u128>(-diff) : static_cast<u128>(diff);
}

bool in_gersgorin(std::int64_t z, std::size_t n,
                  const std::array<std::int64_t, 4>& diag,
                  const std::array<u128, 4>& radii) {
  for (std::size_t i = 0; i < n; ++i) {
    if (abs_diff_u128(z, diag[i]) <= radii[i]) {
      return true;
    }
  }
  return false;
}

bool in_brauer(std::int64_t z, std::size_t n,
               const std::array<std::int64_t, 4>& diag,
               const std::array<u128, 4>& radii) {
  for (std::size_t i = 0; i < n; ++i) {
    const u128 di = abs_diff_u128(z, diag[i]);
    for (std::size_t j = i + 1; j < n; ++j) {
      const u128 dj = abs_diff_u128(z, diag[j]);
      if (di * dj <= radii[i] * radii[j]) {
        return true;
      }
    }
  }
  return false;
}

bool in_brualdi(std::int64_t z, std::size_t n,
                const std::array<std::array<std::int64_t, 4>, 4>& mat,
                const std::array<std::int64_t, 4>& diag,
                const std::array<u128, 4>& radii) {
  for (std::size_t i = 0; i < n; ++i) {
    for (std::size_t j = i + 1; j < n; ++j) {
      if (mat[i][j] != 0 && mat[j][i] != 0) {
        if (abs_diff_u128(z, diag[i]) * abs_diff_u128(z, diag[j]) <= radii[i] * radii[j]) {
          return true;
        }
      }
    }
  }
  for (std::size_t i = 0; i < n; ++i) {
    for (std::size_t j = i + 1; j < n; ++j) {
      if (mat[i][j] == 0) {
        continue;
      }
      for (std::size_t k = i + 1; k < n; ++k) {
        if (k == j || mat[j][k] == 0 || mat[k][i] == 0) {
          continue;
        }
        const u128 lhs = abs_diff_u128(z, diag[i]) * abs_diff_u128(z, diag[j]) * abs_diff_u128(z, diag[k]);
        if (lhs <= radii[i] * radii[j] * radii[k]) {
          return true;
        }
      }
    }
  }
  if (n == 4) {
    constexpr std::array<std::array<std::size_t, 3>, 6> perms = {{
        {1, 2, 3}, {1, 3, 2}, {2, 1, 3}, {2, 3, 1}, {3, 1, 2}, {3, 2, 1},
    }};
    for (const auto& p : perms) {
      if (mat[0][p[0]] != 0 && mat[p[0]][p[1]] != 0 && mat[p[1]][p[2]] != 0 && mat[p[2]][0] != 0) {
        const u128 lhs = abs_diff_u128(z, diag[0]) * abs_diff_u128(z, diag[p[0]]) *
                         abs_diff_u128(z, diag[p[1]]) * abs_diff_u128(z, diag[p[2]]);
        if (lhs <= radii[0] * radii[p[0]] * radii[p[1]] * radii[p[2]]) {
          return true;
        }
      }
    }
  }
  return false;
}

std::array<i128, 4> charpoly_3x3(const std::array<std::array<i128, 3>, 3>& m) {
  const i128 tr = m[0][0] + m[1][1] + m[2][2];
  const i128 m01 = m[0][0] * m[1][1] - m[0][1] * m[1][0];
  const i128 m02 = m[0][0] * m[2][2] - m[0][2] * m[2][0];
  const i128 m12 = m[1][1] * m[2][2] - m[1][2] * m[2][1];
  const i128 det = m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) -
                   m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) +
                   m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
  return {-det, m01 + m02 + m12, -tr, 1};
}

i128 cubic_discriminant(const std::array<i128, 4>& c) {
  const i128 a = c[3];
  const i128 b = c[2];
  const i128 p = c[1];
  const i128 q = c[0];
  return 18 * a * b * p * q - 4 * b * b * b * q + b * b * p * p - 4 * a * p * p * p -
         27 * a * a * q * q;
}

u128 tree_walk_count(std::size_t d, std::size_t steps) {
  std::array<u128, 16> cur{};
  std::array<u128, 16> nxt{};
  cur[0] = 1;
  for (std::size_t t = 0; t < steps; ++t) {
    nxt.fill(0);
    for (std::size_t h = 0; h <= steps; ++h) {
      const u128 down = (h == 0) ? static_cast<u128>(0)
                        : (h == 1) ? static_cast<u128>(d) * cur[0]
                                   : static_cast<u128>(d - 1) * cur[h - 1];
      const u128 up = (h + 1 <= steps) ? cur[h + 1] : static_cast<u128>(0);
      nxt[h] = down + up;
    }
    cur = nxt;
  }
  return cur[0];
}

struct FixedGraph {
  std::size_t n = 0;
  std::size_t d = 0;
  std::array<std::array<u128, MAX_N>, MAX_N> adj{};
};

std::array<u128, MAX_N> diag_pow_trace(const FixedGraph& g, std::size_t steps) {
  std::array<std::array<u128, MAX_N>, MAX_N> cur{};
  std::array<std::array<u128, MAX_N>, MAX_N> nxt{};
  for (std::size_t i = 0; i < g.n; ++i) {
    cur[i][i] = 1;
  }
  for (std::size_t s = 0; s < steps; ++s) {
    for (std::size_t i = 0; i < g.n; ++i) {
      nxt[i].fill(0);
    }
    for (std::size_t i = 0; i < g.n; ++i) {
      for (std::size_t k = 0; k < g.n; ++k) {
        const u128 cik = cur[i][k];
        if (cik == 0) {
          continue;
        }
        for (std::size_t j = 0; j < g.n; ++j) {
          nxt[i][j] += cik * g.adj[k][j];
        }
      }
    }
    cur = nxt;
  }
  std::array<u128, MAX_N> out{};
  for (std::size_t i = 0; i < g.n; ++i) {
    out[i] = cur[i][i];
  }
  return out;
}

FixedGraph make_circulant(std::size_t n, std::size_t d, std::size_t g1, std::size_t g2) {
  FixedGraph g{};
  g.n = n;
  g.d = d;
  for (std::size_t i = 0; i < n; ++i) {
    g.adj[i][(i + g1) % n] = 1;
    g.adj[i][(i + n - (g1 % n)) % n] = 1;
    g.adj[i][(i + g2) % n] = 1;
    g.adj[i][(i + n - (g2 % n)) % n] = 1;
  }
  return g;
}

FixedGraph make_k_dd(std::size_t d) {
  FixedGraph g{};
  g.n = 2 * d;
  g.d = d;
  for (std::size_t i = 0; i < d; ++i) {
    for (std::size_t j = 0; j < d; ++j) {
      g.adj[i][d + j] = 1;
      g.adj[d + j][i] = 1;
    }
  }
  return g;
}

FixedGraph make_q3() {
  FixedGraph g{};
  g.n = 8;
  g.d = 3;
  for (std::size_t i = 0; i < 8; ++i) {
    for (std::size_t b = 0; b < 3; ++b) {
      g.adj[i][i ^ (static_cast<std::size_t>(1) << b)] = 1;
    }
  }
  return g;
}

FixedGraph make_petersen() {
  FixedGraph g{};
  g.n = 10;
  g.d = 3;
  constexpr std::array<std::array<std::size_t, 2>, 15> edges = {{
      {0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0},
      {5, 7}, {7, 9}, {9, 6}, {6, 8}, {8, 5},
      {0, 5}, {1, 6}, {2, 7}, {3, 8}, {4, 9},
  }};
  for (const auto& e : edges) {
    g.adj[e[0]][e[1]] = 1;
    g.adj[e[1]][e[0]] = 1;
  }
  return g;
}

FixedGraph make_gen_petersen(std::size_t m, std::size_t k) {
  FixedGraph g{};
  g.n = 2 * m;
  g.d = 3;
  for (std::size_t i = 0; i < m; ++i) {
    const std::size_t j = (i + 1) % m;
    g.adj[i][j] = 1;
    g.adj[j][i] = 1;
    g.adj[i][m + i] = 1;
    g.adj[m + i][i] = 1;
    const std::size_t inner = m + ((i + k) % m);
    g.adj[m + i][inner] = 1;
    g.adj[inner][m + i] = 1;
  }
  return g;
}

bool verify_cfenv_ramanujan_brackets() {
  // Outward IEEE-754 interval brackets for 2*sqrt(d - 1), d = 3..10
  bool ok = true;
  for (int d = 3; d <= 10; ++d) {
    const volatile double dm1_v = static_cast<double>(d - 1);
    std::fesetround(FE_DOWNWARD);
    const volatile double lo_v = 2.0 * std::sqrt(static_cast<double>(dm1_v));
    const double lo = lo_v;
    const double lo_sq = lo * lo;
    std::fesetround(FE_UPWARD);
    const volatile double hi_v = 2.0 * std::sqrt(static_cast<double>(dm1_v));
    const double hi = hi_v;
    const double hi_sq = hi * hi;
    std::fesetround(FE_TONEAREST);
    const double exact_sq = 4.0 * static_cast<double>(d - 1);
    if (!(lo <= hi && lo_sq <= exact_sq && exact_sq <= hi_sq && (hi - lo) < 1e-14)) {
      ok = false;
    }
  }
  return ok;
}

}  // namespace

int main() {
  SplitMix64 rng(SEED_P21);
  SeamAccumulator seam;

  std::uint64_t bank_a_strict_bk = 0ULL;
  std::uint64_t bank_a_strict_kg = 0ULL;
  std::uint64_t bank_a_violations = 0ULL;
  for (std::uint64_t idx = 0ULL; idx < 64ULL; ++idx) {
    const std::size_t n = (idx < 32ULL) ? 3U : 4U;
    std::array<std::array<std::int64_t, 4>, 4> mat{};
    for (std::size_t i = 0; i < n; ++i) {
      mat[i][i] = rng.next_range(-4, 4);
      const std::size_t nxt = (i + 1) % n;
      mat[i][nxt] = rng.next_range(1, 2);
      for (std::size_t j = 0; j < n; ++j) {
        if (j != i && j != nxt) {
          const std::int64_t draw = rng.next_range(0, 3);
          mat[i][j] = (draw == 0) ? 1 : 0;
        }
      }
    }
    std::array<std::int64_t, 4> diag{};
    std::array<u128, 4> radii{};
    for (std::size_t i = 0; i < n; ++i) {
      diag[i] = mat[i][i];
      u128 r = 0;
      for (std::size_t j = 0; j < n; ++j) {
        if (j != i) {
          r += abs_diff_u128(mat[i][j], 0);
        }
      }
      radii[i] = r;
    }
    std::uint64_t mask_b = 0ULL;
    std::uint64_t mask_k = 0ULL;
    std::uint64_t mask_g = 0ULL;
    for (unsigned bit = 0U; bit <= 16U; ++bit) {
      const std::int64_t z = static_cast<std::int64_t>(bit) - 8;
      const bool b = in_brualdi(z, n, mat, diag, radii);
      const bool k = in_brauer(z, n, diag, radii);
      const bool g = in_gersgorin(z, n, diag, radii);
      if ((b && !k) || (k && !g)) {
        bank_a_violations += 1ULL;
      }
      if (b) {
        mask_b |= (1ULL << bit);
      }
      if (k) {
        mask_k |= (1ULL << bit);
      }
      if (g) {
        mask_g |= (1ULL << bit);
      }
    }
    if (mask_b != mask_k) {
      bank_a_strict_bk += 1ULL;
    }
    if (mask_k != mask_g) {
      bank_a_strict_kg += 1ULL;
    }
    seam.mix(0xA100ULL + idx, (mask_b << 34U) ^ (mask_k << 17U) ^ mask_g);
  }
  if (bank_a_violations != 0ULL) {
    return 1;
  }

  std::uint64_t bank_b_violations = 0ULL;
  for (std::uint64_t idx = 0ULL; idx < 32ULL; ++idx) {
    const i128 d0 = static_cast<i128>(rng.next_range(-3, 0));
    const i128 d1 = d0 + static_cast<i128>(rng.next_range(1, 3));
    const i128 d2 = d1 + static_cast<i128>(rng.next_range(1, 3));
    const i128 p1 = static_cast<i128>(rng.next_range(1, 3));
    const i128 q1 = 4;
    const i128 p2 = static_cast<i128>(rng.next_range(1, 3));
    const i128 q2 = 4;
    std::array<std::array<std::array<i128, 3>, 2>, 2> vecs{};
    for (std::size_t r = 0; r < 2; ++r) {
      for (std::size_t ch = 0; ch < 2; ++ch) {
        for (std::size_t c = 0; c < 3; ++c) {
          vecs[r][ch][c] = static_cast<i128>(rng.next_range(-2, 2));
        }
      }
    }
    std::array<i128, 4> exp_poly{};
    for (std::size_t b1 = 0; b1 < 2; ++b1) {
      const i128 w1 = (b1 == 0) ? p1 : (q1 - p1);
      for (std::size_t b2 = 0; b2 < 2; ++b2) {
        const i128 w2 = (b2 == 0) ? p2 : (q2 - p2);
        const i128 w = w1 * w2;
        std::array<std::array<i128, 3>, 3> m{};
        m[0][0] = d0;
        m[1][1] = d1;
        m[2][2] = d2;
        for (std::size_t i = 0; i < 3; ++i) {
          for (std::size_t j = 0; j < 3; ++j) {
            m[i][j] += vecs[0][b1][i] * vecs[0][b1][j] + vecs[1][b2][i] * vecs[1][b2][j];
          }
        }
        const auto cp = charpoly_3x3(m);
        for (std::size_t k = 0; k < 4; ++k) {
          exp_poly[k] += w * cp[k];
        }
      }
    }
    const i128 disc = cubic_discriminant(exp_poly);
    if (disc < 0) {
      bank_b_violations += 1ULL;
    }
    const std::uint64_t hval = static_cast<std::uint64_t>(exp_poly[0]) ^
                               rotl64(static_cast<std::uint64_t>(exp_poly[1]), 11U) ^
                               rotl64(static_cast<std::uint64_t>(exp_poly[2]), 23U) ^
                               rotl64(static_cast<std::uint64_t>(disc), 37U);
    seam.mix(0xB200ULL + idx, hval);
  }
  if (bank_b_violations != 0ULL) {
    return 2;
  }

  std::array<FixedGraph, 32> graphs{};
  graphs[0] = make_circulant(4, 3, 1, 2);
  graphs[1] = make_k_dd(3);
  graphs[2] = make_q3();
  graphs[3] = make_petersen();
  graphs[4] = make_gen_petersen(3, 1);
  graphs[5] = make_gen_petersen(4, 1);
  graphs[6] = make_gen_petersen(5, 1);
  graphs[7] = make_gen_petersen(6, 1);
  graphs[8] = make_gen_petersen(6, 2);
  graphs[9] = make_gen_petersen(7, 2);
  graphs[10] = make_gen_petersen(7, 3);
  graphs[11] = make_gen_petersen(8, 3);
  graphs[12] = make_circulant(6, 3, 1, 3);
  graphs[13] = make_circulant(8, 3, 1, 4);
  graphs[14] = make_circulant(10, 3, 1, 5);
  graphs[15] = make_circulant(12, 3, 1, 6);
  graphs[16] = make_circulant(5, 4, 1, 2);
  graphs[17] = make_k_dd(4);
  for (std::size_t n = 6; n <= 19; ++n) {
    const std::size_t g2 = (n % 2 == 0 && n > 6) ? 3U : 2U;
    const std::size_t g2_adj = (2 * g2 == n) ? 2U : g2;
    graphs[18 + (n - 6)] = make_circulant(n, 4, 1, g2_adj);
  }

  std::uint64_t bank_c_violations = 0ULL;
  for (std::size_t idx = 0; idx < 32; ++idx) {
    const auto& g = graphs[idx];
    for (std::size_t i = 0; i < g.n; ++i) {
      if (g.adj[i][i] != 0) {
        return 3;
      }
      u128 deg = 0;
      for (std::size_t j = 0; j < g.n; ++j) {
        deg += g.adj[i][j];
      }
      if (deg != static_cast<u128>(g.d)) {
        return 4;
      }
    }
    std::uint64_t sig = 0ULL;
    for (std::size_t steps = 0; steps <= 6; ++steps) {
      const u128 td = tree_walk_count(g.d, steps);
      const auto diag_w = diag_pow_trace(g, steps);
      for (std::size_t i = 0; i < g.n; ++i) {
        if (diag_w[i] < td) {
          bank_c_violations += 1ULL;
        }
      }
      sig ^= rotl64(static_cast<std::uint64_t>(diag_w[0]), static_cast<unsigned>(steps * 7U)) ^
             static_cast<std::uint64_t>(td);
    }
    seam.mix(0xC300ULL + static_cast<std::uint64_t>(idx), sig);
  }
  if (bank_c_violations != 0ULL) {
    return 5;
  }

  std::uint64_t traps_caught = 0ULL;
  const std::array<std::int64_t, 4> m1_diag = {0, 4, 0, 0};
  const std::array<u128, 4> m1_rad = {1, 2, 1, 0};
  if (in_gersgorin(5, 3, m1_diag, m1_rad) && !in_brauer(5, 3, m1_diag, m1_rad)) {
    traps_caught += 1ULL;
  }
  const std::array<std::array<std::int64_t, 4>, 4> a2 = {{
      {0, 1, 0, 0}, {0, 0, 1, 0}, {1, 0, 4, 0}, {0, 0, 0, 0},
  }};
  const std::array<std::int64_t, 4> a2_diag = {0, 0, 4, 0};
  const std::array<u128, 4> a2_rad = {1, 1, 1, 0};
  if (in_brauer(1, 3, a2_diag, a2_rad) && !in_brualdi(1, 3, a2, a2_diag, a2_rad)) {
    traps_caught += 1ULL;
  }
  const std::array<std::array<std::int64_t, 4>, 4> a3 = {{
      {5, 0, 0, 0}, {0, 0, 1, 0}, {0, 1, 0, 0}, {0, 0, 0, 0},
  }};
  const std::array<std::int64_t, 4> a3_diag = {5, 0, 0, 0};
  const std::array<u128, 4> a3_rad = {0, 1, 1, 0};
  if (!in_brualdi(5, 3, a3, a3_diag, a3_rad)) {
    traps_caught += 1ULL;
  }
  if (((-2) * (-2) - 4 * 1 * 2) < 0) {
    traps_caught += 1ULL;
  }
  if (diag_pow_trace(graphs[0], 4)[0] > tree_walk_count(3, 4)) {
    traps_caught += 1ULL;
  }
  if (diag_pow_trace(graphs[3], 5)[0] > tree_walk_count(3, 5)) {
    traps_caught += 1ULL;
  }
  if (diag_pow_trace(graphs[2], 5)[0] == 0 && tree_walk_count(3, 5) == 0) {
    traps_caught += 1ULL;
  }
  if (static_cast<u128>(30) * tree_walk_count(3, 6) >
      static_cast<u128>(729) + static_cast<u128>(29) * static_cast<u128>(64)) {
    traps_caught += 1ULL;
  }
  if (traps_caught != 8ULL || !verify_cfenv_ramanujan_brackets()) {
    return 6;
  }
  seam.mix(0xDEAD0021ULL, (traps_caught << 32U) ^ (bank_a_strict_bk << 16U) ^ bank_a_strict_kg);

  std::printf(
      "[PASS] Paper #21 Freestanding C++20 Oracle: bankA=64 (strict_BK=%llu strict_KG=%llu viol=0), "
      "bankB=32/32 real-rooted, bankC=32/32 Serre-OK, cfenv=8/8, traps=%llu/8, "
      "SEAM_P21 xor=0x%016llx fnv=0x%016llx\n",
      static_cast<unsigned long long>(bank_a_strict_bk),
      static_cast<unsigned long long>(bank_a_strict_kg),
      static_cast<unsigned long long>(traps_caught),
      static_cast<unsigned long long>(seam.xor_digest),
      static_cast<unsigned long long>(seam.fnv_digest));
  return 0;
}
