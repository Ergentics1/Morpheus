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
constexpr std::uint64_t SEED_P21_ED2 = 0x5032315f45443232ULL;
constexpr std::uint64_t SEED_OP1_RLIFT = 0x5032315f4f503131ULL;
constexpr std::uint64_t SEED_OP4_REG = 0x5032315f4f503434ULL;
constexpr std::uint64_t FNV_OFFSET = 0xcbf29ce484222325ULL;
constexpr std::uint64_t FNV_PRIME = 0x0100000001b3ULL;
constexpr std::size_t MAX_N = 20;
constexpr std::size_t MAX_ED2 = 52;

__extension__ using u128 = unsigned __int128;
__extension__ using i128 = __int128;

constexpr std::uint64_t rotl64(std::uint64_t x, unsigned r) {
  const unsigned s = r & 63U;
  return (s == 0U) ? x : ((x << s) | (x >> (64U - s)));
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

struct C64 {
  double re;
  double im;
  C64 add(C64 o) const { return {re + o.re, im + o.im}; }
  C64 sub(C64 o) const { return {re - o.re, im - o.im}; }
  C64 mul(C64 o) const { return {re * o.re - im * o.im, re * o.im + im * o.re}; }
  C64 div(C64 o) const {
    const double d = o.re * o.re + o.im * o.im;
    return {(re * o.re + im * o.im) / d, (im * o.re - re * o.im) / d};
  }
  double norm() const { return std::hypot(re, im); }
  C64 csqrt() const {
    const double r = norm();
    if (re >= 0.0) {
      const double x = std::sqrt(0.5 * (r + re));
      const double y = (x == 0.0) ? 0.0 : im / (2.0 * x);
      return {x, y};
    }
    const double y_abs = std::sqrt(0.5 * (r - re));
    const double y = (im < 0.0) ? -y_abs : y_abs;
    const double x = (y == 0.0) ? 0.0 : im / (2.0 * y);
    return {x, y};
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

// --- Edition 2 Zero-Heap Freestanding Graph & Spectral Engine ---

struct SmallGraph {
  std::size_t n = 0;
  std::array<std::array<std::uint8_t, MAX_ED2>, MAX_ED2> adj{};
  void clear(std::size_t sz) {
    n = sz;
    for (std::size_t i = 0; i < sz; ++i) {
      for (std::size_t j = 0; j < sz; ++j) {
        adj[i][j] = 0;
      }
    }
  }
  void add_edge(std::size_t u, std::size_t v) {
    adj[u][v] = 1;
    adj[v][u] = 1;
  }
};

bool sg_is_connected(const SmallGraph& g) {
  std::array<bool, MAX_ED2> vis{};
  std::array<std::size_t, MAX_ED2> q{};
  vis[0] = true;
  q[0] = 0;
  std::size_t head = 0;
  std::size_t tail = 1;
  while (head < tail) {
    const std::size_t u = q[head++];
    for (std::size_t v = 0; v < g.n; ++v) {
      if (g.adj[u][v] != 0 && !vis[v]) {
        vis[v] = true;
        q[tail++] = v;
      }
    }
  }
  return tail == g.n;
}

bool sg_is_bipartite(const SmallGraph& g) {
  std::array<int, MAX_ED2> col{};
  col.fill(-1);
  std::array<std::size_t, MAX_ED2> q{};
  for (std::size_t start = 0; start < g.n; ++start) {
    if (col[start] != -1) {
      continue;
    }
    col[start] = 0;
    std::size_t head = 0;
    std::size_t tail = 0;
    q[tail++] = start;
    while (head < tail) {
      const std::size_t u = q[head++];
      for (std::size_t v = 0; v < g.n; ++v) {
        if (g.adj[u][v] != 0) {
          if (col[v] == -1) {
            col[v] = 1 - col[u];
            q[tail++] = v;
          } else if (col[v] == col[u]) {
            return false;
          }
        }
      }
    }
  }
  return true;
}

std::array<double, MAX_ED2> sg_sym_eigs(const SmallGraph& g) {
  static std::array<std::array<double, MAX_ED2>, MAX_ED2> a{};
  std::array<double, MAX_ED2> d{};
  std::array<double, MAX_ED2> e{};
  const std::size_t n = g.n;
  for (std::size_t i = 0; i < n; ++i) {
    for (std::size_t j = 0; j < n; ++j) {
      a[i][j] = static_cast<double>(g.adj[i][j]);
    }
  }
  for (std::size_t i = n - 1; i >= 1; --i) {
    const std::size_t l = i - 1;
    double h = 0.0;
    double scale = 0.0;
    if (l > 0) {
      for (std::size_t k = 0; k <= l; ++k) {
        scale += std::fabs(a[i][k]);
      }
      if (scale == 0.0) {
        e[i] = a[i][l];
      } else {
        for (std::size_t k = 0; k <= l; ++k) {
          a[i][k] /= scale;
          h += a[i][k] * a[i][k];
        }
        const double f = a[i][l];
        const double gv = (f >= 0.0) ? -std::sqrt(h) : std::sqrt(h);
        e[i] = scale * gv;
        h -= f * gv;
        a[i][l] = f - gv;
        double fsum = 0.0;
        for (std::size_t j = 0; j <= l; ++j) {
          double gsum = 0.0;
          for (std::size_t k = 0; k <= j; ++k) {
            gsum += a[j][k] * a[i][k];
          }
          for (std::size_t k = j + 1; k <= l; ++k) {
            gsum += a[k][j] * a[i][k];
          }
          e[j] = gsum / h;
          fsum += e[j] * a[i][j];
        }
        const double hh = fsum / (h + h);
        for (std::size_t j = 0; j <= l; ++j) {
          const double fval = a[i][j];
          const double gval = e[j] - hh * fval;
          e[j] = gval;
          for (std::size_t k = 0; k <= j; ++k) {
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
  for (std::size_t i = 0; i < n; ++i) {
    d[i] = a[i][i];
  }
  for (std::size_t i = 1; i < n; ++i) {
    e[i - 1] = e[i];
  }
  e[n - 1] = 0.0;
  for (std::size_t l = 0; l < n; ++l) {
    unsigned iter = 0;
    for (;;) {
      std::size_t m = l;
      while (m < n - 1) {
        const double dd = std::fabs(d[m]) + std::fabs(d[m + 1]);
        const double thr = 1e-13 * ((dd > 1.0) ? dd : 1.0);
        if (std::fabs(e[m]) <= thr) {
          break;
        }
        ++m;
      }
      if (m == l) {
        break;
      }
      if (++iter > 120U) {
        break;
      }
      double gv = (d[l + 1] - d[l]) / (2.0 * e[l]);
      double r = std::hypot(gv, 1.0);
      gv = d[m] - d[l] + e[l] / (gv + ((gv >= 0.0) ? r : -r));
      double s = 1.0;
      double c = 1.0;
      double p = 0.0;
      bool broke = false;
      for (std::size_t ii = m; ii > l; --ii) {
        const std::size_t i = ii - 1;
        const double f = s * e[i];
        const double b = c * e[i];
        r = std::hypot(f, gv);
        e[i + 1] = r;
        if (r == 0.0) {
          d[i + 1] -= p;
          e[m] = 0.0;
          broke = true;
          break;
        }
        s = f / r;
        c = gv / r;
        gv = d[i + 1] - p;
        const double r2 = (d[i] - gv) * s + 2.0 * c * b;
        p = s * r2;
        d[i + 1] = gv + p;
        gv = c * r2 - b;
      }
      if (!broke) {
        d[l] -= p;
        e[l] = gv;
        e[m] = 0.0;
      }
    }
  }
  for (std::size_t i = 0; i < n; ++i) {
    for (std::size_t j = i + 1; j < n; ++j) {
      if (d[j] > d[i]) {
        const double tmp = d[i];
        d[i] = d[j];
        d[j] = tmp;
      }
    }
  }
  return d;
}

double sg_max_nontrivial_eig(const SmallGraph& g) {
  const auto eigs = sg_sym_eigs(g);
  double lam = 0.0;
  for (std::size_t i = 1; i < g.n; ++i) {
    const double av = std::fabs(eigs[i]);
    if (av > lam) {
      lam = av;
    }
  }
  return lam;
}

C64 cdet_10(std::array<std::array<C64, 10>, 10> a, std::size_t n) {
  C64 det{1.0, 0.0};
  for (std::size_t i = 0; i < n; ++i) {
    std::size_t piv = i;
    double best = a[i][i].norm();
    for (std::size_t r = i + 1; r < n; ++r) {
      const double v = a[r][i].norm();
      if (v > best) {
        best = v;
        piv = r;
      }
    }
    if (best == 0.0) {
      return {0.0, 0.0};
    }
    if (piv != i) {
      for (std::size_t c = 0; c < n; ++c) {
        const C64 tmp = a[i][c];
        a[i][c] = a[piv][c];
        a[piv][c] = tmp;
      }
      det = {-det.re, -det.im};
    }
    const C64 diag = a[i][i];
    det = det.mul(diag);
    for (std::size_t r = i + 1; r < n; ++r) {
      const C64 f = a[r][i].div(diag);
      for (std::size_t c = i; c < n; ++c) {
        a[r][c] = a[r][c].sub(f.mul(a[i][c]));
      }
    }
  }
  return det;
}

template <std::size_t N>
std::array<i128, N + 1> charpoly_int_fixed(const std::array<std::array<std::int64_t, N>, N>& a) {
  std::array<std::array<i128, N>, N> b{};
  std::array<std::array<i128, N>, N> nxt{};
  std::array<i128, N + 1> coeffs{};
  coeffs[N] = 1;
  for (std::size_t k = 1; k <= N; ++k) {
    if (k == 1) {
      for (std::size_t i = 0; i < N; ++i) {
        for (std::size_t j = 0; j < N; ++j) {
          b[i][j] = static_cast<i128>(a[i][j]);
        }
      }
    } else {
      for (std::size_t i = 0; i < N; ++i) {
        for (std::size_t j = 0; j < N; ++j) {
          i128 s = 0;
          for (std::size_t t = 0; t < N; ++t) {
            s += static_cast<i128>(a[i][t]) * b[t][j];
          }
          nxt[i][j] = s;
        }
      }
      b = nxt;
    }
    i128 tr = 0;
    for (std::size_t i = 0; i < N; ++i) {
      tr += b[i][i];
    }
    const i128 ck = -tr / static_cast<i128>(k);
    coeffs[N - k] = ck;
    for (std::size_t i = 0; i < N; ++i) {
      b[i][i] += ck;
    }
  }
  return coeffs;
}

std::array<std::int64_t, 6> sg_hashimoto_traces(const SmallGraph& g) {
  std::array<std::array<std::size_t, 2>, MAX_ED2> darts{};
  std::size_t m2 = 0;
  for (std::size_t u = 0; u < g.n; ++u) {
    for (std::size_t v = 0; v < g.n; ++v) {
      if (g.adj[u][v] != 0) {
        darts[m2++] = {u, v};
      }
    }
  }
  static std::array<std::array<std::int64_t, MAX_ED2>, MAX_ED2> b{};
  static std::array<std::array<std::int64_t, MAX_ED2>, MAX_ED2> cur{};
  static std::array<std::array<std::int64_t, MAX_ED2>, MAX_ED2> nxt{};
  for (std::size_t i = 0; i < m2; ++i) {
    for (std::size_t j = 0; j < m2; ++j) {
      b[i][j] = (darts[i][1] == darts[j][0] && darts[i][0] != darts[j][1]) ? 1 : 0;
      cur[i][j] = (i == j) ? 1 : 0;
    }
  }
  std::array<std::int64_t, 6> out{};
  for (std::size_t s = 0; s < 6; ++s) {
    for (std::size_t i = 0; i < m2; ++i) {
      for (std::size_t j = 0; j < m2; ++j) {
        nxt[i][j] = 0;
      }
    }
    for (std::size_t i = 0; i < m2; ++i) {
      for (std::size_t k = 0; k < m2; ++k) {
        const std::int64_t c = cur[i][k];
        if (c == 0) {
          continue;
        }
        for (std::size_t j = 0; j < m2; ++j) {
          nxt[i][j] += c * b[k][j];
        }
      }
    }
    cur = nxt;
    std::int64_t tr = 0;
    for (std::size_t i = 0; i < m2; ++i) {
      tr += cur[i][i];
    }
    out[s] = tr;
  }
  return out;
}

SmallGraph sg_build_hs_hr(std::size_t r) {
  SmallGraph g{};
  g.clear(10 * r);
  for (std::size_t h = 0; h < r; ++h) {
    for (std::size_t j = 0; j < 5; ++j) {
      const std::size_t u = 5 * h + j;
      g.add_edge(u, 5 * h + (j + 1) % 5);
      for (std::size_t i = 0; i < r; ++i) {
        g.add_edge(u, 5 * r + 5 * i + (h * i + j) % 5);
      }
    }
  }
  for (std::size_t i = 0; i < r; ++i) {
    for (std::size_t k = 0; k < 5; ++k) {
      g.add_edge(5 * r + 5 * i + k, 5 * r + 5 * i + (k + 2) % 5);
    }
  }
  return g;
}

SmallGraph sg_build_petersen() {
  SmallGraph g{};
  g.clear(10);
  constexpr std::array<std::array<std::size_t, 2>, 15> edges = {{
      {0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0},
      {5, 7}, {7, 9}, {9, 6}, {6, 8}, {8, 5},
      {0, 5}, {1, 6}, {2, 7}, {3, 8}, {4, 9},
  }};
  for (const auto& e : edges) {
    g.add_edge(e[0], e[1]);
  }
  return g;
}

SmallGraph sg_build_gp(std::size_t m, std::size_t k) {
  SmallGraph g{};
  g.clear(2 * m);
  for (std::size_t i = 0; i < m; ++i) {
    g.add_edge(i, (i + 1) % m);
    g.add_edge(i, m + i);
    g.add_edge(m + i, m + (i + k) % m);
  }
  return g;
}

SmallGraph sg_build_truncated_tet() {
  SmallGraph g{};
  g.clear(12);
  std::array<std::array<std::size_t, 2>, 12> verts{};
  std::size_t idx = 0;
  for (std::size_t i = 0; i < 4; ++i) {
    for (std::size_t j = 0; j < 4; ++j) {
      if (i != j) {
        verts[idx++] = {i, j};
      }
    }
  }
  auto find_v = [&](std::size_t a, std::size_t b) -> std::size_t {
    for (std::size_t k = 0; k < 12; ++k) {
      if (verts[k][0] == a && verts[k][1] == b) {
        return k;
      }
    }
    return 0;
  };
  for (std::size_t u = 0; u < 12; ++u) {
    const std::size_t i = verts[u][0];
    const std::size_t j = verts[u][1];
    for (std::size_t j2 = 0; j2 < 4; ++j2) {
      if (j2 != i && j2 != j) {
        g.adj[u][find_v(i, j2)] = 1;
      }
    }
    g.adj[u][find_v(j, i)] = 1;
  }
  return g;
}

SmallGraph sg_build_heawood() {
  SmallGraph g{};
  g.clear(14);
  for (std::size_t i = 0; i < 14; ++i) {
    g.add_edge(i, (i + 1) % 14);
    g.add_edge(i, (i % 2 == 0) ? (i + 5) % 14 : (i + 9) % 14);
  }
  return g;
}

SmallGraph sg_build_k4(bool minus_e) {
  SmallGraph g{};
  g.clear(4);
  for (std::size_t i = 0; i < 4; ++i) {
    for (std::size_t j = i + 1; j < 4; ++j) {
      if (!(minus_e && i == 2 && j == 3)) {
        g.add_edge(i, j);
      }
    }
  }
  return g;
}

SmallGraph sg_build_n14_witness() {
  const SmallGraph pet = sg_build_petersen();
  constexpr std::array<std::size_t, 8> rem = {2, 3, 4, 5, 6, 7, 8, 9};
  SmallGraph g{};
  g.clear(14);
  for (std::size_t i = 0; i < 8; ++i) {
    for (std::size_t j = 0; j < 8; ++j) {
      g.adj[i][j] = pet.adj[rem[i]][rem[j]];
    }
  }
  constexpr std::array<std::array<std::size_t, 2>, 11> extra = {{
      {8, 9}, {9, 10}, {10, 8}, {11, 12}, {12, 13}, {13, 11}, {8, 11},
      {9, 2}, {10, 3}, {12, 0}, {13, 4},
  }};
  for (const auto& e : extra) {
    g.add_edge(e[0], e[1]);
  }
  return g;
}

bool check_mstar_scaling(double x0, double x1, double x2, double z) {
  if (x0 <= 0.0 || x1 <= 0.0 || x2 <= 0.0) {
    return false;
  }
  return (x1 / x0 < std::fabs(z)) && ((x0 + x2) / x1 < std::fabs(z)) &&
         (x0 / x2 < std::fabs(z - 6.0));
}

bool check_rayleigh_m2_stable(double a, double b, double c, double d) {
  if (a == 0.0 && b == 0.0 && c == 0.0 && d == 0.0) {
    return false;
  }
  return b * c - a * d >= 0.0;
}

bool check_moore_shell(const SmallGraph& g, std::size_t root, std::size_t d, std::size_t& k_out) {
  std::array<int, MAX_ED2> dist{};
  dist.fill(-1);
  std::array<std::size_t, MAX_ED2> q{};
  dist[root] = 0;
  std::size_t head = 0;
  std::size_t tail = 0;
  q[tail++] = root;
  while (head < tail) {
    const std::size_t u = q[head++];
    for (std::size_t v = 0; v < g.n; ++v) {
      if (g.adj[u][v] != 0 && dist[v] == -1) {
        dist[v] = dist[u] + 1;
        q[tail++] = v;
      }
    }
  }
  std::size_t n1 = 0;
  std::size_t n2 = 0;
  for (std::size_t u = 0; u < g.n; ++u) {
    if (dist[u] == 1) {
      ++n1;
    } else if (dist[u] == 2) {
      ++n2;
    }
  }
  if (n1 != d || n2 != d * (d - 1)) {
    k_out = 0;
    return false;
  }
  for (std::size_t u = 0; u < g.n; ++u) {
    if (dist[u] != 1) {
      continue;
    }
    for (std::size_t w = 0; w < g.n; ++w) {
      if (dist[w] == 1 && g.adj[u][w] != 0) {
        k_out = 0;
        return false;
      }
    }
  }
  k_out = 0;
  for (std::size_t u = 0; u < g.n; ++u) {
    if (dist[u] != 2) {
      continue;
    }
    for (std::size_t v = 0; v < g.n; ++v) {
      if (g.adj[u][v] != 0 && dist[v] >= 3) {
        ++k_out;
      }
    }
  }
  const double df = static_cast<double>(d);
  const double nu = -(1.0 + std::sqrt(4.0 * df - 3.0)) / 2.0;
  std::array<double, MAX_ED2> f{};
  for (std::size_t u = 0; u < g.n; ++u) {
    if (dist[u] == 0) {
      f[u] = -df * nu;
    } else if (dist[u] == 1) {
      f[u] = nu - (df - 1.0);
    } else if (dist[u] == 2) {
      f[u] = 1.0;
    } else {
      f[u] = 0.0;
    }
  }
  double faf = 0.0;
  double ff = 0.0;
  for (std::size_t u = 0; u < g.n; ++u) {
    ff += f[u] * f[u];
    double af = 0.0;
    for (std::size_t v = 0; v < g.n; ++v) {
      if (g.adj[u][v] != 0) {
        af += f[v];
      }
    }
    faf += f[u] * af;
  }
  return std::fabs((faf - nu * ff) - (-static_cast<double>(k_out))) < 1e-10;
}

bool check_cavity_stability(double d, C64 z, C64 e_pert) {
  const C64 delta_z = z.mul(z).sub({4.0 * (d - 1.0), 0.0});
  const C64 s = delta_z.csqrt();
  const double e_star = delta_z.norm() / (4.0 * (d - 1.0));
  if (e_pert.norm() > e_star + 1e-15) {
    return false;
  }
  const C64 w = C64{4.0 * (d - 1.0), 0.0}.mul(e_pert).div(s.mul(s));
  const C64 sq = C64{1.0, 0.0}.add(w).csqrt();
  const C64 delta = C64{2.0, 0.0}.mul(e_pert).div(s.mul(C64{1.0, 0.0}.add(sq)));
  const double qres =
      C64{d - 1.0, 0.0}.mul(delta.mul(delta)).add(s.mul(delta)).sub(e_pert).norm();
  return qres < 1e-12 && delta.norm() <= 2.0 * e_pert.norm() / std::sqrt(delta_z.norm()) + 1e-12;
}

int run_ed2_suite(std::uint64_t& out_xor, std::uint64_t& out_fnv) {
  SplitMix64 rng(SEED_P21_ED2);
  SeamAccumulator seam;

  if (!check_mstar_scaling(9.0, 11.0, 2.0, 1.25) ||
      !check_mstar_scaling(1159.0 / 107.0, 1315.0 / 107.0, 351.0 / 107.0, 1.25) ||
      check_mstar_scaling(9.0, 11.0, 2.0, 1.0)) {
    return 10;
  }
  const std::int64_t sextic_z1 = (1 - 1) * (1 - 1) * 25 - 1;
  const std::int64_t sextic_z54 = 9 * 9 * 19 * 19 - 4096;
  if (!(sextic_z1 < 0 && sextic_z54 > 0)) {
    return 11;
  }
  seam.mix(0xE101ULL, (static_cast<std::uint64_t>(sextic_z54) << 16U) ^
                          static_cast<std::uint64_t>(-sextic_z1));

  for (std::size_t idx = 0; idx < 64; ++idx) {
    const std::size_t n = 2 + (idx % 7);
    std::array<std::int64_t, 8> d{};
    std::array<std::int64_t, 8> v1{};
    std::array<std::int64_t, 8> v2{};
    d[0] = rng.next_range(-4, -1);
    for (std::size_t i = 1; i < n; ++i) {
      d[i] = d[i - 1] + rng.next_range(1, 3);
    }
    for (std::size_t i = 0; i < n; ++i) {
      v1[i] = rng.next_range(-2, 2);
      v2[i] = rng.next_range(-2, 2);
    }
    const std::int64_t w1 = rng.next_range(1, 3);
    const std::int64_t w2 = 4 - w1;
    std::uint64_t pole_sig = 0ULL;
    for (std::size_t k = 0; k < n; ++k) {
      const std::int64_t ak = w1 * v1[k] * v1[k] + w2 * v2[k] * v2[k];
      i128 prod = 1;
      for (std::size_t j = 0; j < n; ++j) {
        if (j != k) {
          prod *= static_cast<i128>(d[k] - d[j]);
        }
      }
      const i128 ek = -static_cast<i128>(ak) * prod;
      const i128 sign = (((n - (k + 1) + 1) % 2) == 0) ? 1 : -1;
      if (sign * ek < 0) {
        return 12;
      }
      pole_sig ^= rotl64(static_cast<std::uint64_t>(ek), static_cast<unsigned>(k * 5U));
    }
    seam.mix(0xE200ULL + static_cast<std::uint64_t>(idx), pole_sig);
  }

  for (std::size_t idx = 0; idx < 64; ++idx) {
    const std::array<std::int64_t, 3> d = {rng.next_range(-3, 3), rng.next_range(-3, 3),
                                           rng.next_range(-3, 3)};
    const std::array<std::int64_t, 3> u = {rng.next_range(-3, 3), rng.next_range(-3, 3),
                                           rng.next_range(-3, 3)};
    const std::array<std::int64_t, 3> w = {rng.next_range(-3, 3), rng.next_range(-3, 3),
                                           rng.next_range(-3, 3)};
    const std::int64_t x = rng.next_range(-5, 5);
    std::array<std::array<std::int64_t, 3>, 3> m{};
    for (std::size_t i = 0; i < 3; ++i) {
      for (std::size_t j = 0; j < 3; ++j) {
        m[i][j] = ((i == j) ? (x - d[i]) : 0) - u[i] * u[j] - w[i] * w[j];
      }
    }
    const std::int64_t det =
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) -
        m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) +
        m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
    const std::int64_t c01 = u[0] * w[1] - u[1] * w[0];
    const std::int64_t c02 = u[0] * w[2] - u[2] * w[0];
    const std::int64_t c12 = u[1] * w[2] - u[2] * w[1];
    const std::int64_t rhs = (x - d[0]) * (x - d[1]) * (x - d[2]) -
                             (u[0] * u[0] + w[0] * w[0]) * (x - d[1]) * (x - d[2]) -
                             (u[1] * u[1] + w[1] * w[1]) * (x - d[0]) * (x - d[2]) -
                             (u[2] * u[2] + w[2] * w[2]) * (x - d[0]) * (x - d[1]) +
                             c01 * c01 * (x - d[2]) + c02 * c02 * (x - d[1]) +
                             c12 * c12 * (x - d[0]);
    if (det != rhs) {
      return 13;
    }
    const std::int64_t a = rng.next_range(-4, 4);
    const std::int64_t b = rng.next_range(-4, 4);
    const std::int64_t c = rng.next_range(-4, 4);
    const std::int64_t dd = rng.next_range(-4, 4);
    const std::int64_t u1 = rng.next_range(-4, 4);
    const std::int64_t u2 = rng.next_range(-4, 4);
    const std::int64_t ray = (a * u2 + b) * (a * u1 + c) - (a * u1 * u2 + b * u1 + c * u2 + dd) * a;
    if (ray != b * c - a * dd) {
      return 14;
    }
    seam.mix(0xE240ULL + static_cast<std::uint64_t>(idx),
             static_cast<std::uint64_t>(det) ^ rotl64(static_cast<std::uint64_t>(ray), 19U));
  }

  constexpr std::array<std::array<std::size_t, 2>, 6> k4_edges = {{
      {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
  }};
  std::array<i128, 5> sum_cp4{};
  std::uint64_t k4_64_ram = 0ULL;
  for (unsigned mask = 0U; mask < 64U; ++mask) {
    std::array<std::array<std::int64_t, 4>, 4> a{};
    for (unsigned bit = 0U; bit < 6U; ++bit) {
      const std::int64_t s = (((mask >> bit) & 1U) == 0U) ? 1 : -1;
      a[k4_edges[bit][0]][k4_edges[bit][1]] = s;
      a[k4_edges[bit][1]][k4_edges[bit][0]] = s;
    }
    const auto cp = charpoly_int_fixed<4>(a);
    for (std::size_t k = 0; k < 5; ++k) {
      sum_cp4[k] += cp[k];
    }
    if (cp[0] == 5 && cp[1] == 0 && cp[2] == -6 && cp[3] == 0 && cp[4] == 1) {
      k4_64_ram += 1ULL;
    }
  }
  if (k4_64_ram != 48ULL || sum_cp4[0] != 192 || sum_cp4[2] != -384) {
    return 15;
  }
  seam.mix(0xE280ULL, (k4_64_ram << 32U) ^ static_cast<std::uint64_t>(sum_cp4[0]));

  constexpr std::array<std::array<std::size_t, 3>, 6> s3 = {{
      {0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0},
  }};
  constexpr std::array<i128, 5> chi_k4 = {-3, -8, -6, 0, 1};
  std::array<i128, 9> sum_new8{};
  std::uint64_t k4_216_ram = 0ULL;
  std::uint64_t k4_216_tt = 0ULL;
  const double ab3 = 2.0 * std::sqrt(2.0);
  for (const auto& p12 : s3) {
    for (const auto& p13 : s3) {
      for (const auto& p23 : s3) {
        std::array<std::array<std::int64_t, 12>, 12> a12{};
        SmallGraph sg{};
        sg.clear(12);
        constexpr std::array<std::array<std::size_t, 2>, 3> tree_e = {{{0, 1}, {0, 2}, {0, 3}}};
        for (const auto& e : tree_e) {
          for (std::size_t k = 0; k < 3; ++k) {
            a12[3 * e[0] + k][3 * e[1] + k] = 1;
            a12[3 * e[1] + k][3 * e[0] + k] = 1;
            sg.add_edge(3 * e[0] + k, 3 * e[1] + k);
          }
        }
        const std::array<std::array<std::size_t, 2>, 3> cyc_e = {{{1, 2}, {1, 3}, {2, 3}}};
        const std::array<std::array<std::size_t, 3>, 3> perms = {{p12, p13, p23}};
        for (std::size_t ei = 0; ei < 3; ++ei) {
          for (std::size_t k = 0; k < 3; ++k) {
            const std::size_t pk = perms[ei][k];
            a12[3 * cyc_e[ei][0] + k][3 * cyc_e[ei][1] + pk] = 1;
            a12[3 * cyc_e[ei][1] + pk][3 * cyc_e[ei][0] + k] = 1;
            sg.add_edge(3 * cyc_e[ei][0] + k, 3 * cyc_e[ei][1] + pk);
          }
        }
        auto rem = charpoly_int_fixed<12>(a12);
        std::array<i128, 9> cnew{};
        for (std::size_t i = 9; i > 0; --i) {
          const std::size_t ii = i - 1;
          const i128 qi = rem[ii + 4];
          cnew[ii] = qi;
          for (std::size_t j = 0; j < 5; ++j) {
            rem[ii + j] -= qi * chi_k4[j];
          }
        }
        for (std::size_t k = 0; k < 9; ++k) {
          sum_new8[k] += cnew[k];
        }
        if (cnew[0] == 0 && cnew[1] == 0 && cnew[2] == -64 && cnew[3] == 0 &&
            cnew[4] == 48 && cnew[5] == 0 && cnew[6] == -12 && cnew[7] == 0 && cnew[8] == 1) {
          k4_216_tt += 1ULL;
        }
        if (sg_is_connected(sg) && !sg_is_bipartite(sg)) {
          if (sg_max_nontrivial_eig(sg) <= ab3 + 1e-10) {
            k4_216_ram += 1ULL;
          }
        }
      }
    }
  }
  if (k4_216_ram != 158ULL || k4_216_tt != 6ULL || sum_new8[0] != 216 * 6) {
    return 16;
  }
  seam.mix(0xE290ULL, (k4_216_ram << 32U) ^ (k4_216_tt << 16U) ^ static_cast<std::uint64_t>(sum_new8[0]));

  // OP1 Higher-r Lift Frontier
  SplitMix64 rng_op1(SEED_OP1_RLIFT);
  constexpr std::array<std::array<std::size_t, 2>, 15> pet_edges = {{
      {0, 1}, {1, 2}, {2, 3}, {3, 4}, {0, 4},
      {5, 7}, {7, 9}, {6, 9}, {6, 8}, {5, 8},
      {0, 5}, {1, 6}, {2, 7}, {3, 8}, {4, 9},
  }};
  constexpr std::array<std::array<std::size_t, 2>, 3> k4_tree = {{{0, 1}, {0, 2}, {0, 3}}};
  constexpr std::array<std::array<std::size_t, 2>, 9> pet_tree = {{
      {0, 1}, {1, 2}, {2, 3}, {3, 4}, {0, 5}, {1, 6}, {2, 7}, {3, 8}, {4, 9},
  }};
  struct Op1Cfg {
    bool is_pet;
    std::size_t r;
    std::size_t trials;
  };
  constexpr std::array<Op1Cfg, 7> op1_cfgs = {{
      {false, 2, 400}, {false, 3, 400}, {false, 4, 400},
      {false, 5, 400}, {false, 6, 400}, {true, 2, 200}, {true, 3, 200},
  }};
  for (std::size_t ci = 0; ci < 7; ++ci) {
    const bool is_pet = op1_cfgs[ci].is_pet;
    const std::size_t r = op1_cfgs[ci].r;
    const std::size_t nbase = is_pet ? 10U : 4U;
    std::uint64_t ram = 0ULL;
    std::uint64_t conn = 0ULL;
    for (std::size_t tr = 0; tr < op1_cfgs[ci].trials; ++tr) {
      SmallGraph sg{};
      sg.clear(nbase * r);
      const std::size_t ne = is_pet ? 15U : 6U;
      for (std::size_t ei = 0; ei < ne; ++ei) {
        const std::size_t u = is_pet ? pet_edges[ei][0] : k4_edges[ei][0];
        const std::size_t v = is_pet ? pet_edges[ei][1] : k4_edges[ei][1];
        bool in_tree = false;
        if (is_pet) {
          for (const auto& te : pet_tree) {
            if (te[0] == u && te[1] == v) {
              in_tree = true;
              break;
            }
          }
        } else {
          for (const auto& te : k4_tree) {
            if (te[0] == u && te[1] == v) {
              in_tree = true;
              break;
            }
          }
        }
        if (in_tree) {
          for (std::size_t k = 0; k < r; ++k) {
            sg.add_edge(u * r + k, v * r + k);
          }
        } else {
          std::array<std::size_t, 8> p{};
          for (std::size_t k = 0; k < r; ++k) {
            p[k] = k;
          }
          for (std::size_t i = r - 1; i >= 1; --i) {
            const std::size_t j = static_cast<std::size_t>(rng_op1.next_u64() % (i + 1));
            const std::size_t tmp = p[i];
            p[i] = p[j];
            p[j] = tmp;
          }
          for (std::size_t k = 0; k < r; ++k) {
            sg.add_edge(u * r + k, v * r + p[k]);
          }
        }
      }
      if (!sg_is_connected(sg)) {
        continue;
      }
      conn += 1ULL;
      if (sg_is_bipartite(sg)) {
        continue;
      }
      if (sg_max_nontrivial_eig(sg) <= ab3 + 1e-10) {
        ram += 1ULL;
      }
    }
    seam.mix(0xE2A0ULL + static_cast<std::uint64_t>(ci), (conn << 32U) ^ ram);
  }

  // E3: Tree walks, TT, Heawood, H_1..H_5, n=14 Witness, OP4 Sweep
  if (tree_walk_count(3, 8) != 543 || tree_walk_count(3, 10) != 3543 ||
      tree_walk_count(4, 8) != 2092) {
    return 17;
  }
  const SmallGraph tt = sg_build_truncated_tet();
  const double tt_lam = sg_max_nontrivial_eig(tt);
  if (std::fabs(tt_lam - 2.0) >= 1e-10) {
    return 18;
  }
  const SmallGraph heaw = sg_build_heawood();
  const auto heaw_eigs = sg_sym_eigs(heaw);
  if (!sg_is_bipartite(heaw) || std::fabs(heaw_eigs[13] + 3.0) >= 1e-10 ||
      std::fabs(heaw_eigs[1] - std::sqrt(2.0)) >= 1e-10) {
    return 19;
  }
  constexpr std::array<std::size_t, 5> expected_hs_k = {0, 8, 18, 18, 0};
  for (std::size_t r = 1; r <= 5; ++r) {
    const SmallGraph hr = sg_build_hs_hr(r);
    std::size_t k_out = 0;
    if (!check_moore_shell(hr, 0, r + 2, k_out) || k_out != expected_hs_k[r - 1]) {
      return 20;
    }
    seam.mix(0xE310ULL + static_cast<std::uint64_t>(r),
             (static_cast<std::uint64_t>(r + 2) << 16U) ^ static_cast<std::uint64_t>(k_out));
  }
  const SmallGraph w14 = sg_build_n14_witness();
  const double w14_lam = sg_max_nontrivial_eig(w14);
  if (std::fabs(w14_lam - (1.0 + std::sqrt(13.0)) / 2.0) >= 1e-10) {
    return 21;
  }
  std::size_t k14 = 0;
  if (!check_moore_shell(w14, 0, 3, k14) || k14 == 0) {
    return 22;
  }
  seam.mix(0xE320ULL, static_cast<std::uint64_t>(k14));

  // OP4 Random d-Regular Sweep
  SplitMix64 rng_op4(SEED_OP4_REG);
  constexpr std::array<std::array<std::size_t, 3>, 4> reg_cells = {{
      {3, 20, 200}, {3, 30, 200}, {4, 20, 200}, {5, 20, 200},
  }};
  for (std::size_t ci = 0; ci < 4; ++ci) {
    const std::size_t d = reg_cells[ci][0];
    const std::size_t n = reg_cells[ci][1];
    const std::size_t trials = reg_cells[ci][2];
    const double ab = 2.0 * std::sqrt(static_cast<double>(d - 1));
    std::uint64_t ram = 0ULL;
    for (std::size_t tr = 0; tr < trials; ++tr) {
      SmallGraph sg{};
      for (;;) {
        std::array<std::size_t, 128> stubs{};
        std::size_t slen = 0;
        for (std::size_t v = 0; v < n; ++v) {
          for (std::size_t c = 0; c < d; ++c) {
            stubs[slen++] = v;
          }
        }
        for (std::size_t i = slen - 1; i >= 1; --i) {
          const std::size_t j = static_cast<std::size_t>(rng_op4.next_u64() % (i + 1));
          const std::size_t tmp = stubs[i];
          stubs[i] = stubs[j];
          stubs[j] = tmp;
        }
        sg.clear(n);
        bool ok = true;
        for (std::size_t idx = 0; idx < slen; idx += 2) {
          const std::size_t u = stubs[idx];
          const std::size_t v = stubs[idx + 1];
          if (u == v || sg.adj[u][v] != 0) {
            ok = false;
            break;
          }
          sg.add_edge(u, v);
        }
        if (ok && sg_is_connected(sg) && !sg_is_bipartite(sg)) {
          break;
        }
      }
      if (sg_max_nontrivial_eig(sg) <= ab + 1e-10) {
        ram += 1ULL;
      }
    }
    seam.mix(0xE330ULL + static_cast<std::uint64_t>(ci),
             (static_cast<std::uint64_t>(d) << 32U) ^ (static_cast<std::uint64_t>(n) << 16U) ^ ram);
  }

  // E4: Hashimoto traces + Complex weighted irregular Schur + Functional Eq
  const auto tr_k4 = sg_hashimoto_traces(sg_build_k4(false));
  const auto tr_k4e = sg_hashimoto_traces(sg_build_k4(true));
  const auto tr_pet = sg_hashimoto_traces(sg_build_petersen());
  const auto tr_mk = sg_hashimoto_traces(sg_build_gp(8, 3));
  if (tr_k4[5] != 96 || tr_k4e[3] != 8 || tr_k4e[5] != 24 || tr_pet[4] != 120 || tr_mk[5] != 288) {
    return 23;
  }
  seam.mix(0xE401ULL, static_cast<std::uint64_t>(tr_k4[5]) ^
                          (static_cast<std::uint64_t>(tr_k4e[5]) << 16U) ^
                          (static_cast<std::uint64_t>(tr_mk[5]) << 32U));

  const SmallGraph k4e = sg_build_k4(true);
  std::array<std::array<std::size_t, 2>, 10> darts_e{};
  std::size_t nd = 0;
  for (std::size_t u = 0; u < 4; ++u) {
    for (std::size_t v = 0; v < 4; ++v) {
      if (k4e.adj[u][v] != 0) {
        darts_e[nd++] = {u, v};
      }
    }
  }
  constexpr std::array<std::array<std::size_t, 2>, 5> edges_e = {{{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}}};
  for (std::size_t trial = 0; trial < 16; ++trial) {
    const C64 u_val{0.18 + 0.01 * static_cast<double>(trial),
                    -0.11 + 0.007 * static_cast<double>(trial)};
    std::array<std::array<C64, 4>, 4> w_mat{};
    for (std::size_t ei = 0; ei < 5; ++ei) {
      const C64 w{0.25 + 0.13 * static_cast<double>(ei),
                  -0.19 + 0.09 * static_cast<double>((ei + trial) % 5)};
      w_mat[edges_e[ei][0]][edges_e[ei][1]] = w;
      w_mat[edges_e[ei][1]][edges_e[ei][0]] = w;
    }
    std::array<std::array<C64, 10>, 10> m10{};
    for (std::size_t i = 0; i < 10; ++i) {
      m10[i][i] = {1.0, 0.0};
      for (std::size_t j = 0; j < 10; ++j) {
        if (darts_e[i][1] == darts_e[j][0] && darts_e[i][0] != darts_e[j][1]) {
          m10[i][j] = m10[i][j].sub(u_val.mul(w_mat[darts_e[j][0]][darts_e[j][1]]));
        }
      }
    }
    const C64 lhs = cdet_10(m10, 10);
    const C64 u2 = u_val.mul(u_val);
    C64 pref{1.0, 0.0};
    for (std::size_t ei = 0; ei < 5; ++ei) {
      const C64 w = w_mat[edges_e[ei][0]][edges_e[ei][1]];
      pref = pref.mul(C64{1.0, 0.0}.sub(u2.mul(w.mul(w))));
    }
    std::array<std::array<C64, 10>, 10> m4{};
    for (std::size_t v = 0; v < 4; ++v) {
      C64 dsum{0.0, 0.0};
      for (std::size_t x = 0; x < 4; ++x) {
        if (k4e.adj[v][x] != 0) {
          const C64 w = w_mat[v][x];
          const C64 den = C64{1.0, 0.0}.sub(u2.mul(w.mul(w)));
          m4[v][x] = C64{0.0, 0.0}.sub(u_val.mul(w).div(den));
          dsum = dsum.add(u2.mul(w.mul(w)).div(den));
        }
      }
      m4[v][v] = C64{1.0, 0.0}.add(dsum);
    }
    const C64 rhs = pref.mul(cdet_10(m4, 4));
    if (lhs.sub(rhs).norm() >= 1e-13) {
      return 24;
    }
  }
  seam.mix(0xE402ULL, 16ULL);

  // E5: Stieltjes girth excess & Perturbed cavity stability
  const std::uint64_t k4_g3 = static_cast<std::uint64_t>(diag_pow_trace(make_circulant(4, 3, 1, 2), 3)[0]);
  const std::uint64_t pet_g5 = static_cast<std::uint64_t>(diag_pow_trace(make_petersen(), 5)[0]);
  const std::uint64_t mk_g6 =
      static_cast<std::uint64_t>(diag_pow_trace(make_gen_petersen(8, 3), 6)[0] - tree_walk_count(3, 6));
  if (k4_g3 != 6ULL || pet_g5 != 12ULL || mk_g6 != 18ULL ||
      !check_cavity_stability(3.0, {3.5, 0.2}, {0.15, -0.08})) {
    return 25;
  }
  seam.mix(0xE501ULL, (k4_g3 << 32U) ^ (pet_g5 << 16U) ^ mk_g6);

  // 24 Live Paired Positive/Negative Mutation Controls (RG-3)
  std::size_t dummy_k = 0;
  const std::array<std::array<bool, 2>, 24> pairs = {{
      {check_mstar_scaling(9.0, 11.0, 2.0, 1.25), check_mstar_scaling(9.0, 11.0, 2.0, 1.0)},
      {check_mstar_scaling(1159.0 / 107.0, 1315.0 / 107.0, 351.0 / 107.0, 1.25),
       check_mstar_scaling(500.0 / 107.0, 1315.0 / 107.0, 351.0 / 107.0, 1.25)},
      {9 * 9 * 19 * 19 > 4096, 0 * 25 > 1},
      {0 - 2 + 4 == 2, 0 + 2 + 4 == 2},
      {(20.0 + 5.0) / 20.0 < 3.0, (1.0 + 5.0) / 1.0 < 3.0},
      {1.0 * 0.5 * 2.0 * 3.0 >= 0.0, -1.0 * 0.5 * 2.0 * 3.0 >= 0.0},
      {32.0 - 8.0 >= 0.0, 2.0 - 8.0 >= 0.0},
      {check_rayleigh_m2_stable(1.0, 2.0, 3.0, 6.0), check_rayleigh_m2_stable(1.0, 2.0, 3.0, 7.0)},
      {check_rayleigh_m2_stable(0.0, 1.0, 1.0, 0.0), check_rayleigh_m2_stable(0.0, 1.0, -1.0, 0.0)},
      {C64{-1.0, 0.0}.div(C64{0.0, 2.0}).im > 0.0, C64{-1.0, 0.0}.div(C64{0.0, -1.0}).im > 0.0},
      {std::sqrt(3.0 + std::sqrt(6.0)) < ab3, 3.0 < ab3},
      {k4_64_ram == 48ULL, k4_64_ram == 32ULL},
      {k4_216_ram == 158ULL, k4_216_ram == 150ULL},
      {k4_216_tt == 6ULL, k4_216_tt == 0ULL},
      {tree_walk_count(3, 8) == 543, tree_walk_count(3, 8) == 540},
      {22 * 543 > 6561 + 21 * 256, 20 * 543 > 6561 + 19 * 256},
      {3 * 16 > 45, 3 * 14 > 45},
      {tt_lam <= 2.0 + 1e-10, w14_lam <= 2.0 + 1e-10},
      {heaw_eigs[1] <= 2.0, std::fabs(heaw_eigs[13]) <= 2.0},
      {check_moore_shell(sg_build_hs_hr(2), 0, 4, dummy_k),
       check_moore_shell(sg_build_k4(false), 0, 3, dummy_k)},
      {tr_k4e[3] == 8, tr_k4e[3] == 0},
      {std::fabs(-2.0) <= ab3, std::fabs(3.0) <= ab3},
      {check_cavity_stability(3.0, {3.5, 0.2}, {0.15, -0.08}),
       check_cavity_stability(3.0, {3.5, 0.2}, {5.0, 0.0})},
      {64ULL * 64ULL == 16ULL * 16ULL * 16ULL, 64ULL * 64ULL == 8ULL * 8ULL * 8ULL},
  }};
  std::uint64_t tp = 0ULL;
  std::uint64_t tn = 0ULL;
  std::uint64_t fp = 0ULL;
  std::uint64_t fn_c = 0ULL;
  for (const auto& p : pairs) {
    if (p[0]) {
      ++tp;
    } else {
      ++fn_c;
    }
    if (!p[1]) {
      ++tn;
    } else {
      ++fp;
    }
  }
  if (tp != 24ULL || tn != 24ULL || fp != 0ULL || fn_c != 0ULL) {
    return 26;
  }
  seam.mix(0xE600ULL, (tp << 32U) ^ (tn << 16U) ^ (fp << 8U) ^ fn_c);
  out_xor = seam.xor_digest;
  out_fnv = seam.fnv_digest;
  return 0;
}

// =============================================================================
// Open Problems 1-3 Deterministic Cross-Plane Verification Suite (SEAM_P21_OP)
// =============================================================================

constexpr std::size_t OP_MAX_N = 20;

struct OpCubicGraph {
  std::size_t n = 0;
  std::array<std::array<std::size_t, 3>, OP_MAX_N> nbr{};
};

bool op_cholesky_pd(const std::array<std::array<double, OP_MAX_N>, OP_MAX_N>& mat, std::size_t n) {
  std::array<std::array<double, OP_MAX_N>, OP_MAX_N> l{};
  for (std::size_t i = 0; i < n; ++i) {
    for (std::size_t j = 0; j <= i; ++j) {
      double s = mat[i][j];
      for (std::size_t k = 0; k < j; ++k) {
        s -= l[i][k] * l[j][k];
      }
      if (i == j) {
        if (!(s > 0.0) || !std::isfinite(s)) {
          return false;
        }
        l[i][j] = std::sqrt(s);
      } else {
        l[i][j] = s / l[j][j];
      }
    }
  }
  return true;
}

std::array<bool, 2> op_check_cubic_bounds(const OpCubicGraph& g, double bound) {
  const double shift = 3.0 / static_cast<double>(g.n);
  std::array<std::array<double, OP_MAX_N>, OP_MAX_N> mp{};
  std::array<std::array<double, OP_MAX_N>, OP_MAX_N> mn{};
  for (std::size_t i = 0; i < g.n; ++i) {
    for (std::size_t j = 0; j < g.n; ++j) {
      mp[i][j] = shift;
      mn[i][j] = -shift;
    }
    mp[i][i] += bound;
    mn[i][i] += bound;
    for (std::size_t k = 0; k < 3; ++k) {
      const std::size_t j = g.nbr[i][k];
      mp[i][j] -= 1.0;
      mn[i][j] += 1.0;
    }
  }
  return {op_cholesky_pd(mp, g.n), op_cholesky_pd(mn, g.n)};
}

bool op_is_connected(const OpCubicGraph& g) {
  std::array<bool, OP_MAX_N> seen{};
  std::array<std::size_t, OP_MAX_N> stack{};
  std::size_t top = 0;
  seen[0] = true;
  stack[top++] = 0;
  std::size_t cnt = 1;
  while (top > 0) {
    const std::size_t u = stack[--top];
    for (std::size_t k = 0; k < 3; ++k) {
      const std::size_t v = g.nbr[u][k];
      if (!seen[v]) {
        seen[v] = true;
        ++cnt;
        stack[top++] = v;
      }
    }
  }
  return cnt == g.n;
}

bool op_is_bipartite(const OpCubicGraph& g) {
  std::array<int, OP_MAX_N> color{};
  std::array<std::size_t, OP_MAX_N> stack{};
  for (std::size_t start = 0; start < g.n; ++start) {
    if (color[start] != 0) {
      continue;
    }
    color[start] = 1;
    std::size_t top = 0;
    stack[top++] = start;
    while (top > 0) {
      const std::size_t u = stack[--top];
      const int cu = color[u];
      for (std::size_t k = 0; k < 3; ++k) {
        const std::size_t v = g.nbr[u][k];
        if (color[v] == 0) {
          color[v] = -cu;
          stack[top++] = v;
        } else if (color[v] == cu) {
          return false;
        }
      }
    }
  }
  return true;
}

bool op_check_simple_symm(const OpCubicGraph& g) {
  std::array<std::array<std::int64_t, OP_MAX_N>, OP_MAX_N> mat{};
  for (std::size_t i = 0; i < g.n; ++i) {
    const std::size_t a = g.nbr[i][0];
    const std::size_t b = g.nbr[i][1];
    const std::size_t c = g.nbr[i][2];
    if (a == b || a == c || b == c) {
      return false;
    }
    for (std::size_t k = 0; k < 3; ++k) {
      const std::size_t j = g.nbr[i][k];
      if (j >= g.n || j == i) {
        return false;
      }
      mat[i][j] += 1;
    }
  }
  for (std::size_t i = 0; i < g.n; ++i) {
    std::int64_t deg = 0;
    for (std::size_t j = 0; j < g.n; ++j) {
      if (mat[i][j] != mat[j][i] || (mat[i][j] != 0 && mat[i][j] != 1)) {
        return false;
      }
      deg += mat[i][j];
    }
    if (deg != 3) {
      return false;
    }
  }
  return true;
}

struct OpPermList {
  std::size_t len = 0;
  std::array<std::array<std::size_t, 4>, 24> perms{};
};

void op_gen_perms_rec(std::size_t k, std::size_t r, std::array<std::size_t, 4>& a,
                      OpPermList& out) {
  if (k == r) {
    out.perms[out.len++] = a;
    return;
  }
  for (std::size_t i = k; i < r; ++i) {
    const std::size_t tmp = a[k];
    a[k] = a[i];
    a[i] = tmp;
    op_gen_perms_rec(k + 1, r, a, out);
    a[i] = a[k];
    a[k] = tmp;
  }
}

OpPermList op_gen_perms(std::size_t r) {
  OpPermList out{};
  std::array<std::size_t, 4> a = {0, 1, 2, 3};
  op_gen_perms_rec(0, r, a, out);
  return out;
}

struct OpCensusRes {
  std::uint64_t conn = 0;
  std::uint64_t ram = 0;
  std::uint64_t pos_fail = 0;
  std::uint64_t neg_fail = 0;
};

OpCensusRes op_k4_lift_census(std::size_t r,
                              const std::array<std::array<std::size_t, 4>, 5>& reps,
                              const std::array<std::uint64_t, 5>& weights,
                              std::size_t n_reps) {
  const OpPermList perms = op_gen_perms(r);
  const double bound = std::sqrt(8.0) + 1.0e-11;
  OpCensusRes res{};
  OpCubicGraph g{};
  g.n = 4 * r;
  std::array<std::size_t, OP_MAX_N> deg{};
  for (std::size_t ri = 0; ri < n_reps; ++ri) {
    const auto& p1 = reps[ri];
    const std::uint64_t w = weights[ri];
    for (std::size_t i2 = 0; i2 < perms.len; ++i2) {
      const auto& p2 = perms.perms[i2];
      for (std::size_t i3 = 0; i3 < perms.len; ++i3) {
        const auto& p3 = perms.perms[i3];
        deg.fill(0);
        auto add_e = [&](std::size_t a, std::size_t b) {
          g.nbr[a][deg[a]++] = b;
          g.nbr[b][deg[b]++] = a;
        };
        for (std::size_t s = 0; s < r; ++s) {
          add_e(s, r + s);
          add_e(s, 2 * r + s);
          add_e(s, 3 * r + s);
          add_e(r + s, 2 * r + p1[s]);
          add_e(r + s, 3 * r + p2[s]);
          add_e(2 * r + s, 3 * r + p3[s]);
        }
        if (op_is_connected(g)) {
          res.conn += w;
          const auto bnd = op_check_cubic_bounds(g, bound);
          if (!bnd[0]) {
            res.pos_fail += w;
          }
          if (!bnd[1]) {
            res.neg_fail += w;
          }
          if (bnd[0] && bnd[1]) {
            res.ram += w;
          }
        }
      }
    }
  }
  return res;
}

C64 op_cdet_4x4(std::array<std::array<C64, 4>, 4> a) {
  C64 det = {1.0, 0.0};
  for (std::size_t i = 0; i < 4; ++i) {
    std::size_t piv = i;
    double best = a[i][i].norm();
    for (std::size_t r = i + 1; r < 4; ++r) {
      const double v = a[r][i].norm();
      if (v > best) {
        best = v;
        piv = r;
      }
    }
    if (best == 0.0) {
      return {0.0, 0.0};
    }
    if (piv != i) {
      const auto tmp = a[i];
      a[i] = a[piv];
      a[piv] = tmp;
      det = {-det.re, -det.im};
    }
    det = det.mul(a[i][i]);
    const C64 d = a[i][i];
    for (std::size_t r = i + 1; r < 4; ++r) {
      const C64 f = a[r][i].div(d);
      for (std::size_t c = i; c < 4; ++c) {
        a[r][c] = a[r][c].sub(f.mul(a[i][c]));
      }
    }
  }
  return det;
}

using OpIntMat = std::array<std::array<std::int64_t, OP_MAX_N>, OP_MAX_N>;
using OpCMat = std::array<std::array<C64, OP_MAX_N>, OP_MAX_N>;

OpIntMat op_mm_int(const OpIntMat& a, const OpIntMat& b, std::size_t n) {
  OpIntMat c{};
  for (std::size_t i = 0; i < n; ++i) {
    for (std::size_t k = 0; k < n; ++k) {
      const std::int64_t aik = a[i][k];
      if (aik == 0) {
        continue;
      }
      for (std::size_t j = 0; j < n; ++j) {
        c[i][j] += aik * b[k][j];
      }
    }
  }
  return c;
}

bool op_cinv(const OpCMat& mat, std::size_t n, OpCMat& inv) {
  std::array<std::array<C64, 2 * OP_MAX_N>, OP_MAX_N> aug{};
  for (std::size_t i = 0; i < n; ++i) {
    for (std::size_t j = 0; j < n; ++j) {
      aug[i][j] = mat[i][j];
      aug[i][n + j] = (i == j) ? C64{1.0, 0.0} : C64{0.0, 0.0};
    }
  }
  for (std::size_t i = 0; i < n; ++i) {
    std::size_t piv = i;
    double best = aug[i][i].norm();
    for (std::size_t r = i + 1; r < n; ++r) {
      const double v = aug[r][i].norm();
      if (v > best) {
        best = v;
        piv = r;
      }
    }
    if (best <= 1.0e-15) {
      return false;
    }
    if (piv != i) {
      const auto tmp = aug[i];
      aug[i] = aug[piv];
      aug[piv] = tmp;
    }
    const C64 d = aug[i][i];
    for (std::size_t c = 0; c < 2 * n; ++c) {
      aug[i][c] = aug[i][c].div(d);
    }
    for (std::size_t r = 0; r < n; ++r) {
      if (r != i) {
        const C64 f = aug[r][i];
        for (std::size_t c = 0; c < 2 * n; ++c) {
          aug[r][c] = aug[r][c].sub(f.mul(aug[i][c]));
        }
      }
    }
  }
  for (std::size_t i = 0; i < n; ++i) {
    for (std::size_t j = 0; j < n; ++j) {
      inv[i][j] = aug[i][n + j];
    }
  }
  return true;
}

OpCMat op_cmm(const OpCMat& a, const OpCMat& b, std::size_t n) {
  OpCMat c{};
  for (std::size_t i = 0; i < n; ++i) {
    for (std::size_t k = 0; k < n; ++k) {
      const C64 aik = a[i][k];
      for (std::size_t j = 0; j < n; ++j) {
        c[i][j] = c[i][j].add(aik.mul(b[k][j]));
      }
    }
  }
  return c;
}

C64 op_ctrace(const OpCMat& a, std::size_t n) {
  C64 s = {0.0, 0.0};
  for (std::size_t i = 0; i < n; ++i) {
    s = s.add(a[i][i]);
  }
  return s;
}

bool op_resolvent(const OpCMat& h, std::size_t n, C64 z, OpCMat& out) {
  OpCMat m = h;
  for (std::size_t i = 0; i < n; ++i) {
    m[i][i] = m[i][i].sub(z);
  }
  return op_cinv(m, n, out);
}

C64 op_kesten_mckay_d3(C64 z) {
  const C64 z2 = z.mul(z);
  C64 sq = z2.sub({8.0, 0.0}).csqrt();
  if (sq.im < 0.0) {
    sq = {-sq.re, -sq.im};
  }
  const C64 denom = C64{2.0, 0.0}.mul(C64{9.0, 0.0}.sub(z2));
  const C64 neg_z = {-z.re, -z.im};
  const C64 c1 = neg_z.add(C64{3.0, 0.0}.mul(sq)).div(denom);
  if (c1.im >= 0.0) {
    return c1;
  }
  return neg_z.sub(C64{3.0, 0.0}.mul(sq)).div(denom);
}

int run_op123_suite(std::uint64_t& op_xor, std::uint64_t& op_fnv) {
  SeamAccumulator seam;

  const std::array<std::array<std::size_t, 4>, 5> reps2 = {{{0, 1, 2, 3}, {1, 0, 2, 3}, {}, {}, {}}};
  const std::array<std::uint64_t, 5> w2 = {1, 1, 0, 0, 0};
  const std::array<std::array<std::size_t, 4>, 5> reps3 = {{{0, 1, 2, 3}, {1, 0, 2, 3}, {1, 2, 0, 3}, {}, {}}};
  const std::array<std::uint64_t, 5> w3 = {1, 3, 2, 0, 0};
  const std::array<std::array<std::size_t, 4>, 5> reps4 = {{
      {0, 1, 2, 3}, {1, 0, 2, 3}, {1, 0, 3, 2}, {1, 2, 0, 3}, {1, 2, 3, 0},
  }};
  const std::array<std::uint64_t, 5> w4 = {1, 6, 3, 8, 6};

  const OpCensusRes c2 = op_k4_lift_census(2, reps2, w2, 2);
  const OpCensusRes c3 = op_k4_lift_census(3, reps3, w3, 3);
  const OpCensusRes c4 = op_k4_lift_census(4, reps4, w4, 5);
  if (c2.conn != 7ULL || c2.ram != 6ULL || c2.pos_fail != 0ULL || c2.neg_fail != 1ULL ||
      c3.conn != 194ULL || c3.ram != 158ULL || c3.pos_fail != 0ULL || c3.neg_fail != 36ULL ||
      c4.conn != 12858ULL || c4.ram != 11808ULL || c4.pos_fail != 0ULL || c4.neg_fail != 1050ULL) {
    return 41;
  }
  if (!(c3.ram * c2.conn < c2.ram * c3.conn && c2.ram * c4.conn < c4.ram * c2.conn)) {
    return 42;
  }
  seam.mix(0x0F100002ULL, (c2.conn << 32U) ^ (c2.ram << 16U) ^ (c2.pos_fail << 8U) ^ c2.neg_fail);
  seam.mix(0x0F100003ULL, (c3.conn << 32U) ^ (c3.ram << 16U) ^ (c3.pos_fail << 8U) ^ c3.neg_fail);
  seam.mix(0x0F100004ULL, (c4.conn << 32U) ^ (c4.ram << 16U) ^ (c4.pos_fail << 8U) ^ c4.neg_fail);

  constexpr double kPi = 3.141592653589793238462643383279502884;
  const double x_edge = std::sqrt(8.0);
  const std::array<std::uint64_t, 5> rs = {2, 3, 4, 5, 6};
  std::uint64_t twist_mask = 0ULL;
  for (std::size_t idx = 0; idx < 5; ++idx) {
    const double theta = (2.0 * kPi) / static_cast<double>(rs[idx]);
    const double c = std::cos(theta);
    const double s = std::sin(theta);
    const double g_val = 3.0 * x_edge - 7.0 - 4.0 * c;
    const double g_cubic = x_edge * x_edge * x_edge - x_edge * x_edge - 5.0 * x_edge + 1.0 - 4.0 * c;
    if (std::fabs(g_val - g_cubic) >= 1.0e-12) {
      return 43;
    }
    const double expected_det = (x_edge + 1.0) * g_cubic;
    const C64 neg1 = {-1.0, 0.0};
    const C64 xd = {x_edge, 0.0};
    const std::array<std::array<C64, 4>, 4> mat = {{
        {{xd, C64{-c, -s}, neg1, neg1}},
        {{C64{-c, s}, xd, neg1, neg1}},
        {{neg1, neg1, xd, neg1}},
        {{neg1, neg1, neg1, xd}},
    }};
    const C64 det = op_cdet_4x4(mat);
    if (std::fabs(det.re - expected_det) >= 1.0e-11 || std::fabs(det.im) >= 1.0e-11) {
      return 44;
    }
    if (g_val > 0.0) {
      twist_mask |= (1ULL << idx);
    }
  }
  if (twist_mask != 0x0fULL) {
    return 45;
  }
  seam.mix(0x0F110000ULL, twist_mask);

  OpCubicGraph gr5{};
  gr5.n = 20;
  gr5.nbr = {{
      {5, 10, 15}, {6, 11, 16}, {7, 12, 17}, {8, 13, 18}, {9, 14, 19},
      {0, 11, 15}, {1, 10, 17}, {2, 13, 16}, {3, 12, 19}, {4, 14, 18},
      {0, 6, 15},  {1, 5, 16},  {2, 8, 17},  {3, 7, 18},  {4, 9, 19},
      {0, 5, 10},  {1, 7, 11},  {2, 6, 12},  {3, 9, 13},  {4, 8, 14},
  }};
  const std::array<std::int64_t, 20> v5 = {
      -5, -3, 0, 3, 5, -5, -3, 0, 3, 5, -5, -4, 1, 2, 5, -5, -2, -1, 4, 5,
  };
  if (!op_check_simple_symm(gr5) || !op_is_connected(gr5)) {
    return 46;
  }
  std::int64_t sum_v5 = 0;
  std::int64_t v5_norm2 = 0;
  std::int64_t v5_av = 0;
  for (std::size_t i = 0; i < 20; ++i) {
    sum_v5 += v5[i];
    v5_norm2 += v5[i] * v5[i];
    std::int64_t av = 0;
    for (std::size_t k = 0; k < 3; ++k) {
      av += v5[gr5.nbr[i][k]];
    }
    v5_av += v5[i] * av;
  }
  const auto r5_bnd = op_check_cubic_bounds(gr5, std::sqrt(8.0) + 1.0e-11);
  if (sum_v5 != 0 || v5_av != 790 || v5_norm2 != 278 ||
      !(v5_av * v5_av > 8 * v5_norm2 * v5_norm2) || r5_bnd[0] || !r5_bnd[1]) {
    return 47;
  }
  seam.mix(0x0F120005ULL,
           (static_cast<std::uint64_t>(v5_av) << 32U) ^
               (static_cast<std::uint64_t>(v5_norm2) << 1U) ^ 1ULL);

  std::uint64_t op2_orders = 0ULL;
  for (std::uint64_t n = 16; n <= 64; n += 2) {
    if (!(5ULL * n - 27ULL > 4ULL * (n - 3ULL))) {
      return 48;
    }
    op2_orders += 1ULL;
  }
  if (op2_orders != 25ULL) {
    return 49;
  }
  seam.mix(0x0F200000ULL, op2_orders);

  OpCubicGraph g16{};
  g16.n = 16;
  g16.nbr = {{
      {3, 8, 14},  {2, 3, 4},   {1, 3, 13},  {0, 1, 2},
      {1, 5, 6},   {4, 10, 11}, {4, 8, 9},   {9, 11, 15},
      {0, 6, 9},   {6, 7, 8},   {5, 11, 13}, {5, 7, 10},
      {13, 14, 15},{2, 10, 12}, {0, 12, 15}, {7, 12, 14},
      {0, 0, 0},   {0, 0, 0},   {0, 0, 0},   {0, 0, 0},
  }};
  const std::array<std::int64_t, OP_MAX_N> v16 = {
      0, 0, -1, -1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  };

  OpCubicGraph g18{};
  g18.n = 18;
  g18.nbr = {{
      {6, 7, 16},  {12, 13, 17},{14, 15, 17},{5, 7, 12},
      {5, 8, 9},   {3, 4, 14},  {0, 7, 11},  {0, 3, 6},
      {4, 9, 16},  {4, 8, 10},  {9, 11, 13}, {6, 10, 15},
      {1, 3, 13},  {1, 10, 12}, {2, 5, 15},  {2, 11, 14},
      {0, 8, 17},  {1, 2, 16},  {0, 0, 0},   {0, 0, 0},
  }};
  const std::array<std::int64_t, OP_MAX_N> v18 = {
      -3, -1, 1, -3, 2, 3, -4, -2, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  };

  OpCubicGraph g20{};
  g20.n = 20;
  g20.nbr = {{
      {10, 12, 16},{15, 17, 18},{3, 5, 18},  {2, 10, 17},
      {5, 6, 19},  {2, 4, 11},  {4, 7, 8},   {6, 11, 12},
      {6, 9, 13},  {8, 15, 19}, {0, 3, 11},  {5, 7, 10},
      {0, 7, 13},  {8, 12, 14}, {13, 15, 16},{1, 9, 14},
      {0, 14, 17}, {1, 3, 16},  {1, 2, 19},  {4, 9, 18},
  }};
  const std::array<std::int64_t, OP_MAX_N> v20 = {
      0, 1, 0, 0, 0, -1, 0, -1, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0,
  };

  const std::array<OpCubicGraph, 3> g_list = {g16, g18, g20};
  const std::array<std::array<std::int64_t, OP_MAX_N>, 3> v_list = {v16, v18, v20};
  const std::array<std::int64_t, 3> exp_vv = {6, 78, 6};
  const std::array<std::int64_t, 3> exp_av = {-2, 110, 0};
  const double sqrt5 = std::sqrt(5.0);

  for (std::size_t idx = 0; idx < 3; ++idx) {
    const auto& g = g_list[idx];
    const auto& vw = v_list[idx];
    const std::size_t n = g.n;
    if (!op_check_simple_symm(g) || !op_is_connected(g) || op_is_bipartite(g)) {
      return 50;
    }
    OpIntMat a{};
    for (std::size_t i = 0; i < n; ++i) {
      for (std::size_t k = 0; k < 3; ++k) {
        a[i][g.nbr[i][k]] = 1;
      }
    }
    const OpIntMat a2 = op_mm_int(a, a, n);
    const OpIntMat a3 = op_mm_int(a2, a, n);
    const OpIntMat a4 = op_mm_int(a2, a2, n);
    std::int64_t tr2 = 0;
    std::int64_t tr4 = 0;
    for (std::size_t i = 0; i < n; ++i) {
      tr2 += a2[i][i];
      tr4 += a4[i][i];
    }
    if (tr2 != 3 * static_cast<std::int64_t>(n) || tr4 != 15 * static_cast<std::int64_t>(n)) {
      return 51;
    }
    OpIntMat lhs{};
    OpIntMat rhs{};
    for (std::size_t i = 0; i < n; ++i) {
      for (std::size_t j = 0; j < n; ++j) {
        const std::int64_t id = (i == j) ? 1 : 0;
        if (n == 16) {
          lhs[i][j] = a3[i][j] - 3 * a2[i][j] - a[i][j] + 3 * id;
          rhs[i][j] = a2[i][j] - 5 * id;
        } else if (n == 18) {
          lhs[i][j] = a3[i][j] - 2 * a2[i][j] - 3 * a[i][j];
          rhs[i][j] = a4[i][j] - 8 * a2[i][j] + 15 * id;
        } else {
          lhs[i][j] = a3[i][j] - 2 * a2[i][j] - 5 * a[i][j] + 6 * id;
          rhs[i][j] = a3[i][j] - 5 * a[i][j];
        }
      }
    }
    const OpIntMat prod = op_mm_int(lhs, rhs, n);
    for (std::size_t i = 0; i < n; ++i) {
      for (std::size_t j = 0; j < n; ++j) {
        if (prod[i][j] != 0) {
          return 52;
        }
      }
    }
    std::int64_t sum_v = 0;
    std::int64_t vv = 0;
    std::int64_t av_dot = 0;
    for (std::size_t i = 0; i < n; ++i) {
      sum_v += vw[i];
      vv += vw[i] * vw[i];
      std::int64_t av = 0;
      std::int64_t a2v = 0;
      for (std::size_t j = 0; j < n; ++j) {
        av += a[i][j] * vw[j];
        a2v += a2[i][j] * vw[j];
      }
      if (a2v != 5 * vw[i]) {
        return 53;
      }
      av_dot += vw[i] * av;
    }
    if (sum_v != 0 || vv != exp_vv[idx] || av_dot != exp_av[idx]) {
      return 54;
    }
    const auto up = op_check_cubic_bounds(g, sqrt5 + 1.0e-11);
    const auto dn = op_check_cubic_bounds(g, sqrt5 - 1.0e-6);
    if (!up[0] || !up[1] || dn[0] || dn[1]) {
      return 55;
    }
    seam.mix(0x0F210000ULL + static_cast<std::uint64_t>(n),
             (static_cast<std::uint64_t>(tr4) << 32U) ^
                 (static_cast<std::uint64_t>(vv) << 16U) ^
                 (static_cast<std::uint64_t>(av_dot) & 0xffffULL));
  }

  OpCMat h_k4{};
  for (std::size_t i = 0; i < 4; ++i) {
    for (std::size_t j = 0; j < 4; ++j) {
      h_k4[i][j] = (i != j) ? C64{1.0, 0.0} : C64{0.0, 0.0};
    }
  }
  const double theta5 = 2.0 * kPi / 5.0;
  OpCMat h_twist = h_k4;
  h_twist[0][1] = {std::cos(theta5), std::sin(theta5)};
  h_twist[1][0] = {std::cos(theta5), -std::sin(theta5)};
  OpCMat h_g16{};
  for (std::size_t i = 0; i < 16; ++i) {
    for (std::size_t k = 0; k < 3; ++k) {
      h_g16[i][g16.nbr[i][k]] = {1.0, 0.0};
    }
  }
  const std::array<std::size_t, 3> h_dims = {4, 4, 16};
  const C64 z1 = {2.6, 0.05};
  const C64 z2 = {2.5, 0.15};
  const C64 z3 = {-2.6, 0.10};
  const C64 z4 = {0.3, 0.25};
  const C64 dz = z1.sub(z2);
  std::uint64_t ward_checks = 0ULL;

  for (std::size_t hi = 0; hi < 3; ++hi) {
    const OpCMat& h = (hi == 0) ? h_k4 : ((hi == 1) ? h_twist : h_g16);
    const std::size_t n = h_dims[hi];
    OpCMat g1{};
    OpCMat g2{};
    OpCMat g3{};
    OpCMat g4{};
    if (!op_resolvent(h, n, z1, g1) || !op_resolvent(h, n, z2, g2) ||
        !op_resolvent(h, n, z3, g3) || !op_resolvent(h, n, z4, g4)) {
      return 56;
    }
    OpCMat hz1 = h;
    for (std::size_t i = 0; i < n; ++i) {
      hz1[i][i] = hz1[i][i].sub(z1);
    }
    const OpCMat pr = op_cmm(hz1, g1, n);
    const OpCMat pl = op_cmm(g1, hz1, n);
    for (std::size_t i = 0; i < n; ++i) {
      for (std::size_t j = 0; j < n; ++j) {
        const C64 id = (i == j) ? C64{1.0, 0.0} : C64{0.0, 0.0};
        if (pr[i][j].sub(id).norm() >= 1.0e-11 || pl[i][j].sub(id).norm() >= 1.0e-11) {
          return 57;
        }
      }
    }
    ward_checks += 1ULL;

    const OpCMat g12 = op_cmm(g1, g2, n);
    for (std::size_t i = 0; i < n; ++i) {
      for (std::size_t j = 0; j < n; ++j) {
        if (g1[i][j].sub(g2[i][j]).sub(dz.mul(g12[i][j])).norm() >= 1.0e-11) {
          return 58;
        }
      }
    }
    ward_checks += 1ULL;

    double total_sq = 0.0;
    for (std::size_t j = 0; j < n; ++j) {
      double row_sq = 0.0;
      for (std::size_t k = 0; k < n; ++k) {
        row_sq += g1[j][k].re * g1[j][k].re + g1[j][k].im * g1[j][k].im;
      }
      total_sq += row_sq;
      if (std::fabs(row_sq - g1[j][j].im / z1.im) >= 1.0e-11) {
        return 59;
      }
    }
    const C64 m1 = op_ctrace(g1, n).div({static_cast<double>(n), 0.0});
    if (std::fabs(total_sq / static_cast<double>(n) - m1.im / z1.im) >= 1.0e-11) {
      return 60;
    }
    ward_checks += 2ULL;

    const OpCMat g13 = op_cmm(g1, g3, n);
    const OpCMat g23 = op_cmm(g2, g3, n);
    const OpCMat g123 = op_cmm(g12, g3, n);
    const C64 rhs3 = op_ctrace(g13, n).sub(op_ctrace(g23, n)).div(dz);
    if (op_ctrace(g123, n).sub(rhs3).norm() >= 1.0e-11) {
      return 61;
    }
    const OpCMat g134 = op_cmm(g13, g4, n);
    const OpCMat g234 = op_cmm(g23, g4, n);
    const OpCMat g1234 = op_cmm(g123, g4, n);
    const C64 rhs4 = op_ctrace(g134, n).sub(op_ctrace(g234, n)).div(dz);
    if (op_ctrace(g1234, n).sub(rhs4).norm() >= 1.0e-11) {
      return 62;
    }
    ward_checks += 2ULL;
  }

  OpCMat g16_out{};
  OpCMat g16_in{};
  if (!op_resolvent(h_g16, 16, {2.6, 0.05}, g16_out) ||
      !op_resolvent(h_g16, 16, {3.0, 0.05}, g16_in)) {
    return 63;
  }
  const double pole_floor = 1.0 / (16.0 * 0.05);
  const double im_out = op_ctrace(g16_out, 16).im / 16.0;
  const double im_in = op_ctrace(g16_in, 16).im / 16.0;
  if (!(im_out < pole_floor && im_in >= pole_floor)) {
    return 64;
  }
  ward_checks += 2ULL;
  if (ward_checks != 20ULL) {
    return 65;
  }
  seam.mix(0x0F300000ULL, (3ULL << 32U) ^ ward_checks);

  const C64 z_prob = {2.86, 0.05};
  const C64 m_km = op_kesten_mckay_d3(z_prob);
  const C64 m_det = C64{11.0 / 12.0, 0.0}.mul(m_km).add(
      C64{1.0 / 12.0, 0.0}.div(C64{3.0, 0.0}.sub(z_prob)));
  const double thr_12 = 1.0 / (12.0 * 0.05);
  const double eps_edge = thr_12 - m_det.im;
  const double eps_mid = 0.20;
  if (!(eps_edge > 1.0)) {
    return 66;
  }
  const OpPermList perms3 = op_gen_perms(3);
  std::uint64_t edge_hits = 0ULL;
  std::uint64_t mid_hits = 0ULL;
  std::array<double, 4> moments = {0.0, 0.0, 0.0, 0.0};
  for (std::size_t ri = 0; ri < 3; ++ri) {
    const auto& p1 = reps3[ri];
    const std::uint64_t w = w3[ri];
    for (std::size_t i2 = 0; i2 < perms3.len; ++i2) {
      const auto& p2 = perms3.perms[i2];
      for (std::size_t i3 = 0; i3 < perms3.len; ++i3) {
        const auto& p3 = perms3.perms[i3];
        OpCMat h12{};
        auto set_e = [&](std::size_t a, std::size_t b) {
          h12[a][b] = {1.0, 0.0};
          h12[b][a] = {1.0, 0.0};
        };
        for (std::size_t s = 0; s < 3; ++s) {
          set_e(s, 3 + s);
          set_e(s, 6 + s);
          set_e(s, 9 + s);
          set_e(3 + s, 6 + p1[s]);
          set_e(3 + s, 9 + p2[s]);
          set_e(6 + s, 9 + p3[s]);
        }
        OpCMat g12{};
        if (!op_resolvent(h12, 12, z_prob, g12)) {
          return 67;
        }
        const C64 m = op_ctrace(g12, 12).div({12.0, 0.0});
        if (m.im >= thr_12) {
          edge_hits += w;
        }
        const double d = m.sub(m_det).norm();
        if (d >= eps_mid) {
          mid_hits += w;
        }
        const double wf = static_cast<double>(w);
        const double d2 = d * d;
        double dp = d2;
        for (std::size_t pi = 0; pi < 4; ++pi) {
          moments[pi] += wf * dp;
          dp *= d2;
        }
      }
    }
  }
  if (edge_hits != 0ULL || mid_hits != 114ULL) {
    return 68;
  }
  const double p_mid = static_cast<double>(mid_hits) / 216.0;
  for (std::size_t pi = 0; pi < 4; ++pi) {
    const double mom = moments[pi] / 216.0;
    const double em = std::pow(eps_mid, static_cast<double>(2 * (pi + 1)));
    const double ee = std::pow(eps_edge, static_cast<double>(2 * (pi + 1)));
    if (!(p_mid <= mom / em + 1.0e-12 && mom / ee < 1.0)) {
      return 69;
    }
  }
  seam.mix(0x0F310000ULL, (216ULL << 32U) ^ (mid_hits << 16U) ^ (edge_hits << 8U) ^ 4ULL);
  op_xor = seam.xor_digest;
  op_fnv = seam.fnv_digest;
  return 0;
}

std::array<std::int64_t, 3> ed3_charpoly2(const std::array<std::array<std::int64_t, 2>, 2>& m) {
  const std::int64_t tr = m[0][0] + m[1][1];
  const std::int64_t det = m[0][0] * m[1][1] - m[0][1] * m[1][0];
  return {det, -tr, 1};
}

std::uint64_t ed3_count_cycles_3x3(const std::array<std::array<std::int64_t, 3>, 3>& m) {
  std::uint64_t cnt = 0ULL;
  for (std::size_t i = 0; i < 3; ++i) {
    for (std::size_t j = i + 1; j < 3; ++j) {
      if (m[i][j] != 0 && m[j][i] != 0) {
        cnt += 1ULL;
      }
    }
  }
  if (m[0][1] != 0 && m[1][2] != 0 && m[2][0] != 0) {
    cnt += 1ULL;
  }
  if (m[0][2] != 0 && m[2][1] != 0 && m[1][0] != 0) {
    cnt += 1ULL;
  }
  return cnt;
}

template <std::size_t N>
bool ed3_cube_diag_stats(
    const std::array<std::array<std::size_t, 3>, N>& adj,
    std::uint64_t& tr3_out,
    std::uint64_t& pos_out,
    std::uint64_t& zero_out) {
  std::array<std::array<std::uint64_t, N>, N> a{};
  for (std::size_t i = 0; i < N; ++i) {
    for (std::size_t s = 0; s < 3; ++s) {
      const std::size_t j = adj[i][s];
      if (j >= N || j == i) {
        return false;
      }
      a[i][j] += 1ULL;
    }
  }
  for (std::size_t i = 0; i < N; ++i) {
    std::uint64_t deg = 0ULL;
    for (std::size_t j = 0; j < N; ++j) {
      if (a[i][j] != a[j][i] || a[i][j] > 1ULL) {
        return false;
      }
      deg += a[i][j];
    }
    if (deg != 3ULL) {
      return false;
    }
  }
  std::array<bool, N> seen{};
  std::array<std::size_t, N> queue{};
  std::size_t head = 0U;
  std::size_t tail = 0U;
  seen[0] = true;
  queue[tail++] = 0U;
  while (head < tail) {
    const std::size_t u = queue[head++];
    for (std::size_t s = 0; s < 3; ++s) {
      const std::size_t v = adj[u][s];
      if (!seen[v]) {
        seen[v] = true;
        queue[tail++] = v;
      }
    }
  }
  if (tail != N) {
    return false;
  }
  std::array<std::array<std::uint64_t, N>, N> a2{};
  for (std::size_t i = 0; i < N; ++i) {
    for (std::size_t j = 0; j < N; ++j) {
      std::uint64_t s = 0ULL;
      for (std::size_t k = 0; k < N; ++k) {
        s += a[i][k] * a[k][j];
      }
      a2[i][j] = s;
    }
  }
  tr3_out = 0ULL;
  pos_out = 0ULL;
  zero_out = 0ULL;
  for (std::size_t i = 0; i < N; ++i) {
    std::uint64_t d3 = 0ULL;
    for (std::size_t k = 0; k < N; ++k) {
      d3 += a2[i][k] * a[k][i];
    }
    tr3_out += d3;
    if (d3 > 0ULL) {
      pos_out += 1ULL;
    } else {
      zero_out += 1ULL;
    }
  }
  return true;
}

void ed3_b7_grid_sweep(
    double log10_hi_abs,
    double decades,
    std::size_t n_pts,
    std::uint64_t& fails_out,
    double& max_cit_res_out) {
  const double s_val = std::sqrt(3.5 * 3.5 - 8.0);
  fails_out = 0ULL;
  max_cit_res_out = 0.0;
  for (std::size_t k = 0; k < n_pts; ++k) {
    const double u = (static_cast<double>(k) + 0.5) / static_cast<double>(n_pts);
    const double t = log10_hi_abs + decades * u;
    const double ev = std::pow(10.0, -t);
    const double dn = (-s_val + std::sqrt(s_val * s_val + 8.0 * ev)) / 4.0;
    const double dc = 2.0 * ev / (s_val * (1.0 + std::sqrt(1.0 + 8.0 * ev / (s_val * s_val))));
    if (std::fabs(dn - dc) / std::fabs(dc) > 1e-4) {
      fails_out += 1ULL;
    }
    const double res = std::fabs(2.0 * dc * dc + s_val * dc - ev) / ev;
    if (res > max_cit_res_out) {
      max_cit_res_out = res;
    }
  }
}

int run_ed3_suite(std::uint64_t& out_xor, std::uint64_t& out_fnv) {
  SeamAccumulator seam{};

  // E3-1 (ERR-SGI-04)
  const std::array<std::array<std::int64_t, 2>, 2> b1 = {{{0, 0}, {0, 2}}};
  const std::array<std::array<std::int64_t, 2>, 2> b2 = {{{1, 1}, {-1, 1}}};
  const auto cp_b1 = ed3_charpoly2(b1);
  const auto cp_b2 = ed3_charpoly2(b2);
  const std::array<std::int64_t, 3> ret_half = {
      (cp_b1[0] + cp_b2[0]) / 2, (cp_b1[1] + cp_b2[1]) / 2, (cp_b1[2] + cp_b2[2]) / 2};
  const std::int64_t ret_disc = ret_half[1] * ret_half[1] - 4 * ret_half[2] * ret_half[0];
  const std::int64_t ret_eval1 = ret_half[2] + ret_half[1] + ret_half[0];
  if (ret_half[0] != 1 || ret_half[1] != -2 || ret_half[2] != 1 || ret_disc != 0 || ret_eval1 != 0) {
    return 61;
  }

  const std::array<std::array<std::int64_t, 2>, 2> a0 = {{{0, 0}, {0, 0}}};
  const std::array<std::array<std::int64_t, 2>, 2> a1 = {{{2, 0}, {0, 2}}};
  const auto cp_a0 = ed3_charpoly2(a0);
  const auto cp_a1 = ed3_charpoly2(a1);
  const std::array<std::int64_t, 3> sym_half = {
      (cp_a0[0] + cp_a1[0]) / 2, (cp_a0[1] + cp_a1[1]) / 2, (cp_a0[2] + cp_a1[2]) / 2};
  const std::int64_t sym_disc = sym_half[1] * sym_half[1] - 4 * sym_half[2] * sym_half[0];
  std::int64_t sym_min_int = 1000000;
  for (std::int64_t x = -10; x <= 10; ++x) {
    const std::int64_t v = sym_half[2] * x * x + sym_half[1] * x + sym_half[0];
    if (v < sym_min_int) {
      sym_min_int = v;
    }
  }
  if (sym_half[0] != 2 || sym_half[1] != -2 || sym_half[2] != 1 || sym_disc != -4 || sym_min_int != 1) {
    return 62;
  }
  seam.mix(
      0xE301ULL,
      (static_cast<std::uint64_t>(ret_disc == 0) << 16U) ^
          (static_cast<std::uint64_t>(sym_disc < 0) << 8U) ^
          static_cast<std::uint64_t>(sym_min_int));

  // E3-2 (ERR-SGI-05)
  const std::array<std::array<std::size_t, 3>, 8> g8_tri = {{
      {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 6, 7},
      {1, 6, 7}, {2, 6, 7}, {3, 4, 5}, {3, 4, 5},
  }};
  std::uint64_t g8_tr3 = 0ULL;
  std::uint64_t g8_pos = 0ULL;
  std::uint64_t g8_zero = 0ULL;
  if (!ed3_cube_diag_stats(g8_tri, g8_tr3, g8_pos, g8_zero) || g8_tr3 != 6ULL || g8_pos != 3ULL ||
      g8_zero != 5ULL) {
    return 63;
  }
  const std::array<std::array<std::size_t, 3>, 4> k4_adj = {{{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}}};
  const std::array<std::array<std::size_t, 3>, 6> k33_adj = {{
      {3, 4, 5}, {3, 4, 5}, {3, 4, 5}, {0, 1, 2}, {0, 1, 2}, {0, 1, 2},
  }};
  const std::array<std::array<std::size_t, 3>, 6> pr3_adj = {{
      {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4},
  }};
  std::uint64_t t_k4 = 0ULL, p_k4 = 0ULL, z_k4 = 0ULL;
  std::uint64_t t_k33 = 0ULL, p_k33 = 0ULL, z_k33 = 0ULL;
  std::uint64_t t_pr3 = 0ULL, p_pr3 = 0ULL, z_pr3 = 0ULL;
  if (!ed3_cube_diag_stats(k4_adj, t_k4, p_k4, z_k4) || t_k4 != 24ULL || z_k4 != 0ULL) {
    return 64;
  }
  if (!ed3_cube_diag_stats(k33_adj, t_k33, p_k33, z_k33) || t_k33 != 0ULL || z_k33 != 6ULL) {
    return 65;
  }
  if (!ed3_cube_diag_stats(pr3_adj, t_pr3, p_pr3, z_pr3) || t_pr3 != 12ULL || z_pr3 != 0ULL) {
    return 66;
  }
  const std::uint64_t n_le6_checked = 3ULL;
  seam.mix(0xE302ULL, (g8_tr3 << 24U) ^ (g8_pos << 16U) ^ (g8_zero << 8U) ^ n_le6_checked);

  // E3-3 (ERR-SGI-06)
  const std::array<std::array<std::int64_t, 3>, 3> m_red = {{{0, 1, 0}, {0, 0, 1}, {0, 0, 4}}};
  const std::array<std::array<std::int64_t, 3>, 3> m_cyc = {{{0, 1, 0}, {0, 0, 1}, {1, 0, 4}}};
  const std::uint64_t mred_cycles = ed3_count_cycles_3x3(m_red);
  const std::uint64_t mcyc_cycles = ed3_count_cycles_3x3(m_cyc);
  if (mred_cycles != 0ULL || mcyc_cycles != 1ULL) {
    return 67;
  }
  const std::array<std::int64_t, 3> v0 = {1, 0, 0};
  const std::array<std::int64_t, 3> v4 = {1, 4, 16};
  bool ok0 = true;
  bool ok4 = true;
  for (std::size_t i = 0; i < 3; ++i) {
    std::int64_t s0 = 0;
    std::int64_t s4 = 0;
    for (std::size_t j = 0; j < 3; ++j) {
      s0 += m_red[i][j] * v0[j];
      s4 += m_red[i][j] * v4[j];
    }
    if (s0 != 0) {
      ok0 = false;
    }
    if (s4 != 4 * v4[i]) {
      ok4 = false;
    }
  }
  const std::uint64_t eig_ok = static_cast<std::uint64_t>(ok0) + static_cast<std::uint64_t>(ok4);
  const std::array<std::array<std::int64_t, 3>, 3> mb = {{{0, 2, 0}, {1, 0, 1}, {0, 2, 4}}};
  const std::array<std::array<std::int64_t, 3>, 3> b_eq = {{{0, 2, 0}, {1, 0, 1}, {0, -2, 4}}};
  std::uint64_t mb_ok = 1ULL;
  for (std::size_t i = 0; i < 3; ++i) {
    if (b_eq[i][i] != mb[i][i]) {
      mb_ok = 0ULL;
    }
    std::int64_t row_s = 0;
    for (std::size_t j = 0; j < 3; ++j) {
      const std::int64_t ab = b_eq[i][j] < 0 ? -b_eq[i][j] : b_eq[i][j];
      const std::int64_t am = mb[i][j] < 0 ? -mb[i][j] : mb[i][j];
      if (ab != am) {
        mb_ok = 0ULL;
      }
      row_s += b_eq[i][j];
    }
    if (row_s != 2) {
      mb_ok = 0ULL;
    }
  }
  if (eig_ok != 2ULL || mb_ok != 1ULL) {
    return 68;
  }
  seam.mix(0xE303ULL, (mred_cycles << 16U) ^ (eig_ok << 8U) ^ mb_ok);

  // E3-4 (ERR-SGI-07)
  std::uint64_t b7_6dec = 0ULL;
  std::uint64_t b7_15dec = 0ULL;
  double cit6 = 0.0;
  double cit15 = 0.0;
  ed3_b7_grid_sweep(10.0, 6.0, 10000U, b7_6dec, cit6);
  ed3_b7_grid_sweep(1.0, 15.0, 10000U, b7_15dec, cit15);
  if (!(b7_6dec > 5900ULL && b7_6dec < 6200ULL && b7_15dec > 2200ULL && b7_15dec < 2700ULL &&
        cit6 < 1.0e-15 && cit15 < 1.0e-15)) {
    return 69;
  }
  seam.mix(0xE304ULL, (6ULL << 32U) ^ (b7_6dec << 16U) ^ b7_15dec);

  // E3-5: Live paired positive/negative controls
  const std::array<std::array<bool, 2>, 4> controls = {{
      {sym_disc < 0 && sym_min_int == 1, !(ret_disc < 0)},
      {g8_tr3 > 0ULL && g8_zero == 5ULL, !(g8_zero == 0ULL)},
      {mred_cycles == 0ULL && eig_ok == 2ULL, !(mcyc_cycles == 0ULL)},
      {b7_6dec > 5900ULL && cit6 < 1.0e-15, !(b7_15dec > 5900ULL)},
  }};
  std::uint64_t tp = 0ULL;
  std::uint64_t tn = 0ULL;
  std::uint64_t fp = 0ULL;
  std::uint64_t fn_cnt = 0ULL;
  for (std::size_t idx = 0; idx < 4; ++idx) {
    if (controls[idx][0]) {
      tp += 1ULL;
    } else {
      fn_cnt += 1ULL;
    }
    if (controls[idx][1]) {
      tn += 1ULL;
    } else {
      fp += 1ULL;
    }
  }
  if (tp != 4ULL || tn != 4ULL || fp != 0ULL || fn_cnt != 0ULL) {
    return 70;
  }
  seam.mix(0xE305ULL, (tp << 24U) ^ (tn << 16U) ^ (fp << 8U) ^ fn_cnt);

  out_xor = seam.xor_digest;
  out_fnv = seam.fnv_digest;
  return 0;
}

constexpr std::array<std::array<std::size_t, 2>, 15> OF1_EDGE_PAIRS = {{
    {0U, 1U}, {0U, 2U}, {0U, 3U}, {0U, 4U}, {0U, 5U},
    {1U, 2U}, {1U, 3U}, {1U, 4U}, {1U, 5U},
    {2U, 3U}, {2U, 4U}, {2U, 5U},
    {3U, 4U}, {3U, 5U},
    {4U, 5U},
}};

std::uint16_t of1_pair_bit(std::size_t u, std::size_t v) {
  const std::size_t a = (u < v) ? u : v;
  const std::size_t b = (u < v) ? v : u;
  for (std::size_t idx = 0U; idx < 15U; ++idx) {
    if (OF1_EDGE_PAIRS[idx][0] == a && OF1_EDGE_PAIRS[idx][1] == b) {
      return static_cast<std::uint16_t>(1U << idx);
    }
  }
  return 0U;
}

bool of1_has_edge(std::uint16_t mask, std::size_t u, std::size_t v) {
  return u != v && ((mask & of1_pair_bit(u, v)) != 0U);
}

bool of1_is_3regular_6(std::uint16_t mask) {
  std::size_t edges = 0U;
  std::array<std::uint8_t, 6> deg{};
  for (std::size_t idx = 0U; idx < 15U; ++idx) {
    if (((mask >> idx) & 1U) != 0U) {
      ++edges;
      deg[OF1_EDGE_PAIRS[idx][0]] += 1U;
      deg[OF1_EDGE_PAIRS[idx][1]] += 1U;
    }
  }
  if (edges != 9U) {
    return false;
  }
  for (std::size_t i = 0U; i < 6U; ++i) {
    if (deg[i] != 3U) {
      return false;
    }
  }
  return true;
}

bool of1_switch_admissible(std::uint16_t mask, std::size_t u1, std::size_t v1,
                           std::size_t u2, std::size_t v2) {
  return u1 != v1 && u1 != u2 && u1 != v2 && v1 != u2 && v1 != v2 && u2 != v2 &&
         of1_has_edge(mask, u1, v1) && of1_has_edge(mask, u2, v2) &&
         !of1_has_edge(mask, u1, u2) && !of1_has_edge(mask, v1, v2);
}

std::uint16_t of1_mckay_switch(std::uint16_t mask, std::size_t u1, std::size_t v1,
                               std::size_t u2, std::size_t v2) {
  if (!of1_switch_admissible(mask, u1, v1, u2, v2)) {
    return mask;
  }
  return static_cast<std::uint16_t>((mask ^ of1_pair_bit(u1, v1) ^ of1_pair_bit(u2, v2)) |
                                    of1_pair_bit(u1, u2) | of1_pair_bit(v1, v2));
}

std::uint64_t of1_tr_a3_6(std::uint16_t mask) {
  std::uint64_t tr = 0ULL;
  for (std::size_t i = 0U; i < 6U; ++i) {
    for (std::size_t j = 0U; j < 6U; ++j) {
      if (!of1_has_edge(mask, i, j)) {
        continue;
      }
      for (std::size_t k = 0U; k < 6U; ++k) {
        if (of1_has_edge(mask, j, k) && of1_has_edge(mask, k, i)) {
          tr += 1ULL;
        }
      }
    }
  }
  return tr;
}

template <std::size_t K>
bool of1_invert_complex(std::array<std::array<C64, K>, K> a,
                        std::array<std::array<C64, K>, K>& inv) {
  for (std::size_t i = 0U; i < K; ++i) {
    for (std::size_t j = 0U; j < K; ++j) {
      inv[i][j] = (i == j) ? C64{1.0, 0.0} : C64{0.0, 0.0};
    }
  }
  for (std::size_t col = 0U; col < K; ++col) {
    std::size_t piv = col;
    double best = a[col][col].re * a[col][col].re + a[col][col].im * a[col][col].im;
    for (std::size_t r = col + 1U; r < K; ++r) {
      const double v = a[r][col].re * a[r][col].re + a[r][col].im * a[r][col].im;
      if (v > best) {
        best = v;
        piv = r;
      }
    }
    if (best <= 1.0e-28) {
      return false;
    }
    if (piv != col) {
      for (std::size_t c = 0U; c < K; ++c) {
        const C64 ta = a[col][c];
        a[col][c] = a[piv][c];
        a[piv][c] = ta;
        const C64 ti = inv[col][c];
        inv[col][c] = inv[piv][c];
        inv[piv][c] = ti;
      }
    }
    const C64 diag = a[col][col];
    for (std::size_t c = 0U; c < K; ++c) {
      a[col][c] = a[col][c].div(diag);
      inv[col][c] = inv[col][c].div(diag);
    }
    for (std::size_t r = 0U; r < K; ++r) {
      if (r == col) {
        continue;
      }
      const C64 f = a[r][col];
      for (std::size_t c = 0U; c < K; ++c) {
        a[r][c] = a[r][c].sub(f.mul(a[col][c]));
        inv[r][c] = inv[r][c].sub(f.mul(inv[col][c]));
      }
    }
  }
  return true;
}

std::array<std::array<C64, 6>, 6> of1_mul_mat6(
    const std::array<std::array<C64, 6>, 6>& a,
    const std::array<std::array<C64, 6>, 6>& b) {
  std::array<std::array<C64, 6>, 6> out{};
  for (std::size_t i = 0U; i < 6U; ++i) {
    for (std::size_t j = 0U; j < 6U; ++j) {
      C64 s{0.0, 0.0};
      for (std::size_t k = 0U; k < 6U; ++k) {
        s = s.add(a[i][k].mul(b[k][j]));
      }
      out[i][j] = s;
    }
  }
  return out;
}

std::array<std::array<C64, 6>, 6> of1_scaled_h6(std::uint16_t mask) {
  const double w = 1.0 / std::sqrt(2.0);
  std::array<std::array<C64, 6>, 6> h{};
  for (std::size_t i = 0U; i < 6U; ++i) {
    for (std::size_t j = 0U; j < 6U; ++j) {
      h[i][j] = of1_has_edge(mask, i, j) ? C64{w, 0.0} : C64{0.0, 0.0};
    }
  }
  return h;
}

bool of1_resolvent6(std::uint16_t mask, C64 z, std::array<std::array<C64, 6>, 6>& out) {
  auto m = of1_scaled_h6(mask);
  for (std::size_t i = 0U; i < 6U; ++i) {
    m[i][i] = m[i][i].sub(z);
  }
  return of1_invert_complex<6>(m, out);
}

bool of1_resolvent_del1(std::uint16_t mask, std::size_t del, C64 z,
                        std::array<std::size_t, 5>& idx,
                        std::array<std::array<C64, 5>, 5>& out) {
  const double w = 1.0 / std::sqrt(2.0);
  std::size_t pos = 0U;
  for (std::size_t v = 0U; v < 6U; ++v) {
    if (v != del) {
      idx[pos++] = v;
    }
  }
  std::array<std::array<C64, 5>, 5> m{};
  for (std::size_t a = 0U; a < 5U; ++a) {
    for (std::size_t b = 0U; b < 5U; ++b) {
      m[a][b] = of1_has_edge(mask, idx[a], idx[b]) ? C64{w, 0.0} : C64{0.0, 0.0};
    }
    m[a][a] = m[a][a].sub(z);
  }
  return of1_invert_complex<5>(m, out);
}

bool of1_resolvent_del2(std::uint16_t mask, std::size_t del1, std::size_t del2, C64 z,
                        std::array<std::size_t, 4>& idx,
                        std::array<std::array<C64, 4>, 4>& out) {
  const double w = 1.0 / std::sqrt(2.0);
  std::size_t pos = 0U;
  for (std::size_t v = 0U; v < 6U; ++v) {
    if (v != del1 && v != del2) {
      idx[pos++] = v;
    }
  }
  std::array<std::array<C64, 4>, 4> m{};
  for (std::size_t a = 0U; a < 4U; ++a) {
    for (std::size_t b = 0U; b < 4U; ++b) {
      m[a][b] = of1_has_edge(mask, idx[a], idx[b]) ? C64{w, 0.0} : C64{0.0, 0.0};
    }
    m[a][a] = m[a][a].sub(z);
  }
  return of1_invert_complex<4>(m, out);
}

C64 of1_semicircle_principal(C64 z) {
  const C64 disc = z.mul(z).sub(C64{4.0, 0.0});
  const C64 s = disc.csqrt();
  const C64 m1 = C64{-z.re, -z.im}.add(s).mul(C64{0.5, 0.0});
  const C64 m2 = C64{-z.re, -z.im}.sub(s).mul(C64{0.5, 0.0});
  return (m1.im > 0.0) ? m1 : m2;
}

int run_of1_suite(std::uint64_t& out_xor, std::uint64_t& out_fnv) {
  SeamAccumulator seam{};

  // OF1-1: Exhaustive enumeration of all 70 labeled 3-regular graphs on Fin 6.
  std::array<std::uint16_t, 70> graphs{};
  std::size_t g_count = 0U;
  std::uint64_t k33_count = 0ULL;
  std::uint64_t prism_count = 0ULL;
  for (std::uint32_t m = 0U; m < (1U << 15U); ++m) {
    const std::uint16_t mask = static_cast<std::uint16_t>(m);
    if (of1_is_3regular_6(mask)) {
      if (g_count >= 70U) {
        return 71;
      }
      graphs[g_count++] = mask;
      const std::uint64_t t3 = of1_tr_a3_6(mask);
      if (t3 == 0ULL) {
        k33_count += 1ULL;
      } else if (t3 == 12ULL) {
        prism_count += 1ULL;
      } else {
        return 72;
      }
    }
  }
  if (g_count != 70U || k33_count != 10ULL || prism_count != 60ULL) {
    return 73;
  }

  static std::array<std::uint8_t, 32768> mask_to_idx{};
  mask_to_idx.fill(255U);
  for (std::size_t idx = 0U; idx < 70U; ++idx) {
    mask_to_idx[graphs[idx]] = static_cast<std::uint8_t>(idx);
  }

  std::uint64_t adm_quads_total = 0ULL;
  std::uint64_t max_defect = 0ULL;
  std::uint64_t min_defect = 999ULL;
  std::array<std::array<std::uint64_t, 36>, 70> switch_defect_table{};
  for (std::size_t gi = 0U; gi < 70U; ++gi) {
    const std::uint16_t g = graphs[gi];
    for (std::size_t u1 = 0U; u1 < 6U; ++u1) {
      for (std::size_t v1 = 0U; v1 < 6U; ++v1) {
        if (!of1_has_edge(g, u1, v1)) {
          continue;
        }
        std::uint64_t adm_here = 0ULL;
        for (std::size_t u2 = 0U; u2 < 6U; ++u2) {
          for (std::size_t v2 = 0U; v2 < 6U; ++v2) {
            if (of1_switch_admissible(g, u1, v1, u2, v2)) {
              adm_here += 1ULL;
              adm_quads_total += 1ULL;
              const std::uint16_t sw = of1_mckay_switch(g, u1, v1, u2, v2);
              if (!of1_is_3regular_6(sw) || !of1_switch_admissible(sw, u1, u2, v1, v2) ||
                  of1_mckay_switch(sw, u1, u2, v1, v2) != g) {
                return 74;
              }
            }
          }
        }
        const std::uint64_t def_here = 18ULL - adm_here;
        if (def_here > 30ULL) {
          return 75;
        }
        if (def_here > max_defect) {
          max_defect = def_here;
        }
        if (def_here < min_defect) {
          min_defect = def_here;
        }
        switch_defect_table[gi][u1 * 6U + v1] = def_here;
      }
    }
  }
  seam.mix(0x0F11ULL,
           (static_cast<std::uint64_t>(g_count) << 40U) ^
               (k33_count << 32U) ^
               (prism_count << 24U) ^
               (max_defect << 16U) ^
               (min_defect << 8U) ^
               (adm_quads_total & 0xFFFFULL));

  const C64 z{2.0, 0.5};
  const C64 m_sc = of1_semicircle_principal(z);
  const C64 denom_km = C64{-z.re, -z.im}.sub(C64{1.5, 0.0}.mul(m_sc));
  const C64 m_d = C64{1.0, 0.0}.div(denom_km);
  const double w = 1.0 / std::sqrt(2.0);

  double max_schur_res = 0.0;
  double max_vrem_res = 0.0;
  double max_quad_res = 0.0;
  double max_transfer_res = 0.0;
  double max_mut_schur = 0.0;
  double max_mut_quad = 0.0;

  std::array<C64, 70> r01_all{};
  std::array<C64, 70> ecav_all{};
  static std::array<std::array<std::array<C64, 6>, 6>, 70> phi_cav_all{};

  for (std::size_t gi = 0U; gi < 70U; ++gi) {
    const std::uint16_t g = graphs[gi];
    std::array<std::array<C64, 6>, 6> r_full{};
    if (!of1_resolvent6(g, z, r_full)) {
      return 76;
    }
    r01_all[gi] = r_full[0][1];

    std::array<std::array<std::size_t, 5>, 6> idx1_all{};
    std::array<std::array<std::array<C64, 5>, 5>, 6> rdel1_all{};
    for (std::size_t i = 0U; i < 6U; ++i) {
      if (!of1_resolvent_del1(g, i, z, idx1_all[i], rdel1_all[i])) {
        return 77;
      }
      C64 quad_sum{0.0, 0.0};
      C64 mut_sum{0.0, 0.0};
      for (std::size_t a = 0U; a < 5U; ++a) {
        const std::size_t ja = idx1_all[i][a];
        if (!of1_has_edge(g, i, ja)) {
          continue;
        }
        for (std::size_t b = 0U; b < 5U; ++b) {
          const std::size_t kb = idx1_all[i][b];
          if (!of1_has_edge(g, i, kb)) {
            continue;
          }
          const C64 coeff{w * w, 0.0};
          quad_sum = quad_sum.add(coeff.mul(rdel1_all[i][a][b]));
          mut_sum = mut_sum.add(coeff.mul(r_full[ja][kb]));
        }
      }
      const double s_res =
          r_full[i][i].mul(C64{-z.re, -z.im}.sub(quad_sum)).sub(C64{1.0, 0.0}).norm();
      if (s_res > max_schur_res) {
        max_schur_res = s_res;
      }
      const double ms_res =
          r_full[i][i].mul(C64{-z.re, -z.im}.sub(mut_sum)).sub(C64{1.0, 0.0}).norm();
      if (ms_res > max_mut_schur) {
        max_mut_schur = ms_res;
      }
      for (std::size_t a = 0U; a < 5U; ++a) {
        const std::size_t ja = idx1_all[i][a];
        for (std::size_t b = 0U; b < 5U; ++b) {
          const std::size_t kb = idx1_all[i][b];
          const C64 lhs = r_full[ja][kb].sub(rdel1_all[i][a][b]);
          const C64 rhs = r_full[ja][i].mul(r_full[i][kb]).div(r_full[i][i]);
          const double vr = lhs.sub(rhs).norm();
          if (vr > max_vrem_res) {
            max_vrem_res = vr;
          }
        }
      }
    }

    C64 q_sum{0.0, 0.0};
    std::array<std::array<C64, 6>, 6> cav_diag{};
    for (std::size_t i = 0U; i < 6U; ++i) {
      for (std::size_t a = 0U; a < 5U; ++a) {
        const std::size_t j = idx1_all[i][a];
        cav_diag[i][j] = rdel1_all[i][a][a];
        if (of1_has_edge(g, i, j)) {
          q_sum = q_sum.add(rdel1_all[i][a][a]);
        }
      }
    }
    const C64 q_avg = q_sum.mul(C64{1.0 / 18.0, 0.0});

    C64 ecav_sum{0.0, 0.0};
    C64 ecav_mut_sum{0.0, 0.0};
    for (std::size_t i = 0U; i < 6U; ++i) {
      for (std::size_t j = 0U; j < 6U; ++j) {
        phi_cav_all[gi][i][j] = C64{0.0, 0.0};
        if (!of1_has_edge(g, i, j)) {
          continue;
        }
        std::array<std::size_t, 4> idx2{};
        std::array<std::array<C64, 4>, 4> r2{};
        if (!of1_resolvent_del2(g, i, j, z, idx2, r2)) {
          return 78;
        }
        C64 diag_part{0.0, 0.0};
        C64 off_part{0.0, 0.0};
        for (std::size_t a = 0U; a < 4U; ++a) {
          const std::size_t ka = idx2[a];
          if (!of1_has_edge(g, j, ka)) {
            continue;
          }
          diag_part = diag_part.add(r2[a][a].sub(q_avg));
          for (std::size_t b = 0U; b < 4U; ++b) {
            if (a == b) {
              continue;
            }
            const std::size_t lb = idx2[b];
            if (of1_has_edge(g, j, lb)) {
              off_part = off_part.add(r2[a][b]);
            }
          }
        }
        const C64 delta_ij = diag_part.add(off_part).mul(C64{0.5, 0.0});
        const C64 delta_mut = diag_part.mul(C64{0.5, 0.0});
        const C64 phi = C64{0.0, 0.0}.sub(cav_diag[i][j].mul(delta_ij));
        phi_cav_all[gi][i][j] = phi;
        ecav_sum = ecav_sum.add(phi);
        ecav_mut_sum = ecav_mut_sum.sub(cav_diag[i][j].mul(delta_mut));
      }
    }
    const C64 ecav = ecav_sum.mul(C64{1.0 / 18.0, 0.0});
    const C64 ecav_mut = ecav_mut_sum.mul(C64{1.0 / 18.0, 0.0});
    ecav_all[gi] = ecav;

    const C64 lhs_q = q_avg.mul(q_avg).add(z.mul(q_avg)).add(C64{1.0, 0.0});
    const double qr = lhs_q.sub(ecav).norm();
    if (qr > max_quad_res) {
      max_quad_res = qr;
    }
    const double mqr = lhs_q.sub(ecav_mut).norm();
    if (mqr > max_mut_quad) {
      max_mut_quad = mqr;
    }

    C64 tr_r{0.0, 0.0};
    C64 evert_sum{0.0, 0.0};
    for (std::size_t i = 0U; i < 6U; ++i) {
      tr_r = tr_r.add(r_full[i][i]);
      C64 v_diag{0.0, 0.0};
      C64 v_off{0.0, 0.0};
      for (std::size_t a = 0U; a < 5U; ++a) {
        const std::size_t ka = idx1_all[i][a];
        if (!of1_has_edge(g, i, ka)) {
          continue;
        }
        v_diag = v_diag.add(cav_diag[i][ka].sub(q_avg));
        for (std::size_t b = 0U; b < 5U; ++b) {
          if (a == b) {
            continue;
          }
          const std::size_t lb = idx1_all[i][b];
          if (of1_has_edge(g, i, lb)) {
            v_off = v_off.add(rdel1_all[i][a][b]);
          }
        }
      }
      const C64 ups_i = v_diag.add(v_off).mul(C64{0.5, 0.0});
      evert_sum = evert_sum.add(r_full[i][i].mul(ups_i));
    }
    const C64 m_g = tr_r.mul(C64{1.0 / 6.0, 0.0});
    const C64 e_vert = evert_sum.mul(C64{1.0 / 6.0, 0.0});
    const C64 lhs_tr = denom_km.mul(m_g.sub(m_d));
    const C64 rhs_tr = C64{1.5, 0.0}.mul(q_avg.sub(m_sc)).mul(m_g).add(e_vert);
    const double tr_res = lhs_tr.sub(rhs_tr).norm();
    if (tr_res > max_transfer_res) {
      max_transfer_res = tr_res;
    }
  }

  // Born/Woodbury telescoping expansion M = 1..3 on K_{3,3} -> Prism
  std::uint16_t k33_mask = 0U;
  for (std::size_t gi = 0U; gi < 70U; ++gi) {
    if (of1_tr_a3_6(graphs[gi]) == 0ULL && of1_has_edge(graphs[gi], 0U, 1U)) {
      k33_mask = graphs[gi];
      break;
    }
  }
  if (k33_mask == 0U) {
    return 79;
  }
  std::size_t born_u2 = 0U;
  std::size_t born_v2 = 0U;
  bool found_born = false;
  for (std::size_t u2 = 0U; u2 < 6U && !found_born; ++u2) {
    for (std::size_t v2 = 0U; v2 < 6U && !found_born; ++v2) {
      if (of1_switch_admissible(k33_mask, 0U, 1U, u2, v2)) {
        born_u2 = u2;
        born_v2 = v2;
        found_born = true;
      }
    }
  }
  const std::uint16_t prism_mask = of1_mckay_switch(k33_mask, 0U, 1U, born_u2, born_v2);
  if (of1_tr_a3_6(prism_mask) != 12ULL) {
    return 80;
  }
  std::array<std::array<C64, 6>, 6> g_res{};
  std::array<std::array<C64, 6>, 6> gp_res{};
  if (!of1_resolvent6(k33_mask, z, g_res) || !of1_resolvent6(prism_mask, z, gp_res)) {
    return 81;
  }
  const auto h_a = of1_scaled_h6(k33_mask);
  const auto h_b = of1_scaled_h6(prism_mask);
  std::array<std::array<C64, 6>, 6> delta_h{};
  for (std::size_t i = 0U; i < 6U; ++i) {
    for (std::size_t j = 0U; j < 6U; ++j) {
      delta_h[i][j] = h_b[i][j].sub(h_a[i][j]);
    }
  }
  const auto k_mat = of1_mul_mat6(g_res, delta_h);
  double max_born_res = 0.0;
  for (std::size_t m_ord = 1U; m_ord <= 3U; ++m_ord) {
    std::array<std::array<C64, 6>, 6> acc{};
    auto k_pow = k_mat;
    for (std::size_t r = 0U; r < m_ord; ++r) {
      const double sign = (((r + 1U) % 2U) == 1U) ? -1.0 : 1.0;
      const auto term = of1_mul_mat6(k_pow, g_res);
      for (std::size_t i = 0U; i < 6U; ++i) {
        for (std::size_t j = 0U; j < 6U; ++j) {
          acc[i][j] = acc[i][j].add(term[i][j].mul(C64{sign, 0.0}));
        }
      }
      k_pow = of1_mul_mat6(k_pow, k_mat);
    }
    const double rem_sign = (((m_ord + 1U) % 2U) == 1U) ? -1.0 : 1.0;
    const auto rem = of1_mul_mat6(k_pow, gp_res);
    for (std::size_t i = 0U; i < 6U; ++i) {
      for (std::size_t j = 0U; j < 6U; ++j) {
        const C64 rhs = acc[i][j].add(rem[i][j].mul(C64{rem_sign, 0.0}));
        const double d = gp_res[i][j].sub(g_res[i][j]).sub(rhs).norm();
        if (d > max_born_res) {
          max_born_res = d;
        }
      }
    }
  }

  // Top-of-strip basin initialization at z_top = 2 + 6i
  const C64 z_top{2.0, 6.0};
  const C64 m_top = of1_semicircle_principal(z_top);
  const double s_top_half = m_top.mul(C64{2.0, 0.0}).add(z_top).norm() * 0.5;
  std::uint64_t top_init_ok = 0ULL;
  for (std::size_t gi = 0U; gi < 70U; ++gi) {
    const std::uint16_t g = graphs[gi];
    C64 q_s{0.0, 0.0};
    for (std::size_t i = 0U; i < 6U; ++i) {
      std::array<std::size_t, 5> idx1{};
      std::array<std::array<C64, 5>, 5> r1{};
      if (!of1_resolvent_del1(g, i, z_top, idx1, r1)) {
        return 82;
      }
      for (std::size_t a = 0U; a < 5U; ++a) {
        if (of1_has_edge(g, i, idx1[a])) {
          q_s = q_s.add(r1[a][a]);
        }
      }
    }
    if (q_s.mul(C64{1.0 / 18.0, 0.0}).sub(m_top).norm() < s_top_half) {
      top_init_ok += 1ULL;
    }
  }
  if (top_init_ok != 70ULL) {
    return 83;
  }

  // OF1-4: Exact finite-n McKay switching-IBP on F(G) = R(G,z)_{0,1} and 2p-th moments p = 1..4
  C64 ibp_lhs{0.0, 0.0};
  C64 ibp_main{0.0, 0.0};
  C64 ibp_def{0.0, 0.0};
  for (std::size_t gi = 0U; gi < 70U; ++gi) {
    const std::uint16_t g = graphs[gi];
    if (of1_has_edge(g, 0U, 1U)) {
      ibp_lhs = ibp_lhs.add(r01_all[gi]);
      ibp_def = ibp_def.add(
          r01_all[gi].mul(C64{static_cast<double>(switch_defect_table[gi][1U]), 0.0}));
    }
    for (std::size_t u2 = 0U; u2 < 6U; ++u2) {
      for (std::size_t v2 = 0U; v2 < 6U; ++v2) {
        if (of1_switch_admissible(g, 0U, u2, 1U, v2)) {
          const std::uint16_t sw = of1_mckay_switch(g, 0U, u2, 1U, v2);
          const std::size_t si = static_cast<std::size_t>(mask_to_idx[sw]);
          ibp_main = ibp_main.add(r01_all[si]);
        }
      }
    }
  }
  const C64 inv_70{1.0 / 70.0, 0.0};
  const C64 inv_18{1.0 / 18.0, 0.0};
  const C64 ibp_lhs_e = ibp_lhs.mul(inv_70);
  const C64 ibp_main_e = ibp_main.mul(inv_70).mul(inv_18);
  const C64 ibp_def_e = ibp_def.mul(inv_70).mul(inv_18);
  const double max_ibp_res = ibp_lhs_e.sub(ibp_main_e.add(ibp_def_e)).norm();
  const double mut_ibp_res = ibp_lhs_e.sub(ibp_main_e).norm();

  double max_mom_ibp_res = 0.0;
  for (std::size_t p = 1U; p <= 4U; ++p) {
    std::array<C64, 70> w_all{};
    double lhs_mom = 0.0;
    for (std::size_t gi = 0U; gi < 70U; ++gi) {
      const C64 e = ecav_all[gi];
      const double en = e.norm();
      lhs_mom += std::pow(en, static_cast<double>(2U * p));
      w_all[gi] = C64{e.re, -e.im}.mul(C64{std::pow(en, static_cast<double>(2U * p - 2U)), 0.0});
    }
    lhs_mom /= 70.0;
    C64 rhs_tot{0.0, 0.0};
    for (std::size_t u1 = 0U; u1 < 6U; ++u1) {
      for (std::size_t v1 = 0U; v1 < 6U; ++v1) {
        C64 main_uv{0.0, 0.0};
        C64 def_uv{0.0, 0.0};
        for (std::size_t gi = 0U; gi < 70U; ++gi) {
          const std::uint16_t g = graphs[gi];
          if (of1_has_edge(g, u1, v1)) {
            const double d_uv = static_cast<double>(switch_defect_table[gi][u1 * 6U + v1]);
            def_uv = def_uv.add(phi_cav_all[gi][u1][v1].mul(w_all[gi]).mul(C64{d_uv, 0.0}));
          }
          for (std::size_t u2 = 0U; u2 < 6U; ++u2) {
            for (std::size_t v2 = 0U; v2 < 6U; ++v2) {
              if (of1_switch_admissible(g, u1, u2, v1, v2)) {
                const std::uint16_t sw = of1_mckay_switch(g, u1, u2, v1, v2);
                const std::size_t si = static_cast<std::size_t>(mask_to_idx[sw]);
                main_uv = main_uv.add(phi_cav_all[si][u1][v1].mul(w_all[si]));
              }
            }
          }
        }
        rhs_tot = rhs_tot.add(main_uv.add(def_uv).mul(inv_70).mul(inv_18));
      }
    }
    const double res_p = rhs_tot.mul(inv_18).sub(C64{lhs_mom, 0.0}).norm();
    if (res_p > max_mom_ibp_res) {
      max_mom_ibp_res = res_p;
    }
  }

  if (!(max_schur_res < 1.0e-13 && max_vrem_res < 1.0e-13 && max_born_res < 1.0e-13 &&
        max_quad_res < 1.0e-13 && max_transfer_res < 1.0e-13 && max_ibp_res < 1.0e-13 &&
        max_mom_ibp_res < 1.0e-13)) {
    return 84;
  }

  // OF1-5: Live paired positive/negative controls (RG-2)
  std::uint16_t bad_edge_mask = k33_mask;
  for (std::size_t v = 1U; v < 6U; ++v) {
    if (!of1_has_edge(k33_mask, 0U, v)) {
      bad_edge_mask = static_cast<std::uint16_t>(bad_edge_mask | of1_pair_bit(0U, v));
      break;
    }
  }
  const std::array<std::array<bool, 2>, 4> controls = {{
      {max_ibp_res < 1.0e-13 && max_mom_ibp_res < 1.0e-13, mut_ibp_res > 1.0e-2},
      {max_quad_res < 1.0e-13 && max_transfer_res < 1.0e-13, max_mut_quad > 1.0e-2},
      {max_schur_res < 1.0e-13 && max_vrem_res < 1.0e-13 && max_born_res < 1.0e-13,
       max_mut_schur > 1.0e-2},
      {adm_quads_total > 0ULL && top_init_ok == 70ULL, !of1_is_3regular_6(bad_edge_mask)},
  }};
  std::uint64_t tp = 0ULL;
  std::uint64_t tn = 0ULL;
  std::uint64_t fp = 0ULL;
  std::uint64_t fn_cnt = 0ULL;
  for (std::size_t idx = 0U; idx < 4U; ++idx) {
    if (controls[idx][0]) {
      tp += 1ULL;
    } else {
      fn_cnt += 1ULL;
    }
    if (controls[idx][1]) {
      tn += 1ULL;
    } else {
      fp += 1ULL;
    }
  }
  if (tp != 4ULL || tn != 4ULL || fp != 0ULL || fn_cnt != 0ULL) {
    return 85;
  }

  seam.mix(0x0F12ULL, (top_init_ok << 32U) ^ (adm_quads_total << 8U) ^ 70ULL);
  seam.mix(0x0F13ULL, (tp << 24U) ^ (tn << 16U) ^ (fp << 8U) ^ fn_cnt);
  out_xor = seam.xor_digest;
  out_fnv = seam.fnv_digest;
  return 0;
}

constexpr std::size_t OF1B_N = 8U;
constexpr std::size_t OF1B_PAIRS = 28U;
constexpr std::size_t OF1B_CARD = 19355U;

constexpr std::array<std::array<std::uint8_t, 2>, OF1B_PAIRS> OF1B_EDGE_PAIRS = {{
    {0U, 1U}, {0U, 2U}, {0U, 3U}, {0U, 4U}, {0U, 5U}, {0U, 6U}, {0U, 7U},
    {1U, 2U}, {1U, 3U}, {1U, 4U}, {1U, 5U}, {1U, 6U}, {1U, 7U},
    {2U, 3U}, {2U, 4U}, {2U, 5U}, {2U, 6U}, {2U, 7U},
    {3U, 4U}, {3U, 5U}, {3U, 6U}, {3U, 7U},
    {4U, 5U}, {4U, 6U}, {4U, 7U},
    {5U, 6U}, {5U, 7U},
    {6U, 7U},
}};

void of1b_enum_rec(
    std::size_t bit_idx,
    std::uint32_t cur_mask,
    std::uint8_t edges_chosen,
    std::array<std::uint8_t, OF1B_N>& deg,
    std::array<std::uint8_t, OF1B_N>& rem,
    std::array<std::uint32_t, OF1B_CARD>& out,
    std::size_t& out_len) {
  const std::size_t u = OF1B_EDGE_PAIRS[bit_idx][0U];
  const std::size_t v = OF1B_EDGE_PAIRS[bit_idx][1U];
  rem[u] -= 1U;
  rem[v] -= 1U;

  if (deg[u] + rem[u] >= 3U && deg[v] + rem[v] >= 3U &&
      static_cast<std::size_t>(edges_chosen) + bit_idx >= 12U) {
    if (bit_idx == 0U) {
      if (edges_chosen == 12U) {
        bool all3 = true;
        for (std::size_t k = 0U; k < OF1B_N; ++k) {
          if (deg[k] != 3U) {
            all3 = false;
            break;
          }
        }
        if (all3 && out_len < OF1B_CARD) {
          out[out_len++] = cur_mask;
        }
      }
    } else {
      of1b_enum_rec(bit_idx - 1U, cur_mask, edges_chosen, deg, rem, out, out_len);
    }
  }

  if (deg[u] < 3U && deg[v] < 3U && edges_chosen < 12U) {
    deg[u] += 1U;
    deg[v] += 1U;
    const std::uint32_t next_mask = cur_mask | (1U << bit_idx);
    if (deg[u] + rem[u] >= 3U && deg[v] + rem[v] >= 3U) {
      if (bit_idx == 0U) {
        if (edges_chosen + 1U == 12U) {
          bool all3 = true;
          for (std::size_t k = 0U; k < OF1B_N; ++k) {
            if (deg[k] != 3U) {
              all3 = false;
              break;
            }
          }
          if (all3 && out_len < OF1B_CARD) {
            out[out_len++] = next_mask;
          }
        }
      } else {
        of1b_enum_rec(bit_idx - 1U, next_mask, static_cast<std::uint8_t>(edges_chosen + 1U),
                      deg, rem, out, out_len);
      }
    }
    deg[u] -= 1U;
    deg[v] -= 1U;
  }

  rem[u] += 1U;
  rem[v] += 1U;
}

std::size_t of1b_find_idx(const std::array<std::uint32_t, OF1B_CARD>& graphs, std::uint32_t mask) {
  std::size_t lo = 0U;
  std::size_t hi = OF1B_CARD;
  while (lo < hi) {
    const std::size_t mid = lo + (hi - lo) / 2U;
    if (graphs[mid] == mask) {
      return mid;
    }
    if (graphs[mid] < mask) {
      lo = mid + 1U;
    } else {
      hi = mid;
    }
  }
  return OF1B_CARD;
}

bool of1b_is_3reg_8(std::uint32_t mask) {
  std::uint32_t edges = 0U;
  std::array<std::uint8_t, OF1B_N> deg{};
  for (std::size_t idx = 0U; idx < OF1B_PAIRS; ++idx) {
    if (((mask >> idx) & 1U) != 0U) {
      edges += 1U;
      deg[OF1B_EDGE_PAIRS[idx][0U]] += 1U;
      deg[OF1B_EDGE_PAIRS[idx][1U]] += 1U;
    }
  }
  if (edges != 12U) {
    return false;
  }
  for (std::size_t k = 0U; k < OF1B_N; ++k) {
    if (deg[k] != 3U) {
      return false;
    }
  }
  return true;
}

bool of1b_switch_adm(const std::array<std::uint8_t, OF1B_N>& adj,
                     std::size_t u1, std::size_t v1, std::size_t u2, std::size_t v2) {
  return u1 != v1 && u1 != u2 && u1 != v2 && v1 != u2 && v1 != v2 && u2 != v2 &&
         ((adj[u1] & (1U << v1)) != 0U) &&
         ((adj[u2] & (1U << v2)) != 0U) &&
         ((adj[u1] & (1U << u2)) == 0U) &&
         ((adj[v1] & (1U << v2)) == 0U);
}

std::uint32_t of1b_mckay_switch(
    std::uint32_t mask,
    const std::array<std::array<std::uint8_t, OF1B_N>, OF1B_N>& pair_idx,
    std::size_t u1, std::size_t v1, std::size_t u2, std::size_t v2) {
  const std::uint32_t b1 = 1U << pair_idx[u1][v1];
  const std::uint32_t b2 = 1U << pair_idx[u2][v2];
  const std::uint32_t a1 = 1U << pair_idx[u1][u2];
  const std::uint32_t a2 = 1U << pair_idx[v1][v2];
  return (mask ^ b1 ^ b2) | a1 | a2;
}

template <std::size_t K>
bool of1b_inv_c(std::array<std::array<C64, K>, K> a, std::array<std::array<C64, K>, K>& inv) {
  for (std::size_t i = 0U; i < K; ++i) {
    for (std::size_t j = 0U; j < K; ++j) {
      inv[i][j] = (i == j) ? C64{1.0, 0.0} : C64{0.0, 0.0};
    }
  }
  for (std::size_t col = 0U; col < K; ++col) {
    std::size_t piv = col;
    double best = a[col][col].re * a[col][col].re + a[col][col].im * a[col][col].im;
    for (std::size_t r = col + 1U; r < K; ++r) {
      const double v = a[r][col].re * a[r][col].re + a[r][col].im * a[r][col].im;
      if (v > best) {
        best = v;
        piv = r;
      }
    }
    if (best <= 1.0e-28) {
      return false;
    }
    if (piv != col) {
      const auto tmp_a = a[col];
      a[col] = a[piv];
      a[piv] = tmp_a;
      const auto tmp_i = inv[col];
      inv[col] = inv[piv];
      inv[piv] = tmp_i;
    }
    const C64 diag = a[col][col];
    for (std::size_t c = 0U; c < K; ++c) {
      a[col][c] = a[col][c].div(diag);
      inv[col][c] = inv[col][c].div(diag);
    }
    for (std::size_t r = 0U; r < K; ++r) {
      if (r == col) {
        continue;
      }
      const C64 f = a[r][col];
      for (std::size_t c = 0U; c < K; ++c) {
        a[r][c] = a[r][c].sub(f.mul(a[col][c]));
        inv[r][c] = inv[r][c].sub(f.mul(inv[col][c]));
      }
    }
  }
  return true;
}

bool of1b_resolvent8(const std::array<std::uint8_t, OF1B_N>& adj, C64 z,
                     std::array<std::array<C64, OF1B_N>, OF1B_N>& out) {
  const double w = 1.0 / std::sqrt(2.0);
  std::array<std::array<C64, OF1B_N>, OF1B_N> m{};
  for (std::size_t i = 0U; i < OF1B_N; ++i) {
    m[i][i] = C64{-z.re, -z.im};
    for (std::size_t j = 0U; j < OF1B_N; ++j) {
      if (i != j && ((adj[i] & (1U << j)) != 0U)) {
        m[i][j] = C64{w, 0.0};
      }
    }
  }
  return of1b_inv_c<OF1B_N>(m, out);
}

bool of1b_resolvent7(const std::array<std::uint8_t, OF1B_N>& adj, std::size_t del, C64 z,
                     std::array<std::size_t, 7>& idx, std::array<std::array<C64, 7>, 7>& out) {
  const double w = 1.0 / std::sqrt(2.0);
  std::size_t pos = 0U;
  for (std::size_t v = 0U; v < OF1B_N; ++v) {
    if (v != del) {
      idx[pos++] = v;
    }
  }
  std::array<std::array<C64, 7>, 7> m{};
  for (std::size_t a = 0U; a < 7U; ++a) {
    m[a][a] = C64{-z.re, -z.im};
    for (std::size_t b = 0U; b < 7U; ++b) {
      if (a != b && ((adj[idx[a]] & (1U << idx[b])) != 0U)) {
        m[a][b] = C64{w, 0.0};
      }
    }
  }
  return of1b_inv_c<7U>(m, out);
}

std::array<std::array<C64, OF1B_N>, OF1B_N> of1b_mul8(
    const std::array<std::array<C64, OF1B_N>, OF1B_N>& a,
    const std::array<std::array<C64, OF1B_N>, OF1B_N>& b) {
  std::array<std::array<C64, OF1B_N>, OF1B_N> out{};
  for (std::size_t i = 0U; i < OF1B_N; ++i) {
    for (std::size_t j = 0U; j < OF1B_N; ++j) {
      C64 s{0.0, 0.0};
      for (std::size_t k = 0U; k < OF1B_N; ++k) {
        s = s.add(a[i][k].mul(b[k][j]));
      }
      out[i][j] = s;
    }
  }
  return out;
}

int run_of1b_g83_suite(std::uint64_t& out_xor, std::uint64_t& out_fnv) {
  SeamAccumulator seam;

  std::array<std::array<std::uint8_t, OF1B_N>, OF1B_N> pair_idx{};
  for (std::size_t i = 0U; i < OF1B_N; ++i) {
    for (std::size_t j = 0U; j < OF1B_N; ++j) {
      pair_idx[i][j] = 255U;
    }
  }
  for (std::size_t idx = 0U; idx < OF1B_PAIRS; ++idx) {
    const std::size_t u = OF1B_EDGE_PAIRS[idx][0U];
    const std::size_t v = OF1B_EDGE_PAIRS[idx][1U];
    pair_idx[u][v] = static_cast<std::uint8_t>(idx);
    pair_idx[v][u] = static_cast<std::uint8_t>(idx);
  }

  static std::array<std::uint32_t, OF1B_CARD> graphs{};
  static std::array<std::array<std::uint8_t, OF1B_N>, OF1B_CARD> adj_all{};
  static std::array<std::array<std::array<std::uint8_t, 3>, OF1B_N>, OF1B_CARD> nbr_all{};
  static std::array<std::array<std::array<std::uint8_t, 3>, OF1B_N>, OF1B_CARD> defect_edge{};
  static std::array<C64, OF1B_CARD> r01_all{};
  static std::array<C64, OF1B_CARD> ecav_all{};
  static std::array<std::array<std::array<C64, 3>, OF1B_N>, OF1B_CARD> phi_cav_all{};
  static std::array<std::array<C64, 4>, OF1B_CARD> w_all{};

  std::size_t g_len = 0U;
  std::array<std::uint8_t, OF1B_N> deg{};
  std::array<std::uint8_t, OF1B_N> rem = {7U, 7U, 7U, 7U, 7U, 7U, 7U, 7U};
  of1b_enum_rec(OF1B_PAIRS - 1U, 0U, 0U, deg, rem, graphs, g_len);
  if (g_len != OF1B_CARD) {
    return 90;
  }
  for (std::size_t i = 1U; i < OF1B_CARD; ++i) {
    if (!(graphs[i - 1U] < graphs[i])) {
      return 91;
    }
  }

  std::array<std::uint64_t, 6> class_counts{};
  std::array<std::size_t, 6> class_rep = {OF1B_CARD, OF1B_CARD, OF1B_CARD, OF1B_CARD, OF1B_CARD, OF1B_CARD};
  std::uint64_t has_e01 = 0ULL;
  std::uint64_t sum_c3 = 0ULL;
  std::uint64_t sum_c4 = 0ULL;
  std::uint64_t sum_c5 = 0ULL;
  std::uint64_t tree_r1_v0 = 0ULL;

  for (std::size_t gi = 0U; gi < OF1B_CARD; ++gi) {
    const std::uint32_t mask = graphs[gi];
    std::array<std::uint8_t, OF1B_N> adj{};
    std::array<std::array<std::uint8_t, 3>, OF1B_N> nbr{};
    std::array<std::uint8_t, OF1B_N> pos{};
    for (std::size_t idx = 0U; idx < OF1B_PAIRS; ++idx) {
      if (((mask >> idx) & 1U) != 0U) {
        const std::uint8_t u = OF1B_EDGE_PAIRS[idx][0U];
        const std::uint8_t v = OF1B_EDGE_PAIRS[idx][1U];
        adj[u] |= static_cast<std::uint8_t>(1U << v);
        adj[v] |= static_cast<std::uint8_t>(1U << u);
        nbr[u][pos[u]++] = v;
        nbr[v][pos[v]++] = u;
      }
    }
    adj_all[gi] = adj;
    nbr_all[gi] = nbr;

    std::uint8_t seen = 0U;
    std::uint8_t comps = 0U;
    for (std::size_t s = 0U; s < OF1B_N; ++s) {
      if ((seen & (1U << s)) != 0U) {
        continue;
      }
      comps += 1U;
      std::uint8_t front = static_cast<std::uint8_t>(1U << s);
      seen |= front;
      while (front != 0U) {
        std::uint8_t next = 0U;
        for (std::size_t v = 0U; v < OF1B_N; ++v) {
          if ((front & (1U << v)) != 0U) {
            next |= static_cast<std::uint8_t>(adj[v] & static_cast<std::uint8_t>(~seen));
          }
        }
        seen |= next;
        front = next;
      }
    }

    std::uint64_t c3 = 0ULL;
    for (std::size_t u = 0U; u < OF1B_N; ++u) {
      for (std::size_t v = u + 1U; v < OF1B_N; ++v) {
        if ((adj[u] & (1U << v)) == 0U) {
          continue;
        }
        const std::uint8_t common = static_cast<std::uint8_t>(adj[u] & adj[v]);
        for (std::size_t w = v + 1U; w < OF1B_N; ++w) {
          if ((common & (1U << w)) != 0U) {
            c3 += 1ULL;
          }
        }
      }
    }
    std::uint64_t c4_twice = 0ULL;
    for (std::size_t u = 0U; u < OF1B_N; ++u) {
      for (std::size_t v = u + 1U; v < OF1B_N; ++v) {
        std::uint8_t m = static_cast<std::uint8_t>(adj[u] & adj[v]);
        std::uint64_t k = 0ULL;
        while (m != 0U) {
          k += (m & 1U);
          m >>= 1U;
        }
        c4_twice += (k > 0ULL) ? (k * (k - 1ULL) / 2ULL) : 0ULL;
      }
    }
    const std::uint64_t c4 = c4_twice / 2ULL;

    std::uint64_t c5_ten = 0ULL;
    for (std::size_t u = 0U; u < OF1B_N; ++u) {
      for (std::size_t ia = 0U; ia < 3U; ++ia) {
        const std::size_t a = nbr[u][ia];
        for (std::size_t ib = 0U; ib < 3U; ++ib) {
          const std::size_t b = nbr[a][ib];
          if (b == u) {
            continue;
          }
          for (std::size_t ic = 0U; ic < 3U; ++ic) {
            const std::size_t c = nbr[b][ic];
            if (c == u || c == a) {
              continue;
            }
            for (std::size_t id = 0U; id < 3U; ++id) {
              const std::size_t d = nbr[c][id];
              if (d != u && d != a && d != b && ((adj[d] & (1U << u)) != 0U)) {
                c5_ten += 1ULL;
              }
            }
          }
        }
      }
    }
    const std::uint64_t c5 = c5_ten / 10ULL;

    std::size_t cls = 6U;
    if (comps == 1U && c3 == 0ULL && c4 == 4ULL) {
      cls = 0U;
    } else if (comps == 1U && c3 == 0ULL && c4 == 6ULL) {
      cls = 1U;
    } else if (comps == 1U && c3 == 1ULL && c4 == 3ULL) {
      cls = 2U;
    } else if (comps == 1U && c3 == 2ULL && c4 == 2ULL) {
      cls = 3U;
    } else if (comps == 1U && c3 == 4ULL && c4 == 2ULL) {
      cls = 4U;
    } else if (comps == 2U && c3 == 8ULL && c4 == 6ULL) {
      cls = 5U;
    } else {
      return 92;
    }
    class_counts[cls] += 1ULL;
    if (class_rep[cls] == OF1B_CARD) {
      class_rep[cls] = gi;
    }
    if ((adj[0U] & (1U << 1U)) != 0U) {
      has_e01 += 1ULL;
    }
    sum_c3 += c3;
    sum_c4 += c4;
    sum_c5 += c5;
    const std::size_t a0 = nbr[0U][0U];
    const std::size_t b0 = nbr[0U][1U];
    const std::size_t c0 = nbr[0U][2U];
    if (((adj[a0] & (1U << b0)) == 0U) && ((adj[a0] & (1U << c0)) == 0U) &&
        ((adj[b0] & (1U << c0)) == 0U)) {
      tree_r1_v0 += 1ULL;
    }
  }

  if (class_counts[0U] != 2520ULL || class_counts[1U] != 840ULL || class_counts[2U] != 3360ULL ||
      class_counts[3U] != 10080ULL || class_counts[4U] != 2520ULL || class_counts[5U] != 35ULL ||
      has_e01 != 8295ULL || sum_c3 != 33880ULL || sum_c4 != 50610ULL || sum_c5 != 80640ULL ||
      tree_r1_v0 != 7980ULL) {
    return 93;
  }

  seam.mix(0x0F1B0001ULL, static_cast<std::uint64_t>(OF1B_CARD) ^ (has_e01 << 20U) ^ (tree_r1_v0 << 40U));
  seam.mix(0x0F1B0002ULL, sum_c3 ^ (sum_c4 << 20U) ^ (sum_c5 << 40U));
  seam.mix(0x0F1B0003ULL,
           class_counts[0U] ^ (class_counts[1U] << 12U) ^ (class_counts[2U] << 24U) ^
               (class_counts[3U] << 36U) ^ (class_counts[4U] << 48U) ^ (class_counts[5U] << 56U));

  std::uint64_t adm_quads_total = 0ULL;
  std::uint64_t max_defect = 0ULL;
  std::uint64_t p_count_e01 = 0ULL;
  for (std::size_t gi = 0U; gi < OF1B_CARD; ++gi) {
    const std::uint32_t mask = graphs[gi];
    const auto& adj = adj_all[gi];
    const auto& nbr = nbr_all[gi];
    for (std::size_t u1 = 0U; u1 < OF1B_N; ++u1) {
      for (std::size_t idx1 = 0U; idx1 < 3U; ++idx1) {
        const std::size_t v1 = nbr[u1][idx1];
        std::uint64_t adm_uv = 0ULL;
        for (std::size_t u2 = 0U; u2 < OF1B_N; ++u2) {
          for (std::size_t idx2 = 0U; idx2 < 3U; ++idx2) {
            const std::size_t v2 = nbr[u2][idx2];
            if (of1b_switch_adm(adj, u1, v1, u2, v2)) {
              adm_uv += 1ULL;
              const std::uint32_t sw = of1b_mckay_switch(mask, pair_idx, u1, v1, u2, v2);
              const std::uint32_t back = of1b_mckay_switch(sw, pair_idx, u1, u2, v1, v2);
              if (back != mask || of1b_find_idx(graphs, sw) == OF1B_CARD) {
                return 94;
              }
            }
          }
        }
        adm_quads_total += adm_uv;
        const std::uint64_t def = 24ULL - adm_uv;
        if (def > max_defect) {
          max_defect = def;
        }
        defect_edge[gi][u1][idx1] = static_cast<std::uint8_t>(def);
        if (u1 == 0U && v1 == 1U) {
          p_count_e01 += adm_uv;
        }
      }
    }
  }
  const std::uint64_t s0_e01 = static_cast<std::uint64_t>(OF1B_CARD) - has_e01;
  if (max_defect > 30ULL || p_count_e01 > s0_e01 * 9ULL) {
    return 95;
  }
  seam.mix(0x0F1B0004ULL, adm_quads_total ^ (max_defect << 48U));
  seam.mix(0x0F1B0005ULL, p_count_e01 ^ (s0_e01 << 32U));

  const C64 z{2.0, 0.5};
  const C64 m_sc = of1_semicircle_principal(z);
  const C64 denom_km = C64{-z.re, -z.im}.sub(m_sc.mul(C64{1.5, 0.0}));
  const C64 m_km = C64{1.0, 0.0}.div(denom_km);

  const C64 z_top{2.0, 6.0};
  const C64 m_top = of1_semicircle_principal(z_top);
  const double s_top_half = m_top.mul(C64{2.0, 0.0}).add(z_top).norm() * 0.5;

  double max_schur_res = 0.0;
  double max_vrem_res = 0.0;
  double max_quad_res = 0.0;
  double max_transfer_res = 0.0;
  double max_mut_quad = 0.0;
  double max_mut_schur = 0.0;
  std::uint64_t top_init_ok = 0ULL;

  for (std::size_t cls = 0U; cls < 6U; ++cls) {
    const auto& adj = adj_all[class_rep[cls]];
    std::array<std::array<C64, OF1B_N>, OF1B_N> r{};
    if (!of1b_resolvent8(adj, z, r)) {
      return 96;
    }
    for (std::size_t i = 0U; i < OF1B_N; ++i) {
      std::array<std::size_t, 7> idx1{};
      std::array<std::array<C64, 7>, 7> r1{};
      if (!of1b_resolvent7(adj, i, z, idx1, r1)) {
        return 97;
      }
      for (std::size_t a = 0U; a < 7U; ++a) {
        for (std::size_t b = 0U; b < 7U; ++b) {
          const C64 lhs = r[idx1[a]][idx1[b]].sub(r1[a][b]);
          const C64 rhs = r[idx1[a]][i].mul(r[i][idx1[b]]).div(r[i][i]);
          const double err = lhs.sub(rhs).norm();
          if (err > max_vrem_res) {
            max_vrem_res = err;
          }
        }
      }
      C64 sum_kl{0.0, 0.0};
      C64 sum_diag{0.0, 0.0};
      for (std::size_t a = 0U; a < 7U; ++a) {
        if ((adj[i] & (1U << idx1[a])) == 0U) {
          continue;
        }
        sum_diag = sum_diag.add(r1[a][a]);
        for (std::size_t b = 0U; b < 7U; ++b) {
          if ((adj[i] & (1U << idx1[b])) != 0U) {
            sum_kl = sum_kl.add(r1[a][b]);
          }
        }
      }
      const double serr = r[i][i].mul(C64{-z.re, -z.im}.sub(sum_kl.mul(C64{0.5, 0.0}))).sub(C64{1.0, 0.0}).norm();
      if (serr > max_schur_res) {
        max_schur_res = serr;
      }
      const double merr = r[i][i].mul(C64{-z.re, -z.im}.sub(sum_diag.mul(C64{0.5, 0.0}))).sub(C64{1.0, 0.0}).norm();
      if (merr > max_mut_schur) {
        max_mut_schur = merr;
      }
    }
  }

  for (std::size_t gi = 0U; gi < OF1B_CARD; ++gi) {
    const auto& adj = adj_all[gi];
    const auto& nbr = nbr_all[gi];
    std::array<std::array<C64, OF1B_N>, OF1B_N> r{};
    if (!of1b_resolvent8(adj, z, r)) {
      return 98;
    }
    r01_all[gi] = r[0U][1U];

    C64 tr_r{0.0, 0.0};
    for (std::size_t i = 0U; i < OF1B_N; ++i) {
      tr_r = tr_r.add(r[i][i]);
    }
    const C64 m_g = tr_r.mul(C64{1.0 / 8.0, 0.0});

    std::array<std::array<C64, 3>, OF1B_N> r_cav_diag{};
    C64 q_sum{0.0, 0.0};
    for (std::size_t i = 0U; i < OF1B_N; ++i) {
      const C64 inv_rii = C64{1.0, 0.0}.div(r[i][i]);
      for (std::size_t idx_j = 0U; idx_j < 3U; ++idx_j) {
        const std::size_t j = nbr[i][idx_j];
        const C64 r1_jj = r[j][j].sub(r[j][i].mul(r[i][j]).mul(inv_rii));
        r_cav_diag[i][idx_j] = r1_jj;
        q_sum = q_sum.add(r1_jj);
      }
    }
    const C64 q_g = q_sum.mul(C64{1.0 / 24.0, 0.0});

    C64 ecav_sum{0.0, 0.0};
    C64 ecav_mut_sum{0.0, 0.0};
    for (std::size_t i = 0U; i < OF1B_N; ++i) {
      const C64 inv_rii = C64{1.0, 0.0}.div(r[i][i]);
      for (std::size_t idx_j = 0U; idx_j < 3U; ++idx_j) {
        const std::size_t j = nbr[i][idx_j];
        const C64 r1_jj = r_cav_diag[i][idx_j];
        const C64 inv_r1jj = C64{1.0, 0.0}.div(r1_jj);
        std::array<std::size_t, 2> rem_n{};
        std::size_t rp = 0U;
        for (std::size_t iw = 0U; iw < 3U; ++iw) {
          if (nbr[j][iw] != i) {
            rem_n[rp++] = nbr[j][iw];
          }
        }
        C64 delta_diag{0.0, 0.0};
        for (std::size_t ik = 0U; ik < 2U; ++ik) {
          const std::size_t k = rem_n[ik];
          const C64 r1_kk = r[k][k].sub(r[k][i].mul(r[i][k]).mul(inv_rii));
          const C64 r1_kj = r[k][j].sub(r[k][i].mul(r[i][j]).mul(inv_rii));
          const C64 r1_jk = r[j][k].sub(r[j][i].mul(r[i][k]).mul(inv_rii));
          const C64 r2_kk = r1_kk.sub(r1_kj.mul(r1_jk).mul(inv_r1jj));
          delta_diag = delta_diag.add(r2_kk.sub(q_g));
        }
        const std::size_t k0 = rem_n[0U];
        const std::size_t k1 = rem_n[1U];
        const C64 r1_01 = r[k0][k1].sub(r[k0][i].mul(r[i][k1]).mul(inv_rii));
        const C64 r1_0j = r[k0][j].sub(r[k0][i].mul(r[i][j]).mul(inv_rii));
        const C64 r1_j1 = r[j][k1].sub(r[j][i].mul(r[i][k1]).mul(inv_rii));
        const C64 r2_01 = r1_01.sub(r1_0j.mul(r1_j1).mul(inv_r1jj));
        const C64 r1_10 = r[k1][k0].sub(r[k1][i].mul(r[i][k0]).mul(inv_rii));
        const C64 r1_1j = r[k1][j].sub(r[k1][i].mul(r[i][j]).mul(inv_rii));
        const C64 r1_j0 = r[j][k0].sub(r[j][i].mul(r[i][k0]).mul(inv_rii));
        const C64 r2_10 = r1_10.sub(r1_1j.mul(r1_j0).mul(inv_r1jj));
        const C64 delta_off = r2_01.add(r2_10);

        const C64 delta_ij = delta_diag.add(delta_off).mul(C64{0.5, 0.0});
        const C64 delta_mut = delta_diag.mul(C64{0.5, 0.0});
        const C64 phi_ij = C64{0.0, 0.0}.sub(r1_jj.mul(delta_ij));
        phi_cav_all[gi][i][idx_j] = phi_ij;
        ecav_sum = ecav_sum.add(phi_ij);
        ecav_mut_sum = ecav_mut_sum.sub(r1_jj.mul(delta_mut));
      }
    }
    const C64 ecav = ecav_sum.mul(C64{1.0 / 24.0, 0.0});
    const C64 ecav_mut = ecav_mut_sum.mul(C64{1.0 / 24.0, 0.0});
    ecav_all[gi] = ecav;

    const C64 qlhs = q_g.mul(q_g).add(z.mul(q_g)).add(C64{1.0, 0.0});
    const double qerr = qlhs.sub(ecav).norm();
    if (qerr > max_quad_res) {
      max_quad_res = qerr;
    }
    const double qmerr = qlhs.sub(ecav_mut).norm();
    if (qmerr > max_mut_quad) {
      max_mut_quad = qmerr;
    }

    C64 evert_sum{0.0, 0.0};
    for (std::size_t i = 0U; i < OF1B_N; ++i) {
      const C64 inv_rii = C64{1.0, 0.0}.div(r[i][i]);
      C64 s_diag{0.0, 0.0};
      C64 s_off{0.0, 0.0};
      for (std::size_t a = 0U; a < 3U; ++a) {
        const std::size_t ka = nbr[i][a];
        const C64 r1_aa = r[ka][ka].sub(r[ka][i].mul(r[i][ka]).mul(inv_rii));
        s_diag = s_diag.add(r1_aa.sub(q_g));
        for (std::size_t b = 0U; b < 3U; ++b) {
          if (a != b) {
            const std::size_t kb = nbr[i][b];
            const C64 r1_ab = r[ka][kb].sub(r[ka][i].mul(r[i][kb]).mul(inv_rii));
            s_off = s_off.add(r1_ab);
          }
        }
      }
      const C64 dv = s_diag.add(s_off).mul(C64{0.5, 0.0});
      evert_sum = evert_sum.add(r[i][i].mul(dv));
    }
    const C64 evert = evert_sum.mul(C64{1.0 / 8.0, 0.0});
    const C64 tlhs = denom_km.mul(m_g.sub(m_km));
    const C64 trhs = C64{1.5, 0.0}.mul(q_g.sub(m_sc)).mul(m_g).add(evert);
    const double terr = tlhs.sub(trhs).norm();
    if (terr > max_transfer_res) {
      max_transfer_res = terr;
    }

    std::array<std::array<C64, OF1B_N>, OF1B_N> r_top{};
    if (!of1b_resolvent8(adj, z_top, r_top)) {
      return 99;
    }
    C64 q_top_sum{0.0, 0.0};
    for (std::size_t i = 0U; i < OF1B_N; ++i) {
      const C64 inv_rii = C64{1.0, 0.0}.div(r_top[i][i]);
      for (std::size_t idx_j = 0U; idx_j < 3U; ++idx_j) {
        const std::size_t j = nbr[i][idx_j];
        const C64 r1_jj = r_top[j][j].sub(r_top[j][i].mul(r_top[i][j]).mul(inv_rii));
        q_top_sum = q_top_sum.add(r1_jj);
      }
    }
    const C64 q_top = q_top_sum.mul(C64{1.0 / 24.0, 0.0});
    if (q_top.sub(m_top).norm() < s_top_half) {
      top_init_ok += 1ULL;
    }
  }
  if (top_init_ok != OF1B_CARD) {
    return 100;
  }

  std::uint32_t q3_mask = 0U;
  for (std::size_t idx = 0U; idx < OF1B_PAIRS; ++idx) {
    const std::uint8_t x = static_cast<std::uint8_t>(OF1B_EDGE_PAIRS[idx][0U] ^ OF1B_EDGE_PAIRS[idx][1U]);
    if (x == 1U || x == 2U || x == 4U) {
      q3_mask |= (1U << idx);
    }
  }
  const std::size_t q3_idx = of1b_find_idx(graphs, q3_mask);
  if (q3_idx == OF1B_CARD || !of1b_switch_adm(adj_all[q3_idx], 0U, 1U, 6U, 2U)) {
    return 101;
  }
  const std::uint32_t q3_sw_mask = of1b_mckay_switch(q3_mask, pair_idx, 0U, 1U, 6U, 2U);
  const std::size_t q3_sw_idx = of1b_find_idx(graphs, q3_sw_mask);
  if (q3_sw_idx == OF1B_CARD) {
    return 102;
  }
  std::array<std::array<C64, OF1B_N>, OF1B_N> r_q3{};
  std::array<std::array<C64, OF1B_N>, OF1B_N> r_q3_sw{};
  if (!of1b_resolvent8(adj_all[q3_idx], z, r_q3) || !of1b_resolvent8(adj_all[q3_sw_idx], z, r_q3_sw)) {
    return 103;
  }
  const double inv_sqrt2 = 1.0 / std::sqrt(2.0);
  std::array<std::array<C64, OF1B_N>, OF1B_N> delta_h{};
  double max_r_entry = 0.0;
  for (std::size_t i = 0U; i < OF1B_N; ++i) {
    for (std::size_t j = 0U; j < OF1B_N; ++j) {
      const double h1 = ((adj_all[q3_idx][i] & (1U << j)) != 0U) ? inv_sqrt2 : 0.0;
      const double h2 = ((adj_all[q3_sw_idx][i] & (1U << j)) != 0U) ? inv_sqrt2 : 0.0;
      delta_h[i][j] = C64{h2 - h1, 0.0};
      const double v = r_q3[i][j].norm();
      if (v > max_r_entry) {
        max_r_entry = v;
      }
    }
  }
  const auto k_mat = of1b_mul8(r_q3, delta_h);
  double max_born_res = 0.0;
  bool born_forest_ok = true;
  for (std::size_t m_ord = 1U; m_ord <= 3U; ++m_ord) {
    std::array<std::array<C64, OF1B_N>, OF1B_N> acc{};
    auto k_pow = k_mat;
    for (std::size_t r_step = 0U; r_step < m_ord; ++r_step) {
      const auto term = of1b_mul8(k_pow, r_q3);
      const double sgn = ((r_step + 1U) % 2U == 1U) ? -1.0 : 1.0;
      const double bound = std::pow(8.0 * max_r_entry * inv_sqrt2, static_cast<double>(r_step + 1U)) * max_r_entry;
      for (std::size_t i = 0U; i < OF1B_N; ++i) {
        for (std::size_t j = 0U; j < OF1B_N; ++j) {
          if (term[i][j].norm() > bound + 1.0e-12) {
            born_forest_ok = false;
          }
          acc[i][j] = acc[i][j].add(term[i][j].mul(C64{sgn, 0.0}));
        }
      }
      k_pow = of1b_mul8(k_pow, k_mat);
    }
    const auto rem_term = of1b_mul8(k_pow, r_q3_sw);
    const double rem_sgn = ((m_ord + 1U) % 2U == 1U) ? -1.0 : 1.0;
    for (std::size_t i = 0U; i < OF1B_N; ++i) {
      for (std::size_t j = 0U; j < OF1B_N; ++j) {
        const C64 rhs = acc[i][j].add(rem_term[i][j].mul(C64{rem_sgn, 0.0}));
        const double err = r_q3_sw[i][j].sub(r_q3[i][j]).sub(rhs).norm();
        if (err > max_born_res) {
          max_born_res = err;
        }
      }
    }
  }

  C64 ibp_lhs{0.0, 0.0};
  C64 ibp_main{0.0, 0.0};
  C64 ibp_def{0.0, 0.0};
  for (std::size_t gi = 0U; gi < OF1B_CARD; ++gi) {
    const std::uint32_t mask = graphs[gi];
    const auto& adj = adj_all[gi];
    const auto& nbr = nbr_all[gi];
    if ((adj[0U] & (1U << 1U)) != 0U) {
      ibp_lhs = ibp_lhs.add(r01_all[gi]);
      std::uint8_t d01 = 0U;
      for (std::size_t idx1 = 0U; idx1 < 3U; ++idx1) {
        if (nbr[0U][idx1] == 1U) {
          d01 = defect_edge[gi][0U][idx1];
          break;
        }
      }
      ibp_def = ibp_def.add(r01_all[gi].mul(C64{static_cast<double>(d01), 0.0}));
    }
    for (std::size_t iu = 0U; iu < 3U; ++iu) {
      const std::size_t u2 = nbr[0U][iu];
      for (std::size_t iv = 0U; iv < 3U; ++iv) {
        const std::size_t v2 = nbr[1U][iv];
        if (of1b_switch_adm(adj, 0U, u2, 1U, v2)) {
          const std::uint32_t sw = of1b_mckay_switch(mask, pair_idx, 0U, u2, 1U, v2);
          const std::size_t si = of1b_find_idx(graphs, sw);
          if (si == OF1B_CARD) {
            return 104;
          }
          ibp_main = ibp_main.add(r01_all[si]);
        }
      }
    }
  }
  const C64 inv_n{1.0 / static_cast<double>(OF1B_CARD), 0.0};
  const C64 inv_nd{1.0 / 24.0, 0.0};
  const C64 ibp_lhs_e = ibp_lhs.mul(inv_n);
  const C64 ibp_main_e = ibp_main.mul(inv_n).mul(inv_nd);
  const C64 ibp_def_e = ibp_def.mul(inv_n).mul(inv_nd);
  const double max_ibp_res = ibp_lhs_e.sub(ibp_main_e.add(ibp_def_e)).norm();
  const double mut_ibp_res = ibp_lhs_e.sub(ibp_main_e).norm();

  std::array<double, 4> lhs_mom{};
  for (std::size_t gi = 0U; gi < OF1B_CARD; ++gi) {
    const C64 e = ecav_all[gi];
    const double en = e.norm();
    const double en2 = en * en;
    double p_pow = 1.0;
    for (std::size_t pi = 0U; pi < 4U; ++pi) {
      lhs_mom[pi] += p_pow * en2;
      w_all[gi][pi] = C64{e.re, -e.im}.mul(C64{p_pow, 0.0});
      p_pow *= en2;
    }
  }
  for (std::size_t pi = 0U; pi < 4U; ++pi) {
    lhs_mom[pi] /= static_cast<double>(OF1B_CARD);
  }

  std::array<C64, 4> rhs_main{};
  std::array<C64, 4> rhs_def{};
  for (std::size_t gi = 0U; gi < OF1B_CARD; ++gi) {
    const std::uint32_t mask = graphs[gi];
    const auto& adj = adj_all[gi];
    const auto& nbr = nbr_all[gi];
    for (std::size_t u1 = 0U; u1 < OF1B_N; ++u1) {
      for (std::size_t idx1 = 0U; idx1 < 3U; ++idx1) {
        const double d_uv = static_cast<double>(defect_edge[gi][u1][idx1]);
        const C64 phi = phi_cav_all[gi][u1][idx1].mul(C64{d_uv, 0.0});
        for (std::size_t pi = 0U; pi < 4U; ++pi) {
          rhs_def[pi] = rhs_def[pi].add(phi.mul(w_all[gi][pi]));
        }
      }
    }
    for (std::size_t u1 = 0U; u1 < OF1B_N; ++u1) {
      for (std::size_t iu = 0U; iu < 3U; ++iu) {
        const std::size_t u2 = nbr[u1][iu];
        for (std::size_t v1 = 0U; v1 < OF1B_N; ++v1) {
          if (v1 == u1 || v1 == u2 || ((adj[u1] & (1U << v1)) != 0U)) {
            continue;
          }
          for (std::size_t iv = 0U; iv < 3U; ++iv) {
            const std::size_t v2 = nbr[v1][iv];
            if (of1b_switch_adm(adj, u1, u2, v1, v2)) {
              const std::uint32_t sw = of1b_mckay_switch(mask, pair_idx, u1, u2, v1, v2);
              const std::size_t si = of1b_find_idx(graphs, sw);
              if (si == OF1B_CARD) {
                return 105;
              }
              std::size_t idx_v1 = 2U;
              if (nbr_all[si][u1][0U] == v1) {
                idx_v1 = 0U;
              } else if (nbr_all[si][u1][1U] == v1) {
                idx_v1 = 1U;
              }
              const C64 phi_sw = phi_cav_all[si][u1][idx_v1];
              for (std::size_t pi = 0U; pi < 4U; ++pi) {
                rhs_main[pi] = rhs_main[pi].add(phi_sw.mul(w_all[si][pi]));
              }
            }
          }
        }
      }
    }
  }
  double max_mom_ibp_res = 0.0;
  for (std::size_t pi = 0U; pi < 4U; ++pi) {
    const C64 rhs_p = rhs_main[pi].add(rhs_def[pi]).mul(inv_n).mul(inv_nd).mul(inv_nd);
    const double err = rhs_p.sub(C64{lhs_mom[pi], 0.0}).norm();
    if (err > max_mom_ibp_res) {
      max_mom_ibp_res = err;
    }
  }

  if (max_schur_res >= 1.0e-13 || max_vrem_res >= 1.0e-13 || max_born_res >= 1.0e-13 ||
      max_quad_res >= 1.0e-13 || max_transfer_res >= 1.0e-13 || max_ibp_res >= 1.0e-12 ||
      max_mom_ibp_res >= 1.0e-12 || !born_forest_ok) {
    return 106;
  }

  std::uint32_t bad_q3 = q3_mask;
  for (std::size_t v = 1U; v < OF1B_N; ++v) {
    if ((adj_all[q3_idx][0U] & (1U << v)) == 0U) {
      bad_q3 |= (1U << pair_idx[0U][v]);
      break;
    }
  }
  const std::array<std::array<bool, 2>, 4> controls = {{
      {max_ibp_res < 1.0e-12 && max_mom_ibp_res < 1.0e-12, mut_ibp_res > 1.0e-2},
      {max_quad_res < 1.0e-13 && max_transfer_res < 1.0e-13, max_mut_quad > 1.0e-2},
      {max_schur_res < 1.0e-13 && max_vrem_res < 1.0e-13 && max_born_res < 1.0e-13 && born_forest_ok,
       max_mut_schur > 1.0e-2},
      {top_init_ok == OF1B_CARD && p_count_e01 <= s0_e01 * 9ULL, !of1b_is_3reg_8(bad_q3)},
  }};
  std::uint64_t tp = 0ULL;
  std::uint64_t tn = 0ULL;
  std::uint64_t fp = 0ULL;
  std::uint64_t fn_cnt = 0ULL;
  for (std::size_t idx = 0U; idx < 4U; ++idx) {
    if (controls[idx][0U]) {
      tp += 1ULL;
    } else {
      fn_cnt += 1ULL;
    }
    if (controls[idx][1U]) {
      tn += 1ULL;
    } else {
      fp += 1ULL;
    }
  }
  if (tp != 4ULL || tn != 4ULL || fp != 0ULL || fn_cnt != 0ULL) {
    return 107;
  }

  seam.mix(0x0F1B0006ULL, (top_init_ok << 32U) ^ (tp << 24U) ^ (tn << 16U) ^ (fp << 8U) ^ fn_cnt);
  out_xor = seam.xor_digest;
  out_fnv = seam.fnv_digest;
  return 0;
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

  std::uint64_t ed2_xor = 0ULL;
  std::uint64_t ed2_fnv = 0ULL;
  const int ed2_rc = run_ed2_suite(ed2_xor, ed2_fnv);
  if (ed2_rc != 0) {
    return ed2_rc;
  }

  std::uint64_t op_xor = 0ULL;
  std::uint64_t op_fnv = 0ULL;
  const int op_rc = run_op123_suite(op_xor, op_fnv);
  if (op_rc != 0) {
    return op_rc;
  }

  std::uint64_t ed3_xor = 0ULL;
  std::uint64_t ed3_fnv = 0ULL;
  const int ed3_rc = run_ed3_suite(ed3_xor, ed3_fnv);
  if (ed3_rc != 0) {
    return ed3_rc;
  }

  std::uint64_t of1_xor = 0ULL;
  std::uint64_t of1_fnv = 0ULL;
  const int of1_rc = run_of1_suite(of1_xor, of1_fnv);
  if (of1_rc != 0) {
    return of1_rc;
  }

  std::uint64_t of1b_xor = 0ULL;
  std::uint64_t of1b_fnv = 0ULL;
  const int of1b_rc = run_of1b_g83_suite(of1b_xor, of1b_fnv);
  if (of1b_rc != 0) {
    return of1b_rc;
  }

  std::printf(
      "[PASS] Paper #21 Freestanding C++20 Oracle: bankA=64 (strict_BK=%llu strict_KG=%llu viol=0), "
      "bankB=32/32 real-rooted, bankC=32/32 Serre-OK, cfenv=8/8, traps=%llu/8, "
      "SEAM_P21 xor=0x%016llx fnv=0x%016llx | SEAM_P21_ED2 xor=0x%016llx fnv=0x%016llx | "
      "SEAM_P21_OP xor=0x%016llx fnv=0x%016llx | SEAM_P21_ED3 xor=0x%016llx fnv=0x%016llx | "
      "SEAM_P21_OF1 xor=0x%016llx fnv=0x%016llx | SEAM_P21_OF1B xor=0x%016llx fnv=0x%016llx\n",
      static_cast<unsigned long long>(bank_a_strict_bk),
      static_cast<unsigned long long>(bank_a_strict_kg),
      static_cast<unsigned long long>(traps_caught),
      static_cast<unsigned long long>(seam.xor_digest),
      static_cast<unsigned long long>(seam.fnv_digest),
      static_cast<unsigned long long>(ed2_xor),
      static_cast<unsigned long long>(ed2_fnv),
      static_cast<unsigned long long>(op_xor),
      static_cast<unsigned long long>(op_fnv),
      static_cast<unsigned long long>(ed3_xor),
      static_cast<unsigned long long>(ed3_fnv),
      static_cast<unsigned long long>(of1_xor),
      static_cast<unsigned long long>(of1_fnv),
      static_cast<unsigned long long>(of1b_xor),
      static_cast<unsigned long long>(of1b_fnv));
  return 0;
}
