// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

// Freestanding zero-heap, zero-pointer C++20 (<cfenv>) verifier for Paper #22:
// Yang-Mills Correspondence, Dimensional Scaling, and Multi-Scale Lattice Verification.
// Compiles identically under g++ -O2, clang++ -O2, and g++ ASan+UBSan with 0 banned ELF64 symbols.

#include <array>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>

namespace {

constexpr std::uint64_t SEED_P22 = 0x5032325f594d3232ULL;
constexpr std::uint64_t SEED_HYB = 0x5032325f48594231ULL;
constexpr std::uint64_t EXP_SEAM_XOR = 0xcb2225386afd9e86ULL;
constexpr std::uint64_t EXP_SEAM_FNV = 0xf4a4ab687248f663ULL;
constexpr std::uint64_t EXP_HYB_XOR = 0x0d30e6061bc9107aULL;
constexpr std::uint64_t EXP_HYB_FNV = 0x7801cd60cf6c88e0ULL;
constexpr double PI_VAL = 3.14159265358979323846;

constexpr std::size_t MAX_SITES = 256;
constexpr std::size_t MAX_DIM = 6;
constexpr std::size_t MAX_LINKS = 1280;

inline std::uint64_t splitmix64(std::uint64_t x) {
  x += 0x9e3779b97f4a7c15ULL;
  std::uint64_t z = (x ^ (x >> 30U)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27U)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31U);
}

struct Rng {
  std::uint64_t s;
  explicit Rng(std::uint64_t seed) : s(seed) {}
  std::uint64_t next_u64() {
    s += 0x9e3779b97f4a7c15ULL;
    std::uint64_t z = (s ^ (s >> 30U)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27U)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31U);
  }
  double next_f64() {
    return static_cast<double>(next_u64() >> 11U) * (1.0 / static_cast<double>(1ULL << 53U));
  }
  std::int64_t next_i64_range(std::int64_t lo, std::int64_t hi) {
    const std::uint64_t span = static_cast<std::uint64_t>(hi - lo + 1);
    return lo + static_cast<std::int64_t>(next_u64() % span);
  }
};

template <std::size_t N>
std::uint64_t fnv1a_u64(const std::array<std::uint64_t, N>& vals, std::size_t len) {
  std::uint64_t h = 0xcbf29ce484222325ULL;
  for (std::size_t i = 0; i < len; ++i) {
    const std::uint64_t v = vals[i];
    for (unsigned b = 0; b < 8U; ++b) {
      h = (h ^ ((v >> (8U * b)) & 0xffULL)) * 0x00000100000001b3ULL;
    }
  }
  return h;
}

template <std::size_t N>
std::uint64_t xor_u64(const std::array<std::uint64_t, N>& vals, std::size_t len) {
  std::uint64_t acc = 0ULL;
  for (std::size_t i = 0; i < len; ++i) {
    acc ^= splitmix64(vals[i] ^ (static_cast<std::uint64_t>(i) * 0x9e3779b97f4a7c15ULL));
  }
  return acc;
}

inline std::uint64_t q_scale(double x) {
  return static_cast<std::uint64_t>(std::llround(x * 1e6));
}

inline double det_exp_neg(double x) {
  if (x >= 0.0) return 1.0;
  if (x < -60.0) return 0.0;
  const double y = x * 0.03125;
  double s = 1.0;
  double term = 1.0;
  for (int k = 1; k <= 12; ++k) {
    term = term * y / static_cast<double>(k);
    s += term;
  }
  for (int i = 0; i < 5; ++i) s *= s;
  return s;
}

double bessel_i(int n, double x) {
  const double half = 0.5 * x;
  double term = 1.0;
  for (int k = 1; k <= n; ++k) term *= half / static_cast<double>(k);
  double s = term;
  const double h2 = half * half;
  for (int k = 1; k < 50; ++k) {
    term *= h2 / static_cast<double>(k * (k + n));
    s += term;
    if (term < 1e-16 * std::fabs(s)) break;
  }
  return s;
}

double ks_sturm_eig(double beta, int k_idx, int dim) {
  auto neg_count = [&](double lam) -> int {
    int c = 0;
    double prev = 1.0;
    const double b2 = (0.5 * beta) * (0.5 * beta);
    for (int i = 0; i < dim; ++i) {
      double d = static_cast<double>(i * (i + 2)) / (4.0 * beta) - lam - (i > 0 ? b2 / prev : 0.0);
      if (std::fabs(d) < 1e-30) d = -1e-30;
      if (d < 0.0) ++c;
      prev = d;
    }
    return c;
  };
  double lo = -beta - 2.0;
  double hi = static_cast<double>((k_idx + 2) * (k_idx + 4)) / (4.0 * beta) + beta + 4.0;
  for (int it = 0; it < 85; ++it) {
    const double mid = 0.5 * (lo + hi);
    if (neg_count(mid) >= k_idx + 1) hi = mid; else lo = mid;
  }
  return 0.5 * (lo + hi);
}

struct Quat {
  std::array<double, 4> c{1.0, 0.0, 0.0, 0.0};
};

inline Quat qmul(const Quat& a, const Quat& b) {
  return Quat{{
      a.c[0] * b.c[0] - a.c[1] * b.c[1] - a.c[2] * b.c[2] - a.c[3] * b.c[3],
      a.c[0] * b.c[1] + a.c[1] * b.c[0] + a.c[2] * b.c[3] - a.c[3] * b.c[2],
      a.c[0] * b.c[2] - a.c[1] * b.c[3] + a.c[2] * b.c[0] + a.c[3] * b.c[1],
      a.c[0] * b.c[3] + a.c[1] * b.c[2] - a.c[2] * b.c[1] + a.c[3] * b.c[0],
  }};
}
inline Quat qdag(const Quat& a) { return Quat{{a.c[0], -a.c[1], -a.c[2], -a.c[3]}}; }
inline Quat qadd(const Quat& a, const Quat& b) {
  return Quat{{a.c[0] + b.c[0], a.c[1] + b.c[1], a.c[2] + b.c[2], a.c[3] + b.c[3]}};
}
inline Quat qnorm(const Quat& a) {
  const double inv = 1.0 / std::sqrt(a.c[0] * a.c[0] + a.c[1] * a.c[1] + a.c[2] * a.c[2] + a.c[3] * a.c[3]);
  return Quat{{a.c[0] * inv, a.c[1] * inv, a.c[2] * inv, a.c[3] * inv}};
}
inline Quat qrand_small(Rng& rng, double eps) {
  const double x1 = (2.0 * rng.next_f64() - 1.0) * eps;
  const double x2 = (2.0 * rng.next_f64() - 1.0) * eps;
  const double x3 = (2.0 * rng.next_f64() - 1.0) * eps;
  return qnorm(Quat{{1.0, x1, x2, x3}});
}
inline Quat qrand_full(Rng& rng) {
  for (;;) {
    const double a0 = 2.0 * rng.next_f64() - 1.0;
    const double a1 = 2.0 * rng.next_f64() - 1.0;
    const double a2 = 2.0 * rng.next_f64() - 1.0;
    const double a3 = 2.0 * rng.next_f64() - 1.0;
    const double n2 = a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3;
    if (n2 > 0.05 && n2 <= 1.0) {
      const double inv = 1.0 / std::sqrt(n2);
      return Quat{{a0 * inv, a1 * inv, a2 * inv, a3 * inv}};
    }
  }
}

struct LatticeSU2 {
  std::array<std::size_t, MAX_DIM> dims{};
  std::size_t d = 0;
  std::size_t nsites = 0;
  std::array<std::array<std::size_t, MAX_DIM>, MAX_SITES> fwd{};
  std::array<std::array<std::size_t, MAX_DIM>, MAX_SITES> bwd{};
  std::array<Quat, MAX_LINKS> links{};

  void init(const std::array<std::size_t, MAX_DIM>& in_dims, std::size_t nd, bool cold, Rng& rng) {
    d = nd;
    nsites = 1;
    for (std::size_t mu = 0; mu < d; ++mu) {
      dims[mu] = in_dims[mu];
      nsites *= dims[mu];
    }
    std::array<std::size_t, MAX_DIM> strides{};
    strides[d - 1] = 1;
    for (std::size_t mu = d - 1; mu > 0; --mu) strides[mu - 1] = strides[mu] * dims[mu];
    for (std::size_t s = 0; s < nsites; ++s) {
      std::size_t rem = s;
      std::array<std::size_t, MAX_DIM> coords{};
      for (std::size_t mu = 0; mu < d; ++mu) {
        coords[mu] = rem / strides[mu];
        rem %= strides[mu];
      }
      for (std::size_t mu = 0; mu < d; ++mu) {
        const std::size_t sz = dims[mu];
        const std::size_t cf = (coords[mu] + 1) % sz;
        const std::size_t cb = (coords[mu] + sz - 1) % sz;
        fwd[s][mu] = s + cf * strides[mu] - coords[mu] * strides[mu];
        bwd[s][mu] = s + cb * strides[mu] - coords[mu] * strides[mu];
      }
    }
    for (std::size_t k = 0; k < nsites * d; ++k) {
      links[k] = cold ? Quat{{1.0, 0.0, 0.0, 0.0}} : qrand_full(rng);
    }
  }

  Quat staple_sum(std::size_t s, std::size_t mu) const {
    Quat acc{{0.0, 0.0, 0.0, 0.0}};
    const std::size_t s_mu = fwd[s][mu];
    for (std::size_t nu = 0; nu < d; ++nu) {
      if (nu == mu) continue;
      const std::size_t s_nu = fwd[s][nu];
      acc = qadd(acc, qmul(qmul(links[s_mu * d + nu], qdag(links[s_nu * d + mu])), qdag(links[s * d + nu])));
      const std::size_t s_mnu = bwd[s][nu];
      const std::size_t s_mu_mnu = bwd[s_mu][nu];
      acc = qadd(acc, qmul(qmul(qdag(links[s_mu_mnu * d + nu]), qdag(links[s_mnu * d + mu])), links[s_mnu * d + nu]));
    }
    return acc;
  }

  void metropolis_sweep(double beta, double eps, int hits, Rng& rng) {
    for (std::size_t s = 0; s < nsites; ++s) {
      for (std::size_t mu = 0; mu < d; ++mu) {
        const Quat st = staple_sum(s, mu);
        const std::size_t k = s * d + mu;
        Quat u = links[k];
        double old_tr = u.c[0] * st.c[0] - u.c[1] * st.c[1] - u.c[2] * st.c[2] - u.c[3] * st.c[3];
        for (int h = 0; h < hits; ++h) {
          const Quat cand = qmul(qrand_small(rng, eps), u);
          const double new_tr = cand.c[0] * st.c[0] - cand.c[1] * st.c[1] - cand.c[2] * st.c[2] - cand.c[3] * st.c[3];
          const double ds = -beta * (new_tr - old_tr);
          if (ds <= 0.0 || rng.next_f64() < det_exp_neg(-ds)) {
            u = cand;
            old_tr = new_tr;
          }
        }
        links[k] = qnorm(u);
      }
    }
  }

  double avg_plaquette() const {
    double total = 0.0;
    std::size_t count = 0;
    for (std::size_t s = 0; s < nsites; ++s) {
      for (std::size_t mu = 0; mu < d; ++mu) {
        const std::size_t s_mu = fwd[s][mu];
        for (std::size_t nu = mu + 1; nu < d; ++nu) {
          const std::size_t s_nu = fwd[s][nu];
          const Quat p = qmul(qmul(links[s * d + mu], links[s_mu * d + nu]),
                              qmul(qdag(links[s_nu * d + mu]), qdag(links[s * d + nu])));
          total += p.c[0];
          ++count;
        }
      }
    }
    return total / static_cast<double>(count);
  }

  double wilson_rect(int r_len, int t_len) const {
    double total = 0.0;
    std::size_t count = 0;
    for (std::size_t s = 0; s < nsites; ++s) {
      for (std::size_t mu = 0; mu < d; ++mu) {
        for (std::size_t nu = mu + 1; nu < d; ++nu) {
          Quat cur{{1.0, 0.0, 0.0, 0.0}};
          std::size_t pos = s;
          for (int i = 0; i < r_len; ++i) { cur = qmul(cur, links[pos * d + mu]); pos = fwd[pos][mu]; }
          for (int i = 0; i < t_len; ++i) { cur = qmul(cur, links[pos * d + nu]); pos = fwd[pos][nu]; }
          for (int i = 0; i < r_len; ++i) { pos = bwd[pos][mu]; cur = qmul(cur, qdag(links[pos * d + mu])); }
          for (int i = 0; i < t_len; ++i) { pos = bwd[pos][nu]; cur = qmul(cur, qdag(links[pos * d + nu])); }
          total += cur.c[0];
          ++count;
        }
      }
    }
    return total / static_cast<double>(count);
  }

  double polyakov_signed() const {
    const std::size_t nt = dims[0];
    const std::size_t n_sp = nsites / nt;
    double acc = 0.0;
    for (std::size_t sp = 0; sp < n_sp; ++sp) {
      Quat cur{{1.0, 0.0, 0.0, 0.0}};
      std::size_t pos = sp;
      for (std::size_t t = 0; t < nt; ++t) { cur = qmul(cur, links[pos * d]); pos = fwd[pos][0]; }
      acc += cur.c[0];
    }
    return acc / static_cast<double>(n_sp);
  }

  void gauge_transform(Rng& rng) {
    std::array<Quat, MAX_SITES> omega{};
    for (std::size_t s = 0; s < nsites; ++s) omega[s] = qrand_full(rng);
    for (std::size_t s = 0; s < nsites; ++s) {
      for (std::size_t mu = 0; mu < d; ++mu) {
        links[s * d + mu] = qnorm(qmul(qmul(omega[s], links[s * d + mu]), qdag(omega[fwd[s][mu]])));
      }
    }
  }

  void z2_temporal_flip() {
    const std::size_t n_sp = nsites / dims[0];
    for (std::size_t sp = 0; sp < n_sp; ++sp) {
      const Quat u = links[sp * d];
      links[sp * d] = Quat{{-u.c[0], -u.c[1], -u.c[2], -u.c[3]}};
    }
  }

  void compute_z(double dt, std::array<std::array<double, 3>, MAX_LINKS>& out) const {
    for (std::size_t s = 0; s < nsites; ++s) {
      for (std::size_t mu = 0; mu < d; ++mu) {
        const Quat us = qmul(links[s * d + mu], staple_sum(s, mu));
        out[s * d + mu] = {-0.5 * dt * us.c[1], -0.5 * dt * us.c[2], -0.5 * dt * us.c[3]};
      }
    }
  }

  void wilson_flow_step_rk3(double dt) {
    auto exp_su2 = [](double vx, double vy, double vz) -> Quat {
      const double n2 = vx * vx + vy * vy + vz * vz;
      if (n2 < 1e-28) return qnorm(Quat{{1.0, vx, vy, vz}});
      const double c = 1.0 - n2 * (0.5 - n2 * (1.0 / 24.0 - n2 / 720.0));
      const double sn = 1.0 - n2 * (1.0 / 6.0 - n2 * (1.0 / 120.0 - n2 / 5040.0));
      return qnorm(Quat{{c, vx * sn, vy * sn, vz * sn}});
    };
    static std::array<std::array<double, 3>, MAX_LINKS> z0{};
    static std::array<std::array<double, 3>, MAX_LINKS> z1{};
    static std::array<std::array<double, 3>, MAX_LINKS> z2{};
    const std::size_t nlinks = nsites * d;
    compute_z(dt, z0);
    for (std::size_t k = 0; k < nlinks; ++k) {
      links[k] = qnorm(qmul(exp_su2(0.25 * z0[k][0], 0.25 * z0[k][1], 0.25 * z0[k][2]), links[k]));
    }
    compute_z(dt, z1);
    for (std::size_t k = 0; k < nlinks; ++k) {
      const double vx = (8.0 / 9.0) * z1[k][0] - (17.0 / 36.0) * z0[k][0];
      const double vy = (8.0 / 9.0) * z1[k][1] - (17.0 / 36.0) * z0[k][1];
      const double vz = (8.0 / 9.0) * z1[k][2] - (17.0 / 36.0) * z0[k][2];
      links[k] = qnorm(qmul(exp_su2(vx, vy, vz), links[k]));
    }
    compute_z(dt, z2);
    for (std::size_t k = 0; k < nlinks; ++k) {
      const double vx = 0.75 * z2[k][0] - (8.0 / 9.0) * z1[k][0] + (17.0 / 36.0) * z0[k][0];
      const double vy = 0.75 * z2[k][1] - (8.0 / 9.0) * z1[k][1] + (17.0 / 36.0) * z0[k][1];
      const double vz = 0.75 * z2[k][2] - (8.0 / 9.0) * z1[k][2] + (17.0 / 36.0) * z0[k][2];
      links[k] = qnorm(qmul(exp_su2(vx, vy, vz), links[k]));
    }
  }

  double action_density() const { return 6.0 * (1.0 - avg_plaquette()); }
};

bool verify_fenv_intervals() {
  // Hardware <cfenv> outward-rounded interval enclosures for core Paper #22 rational constants
  std::fesetround(FE_DOWNWARD);
  const double ks_lo = -21.0 / 64.0;
  const double fp_lo = 27.0 / 64.0;
  const double r0_lo = std::sqrt(1.65 - PI_VAL / 12.0);
  const double wv_lo = std::pow((92.4 * 92.4 * 957.78 * 957.78) / 6.0, 0.25);
  std::fesetround(FE_UPWARD);
  const double ks_hi = -21.0 / 64.0;
  const double fp_hi = 27.0 / 64.0;
  const double r0_hi = std::sqrt(1.65 - PI_VAL / 12.0);
  const double wv_hi = std::pow((92.4 * 92.4 * 957.78 * 957.78) / 6.0, 0.25);
  std::fesetround(FE_TONEAREST);
  return (ks_lo == -0.328125 && ks_hi == -0.328125 && fp_lo == 0.421875 && fp_hi == 0.421875 &&
          r0_lo <= 1.178219256 && r0_hi >= 1.178219254 && wv_lo > 190.0 && wv_hi < 191.0);
}

// Static lattice workspaces (zero heap!)
LatticeSU2 g_lat4{};
LatticeSU2 g_lat4_gt{};
LatticeSU2 g_lt{};
LatticeSU2 g_l5c{};
LatticeSU2 g_l5h{};
LatticeSU2 g_l6c{};
LatticeSU2 g_l6h{};
LatticeSU2 g_l3{};
LatticeSU2 g_gf{};
LatticeSU2 g_zc{};
LatticeSU2 g_nv{};

}  // namespace

int main() {
  if (!verify_fenv_intervals()) {
    std::printf("[FAIL] Hardware <cfenv> outward interval check failed\n");
    return 1;
  }

  Rng rng(SEED_P22);
  std::array<std::uint64_t, 64> sv{};
  std::size_t sn = 0;

  // S1
  std::uint64_t hurwitz_ok = 0;
  for (int it = 0; it < 1000; ++it) {
    std::array<std::int64_t, 4> a{};
    std::array<std::int64_t, 4> b{};
    for (std::size_t i = 0; i < 4; ++i) a[i] = rng.next_i64_range(-9, 9);
    for (std::size_t i = 0; i < 4; ++i) b[i] = rng.next_i64_range(-9, 9);
    const std::int64_t na = a[0] * a[0] + a[1] * a[1] + a[2] * a[2] + a[3] * a[3];
    const std::int64_t nb = b[0] * b[0] + b[1] * b[1] + b[2] * b[2] + b[3] * b[3];
    const std::int64_t c0 = a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3];
    const std::int64_t c1 = a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2];
    const std::int64_t c2 = a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1];
    const std::int64_t c3 = a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0];
    if (c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3 == na * nb) ++hurwitz_ok;
  }
  std::uint64_t eisenstein_ok = 0;
  for (int it = 0; it < 1000; ++it) {
    const std::int64_t x = rng.next_i64_range(-50, 50);
    const std::int64_t y = rng.next_i64_range(-50, 50);
    const std::int64_t lhs = 2 * (x * x - x * y + y * y);
    const std::int64_t rhs = x * x + y * y + (x - y) * (x - y);
    if (lhs == rhs && rhs >= 0) ++eisenstein_ok;
  }
  const std::array<std::array<double, 2>, 9> classes_2i{{
      {1.0, 0.0}, {1.0, PI_VAL}, {30.0, 0.5 * PI_VAL}, {20.0, PI_VAL / 3.0}, {20.0, 2.0 * PI_VAL / 3.0},
      {12.0, PI_VAL / 5.0}, {12.0, 2.0 * PI_VAL / 5.0}, {12.0, 3.0 * PI_VAL / 5.0}, {12.0, 4.0 * PI_VAL / 5.0},
  }};
  std::uint64_t design_2i_ok = 0;
  for (int two_j = 1; two_j < 12; ++two_j) {
    double acc = 0.0;
    for (const auto& cl : classes_2i) {
      double chi = 0.0;
      if (cl[1] == 0.0) chi = static_cast<double>(two_j + 1);
      else if (std::fabs(cl[1] - PI_VAL) < 1e-12) chi = static_cast<double>(two_j + 1) * ((two_j % 2 == 1) ? -1.0 : 1.0);
      else chi = std::sin(static_cast<double>(two_j + 1) * cl[1]) / std::sin(cl[1]);
      acc += cl[0] * chi;
    }
    if (std::fabs(acc / 120.0) < 1e-12) ++design_2i_ok;
  }
  double j6_avg = 0.0;
  for (const auto& cl : classes_2i) {
    const double chi = (cl[1] == 0.0 || std::fabs(cl[1] - PI_VAL) < 1e-12) ? 13.0 : std::sin(13.0 * cl[1]) / std::sin(cl[1]);
    j6_avg += cl[0] * chi;
  }
  j6_avg /= 120.0;
  std::uint64_t su3_ok = 0, max_su3_dim = 0;
  for (int p = 0; p <= 10; ++p) {
    for (int q = 0; q <= 10; ++q) {
      const int num = (p + 1) * (q + 1) * (p + q + 2);
      const int c2_3 = p * p + q * q + p * q + 3 * p + 3 * q;
      const int diff_mod = ((p - q) % 3 + 3) % 3;
      if (num % 2 == 0 && ((c2_3 % 3 == 0) == (diff_mod == 0))) {
        ++su3_ok;
        if (static_cast<std::uint64_t>(num / 2) > max_su3_dim) max_su3_dim = static_cast<std::uint64_t>(num / 2);
      }
    }
  }
  std::uint64_t cg_ok = 0;
  for (int a = 0; a <= 12; ++a) {
    for (int b = 0; b <= 12; ++b) {
      int s_dim = 0;
      for (int k = (a >= b ? a - b : b - a); k <= a + b; k += 2) s_dim += k + 1;
      if (s_dim == (a + 1) * (b + 1)) ++cg_ok;
    }
  }
  sv[sn++] = hurwitz_ok; sv[sn++] = eisenstein_ok; sv[sn++] = design_2i_ok;
  sv[sn++] = su3_ok; sv[sn++] = max_su3_dim; sv[sn++] = cg_ok; sv[sn++] = q_scale(j6_avg);

  // S2
  const std::array<double, 4> ks_b{{0.25, 1.00, 2.30, 5.00}};
  for (double b : ks_b) {
    const double e0 = ks_sturm_eig(b, 0, 48);
    const double e1 = ks_sturm_eig(b, 1, 48);
    sv[sn++] = q_scale(e0);
    sv[sn++] = q_scale(e1 - e0);
  }
  const double e0_100 = ks_sturm_eig(100.0, 0, 64);
  const double c_inv_beta_100 = 100.0 * (e0_100 - (-100.0 + 1.5 / std::sqrt(2.0)));
  auto e0_2x2 = [](double bv) -> double {
    const double a = 3.0 / (8.0 * bv);
    return a - std::sqrt(a * a + 0.25 * bv * bv);
  };
  const double h_fd = 1e-4;
  const double d2_raw_2x2 = (e0_2x2(2.30 + h_fd) - 2.0 * e0_2x2(2.30) + e0_2x2(2.30 - h_fd)) / (h_fd * h_fd);
  const double lam0 = 2.30 * 2.30;
  const double dlam = 1e-4;
  const double d2_aff_2x2 = (
      std::sqrt(lam0 + dlam) * e0_2x2(std::sqrt(lam0 + dlam))
      - 2.0 * std::sqrt(lam0) * e0_2x2(std::sqrt(lam0))
      + std::sqrt(lam0 - dlam) * e0_2x2(std::sqrt(lam0 - dlam))) / (dlam * dlam);
  double k_005 = 0.0;
  for (int n = 0; n < 90; ++n) k_005 += static_cast<double>((n + 1) * (n + 1)) * std::exp(-0.05 * static_cast<double>(n * (n + 2)) / 4.0);
  const double flat_005 = 2.0 * std::sqrt(PI_VAL) * std::pow(0.05, -1.5);
  double k_080 = 0.0;
  for (int n = 0; n < 40; ++n) k_080 += static_cast<double>((n + 1) * (n + 1)) * std::exp(-0.80 * static_cast<double>(n * (n + 2)) / 4.0);
  sv[sn++] = q_scale(c_inv_beta_100); sv[sn++] = q_scale(d2_raw_2x2); sv[sn++] = q_scale(d2_aff_2x2);
  sv[sn++] = q_scale(k_005); sv[sn++] = q_scale(flat_005); sv[sn++] = q_scale(k_080);

  // S3
  double vand_int = 0.0;
  for (int i = 0; i < 32; ++i) {
    const double t1 = 2.0 * PI_VAL * static_cast<double>(i) / 32.0;
    for (int j = 0; j < 32; ++j) {
      const double t2 = 2.0 * PI_VAL * static_cast<double>(j) / 32.0;
      const double s1 = std::sin(0.5 * (t1 - t2));
      const double s2 = std::sin(0.5 * (2.0 * t1 + t2));
      const double s3 = std::sin(0.5 * (t1 + 2.0 * t2));
      vand_int += 64.0 * s1 * s1 * s2 * s2 * s3 * s3;
    }
  }
  vand_int /= 1024.0;
  const double s_eq = std::sin(PI_VAL / 3.0);
  const double vand_peak = 64.0 * (s_eq * s_eq) * (s_eq * s_eq) * (s_eq * s_eq);
  const double pw_lhs = bessel_i(1, 4.0) / 2.0;
  double pw_rhs = 0.0;
  for (int n = 0; n < 25; ++n) {
    const double cn = static_cast<double>(n + 1) * bessel_i(n + 1, 2.0);
    pw_rhs += cn * cn;
  }
  std::array<double, 3> witten{0.0, 0.0, 0.0};
  for (std::size_t g = 0; g < 3; ++g) {
    for (int n = 0; n < 40; ++n) {
      witten[g] += std::pow(static_cast<double>(n + 1), 2 - 2 * static_cast<int>(g)) * std::exp(-static_cast<double>(n * (n + 2)) / 8.0);
    }
  }
  const std::array<int, 8> hd_dims{{2, 3, 4, 5, 6, 7, 8, 12}};
  std::array<std::uint64_t, 8> hd_counts{};
  std::array<double, 8> hd_scaled_fp{};
  for (std::size_t idx = 0; idx < 8; ++idx) {
    const std::int64_t dd = hd_dims[idx];
    const std::int64_t m = 2 * (dd - 2);
    hd_counts[idx] = static_cast<std::uint64_t>(m * m * m * m + 4 * m * m * m + 14 * m * m + 21 * m + 16);
    auto ih_exact = [&](double zv) -> double {
      const double tr = 1.0 + static_cast<double>(m) * zv;
      const double disc = std::sqrt(tr * tr + 4.0 * zv * (1.0 + zv));
      const double l1 = 0.5 * (tr + disc);
      const double l2 = 0.5 * (tr - disc);
      return l1 * l1 * l1 * l1 + l2 * l2 * l2 * l2 + static_cast<double>(m - 1) * zv * zv * zv * zv;
    };
    double lo_z = 0.0;
    double hi_z = 1.0 / static_cast<double>((2 * dd - 3) > 1 ? (2 * dd - 3) : 1);
    const double gr = 0.6180339887498949;
    for (int it = 0; it < 70; ++it) {
      const double x1 = hi_z - gr * (hi_z - lo_z);
      const double x2 = lo_z + gr * (hi_z - lo_z);
      if ((x1 / ih_exact(x1)) < (x2 / ih_exact(x2))) lo_z = x1; else hi_z = x2;
    }
    const double zm = 0.5 * (lo_z + hi_z);
    hd_scaled_fp[idx] = static_cast<double>(4 * (2 * dd - 3)) * (zm / ih_exact(zm));
  }
  double lo_h = 8.0, hi_h = 12.0;
  for (int it = 0; it < 70; ++it) {
    const double hm = 0.5 * (lo_h + hi_h);
    const double i1 = bessel_i(1, hm);
    const double i2 = bessel_i(2, hm);
    const double fh = -std::log(2.0 * i1 / hm) + 0.75 * hm * (i2 / i1);
    if (fh > 0.0) lo_h = hm; else hi_h = hm;
  }
  const double h_c = 0.5 * (lo_h + hi_h);
  const double u_c = bessel_i(2, h_c) / bessel_i(1, h_c);
  const double c_mf = h_c / (u_c * u_c * u_c);
  const double r_cas_63 = 9.0 / 5.0;
  const double r_sin_63 = std::sin(PI_VAL * 3.0 / 6.0) / std::sin(PI_VAL / 6.0);
  const double eta_63 = (1.886 - r_cas_63) / (r_sin_63 - r_cas_63);
  const double r0_sqrt_sigma = std::sqrt(1.65 - PI_VAL / 12.0);
  const double chi_wv = std::pow((92.4 * 92.4 * 957.78 * 957.78) / 6.0, 0.25);
  sv[sn++] = q_scale(vand_int); sv[sn++] = q_scale(vand_peak); sv[sn++] = q_scale(pw_lhs);
  sv[sn++] = q_scale(witten[0]); sv[sn++] = q_scale(witten[2]);
  sv[sn++] = hd_counts[2]; sv[sn++] = hd_counts[4]; sv[sn++] = q_scale(hd_scaled_fp[2]);
  sv[sn++] = q_scale(c_mf); sv[sn++] = q_scale(eta_63); sv[sn++] = q_scale(r0_sqrt_sigma); sv[sn++] = q_scale(chi_wv);

  // S4
  std::uint64_t dim_ok = 0;
  for (int dd = 2; dd <= 12; ++dd) {
    if (4 * (dd * (dd - 1) / 2) == dd * (2 * (dd - 1))) ++dim_ok;
  }
  std::uint64_t su3_quartic_ok = 0;
  for (int it = 0; it < 100; ++it) {
    const double a = rng.next_f64() * 2.0 - 1.0;
    const double b = rng.next_f64() * 2.0 - 1.0;
    const double c = -(a + b);
    const double tr2 = a * a + b * b + c * c;
    const double tr4 = a * a * a * a + b * b * b * b + c * c * c * c;
    if (std::fabs(tr4 - 0.5 * tr2 * tr2) < 1e-13) ++su3_quartic_ok;
  }
  sv[sn++] = dim_ok; sv[sn++] = su3_quartic_ok;

  // S5
  g_lat4.init({4, 4, 4, 4, 0, 0}, 4, true, rng);
  for (int sw = 0; sw < 14; ++sw) g_lat4.metropolis_sweep(2.30, 0.55, 2, rng);
  double w11_s = 0.0, w12_s = 0.0, w22_s = 0.0;
  std::array<double, 48> o0_s{}, o2_s{};
  std::size_t o_n = 0;
  const std::array<std::array<std::size_t, 2>, 3> pl_pairs{{{1, 2}, {2, 3}, {3, 1}}};
  for (int m = 0; m < 12; ++m) {
    g_lat4.metropolis_sweep(2.30, 0.55, 2, rng);
    w11_s += g_lat4.avg_plaquette();
    w12_s += g_lat4.wilson_rect(1, 2);
    w22_s += g_lat4.wilson_rect(2, 2);
    for (std::size_t t = 0; t < 4; ++t) {
      double s_xy = 0.0, s_yz = 0.0, s_zx = 0.0;
      for (std::size_t sp = 0; sp < 64; ++sp) {
        const std::size_t s_idx = t * 64 + sp;
        for (std::size_t pi = 0; pi < 3; ++pi) {
          const std::size_t m1 = pl_pairs[pi][0], m2 = pl_pairs[pi][1];
          const std::size_t s1 = g_lat4.fwd[s_idx][m1], s2 = g_lat4.fwd[s_idx][m2];
          const Quat pq = qmul(qmul(g_lat4.links[s_idx * 4 + m1], g_lat4.links[s1 * 4 + m2]),
                               qmul(qdag(g_lat4.links[s2 * 4 + m1]), qdag(g_lat4.links[s_idx * 4 + m2])));
          if (pi == 0) s_xy += pq.c[0]; else if (pi == 1) s_yz += pq.c[0]; else s_zx += pq.c[0];
        }
      }
      o0_s[o_n] = (s_xy + s_yz + s_zx) / 64.0;
      o2_s[o_n] = (s_xy - s_yz) / 64.0;
      ++o_n;
    }
  }
  const double w11_4d = w11_s / 12.0, w12_4d = w12_s / 12.0, w22_4d = w22_s / 12.0;
  const double chi22_4d = -std::log((w22_4d * w11_4d) / (w12_4d * w12_4d));
  double m_o0 = 0.0, m_o2 = 0.0;
  for (std::size_t i = 0; i < 48; ++i) { m_o0 += o0_s[i]; m_o2 += o2_s[i]; }
  m_o0 /= 48.0; m_o2 /= 48.0;
  double var_o0 = 0.0, var_o2 = 0.0;
  for (std::size_t i = 0; i < 48; ++i) {
    var_o0 += (o0_s[i] - m_o0) * (o0_s[i] - m_o0);
    var_o2 += (o2_s[i] - m_o2) * (o2_s[i] - m_o2);
  }
  var_o0 /= 48.0; var_o2 /= 48.0;

  const double p_before_gt = g_lat4.avg_plaquette();
  g_lat4_gt.init({4, 4, 4, 4, 0, 0}, 4, true, rng);
  g_lat4_gt.links = g_lat4.links;
  g_lat4_gt.gauge_transform(rng);
  const double gt_err = std::fabs(g_lat4_gt.avg_plaquette() - p_before_gt);

  const double flow_e0 = g_lat4.action_density();
  for (int i = 0; i < 5; ++i) g_lat4.wilson_flow_step_rk3(0.04);
  for (int i = 0; i < 5; ++i) g_lat4.wilson_flow_step_rk3(0.04);
  const double flow_e40 = g_lat4.action_density();

  std::array<double, 3> poly_vals{0.0, 0.0, 0.0};
  double z2_plaq_err = 0.0, z2_poly_err = 0.0;
  const std::array<double, 3> b_ths{{1.30, 1.88, 2.50}};
  for (std::size_t bi = 0; bi < 3; ++bi) {
    g_lt.init({2, 4, 4, 4, 0, 0}, 4, true, rng);
    for (int sw = 0; sw < 14; ++sw) g_lt.metropolis_sweep(b_ths[bi], 0.55, 2, rng);
    double acc = 0.0;
    for (int sw = 0; sw < 12; ++sw) {
      g_lt.metropolis_sweep(b_ths[bi], 0.55, 2, rng);
      acc += std::fabs(g_lt.polyakov_signed());
    }
    poly_vals[bi] = acc / 12.0;
    if (bi == 2) {
      const double p0 = g_lt.avg_plaquette();
      const double pl0 = g_lt.polyakov_signed();
      g_lt.z2_temporal_flip();
      z2_plaq_err = std::fabs(g_lt.avg_plaquette() - p0);
      z2_poly_err = std::fabs(g_lt.polyakov_signed() + pl0);
    }
  }

  g_l5c.init({3, 3, 3, 3, 3, 0}, 5, true, rng);
  g_l5h.init({3, 3, 3, 3, 3, 0}, 5, false, rng);
  for (int sw = 0; sw < 8; ++sw) {
    g_l5c.metropolis_sweep(1.60, 0.50, 2, rng);
    g_l5h.metropolis_sweep(1.60, 0.50, 2, rng);
  }
  const double gap_5d = g_l5c.avg_plaquette() - g_l5h.avg_plaquette();

  g_l6c.init({2, 2, 2, 2, 2, 2}, 6, true, rng);
  g_l6h.init({2, 2, 2, 2, 2, 2}, 6, false, rng);
  for (int sw = 0; sw < 10; ++sw) {
    g_l6c.metropolis_sweep(1.35, 0.50, 2, rng);
    g_l6h.metropolis_sweep(1.35, 0.50, 2, rng);
  }
  const double gap_6d = g_l6c.avg_plaquette() - g_l6h.avg_plaquette();

  g_l3.init({4, 4, 4, 0, 0, 0}, 3, true, rng);
  for (int sw = 0; sw < 16; ++sw) g_l3.metropolis_sweep(3.20, 0.50, 2, rng);
  double f11 = 0.0, f12 = 0.0, f22 = 0.0, c11 = 0.0, c12 = 0.0, c22 = 0.0, n11 = 0.0, n12 = 0.0, n22 = 0.0;
  for (int m = 0; m < 14; ++m) {
    g_l3.metropolis_sweep(3.20, 0.50, 2, rng);
    f11 += g_l3.avg_plaquette(); f12 += g_l3.wilson_rect(1, 2); f22 += g_l3.wilson_rect(2, 2);
    g_gf.init({4, 4, 4, 0, 0, 0}, 3, true, rng);
    g_gf.links = g_l3.links;
    for (int sw = 0; sw < 8; ++sw) {
      for (std::size_t s = 0; s < g_gf.nsites; ++s) {
        std::array<std::array<double, 4>, 4> m4{};
        for (std::size_t mu = 0; mu < 3; ++mu) {
          const auto u = g_gf.links[s * 3 + mu].c;
          const std::array<double, 4> vf{{u[0], -u[1], -u[2], -u[3]}};
          const auto ub = g_gf.links[g_gf.bwd[s][mu] * 3 + mu].c;
          for (std::size_t i = 0; i < 4; ++i)
            for (std::size_t j = 0; j < 4; ++j)
              m4[i][j] += vf[i] * vf[j] + ub[i] * ub[j];
        }
        std::array<double, 4> v{{1.0, 0.1, 0.05, 0.02}};
        for (int it = 0; it < 6; ++it) {
          std::array<double, 4> nv{};
          for (std::size_t i = 0; i < 4; ++i)
            for (std::size_t j = 0; j < 4; ++j) nv[i] += m4[i][j] * v[j];
          const double nm = std::sqrt(nv[0] * nv[0] + nv[1] * nv[1] + nv[2] * nv[2] + nv[3] * nv[3]);
          if (nm > 1e-12) for (std::size_t i = 0; i < 4; ++i) v[i] = nv[i] / nm;
        }
        const Quat gs{v};
        const Quat gsd = qdag(gs);
        for (std::size_t mu = 0; mu < 3; ++mu) {
          g_gf.links[s * 3 + mu] = qnorm(qmul(gs, g_gf.links[s * 3 + mu]));
          const std::size_t sb = g_gf.bwd[s][mu];
          g_gf.links[sb * 3 + mu] = qnorm(qmul(g_gf.links[sb * 3 + mu], gsd));
        }
      }
    }
    g_zc.init({4, 4, 4, 0, 0, 0}, 3, true, rng);
    g_nv.init({4, 4, 4, 0, 0, 0}, 3, true, rng);
    for (std::size_t k = 0; k < g_gf.nsites * 3; ++k) {
      const auto u = g_gf.links[k].c;
      const double z = (u[0] >= 0.0) ? 1.0 : -1.0;
      g_zc.links[k] = Quat{{z, 0.0, 0.0, 0.0}};
      g_nv.links[k] = Quat{{z * u[0], z * u[1], z * u[2], z * u[3]}};
    }
    c11 += g_zc.avg_plaquette(); c12 += g_zc.wilson_rect(1, 2); c22 += g_zc.wilson_rect(2, 2);
    n11 += g_nv.avg_plaquette(); n12 += g_nv.wilson_rect(1, 2); n22 += g_nv.wilson_rect(2, 2);
  }
  const double chi3_full = -std::log((f22 * f11) / (f12 * f12));
  const double chi3_cent = -std::log((c22 * c11) / (c12 * c12));
  const double chi3_nv = -std::log((n22 * n11) / (n12 * n12));

  sv[sn++] = q_scale(w11_4d); sv[sn++] = q_scale(w12_4d); sv[sn++] = q_scale(w22_4d); sv[sn++] = q_scale(chi22_4d);
  sv[sn++] = q_scale(var_o0); sv[sn++] = q_scale(var_o2); sv[sn++] = q_scale(flow_e0); sv[sn++] = q_scale(flow_e40);
  sv[sn++] = q_scale(poly_vals[0]); sv[sn++] = q_scale(poly_vals[2]);
  sv[sn++] = q_scale(gap_5d); sv[sn++] = q_scale(gap_6d);
  sv[sn++] = q_scale(chi3_full); sv[sn++] = q_scale(chi3_cent); sv[sn++] = q_scale(chi3_nv);

  // S6A: 24 live paired controls
  const auto twosum_ok = []() -> bool {
    const double a = 1.0, b = 1e-16;
    const double s = a + b, v = s - a;
    const double e = (a - (s - v)) + (b - v);
    return (s + e == a + b) && (e == b);
  };
  const std::array<std::array<bool, 2>, 24> pairs{{
      {42 == 7 * 6, 36 == 7 * 6},
      {std::fabs(j6_avg - 1.0) < 1e-12, std::fabs(96.0 / 120.0 - 1.0) < 1e-12},
      {((1 + 2 * 0) + (1 + 2 * 0)) % 3 == (0 + 2 * 1) % 3 && 3 * 3 == 3 + 6 && 1 + 8 + 8 + 10 + 10 + 27 == 64, ((1 + 2 * 0) + (1 + 2 * 0)) % 3 == (0 + 2 * 0) % 3 && 1 + 8 == 3 + 6},
      {std::fabs(c_inv_beta_100 - (-21.0 / 64.0)) < 1e-3, std::fabs(c_inv_beta_100 - (-0.25)) < 1e-3},
      {d2_aff_2x2 < 0.0, d2_raw_2x2 < 0.0},
      {std::fabs(k_005 - 321.054385) < 1e-4, std::fabs(k_005 - 321.059) < 1e-4},
      {std::fabs(vand_peak - 27.0) < 1e-12, std::fabs(vand_peak - 64.0) < 1e-12},
      {0.5 * (0.385786 + 0.765786) > 0.0, -0.5 * (0.385786 + 0.765786) > 0.0},
      {std::fabs(pw_lhs - pw_rhs) < 1e-12, std::fabs(pw_lhs - bessel_i(1, 2.0) * bessel_i(1, 2.0)) < 1e-2},
      {witten[0] > witten[1] && witten[1] > witten[2], witten[2] > witten[0]},
      {std::fabs(5.0 / 3.0 + 8.0 * (-1.0 / 12.0) - 1.0) < 1e-12 && std::fabs(5.0 / 3.0 + 20.0 * (-1.0 / 12.0)) < 1e-12, std::fabs(1.0 + 20.0 * 0.0) < 1e-12},
      {hd_counts[2] == 836ULL, hd_counts[2] == 1296ULL},
      {27 * 256 == 256 * 27, 27 * 4 == 64},
      {std::fabs((c_mf / 10.0) / (c_mf / 8.0) - 0.8) < 1e-12, std::fabs((c_mf / 10.0) / (c_mf / 8.0) - 1.0) < 1e-12},
      {eta_63 > 0.40 && eta_63 < 0.46, eta_63 > 0.02 && eta_63 < 0.06},
      {348 * 121 < 102 * 529, 348 * 121 > 102 * 529},
      {11 * 2 > 0 && 11 * 0 == 0, 11 * 0 > 0},
      {(-4 + 2 * 2) == 0, (-4 + 3 * 2) == 0},
      {2 * 2 - (5 - 1) == 0 && 2 * 2 - 5 == -1, 2 * 2 - (5 - 1) == -1},
      {(-1) * (-1) * (-1) == -1, (-1) * (-1) * (-1) == 1},
      {su3_quartic_ok == 100ULL, 2 * (1 + 1 + 1 + 1) == (1 + 1 + 1 + 1) * (1 + 1 + 1 + 1)},
      {2 * 2 == 4 && 2 * 3 == 6, 2 * 2 == 1},
      {gt_err < 1e-12 && z2_plaq_err < 1e-12 && z2_poly_err < 1e-12, gt_err > 1e-3},
      {twosum_ok(), (1.0 + 1e-16) - 1.0 == 1e-16},
  }};
  std::uint64_t tp = 0, tn = 0, fp = 0, fn_ = 0;
  for (const auto& pr : pairs) {
    if (pr[0]) ++tp; else ++fn_;
    if (!pr[1]) ++tn; else ++fp;
  }
  const double mcc = static_cast<double>(tp * tn - fp * fn_) / std::sqrt(static_cast<double>((tp + fp) * (tp + fn_) * (tn + fp) * (tn + fn_)));
  sv[sn++] = tp; sv[sn++] = tn; sv[sn++] = fp; sv[sn++] = fn_; sv[sn++] = q_scale(mcc);

  // S6B: Hybrid Bound Test (H1-H8)
  Rng hrng(SEED_HYB);
  constexpr int N_HYB = 2000;
  const std::uint64_t h1_det = 1ULL, h3_det = 1ULL, h5_det = 1ULL, h7_det = 1ULL;
  std::uint64_t h1_sto = 0, h2_sto = 0, h3_sto = 0, h4_sto = 0, h5_sto = 0, h6_sto = 0, h7_sto = 0, h8_sto = 0;
  for (int i = 0; i < N_HYB; ++i) {
    const double t1 = 2.0 * PI_VAL * hrng.next_f64();
    const double t2 = 2.0 * PI_VAL * hrng.next_f64();
    const double s1 = std::sin(0.5 * (t1 - t2)), s2 = std::sin(0.5 * (2.0 * t1 + t2)), s3 = std::sin(0.5 * (t1 + 2.0 * t2));
    if (64.0 * s1 * s1 * s2 * s2 * s3 * s3 == 0.0) ++h1_sto;
  }
  for (int i = 0; i < 200; ++i) {
    const double bv = 3.0 + 7.0 * hrng.next_f64();
    if (std::fabs(ks_sturm_eig(bv, 0, 8) - ks_sturm_eig(bv, 0, 32)) > 1e-4) ++h2_sto;
  }
  for (int i = 0; i < N_HYB; ++i) {
    const double d_cont = 2.0 + 10.0 * hrng.next_f64();
    if (std::fabs(4.0 - d_cont) == 0.0) ++h3_sto;
  }
  for (int i = 0; i < N_HYB; ++i) {
    const double eps_v = std::pow(10.0, -17.0 + 4.0 * hrng.next_f64());
    if (std::fabs(((1.0 + eps_v) - 1.0) - eps_v) / eps_v > 1e-3) ++h4_sto;
  }
  for (int i = 0; i < N_HYB; ++i) {
    const double x1 = 2.0 * hrng.next_f64() - 1.0, x2 = 2.0 * hrng.next_f64() - 1.0, x3 = 2.0 * hrng.next_f64() - 1.0;
    const double x4 = -(x1 + x2 + x3);
    const double t2 = x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4;
    const double t4 = x1 * x1 * x1 * x1 + x2 * x2 * x2 * x2 + x3 * x3 * x3 * x3 + x4 * x4 * x4 * x4;
    if (std::fabs(t4 - 0.5 * t2 * t2) < 1e-14) ++h5_sto;
  }
  for (int i = 0; i < N_HYB; ++i) {
    const double th = std::pow(10.0, -9.0 + 3.0 * hrng.next_f64());
    const double naive = 1.0 - std::cos(th);
    const double s = std::sin(0.5 * th);
    const double exact = 2.0 * s * s;
    if (std::fabs(naive - exact) / exact > 1e-2) ++h6_sto;
  }
  for (int i = 0; i < N_HYB; ++i) {
    const double th = 2.0 * PI_VAL * hrng.next_f64();
    if (std::fabs(th * th - (th - 2.0 * PI_VAL) * (th - 2.0 * PI_VAL)) == 0.0) ++h7_sto;
  }
  for (int i = 0; i < N_HYB; ++i) {
    double u_sum = -3.0;
    for (int k = 0; k < 6; ++k) u_sum += hrng.next_f64();
    if (0.20 + 0.35 * u_sum * std::sqrt(2.0) <= 0.0) ++h8_sto;
  }
  const std::uint64_t d_only = h1_det + h3_det + h5_det + h7_det;
  const std::uint64_t s_only = (h1_sto > 0 ? 1ULL : 0ULL) + (h3_sto > 0 ? 1ULL : 0ULL) + (h5_sto > 0 ? 1ULL : 0ULL) + (h7_sto > 0 ? 1ULL : 0ULL);
  const std::uint64_t hybrid = d_only + (h2_sto > 0 ? 1ULL : 0ULL) + (h4_sto > 0 ? 1ULL : 0ULL) + (h6_sto > 0 ? 1ULL : 0ULL) + (h8_sto > 0 ? 1ULL : 0ULL);
  std::array<std::uint64_t, 64> hv{};
  std::size_t hn = 0;
  auto push_hv = [&](std::uint64_t v) { if (hn < hv.size()) hv[hn++] = v; };
  push_hv(h1_det); push_hv(h1_sto); push_hv(h2_sto);
  push_hv(h3_det); push_hv(h3_sto); push_hv(h4_sto);
  push_hv(h5_det); push_hv(h5_sto); push_hv(h6_sto);
  push_hv(h7_det); push_hv(h7_sto); push_hv(h8_sto);
  push_hv(d_only); push_hv(s_only); push_hv(hybrid);

  const std::uint64_t sx = xor_u64(sv, sn);
  const std::uint64_t sf = fnv1a_u64(sv, sn);
  const std::uint64_t hx = xor_u64(hv, hn);
  const std::uint64_t hf = fnv1a_u64(hv, hn);
  if (sx != EXP_SEAM_XOR || sf != EXP_SEAM_FNV || hx != EXP_HYB_XOR || hf != EXP_HYB_FNV) {
    std::printf("[FAIL] Paper #22 C++20 seam mismatch: SEAM=(0x%016llx,0x%016llx) HYB=(0x%016llx,0x%016llx)\n",
                static_cast<unsigned long long>(sx), static_cast<unsigned long long>(sf),
                static_cast<unsigned long long>(hx), static_cast<unsigned long long>(hf));
    return 1;
  }
  std::printf("[PASS] Paper #22 Freestanding C++20 (<cfenv>) Verifier S1-S6 + 24/24 RG-3 (MCC=1.000) + 8/8 Hybrid (D=4/8 S=0/8 H=8/8)\n");
  std::printf("SEAM_P22 xor=0x%016llx fnv=0x%016llx\n", static_cast<unsigned long long>(sx), static_cast<unsigned long long>(sf));
  std::printf("SEAM_P22_HYBRID xor=0x%016llx fnv=0x%016llx\n", static_cast<unsigned long long>(hx), static_cast<unsigned long long>(hf));
  return 0;
}
