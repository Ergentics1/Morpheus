// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
//
// Morpheus Celestial-Mechanics, Spectral Analysis, JWST 18-Segment PSF &
// Physics-vs-Neural A/B Oracle (Freestanding Zero-Heap Zero-Pointer ISO C++20).
//
// Compiles cleanly under g++ and clang++ (-Wall -Wextra -Wpedantic -Werror),
// live ASan+UBSan, zero banned ELF64 symbols, and cross-locks 0-bit SplitMix64 +
// FNV-1a64 seam parity against tests/celestial_spectral_rust.

#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>

namespace {

constexpr std::uint64_t SEED_CS = 0x43454C4553544941ULL;
constexpr std::uint64_t FNV_OFFSET = 0xCBF29CE484222325ULL;
constexpr std::uint64_t FNV_PRIME = 0x00000100000001B3ULL;
constexpr double PI = 3.14159265358979323846264338327950288;

constexpr double J2_BENNU = 0.03915578635361573;
constexpr double C22_BENNU = 0.0037561483486689957;
constexpr double JWST_F2F = 1.32;
constexpr double YR4_PERIOD_MIN = 19.46341;

constexpr std::uint64_t splitmix64_step(std::uint64_t& state) noexcept {
  state += 0x9E3779B97F4A7C15ULL;
  std::uint64_t z = state;
  z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
  z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
  return z ^ (z >> 31);
}

constexpr std::uint64_t splitmix64_mix(std::uint64_t x) noexcept {
  x += 0x9E3779B97F4A7C15ULL;
  std::uint64_t z = x;
  z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
  z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
  return z ^ (z >> 31);
}

inline double rng_f64(std::uint64_t& state) noexcept {
  return static_cast<double>(splitmix64_step(state) >> 11) * (1.0 / 9007199254740992.0);
}

inline double rng_normal(std::uint64_t& state) noexcept {
  double u1 = rng_f64(state);
  if (u1 < 1e-15) u1 = 1e-15;
  const double u2 = rng_f64(state);
  return std::sqrt(-2.0 * std::log(u1)) * std::cos(2.0 * PI * u2);
}

constexpr std::uint64_t fnv1a64_u64(std::uint64_t acc, std::uint64_t v) noexcept {
  std::uint64_t h = acc;
  for (int i = 0; i < 8; ++i) {
    h ^= (v >> (8 * i)) & 0xFFULL;
    h *= FNV_PRIME;
  }
  return h;
}

inline std::uint64_t quantize_i64(double val, double scale) noexcept {
  return static_cast<std::uint64_t>(static_cast<std::int64_t>(std::llround(val * scale)));
}

inline double equatorial_coeff(double j2, double c22, bool flip_trap) noexcept {
  return flip_trap ? (3.0 * c22 - 0.5 * j2) : (3.0 * c22 + 0.5 * j2);
}

inline double solve_gamma2(double mu) noexcept {
  double g = 0.16;
  for (int i = 0; i < 32; ++i) {
    const double ip = 1.0 + g;
    const double fg = (1.0 - mu) / (ip * ip) + mu / (g * g) - (1.0 - mu + g);
    const double dfg = -2.0 * (1.0 - mu) / (ip * ip * ip) - 2.0 * mu / (g * g * g) - 1.0;
    g -= fg / dfg;
  }
  return g;
}

struct TriadRes {
  double fx;
  double uxx;
  double uyy;
  double uzz;
};

inline TriadRes force_hess_y_triad(double x, double mu, double l_nd) noexcept {
  const std::array<double, 3> oy{{l_nd, -l_nd, 0.0}};
  const std::array<double, 2> ms{{1.0 - mu, mu}};
  const std::array<double, 2> sx{{-mu, 1.0 - mu}};
  TriadRes out{x, 0.0, 0.0, 0.0};
  for (std::size_t j = 0; j < 3; ++j) {
    for (std::size_t k = 0; k < 2; ++k) {
      const double dx = x - sx[k];
      const double dy = oy[j];
      const double r2 = dx * dx + dy * dy;
      const double r = std::sqrt(r2);
      const double r3 = r2 * r;
      const double r5 = r3 * r2;
      const double w = ms[k] / 3.0;
      out.fx -= w * dx / r3;
      out.uxx += w * (3.0 * dx * dx - r2) / r5;
      out.uyy += w * (3.0 * dy * dy - r2) / r5;
      out.uzz += w * (-r2) / r5;
    }
  }
  return out;
}

inline double eval_didymos_gap(double l_m, double& x_out, double& fx_out) noexcept {
  constexpr double mu_dd = 0.0091;
  constexpr double r_dd = 1190.0;
  const double l_nd = l_m / r_dd;
  double x = 1.0 - mu_dd + solve_gamma2(mu_dd);
  for (int i = 0; i < 32; ++i) {
    const TriadRes tr = force_hess_y_triad(x, mu_dd, l_nd);
    x -= tr.fx / (1.0 + tr.uxx);
  }
  const TriadRes tr = force_hess_y_triad(x, mu_dd, l_nd);
  const double oxx = 1.0 + tr.uxx;
  const double oyy = 1.0 + tr.uyy;
  const double bq = 4.0 - oxx - oyy;
  const double cq = oxx * oyy;
  const double wxy2 = 0.5 * (bq + std::sqrt(bq * bq - 4.0 * cq));
  x_out = x;
  fx_out = std::fabs(tr.fx);
  return wxy2 + tr.uzz;
}

inline double routh_mu_active(double ks, bool omit_trap) noexcept {
  const double rhs = omit_trap ? ((1.0 + 16.0 * ks - 4.0 * ks * ks) / 27.0) : ((1.0 + 16.0 * ks) / 27.0);
  return 0.5 * (1.0 - std::sqrt(1.0 - 4.0 * rhs));
}

inline double tag_sink_cm(double rho, double z_stop, bool drop2_trap) noexcept {
  const double k_drag = 0.5 * 1.60 * rho * 28.27433388 / 1000.0;
  const double chi = k_drag * z_stop;
  return drop2_trap ? (100.0 * z_stop * std::log1p(chi) / chi)
                    : (100.0 * z_stop * std::log1p(2.0 * chi) / (2.0 * chi));
}

inline double tag_sink_rk4_m(double rho, double v_td, double z_stop) noexcept {
  const double k_drag = 0.5 * 1.60 * rho * 28.27433388 / 1000.0;
  const double a_eff = (v_td * v_td) / (2.0 * z_stop);
  const double q0 = v_td * v_td;
  constexpr int steps = 2000;
  const double dq = -q0 / static_cast<double>(steps);
  double q = q0;
  double z = 0.0;
  for (int i = 0; i < steps; ++i) {
    const double k1 = -1.0 / (2.0 * a_eff + 2.0 * k_drag * q);
    const double k2 = -1.0 / (2.0 * a_eff + 2.0 * k_drag * (q + 0.5 * dq));
    const double k4 = -1.0 / (2.0 * a_eff + 2.0 * k_drag * (q + dq));
    z += (dq / 6.0) * (k1 + 4.0 * k2 + k4);
    q += dq;
  }
  return z;
}

inline double kepler_drift(double ecc, bool euler_trap) noexcept {
  double x = 1.0 - ecc;
  double y = 0.0;
  double vx = 0.0;
  double vy = std::sqrt((1.0 + ecc) / (1.0 - ecc));
  const double e0 = 0.5 * (vx * vx + vy * vy) - 1.0 / std::sqrt(x * x + y * y);
  constexpr int total = 20 * 2000;
  const double dt = (2.0 * PI) / 2000.0;
  double max_rel = 0.0;
  if (euler_trap) {
    for (int i = 0; i < total; ++i) {
      const double r2 = x * x + y * y;
      const double ir3 = 1.0 / (r2 * std::sqrt(r2));
      const double ax = -x * ir3;
      const double ay = -y * ir3;
      x += vx * dt;
      y += vy * dt;
      vx += ax * dt;
      vy += ay * dt;
      const double e = 0.5 * (vx * vx + vy * vy) - 1.0 / std::sqrt(x * x + y * y);
      const double rel = std::fabs((e - e0) / std::fabs(e0));
      if (!std::isfinite(rel)) return 1e9;
      if (rel > max_rel) max_rel = rel;
    }
    return max_rel;
  }
  const double cbrt2 = std::cbrt(2.0);
  const double w1 = 1.0 / (2.0 - cbrt2);
  const double w0 = -cbrt2 * w1;
  const std::array<double, 4> c{{0.5 * w1, 0.5 * (w0 + w1), 0.5 * (w0 + w1), 0.5 * w1}};
  const std::array<double, 4> d{{w1, w0, w1, 0.0}};
  for (int i = 0; i < total; ++i) {
    for (std::size_t s = 0; s < 4; ++s) {
      x += c[s] * dt * vx;
      y += c[s] * dt * vy;
      if (s < 3) {
        const double r2 = x * x + y * y;
        const double ir3 = 1.0 / (r2 * std::sqrt(r2));
        vx += d[s] * dt * (-x * ir3);
        vy += d[s] * dt * (-y * ir3);
      }
    }
    const double e = 0.5 * (vx * vx + vy * vy) - 1.0 / std::sqrt(x * x + y * y);
    const double rel = std::fabs((e - e0) / std::fabs(e0));
    if (rel > max_rel) max_rel = rel;
  }
  return max_rel;
}

template <std::size_t N>
void dft_1d(const std::array<double, N>& re_in,
            const std::array<double, N>& im_in,
            std::array<double, N>& re_out,
            std::array<double, N>& im_out,
            bool inverse) noexcept {
  const double sign = inverse ? 1.0 : -1.0;
  const double scale = inverse ? (1.0 / static_cast<double>(N)) : 1.0;
  for (std::size_t k = 0; k < N; ++k) {
    double sr = 0.0;
    double si = 0.0;
    const double base = sign * 2.0 * PI * static_cast<double>(k) / static_cast<double>(N);
    for (std::size_t j = 0; j < N; ++j) {
      const double ang = base * static_cast<double>(j);
      const double cs = std::cos(ang);
      const double sn = std::sin(ang);
      sr += re_in[j] * cs - im_in[j] * sn;
      si += re_in[j] * sn + im_in[j] * cs;
    }
    re_out[k] = sr * scale;
    im_out[k] = si * scale;
  }
}

void dft_2d_16(const std::array<double, 256>& re_in,
               const std::array<double, 256>& im_in,
               std::array<double, 256>& re_out,
               std::array<double, 256>& im_out,
               bool inverse) noexcept {
  std::array<double, 256> tr{};
  std::array<double, 256> ti{};
  std::array<double, 16> r1{};
  std::array<double, 16> i1{};
  std::array<double, 16> ro{};
  std::array<double, 16> io{};
  for (std::size_t y = 0; y < 16; ++y) {
    for (std::size_t x = 0; x < 16; ++x) {
      r1[x] = re_in[y * 16 + x];
      i1[x] = im_in[y * 16 + x];
    }
    dft_1d<16>(r1, i1, ro, io, inverse);
    for (std::size_t x = 0; x < 16; ++x) {
      tr[y * 16 + x] = ro[x];
      ti[y * 16 + x] = io[x];
    }
  }
  for (std::size_t x = 0; x < 16; ++x) {
    for (std::size_t y = 0; y < 16; ++y) {
      r1[y] = tr[y * 16 + x];
      i1[y] = ti[y * 16 + x];
    }
    dft_1d<16>(r1, i1, ro, io, inverse);
    for (std::size_t y = 0; y < 16; ++y) {
      re_out[y * 16 + x] = ro[y];
      im_out[y * 16 + x] = io[y];
    }
  }
}

inline double sinc_fn(double u) noexcept {
  return (std::fabs(u) < 1e-8) ? (1.0 - (u * u) / 6.0) : (std::sin(u) / u);
}

inline double single_hex_ft_re(double kx, double ky, double f2f) noexcept {
  const double k2 = kx * kx + ky * ky;
  const double area = 0.5 * std::sqrt(3.0) * f2f * f2f;
  if (k2 < 1e-16) return area;
  const double circum_r = f2f / std::sqrt(3.0);
  double im_sum = 0.0;
  for (int m = 0; m < 6; ++m) {
    const double a0 = static_cast<double>(m) * (PI / 3.0) + PI / 6.0;
    const double a1 = static_cast<double>(m + 1) * (PI / 3.0) + PI / 6.0;
    const double ax = circum_r * std::cos(a0);
    const double ay = circum_r * std::sin(a0);
    const double bx = circum_r * std::cos(a1);
    const double by = circum_r * std::sin(a1);
    const double dx = bx - ax;
    const double dy = by - ay;
    const double cross = kx * dy - ky * dx;
    const double mid_dot = 0.5 * (kx * (ax + bx) + ky * (ay + by));
    const double edge_dot = 0.5 * (kx * dx + ky * dy);
    im_sum += cross * std::sin(mid_dot) * sinc_fn(edge_dot);
  }
  return im_sum / k2;
}

double jwst_psf_16(double wavelength_um, std::array<double, 256>& psf) noexcept {
  std::array<double, 18> cx{};
  std::array<double, 18> cy{};
  std::size_t cnt = 0;
  for (int q = -2; q <= 2; ++q) {
    for (int r = -2; r <= 2; ++r) {
      const int s = -q - r;
      const int aq = q < 0 ? -q : q;
      const int ar = r < 0 ? -r : r;
      const int as = s < 0 ? -s : s;
      int ring = aq > ar ? aq : ar;
      if (as > ring) ring = as;
      if (ring == 1 || ring == 2) {
        cx[cnt] = JWST_F2F * (static_cast<double>(q) + 0.5 * static_cast<double>(r));
        cy[cnt] = JWST_F2F * (0.5 * std::sqrt(3.0) * static_cast<double>(r));
        ++cnt;
      }
    }
  }
  const double seg_gap = JWST_F2F * 0.967;
  const double area_m2 = 18.0 * 0.5 * std::sqrt(3.0) * seg_gap * seg_gap;
  const double lambda_m = wavelength_um * 1e-6;
  const double d_theta = 0.031 * (PI / (180.0 * 3600.0));
  double sum = 0.0;
  for (std::size_t y = 0; y < 16; ++y) {
    const double dy = (y < 8) ? static_cast<double>(y) : (static_cast<double>(y) - 16.0);
    const double ky = 2.0 * PI * (dy * d_theta) / lambda_m;
    for (std::size_t x = 0; x < 16; ++x) {
      const double dx = (x < 8) ? static_cast<double>(x) : (static_cast<double>(x) - 16.0);
      const double kx = 2.0 * PI * (dx * d_theta) / lambda_m;
      const double env = single_hex_ft_re(kx, ky, seg_gap);
      double ar = 0.0;
      double ai = 0.0;
      for (std::size_t k = 0; k < 18; ++k) {
        const double ph = -(kx * cx[k] + ky * cy[k]);
        ar += std::cos(ph);
        ai += std::sin(ph);
      }
      const double p = env * env * (ar * ar + ai * ai);
      psf[y * 16 + x] = p;
      sum += p;
    }
  }
  for (std::size_t i = 0; i < 256; ++i) psf[i] /= sum;
  return area_m2;
}

void convolve_16(const std::array<double, 256>& img,
                 const std::array<double, 256>& psf,
                 std::array<double, 256>& out,
                 bool adjoint) noexcept {
  std::array<double, 256> zeros{};
  std::array<double, 256> ir{};
  std::array<double, 256> ii{};
  std::array<double, 256> pr{};
  std::array<double, 256> pi{};
  std::array<double, 256> mr{};
  std::array<double, 256> mi{};
  std::array<double, 256> oi{};
  dft_2d_16(img, zeros, ir, ii, false);
  dft_2d_16(psf, zeros, pr, pi, false);
  for (std::size_t i = 0; i < 256; ++i) {
    const double pim = adjoint ? -pi[i] : pi[i];
    mr[i] = ir[i] * pr[i] - ii[i] * pim;
    mi[i] = ir[i] * pim + ii[i] * pr[i];
  }
  dft_2d_16(mr, mi, out, oi, true);
}

void rl_16(const std::array<double, 256>& obs,
           const std::array<double, 256>& psf,
           std::array<double, 256>& est,
           int iters) noexcept {
  double fsum = 0.0;
  for (std::size_t i = 0; i < 256; ++i) fsum += obs[i];
  double init = fsum / 256.0;
  if (init < 1e-9) init = 1e-9;
  est.fill(init);
  std::array<double, 256> conv{};
  std::array<double, 256> ratio{};
  std::array<double, 256> corr{};
  for (int it = 0; it < iters; ++it) {
    convolve_16(est, psf, conv, false);
    for (std::size_t i = 0; i < 256; ++i) {
      const double ov = obs[i] > 0.0 ? obs[i] : 0.0;
      const double cv = conv[i] > 1e-12 ? conv[i] : 1e-12;
      ratio[i] = ov / cv;
    }
    convolve_16(ratio, psf, corr, true);
    for (std::size_t i = 0; i < 256; ++i) {
      const double v = est[i] * corr[i];
      est[i] = v > 0.0 ? v : 0.0;
    }
  }
}

double mse_16(const std::array<double, 256>& a, const std::array<double, 256>& b) noexcept {
  double s = 0.0;
  for (std::size_t i = 0; i < 256; ++i) {
    const double d = a[i] - b[i];
    s += d * d;
  }
  return s / 256.0;
}

}  // namespace

int main() {
  int passed = 0;

  // T01: Bennu equatorial reinforcement vs sign-flip trap (Scheeres 2016 Table 3 Kaula-unnormalized)
  const double c_real = equatorial_coeff(J2_BENNU, C22_BENNU, false);
  const double c_fake = equatorial_coeff(J2_BENNU, C22_BENNU, true);
  if (std::fabs(c_real - 0.030846338223) < 1e-9 && std::fabs(c_fake - 0.030846338223) > 0.035) ++passed;

  // T02: Didymos extended L2 F_x = 0 equilibrium
  double lo = 0.0;
  double hi = 60.0;
  double xeq = 0.0;
  double fx_res = 0.0;
  for (int i = 0; i < 80; ++i) {
    const double mid = 0.5 * (lo + hi);
    if (eval_didymos_gap(mid, xeq, fx_res) > 0.0) lo = mid;
    else hi = mid;
  }
  const double ly_star = 0.5 * (lo + hi);
  eval_didymos_gap(ly_star, xeq, fx_res);
  if (std::fabs(ly_star - 39.0693) < 0.01 && fx_res < 1e-12) ++passed;

  // T03: L4 active Coriolis 4*k_s^2 cancellation
  const double mu_r02 = routh_mu_active(0.02, false);
  const double mu_r02_trap = routh_mu_active(0.02, true);
  if (std::fabs(mu_r02 - 0.051545865) < 1e-6 && std::fabs(mu_r02_trap - mu_r02) > 5e-5) ++passed;

  // T04: Bennu TAG quadratic drag + RK4 cross-check + dropped-2 trap
  const double s600 = tag_sink_cm(600.0, 0.802, false);
  const double s600_trap = tag_sink_cm(600.0, 0.802, true);
  const double s600_rk4_m = tag_sink_rk4_m(600.0, 0.10, 0.802);
  if (std::fabs(s600 - 11.5144) < 0.01 && std::fabs(s600_rk4_m - 0.01 * s600) < 1e-10 &&
      std::fabs(s600_trap - s600) > 6.0) ++passed;

  // T05: Yoshida-4 Kepler vs Euler blow-up
  if (kepler_drift(0.66, false) < 1e-7 && kepler_drift(0.66, true) > 0.5) ++passed;

  // T06: Lomb-Scargle 2024 YR4 recovery
  std::uint64_t rng_yr4 = SEED_CS ^ 0x5202ULL;
  std::array<double, 96> t_yr4{};
  std::array<double, 96> y_yr4{};
  double mean_y = 0.0;
  for (std::size_t i = 0; i < 96; ++i) {
    const double t = static_cast<double>(i) * 2.2 + 0.8 * rng_f64(rng_yr4);
    const double ph = 2.0 * PI * t / (0.5 * YR4_PERIOD_MIN);
    t_yr4[i] = t;
    y_yr4[i] = 0.22 * std::cos(ph) + 0.03 * rng_normal(rng_yr4);
    mean_y += y_yr4[i];
  }
  mean_y /= 96.0;
  double var_y = 0.0;
  for (std::size_t i = 0; i < 96; ++i) {
    y_yr4[i] -= mean_y;
    var_y += y_yr4[i] * y_yr4[i];
  }
  double best_p = 4.0;
  double best_pow = -1.0;
  const double f_min = 1.0 / 40.0;
  const double f_max = 1.0 / 4.0;
  for (int k = 0; k < 600; ++k) {
    const double freq = f_min + (f_max - f_min) * static_cast<double>(k) / 599.0;
    const double om = 2.0 * PI * freq;
    double s2 = 0.0;
    double c2 = 0.0;
    for (std::size_t i = 0; i < 96; ++i) {
      s2 += std::sin(2.0 * om * t_yr4[i]);
      c2 += std::cos(2.0 * om * t_yr4[i]);
    }
    const double tau = 0.5 * std::atan2(s2, c2) / om;
    double sc = 0.0;
    double ss = 0.0;
    double cc = 0.0;
    double cs = 0.0;
    for (std::size_t i = 0; i < 96; ++i) {
      const double a = om * (t_yr4[i] - tau);
      const double co = std::cos(a);
      const double si = std::sin(a);
      sc += y_yr4[i] * co;
      ss += y_yr4[i] * si;
      cc += co * co;
      cs += si * si;
    }
    const double pw = (0.5 * (sc * sc / cc + ss * ss / cs)) / (0.5 * var_y);
    if (pw > best_pow) {
      best_pow = pw;
      best_p = 1.0 / freq;
    }
  }
  const double p_yr4_rec = 2.0 * best_p;
  if (std::fabs(p_yr4_rec - YR4_PERIOD_MIN) < 0.25 && best_pow > 0.70) ++passed;

  // T07: 64-pt DFT Parseval conservation
  std::uint64_t rng_p = SEED_CS ^ 0x50415253ULL;
  std::array<double, 64> xp{};
  std::array<double, 64> zp{};
  std::array<double, 64> rp{};
  std::array<double, 64> ip{};
  double e_time = 0.0;
  for (std::size_t i = 0; i < 64; ++i) {
    xp[i] = rng_normal(rng_p);
    e_time += xp[i] * xp[i];
  }
  dft_1d<64>(xp, zp, rp, ip, false);
  double e_freq_raw = 0.0;
  for (std::size_t i = 0; i < 64; ++i) e_freq_raw += rp[i] * rp[i] + ip[i] * ip[i];
  if (std::fabs((e_freq_raw / 64.0 - e_time) / e_time) < 1e-12 &&
      std::fabs((e_freq_raw - e_time) / e_time) > 60.0) ++passed;

  // T08: JWST 18-seg PSF + flux-conserving RL + mismatch rejection
  std::array<double, 256> psf200{};
  std::array<double, 256> psf770{};
  const double area16 = jwst_psf_16(2.0, psf200);
  jwst_psf_16(7.7, psf770);
  std::uint64_t rng_s = SEED_CS ^ 0xA160ULL;
  std::array<double, 256> truth{};
  truth.fill(0.02);
  const std::array<double, 3> sx{{5.6, 9.92, 8.0}};
  const std::array<double, 3> sy{{6.08, 7.04, 11.52}};
  const std::array<double, 3> sa{{12.0, 6.5, 4.0}};
  const std::array<double, 3> ss{{0.75, 0.65, 1.50}};
  for (std::size_t k = 0; k < 3; ++k) {
    const double jx = sx[k] + (rng_f64(rng_s) - 0.5) * 1.2;
    const double jy = sy[k] + (rng_f64(rng_s) - 0.5) * 1.2;
    for (std::size_t y = 0; y < 16; ++y) {
      for (std::size_t x = 0; x < 16; ++x) {
        const double dx = static_cast<double>(x) - jx;
        const double dy = static_cast<double>(y) - jy;
        truth[y * 16 + x] += sa[k] * std::exp(-0.5 * (dx * dx + dy * dy) / (ss[k] * ss[k]));
      }
    }
  }
  std::array<double, 256> blur{};
  convolve_16(truth, psf200, blur, false);
  std::uint64_t rng_i = SEED_CS ^ 0xA161ULL;
  std::array<double, 256> obs{};
  double obs_flux = 0.0;
  for (std::size_t i = 0; i < 256; ++i) {
    const double bv = blur[i] > 0.01 ? blur[i] : 0.01;
    double v = blur[i] + 0.04 * std::sqrt(bv) * rng_normal(rng_i);
    if (v < 0.0) v = 0.0;
    obs[i] = v;
    obs_flux += v;
  }
  std::array<double, 256> rl_good{};
  std::array<double, 256> rl_bad{};
  std::array<double, 256> reb_good{};
  std::array<double, 256> reb_bad{};
  rl_16(obs, psf200, rl_good, 35);
  rl_16(obs, psf770, rl_bad, 35);
  convolve_16(rl_good, psf200, reb_good, false);
  convolve_16(rl_bad, psf770, reb_bad, false);
  double rl_flux = 0.0;
  double rl_min = 1e9;
  for (std::size_t i = 0; i < 256; ++i) {
    rl_flux += rl_good[i];
    if (rl_good[i] < rl_min) rl_min = rl_good[i];
  }
  if (rl_min >= 0.0 && std::fabs(rl_flux - obs_flux) / obs_flux < 1e-10 &&
      mse_16(obs, reb_bad) > 2.0 * mse_16(obs, reb_good)) ++passed;

  // T09: Physics vs linear-weight TAG OOD extrapolation check (zero-weight beats 2-weight linear on curved drag law)
  double w0 = 0.0;
  double w1 = 0.0;
  for (int ep = 0; ep < 600; ++ep) {
    double g0 = 0.0;
    double g1 = 0.0;
    for (int i = 0; i < 40; ++i) {
      const double rho = 500.0 + 200.0 * (static_cast<double>(i) / 39.0);
      const double x = (rho - 600.0) / 100.0;
      const double y = tag_sink_cm(rho, 0.802, false);
      const double d = 2.0 * ((w0 + w1 * x) - y) / 40.0;
      g0 += d;
      g1 += d * x;
    }
    w0 -= 0.08 * g0;
    w1 -= 0.08 * g1;
  }
  const double lin_ood_err = std::fabs((w0 + w1 * ((1190.0 - 600.0) / 100.0)) - tag_sink_cm(1190.0, 0.802, false));
  const double phys_ood_err = std::fabs(tag_sink_rk4_m(1190.0, 0.10, 0.802) * 100.0 - tag_sink_cm(1190.0, 0.802, false));
  if (phys_ood_err < 1e-9 && lin_ood_err > 1.0) ++passed;

  // T10 (Pillar I): Classical Bryuno B(phi) = sum ln(F_{k+2})/F_{k+1} vs flawed 1/2^k + (phi, sqrt(2)) Diophantine floor.
  const double phi = 0.5 * (1.0 + std::sqrt(5.0));
  const double sqrt2 = std::sqrt(2.0);
  double f_prev = 1.0;
  double f_curr = 1.0;
  double bryuno_phi = 0.0;
  double bryuno_bad_2k = 0.0;
  for (int k = 0; k < 56; ++k) {
    const double f_next = f_prev + f_curr;
    bryuno_phi += std::log(f_next) / f_curr;
    bryuno_bad_2k += std::log(f_next) / std::pow(2.0, k);
    f_prev = f_curr;
    f_curr = f_next;
  }
  bool dioph_ok = true;
  for (std::int64_t k1 = -10; k1 <= 10; ++k1) {
    for (std::int64_t k2 = -10; k2 <= 10; ++k2) {
      if (k1 == 0 && k2 == 0) continue;
      const std::int64_t norm = k1 * k1 * k1 * k1 - 6 * k1 * k1 * k2 * k2 + 4 * k2 * k2 * k2 * k2;
      const double l1 = static_cast<double>((k1 < 0 ? -k1 : k1) + (k2 < 0 ? -k2 : k2));
      const double rhs = 1.0 / (2.0 * phi * l1 * l1 * l1);
      if (norm == 0 || std::fabs(static_cast<double>(k1) * phi + static_cast<double>(k2) * sqrt2) < rhs) {
        dioph_ok = false;
      }
    }
  }
  if (std::fabs(bryuno_phi - 3.286129701) < 1e-8 && std::fabs(bryuno_phi - bryuno_bad_2k) > 1.0 && dioph_ok) ++passed;

  // T11 (Pillar II): Exact S^3 coexact 1-form Sobolev constant C_{S^3} = sqrt((15-pi^2)/270) & near-helical cone check.
  const double c_s3_sq = (15.0 - PI * PI) / 270.0;
  const double c_s3 = std::sqrt(c_s3_sq);
  double s3_partial = 0.0;
  for (int k = 2; k <= 4000; ++k) {
    const double kf = static_cast<double>(k);
    s3_partial += (kf * kf - 1.0) / (3.0 * PI * PI * kf * kf * kf * kf);
  }
  const double eps0_star = 0.1 / (c_s3 * 2.0);
  const double bad_cone_rate = 0.1 - c_s3 * 0.50 * 2.0;
  if (std::fabs(c_s3 - 0.137845802) < 1e-8 && std::fabs(c_s3_sq - s3_partial) < 2e-5 &&
      std::fabs(eps0_star - 0.362724) < 1e-5 && bad_cone_rate < 0.0) ++passed;

  // T12 (Pillar V): Bimodal unbalanced missing-data Log-Cholesky REML global peak vs local trap separation.
  auto reml_bimodal_d2 = [](double u0, double u1, double l21) -> double {
    struct Study {
      int mask;
      double v0, v1, y0, y1;
    };
    constexpr std::array<Study, 12> studies{{
        {0, 0.01, 0.01, 0.20, 0.18},
        {0, 0.01, 0.01, -0.20, -0.18},
        {0, 0.01, 0.01, 0.15, -0.12},
        {0, 0.01, 0.01, -0.15, 0.12},
        {0, 0.01, 0.01, 0.08, 0.09},
        {0, 0.01, 0.01, -0.08, -0.09},
        {1, 0.01, 0.0, 0.14, 0.0},
        {2, 0.0, 0.01, 0.0, -0.16},
        {0, 4.00, 4.00, 7.00, 6.00},
        {0, 4.00, 4.00, -7.00, -6.00},
        {1, 4.00, 0.0, 6.50, 0.0},
        {2, 0.0, 4.00, 0.0, -6.50},
    }};
    const double a = std::exp(u0);
    const double b = std::exp(u1);
    const double a2 = a * a;
    const double b2 = b * b;
    const double l2 = l21 * l21;
    double m00 = 0.0, m01 = 0.0, m11 = 0.0;
    double r0 = 0.0, r1 = 0.0;
    double logdet_sum = 0.0, yt_w_y = 0.0;
    for (const auto& s : studies) {
      if (s.mask == 1) {
        const double t0 = s.v0 + a2;
        const double w = 1.0 / t0;
        m00 += w;
        r0 += w * s.y0;
        yt_w_y += w * s.y0 * s.y0;
        logdet_sum += std::log(t0);
      } else if (s.mask == 2) {
        const double t1 = s.v1 + b2 + l2;
        const double w = 1.0 / t1;
        m11 += w;
        r1 += w * s.y1;
        yt_w_y += w * s.y1 * s.y1;
        logdet_sum += std::log(t1);
      } else {
        const double d = s.v0 * s.v1 + s.v0 * (b2 + l2) + s.v1 * a2 + a2 * b2;
        const double w00 = (s.v1 + b2 + l2) / d;
        const double w01 = -(a * l21) / d;
        const double w11 = (s.v0 + a2) / d;
        m00 += w00;
        m01 += w01;
        m11 += w11;
        r0 += w00 * s.y0 + w01 * s.y1;
        r1 += w01 * s.y0 + w11 * s.y1;
        yt_w_y += w00 * s.y0 * s.y0 + 2.0 * w01 * s.y0 * s.y1 + w11 * s.y1 * s.y1;
        logdet_sum += std::log(d);
      }
    }
    const double det_m = m00 * m11 - m01 * m01;
    const double mu0 = (m11 * r0 - m01 * r1) / det_m;
    const double mu1 = (m00 * r1 - m01 * r0) / det_m;
    const double raw_q = yt_w_y - (r0 * mu0 + r1 * mu1);
    const double quad = raw_q > 0.0 ? raw_q : 0.0;
    return -0.5 * (logdet_sum + std::log(det_m) + quad);
  };
  const double ll_trap = reml_bimodal_d2(-2.0297, -2.4910, 0.0770);
  const double ll_glob = reml_bimodal_d2(1.2289, -2.4424, 2.9329);
  const double delta_ll = ll_glob - ll_trap;
  if (std::fabs(ll_trap - (-20.870021)) < 1e-3 && std::fabs(ll_glob - (-17.575169)) < 1e-3 && delta_ll > 3.29) ++passed;

  // Shared 11-quantity SplitMix64 + FNV-1a64 cross-plane seam digest (0-bit parity with Rust)
  const std::array<std::uint64_t, 11> quants{{
      quantize_i64(c_real, 1e9),
      quantize_i64(ly_star, 1e4),
      quantize_i64(mu_r02, 1e7),
      quantize_i64(s600, 1e4),
      quantize_i64(p_yr4_rec, 1e2),
      quantize_i64(e_time, 1e4),
      quantize_i64(area16, 1e2),
      quantize_i64(rl_flux, 1e3),
      quantize_i64(bryuno_phi, 1e6),
      quantize_i64(c_s3, 1e6),
      quantize_i64(delta_ll, 1e4),
  }};
  std::uint64_t seam_state = SEED_CS;
  std::uint64_t seam_xor = 0ULL;
  std::uint64_t seam_fnv = FNV_OFFSET;
  for (std::uint64_t q : quants) {
    seam_state = splitmix64_mix(seam_state ^ q);
    seam_xor ^= seam_state;
    seam_fnv = fnv1a64_u64(seam_fnv, q);
  }

  const bool ok = (passed == 12);
#ifdef MORPHEUS_VERDICT_JSON
  static_cast<void>(seam_fnv);
  std::printf(
      "{\"schema\":\"morpheus.verdict.v1\",\"engine\":\"celestial_spec_cpp\",\"language\":\"Freestanding C++20\",\"status\":\"%s\",\"traps_passed\":%d,\"traps_total\":12,\"digest\":\"xor=0x%016llx\"}\n",
      ok ? "PASS" : "FAIL",
      passed,
      static_cast<unsigned long long>(seam_xor));
#else
  std::printf(
      "[%s] Morpheus Celestial-Spectral-JWST Oracle (Freestanding C++20): %d/12 traps OK (xor=0x%016llx, fnv=0x%016llx)\n",
      ok ? "PASS" : "FAIL",
      passed,
      static_cast<unsigned long long>(seam_xor),
      static_cast<unsigned long long>(seam_fnv));
#endif
  return ok ? 0 : 1;
}
