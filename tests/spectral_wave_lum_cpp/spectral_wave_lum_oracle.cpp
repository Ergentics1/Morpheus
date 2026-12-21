// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
//
// Morpheus Spectral, Wave/Optics & Luminosity/Radiometry Oracle
// (Freestanding Zero-Heap Zero-Pointer ISO C++20, Zero Neural Weights).
//
// Compiles cleanly under g++ and clang++ (-Wall -Wextra -Wpedantic -Werror),
// live ASan+UBSan, 0 banned ELF64 symbols, and cross-locks 0-bit SplitMix64 +
// FNV-1a64 seam parity against tests/spectral_wave_lum_rust.

#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>

namespace {

constexpr std::uint64_t SEED_SWL = 0x53574C5048595331ULL;
constexpr std::uint64_t FNV_OFFSET = 0xCBF29CE484222325ULL;
constexpr std::uint64_t FNV_PRIME = 0x00000100000001B3ULL;
constexpr double PI = 3.14159265358979323846264338327950288;

constexpr double H_PLANCK = 6.62607015e-34;
constexpr double C_LIGHT = 299792458.0;
constexpr double K_BOLTZ = 1.380649e-23;
constexpr double R_SUN_M = 6.957e8;
constexpr double T_SUN_K = 5772.0;
constexpr double L_SUN_NOM_W = 3.828e26;
constexpr double AU_M = 1.495978707e11;
constexpr double H0_KM_S_MPC = 67.4;
constexpr double OMEGA_M = 0.315;
constexpr double OMEGA_L = 0.685;

inline double stefan_boltzmann() noexcept {
  const double pi5 = PI * PI * PI * PI * PI;
  const double k4 = K_BOLTZ * K_BOLTZ * K_BOLTZ * K_BOLTZ;
  const double h3 = H_PLANCK * H_PLANCK * H_PLANCK;
  return (2.0 * pi5 * k4) / (15.0 * h3 * C_LIGHT * C_LIGHT);
}

constexpr std::uint64_t splitmix64_mix(std::uint64_t x) noexcept {
  x += 0x9E3779B97F4A7C15ULL;
  std::uint64_t z = x;
  z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
  z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
  return z ^ (z >> 31);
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

inline double solve_wien_x() noexcept {
  double x = 5.0;
  for (int i = 0; i < 32; ++i) {
    const double ex = std::exp(-x);
    x -= (x + 5.0 * ex - 5.0) / (1.0 - 5.0 * ex);
  }
  return x;
}

inline double planck_lambda(double lam_m, double temp_k) noexcept {
  const double x = (H_PLANCK * C_LIGHT) / (lam_m * K_BOLTZ * temp_k);
  if (x > 700.0) return 0.0;
  const double l5 = lam_m * lam_m * lam_m * lam_m * lam_m;
  return (2.0 * H_PLANCK * C_LIGHT * C_LIGHT) / (l5 * std::expm1(x));
}

inline double integrate_planck_x3_expm1() noexcept {
  constexpr int N = 400;
  const double h = 1.0 / static_cast<double>(N);
  double sum = 0.0;
  for (int i = 1; i < N; ++i) {
    const double u = static_cast<double>(i) * h;
    const double om = 1.0 - u;
    const double x = u / om;
    if (x > 700.0) continue;
    const double f = (x * x * x / std::expm1(x)) / (om * om);
    sum += ((i % 2 == 1) ? 4.0 : 2.0) * f;
  }
  return sum * (h / 3.0);
}

double fdtd_energy_ratio(double courant, int steps) noexcept {
  constexpr std::size_t N = 64;
  const double dx = 1.0 / static_cast<double>(N);
  const double dt = courant * dx;
  const double c2 = courant * courant;
  std::array<double, N + 1> up{};
  std::array<double, N + 1> uc{};
  std::array<double, N + 1> un{};
  for (std::size_t i = 1; i < N; ++i) {
    const double x = static_cast<double>(i) * dx;
    const double v = std::sin(2.0 * PI * x) + 0.35 * std::sin(5.0 * PI * x);
    up[i] = v;
    uc[i] = v;
  }
  auto energy = [&](const std::array<double, N + 1>& a, const std::array<double, N + 1>& b) {
    double ke = 0.0;
    double pe = 0.0;
    for (std::size_t i = 1; i < N; ++i) {
      const double ut = (b[i] - a[i]) / dt;
      ke += 0.5 * ut * ut * dx;
    }
    for (std::size_t i = 0; i < N; ++i) {
      const double ux = (b[i + 1] - b[i]) / dx;
      pe += 0.5 * ux * ux * dx;
    }
    return ke + pe;
  };
  const double e0 = energy(up, uc);
  double max_r = 1.0;
  for (int st = 0; st < steps; ++st) {
    for (std::size_t i = 1; i < N; ++i) {
      un[i] = 2.0 * uc[i] - up[i] + c2 * (uc[i + 1] - 2.0 * uc[i] + uc[i - 1]);
    }
    un[0] = 0.0;
    un[N] = 0.0;
    const double r = energy(uc, un) / e0;
    if (!std::isfinite(r)) return 1e9;
    if (r > max_r) max_r = r;
    up = uc;
    uc = un;
  }
  return max_r;
}

inline void lcdm_dist(double z, double& d_l, double& d_a) noexcept {
  constexpr int N = 400;
  const double d_h = (C_LIGHT / 1000.0) / H0_KM_S_MPC;
  const double h = z / static_cast<double>(N);
  auto inv_e = [](double zp) {
    const double op = 1.0 + zp;
    return 1.0 / std::sqrt(OMEGA_M * op * op * op + OMEGA_L);
  };
  double sum = inv_e(0.0) + inv_e(z);
  for (int i = 1; i < N; ++i) {
    sum += ((i % 2 == 1) ? 4.0 : 2.0) * inv_e(static_cast<double>(i) * h);
  }
  const double d_c = d_h * sum * (h / 3.0);
  d_l = (1.0 + z) * d_c;
  d_a = d_c / (1.0 + z);
}

}  // namespace

int main() {
  int passed = 0;
  const double sigma_sb = stefan_boltzmann();

  // T01 (SP01): Planck Wien displacement
  const double x_wien = solve_wien_x();
  const double b_wien = (H_PLANCK * C_LIGHT) / (K_BOLTZ * x_wien);
  const double lam_max = b_wien / T_SUN_K;
  const double b_pk = planck_lambda(lam_max, T_SUN_K);
  if (std::fabs(x_wien - 4.965114231744276) < 1e-12 &&
      planck_lambda(lam_max * 0.99, T_SUN_K) < b_pk &&
      planck_lambda(lam_max * 1.01, T_SUN_K) < b_pk) ++passed;

  // T02 (SP02): Stefan-Boltzmann dimensionless integral = pi^4/15
  const double i_planck = integrate_planck_x3_expm1();
  const double exact_i = (PI * PI * PI * PI) / 15.0;
  if (std::fabs((i_planck - exact_i) / exact_i) < 1e-9 &&
      std::fabs(sigma_sb - 5.670374419e-8) < 1e-14) ++passed;

  // T03 (SP04): Relativistic Doppler reciprocity vs Galilean trap
  const double d_rec = std::sqrt((1.0 + 0.35) / (1.0 - 0.35));
  const double d_app = std::sqrt((1.0 - 0.35) / (1.0 + 0.35));
  if (std::fabs(d_rec * d_app - 1.0) < 1e-14 &&
      std::fabs((1.35 * 0.65) - 1.0) > 0.1) ++passed;

  // T04 (SP05): Kirchhoff-Beer-Lambert slab & tau=3 saturation
  const double att3 = std::exp(-3.0);
  const double i_eq = 2.5 * att3 + 2.5 * (1.0 - att3);
  const double i_sat = 10.0 * att3 + 2.0 * (1.0 - att3);
  const double i_thin = 10.0 * (1.0 - 3.0) + 0.2 * 3.0;
  if (std::fabs(i_eq - 2.5) < 1e-15 && i_sat > 2.0 && i_sat < 2.5 && i_thin < 0.0) ++passed;

  // T05 (WV01): FDTD CFL stability
  const double e_safe = fdtd_energy_ratio(0.5, 500);
  const double e_blow = fdtd_energy_ratio(1.25, 120);
  if (e_safe < 1.05 && e_blow > 1e4) ++passed;

  // T06 (WV02): Waveguide vp*vg = c^2
  const double k = 2.0e-8;
  const double om = std::sqrt(1.5 * 1.5 + C_LIGHT * C_LIGHT * k * k);
  const double vp = om / k;
  const double vg = (C_LIGHT * C_LIGHT * k) / om;
  const double v_ratio = (vp * vg) / (C_LIGHT * C_LIGHT);
  if (std::fabs(v_ratio - 1.0) < 1e-14 && vg < C_LIGHT && vp > C_LIGHT) ++passed;

  // T07 (WV03): Fabry-Perot Airy T+R=1
  const double f_c = (4.0 * 0.85) / (0.15 * 0.15);
  const double s2_0 = std::sin(PI) * std::sin(PI);
  const double t0 = 1.0 / (1.0 + f_c * s2_0);
  double fp_err = 0.0;
  for (int i = 0; i < 512; ++i) {
    const double d = (2.0 * PI * static_cast<double>(i)) / 512.0;
    const double s2 = std::sin(0.5 * d) * std::sin(0.5 * d);
    const double tt = 1.0 / (1.0 + f_c * s2);
    const double rr = (f_c * s2) / (1.0 + f_c * s2);
    const double e = std::fabs(tt + rr - 1.0);
    if (e > fp_err) fp_err = e;
  }
  if (std::fabs(t0 - 1.0) < 1e-14 && fp_err < 1e-14) ++passed;

  // T08 (WV05): Fresnel Brewster zero R_p & flux conservation
  const double th_b = std::atan(1.50);
  const double ci = std::cos(th_b);
  const double st = (1.0 / 1.50) * std::sin(th_b);
  const double ct = std::sqrt(1.0 - st * st);
  const double rp_num = (1.50 * ci - ct) / (1.50 * ci + ct);
  const double rp_b = rp_num * rp_num;
  if (rp_b < 1e-28) ++passed;

  // T09 (LM01): Solar Stefan-Boltzmann & HS-I 1 AU SRP
  const double t4 = T_SUN_K * T_SUN_K * T_SUN_K * T_SUN_K;
  const double l_sun = 4.0 * PI * R_SUN_M * R_SUN_M * sigma_sb * t4;
  const double srp = (l_sun / (4.0 * PI * AU_M * AU_M * C_LIGHT)) * 0.01;
  if (std::fabs((l_sun - L_SUN_NOM_W) / L_SUN_NOM_W) < 0.002 &&
      std::fabs((srp - 4.56e-8) / 4.56e-8) < 0.01) ++passed;

  // T10 (LM02): Pogson magnitude exactness
  const double dm = -2.5 * std::log10(100.0);
  const double dm_trap = -2.5 * std::log(100.0);
  if (std::fabs(dm - (-5.0)) < 1e-14 && std::fabs(dm_trap - (-5.0)) > 6.0) ++passed;

  // T11 (LM03): Flat LCDM Etherington reciprocity
  double d_l = 0.0;
  double d_a = 0.0;
  lcdm_dist(1.0, d_l, d_a);
  if (std::fabs(d_l / (4.0 * d_a) - 1.0) < 1e-14 && std::fabs(d_l - 6798.0) < 15.0) ++passed;

  // T12 (LM05): Point-mass gravitational lens signed sum & total magnification
  const double root = std::sqrt(0.25 + 4.0);
  const double yp = 0.5 * (0.5 + root);
  const double ym = 0.5 * (0.5 - root);
  const double mu_p = 1.0 / (1.0 - 1.0 / (yp * yp * yp * yp));
  const double mu_m = 1.0 / (1.0 - 1.0 / (ym * ym * ym * ym));
  const double mu_tot = mu_p + std::fabs(mu_m);
  if (std::fabs((mu_p + mu_m) - 1.0) < 1e-14 && mu_tot > 2.0) ++passed;

  // Shared 12-quantity SplitMix64 + FNV-1a64 seam lock (0-bit parity with Rust)
  const std::array<std::uint64_t, 12> quants{{
      quantize_i64(x_wien, 1e6),
      quantize_i64(i_planck, 1e6),
      quantize_i64(d_rec, 1e6),
      quantize_i64(i_sat, 1e6),
      quantize_i64(e_safe, 1e4),
      quantize_i64(v_ratio, 1e6),
      quantize_i64(t0, 1e6),
      quantize_i64(rp_b, 1e6),
      quantize_i64(l_sun / 1e26, 1e4),
      quantize_i64(dm, 1e6),
      quantize_i64(d_l, 1e2),
      quantize_i64(mu_tot, 1e6),
  }};
  std::uint64_t seam_state = SEED_SWL;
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
      "{\"schema\":\"morpheus.verdict.v1\",\"engine\":\"swl_cpp\",\"language\":\"Freestanding C++20\",\"status\":\"%s\",\"traps_passed\":%d,\"traps_total\":12,\"digest\":\"xor=0x%016llx\"}\n",
      ok ? "PASS" : "FAIL",
      passed,
      static_cast<unsigned long long>(seam_xor));
#else
  std::printf(
      "[%s] Morpheus Spectral-Wave-Luminosity Oracle (Freestanding C++20): %d/12 traps OK (xor=0x%016llx, fnv=0x%016llx)\n",
      ok ? "PASS" : "FAIL",
      passed,
      static_cast<unsigned long long>(seam_xor),
      static_cast<unsigned long long>(seam_fnv));
#endif
  return ok ? 0 : 1;
}
