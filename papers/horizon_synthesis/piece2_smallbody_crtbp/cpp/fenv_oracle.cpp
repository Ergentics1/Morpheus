// SPDX-License-Identifier: MIT OR Apache-2.0
// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Freestanding zero-heap zero-pointer ISO C++20 hardware-<cfenv> outward-interval oracle
// for Horizon Synthesis Piece II (HS-II).
#include <array>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>

#if defined(__clang__)
#pragma STDC FENV_ACCESS ON
#endif

namespace morpheus_hs2 {

constexpr std::uint64_t SEED_PIECE2 = 0x484F52495A5F5032ULL;
constexpr std::uint64_t SEED_SEAM = 0x4D4F5250485F4853ULL;

constexpr double MU_BENNU = 4.892;
constexpr double R0_BENNU_HARMONIC = 245.887;
constexpr double SRP_ACCEL_REF = 1.007e-7;
constexpr double PI = 3.14159265358979323846;

struct Interval {
    double lo;
    double hi;
};

static inline double add_dn(double a, double b) noexcept {
    std::fesetround(FE_DOWNWARD);
    volatile double r = a + b;
    return r;
}
static inline double add_up(double a, double b) noexcept {
    std::fesetround(FE_UPWARD);
    volatile double r = a + b;
    return r;
}
static inline double sub_dn(double a, double b) noexcept {
    std::fesetround(FE_DOWNWARD);
    volatile double r = a - b;
    return r;
}
static inline double sub_up(double a, double b) noexcept {
    std::fesetround(FE_UPWARD);
    volatile double r = a - b;
    return r;
}
static inline double mul_dn(double a, double b) noexcept {
    std::fesetround(FE_DOWNWARD);
    volatile double r = a * b;
    return r;
}
static inline double mul_up(double a, double b) noexcept {
    std::fesetround(FE_UPWARD);
    volatile double r = a * b;
    return r;
}
static inline double div_dn(double a, double b) noexcept {
    std::fesetround(FE_DOWNWARD);
    volatile double r = a / b;
    return r;
}
static inline double div_up(double a, double b) noexcept {
    std::fesetround(FE_UPWARD);
    volatile double r = a / b;
    return r;
}
static inline double sqrt_dn(double a) noexcept {
    std::fesetround(FE_DOWNWARD);
    volatile double r = std::sqrt(a);
    return r;
}
static inline double sqrt_up(double a) noexcept {
    std::fesetround(FE_UPWARD);
    volatile double r = std::sqrt(a);
    return r;
}

static inline Interval iv_add(Interval a, Interval b) noexcept {
    return {add_dn(a.lo, b.lo), add_up(a.hi, b.hi)};
}
static inline Interval iv_sub(Interval a, Interval b) noexcept {
    return {sub_dn(a.lo, b.hi), sub_up(a.hi, b.lo)};
}
static inline Interval iv_mul_pos(Interval a, Interval b) noexcept {
    return {mul_dn(a.lo, b.lo), mul_up(a.hi, b.hi)};
}
static inline Interval iv_div_pos(Interval a, Interval b) noexcept {
    return {div_dn(a.lo, b.hi), div_up(a.hi, b.lo)};
}
static inline Interval iv_sqrt_pos(Interval a) noexcept {
    return {sqrt_dn(a.lo), sqrt_up(a.hi)};
}

struct SplitMix64 {
    std::uint64_t state;

    explicit constexpr SplitMix64(std::uint64_t seed) noexcept : state(seed) {}

    std::uint64_t next_u64() noexcept {
        state += 0x9E3779B97F4A7C15ULL;
        std::uint64_t z = state;
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
        return z ^ (z >> 31);
    }

    double next_f64() noexcept {
        return static_cast<double>(next_u64() >> 11) * (1.0 / static_cast<double>(1ULL << 53));
    }

    double next_normal() noexcept {
        double u1 = next_f64();
        if (u1 < 1e-15) {
            u1 = 1e-15;
        }
        double u2 = next_f64();
        return std::sqrt(-2.0 * std::log(u1)) * std::cos(2.0 * PI * u2);
    }
};

static inline std::uint64_t fnv1a64_u64(std::uint64_t acc, std::uint64_t v) noexcept {
    std::uint64_t h = acc;
    for (int i = 0; i < 8; ++i) {
        std::uint64_t b = (v >> (8 * i)) & 0xFFULL;
        h ^= b;
        h *= 0x00000100000001B3ULL;
    }
    return h;
}

static inline std::uint64_t quantize_i64(double val, double scale) noexcept {
    std::fesetround(FE_TONEAREST);
    return static_cast<std::uint64_t>(static_cast<std::int64_t>(std::llround(val * scale)));
}

static double bennu_equatorial_radial_accel(double r, double c_eq_net) noexcept {
    double ratio = R0_BENNU_HARMONIC / r;
    return (MU_BENNU / (r * r)) * (1.0 + 3.0 * c_eq_net * ratio * ratio);
}

static double collinear_tidal_offset_full(double r_center, double l_arm, double c_eq_net) noexcept {
    double g_in = bennu_equatorial_radial_accel(r_center - l_arm, c_eq_net);
    double g_mid = bennu_equatorial_radial_accel(r_center, c_eq_net);
    double g_out = bennu_equatorial_radial_accel(r_center + l_arm, c_eq_net);
    return (g_in + g_mid + g_out) / 3.0 - g_mid;
}

static double solve_gamma2(double mu_val) noexcept {
    double g = 0.16;
    for (int it = 0; it < 30; ++it) {
        double fg = (1.0 - mu_val) / ((1.0 + g) * (1.0 + g)) + mu_val / (g * g) - (1.0 - mu_val + g);
        double dfg = -2.0 * (1.0 - mu_val) / ((1.0 + g) * (1.0 + g) * (1.0 + g))
                     - 2.0 * mu_val / (g * g * g) - 1.0;
        g -= fg / dfg;
    }
    return g;
}

struct ExtL2State {
    double x_eq;
    double gap;
    double fx_abs;
};

static ExtL2State solve_extended_l2_y(double mu_val, double span_m, double r_dd) noexcept {
    double l_nd = span_m / r_dd;
    std::array<std::array<double, 3>, 3> offs = {{
        {0.0, l_nd, 0.0},
        {0.0, -l_nd, 0.0},
        {0.0, 0.0, 0.0},
    }};
    std::array<std::array<double, 2>, 2> prims = {{
        {1.0 - mu_val, -mu_val},
        {mu_val, 1.0 - mu_val},
    }};
    double x = 1.0 - mu_val + solve_gamma2(mu_val);
    double fx = 0.0;
    double uxx = 0.0;
    double uyy = 0.0;
    double uzz = 0.0;
    for (int it = 0; it < 31; ++it) {
        fx = x;
        uxx = 0.0;
        uyy = 0.0;
        uzz = 0.0;
        for (std::size_t a = 0; a < 3; ++a) {
            for (std::size_t p = 0; p < 2; ++p) {
                double dx = x + offs[a][0] - prims[p][1];
                double dy = offs[a][1];
                double dz = offs[a][2];
                double r2 = dx * dx + dy * dy + dz * dz;
                double r = std::sqrt(r2);
                double r3 = r2 * r;
                double r5 = r3 * r2;
                double w = prims[p][0] / 3.0;
                fx -= w * dx / r3;
                uxx += w * (3.0 * dx * dx - r2) / r5;
                uyy += w * (3.0 * dy * dy - r2) / r5;
                uzz += w * (3.0 * dz * dz - r2) / r5;
            }
        }
        if (it < 30) {
            x -= fx / (1.0 + uxx);
        }
    }
    double uxx_eff = 1.0 + uxx;
    double uyy_eff = 1.0 + uyy;
    double bq = 4.0 - uxx_eff - uyy_eff;
    double cq = uxx_eff * uyy_eff;
    double wxy2 = 0.5 * (bq + std::sqrt(bq * bq - 4.0 * cq));
    double wz2 = -uzz;
    return {x, wxy2 - wz2, std::fabs(fx)};
}

}  // namespace morpheus_hs2

int main() {
    using namespace morpheus_hs2;

    // 1. Outward hardware-FENV interval enclosures (D1, D2, D3) from exact Scheeres (2016, Table 3) ratios:
    //    C20_bar = -17511/10^6, C22_bar = +5819/10^6 at R0 = 245.887 m
    //    Kaula unnormalization: J2 = sqrt(5) * (-C20_bar), C22 = sqrt(5/12) * C22_bar
    //    At phi = lambda = 0, -J_2 P_2(0) = +J_2 / 2 => c_eq = 3 C_22 + J_2 / 2
    Interval j2_iv = iv_mul_pos(iv_sqrt_pos({5.0, 5.0}), iv_div_pos({17511.0, 17511.0}, {1000000.0, 1000000.0}));
    Interval c22_iv = iv_mul_pos(iv_sqrt_pos(iv_div_pos({5.0, 5.0}, {12.0, 12.0})),
                                 iv_div_pos({5819.0, 5819.0}, {1000000.0, 1000000.0}));
    Interval c_eq_iv = iv_add(iv_mul_pos({3.0, 3.0}, c22_iv), iv_mul_pos({0.5, 0.5}, j2_iv));
    bool ok_d1 = (j2_iv.lo > 0.039155786 && j2_iv.hi < 0.039155787)
                 && (c22_iv.lo > 0.003756148 && c22_iv.hi < 0.003756149)
                 && (c_eq_iv.lo > 0.030846338 && c_eq_iv.hi < 0.030846339)
                 && (c_eq_iv.hi - c_eq_iv.lo < 1e-13);

    // Post-jam barycentric tether rational intervals at d = +0.10 and d = -0.10:
    // I(d)/I0 = (12 - 16d + 7d^2)/12; T3(d)/T0 = (1 - d/4) / (I(d)/I0)^2
    Interval i_ret_iv = iv_div_pos({1047.0, 1047.0}, {1200.0, 1200.0});
    Interval i_ext_iv = iv_div_pos({1367.0, 1367.0}, {1200.0, 1200.0});
    Interval t3_ret_iv = iv_div_pos({39.0, 39.0}, iv_mul_pos({40.0, 40.0}, iv_mul_pos(i_ret_iv, i_ret_iv)));
    Interval t3_ext_iv = iv_div_pos({41.0, 41.0}, iv_mul_pos({40.0, 40.0}, iv_mul_pos(i_ext_iv, i_ext_iv)));
    bool ok_d2 = (i_ret_iv.lo <= 0.8725 && 0.8725 <= i_ret_iv.hi)
                 && (t3_ret_iv.lo > 1.2807 && t3_ret_iv.hi < 1.2808)
                 && (t3_ext_iv.lo > 0.7898 && t3_ext_iv.hi < 0.7899);

    // L4 Gascheau-Routh critical mass ratio mu_R(1/50) = 0.5*(1 - sqrt(1 - 528/2700))
    Interval rad02 = iv_sub({1.0, 1.0}, iv_div_pos({528.0, 528.0}, {2700.0, 2700.0}));
    Interval sq02 = iv_sqrt_pos(rad02);
    Interval mu_r02_iv = iv_mul_pos({0.5, 0.5}, iv_sub({1.0, 1.0}, sq02));
    // Gascheau Lyapunov lambda = 1 / (12^(1/4)) = 1 / sqrt(sqrt(12))
    Interval lyap_iv = iv_div_pos({1.0, 1.0}, iv_sqrt_pos(iv_sqrt_pos({12.0, 12.0})));
    bool ok_d3 = (mu_r02_iv.lo > 0.0515458 && mu_r02_iv.hi < 0.0515459)
                 && (lyap_iv.lo > 0.5372849 && lyap_iv.hi < 0.5372850);

    // Restore FE_TONEAREST for nonlinear rootfinders and keyed MC replay
    std::fesetround(FE_TONEAREST);

    // D1 full second-degree equatorial SRP crossover radius
    double c_eq_mid = 0.5 * (c_eq_iv.lo + c_eq_iv.hi);
    double lo_srp = 500.0;
    double hi_srp = 2000.0;
    for (int it = 0; it < 80; ++it) {
        double mid = 0.5 * (lo_srp + hi_srp);
        if (collinear_tidal_offset_full(mid, 100.0, c_eq_mid) > SRP_ACCEL_REF) {
            lo_srp = mid;
        } else {
            hi_srp = mid;
        }
    }
    double r_eq_srp_full = 0.5 * (lo_srp + hi_srp);
    ok_d1 = ok_d1 && (std::fabs(r_eq_srp_full - 1001.6638) < 0.01);

    // D4 Didymos L_y* simultaneous extended-body equilibrium F_x = 0 and Halo gap = 0
    double mu_dd = 0.0091;
    double r_dd = 1190.0;
    double lo_y = 0.0;
    double hi_y = 60.0;
    for (int it = 0; it < 80; ++it) {
        double mid = 0.5 * (lo_y + hi_y);
        if (solve_extended_l2_y(mu_dd, mid, r_dd).gap > 0.0) {
            lo_y = mid;
        } else {
            hi_y = mid;
        }
    }
    double l_y_star = 0.5 * (lo_y + hi_y);
    ExtL2State st_y = solve_extended_l2_y(mu_dd, l_y_star, r_dd);
    double d_com_y = (st_y.x_eq - (1.0 - mu_dd)) * r_dd;
    double alt_y = std::hypot(d_com_y, l_y_star) - 78.0;
    bool ok_d4 = (std::fabs(l_y_star - 39.0693) < 0.01)
                 && (st_y.fx_abs < 1e-13)
                 && (std::fabs(alt_y - 103.75) < 0.1);

    // P1 Bennu TAG stopping depth z_stop * ln(1 + 2*chi) / (2*chi) and bit-exact 200-trial SplitMix64 MC
    double c_d = 1.60;
    double a_contact = 28.27433388;
    double z_stop = 0.802;
    double m_sc = 1000.0;
    double chi_600 = 0.5 * c_d * 600.0 * a_contact * z_stop / m_sc;
    double two_chi_600 = 2.0 * chi_600;
    double sink_600 = 100.0 * z_stop * std::log1p(two_chi_600) / two_chi_600;

    SplitMix64 rng(SEED_PIECE2);
    int safe_cnt = 0;
    for (int i = 0; i < 200; ++i) {
        double rho_i = 500.0 + 200.0 * rng.next_f64();
        double v_td = 0.10 + 0.015 * rng.next_normal();
        if (v_td < 0.05) {
            v_td = 0.05;
        }
        double z_scale = z_stop * (v_td / 0.10) * (v_td / 0.10);
        double chi_i = 0.5 * c_d * rho_i * a_contact * z_scale / m_sc;
        double two_chi_i = 2.0 * chi_i;
        double z_i = 100.0 * z_scale * std::log1p(two_chi_i) / two_chi_i;
        double lat_i = std::hypot(0.35 * rng.next_normal(), 0.35 * rng.next_normal());
        if (z_i < 35.0 && lat_i < 2.0) {
            ++safe_cnt;
        }
    }
    std::uint64_t mc_digest = rng.next_u64();
    bool ok_p1 = (safe_cnt == 200) && (mc_digest == 0xAA33CA849E87E22BULL)
                 && (std::fabs(sink_600 - 11.5144) < 0.01);

    // Bit-exact cross-plane seam digest (matches Rust Ed. 2024 to 0 bits)
    SplitMix64 seam_rng(SEED_SEAM);
    std::array<std::uint64_t, 10> tokens = {
        quantize_i64(c_eq_mid, 1e6),
        quantize_i64(r_eq_srp_full, 1e2),
        quantize_i64(0.5 * (i_ret_iv.lo + i_ret_iv.hi), 1e6),
        quantize_i64(0.5 * (t3_ret_iv.lo + t3_ret_iv.hi), 1e4),
        quantize_i64(0.5 * (t3_ext_iv.lo + t3_ext_iv.hi), 1e4),
        quantize_i64(0.5 * (mu_r02_iv.lo + mu_r02_iv.hi), 1e6),
        quantize_i64(0.5 * (lyap_iv.lo + lyap_iv.hi), 1e6),
        quantize_i64(l_y_star, 1e2),
        quantize_i64(sink_600, 1e2),
        mc_digest,
    };
    std::uint64_t seam_xor = 0;
    std::uint64_t seam_fnv = 0xCBF29CE484222325ULL;
    for (std::size_t i = 0; i < tokens.size(); ++i) {
        std::uint64_t mixed = tokens[i] ^ seam_rng.next_u64();
        seam_xor ^= mixed;
        seam_fnv = fnv1a64_u64(seam_fnv, mixed);
    }

    bool all_ok = ok_d1 && ok_d2 && ok_d3 && ok_d4 && ok_p1
                  && (seam_xor == 0xC1C0B7E080BE5A6DULL)
                  && (seam_fnv == 0x5549EA51EA688AE2ULL);

    std::printf("[%s] FENV_D1 c_eq=[%.15f, %.15f] R_eq_full=%.2f m\n",
                ok_d1 ? "PASS" : "FAIL", c_eq_iv.lo, c_eq_iv.hi, r_eq_srp_full);
    std::printf("[%s] FENV_D2 T3_ret=[%.7f, %.7f] T3_ext=[%.7f, %.7f]\n",
                ok_d2 ? "PASS" : "FAIL", t3_ret_iv.lo, t3_ret_iv.hi, t3_ext_iv.lo, t3_ext_iv.hi);
    std::printf("[%s] FENV_D3 mu_R(0.02)=[%.9f, %.9f] lam=[%.9f, %.9f]\n",
                ok_d3 ? "PASS" : "FAIL", mu_r02_iv.lo, mu_r02_iv.hi, lyap_iv.lo, lyap_iv.hi);
    std::printf("[%s] FENV_D4 Didymos L_y*=%.4f m alt=%.2f m |F_x|=%.2e\n",
                ok_d4 ? "PASS" : "FAIL", l_y_star, alt_y, st_y.fx_abs);
    std::printf("[%s] FENV_P1 sink600=%.4f cm safe=%d/200 mc=0x%016llx\n",
                ok_p1 ? "PASS" : "FAIL", sink_600, safe_cnt,
                static_cast<unsigned long long>(mc_digest));
    std::printf("SEAM_HS2 xor=0x%016llx fnv=0x%016llx\n",
                static_cast<unsigned long long>(seam_xor),
                static_cast<unsigned long long>(seam_fnv));
    std::printf("[%s] Morpheus HS-II Freestanding C++20 FENV oracle: %s\n",
                all_ok ? "PASS" : "FAIL", all_ok ? "5/5 enclosures + 0-bit seam PASS" : "FAIL");
    return all_ok ? 0 : 1;
}
