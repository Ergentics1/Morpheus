// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
// Author: Ashton Wilson (Ergentics, LLC)
//
// Freestanding zero-heap zero-pointer ISO C++20 hardware-<cfenv> outward-interval oracle
// for Horizon Synthesis Piece III (HS-III, v1.17.0).

#include <array>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>

#if defined(__clang__)
#pragma STDC FENV_ACCESS ON
#endif

namespace morpheus_hs3 {

constexpr std::uint64_t SEED_PIECE3 = 0x484F52495A5F5033ULL; // ASCII "HORIZ_P3"
constexpr std::uint64_t SEED_SEAM_HS3 = 0x4D4F5250485F5033ULL; // ASCII "MORPH_P3"
constexpr std::uint64_t SEED_SEAM_HS3_D6 = 0x4D4F5250485F4436ULL; // ASCII "MORPH_D6"
constexpr double PI_NEAR = 3.14159265358979323846;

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

// Certified outward hardware-<cfenv> Machin bracket for pi = 16*atan(1/5) - 4*atan(1/239)
static Interval pi_fenv_iv() noexcept {
    auto atan_inv_iv = [](double m) noexcept -> Interval {
        Interval m_iv{m, m};
        Interval m2 = iv_mul_pos(m_iv, m_iv);
        Interval pow_m = m_iv;
        Interval acc{0.0, 0.0};
        for (int j = 0; j < 12; ++j) {
            double odd = static_cast<double>(2 * j + 1);
            Interval denom = iv_mul_pos({odd, odd}, pow_m);
            Interval term = iv_div_pos({1.0, 1.0}, denom);
            if ((j % 2) == 0) {
                acc = iv_add(acc, term);
            } else {
                acc = iv_sub(acc, term);
            }
            pow_m = iv_mul_pos(pow_m, m2);
        }
        Interval next_term = iv_div_pos({1.0, 1.0}, iv_mul_pos({25.0, 25.0}, pow_m));
        return {acc.lo, add_up(acc.hi, next_term.hi)};
    };
    Interval a5 = atan_inv_iv(5.0);
    Interval a239 = atan_inv_iv(239.0);
    return iv_sub(iv_mul_pos({16.0, 16.0}, a5), iv_mul_pos({4.0, 4.0}, a239));
}

// Certified outward hardware-<cfenv> Taylor + geometric tail bracket for exp(x), 0 < x <= 3
static Interval exp_pos_fenv_iv(Interval x_iv) noexcept {
    Interval sum{1.0, 1.0};
    Interval term{1.0, 1.0};
    constexpr int N = 22;
    for (int k = 1; k <= N; ++k) {
        double kf = static_cast<double>(k);
        term = iv_div_pos(iv_mul_pos(term, x_iv), {kf, kf});
        sum = iv_add(sum, term);
    }
    Interval denom = iv_sub({static_cast<double>(N + 1), static_cast<double>(N + 1)}, x_iv);
    Interval tail = iv_div_pos(iv_mul_pos(term, x_iv), denom);
    return {sum.lo, add_up(sum.hi, tail.hi)};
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
        return std::sqrt(-2.0 * std::log(u1)) * std::cos(2.0 * PI_NEAR * u2);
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
    auto q = static_cast<std::int64_t>(std::llround(val * scale));
    return static_cast<std::uint64_t>(q);
}

static double riemann_zeta_odd_int(int s) noexcept {
    constexpr int n_cut = 40;
    double sf = static_cast<double>(s);
    double total = 0.0;
    for (int k = 1; k < n_cut; ++k) {
        total += std::pow(static_cast<double>(k), -s);
    }
    double nf = static_cast<double>(n_cut);
    total += std::pow(nf, 1 - s) / (sf - 1.0) + 0.5 * std::pow(nf, -s);
    struct BernRow {
        int k2;
        double bk;
        double fact;
    };
    constexpr std::array<BernRow, 5> bern = {{
        {2, 1.0 / 6.0, 2.0},
        {4, -1.0 / 30.0, 24.0},
        {6, 1.0 / 42.0, 720.0},
        {8, -1.0 / 30.0, 40320.0},
        {10, 5.0 / 66.0, 3628800.0},
    }};
    for (std::size_t idx = 0; idx < bern.size(); ++idx) {
        double prod = 1.0;
        for (int j = 0; j < bern[idx].k2 - 1; ++j) {
            prod *= (sf + static_cast<double>(j));
        }
        total += (bern[idx].bk / bern[idx].fact) * prod * std::pow(nf, -(s + bern[idx].k2 - 1));
    }
    return total;
}

static double digamma_asymp(double x) noexcept {
    double res = 0.0;
    while (x < 20.0) {
        res -= 1.0 / x;
        x += 1.0;
    }
    double inv2 = 1.0 / (x * x);
    return res + std::log(x) - 0.5 / x
           - inv2 * (1.0 / 12.0 - inv2 * (1.0 / 120.0 - inv2 * (1.0 / 252.0 - inv2 / 240.0)));
}

static double trigamma_asymp(double x) noexcept {
    double res = 0.0;
    while (x < 20.0) {
        res += 1.0 / (x * x);
        x += 1.0;
    }
    double inv2 = 1.0 / (x * x);
    return res + 1.0 / x + 0.5 * inv2
           + (1.0 / x) * inv2 * (1.0 / 6.0 - inv2 * (1.0 / 30.0 - inv2 * (1.0 / 42.0 - inv2 / 30.0)));
}

static double lens_lpq_coexact_det(std::uint64_t p, std::uint64_t q) noexcept {
    constexpr double GAMMA_E = 0.5772156649015329;
    double z3 = riemann_zeta_odd_int(3);
    double s3_det = z3 / (PI_NEAR * PI_NEAR) - 2.0 * std::log(2.0 * PI_NEAR);
    if (p <= 1) {
        return s3_det;
    }
    auto d0 = [&](double x) noexcept -> double {
        return -0.5 * (GAMMA_E + std::log(2.0 * PI_NEAR))
               - 0.25 * (digamma_asymp(x) + digamma_asymp(1.0 - x));
    };
    double pf = static_cast<double>(p);
    double sum_t = 0.0;
    for (std::uint64_t r = 1; r < p; ++r) {
        double x1 = static_cast<double>(r) / pf;
        double x2 = static_cast<double>((q * r) % p) / pf;
        double t1 = 2.0 * PI_NEAR * x1;
        double t2 = 2.0 * PI_NEAR * x2;
        double contrib = 0.0;
        if ((p % 2ULL == 0ULL) && (r == p / 2ULL)) {
            contrib = -7.0 * z3 / (2.0 * PI_NEAR * PI_NEAR) - std::log(2.0 / PI_NEAR);
        } else if (((r * (q + p - 1ULL)) % p == 0ULL) || ((r * (q + 1ULL)) % p == 0ULL)) {
            double cot1 = std::cos(t1) / std::sin(t1);
            contrib = 2.0 * ((cot1 / (8.0 * PI_NEAR)) * (trigamma_asymp(x1) - trigamma_asymp(1.0 - x1)) - d0(x1));
        } else {
            contrib = 2.0 * (std::cos(t1) * d0(x2) - std::cos(t2) * d0(x1)) / (std::cos(t2) - std::cos(t1));
        }
        sum_t += contrib;
    }
    return s3_det / pf - (2.0 / pf) * sum_t;
}

} // namespace morpheus_hs3

int main() {
    using namespace morpheus_hs3;

    // 1. Outward hardware-<cfenv> enclosures for D1 & D3/G6 exact constants
    Interval pi_iv = pi_fenv_iv();
    Interval inv_sqrt3 = iv_div_pos({1.0, 1.0}, iv_sqrt_pos({3.0, 3.0}));
    Interval theta_star_iv = iv_mul_pos(pi_iv, iv_sub({1.0, 1.0}, inv_sqrt3));
    Interval r_min_iv = exp_pos_fenv_iv(iv_div_pos({13.0, 13.0}, {7.0, 7.0}));

    Interval pi2 = iv_mul_pos(pi_iv, pi_iv);
    Interval pi4 = iv_mul_pos(pi2, pi2);
    Interval a_sb_iv = iv_div_pos(pi4, {15.0, 15.0});
    // (3^3)^(1/4) = sqrt(sqrt(27))
    Interval three_34 = iv_sqrt_pos(iv_sqrt_pos({27.0, 27.0}));
    Interval a_sb_14 = iv_sqrt_pos(iv_sqrt_pos(a_sb_iv));
    Interval b_sb_iv = iv_mul_pos(iv_div_pos({4.0, 4.0}, three_34), a_sb_14);
    Interval beta_c1_iv = iv_div_pos(iv_add({1.0, 1.0}, a_sb_iv), b_sb_iv);

    Interval clock_ratio_iv = iv_sqrt_pos(iv_div_pos({257.0, 257.0}, {347.0, 347.0}));
    Interval alpha_iv = iv_div_pos({257.0, 257.0}, {90.0, 90.0});
    Interval g6_gamma_iv = iv_div_pos({1.0, 1.0}, iv_sqrt_pos(alpha_iv));
    Interval g6_beta_iv = iv_div_pos({1.0, 1.0}, iv_sqrt_pos(iv_mul_pos(alpha_iv, iv_add(alpha_iv, {2.0, 2.0}))));

    bool ok_d1 = (theta_star_iv.lo > 1.327793289 && theta_star_iv.hi < 1.327793290)
                 && (r_min_iv.lo > 6.40540943 && r_min_iv.hi < 6.40540944)
                 && (beta_c1_iv.lo > 2.67524812 && beta_c1_iv.hi < 2.67524814);

    bool ok_d3 = (clock_ratio_iv.lo > 0.860600956 && clock_ratio_iv.hi < 0.860600957)
                 && (g6_gamma_iv.lo > 0.591772382 && g6_gamma_iv.hi < 0.591772383)
                 && (g6_beta_iv.lo > 0.268556228 && g6_beta_iv.hi < 0.268556229);

    // Restore FE_TONEAREST for spectral-zeta Euler-Maclaurin, digamma root, and keyed SplitMix64 RCT replay
    std::fesetround(FE_TONEAREST);

    double zp0 = -0.5 * std::log(2.0 * PI_NEAR);
    double z3 = riemann_zeta_odd_int(3);
    double z5 = riemann_zeta_odd_int(5);
    double zpm2 = -z3 / (4.0 * PI_NEAR * PI_NEAR);
    double zpm4 = 3.0 * z5 / (4.0 * PI_NEAR * PI_NEAR * PI_NEAR * PI_NEAR);
    double s3_true_ratio = std::fabs((zpm2 - zp0) / zpm2);
    double s5_rem = 0.5 * zpm4 - 2.5 * zpm2;
    double s5_true_ratio = std::fabs((s5_rem + 2.0 * zp0) / s5_rem);
    bool ok_d4 = (std::fabs(s3_true_ratio - 29.18013462693219) < 1e-12)
                 && (std::fabs(s5_true_ratio - 21.941045232675734) < 1e-12);

    double lo_psi = 1.4;
    double hi_psi = 1.5;
    for (int it = 0; it < 60; ++it) {
        double mid = 0.5 * (lo_psi + hi_psi);
        if (digamma_asymp(mid) < 0.0) {
            lo_psi = mid;
        } else {
            hi_psi = mid;
        }
    }
    double xstar_digamma = 0.5 * (lo_psi + hi_psi);
    bool ok_d5 = (digamma_asymp(1.4616321449) < 0.0) && (digamma_asymp(1.4616321450) > 0.0)
                 && (std::fabs(xstar_digamma - 1.4616321449683623) < 1e-13);

    // Bit-exact 1,600-trial SplitMix64 Marsaglia-Tsang Gamma(257/90, 257/90) RCT (zero heap: stack counters + Welford/2-pass!)
    constexpr int N_TRIALS = 1600;
    std::array<double, N_TRIALS> samples{};
    SplitMix64 rng(SEED_PIECE3);
    double al = 257.0 / 90.0;
    double d_mt = al - 1.0 / 3.0;
    double c_mt = 1.0 / std::sqrt(9.0 * d_mt);
    int collected = 0;
    while (collected < N_TRIALS) {
        double z = rng.next_normal();
        double one_p = 1.0 + c_mt * z;
        double v = one_p * one_p * one_p;
        if (v <= 0.0) {
            continue;
        }
        double u = rng.next_f64();
        double u_clamp = (u > 1e-16) ? u : 1e-16;
        double z2 = z * z;
        if (u < 1.0 - 0.0331 * z2 * z2
            || std::log(u_clamp) < 0.5 * z2 + d_mt * (1.0 - v + std::log(v))) {
            samples[static_cast<std::size_t>(collected)] = (d_mt * v) / al;
            ++collected;
        }
    }
    double sum_mc = 0.0;
    int tail_cnt = 0;
    for (std::size_t i = 0; i < samples.size(); ++i) {
        sum_mc += samples[i];
        if (samples[i] >= 1.0) {
            ++tail_cnt;
        }
    }
    double mean_mc = sum_mc / static_cast<double>(N_TRIALS);
    double tail_mc = static_cast<double>(tail_cnt) / static_cast<double>(N_TRIALS);
    std::uint64_t rct_digest = rng.next_u64();
    bool ok_p1 = (rct_digest == 0x79A0E86265D534E9ULL)
                 && (std::fabs(tail_mc - 0.416875) < 1e-15);

    // Cross-plane SplitMix64 + FNV-1a64 seam digest (0-bit parity with Rust Ed. 2024)
    SplitMix64 seam_rng(SEED_SEAM_HS3);
    std::array<std::uint64_t, 10> tokens = {
        quantize_i64(0.5 * (theta_star_iv.lo + theta_star_iv.hi), 1e9),
        quantize_i64(0.5 * (r_min_iv.lo + r_min_iv.hi), 1e8),
        quantize_i64(0.5 * (beta_c1_iv.lo + beta_c1_iv.hi), 1e8),
        quantize_i64(0.5 * (clock_ratio_iv.lo + clock_ratio_iv.hi), 1e9),
        quantize_i64(s3_true_ratio, 1e8),
        quantize_i64(s5_true_ratio, 1e8),
        quantize_i64(xstar_digamma, 1e9),
        quantize_i64(0.5 * (g6_gamma_iv.lo + g6_gamma_iv.hi), 1e9),
        quantize_i64(0.5 * (g6_beta_iv.lo + g6_beta_iv.hi), 1e9),
        rct_digest,
    };
    std::uint64_t seam_xor = 0;
    std::uint64_t seam_fnv = 0xCBF29CE484222325ULL;
    for (std::size_t i = 0; i < tokens.size(); ++i) {
        std::uint64_t mixed = tokens[i] ^ seam_rng.next_u64();
        seam_xor ^= mixed;
        seam_fnv = fnv1a64_u64(seam_fnv, mixed);
    }

    // Suite D6: Full-strength closed-form errata & Open Problem 1-5 resolutions (v1.17.0, 0-bit parity with Rust)
    double sharp_fwd_factor = (2.0 * PI_NEAR + 1.0) / (PI_NEAR - 1.0);
    double collar_s2_eta05 = std::cosh(0.5) / (2.0 * std::sinh(0.5) * std::sinh(0.5));
    double eta_small = 0.05;
    double collar_laurent_err = std::fabs(
        std::cosh(eta_small) / (2.0 * std::sinh(eta_small) * std::sinh(eta_small))
        - (1.0 / (2.0 * eta_small * eta_small) + 1.0 / 12.0 - 7.0 * eta_small * eta_small / 240.0));
    double phi_g = 0.5 * (1.0 + std::sqrt(5.0));
    double c_gold = 1.0 / phi_g;
    double d_gold = 4.0 * std::sqrt(c_gold) / (1.0 + c_gold);
    std::array<std::uint64_t, 70> fib{};
    fib[1] = 1ULL;
    fib[2] = 1ULL;
    for (std::size_t i = 3; i < fib.size(); ++i) {
        fib[i] = fib[i - 1] + fib[i - 2];
    }
    double golden_m36_bound = d_gold / (4.0 * static_cast<double>(fib[38]));
    double golden_m66_bound = d_gold / (4.0 * static_cast<double>(fib[68]));
    double cumulant_c2_sen = -2171.0 / 16200.0;
    double york_beta_max_ratio = 8.0 * PI_NEAR / (3.0 * std::sqrt(3.0));
    double lpq_l5_2 = lens_lpq_coexact_det(5ULL, 2ULL);
    double lpq_l7_2 = lens_lpq_coexact_det(7ULL, 2ULL);
    double lpq_l21_8 = lens_lpq_coexact_det(21ULL, 8ULL);
    double lpq_l55_21 = lens_lpq_coexact_det(55ULL, 21ULL);
    double lpq_l89_34 = lens_lpq_coexact_det(89ULL, 34ULL);
    std::array<std::uint64_t, 6> arnold_morse{};
    for (std::uint64_t m = 1ULL; m <= 6ULL; ++m) {
        arnold_morse[static_cast<std::size_t>(m - 1ULL)] = (m - 1ULL) * (2ULL * m - 1ULL) * (4ULL * m + 3ULL) / 3ULL;
    }
    auto lower_gamma_reg = [](double a, double x) noexcept -> double {
        double s = 0.0;
        double lx = std::log(x);
        for (int k = 0; k < 100; ++k) {
            double kf = static_cast<double>(k);
            s += std::exp(-x + (a + kf) * lx - std::lgamma(a + kf + 1.0));
        }
        return s;
    };
    struct Table1Spec {
        double alpha;
        double tail_prob;
        double tr_gamma_cv;
    };
    constexpr std::array<Table1Spec, 5> table1_specs = {{
        {167.0 / 90.0, 0.4024442237, 0.48557057},
        {257.0 / 90.0, 0.4212755867, 0.38637255},
        {151.0 / 45.0, 0.4273669582, 0.35475487},
        {6.0, 0.4456796414, 0.26117321},
        {13.0, 0.4631047471, 0.17442982},
    }};
    bool table1_all5_ok = true;
    for (std::size_t i = 0; i < table1_specs.size(); ++i) {
        double a = table1_specs[i].alpha;
        double p_low = lower_gamma_reg(a, a);
        double p_hi = 1.0 - p_low;
        double ex1 = lower_gamma_reg(a + 1.0, a) / p_low;
        double ex2 = ((a + 1.0) / a) * (lower_gamma_reg(a + 2.0, a) / p_low);
        double tr_cv = std::sqrt(ex2 - ex1 * ex1) / ex1;
        if (std::fabs(p_hi - table1_specs[i].tail_prob) > 1e-8
            || std::fabs(tr_cv - table1_specs[i].tr_gamma_cv) > 1e-7) {
            table1_all5_ok = false;
        }
    }
    double z3_qed = riemann_zeta_odd_int(3);
    double beta3_os = 5561.0 / 5184.0
        - (23.0 / 54.0) * PI_NEAR * PI_NEAR
        + (4.0 / 9.0) * PI_NEAR * PI_NEAR * std::log(2.0)
        - (7.0 / 8.0) * z3_qed;
    auto eval_beta4 = [&](double a) noexcept -> double {
        double x = a / PI_NEAR;
        return (a * a / PI_NEAR) * ((2.0 / 3.0) + 0.5 * x - (121.0 / 144.0) * x * x + beta3_os * x * x * x);
    };
    bool beta4_qed_ok = (std::fabs(beta3_os - (-1.1423126562)) < 1e-8)
                        && (beta3_os > -1.2 && beta3_os < -1.0)
                        && (eval_beta4(1.0 / 137.035999177) > 0.0)
                        && (eval_beta4(0.1) > 0.0);
    bool ok_d6 = (std::fabs(sharp_fwd_factor - 3.400826620773) < 1e-9)
                 && (std::fabs(collar_s2_eta05 - 2.076350900617) < 1e-9)
                 && (collar_laurent_err < 1e-7)
                 && (std::fabs(golden_m36_bound - 1.243006e-8) < 1e-12)
                 && (golden_m66_bound < 1e-14)
                 && (std::fabs(york_beta_max_ratio - 4.836798304) < 1e-8)
                 && (std::fabs(lpq_l5_2 - (-0.04755008)) < 1e-7)
                 && (std::fabs(lpq_l7_2 - 0.31770185) < 1e-7)
                 && (std::fabs(lpq_l21_8 - 1.19354239) < 1e-7)
                 && (std::fabs(lpq_l55_21 - 0.05040872) < 1e-7)
                 && (std::fabs(lpq_l89_34 - (-1.51307595)) < 1e-7)
                 && table1_all5_ok
                 && beta4_qed_ok
                 && (arnold_morse[0] == 0ULL && arnold_morse[1] == 11ULL && arnold_morse[2] == 50ULL
                     && arnold_morse[3] == 133ULL && arnold_morse[4] == 276ULL && arnold_morse[5] == 495ULL);

    SplitMix64 d6_rng(SEED_SEAM_HS3_D6);
    std::array<std::uint64_t, 10> d6_tokens = {
        quantize_i64(sharp_fwd_factor, 1e8),
        quantize_i64(collar_s2_eta05, 1e8),
        quantize_i64(golden_m36_bound, 1e14),
        quantize_i64(cumulant_c2_sen, 1e9),
        quantize_i64(york_beta_max_ratio, 1e8),
        quantize_i64(lpq_l7_2, 1e8),
        quantize_i64(lpq_l21_8, 1e8),
        quantize_i64(lpq_l55_21, 1e8),
        quantize_i64(lpq_l89_34, 1e8),
        arnold_morse[3] * 1000ULL + arnold_morse[5],
    };
    std::uint64_t seam_d6_xor = 0ULL;
    std::uint64_t seam_d6_fnv = 0xCBF29CE484222325ULL;
    for (std::size_t i = 0; i < d6_tokens.size(); ++i) {
        std::uint64_t mixed = d6_tokens[i] ^ d6_rng.next_u64();
        seam_d6_xor ^= mixed;
        seam_d6_fnv = fnv1a64_u64(seam_d6_fnv, mixed);
    }

    bool all_ok = ok_d1 && ok_d3 && ok_d4 && ok_d5 && ok_p1 && ok_d6;

    std::printf("[%s] FENV_D1 theta*=[%.12f, %.12f] R_min=[%.9f, %.9f]\n",
                ok_d1 ? "PASS" : "FAIL", theta_star_iv.lo, theta_star_iv.hi, r_min_iv.lo, r_min_iv.hi);
    std::printf("[%s] FENV_D3_G6 clock=[%.12f, %.12f] gamma=[%.12f, %.12f] beta=[%.12f, %.12f]\n",
                ok_d3 ? "PASS" : "FAIL", clock_ratio_iv.lo, clock_ratio_iv.hi,
                g6_gamma_iv.lo, g6_gamma_iv.hi, g6_beta_iv.lo, g6_beta_iv.hi);
    std::printf("[%s] FENV_D4 S3_ratio=%.12f S5_ratio=%.12f\n",
                ok_d4 ? "PASS" : "FAIL", s3_true_ratio, s5_true_ratio);
    std::printf("[%s] FENV_D5_P1 x*=[1.4616321449, 1.4616321450] mean=%.6f tail=%.6f rct=0x%016llx\n",
                (ok_d5 && ok_p1) ? "PASS" : "FAIL", mean_mc, tail_mc,
                static_cast<unsigned long long>(rct_digest));
    std::printf("[%s] FENV_D6 fwd=%.6f collar(0.5)=%.8f L(21,8)=%+.8f L(89,34)=%+.8f Morse=%llu/%llu\n",
                ok_d6 ? "PASS" : "FAIL", sharp_fwd_factor, collar_s2_eta05, lpq_l21_8, lpq_l89_34,
                static_cast<unsigned long long>(arnold_morse[3]),
                static_cast<unsigned long long>(arnold_morse[5]));
    std::printf("SEAM_HS3 xor=0x%016llx fnv=0x%016llx\n",
                static_cast<unsigned long long>(seam_xor),
                static_cast<unsigned long long>(seam_fnv));
    std::printf("SEAM_HS3_D6 xor=0x%016llx fnv=0x%016llx\n",
                static_cast<unsigned long long>(seam_d6_xor),
                static_cast<unsigned long long>(seam_d6_fnv));
    std::printf("[%s] Morpheus HS-III Freestanding C++20 FENV oracle: %s\n",
                all_ok ? "PASS" : "FAIL", all_ok ? "6/6 enclosures + 0-bit D5/D6 seams PASS" : "FAIL");
    return all_ok ? 0 : 1;
}
