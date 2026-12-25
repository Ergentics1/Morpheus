// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
//
// Freestanding zero-heap zero-pointer ISO C++20 hardware-<cfenv> outward-interval oracle
// for Paper #18 (Horizon Dynamics Cross-Domain Meta-Analysis & Retrospective).

#include <array>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>

#if defined(__clang__)
#pragma STDC FENV_ACCESS ON
#endif

namespace morpheus_p18 {

constexpr std::uint64_t SEED_SEAM_P18 = 0x4D4F5250485F3138ULL; // ASCII "MORPH_18"
constexpr std::size_t SEAM_TRIALS = 1600;

struct Study {
    std::size_t mech;
    std::size_t domain;
    std::int64_t w;
    std::int64_t y_centi;
};

constexpr std::array<Study, 18> COHORT_18 = {{
    {0, 0, 12, 425}, {0, 1, 16, 460}, {0, 2, 14, 440},
    {1, 0, 15, 385}, {1, 1, 20, 410}, {1, 2, 15, 395},
    {2, 0, 10, 510}, {2, 1, 18, 535}, {2, 2, 12, 505},
    {3, 0, 16, 740}, {3, 1, 17, 775}, {3, 2, 17, 790},
    {4, 0, 16, 315}, {4, 1, 12, 295}, {4, 2, 12, 310},
    {5, 0, 14, 235}, {5, 1, 13, 215}, {5, 2, 18, 245},
}};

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

static inline Interval iv_point(double x) noexcept {
    return Interval{x, x};
}
static inline Interval iv_add(Interval a, Interval b) noexcept {
    return Interval{add_dn(a.lo, b.lo), add_up(a.hi, b.hi)};
}
static inline Interval iv_sub(Interval a, Interval b) noexcept {
    return Interval{sub_dn(a.lo, b.hi), sub_up(a.hi, b.lo)};
}
static inline Interval iv_mul_pos(Interval a, Interval b) noexcept {
    return Interval{mul_dn(a.lo, b.lo), mul_up(a.hi, b.hi)};
}
static inline Interval iv_div_pos(Interval a, Interval b) noexcept {
    return Interval{div_dn(a.lo, b.hi), div_up(a.hi, b.lo)};
}
static inline Interval iv_sqrt_pos(Interval a) noexcept {
    return Interval{sqrt_dn(a.lo), sqrt_up(a.hi)};
}

struct SplitMix64 {
    std::uint64_t state;
    explicit constexpr SplitMix64(std::uint64_t seed) noexcept : state(seed) {}

    std::uint64_t next_u64() noexcept {
        state += 0x9E3779B97F4A7C15ULL;
        std::uint64_t z = state;
        z = (z ^ (z >> 30U)) * 0xBF58476D1CE4E5B9ULL;
        z = (z ^ (z >> 27U)) * 0x94D049BB133111EBULL;
        return z ^ (z >> 31U);
    }
};

static inline std::uint64_t rotl64(std::uint64_t x, unsigned int k) noexcept {
    return (x << k) | (x >> (64U - k));
}

} // namespace morpheus_p18

int main() {
    using namespace morpheus_p18;

    // 1. Domain I outward interval checks: q_G4(e) sign bracket & 4-body tension inversion
    Interval e_lo = iv_div_pos(iv_point(1810828736.0), iv_point(10000000000.0));
    Interval e_hi = iv_div_pos(iv_point(1810828737.0), iv_point(10000000000.0));
    auto eval_cubic_sign = [](double e, int mode) -> double {
        std::fesetround(mode);
        volatile double e2 = e * e;
        volatile double e3 = e2 * e;
        volatile double r = (2.0 * e3 + 6.0 * e) - (3.0 * e2 + 1.0);
        return r;
    };
    double q_at_lo_up = eval_cubic_sign(e_lo.hi, FE_UPWARD);
    double q_at_hi_dn = eval_cubic_sign(e_hi.lo, FE_DOWNWARD);

    auto jam_iv = [](double d_num, double d_den) -> Interval {
        // 36 * (4 - d) / (12 - 16 d + 7 d^2)^2 for d = +1/10 or -1/10
        Interval d = Interval{div_dn(d_num, d_den), div_up(d_num, d_den)};
        Interval num = iv_mul_pos(iv_point(36.0), iv_sub(iv_point(4.0), d));
        Interval d2 = (d_num >= 0.0)
            ? iv_mul_pos(d, d)
            : Interval{mul_dn(d.hi, d.hi), mul_up(d.lo, d.lo)};
        Interval sixteen_d = Interval{mul_dn(16.0, d.lo), mul_up(16.0, d.hi)};
        Interval poly = iv_add(iv_sub(iv_point(12.0), sixteen_d), iv_mul_pos(iv_point(7.0), d2));
        return iv_div_pos(num, iv_mul_pos(poly, poly));
    };
    Interval t_jam_pos = jam_iv(1.0, 10.0);
    Interval t_jam_neg = jam_iv(-1.0, 10.0);
    bool ok_dom1 = (q_at_lo_up < 0.0) && (q_at_hi_dn > 0.0)
                   && (t_jam_pos.lo > 1.2807) && (t_jam_neg.hi < 0.7899);

    // 2. Domain II outward interval checks: Kaula-unnormalized Bennu (Scheeres et al. 2016 Table 3),
    //    legacy (0.0175, 0.0058) D04 sign check, L4 two-window roots + mu=0.05 saddle, & TAG 600 kg/m^3
    Interval j2_bennu = iv_div_pos(iv_point(175.0), iv_point(10000.0));
    Interval c22_bennu = iv_div_pos(iv_point(58.0), iv_point(10000.0));
    Interval bennu_eq = iv_add(iv_mul_pos(iv_point(3.0), c22_bennu),
                               iv_div_pos(j2_bennu, iv_point(2.0)));
    Interval j2_kaula = iv_mul_pos(iv_sqrt_pos(iv_point(5.0)),
                                   iv_div_pos(iv_point(17511.0), iv_point(1000000.0)));
    Interval c22_kaula = iv_mul_pos(iv_sqrt_pos(iv_div_pos(iv_point(5.0), iv_point(12.0))),
                                    iv_div_pos(iv_point(5819.0), iv_point(1000000.0)));
    Interval bennu_kaula_cx = iv_add(iv_mul_pos(iv_point(3.0), c22_kaula),
                                     iv_div_pos(j2_kaula, iv_point(2.0)));
    Interval routh_ratio = iv_div_pos(iv_point(23.0), iv_point(27.0));
    Interval mu_routh = iv_mul_pos(iv_point(0.5), iv_sub(iv_point(1.0), iv_sqrt_pos(routh_ratio)));

    // Complete L4 two-window roots at mu = 1/20 = 0.05: k_- = (3 - sqrt(7.7175))/2, k_+ = (3 + sqrt(7.7175))/2,
    // and intermediate saddle eigenvalue at k_s = 1: r_+ = (-3 + sqrt(15.7175))/2, lambda_+ = sqrt(r_+)
    Interval sqrt_d0 = iv_sqrt_pos(iv_div_pos(iv_point(3087.0), iv_point(400.0)));
    Interval k_minus_05 = iv_mul_pos(iv_point(0.5), iv_sub(iv_point(3.0), sqrt_d0));
    Interval k_plus_05 = iv_mul_pos(iv_point(0.5), iv_add(iv_point(3.0), sqrt_d0));
    Interval sqrt_disc_s1 = iv_sqrt_pos(iv_div_pos(iv_point(6287.0), iv_point(400.0)));
    Interval lam_saddle = iv_sqrt_pos(iv_mul_pos(iv_point(0.5), iv_sub(sqrt_disc_s1, iv_point(3.0))));

    std::fesetround(FE_TONEAREST);
    double two_chi_600 = 2.0 * (0.5 * 1.60 * 600.0 * 28.27433388 / 1000.0) * 0.802;
    double ln_val = std::log1p(two_chi_600);
    Interval ln_iv = Interval{sub_dn(ln_val, 1.0e-15), add_up(ln_val, 1.0e-15)};
    Interval tag600_cm = iv_div_pos(iv_mul_pos(iv_point(80.2), ln_iv), iv_point(two_chi_600));
    bool ok_dom2 = (bennu_eq.lo <= 0.02615 && 0.02615 <= bennu_eq.hi)
                   && (bennu_eq.hi - bennu_eq.lo < 1.0e-15)
                   && (bennu_kaula_cx.lo > 0.030846 && bennu_kaula_cx.hi < 0.030847)
                   && (mu_routh.lo > 0.0385208 && mu_routh.hi < 0.0385210)
                   && (k_minus_05.lo > 0.1109805 && k_minus_05.hi < 0.1109806)
                   && (k_plus_05.lo > 2.8890194 && k_plus_05.hi < 2.8890195)
                   && (lam_saddle.lo > 0.694452 && lam_saddle.hi < 0.694454)
                   && (tag600_cm.lo > 11.51 && tag600_cm.hi < 11.52);

    // 3. Domain III outward interval check: Hagedorn Gamma-Beta bridge sqrt(90 / 437)
    Interval gb_ratio = iv_sqrt_pos(iv_div_pos(iv_point(90.0), iv_point(437.0)));
    Interval gb_check = iv_mul_pos(iv_point(437.0), iv_mul_pos(gb_ratio, gb_ratio));
    bool ok_dom3 = (gb_check.lo <= 90.0 && 90.0 <= gb_check.hi)
                   && (gb_ratio.hi - gb_ratio.lo < 1.0e-14);

    // 4. Outward-rounded DerSimonian-Laird & 6-mechanism ANOVA intervals
    std::int64_t w_sum = 0;
    std::int64_t w_sq = 0;
    std::int64_t sy_sum = 0;
    std::int64_t pair_double = 0;
    for (std::size_t i = 0; i < COHORT_18.size(); ++i) {
        w_sum += COHORT_18[i].w;
        w_sq += COHORT_18[i].w * COHORT_18[i].w;
        sy_sum += COHORT_18[i].w * COHORT_18[i].y_centi;
        for (std::size_t j = 0; j < COHORT_18.size(); ++j) {
            std::int64_t d = COHORT_18[i].y_centi - COHORT_18[j].y_centi;
            pair_double += COHORT_18[i].w * COHORT_18[j].w * d * d;
        }
    }
    Interval w_iv = iv_point(static_cast<double>(w_sum));
    Interval c_iv = iv_div_pos(iv_point(static_cast<double>(w_sum * w_sum - w_sq)), w_iv);
    Interval q_iv = iv_div_pos(iv_point(static_cast<double>(pair_double)),
                               iv_mul_pos(iv_point(20000.0), w_iv));
    Interval df_iv = iv_point(17.0);
    Interval q_excess = iv_sub(q_iv, df_iv);
    Interval tau2_iv = iv_div_pos(q_excess, c_iv);
    Interval i2_pct_iv = iv_mul_pos(iv_point(100.0), iv_div_pos(q_excess, q_iv));

    Interval re_w_sum = iv_point(0.0);
    Interval re_wy_sum = iv_point(0.0);
    for (std::size_t i = 0; i < COHORT_18.size(); ++i) {
        Interval vi = iv_div_pos(iv_point(1.0), iv_point(static_cast<double>(COHORT_18[i].w)));
        Interval wi_star = iv_div_pos(iv_point(1.0), iv_add(vi, tau2_iv));
        Interval yi = iv_div_pos(iv_point(static_cast<double>(COHORT_18[i].y_centi)), iv_point(100.0));
        re_w_sum = iv_add(re_w_sum, wi_star);
        re_wy_sum = iv_add(re_wy_sum, iv_mul_pos(wi_star, yi));
    }
    Interval mu_re_iv = iv_div_pos(re_wy_sum, re_w_sum);

    Interval q_within_mech = iv_point(0.0);
    Interval mech_ms_sum = iv_point(0.0);
    for (std::size_t g = 0; g < 6; ++g) {
        std::int64_t wg = 0;
        std::int64_t syg = 0;
        std::int64_t pair_g = 0;
        for (std::size_t i = 0; i < COHORT_18.size(); ++i) {
            if (COHORT_18[i].mech == g) {
                wg += COHORT_18[i].w;
                syg += COHORT_18[i].w * COHORT_18[i].y_centi;
                for (std::size_t j = 0; j < COHORT_18.size(); ++j) {
                    if (COHORT_18[j].mech == g) {
                        std::int64_t d = COHORT_18[i].y_centi - COHORT_18[j].y_centi;
                        pair_g += COHORT_18[i].w * COHORT_18[j].w * d * d;
                    }
                }
            }
        }
        q_within_mech = iv_add(
            q_within_mech,
            iv_div_pos(iv_point(static_cast<double>(pair_g)),
                       iv_point(static_cast<double>(20000 * wg))));
        mech_ms_sum = iv_add(
            mech_ms_sum,
            iv_div_pos(iv_point(static_cast<double>(syg * syg)),
                       iv_point(static_cast<double>(10000 * wg))));
    }
    Interval grand_ms = iv_div_pos(iv_point(static_cast<double>(sy_sum * sy_sum)),
                                   iv_point(static_cast<double>(10000 * w_sum)));
    Interval q_between_mech = iv_sub(mech_ms_sum, grand_ms);
    Interval anova_sum = iv_add(q_within_mech, q_between_mech);

    // Two-regime shifted Cochran Q check at c = 2^30:
    // (a) Exact integer-centi shift invariance (0 difference)
    // (b) 53-bit non-dyadic fl(y_g + 2^30): single-pass collapses to 0.0, pairwise retains ~1.304e-8 rel. err
    std::fesetround(FE_TONEAREST);
    std::int64_t shift_centi = 100LL * static_cast<std::int64_t>(1ULL << 30U);
    std::int64_t pair_double_shifted = 0;
    double shift_f64 = static_cast<double>(1ULL << 30U);
    std::array<double, 18> shifted_y{};
    double sw_f = 0.0;
    double swy_f = 0.0;
    double swyy_f = 0.0;
    for (std::size_t i = 0; i < COHORT_18.size(); ++i) {
        double wf = static_cast<double>(COHORT_18[i].w);
        double yf = (static_cast<double>(COHORT_18[i].y_centi) / 100.0) + shift_f64;
        shifted_y[i] = yf;
        sw_f += wf;
        swy_f += wf * yf;
        swyy_f += wf * yf * yf;
        for (std::size_t j = 0; j < COHORT_18.size(); ++j) {
            std::int64_t ds = (COHORT_18[i].y_centi + shift_centi) - (COHORT_18[j].y_centi + shift_centi);
            pair_double_shifted += COHORT_18[i].w * COHORT_18[j].w * ds * ds;
        }
    }
    double q_sub_shifted = swyy_f - (swy_f * swy_f) / sw_f;
    double q_pair_shifted_num = 0.0;
    for (std::size_t a = 0; a < COHORT_18.size(); ++a) {
        for (std::size_t b = 0; b < COHORT_18.size(); ++b) {
            double d64 = shifted_y[a] - shifted_y[b];
            double ww = static_cast<double>(COHORT_18[a].w * COHORT_18[b].w);
            q_pair_shifted_num += ww * d64 * d64;
        }
    }
    double q_pair_shifted = q_pair_shifted_num / (2.0 * sw_f);
    double q_exact_f = static_cast<double>(pair_double) / (20000.0 * static_cast<double>(w_sum));
    double q_pair_rel_err = std::fabs(q_pair_shifted - q_exact_f) / q_exact_f;

    bool ok_meta = (q_iv.lo <= anova_sum.hi && anova_sum.lo <= q_iv.hi)
                   && (q_iv.hi - q_iv.lo < 1.0e-11)
                   && (tau2_iv.lo > 3.26799 && tau2_iv.hi < 3.26800)
                   && (i2_pct_iv.lo > 97.9752 && i2_pct_iv.hi < 97.9753)
                   && (q_within_mech.hi < 12.0)
                   && (div_dn(q_between_mech.lo, q_iv.hi) > 0.9936)
                   && (pair_double_shifted == pair_double)
                   && (std::fabs(q_sub_shifted - q_exact_f) > 800.0)
                   && (q_pair_rel_err > 1.0e-8 && q_pair_rel_err < 1.6e-8);

    // 5. Bit-exact 1,600-trial SplitMix64 permutation & shift-invariance seam (0-bit parity with Rust)
    std::fesetround(FE_TONEAREST);
    SplitMix64 rng(SEED_SEAM_P18);
    std::uint64_t xor_acc = 0ULL;
    std::uint64_t fnv_acc = 0xCBF29CE484222325ULL;

    std::uint64_t base_between_score = 0ULL;
    for (std::size_t g = 0; g < 6; ++g) {
        std::int64_t wg = 0;
        std::int64_t syg = 0;
        for (std::size_t i = 0; i < 18; ++i) {
            if (COHORT_18[i].mech == g) {
                wg += COHORT_18[i].w;
                syg += COHORT_18[i].w * COHORT_18[i].y_centi;
            }
        }
        base_between_score += static_cast<std::uint64_t>(syg * syg) / static_cast<std::uint64_t>(wg);
    }

    std::size_t exceedances = 0;
    for (std::size_t trial = 0; trial < SEAM_TRIALS; ++trial) {
        std::array<std::size_t, 18> perm{};
        for (std::size_t i = 0; i < 18; ++i) {
            perm[i] = i;
        }
        for (std::size_t j = 0; j < 17; ++j) {
            std::uint64_t span = static_cast<std::uint64_t>(18 - j);
            std::size_t pick = j + static_cast<std::size_t>(rng.next_u64() % span);
            std::size_t tmp = perm[j];
            perm[j] = perm[pick];
            perm[pick] = tmp;
        }
        std::int64_t shift = static_cast<std::int64_t>(rng.next_u64() % 200001ULL) - 100000;

        std::uint64_t pair_sum = 0ULL;
        for (std::size_t a = 0; a < 18; ++a) {
            std::int64_t ya = COHORT_18[perm[a]].y_centi + shift;
            std::int64_t wa = COHORT_18[a].w;
            for (std::size_t b = 0; b < 18; ++b) {
                std::int64_t yb = COHORT_18[perm[b]].y_centi + shift;
                std::int64_t wb = COHORT_18[b].w;
                std::int64_t d = ya - yb;
                pair_sum += static_cast<std::uint64_t>(wa * wb) * static_cast<std::uint64_t>(d * d);
            }
        }

        std::uint64_t perm_between_score = 0ULL;
        for (std::size_t g = 0; g < 6; ++g) {
            std::int64_t wg = 0;
            std::int64_t syg = 0;
            for (std::size_t i = 0; i < 18; ++i) {
                if (COHORT_18[i].mech == g) {
                    wg += COHORT_18[i].w;
                    syg += COHORT_18[i].w * COHORT_18[perm[i]].y_centi;
                }
            }
            perm_between_score += static_cast<std::uint64_t>(syg * syg) / static_cast<std::uint64_t>(wg);
        }
        if (perm_between_score >= base_between_score) {
            ++exceedances;
        }

        std::uint64_t word = pair_sum ^ rotl64(perm_between_score, 17U)
                             ^ (static_cast<std::uint64_t>(trial) * 0x9E3779B97F4A7C15ULL);
        xor_acc ^= word;
        fnv_acc = (fnv_acc ^ word) * 0x00000100000001B3ULL;
    }

    // 6. Outward-rounded Pairwise REML, Frobenius Fisher, & Paule-Mandel sign-change brackets
    auto eval_reml_pm_iv = [](Interval tau2) -> std::array<Interval, 4> {
        std::array<Interval, 18> u_iv{};
        Interval u_tot = iv_point(0.0);
        for (std::size_t i = 0; i < COHORT_18.size(); ++i) {
            Interval wi = iv_point(static_cast<double>(COHORT_18[i].w));
            Interval denom = iv_add(iv_point(1.0), iv_mul_pos(wi, tau2));
            u_iv[i] = iv_div_pos(wi, denom);
            u_tot = iv_add(u_tot, u_iv[i]);
        }
        Interval off_uu = iv_point(0.0);
        Interval frob_diag = iv_point(0.0);
        Interval frob_off = iv_point(0.0);
        Interval q_gen_double = iv_point(0.0);
        Interval quad_num = iv_point(0.0);
        for (std::size_t i = 0; i < COHORT_18.size(); ++i) {
            Interval u_others = iv_point(0.0);
            Interval inner_pos = iv_point(0.0);
            Interval inner_neg = iv_point(0.0);
            for (std::size_t j = 0; j < COHORT_18.size(); ++j) {
                std::int64_t dy_c = COHORT_18[i].y_centi - COHORT_18[j].y_centi;
                Interval dy_abs = iv_div_pos(
                    iv_point(static_cast<double>(dy_c >= 0 ? dy_c : -dy_c)),
                    iv_point(100.0));
                if (dy_c >= 0) {
                    inner_pos = iv_add(inner_pos, iv_mul_pos(u_iv[j], dy_abs));
                } else {
                    inner_neg = iv_add(inner_neg, iv_mul_pos(u_iv[j], dy_abs));
                }
                Interval dy_sq = iv_mul_pos(dy_abs, dy_abs);
                q_gen_double = iv_add(q_gen_double,
                                      iv_mul_pos(iv_mul_pos(u_iv[i], u_iv[j]), dy_sq));
                if (i != j) {
                    u_others = iv_add(u_others, u_iv[j]);
                    off_uu = iv_add(off_uu, iv_mul_pos(u_iv[i], u_iv[j]));
                    Interval ui2 = iv_mul_pos(u_iv[i], u_iv[i]);
                    Interval uj2 = iv_mul_pos(u_iv[j], u_iv[j]);
                    frob_off = iv_add(frob_off, iv_mul_pos(ui2, uj2));
                }
            }
            Interval ui2 = iv_mul_pos(u_iv[i], u_iv[i]);
            frob_diag = iv_add(frob_diag, iv_mul_pos(ui2, iv_mul_pos(u_others, u_others)));
            Interval inner = iv_sub(inner_pos, inner_neg);
            double a_lo = std::fabs(inner.lo);
            double a_hi = std::fabs(inner.hi);
            double min_abs = (inner.lo <= 0.0 && 0.0 <= inner.hi) ? 0.0 : (a_lo < a_hi ? a_lo : a_hi);
            double max_abs = a_lo > a_hi ? a_lo : a_hi;
            Interval inner_sq = Interval{mul_dn(min_abs, min_abs), mul_up(max_abs, max_abs)};
            quad_num = iv_add(quad_num, iv_mul_pos(ui2, inner_sq));
        }
        Interval u_tot2 = iv_mul_pos(u_tot, u_tot);
        Interval tr_p = iv_div_pos(off_uu, u_tot);
        Interval quad_p = iv_div_pos(quad_num, u_tot2);
        Interval fisher_i = iv_mul_pos(iv_point(0.5), iv_div_pos(iv_add(frob_diag, frob_off), u_tot2));
        Interval q_gen = iv_div_pos(q_gen_double, iv_mul_pos(iv_point(2.0), u_tot));
        return {{tr_p, quad_p, fisher_i, q_gen}};
    };

    Interval pm_lo = iv_div_pos(iv_point(30734220.0), iv_point(10000000.0));
    Interval pm_hi = iv_div_pos(iv_point(30734221.0), iv_point(10000000.0));
    auto pm_at_lo = eval_reml_pm_iv(pm_lo);
    auto pm_at_hi = eval_reml_pm_iv(pm_hi);

    Interval reml_lo = iv_div_pos(iv_point(30785207.0), iv_point(10000000.0));
    Interval reml_hi = iv_div_pos(iv_point(30785208.0), iv_point(10000000.0));
    auto reml_at_lo = eval_reml_pm_iv(reml_lo);
    auto reml_at_hi = eval_reml_pm_iv(reml_hi);

    bool ok_reml_pm = (pm_at_lo[3].lo > 17.0) && (pm_at_hi[3].hi < 17.0)
                      && (reml_at_lo[1].lo > reml_at_lo[0].hi)
                      && (reml_at_hi[1].hi < reml_at_hi[0].lo)
                      && (reml_at_lo[2].lo > 0.85770 && reml_at_hi[2].hi < 0.85771);

    // 7. Outward-rounded Woltjer-Arnold cubic Morse, Conformal S^2 collar Laurent, & Poncelet floor
    bool morse_exact = true;
    constexpr std::array<std::int64_t, 6> EXPECTED_MORSE = {{0, 11, 50, 133, 276, 495}};
    for (std::int64_t m = 1; m <= 6; ++m) {
        std::int64_t shell_sum = 0;
        for (std::int64_t k = 2; k <= 2 * m - 1; ++k) {
            shell_sum += k * k - 1;
        }
        std::int64_t cubic = ((m - 1) * (2 * m - 1) * (4 * m + 3)) / 3;
        if (shell_sum != cubic || cubic != EXPECTED_MORSE[static_cast<std::size_t>(m - 1)]) {
            morse_exact = false;
        }
    }
    Interval gap_m1 = iv_sub(iv_point(1.0), iv_div_pos(iv_point(2.0), iv_point(3.0)));
    Interval eta05 = iv_div_pos(iv_point(1.0), iv_point(20.0));
    Interval eta05_sq = iv_mul_pos(eta05, eta05);
    Interval collar_laurent = iv_sub(
        iv_add(iv_div_pos(iv_point(1.0), iv_mul_pos(iv_point(2.0), eta05_sq)),
               iv_div_pos(iv_point(1.0), iv_point(12.0))),
        iv_mul_pos(iv_div_pos(iv_point(7.0), iv_point(240.0)), eta05_sq));
    Interval u_half = iv_point(0.5);
    Interval poncelet_floor_half = iv_div_pos(
        iv_mul_pos(iv_mul_pos(u_half, u_half), iv_add(iv_point(3.0), iv_mul_pos(iv_point(2.0), u_half))),
        iv_point(6.0));
    bool ok_discharges = morse_exact
                         && (gap_m1.lo > 0.333333333333333 && gap_m1.hi < 0.333333333333334)
                         && (collar_laurent.lo > 200.083260 && collar_laurent.hi < 200.083261)
                         && (poncelet_floor_half.lo > 0.166666666666666 && poncelet_floor_half.hi < 0.166666666666667);

    bool ok_seam = (exceedances == 0)
                   && (xor_acc == 0xA72CCD32947D1178ULL)
                   && (fnv_acc == 0x604D725FFE0A046DULL);
    bool all_ok = ok_dom1 && ok_dom2 && ok_dom3 && ok_meta && ok_reml_pm && ok_discharges && ok_seam;

    std::printf("[%s] FENV_DOM1 e*=[%.10f, %.10f] T_jam(+0.1)=[%.7f, %.7f] T_jam(-0.1)=[%.7f, %.7f]\n",
                ok_dom1 ? "PASS" : "FAIL", e_lo.lo, e_hi.hi,
                t_jam_pos.lo, t_jam_pos.hi, t_jam_neg.lo, t_jam_neg.hi);
    std::printf("[%s] FENV_DOM2_3 bennu=[%.12f, %.12f] tag600=[%.4f, %.4f] gb_bridge=[%.12f, %.12f]\n",
                (ok_dom2 && ok_dom3) ? "PASS" : "FAIL", bennu_eq.lo, bennu_eq.hi,
                tag600_cm.lo, tag600_cm.hi, gb_ratio.lo, gb_ratio.hi);
    std::printf("[%s] FENV_META Q=[%.6f, %.6f] tau2=[%.6f, %.6f] I2=[%.4f%%, %.4f%%] mu_RE=[%.6f, %.6f]\n",
                ok_meta ? "PASS" : "FAIL", q_iv.lo, q_iv.hi, tau2_iv.lo, tau2_iv.hi,
                i2_pct_iv.lo, i2_pct_iv.hi, mu_re_iv.lo, mu_re_iv.hi);
    std::printf("[%s] FENV_REML_PM tau2_REML=[%.7f, %.7f] I_Frob=[%.6f, %.6f] tau2_PM=[%.7f, %.7f] S2_lau=[%.6f, %.6f]\n",
                (ok_reml_pm && ok_discharges) ? "PASS" : "FAIL",
                reml_lo.lo, reml_hi.hi, reml_at_lo[2].lo, reml_at_hi[2].hi,
                pm_lo.lo, pm_hi.hi, collar_laurent.lo, collar_laurent.hi);
    std::printf("SEAM_P18 trials=%zu p_exceed=%zu xor=0x%016llx fnv=0x%016llx\n",
                SEAM_TRIALS, exceedances,
                static_cast<unsigned long long>(xor_acc),
                static_cast<unsigned long long>(fnv_acc));
    std::printf("[%s] Morpheus Paper #18 Freestanding C++20 FENV oracle: %s\n",
                all_ok ? "PASS" : "FAIL", all_ok ? "7/7 enclosures + 0-bit seam PASS" : "FAIL");
    return all_ok ? 0 : 1;
}
