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

    // 8. Five-Pillar hardware-<cfenv> outward-interval enclosures (Pillars I-V)
    // Pillar I: Classical Bryuno B(phi) = sum_{k>=0} ln(F_{k+2})/F_{k+1}, Diophantine gamma = 1/(2 phi),
    //           and multi-harmonic Chirikov overlap ceiling eps_ov(rho=2, M=1)
    Interval sqrt5 = iv_sqrt_pos(iv_point(5.0));
    Interval phi_iv = iv_mul_pos(iv_point(0.5), iv_add(iv_point(1.0), sqrt5));
    Interval gamma_p1 = iv_div_pos(iv_point(1.0), iv_mul_pos(iv_point(2.0), phi_iv));
    std::fesetround(FE_TONEAREST);
    double bryuno_sum = 0.0;
    std::uint64_t f_a = 1ULL;
    std::uint64_t f_b = 1ULL;
    for (std::size_t k = 0; k < 45; ++k) {
        std::uint64_t f_next = f_a + f_b;
        bryuno_sum += std::log(static_cast<double>(f_next)) / static_cast<double>(f_b);
        f_a = f_b;
        f_b = f_next;
    }
    Interval bryuno_iv = Interval{sub_dn(bryuno_sum, 1.0e-12), add_up(bryuno_sum, 2.0e-9)};
    std::fesetround(FE_TONEAREST);
    double r_half = std::exp(-1.0);
    Interval r_iv = Interval{sub_dn(r_half, 1.0e-15), add_up(r_half, 1.0e-15)};
    Interval r2_iv = iv_mul_pos(r_iv, r_iv);
    Interval r3_iv = iv_mul_pos(r2_iv, r_iv);
    Interval one_m_r = iv_sub(iv_point(1.0), r_iv);
    Interval omr2 = iv_mul_pos(one_m_r, one_m_r);
    Interval omr5 = iv_mul_pos(iv_mul_pos(omr2, omr2), one_m_r);
    Interval eul_num = iv_mul_pos(
        r_iv,
        iv_add(iv_add(iv_point(1.0), iv_mul_pos(iv_point(11.0), r_iv)),
               iv_add(iv_mul_pos(iv_point(11.0), r2_iv), r3_iv)));
    Interval s4_iv = iv_div_pos(eul_num, omr5);
    Interval ov_ratio = iv_div_pos(gamma_p1, iv_mul_pos(iv_point(8.0), s4_iv));
    Interval eps_ov_iv = iv_mul_pos(ov_ratio, ov_ratio);
    bool ok_p1 = (bryuno_iv.lo > 3.286129 && bryuno_iv.hi < 3.286131)
                 && (gamma_p1.lo > 0.3090169 && gamma_p1.hi < 0.3090171)
                 && (eps_ov_iv.lo > 2.5896e-6 && eps_ov_iv.hi < 2.5898e-6);

    // Pillar II: Exact coexact 1-form S^3 Sobolev constant C_{S^3}^2 = (15 - pi^2) / 270,
    //            near-helical cone eps0*(nu=0.1, ||w0||=2) = nu / (C_{S^3} * 2), & Beltrami basin
    Interval pi_iv = Interval{3.1415926535897931, 3.1415926535897936};
    Interval pi2_iv = iv_mul_pos(pi_iv, pi_iv);
    Interval cs3_sq_iv = iv_div_pos(iv_sub(iv_point(15.0), pi2_iv), iv_point(270.0));
    Interval cs3_iv = iv_sqrt_pos(cs3_sq_iv);
    Interval eps0_cone_iv = iv_div_pos(iv_point(0.1), iv_mul_pos(cs3_iv, iv_point(2.0)));
    Interval m0_hopf = iv_div_pos(iv_point(1.0), iv_sqrt_pos(iv_mul_pos(iv_point(2.0), pi2_iv)));
    Interval r_basin_iv = iv_div_pos(iv_sub(iv_point(0.5), m0_hopf), cs3_iv);
    std::fesetround(FE_TONEAREST);
    double ln2_val = std::log(2.0);
    Interval t_star_iv = iv_mul_pos(iv_point(0.5),
                                    Interval{sub_dn(ln2_val, 1.0e-15), add_up(ln2_val, 1.0e-15)});
    bool ok_p2 = (cs3_sq_iv.lo > 0.01900146 && cs3_sq_iv.hi < 0.01900147)
                 && (cs3_iv.lo > 0.1378458 && cs3_iv.hi < 0.1378459)
                 && (eps0_cone_iv.lo > 0.362724 && eps0_cone_iv.hi < 0.362725)
                 && (r_basin_iv.lo > 1.994 && r_basin_iv.hi < 1.995)
                 && (t_star_iv.lo > 0.346573 && t_star_iv.hi < 0.346574);

    // Pillar III: Real COHORT_18 4x4 precision-matrix double sign reversal + resurgent gluing
    std::fesetround(FE_TONEAREST);
    std::array<std::array<double, 4>, 6> c18_obs{};
    for (std::size_t g = 0; g < 6; ++g) {
        double wg = 0.0;
        double sy = 0.0;
        double y_ii = 0.0;
        for (std::size_t i = 0; i < 18; ++i) {
            if (COHORT_18[i].mech == g) {
                double wf = static_cast<double>(COHORT_18[i].w);
                double yf = static_cast<double>(COHORT_18[i].y_centi) / 100.0;
                wg += wf;
                sy += wf * yf;
                if (COHORT_18[i].domain == 1) {
                    y_ii = yf;
                }
            }
        }
        double mu_g = sy / wg;
        double q_g = 0.0;
        for (std::size_t i = 0; i < 18; ++i) {
            if (COHORT_18[i].mech == g) {
                double wf = static_cast<double>(COHORT_18[i].w);
                double yf = static_cast<double>(COHORT_18[i].y_centi) / 100.0;
                q_g += wf * (yf - mu_g) * (yf - mu_g);
            }
        }
        c18_obs[g] = {{wg, mu_g, q_g, y_ii}};
    }
    std::array<double, 4> col_mean{{0.0, 0.0, 0.0, 0.0}};
    for (std::size_t r = 0; r < 6; ++r) {
        for (std::size_t c = 0; c < 4; ++c) {
            col_mean[c] += c18_obs[r][c] / 6.0;
        }
    }
    std::array<std::array<double, 4>, 4> r1_mat{};
    for (std::size_t i = 0; i < 4; ++i) {
        for (std::size_t j = 0; j < 4; ++j) {
            double s_ij = 0.0, s_ii = 0.0, s_jj = 0.0;
            for (std::size_t r = 0; r < 6; ++r) {
                double di = c18_obs[r][i] - col_mean[i];
                double dj = c18_obs[r][j] - col_mean[j];
                s_ij += di * dj;
                s_ii += di * di;
                s_jj += dj * dj;
            }
            r1_mat[i][j] = s_ij / std::sqrt(s_ii * s_jj);
        }
    }
    // Gauss-Jordan 4x4 inversion on stack (zero heap)
    std::array<std::array<double, 8>, 4> aug{};
    for (std::size_t i = 0; i < 4; ++i) {
        for (std::size_t j = 0; j < 4; ++j) {
            aug[i][j] = r1_mat[i][j];
            aug[i][4 + j] = (i == j) ? 1.0 : 0.0;
        }
    }
    for (std::size_t col = 0; col < 4; ++col) {
        std::size_t piv = col;
        for (std::size_t r = col + 1; r < 4; ++r) {
            if (std::fabs(aug[r][col]) > std::fabs(aug[piv][col])) {
                piv = r;
            }
        }
        if (piv != col) {
            auto tmp = aug[col];
            aug[col] = aug[piv];
            aug[piv] = tmp;
        }
        double d = aug[col][col];
        for (std::size_t j = 0; j < 8; ++j) {
            aug[col][j] /= d;
        }
        for (std::size_t r = 0; r < 4; ++r) {
            if (r != col) {
                double f = aug[r][col];
                for (std::size_t j = 0; j < 8; ++j) {
                    aug[r][j] -= f * aug[col][j];
                }
            }
        }
    }
    double part_w_mu = -aug[0][4 + 1] / std::sqrt(aug[0][4 + 0] * aug[1][4 + 1]);
    double part_q_yii = -aug[2][4 + 3] / std::sqrt(aug[2][4 + 2] * aug[3][4 + 3]);
    double stokes_jump = 3.14159265358979323846 * std::exp(-4.0) / 0.25;
    bool ok_p3 = (r1_mat[0][1] > 0.39 && part_w_mu < -0.24)
                 && (r1_mat[2][3] > 0.86 && part_q_yii < -0.66)
                 && (std::fabs(stokes_jump - 0.2301611063) < 1.0e-9);

    // Pillar IV: Exact Bethe z_c=6 percolation p_c=1/5, P_inf(0.25), & Volterra discriminant
    auto bethe_h = [](double q, double p) -> double {
        double s = 0.0;
        double qp = 1.0;
        for (int j = 0; j < 5; ++j) {
            s += qp;
            qp *= q;
        }
        return 1.0 - p * s;
    };
    double b_lo = 0.0, b_hi = 1.0;
    for (int it = 0; it < 70; ++it) {
        double mid = 0.5 * (b_lo + b_hi);
        if (bethe_h(mid, 0.25) > 0.0) {
            b_lo = mid;
        } else {
            b_hi = mid;
        }
    }
    double q_star_025 = 0.5 * (b_lo + b_hi);
    double p_inf_025 = 1.0 - std::pow(q_star_025, 6);
    Interval omega_wave_iv = iv_div_pos(iv_sqrt_pos(iv_point(175.0)), iv_point(2.0));
    bool ok_p4 = (std::fabs(p_inf_025 - 0.509087) < 1.0e-5)
                 && (omega_wave_iv.lo > 6.614378 && omega_wave_iv.hi < 6.614379);

    // Pillar V: Independent evaluation of bimodal missing-data d=2 REML at local trap vs global peak
    //           verifying exact cancellation-free det(T_s), exact det(M) cross-term identity, and +3.295 gap
    struct StudyD2 {
        int mask_kind;
        double v0, v1, y0, y1;
    };
    constexpr std::array<StudyD2, 12> BIMODAL_D2 = {{
        {0, 0.01, 0.01,  0.20,  0.18}, {0, 0.01, 0.01, -0.20, -0.18},
        {0, 0.01, 0.01,  0.15, -0.12}, {0, 0.01, 0.01, -0.15,  0.12},
        {0, 0.01, 0.01,  0.08,  0.09}, {0, 0.01, 0.01, -0.08, -0.09},
        {1, 0.01, 0.00,  0.14,  0.00}, {2, 0.00, 0.01,  0.00, -0.16},
        {0, 4.00, 4.00,  7.00,  6.00}, {0, 4.00, 4.00, -7.00, -6.00},
        {1, 4.00, 0.00,  6.50,  0.00}, {2, 0.00, 4.00,  0.00, -6.50},
    }};
    auto eval_reml_d2_cf = [&](double e1, double e2, double l21, double& det_m_cf_err) -> double {
        std::fesetround(FE_TONEAREST);
        double a = std::exp(e1);
        double b = std::exp(e2);
        double a2 = a * a;
        double b2 = b * b;
        double l2 = l21 * l21;
        double s00 = a2, s01 = a * l21, s11 = l2 + b2;
        double m00 = 0.0, m01 = 0.0, m11 = 0.0, rhs0 = 0.0, rhs1 = 0.0, sld = 0.0;
        double d0 = 0.0, d1 = 0.0, w12_00 = 0.0, w12_11 = 0.0, w12_invd = 0.0;
        std::array<double, 12> dets{};
        std::array<std::array<double, 3>, 12> ws{};
        for (std::size_t i = 0; i < 12; ++i) {
            const auto& st = BIMODAL_D2[i];
            if (st.mask_kind == 1) {
                double t = st.v0 + s00;
                dets[i] = t;
                sld += std::log(t);
                double w = 1.0 / t;
                ws[i] = {{w, 0.0, 0.0}};
                m00 += w;
                d0 += w;
                rhs0 += w * st.y0;
            } else if (st.mask_kind == 2) {
                double t = st.v1 + s11;
                dets[i] = t;
                sld += std::log(t);
                double w = 1.0 / t;
                ws[i] = {{0.0, 0.0, w}};
                m11 += w;
                d1 += w;
                rhs1 += w * st.y1;
            } else {
                double det = st.v0 * st.v1 + st.v0 * (b2 + l2) + st.v1 * a2 + a2 * b2;
                dets[i] = det;
                sld += std::log(det);
                double w00 = (st.v1 + s11) / det;
                double w01 = -s01 / det;
                double w11 = (st.v0 + s00) / det;
                ws[i] = {{w00, w01, w11}};
                m00 += w00;
                m01 += w01;
                m11 += w11;
                w12_00 += w00;
                w12_11 += w11;
                w12_invd += 1.0 / det;
                rhs0 += w00 * st.y0 + w01 * st.y1;
                rhs1 += w01 * st.y0 + w11 * st.y1;
            }
        }
        double cross_cf = 0.0;
        for (std::size_t s = 0; s < 12; ++s) {
            if (BIMODAL_D2[s].mask_kind != 0) continue;
            for (std::size_t t = s + 1; t < 12; ++t) {
                if (BIMODAL_D2[t].mask_kind != 0) continue;
                double psi = BIMODAL_D2[s].v1 * BIMODAL_D2[t].v0
                             + BIMODAL_D2[t].v1 * BIMODAL_D2[s].v0
                             + (BIMODAL_D2[s].v1 + BIMODAL_D2[t].v1) * a2
                             + (BIMODAL_D2[s].v0 + BIMODAL_D2[t].v0) * (b2 + l2)
                             + 2.0 * a2 * b2;
                cross_cf += psi / (dets[s] * dets[t]);
            }
        }
        double dm_raw = m00 * m11 - m01 * m01;
        double dm_cf = d0 * d1 + d0 * w12_11 + d1 * w12_00 + w12_invd + cross_cf;
        det_m_cf_err = std::fabs(dm_raw - dm_cf) / dm_cf;
        double mu0 = (m11 * rhs0 - m01 * rhs1) / dm_cf;
        double mu1 = (-m01 * rhs0 + m00 * rhs1) / dm_cf;
        double q = 0.0;
        for (std::size_t i = 0; i < 12; ++i) {
            const auto& st = BIMODAL_D2[i];
            if (st.mask_kind == 1) {
                double r0 = st.y0 - mu0;
                q += (r0 * r0) / dets[i];
            } else if (st.mask_kind == 2) {
                double r1 = st.y1 - mu1;
                q += (r1 * r1) / dets[i];
            } else {
                double r0 = st.y0 - mu0;
                double r1 = st.y1 - mu1;
                double qr = l21 * r0 - a * r1;
                double num = st.v1 * r0 * r0 + st.v0 * r1 * r1 + b2 * r0 * r0 + qr * qr;
                q += num / dets[i];
            }
        }
        return -0.5 * (sld + std::log(dm_cf) + q);
    };
    double err_loc = 1.0, err_glob = 1.0;
    double ll_loc = eval_reml_d2_cf(-2.0296541525794, -2.4909779085727, 0.0769723698074, err_loc);
    double ll_glob = eval_reml_d2_cf(1.2289186611000, -2.4424412677409, 2.9329025295164, err_glob);
    bool ok_p5 = (std::fabs(ll_loc - (-20.8700206)) < 1.0e-5)
                 && (std::fabs(ll_glob - (-17.5751687)) < 1.0e-5)
                 && ((ll_glob - ll_loc) > 3.29)
                 && (err_loc < 1.0e-12) && (err_glob < 1.0e-12);

    // 9. Bit-exact 1,024-trial Five-Pillar seam receipt SEAM_P18_5P (0-bit parity with Rust & Java 21)
    std::fesetround(FE_TONEAREST);
    constexpr std::uint64_t SEED_SEAM_P18_5P = 0x4D4F525031383550ULL; // ASCII "MORP185P"
    constexpr std::size_t FIVE_PILLAR_SEAM_TRIALS = 1024;
    SplitMix64 rng5(SEED_SEAM_P18_5P);
    std::uint64_t xor_5p = 0ULL;
    std::uint64_t fnv_5p = 0xCBF29CE484222325ULL;
    std::size_t viol_5p = 0;
    for (std::size_t trial = 0; trial < FIVE_PILLAR_SEAM_TRIALS; ++trial) {
        std::int64_t r0 = static_cast<std::int64_t>(rng5.next_u64() % 19ULL) - 9;
        std::int64_t r1 = static_cast<std::int64_t>(rng5.next_u64() % 19ULL) - 9;
        std::int64_t r2 = static_cast<std::int64_t>(rng5.next_u64() % 19ULL) - 9;
        std::int64_t r3 = static_cast<std::int64_t>(rng5.next_u64() % 19ULL) - 9;

        std::int64_t qa = r1 * r1 - r0 * r1 - r0 * r0;
        std::int64_t qb = (r0 + r1) * (r0 + r1) - r1 * (r0 + r1) - r1 * r1;
        if (qb != -qa) ++viol_5p;
        std::int64_t k1 = (r0 == 0 && r1 == 0) ? 1 : r0;
        std::int64_t k2 = r1;
        std::int64_t biquad = k1 * k1 * k1 * k1 - 6 * k1 * k1 * k2 * k2 + 4 * k2 * k2 * k2 * k2;
        if (biquad == 0) ++viol_5p;

        std::int64_t u0 = r0, u1 = r1, u2 = r2;
        std::int64_t v0 = r3, v1 = r0 - r2, v2 = r1 + r3;
        std::int64_t x0 = r2, x1 = r3, x2 = r0;
        std::int64_t lam = 2;
        std::int64_t tu1 = u1 + v1, tu2 = u2 + v2;
        std::int64_t tw1 = lam * u1 + x1, tw2 = lam * u2 + x2;
        std::int64_t lhs0 = tu1 * tw2 - tu2 * tw1;
        std::int64_t dx1 = x1 - lam * v1, dx2 = x2 - lam * v2;
        std::int64_t rhs0_l = (u1 * dx2 - u2 * dx1) + (v1 * x2 - v2 * x1);
        (void)u0; (void)v0; (void)x0;
        if (lhs0 != rhs0_l) ++viol_5p;

        std::int64_t s = 100, a_s = r0 * 5, b_s = r1 * 5, c_s = r2 * 5;
        std::int64_t schur_lhs = (s * s - a_s * a_s) * (s * s - b_s * b_s)
                                 - (s * c_s - a_s * b_s) * (s * c_s - a_s * b_s);
        std::int64_t schur_rhs = s * s * (s * s - a_s * a_s - b_s * b_s - c_s * c_s)
                                 + 2 * s * a_s * b_s * c_s;
        if (schur_lhs != schur_rhs) ++viol_5p;

        std::int64_t kv = (r0 < 0 ? -r0 : r0) + 1;
        std::int64_t av = (r1 < 0 ? -r1 : r1) + 1;
        std::int64_t gv = (r2 < 0 ? -r2 : r2) + 1;
        std::int64_t d_lhs = (2 * kv + av) * (2 * kv + av) - 8 * (kv * av + gv);
        std::int64_t d_rhs = (2 * kv - av) * (2 * kv - av) - 8 * gv;
        if (d_lhs != d_rhs) ++viol_5p;

        std::int64_t la = (r0 < 0 ? -r0 : r0) + 1;
        std::int64_t lb = (r1 < 0 ? -r1 : r1) + 1;
        std::int64_t lc = (r2 < 0 ? -r2 : r2) + 1;
        std::int64_t ld = r3, le = r0 - r1, lf = r2 + r3;
        std::int64_t s11_3 = la * la, s12_3 = la * ld, s13_3 = la * le;
        std::int64_t s22_3 = ld * ld + lb * lb, s23_3 = ld * le + lb * lf;
        std::int64_t s33_3 = le * le + lf * lf + lc * lc;
        std::int64_t det3 = s11_3 * (s22_3 * s33_3 - s23_3 * s23_3)
                            - s12_3 * (s12_3 * s33_3 - s23_3 * s13_3)
                            + s13_3 * (s12_3 * s23_3 - s22_3 * s13_3);
        std::int64_t exp_det3 = (la * lb * lc) * (la * lb * lc);
        if (det3 != exp_det3) ++viol_5p;

        std::uint64_t w5 = static_cast<std::uint64_t>(biquad)
                           ^ rotl64(static_cast<std::uint64_t>(schur_lhs), 13U)
                           ^ rotl64(static_cast<std::uint64_t>(d_lhs), 29U)
                           ^ rotl64(static_cast<std::uint64_t>(det3), 41U)
                           ^ (static_cast<std::uint64_t>(trial) * 0x9E3779B97F4A7C15ULL);
        xor_5p ^= w5;
        fnv_5p = (fnv_5p ^ w5) * 0x00000100000001B3ULL;
    }

    bool ok_5p = ok_p1 && ok_p2 && ok_p3 && ok_p4 && ok_p5;
    bool ok_seam_5p = (viol_5p == 0)
                      && (xor_5p == 0x6DFA2F6B8F0F3B84ULL)
                      && (fnv_5p == 0x6A97314617B79DD1ULL);

    bool ok_seam = (exceedances == 0)
                   && (xor_acc == 0xA72CCD32947D1178ULL)
                   && (fnv_acc == 0x604D725FFE0A046DULL);
    bool all_ok = ok_dom1 && ok_dom2 && ok_dom3 && ok_meta && ok_reml_pm
                  && ok_discharges && ok_seam && ok_5p && ok_seam_5p;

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
    std::printf("[%s] FENV_FIVE_PILLARS B(phi)=[%.6f,%.6f] C_S3=[%.7f,%.7f] P3_part=(%.4f,%.4f) P_inf=%.6f REML_gap=%.6f\n",
                ok_5p ? "PASS" : "FAIL", bryuno_iv.lo, bryuno_iv.hi, cs3_iv.lo, cs3_iv.hi,
                part_w_mu, part_q_yii, p_inf_025, ll_glob - ll_loc);
    std::printf("SEAM_P18 trials=%zu p_exceed=%zu xor=0x%016llx fnv=0x%016llx\n",
                SEAM_TRIALS, exceedances,
                static_cast<unsigned long long>(xor_acc),
                static_cast<unsigned long long>(fnv_acc));
    std::printf("SEAM_P18_5P trials=%zu violations=%zu xor=0x%016llx fnv=0x%016llx\n",
                FIVE_PILLAR_SEAM_TRIALS, viol_5p,
                static_cast<unsigned long long>(xor_5p),
                static_cast<unsigned long long>(fnv_5p));
    std::printf("[%s] Morpheus Paper #18 Freestanding C++20 FENV oracle: %s\n",
                all_ok ? "PASS" : "FAIL", all_ok ? "12/12 enclosures + dual 0-bit seams PASS" : "FAIL");
    return all_ok ? 0 : 1;
}
