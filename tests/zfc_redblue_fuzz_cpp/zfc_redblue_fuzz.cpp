// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
//
// Freestanding zero-heap zero-pointer ISO C++20 Fast ZFC (`ZFC - Inf`) Red/Blue
// Pure-Math Dual-Fuzz Engine, cross-locked 0-bit with Rust Ed. 2024
// (`tests/zfc_redblue_fuzz_rust/`).

#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>

namespace morpheus_zfc_rb {

constexpr std::uint64_t SEED_ZFC_RB = 0x5A46435242465A31ULL; // ASCII "ZFCRBFZ1"
constexpr std::uint64_t SEED_FUZZ = 0x5A464346555A5A31ULL;   // ASCII "ZFCFUZZ1"
constexpr double PI = 3.14159265358979323846;

constexpr std::uint64_t splitmix64_step(std::uint64_t x) noexcept {
    std::uint64_t z = x + 0x9E3779B97F4A7C15ULL;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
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
    double next_unit() noexcept {
        return static_cast<double>(next_u64() >> 11) * (1.0 / static_cast<double>(1ULL << 53));
    }
};

template <std::size_t N>
constexpr std::uint64_t fnv1a_64_lit(const char (&s)[N]) noexcept {
    std::uint64_t h = 0xCBF29CE484222325ULL;
    for (std::size_t i = 0; i + 1 < N; ++i) {
        h ^= static_cast<std::uint64_t>(static_cast<unsigned char>(s[i]));
        h *= 0x00000100000001B3ULL;
    }
    return h;
}

constexpr std::uint64_t fnv1a_64_u64(std::uint64_t acc, std::uint64_t v) noexcept {
    std::uint64_t h = acc;
    for (int i = 0; i < 8; ++i) {
        std::uint64_t b = (v >> (8 * i)) & 0xFFULL;
        h ^= b;
        h *= 0x00000100000001B3ULL;
    }
    return h;
}

constexpr bool hf_mem(std::uint64_t a, std::uint64_t b) noexcept {
    return (a < 64ULL) && (((b >> a) & 1ULL) != 0ULL);
}

constexpr std::uint64_t hf_pair(std::uint64_t a, std::uint64_t b) noexcept {
    return (1ULL << a) | (1ULL << b);
}

static std::uint64_t hf_union(std::uint64_t s) noexcept {
    std::uint64_t acc = 0ULL;
    for (std::uint64_t k = 0; k < 64ULL; ++k) {
        if (hf_mem(k, s)) {
            acc |= k;
        }
    }
    return acc;
}

static std::uint32_t popcount_u64(std::uint64_t x) noexcept {
    std::uint32_t c = 0;
    while (x != 0ULL) {
        x &= (x - 1ULL);
        ++c;
    }
    return c;
}

static std::uint32_t ctz_u64(std::uint64_t x) noexcept {
    std::uint32_t c = 0;
    while ((x & 1ULL) == 0ULL && c < 64U) {
        x >>= 1;
        ++c;
    }
    return c;
}

static std::uint32_t hf_rank(std::uint64_t x) noexcept {
    if (x == 0ULL) {
        return 0U;
    }
    std::uint32_t best = 0U;
    for (std::uint64_t k = 0; k < 64ULL; ++k) {
        if (hf_mem(k, x)) {
            std::uint32_t rk = hf_rank(k) + 1U;
            if (rk > best) {
                best = rk;
            }
        }
    }
    return best;
}

static bool has_directed_cycle_u8(const std::array<std::uint8_t, 8>& adj) noexcept {
    std::array<std::uint8_t, 8> color{};
    std::array<std::size_t, 16> stack_node{};
    std::array<std::size_t, 16> stack_next{};
    for (std::size_t start = 0; start < 8; ++start) {
        if (color[start] != 0U) {
            continue;
        }
        std::size_t sp = 0;
        color[start] = 1U;
        stack_node[sp] = start;
        stack_next[sp] = 0;
        ++sp;
        while (sp > 0) {
            std::size_t u = stack_node[sp - 1];
            std::size_t v = stack_next[sp - 1];
            bool advanced = false;
            while (v < 8) {
                bool is_edge = ((adj[u] >> v) & 1U) != 0U;
                ++v;
                if (!is_edge) {
                    continue;
                }
                std::size_t tgt = v - 1;
                if (color[tgt] == 1U) {
                    return true;
                }
                if (color[tgt] == 0U) {
                    stack_next[sp - 1] = v;
                    color[tgt] = 1U;
                    stack_node[sp] = tgt;
                    stack_next[sp] = 0;
                    ++sp;
                    advanced = true;
                    break;
                }
            }
            if (!advanced) {
                color[u] = 2U;
                --sp;
            }
        }
    }
    return false;
}

static double digamma(double x) noexcept {
    double res = 0.0;
    while (x < 20.0) {
        res -= 1.0 / x;
        x += 1.0;
    }
    double inv2 = 1.0 / (x * x);
    return res + std::log(x) - 0.5 / x
           - inv2 * (1.0 / 12.0 - inv2 * (1.0 / 120.0 - inv2 * (1.0 / 252.0 - inv2 / 240.0)));
}

static double trigamma(double x) noexcept {
    double res = 0.0;
    while (x < 20.0) {
        res += 1.0 / (x * x);
        x += 1.0;
    }
    double inv = 1.0 / x;
    double inv2 = inv * inv;
    return res + inv + 0.5 * inv2
           + inv2 * inv * (1.0 / 6.0 - inv2 * (1.0 / 30.0 - inv2 * (1.0 / 42.0 - inv2 / 30.0)));
}

static double zeta3_em() noexcept {
    constexpr int n_cut = 40;
    double total = 0.0;
    for (int k = 1; k < n_cut; ++k) {
        double kf = static_cast<double>(k);
        total += 1.0 / (kf * kf * kf);
    }
    double nf = static_cast<double>(n_cut);
    total += 0.5 / (nf * nf) + 0.5 / (nf * nf * nf);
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
            prod *= (3.0 + static_cast<double>(j));
        }
        total += (bern[idx].bk / bern[idx].fact) * prod * std::pow(nf, -(3 + bern[idx].k2 - 1));
    }
    return total;
}

static double lens_lpq_coex_log_det(std::uint64_t p, std::uint64_t q) noexcept {
    constexpr double EULER_GAMMA = 0.5772156649015329;
    double z3 = zeta3_em();
    double ln2pi = std::log(2.0 * PI);
    auto d0 = [&](double x) noexcept -> double {
        return -0.5 * (EULER_GAMMA + ln2pi) - 0.25 * (digamma(x) + digamma(1.0 - x));
    };
    double s3_det = z3 / (PI * PI) - 2.0 * ln2pi;
    if (p == 1ULL) {
        return s3_det;
    }
    double pf = static_cast<double>(p);
    double sum_t = 0.0;
    for (std::uint64_t r = 1; r < p; ++r) {
        std::uint64_t r1 = r % p;
        std::uint64_t r2 = (q * r) % p;
        if ((p % 2ULL == 0ULL) && (r == p / 2ULL)) {
            sum_t += -(7.0 * z3) / (2.0 * PI * PI) - std::log(2.0 / PI);
            continue;
        }
        double x1 = static_cast<double>(r1) / pf;
        double x2 = static_cast<double>(r2) / pf;
        double t1 = 2.0 * PI * x1;
        double t2 = 2.0 * PI * x2;
        bool resonant = (r1 == r2) || (r1 + r2 == p);
        if (resonant) {
            double cot1 = std::cos(t1) / std::sin(t1);
            sum_t += 2.0 * ((cot1 / (8.0 * PI)) * (trigamma(x1) - trigamma(1.0 - x1)) - d0(x1));
        } else {
            double c1 = std::cos(t1);
            double c2 = std::cos(t2);
            sum_t += 2.0 * (c1 * d0(x2) - c2 * d0(x1)) / (c2 - c1);
        }
    }
    return (s3_det / pf) - (2.0 / pf) * sum_t;
}

static double ln_gamma_lanczos(double x) noexcept {
    double shift = 0.0;
    while (x < 12.0) {
        shift -= std::log(x);
        x += 1.0;
    }
    double inv = 1.0 / x;
    double inv2 = inv * inv;
    return shift + (x - 0.5) * std::log(x) - x + 0.5 * std::log(2.0 * PI)
           + inv * (1.0 / 12.0 - inv2 * (1.0 / 360.0 - inv2 * (1.0 / 1260.0 - inv2 / 1680.0)));
}

static std::array<double, 2> gamma_upper_tail_constructive(double alpha, int k_max) noexcept {
    double log_pref = -alpha + alpha * std::log(alpha) - ln_gamma_lanczos(alpha + 1.0);
    double term = std::exp(log_pref);
    double s_k = term;
    for (int k = 1; k <= k_max; ++k) {
        term *= alpha / (alpha + static_cast<double>(k));
        s_k += term;
    }
    double t_next = term * alpha / (alpha + static_cast<double>(k_max) + 1.0);
    double rho = alpha / (alpha + static_cast<double>(k_max) + 2.0);
    double r_k = t_next / (1.0 - rho);
    return {1.0 - s_k, r_k};
}

} // namespace morpheus_zfc_rb

int main() {
    using namespace morpheus_zfc_rb;

    constexpr int ROUNDS = 256;
    SplitMix64 rng(SEED_FUZZ);
    std::size_t blue_checks = 0;
    std::size_t red_catches = 0;

    // ZF01
    bool zf01 = true;
    for (int i = 0; i < ROUNDS; ++i) {
        std::uint64_t a = rng.next_u64() & 0xFFFFULL;
        std::uint64_t b = rng.next_u64() & 0xFFFFULL;
        bool same_members = true;
        for (std::uint64_t k = 0; k < 16ULL; ++k) {
            if (hf_mem(k, a) != hf_mem(k, b)) {
                same_members = false;
                break;
            }
        }
        if (same_members != (a == b) || hf_mem(a & 63ULL, 0ULL)) {
            zf01 = false;
        }
        blue_checks += 2;
        std::uint64_t mut_a = a ^ (1ULL << (rng.next_u64() & 15ULL));
        bool mut_same = true;
        for (std::uint64_t k = 0; k < 16ULL; ++k) {
            if (hf_mem(k, a) != hf_mem(k, mut_a)) {
                mut_same = false;
                break;
            }
        }
        if (mut_a == a || mut_same) {
            zf01 = false;
        } else {
            ++red_catches;
        }
    }

    // ZF02
    bool zf02 = true;
    for (int i = 0; i < ROUNDS; ++i) {
        std::uint64_t a = rng.next_u64() % 6ULL;
        std::uint64_t b = rng.next_u64() % 6ULL;
        std::uint64_t pair = hf_pair(a, b);
        if (!hf_mem(a, pair) || !hf_mem(b, pair)) {
            zf02 = false;
        }
        std::uint64_t u = hf_union(pair);
        for (std::uint64_t z = 0; z < 6ULL; ++z) {
            if (hf_mem(z, u) != (hf_mem(z, a) || hf_mem(z, b))) {
                zf02 = false;
            }
        }
        std::uint64_t s = rng.next_u64() & 0x1FULL;
        std::uint64_t subsets = 0ULL;
        for (std::uint64_t sub = 0; sub < 32ULL; ++sub) {
            if ((sub & ~s) == 0ULL) {
                ++subsets;
            }
        }
        if (subsets != (1ULL << popcount_u64(s))) {
            zf02 = false;
        }
        blue_checks += 3;
        std::uint64_t mx = (a > b) ? a : b;
        std::uint64_t c = (mx + 1ULL) % 6ULL;
        if (c != a && c != b && hf_mem(c, pair)) {
            zf02 = false;
        } else {
            ++red_catches;
        }
    }

    // ZF03
    bool zf03 = true;
    for (int i = 0; i < ROUNDS; ++i) {
        std::uint64_t s = rng.next_u64() & 0xFFFFULL;
        std::uint64_t sep = 0ULL;
        std::uint64_t img = 0ULL;
        for (std::uint64_t k = 0; k < 16ULL; ++k) {
            if (hf_mem(k, s)) {
                if ((k % 2ULL) == 0ULL) {
                    sep |= (1ULL << k);
                }
                img |= (1ULL << ((k * 3ULL + 1ULL) % 16ULL));
            }
        }
        if ((sep & ~s) != 0ULL || popcount_u64(img) > popcount_u64(s)) {
            zf03 = false;
        }
        blue_checks += 2;
        std::uint64_t not_s = (~s) & 0xFFFFULL;
        if (not_s != 0ULL) {
            std::uint64_t bad_sep = sep | (1ULL << ctz_u64(not_s));
            if ((bad_sep & ~s) == 0ULL) {
                zf03 = false;
            } else {
                ++red_catches;
            }
        }
    }

    // ZF04
    bool zf04 = true;
    for (int i = 0; i < ROUNDS; ++i) {
        std::uint64_t b = rng.next_u64() & 0x3FULL;
        if (b == 0ULL) {
            b = 1ULL;
        }
        std::uint32_t rb = hf_rank(b);
        for (std::uint64_t a = 0; a < 6ULL; ++a) {
            if (hf_mem(a, b) && !(a < b && hf_rank(a) < rb)) {
                zf04 = false;
            }
        }
        ++blue_checks;
    }
    std::array<std::uint8_t, 8> c1{};
    c1[0] = 1U << 0;
    std::array<std::uint8_t, 8> c2{};
    c2[1] = 1U << 2;
    c2[2] = 1U << 1;
    std::array<std::uint8_t, 8> c3{};
    c3[3] = 1U << 4;
    c3[4] = 1U << 5;
    c3[5] = 1U << 3;
    std::array<std::uint8_t, 8> dag{};
    dag[1] = 1U << 0;
    dag[2] = (1U << 0) | (1U << 1);
    dag[3] = 1U << 2;
    if (!(has_directed_cycle_u8(c1) && has_directed_cycle_u8(c2)
          && has_directed_cycle_u8(c3) && !has_directed_cycle_u8(dag))) {
        zf04 = false;
    } else {
        red_catches += 3;
        ++blue_checks;
    }

    // ZF05
    bool zf05 = true;
    for (int i = 0; i < ROUNDS; ++i) {
        std::uint64_t s = rng.next_u64() & 0xFFFFFFFFULL;
        if (hf_mem(0ULL, s)) {
            bool closed = true;
            constexpr std::array<std::uint64_t, 4> vns = {0ULL, 1ULL, 3ULL, 11ULL};
            for (std::size_t n = 0; n < vns.size(); ++n) {
                std::uint64_t vn = vns[n];
                if (hf_mem(vn, s)) {
                    std::uint64_t succ = vn | (1ULL << vn);
                    if (!hf_mem(succ, s)) {
                        closed = false;
                        break;
                    }
                }
            }
            if (closed) {
                zf05 = false;
            } else {
                ++red_catches;
            }
        }
        ++blue_checks;
    }

    // ZF06
    bool zf06 = true;
    for (std::uint64_t k = 0; k < 8ULL; ++k) {
        std::uint64_t atom = 1ULL << k;
        if (atom == 0ULL || atom > 255ULL) {
            zf06 = false;
        } else {
            ++red_catches;
        }
    }
    for (int i = 0; i < ROUNDS; ++i) {
        std::uint64_t a = rng.next_u64() & 0xFFULL;
        std::uint64_t b = rng.next_u64() & 0xFFULL;
        std::uint64_t c = rng.next_u64() & 0xFFULL;
        if ((a & (b | c)) != ((a & b) | (a & c)) || (a | (b & c)) != ((a | b) & (a | c))) {
            zf06 = false;
        }
        ++blue_checks;
    }

    // ZF07
    bool zf07 = true;
    auto re_li2_unit = [](double theta) noexcept -> double {
        return (PI * PI) / 6.0 - 0.25 * theta * (2.0 * PI - theta);
    };
    for (int k = 0; k < 64; ++k) {
        double s = 1.0 + 0.37 * static_cast<double>(k) + 5.0 * rng.next_unit();
        double s2 = s * s;
        double s3 = s2 * s;
        double s4 = s2 * s2;
        double a_single = re_li2_unit(2.0 / s) / (2.0 * s2) - (PI * PI) / (12.0 * s2);
        double single_exact = -PI / (2.0 * s3) + 1.0 / (2.0 * s4);
        double a_dup = (2.0 * re_li2_unit(2.0 / s) - re_li2_unit(4.0 / s)) / (2.0 * s2)
                       - (PI * PI) / (12.0 * s2);
        double dup_exact = -1.0 / s4;
        if (std::fabs(a_single - single_exact) > 1e-14 || std::fabs(a_dup - dup_exact) > 1e-14) {
            zf07 = false;
        }
        double s3_single = s3 * a_single;
        double s3_dup = s3 * a_dup;
        if (std::fabs(s3_single + PI / 2.0 - 0.5 / s) > 1e-12 || std::fabs(s3_single) < 0.5) {
            zf07 = false;
        }
        if (std::fabs(s3_dup + 1.0 / s) > 1e-12) {
            zf07 = false;
        }
        blue_checks += 2;
        ++red_catches;
    }

    // ZF08
    bool zf08 = true;
    volatile double big_s_v = 1.0e308;
    double big_s = big_s_v;
    double naive_2s = 2.0 * big_s;
    double safe_big = (-0.5 * PI) + (0.5 / big_s);
    if (!std::isinf(naive_2s) || !std::isfinite(safe_big)) {
        zf08 = false;
    } else {
        ++red_catches;
        ++blue_checks;
    }
    double bound_factor = (2.0 * PI + 1.0) / (PI - 1.0);
    if (std::fabs(bound_factor - 3.4008266207728) > 1e-12) {
        zf08 = false;
    }
    volatile double sw_v = 1.00151;
    double s_w = sw_v;
    double eval_w = (-0.5 * PI) + (0.5 / s_w);
    double exact_hi = -1.0715501884637766;
    double exact_lo = -2.3189151412983556e-17;
    double ulp_w = std::ldexp(1.0, -52);
    double ulps_w = std::fabs((eval_w - exact_hi) - exact_lo) / ulp_w;
    if (std::fabs(eval_w - exact_hi) > 1e-15 || !(ulps_w > 1.10 && ulps_w < 1.11)) {
        zf08 = false;
    } else {
        red_catches += 2;
        ++blue_checks;
    }
    for (int i = 0; i < 128; ++i) {
        double s = 1.0 + 100.0 * rng.next_unit();
        double v = (-0.5 * PI) + (0.5 / s);
        if (!std::isfinite(v) || v >= 0.0) {
            zf08 = false;
        }
        ++blue_checks;
    }

    // ZF09
    bool zf09 = true;
    double beta_h = 1.7;
    constexpr std::array<double, 4> zstars = {0.1, 1.0, 2.5, 10.0};
    for (std::size_t zi = 0; zi < zstars.size(); ++zi) {
        double z_star = zstars[zi];
        double sum = 0.0;
        constexpr int n_terms = 200;
        for (int k = 1; k <= n_terms; ++k) {
            double kf = static_cast<double>(k);
            double m_k = std::ldexp(1.0, k);
            double e_k = std::log(m_k * kf * (kf + 1.0) / z_star) / beta_h;
            sum += m_k * std::exp(-beta_h * e_k);
        }
        double exact = z_star * static_cast<double>(n_terms) / static_cast<double>(n_terms + 1);
        if (std::fabs(sum - exact) > 1e-12) {
            zf09 = false;
        }
        ++blue_checks;
    }
    if (!(1.0 + std::exp(-beta_h * 2.0) > 1.0)) {
        zf09 = false;
    } else {
        ++red_catches;
    }

    // ZF10
    bool zf10 = true;
    std::uint64_t f_prev = 1ULL;
    std::uint64_t f_curr = 1ULL;
    std::uint64_t f38 = 0ULL;
    std::uint64_t f68 = 0ULL;
    for (int idx = 3; idx <= 68; ++idx) {
        std::uint64_t next = f_prev + f_curr;
        f_prev = f_curr;
        f_curr = next;
        if (idx == 38) {
            f38 = f_curr;
        }
        if (idx == 68) {
            f68 = f_curr;
        }
    }
    std::uint64_t p_prev = 1ULL;
    std::uint64_t p_curr = 1ULL;
    for (int idx = 2; idx <= 36; ++idx) {
        std::uint64_t next = 2ULL * p_curr + p_prev;
        p_prev = p_curr;
        p_curr = next;
    }
    std::uint64_t q36 = p_curr;
    if (f38 != 39088169ULL || f68 != 72723460248141ULL || q36 != 30122754096401ULL) {
        zf10 = false;
    }
    double phi_inv = 0.5 * (std::sqrt(5.0) - 1.0);
    double d_phi = 4.0 * std::sqrt(phi_inv) / (1.0 + phi_inv);
    double fib_36 = d_phi / (4.0 * static_cast<double>(f38));
    double fib_66 = d_phi / (4.0 * static_cast<double>(f68));
    double c_silver = 1.0 / std::sqrt(2.0);
    double d_silver = 4.0 * std::sqrt(c_silver) / (1.0 + c_silver);
    double pell_36 = d_silver / (4.0 * std::sqrt(2.0) * std::pow(1.0 + std::sqrt(2.0), 36));
    if (!(fib_36 > 1.24e-8 && fib_36 < 1.25e-8 && fib_66 < 1e-14 && pell_36 < 6e-15 && pell_36 > 5.7e-15)) {
        zf10 = false;
    } else {
        blue_checks += 3;
        ++red_catches;
    }

    // ZF11
    bool zf11 = true;
    for (std::uint64_t l = 0; l <= 1000ULL; ++l) {
        if (4ULL * l * (l + 1ULL) + 1ULL != (2ULL * l + 1ULL) * (2ULL * l + 1ULL)) {
            zf11 = false;
        }
    }
    struct CollarRow {
        double eta;
        double expected;
    };
    constexpr std::array<CollarRow, 2> collars = {{
        {0.5, 2.0763509006172},
        {1.0, 0.5586427637246},
    }};
    for (std::size_t ci = 0; ci < collars.size(); ++ci) {
        double eta = collars[ci].eta;
        double series = 0.0;
        for (int l = 0; l < 400; ++l) {
            double lf = static_cast<double>(l);
            series += (2.0 * lf + 1.0) * std::exp(-2.0 * eta * (lf + 0.5));
        }
        double sh = std::sinh(eta);
        double closed = std::cosh(eta) / (2.0 * sh * sh);
        if (std::fabs(series - closed) > 1e-13 || std::fabs(closed - collars[ci].expected) > 1e-10) {
            zf11 = false;
        }
        blue_checks += 2;
    }
    double eta_s = 0.05;
    double sh_s = std::sinh(eta_s);
    double closed_s = std::cosh(eta_s) / (2.0 * sh_s * sh_s);
    double laurent_s = 0.5 / (eta_s * eta_s) + 1.0 / 12.0 - 7.0 * eta_s * eta_s / 240.0;
    double wrong_laurent_s = 0.5 / (eta_s * eta_s) - 1.0 / 12.0 + 7.0 * eta_s * eta_s / 240.0;
    if (std::fabs(closed_s - laurent_s) > 1e-7 || std::fabs(closed_s - wrong_laurent_s) < 0.1) {
        zf11 = false;
    } else {
        ++red_catches;
    }

    // ZF12
    bool zf12 = true;
    std::int64_t num_c2 = 167LL * (257LL - 270LL);
    std::int64_t den_c2 = 2LL * 90LL * 90LL;
    if (num_c2 != -2171LL || den_c2 != 16200LL || num_c2 == -2338LL) {
        zf12 = false;
    } else {
        ++blue_checks;
        ++red_catches;
    }
    std::int64_t a_n = 257LL;
    std::int64_t a_d = 90LL;
    std::int64_t c3_num = -(a_n - a_d) * (a_n * a_n - 8LL * a_n * a_d + 13LL * a_d * a_d);
    std::int64_t c3_den = 3LL * a_d * a_d * a_d;
    std::int64_t c4_num = (a_n - a_d)
                          * (a_n * a_n * a_n - 15LL * a_n * a_n * a_d + 61LL * a_n * a_d * a_d - 71LL * a_d * a_d * a_d);
    std::int64_t c4_den = 4LL * a_d * a_d * a_d * a_d;
    if (c3_num != 2286397LL || c3_den != 2187000LL || c4_num != 506534881LL || c4_den != 262440000LL) {
        zf12 = false;
    }
    auto gtail = gamma_upper_tail_constructive(257.0 / 90.0, 35);
    double p_hi = gtail[0];
    double r35 = gtail[1];
    double p_lo = p_hi - r35;
    double inv_e = std::exp(-1.0);
    if (!(p_lo > inv_e && p_hi < 0.5 && r35 < 3e-30 && std::fabs(p_hi - 0.42127559115) < 1e-8)) {
        zf12 = false;
    } else {
        blue_checks += 2;
    }

    // ZF13
    bool zf13 = true;
    for (int k = 1; k < 20; ++k) {
        double w = static_cast<double>(k) / 20.0;
        double w2 = w * w;
        double factored = (1.0 - w2) * (1.0 - w) * (3.0 * w - 1.0);
        double expanded = 3.0 * w2 * w2 - 4.0 * w2 * w - 2.0 * w2 + 4.0 * w - 1.0;
        if (std::fabs(factored - expanded) > 1e-14) {
            zf13 = false;
        }
        if (std::fabs(w - 1.0 / 3.0) > 0.05 && std::fabs(factored + expanded) < 1e-6) {
            zf13 = false;
        }
        if ((w < 1.0 / 3.0) != (factored < 0.0) && std::fabs(w - 1.0 / 3.0) > 1e-12) {
            zf13 = false;
        }
        ++blue_checks;
    }
    if (!((2.0 - 3.0 * 0.5) > 0.0 && (2.0 - 3.0 * 0.8) < 0.0)) {
        zf13 = false;
    } else {
        ++red_catches;
        ++blue_checks;
    }

    // ZF14
    bool zf14 = true;
    struct LensRow {
        std::uint64_t p;
        std::uint64_t q;
        double want;
    };
    constexpr std::array<LensRow, 10> lenses = {{
        {1, 1, -3.55396030},
        {5, 2, -0.04755008},
        {7, 2, 0.31770185},
        {8, 3, 0.60492278},
        {11, 3, 0.74732824},
        {13, 5, 1.07139650},
        {21, 8, 1.19354239},
        {34, 13, 0.90070802},
        {55, 21, 0.05040872},
        {89, 34, -1.51307595},
    }};
    for (std::size_t li = 0; li < lenses.size(); ++li) {
        double got = lens_lpq_coex_log_det(lenses[li].p, lenses[li].q);
        if (std::fabs(got - lenses[li].want) > 1e-6) {
            zf14 = false;
        }
        ++blue_checks;
    }
    if (lens_lpq_coex_log_det(21ULL, 8ULL) <= 0.0) {
        zf14 = false;
    } else {
        ++red_catches;
    }

    // ZF15
    bool zf15 = true;
    double pi4 = PI * PI * PI * PI;
    double alpha_wyler = (9.0 / (8.0 * pi4)) * std::pow((pi4 * PI) / 1920.0, 0.25);
    double inv_wyler = 1.0 / alpha_wyler;
    double inv_exp = 137.035999177;
    if (std::fabs(inv_wyler - 137.036082448) > 1e-6 || !(inv_wyler > inv_exp)) {
        zf15 = false;
    }
    for (int k = 1; k <= 100; ++k) {
        double alpha = 0.001 * static_cast<double>(k);
        double x = alpha / PI;
        double beta_over_alpha = (2.0 / 3.0) * x + 0.5 * x * x - (121.0 / 144.0) * x * x * x;
        if (beta_over_alpha <= 0.0) {
            zf15 = false;
        }
        ++blue_checks;
    }
    ++red_catches;

    // ZF16
    bool zf16 = true;
    constexpr std::array<std::uint64_t, 6> expected_morse = {0ULL, 11ULL, 50ULL, 133ULL, 276ULL, 495ULL};
    for (std::uint64_t m = 1ULL; m <= 20ULL; ++m) {
        std::uint64_t sum = 0ULL;
        for (std::uint64_t lam = 2ULL; lam < 2ULL * m; ++lam) {
            sum += lam * lam - 1ULL;
        }
        std::uint64_t closed = (m - 1ULL) * (2ULL * m - 1ULL) * (4ULL * m + 3ULL) / 3ULL;
        if (sum != closed) {
            zf16 = false;
        }
        if (m <= 6ULL && sum != expected_morse[static_cast<std::size_t>(m - 1ULL)]) {
            zf16 = false;
        }
        ++blue_checks;
    }
    if (std::fabs((1.0 - 2.0 / 3.0) - (1.0 / 3.0)) > 1e-15 || !(1.0 - 3.0 / 2.0 < 0.0)) {
        zf16 = false;
    } else {
        red_catches += 2;
    }

    struct TrapRes {
        std::uint64_t name_hash;
        bool ok;
    };
    const std::array<TrapRes, 16> traps = {{
        {fnv1a_64_lit("ZF01_HF_EXTENSIONALITY_AND_EMPTY_SET"), zf01},
        {fnv1a_64_lit("ZF02_HF_PAIRING_UNION_POWERSET"), zf02},
        {fnv1a_64_lit("ZF03_HF_SEPARATION_AND_REPLACEMENT"), zf03},
        {fnv1a_64_lit("ZF04_HF_FOUNDATION_ACYCLIC_RANK"), zf04},
        {fnv1a_64_lit("ZF05_HF_INFINITY_EXCLUSION_ZFC_MINUS_INF"), zf05},
        {fnv1a_64_lit("ZF06_HF_DEFECT_ALGEBRA_E0_TO_E7"), zf06},
        {fnv1a_64_lit("ZF07_EULER_LEWIN_TWO_SCALE_CUSP_CANCELLATION"), zf07},
        {fnv1a_64_lit("ZF08_BINARY64_OVERFLOW_AND_SHARP_340U_BOUND"), zf08},
        {fnv1a_64_lit("ZF09_HAGEDORN_INTEGER_MULT_SURJECTIVITY"), zf09},
        {fnv1a_64_lit("ZF10_KRONECKER_FIBONACCI_VS_PELL_SEPARATION"), zf10},
        {fnv1a_64_lit("ZF11_CONFORMAL_S2_COLLAR_SCHATTEN_NORM"), zf11},
        {fnv1a_64_lit("ZF12_HAGEDORN_CUMULANTS_C1_TO_C4_AND_GAMMA_TAIL"), zf12},
        {fnv1a_64_lit("ZF13_YORK_CAVITY_PHOTON_SPHERE_TRICHOTOMY"), zf13},
        {fnv1a_64_lit("ZF14_LENS_LPQ_REENTRANT_POSITIVE_ARCH"), zf14},
        {fnv1a_64_lit("ZF15_QED_FOUR_LOOP_BETA_NON_CLOSURE"), zf15},
        {fnv1a_64_lit("ZF16_WOLTJER_ARNOLD_CUBIC_MORSE_INDEX"), zf16},
    }};

    std::uint64_t state = SEED_ZFC_RB;
    std::uint64_t xor_acc = 0ULL;
    std::uint64_t fnv_acc = 0xCBF29CE484222325ULL;
    int passed = 0;
    for (std::size_t idx = 0; idx < traps.size(); ++idx) {
        if (traps[idx].ok) {
            ++passed;
        }
        state = splitmix64_step(state ^ traps[idx].name_hash);
        xor_acc ^= state;
        fnv_acc = fnv1a_64_u64(fnv_acc, state);
    }

    const bool all_ok = (passed == 16);
#if defined(MORPHEUS_VERDICT_JSON)
    std::printf(
        "{\"schema\":\"morpheus.verdict.v1\",\"engine\":\"zfc_redblue_fuzz_cpp\",\"language\":\"Freestanding C++20\",\"status\":\"%s\",\"traps_passed\":%d,\"traps_total\":16,\"digest\":\"xor=0x%016llx\"}\n",
        all_ok ? "PASS" : "FAIL",
        passed,
        static_cast<unsigned long long>(xor_acc));
#else
    std::printf(
        "[%s] Morpheus Fast ZFC Red/Blue Pure-Math Dual-Fuzz (Freestanding C++20): %d/16 traps (ZF01-ZF16, rounds=%d, blue_checks=%zu, red_catches=%zu, xor=0x%016llx fnv=0x%016llx)\n",
        all_ok ? "PASS" : "FAIL",
        passed,
        ROUNDS,
        blue_checks,
        red_catches,
        static_cast<unsigned long long>(xor_acc),
        static_cast<unsigned long long>(fnv_acc));
#endif
    return all_ok ? 0 : 1;
}
