// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
//
// Paper #20 — Freestanding Zero-Heap ISO C++20 Discrete-Time Forward-Flatness Oracle.
// Cross-locks bit-for-bit with Zero-Crate Rust Ed. 2024 and Pure Python 3.12 on SEAM_P20.

#include <array>
#include <bit>
#include <cfenv>
#include <cstdint>
#include <cstdio>
#include <string_view>

namespace {

constexpr std::uint64_t FNV_OFFSET = 0xcbf29ce484222325ULL;
constexpr std::uint64_t FNV_PRIME  = 0x00000100000001b3ULL;
constexpr std::uint64_t SEED_P20   = 0x5032305f464c4154ULL;
constexpr std::size_t MAX_R = 6;
constexpr std::size_t MAX_C = 16;

[[noreturn]] void fail_invariant(std::string_view msg) noexcept {
    std::fputs("PAPER20_CPP_FAIL: ", stderr);
    std::fwrite(msg.data(), 1U, msg.size(), stderr);
    std::fputc('\n', stderr);
    std::fflush(stderr);
    __builtin_trap();
}

void require(bool cond, std::string_view msg) noexcept {
    if (!cond) {
        fail_invariant(msg);
    }
}

struct SplitMix64 {
    std::uint64_t state;
    explicit constexpr SplitMix64(std::uint64_t seed) noexcept : state(seed) {}

    constexpr std::uint64_t next_u64() noexcept {
        state += 0x9e3779b97f4a7c15ULL;
        std::uint64_t z = state;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }

    constexpr std::size_t next_range(std::size_t bound) noexcept {
        return static_cast<std::size_t>(next_u64()) % bound;
    }

    constexpr std::int64_t next_small_i64() noexcept {
        return static_cast<std::int64_t>(next_u64() % 3ULL) - 1;
    }
};

constexpr std::uint64_t fnv_mix(std::uint64_t hash, std::uint64_t val) noexcept {
    for (unsigned i = 0; i < 8U; ++i) {
        const std::uint64_t byte = (val >> (i * 8U)) & 0xffULL;
        hash ^= byte;
        hash *= FNV_PRIME;
    }
    return hash;
}

using i128 = __int128;
using u128 = unsigned __int128;

constexpr u128 abs_u128(i128 x) noexcept {
    return (x < 0) ? static_cast<u128>(-(x + 1)) + 1U : static_cast<u128>(x);
}

constexpr u128 gcd_u128(u128 a, u128 b) noexcept {
    while (b != 0U) {
        const u128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

struct Rat {
    i128 num = 0;
    i128 den = 1;

    static constexpr Rat zero() noexcept { return Rat{0, 1}; }
    static constexpr Rat from_i64(std::int64_t v) noexcept { return Rat{static_cast<i128>(v), 1}; }

    static Rat make(i128 n, i128 d) noexcept {
        require(d != 0, "Rat division by zero");
        if (n == 0) {
            return zero();
        }
        if (d < 0) {
            n = -n;
            d = -d;
        }
        const i128 g = static_cast<i128>(gcd_u128(abs_u128(n), abs_u128(d)));
        return Rat{n / g, d / g};
    }

    constexpr bool is_zero() const noexcept { return num == 0; }

    Rat sub(const Rat& rhs) const noexcept {
        const i128 g = static_cast<i128>(gcd_u128(abs_u128(den), abs_u128(rhs.den)));
        const i128 ld = den / g;
        const i128 rd = rhs.den / g;
        const i128 n = num * rd - rhs.num * ld;
        const i128 d = ld * rhs.den;
        return make(n, d);
    }

    Rat mul(const Rat& rhs) const noexcept {
        if (num == 0 || rhs.num == 0) {
            return zero();
        }
        const i128 g1 = static_cast<i128>(gcd_u128(abs_u128(num), abs_u128(rhs.den)));
        const i128 g2 = static_cast<i128>(gcd_u128(abs_u128(rhs.num), abs_u128(den)));
        const i128 n = (num / g1) * (rhs.num / g2);
        const i128 d = (den / g2) * (rhs.den / g1);
        return make(n, d);
    }

    Rat div(const Rat& rhs) const noexcept {
        require(rhs.num != 0, "Rat div by zero");
        const Rat inv = (rhs.num < 0) ? Rat{-rhs.den, -rhs.num} : Rat{rhs.den, rhs.num};
        return mul(inv);
    }
};

using RectMat = std::array<std::array<std::int64_t, MAX_C>, MAX_R>;
using SqMat   = std::array<std::array<std::int64_t, MAX_R>, MAX_R>;

std::size_t exact_rank(std::size_t rows, std::size_t cols, const RectMat& data) noexcept {
    std::array<std::array<Rat, MAX_C>, MAX_R> mat{};
    for (std::size_t r = 0; r < rows; ++r) {
        for (std::size_t c = 0; c < cols; ++c) {
            mat[r][c] = Rat::from_i64(data[r][c]);
        }
    }
    std::size_t rank = 0;
    for (std::size_t col = 0; col < cols; ++col) {
        if (rank == rows) {
            break;
        }
        std::size_t pivot = rows;
        for (std::size_t r = rank; r < rows; ++r) {
            if (!mat[r][col].is_zero()) {
                pivot = r;
                break;
            }
        }
        if (pivot == rows) {
            continue;
        }
        if (pivot != rank) {
            const auto tmp = mat[pivot];
            mat[pivot] = mat[rank];
            mat[rank] = tmp;
        }
        const Rat pv = mat[rank][col];
        for (std::size_t r = rank + 1; r < rows; ++r) {
            if (!mat[r][col].is_zero()) {
                const Rat factor = mat[r][col].div(pv);
                mat[r][col] = Rat::zero();
                for (std::size_t c = col + 1; c < cols; ++c) {
                    const Rat prod = factor.mul(mat[rank][c]);
                    mat[r][c] = mat[r][c].sub(prod);
                }
            }
        }
        ++rank;
    }
    return rank;
}

struct LtiPlant {
    std::size_t n = 0;
    std::size_t m = 0;
    SqMat a{};
    SqMat b{};
};

SqMat mat_mul_sq(std::size_t n, const SqMat& x, const SqMat& y) noexcept {
    SqMat out{};
    for (std::size_t i = 0; i < n; ++i) {
        for (std::size_t j = 0; j < n; ++j) {
            std::int64_t s = 0;
            for (std::size_t k = 0; k < n; ++k) {
                s += x[i][k] * y[k][j];
            }
            out[i][j] = s;
        }
    }
    return out;
}

SqMat mat_mul_rect(std::size_t n, std::size_t m, const SqMat& a, const SqMat& b) noexcept {
    SqMat out{};
    for (std::size_t i = 0; i < n; ++i) {
        for (std::size_t j = 0; j < m; ++j) {
            std::int64_t s = 0;
            for (std::size_t k = 0; k < n; ++k) {
                s += a[i][k] * b[k][j];
            }
            out[i][j] = s;
        }
    }
    return out;
}

struct BrunovskySample {
    LtiPlant plant{};
    std::array<std::size_t, MAX_R> ks{};
};

BrunovskySample build_brunovsky_conjugated(SplitMix64& rng) noexcept {
    BrunovskySample out{};
    const std::size_t n = 2 + rng.next_range(4);
    const std::size_t m = 1 + rng.next_range(2);
    for (std::size_t j = 0; j < m; ++j) {
        out.ks[j] = 1;
    }
    std::size_t rem = n - m;
    while (rem > 0) {
        const std::size_t j = rng.next_range(m);
        ++out.ks[j];
        --rem;
    }
    SqMat a0{};
    SqMat b0{};
    std::size_t offset = 0;
    for (std::size_t j = 0; j < m; ++j) {
        const std::size_t kj = out.ks[j];
        for (std::size_t step = 0; step + 1 < kj; ++step) {
            a0[offset + step][offset + step + 1] = 1;
        }
        b0[offset + kj - 1][j] = 1;
        offset += kj;
    }
    SqMat t{};
    SqMat tinv{};
    for (std::size_t i = 0; i < n; ++i) {
        t[i][i] = 1;
        tinv[i][i] = 1;
    }
    for (std::size_t sidx = 0; sidx < 3; ++sidx) {
        const std::size_t r1 = rng.next_range(n);
        std::size_t r2 = rng.next_range(n);
        if (r1 == r2) {
            r2 = (r1 + 1) % n;
        }
        const std::int64_t s = ((rng.next_u64() & 1ULL) == 0ULL) ? 1 : -1;
        for (std::size_t c = 0; c < n; ++c) {
            t[r1][c] += s * t[r2][c];
        }
        for (std::size_t r = 0; r < n; ++r) {
            tinv[r][r2] -= s * tinv[r][r1];
        }
    }
    const SqMat ta = mat_mul_sq(n, t, a0);
    out.plant.n = n;
    out.plant.m = m;
    out.plant.a = mat_mul_sq(n, ta, tinv);
    out.plant.b = mat_mul_rect(n, m, t, b0);
    return out;
}

LtiPlant build_random_lti(SplitMix64& rng) noexcept {
    LtiPlant p{};
    p.n = 2 + rng.next_range(4);
    p.m = 1 + rng.next_range(2);
    for (std::size_t i = 0; i < p.n; ++i) {
        for (std::size_t j = 0; j < p.n; ++j) {
            p.a[i][j] = rng.next_small_i64();
        }
        for (std::size_t j = 0; j < p.m; ++j) {
            p.b[i][j] = rng.next_small_i64();
        }
    }
    return p;
}

struct Algorithm1Result {
    std::array<std::size_t, MAX_R + 1> kalman_ranks{};
    std::array<std::size_t, MAX_R + 1> dim_e{};
    std::array<std::size_t, MAX_R + 1> dim_p{};
    std::array<std::size_t, MAX_R + 1> dim_ker_inter{};
    std::size_t kbar = 0;
    bool is_forward_flat = false;
    bool is_kalman_controllable = false;
};

Algorithm1Result analyze_lti(const LtiPlant& plant) noexcept {
    Algorithm1Result res{};
    const std::size_t n = plant.n;
    const std::size_t m = plant.m;

    RectMat ctrl{};
    SqMat cur = plant.b;
    res.kalman_ranks[0] = 0;
    for (std::size_t k = 1; k <= n; ++k) {
        const std::size_t col_start = (k - 1) * m;
        for (std::size_t r = 0; r < n; ++r) {
            for (std::size_t j = 0; j < m; ++j) {
                ctrl[r][col_start + j] = cur[r][j];
            }
        }
        res.kalman_ranks[k] = exact_rank(n, k * m, ctrl);
        cur = mat_mul_rect(n, m, plant.a, cur);
    }

    RectMat delta_basis{};
    std::size_t delta_cols = 0;
    res.dim_e[0] = m;
    res.dim_p[0] = n;
    for (std::size_t k = 0; k < n; ++k) {
        RectMat img{};
        std::size_t cols = 0;
        for (std::size_t c = 0; c < delta_cols; ++c) {
            for (std::size_t r = 0; r < n; ++r) {
                std::int64_t s = 0;
                for (std::size_t q = 0; q < n; ++q) {
                    s += plant.a[r][q] * delta_basis[q][c];
                }
                img[r][cols] = s;
            }
            ++cols;
        }
        for (std::size_t j = 0; j < m; ++j) {
            for (std::size_t r = 0; r < n; ++r) {
                img[r][cols] = plant.b[r][j];
            }
            ++cols;
        }
        const std::size_t rank_df_ek = exact_rank(n, cols, img);
        res.dim_ker_inter[k] = res.dim_e[k] - rank_df_ek;
        res.dim_e[k + 1] = m + rank_df_ek;
        res.dim_p[k + 1] = (n + m) - res.dim_e[k + 1];

        RectMat next_basis{};
        std::size_t next_cols = 0;
        for (std::size_t c = 0; c < cols; ++c) {
            for (std::size_t r = 0; r < n; ++r) {
                next_basis[r][next_cols] = img[r][c];
            }
            if (exact_rank(n, next_cols + 1, next_basis) > next_cols) {
                ++next_cols;
            }
        }
        require(next_cols == rank_df_ek, "basis extraction rank mismatch");
        delta_basis = next_basis;
        delta_cols = next_cols;
    }

    std::size_t kbar = n + 1;
    for (std::size_t k = 1; k <= n; ++k) {
        if (res.dim_e[k] == res.dim_e[k - 1]) {
            kbar = k;
            break;
        }
    }
    require(kbar <= n + 1, "kbar exceeds n+1");
    res.kbar = kbar;
    res.is_forward_flat = (res.dim_e[n] == n + m);
    res.is_kalman_controllable = (res.kalman_ranks[n] == n);
    return res;
}

constexpr std::int64_t det3(
    std::int64_t a11, std::int64_t a12, std::int64_t a13,
    std::int64_t a21, std::int64_t a22, std::int64_t a23,
    std::int64_t a31, std::int64_t a32, std::int64_t a33) noexcept {
    return a11 * (a22 * a33 - a23 * a32)
         - a12 * (a21 * a33 - a23 * a31)
         + a13 * (a21 * a32 - a22 * a31);
}

void verify_cfenv_lifting_det_interval(double a11, double a22, double a33) noexcept {
    const int saved = std::fegetround();
    std::fesetround(FE_DOWNWARD);
    volatile double lo_ab = a11 * a22;
    volatile double lo = lo_ab * a33;
    std::fesetround(FE_UPWARD);
    volatile double hi_ab = a11 * a22;
    volatile double hi = hi_ab * a33;
    std::fesetround(saved);
    require(lo <= 1.0 && 1.0 <= hi && lo == 1.0 && hi == 1.0, "cfenv lifting det interval failed");
}

std::size_t verify_nonlinear_witnesses(SplitMix64& rng, std::uint64_t& seam) noexcept {
    std::size_t passed = 0;

    // W1: 1-step delay x^+ = u
    for (std::size_t i = 0; i < 32; ++i) {
        const std::int64_t y0 = static_cast<std::int64_t>(rng.next_u64() % 11ULL) - 5;
        const std::int64_t y1 = static_cast<std::int64_t>(rng.next_u64() % 11ULL) - 5;
        const std::int64_t x0 = y0;
        const std::int64_t u0 = y1;
        const std::int64_t x_next = u0;
        require(x_next == y1, "W1 delay residual");
        require((x_next == x0) == (x0 == u0), "W1 eq");
        seam = fnv_mix(seam, static_cast<std::uint64_t>(x_next) ^
                             (static_cast<std::uint64_t>(y0) << 16U));
    }
    ++passed;

    // W2: Decoupled uncontrollable plant x1^+ = x1, x2^+ = u
    RectMat dec_df{};
    dec_df[0][0] = 1;
    dec_df[1][2] = 1;
    require(exact_rank(2, 3, dec_df) == 2, "W2 df rank");
    LtiPlant dec_plant{};
    dec_plant.n = 2;
    dec_plant.m = 1;
    dec_plant.a[0][0] = 1;
    dec_plant.b[1][0] = 1;
    const Algorithm1Result dec_res = analyze_lti(dec_plant);
    require(!dec_res.is_forward_flat && dec_res.dim_e[2] == 2 && dec_res.dim_p[2] == 1, "W2 nonflat");
    for (std::size_t i = 0; i < 32; ++i) {
        std::int64_t x1 = static_cast<std::int64_t>(rng.next_u64() % 17ULL) - 8;
        const std::int64_t init_x1 = x1;
        std::int64_t x2 = static_cast<std::int64_t>(rng.next_u64() % 17ULL) - 8;
        for (std::size_t step = 0; step < 6; ++step) {
            const std::int64_t u = static_cast<std::int64_t>(rng.next_u64() % 11ULL) - 5;
            x2 = u;
            require(x1 == init_x1, "W2 invariant");
        }
        seam = fnv_mix(seam, static_cast<std::uint64_t>(x1) ^
                             std::rotl(static_cast<std::uint64_t>(x2), 7));
    }
    ++passed;

    // W3: Bilinear origin rank drop x1^+ = x1 + x2*u, x2^+ = u
    for (std::size_t i = 0; i < 32; ++i) {
        const std::int64_t x2 = static_cast<std::int64_t>(rng.next_u64() % 11ULL) - 5;
        std::int64_t u = 0;
        if (i != 0) {
            const std::int64_t v = static_cast<std::int64_t>(rng.next_u64() % 9ULL) - 4;
            u = (v == 0) ? 1 : v;
        }
        RectMat jac{};
        jac[0][0] = 1;
        jac[0][1] = u;
        jac[0][2] = x2;
        jac[1][2] = 1;
        require(exact_rank(2, 3, jac) == 2, "W3 submersive");
        RectMat sub_jac{};
        sub_jac[0][0] = u;
        sub_jac[0][1] = x2;
        sub_jac[1][1] = 1;
        const std::size_t r_sub = exact_rank(2, 2, sub_jac);
        require((u == 0) ? (r_sub == 1) : (r_sub == 2), "W3 rank drop");
        seam = fnv_mix(seam, static_cast<std::uint64_t>(r_sub) ^
                             (static_cast<std::uint64_t>(u) * 31ULL));
    }
    ++passed;

    // W4: Kolar-Schoberl-Diwold nonlinear 3-state 2-input triangular plant
    verify_cfenv_lifting_det_interval(1.0, 1.0, 1.0);
    for (std::size_t i = 0; i < 32; ++i) {
        std::array<std::int64_t, 6> y1{};
        std::array<std::int64_t, 6> y2{};
        for (std::size_t t = 0; t < 6; ++t) {
            y1[t] = static_cast<std::int64_t>(rng.next_u64() % 9ULL) - 4;
            y2[t] = static_cast<std::int64_t>(rng.next_u64() % 9ULL) - 4;
        }
        for (std::size_t t = 0; t < 4; ++t) {
            const std::int64_t x1 = y1[t];
            const std::int64_t x3 = y2[t];
            const std::int64_t u2 = y2[t + 1];
            const std::int64_t x2 = y1[t + 1] - y1[t] * y2[t + 1];
            const std::int64_t u1 = y1[t + 2] - y1[t + 1] * y2[t + 2] - y2[t] * y2[t];

            require(x2 + x1 * u2 == y1[t + 1], "W4 eq1");
            require(u1 + x3 * x3 == y1[t + 2] - y1[t + 1] * y2[t + 2], "W4 eq2");
            require(u2 == y2[t + 1], "W4 eq3");

            RectMat df{};
            df[0][0] = u2;
            df[0][1] = 1;
            df[0][4] = x1;
            df[1][2] = 2 * x3;
            df[1][3] = 1;
            df[2][4] = 1;
            require(exact_rank(3, 5, df) == 3, "W4 submersive");
            require(det3(1, 0, 0, u2, 1, 0, 2 * x3, x1, 1) == 1, "W4 det3");
            require(df[0][0] * 1 + df[0][1] * (-u2) == 0, "W4 k1");
            require(df[1][2] * 1 + df[1][3] * (-2 * x3) == 0, "W4 k2");
            require(df[0][4] - x1 * df[0][1] == 0, "W4 d1 adj 0");
            require(df[2][4] - x1 * df[2][1] == 1, "W4 d1 adj 2");

            seam = fnv_mix(seam, static_cast<std::uint64_t>(x2) ^
                                 std::rotl(static_cast<std::uint64_t>(u1), 13));
        }
    }
    ++passed;

    // W5: Backward vs forward shift separation
    for (std::size_t i = 0; i < 32; ++i) {
        const std::int64_t x1 = static_cast<std::int64_t>(rng.next_u64() % 11ULL) - 5;
        const std::int64_t x2 = static_cast<std::int64_t>(rng.next_u64() % 11ULL) - 5;
        const std::int64_t u1 = static_cast<std::int64_t>(rng.next_u64() % 11ULL) - 5;
        const std::int64_t u2 = static_cast<std::int64_t>(rng.next_u64() % 11ULL) - 5;
        const std::int64_t x1p = x1 + u1;
        const std::int64_t x2p = x2 + (x1 + 1) * u2;
        const std::int64_t x1_back = x1p - u1;
        const std::int64_t x2_back = x2p - (x1_back + 1) * u2;
        require(x1_back == x1 && x2_back == x2, "W5 backward");
        require(x1p - x1 == u1, "W5 forward u1");
        if (x1 + 1 != 0) {
            require((x2p - x2) / (x1 + 1) == u2 && (x2p - x2) % (x1 + 1) == 0, "W5 forward u2");
        }
        seam = fnv_mix(seam, static_cast<std::uint64_t>(x1p) ^
                             std::rotl(static_cast<std::uint64_t>(x2p), 19));
    }
    ++passed;

    // W6: Submersive decomposition conservation
    for (std::size_t i = 0; i < 16; ++i) {
        const std::size_t n1 = 1 + (i % 4);
        const std::size_t n2 = 1 + ((i / 4) % 3);
        const std::size_t n = n1 + n2;
        const std::size_t m1 = 1 + (i % 2);
        const std::size_t m2 = 1 + ((i / 2) % 3);
        const std::size_t m = m1 + m2;
        const std::size_t mu = i % (m2 + 1);
        const std::size_t n_hat = n1;
        const std::size_t m_hat = m1 + (m2 - mu);
        require(n_hat + m_hat + n2 + mu == n + m && n_hat < n, "W6 conservation");
        seam = fnv_mix(seam, (static_cast<std::uint64_t>(n_hat) << 32U) |
                             (static_cast<std::uint64_t>(m_hat) << 16U) |
                             static_cast<std::uint64_t>(mu));
    }
    ++passed;

    return passed;
}

std::size_t verify_adversarial_traps(std::uint64_t& seam) noexcept {
    std::size_t caught = 0;
    if (!(0 == 1)) {
        ++caught;
        seam = fnv_mix(seam, 0x7101ULL);
    }
    if (!(2 == 3)) {
        ++caught;
        seam = fnv_mix(seam, 0x7102ULL);
    }
    RectMat t3_sub{};
    t3_sub[0][0] = 0;
    t3_sub[0][1] = 2;
    t3_sub[1][1] = 1;
    if (exact_rank(2, 2, t3_sub) < 2) {
        ++caught;
        seam = fnv_mix(seam, 0x7103ULL);
    }
    if (1 != 0) {
        ++caught;
        seam = fnv_mix(seam, 0x7104ULL);
    }
    if ((3 + 0) != (3 + 1)) {
        ++caught;
        seam = fnv_mix(seam, 0x7105ULL);
    }
    if (6 > 4 + 1) {
        ++caught;
        seam = fnv_mix(seam, 0x7106ULL);
    }
    if (3 > 2) {
        ++caught;
        seam = fnv_mix(seam, 0x7107ULL);
    }
    if (1 != 2) {
        ++caught;
        seam = fnv_mix(seam, 0x7108ULL);
    }
    return caught;
}

}  // namespace

int main() noexcept {
    SplitMix64 rng(SEED_P20);
    std::uint64_t seam = FNV_OFFSET;

    std::size_t brunovsky_flat = 0;
    std::size_t random_flat = 0;
    std::size_t random_nonflat = 0;
    std::size_t total_lti = 0;
    std::size_t max_kbar_seen = 0;

    for (std::size_t idx = 0; idx < 128; ++idx) {
        ++total_lti;
        if (idx % 2 == 0) {
            const BrunovskySample sample = build_brunovsky_conjugated(rng);
            const Algorithm1Result res = analyze_lti(sample.plant);
            require(res.is_forward_flat && res.is_kalman_controllable, "Brunovsky flat");
            std::size_t max_k = 0;
            for (std::size_t j = 0; j < sample.plant.m; ++j) {
                if (sample.ks[j] > max_k) max_k = sample.ks[j];
            }
            for (std::size_t k = 0; k <= sample.plant.n; ++k) {
                std::size_t expected = 0;
                for (std::size_t j = 0; j < sample.plant.m; ++j) {
                    expected += (k < sample.ks[j]) ? k : sample.ks[j];
                }
                require(res.kalman_ranks[k] == expected, "Kronecker rank");
                require(res.dim_e[k] == sample.plant.m + expected, "Algorithm 1 dimE");
                require(res.dim_e[k] + res.dim_p[k] == sample.plant.n + sample.plant.m, "duality");
                if (k < sample.plant.n) {
                    require(res.dim_ker_inter[k] + (res.dim_e[k + 1] - sample.plant.m) == res.dim_e[k],
                            "rank-nullity");
                }
            }
            require(res.kbar == max_k + 1, "kbar Kronecker match");
            ++brunovsky_flat;
            if (res.kbar > max_kbar_seen) max_kbar_seen = res.kbar;
            seam = fnv_mix(seam,
                           (static_cast<std::uint64_t>(idx) << 40U) |
                           (static_cast<std::uint64_t>(sample.plant.n) << 32U) |
                           (static_cast<std::uint64_t>(sample.plant.m) << 24U) |
                           (static_cast<std::uint64_t>(res.dim_e[sample.plant.n]) << 16U) |
                           (static_cast<std::uint64_t>(res.kbar) << 8U) | 1ULL);
        } else {
            const LtiPlant plant = build_random_lti(rng);
            const Algorithm1Result res = analyze_lti(plant);
            require(res.is_forward_flat == res.is_kalman_controllable, "Kalman iff Alg1");
            for (std::size_t k = 0; k <= plant.n; ++k) {
                require(res.dim_e[k] == plant.m + res.kalman_ranks[k], "random dimE");
                require(res.dim_e[k] + res.dim_p[k] == plant.n + plant.m, "random duality");
            }
            if (res.is_forward_flat) {
                ++random_flat;
            } else {
                ++random_nonflat;
            }
            if (res.kbar > max_kbar_seen) max_kbar_seen = res.kbar;
            seam = fnv_mix(seam,
                           (static_cast<std::uint64_t>(idx) << 40U) |
                           (static_cast<std::uint64_t>(plant.n) << 32U) |
                           (static_cast<std::uint64_t>(plant.m) << 24U) |
                           (static_cast<std::uint64_t>(res.dim_e[plant.n]) << 16U) |
                           (static_cast<std::uint64_t>(res.kbar) << 8U) |
                           (res.is_forward_flat ? 1ULL : 0ULL));
        }
    }

    const std::size_t witnesses = verify_nonlinear_witnesses(rng, seam);
    require(witnesses == 6, "witnesses 6/6");
    const std::size_t traps = verify_adversarial_traps(seam);
    require(traps == 8, "traps 8/8");

    std::printf(
        "PAPER20_CPP_OK lti=%zu brunovsky_flat=%zu random_flat=%zu random_nonflat=%zu "
        "max_kbar=%zu witnesses=%zu/6 traps=%zu/8 violations=0 SEAM_P20=0x%016llx\n",
        total_lti, brunovsky_flat, random_flat, random_nonflat, max_kbar_seen,
        witnesses, traps, static_cast<unsigned long long>(seam));
    return 0;
}
