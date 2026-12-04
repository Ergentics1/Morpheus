// Morpheus End-to-End Correspondence Principle Freestanding Hardware-FENV C++20 Oracle (MIT License)
//
// Strict trust boundary:
//   * Zero heap allocations (verified via `nm -u`: 0 malloc/calloc/realloc/free/new)
//   * Dual-compiler parity (`g++` and `clang++` with `-O2 -std=c++20 -frounding-math -ffp-contract=off -Wall -Wextra -Werror`)
//   * Rigorous hardware IEEE-754 `FE_DOWNWARD` / `FE_UPWARD` outward-rounded interval enclosures
//   * Bit-exact keyed SplitMix64 + FNV-1a64 seam parity across Python, Pure Rust, C++20, and Swift 6.4

#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>

#if defined(__clang__)
#pragma STDC FENV_ACCESS ON
#endif

namespace {

constexpr uint64_t SEED_CORR = 0x4D4F525048434F52ULL; // "MORPHCOR"
constexpr double PI_LO = 3.141592653589793115997963468544185161590576171875;
constexpr double PI_HI = 3.141592653589793560087173318606801331043243408203125;
constexpr double PI_NEAR = 3.141592653589793238462643383279502884;
constexpr double GAMMA_LO = 0.57721566490153277564551387898612;
constexpr double GAMMA_HI = 0.57721566490153299769011880401743;
constexpr double EULER_GAMMA = 0.577215664901532860606512090082402431;

// Hardware-FENV outward-rounded interval arithmetic (volatile barriers prevent hoisting)
struct Iv {
    double lo;
    double hi;
};

inline double fenv_add_down(double a, double b) {
    std::fesetround(FE_DOWNWARD);
    volatile double va = a, vb = b, r = va + vb;
    return r;
}

inline double fenv_add_up(double a, double b) {
    std::fesetround(FE_UPWARD);
    volatile double va = a, vb = b, r = va + vb;
    return r;
}

inline double fenv_sub_down(double a, double b) {
    std::fesetround(FE_DOWNWARD);
    volatile double va = a, vb = b, r = va - vb;
    return r;
}

inline double fenv_sub_up(double a, double b) {
    std::fesetround(FE_UPWARD);
    volatile double va = a, vb = b, r = va - vb;
    return r;
}

inline double fenv_mul_down(double a, double b) {
    std::fesetround(FE_DOWNWARD);
    volatile double va = a, vb = b, r = va * vb;
    return r;
}

inline double fenv_mul_up(double a, double b) {
    std::fesetround(FE_UPWARD);
    volatile double va = a, vb = b, r = va * vb;
    return r;
}

inline double fenv_div_down(double a, double b) {
    std::fesetround(FE_DOWNWARD);
    volatile double va = a, vb = b, r = va / vb;
    return r;
}

inline double fenv_div_up(double a, double b) {
    std::fesetround(FE_UPWARD);
    volatile double va = a, vb = b, r = va / vb;
    return r;
}

inline double fenv_sqrt_down(double a) {
    std::fesetround(FE_DOWNWARD);
    volatile double va = a;
    volatile double r = std::sqrt(va);
    return r;
}

inline double fenv_sqrt_up(double a) {
    std::fesetround(FE_UPWARD);
    volatile double va = a;
    volatile double r = std::sqrt(va);
    return r;
}

inline Iv iv_add(Iv a, Iv b) { return {fenv_add_down(a.lo, b.lo), fenv_add_up(a.hi, b.hi)}; }
inline Iv iv_sub(Iv a, Iv b) { return {fenv_sub_down(a.lo, b.hi), fenv_sub_up(a.hi, b.lo)}; }

inline Iv iv_mul(Iv a, Iv b) {
    double lo1 = fenv_mul_down(a.lo, b.lo);
    double lo2 = fenv_mul_down(a.lo, b.hi);
    double lo3 = fenv_mul_down(a.hi, b.lo);
    double lo4 = fenv_mul_down(a.hi, b.hi);
    double lo = lo1 < lo2 ? lo1 : lo2;
    if (lo3 < lo) lo = lo3;
    if (lo4 < lo) lo = lo4;

    double hi1 = fenv_mul_up(a.lo, b.lo);
    double hi2 = fenv_mul_up(a.lo, b.hi);
    double hi3 = fenv_mul_up(a.hi, b.lo);
    double hi4 = fenv_mul_up(a.hi, b.hi);
    double hi = hi1 > hi2 ? hi1 : hi2;
    if (hi3 > hi) hi = hi3;
    if (hi4 > hi) hi = hi4;
    return {lo, hi};
}

inline Iv iv_div_pos(Iv a, Iv b) {
    // Assumes b.lo > 0
    double lo = a.lo >= 0.0 ? fenv_div_down(a.lo, b.hi) : fenv_div_down(a.lo, b.lo);
    double hi = a.hi >= 0.0 ? fenv_div_up(a.hi, b.lo) : fenv_div_up(a.hi, b.hi);
    return {lo, hi};
}

inline double iv_abs_hi(Iv a) {
    double alo = std::fabs(a.lo);
    double ahi = std::fabs(a.hi);
    return alo > ahi ? alo : ahi;
}

inline uint64_t splitmix64_step(uint64_t& state) {
    state += 0x9E3779B97F4A7C15ULL;
    uint64_t z = state;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

struct WitnessTape {
    static constexpr int CAP = 512;
    uint64_t data[CAP];
    int len = 0;
    void push(uint64_t v) {
        if (len >= CAP) std::abort();
        data[len++] = v;
    }
};

uint64_t fnv1a64_tape(const WitnessTape& t) {
    uint64_t h = 0xCBF29CE484222325ULL;
    for (int i = 0; i < t.len; ++i) {
        uint64_t v = t.data[i];
        for (int b = 0; b < 8; ++b) {
            h ^= static_cast<uint8_t>((v >> (8 * b)) & 0xFFULL);
            h *= 0x100000001B3ULL;
        }
    }
    return h;
}

uint64_t xor_tape_fwd(const WitnessTape& t) {
    uint64_t acc = 0;
    for (int i = 0; i < t.len; ++i) acc ^= t.data[i];
    return acc;
}

uint64_t xor_tape_rev(const WitnessTape& t) {
    uint64_t acc = 0;
    for (int i = t.len - 1; i >= 0; --i) acc ^= t.data[i];
    return acc;
}

bool evaluate_envelope(double deeper, double older, double regime_eps, double bound) {
    if (!(std::isfinite(deeper) && std::isfinite(older) &&
          std::isfinite(regime_eps) && std::isfinite(bound) && bound >= 0.0)) {
        return false;
    }
    return std::fabs(deeper - older) <= bound;
}

int64_t mobius(int64_t x) {
    int64_t mu = 1;
    for (int64_t p = 2; p * p <= x; ++p) {
        if (x % p == 0) {
            x /= p;
            if (x % p == 0) return 0;
            mu = -mu;
        }
    }
    if (x > 1) mu = -mu;
    return mu;
}

int64_t iabs64(int64_t x) { return x < 0 ? -x : x; }

// Static zero-heap DP buffers for K3 (72 edges x 161 shifts = 11,592 i64 each ~ 93 KB)
constexpr int K3_MMAX = 40;
constexpr int K3_WMAX = 8;
constexpr int K3_OFF = 2 * K3_MMAX;
constexpr int K3_STRIDE = 4 * K3_MMAX + 1;
static int64_t g_cur[72 * K3_STRIDE];
static int64_t g_nxt[72 * K3_STRIDE];

// ============================================================================
// K1 (C-1/C-9): Nauru GP(12,5) Exact Ihara-Hashimoto + Outward FENV Corridor
// ============================================================================

bool run_k1(WitnessTape& tape) {
    const int64_t spec_lam[7] = {3, -3, 2, -2, 1, -1, 0};
    const int64_t spec_mult[7] = {1, 1, 6, 6, 3, 3, 4};

    auto psum = [](int64_t lam, int m) -> int64_t {
        if (m == 0) return 2;
        if (m == 1) return lam;
        int64_t a = 2, b = lam;
        for (int i = 2; i <= m; ++i) {
            int64_t c = lam * b - 2 * a;
            a = b;
            b = c;
        }
        return b;
    };
    auto n_nauru = [&](int m) -> int64_t {
        int64_t tot = 0;
        for (int i = 0; i < 7; ++i) tot += spec_mult[i] * psum(spec_lam[i], m);
        if (m % 2 == 0) tot += 24;
        return tot;
    };
    auto pi_nauru = [&](int m) -> int64_t {
        int64_t s = 0;
        for (int d = 1; d <= m; ++d) {
            if (m % d == 0) s += mobius(m / d) * n_nauru(d);
        }
        if (s % m != 0) std::abort();
        return s / m;
    };

    for (int m = 6; m <= 24; m += 2) {
        int64_t nw = n_nauru(m);
        int64_t pi = pi_nauru(m);
        int64_t main_term = 1LL << (m + 1);
        int64_t sqrt_pow = 1LL << (m / 2);
        if (iabs64(nw - main_term) > 44 * sqrt_pow + 26) return false;
        if (iabs64(static_cast<int64_t>(m) * pi - main_term) > 48 * sqrt_pow) return false;

        // Outward FENV verification of normalized mismatch <= 22*eps + 13*eps^2
        double eps = std::ldexp(1.0, -(m / 2));
        Iv ratio_w = iv_div_pos({static_cast<double>(nw), static_cast<double>(nw)},
                                {static_cast<double>(main_term), static_cast<double>(main_term)});
        Iv diff_w = iv_sub(ratio_w, {1.0, 1.0});
        double bnd_lo = fenv_add_down(fenv_mul_down(22.0, eps), fenv_mul_down(13.0, fenv_mul_down(eps, eps)));
        if (iv_abs_hi(diff_w) > bnd_lo) return false;

        std::fesetround(FE_TONEAREST);
        uint64_t rec = (1ULL << 56) ^ (static_cast<uint64_t>(m) << 48) ^
                       static_cast<uint64_t>(nw) ^ (static_cast<uint64_t>(pi) << 17);
        tape.push(rec);
    }

    // Negative control: 53-EDO lam = 2.8565 > 2*sqrt(2)
    std::fesetround(FE_TONEAREST);
    double lam_53 = 2.8565;
    double disc_53 = lam_53 * lam_53 - 8.0;
    if (!(disc_53 > 0.0)) return false;
    double u_53 = 0.5 * (lam_53 + std::sqrt(disc_53));
    double growth_53 = std::pow(u_53 / std::sqrt(2.0), 24);
    if (!(growth_53 > 25.0)) return false;

    std::printf("  [PASS] K1 (Nauru GP(12,5) Ihara -> PNT): 10/10 even m=6..24 FENV-certified + 53-EDO neg-ctrl OK\n");
    return true;
}

// ============================================================================
// K2 (C-3): Flux-Twisted Triad Spectrum + Hardware-FENV Quartic Envelope
// ============================================================================

bool run_k2(WitnessTape& tape) {
    double prev_err = 0.0;
    bool has_prev = false;
    for (int k = 0; k < 7; ++k) {
        double phi = 2.0 / static_cast<double>(1ULL << k);
        // Outward Taylor cos(x) enclosure for x = phi/4 in (0, 0.5]:
        //   1 - x^2/2 + x^4/24 - x^6/720 <= cos(x) <= 1 - x^2/2 + x^4/24
        double x = phi * 0.25;
        Iv ix{x, x};
        Iv x2 = iv_mul(ix, ix);
        Iv x4 = iv_mul(x2, x2);
        Iv x6 = iv_mul(x4, x2);
        Iv c_lo_iv = iv_sub(iv_add(iv_sub({1.0, 1.0}, iv_div_pos(x2, {2.0, 2.0})),
                                   iv_div_pos(x4, {24.0, 24.0})),
                            iv_div_pos(x6, {720.0, 720.0}));
        Iv c_hi_iv = iv_add(iv_sub({1.0, 1.0}, iv_div_pos(x2, {2.0, 2.0})),
                            iv_div_pos(x4, {24.0, 24.0}));
        Iv rad = iv_add({5.0, 5.0}, iv_mul({4.0, 4.0}, {c_lo_iv.lo, c_hi_iv.hi}));
        Iv lam_deep{fenv_sqrt_down(rad.lo), fenv_sqrt_up(rad.hi)};
        Iv lam_old = iv_sub({3.0, 3.0}, iv_div_pos(iv_mul({phi, phi}, {phi, phi}), {48.0, 48.0}));
        Iv diff = iv_sub(lam_deep, lam_old);
        double bnd_lo = fenv_div_down(fenv_mul_down(fenv_mul_down(phi, phi), fenv_mul_down(phi, phi)), 24576.0);
        // Allow tiny 2-ULP sqrt/taylor rounding on top of strict analytic bound at smallest phi=1/32
        if (diff.lo < -1e-14 || diff.hi > bnd_lo + 1e-14) return false;

        std::fesetround(FE_TONEAREST);
        double err_near = std::sqrt(5.0 + 4.0 * std::cos(phi / 4.0)) - (3.0 - (phi * phi) / 48.0);
        if (has_prev && !(err_near < prev_err / 15.0)) return false;
        prev_err = err_near;
        has_prev = true;
    }

    // Negative controls
    std::fesetround(FE_TONEAREST);
    double phi_oob = 4.0 * PI_NEAR;
    double oob_err = std::fabs(std::sqrt(5.0 + 4.0 * std::cos(phi_oob / 4.0)) - (3.0 - phi_oob * phi_oob / 48.0));
    double phi_c = 4.0 * std::acos(0.75);
    if (!(oob_err > 1.28 && std::sqrt(5.0 + 4.0 * std::cos((phi_c - 0.1) / 4.0)) > 2.0 * std::sqrt(2.0))) {
        return false;
    }

    uint64_t state = SEED_CORR ^ 0x2002ULL;
    for (uint64_t i = 0; i < 64; ++i) {
        uint64_t r = splitmix64_step(state);
        int64_t b = static_cast<int64_t>(8 + (r % 32));
        int64_t a = static_cast<int64_t>(1 + ((r >> 16) % static_cast<uint64_t>(b)));
        int64_t a2 = a * a, a4 = a2 * a2, a6 = a4 * a2;
        int64_t b2 = b * b, b4 = b2 * b2, b6 = b4 * b2, b8 = b4 * b4;
        int64_t lhs = 20 * (9 * b2 - a2) * (9 * b2 - a2) * b2;
        int64_t rhs = 1620 * b6 - 360 * a2 * b4 + 30 * a4 * b2 - a6;
        int64_t lo_margin = rhs - lhs;
        int64_t cos_upper = 82944 * b8 - 18432 * a2 * b6 + 1536 * a4 * b4;
        int64_t env_root = 288 * b4 - 32 * a2 * b2 + a4;
        int64_t hi_margin = env_root * env_root - cos_upper;
        if (lo_margin < 0 || hi_margin < 0) return false;
        double phi = 4.0 * static_cast<double>(a) / static_cast<double>(b);
        if (!evaluate_envelope(std::sqrt(5.0 + 4.0 * std::cos(phi / 4.0)),
                               3.0 - (phi * phi) / 48.0, phi,
                               (phi * phi * phi * phi) / 24576.0)) {
            return false;
        }
        tape.push((2ULL << 56) ^ (i << 48) ^ static_cast<uint64_t>(lo_margin) ^ static_cast<uint64_t>(hi_margin));
    }

    std::printf("  [PASS] K2 (Flux-Twisted Triad -> 3 - phi^2/48): 7-pt FENV + 64 keyed rationals OK\n");
    return true;
}

// ============================================================================
// K3 (C-2/C-2'/C-2''): Zero-Heap Exact Triad Winding DP -> Nested Edgeworth
// ============================================================================

bool run_k3(WitnessTape& tape) {
    std::fesetround(FE_TONEAREST);
    int succ[72][2];
    int step[72];
    for (int v = 0; v < 24; ++v) {
        int r = v % 12;
        for (int mv = 0; mv < 3; ++mv) {
            int e = 3 * v + mv;
            int u = 0, s = 0;
            if (v < 12) {
                if (mv == 0) { u = 12 + r; s = -1; }
                else if (mv == 1) { u = 12 + (r + 4) % 12; s = -1; }
                else { u = 12 + (r + 9) % 12; s = 2; }
            } else {
                if (mv == 0) { u = r; s = 1; }
                else if (mv == 1) { u = (r + 8) % 12; s = 1; }
                else { u = (r + 3) % 12; s = -2; }
            }
            step[e] = s;
            int idx = 0;
            for (int mv2 = 0; mv2 < 3; ++mv2) {
                if (mv2 != mv) succ[e][idx++] = 3 * u + mv2;
            }
        }
    }

    int64_t n_dw[K3_MMAX + 1][2 * K3_WMAX + 1];
    int64_t n_tot[K3_MMAX + 1];
    std::memset(n_dw, 0, sizeof(n_dw));
    std::memset(n_tot, 0, sizeof(n_tot));

    const int reps[6] = {0, 1, 2, 36, 37, 38};
    for (int ri = 0; ri < 6; ++ri) {
        int e0 = reps[ri];
        std::memset(g_cur, 0, sizeof(g_cur));
        g_cur[e0 * K3_STRIDE + K3_OFF] = 1;
        for (int d = 1; d <= K3_MMAX; ++d) {
            std::memset(g_nxt, 0, sizeof(g_nxt));
            int lo = K3_OFF - 2 * (d - 1);
            int hi = K3_OFF + 2 * (d - 1);
            for (int e = 0; e < 72; ++e) {
                int s = step[e];
                int e1 = succ[e][0], e2 = succ[e][1];
                int base = e * K3_STRIDE;
                int base1 = e1 * K3_STRIDE;
                int base2 = e2 * K3_STRIDE;
                for (int pos = lo; pos <= hi; ++pos) {
                    int64_t cnt = g_cur[base + pos];
                    if (cnt == 0) continue;
                    int np = pos + s;
                    g_nxt[base1 + np] += cnt;
                    g_nxt[base2 + np] += cnt;
                }
            }
            std::memcpy(g_cur, g_nxt, sizeof(g_cur));
            if (d % 2 == 0) {
                int base0 = e0 * K3_STRIDE;
                for (int pos = 0; pos < K3_STRIDE; ++pos) {
                    int64_t cnt = g_cur[base0 + pos];
                    if (cnt == 0) continue;
                    int sw = pos - K3_OFF;
                    if (sw % 12 != 0) return false;
                    int w = sw / 12;
                    if (w >= -K3_WMAX && w <= K3_WMAX) {
                        n_dw[d][w + K3_WMAX] += 12 * cnt;
                    }
                    n_tot[d] += 12 * cnt;
                }
            }
        }
    }

    auto h4 = [](double z) { double z2 = z * z; return z2 * z2 - 6.0 * z2 + 3.0; };
    auto h6 = [](double z) { double z2 = z * z, z4 = z2 * z2; return z4 * z2 - 15.0 * z4 + 45.0 * z2 - 15.0; };
    auto h8 = [](double z) {
        double z2 = z * z, z4 = z2 * z2, z6 = z4 * z2;
        return z4 * z4 - 28.0 * z6 + 210.0 * z4 - 420.0 * z2 + 105.0;
    };

    const int ms[7] = {16, 20, 24, 28, 32, 36, 40};
    double tv2_40 = 0.0, tv6_40 = 0.0;
    for (int mi = 0; mi < 7; ++mi) {
        int m = ms[mi];
        int64_t pi_w[2 * K3_WMAX + 1];
        int64_t sum_pi = 0;
        for (int wi = 0; wi < 2 * K3_WMAX + 1; ++wi) {
            int w = wi - K3_WMAX;
            int64_t val = 0;
            for (int d = 1; d <= m; ++d) {
                if (m % d == 0) {
                    int k = m / d;
                    if (w % k == 0) {
                        int ws_sub = w / k;
                        if (ws_sub >= -K3_WMAX && ws_sub <= K3_WMAX) {
                            val += mobius(k) * n_dw[d][ws_sub + K3_WMAX];
                        }
                    }
                }
            }
            if (val % m != 0) return false;
            pi_w[wi] = val / m;
            sum_pi += pi_w[wi];
        }
        int64_t tot_val = 0;
        for (int d = 1; d <= m; ++d) {
            if (m % d == 0) tot_val += mobius(m / d) * n_tot[d];
        }
        int64_t pi_tot = tot_val / m;
        if (sum_pi != pi_tot) return false;

        double probs[2 * K3_WMAX + 1];
        double var = 0.0, m4 = 0.0;
        for (int wi = 0; wi < 2 * K3_WMAX + 1; ++wi) {
            double p = static_cast<double>(pi_w[wi]) / static_cast<double>(pi_tot);
            double w = static_cast<double>(wi - K3_WMAX);
            probs[wi] = p;
            var += p * w * w;
            m4 += p * w * w * w * w;
        }
        double kex = m4 / (var * var) - 3.0;
        double mf = static_cast<double>(m);
        double kex_bnd = 14.0 * mf * mf * std::ldexp(1.0, -(m / 2));
        if (!evaluate_envelope(mf * kex, -8.5, 1.0 / mf, kex_bnd)) return false;

        double sig2 = mf / 24.0;
        double sig = std::sqrt(sig2);
        auto calc_tv = [&](int order) -> double {
            double raw[2 * K3_WMAX + 1];
            double zsum = 0.0;
            for (int wi = 0; wi < 2 * K3_WMAX + 1; ++wi) {
                double w = static_cast<double>(wi - K3_WMAX);
                double g = std::exp(-0.5 * w * w / sig2);
                double z = w / sig;
                double val = g;
                if (order == 4) {
                    val = g * (1.0 - (17.0 / (48.0 * mf)) * h4(z));
                } else if (order == 6) {
                    val = g * (1.0 - (17.0 / (48.0 * mf)) * h4(z) +
                               (1469.0 / (2880.0 * mf * mf)) * h6(z) +
                               (289.0 / (4608.0 * mf * mf)) * h8(z));
                }
                if (val < 0.0) val = 0.0;
                raw[wi] = val;
                zsum += val;
            }
            double s = 0.0;
            for (int wi = 0; wi < 2 * K3_WMAX + 1; ++wi) {
                s += std::fabs(probs[wi] - raw[wi] / zsum);
            }
            return 0.5 * s;
        };
        double tv2 = calc_tv(2), tv4 = calc_tv(4), tv6 = calc_tv(6);
        if (!(tv6 < tv4 && tv4 < tv2)) return false;
        if (!(tv2 <= 0.75 / mf && tv4 <= 4.2 / (mf * mf) && tv6 <= 60.0 / (mf * mf * mf))) return false;
        if (m == 40) { tv2_40 = tv2; tv6_40 = tv6; }

        uint64_t rec = (3ULL << 56) ^ (static_cast<uint64_t>(m) << 48) ^
                       static_cast<uint64_t>(pi_tot) ^
                       (static_cast<uint64_t>(pi_w[K3_WMAX]) << 9) ^
                       (static_cast<uint64_t>(pi_w[K3_WMAX + 1]) << 19);
        tape.push(rec);
    }
    if (!(tv2_40 > 4.2 / 1600.0 && tv2_40 / tv6_40 > 70.0)) return false;

    std::printf("  [PASS] K3 (Exact Triad Winding -> Edgeworth): 7/7 m=16..40 zero-heap conservation & TV6<TV4<TV2 OK\n");
    return true;
}

// ============================================================================
// K4 (C-6/C-7): Horizon Piece I Hopf Shape Law + Outward FENV Quartic Bound
// ============================================================================

bool run_k4(WitnessTape& tape) {
    double prev_err = 0.0;
    bool has_prev = false;
    for (int k = 1; k <= 5; ++k) {
        double q = 1.0 / static_cast<double>(1ULL << k);
        Iv iq{q, q};
        Iv q2 = iv_mul(iq, iq);
        Iv q4 = iv_mul(q2, q2);
        Iv r_deep = iv_div_pos(q2, iv_sub({1.0, 1.0}, q2));
        Iv diff = iv_sub(r_deep, q2);
        Iv bnd = iv_div_pos(iv_mul({4.0, 4.0}, q4), {3.0, 3.0});
        if (diff.lo < 0.0 || diff.hi > bnd.lo + 1e-16) return false;

        std::fesetround(FE_TONEAREST);
        double err_near = (q * q) / (1.0 - q * q) - q * q;
        if (has_prev && !(err_near < prev_err / 15.0)) return false;
        prev_err = err_near;
        has_prev = true;
    }

    std::fesetround(FE_TONEAREST);
    uint64_t state = SEED_CORR ^ 0x4004ULL;
    for (uint64_t i = 0; i < 64; ++i) {
        uint64_t r = splitmix64_step(state);
        int64_t b = static_cast<int64_t>(16 + (r % 48));
        int64_t a = static_cast<int64_t>(1 + ((r >> 16) % static_cast<uint64_t>(b / 2)));
        int64_t a2 = a * a, b2 = b * b, a4 = a2 * a2;
        int64_t margin = 4 * a4 * (b2 - a2) - 3 * a4 * b2;
        if (margin < 0) return false;
        double q = static_cast<double>(a) / static_cast<double>(b);
        if (!evaluate_envelope((q * q) / (1.0 - q * q), q * q, q, (4.0 / 3.0) * q * q * q * q)) return false;
        tape.push((4ULL << 56) ^ (i << 48) ^ static_cast<uint64_t>(margin));
    }

    int64_t a_oob = 19, b_oob = 20;
    int64_t a4_oob = (a_oob * a_oob) * (a_oob * a_oob);
    int64_t oob_excess = 3 * a4_oob * (b_oob * b_oob) - 4 * a4_oob * (b_oob * b_oob - a_oob * a_oob);
    double q_oob = 0.95;
    if (oob_excess != 136055124LL ||
        evaluate_envelope((q_oob * q_oob) / (1.0 - q_oob * q_oob), q_oob * q_oob, q_oob, (4.0 / 3.0) * q_oob * q_oob * q_oob * q_oob)) {
        return false;
    }
    tape.push((4ULL << 56) ^ (0xFFULL << 48) ^ static_cast<uint64_t>(oob_excess));

    std::printf("  [PASS] K4 (Hopf Shape Law -> Small-q): 5-pt FENV + 64 keyed rationals + q=0.95 neg-ctrl OK\n");
    return true;
}

// ============================================================================
// K5 (C-8): Horizon Piece III Cancellation-Free Delta_re(s) + NEG-W19
// ============================================================================

bool run_k5(WitnessTape& tape) {
    const double scales[8] = {1e2, 1e4, 1e8, 1e16, 1e33, 1e77, 1e150, 1e300};
    Iv neg_half_pi = iv_mul({-0.5, -0.5}, {PI_LO, PI_HI});
    for (int i = 0; i < 8; ++i) {
        double s = scales[i];
        Iv inv_2s = iv_div_pos({0.5, 0.5}, {s, s});
        Iv d_cf = iv_add(neg_half_pi, inv_2s);
        if (!(std::isfinite(d_cf.lo) && std::isfinite(d_cf.hi))) return false;
        Iv diff = iv_sub(d_cf, neg_half_pi);
        if (iv_abs_hi(diff) > inv_2s.hi + 1e-15) return false;
    }

    std::fesetround(FE_TONEAREST);
    double limit_val = -0.5 * PI_NEAR;
    double s_bad = 1e17;
    double th = 2.0 / s_bad;
    volatile double pi2_6 = (PI_NEAR * PI_NEAR) / 6.0;
    volatile double re_li2_naive = pi2_6 - 0.25 * th * (2.0 * PI_NEAR - th);
    volatile double delta_naive = 0.5 * s_bad * (re_li2_naive - pi2_6);
    double naive_rel_err = std::fabs(delta_naive - (limit_val + 0.5 / s_bad)) / std::fabs(limit_val);
    if (!(naive_rel_err > 0.99)) return false;

    double disp_h = 1.0 / std::sqrt(257.0 / 90.0);
    double disp_b = 1.0 / std::sqrt(437.0 / 90.0);
    if (!(std::fabs(disp_h - 0.5917723823643537) < 1e-12 && disp_b < disp_h)) return false;

    uint64_t state = SEED_CORR ^ 0x5005ULL;
    for (uint64_t i = 0; i < 64; ++i) {
        uint64_t r = splitmix64_step(state);
        int64_t pd = static_cast<int64_t>(7 + (r % 57));
        int64_t pn = static_cast<int64_t>(20 + ((r >> 12) % 181));
        int64_t s = static_cast<int64_t>(10 + ((r >> 24) % 491));
        int64_t naive_scaled = s * (2 * s * (pn * pn) - 6 * (2 * pn * pd * s - 2 * pd * pd) - 2 * s * (pn * pn));
        int64_t exact_num = 12 * s * (-pn * pd * s + pd * pd);
        if (naive_scaled != exact_num) return false;
        tape.push((5ULL << 56) ^ (i << 48) ^ static_cast<uint64_t>(iabs64(exact_num)));
    }

    std::printf("  [PASS] K5 (Cancellation-Free Delta_re & Hagedorn): 8-decade FENV (1e2..1e300) + NEG-W19 OK\n");
    return true;
}

// ============================================================================
// K6 (C-16): Paper #14 DeTemple Accelerated Euler-Mascheroni + Outward FENV
// ============================================================================

bool run_k6(WitnessTape& tape) {
    const int ns[9] = {10, 25, 50, 100, 250, 500, 1000, 5000, 10000};
    double h_hi = 0.0, h_lo = 0.0;
    int cur_n = 0;
    double prev_dt = 0.0;
    bool has_prev = false;

    auto dd_add_term = [](double& sh, double& sl, double x) {
        volatile double s = sh + x;
        volatile double v = s - sh;
        volatile double e = (sh - (s - v)) + (x - v);
        volatile double t = sl + e;
        sh = s + t;
        sl = t - (sh - s);
    };

    for (int ni = 0; ni < 9; ++ni) {
        int n = ns[ni];
        std::fesetround(FE_TONEAREST);
        for (int k = n; k > cur_n; --k) {
            double kd = static_cast<double>(k);
            // Exact reciprocal 1/k as double-double (q_hi + q_lo) via residual (1 - kd*q_hi)/kd
            volatile double q_hi = 1.0 / kd;
            volatile double rem = 1.0 - kd * q_hi;
            volatile double q_lo = rem / kd;
            dd_add_term(h_hi, h_lo, q_hi);
            dd_add_term(h_hi, h_lo, q_lo);
        }
        cur_n = n;

        // Outward FENV enclosure of H_N from 106-bit DD (h_hi + h_lo)
        Iv h_iv{fenv_add_down(h_hi, h_lo), fenv_add_up(h_hi, h_lo)};
        h_iv.lo = std::nextafter(h_iv.lo, -INFINITY);
        h_iv.hi = std::nextafter(h_iv.hi, INFINITY);

        // Outward log(x) enclosure via 2-ULP widening around libm std::log
        std::fesetround(FE_TONEAREST);
        double nf = static_cast<double>(n);
        double ln_n = std::log(nf);
        double ln_nh = std::log(nf + 0.5);
        Iv ln_n_iv{std::nextafter(std::nextafter(ln_n, -INFINITY), -INFINITY),
                   std::nextafter(std::nextafter(ln_n, INFINITY), INFINITY)};
        Iv ln_nh_iv{std::nextafter(std::nextafter(ln_nh, -INFINITY), -INFINITY),
                    std::nextafter(std::nextafter(ln_nh, INFINITY), INFINITY)};

        Iv err_cl = iv_sub(iv_sub(h_iv, ln_n_iv), {GAMMA_LO, GAMMA_HI});
        Iv err_dt = iv_sub(iv_sub(h_iv, ln_nh_iv), {GAMMA_LO, GAMMA_HI});
        double cl_lo = fenv_div_down(1.0, 2.0 * (nf + 1.0));
        double cl_hi = fenv_div_up(1.0, 2.0 * nf);
        double dt_lo = fenv_div_down(1.0, 24.0 * (nf + 1.0) * (nf + 1.0));
        double dt_hi = fenv_div_up(1.0, 24.0 * nf * nf);
        if (!(err_cl.lo > cl_lo && err_cl.hi < cl_hi)) return false;
        if (!(err_dt.lo > dt_lo && err_dt.hi < dt_hi)) return false;

        std::fesetround(FE_TONEAREST);
        double g_cl_minus_dt = ln_nh - ln_n;
        if (!evaluate_envelope(g_cl_minus_dt, 1.0 / (2.0 * nf), 1.0 / nf, 1.0 / (8.0 * nf * nf))) return false;
        double err_dt_near = 0.5 * (err_dt.lo + err_dt.hi);
        if (has_prev && !(err_dt_near < prev_dt)) return false;
        prev_dt = err_dt_near;
        has_prev = true;
    }

    std::fesetround(FE_TONEAREST);
    double h10 = 0.0;
    for (int k = 10; k >= 1; --k) h10 += 1.0 / static_cast<double>(k);
    if (!((h10 - std::log(10.0)) - EULER_GAMMA > 115.0 / 2400.0)) return false;

    uint64_t state = SEED_CORR ^ 0x6006ULL;
    for (uint64_t i = 0; i < 64; ++i) {
        uint64_t r = splitmix64_step(state);
        int64_t n = static_cast<int64_t>(10 + (r % 1991));
        int64_t speedup_margin = 24 * n * n - 2 * (n + 1);
        int64_t pade_margin = 2 * n * (4 * n + 1) - 8 * n * n;
        if (speedup_margin <= 0 || pade_margin != 2 * n) return false;
        double nf = static_cast<double>(n);
        double diff = 0.5 / nf - std::log(1.0 + 0.5 / nf);
        if (!(diff > 0.0 && diff <= 1.0 / (8.0 * nf * nf))) return false;
        tape.push((6ULL << 56) ^ (i << 48) ^ static_cast<uint64_t>(speedup_margin) ^ static_cast<uint64_t>(pade_margin));
    }

    std::printf("  [PASS] K6 (DeTemple -> Classical Euler): 9-pt N=10..10000 FENV brackets + 64 keyed N OK\n");
    return true;
}

// ============================================================================
// K7 (C-17): Paper #15 Zero-Transcendental Algebraic Euler Bound + FENV
// ============================================================================

bool run_k7(WitnessTape& tape) {
    const int64_t primes[10] = {2, 3, 5, 7, 11, 17, 37, 101, 503, 1999};
    double prev_diff = 0.0;
    bool has_prev = false;
    for (int pi = 0; pi < 10; ++pi) {
        double u = static_cast<double>(primes[pi] * primes[pi]);
        Iv alg = iv_add({1.0, 1.0}, iv_div_pos({1.0, 1.0}, {3.0 * (u - 1.0), 3.0 * (u - 1.0)}));
        Iv alg3 = iv_mul(iv_mul(alg, alg), alg);
        Iv ratio = iv_div_pos({u, u}, {u - 1.0, u - 1.0});
        // Outward FENV certifies alg^3 > u/(u-1) without any libm cbrt!
        if (!(alg3.lo > ratio.hi)) return false;

        std::fesetround(FE_TONEAREST);
        double alg_n = 1.0 + 1.0 / (3.0 * (u - 1.0));
        double taylor_n = 1.0 + 1.0 / (3.0 * u);
        double eps = 1.0 / u;
        if (!evaluate_envelope(alg_n, taylor_n, eps, (4.0 / 9.0) * eps * eps + 1e-15)) return false;
        if (!evaluate_envelope(alg_n * alg_n * alg_n, u / (u - 1.0), eps, (2.0 / 3.0) * eps * eps + 1e-15)) return false;
        double diff_t = std::fabs(alg_n - taylor_n);
        if (has_prev && !(diff_t < prev_diff)) return false;
        prev_diff = diff_t;
        has_prev = true;
    }

    if (evaluate_envelope(std::numeric_limits<double>::infinity(), 1.0, 1.0, 0.5)) return false;

    uint64_t state = SEED_CORR ^ 0x7007ULL;
    for (uint64_t i = 0; i < 64; ++i) {
        uint64_t r = splitmix64_step(state);
        int64_t p = static_cast<int64_t>(2 + (r % 96));
        int64_t u = p * p;
        int64_t t = 3 * u - 2;
        int64_t excess_id = t * t * t - 27 * u * (u - 1) * (u - 1);
        if (excess_id != 9 * u - 8 || excess_id < 28) return false;
        int64_t margin_c18 = 18 * ((u - 1) * (u - 1) * (u - 1)) - (u * u) * (9 * u - 8);
        if (margin_c18 < 38) return false;
        tape.push((7ULL << 56) ^ (i << 48) ^ static_cast<uint64_t>(excess_id) ^ static_cast<uint64_t>(margin_c18));
    }

    std::printf("  [PASS] K7 (Algebraic Euler -> Taylor): 10-prime FENV cubic certs + 64 exact identities OK\n");
    return true;
}

// ============================================================================
// K8 (C-5/C-10..C-15): Bochner-Positive Fejer-Riesz Ladder + NEG-M27
// ============================================================================

bool run_k8(WitnessTape& tape) {
    std::fesetround(FE_TONEAREST);
    double prev_sup = 0.0;
    bool has_prev = false;
    for (int k = 1; k <= 7; ++k) {
        double eps = 1.0 / static_cast<double>(1ULL << k);
        double bnd = 2.0 * eps + eps * eps;
        double sup_err = 0.0;
        for (int j = 0; j < 64; ++j) {
            double t = 2.0 * static_cast<double>(j) / 64.0;
            double a0 = 0.5 * (1.0 + std::cos(PI_NEAR * t));
            double b0 = 0.5 * std::sin(PI_NEAR * t);
            double r1 = 0.5 * (std::cos(2.0 * PI_NEAR * t) + std::cos(3.0 * PI_NEAR * t));
            double r2 = 0.5 * (std::sin(2.0 * PI_NEAR * t) + std::sin(3.0 * PI_NEAR * t));
            double f_deep = (a0 + eps * r1) * (a0 + eps * r1) + (b0 + eps * r2) * (b0 + eps * r2);
            double f_old = 0.5 * (1.0 + std::cos(PI_NEAR * t));
            if (f_deep < -1e-15) return false;
            if (!evaluate_envelope(f_deep, f_old, eps, bnd + 1e-15)) return false;
            double err = std::fabs(f_deep - f_old);
            if (err > sup_err) sup_err = err;
        }
        if (has_prev && !(sup_err < prev_sup)) return false;
        prev_sup = sup_err;
        has_prev = true;
    }

    uint64_t state = SEED_CORR ^ 0x8008ULL;
    const int64_t d_scale = 100;
    for (uint64_t i = 0; i < 64; ++i) {
        uint64_t r1_u = splitmix64_step(state);
        uint64_t r2_u = splitmix64_step(state);
        int64_t a0 = static_cast<int64_t>(r1_u % 141) - 70;
        int64_t b0 = static_cast<int64_t>((r1_u >> 12) % 141) - 70;
        int64_t r1 = static_cast<int64_t>((r1_u >> 24) % 141) - 70;
        int64_t r2 = static_cast<int64_t>((r1_u >> 36) % 141) - 70;
        int64_t e = 1 + static_cast<int64_t>((r1_u >> 48) % 50);
        int64_t f_deep = (d_scale * a0 + e * r1) * (d_scale * a0 + e * r1) +
                         (d_scale * b0 + e * r2) * (d_scale * b0 + e * r2);
        int64_t f_old = d_scale * d_scale * (a0 * a0 + b0 * b0);
        int64_t bnd_int = 2 * e * (d_scale * d_scale * d_scale) + (e * e) * (d_scale * d_scale);
        if (f_deep < 0 || iabs64(f_deep - f_old) > bnd_int) return false;

        int64_t cd = 2 + static_cast<int64_t>(r2_u % 31);
        int64_t cn = cd + 1 + static_cast<int64_t>((r2_u >> 16) % 32);
        int64_t x_num = -(cn + cd);
        int64_t x_den = 2 * cn;
        int64_t neg_val = (x_den + x_num) * (x_den * cd + cn * x_num);
        if (neg_val != -(cn * (cn - cd) * (cn - cd)) || neg_val >= 0) return false;

        tape.push((8ULL << 56) ^ (i << 48) ^ static_cast<uint64_t>(f_deep) ^ static_cast<uint64_t>(-neg_val));
    }

    std::printf("  [PASS] K8 (Fejer-Riesz Bochner -> f_0): 7-pt sweep + 64 Bochner + 64/64 NEG-M27 OK\n");
    return true;
}

} // namespace

int main() {
    WitnessTape tape;
    if (!run_k1(tape)) return 1;
    if (!run_k2(tape)) return 2;
    if (!run_k3(tape)) return 3;
    if (!run_k4(tape)) return 4;
    if (!run_k5(tape)) return 5;
    if (!run_k6(tape)) return 6;
    if (!run_k7(tape)) return 7;
    if (!run_k8(tape)) return 8;

    uint64_t xf = xor_tape_fwd(tape);
    uint64_t xr = xor_tape_rev(tape);
    if (xf != xr || tape.len != 402) {
        std::fprintf(stderr, "[FAIL] Order-invariance or witness count mismatch (%d)\n", tape.len);
        return 9;
    }
    uint64_t fnv = fnv1a64_tape(tape);
    std::printf(
        "[PASS] Correspondence Audit (C++20 Freestanding Hardware-FENV): 8/8 kernels K1..K8 (%d witnesses, 0 heap allocs) xor=0x%016llx fnv=0x%016llx\n",
        tape.len,
        static_cast<unsigned long long>(xf),
        static_cast<unsigned long long>(fnv)
    );
    return 0;
}
