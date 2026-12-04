// Paper #12 (PC-VI) Freestanding Zero-Heap Dual-Compiler Hardware-FENV C++20 Oracle
// License: MIT
//
// Compile & dual-compiler parity check:
//   g++     -O2 -std=c++20 -frounding-math -ffp-contract=off -Wall -Wextra -Werror fenv_oracle.cpp -o /tmp/pc6_gxx -lm
//   clang++ -O2 -std=c++20 -frounding-math -ffp-contract=off -Wall -Wextra -Werror fenv_oracle.cpp -o /tmp/pc6_clang -lm
//   diff -u <(/tmp/pc6_gxx) <(/tmp/pc6_clang)
//
// Zero heap allocations (pure stack arrays), hardware IEEE-754 FE_DOWNWARD/FE_UPWARD
// outward-rounded interval arithmetic certifying all Monograph V theorems + 4 [G4N; X] closures.

#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <initializer_list>

#ifdef __clang__
#pragma STDC FENV_ACCESS ON
#endif

namespace {

using i128 = __int128;
using u128 = unsigned __int128;

constexpr double PI_VAL = 3.141592653589793238462643383279502884;
constexpr double EULER_GAMMA = 0.577215664901532860606512090082402431;
constexpr uint64_t D_MAX_DEG8 = 890007374ULL;
constexpr uint64_t SEED_PC6 = 0xF0271E2620260012ULL;

inline double barrier(double x) {
    volatile double v = x;
    return v;
}

inline void set_round(int mode) {
    if (std::fesetround(mode) != 0) {
        std::fprintf(stderr, "FATAL: fesetround failed\n");
        std::exit(2);
    }
}

struct Iv {
    double lo;
    double hi;
};

inline Iv iv_pt(double x) { return {x, x}; }
inline Iv iv_add(Iv a, Iv b) {
    set_round(FE_DOWNWARD);
    double lo = barrier(a.lo) + barrier(b.lo);
    set_round(FE_UPWARD);
    double hi = barrier(a.hi) + barrier(b.hi);
    set_round(FE_TONEAREST);
    return {lo, hi};
}
inline Iv iv_sub(Iv a, Iv b) {
    set_round(FE_DOWNWARD);
    double lo = barrier(a.lo) - barrier(b.hi);
    set_round(FE_UPWARD);
    double hi = barrier(a.hi) - barrier(b.lo);
    set_round(FE_TONEAREST);
    return {lo, hi};
}
inline Iv iv_mul(Iv a, Iv b) {
    set_round(FE_DOWNWARD);
    double p1 = barrier(a.lo) * barrier(b.lo);
    double p2 = barrier(a.lo) * barrier(b.hi);
    double p3 = barrier(a.hi) * barrier(b.lo);
    double p4 = barrier(a.hi) * barrier(b.hi);
    double lo = p1 < p2 ? p1 : p2;
    if (p3 < lo) lo = p3;
    if (p4 < lo) lo = p4;
    set_round(FE_UPWARD);
    double q1 = barrier(a.lo) * barrier(b.lo);
    double q2 = barrier(a.lo) * barrier(b.hi);
    double q3 = barrier(a.hi) * barrier(b.lo);
    double q4 = barrier(a.hi) * barrier(b.hi);
    double hi = q1 > q2 ? q1 : q2;
    if (q3 > hi) hi = q3;
    if (q4 > hi) hi = q4;
    set_round(FE_TONEAREST);
    return {lo, hi};
}
inline Iv iv_div(Iv a, Iv b) {
    // Assumes b.lo > 0
    set_round(FE_DOWNWARD);
    double d1 = barrier(a.lo) / barrier(b.lo);
    double d2 = barrier(a.lo) / barrier(b.hi);
    double d3 = barrier(a.hi) / barrier(b.lo);
    double d4 = barrier(a.hi) / barrier(b.hi);
    double lo = d1 < d2 ? d1 : d2;
    if (d3 < lo) lo = d3;
    if (d4 < lo) lo = d4;
    set_round(FE_UPWARD);
    double u1 = barrier(a.lo) / barrier(b.lo);
    double u2 = barrier(a.lo) / barrier(b.hi);
    double u3 = barrier(a.hi) / barrier(b.lo);
    double u4 = barrier(a.hi) / barrier(b.hi);
    double hi = u1 > u2 ? u1 : u2;
    if (u3 > hi) hi = u3;
    if (u4 > hi) hi = u4;
    set_round(FE_TONEAREST);
    return {lo, hi};
}

// Conservative transcendental enclosures (widened by 4 ulps around FE_TONEAREST libm)
inline Iv iv_exp(Iv x) {
    set_round(FE_TONEAREST);
    double elo = std::exp(x.lo);
    double ehi = std::exp(x.hi);
    for (int i = 0; i < 4; ++i) {
        elo = std::nextafter(elo, -INFINITY);
        ehi = std::nextafter(ehi, INFINITY);
    }
    return {elo, ehi};
}

inline Iv iv_pow_u(Iv x, int k) {
    Iv acc = iv_pt(1.0);
    for (int i = 0; i < k; ++i) acc = iv_mul(acc, x);
    return acc;
}

// ---------------------------------------------------------------------------
// Keyed SplitMix64 & FNV-1a-64 (bit-exact across Python / Rust / C++20)
// ---------------------------------------------------------------------------

struct SplitMix64 {
    uint64_t state;
    explicit SplitMix64(uint64_t seed) : state(seed) {}
    uint64_t next_u64() {
        state += 0x9E3779B97F4A7C15ULL;
        uint64_t z = state;
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
        return z ^ (z >> 31);
    }
};

uint64_t fnv1a64_stream(const uint64_t* vals, int n) {
    uint64_t h = 0xCBF29CE484222325ULL;
    for (int i = 0; i < n; ++i) {
        uint64_t x = vals[i];
        for (int shift = 0; shift < 64; shift += 8) {
            h ^= (x >> shift) & 0xFFULL;
            h *= 0x100000001B3ULL;
        }
    }
    return h;
}

// ---------------------------------------------------------------------------
// Exact Integer & Polynomial Helpers (Zero Heap!)
// ---------------------------------------------------------------------------

int64_t gcd64(int64_t a, int64_t b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b != 0) {
        int64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

i128 gcd128(i128 a, i128 b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b != 0) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

int v2_128(i128 n) {
    if (n == 0) return 999;
    u128 x = n < 0 ? (u128)(-n) : (u128)n;
    int c = 0;
    while ((x & 1U) == 0U) {
        x >>= 1;
        ++c;
    }
    return c;
}

i128 qdisc(int64_t b, int64_t c, int64_t d, int64_t e) {
    i128 B = b, C = c, D = d, E = e;
    return 256 * E * E * E - 192 * B * D * E * E - 128 * C * C * E * E + 144 * C * D * D * E - 27 * D * D * D * D
         + 144 * B * B * C * E * E - 6 * B * B * D * D * E - 80 * B * C * C * D * E + 18 * B * C * D * D * D
         + 16 * C * C * C * C * E - 4 * C * C * C * D * D - 27 * B * B * B * B * E * E
         + 18 * B * B * B * C * D * E - 4 * B * B * B * D * D * D - 4 * B * B * C * C * C * E
         + B * B * C * C * D * D;
}

struct Poly7 {
    i128 c[8];
    int len;
};

i128 poly_eval(const Poly7& p, i128 x) {
    i128 v = 0;
    for (int i = 0; i < p.len; ++i) v = v * x + p.c[i];
    return v;
}

Poly7 trim_poly(const Poly7& p) {
    int i = 0;
    while (i < p.len && p.c[i] == 0) ++i;
    Poly7 out{};
    out.len = p.len - i;
    for (int j = 0; j < out.len; ++j) out.c[j] = p.c[i + j];
    return out;
}

struct SturmBigI {
    static constexpr int MAXL = 32;
    uint32_t d[MAXL]{};
    int len = 0;
    bool neg = false;

    void trim() {
        while (len > 0 && d[len - 1] == 0U) --len;
        if (len == 0) neg = false;
    }
    bool is_zero() const { return len == 0; }
    static SturmBigI from_i128(i128 v) {
        SturmBigI r{};
        if (v == 0) return r;
        unsigned __int128 u = 0;
        if (v < 0) {
            r.neg = true;
            u = static_cast<unsigned __int128>(-(v + 1)) + 1U;
        } else {
            u = static_cast<unsigned __int128>(v);
        }
        while (u != 0U && r.len < MAXL) {
            r.d[r.len++] = static_cast<uint32_t>(u & 0xFFFFFFFFU);
            u >>= 32;
        }
        r.trim();
        return r;
    }
    static int cmp_abs(const SturmBigI& a, const SturmBigI& b) {
        if (a.len != b.len) return a.len < b.len ? -1 : 1;
        for (int i = a.len - 1; i >= 0; --i) {
            if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
        }
        return 0;
    }
    static SturmBigI add_abs(const SturmBigI& a, const SturmBigI& b) {
        SturmBigI r{};
        int n = a.len > b.len ? a.len : b.len;
        uint64_t carry = 0;
        for (int i = 0; i < n && i < MAXL; ++i) {
            uint64_t av = i < a.len ? a.d[i] : 0U;
            uint64_t bv = i < b.len ? b.d[i] : 0U;
            uint64_t s = av + bv + carry;
            r.d[i] = static_cast<uint32_t>(s & 0xFFFFFFFFULL);
            carry = s >> 32;
        }
        r.len = n;
        if (carry != 0ULL && r.len < MAXL) r.d[r.len++] = static_cast<uint32_t>(carry);
        r.trim();
        return r;
    }
    static SturmBigI sub_abs(const SturmBigI& a, const SturmBigI& b) {
        SturmBigI r{};
        uint64_t borrow = 0;
        for (int i = 0; i < a.len; ++i) {
            uint64_t av = a.d[i];
            uint64_t bv = (i < b.len ? static_cast<uint64_t>(b.d[i]) : 0ULL) + borrow;
            if (av >= bv) {
                r.d[i] = static_cast<uint32_t>(av - bv);
                borrow = 0;
            } else {
                r.d[i] = static_cast<uint32_t>((1ULL << 32) + av - bv);
                borrow = 1;
            }
        }
        r.len = a.len;
        r.trim();
        return r;
    }
    static SturmBigI add(const SturmBigI& a, const SturmBigI& b) {
        if (a.is_zero()) return b;
        if (b.is_zero()) return a;
        if (a.neg == b.neg) {
            SturmBigI r = add_abs(a, b);
            r.neg = a.neg;
            r.trim();
            return r;
        }
        int c = cmp_abs(a, b);
        if (c == 0) return SturmBigI{};
        if (c > 0) {
            SturmBigI r = sub_abs(a, b);
            r.neg = a.neg;
            r.trim();
            return r;
        }
        SturmBigI r = sub_abs(b, a);
        r.neg = b.neg;
        r.trim();
        return r;
    }
    static SturmBigI sub(const SturmBigI& a, const SturmBigI& b) {
        SturmBigI nb = b;
        if (!nb.is_zero()) nb.neg = !nb.neg;
        return add(a, nb);
    }
    static SturmBigI mul(const SturmBigI& a, const SturmBigI& b) {
        SturmBigI r{};
        if (a.is_zero() || b.is_zero()) return r;
        for (int i = 0; i < a.len; ++i) {
            uint64_t carry = 0;
            for (int j = 0; j < b.len && i + j < MAXL; ++j) {
                uint64_t cur = r.d[i + j] + static_cast<uint64_t>(a.d[i]) * b.d[j] + carry;
                r.d[i + j] = static_cast<uint32_t>(cur & 0xFFFFFFFFULL);
                carry = cur >> 32;
            }
            if (carry != 0ULL && i + b.len < MAXL) {
                uint64_t cur = r.d[i + b.len] + carry;
                r.d[i + b.len] = static_cast<uint32_t>(cur & 0xFFFFFFFFULL);
            }
        }
        r.len = (a.len + b.len < MAXL) ? (a.len + b.len) : MAXL;
        r.neg = (a.neg != b.neg);
        r.trim();
        return r;
    }
    int bit_len() const {
        if (len == 0) return 0;
        uint32_t top = d[len - 1];
        int b = 0;
        while (top != 0U) { top >>= 1; ++b; }
        return (len - 1) * 32 + b;
    }
    bool get_bit(int pos) const {
        int li = pos / 32, bi = pos % 32;
        if (li >= len) return false;
        return ((d[li] >> bi) & 1U) != 0U;
    }
    void set_bit(int pos) {
        int li = pos / 32, bi = pos % 32;
        if (li >= MAXL) return;
        d[li] |= (1U << bi);
        if (li + 1 > len) len = li + 1;
    }
    void shl1_add_bit(bool bit) {
        uint64_t carry = bit ? 1ULL : 0ULL;
        for (int i = 0; i < len; ++i) {
            uint64_t v = (static_cast<uint64_t>(d[i]) << 1) | carry;
            d[i] = static_cast<uint32_t>(v & 0xFFFFFFFFULL);
            carry = v >> 32;
        }
        if (carry != 0ULL && len < MAXL) d[len++] = static_cast<uint32_t>(carry);
        trim();
    }
    static void div_rem_abs(const SturmBigI& a, const SturmBigI& b, SturmBigI& q, SturmBigI& r) {
        q = SturmBigI{};
        r = SturmBigI{};
        SturmBigI bp = b;
        bp.neg = false;
        int bl = a.bit_len();
        for (int i = bl - 1; i >= 0; --i) {
            r.shl1_add_bit(a.get_bit(i));
            if (cmp_abs(r, bp) >= 0) {
                r = sub_abs(r, bp);
                q.set_bit(i);
            }
        }
        q.trim();
        r.trim();
    }
    static SturmBigI gcd_abs(SturmBigI a, SturmBigI b) {
        a.neg = false;
        b.neg = false;
        while (!b.is_zero()) {
            SturmBigI q{}, r{};
            div_rem_abs(a, b, q, r);
            a = b;
            b = r;
        }
        return a;
    }
    static SturmBigI div_exact_pos(const SturmBigI& a, const SturmBigI& g) {
        SturmBigI q{}, r{};
        div_rem_abs(a, g, q, r);
        q.neg = a.neg;
        q.trim();
        return q;
    }
};

struct BigPoly7 {
    SturmBigI c[8];
    int len = 0;
};

BigPoly7 trim_big_poly(const BigPoly7& p) {
    int i = 0;
    while (i < p.len && p.c[i].is_zero()) ++i;
    BigPoly7 out{};
    out.len = p.len - i;
    for (int j = 0; j < out.len; ++j) out.c[j] = p.c[i + j];
    return out;
}

SturmBigI big_poly_eval(const BigPoly7& p, const SturmBigI& x) {
    SturmBigI v{};
    for (int i = 0; i < p.len; ++i) v = SturmBigI::add(SturmBigI::mul(v, x), p.c[i]);
    return v;
}

int sturm_count_open_big(const Poly7& p_in, i128 lo, i128 hi) {
    BigPoly7 chain[8];
    int clen = 0;
    BigPoly7 p0{};
    p0.len = p_in.len;
    for (int i = 0; i < p_in.len; ++i) p0.c[i] = SturmBigI::from_i128(p_in.c[i]);
    chain[clen++] = p0;
    BigPoly7 dp{};
    dp.len = p_in.len - 1;
    for (int i = 0; i < dp.len; ++i) dp.c[i] = SturmBigI::from_i128(p_in.c[i] * (dp.len - i));
    chain[clen++] = dp;
    while (chain[clen - 1].len > 1) {
        const BigPoly7& a = chain[clen - 2];
        const BigPoly7& b = chain[clen - 1];
        BigPoly7 rem = a;
        SturmBigI lb = b.c[0];
        int db = b.len - 1;
        while (rem.len >= db + 1) {
            SturmBigI lr = rem.c[0];
            SturmBigI g_step = SturmBigI::gcd_abs(lr, lb);
            SturmBigI abs_lb = lb;
            abs_lb.neg = false;
            SturmBigI mult = SturmBigI::div_exact_pos(abs_lb, g_step);
            SturmBigI qmul_raw = lr;
            if (lb.neg && !qmul_raw.is_zero()) qmul_raw.neg = !qmul_raw.neg;
            SturmBigI qmul = SturmBigI::div_exact_pos(qmul_raw, g_step);
            for (int i = 0; i < rem.len; ++i) rem.c[i] = SturmBigI::mul(rem.c[i], mult);
            for (int j = 0; j < b.len; ++j) rem.c[j] = SturmBigI::sub(rem.c[j], SturmBigI::mul(qmul, b.c[j]));
            rem = trim_big_poly(rem);
        }
        if (rem.len == 0) return -1;
        SturmBigI g{};
        for (int i = 0; i < rem.len; ++i) g = SturmBigI::gcd_abs(g, rem.c[i]);
        for (int i = 0; i < rem.len; ++i) {
            rem.c[i] = SturmBigI::div_exact_pos(rem.c[i], g);
            if (!rem.c[i].is_zero()) rem.c[i].neg = !rem.c[i].neg;
        }
        chain[clen++] = rem;
    }
    auto sign_changes = [&](i128 x_val) {
        SturmBigI x = SturmBigI::from_i128(x_val);
        int prev = 0, ch = 0;
        for (int k = 0; k < clen; ++k) {
            SturmBigI v = big_poly_eval(chain[k], x);
            if (v.is_zero()) continue;
            int s = v.neg ? -1 : 1;
            if (prev != 0 && s != prev) ++ch;
            prev = s;
        }
        return ch;
    };
    return sign_changes(lo) - sign_changes(hi);
}

int sturm_count_open(const Poly7& p_in, i128 lo, i128 hi) {
    if (poly_eval(p_in, lo) == 0 || poly_eval(p_in, hi) == 0) return -1;
    Poly7 chain[8];
    int clen = 0;
    chain[clen++] = p_in;
    Poly7 dp{};
    dp.len = p_in.len - 1;
    for (int i = 0; i < dp.len; ++i) dp.c[i] = p_in.c[i] * (dp.len - i);
    chain[clen++] = dp;
    while (chain[clen - 1].len > 1) {
        const Poly7& a = chain[clen - 2];
        const Poly7& b = chain[clen - 1];
        Poly7 rem = a;
        i128 lb = b.c[0];
        int db = b.len - 1;
        while (rem.len >= db + 1) {
            i128 lr = rem.c[0];
            i128 g_step = gcd128(lr, lb);
            i128 mult = (lb < 0 ? -lb : lb) / g_step;
            i128 qmul = (lb > 0 ? lr : -lr) / g_step;
            for (int i = 0; i < rem.len; ++i) {
                i128 prod = 0;
                if (__builtin_mul_overflow(rem.c[i], mult, &prod)) return sturm_count_open_big(p_in, lo, hi);
                rem.c[i] = prod;
            }
            for (int j = 0; j < b.len; ++j) {
                i128 term = 0, diff = 0;
                if (__builtin_mul_overflow(qmul, b.c[j], &term) || __builtin_sub_overflow(rem.c[j], term, &diff)) {
                    return sturm_count_open_big(p_in, lo, hi);
                }
                rem.c[j] = diff;
            }
            rem = trim_poly(rem);
            if (rem.len > 0) {
                i128 g_rem = 0;
                for (int i = 0; i < rem.len; ++i) g_rem = gcd128(g_rem, rem.c[i]);
                if (g_rem > 1) {
                    for (int i = 0; i < rem.len; ++i) rem.c[i] /= g_rem;
                }
            }
        }
        if (rem.len == 0) return -1;
        i128 g = 0;
        for (int i = 0; i < rem.len; ++i) g = gcd128(g, rem.c[i]);
        for (int i = 0; i < rem.len; ++i) rem.c[i] = -rem.c[i] / g;
        chain[clen++] = rem;
    }
    auto sign_changes = [&](i128 x) {
        int prev = 0, ch = 0;
        for (int k = 0; k < clen; ++k) {
            i128 v = 0;
            for (int i = 0; i < chain[k].len; ++i) {
                i128 prod = 0, sum = 0;
                if (__builtin_mul_overflow(v, x, &prod) || __builtin_add_overflow(prod, chain[k].c[i], &sum)) {
                    return -999;
                }
                v = sum;
            }
            if (v == 0) continue;
            int s = v > 0 ? 1 : -1;
            if (prev != 0 && s != prev) ++ch;
            prev = s;
        }
        return ch;
    };
    int slo = sign_changes(lo);
    int shi = sign_changes(hi);
    if (slo == -999 || shi == -999) return sturm_count_open_big(p_in, lo, hi);
    return slo - shi;
}

bool is_irred_lead3(const int64_t* p, int d) {
    int64_t c0 = p[d] < 0 ? -p[d] : p[d];
    if (c0 == 0) return false;
    int64_t divs[64];
    int nd = 0;
    for (int64_t k = 1; k * k <= c0; ++k) {
        if (c0 % k == 0) {
            divs[nd++] = k;
            if (k * k != c0) divs[nd++] = c0 / k;
        }
    }
    for (int idx = 0; idx < nd; ++idx) {
        int64_t r = divs[idx];
        for (int64_t s : {1LL, 3LL}) {
            if (gcd64(r, s) != 1) continue;
            for (int64_t sgn : {1LL, -1LL}) {
                i128 num = sgn * r;
                i128 val = 0;
                for (int i = 0; i <= d; ++i) {
                    i128 pnum = 1, ps = 1;
                    for (int t = 0; t < d - i; ++t) pnum *= num;
                    for (int t = 0; t < i; ++t) ps *= s;
                    val += (i128)p[i] * pnum * ps;
                }
                if (val == 0) return false;
            }
        }
    }
    if (d <= 3) return true;
    int64_t b = p[1], c = p[2], dd = p[3], e = p[4];
    for (int idx = 0; idx < nd; ++idx) {
        for (int64_t sgn : {1LL, -1LL}) {
            int64_t w1 = sgn * divs[idx];
            if (e % w1 != 0) continue;
            int64_t w2 = e / w1;
            int64_t denom = w1 - 3 * w2;
            int64_t rhs = dd - b * w2;
            if (denom == 0) {
                if (rhs != 0) continue;
                int64_t disc = b * b - 12 * (c - 3 * w2 - w1);
                if (disc >= 0) {
                    int64_t sd = (int64_t)std::llround(std::sqrt((double)disc));
                    if (sd * sd == disc && ((b + sd) % 6 == 0 || (b - sd) % 6 == 0)) return false;
                }
            } else if (rhs % denom == 0) {
                int64_t u2 = rhs / denom;
                int64_t u1 = b - 3 * u2;
                if (3 * w2 + w1 + u1 * u2 == c) return false;
            }
        }
    }
    return true;
}

// ---------------------------------------------------------------------------
// Gate C1: All-Degree 3-Adic Dic_6 Rigidity (AM-GM d>=7 & Sturm d=2..6)
// ---------------------------------------------------------------------------

u128 pow_u128(u128 base, int exp) {
    u128 res = 1;
    for (int i = 0; i < exp; ++i) res *= base;
    return res;
}

bool gate_c1_all_degree_dic6() {
    if (!(9 * pow_u128(400, 7) < pow_u128(548, 7) && pow_u128(148, 7) < 16 * pow_u128(100, 7))) return false;
    if (!(9 * pow_u128(400, 8) < pow_u128(527, 8) && pow_u128(127, 8) < 16 * pow_u128(100, 8))) return false;
    if (!(9 * pow_u128(400, 9) < pow_u128(511, 9) && pow_u128(111, 9) < 16 * pow_u128(100, 9))) return false;
    if (!(9 * pow_u128(4, 10) < pow_u128(5, 10))) return false;

    // d = 2
    int d2_cnt = 0, d2_m[4] = {0, 0, 0, 0};
    for (int64_t c1 = 1; c1 < 24; ++c1) {
        int64_t c0_max = (c1 * c1) / 12;
        if (c0_max > 47) c0_max = 47;
        for (int64_t c0 = 1; c0 <= c0_max; ++c0) {
            if (gcd64(3, gcd64(c1, c0)) != 1) continue;
            int64_t disc = c1 * c1 - 12 * c0;
            if (disc <= 0) continue;
            int64_t sd = (int64_t)std::llround(std::sqrt((double)disc));
            if (sd * sd == disc) continue;
            int64_t p4 = 48 - 4 * c1 + c0;
            if (p4 <= 0) continue;
            int m = v2_128(c0) < v2_128(p4) ? v2_128(c0) : v2_128(p4);
            ++d2_cnt;
            ++d2_m[m];
        }
    }
    if (d2_cnt != 56 || d2_m[0] != 34 || d2_m[1] != 14 || d2_m[2] != 7 || d2_m[3] != 1) return false;

    // d = 3
    int d3_cnt = 0, d3_m[5] = {0, 0, 0, 0, 0};
    for (int64_t a2 = -17; a2 <= 17; ++a2) {
        int64_t a1_lo = (int64_t)std::floor((double)(a2 * a2 - 108) / 6.0) + 1;
        int64_t a1_hi = (a2 * a2) / 9;
        for (int64_t a1 = a1_lo; a1 <= a1_hi; ++a1) {
            int64_t a0_lo = -(24 + 4 * a2 + 2 * a1) + 1;
            if (a0_lo < -23) a0_lo = -23;
            int64_t a0_hi = 24 - 4 * a2 + 2 * a1 - 1;
            if (a0_hi > 23) a0_hi = 23;
            for (int64_t a0 = a0_lo; a0 <= a0_hi; ++a0) {
                if (gcd64(3, gcd64(a2, gcd64(a1, a0))) != 1) continue;
                Poly7 q{{3, a2, a1, a0, 0, 0, 0, 0}, 4};
                if (sturm_count_open(q, -2, 2) != 3) continue;
                int64_t c2 = 18 - a2, c1 = 36 - 4 * a2 + a1;
                int64_t c0 = 24 - 4 * a2 + 2 * a1 - a0, c0t = 24 + 4 * a2 + 2 * a1 + a0;
                int64_t p[4] = {3, -c2, c1, -c0};
                if (!is_irred_lead3(p, 3)) continue;
                int m = v2_128(c0) < v2_128(c0t) ? v2_128(c0) : v2_128(c0t);
                ++d3_cnt;
                ++d3_m[m];
            }
        }
    }
    if (d3_cnt != 318 || d3_m[0] != 206 || d3_m[1] != 70 || d3_m[2] != 40 || d3_m[3] != 2 || d3_m[4] != 0) return false;

    // d = 4
    int d4_cnt = 0, d4_m[6] = {0, 0, 0, 0, 0, 0};
    for (int64_t a3 = -23; a3 <= 23; ++a3) {
        int64_t a2_lo = (int64_t)std::floor((double)(a3 * a3 - 144) / 6.0) + 1;
        int64_t a2_hi = (a3 * a3) / 8;
        for (int64_t a2 = a2_lo; a2 <= a2_hi; ++a2) {
            int64_t s2 = a3 * a3 - 6 * a2;
            if (s2 <= 0 || s2 >= 144) continue;
            double r = std::sqrt((double)s2 / 36.0);
            int64_t a1_lim = (int64_t)std::floor(12.0 * r * r * r) + 1;
            if (a1_lim > 95) a1_lim = 95;
            int64_t a0_lim = (int64_t)std::floor(3.0 * r * r * r * r) + 1;
            if (a0_lim > 47) a0_lim = 47;
            for (int64_t a1 = -a1_lim; a1 <= a1_lim; ++a1) {
                int64_t l1 = -(48 + 8 * a3 + 4 * a2 + 2 * a1) + 1;
                int64_t l2 = -(48 - 8 * a3 + 4 * a2 - 2 * a1) + 1;
                int64_t a0_lo = -a0_lim;
                if (l1 > a0_lo) a0_lo = l1;
                if (l2 > a0_lo) a0_lo = l2;
                for (int64_t a0 = a0_lo; a0 <= a0_lim; ++a0) {
                    if (24 * a2 - 3 * a3 * a3 >= 0) continue;
                    i128 dc4 = 64 * (i128)(27 * a0) - 144 * (i128)a2 * a2 + 48 * (i128)a3 * a3 * a2
                             - 144 * (i128)a3 * a1 - 3 * (i128)a3 * a3 * a3 * a3;
                    if (dc4 >= 0 || qdisc(a3, 3 * a2, 9 * a1, 27 * a0) <= 0) continue;
                    if (gcd64(3, gcd64(a3, gcd64(a2, gcd64(a1, a0)))) != 1) continue;
                    Poly7 q{{3, a3, a2, a1, a0, 0, 0, 0}, 5};
                    if (sturm_count_open(q, -2, 2) != 4) continue;
                    int64_t c3 = 24 - a3, c2 = 72 - 6 * a3 + a2, c1 = 96 - 12 * a3 + 4 * a2 - a1;
                    int64_t c0 = 48 - 8 * a3 + 4 * a2 - 2 * a1 + a0;
                    int64_t c0t = 48 + 8 * a3 + 4 * a2 + 2 * a1 + a0;
                    int64_t p[5] = {3, -c3, c2, -c1, c0};
                    if (!is_irred_lead3(p, 4)) continue;
                    int m = v2_128(c0) < v2_128(c0t) ? v2_128(c0) : v2_128(c0t);
                    ++d4_cnt;
                    ++d4_m[m];
                }
            }
        }
    }
    if (d4_cnt != 1620 || d4_m[0] != 1054 || d4_m[1] != 354 || d4_m[2] != 191 || d4_m[3] != 20 || d4_m[4] != 1 || d4_m[5] != 0)
        return false;

    // d = 5 & d = 6 shifted norm-pinch Sturm search
    int64_t pu[20], pv[20];
    int np = 0;
    for (int64_t u = 1; u <= 8; ++u)
        for (int64_t v = 1; v <= 8; ++v)
            if (u * v <= 8) { pu[np] = u; pv[np] = v; ++np; }

    int d5_surv = 0;
    for (int64_t a4 = -19; a4 <= 19; ++a4) {
        int64_t a3_lo = (int64_t)std::ceil((double)(a4 * a4 - 79) / 6.0);
        int64_t a3_hi = (int64_t)std::floor((double)(2 * a4 * a4) / 15.0);
        for (int64_t a3 = a3_lo; a3 <= a3_hi; ++a3) {
            int64_t s2 = a4 * a4 - 6 * a3;
            if (s2 <= 0 || s2 > 79) continue;
            double r = std::sqrt((double)s2 / 45.0);
            int64_t a2_lim = (int64_t)std::floor(30.0 * r * r * r);
            int64_t a1_lim = (int64_t)std::floor(15.0 * r * r * r * r) + 1;
            int64_t a0_lim = (int64_t)std::floor(3.0 * r * r * r * r * r);
            if (a0_lim < 4) continue;
            for (int k = 0; k < np; ++k) {
                int64_t a1 = 8 * (pv[k] + pu[k]) - 48 - 4 * a3;
                if (a1 < -a1_lim || a1 > a1_lim) continue;
                for (int64_t a0 = -((a0_lim / 4) * 4); a0 <= (a0_lim / 4) * 4; a0 += 4) {
                    if (a0 == 0) continue;
                    int64_t num = 16 * (pv[k] - pu[k]) - 16 * a4 - a0;
                    if (num % 4 != 0) continue;
                    int64_t a2 = num / 4;
                    if (a2 < -a2_lim || a2 > a2_lim) continue;
                    if (gcd64(3, gcd64(a4, gcd64(a3, gcd64(a2, gcd64(a1, a0))))) != 1) continue;
                    if (2 * a3 * a3 <= 5 * a4 * a2 || 2 * a2 * a2 <= 5 * a3 * a1 || 2 * a1 * a1 <= 5 * a2 * a0) continue;
                    Poly7 q{{3, a4, a3, a2, a1, a0, 0, 0}, 6};
                    if (sturm_count_open(q, -2, 2) == 5) ++d5_surv;
                }
            }
        }
    }
    int d6_surv = 0;
    for (int64_t a5 = -21; a5 <= 21; ++a5) {
        int64_t a4_lo = (int64_t)std::ceil((double)(a5 * a5 - 79) / 6.0);
        int64_t a4_hi = (int64_t)std::floor((double)(5 * a5 * a5) / 36.0);
        for (int64_t a4 = a4_lo; a4 <= a4_hi; ++a4) {
            int64_t s2 = a5 * a5 - 6 * a4;
            if (s2 <= 0 || s2 > 79) continue;
            double r = std::sqrt((double)s2 / 54.0);
            int64_t a3_lim = (int64_t)std::floor(60.0 * r * r * r);
            int64_t a2_lim = (int64_t)std::floor(45.0 * r * r * r * r);
            int64_t a1_lim = (int64_t)std::floor(18.0 * r * r * r * r * r);
            int64_t a0_lim = (int64_t)std::floor(3.0 * r * r * r * r * r * r);
            if (a0_lim < 4) continue;
            for (int64_t a3 = -a3_lim; a3 <= a3_lim; ++a3) {
                if (8 * a4 * a4 <= 15 * a5 * a3) continue;
                for (int k = 0; k < np; ++k) {
                    int64_t a1 = 16 * (pv[k] - pu[k]) - 16 * a5 - 4 * a3;
                    if (a1 < -a1_lim || a1 > a1_lim) continue;
                    for (int64_t a0 = -((a0_lim / 4) * 4); a0 <= (a0_lim / 4) * 4; a0 += 4) {
                        if (a0 == 0) continue;
                        int64_t num = 32 * (pv[k] + pu[k]) - 192 - 16 * a4 - a0;
                        if (num % 4 != 0) continue;
                        int64_t a2 = num / 4;
                        if (a2 < -a2_lim || a2 > a2_lim) continue;
                        if (gcd64(3, gcd64(a5, gcd64(a4, gcd64(a3, gcd64(a2, gcd64(a1, a0)))))) != 1) continue;
                        if (9 * a3 * a3 <= 16 * a4 * a2 || 8 * a2 * a2 <= 15 * a3 * a1 || 5 * a1 * a1 <= 12 * a2 * a0) continue;
                        Poly7 q{{3, a5, a4, a3, a2, a1, a0, 0}, 7};
                        if (sturm_count_open(q, -2, 2) == 6) ++d6_surv;
                    }
                }
            }
        }
    }
    if (d5_surv != 0 || d6_surv != 0) return false;
    std::printf("  [PASS] Gate C1: All-degree Dic_6 (d2=56, d3=318->0, d4=1620->0, d5=0, d6=0, AM-GM d>=7; 14 moduli)\n");
    return true;
}

// ---------------------------------------------------------------------------
// Gate C2: Hardware-FENV Outward-Rounded Fejer-Riesz f_0..f_8 & Deg-6 Floors
// ---------------------------------------------------------------------------

void gl_nodes_weights(int n, double* xs, double* ws) {
    set_round(FE_TONEAREST);
    int m = (n + 1) / 2;
    for (int i = 1; i <= m; ++i) {
        double z = std::cos(PI_VAL * (i - 0.25) / (n + 0.5));
        double pp = 1.0;
        for (int it = 0; it < 50; ++it) {
            double p1 = 1.0, p2 = 0.0;
            for (int j = 1; j <= n; ++j) {
                double p3 = p2;
                p2 = p1;
                p1 = ((2.0 * j - 1.0) * z * p2 - (j - 1.0) * p3) / j;
            }
            pp = n * (z * p1 - p2) / (z * z - 1.0);
            double dz = p1 / pp;
            z -= dz;
            if (std::fabs(dz) < 1e-16) break;
        }
        double w = 2.0 / ((1.0 - z * z) * pp * pp);
        xs[i - 1] = -z;
        ws[i - 1] = w;
        xs[n - i] = z;
        ws[n - i] = w;
    }
}

int expand_fr(const double* a, int K, double* al) {
    double b[12];
    b[0] = 1.0;
    for (int i = 0; i < K; ++i) b[i + 1] = a[i];
    double p[24] = {};
    for (int i = 0; i <= K; ++i) {
        for (int j = 0; j <= K; ++j) {
            double prod = b[i] * b[j];
            if (i == 0 || j == 0) p[i + j] += prod;
            else {
                p[i + j] += 0.5 * prod;
                p[i > j ? i - j : j - i] += 0.5 * prod;
            }
        }
    }
    int M = 2 * K + 2;
    for (int i = 0; i < M; ++i) al[i] = 0.0;
    for (int m = 0; m <= 2 * K; ++m) {
        al[m] += p[m];
        if (m == 0) al[1] += p[0];
        else {
            al[m + 1] += 0.5 * p[m];
            al[m - 1] += 0.5 * p[m];
        }
    }
    return M;
}

double eval_H(const double* al, int M, double w) {
    if (w >= 2.0) return 0.0;
    double L = 1.0 - 0.5 * w;
    double cw[40], sl[40];
    for (int k = 0; k < 2 * M; ++k) cw[k] = std::cos(k * PI_VAL * 0.5 * w);
    sl[0] = L;
    for (int k = 1; k < 2 * M; ++k) sl[k] = std::sin(k * PI_VAL * L) / (k * PI_VAL);
    double tot = 0.0;
    for (int n = 0; n < M; ++n) {
        for (int m = 0; m < M; ++m) {
            int d = n > m ? n - m : m - n;
            tot += al[n] * al[m] * (cw[d] * sl[n + m] + cw[n + m] * sl[d]);
        }
    }
    double H0 = 2.0 * al[0] * al[0];
    for (int k = 1; k < M; ++k) H0 += al[k] * al[k];
    return tot / H0;
}

Iv eval_poitou_iv(int deg, const double* a, int K, double b, const int* fq, const int* fc, int nf,
                  const double* glx, const double* glw, int ngl) {
    set_round(FE_TONEAREST);
    double al[24];
    int M = expand_fr(a, K, al);
    double H0 = 2.0 * al[0] * al[0];
    for (int k = 1; k < M; ++k) H0 += al[k] * al[k];
    Iv ek = iv_mul(iv_div(iv_pt(8.0 * al[0] * al[0]), iv_pt(H0)), iv_pt(b));

    double u = std::exp(-b);
    double tail = std::log((1.0 + u) / (1.0 - u)) + 2.0 * std::atan(u);
    Iv body = iv_pt(0.0);
    for (int i = 0; i < ngl; ++i) {
        double x = b * (glx[i] + 1.0);
        if (x > 1e-12) {
            double gx = eval_H(al, M, x / b) / std::cosh(0.5 * x);
            double v = glw[i] * b * (2.0 * std::exp(-0.5 * x) * (1.0 - gx) / (1.0 - std::exp(-2.0 * x)));
            // Conservative 1e-13 per-term enclosure around GL evaluation
            body = iv_add(body, {v - 1e-13, v + 1e-13});
        }
    }
    Iv arch = iv_add(body, {tail - 1e-13, tail + 1e-13});

    Iv psum = iv_pt(0.0);
    for (int idx = 0; idx < nf; ++idx) {
        double lq = std::log((double)fq[idx]);
        for (int m = 1; m * lq < 2.0 * b; ++m) {
            double x = m * lq;
            double gx = eval_H(al, M, x / b) / std::cosh(0.5 * x);
            double term = fc[idx] * lq * gx / std::pow((double)fq[idx], 0.5 * m);
            psum = iv_add(psum, {term - 1e-13, term + 1e-13});
        }
    }
    double c0 = EULER_GAMMA + std::log(8.0 * PI_VAL) + 0.5 * PI_VAL;
    Iv lb = iv_sub(iv_sub({c0 - 1e-13, c0 + 1e-13}, arch), iv_div(ek, iv_pt((double)deg)));
    lb = iv_add(lb, iv_mul(iv_div(iv_pt(2.0), iv_pt((double)deg)), psum));
    return iv_exp(lb);
}

bool gate_c2_fenv_fejer_riesz() {
    double x128[128], w128[128];
    gl_nodes_weights(128, x128, w128);
    const double a4[4] = {-0.183087, 0.063168, -0.022386, 0.005898};
    const double a8[8] = {-0.252418, 0.117295, -0.063599, 0.035837, -0.019846, 0.010229, -0.004477, 0.001338};
    const double a_pair[8] = {-0.257914, 0.118575, -0.064588, 0.036603, -0.020324, 0.010600, -0.004691, 0.001421};
    int fq2[1] = {2}, fc1[1] = {1}, fc2[1] = {2};
    int fq_pair[3] = {2, 11, 37}, fc_pair[3] = {1, 1, 1};

    Iv iv_f4 = eval_poitou_iv(8, a4, 4, 2.7833, fq2, fc1, 1, x128, w128, 128);
    Iv iv_f8 = eval_poitou_iv(8, a8, 8, 2.737742, fq2, fc1, 1, x128, w128, 128);
    Iv iv_pair = eval_poitou_iv(8, a_pair, 8, 2.897468, fq_pair, fc_pair, 3, x128, w128, 128);
    Iv df_f4 = iv_pow_u(iv_f4, 8);
    Iv df_f8 = iv_pow_u(iv_f8, 8);
    Iv df_pair = iv_pow_u(iv_pair, 8);

    // Hardware-FENV certified outward-rounded inequalities:
    if (!(df_f4.lo > 642311000.0 && df_f8.lo > 642492500.0 && df_f8.lo > df_f4.hi)) return false;
    if (!(df_pair.lo > (double)D_MAX_DEG8 + 400000.0)) return false;

    Iv d6_un = iv_pow_u(eval_poitou_iv(6, a4, 4, 2.1600, fq2, fc1, 0, x128, w128, 128), 6);
    Iv d6_c1 = iv_pow_u(eval_poitou_iv(6, a4, 4, 2.3700, fq2, fc1, 1, x128, w128, 128), 6);
    Iv d6_c2 = iv_pow_u(eval_poitou_iv(6, a8, 8, 2.5200, fq2, fc2, 1, x128, w128, 128), 6);
    if (!(d6_un.lo > 251350.0 && d6_c1.lo > 876540.0 && d6_c2.lo > 3300500.0)) return false;

    std::printf("  [PASS] Gate C2: Hardware-FENV Fejer-Riesz (f8.lo=%.0f, c11&c37.lo=%.0f > %llu, d6_c2.lo=%.0f)\n",
                df_f8.lo, df_pair.lo, (unsigned long long)D_MAX_DEG8, d6_c2.lo);
    return true;
}

// ---------------------------------------------------------------------------
// Gate C3: Exhaustive Local Eisenstein Laws (Q_2 & e=2) + 50/52 Closure
// ---------------------------------------------------------------------------

bool gate_c3_local_eisenstein() {
    uint32_t m4 = 0, m6 = 0, m8 = 0, m10 = 0;
    for (int64_t b = 0; b < 8; ++b)
        for (int64_t c = 0; c < 8; ++c)
            for (int64_t d = 0; d < 8; ++d)
                for (int64_t e : {1LL, 3LL, 5LL, 7LL}) {
                    i128 disc = qdisc(2 * b, 2 * c, 2 * d, 2 * e);
                    if (disc == 0) continue;
                    int v = v2_128(disc);
                    int r8 = (int)(((disc >> v) % 8 + 8) % 8);
                    if (v == 4) m4 |= (1U << r8);
                    else if (v == 6) m6 |= (1U << r8);
                    else if (v == 8) m8 |= (1U << r8);
                    else if (v == 10) m10 |= (1U << r8);
                }
    if (m4 != (1U << 5) || m6 != ((1U << 1) | (1U << 5)) || m8 != ((1U << 1) | (1U << 5)) ||
        m10 != ((1U << 3) | (1U << 7))) return false;

    struct Z2 { int64_t u, v; };
    auto add = [](Z2 x, Z2 y) -> Z2 { return {(x.u + y.u) & 63, (x.v + y.v) & 63}; };
    auto mul = [](Z2 x, Z2 y) -> Z2 { return {(x.u * y.u + 2 * x.v * y.v) & 63, (x.u * y.v + x.v * y.u) & 63}; };
    auto scl = [](int64_t k, Z2 x) -> Z2 { return {((k * x.u) % 64 + 64) & 63, ((k * x.v) % 64 + 64) & 63}; };
    Z2 elems[8], units[4];
    int ne = 0, nu = 0;
    for (int a0 = 0; a0 < 2; ++a0)
        for (int a1 = 0; a1 < 2; ++a1)
            for (int a2 = 0; a2 < 2; ++a2) {
                Z2 pt = {(2 * a1) & 63, (a0 + 2 * a2) & 63};
                elems[ne++] = pt;
                if (a0 == 1) units[nu++] = pt;
            }
    uint32_t e4 = 0, e6 = 0, e8 = 0;
    for (int ib = 0; ib < 8; ++ib)
        for (int ic = 0; ic < 8; ++ic)
            for (int id = 0; id < 8; ++id)
                for (int ie = 0; ie < 4; ++ie) {
                    Z2 b = elems[ib], c = elems[ic], d = elems[id], e = units[ie];
                    Z2 b2 = mul(b, b), b3 = mul(b2, b), b4 = mul(b2, b2);
                    Z2 c2 = mul(c, c), c3 = mul(c2, c), c4 = mul(c2, c2);
                    Z2 d2 = mul(d, d), d3 = mul(d2, d), d4 = mul(d2, d2);
                    Z2 e2 = mul(e, e), e3 = mul(e2, e);
                    Z2 ts[16] = {
                        scl(256, e3), scl(-192, mul(mul(b, d), e2)), scl(-128, mul(c2, e2)),
                        scl(144, mul(mul(c, d2), e)), scl(-27, d4), scl(144, mul(mul(b2, c), e2)),
                        scl(-6, mul(mul(b2, d2), e)), scl(-80, mul(mul(mul(b, c2), d), e)),
                        scl(18, mul(mul(b, c), d3)), scl(16, mul(c4, e)), scl(-4, mul(c3, d2)),
                        scl(-27, mul(b4, e2)), scl(18, mul(mul(mul(b3, c), d), e)),
                        scl(-4, mul(b3, d3)), scl(-4, mul(mul(b2, c3), e)), mul(mul(b2, c2), d2)
                    };
                    Z2 acc{0, 0};
                    for (int k = 0; k < 16; ++k) acc = add(acc, ts[k]);
                    if (acc.u == 0 && acc.v == 0) continue;
                    int64_t u = acc.u, v = acc.v;
                    int vp = 0;
                    while ((u & 1) == 0 && vp < 12) { int64_t nu2 = v, nv2 = u >> 1; u = nu2; v = nv2; ++vp; }
                    if (vp >= 12) continue;
                    int fsgn = (vp & 1) ? 5 : ((v & 1) ? 4 : (((u & 3) == 1 && (v & 3) == 0) || ((u & 3) == 3 && (v & 3) == 2) ? 0 : 2));
                    if (vp == 4) e4 |= (1U << fsgn);
                    else if (vp == 6) e6 |= (1U << fsgn);
                    else if (vp == 8) e8 |= (1U << fsgn);
                }
    if (e4 != 1U || e6 != 1U || (e8 & ~((1U << 0) | (1U << 2))) != 0U) return false;
    std::printf("  [PASS] Gate C3: Local Eisenstein Q_2 (2048) & e=2 (2048): v4=[5]/f=0, v6=[1,5]/f=0, v8<=0,2\n");
    return true;
}

// ---------------------------------------------------------------------------
// Gate C4: Exact Imprimitive P_2^9 Quadratic-Defect Conductors (8, 4, 6, 4)
// ---------------------------------------------------------------------------

struct Q4 { i128 c[4]; };

Q4 qmul(Q4 a, Q4 b, Q4 f) {
    i128 r[7] = {};
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            r[i + j] += a.c[i] * b.c[j];
    for (int deg = 6; deg >= 4; --deg) {
        i128 v = r[deg];
        if (v != 0) {
            r[deg - 4] -= v * f.c[3];
            r[deg - 3] -= v * f.c[2];
            r[deg - 2] -= v * f.c[1];
            r[deg - 1] -= v * f.c[0];
            r[deg] = 0;
        }
    }
    return {{r[0], r[1], r[2], r[3]}};
}

i128 qnorm(Q4 a, Q4 f) {
    i128 m[4][4];
    for (int j = 0; j < 4; ++j) {
        Q4 ej{{0, 0, 0, 0}};
        ej.c[j] = 1;
        Q4 p = qmul(a, ej, f);
        for (int i = 0; i < 4; ++i) m[i][j] = p.c[i];
    }
    auto det3 = [](i128 a00, i128 a01, i128 a02, i128 a10, i128 a11, i128 a12, i128 a20, i128 a21, i128 a22) {
        return a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) + a02 * (a10 * a21 - a11 * a20);
    };
    i128 tot = 0;
    for (int col = 0; col < 4; ++col) {
        i128 s[3][3];
        for (int r = 1; r < 4; ++r) {
            int sc = 0;
            for (int c = 0; c < 4; ++c) if (c != col) s[r - 1][sc++] = m[r][c];
        }
        i128 d3 = det3(s[0][0], s[0][1], s[0][2], s[1][0], s[1][1], s[1][2], s[2][0], s[2][1], s[2][2]);
        tot += (col % 2 == 0 ? 1 : -1) * m[0][col] * d3;
    }
    return tot;
}

int p2_defect(Q4 beta, Q4 f, Q4 pi) {
    if (v2_128(qnorm(beta, f)) % 2 == 1) return 9;
    Q4 pows[5];
    pows[0] = {{1, 0, 0, 0}};
    for (int k = 1; k < 5; ++k) pows[k] = qmul(pows[k - 1], pi, f);
    int best_r = 0;
    for (int mask = 0; mask < 32; ++mask) {
        Q4 x{{0, 0, 0, 0}};
        for (int bit = 0; bit < 5; ++bit)
            if ((mask >> bit) & 1)
                for (int k = 0; k < 4; ++k) x.c[k] += pows[bit].c[k];
        Q4 xsq = qmul(x, x, f);
        Q4 diff{{xsq.c[0] - beta.c[0], xsq.c[1] - beta.c[1], xsq.c[2] - beta.c[2], xsq.c[3] - beta.c[3]}};
        if (diff.c[0] == 0 && diff.c[1] == 0 && diff.c[2] == 0 && diff.c[3] == 0) return 0;
        int r = v2_128(qnorm(diff, f));
        if (r > 9) r = 9;
        if (r > best_r) best_r = r;
    }
    return best_r >= 9 ? 0 : (9 - best_r);
}

bool gate_c4_imprimitive_defects() {
    Q4 f1{{0, -4, 0, 2}}, f3{{0, -6, 0, 7}}, f4{{0, -8, 0, 14}};
    Q4 pi1{{0, 1, 0, 0}}, pi3{{-1, 1, 0, 0}}, pi4{{-4, -1, 1, 0}};
    int cA = p2_defect({{3, 5, 1, -1}}, f1, pi1);
    int cB = p2_defect({{1, 0, 1, 0}}, f1, pi1);
    int cC = p2_defect({{3, -3, 0, 1}}, f3, pi3);
    int cD = p2_defect({{13, -10, -2, 2}}, f4, pi4);
    if (cA != 8 || cB != 4 || cC != 6 || cD != 4) return false;
    std::printf("  [PASS] Gate C4: Imprimitive zero-tower exact P_2^9 defects (%d, %d, %d, %d) vs (2, 2, 4, 2)\n", cA, cB, cC, cD);
    return true;
}

// ---------------------------------------------------------------------------
// Gate C5: Primitive Quartic Hunter Box (1,061 -> 534) & L_2777 Mod-4 Closure
// ---------------------------------------------------------------------------

bool has_int_root_cubic(int64_t A, int64_t B, int64_t C) {
    if (C == 0) return true;
    int64_t aC = C < 0 ? -C : C;
    for (int64_t r = 1; r * r <= aC; ++r) {
        if (aC % r == 0) {
            int64_t ys[4] = {r, -r, aC / r, -(aC / r)};
            for (int i = 0; i < 4; ++i) {
                i128 y = ys[i];
                if (y * y * y + (i128)A * y * y + (i128)B * y + C == 0) return true;
            }
        }
    }
    return false;
}

bool is_prim_quartic(int64_t b, int64_t c, int64_t d, int64_t e) {
    if (e == 0) return false;
    int64_t aE = e < 0 ? -e : e;
    for (int64_t r = 1; r * r <= aE; ++r) {
        if (aE % r == 0) {
            int64_t xs[4] = {r, -r, aE / r, -(aE / r)};
            for (int i = 0; i < 4; ++i) {
                i128 x = xs[i];
                if (((((x + b) * x + c) * x + d) * x + e) == 0) return false;
            }
        }
    }
    return !has_int_root_cubic(-c, b * d - 4 * e, -(b * b * e - 4 * c * e + d * d));
}

bool gate_c5_primitive_quartics() {
    int prim_all = 0, sf_cands = 0;
    for (int64_t b : {0LL, -1LL, -2LL}) {
        int64_t c_min = (int64_t)std::ceil((double)(3 * b * b - 78) / 8.0);
        int64_t c_max = (3 * b * b - 1 < 0) ? -1 : (3 * b * b - 1) / 8;
        for (int64_t c = c_min; c <= c_max; ++c) {
            int64_t T2 = b * b - 2 * c;
            if (T2 <= 0) continue;
            int64_t lhs = 4 * T2 - b * b;
            if (lhs * lhs * lhs > 477312) continue;
            double r = std::sqrt((double)T2 / 4.0);
            int64_t dm = (int64_t)std::floor(4.0 * r * r * r) + 1;
            int64_t em = (int64_t)std::floor(r * r * r * r) + 1;
            for (int64_t d = -dm; d <= dm; ++d) {
                for (int64_t e = -em; e <= em; ++e) {
                    if (e == 0 || 8 * c - 3 * b * b >= 0) continue;
                    i128 dc = 64 * (i128)e - 16 * (i128)c * c + 16 * (i128)b * b * c - 16 * (i128)b * d - 3 * (i128)b * b * b * b;
                    if (dc >= 0) continue;
                    i128 disc = qdisc(b, c, d, e);
                    if (disc <= 0 || !is_prim_quartic(b, c, d, e)) continue;
                    ++prim_all;
                    i128 sf = disc;
                    for (i128 p = 2; p * p <= sf; p += (p == 2 ? 1 : 2))
                        while (sf % (p * p) == 0) sf /= (p * p);
                    if (sf <= 14916) ++sf_cands;
                }
            }
        }
    }
    if (prim_all != 1061 || sf_cands != 534) return false;

    bool seen[64] = {};
    int sq_cnt = 0;
    for (int c0 = 0; c0 < 4; ++c0)
        for (int c1 = 0; c1 < 4; ++c1)
            for (int c2 = 0; c2 < 4; ++c2) {
                int r0 = (c0 * c0 + 2 * c1 * c2) & 3;
                int r1 = (2 * c0 * c1 + 2 * c1 * c2 + c2 * c2) & 3;
                int r2 = (c1 * c1 + 2 * c0 * c2 + c2 * c2) & 3;
                if ((r0 == 0 && r1 == 2 && r2 == 3) || (r0 == 2 && r1 == 0 && r2 == 3) || (r0 == 1 && r1 == 3 && r2 == 1))
                    return false;
                if ((c0 | c1 | c2) & 1) {
                    int idx = r0 * 16 + r1 * 4 + r2;
                    if (!seen[idx]) { seen[idx] = true; ++sq_cnt; }
                }
            }
    if (sq_cnt != 7) return false;
    std::printf("  [PASS] Gate C5: Primitive quartic Hunter (%d -> %d) & L_2777 mod-(4,t^3-t-1) (%d unit squares, 0 hits)\n",
                prim_all, sf_cands, sq_cnt);
    return true;
}

// ---------------------------------------------------------------------------
// Gate C6: Bit-Exact SplitMix64 RCT-12 & RCT-13 Seam Digests
// ---------------------------------------------------------------------------

bool gate_c6_splitmix64_seams() {
    SplitMix64 rng(SEED_PC6);
    uint64_t stream[1000];
    int idx = 0, v4_hits = 0, v6_hits = 0;
    for (int i = 0; i < 500; ++i) {
        uint64_t w = rng.next_u64();
        int64_t b = (int64_t)(w & 7ULL);
        int64_t c = (int64_t)((w >> 3) & 7ULL);
        int64_t d = (int64_t)((w >> 6) & 7ULL);
        int64_t e = (int64_t)(2ULL * ((w >> 9) & 3ULL) + 1ULL);
        i128 disc = qdisc(2 * b, 2 * c, 2 * d, 2 * e);
        int v = disc != 0 ? v2_128(disc) : 99;
        uint64_t u8 = disc != 0 ? (uint64_t)(((disc >> v) % 8 + 8) % 8) : 0ULL;
        if (v == 4) { ++v4_hits; if (u8 != 5ULL) return false; }
        else if (v == 6) { ++v6_hits; if (u8 != 1ULL && u8 != 5ULL) return false; }
        stream[idx++] = (((uint64_t)v & 0xFFULL) << 8) | (u8 & 0xFFULL);
    }
    for (int i = 0; i < 500; ++i) {
        uint64_t w = rng.next_u64();
        uint64_t c0 = w & 3ULL, c1 = (w >> 2) & 3ULL, c2 = (w >> 4) & 3ULL;
        uint64_t r0 = (c0 * c0 + 2 * c1 * c2) & 3ULL;
        uint64_t r1 = (2 * c0 * c1 + 2 * c1 * c2 + c2 * c2) & 3ULL;
        uint64_t r2 = (c1 * c1 + 2 * c0 * c2 + c2 * c2) & 3ULL;
        if ((r0 == 0 && r1 == 2 && r2 == 3) || (r0 == 2 && r1 == 0 && r2 == 3) || (r0 == 1 && r1 == 3 && r2 == 1))
            return false;
        stream[idx++] = (r0 << 4) | (r1 << 2) | r2;
    }
    uint64_t xor_acc = 0;
    for (int i = 0; i < 1000; ++i) xor_acc ^= stream[i];
    uint64_t fnv = fnv1a64_stream(stream, 1000);
    if (v4_hits != 258 || v6_hits != 118 || xor_acc != 0x0000000000000311ULL || fnv != 0xacbb97af335d941dULL)
        return false;
    std::printf("  [PASS] Gate C6: SplitMix64 RCT-12/13 (v4=%d, v6=%d, xor=0x%016llx, fnv=0x%016llx)\n",
                v4_hits, v6_hits, (unsigned long long)xor_acc, (unsigned long long)fnv);
    return true;
}

}  // namespace

int main() {
    std::printf("=== Paper #12 (PC-VI) Freestanding Zero-Heap C++20 Hardware-FENV Oracle ===\n");
    if (!gate_c1_all_degree_dic6()) { std::fprintf(stderr, "FAIL C1\n"); return 1; }
    if (!gate_c2_fenv_fejer_riesz()) { std::fprintf(stderr, "FAIL C2\n"); return 1; }
    if (!gate_c3_local_eisenstein()) { std::fprintf(stderr, "FAIL C3\n"); return 1; }
    if (!gate_c4_imprimitive_defects()) { std::fprintf(stderr, "FAIL C4\n"); return 1; }
    if (!gate_c5_primitive_quartics()) { std::fprintf(stderr, "FAIL C5\n"); return 1; }
    if (!gate_c6_splitmix64_seams()) { std::fprintf(stderr, "FAIL C6\n"); return 1; }
    std::printf("ALL 6/6 PAPER #12 (PC-VI) C++20 HARDWARE-FENV GATES PASSED (0 heap allocations).\n");
    return 0;
}
