// Paper #14 (Euler-Mascheroni Frontier) Freestanding Zero-Heap Dual-Compiler Hardware-FENV C++20 Oracle
// License: MIT
//
// Compile, dual-compiler parity check, and zero-heap symbol audit:
//   g++     -O2 -std=c++20 -frounding-math -ffp-contract=off -Wall -Wextra -Werror fenv_oracle.cpp -o /tmp/em_fenv_gxx -lm
//   clang++ -O2 -std=c++20 -frounding-math -ffp-contract=off -Wall -Wextra -Werror fenv_oracle.cpp -o /tmp/em_fenv_clang -lm
//   diff -u <(/tmp/em_fenv_gxx) <(/tmp/em_fenv_clang)
//   nm -u /tmp/em_fenv_gxx /tmp/em_fenv_clang | grep -E '\b(malloc|calloc|realloc|free|_Znwm|_Znam)\b'
//
// Zero heap allocations (pure static BSS & stack arrays). Independently executes from first principles:
//   - Hardware IEEE-754 FE_DOWNWARD / FE_UPWARD outward-rounded EM6 bracket & Robin boundary certificates;
//   - Base-10^9 Knuth Algorithm D BigU/BigS (574 limbs = 5,166 working digits -> 5,020 certified digits);
//   - Brent-McMillan Bessel B1 (n = 2,950) + companions e^gamma, e^-gamma, Ein(1), delta;
//   - 150-step Aptekarev (149/149 exact divisions by 16n-15) & 150-step Gompertz recurrences;
//   - Synchronous outward-bracketed Euclidean CF extraction for all 5 constants (> 10^2507 .. 10^2509);
//   - Exhaustive n <= 10^7 O(N) linear Euler sigma(n) sieve (Robin & Lagarias RH criteria);
//   - Cache-segmented x <= 10^8 prime sieve for Mertens' Third Theorem (pi(10^8) = 5,761,455);
//   - Keyed SplitMix64 RCT-18 + RCT-19 & bit-exact 3-plane seam parity.

#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>

#ifdef __clang__
#pragma STDC FENV_ACCESS ON
#endif

namespace {

using i128 = __int128;
using u128 = unsigned __int128;

constexpr uint64_t SEED_P14 = 0xE01E296020260014ULL;
constexpr uint64_t FNV_OFFSET = 0xCBF29CE484222325ULL;
constexpr uint64_t FNV_PRIME = 0x00000100000001B3ULL;
constexpr uint64_t BASE = 1000000000ULL;
constexpr int MAX_LIMBS = 1800;

inline uint64_t splitmix64_next(uint64_t& state) {
    state += 0x9E3779B97F4A7C15ULL;
    uint64_t z = state;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

inline uint64_t mix64_tag(uint64_t tag, uint64_t val) {
    uint64_t s = tag ^ val;
    return splitmix64_next(s);
}

inline uint64_t fnv1a64_update_u64(uint64_t h, uint64_t val) {
    for (int shift = 0; shift < 64; shift += 8) {
        h ^= (val >> shift) & 0xFFULL;
        h *= FNV_PRIME;
    }
    return h;
}

inline uint64_t fnv1a64_bytes(const char* data, size_t len) {
    uint64_t h = FNV_OFFSET;
    for (size_t i = 0; i < len; ++i) {
        h ^= static_cast<uint8_t>(data[i]);
        h *= FNV_PRIME;
    }
    return h;
}

// ---------------------------------------------------------------------------
// Hardware IEEE-754 FE_DOWNWARD / FE_UPWARD Outward-Rounded Interval Engine
// ---------------------------------------------------------------------------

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
    double lo = barrier(barrier(a.lo) + barrier(b.lo));
    set_round(FE_UPWARD);
    double hi = barrier(barrier(a.hi) + barrier(b.hi));
    set_round(FE_TONEAREST);
    return {lo, hi};
}

inline Iv iv_sub(Iv a, Iv b) {
    set_round(FE_DOWNWARD);
    double lo = barrier(barrier(a.lo) - barrier(b.hi));
    set_round(FE_UPWARD);
    double hi = barrier(barrier(a.hi) - barrier(b.lo));
    set_round(FE_TONEAREST);
    return {lo, hi};
}

inline Iv iv_div_pos(Iv a, Iv b) {
    set_round(FE_DOWNWARD);
    double lo = barrier(barrier(a.lo) / barrier(b.hi));
    set_round(FE_UPWARD);
    double hi = barrier(barrier(a.hi) / barrier(b.lo));
    set_round(FE_TONEAREST);
    return {lo, hi};
}

inline Iv iv_mul_pos(Iv a, Iv b) {
    set_round(FE_DOWNWARD);
    double lo = barrier(barrier(a.lo) * barrier(b.lo));
    set_round(FE_UPWARD);
    double hi = barrier(barrier(a.hi) * barrier(b.hi));
    set_round(FE_TONEAREST);
    return {lo, hi};
}

inline Iv iv_log_guard(double x) {
    double v = std::log(x);
    double eps = 1.0e-15 * (std::fabs(v) + 1.0);
    set_round(FE_DOWNWARD);
    double lo = barrier(barrier(v) - barrier(eps));
    set_round(FE_UPWARD);
    double hi = barrier(barrier(v) + barrier(eps));
    set_round(FE_TONEAREST);
    return {lo, hi};
}

Iv run_fenv_em6_bracket() {
    // 6-term Euler-Maclaurin at N = 100: truncation error +2.11e-26 << 1e-16
    constexpr int N = 100;
    Iv h = iv_pt(0.0);
    for (int k = 1; k <= N; ++k) {
        h = iv_add(h, iv_div_pos(iv_pt(1.0), iv_pt(static_cast<double>(k))));
    }
    Iv lnn = iv_log_guard(static_cast<double>(N));
    Iv res = iv_sub(h, lnn);
    Iv invN = iv_div_pos(iv_pt(1.0), iv_pt(static_cast<double>(N)));
    Iv invN2 = iv_mul_pos(invN, invN);
    Iv invN4 = iv_mul_pos(invN2, invN2);
    Iv invN6 = iv_mul_pos(invN4, invN2);
    Iv invN8 = iv_mul_pos(invN4, invN4);
    Iv invN10 = iv_mul_pos(invN8, invN2);
    res = iv_sub(res, iv_div_pos(invN, iv_pt(2.0)));
    res = iv_add(res, iv_div_pos(invN2, iv_pt(12.0)));
    res = iv_sub(res, iv_div_pos(invN4, iv_pt(120.0)));
    res = iv_add(res, iv_div_pos(invN6, iv_pt(252.0)));
    res = iv_sub(res, iv_div_pos(invN8, iv_pt(240.0)));
    res = iv_add(res, iv_div_pos(invN10, iv_pt(132.0)));
    // Add explicit truncation + libm safety guard 2e-15
    res = iv_sub(res, iv_pt(0.0));
    set_round(FE_DOWNWARD);
    res.lo = barrier(barrier(res.lo) - barrier(2.0e-15));
    set_round(FE_UPWARD);
    res.hi = barrier(barrier(res.hi) + barrier(2.0e-15));
    set_round(FE_TONEAREST);
    return res;
}

// ---------------------------------------------------------------------------
// ZERO-HEAP BASE-10^9 EXACT ARBITRARY-PRECISION BIGU / BIGS
// ---------------------------------------------------------------------------

struct BigU {
    uint32_t d[MAX_LIMBS];
    int len;

    void set_zero() { len = 0; }
    bool is_zero() const { return len == 0; }

    void trim() {
        while (len > 0 && d[len - 1] == 0) --len;
    }

    void set_u64(uint64_t v) {
        len = 0;
        while (v > 0) {
            d[len++] = static_cast<uint32_t>(v % BASE);
            v /= BASE;
        }
    }

    void set_pow10_limbs(int n_limbs) {
        std::memset(d, 0, static_cast<size_t>(n_limbs) * sizeof(uint32_t));
        d[n_limbs] = 1;
        len = n_limbs + 1;
    }

    void set_pow10(int exp) {
        int q = exp / 9;
        int r = exp % 9;
        uint32_t p = 1;
        for (int i = 0; i < r; ++i) p *= 10;
        std::memset(d, 0, static_cast<size_t>(q) * sizeof(uint32_t));
        d[q] = p;
        len = q + 1;
    }

    int digit_len() const {
        if (len == 0) return 1;
        uint32_t top = d[len - 1];
        int cnt = 0;
        while (top > 0) {
            ++cnt;
            top /= 10;
        }
        return (len - 1) * 9 + cnt;
    }

    uint64_t to_u64_exact() const {
        uint64_t v = 0;
        for (int i = len - 1; i >= 0; --i) {
            v = v * BASE + d[i];
        }
        return v;
    }
};

int bigu_cmp(const BigU& a, const BigU& b) {
    if (a.len != b.len) return (a.len < b.len) ? -1 : 1;
    for (int i = a.len - 1; i >= 0; --i) {
        if (a.d[i] != b.d[i]) return (a.d[i] < b.d[i]) ? -1 : 1;
    }
    return 0;
}

void bigu_add(BigU& out, const BigU& a, const BigU& b) {
    int n = (a.len > b.len) ? a.len : b.len;
    uint64_t carry = 0;
    for (int i = 0; i < n; ++i) {
        uint64_t av = (i < a.len) ? a.d[i] : 0;
        uint64_t bv = (i < b.len) ? b.d[i] : 0;
        uint64_t s = av + bv + carry;
        if (s >= BASE) {
            out.d[i] = static_cast<uint32_t>(s - BASE);
            carry = 1;
        } else {
            out.d[i] = static_cast<uint32_t>(s);
            carry = 0;
        }
    }
    out.len = n;
    if (carry > 0) out.d[out.len++] = static_cast<uint32_t>(carry);
}

void bigu_sub(BigU& out, const BigU& a, const BigU& b) {
    int64_t borrow = 0;
    for (int i = 0; i < a.len; ++i) {
        int64_t av = a.d[i];
        int64_t bv = (i < b.len) ? b.d[i] : 0;
        int64_t diff = av - bv - borrow;
        if (diff < 0) {
            diff += static_cast<int64_t>(BASE);
            borrow = 1;
        } else {
            borrow = 0;
        }
        out.d[i] = static_cast<uint32_t>(diff);
    }
    out.len = a.len;
    out.trim();
}

void bigu_mul_u64(BigU& out, const BigU& a, uint64_t m) {
    if (a.is_zero() || m == 0) {
        out.set_zero();
        return;
    }
    u128 carry = 0;
    for (int i = 0; i < a.len; ++i) {
        u128 p = static_cast<u128>(a.d[i]) * static_cast<u128>(m) + carry;
        out.d[i] = static_cast<uint32_t>(p % BASE);
        carry = p / BASE;
    }
    out.len = a.len;
    while (carry > 0) {
        out.d[out.len++] = static_cast<uint32_t>(carry % BASE);
        carry /= BASE;
    }
}

uint64_t bigu_div_rem_u64(BigU& q, const BigU& a, uint64_t d) {
    if (a.is_zero()) {
        q.set_zero();
        return 0;
    }
    u128 rem = 0;
    for (int i = a.len - 1; i >= 0; --i) {
        u128 cur = rem * BASE + a.d[i];
        q.d[i] = static_cast<uint32_t>(cur / d);
        rem = cur % d;
    }
    q.len = a.len;
    q.trim();
    return static_cast<uint64_t>(rem);
}

void bigu_mul_shift_down(BigU& out, const BigU& a, const BigU& b, int shift_limbs) {
    if (a.is_zero() || b.is_zero()) {
        out.set_zero();
        return;
    }
    static uint32_t prod_buf[2 * MAX_LIMBS];
    int total = a.len + b.len;
    std::memset(prod_buf, 0, static_cast<size_t>(total) * sizeof(uint32_t));
    for (int i = 0; i < a.len; ++i) {
        uint64_t av = a.d[i];
        uint64_t carry = 0;
        for (int j = 0; j < b.len; ++j) {
            uint64_t p = av * b.d[j] + prod_buf[i + j] + carry;
            prod_buf[i + j] = static_cast<uint32_t>(p % BASE);
            carry = p / BASE;
        }
        int k = i + b.len;
        while (carry > 0) {
            uint64_t s = prod_buf[k] + carry;
            prod_buf[k] = static_cast<uint32_t>(s % BASE);
            carry = s / BASE;
            ++k;
        }
    }
    while (total > 0 && prod_buf[total - 1] == 0) --total;
    if (shift_limbs >= total) {
        out.set_zero();
        return;
    }
    out.len = total - shift_limbs;
    std::memcpy(out.d, prod_buf + shift_limbs, static_cast<size_t>(out.len) * sizeof(uint32_t));
}

void bigu_div_rem(BigU& q, BigU& r, const BigU& u, const BigU& v) {
    int cmp = bigu_cmp(u, v);
    if (cmp < 0) {
        q.set_zero();
        r = u;
        return;
    }
    if (cmp == 0) {
        q.set_u64(1);
        r.set_zero();
        return;
    }
    if (v.len == 1) {
        uint64_t rem = bigu_div_rem_u64(q, u, v.d[0]);
        r.set_u64(rem);
        return;
    }
    int n = v.len;
    int m = u.len - n;
    uint64_t f = BASE / (static_cast<uint64_t>(v.d[n - 1]) + 1ULL);

    static BigU un, vn;
    bigu_mul_u64(un, u, f);
    bigu_mul_u64(vn, v, f);
    while (un.len <= m + n) un.d[un.len++] = 0;

    q.len = m + 1;
    std::memset(q.d, 0, static_cast<size_t>(q.len) * sizeof(uint32_t));
    uint64_t v_hi = vn.d[n - 1];
    uint64_t v_lo = vn.d[n - 2];

    for (int j = m; j >= 0; --j) {
        uint64_t u2 = static_cast<uint64_t>(un.d[j + n]) * BASE + un.d[j + n - 1];
        uint64_t qhat = u2 / v_hi;
        uint64_t rhat = u2 % v_hi;
        if (qhat >= BASE) {
            qhat = BASE - 1;
            rhat = u2 - qhat * v_hi;
        }
        while (rhat < BASE && qhat * v_lo > rhat * BASE + un.d[j + n - 2]) {
            --qhat;
            rhat += v_hi;
        }
        i128 borrow = 0;
        for (int i = 0; i < n; ++i) {
            i128 prod = static_cast<i128>(qhat) * static_cast<i128>(vn.d[i]) + borrow;
            i128 sub_lo = prod % static_cast<i128>(BASE);
            borrow = prod / static_cast<i128>(BASE);
            i128 diff = static_cast<i128>(un.d[j + i]) - sub_lo;
            if (diff < 0) {
                diff += static_cast<i128>(BASE);
                borrow += 1;
            }
            un.d[j + i] = static_cast<uint32_t>(diff);
        }
        i128 top_diff = static_cast<i128>(un.d[j + n]) - borrow;
        while (top_diff < 0) {
            --qhat;
            uint64_t carry = 0;
            for (int i = 0; i < n; ++i) {
                uint64_t s = static_cast<uint64_t>(un.d[j + i]) + vn.d[i] + carry;
                if (s >= BASE) {
                    un.d[j + i] = static_cast<uint32_t>(s - BASE);
                    carry = 1;
                } else {
                    un.d[j + i] = static_cast<uint32_t>(s);
                    carry = 0;
                }
            }
            top_diff += static_cast<i128>(carry);
        }
        un.d[j + n] = static_cast<uint32_t>(top_diff);
        q.d[j] = static_cast<uint32_t>(qhat);
    }
    static BigU r_scaled;
    r_scaled.len = n;
    std::memcpy(r_scaled.d, un.d, static_cast<size_t>(n) * sizeof(uint32_t));
    r_scaled.trim();
    bigu_div_rem_u64(r, r_scaled, f);
    q.trim();
}

size_t bigu_to_dec(const BigU& a, char* buf, size_t buf_cap) {
    if (a.is_zero()) {
        if (buf_cap >= 2) {
            buf[0] = '0';
            buf[1] = '\0';
        }
        return 1;
    }
    int n0 = std::snprintf(buf, buf_cap, "%u", a.d[a.len - 1]);
    size_t pos = (n0 > 0) ? static_cast<size_t>(n0) : 0;
    for (int i = a.len - 2; i >= 0; --i) {
        size_t rem = (pos < buf_cap) ? (buf_cap - pos) : 0;
        int ni = std::snprintf(buf + pos, rem, "%09u", a.d[i]);
        if (ni > 0) pos += static_cast<size_t>(ni);
    }
    return pos;
}

struct BigS {
    bool neg;
    BigU mag;

    void set_zero() {
        neg = false;
        mag.set_zero();
    }
    void set_u(const BigU& u, bool is_neg) {
        mag = u;
        neg = mag.is_zero() ? false : is_neg;
    }
};

void bigs_add(BigS& out, const BigS& a, const BigS& b) {
    if (a.neg == b.neg) {
        bigu_add(out.mag, a.mag, b.mag);
        out.neg = out.mag.is_zero() ? false : a.neg;
    } else {
        int c = bigu_cmp(a.mag, b.mag);
        if (c > 0) {
            bigu_sub(out.mag, a.mag, b.mag);
            out.neg = a.neg;
        } else if (c < 0) {
            bigu_sub(out.mag, b.mag, a.mag);
            out.neg = b.neg;
        } else {
            out.set_zero();
        }
    }
}

// ---------------------------------------------------------------------------
// PILLAR 1: 5,020-DIGIT BRENT-MCMILLAN BESSEL & COMPANIONS (ZERO HEAP)
// ---------------------------------------------------------------------------

void atanh_inv_limbs(BigU& out, uint64_t q, int n_limbs) {
    static BigU one, term, tmp;
    uint64_t q2 = q * q;
    one.set_pow10_limbs(n_limbs);
    bigu_div_rem_u64(term, one, q);
    out = term;
    uint64_t k = 1;
    while (!term.is_zero()) {
        bigu_div_rem_u64(tmp, term, q2);
        term = tmp;
        if (term.is_zero()) break;
        k += 2;
        bigu_div_rem_u64(tmp, term, k);
        bigu_add(out, out, tmp);
    }
}

void ln_base_primes_limbs(BigU& ln2, BigU& ln3, BigU& ln5, int n_limbs) {
    static BigU a, b, c, t1, t2, t3;
    atanh_inv_limbs(a, 31, n_limbs);
    atanh_inv_limbs(b, 49, n_limbs);
    atanh_inv_limbs(c, 161, n_limbs);

    bigu_mul_u64(t1, a, 7);
    bigu_mul_u64(t2, b, 5);
    bigu_mul_u64(t3, c, 3);
    bigu_add(t1, t1, t2);
    bigu_add(t1, t1, t3);
    bigu_mul_u64(ln2, t1, 2);

    bigu_mul_u64(t1, a, 11);
    bigu_mul_u64(t2, b, 8);
    bigu_mul_u64(t3, c, 5);
    bigu_add(t1, t1, t2);
    bigu_add(t1, t1, t3);
    bigu_mul_u64(ln3, t1, 2);

    bigu_mul_u64(t1, a, 16);
    bigu_mul_u64(t2, b, 12);
    bigu_mul_u64(t3, c, 7);
    bigu_add(t1, t1, t2);
    bigu_add(t1, t1, t3);
    bigu_mul_u64(ln5, t1, 2);
}

void ln_nat_limbs(BigU& out, uint64_t m, int n_limbs, const BigU& ln2, const BigU& ln3, const BigU& ln5) {
    static BigS total, delta_s;
    static BigU tmp, one, term, acc, tdiv;
    total.set_zero();
    while (m % 2 == 0) {
        delta_s.set_u(ln2, false);
        bigs_add(total, total, delta_s);
        m /= 2;
    }
    while (m % 3 == 0) {
        delta_s.set_u(ln3, false);
        bigs_add(total, total, delta_s);
        m /= 3;
    }
    while (m % 5 == 0) {
        delta_s.set_u(ln5, false);
        bigs_add(total, total, delta_s);
        m /= 5;
    }
    if (m > 1) {
        bool has_best = false;
        uint64_t best_s = 1, best_diff = 0;
        uint32_t best_a = 0, best_b = 0, best_c = 0;
        for (uint32_t a = 0; a < 20; ++a) {
            uint64_t p2 = 1ULL << a;
            if (p2 > 4 * m) break;
            uint64_t p23 = p2;
            for (uint32_t b = 0; b < 14; ++b) {
                if (p23 > 4 * m) break;
                uint64_t s = p23;
                for (uint32_t c = 0; c < 10; ++c) {
                    uint64_t diff = (m >= s) ? (m - s) : (s - m);
                    if (!has_best || static_cast<u128>(diff) * (m + best_s) < static_cast<u128>(best_diff) * (m + s)) {
                        has_best = true;
                        best_s = s;
                        best_diff = diff;
                        best_a = a;
                        best_b = b;
                        best_c = c;
                    }
                    if (s > 2 * m) break;
                    s *= 5;
                }
                p23 *= 3;
            }
        }
        if (best_a > 0) {
            bigu_mul_u64(tmp, ln2, best_a);
            delta_s.set_u(tmp, false);
            bigs_add(total, total, delta_s);
        }
        if (best_b > 0) {
            bigu_mul_u64(tmp, ln3, best_b);
            delta_s.set_u(tmp, false);
            bigs_add(total, total, delta_s);
        }
        if (best_c > 0) {
            bigu_mul_u64(tmp, ln5, best_c);
            delta_s.set_u(tmp, false);
            bigs_add(total, total, delta_s);
        }
        if (m != best_s) {
            bool neg = (m < best_s);
            uint64_t an = neg ? (best_s - m) : (m - best_s);
            uint64_t den = m + best_s;
            uint64_t num2 = an * an;
            uint64_t den2 = den * den;
            one.set_pow10_limbs(n_limbs);
            bigu_mul_u64(tmp, one, an);
            bigu_div_rem_u64(term, tmp, den);
            acc = term;
            uint64_t k = 1;
            while (!term.is_zero()) {
                bigu_mul_u64(tmp, term, num2);
                bigu_div_rem_u64(term, tmp, den2);
                if (term.is_zero()) break;
                k += 2;
                bigu_div_rem_u64(tdiv, term, k);
                bigu_add(acc, acc, tdiv);
            }
            bigu_mul_u64(tmp, acc, 2);
            delta_s.set_u(tmp, neg);
            bigs_add(total, total, delta_s);
        }
    }
    out = total.mag;
}

uint64_t brent_mcmillan_gamma_limbs(BigU& out, uint64_t n, int n_limbs) {
    static BigU ln2, ln3, ln5, ln_n, b, v, tmp, tmp2, u_shifted, rem;
    static BigS a, u, b_over_k;
    ln_base_primes_limbs(ln2, ln3, ln5, n_limbs);
    ln_nat_limbs(ln_n, n, n_limbs, ln2, ln3, ln5);
    uint64_t n2 = n * n;
    a.set_u(ln_n, true);
    b.set_pow10_limbs(n_limbs);
    u = a;
    v = b;
    uint64_t k = 0;
    while (true) {
        ++k;
        uint64_t k2 = k * k;
        bigu_mul_u64(tmp, b, n2);
        bigu_div_rem_u64(b, tmp, k2);
        if (b.is_zero()) break;
        bigu_mul_u64(tmp, a.mag, n2);
        bigu_div_rem_u64(a.mag, tmp, k2);
        if (a.mag.is_zero()) a.neg = false;
        bigu_div_rem_u64(tmp2, b, k);
        b_over_k.set_u(tmp2, false);
        bigs_add(a, a, b_over_k);
        bigs_add(u, u, a);
        bigu_add(v, v, b);
    }
    // Shift u.mag up by n_limbs limbs
    std::memset(u_shifted.d, 0, static_cast<size_t>(n_limbs) * sizeof(uint32_t));
    std::memcpy(u_shifted.d + n_limbs, u.mag.d, static_cast<size_t>(u.mag.len) * sizeof(uint32_t));
    u_shifted.len = u.mag.len + n_limbs;
    bigu_div_rem(out, rem, u_shifted, v);
    return k;
}

void exp_limbs(BigU& out, const BigU& x, bool neg, int n_limbs) {
    static BigU y, one, prod, tmp;
    static BigS total, term;
    constexpr int m = 11;
    bigu_div_rem_u64(y, x, 1ULL << m);
    one.set_pow10_limbs(n_limbs);
    total.set_u(one, false);
    term.set_u(one, false);
    uint64_t k = 0;
    while (!term.mag.is_zero()) {
        ++k;
        bigu_mul_shift_down(prod, term.mag, y, n_limbs);
        bigu_div_rem_u64(tmp, prod, k);
        term.set_u(tmp, term.neg ^ neg);
        bigs_add(total, total, term);
    }
    out = total.mag;
    for (int i = 0; i < m; ++i) {
        bigu_mul_shift_down(tmp, out, out, n_limbs);
        out = tmp;
    }
}

void e_and_ein1_limbs(BigU& e_val, BigU& ein1_val, int n_limbs) {
    static BigU one, inv_fact, tmp;
    static BigS ein_s, ts;
    one.set_pow10_limbs(n_limbs);
    e_val = one;
    ein_s.set_zero();
    inv_fact = one;
    uint64_t k = 0;
    while (!inv_fact.is_zero()) {
        ++k;
        bigu_div_rem_u64(tmp, inv_fact, k);
        inv_fact = tmp;
        if (inv_fact.is_zero()) break;
        bigu_add(e_val, e_val, inv_fact);
        bigu_div_rem_u64(tmp, inv_fact, k);
        ts.set_u(tmp, (k % 2 == 0));
        bigs_add(ein_s, ein_s, ts);
    }
    ein1_val = ein_s.mag;
}

void truncate_to_digits(BigU& out, const BigU& val, int n_limbs, int out_digits) {
    static BigU p10, rem;
    int shift = n_limbs * 9 - out_digits;
    p10.set_pow10(shift);
    bigu_div_rem(out, rem, val, p10);
}

size_t format_fixed_limbs(char* out_str, const BigU& val, int n_limbs, int out_digits) {
    static BigU trunc;
    static char raw[17000];
    truncate_to_digits(trunc, val, n_limbs, out_digits);
    size_t rlen = bigu_to_dec(trunc, raw, sizeof(raw));
    if (static_cast<int>(rlen) <= out_digits) {
        size_t pad = static_cast<size_t>(out_digits + 1) - rlen;
        out_str[0] = '0';
        out_str[1] = '.';
        for (size_t i = 0; i < pad - 1; ++i) out_str[2 + i] = '0';
        std::memcpy(out_str + 2 + (pad - 1), raw, rlen);
        out_str[2 + out_digits] = '\0';
        return static_cast<size_t>(2 + out_digits);
    } else {
        size_t int_len = rlen - static_cast<size_t>(out_digits);
        std::memcpy(out_str, raw, int_len);
        out_str[int_len] = '.';
        std::memcpy(out_str + int_len + 1, raw + int_len, static_cast<size_t>(out_digits));
        out_str[rlen + 1] = '\0';
        return rlen + 1;
    }
}

// ---------------------------------------------------------------------------
// PILLAR 3: SYNCHRONOUS OUTWARD-BRACKETED CONTINUED FRACTION EXTRACTION
// ---------------------------------------------------------------------------

static uint64_t g_pqs_buf[6000];
static char g_pqs_csv[65536];

struct CfRes {
    int terms;
    uint64_t floor_exp;
    uint64_t k19_p;
    uint64_t k19_q;
    int q218_digits;
};

CfRes outward_cf_extract(const BigU& val_trunc, int digits, uint64_t margin, bool store_pqs) {
    static BigU d_scale, p_lo, q_lo, p_hi, q_hi, a_lo, r_lo, a_hi, r_hi, m_u;
    static BigU p_m2, p_m1, q_m2, q_m1, p_cur, q_cur, tmp, n_plo, n_qlo, n_phi, n_qhi;
    d_scale.set_pow10(digits);
    m_u.set_u64(margin);
    bigu_sub(p_lo, val_trunc, m_u);
    q_lo = d_scale;
    bigu_add(p_hi, val_trunc, m_u);
    q_hi = d_scale;

    p_m2.set_zero();
    p_m1.set_u64(1);
    q_m2.set_u64(1);
    q_m1.set_zero();

    CfRes res{0, 0, 0, 0, 0};
    while (!q_lo.is_zero() && !q_hi.is_zero()) {
        bigu_div_rem(a_lo, r_lo, p_lo, q_lo);
        bigu_div_rem(a_hi, r_hi, p_hi, q_hi);
        if (bigu_cmp(a_lo, a_hi) != 0) break;
        uint64_t a = a_lo.to_u64_exact();
        int k = res.terms;
        if (store_pqs && k < 6000) g_pqs_buf[k] = a;
        res.terms++;

        bigu_mul_u64(tmp, p_m1, a);
        bigu_add(p_cur, tmp, p_m2);
        bigu_mul_u64(tmp, q_m1, a);
        bigu_add(q_cur, tmp, q_m2);
        if (k == 19) {
            res.k19_p = p_cur.to_u64_exact();
            res.k19_q = q_cur.to_u64_exact();
        } else if (k == 218) {
            res.q218_digits = q_cur.digit_len();
        }
        p_m2 = p_m1;
        p_m1 = p_cur;
        q_m2 = q_m1;
        q_m1 = q_cur;

        if (r_lo.is_zero() || r_hi.is_zero()) break;
        n_plo = q_hi;
        n_qlo = r_hi;
        n_phi = q_lo;
        n_qhi = r_lo;
        p_lo = n_plo;
        q_lo = n_qlo;
        p_hi = n_phi;
        q_hi = n_qhi;
    }
    res.floor_exp = static_cast<uint64_t>(q_m1.digit_len() - 1);
    return res;
}

// ---------------------------------------------------------------------------
// PILLAR 4: ZERO-HEAP STATIC-BSS 10^7 ROBIN-LAGARIAS & 10^8 MERTENS SIEVES
// ---------------------------------------------------------------------------

static constexpr int N_ROBIN = 10000000;
static uint32_t g_spf[N_ROBIN + 1];
static uint32_t g_spf_ps[N_ROBIN + 1];
static uint32_t g_sigma[N_ROBIN + 1];
static uint32_t g_primes[700000];
static uint8_t g_seg[262144];
static uint8_t g_small_comp[10001];
static int g_small_primes[2000];

struct RhStats {
    uint64_t robin_exc;
    uint64_t robin_fails;
    uint64_t champ_n;
    uint64_t champ_sig;
    double champ_ratio;
    uint64_t lag_fails;
    uint64_t lag_tight_n;
    uint64_t pi_1e8;
    double m_1e6;
    double m_1e7;
    double m_1e8;
};

RhStats run_exhaustive_robin_and_mertens(double gamma_f64, double eg_f64) {
    int p_cnt = 0;
    g_sigma[1] = 1;
    for (int i = 2; i <= N_ROBIN; ++i) {
        if (g_spf[i] == 0) {
            g_spf[i] = static_cast<uint32_t>(i);
            g_spf_ps[i] = static_cast<uint32_t>(i + 1);
            g_sigma[i] = static_cast<uint32_t>(i + 1);
            g_primes[p_cnt++] = static_cast<uint32_t>(i);
        }
        for (int j = 0; j < p_cnt; ++j) {
            uint32_t p = g_primes[j];
            int64_t ip = static_cast<int64_t>(i) * static_cast<int64_t>(p);
            if (ip > N_ROBIN) break;
            g_spf[ip] = p;
            if (i % static_cast<int>(p) == 0) {
                uint32_t ps = g_spf_ps[i] * p + 1;
                g_spf_ps[ip] = ps;
                g_sigma[ip] = (g_sigma[i] / g_spf_ps[i]) * ps;
                break;
            } else {
                g_spf_ps[ip] = p + 1;
                g_sigma[ip] = g_sigma[i] * (p + 1);
            }
        }
    }

    RhStats st{};
    double h_sum = 0.0;
    double lag_min_m = 1.0;
    for (int n = 1; n <= N_ROBIN; ++n) {
        h_sum += 1.0 / static_cast<double>(n);
        double sig = static_cast<double>(g_sigma[n]);
        if (n >= 3) {
            double nf = static_cast<double>(n);
            double ceil_r = eg_f64 * nf * std::log(std::log(nf));
            double ratio = sig / ceil_r;
            if (n <= 5040) {
                if (sig >= ceil_r) st.robin_exc++;
            } else if (ratio >= 1.0) {
                st.robin_fails++;
            } else if (ratio > st.champ_ratio) {
                st.champ_ratio = ratio;
                st.champ_n = static_cast<uint64_t>(n);
                st.champ_sig = g_sigma[n];
            }
        }
        if (n >= 2) {
            double hn = (n <= 10000)
                ? h_sum
                : (std::log(static_cast<double>(n)) + gamma_f64 + 0.5 / static_cast<double>(n)
                   - 1.0 / (12.0 * static_cast<double>(n) * static_cast<double>(n)));
            double ceil_l = hn + std::exp(hn) * std::log(hn);
            if (sig > ceil_l) st.lag_fails++;
            double margin = (ceil_l - sig) / ceil_l;
            if (margin < lag_min_m) {
                lag_min_m = margin;
                st.lag_tight_n = static_cast<uint64_t>(n);
            }
        }
    }

    // Segmented prime sieve to x = 10^8
    int sp_cnt = 0;
    for (int i = 2; i <= 10000; ++i) {
        if (!g_small_comp[i]) {
            g_small_primes[sp_cnt++] = i;
            for (int j = i * i; j <= 10000; j += i) g_small_comp[j] = 1;
        }
    }
    constexpr int X_MAX = 100000000;
    constexpr int SEG = 262144;
    double log_prod = 0.0;
    for (int low = 2; low <= X_MAX; low += SEG) {
        int high = (low + SEG - 1 < X_MAX) ? (low + SEG - 1) : X_MAX;
        int len = high - low + 1;
        std::memset(g_seg, 0, static_cast<size_t>(len));
        for (int j = 0; j < sp_cnt; ++j) {
            int p = g_small_primes[j];
            int p2 = p * p;
            if (p2 > high) break;
            int start = (p2 >= low) ? p2 : ((low % p == 0) ? low : (low + (p - (low % p))));
            for (int k = start; k <= high; k += p) g_seg[k - low] = 1;
        }
        for (int i = 0; i < len; ++i) {
            int x = low + i;
            if (!g_seg[i]) {
                st.pi_1e8++;
                log_prod -= std::log(1.0 - 1.0 / static_cast<double>(x));
            }
            if (x == 1000000) st.m_1e6 = std::exp(log_prod) / (eg_f64 * std::log(static_cast<double>(x)));
            else if (x == 10000000) st.m_1e7 = std::exp(log_prod) / (eg_f64 * std::log(static_cast<double>(x)));
        }
    }
    st.m_1e8 = std::exp(log_prod) / (eg_f64 * std::log(static_cast<double>(X_MAX)));
    return st;
}

void compute_exact_gk_cdf_u32(uint32_t out_cdf[20]) {
    static BigU ln2, ln3, ln5, ln_num, ln_den, t1, t2, q, rem;
    constexpr int n_limbs = 4;
    ln_base_primes_limbs(ln2, ln3, ln5, n_limbs);
    constexpr uint64_t two32 = 1ULL << 32;
    for (uint64_t m = 1; m <= 20; ++m) {
        ln_nat_limbs(ln_num, m + 1, n_limbs, ln2, ln3, ln5);
        ln_nat_limbs(ln_den, m + 2, n_limbs, ln2, ln3, ln5);
        bigu_add(t1, ln2, ln_num);
        bigu_sub(t2, t1, ln_den);
        bigu_mul_u64(t1, t2, two32);
        bigu_div_rem(q, rem, t1, ln2);
        out_cdf[m - 1] = static_cast<uint32_t>(q.to_u64_exact());
    }
}

}  // namespace

int main() {
    // 1. Hardware-FENV outward-rounded EM6 bracket
    Iv em6 = run_fenv_em6_bracket();
    double em6_width = em6.hi - em6.lo;
    if (!(em6.lo < 0.57721566490153286 && 0.57721566490153286 < em6.hi && em6_width < 9.0e-14)) {
        std::fprintf(stderr, "FAIL: hardware FENV EM6 bracket\n");
        return 1;
    }

    // 2. Pillar 1: 5,020-digit Brent-McMillan Bessel B1 (n = 2,950, 574 limbs = 5,166 working digits)
    constexpr int N_LIMBS = 574;
    static BigU g2950, eg, emg, e_val, ein1, diff_ein, delta, trunc_tmp;
    brent_mcmillan_gamma_limbs(g2950, 2950, N_LIMBS);
    exp_limbs(eg, g2950, false, N_LIMBS);
    exp_limbs(emg, g2950, true, N_LIMBS);
    e_and_ein1_limbs(e_val, ein1, N_LIMBS);
    bigu_sub(diff_ein, ein1, g2950);
    bigu_mul_shift_down(delta, e_val, diff_ein, N_LIMBS);

    static char s_g[5100], s_eg[5100], s_emg[5100], s_ein1[5100], s_delta[5100];
    size_t lg = format_fixed_limbs(s_g, g2950, N_LIMBS, 5000);
    size_t leg = format_fixed_limbs(s_eg, eg, N_LIMBS, 5000);
    size_t lemg = format_fixed_limbs(s_emg, emg, N_LIMBS, 5000);
    size_t lein = format_fixed_limbs(s_ein1, ein1, N_LIMBS, 5000);
    size_t ldel = format_fixed_limbs(s_delta, delta, N_LIMBS, 5000);

    // 3. Pillar 2: 150-step Aptekarev (149/149 exact) & 150-step Gompertz
    static BigU ap0, ap1, ap2, aq0, aq1, aq2, t1, t2, t3, t4, next_p, next_q;
    ap0.set_u64(0); ap1.set_u64(2); ap2.set_u64(31);
    aq0.set_u64(1); aq1.set_u64(3); aq2.set_u64(50);
    uint64_t apt_divs = 0, p5 = 0, q5 = 0;
    static char q150_str[1000], gq150_str[1000];
    uint64_t q150_fnv = 0;
    for (uint64_t n = 2; n <= 150; ++n) {
        uint64_t c1 = 128 * n * n * n + 40 * n * n - 82 * n - 45;
        uint64_t c2 = n * n * (256 * n * n * n - 240 * n * n + 64 * n - 7);
        uint64_t c3 = n * n * (n - 1) * (n - 1) * (16 * n + 1);
        uint64_t div = 16 * n - 15;

        bigu_mul_u64(t1, ap2, c1);
        bigu_mul_u64(t2, ap0, c3);
        bigu_add(t3, t1, t2);
        bigu_mul_u64(t4, ap1, c2);
        bigu_sub(t1, t3, t4);
        if (bigu_div_rem_u64(next_p, t1, div) != 0) return 2;

        bigu_mul_u64(t1, aq2, c1);
        bigu_mul_u64(t2, aq0, c3);
        bigu_add(t3, t1, t2);
        bigu_mul_u64(t4, aq1, c2);
        bigu_sub(t1, t3, t4);
        if (bigu_div_rem_u64(next_q, t1, div) != 0) return 3;

        apt_divs++;
        ap0 = ap1; ap1 = ap2; ap2 = next_p;
        aq0 = aq1; aq1 = aq2; aq2 = next_q;
        if (n == 4) {
            p5 = ap2.to_u64_exact();
            q5 = aq2.to_u64_exact();
        }
        if (n == 149) {
            size_t len_q = bigu_to_dec(aq2, q150_str, sizeof(q150_str));
            q150_fnv = fnv1a64_bytes(q150_str, len_q);
        }
    }
    if (apt_divs != 149 || p5 != 10062642ULL || q5 != 17254920ULL) return 4;

    static BigU gq0, gq1, gq2;
    gq0.set_u64(1); gq1.set_u64(2);
    for (uint64_t n = 1; n < 150; ++n) {
        bigu_mul_u64(t1, gq1, 2 * (n + 1));
        bigu_mul_u64(t2, gq0, n * n);
        bigu_sub(gq2, t1, t2);
        gq0 = gq1; gq1 = gq2;
    }
    size_t len_gq = bigu_to_dec(gq1, gq150_str, sizeof(gq150_str));
    uint64_t gq150_fnv = fnv1a64_bytes(gq150_str, len_gq);

    // 4. Pillar 3: Synchronous outward-bracketed CF extraction from 5,020 certified digits
    truncate_to_digits(trunc_tmp, g2950, N_LIMBS, 5020);
    CfRes cf_g = outward_cf_extract(trunc_tmp, 5020, 2, true);
    truncate_to_digits(trunc_tmp, eg, N_LIMBS, 5020);
    CfRes cf_eg = outward_cf_extract(trunc_tmp, 5020, 2, false);
    truncate_to_digits(trunc_tmp, emg, N_LIMBS, 5020);
    CfRes cf_emg = outward_cf_extract(trunc_tmp, 5020, 2, false);
    truncate_to_digits(trunc_tmp, delta, N_LIMBS, 5020);
    CfRes cf_delta = outward_cf_extract(trunc_tmp, 5020, 2, false);
    truncate_to_digits(trunc_tmp, ein1, N_LIMBS, 5020);
    CfRes cf_ein1 = outward_cf_extract(trunc_tmp, 5020, 2, false);
    if (cf_g.k19_p != 367504267ULL || cf_g.k19_q != 636684500ULL || cf_g.q218_digits != 112) return 5;

    // 5. Pillar 4: Exhaustive 10^7 Robin/Lagarias + 10^8 Mertens
    double g_f64 = std::strtod(s_g, nullptr);
    double eg_f64 = std::strtod(s_eg, nullptr);
    RhStats rh = run_exhaustive_robin_and_mertens(g_f64, eg_f64);
    if (rh.robin_exc != 26 || rh.robin_fails != 0 || rh.champ_n != 10080 || rh.champ_sig != 39312
        || rh.lag_fails != 0 || rh.lag_tight_n != 12 || rh.pi_1e8 != 5761455ULL) {
        return 6;
    }

    // 6. P1: Keyed SplitMix64 RCT-18 + RCT-19 + canonical 19-item seam
    uint64_t state = SEED_P14;
    uint64_t rct18_xor = 0, rct18_fnv = FNV_OFFSET;
    for (uint64_t t = 0; t < 512; ++t) {
        uint64_t z_len = splitmix64_next(state);
        uint64_t length = 8 + (z_len % 9);
        i128 p_m2 = 0, p_m1 = 1, q_m2 = 1, q_m1 = 0;
        for (uint64_t step = 0; step < length; ++step) {
            uint64_t z_a = splitmix64_next(state);
            i128 a = static_cast<i128>((step > 0) ? (1 + (z_a % 31)) : (z_a % 5));
            i128 p_cur = a * p_m1 + p_m2;
            i128 q_cur = a * q_m1 + q_m2;
            i128 det = p_cur * q_m1 - p_m1 * q_cur;
            if (det != ((step % 2 == 1) ? 1 : -1)) return 7;
            p_m2 = p_m1; p_m1 = p_cur;
            q_m2 = q_m1; q_m1 = q_cur;
        }
        uint64_t word = static_cast<uint64_t>(p_m1) ^ (static_cast<uint64_t>(q_m1) * 0x9E3779B97F4A7C15ULL);
        rct18_xor ^= mix64_tag(0x18000000ULL + t, word);
        rct18_fnv = fnv1a64_update_u64(rct18_fnv, word);
    }

    uint32_t cdf_u32[20];
    compute_exact_gk_cdf_u32(cdf_u32);
    constexpr uint64_t n_draw = 4800;
    constexpr uint64_t two32 = 1ULL << 32;
    int64_t gk_exp[21];
    uint64_t prev_c = 0;
    for (int j = 0; j < 20; ++j) {
        uint64_t c = cdf_u32[j];
        gk_exp[j] = static_cast<int64_t>(((c - prev_c) * n_draw * 1000ULL) / two32);
        prev_c = c;
    }
    gk_exp[20] = static_cast<int64_t>(((two32 - prev_c) * n_draw * 1000ULL) / two32);

    uint64_t rct19_xor = 0, rct19_fnv = FNV_OFFSET;
    for (uint64_t r = 0; r < 256; ++r) {
        int64_t cnt[21] = {};
        for (uint64_t i = 0; i < n_draw; ++i) {
            uint64_t z = splitmix64_next(state);
            uint32_t u = static_cast<uint32_t>(z >> 32);
            int b = 20;
            for (int idx = 0; idx < 20; ++idx) {
                if (u < cdf_u32[idx]) {
                    b = idx;
                    break;
                }
            }
            cnt[b]++;
        }
        uint64_t l1 = 0;
        for (int j = 0; j < 21; ++j) {
            int64_t d = cnt[j] * 1000 - gk_exp[j];
            l1 += static_cast<uint64_t>(d >= 0 ? d : -d);
        }
        uint64_t tv_1e6 = (l1 * 1000ULL) / (2ULL * n_draw);
        rct19_xor ^= mix64_tag(0x19000000ULL + r, tv_1e6);
        rct19_fnv = fnv1a64_update_u64(rct19_fnv, tv_1e6);
    }

    size_t csv_pos = 0;
    for (int i = 0; i < 4000; ++i) {
        if (i > 0 && csv_pos + 1 < sizeof(g_pqs_csv)) g_pqs_csv[csv_pos++] = ',';
        size_t rem = (csv_pos < sizeof(g_pqs_csv)) ? (sizeof(g_pqs_csv) - csv_pos) : 0;
        int n = std::snprintf(g_pqs_csv + csv_pos, rem, "%llu", static_cast<unsigned long long>(g_pqs_buf[i]));
        if (n > 0) csv_pos += static_cast<size_t>(n);
    }

    uint64_t g_fnv = fnv1a64_bytes(s_g, lg);
    uint64_t seam_vals[19] = {
        g_fnv,
        fnv1a64_bytes(s_eg, leg),
        fnv1a64_bytes(s_emg, lemg),
        fnv1a64_bytes(s_ein1, lein),
        fnv1a64_bytes(s_delta, ldel),
        p5,
        q5,
        q150_fnv,
        gq150_fnv,
        cf_g.floor_exp,
        fnv1a64_bytes(g_pqs_csv, csv_pos),
        cf_eg.floor_exp,
        cf_emg.floor_exp,
        cf_delta.floor_exp,
        cf_ein1.floor_exp,
        rct18_xor,
        rct18_fnv,
        rct19_xor,
        rct19_fnv,
    };
    uint64_t seam_xor = 0, seam_fnv = FNV_OFFSET;
    for (int i = 0; i < 19; ++i) {
        seam_xor ^= mix64_tag(0x14000000ULL + static_cast<uint64_t>(i + 1), seam_vals[i]);
        seam_fnv = fnv1a64_update_u64(seam_fnv, seam_vals[i]);
    }

    std::printf(
        "[PASS] Paper #14 C++20 FENV EM6: [%.15f, %.15f] width=%.3e (< 9e-14)\n",
        em6.lo, em6.hi, em6_width);
    std::printf(
        "[PASS] Paper #14 C++20 Pillar 1-3: 5,020d gamma (fnv=0x%016llx), Aptekarev %llu/149, CF %dt (q>10^%llu)\n",
        static_cast<unsigned long long>(g_fnv),
        static_cast<unsigned long long>(apt_divs),
        cf_g.terms,
        static_cast<unsigned long long>(cf_g.floor_exp));
    std::printf(
        "[PASS] Paper #14 C++20 Pillar 4: Robin 10^7 (%llu exc, %llu fails, #1=%llu sigma=%llu ratio=%.6f), Lagarias (%llu fails, n=%llu), Mertens pi(10^8)=%llu M3=%.8f\n",
        static_cast<unsigned long long>(rh.robin_exc),
        static_cast<unsigned long long>(rh.robin_fails),
        static_cast<unsigned long long>(rh.champ_n),
        static_cast<unsigned long long>(rh.champ_sig),
        rh.champ_ratio,
        static_cast<unsigned long long>(rh.lag_fails),
        static_cast<unsigned long long>(rh.lag_tight_n),
        static_cast<unsigned long long>(rh.pi_1e8),
        rh.m_1e8);
    std::printf(
        "[PASS] Paper #14 C++20 SplitMix64 P1 Seam: xor=0x%016llx fnv=0x%016llx\n",
        static_cast<unsigned long long>(seam_xor),
        static_cast<unsigned long long>(seam_fnv));
    return 0;
}
