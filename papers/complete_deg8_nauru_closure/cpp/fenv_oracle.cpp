// Paper #15 (PC-VIII): Complete 50/50 Unconditional Zero-GRH Degree-8 Nauru Free-Core Closure
// Freestanding Zero-Heap Dual-Compiler Hardware-FENV C++20 Oracle (Plane 1)
// License: MIT
//
// Compile, dual-compiler parity check, and zero-heap symbol audit:
//   g++     -O2 -std=c++20 -frounding-math -ffp-contract=off -Wall -Wextra -Werror fenv_oracle.cpp -o /tmp/pc8_gxx -lm
//   clang++ -O2 -std=c++20 -frounding-math -ffp-contract=off -Wall -Wextra -Werror fenv_oracle.cpp -o /tmp/pc8_clang -lm
//   diff -u <(/tmp/pc8_gxx) <(/tmp/pc8_clang)
//   nm -u /tmp/pc8_gxx /tmp/pc8_clang | grep -E '\b(malloc|calloc|realloc|free|_Znwm|_Znam)\b'
//
// Pass --full-scan to execute the exhaustive 62-slice degree-8 + 73-slice degree-7 scans.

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

constexpr int64_t D_MAX = 890007374LL;
constexpr int64_t D_MIN_R7 = 883114509LL;
constexpr int64_t D_MIN_PC7 = 883130516LL;

constexpr uint64_t SEED_P15 = 0x8750C10520260015ULL;
constexpr uint64_t FNV_OFFSET = 0xCBF29CE484222325ULL;
constexpr uint64_t FNV_PRIME = 0x00000100000001B3ULL;

constexpr double BINOM_D[9][9] = {
    {1}, {1,1}, {1,2,1}, {1,3,3,1}, {1,4,6,4,1}, {1,5,10,10,5,1},
    {1,6,15,20,15,6,1}, {1,7,21,35,35,21,7,1}, {1,8,28,56,70,56,28,8,1}
};
constexpr int64_t BINOM[9][9] = {
    {1}, {1,1}, {1,2,1}, {1,3,3,1}, {1,4,6,4,1}, {1,5,10,10,5,1},
    {1,6,15,20,15,6,1}, {1,7,21,35,35,21,7,1}, {1,8,28,56,70,56,28,8,1}
};

// ---------------------------------------------------------------------------
// SplitMix64 & FNV-1a64 Seam Primitives (Bit-Exact Across Python/Rust/C++20)
// ---------------------------------------------------------------------------

inline uint64_t splitmix64_next(uint64_t& state) {
    state += 0x9E3779B97F4A7C15ULL;
    uint64_t z = state;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

inline uint64_t mix64_tag(uint64_t tag, uint64_t val) {
    uint64_t st = tag ^ val;
    return splitmix64_next(st);
}

inline uint64_t fnv1a64_u64(uint64_t h, uint64_t val) {
    for (int shift = 0; shift < 64; shift += 8) {
        h ^= (val >> shift) & 0xFFULL;
        h *= FNV_PRIME;
    }
    return h;
}

// ---------------------------------------------------------------------------
// Zero-Heap Fixed-Capacity Base-2^30 BigInt for Overflow-Free Exact Sturm
// ---------------------------------------------------------------------------

struct BigInt {
    static constexpr uint32_t BASE = 1U << 30;
    static constexpr uint32_t MASK = BASE - 1U;
    static constexpr int CAP = 48;
    int sign;
    int len;
    uint32_t d[CAP];

    void set_zero() { sign = 0; len = 0; }
    void set_i64(int64_t v) {
        if (v == 0) { set_zero(); return; }
        uint64_t uv = (v < 0) ? (static_cast<uint64_t>(-(v + 1)) + 1ULL) : static_cast<uint64_t>(v);
        sign = (v < 0) ? -1 : 1;
        len = 0;
        while (uv > 0) {
            d[len++] = static_cast<uint32_t>(uv & MASK);
            uv >>= 30;
        }
    }
    void trim() {
        while (len > 0 && d[len - 1] == 0) --len;
        if (len == 0) sign = 0;
    }
    bool is_zero() const { return sign == 0; }
    bool is_one_abs() const { return len == 1 && d[0] == 1; }
};

int bi_cmp_abs(const BigInt& a, const BigInt& b) {
    if (a.len != b.len) return (a.len < b.len) ? -1 : 1;
    for (int i = a.len - 1; i >= 0; --i) {
        if (a.d[i] != b.d[i]) return (a.d[i] < b.d[i]) ? -1 : 1;
    }
    return 0;
}

BigInt bi_add_abs(const BigInt& a, const BigInt& b) {
    BigInt r;
    int n = (a.len > b.len) ? a.len : b.len;
    uint64_t c = 0;
    for (int i = 0; i < n; ++i) {
        uint64_t s = c + (i < a.len ? a.d[i] : 0U) + (i < b.len ? b.d[i] : 0U);
        r.d[i] = static_cast<uint32_t>(s & BigInt::MASK);
        c = s >> 30;
    }
    r.len = n;
    if (c > 0 && r.len < BigInt::CAP) r.d[r.len++] = static_cast<uint32_t>(c);
    r.sign = 1;
    r.trim();
    return r;
}

BigInt bi_sub_abs(const BigInt& a, const BigInt& b) {
    BigInt r;
    int64_t br = 0;
    for (int i = 0; i < a.len; ++i) {
        int64_t df = static_cast<int64_t>(a.d[i]) - (i < b.len ? static_cast<int64_t>(b.d[i]) : 0LL) - br;
        if (df < 0) { df += BigInt::BASE; br = 1; } else br = 0;
        r.d[i] = static_cast<uint32_t>(df);
    }
    r.len = a.len;
    r.sign = 1;
    r.trim();
    return r;
}

BigInt bi_neg(BigInt a) { a.sign = -a.sign; return a; }

BigInt bi_add(const BigInt& a, const BigInt& b) {
    if (a.is_zero()) return b;
    if (b.is_zero()) return a;
    if (a.sign == b.sign) {
        BigInt r = bi_add_abs(a, b);
        r.sign = a.sign;
        return r;
    }
    int c = bi_cmp_abs(a, b);
    if (c == 0) { BigInt z; z.set_zero(); return z; }
    if (c > 0) { BigInt r = bi_sub_abs(a, b); r.sign = a.sign; return r; }
    BigInt r = bi_sub_abs(b, a);
    r.sign = b.sign;
    return r;
}

BigInt bi_sub(const BigInt& a, const BigInt& b) { return bi_add(a, bi_neg(b)); }

BigInt bi_mul(const BigInt& a, const BigInt& b) {
    BigInt r;
    r.set_zero();
    if (a.is_zero() || b.is_zero()) return r;
    int tot = a.len + b.len;
    if (tot > BigInt::CAP) { std::fprintf(stderr, "FATAL: BigInt overflow\n"); std::exit(3); }
    for (int i = 0; i < tot; ++i) r.d[i] = 0;
    for (int i = 0; i < a.len; ++i) {
        uint64_t c = 0;
        for (int j = 0; j < b.len; ++j) {
            uint64_t cur = static_cast<uint64_t>(r.d[i + j]) + static_cast<uint64_t>(a.d[i]) * b.d[j] + c;
            r.d[i + j] = static_cast<uint32_t>(cur & BigInt::MASK);
            c = cur >> 30;
        }
        int k = i + b.len;
        while (c > 0) {
            uint64_t cur = static_cast<uint64_t>(r.d[k]) + c;
            r.d[k] = static_cast<uint32_t>(cur & BigInt::MASK);
            c = cur >> 30;
            ++k;
        }
    }
    r.len = tot;
    r.sign = a.sign * b.sign;
    r.trim();
    return r;
}

void bi_divmod_abs(const BigInt& a, const BigInt& b, BigInt& q, BigInt& rem) {
    q.set_zero();
    rem.set_zero();
    if (bi_cmp_abs(a, b) < 0) { rem = a; rem.sign = a.is_zero() ? 0 : 1; return; }
    if (b.len == 1) {
        uint64_t bv = b.d[0], r = 0;
        q.len = a.len;
        for (int i = a.len - 1; i >= 0; --i) {
            uint64_t cur = (r << 30) | a.d[i];
            q.d[i] = static_cast<uint32_t>(cur / bv);
            r = cur % bv;
        }
        q.sign = 1;
        q.trim();
        if (r > 0) { rem.sign = 1; rem.len = 1; rem.d[0] = static_cast<uint32_t>(r); }
        return;
    }
    int tb = a.len * 30;
    q.len = a.len;
    for (int i = 0; i < q.len; ++i) q.d[i] = 0;
    for (int bit = tb - 1; bit >= 0; --bit) {
        uint32_t bv = (a.d[bit / 30] >> (bit % 30)) & 1U;
        if (!rem.is_zero()) {
            uint32_t c = bv;
            for (int i = 0; i < rem.len; ++i) {
                uint32_t nv = (rem.d[i] << 1) | c;
                c = nv >> 30;
                rem.d[i] = nv & BigInt::MASK;
            }
            if (c > 0 && rem.len < BigInt::CAP) rem.d[rem.len++] = c;
        } else if (bv > 0) {
            rem.sign = 1; rem.len = 1; rem.d[0] = 1;
        }
        if (bi_cmp_abs(rem, b) >= 0) {
            rem = bi_sub_abs(rem, b);
            q.d[bit / 30] |= (1U << (bit % 30));
        }
    }
    q.sign = 1;
    q.trim();
}

BigInt bi_gcd(BigInt a, BigInt b) {
    a.sign = a.is_zero() ? 0 : 1;
    b.sign = b.is_zero() ? 0 : 1;
    while (!b.is_zero()) {
        BigInt q, r;
        bi_divmod_abs(a, b, q, r);
        a = b;
        b = r;
    }
    return a;
}

BigInt bi_div_exact(const BigInt& a, const BigInt& b) {
    if (a.is_zero()) { BigInt z; z.set_zero(); return z; }
    BigInt q, r;
    bi_divmod_abs(a, b, q, r);
    q.sign = q.is_zero() ? 0 : (a.sign * b.sign);
    return q;
}

// ---------------------------------------------------------------------------
// Exact Arbitrary-Precision BigInt Sturm, Checked __int128 Sturm Fast-Path,
// and Unchecked __int128 Sturm (for NEG-M52 Mechanical Falsification Proof)
// ---------------------------------------------------------------------------

int bigint_sturm_root_count(int deg, const int64_t* c_hi) {
    BigInt a[9], b[9], r[9];
    int da = deg, db = deg - 1;
    for (int i = 0; i <= deg; ++i) a[i].set_i64(c_hi[deg - i]);
    for (int i = 1; i <= deg; ++i) b[i - 1].set_i64(c_hi[deg - i] * i);
    auto prim = [](BigInt* p, int& d) {
        while (d >= 0 && p[d].is_zero()) --d;
        if (d < 0) return;
        BigInt g;
        g.set_zero();
        for (int i = 0; i <= d; ++i) {
            if (!p[i].is_zero()) {
                BigInt ai = p[i]; ai.sign = 1;
                g = g.is_zero() ? ai : bi_gcd(g, ai);
                if (g.is_one_abs()) return;
            }
        }
        if (!g.is_zero() && !g.is_one_abs()) {
            for (int i = 0; i <= d; ++i) p[i] = bi_div_exact(p[i], g);
        }
    };
    prim(a, da);
    prim(b, db);
    if (da < deg || db < 0) return -1;
    int sp = 0, sn = 0;
    int pp = a[da].sign, pn = (da & 1) ? -pp : pp;
    auto rec = [&](const BigInt* p, int d) {
        int cp = p[d].sign, cn = (d & 1) ? -cp : cp;
        if (cp != pp) { ++sp; pp = cp; }
        if (cn != pn) { ++sn; pn = cn; }
    };
    rec(b, db);
    while (db >= 1) {
        int dr = da;
        for (int i = 0; i <= dr; ++i) r[i] = a[i];
        BigInt lb = b[db];
        BigInt alb = lb; alb.sign = 1;
        while (dr >= db) {
            int sh = dr - db;
            BigInt lr = r[dr];
            BigInt mb = (lb.sign < 0) ? bi_neg(lr) : lr;
            for (int i = 0; i <= dr; ++i) r[i] = bi_mul(r[i], alb);
            for (int i = 0; i <= db; ++i) r[sh + i] = bi_sub(r[sh + i], bi_mul(mb, b[i]));
            while (dr >= 0 && r[dr].is_zero()) --dr;
        }
        if (dr < 0) return -1;
        for (int i = 0; i <= dr; ++i) r[i] = bi_neg(r[i]);
        prim(r, dr);
        if (dr < 0) return -1;
        rec(r, dr);
        da = db;
        for (int i = 0; i <= da; ++i) a[i] = b[i];
        db = dr;
        for (int i = 0; i <= db; ++i) b[i] = r[i];
    }
    return sn - sp;
}

inline u128 abs_i128(i128 x) { return x < 0 ? (static_cast<u128>(-(x + 1)) + 1U) : static_cast<u128>(x); }
u128 gcd_u128(u128 a, u128 b) { while (b != 0) { u128 t = a % b; a = b; b = t; } return a; }

int i128_sturm_checked(int deg, const int64_t* c_hi) {
    i128 a[9], b[9], r[9];
    int da = deg, db = deg - 1;
    for (int i = 0; i <= deg; ++i) a[i] = static_cast<i128>(c_hi[deg - i]);
    for (int i = 1; i <= deg; ++i) b[i - 1] = static_cast<i128>(c_hi[deg - i]) * i;
    auto prim = [](i128* p, int& d) {
        while (d >= 0 && p[d] == 0) --d;
        if (d < 0) return;
        u128 g = 0;
        for (int i = 0; i <= d; ++i) if (p[i] != 0) {
            g = g ? gcd_u128(g, abs_i128(p[i])) : abs_i128(p[i]);
            if (g == 1) return;
        }
        if (g > 1) for (int i = 0; i <= d; ++i) p[i] /= static_cast<i128>(g);
    };
    prim(a, da);
    prim(b, db);
    if (da < deg || db < 0) return 0;
    int sp = 0, sn = 0, pp = (a[da] > 0) ? 1 : -1, pn = (da & 1) ? -pp : pp;
    auto rec = [&](const i128* p, int d) {
        int cp = (p[d] > 0) ? 1 : -1, cn = (d & 1) ? -cp : cp;
        if (cp != pp) { ++sp; pp = cp; }
        if (cn != pn) { ++sn; pn = cn; }
    };
    rec(b, db);
    while (db >= 1) {
        int dr = da;
        for (int i = 0; i <= dr; ++i) r[i] = a[i];
        i128 lb = b[db], alb = lb < 0 ? -lb : lb;
        while (dr >= db) {
            int sh = dr - db;
            i128 lr = r[dr], mb = (lb < 0) ? -lr : lr;
            for (int i = 0; i <= dr; ++i) {
                i128 pr;
                if (__builtin_mul_overflow(r[i], alb, &pr)) return -1;
                r[i] = pr;
            }
            for (int i = 0; i <= db; ++i) {
                i128 pr, df;
                if (__builtin_mul_overflow(mb, b[i], &pr)) return -1;
                if (__builtin_sub_overflow(r[sh + i], pr, &df)) return -1;
                r[sh + i] = df;
            }
            while (dr >= 0 && r[dr] == 0) --dr;
        }
        if (dr < 0) return 0;
        for (int i = 0; i <= dr; ++i) r[i] = -r[i];
        prim(r, dr);
        if (dr < 0) return 0;
        rec(r, dr);
        da = db; for (int i = 0; i <= da; ++i) a[i] = b[i];
        db = dr; for (int i = 0; i <= db; ++i) b[i] = r[i];
    }
    return ((sn - sp) == deg) ? 1 : 0;
}

// Explicitly reproduces the NEG-M52 wrapping arithmetic bug using well-defined u128 wraparound!
int u128_wrapped_sturm_buggy(int deg, const int64_t* c_hi) {
    auto to_i = [](u128 u) -> i128 { return static_cast<i128>(u); };
    auto mulw = [](i128 x, i128 y) -> i128 { return static_cast<i128>(static_cast<u128>(x) * static_cast<u128>(y)); };
    auto subw = [](i128 x, i128 y) -> i128 { return static_cast<i128>(static_cast<u128>(x) - static_cast<u128>(y)); };
    auto negw = [](i128 x) -> i128 { return static_cast<i128>(0U - static_cast<u128>(x)); };
    (void)to_i;
    i128 a[9], b[9], r[9];
    int da = deg, db = deg - 1;
    for (int i = 0; i <= deg; ++i) a[i] = static_cast<i128>(c_hi[deg - i]);
    for (int i = 1; i <= deg; ++i) b[i - 1] = static_cast<i128>(c_hi[deg - i]) * i;
    auto prim = [](i128* p, int& d) {
        while (d >= 0 && p[d] == 0) --d;
        if (d < 0) return;
        u128 g = 0;
        for (int i = 0; i <= d; ++i) if (p[i] != 0) {
            g = g ? gcd_u128(g, abs_i128(p[i])) : abs_i128(p[i]);
            if (g == 1) return;
        }
        if (g > 1) {
            for (int i = 0; i <= d; ++i) {
                if (p[i] >= 0) p[i] = static_cast<i128>(static_cast<u128>(p[i]) / g);
                else p[i] = -static_cast<i128>(abs_i128(p[i]) / g);
            }
        }
    };
    prim(a, da); prim(b, db);
    if (da < deg || db < 0) return -1;
    int sp = 0, sn = 0, pp = (a[da] > 0) ? 1 : -1, pn = (da & 1) ? -pp : pp;
    auto rec = [&](const i128* p, int d) {
        int cp = (p[d] > 0) ? 1 : -1, cn = (d & 1) ? -cp : cp;
        if (cp != pp) { ++sp; pp = cp; }
        if (cn != pn) { ++sn; pn = cn; }
    };
    rec(b, db);
    while (db >= 1) {
        int dr = da;
        for (int i = 0; i <= dr; ++i) r[i] = a[i];
        i128 lb = b[db], alb = (lb < 0) ? negw(lb) : lb;
        while (dr >= db) {
            int sh = dr - db;
            i128 lr = r[dr], mb = (lb < 0) ? negw(lr) : lr;
            for (int i = 0; i <= dr; ++i) r[i] = mulw(r[i], alb);
            for (int i = 0; i <= db; ++i) r[sh + i] = subw(r[sh + i], mulw(mb, b[i]));
            while (dr >= 0 && r[dr] == 0) --dr;
        }
        if (dr < 0) return -1;
        for (int i = 0; i <= dr; ++i) r[i] = negw(r[i]);
        prim(r, dr);
        if (dr < 0) return -1;
        rec(r, dr);
        da = db; for (int i = 0; i <= da; ++i) a[i] = b[i];
        db = dr; for (int i = 0; i <= db; ++i) b[i] = r[i];
    }
    return sn - sp;
}

bool exact_sturm_all_distinct_real(int deg, const int64_t* c_hi) {
    int fast = i128_sturm_checked(deg, c_hi);
    if (fast >= 0) return fast == 1;
    return bigint_sturm_root_count(deg, c_hi) == deg;
}

// ---------------------------------------------------------------------------
// Exact 128-Bit Fraction-Free Hermite-Sylvester-Bareiss Totally Real Oracle
// ---------------------------------------------------------------------------

inline bool mul_i128_chk(i128 a, i128 b, i128& out) { return !__builtin_mul_overflow(a, b, &out); }
inline bool sub_i128_chk(i128 a, i128 b, i128& out) { return !__builtin_sub_overflow(a, b, &out); }

int hermite_bareiss_tr(int n, const int64_t* a, i128& disc_out) {
    i128 s[16];
    s[0] = n;
    for (int k = 1; k < 2 * n; ++k) {
        i128 acc = (k <= n) ? -static_cast<i128>(k) * static_cast<i128>(a[k]) : 0;
        int lim = (k <= n) ? (k - 1) : n;
        for (int j = 1; j <= lim; ++j) {
            i128 pr;
            if (!mul_i128_chk(static_cast<i128>(a[j]), s[k - j], pr)) return -1;
            if (!sub_i128_chk(acc, pr, acc)) return -1;
        }
        s[k] = acc;
    }
    i128 M[8][8];
    for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) M[i][j] = s[i + j];
    i128 prev = 1;
    for (int k = 0; k < n; ++k) {
        i128 piv = M[k][k];
        if (piv <= 0) return 0;
        for (int i = k + 1; i < n; ++i) {
            for (int j = k + 1; j < n; ++j) {
                i128 p1, p2, num;
                if (!mul_i128_chk(M[i][j], piv, p1)) return -1;
                if (!mul_i128_chk(M[i][k], M[k][j], p2)) return -1;
                if (!sub_i128_chk(p1, p2, num)) return -1;
                M[i][j] = num / prev;
            }
        }
        prev = piv;
    }
    disc_out = prev;
    return 1;
}

// Compute exact det(H) even when not positive-definite (for NEG-M51 ghost verification D > 0!)
int64_t hermite_det_i64_small(int n, const int64_t* a, bool& is_tr_out, i128& det_out) {
    i128 s[16];
    s[0] = n;
    for (int k = 1; k < 2 * n; ++k) {
        i128 acc = (k <= n) ? -static_cast<i128>(k) * static_cast<i128>(a[k]) : 0;
        int lim = (k <= n) ? (k - 1) : n;
        for (int j = 1; j <= lim; ++j) acc -= static_cast<i128>(a[j]) * s[k - j];
        s[k] = acc;
    }
    i128 M[8][8];
    for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) M[i][j] = s[i + j];
    i128 prev = 1;
    is_tr_out = true;
    int sign_flip = 1;
    for (int k = 0; k < n; ++k) {
        if (M[k][k] <= 0) is_tr_out = false;
        if (M[k][k] == 0) {
            int sw = -1;
            for (int r = k + 1; r < n; ++r) if (M[r][k] != 0) { sw = r; break; }
            if (sw < 0) { det_out = 0; return 0; }
            for (int c = 0; c < n; ++c) { i128 t = M[k][c]; M[k][c] = M[sw][c]; M[sw][c] = t; }
            sign_flip = -sign_flip;
        }
        i128 piv = M[k][k];
        for (int i = k + 1; i < n; ++i) {
            for (int j = k + 1; j < n; ++j) {
                M[i][j] = (M[i][j] * piv - M[i][k] * M[k][j]) / prev;
            }
        }
        prev = piv;
    }
    det_out = (sign_flip < 0) ? -prev : prev;
    return 1;
}

// ---------------------------------------------------------------------------
// Zero-Heap Static-BSS Graded Charpoly LUTs (Zero Index Assumption)
// ---------------------------------------------------------------------------

struct PolyFp {
    int deg;
    int c[16];
};

PolyFp pmul(const PolyFp& a, const PolyFp& b, int p) {
    PolyFp r{};
    r.deg = a.deg + b.deg;
    for (int i = 0; i <= a.deg; ++i) {
        if (a.c[i]) {
            for (int j = 0; j <= b.deg; ++j) {
                r.c[i + j] = (r.c[i + j] + a.c[i] * b.c[j]) % p;
            }
        }
    }
    return r;
}

PolyFp ppow(PolyFp b, int e, int p) {
    PolyFp r{};
    r.deg = 0; r.c[0] = 1;
    while (e > 0) {
        if (e & 1) r = pmul(r, b, p);
        e >>= 1;
        if (e > 0) b = pmul(b, b, p);
    }
    return r;
}

int pidx(const PolyFp& f, int p) {
    int idx = 0, m = 1;
    for (int i = 0; i < f.deg; ++i) { idx += f.c[i] * m; m *= p; }
    return idx;
}

inline int paidx(int n, const int64_t* a, int p) {
    int idx = 0, m = 1;
    for (int i = 0; i < n; ++i) {
        int r = static_cast<int>(a[n - i] % p);
        if (r < 0) r += p;
        idx += r * m;
        m *= p;
    }
    return idx;
}

// Static BSS LUTs & scratch buffers (ZERO heap allocations!)
uint8_t D8_P2[256];
uint8_t D8_P3[6561];
uint8_t D7_P2[128];
uint8_t D7_P3[2187];
uint8_t D7_P5[78125];
uint8_t D7_P7[823543];

// Static scratch for irreducible generation up to (p=7, d=4 -> 2401; p=3, d=8 -> 6561; p=2, d=8 -> 256)
PolyFp G_IR[9][1024];
int G_IR_CNT[9];
PolyFp G_AM[9][6562];
int G_AM_CNT[9];
uint8_t G_CP[6562];
PolyFp G_OPTS[4][1024];
int G_OPTS_CNT[4];
uint8_t G_SEEN[6562];

void build_irreds_static(int p, int max_d) {
    for (int d = 1; d <= max_d; ++d) {
        G_IR_CNT[d] = 0;
        G_AM_CNT[d] = 0;
    }
    for (int d = 1; d <= max_d; ++d) {
        int sz = 1;
        for (int i = 0; i < d; ++i) sz *= p;
        std::memset(G_CP, 0, static_cast<size_t>(sz));
        for (int d1 = 1; d1 <= d / 2; ++d1) {
            int d2 = d - d1;
            for (int i = 0; i < G_AM_CNT[d1]; ++i) {
                for (int j = 0; j < G_AM_CNT[d2]; ++j) {
                    G_CP[pidx(pmul(G_AM[d1][i], G_AM[d2][j], p), p)] = 1;
                }
            }
        }
        for (int idx = 0; idx < sz; ++idx) {
            PolyFp f{};
            f.deg = d;
            int t = idx;
            for (int i = 0; i < d; ++i) { f.c[i] = t % p; t /= p; }
            f.c[d] = 1;
            G_AM[d][G_AM_CNT[d]++] = f;
            if (!G_CP[idx]) {
                G_IR[d][G_IR_CNT[d]++] = f;
            }
        }
    }
}

void fill_lut_dfs(int ci, int n_comp, const PolyFp& acc, int p, uint8_t* lut) {
    if (ci == n_comp) {
        lut[pidx(acc, p)] = 1;
        return;
    }
    for (int i = 0; i < G_OPTS_CNT[ci]; ++i) {
        fill_lut_dfs(ci + 1, n_comp, pmul(acc, G_OPTS[ci][i], p), p, lut);
    }
}

struct PartSpec { int n_comp; int e[4]; int f[4]; };

int build_lut_static(int p, int deg, const PartSpec* parts, int n_parts, bool no_d1_single, uint8_t* lut) {
    int sz = 1;
    for (int i = 0; i < deg; ++i) sz *= p;
    std::memset(lut, 0, static_cast<size_t>(sz));
    int max_f = 1;
    for (int k = 0; k < n_parts; ++k)
        for (int c = 0; c < parts[k].n_comp; ++c)
            if (parts[k].f[c] > max_f) max_f = parts[k].f[c];
    build_irreds_static(p, max_f);

    for (int k = 0; k < n_parts; ++k) {
        int nc = parts[k].n_comp;
        for (int c = 0; c < nc; ++c) {
            int e = parts[k].e[c], f = parts[k].f[c];
            int csz = 1;
            for (int i = 0; i < e * f; ++i) csz *= p;
            std::memset(G_SEEN, 0, static_cast<size_t>(csz));
            G_OPTS_CNT[c] = 0;
            for (int d = 1; d <= f; ++d) {
                if (f % d != 0) continue;
                if (no_d1_single && nc == 1 && d == 1) continue;
                int ex = (e * f) / d;
                for (int j = 0; j < G_IR_CNT[d]; ++j) {
                    PolyFp qp = ppow(G_IR[d][j], ex, p);
                    int ix = pidx(qp, p);
                    if (!G_SEEN[ix]) {
                        G_SEEN[ix] = 1;
                        G_OPTS[c][G_OPTS_CNT[c]++] = qp;
                    }
                }
            }
        }
        PolyFp one{};
        one.deg = 0; one.c[0] = 1;
        fill_lut_dfs(0, nc, one, p, lut);
    }
    int cnt = 0;
    for (int i = 0; i < sz; ++i) cnt += lut[i];
    return cnt;
}

bool has_simple_root_mod(int n, const int64_t* a, int p) {
    int cm[9];
    for (int j = 1; j <= n; ++j) {
        int r = static_cast<int>(a[j] % p);
        if (r < 0) r += p;
        cm[j] = r;
    }
    for (int r = 0; r < p; ++r) {
        int val = 1, der = n % p;
        for (int j = 1; j <= n; ++j) {
            val = (val * r + cm[j]) % p;
            if (j < n) der = (der * r + ((n - j) * cm[j]) % p) % p;
        }
        if (val == 0 && der != 0) return true;
    }
    return false;
}

// ---------------------------------------------------------------------------
// Hardware FE_UPWARD Outward Interval Arithmetic & Zero-libm Algebraic Euler
// ---------------------------------------------------------------------------

inline double dmax(double a, double b) { return (a > b) ? a : b; }
inline double dmin(double a, double b) { return (a < b) ? a : b; }

struct Iv { double nlo; double hi; };

inline Iv iv_mul(Iv a, Iv b) {
    double al = -a.nlo, ah = a.hi, bl = -b.nlo, bh = b.hi;
    double hi = dmax(dmax(al * bl, al * bh), dmax(ah * bl, ah * bh));
    double nlo = dmax(dmax((-ah) * bl, (-ah) * bh), dmax(a.nlo * bl, a.nlo * bh));
    return {nlo, hi};
}

inline int iv_sign(Iv v) { return (v.nlo < 0.0) ? 1 : ((v.hi < 0.0) ? -1 : 0); }

inline Iv eval_Gk(int k, const double* gc, Iv x, bool drop_const) {
    Iv acc = {-gc[0], gc[0]};
    for (int j = 1; j <= k; ++j) {
        double c = (j == k && drop_const) ? 0.0 : gc[j];
        acc = iv_mul(acc, x);
        acc.nlo += (-c);
        acc.hi += c;
    }
    return acc;
}

inline Iv eval_Gk_pt(int k, const double* gc, double x) {
    double nlo = -gc[0], hi = gc[0];
    if (x >= 0.0) {
        for (int j = 1; j <= k; ++j) {
            double c = gc[j];
            nlo = nlo * x + (-c);
            hi = hi * x + c;
        }
    } else {
        double nx = -x;
        for (int j = 1; j <= k; ++j) {
            double c = gc[j];
            double nnlo = hi * nx + (-c);
            double nhi = nlo * nx + c;
            nlo = nnlo;
            hi = nhi;
        }
    }
    return {nlo, hi};
}

inline Iv isolate_root(int k, const double* gc, double lo, double hi, int s_lo, double tol = 1e-8) {
    double a = lo, b = hi, x = 0.5 * (a + b);
    for (int it = 0; it < 14; ++it) {
        double f = gc[0], df = 0.0;
        for (int j = 1; j <= k; ++j) { df = df * x + f; f = f * x + gc[j]; }
        if (f == 0.0) break;
        if ((f > 0.0 && s_lo > 0) || (f < 0.0 && s_lo < 0)) a = x;
        else b = x;
        if (b - a <= tol) break;
        double nx = (df != 0.0) ? (x - f / df) : (0.5 * (a + b));
        if (!(nx > a && nx < b)) nx = 0.5 * (a + b);
        double dx = std::fabs(nx - x);
        x = nx;
        if (dx <= tol * 0.25) break;
    }
    double eps = tol;
    for (int tries = 0; tries < 5; ++tries) {
        double xl = (x - eps > lo) ? (x - eps) : lo;
        double xr = (x + eps < hi) ? (x + eps) : hi;
        if (xl < xr &&
            iv_sign(eval_Gk_pt(k, gc, xl)) == s_lo &&
            iv_sign(eval_Gk_pt(k, gc, xr)) == -s_lo) {
            return {-xl, xr};
        }
        eps *= 16.0;
    }
    double bl = lo, bh = hi;
    for (int it = 0; it < 44; ++it) {
        if (bh - bl <= tol) break;
        double mid = 0.5 * (bl + bh);
        if (!(mid > bl && mid < bh)) break;
        int sm = iv_sign(eval_Gk_pt(k, gc, mid));
        if (sm == 0) {
            double e2 = tol;
            for (int t = 0; t < 4; ++t) {
                double ml = (mid - e2 > bl) ? (mid - e2) : bl;
                double mr = (mid + e2 < bh) ? (mid + e2) : bh;
                if (ml < mr && iv_sign(eval_Gk_pt(k, gc, ml)) == s_lo && iv_sign(eval_Gk_pt(k, gc, mr)) == -s_lo) {
                    return {-ml, mr};
                }
                e2 *= 32.0;
            }
            break;
        }
        if (sm == s_lo) bl = mid; else bh = mid;
    }
    return {-bl, bh};
}

// Static prime tables (PRIMES_30K: 3,245 primes <= 30,000; EULER_PRIMES: 299 primes in [11, 2000])
int PRIMES_30K[3300];
int N_PRIMES_30K = 0;
int EULER_PRIMES[320];
int N_EULER_PRIMES = 0;
uint8_t SIEVE_30K[30001];

void init_primes() {
    std::memset(SIEVE_30K, 0, sizeof(SIEVE_30K));
    N_PRIMES_30K = 0;
    N_EULER_PRIMES = 0;
    for (int i = 2; i <= 30000; ++i) {
        if (!SIEVE_30K[i]) {
            PRIMES_30K[N_PRIMES_30K++] = i;
            if (i >= 11 && i <= 2000) EULER_PRIMES[N_EULER_PRIMES++] = i;
            for (int j = i * i; j <= 30000; j += i) SIEVE_30K[j] = 1;
        }
    }
}

uint32_t inv_mod_p(uint32_t a, uint32_t p) {
    uint32_t r = 1, e = p - 2;
    a %= p;
    while (e > 0) {
        if (e & 1U) r = static_cast<uint32_t>(static_cast<uint64_t>(r) * a % p);
        a = static_cast<uint32_t>(static_cast<uint64_t>(a) * a % p);
        e >>= 1;
    }
    return r;
}

int count_roots_mod_p_deg8(const int64_t* a, int p) {
    uint32_t up = static_cast<uint32_t>(p);
    uint32_t f[9];
    for (int i = 0; i <= 8; ++i) {
        int64_t r = a[8 - i] % p;
        if (r < 0) r += p;
        f[i] = static_cast<uint32_t>(r);
    }
    if (p <= 37) {
        int cp = 0;
        for (uint32_t x = 0; x < up; ++x) {
            uint64_t val = 1;
            for (int j = 7; j >= 0; --j) val = (val * x + f[j]) % up;
            if (val == 0) ++cp;
        }
        return cp;
    }
    auto mul_mod_f = [&](const uint32_t* A, const uint32_t* B, uint32_t* out) {
        uint64_t t[15] = {0};
        for (int i = 0; i < 8; ++i) {
            if (!A[i]) continue;
            uint64_t ai = A[i];
            for (int j = 0; j < 8; ++j) t[i + j] += ai * B[j];
        }
        for (int i = 14; i >= 8; --i) {
            uint64_t ci = t[i] % up;
            if (ci) {
                uint64_t sub = up - ci;
                for (int j = 0; j < 8; ++j) t[i - 8 + j] += sub * f[j];
            }
        }
        for (int i = 0; i < 8; ++i) out[i] = static_cast<uint32_t>(t[i] % up);
    };
    uint32_t res[8] = {1,0,0,0,0,0,0,0};
    uint32_t base[8] = {0,1,0,0,0,0,0,0};
    uint32_t tmp[8];
    uint32_t e = up;
    while (e > 0) {
        if (e & 1U) { mul_mod_f(res, base, tmp); for (int i = 0; i < 8; ++i) res[i] = tmp[i]; }
        e >>= 1;
        if (e > 0) { mul_mod_f(base, base, tmp); for (int i = 0; i < 8; ++i) base[i] = tmp[i]; }
    }
    res[1] = (res[1] >= 1) ? (res[1] - 1) : (up - 1);
    uint32_t A[9] = {0}, B[9] = {0};
    int dA = 8, dB = 7;
    for (int i = 0; i <= 8; ++i) A[i] = f[i];
    for (int i = 0; i <= 7; ++i) B[i] = res[i];
    while (dB >= 0 && B[dB] == 0) --dB;
    while (dB >= 0) {
        if (dB == 0) return 0;
        uint32_t invB = inv_mod_p(B[dB], up);
        while (dA >= dB) {
            uint32_t coeff = static_cast<uint32_t>(static_cast<uint64_t>(A[dA]) * invB % up);
            if (coeff) {
                int sh = dA - dB;
                for (int i = 0; i <= dB; ++i) {
                    uint64_t sub = static_cast<uint64_t>(coeff) * B[i] % up;
                    A[sh + i] = (A[sh + i] >= sub) ? static_cast<uint32_t>(A[sh + i] - sub)
                                                   : static_cast<uint32_t>(A[sh + i] + up - sub);
                }
            }
            while (dA >= 0 && A[dA] == 0) --dA;
        }
        for (int i = 0; i <= 8; ++i) { uint32_t tv = A[i]; A[i] = B[i]; B[i] = tv; }
        int td = dA; dA = dB; dB = td;
    }
    return dA;
}

// Certified zero-libm FE_UPWARD algebraic Euler upper bound using (1 - 1/p^2)^(2/3) < 1 - 2/(3 p^2)
bool euler_passes_deg8(const int64_t* a, uint64_t D, double floor_val, double* ub_out = nullptr) {
    double ub = 890007375.0;
    for (int idx = 0; idx < N_EULER_PRIMES; ++idx) {
        int p = EULER_PRIMES[idx];
        if (D % static_cast<uint64_t>(p) == 0) continue;
        int cp = count_roots_mod_p_deg8(a, p);
        if (cp > 0) {
            volatile double den = 3.0 * static_cast<double>(p) * static_cast<double>(p);
            volatile double neg_q = (-2.0) / den; // rounds UP toward 0 under FE_UPWARD
            double q_lo = -neg_q;                 // <= 2/(3 p^2)
            double fac = 1.0 - q_lo;              // rounds UP under FE_UPWARD -> >= 1 - 2/(3 p^2)
            for (int t = 0; t < cp; ++t) ub = ub * fac;
            if (ub < floor_val) {
                if (ub_out) *ub_out = ub;
                return false;
            }
        }
    }
    if (ub_out) *ub_out = ub;
    return ub >= floor_val;
}

// Exact 12-base deterministic Miller-Rabin (< 3.317e24) + Pollard-rho factoring (zero heap!)
inline uint64_t mulmod64(uint64_t a, uint64_t b, uint64_t m) {
    return static_cast<uint64_t>(static_cast<u128>(a) * b % m);
}
uint64_t powmod64(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1; a %= m;
    while (e > 0) { if (e & 1ULL) r = mulmod64(r, a, m); a = mulmod64(a, a, m); e >>= 1; }
    return r;
}
bool is_prime64(uint64_t n) {
    if (n < 2) return false;
    static constexpr uint64_t bases[12] = {2,3,5,7,11,13,17,19,23,29,31,37};
    for (int i = 0; i < 12; ++i) {
        if (n == bases[i]) return true;
        if (n % bases[i] == 0) return false;
    }
    uint64_t d = n - 1; int s = 0;
    while ((d & 1ULL) == 0) { d >>= 1; ++s; }
    for (int i = 0; i < 12; ++i) {
        uint64_t a = bases[i];
        if (a >= n) break;
        uint64_t x = powmod64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = mulmod64(x, x, n);
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}
uint64_t gcd64(uint64_t a, uint64_t b) { while (b) { uint64_t t = a % b; a = b; b = t; } return a; }
uint64_t pollard_rho(uint64_t n) {
    if ((n & 1ULL) == 0) return 2;
    for (uint64_t c = 1; c < 1000; ++c) {
        uint64_t x = 2, y = 2, d = 1;
        auto f = [&](uint64_t v) { return (mulmod64(v, v, n) + c) % n; };
        while (d == 1) {
            x = f(x); y = f(f(y));
            d = gcd64((x > y) ? (x - y) : (y - x), n);
        }
        if (d != n) return d;
    }
    return 0;
}
void factor64_buf(uint64_t n, uint64_t* buf, int& cnt, uint64_t& rho_calls) {
    if (n <= 1) return;
    if (is_prime64(n)) { if (cnt < 64) buf[cnt++] = n; return; }
    ++rho_calls;
    uint64_t d = pollard_rho(n);
    if (d == 0 || d == n) { if (cnt < 64) buf[cnt++] = n; return; }
    factor64_buf(d, buf, cnt, rho_calls);
    factor64_buf(n / d, buf, cnt, rho_calls);
}

// ---------------------------------------------------------------------------
// Hardware FE_UPWARD Outward Rolle-Sturm Degree-8 & Degree-7 Enumerators
// ---------------------------------------------------------------------------

struct Stats8 {
    uint64_t leaves = 0, tr = 0, uncert = 0, sturm_pruned = 0, ovf = 0;
    uint64_t s0_pos = 0, s0_neg = 0, s0_zero = 0;
    uint64_t exact_sq = 0, sq_win115 = 0;
    uint64_t local_pass = 0, euler_pass = 0, sf_le = 0, rho = 0;
    int win_cnt = 0;
    int64_t win_polys[64][9];
    uint64_t win_D[64];
};

void walk8(int k, int64_t* a, const Iv* rp, double olo, double ohi, int64_t amgm, Stats8& st) {
    double gc[9];
    for (int j = 0; j < k; ++j) gc[j] = BINOM_D[8 - j][k - j] * static_cast<double>(a[j]);
    gc[k] = 0.0;

    Iv vg_pre[8];
    double lo_f = -1e18, hi_f = 1e18;
    for (int j = 0; j <= k - 2; ++j) {
        vg_pre[j] = eval_Gk(k, gc, rp[j], true);
        if (((k - 1 - j) & 1) == 1) { if (vg_pre[j].nlo < hi_f) hi_f = vg_pre[j].nlo; }
        else { if (-vg_pre[j].hi > lo_f) lo_f = -vg_pre[j].hi; }
    }
    if (lo_f > hi_f) return;
    int64_t amin = static_cast<int64_t>(std::ceil(lo_f));
    int64_t amax = static_cast<int64_t>(std::floor(hi_f));
    if (k == 8) { if (amin < -amgm) amin = -amgm; if (amax > amgm) amax = amgm; }
    if (amin > amax) return;

    if (k == 8) {
        for (int64_t ak = amin; ak <= amax; ++ak) {
            if (ak == 0) continue;
            a[8] = ak;
            ++st.leaves;
            if (!D8_P2[paidx(8, a, 2)]) continue;
            if (!D8_P3[paidx(8, a, 3)]) continue;
            if (has_simple_root_mod(8, a, 5)) continue;
            if (has_simple_root_mod(8, a, 7)) continue;

            i128 disc128 = 0;
            int tr = hermite_bareiss_tr(8, a, disc128);
            if (tr < 0) { ++st.ovf; continue; }
            if (tr == 0) continue;
            ++st.tr;

            if (a[1] == 0) {
                if (a[3] > 0) ++st.s0_pos;
                else if (a[3] < 0) ++st.s0_neg;
                else if (a[5] > 0) ++st.s0_pos;
                else if (a[5] < 0) ++st.s0_neg;
                else if (a[7] > 0) ++st.s0_pos;
                else if (a[7] < 0) ++st.s0_neg;
                else ++st.s0_zero;
            }
            uint64_t D = static_cast<uint64_t>(disc128);
            uint64_t rt = static_cast<uint64_t>(std::llround(std::sqrt(static_cast<double>(D))));
            while (static_cast<u128>(rt) * rt > D) --rt;
            while (static_cast<u128>(rt + 1) * (rt + 1) <= D) ++rt;
            if (static_cast<u128>(rt) * rt == D) {
                ++st.exact_sq;
                for (uint64_t m = 29718; m <= 29832; ++m) {
                    if (rt % m == 0) { ++st.sq_win115; break; }
                }
            }
            {
                uint64_t t = D; int v3 = 0; while (t % 3 == 0) { t /= 3; ++v3; }
                if (v3 & 1) continue;
                if (D % 5 == 0 && D % 25 != 0) continue;
                if (D % 7 == 0 && D % 49 != 0) continue;
            }
            ++st.local_pass;
            if (!euler_passes_deg8(a, D, static_cast<double>(D_MIN_R7))) continue;
            ++st.euler_pass;

            uint64_t p_list[64]; int e_list[64]; int np = 0;
            uint64_t rem = D;
            for (int i = 0; i < N_PRIMES_30K; ++i) {
                uint64_t up = static_cast<uint64_t>(PRIMES_30K[i]);
                if (up * up > rem) break;
                if (rem % up == 0) {
                    int e = 0; while (rem % up == 0) { rem /= up; ++e; }
                    p_list[np] = up; e_list[np] = e; ++np;
                }
            }
            if (rem > 1) {
                uint64_t bigs[64]; int nb = 0;
                factor64_buf(rem, bigs, nb, st.rho);
                for (int i = 0; i < nb; ++i) {
                    bool found = false;
                    for (int j = 0; j < np; ++j) if (p_list[j] == bigs[i]) { ++e_list[j]; found = true; break; }
                    if (!found) { p_list[np] = bigs[i]; e_list[np] = 1; ++np; }
                }
            }
            uint64_t sf = 1;
            uint64_t sq_p[32]; int sq_e[32]; int nsq = 0;
            for (int i = 0; i < np; ++i) {
                if (e_list[i] & 1) sf *= p_list[i];
                if (e_list[i] >= 2) { sq_p[nsq] = p_list[i]; sq_e[nsq] = e_list[i] / 2; ++nsq; }
            }
            if (sf > static_cast<uint64_t>(D_MAX)) continue;
            ++st.sf_le;

            uint64_t ks[4096]; int nks = 1; ks[0] = 1;
            for (int i = 0; i < nsq; ++i) {
                int cn = nks; uint64_t qp = 1;
                for (int e = 1; e <= sq_e[i]; ++e) {
                    qp *= sq_p[i];
                    for (int j = 0; j < cn && nks < 4096; ++j) ks[nks++] = ks[j] * qp;
                }
            }
            for (int i = 0; i < nks; ++i) {
                uint64_t qd = D / (ks[i] * ks[i]);
                if (qd >= static_cast<uint64_t>(D_MIN_R7) && qd <= static_cast<uint64_t>(D_MAX)) {
                    if (st.win_cnt < 64) {
                        for (int j = 0; j <= 8; ++j) st.win_polys[st.win_cnt][j] = a[j];
                        st.win_D[st.win_cnt] = D;
                        ++st.win_cnt;
                    }
                    break;
                }
            }
        }
        return;
    }

    Iv nr[8];
    double gc_nxt[9];
    if (k >= 6) {
        for (int j = 0; j < k; ++j) gc_nxt[j] = BINOM_D[8 - j][k + 1 - j] * static_cast<double>(a[j]);
        gc_nxt[k + 1] = 0.0;
    }
    double rtol = (k == 7) ? 1e-5 : ((k == 6) ? 1e-7 : 1e-9);

    for (int64_t ak = amin; ak <= amax; ++ak) {
        a[k] = ak;
        gc[k] = static_cast<double>(ak);
        if (k == 4) {
            i128 p1 = -a[1];
            i128 p2 = p1 * p1 - 2 * a[2];
            i128 p3 = p1 * p2 - a[2] * p1 - 3 * a[3];
            i128 p4 = p1 * p3 - a[2] * p2 + a[3] * p1 - 4 * a[4];
            i128 Y2 = 64 * p2 - 8 * p1 * p1;
            i128 Y3 = 512 * p3 - 192 * p1 * p2 + 16 * p1 * p1 * p1;
            i128 Y4 = 4096 * p4 - 2048 * p1 * p3 + 384 * p1 * p1 * p2 - 24 * p1 * p1 * p1 * p1;
            if (8 * Y2 * Y4 <= 8 * Y3 * Y3 + Y2 * Y2 * Y2) continue;
            if (8 * Y4 > 7 * Y2 * Y2) continue;
        }
        bool ok = true, need_sturm = false;
        double dak = static_cast<double>(ak);
        for (int j = 0; j <= k - 2; ++j) {
            Iv v = {vg_pre[j].nlo + (-dak), vg_pre[j].hi + dak};
            int sv = iv_sign(v);
            int es = (((k - 1 - j) & 1) == 0) ? 1 : -1;
            if (sv == -es) { ok = false; break; }
            if (sv == 0) need_sturm = true;
        }
        if (!ok) continue;
        if (need_sturm) {
            int64_t gci[9];
            for (int j = 0; j <= k; ++j) gci[j] = BINOM[8 - j][k - j] * a[j];
            if (!exact_sturm_all_distinct_real(k, gci)) { ++st.sturm_pruned; continue; }
        }
        bool brack_ok = true;
        double inc_lo = (k == 7) ? -static_cast<double>(amgm) : -1e18;
        double inc_hi = (k == 7) ? static_cast<double>(amgm) : 1e18;
        if (k >= 6) gc_nxt[k] = BINOM_D[8 - k][1] * dak;

        for (int i = 0; i < k; ++i) {
            double bll = (i == 0) ? olo : -rp[i - 1].nlo;
            double blr = (i == 0) ? olo : rp[i - 1].hi;
            double bhl = (i == k - 1) ? ohi : -rp[i].nlo;
            double bhr = (i == k - 1) ? ohi : rp[i].hi;
            int elo = (((k - i) & 1) == 0) ? 1 : -1;
            if (blr < bhl) {
                int sL = iv_sign(eval_Gk_pt(k, gc, blr));
                int sR = iv_sign(eval_Gk_pt(k, gc, bhl));
                if (sL == elo && sR == -elo) nr[i] = isolate_root(k, gc, blr, bhl, elo, rtol);
                else {
                    if (!need_sturm) {
                        int64_t gci[9]; for (int j = 0; j <= k; ++j) gci[j] = BINOM[8 - j][k - j] * a[j];
                        if (!exact_sturm_all_distinct_real(k, gci)) { ++st.sturm_pruned; brack_ok = false; break; }
                        need_sturm = true;
                    }
                    if (sL == -elo) nr[i] = {-bll, blr};
                    else if (sR == elo) nr[i] = {-bhl, bhr};
                    else { nr[i] = {-bll, bhr}; ++st.uncert; }
                }
            } else {
                if (!need_sturm) {
                    int64_t gci[9]; for (int j = 0; j <= k; ++j) gci[j] = BINOM[8 - j][k - j] * a[j];
                    if (!exact_sturm_all_distinct_real(k, gci)) { ++st.sturm_pruned; brack_ok = false; break; }
                    need_sturm = true;
                }
                nr[i] = {-dmin(bll, bhl), dmax(blr, bhr)};
                ++st.uncert;
            }
            if (k >= 6) {
                Iv vgn = eval_Gk(k + 1, gc_nxt, nr[i], true);
                if (((k - i) & 1) == 1) { if (vgn.nlo < inc_hi) inc_hi = vgn.nlo; }
                else { if (-vgn.hi > inc_lo) inc_lo = -vgn.hi; }
                if (std::ceil(inc_lo) > std::floor(inc_hi)) { brack_ok = false; break; }
            }
        }
        if (!brack_ok) continue;
        walk8(k + 1, a, nr, olo, ohi, amgm, st);
    }
}

void run_deg8_slice(int s1, int a2, Stats8& st) {
    int s8 = 7 * s1 * s1 - 16 * a2;
    int T2 = s1 * s1 - 2 * a2;
    int64_t amgm = (static_cast<int64_t>(T2) * T2 * T2 * T2) / 4096;
    double mu_hi = static_cast<double>(s1) / 8.0;
    double mu_nlo = static_cast<double>(-s1) / 8.0;
    double R_hi = std::sqrt(static_cast<double>(7 * s8)) / 8.0;
    double ohi = mu_hi + R_hi, olo = -(mu_nlo + R_hi);
    double d2_hi = std::sqrt(static_cast<double>(7 * s8)) / 56.0;
    double d2_lo = std::nextafter(d2_hi, 0.0);
    while (d2_lo * d2_lo * 3136.0 > static_cast<double>(7 * s8)) d2_lo = std::nextafter(d2_lo, 0.0);
    d2_lo = std::nextafter(std::nextafter(d2_lo, 0.0), 0.0);
    Iv r2[2] = {{mu_nlo + d2_hi, mu_hi - d2_lo}, {mu_nlo - d2_lo, mu_hi + d2_hi}};
    int64_t a[9] = {1, -s1, a2, 0, 0, 0, 0, 0, 0};
    walk8(3, a, r2, olo, ohi, amgm, st);
}

struct Stats7 {
    uint64_t p2_leaves = 0, p2357_leaves = 0, p2357_tr = 0, p2357_sq = 0;
    uint64_t uncert = 0, sturm_pruned = 0, ovf = 0, win115 = 0;
    uint64_t s0_pos = 0, s0_neg = 0;
};

void walk7(int k, int64_t* a, const Iv* rp, double olo, double ohi, int64_t amgm, Stats7& st) {
    double gc[8];
    for (int j = 0; j < k; ++j) gc[j] = BINOM_D[7 - j][k - j] * static_cast<double>(a[j]);
    gc[k] = 0.0;

    Iv vg_pre[7];
    double lo_f = -1e18, hi_f = 1e18;
    for (int j = 0; j <= k - 2; ++j) {
        vg_pre[j] = eval_Gk(k, gc, rp[j], true);
        if (((k - 1 - j) & 1) == 1) { if (vg_pre[j].nlo < hi_f) hi_f = vg_pre[j].nlo; }
        else { if (-vg_pre[j].hi > lo_f) lo_f = -vg_pre[j].hi; }
    }
    if (lo_f > hi_f) return;
    int64_t amin = static_cast<int64_t>(std::ceil(lo_f));
    int64_t amax = static_cast<int64_t>(std::floor(hi_f));
    if (k == 7) { if (amin < -amgm) amin = -amgm; if (amax > amgm) amax = amgm; }
    if (amin > amax) return;

    if (k == 7) {
        for (int64_t ak = amin; ak <= amax; ++ak) {
            if (ak == 0) continue;
            a[7] = ak;
            if (!D7_P2[paidx(7, a, 2)]) continue;
            ++st.p2_leaves;
            if (!D7_P3[paidx(7, a, 3)]) continue;
            if (!D7_P5[paidx(7, a, 5)]) continue;
            if (!D7_P7[paidx(7, a, 7)]) continue;
            ++st.p2357_leaves;
            i128 disc128 = 0;
            int tr = hermite_bareiss_tr(7, a, disc128);
            if (tr < 0) { ++st.ovf; continue; }
            if (tr == 0) continue;
            ++st.p2357_tr;
            if (a[1] == 0) {
                if (a[3] > 0 || (a[3] == 0 && (a[5] > 0 || (a[5] == 0 && a[7] > 0)))) ++st.s0_pos;
                else ++st.s0_neg;
            }
            uint64_t D = static_cast<uint64_t>(disc128);
            uint64_t rt = static_cast<uint64_t>(std::llround(std::sqrt(static_cast<double>(D))));
            while (static_cast<u128>(rt) * rt > D) --rt;
            while (static_cast<u128>(rt + 1) * (rt + 1) <= D) ++rt;
            if (static_cast<u128>(rt) * rt == D) {
                ++st.p2357_sq;
                for (uint64_t m = 29718; m <= 29832; ++m) if (rt % m == 0) { ++st.win115; break; }
            }
        }
        return;
    }

    Iv nr[7];
    double gc_nxt[8];
    if (k >= 5) {
        for (int j = 0; j < k; ++j) gc_nxt[j] = BINOM_D[7 - j][k + 1 - j] * static_cast<double>(a[j]);
        gc_nxt[k + 1] = 0.0;
    }
    double rtol = (k == 6) ? 1e-5 : ((k == 5) ? 1e-7 : 1e-9);

    for (int64_t ak = amin; ak <= amax; ++ak) {
        a[k] = ak;
        gc[k] = static_cast<double>(ak);
        if (k == 4) {
            i128 p1 = -a[1];
            i128 p2 = p1 * p1 - 2 * a[2];
            i128 p3 = p1 * p2 - a[2] * p1 - 3 * a[3];
            i128 p4 = p1 * p3 - a[2] * p2 + a[3] * p1 - 4 * a[4];
            i128 Y2 = 49 * p2 - 7 * p1 * p1;
            i128 Y3 = 343 * p3 - 147 * p1 * p2 + 14 * p1 * p1 * p1;
            i128 Y4 = 2401 * p4 - 1372 * p1 * p3 + 294 * p1 * p1 * p2 - 21 * p1 * p1 * p1 * p1;
            if (7 * Y2 * Y4 <= 7 * Y3 * Y3 + Y2 * Y2 * Y2) continue;
            if (7 * Y4 > 6 * Y2 * Y2) continue;
        }
        bool ok = true, need_sturm = false;
        double dak = static_cast<double>(ak);
        for (int j = 0; j <= k - 2; ++j) {
            Iv v = {vg_pre[j].nlo + (-dak), vg_pre[j].hi + dak};
            int sv = iv_sign(v);
            int es = (((k - 1 - j) & 1) == 0) ? 1 : -1;
            if (sv == -es) { ok = false; break; }
            if (sv == 0) need_sturm = true;
        }
        if (!ok) continue;
        if (need_sturm) {
            int64_t gci[8];
            for (int j = 0; j <= k; ++j) gci[j] = BINOM[7 - j][k - j] * a[j];
            if (!exact_sturm_all_distinct_real(k, gci)) { ++st.sturm_pruned; continue; }
        }
        bool brack_ok = true;
        double inc_lo = (k == 6) ? -static_cast<double>(amgm) : -1e18;
        double inc_hi = (k == 6) ? static_cast<double>(amgm) : 1e18;
        if (k >= 5) gc_nxt[k] = BINOM_D[7 - k][1] * dak;

        for (int i = 0; i < k; ++i) {
            double bll = (i == 0) ? olo : -rp[i - 1].nlo;
            double blr = (i == 0) ? olo : rp[i - 1].hi;
            double bhl = (i == k - 1) ? ohi : -rp[i].nlo;
            double bhr = (i == k - 1) ? ohi : rp[i].hi;
            int elo = (((k - i) & 1) == 0) ? 1 : -1;
            if (blr < bhl) {
                int sL = iv_sign(eval_Gk_pt(k, gc, blr));
                int sR = iv_sign(eval_Gk_pt(k, gc, bhl));
                if (sL == elo && sR == -elo) nr[i] = isolate_root(k, gc, blr, bhl, elo, rtol);
                else {
                    if (!need_sturm) {
                        int64_t gci[8]; for (int j = 0; j <= k; ++j) gci[j] = BINOM[7 - j][k - j] * a[j];
                        if (!exact_sturm_all_distinct_real(k, gci)) { ++st.sturm_pruned; brack_ok = false; break; }
                        need_sturm = true;
                    }
                    if (sL == -elo) nr[i] = {-bll, blr};
                    else if (sR == elo) nr[i] = {-bhl, bhr};
                    else { nr[i] = {-bll, bhr}; ++st.uncert; }
                }
            } else {
                if (!need_sturm) {
                    int64_t gci[8]; for (int j = 0; j <= k; ++j) gci[j] = BINOM[7 - j][k - j] * a[j];
                    if (!exact_sturm_all_distinct_real(k, gci)) { ++st.sturm_pruned; brack_ok = false; break; }
                    need_sturm = true;
                }
                nr[i] = {-dmin(bll, bhl), dmax(blr, bhr)};
                ++st.uncert;
            }
            if (k >= 5) {
                Iv vgn = eval_Gk(k + 1, gc_nxt, nr[i], true);
                if (((k - i) & 1) == 1) { if (vgn.nlo < inc_hi) inc_hi = vgn.nlo; }
                else { if (-vgn.hi > inc_lo) inc_lo = -vgn.hi; }
                if (std::ceil(inc_lo) > std::floor(inc_hi)) { brack_ok = false; break; }
            }
        }
        if (!brack_ok) continue;
        walk7(k + 1, a, nr, olo, ohi, amgm, st);
    }
}

void run_deg7_slice(int s1, int a2, Stats7& st) {
    int s7 = 6 * s1 * s1 - 14 * a2;
    int T2 = s1 * s1 - 2 * a2;
    i128 t7 = 1;
    for (int i = 0; i < 7; ++i) t7 *= T2;
    uint64_t q7 = static_cast<uint64_t>(t7 / 823543);
    int64_t amgm = static_cast<int64_t>(std::sqrt(static_cast<double>(q7))) + 1;
    while (static_cast<u128>(amgm) * amgm > q7) --amgm;
    double mu_hi = static_cast<double>(s1) / 7.0;
    double mu_nlo = static_cast<double>(-s1) / 7.0;
    double R_hi = std::sqrt(static_cast<double>(6 * s7)) / 7.0;
    double ohi = mu_hi + R_hi, olo = -(mu_nlo + R_hi);
    double d2_hi = std::sqrt(static_cast<double>(6 * s7)) / 42.0;
    double d2_lo = std::nextafter(d2_hi, 0.0);
    while (d2_lo * d2_lo * 1764.0 > static_cast<double>(6 * s7)) d2_lo = std::nextafter(d2_lo, 0.0);
    d2_lo = std::nextafter(std::nextafter(d2_lo, 0.0), 0.0);
    Iv r2[2] = {{mu_nlo + d2_hi, mu_hi - d2_lo}, {mu_nlo - d2_lo, mu_hi + d2_hi}};
    int64_t a[8] = {1, -s1, a2, 0, 0, 0, 0, 0};
    walk7(3, a, r2, olo, ohi, amgm, st);
}

// ---------------------------------------------------------------------------
// Canonical Dual-Track Hit Ledgers (Independently Audited via Bareiss + Euler)
// ---------------------------------------------------------------------------

struct OcticHit {
    int64_t poly[9];
    uint64_t expected_D;
    uint64_t r2_k;
    uint64_t expected_dF;
};

constexpr OcticHit TRACK1_WP095_HITS[9] = {
    {{1, -1, -11,  4, 28,  -7, -13,   2,  1},    227062598912ULL,  2,  56765649728ULL},
    {{1, -1, -12, -1, 34,  19, -15, -12, -2},    907448265728ULL,  4,  56715516608ULL},
    {{1, -1, -12, 13, 22, -18, -16,   6,  4},    227062598912ULL,  2,  56765649728ULL},
    {{1, -2,  -8, 14, 16, -20, -10,   4,  1},   3645342814208ULL,  8,  56958481472ULL},
    {{1, -1, -12,  5, 46,   3, -48, -11,  1},  14539568644096ULL,  8, 227180760064ULL},
    {{1, -2, -10, 16, 27, -30,  -9,   4,  1},   3628983140352ULL,  8,  56702861568ULL},
    {{1, -2, -10, 16, 28, -30, -22,  16, -1},  14476063080448ULL, 16,  56547121408ULL},
    {{1, -2, -11, 12, 43,  -6, -52, -28, -4},  14548351926272ULL,  8, 227317998848ULL},
    {{1, -2, -11, 18, 37, -42, -32,  16, -1},  14545381818368ULL,  4, 909086363648ULL},
};

constexpr OcticHit TRACK2_WINDOW_HITS[13] = {
    {{1, -1, -12,  4, 49,  11, -66, -44,  -4},     227833925888ULL,  2,    56958481472ULL},
    {{1, -2, -11, 30,  5, -64,  44,   0,  -2},    2788314841088ULL,  4,   174269677568ULL},
    {{1, -2,  -8, 14, 16, -20, -10,   4,   1},    3645342814208ULL,  8,    56958481472ULL},
    {{1, -4,  -4, 24,  4, -40,   0,  16,  -1},    5680373760000ULL, 16,    22188960000ULL},
    {{1, -4,  -4, 28, -6, -52,  28,  12,  -4},    5680373760000ULL, 16,    22188960000ULL},
    {{1, -4,  -5, 26,  6, -36, -17,   2,   1},    7852986658816ULL,  1,  7852986658816ULL},
    {{1, -4,  -5, 32, -9, -64,  40,  36, -26},    7852986658816ULL,  1,  7852986658816ULL},
    {{1,  0, -12,  4, 40, -24, -32,  20,   1},   12793282560000ULL, 25,    20469252096ULL},
    {{1, -1, -12, 12, 37, -27, -38,  16,   8},   14505858940928ULL, 32,    14165877872ULL},
    {{1, -1, -11,  4, 34,   2, -23,  -5,   1},   16601259179648ULL,  1, 16601259179648ULL},
    {{1,  0, -12,  0, 47,   0, -66,   0,  22},   27357622566912ULL,  8,   427462852608ULL},
    {{1, -2, -11, 18, 22, -16, -15,   0,   1},   27445991519232ULL, 11,   226826376192ULL},
    {{1,  0, -12,  0, 38,   0, -30,   0,   1}, 1566974125080576ULL, 81,   238831599616ULL},
};

struct SepticHit {
    int64_t poly[8];
    uint64_t expected_D;
};

constexpr SepticHit DEG7_HITS[6] = {
    {{1, -1, -11, 11, 35, -33, -31,  27},   56823117376ULL},
    {{1, -1, -16, 15, 60, -52, -38,   7}, 2336961049515625ULL},
    {{1, -2, -12, 16, 44, -28, -44,  12},  32730115608576ULL},
    {{1, -2, -15, 18, 49,   2, -29, -11},   43330169281ULL},
    {{1, -2, -16, 18, 68, -24, -92, -36},   3636679512064ULL},
    {{1, -3, -12, 38, -4, -31,   6,   4}, 264259421699364ULL},
};

void fail_msg(const char* msg) {
    std::fprintf(stderr, "FAIL: %s\n", msg);
    std::exit(1);
}

} // namespace

int main(int argc, char** argv) {
    bool full_scan = false;
    for (int i = 1; i < argc; ++i) {
        if (std::strcmp(argv[i], "--full-scan") == 0) full_scan = true;
    }

    if (std::fesetround(FE_UPWARD) != 0) fail_msg("fesetround(FE_UPWARD) failed");
    init_primes();

    std::printf("=== Paper #15 (PC-VIII) Freestanding Zero-Heap C++20 Hardware-FENV Oracle (6 Gates) ===\n");

    // -----------------------------------------------------------------------
    // C1: Exact E_6/E_7 Integer Ceilings, Slice Counts, & 6 Zero-Index LUTs
    // -----------------------------------------------------------------------
    int slices7 = 0, slices8 = 0;
    for (int s1 = 0; s1 <= 3; ++s1)
        for (int a2 = 4; a2 >= -20; --a2) { int s7 = 6 * s1 * s1 - 14 * a2; if (s7 > 0 && s7 <= 261) ++slices7; }
    for (int s1 = 0; s1 <= 4; ++s1)
        for (int a2 = 6; a2 >= -15; --a2) { int s8 = 7 * s1 * s1 - 16 * a2; if (s8 > 0 && s8 <= 204) ++slices8; }
    if (slices7 != 73 || slices8 != 62) fail_msg("C1 slice counts mismatch");
    // Exact integer boundary checks: 21 * 262^6 > 64 * 7^6 * D_MAX and 207^7 > 2^24 * D_MAX
    u128 lhs7 = static_cast<u128>(21) * 262 * 262 * 262 * 262 * 262 * 262;
    u128 rhs7 = static_cast<u128>(64) * 117649 * static_cast<u128>(D_MAX);
    u128 lhs8 = static_cast<u128>(207) * 207 * 207 * 207 * 207 * 207 * 207;
    u128 rhs8 = static_cast<u128>(16777216) * static_cast<u128>(D_MAX);
    if (!(lhs7 > rhs7 && lhs8 > rhs8)) fail_msg("C1 exact integer Hermite bounds failed");

    const PartSpec p_d8_2[5] = {
        {2, {1,1,0,0}, {1,7,0,0}}, {2, {2,1,0,0}, {1,6,0,0}},
        {2, {3,1,0,0}, {1,5,0,0}}, {2, {4,1,0,0}, {1,4,0,0}}, {1, {8,0,0,0}, {1,0,0,0}}
    };
    const PartSpec p_d8_3[4] = {
        {1, {1,0,0,0}, {8,0,0,0}}, {2, {1,1,0,0}, {4,4,0,0}},
        {2, {1,1,0,0}, {3,5,0,0}}, {1, {2,0,0,0}, {4,0,0,0}}
    };
    const PartSpec p_d7_2[1] = {{1, {1,0,0,0}, {7,0,0,0}}};
    const PartSpec p_d7_3[1] = {{3, {1,1,1,0}, {1,2,4,0}}};
    const PartSpec p_d7_57[2] = {{3, {1,1,1,0}, {1,2,4,0}}, {3, {1,1,1,0}, {1,3,3,0}}};

    int c_d8_p2 = build_lut_static(2, 8, p_d8_2, 5, false, D8_P2);
    int c_d8_p3 = build_lut_static(3, 8, p_d8_3, 4, false, D8_P3);
    int c_d7_p2 = build_lut_static(2, 7, p_d7_2, 1, true,  D7_P2);
    int c_d7_p3 = build_lut_static(3, 7, p_d7_3, 1, false, D7_P3);
    int c_d7_p5 = build_lut_static(5, 7, p_d7_57, 2, false, D7_P5);
    int c_d7_p7 = build_lut_static(7, 7, p_d7_57, 2, false, D7_P7);
    if (c_d8_p2 != 89 || c_d8_p3 != 1668 || c_d7_p2 != 18 ||
        c_d7_p3 != 432 || c_d7_p5 != 17505 || c_d7_p7 != 170625) {
        fail_msg("C1 LUT size mismatch");
    }
    std::printf("[PASS] C1 E6/E7 Ceilings & Zero-Index LUTs: slices=(%d,%d) d8=(%d/256,%d/6561) d7=(%d,%d,%d,%d)\n",
        slices7, slices8, c_d8_p2, c_d8_p3, c_d7_p2, c_d7_p3, c_d7_p5, c_d7_p7);

    // -----------------------------------------------------------------------
    // C2: Live Hardware-FE_UPWARD Outward Rolle-Sturm Mirror-Symmetry Sweep
    // -----------------------------------------------------------------------
    Stats8 st8_ci;
    for (int a2 = -1; a2 >= -9; --a2) run_deg8_slice(0, a2, st8_ci);
    if (st8_ci.uncert != 0 || st8_ci.ovf != 0 || st8_ci.s0_pos != st8_ci.s0_neg || st8_ci.tr != 184) {
        fail_msg("C2 deg-8 live FE_UPWARD sweep mismatch");
    }
    Stats7 st7_ci;
    for (int a2 = -1; a2 >= -12; --a2) run_deg7_slice(0, a2, st7_ci);
    if (st7_ci.uncert != 0 || st7_ci.ovf != 0 || st7_ci.s0_pos != st7_ci.s0_neg || st7_ci.win115 != 0) {
        fail_msg("C2 deg-7 live FE_UPWARD sweep mismatch");
    }
    std::printf("[PASS] C2 Live Hardware-FE_UPWARD Sweeps: d8(0,-1..-9) tr=%llu sym=%llu==%llu(+%llu) uncert=0 | d7(0,-1..-12) tr=%llu sym=%llu==%llu win115=0\n",
        static_cast<unsigned long long>(st8_ci.tr), static_cast<unsigned long long>(st8_ci.s0_pos),
        static_cast<unsigned long long>(st8_ci.s0_neg), static_cast<unsigned long long>(st8_ci.s0_zero),
        static_cast<unsigned long long>(st7_ci.p2357_tr), static_cast<unsigned long long>(st7_ci.s0_pos),
        static_cast<unsigned long long>(st7_ci.s0_neg));

    // -----------------------------------------------------------------------
    // C3: All 9 Track-1 + All 13 Track-2 + All 6 Deg-7 Hits + Zero-libm Euler
    // -----------------------------------------------------------------------
    for (int i = 0; i < 9; ++i) {
        i128 d128 = 0;
        if (hermite_bareiss_tr(8, TRACK1_WP095_HITS[i].poly, d128) != 1) fail_msg("C3 Track1 Bareiss TR fail");
        uint64_t D = static_cast<uint64_t>(d128);
        if (D != TRACK1_WP095_HITS[i].expected_D) fail_msg("C3 Track1 disc mismatch");
        if (bigint_sturm_root_count(8, TRACK1_WP095_HITS[i].poly) != 8) fail_msg("C3 Track1 BigInt Sturm fail");
        uint64_t k2 = TRACK1_WP095_HITS[i].r2_k * TRACK1_WP095_HITS[i].r2_k;
        if (D % k2 != 0 || D / k2 != TRACK1_WP095_HITS[i].expected_dF || D / k2 <= 63ULL * static_cast<uint64_t>(D_MAX)) {
            fail_msg("C3 Track1 Round-2 d_F check fail");
        }
    }
    for (int i = 0; i < 13; ++i) {
        i128 d128 = 0;
        if (hermite_bareiss_tr(8, TRACK2_WINDOW_HITS[i].poly, d128) != 1) fail_msg("C3 Track2 Bareiss TR fail");
        uint64_t D = static_cast<uint64_t>(d128);
        if (D != TRACK2_WINDOW_HITS[i].expected_D) fail_msg("C3 Track2 disc mismatch");
        if (bigint_sturm_root_count(8, TRACK2_WINDOW_HITS[i].poly) != 8) fail_msg("C3 Track2 BigInt Sturm fail");
        if (!D8_P2[paidx(8, TRACK2_WINDOW_HITS[i].poly, 2)] || !D8_P3[paidx(8, TRACK2_WINDOW_HITS[i].poly, 3)]) {
            fail_msg("C3 Track2 LUT check fail");
        }
        if (has_simple_root_mod(8, TRACK2_WINDOW_HITS[i].poly, 5) || has_simple_root_mod(8, TRACK2_WINDOW_HITS[i].poly, 7)) {
            fail_msg("C3 Track2 p=5,7 simple root fail");
        }
        if (!euler_passes_deg8(TRACK2_WINDOW_HITS[i].poly, D, static_cast<double>(D_MIN_R7))) {
            fail_msg("C3 Track2 FE_UPWARD algebraic Euler fail");
        }
        uint64_t k2 = TRACK2_WINDOW_HITS[i].r2_k * TRACK2_WINDOW_HITS[i].r2_k;
        if (D % k2 != 0 || D / k2 != TRACK2_WINDOW_HITS[i].expected_dF || D / k2 <= 15ULL * static_cast<uint64_t>(D_MAX)) {
            fail_msg("C3 Track2 Round-2 d_F check fail");
        }
    }
    for (int i = 0; i < 6; ++i) {
        i128 d128 = 0;
        if (hermite_bareiss_tr(7, DEG7_HITS[i].poly, d128) != 1) fail_msg("C3 Deg7 Bareiss TR fail");
        if (static_cast<uint64_t>(d128) != DEG7_HITS[i].expected_D) fail_msg("C3 Deg7 disc mismatch");
    }
    std::printf("[PASS] C3 Dual-Track Hits & Zero-libm FE_UPWARD Euler: 9/9 Track-1 (>=56.55B) + 13/13 Track-2 (>=14.17B) + 6/6 Deg-7 exact\n");

    // -----------------------------------------------------------------------
    // C4: Preserved Negatives NEG-M51 (4,2 Ghosts) & NEG-M52 (__int128 Sturm)
    // -----------------------------------------------------------------------
    const int64_t ghost8[9]  = {1, -1, -11, 8, 36, -5, -43, -20, -2};
    const int64_t ghost15[9] = {1, -2,  -9, 7, 23,  0, -11,  -4, -1};
    const int64_t ghostA8[9] = {1,  0, -12, 0, 18,  0,   0,   0,  1};
    const int64_t* ghosts[3] = {ghost8, ghost15, ghostA8};
    for (int i = 0; i < 3; ++i) {
        bool is_tr = true; i128 det = 0;
        hermite_det_i64_small(8, ghosts[i], is_tr, det);
        if (is_tr || det <= 0) fail_msg("C4 NEG-M51 ghost check failed");
        if (bigint_sturm_root_count(8, ghosts[i]) != 4) fail_msg("C4 NEG-M51 ghost real root count != 4");
    }
    const int64_t neg52_fp[9] = {1, -4, -8, 42, 3, -127, 73, 91, -70};
    const int64_t neg52_fr[9] = {1,  1,-14,-10,45,   21,-46, -8,  11};
    int fp_exact = bigint_sturm_root_count(8, neg52_fp);
    int fp_wrap  = u128_wrapped_sturm_buggy(8, neg52_fp);
    int fp_chk   = i128_sturm_checked(8, neg52_fp);
    int fr_exact = bigint_sturm_root_count(8, neg52_fr);
    int fr_wrap  = u128_wrapped_sturm_buggy(8, neg52_fr);
    int fr_chk   = i128_sturm_checked(8, neg52_fr);
    i128 fr_disc = 0;
    if (!(fp_exact == 6 && fp_wrap == 8 && fp_chk == -1)) fail_msg("C4 NEG-M52 FP trap mismatch");
    if (!(fr_exact == 8 && fr_wrap == 6 && fr_chk == -1)) fail_msg("C4 NEG-M52 FR trap mismatch");
    if (hermite_bareiss_tr(8, neg52_fp, fr_disc) != 0) fail_msg("C4 NEG-M52 FP Bareiss should reject");
    if (hermite_bareiss_tr(8, neg52_fr, fr_disc) != 1) fail_msg("C4 NEG-M52 FR Bareiss should accept");
    std::printf("[PASS] C4 Preserved Negatives: NEG-M51 3/3 (4,2) ghosts blocked (D>0, real=4) | NEG-M52 FP(6->8) & FR(8->6) caught (chk=-1, BigInt+Bareiss exact)\n");

    // -----------------------------------------------------------------------
    // C5: 12/12 Mechanical Falsification & Positive-Control Guards (R1)
    // -----------------------------------------------------------------------
    int guards = 0;
    // F1: Q(zeta_17)+ positive control
    const int64_t q17[9] = {1, 1, -7, -6, 15, 10, -10, -4, 1};
    i128 d17 = 0;
    if (hermite_bareiss_tr(8, q17, d17) == 1 && static_cast<uint64_t>(d17) == 410338673ULL) ++guards;
    // F2: Q(zeta_32)+ positive control
    const int64_t q32[9] = {1, 0, -8, 0, 20, 0, -16, 0, 2};
    i128 d32 = 0;
    if (hermite_bareiss_tr(8, q32, d32) == 1 && static_cast<uint64_t>(d32) == 2147483648ULL) ++guards;
    // F3: Q(zeta_60)+ positive control
    const int64_t q60[9] = {1, 0, -7, 0, 14, 0, -8, 0, 1};
    i128 d60 = 0;
    if (hermite_bareiss_tr(8, q60, d60) == 1 && static_cast<uint64_t>(d60) == 324000000ULL) ++guards;
    // F4: Pohst deg-7 positive control
    const int64_t p7[8] = {1, -1, -6, 4, 10, -4, -4, 1};
    i128 dp7 = 0;
    if (hermite_bareiss_tr(7, p7, dp7) == 1 && static_cast<uint64_t>(dp7) == 20134393ULL) ++guards;
    // F5: Q(zeta_29)+ deg-7 control
    const int64_t q29[8] = {1, 1, -12, -7, 28, 14, -9, 1};
    i128 dq29 = 0;
    if (hermite_bareiss_tr(7, q29, dq29) == 1 && static_cast<uint64_t>(dq29) == 414613ULL * 414613ULL) ++guards;
    // F6: Repeated-root polynomial rejected (disc = 0)
    const int64_t rep[9] = {1, -2, 1, 0, 0, 0, 0, 0, 0};
    i128 drep = 0;
    if (hermite_bareiss_tr(8, rep, drep) == 0 && bigint_sturm_root_count(8, rep) == -1) ++guards;
    // F7: NEG-M51 ghost8 rejected
    if (hermite_bareiss_tr(8, ghost8, drep) == 0) ++guards;
    // F8: NEG-M52 FP trap rejected by checked Sturm + BigInt + Bareiss
    if (fp_exact == 6 && fp_wrap == 8 && fp_chk == -1) ++guards;
    // F9: NEG-M52 FR trap rescued by checked Sturm + BigInt + Bareiss
    if (fr_exact == 8 && fr_wrap == 6 && fr_chk == -1) ++guards;
    // F10: Q(zeta_17)+ rejected by D8_P2 Nauru LUT (c_2 = 0 != 1)
    if (!D8_P2[paidx(8, q17, 2)]) ++guards;
    // F11: Excluded boundary slices 7S=262 & 8S=207 strictly violate Hermite ceiling
    if (lhs7 > rhs7 && lhs8 > rhs8) ++guards;
    // F12: Exact Z[x] factorization of SQ115 #4 = (x^4 - 2x^3 - 7x^2 + 8x + 1)(x^4 - 4x^2 + 1)
    {
        const int64_t fa[5] = {1, -2, -7, 8, 1};
        const int64_t fb[5] = {1, 0, -4, 0, 1};
        const int64_t sq4[9] = {1, -2, -11, 16, 30, -34, -11, 8, 1};
        int64_t prod[9] = {0};
        for (int i = 0; i <= 4; ++i) for (int j = 0; j <= 4; ++j) prod[i + j] += fa[i] * fb[j];
        bool eq = true;
        for (int i = 0; i <= 8; ++i) if (prod[i] != sq4[i]) eq = false;
        if (eq) ++guards;
    }
    if (guards != 12) fail_msg("C5 R1 guards failed");
    std::printf("[PASS] C5 Mechanical Falsification & Positive Controls: %d/12 CAUGHT (0 misses)\n", guards);

    // -----------------------------------------------------------------------
    // C6: Keyed SplitMix64 RCT-20 & Order-Invariant 3-Plane Seam Parity
    // -----------------------------------------------------------------------
    uint64_t xor_fwd = 0, fnv_seq = FNV_OFFSET;
    uint64_t xor_rev = 0;
    int rct_viol = 0;

    // 512 keyed trials: universal deg-8 Laguerre-Samuelson + Hankel PSD + Lemma 4.1 Euler identity
    for (uint64_t trial = 0; trial < 512; ++trial) {
        uint64_t st = SEED_P15 ^ (trial * 0x9E3779B97F4A7C15ULL);
        int64_t r[8];
        int64_t s1 = 0;
        for (int i = 0; i < 8; ++i) {
            r[i] = static_cast<int64_t>(splitmix64_next(st) % 41ULL) - 20LL;
            s1 += r[i];
        }
        i128 y[8], S2 = 0, S3 = 0, S4 = 0;
        for (int i = 0; i < 8; ++i) {
            y[i] = 8 * static_cast<i128>(r[i]) - static_cast<i128>(s1);
            i128 y2 = y[i] * y[i];
            S2 += y2;
            S3 += y2 * y[i];
            S4 += y2 * y2;
        }
        if (8 * y[0] * y[0] > 7 * S2) ++rct_viol;
        if (8 * S2 * S4 < 8 * S3 * S3 + S2 * S2 * S2) ++rct_viol;
        uint64_t p = static_cast<uint64_t>(PRIMES_30K[splitmix64_next(st) % static_cast<uint64_t>(N_EULER_PRIMES + 4)]);
        u128 u = static_cast<u128>(p) * p;
        u128 e_lhs = (3 * u - 2) * (3 * u - 2) * (3 * u - 2);
        u128 e_rhs = 27 * u * (u - 1) * (u - 1) + (9 * u - 8);
        if (e_lhs != e_rhs || (9 * u - 8) < 28) ++rct_viol;

        uint64_t val = ((static_cast<uint64_t>(S2) & 0xFFFFFFFFULL) << 32) ^
                       (static_cast<uint64_t>(S4) & 0xFFFFFFFFULL) ^
                       static_cast<uint64_t>(9 * u - 8);
        uint64_t tag = mix64_tag(0x50150000ULL + trial, val);
        xor_fwd ^= tag;
        fnv_seq = fnv1a64_u64(fnv_seq, tag);
    }
    // Reverse order check for exact order-invariance
    for (int64_t trial = 511; trial >= 0; --trial) {
        uint64_t ut = static_cast<uint64_t>(trial);
        uint64_t st = SEED_P15 ^ (ut * 0x9E3779B97F4A7C15ULL);
        int64_t r[8], s1 = 0;
        for (int i = 0; i < 8; ++i) { r[i] = static_cast<int64_t>(splitmix64_next(st) % 41ULL) - 20LL; s1 += r[i]; }
        i128 S2 = 0, S4 = 0;
        for (int i = 0; i < 8; ++i) { i128 yi = 8 * static_cast<i128>(r[i]) - s1; i128 y2 = yi * yi; S2 += y2; S4 += y2 * y2; }
        uint64_t p = static_cast<uint64_t>(PRIMES_30K[splitmix64_next(st) % static_cast<uint64_t>(N_EULER_PRIMES + 4)]);
        u128 u = static_cast<u128>(p) * p;
        uint64_t val = ((static_cast<uint64_t>(S2) & 0xFFFFFFFFULL) << 32) ^
                       (static_cast<uint64_t>(S4) & 0xFFFFFFFFULL) ^
                       static_cast<uint64_t>(9 * u - 8);
        xor_rev ^= mix64_tag(0x50150000ULL + ut, val);
    }
    if (rct_viol != 0 || xor_fwd != xor_rev) fail_msg("C6 RCT-20 failed");

    // Fold deterministic structural invariants into the 3-plane seam digest
    const uint64_t anchors[] = {
        static_cast<uint64_t>(slices7), static_cast<uint64_t>(slices8),
        static_cast<uint64_t>(c_d8_p2), static_cast<uint64_t>(c_d8_p3),
        static_cast<uint64_t>(c_d7_p2), static_cast<uint64_t>(c_d7_p3),
        static_cast<uint64_t>(c_d7_p5), static_cast<uint64_t>(c_d7_p7),
        static_cast<uint64_t>(3),
        (static_cast<uint64_t>(fp_exact) << 8) | static_cast<uint64_t>(fp_wrap),
        (static_cast<uint64_t>(fr_exact) << 8) | static_cast<uint64_t>(fr_wrap),
        TRACK1_WP095_HITS[6].expected_dF, // 56,547,121,408
        TRACK2_WINDOW_HITS[8].expected_dF, // 14,165,877,872
        DEG7_HITS[3].expected_D,           // 43,330,169,281
        static_cast<uint64_t>(D_MIN_R7), static_cast<uint64_t>(D_MIN_PC7), static_cast<uint64_t>(D_MAX),
        static_cast<uint64_t>(guards),
    };
    for (size_t i = 0; i < sizeof(anchors) / sizeof(anchors[0]); ++i) {
        uint64_t tag = mix64_tag(0x5015A000ULL + static_cast<uint64_t>(i), anchors[i]);
        xor_fwd ^= tag;
        fnv_seq = fnv1a64_u64(fnv_seq, tag);
    }
    std::printf("[PASS] C6 Keyed SplitMix64 Seam (512 trials, order_inv=1): xor=0x%016llx fnv=0x%016llx\n",
        static_cast<unsigned long long>(xor_fwd), static_cast<unsigned long long>(fnv_seq));

    if (full_scan) {
        Stats8 st8_full;
        for (int s1 = 0; s1 <= 4; ++s1)
            for (int a2 = 6; a2 >= -15; --a2) {
                int s8 = 7 * s1 * s1 - 16 * a2;
                if (s8 > 0 && s8 <= 204) run_deg8_slice(s1, a2, st8_full);
            }
        std::printf("[FULL-SCAN] Deg-8 62 slices: leaves=%llu tr=%llu s0_sym=%llu==%llu(+%llu) uncert=%llu win_hits=%d\n",
            static_cast<unsigned long long>(st8_full.leaves), static_cast<unsigned long long>(st8_full.tr),
            static_cast<unsigned long long>(st8_full.s0_pos), static_cast<unsigned long long>(st8_full.s0_neg),
            static_cast<unsigned long long>(st8_full.s0_zero), static_cast<unsigned long long>(st8_full.uncert),
            st8_full.win_cnt);
        Stats7 st7_full;
        for (int s1 = 0; s1 <= 3; ++s1)
            for (int a2 = 4; a2 >= -20; --a2) {
                int s7 = 6 * s1 * s1 - 14 * a2;
                if (s7 > 0 && s7 <= 261) run_deg7_slice(s1, a2, st7_full);
            }
        std::printf("[FULL-SCAN] Deg-7 73 slices: p2=%llu p2357_tr=%llu sq=%llu s0_sym=%llu==%llu uncert=%llu win115=%llu\n",
            static_cast<unsigned long long>(st7_full.p2_leaves), static_cast<unsigned long long>(st7_full.p2357_tr),
            static_cast<unsigned long long>(st7_full.p2357_sq), static_cast<unsigned long long>(st7_full.s0_pos),
            static_cast<unsigned long long>(st7_full.s0_neg), static_cast<unsigned long long>(st7_full.uncert),
            static_cast<unsigned long long>(st7_full.win115));
    }

    return 0;
}
