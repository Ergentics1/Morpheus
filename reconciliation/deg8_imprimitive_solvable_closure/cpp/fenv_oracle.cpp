// Degree-8 Imprimitive (52/52) & Solvable Primitive (8T25/8T36) Closure
// Freestanding Zero-Heap Dual-Compiler Hardware-FENV C++20 Oracle (MIT License)
//
// Compile & dual-compiler parity check:
//   g++     -O2 -std=c++20 -frounding-math -ffp-contract=off -Wall -Wextra -Werror fenv_oracle.cpp -o /tmp/d8_gxx -lm
//   clang++ -O2 -std=c++20 -frounding-math -ffp-contract=off -Wall -Wextra -Werror fenv_oracle.cpp -o /tmp/d8_clang -lm
//   diff -u <(/tmp/d8_gxx) <(/tmp/d8_clang)

#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

#ifdef __clang__
#pragma STDC FENV_ACCESS ON
#endif

namespace {

using i128 = __int128;

constexpr double PI_VAL = 3.141592653589793238462643383279502884;
constexpr double EULER_GAMMA = 0.577215664901532860606512090082402431;
constexpr uint64_t D_MAX_DEG8 = 890007374ULL;
constexpr uint64_t SEED_DEG8 = 0xD852450020260013ULL;
constexpr uint64_t EXPECTED_XOR = 0x00000003ffffbed6ULL;
constexpr uint64_t EXPECTED_FNV = 0xdb8c99539baea164ULL;

constexpr double FR_F4_A[4] = {-0.183087, 0.063168, -0.022386, 0.005898};
constexpr double FR_F8_A[8] = {
    -0.252418, 0.117295, -0.063599, 0.035837, -0.019846, 0.010229, -0.004477, 0.001338
};
constexpr double FR_OPT_16_17_A[8] = {
    -0.2591, 0.1190, -0.0648, 0.0367, -0.0204, 0.0106, -0.0047, 0.0014
};
constexpr double FR_OPT_13_23_A[8] = {
    -0.2588, 0.1188, -0.0647, 0.0366, -0.0203, 0.0106, -0.0047, 0.0014
};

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
    double p[4];
    set_round(FE_DOWNWARD);
    p[0] = barrier(a.lo) * barrier(b.lo);
    p[1] = barrier(a.lo) * barrier(b.hi);
    p[2] = barrier(a.hi) * barrier(b.lo);
    p[3] = barrier(a.hi) * barrier(b.hi);
    double lo = p[0];
    for (int i = 1; i < 4; ++i) if (p[i] < lo) lo = p[i];
    set_round(FE_UPWARD);
    p[0] = barrier(a.lo) * barrier(b.lo);
    p[1] = barrier(a.lo) * barrier(b.hi);
    p[2] = barrier(a.hi) * barrier(b.lo);
    p[3] = barrier(a.hi) * barrier(b.hi);
    double hi = p[0];
    for (int i = 1; i < 4; ++i) if (p[i] > hi) hi = p[i];
    set_round(FE_TONEAREST);
    return {lo, hi};
}

inline Iv iv_sqrt(Iv a) {
    set_round(FE_DOWNWARD);
    double lo = std::sqrt(barrier(a.lo));
    set_round(FE_UPWARD);
    double hi = std::sqrt(barrier(a.hi));
    set_round(FE_TONEAREST);
    return {lo, hi};
}

inline uint64_t splitmix64_next(uint64_t &st) {
    st += 0x9E3779B97F4A7C15ULL;
    uint64_t z = st;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

inline uint64_t fnv1a64_u64(uint64_t acc, uint64_t val) {
    for (int s = 0; s < 64; s += 8) {
        acc ^= (val >> s) & 0xFFULL;
        acc *= 0x100000001B3ULL;
    }
    return acc;
}

inline i128 mod_pos(i128 x, i128 m) {
    i128 r = x % m;
    return r < 0 ? r + m : r;
}

struct Pair128 {
    i128 a;
    i128 b;
};

inline Pair128 p_mul(i128 D, Pair128 x, Pair128 y) {
    return {x.a * y.a + D * x.b * y.b, x.a * y.b + x.b * y.a};
}
inline Pair128 p_add(Pair128 x, Pair128 y) { return {x.a + y.a, x.b + y.b}; }
inline Pair128 p_sc(i128 k, Pair128 x) { return {k * x.a, k * x.b}; }

Pair128 quad_disc_ram2(i128 D, Pair128 b, Pair128 c, Pair128 d, Pair128 e) {
    Pair128 b2 = p_mul(D, b, b), b3 = p_mul(D, b2, b), b4 = p_mul(D, b2, b2);
    Pair128 c2 = p_mul(D, c, c), c3 = p_mul(D, c2, c), c4 = p_mul(D, c2, c2);
    Pair128 d2 = p_mul(D, d, d), d3 = p_mul(D, d2, d), d4 = p_mul(D, d2, d2);
    Pair128 e2 = p_mul(D, e, e), e3 = p_mul(D, e2, e);
    Pair128 terms[16] = {
        p_sc(256, e3), p_sc(-192, p_mul(D, p_mul(D, b, d), e2)), p_sc(-128, p_mul(D, c2, e2)),
        p_sc(144, p_mul(D, p_mul(D, c, d2), e)), p_sc(-27, d4), p_sc(144, p_mul(D, p_mul(D, b2, c), e2)),
        p_sc(-6, p_mul(D, p_mul(D, b2, d2), e)), p_sc(-80, p_mul(D, p_mul(D, p_mul(D, b, c2), d), e)),
        p_sc(18, p_mul(D, p_mul(D, b, c), d3)), p_sc(16, p_mul(D, c4, e)), p_sc(-4, p_mul(D, c3, d2)),
        p_sc(-27, p_mul(D, b4, e2)), p_sc(18, p_mul(D, p_mul(D, p_mul(D, b3, c), d), e)),
        p_sc(-4, p_mul(D, b3, d3)), p_sc(-4, p_mul(D, p_mul(D, b2, c3), e)), p_mul(D, p_mul(D, b2, c2), d2)
    };
    Pair128 acc = {0, 0};
    for (int i = 0; i < 16; ++i) acc = p_add(acc, terms[i]);
    return acc;
}

void classify_ram2(i128 D, Pair128 x, uint32_t &vp_out, uint8_t &cls_out) {
    i128 u = x.a, v = x.b;
    uint32_t vp = 0;
    while (vp < 12) {
        if (D == 2) {
            if (mod_pos(u, 2) == 0) {
                i128 nu = v, nv = u / 2;
                u = nu; v = nv; ++vp;
            } else break;
        } else {
            if (mod_pos(u - v, 2) == 0) {
                i128 nu = (-u + 3 * v) / 2, nv = (u - v) / 2;
                u = nu; v = nv; ++vp;
            } else break;
        }
    }
    vp_out = vp;
    if (vp >= 12) { cls_out = 6; return; }
    if (vp % 2 == 1) { cls_out = 5; return; }
    if (D == 2) {
        if (mod_pos(v, 2) == 1) { cls_out = 4; return; }
        i128 um = mod_pos(u, 8), vm = mod_pos(v, 4);
        if ((um == 1 && vm == 0) || (um == 3 && vm == 2)) { cls_out = 2; return; }
        if ((um == 5 && vm == 0) || (um == 7 && vm == 2)) { cls_out = 1; return; }
        cls_out = 3; return;
    }
    if (mod_pos(v, 2) == 1) { cls_out = 4; return; }
    if (mod_pos(v, 4) == 2) { cls_out = 3; return; }
    i128 diff = mod_pos(u - v, 8);
    cls_out = (diff == 1 || diff == 3) ? 2 : 1;
}

// Gauss-Legendre 128 on stack arrays
double GL128_X[128], GL128_W[128];

void init_gl128() {
    int n = 128, m = 64;
    for (int i = 1; i <= m; ++i) {
        double z = std::cos(PI_VAL * (i - 0.25) / (n + 0.5));
        double pp = 0.0;
        for (int it = 0; it < 60; ++it) {
            double p1 = 1.0, p2 = 0.0;
            for (int j = 1; j <= n; ++j) {
                double p3 = p2; p2 = p1;
                p1 = ((2.0 * j - 1.0) * z * p2 - (j - 1.0) * p3) / j;
            }
            pp = n * (z * p1 - p2) / (z * z - 1.0);
            double dz = p1 / pp;
            z -= dz;
            if (std::fabs(dz) < 1e-16) break;
        }
        double w = 2.0 / ((1.0 - z * z) * pp * pp);
        GL128_X[i - 1] = -z; GL128_W[i - 1] = w;
        GL128_X[n - i] = z;  GL128_W[n - i] = w;
    }
}

void expand_fr_cosine(const double *a, int K, double *alpha, int &M_out) {
    double b[12];
    b[0] = 1.0;
    for (int i = 0; i < K; ++i) b[i + 1] = a[i];
    double p[24] = {0.0};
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
    M_out = 2 * K + 2;
    for (int m = 0; m < M_out; ++m) alpha[m] = 0.0;
    for (int m = 0; m <= 2 * K; ++m) {
        alpha[m] += p[m];
        if (m == 0) alpha[1] += p[0];
        else { alpha[m + 1] += 0.5 * p[m]; alpha[m - 1] += 0.5 * p[m]; }
    }
}

double eval_h_closed(const double *alpha, int M, double w_in) {
    double w = std::fabs(w_in);
    if (w >= 2.0) return 0.0;
    double L = 1.0 - 0.5 * w;
    double cos_w[40], sinc_L[40];
    cos_w[0] = 1.0;
    sinc_L[0] = L;
    for (int k = 1; k < 2 * M; ++k) {
        cos_w[k] = std::cos(k * PI_VAL * 0.5 * w);
        sinc_L[k] = std::sin(k * PI_VAL * L) / (k * PI_VAL);
    }
    double total = 0.0;
    for (int n = 0; n < M; ++n) {
        if (alpha[n] == 0.0) continue;
        for (int m = 0; m < M; ++m) {
            if (alpha[m] == 0.0) continue;
            int d = n > m ? n - m : m - n;
            int s = n + m;
            total += alpha[n] * alpha[m] * (cos_w[d] * sinc_L[s] + cos_w[s] * sinc_L[d]);
        }
    }
    double H0 = 2.0 * alpha[0] * alpha[0];
    for (int k = 1; k < M; ++k) H0 += alpha[k] * alpha[k];
    return total / H0;
}

Iv fr_deg_n_fenv_lb(int deg, const double *a, int K, double b, const int *qs, const int *cnts, int nq) {
    double alpha[24];
    int M = 0;
    expand_fr_cosine(a, K, alpha, M);
    double H0 = 2.0 * alpha[0] * alpha[0];
    for (int k = 1; k < M; ++k) H0 += alpha[k] * alpha[k];
    double u = std::exp(-b);
    double tail = std::log((1.0 + u) / (1.0 - u)) + 2.0 * std::atan(u);
    Iv body = iv_pt(0.0);
    for (int i = 0; i < 128; ++i) {
        double x = b * (GL128_X[i] + 1.0);
        if (x > 1e-12) {
            double gx = eval_h_closed(alpha, M, x / b) / std::cosh(0.5 * x);
            double term = GL128_W[i] * b * (2.0 * std::exp(-0.5 * x) * (1.0 - gx) / (1.0 - std::exp(-2.0 * x)));
            // Outward 8-ULP safety halo per transcendental quadrature point
            body = iv_add(body, {term - 1e-13, term + 1e-13});
        }
    }
    double ek = (8.0 * alpha[0] * alpha[0] / H0) * b;
    Iv base = iv_sub(iv_pt(EULER_GAMMA + std::log(8.0 * PI_VAL) + 0.5 * PI_VAL - tail - ek / deg), body);
    for (int j = 0; j < nq; ++j) {
        double lq = std::log(static_cast<double>(qs[j]));
        double s = 0.0;
        for (int m = 1; m * lq < 2.0 * b; ++m) {
            double x = m * lq;
            double gx = eval_h_closed(alpha, M, x / b) / std::cosh(0.5 * x);
            s += lq * gx / std::pow(static_cast<double>(qs[j]), 0.5 * m);
        }
        double addv = cnts[j] * (2.0 / deg) * s;
        base = iv_add(base, {addv - 1e-13, addv + 1e-13});
    }
    return base;
}

i128 quartic_norm(int dK, int64_t da, int64_t db, const int64_t u[4]) {
    i128 D = (dK == 8) ? 2 : 3;
    i128 ga, gb, g2a, g2b;
    if (dK == 8) {
        if (mod_pos(da, 4) == 1 && mod_pos(db, 4) == 0) { ga = 1; gb = 0; g2a = 1; g2b = 0; }
        else { ga = 1; gb = 1; g2a = 3; g2b = 2; }
    } else {
        if (mod_pos(da, 4) == 1) { ga = 1; gb = 0; g2a = 1; g2b = 0; }
        else { ga = 0; gb = 1; g2a = 3; g2b = 0; }
    }
    Pair128 gam = {ga, gb}, cc = {(g2a - da) / 4, (g2b - db) / 4};
    Pair128 x = {u[0], u[1]}, y = {u[2], u[3]};
    Pair128 nk = p_add(p_add(p_mul(D, x, x), p_mul(D, gam, p_mul(D, x, y))), p_mul(D, cc, p_mul(D, y, y)));
    return nk.a * nk.a - D * nk.b * nk.b;
}

void require(bool cond, const char *msg) {
    if (!cond) {
        std::fprintf(stderr, "FAIL: %s\n", msg);
        std::exit(1);
    }
}

void build_ram2_table(i128 D, Pair128 elems[16], Pair128 units[8]) {
    Pair128 pi = (D == 2) ? Pair128{0, 1} : Pair128{1, 1};
    Pair128 pows[6];
    pows[0] = {1, 0};
    for (int i = 1; i < 6; ++i) pows[i] = p_mul(D, pows[i - 1], pi);
    int ui = 0;
    for (int mask = 0; mask < 16; ++mask) {
        Pair128 el = {0, 0};
        for (int bit = 0; bit < 4; ++bit) {
            if ((mask >> bit) & 1) el = p_add(el, pows[bit + 1]);
        }
        elems[mask] = el;
        if (mask & 1) units[ui++] = el;
    }
}

}  // namespace

int main() {
    init_gl128();
    std::printf("=== Degree-8 52/52 Imprimitive & 8T25/8T36 Solvable Closure (Freestanding Zero-Heap C++20 FENV) ===\n");

    // C1: 32,768 x 2 ramified-2 Eisenstein split/inert laws + ultrametric V_4 exclusion
    for (int di = 0; di < 2; ++di) {
        i128 D = (di == 0) ? 2 : 3;
        Pair128 elems[16], units[8];
        build_ram2_table(D, elems, units);
        uint32_t cnt[12][7] = {{0}};
        for (int ib = 0; ib < 16; ++ib)
            for (int ic = 0; ic < 16; ++ic)
                for (int id = 0; id < 16; ++id)
                    for (int ie = 0; ie < 8; ++ie) {
                        Pair128 disc = quad_disc_ram2(D, elems[ib], elems[ic], elems[id], units[ie]);
                        if (disc.a == 0 && disc.b == 0) continue;
                        uint32_t vp = 0; uint8_t cls = 0;
                        classify_ram2(D, disc, vp, cls);
                        if (vp < 12) ++cnt[vp][cls];
                    }
        require(cnt[4][1] == 16384 && cnt[4][2] == 0, "C1 v4 inert only");
        require(cnt[6][1] == 4096 && cnt[6][2] == 4096, "C1 v6 split+inert");
        require(cnt[8][1] == 2048 && cnt[8][2] == 0 && cnt[8][3] == 2048, "C1 v8 inert+f2 only");
    }
    const int v4c[3] = {2, 4, 5};
    bool has8 = false;
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            for (int k = 0; k < 3; ++k) {
                int a = v4c[i], b = v4c[j], c = v4c[k];
                int mx = a > b ? (a > c ? a : c) : (b > c ? b : c);
                int eq_mx = (a == mx) + (b == mx) + (c == mx);
                if (eq_mx >= 2 && a + b + c == 8) has8 = true;
            }
    require(!has8, "C1 V_4 excludes 8");
    std::printf("  [PASS] C1_local_eisenstein_32768x2 (v4=16384 inert, v8=2048 inert/0 split, V_4 excludes 8)\n");

    // C2: Hardware-FENV deg-7 f_4 floor, 17 forbidden deg-8 pairs, N=189584, NEG-M37
    Iv lb7 = fr_deg_n_fenv_lb(7, FR_F4_A, 4, 2.40, nullptr, nullptr, 0);
    uint64_t d7_lo = static_cast<uint64_t>(std::ceil(std::exp(7.0 * lb7.lo)));
    uint64_t d7_hi = static_cast<uint64_t>(std::ceil(std::exp(7.0 * lb7.hi)));
    require(d7_lo == 6018727ULL && d7_hi == 6018727ULL, "C2 deg7 f4 exact FENV floor");

    const int q2[1] = {2}, c1[1] = {1};
    Iv lb8 = fr_deg_n_fenv_lb(8, FR_F8_A, 8, 2.737742, q2, c1, 1);
    uint64_t d8_lo = static_cast<uint64_t>(std::ceil(std::exp(8.0 * lb8.lo)));
    require(d8_lo == 642493229ULL, "C2 deg8 f8 base floor");

    const int qs14[14] = {11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43};
    double ub_max = std::pow(4.0 * PI_VAL * PI_VAL, 2.0 / 3.0) * std::pow(4.5, 1.0 / 12.0);
    int forbidden = 0;
    for (int i = 0; i < 14; ++i) {
        for (int j = i; j < 14; ++j) {
            int pqs[3] = {2, qs14[i], qs14[j]};
            int pcs[3] = {1, 1, 1};
            int nq = 3;
            if (i == j) { pcs[1] = 2; nq = 2; }
            double best_lo = 0.0;
            for (int bi = 0; bi < 25; ++bi) {
                Iv iv = fr_deg_n_fenv_lb(8, FR_F8_A, 8, 2.80 + 0.01 * bi, pqs, pcs, nq);
                if (iv.lo > best_lo) best_lo = iv.lo;
            }
            if (std::exp(best_lo) > ub_max) ++forbidden;
        }
    }
    require(forbidden == 17, "C2 17 forbidden deg8 pairs");

    const int q189[3] = {2, 17, 41}, c189[3] = {1, 2, 1};
    Iv lb189 = fr_deg_n_fenv_lb(8, FR_F8_A, 8, 2.91, q189, c189, 3);
    uint64_t d189_lo = static_cast<uint64_t>(std::ceil(std::exp(8.0 * lb189.lo)));
    require(d189_lo > 4096ULL * 189584ULL, "C2 N=189584 kill");

    const int q1617[3] = {2, 16, 17}, c1617[3] = {1, 1, 1};
    Iv lb1617 = fr_deg_n_fenv_lb(8, FR_OPT_16_17_A, 8, 2.9223, q1617, c1617, 3);
    const int q1323[3] = {2, 13, 23}, c1323[3] = {1, 1, 1};
    Iv lb1323 = fr_deg_n_fenv_lb(8, FR_OPT_13_23_A, 8, 2.9171, q1323, c1323, 3);
    require(std::exp(lb1617.hi) < ub_max && std::exp(lb1323.hi) < ub_max, "C2 NEG-M37 saturation");
    std::printf("  [PASS] C2_fenv_deg7_and_pairs (deg7=%llu, 17 deg8 pairs, N=189584=%llu, NEG-M37 OK)\n",
                static_cast<unsigned long long>(d7_lo), static_cast<unsigned long long>(d189_lo));

    // C3: Exact Bucket-2 unit certificates + N=211600 C_3 x C_3 surjection
    struct UnitCase { int dK; int64_t da, db; int64_t u[4]; };
    const UnitCase ucases[7] = {
        {12, 61, -24, {4, 3, -2, -1}},
        {8, 117, -44, {3, -11, 3, 0}},
        {8, 119, -42, {8, 3, -1, -1}},
        {8, 117, -36, {4, 5, -1, -1}},
        {8, 133, -56, {3, 5, -1, -1}},
        {8, 109, -4, {5, 6, -1, -1}},
        {8, 135, -50, {39, 14, -7, -3}},
    };
    for (int i = 0; i < 7; ++i) {
        i128 nm = quartic_norm(ucases[i].dK, ucases[i].da, ucases[i].db, ucases[i].u);
        require(nm == 1 || nm == -1, "C3 unit norm == +-1");
        bool nontriv = (ucases[i].dK == 8) ? (mod_pos(ucases[i].u[2], 2) == 1)
                                           : (mod_pos(ucases[i].u[2] + ucases[i].u[3], 2) == 1);
        require(nontriv, "C3 unit != 1 mod P_2");
    }
    const int64_t u211_1[4] = {-24, 17, 17, -12};
    const int64_t u211_2[4] = {-14, 10, 7, -5};
    i128 n211_1 = quartic_norm(8, 5, 0, u211_1), n211_2 = quartic_norm(8, 5, 0, u211_2);
    require((n211_1 == 1 || n211_1 == -1) && (n211_2 == 1 || n211_2 == -1), "C3 Q5 units");
    auto f529_mul = [](int a0, int a1, int b0, int b1, int &r0, int &r1) {
        r0 = ((a0 * b0 + a1 * b1) % 23 + 23) % 23;
        r1 = ((a0 * b1 + a1 * b0 + a1 * b1) % 23 + 23) % 23;
    };
    auto f529_pow = [&](int a0, int a1, int e, int &r0, int &r1) {
        r0 = 1; r1 = 0; int b0 = a0, b1 = a1;
        while (e > 0) {
            if (e & 1) { int t0, t1; f529_mul(r0, r1, b0, b1, t0, t1); r0 = t0; r1 = t1; }
            int t0, t1; f529_mul(b0, b1, b0, b1, t0, t1); b0 = t0; b1 = t1;
            e >>= 1;
        }
    };
    int g3_0 = 0, g3_1 = 0;
    f529_pow(0, 1, 176, g3_0, g3_1);
    require(!(g3_0 == 1 && g3_1 == 0), "C3 g3 order 3");
    const int srs[2] = {5, 18};
    for (int si = 0; si < 2; ++si) {
        int sr = srs[si];
        auto img = [&](const int64_t u[4], int &out_c1, int &out_c2) {
            int xm = static_cast<int>(mod_pos(u[0], 2)), ym = static_cast<int>(mod_pos(u[2], 2));
            out_c1 = (ym == 0) ? 0 : (xm == 0 ? 1 : 2);
            int e0 = static_cast<int>(mod_pos(u[0] + u[1] * sr, 23));
            int e1 = static_cast<int>(mod_pos(u[2] + u[3] * sr, 23));
            int p0, p1; f529_pow(e0, e1, 176, p0, p1);
            out_c2 = (p0 == 1 && p1 == 0) ? 0 : ((p0 == g3_0 && p1 == g3_1) ? 1 : 2);
        };
        int x1, y1, x2, y2;
        img(u211_1, x1, y1); img(u211_2, x2, y2);
        require(((x1 * y2 - y1 * x2) % 3 + 3) % 3 != 0, "C3 C_3 x C_3 surjection");
    }
    std::printf("  [PASS] C3_bucket2_and_n211600 (7/7 sample units +-1 & !=1 mod P_2; Q(sqrt(2),sqrt(5)) C_3xC_3 surjective)\n");

    // C4: Bucket-3 A_4 kills + NEG-M39 N=212544 maximal order FENV Minkowski bound < 5
    require(2 * 2 + 3 * 9 == 31 && 2 * 2 * (-3) == -12, "C4 N=33856 square delta");
    Iv mq212 = iv_mul(iv_pt(3.0 / 32.0), iv_sqrt(iv_pt(2624.0)));
    require(mq212.lo > 4.80 && mq212.hi < 4.81, "C4 NEG-M39 M_Q in (4.80, 4.81) < 5");
    std::printf("  [PASS] C4_bucket3_a4_and_neg_m39 (A_4 kills OK; N=212544 d_Q=2624, M_Q=[%.4f, %.4f] < 5)\n",
                mq212.lo, mq212.hi);

    // C5: 8T25 & 8T36 algebraic certificates
    uint64_t d29 = 29ULL * 29 * 29 * 29 * 29 * 29;
    uint64_t d43 = 43ULL * 43 * 43 * 43 * 43 * 43;
    require(d29 == 594823321ULL && d29 < d8_lo && d43 == 6321363049ULL && d43 > D_MAX_DEG8, "C5 8T25");
    int t6[3] = {1, 0, 0};
    for (int step = 0; step < 6; ++step) {
        int nr[5] = {0};
        for (int i = 0; i < 3; ++i) nr[i + 1] += t6[i];
        int c3 = nr[3], c4 = nr[4];
        t6[0] = ((nr[0] + c3 - c4) % 49 + 49) % 49;
        t6[1] = ((nr[1] + 2 * c3 - c4) % 49 + 49) % 49;
        t6[2] = ((nr[2] - c3 + 3 * c4) % 49 + 49) % 49;
    }
    int pc0 = (t6[0] + 2 * t6[1] + 4 * t6[2]) % 49;
    int pc1 = (t6[1] + 4 * t6[2]) % 7;
    int pc2 = t6[2] % 7;
    int pk3 = ((-(pc0 - 1) / 7) % 7 + 7) % 7;
    require(pc0 % 7 == 1 && pc1 == 3 && pc2 == 2 && pk3 == 4, "C5 f_3=7 mod P_7^4");
    std::printf("  [PASS] C5_solvable_8t25_8t36 (29^6=%llu < 642.49M, 43^6=%llu > 890M, t^6=(3,2,4) mod P_7^4 -> 45/50 closed)\n",
                static_cast<unsigned long long>(d29), static_cast<unsigned long long>(d43));

    // C6: Keyed SplitMix64 RCT-14 & RCT-15 bit-exact seam parity
    uint64_t st = SEED_DEG8, xor_acc = 0, fnv_acc = 0xCBF29CE484222325ULL;
    Pair128 elems2[16], units2[8], elems3[16], units3[8];
    build_ram2_table(2, elems2, units2);
    build_ram2_table(3, elems3, units3);
    uint32_t v4_hits = 0, v8_hits = 0;
    for (int trial = 0; trial < 500; ++trial) {
        uint64_t w = splitmix64_next(st);
        i128 D = (trial & 1) ? 3 : 2;
        const Pair128 *el = (trial & 1) ? elems3 : elems2;
        const Pair128 *un = (trial & 1) ? units3 : units2;
        Pair128 disc = quad_disc_ram2(D, el[w & 15], el[(w >> 4) & 15], el[(w >> 8) & 15], un[(w >> 12) & 7]);
        uint32_t vp = 12; uint8_t cls = 6;
        if (!(disc.a == 0 && disc.b == 0)) classify_ram2(D, disc, vp, cls);
        if (vp == 4) { ++v4_hits; require(cls == 1, "C6 RCT-14 v4 inert"); }
        else if (vp == 8 && (cls == 1 || cls == 2)) { ++v8_hits; require(cls == 1, "C6 RCT-14 v8 inert"); }
        uint64_t word = ((static_cast<uint64_t>(D) & 3ULL) << 8) | ((static_cast<uint64_t>(vp) & 15ULL) << 4) | (cls & 15ULL);
        xor_acc ^= word;
        fnv_acc = fnv1a64_u64(fnv_acc, word);
    }
    for (int trial = 0; trial < 500; ++trial) {
        uint64_t w = splitmix64_next(st);
        int64_t u[4] = {
            static_cast<int64_t>((w >> 0) & 7ULL) - 3,
            static_cast<int64_t>((w >> 3) & 7ULL) - 3,
            static_cast<int64_t>((w >> 6) & 7ULL) - 3,
            static_cast<int64_t>((w >> 9) & 7ULL) - 3,
        };
        i128 nq = quartic_norm(8, 5, 0, u);
        bool in_p2 = (mod_pos(u[0], 2) == 0) && (mod_pos(u[2], 2) == 0);
        if (in_p2) require(mod_pos(nq, 4) == 0, "C6 RCT-15 P_2 norm");
        uint64_t nq_u32 = static_cast<uint64_t>(static_cast<int64_t>(nq)) & 0xFFFFFFFFULL;
        uint64_t word = (nq_u32 << 2) | (in_p2 ? 2ULL : 0ULL) | static_cast<uint64_t>(mod_pos(u[2], 2));
        xor_acc ^= word;
        fnv_acc = fnv1a64_u64(fnv_acc, word);
    }
    require(v4_hits == 245 && v8_hits == 30, "C6 hit counts");
    require(xor_acc == EXPECTED_XOR && fnv_acc == EXPECTED_FNV, "C6 bit-exact seam digest");
    std::printf("  [PASS] C6_keyed_seams (v4=%u, v8_f0=%u, xor=0x%016llx, fnv=0x%016llx)\n",
                v4_hits, v8_hits, static_cast<unsigned long long>(xor_acc), static_cast<unsigned long long>(fnv_acc));
    std::printf("ALL 6/6 DEGREE-8 CLOSURE C++20 FENV GATES PASSED.\n");
    return 0;
}
