// Horizon Synthesis Piece I (HS-I): Shape-Controlled Gravitational Propulsion
// Freestanding Zero-Heap Dual-Compiler Hardware-FENV C++20 Oracle (Plane 1)
// License: MIT
//
// Compile, dual-compiler parity check, zero-heap symbol audit, and live UBSan:
//   g++     -O2 -std=c++20 -frounding-math -ffp-contract=off -Wall -Wextra -Werror -Wcast-qual -Wformat=2 -fno-strict-aliasing fenv_oracle.cpp -o /tmp/hs1_gxx -lm
//   clang++ -O2 -std=c++20 -frounding-math -ffp-contract=off -Wall -Wextra -Werror -Wcast-qual -Wformat=2 -fno-strict-aliasing fenv_oracle.cpp -o /tmp/hs1_clang -lm
//   diff -u <(/tmp/hs1_gxx) <(/tmp/hs1_clang)
//   nm -u /tmp/hs1_gxx /tmp/hs1_clang | grep -E '\b(malloc|calloc|realloc|free|_Znwm|_Znam)\b'
//   g++ -O2 -std=c++20 -frounding-math -ffp-contract=off -Wall -Wextra -Werror -Wcast-qual -Wformat=2 -fno-strict-aliasing -fsanitize=undefined -fno-sanitize-recover=all fenv_oracle.cpp -o /tmp/hs1_ubsan -lm

#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

#ifdef __clang__
#pragma STDC FENV_ACCESS ON
#endif

namespace {

constexpr double PI_VAL = 3.14159265358979323846264338327950288;
constexpr double MU_E = 3.986004418e14;
constexpr double R_E = 6378137.0;
constexpr double T_YR = 365.25 * 86400.0;
constexpr double R_P_SAFE = R_E + 600000.0;
constexpr double L_REF = 20000.0;

constexpr uint64_t SEED_PIECE1 = 0x484F52495A5F5031ULL;
constexpr uint64_t EXPECTED_FINAL_DIGEST = 0x1156B7558C78243AULL;
constexpr uint64_t EXPECTED_SEAM_XOR = 0x9D460E1367514351ULL;
constexpr uint64_t EXPECTED_SEAM_FNV = 0x47B7CEA848629049ULL;
constexpr uint64_t FNV_OFFSET = 0xCBF29CE484222325ULL;
constexpr uint64_t FNV_PRIME = 0x00000100000001B3ULL;

// ---------------------------------------------------------------------------
// Hardware IEEE-754 Directed-Rounding Interval Arithmetic (FE_DOWNWARD/UPWARD)
// ---------------------------------------------------------------------------

inline double add_dn(double a, double b) {
    std::fesetround(FE_DOWNWARD);
    volatile double r = a + b;
    std::fesetround(FE_TONEAREST);
    return r;
}

inline double add_up(double a, double b) {
    std::fesetround(FE_UPWARD);
    volatile double r = a + b;
    std::fesetround(FE_TONEAREST);
    return r;
}

inline double sub_dn(double a, double b) {
    std::fesetround(FE_DOWNWARD);
    volatile double r = a - b;
    std::fesetround(FE_TONEAREST);
    return r;
}

inline double sub_up(double a, double b) {
    std::fesetround(FE_UPWARD);
    volatile double r = a - b;
    std::fesetround(FE_TONEAREST);
    return r;
}

inline double mul_dn(double a, double b) {
    std::fesetround(FE_DOWNWARD);
    volatile double r = a * b;
    std::fesetround(FE_TONEAREST);
    return r;
}

inline double mul_up(double a, double b) {
    std::fesetround(FE_UPWARD);
    volatile double r = a * b;
    std::fesetround(FE_TONEAREST);
    return r;
}

inline double div_dn(double a, double b) {
    std::fesetround(FE_DOWNWARD);
    volatile double r = a / b;
    std::fesetround(FE_TONEAREST);
    return r;
}

inline double div_up(double a, double b) {
    std::fesetround(FE_UPWARD);
    volatile double r = a / b;
    std::fesetround(FE_TONEAREST);
    return r;
}

inline double sqrt_dn(double a) {
    std::fesetround(FE_DOWNWARD);
    volatile double r = std::sqrt(a);
    std::fesetround(FE_TONEAREST);
    return r;
}

inline double sqrt_up(double a) {
    std::fesetround(FE_UPWARD);
    volatile double r = std::sqrt(a);
    std::fesetround(FE_TONEAREST);
    return r;
}

struct Iv {
    double lo;
    double hi;
};

inline Iv iv_pt(double x) { return {x, x}; }
inline Iv iv_add(Iv a, Iv b) { return {add_dn(a.lo, b.lo), add_up(a.hi, b.hi)}; }
inline Iv iv_sub(Iv a, Iv b) { return {sub_dn(a.lo, b.hi), sub_up(a.hi, b.lo)}; }

inline Iv iv_mul(Iv a, Iv b) {
    double p1 = mul_dn(a.lo, b.lo);
    double p2 = mul_dn(a.lo, b.hi);
    double p3 = mul_dn(a.hi, b.lo);
    double p4 = mul_dn(a.hi, b.hi);
    double lo = p1 < p2 ? p1 : p2;
    if (p3 < lo) lo = p3;
    if (p4 < lo) lo = p4;

    double q1 = mul_up(a.lo, b.lo);
    double q2 = mul_up(a.lo, b.hi);
    double q3 = mul_up(a.hi, b.lo);
    double q4 = mul_up(a.hi, b.hi);
    double hi = q1 > q2 ? q1 : q2;
    if (q3 > hi) hi = q3;
    if (q4 > hi) hi = q4;
    return {lo, hi};
}

inline Iv iv_div_pos(Iv a, Iv b) {
    // Requires b.lo > 0.0 and a.lo >= 0.0
    return {div_dn(a.lo, b.hi), div_up(a.hi, b.lo)};
}

inline Iv iv_sqrt(Iv a) { return {sqrt_dn(a.lo), sqrt_up(a.hi)}; }

inline Iv iv_pow(Iv a, int k) {
    Iv res = iv_pt(1.0);
    for (int i = 0; i < k; ++i) {
        res = iv_mul(res, a);
    }
    return res;
}

// ---------------------------------------------------------------------------
// SplitMix64 & FNV-1a64 Seam Primitives (Bit-Exact Across Python/Rust/C++20)
// ---------------------------------------------------------------------------

inline uint64_t splitmix64_next(uint64_t& st) {
    st += 0x9E3779B97F4A7C15ULL;
    uint64_t z = st;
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
// Gate C1: NEG-W31 Exact Eq. (2.1), LEO Cancellation & MacCullagh FENV Bound
// ---------------------------------------------------------------------------

bool gate_c1() {
    // Hardware-FENV enclosure of -Delta a at R0 = 7e6 m, L = 100 m
    Iv r0 = iv_pt(7.0e6);
    Iv span = iv_pt(100.0);
    Iv mu = iv_pt(MU_E);
    Iv r02 = iv_mul(r0, r0);
    Iv s2 = iv_mul(span, span);
    Iv num = iv_mul(iv_mul(mu, iv_mul(iv_pt(2.0), s2)), iv_sub(iv_mul(iv_pt(3.0), r02), s2));
    Iv diff = iv_sub(r02, s2);
    Iv den = iv_mul(iv_pt(3.0), iv_mul(r02, iv_mul(diff, diff)));
    Iv mag = iv_div_pos(num, den);

    // NEG-W31 s = 3, alpha = 1/2 check in FENV
    Iv s3 = iv_pt(3.0);
    Iv one = iv_pt(1.0);
    Iv alpha = iv_div_pos(one, iv_sqrt(iv_add(one, s3)));
    Iv lhs = iv_sub(one, iv_pow(alpha, 3)); // 1 - alpha^3 = 7/8
    Iv rhs = iv_div_pos(
        iv_mul(s3, iv_add(one, iv_add(alpha, iv_mul(alpha, alpha)))),
        iv_mul(iv_add(one, s3), iv_add(one, alpha)));

    // MacCullagh O(eps^4) correspondence bound at eps = 1/2: 2(5 - 3/4)/(3/4)^2 = 136/9 <= 16
    Iv eps = iv_pt(0.5);
    Iv eps2 = iv_mul(eps, eps);
    Iv c4 = iv_div_pos(
        iv_mul(iv_pt(2.0), iv_sub(iv_pt(5.0), iv_mul(iv_pt(3.0), eps2))),
        iv_pow(iv_sub(one, eps2), 2));

    // NEG-W32: radial dumbbell Eq. (2.2) +(3/2)*((2/3 - 10/3) + 4/3) = -2 (inward pull)
    Iv qxx = iv_div_pos(iv_pt(2.0), iv_pt(3.0));
    Iv neg_brack = iv_sub(iv_mul(iv_pt(5.0), qxx), iv_add(qxx, iv_mul(iv_pt(2.0), qxx))); // +4/3
    Iv quad_inward = iv_mul(iv_div_pos(iv_pt(3.0), iv_pt(2.0)), neg_brack);                // +2

    bool ok = (mag.lo > 3.3202868965e-9 && mag.hi < 3.3202868967e-9)
        && (lhs.lo <= rhs.hi && rhs.lo <= lhs.hi)
        && (lhs.lo > 0.874999999999 && lhs.hi < 0.875000000001)
        && (c4.hi <= 16.0)
        && (quad_inward.lo > 1.999999999999 && quad_inward.hi < 2.000000000001);
    std::printf("[%s] C1_fenv_neg_w31_maccullagh: |da| in [%.10e, %.10e] c4_max<=%.6f\n",
                ok ? "PASS" : "FAIL", mag.lo, mag.hi, c4.hi);
    return ok;
}

// ---------------------------------------------------------------------------
// Gate C2: Hopf Minimum Separation sqrt(2 - sqrt(3)) & Theorem G1 / K4 FENV
// ---------------------------------------------------------------------------

bool gate_c2() {
    Iv s3 = iv_sqrt(iv_pt(3.0));
    Iv min_sep = iv_sqrt(iv_sub(iv_pt(2.0), s3));
    Iv q95 = iv_div_pos(iv_pt(19.0), iv_pt(20.0));
    Iv q95_sq = iv_mul(q95, q95);
    Iv g1_q95 = iv_div_pos(q95_sq, iv_sub(iv_pt(1.0), q95_sq));
    Iv rmax_q95 = iv_sqrt(iv_div_pos(iv_mul(iv_pt(2.0), iv_add(iv_pt(1.0), q95)), iv_pt(3.0)));
    // K4 bound at q = 1/2: (q^2/(1-q^2) - q^2)/q^4 = 1/(1 - 1/4) = 4/3
    Iv q50 = iv_pt(0.5);
    Iv k4_fac = iv_div_pos(iv_pt(1.0), iv_sub(iv_pt(1.0), iv_mul(q50, q50)));

    bool ok = (min_sep.lo > 0.51763809020 && min_sep.hi < 0.51763809021)
        && (g1_q95.lo > 9.256410256 && g1_q95.hi < 9.256410257)
        && (rmax_q95.lo > 1.140175425 && rmax_q95.hi < 1.140175426)
        && (k4_fac.lo > 1.333333333 && k4_fac.hi < 1.333333334);
    std::printf("[%s] C2_fenv_hopf_minsep_g1: min_d in [%.10f, %.10f] G1(0.95) in [%.9f, %.9f]\n",
                ok ? "PASS" : "FAIL", min_sep.lo, min_sep.hi, g1_q95.lo, g1_q95.hi);
    return ok;
}

// ---------------------------------------------------------------------------
// Gate C3: Safe-Perigee K9 & K8 Hardware-FENV Sign-Change Certification
// ---------------------------------------------------------------------------

Iv eval_pK9(Iv e) {
    // 3 - 12 e + 6 e^2 - 4 e^3 - e^4
    Iv e2 = iv_mul(e, e);
    Iv e3 = iv_mul(e2, e);
    Iv e4 = iv_mul(e2, e2);
    Iv pos = iv_add(iv_pt(3.0), iv_mul(iv_pt(6.0), e2));
    Iv neg = iv_add(iv_mul(iv_pt(12.0), e), iv_add(iv_mul(iv_pt(4.0), e3), e4));
    return iv_sub(pos, neg);
}

bool gate_c3() {
    Iv e_lo = iv_pt(0.2817015579087739);
    Iv e_hi = iv_pt(0.2817015579087742);
    Iv p_lo = eval_pK9(e_lo);
    Iv p_hi = eval_pK9(e_hi);

    // K8: f(e) = (1+e)^3 - 2(1-e)^3
    Iv k8_lo = iv_pt(0.1150133319511155);
    Iv k8_hi = iv_pt(0.1150133319511161);
    Iv f8_lo = iv_sub(iv_pow(iv_add(iv_pt(1.0), k8_lo), 3),
                      iv_mul(iv_pt(2.0), iv_pow(iv_sub(iv_pt(1.0), k8_lo), 3)));
    Iv f8_hi = iv_sub(iv_pow(iv_add(iv_pt(1.0), k8_hi), 3),
                      iv_mul(iv_pt(2.0), iv_pow(iv_sub(iv_pt(1.0), k8_hi), 3)));

    // Safe-perigee headline dv_yr(e_opt) enclosure
    Iv e_box = {e_lo.lo, e_hi.hi};
    Iv g_num = iv_mul(iv_add(iv_mul(iv_pt(3.0), e_box), iv_pow(e_box, 3)), iv_sub(iv_pt(1.0), e_box));
    Iv g_den = iv_pow(iv_add(iv_pt(1.0), e_box), 3);
    Iv g_iv = iv_div_pos(g_num, g_den);
    Iv pi_iv = {3.141592653589793, 3.1415926535897936};
    Iv pref = iv_div_pos(iv_mul(iv_pt(T_YR), iv_mul(iv_pt(MU_E), iv_pow(iv_pt(L_REF), 2))),
                         iv_mul(pi_iv, iv_pow(iv_pt(R_P_SAFE), 4)));
    Iv dv_iv = iv_mul(pref, g_iv);

    bool ok = (p_lo.lo > 0.0 && p_hi.hi < 0.0)
        && (f8_lo.hi < 0.0 && f8_hi.lo > 0.0)
        && (dv_iv.lo > 199.8881 && dv_iv.hi < 199.8883);
    std::printf("[%s] C3_fenv_k9_k8_cert: e_K9* in [%.15f, %.15f] dv_yr in [%.6f, %.6f]\n",
                ok ? "PASS" : "FAIL", e_lo.lo, e_hi.hi, dv_iv.lo, dv_iv.hi);
    return ok;
}

// ---------------------------------------------------------------------------
// Gate C4: Theorem G4 Universal Floor & Corollary 6.2 All-Orbit Cubic Minimum
// ---------------------------------------------------------------------------

Iv eval_qG4(Iv e) {
    // 2 e^3 - 3 e^2 + 6 e - 1
    Iv e2 = iv_mul(e, e);
    Iv e3 = iv_mul(e2, e);
    Iv pos = iv_add(iv_mul(iv_pt(2.0), e3), iv_mul(iv_pt(6.0), e));
    Iv neg = iv_add(iv_mul(iv_pt(3.0), e2), iv_pt(1.0));
    return iv_sub(pos, neg);
}

bool gate_c4() {
    Iv c0 = iv_div_pos(iv_mul(iv_pt(37000.0), iv_sqrt(iv_pt(15.0))), iv_pt(14553.0));
    Iv q50 = iv_div_pos(iv_mul(iv_pt(296000.0), iv_sqrt(iv_pt(5.0))), iv_pt(43659.0));
    Iv bypass = iv_div_pos(iv_pt(740.0), iv_pt(33.0));

    Iv eg_lo = iv_pt(0.1810828736277520);
    Iv eg_hi = iv_pt(0.1810828736277523);
    Iv qg_lo = eval_qG4(eg_lo);
    Iv qg_hi = eval_qG4(eg_hi);

    Iv eg_box = {eg_lo.lo, eg_hi.hi};
    Iv s1pe = iv_sqrt(iv_add(iv_pt(1.0), eg_box));
    Iv s1me = iv_sqrt(iv_sub(iv_pt(1.0), eg_box));
    Iv h_min = iv_div_pos(iv_pow(s1pe, 9),
                          iv_mul(iv_add(iv_mul(iv_pt(3.0), eg_box), iv_pow(eg_box, 3)),
                                 iv_pow(s1me, 3)));
    Iv coeff = iv_div_pos(iv_pt(592.0), iv_pt(330.0)); // 2 * 8 * (37/110) / 3 = 592/330
    Iv c_all = iv_mul(coeff, h_min);

    bool ok = (c0.lo > 9.8467933628 && c0.hi < 9.8467933629)
        && (q50.lo > 15.1601301298 && q50.hi < 15.1601301299)
        && (bypass.lo > 22.4242424 && bypass.hi < 22.4242425)
        && (qg_lo.hi < 0.0 && qg_hi.lo > 0.0)
        && (c_all.lo > 9.32158 && c_all.hi < 9.32159);
    std::printf("[%s] C4_fenv_g4_universal: c0 in [%.10f, %.10f] e_G4* in [%.15f, %.15f] c_min in [%.8f, %.8f]\n",
                ok ? "PASS" : "FAIL", c0.lo, c0.hi, eg_lo.lo, eg_hi.hi, c_all.lo, c_all.hi);
    return ok;
}

// ---------------------------------------------------------------------------
// Gate C5: Freestanding R1/R2 5-Orbit RK4 Invariants & SO(3) Axis Check
// ---------------------------------------------------------------------------

void accel_j2_pt(double x, double y, double z, double k_j2, double out[3]) {
    double r2 = x * x + y * y + z * z;
    double r = std::sqrt(r2);
    double r3 = r2 * r;
    double f0 = -1.0 / r3;
    double c = -1.5 * k_j2 / (r2 * r3);
    double zz = (z * z) / r2;
    out[0] = (f0 + c * (1.0 - 5.0 * zz)) * x;
    out[1] = (f0 + c * (1.0 - 5.0 * zz)) * y;
    out[2] = (f0 + c * (3.0 - 5.0 * zz)) * z;
}

void deriv_3d(const double st[7], double k_j2, double span, double out[7]) {
    double x = st[0], y = st[1], z = st[2];
    double vx = st[3], vy = st[4], vz = st[5];
    out[0] = vx;
    out[1] = vy;
    out[2] = vz;
    if (span == 0.0) {
        double a[3];
        accel_j2_pt(x, y, z, k_j2, a);
        out[3] = a[0];
        out[4] = a[1];
        out[5] = a[2];
        out[6] = 0.0;
        return;
    }
    double r_mag = std::sqrt(x * x + y * y + z * z);
    double ur[3] = {x / r_mag, y / r_mag, z / r_mag};
    double hx = y * vz - z * vy;
    double hy = z * vx - x * vz;
    double hz = x * vy - y * vx;
    double hm = std::sqrt(hx * hx + hy * hy + hz * hz);
    double uh[3] = {hx / hm, hy / hm, hz / hm};
    double sgn = (z >= 0.0) ? 1.0 : -1.0;
    double c45 = std::sqrt(0.5);
    double d[3] = {
        span * c45 * (ur[0] + sgn * uh[0]),
        span * c45 * (ur[1] + sgn * uh[1]),
        span * c45 * (ur[2] + sgn * uh[2]),
    };
    double a0[3], ap[3], am[3];
    accel_j2_pt(x, y, z, k_j2, a0);
    accel_j2_pt(x + d[0], y + d[1], z + d[2], k_j2, ap);
    accel_j2_pt(x - d[0], y - d[1], z - d[2], k_j2, am);
    out[3] = (a0[0] + ap[0] + am[0]) / 3.0;
    out[4] = (a0[1] + ap[1] + am[1]) / 3.0;
    out[5] = (a0[2] + ap[2] + am[2]) / 3.0;
    out[6] = (d[0] * ap[1] - d[1] * ap[0]) + (-d[0] * am[1] + d[1] * am[0]);
}

void run_3d_j2(double k_j2, double span, double& out_max_djz, double& out_i_end_deg) {
    double i0 = PI_VAL / 4.0;
    double v0 = std::sqrt(1.0 + 1.5 * k_j2);
    double s[7] = {1.0, 0.0, 0.0, 0.0, v0 * std::cos(i0), v0 * std::sin(i0), 0.0};
    constexpr int STEPS_PER_ORB = 2000;
    double dt = 2.0 * PI_VAL / static_cast<double>(STEPS_PER_ORB);
    constexpr double M_TOT = 3.0;
    double l0z = M_TOT * (s[0] * s[4] - s[1] * s[3]);
    double max_djz = 0.0;
    for (int step = 0; step < 5 * STEPS_PER_ORB; ++step) {
        double k1[7], k2[7], k3[7], k4[7], tmp[7];
        deriv_3d(s, k_j2, span, k1);
        for (int i = 0; i < 7; ++i) tmp[i] = s[i] + 0.5 * dt * k1[i];
        deriv_3d(tmp, k_j2, span, k2);
        for (int i = 0; i < 7; ++i) tmp[i] = s[i] + 0.5 * dt * k2[i];
        deriv_3d(tmp, k_j2, span, k3);
        for (int i = 0; i < 7; ++i) tmp[i] = s[i] + dt * k3[i];
        deriv_3d(tmp, k_j2, span, k4);
        for (int i = 0; i < 7; ++i) {
            s[i] += (dt / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
        }
        double lz = M_TOT * (s[0] * s[4] - s[1] * s[3]);
        double djz = std::fabs((lz + s[6]) - l0z);
        if (djz > max_djz) max_djz = djz;
    }
    double lx = M_TOT * (s[1] * s[5] - s[2] * s[4]);
    double ly = M_TOT * (s[2] * s[3] - s[0] * s[5]);
    double lz = M_TOT * (s[0] * s[4] - s[1] * s[3]);
    double ln = std::sqrt(lx * lx + ly * ly + lz * lz);
    out_max_djz = max_djz;
    out_i_end_deg = std::acos(lz / ln) * (180.0 / PI_VAL);
}

bool gate_c5() {
    double l0_djz = 0.0, l0_i = 0.0;
    double l04_djz = 0.0, l04_i = 0.0;
    run_3d_j2(0.05, 0.0, l0_djz, l0_i);
    run_3d_j2(0.05, 0.04, l04_djz, l04_i);
    double di_mdeg = (l04_i - l0_i) * 1e3;
    bool ok = (l0_djz < 1e-11) && (l04_djz < 1e-11) && (di_mdeg > -21.11 && di_mdeg < -21.09);
    std::printf("[%s] C5_rk4_3d_j2_noether: di_shape=%.3f mdeg max_dJz<1e-11=%s\n",
                ok ? "PASS" : "FAIL", di_mdeg, (l04_djz < 1e-11) ? "true" : "false");
    return ok;
}

// ---------------------------------------------------------------------------
// Gate C6: Keyed SplitMix64 N=1,600 RCT & 3-Plane Bit-Exact Seam Parity
// ---------------------------------------------------------------------------

bool gate_c6() {
    constexpr int N_TRIALS = 1600;
    uint64_t rng = SEED_PIECE1;
    const double e_star = 0.2817015579087740;
    const double f_peak = (3.0 * e_star + e_star * e_star * e_star) * (1.0 - e_star)
        / ((1.0 + e_star) * (1.0 + e_star) * (1.0 + e_star));
    const double g4_coeff = 2.0 * 8.0 * (37.0 / 110.0) / 3.0;
    const double inv_2p53 = 1.0 / static_cast<double>(1ULL << 53);

    uint64_t u1_buf[N_TRIALS];
    uint64_t u2_buf[N_TRIALS];
    uint64_t pb_buf[N_TRIALS];

    int ok_count = 0;
    uint64_t seam_xor = 0ULL;
    uint64_t seam_fnv = FNV_OFFSET;

    for (int idx = 0; idx < N_TRIALS; ++idx) {
        uint64_t u1 = splitmix64_next(rng);
        uint64_t u2 = splitmix64_next(rng);
        double e = 0.01 + 0.88 * (static_cast<double>(u1 >> 11) * inv_2p53);
        double q = 0.05 + 0.85 * (static_cast<double>(u2 >> 11) * inv_2p53);
        double ep = 1.0 + e;
        double em = 1.0 - e;
        double f_val = (3.0 * e + e * e * e) * em / (ep * ep * ep);
        double slack_def = 1.0 / (em * em * em) - 1.0;
        double rmax = std::sqrt(2.0 * (1.0 + q) / 3.0);
        double h_g4 = std::pow(ep, 4.5) / ((3.0 * e + e * e * e) * std::pow(em, 1.5));
        double g4_ratio = g4_coeff * h_g4 / std::pow(1.0 - q * q, 1.5);
        bool k4_ok = true;
        if (q <= 0.5) {
            double q2 = q * q;
            double rem_k4 = q2 / (1.0 - q2) - q2;
            k4_ok = (rem_k4 >= 0.0) && (rem_k4 <= (4.0 / 3.0) * (q2 * q2) + 1e-15);
        }
        bool trial_ok = (f_val <= f_peak + 1e-15)
            && (slack_def > 0.0)
            && ((q <= 0.5) == (rmax <= 1.0 + 1e-15))
            && (g4_ratio > 9.32)
            && k4_ok;
        if (trial_ok) {
            ++ok_count;
        }
        uint64_t pb = trial_ok ? 1ULL : 0ULL;
        uint64_t tag = mix64_tag(static_cast<uint64_t>(idx), u1 ^ u2 ^ (pb << 63));
        seam_xor ^= tag;
        seam_fnv = fnv1a64_u64(seam_fnv, tag);
        u1_buf[idx] = u1;
        u2_buf[idx] = u2;
        pb_buf[idx] = pb;
    }

    uint64_t final_u64 = splitmix64_next(rng);
    seam_xor ^= final_u64;
    seam_fnv = fnv1a64_u64(seam_fnv, final_u64);

    uint64_t rev_xor = 0ULL;
    for (int idx = N_TRIALS - 1; idx >= 0; --idx) {
        rev_xor ^= mix64_tag(static_cast<uint64_t>(idx), u1_buf[idx] ^ u2_buf[idx] ^ (pb_buf[idx] << 63));
    }
    rev_xor ^= final_u64;
    bool order_inv = (rev_xor == seam_xor);

    bool ok = (ok_count == N_TRIALS)
        && order_inv
        && (final_u64 == EXPECTED_FINAL_DIGEST)
        && (seam_xor == EXPECTED_SEAM_XOR)
        && (seam_fnv == EXPECTED_SEAM_FNV);
    std::printf("[%s] C6_p1_splitmix64_seam: %d/%d digest=0x%016llx xor=0x%016llx fnv=0x%016llx\n",
                ok ? "PASS" : "FAIL",
                ok_count,
                N_TRIALS,
                static_cast<unsigned long long>(final_u64),
                static_cast<unsigned long long>(seam_xor),
                static_cast<unsigned long long>(seam_fnv));
    return ok;
}

// ---------------------------------------------------------------------------
// Gate C7: Differential Integrators, 1,024-Triad FP32 Factored Kernel, & Thm 4.2
//   Strictly zero raw pointers (stack values / references only) and zero heap.
// ---------------------------------------------------------------------------

void g4n_chart_planar(double th0, double beta, double chi, double r_j,
                      double (&rx)[3], double (&ry)[3]) {
    const double cb = std::cos(0.5 * beta);
    const double sb = std::sin(0.5 * beta);
    const double a1 = th0 + 0.5 * chi;
    const double a2 = th0 - 0.5 * chi;
    const double wpx = r_j * cb * std::cos(a1);
    const double wpy = r_j * cb * std::sin(a1);
    const double wmx = r_j * sb * std::cos(a2);
    const double wmy = r_j * sb * std::sin(a2);
    const double inv_rt2 = 1.0 / std::sqrt(2.0);
    const double inv_rt6 = 1.0 / std::sqrt(6.0);
    const double z1x = (wpx + wmx) * inv_rt2;
    const double z1y = (wpy + wmy) * inv_rt2;
    const double z2x = (wpy - wmy) * inv_rt2;
    const double z2y = -(wpx - wmx) * inv_rt2;
    const double c1x = z1x * inv_rt2;
    const double c1y = z1y * inv_rt2;
    const double c2x = z2x * inv_rt6;
    const double c2y = z2y * inv_rt6;
    rx[0] = c1x + c2x;
    ry[0] = c1y + c2y;
    rx[1] = -c1x + c2x;
    ry[1] = -c1y + c2y;
    rx[2] = -2.0 * c2x;
    ry[2] = -2.0 * c2y;
}

void r1_planar_accel(double px, double py, double pvx, double pvy, double& ax, double& ay) {
    const double rm = std::hypot(px, py);
    const double th_orb = std::atan2(py, px);
    const double v_rad = (px * pvx + py * pvy) / rm;
    const double q_signed = -0.85 * std::tanh(8.0 * v_rad);
    const double q_abs = std::fabs(q_signed) > 1e-12 ? std::fabs(q_signed) : 1e-12;
    const double beta = PI_VAL - std::asin(q_abs);
    const double th0 = (q_signed >= 0.0) ? th_orb : (th_orb + 0.5 * PI_VAL);
    const double chi = (q_signed >= 0.0) ? PI_VAL : 0.0;
    double rhos_x[3] = {0.0, 0.0, 0.0};
    double rhos_y[3] = {0.0, 0.0, 0.0};
    g4n_chart_planar(th0, beta, chi, std::sqrt(2.0) * 0.04, rhos_x, rhos_y);
    ax = 0.0;
    ay = 0.0;
    for (int i = 0; i < 3; ++i) {
        const double rx = px + rhos_x[i];
        const double ry = py + rhos_y[i];
        const double d2 = rx * rx + ry * ry;
        const double inv3 = 1.0 / (d2 * std::sqrt(d2));
        ax += -rx * inv3 / 3.0;
        ay += -ry * inv3 / 3.0;
    }
}

void run_thm42_case(double l_val, double& out_de_act, double& out_de_pred,
                    double& out_a_end, double& out_max_dr) {
    const double ec = 0.25;
    const double q0 = 0.50;
    const double r_p = 1.0 - ec;
    const double r_j_l = std::sqrt(2.0) * l_val;
    const double v0 = std::sqrt((1.0 + ec) / (1.0 - ec));
    double st[8] = {r_p, 0.0, 0.0, v0, r_p, 0.0, 0.0, v0};
    const double e_start = 0.5 * v0 * v0 - 1.0 / r_p;
    constexpr int N_STEPS = 2000;
    const double h = 2.0 * PI_VAL / static_cast<double>(N_STEPS);

    auto eval_rhs = [q0, r_j_l](const double (&s)[8], double (&k)[8]) {
        const double r2_0 = s[0] * s[0] + s[1] * s[1];
        const double inv3_0 = 1.0 / (r2_0 * std::sqrt(r2_0));
        k[0] = s[2];
        k[1] = s[3];
        k[2] = -s[0] * inv3_0;
        k[3] = -s[1] * inv3_0;
        const double nu0 = std::atan2(s[1], s[0]);
        const double q_signed = -q0 * std::sin(nu0);
        const double q_abs = std::fabs(q_signed) > 1e-12 ? std::fabs(q_signed) : 1e-12;
        const double beta = PI_VAL - std::asin(q_abs);
        const double th0 = (q_signed >= 0.0) ? nu0 : (nu0 + 0.5 * PI_VAL);
        const double chi = (q_signed >= 0.0) ? PI_VAL : 0.0;
        double rx[3] = {0.0, 0.0, 0.0};
        double ry[3] = {0.0, 0.0, 0.0};
        g4n_chart_planar(th0, beta, chi, r_j_l, rx, ry);
        double a1x = 0.0;
        double a1y = 0.0;
        for (int i = 0; i < 3; ++i) {
            const double px = s[4] + rx[i];
            const double py = s[5] + ry[i];
            const double d2 = px * px + py * py;
            const double inv3 = 1.0 / (d2 * std::sqrt(d2));
            a1x += -px * inv3 / 3.0;
            a1y += -py * inv3 / 3.0;
        }
        k[4] = s[6];
        k[5] = s[7];
        k[6] = a1x;
        k[7] = a1y;
    };

    double max_dr = 0.0;
    for (int step = 0; step < N_STEPS; ++step) {
        double k1[8], k2[8], k3[8], k4[8], tmp[8];
        eval_rhs(st, k1);
        for (int i = 0; i < 8; ++i) tmp[i] = st[i] + 0.5 * h * k1[i];
        eval_rhs(tmp, k2);
        for (int i = 0; i < 8; ++i) tmp[i] = st[i] + 0.5 * h * k2[i];
        eval_rhs(tmp, k3);
        for (int i = 0; i < 8; ++i) tmp[i] = st[i] + h * k3[i];
        eval_rhs(tmp, k4);
        for (int i = 0; i < 8; ++i) {
            st[i] += (h / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
        }
        const double dr = std::hypot(st[4] - st[0], st[5] - st[1]);
        if (dr > max_dr) max_dr = dr;
    }
    const double e_end = 0.5 * (st[6] * st[6] + st[7] * st[7]) - 1.0 / std::hypot(st[4], st[5]);
    const double kappa_sm = 3.0 * PI_VAL * q0 * ec * (4.0 + ec * ec)
        / (16.0 * (1.0 + ec) * (1.0 + ec) * (1.0 + ec));
    const double delta_p = std::sqrt(2.0) * l_val / r_p;
    out_de_act = e_end - e_start;
    out_de_pred = kappa_sm * delta_p * delta_p / r_p;
    out_a_end = -0.5 / e_end;
    out_max_dr = max_dr;
}

bool gate_c7() {
    const double th_fr = 1.0 / (2.0 - std::cbrt(2.0));
    const double c_fr[4] = {0.5 * th_fr, 0.5 * (1.0 - th_fr), 0.5 * (1.0 - th_fr), 0.5 * th_fr};
    const double d_fr[4] = {th_fr, 1.0 - 2.0 * th_fr, th_fr, 0.0};

    // 1. Forest-Ruth 4th-order symplectic on free Kepler (q = 0)
    const double e0 = 0.20;
    double x = 1.0 - e0;
    double y = 0.0;
    double vx = 0.0;
    double vy = std::sqrt((1.0 + e0) / (1.0 - e0));
    const double e_init = 0.5 * (vx * vx + vy * vy) - 1.0 / std::hypot(x, y);
    const double lz_init = x * vy - y * vx;
    constexpr int STEPS = 2000;
    const double dt = 2.0 * PI_VAL / static_cast<double>(STEPS);
    double fr_max_de = 0.0;
    double fr_max_dlz = 0.0;
    for (int step = 0; step < 5 * STEPS; ++step) {
        for (int j = 0; j < 4; ++j) {
            x += c_fr[j] * dt * vx;
            y += c_fr[j] * dt * vy;
            if (d_fr[j] != 0.0) {
                const double r2 = x * x + y * y;
                const double inv3 = 1.0 / (r2 * std::sqrt(r2));
                vx += d_fr[j] * dt * (-x * inv3);
                vy += d_fr[j] * dt * (-y * inv3);
            }
        }
        const double de = std::fabs((0.5 * (vx * vx + vy * vy) - 1.0 / std::hypot(x, y)) - e_init);
        const double dlz = std::fabs((x * vy - y * vx) - lz_init);
        if (de > fr_max_de) fr_max_de = de;
        if (dlz > fr_max_dlz) fr_max_dlz = dlz;
    }
    const double fr_end_de = std::fabs((0.5 * (vx * vx + vy * vy) - 1.0 / std::hypot(x, y)) - e_init);
    const bool fr_ok = (fr_max_de < 1e-8) && (fr_end_de < 1e-11) && (fr_max_dlz < 1e-12);

    // 2. 1,024-triad native FP32 (float) naive subtraction vs 2nd-order factored kernel
    const double beta50 = std::asin(0.5);
    const double cb50 = std::cos(0.5 * beta50);
    const double sb50 = std::sin(0.5 * beta50);
    const double rt2 = std::sqrt(2.0);
    const double rt6 = std::sqrt(6.0);
    int wipeouts = 0;
    double max_naive = 0.0;
    double max_fact = 0.0;
    for (int k = 0; k < 1024; ++k) {
        const double eps = std::pow(10.0, -5.0 + 4.0 * static_cast<double>(k) / 1023.0);
        const double th = 2.0 * PI_VAL * static_cast<double>(k) / 1024.0;
        const double c1x = cb50 * std::cos(th);
        const double c1y = cb50 * std::sin(th);
        const double c2x = (rt2 / rt6) * sb50 * std::cos(-th);
        const double c2y = (rt2 / rt6) * sb50 * std::sin(-th);
        const double rhos_x[3] = {eps * (c1x + c2x), eps * (-c1x + c2x), eps * (-2.0 * c2x)};
        const double rhos_y[3] = {eps * (c1y + c2y), eps * (-c1y + c2y), eps * (-2.0 * c2y)};
        double ex = 0.0;
        double ey = 0.0;
        for (int a = 0; a < 3; ++a) {
            const double rx0 = rhos_x[a];
            const double ry0 = rhos_y[a];
            const double s64 = 2.0 * rx0 + (rx0 * rx0 + ry0 * ry0);
            const double al64 = 1.0 / std::sqrt(1.0 + s64);
            const double g64 = s64 * (1.0 + al64 + al64 * al64) / ((1.0 + s64) * (1.0 + al64));
            const double inv3 = std::pow(1.0 + s64, -1.5);
            ex += -(-g64 + inv3 * rx0) / 3.0;
            ey += -(inv3 * ry0) / 3.0;
        }
        const double en = std::hypot(ex, ey);

        float nx = 0.0f;
        float ny = 0.0f;
        float fx = 0.0f;
        float fy = 0.0f;
        for (int a = 0; a < 3; ++a) {
            const float rx0 = static_cast<float>(rhos_x[a]);
            const float ry0 = static_cast<float>(rhos_y[a]);
            const float rx = 1.0f + rx0;
            const float r2 = rx * rx + ry0 * ry0;
            const float inv_r = 1.0f / std::sqrt(r2);
            const float inv_r3 = inv_r * inv_r * inv_r;
            nx -= rx * inv_r3;
            ny -= ry0 * inv_r3;

            const float v = rx0 * rx0 + ry0 * ry0;
            const float s = 2.0f * rx0 + v;
            const float one_s = 1.0f + s;
            const float al = 1.0f / std::sqrt(one_s);
            const float one_a = 1.0f + al;
            const float denom = one_s * one_a;
            const float g = s * (1.0f + al + al * al) / denom;
            const float num2 = (2.0f * al + 1.0f) + 3.0f * one_s * one_a * one_a;
            const float g_rem = -(s * s * num2) / (2.0f * denom * denom);
            fx += (1.5f * v + g_rem) + g * rx0;
            fy += g * ry0;
        }
        nx = nx / 3.0f - (-1.0f);
        ny /= 3.0f;
        fx /= 3.0f;
        fy /= 3.0f;

        const double rn = std::hypot(static_cast<double>(nx) - ex, static_cast<double>(ny) - ey) / en;
        const double rf = std::hypot(static_cast<double>(fx) - ex, static_cast<double>(fy) - ey) / en;
        if (rn >= 0.5) ++wipeouts;
        if (rn > max_naive) max_naive = rn;
        if (rf > max_fact) max_fact = rf;
    }
    const bool fp32_ok = (wipeouts >= 250) && (max_naive > 10.0) && (max_fact < 5e-4);

    // 3. Separable Forest-Ruth vs non-autonomous RK4 on active R1 pumping
    auto run_r1_de = [c_fr, d_fr, e0, e_init](bool use_fr, int steps_orb) -> double {
        double hx = 1.0 - e0;
        double hy = 0.0;
        double hvx = 0.0;
        double hvy = std::sqrt((1.0 + e0) / (1.0 - e0));
        const double hdt = 2.0 * PI_VAL / static_cast<double>(steps_orb);
        for (int step = 0; step < 5 * steps_orb; ++step) {
            if (use_fr) {
                for (int j = 0; j < 4; ++j) {
                    hx += c_fr[j] * hdt * hvx;
                    hy += c_fr[j] * hdt * hvy;
                    if (d_fr[j] != 0.0) {
                        double ax = 0.0, ay = 0.0;
                        r1_planar_accel(hx, hy, hvx, hvy, ax, ay);
                        hvx += d_fr[j] * hdt * ax;
                        hvy += d_fr[j] * hdt * ay;
                    }
                }
            } else {
                double ax1, ay1, ax2, ay2, ax3, ay3, ax4, ay4;
                r1_planar_accel(hx, hy, hvx, hvy, ax1, ay1);
                const double vx2 = hvx + 0.5 * hdt * ax1;
                const double vy2 = hvy + 0.5 * hdt * ay1;
                r1_planar_accel(hx + 0.5 * hdt * hvx, hy + 0.5 * hdt * hvy, vx2, vy2, ax2, ay2);
                const double vx3 = hvx + 0.5 * hdt * ax2;
                const double vy3 = hvy + 0.5 * hdt * ay2;
                r1_planar_accel(hx + 0.5 * hdt * vx2, hy + 0.5 * hdt * vy2, vx3, vy3, ax3, ay3);
                const double vx4 = hvx + hdt * ax3;
                const double vy4 = hvy + hdt * ay3;
                r1_planar_accel(hx + hdt * vx3, hy + hdt * vy3, vx4, vy4, ax4, ay4);
                hx += (hdt / 6.0) * (hvx + 2.0 * vx2 + 2.0 * vx3 + vx4);
                hy += (hdt / 6.0) * (hvy + 2.0 * vy2 + 2.0 * vy3 + vy4);
                hvx += (hdt / 6.0) * (ax1 + 2.0 * ax2 + 2.0 * ax3 + ax4);
                hvy += (hdt / 6.0) * (ay1 + 2.0 * ay2 + 2.0 * ay3 + ay4);
            }
        }
        return (0.5 * (hvx * hvx + hvy * hvy) - 1.0 / std::hypot(hx, hy) - e_init) * 3.0;
    };
    const double de_ref = run_r1_de(false, 2000);
    const double rk4_err = std::fabs(run_r1_de(false, 400) - de_ref);
    const double fr_err = std::fabs(run_r1_de(true, 400) - de_ref);
    const double deg_ratio = fr_err / (rk4_err > 1e-15 ? rk4_err : 1e-15);
    const bool split_ok = (rk4_err < 1e-6) && (fr_err > 5e-5) && (deg_ratio > 1000.0);

    // 4. Empirical Theorem 4.2 perturbed-orbit positive-gain & scaling check
    double da1 = 0.0, dp1 = 0.0, a1 = 0.0, dr1 = 0.0;
    double da2 = 0.0, dp2 = 0.0, a2 = 0.0, dr2 = 0.0;
    run_thm42_case(0.01, da1, dp1, a1, dr1);
    run_thm42_case(0.005, da2, dp2, a2, dr2);
    const double rel1 = std::fabs(da1 - dp1) / dp1;
    const double rel2 = std::fabs(da2 - dp2) / dp2;
    const double dr_ratio = dr1 / dr2;
    const double rel_ratio = rel1 / rel2;
    const bool thm42_ok = (da1 >= 0.5 * dp1) && (dp1 > 0.0)
        && (da2 >= 0.5 * dp2) && (dp2 > 0.0)
        && (a1 > 1.0) && (a2 > 1.0)
        && (dr_ratio >= 3.8 && dr_ratio <= 4.2)
        && (rel_ratio >= 1.9 && rel_ratio <= 2.2);

    const bool ok = fr_ok && fp32_ok && split_ok && thm42_ok;
    std::printf("[%s] C7_differential_fp32_thm42: FR_ok=%s FP32_wipeouts=%d/1024 factored_f32_ok=%s FR_split_gt1000x=%s Thm4.2_ok=%s\n",
                ok ? "PASS" : "FAIL",
                fr_ok ? "true" : "false",
                wipeouts,
                (max_fact < 1e-5) ? "true" : "false",
                split_ok ? "true" : "false",
                thm42_ok ? "true" : "false");
    return ok;
}

} // namespace

int main() {
    std::fesetround(FE_TONEAREST);
    bool c1 = gate_c1();
    bool c2 = gate_c2();
    bool c3 = gate_c3();
    bool c4 = gate_c4();
    bool c5 = gate_c5();
    bool c6 = gate_c6();
    bool c7 = gate_c7();
    int passed = static_cast<int>(c1) + static_cast<int>(c2) + static_cast<int>(c3)
        + static_cast<int>(c4) + static_cast<int>(c5) + static_cast<int>(c6)
        + static_cast<int>(c7);
    std::printf("HS-I C++20 FENV summary: %d/7 gates PASS\n", passed);
    return (passed == 7) ? 0 : 1;
}
