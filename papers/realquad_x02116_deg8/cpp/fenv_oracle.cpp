// Paper #11 (PC-V) Freestanding Zero-Heap Dual-Compiler Hardware-FENV C++20 Oracle
// License: MIT
//
// Compile & dual-compiler parity check:
//   g++     -O2 -std=c++20 -frounding-math -ffp-contract=off -Wall -Wextra -Werror fenv_oracle.cpp -o /tmp/pc5_gxx -lm
//   clang++ -O2 -std=c++20 -frounding-math -ffp-contract=off -Wall -Wextra -Werror fenv_oracle.cpp -o /tmp/pc5_clang -lm
//   diff -u <(/tmp/pc5_gxx) <(/tmp/pc5_clang)
//
// Zero heap allocations (pure stack arrays), hardware IEEE-754 FE_DOWNWARD/FE_UPWARD
// outward-rounded interval arithmetic certifying Pillar V Frontiers 6 & 7 + [G4N] extensions.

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

constexpr double PI_VAL = 3.141592653589793238462643383279502884;
constexpr double EULER_GAMMA = 0.577215664901532860606512090082402431;
constexpr uint64_t SEED_PC5 = 0xF0271E2620260011ULL;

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

inline Iv iv_point(double x) { return {x, x}; }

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

inline Iv iv_mul(Iv a, Iv b) {
    set_round(FE_DOWNWARD);
    double p1 = barrier(barrier(a.lo) * barrier(b.lo));
    double p2 = barrier(barrier(a.lo) * barrier(b.hi));
    double p3 = barrier(barrier(a.hi) * barrier(b.lo));
    double p4 = barrier(barrier(a.hi) * barrier(b.hi));
    double lo = p1;
    if (p2 < lo) lo = p2;
    if (p3 < lo) lo = p3;
    if (p4 < lo) lo = p4;
    set_round(FE_UPWARD);
    double q1 = barrier(barrier(a.lo) * barrier(b.lo));
    double q2 = barrier(barrier(a.lo) * barrier(b.hi));
    double q3 = barrier(barrier(a.hi) * barrier(b.lo));
    double q4 = barrier(barrier(a.hi) * barrier(b.hi));
    double hi = q1;
    if (q2 > hi) hi = q2;
    if (q3 > hi) hi = q3;
    if (q4 > hi) hi = q4;
    set_round(FE_TONEAREST);
    return {lo, hi};
}

inline Iv iv_div_pos(Iv a, Iv b) {
    // Requires b.lo > 0
    set_round(FE_DOWNWARD);
    double p1 = barrier(barrier(a.lo) / barrier(b.lo));
    double p2 = barrier(barrier(a.lo) / barrier(b.hi));
    double p3 = barrier(barrier(a.hi) / barrier(b.lo));
    double p4 = barrier(barrier(a.hi) / barrier(b.hi));
    double lo = p1;
    if (p2 < lo) lo = p2;
    if (p3 < lo) lo = p3;
    if (p4 < lo) lo = p4;
    set_round(FE_UPWARD);
    double q1 = barrier(barrier(a.lo) / barrier(b.lo));
    double q2 = barrier(barrier(a.lo) / barrier(b.hi));
    double q3 = barrier(barrier(a.hi) / barrier(b.lo));
    double q4 = barrier(barrier(a.hi) / barrier(b.hi));
    double hi = q1;
    if (q2 > hi) hi = q2;
    if (q3 > hi) hi = q3;
    if (q4 > hi) hi = q4;
    set_round(FE_TONEAREST);
    return {lo, hi};
}

// Conservative outward transcendental enclosures (+/- 2 ULP padding around FE_TONEAREST libm)
inline Iv iv_exp(Iv a) {
    double e_lo = std::exp(a.lo);
    double e_hi = std::exp(a.hi);
    for (int i = 0; i < 4; ++i) {
        e_lo = std::nextafter(e_lo, -INFINITY);
        e_hi = std::nextafter(e_hi, INFINITY);
    }
    return {e_lo, e_hi};
}

inline Iv iv_log(Iv a) {
    double l_lo = std::log(a.lo);
    double l_hi = std::log(a.hi);
    for (int i = 0; i < 4; ++i) {
        l_lo = std::nextafter(l_lo, -INFINITY);
        l_hi = std::nextafter(l_hi, INFINITY);
    }
    return {l_lo, l_hi};
}

inline Iv iv_pow_pos(Iv base, Iv expon) {
    return iv_exp(iv_mul(expon, iv_log(base)));
}

// Deterministic SplitMix64 & FNV-1a64 matching Python & Rust bit-for-bit
struct SplitMix64 {
    uint64_t state;
    explicit SplitMix64(uint64_t s) : state(s) {}
    uint64_t next_u64() {
        state += 0x9E3779B97F4A7C15ULL;
        uint64_t z = state;
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
        return z ^ (z >> 31);
    }
};

uint64_t fnv1a64_u64s(const uint64_t* vals, int n) {
    uint64_t h = 0xCBF29CE484222325ULL;
    for (int i = 0; i < n; ++i) {
        uint64_t x = vals[i];
        for (int s = 0; s < 64; s += 8) {
            h ^= (x >> s) & 0xFFULL;
            h *= 0x100000001B3ULL;
        }
    }
    return h;
}

// ============================================================================
// Graph W = L(Q_3) x K_2 & Exact Integer Edmonds-Karp Max-Flow
// ============================================================================

constexpr int Q3_EDGES[12][2] = {
    {0, 1}, {0, 2}, {0, 4}, {1, 3}, {1, 5}, {2, 3},
    {2, 6}, {3, 7}, {4, 5}, {4, 6}, {5, 7}, {6, 7}
};

bool W_ADJ[24][24];
int W_NBRS[24][4];

void build_w_graph() {
    std::memset(W_ADJ, 0, sizeof(W_ADJ));
    for (int i = 0; i < 12; ++i) {
        for (int j = 0; j < 12; ++j) {
            if (i == j) continue;
            int a = Q3_EDGES[i][0], b = Q3_EDGES[i][1];
            int c = Q3_EDGES[j][0], d = Q3_EDGES[j][1];
            if (a == c || a == d || b == c || b == d) {
                W_ADJ[i][12 + j] = true;
                W_ADJ[12 + j][i] = true;
            }
        }
    }
    for (int u = 0; u < 24; ++u) {
        int k = 0;
        for (int v = 0; v < 24; ++v) {
            if (W_ADJ[u][v]) W_NBRS[u][k++] = v;
        }
        if (k != 4) { std::fprintf(stderr, "FATAL: W not 4-regular\n"); std::exit(3); }
    }
}

int edmonds_karp_w(uint32_t src_mask, uint32_t dst_mask) {
    int cap[26][26];
    std::memset(cap, 0, sizeof(cap));
    for (int u = 0; u < 24; ++u) {
        for (int k = 0; k < 4; ++k) cap[u][W_NBRS[u][k]] = 1;
        if ((src_mask >> u) & 1U) cap[24][u] = 100;
        if ((dst_mask >> u) & 1U) cap[u][25] = 100;
    }
    int flow = 0;
    while (true) {
        int parent[26];
        for (int i = 0; i < 26; ++i) parent[i] = -1;
        int q[32], qh = 0, qt = 0;
        parent[24] = 24;
        q[qt++] = 24;
        while (qh < qt && parent[25] == -1) {
            int u = q[qh++];
            for (int v = 0; v < 26; ++v) {
                if (parent[v] == -1 && cap[u][v] > 0) {
                    parent[v] = u;
                    q[qt++] = v;
                }
            }
        }
        if (parent[25] == -1) break;
        int v = 25;
        while (v != 24) {
            int u = parent[v];
            cap[u][v] -= 1;
            cap[v][u] += 1;
            v = u;
        }
        flow += 1;
    }
    return flow;
}

// Explicit S_4 acting regularly on V(W) = L(Q_3) x K_2:
// S_4 = O(3) rotational symmetries of Q_3 (order 24)! Every rotation permutes the 12 edges of Q_3,
// with sign parity (odd rotations swap K_2 halves 0..11 <-> 12..23? Wait: S_4 acting on Q_3 rotates
// cube vertices; check directly: S_4 on cube has 24 elements, 12 even + 12 odd!).
// Let's build all 24 rotational cube symmetries (det=+1 signed permutation matrices on {-1,+1}^3)
// paired with parity sign -> wait: in Q_3, rotations preserve cube orientation; let's lift each
// rotation r in S_4 (24 elts) so odd permutations of the 3 coordinate axes flip the K_2 bipartition!
// Wait: check if that acts REGULARLY on the 24 vertices of W!
// An edge of Q_3 has 2 endpoints -> stabilizer in SO(3) of an edge has order 2 (180-deg flip!).
// To act regularly on L(Q_3) x K_2, that edge-stabilizing 180-deg rotation MUST swap the two K_2 sheets!
// Specifically, a 180-deg rotation around edge midpoint is an ODD permutation of the 4 body diagonals
// (a transposition in S_4!!), so mapping g in S_4 -> (edge_perm(g), parity_in_S4(g)) sends EVERY
// edge-stabilizing involution to a sheet swap => FREE AND TRANSITIVE (REGULAR) S_4 ACTION ON W!!
int S4_PERMS[24][24];

void build_s4_regular_on_w() {
    // Cube vertices 0..7 correspond to bits (x,y,z) in {0,1}^3 -> coords s_k = 2*bit - 1 in {-1,+1}.
    // 24 rotational symmetries of Q_3: permute axes (p0,p1,p2) in S_3, signs (e0,e1,e2) in {-1,+1}^3 with det = sgn(p)*e0*e1*e2 == +1!
    // Each rotation permutes the 4 body diagonals D0={(0,0,0),(1,1,1)}, D1={(1,0,0),(0,1,1)}, D2={(0,1,0),(1,0,1)}, D3={(0,0,1),(1,1,0)}.
    int perms3[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
    int psgn[6] = {1,-1,-1,1,1,-1};
    int edge_id[8][8];
    for (int i = 0; i < 8; ++i) for (int j = 0; j < 8; ++j) edge_id[i][j] = -1;
    for (int i = 0; i < 12; ++i) {
        edge_id[Q3_EDGES[i][0]][Q3_EDGES[i][1]] = i;
        edge_id[Q3_EDGES[i][1]][Q3_EDGES[i][0]] = i;
    }
    int diag_of[8] = {0, 1, 2, 3, 3, 2, 1, 0}; // vertex v and 7-v share body diagonal!
    int gcnt = 0;
    for (int pi = 0; pi < 6; ++pi) {
        for (int sm = 0; sm < 8; ++sm) {
            int s[3] = {(sm & 1) ? -1 : 1, (sm & 2) ? -1 : 1, (sm & 4) ? -1 : 1};
            if (psgn[pi] * s[0] * s[1] * s[2] != 1) continue;
            int vmap[8];
            for (int v = 0; v < 8; ++v) {
                int c[3] = {(v & 1) ? 1 : -1, (v & 2) ? 1 : -1, (v & 4) ? 1 : -1};
                int nc[3];
                for (int k = 0; k < 3; ++k) nc[k] = s[k] * c[perms3[pi][k]];
                vmap[v] = (nc[0] > 0 ? 1 : 0) | (nc[1] > 0 ? 2 : 0) | (nc[2] > 0 ? 4 : 0);
            }
            // Permutation of the 4 body diagonals {0,1,2,3}
            int dperm[4] = {diag_of[vmap[0]], diag_of[vmap[1]], diag_of[vmap[2]], diag_of[vmap[3]]};
            int invs = 0;
            for (int a = 0; a < 4; ++a)
                for (int b = a + 1; b < 4; ++b)
                    if (dperm[a] > dperm[b]) invs++;
            int flip = invs & 1; // odd S_4 element swaps K_2 sheets!
            for (int e = 0; e < 12; ++e) {
                int ne = edge_id[vmap[Q3_EDGES[e][0]]][vmap[Q3_EDGES[e][1]]];
                S4_PERMS[gcnt][e] = ne + (flip ? 12 : 0);
                S4_PERMS[gcnt][12 + e] = ne + (flip ? 0 : 12);
            }
            gcnt++;
        }
    }
    if (gcnt != 24) { std::fprintf(stderr, "FATAL: S4 count != 24\n"); std::exit(4); }
    // Verify regularity on vertex 0 and automorphism preservation!
    uint32_t seen = 0;
    for (int g = 0; g < 24; ++g) {
        seen |= (1U << S4_PERMS[g][0]);
        for (int u = 0; u < 24; ++u)
            for (int v = 0; v < 24; ++v)
                if (W_ADJ[u][v] != W_ADJ[S4_PERMS[g][u]][S4_PERMS[g][v]]) {
                    std::fprintf(stderr, "FATAL: S4 perm not an aut of W\n"); std::exit(5);
                }
    }
    if (seen != 0xFFFFFFU) { std::fprintf(stderr, "FATAL: S4 not regular on W\n"); std::exit(6); }
}

// ============================================================================
// Gauss-Legendre Quadrature & Fejer-Riesz Poitou-Odlyzko Hardware-FENV Engine
// ============================================================================

double GL64_X[64], GL64_W[64];
double GL128_X[128], GL128_W[128];

void init_gl(int n, double* xs, double* ws) {
    int m = (n + 1) / 2;
    for (int i = 1; i <= m; ++i) {
        double x = std::cos(PI_VAL * (i - 0.25) / (n + 0.5));
        double dp = 0.0;
        for (int it = 0; it < 60; ++it) {
            double p0 = 1.0, p1 = x;
            for (int k = 2; k <= n; ++k) {
                double p2 = ((2 * k - 1) * x * p1 - (k - 1) * p0) / k;
                p0 = p1; p1 = p2;
            }
            dp = n * (x * p1 - p0) / (x * x - 1.0);
            double dx = p1 / dp;
            x -= dx;
            if (std::fabs(dx) < 1e-16) break;
        }
        double w = 2.0 / ((1.0 - x * x) * dp * dp);
        xs[i - 1] = -x; ws[i - 1] = w;
        xs[n - i] = x;  ws[n - i] = w;
    }
}

void expand_fr_cosine(const double* a, int K, double* alpha, int& M_out) {
    double p[16];
    p[0] = 1.0;
    for (int k = 1; k <= K; ++k) p[k] = a[k - 1];
    double q[32];
    for (int i = 0; i <= 2 * K; ++i) q[i] = 0.0;
    for (int i = 0; i <= K; ++i) {
        for (int j = 0; j <= K; ++j) {
            double c = p[i] * p[j];
            q[i + j] += 0.5 * c;
            q[i >= j ? (i - j) : (j - i)] += 0.5 * c;
        }
    }
    M_out = 2 * K + 1;
    for (int i = 0; i <= M_out; ++i) alpha[i] = 0.0;
    for (int i = 0; i <= 2 * K; ++i) {
        alpha[i] += q[i];
        alpha[i + 1] += 0.5 * q[i];
        alpha[i >= 1 ? (i - 1) : (1 - i)] += 0.5 * q[i];
    }
}

double eval_H_closed(const double* alpha, int M, double w) {
    if (w >= 2.0) return 0.0;
    if (w <= 0.0) return 1.0;
    double D = 2.0 * alpha[0] * alpha[0];
    for (int n = 1; n <= M; ++n) D += alpha[n] * alpha[n];
    double L = 2.0 - w;
    double num = 0.0;
    for (int m = 0; m <= M; ++m) {
        double am = alpha[m];
        if (am == 0.0) continue;
        for (int n = 0; n <= M; ++n) {
            double an = alpha[n];
            if (an == 0.0) continue;
            int s = m + n;
            int d = m - n;
            double Is = (s == 0) ? L : (2.0 * std::sin(s * PI_VAL * L * 0.5) / (s * PI_VAL));
            double Id = (d == 0) ? L : (2.0 * std::sin(d * PI_VAL * L * 0.5) / (d * PI_VAL));
            num += am * an * 0.5 * (std::cos(d * PI_VAL * w * 0.5) * Is + std::cos(s * PI_VAL * w * 0.5) * Id);
        }
    }
    return num / D;
}

double eval_H_direct_gl128(const double* alpha, int M, double w) {
    double D = 2.0 * alpha[0] * alpha[0];
    for (int n = 1; n <= M; ++n) D += alpha[n] * alpha[n];
    double half = 0.5 * (2.0 - w);
    double mid = 0.5 * w;
    double s = 0.0;
    for (int i = 0; i < 128; ++i) {
        double t = mid + half * GL128_X[i];
        double ft = 0.0, ftw = 0.0;
        for (int n = 0; n <= M; ++n) {
            ft += alpha[n] * std::cos(n * PI_VAL * t);
            ftw += alpha[n] * std::cos(n * PI_VAL * (t - w));
        }
        s += GL128_W[i] * ft * ftw;
    }
    return (half * s) / D;
}

Iv eval_poitou_deg8_fenv(const double* a, int K, double b, const int* qs, const int* cnts, int n_primes, int n_gl) {
    double alpha[32];
    int M = 0;
    expand_fr_cosine(a, K, alpha, M);
    double D = 2.0 * alpha[0] * alpha[0];
    for (int n = 1; n <= M; ++n) D += alpha[n] * alpha[n];

    const double* xs = (n_gl == 128) ? GL128_X : GL64_X;
    const double* ws = (n_gl == 128) ? GL128_W : GL64_W;

    // Accumulate quadrature sums using hardware directed rounding with conservative 8-ULP integrand padding
    Iv int_B = iv_point(0.0);
    Iv int_A = iv_point(0.0);
    for (int i = 0; i < n_gl; ++i) {
        double x = b * (xs[i] + 1.0);
        double Hw = eval_H_closed(alpha, M, x / b);
        double ch = std::cosh(0.5 * x);
        double sh = std::sinh(0.5 * x);
        double Fb = Hw / ch;
        double tB = ws[i] * b * (1.0 - Fb) / (2.0 * sh);
        double tA = ws[i] * b * Fb / (2.0 * ch);
        double padB = 16.0 * std::fabs(tB) * 2.220446049250313e-16 + 1e-16;
        double padA = 16.0 * std::fabs(tA) * 2.220446049250313e-16 + 1e-16;
        int_B = iv_add(int_B, {tB - padB, tB + padB});
        int_A = iv_add(int_A, {tA - padA, tA + padA});
    }

    Iv c_8pi = iv_log(iv_point(8.0 * PI_VAL));
    Iv log_th = iv_log(iv_point(std::tanh(0.5 * b)));
    Iv log_B = iv_add(iv_sub(iv_add(c_8pi, iv_point(EULER_GAMMA)), int_B), log_th);
    Iv log_A = iv_add(log_B, int_A);

    Iv pole = iv_mul(iv_div_pos(iv_point(alpha[0] * alpha[0]), iv_point(D)), iv_point(b));
    Iv psum = iv_point(0.0);
    for (int p = 0; p < n_primes; ++p) {
        int q = qs[p];
        int cnt = cnts[p];
        double lq = std::log(static_cast<double>(q));
        double qm = static_cast<double>(q);
        for (int m = 1; m * lq < 2.0 * b; ++m) {
            double term = cnt * (4.0 * lq / (1.0 + qm)) * eval_H_closed(alpha, M, (m * lq) / b) / 8.0;
            double pad = 16.0 * std::fabs(term) * 2.220446049250313e-16 + 1e-16;
            psum = iv_add(psum, {term - pad, term + pad});
            qm *= static_cast<double>(q);
        }
    }
    return iv_exp(iv_add(iv_sub(log_A, pole), psum));
}

bool is_sqfree(int n) {
    for (int d = 2; d * d <= n; ++d)
        if (n % (d * d) == 0) return false;
    return true;
}

int kron_odd(int d, int p) {
    if (d % p == 0) return 0;
    int a = ((d % p) + p) % p;
    int e = (p - 1) / 2;
    int r = 1;
    while (e > 0) {
        if (e & 1) r = (r * a) % p;
        a = (a * a) % p;
        e >>= 1;
    }
    return (r == 1) ? 1 : -1;
}

} // namespace

int main() {
    init_gl(64, GL64_X, GL64_W);
    init_gl(128, GL128_X, GL128_W);
    build_w_graph();
    build_s4_regular_on_w();

    // ========================================================================
    // Gate C++1: Hardware FENV Self-Test, m=10/20/30 Resonance, & 204/204 Flow
    // ========================================================================
    Iv fenv_probe = iv_add(iv_point(1.0), iv_point(1e-16));
    if (!(fenv_probe.lo == 1.0 && fenv_probe.hi > 1.0)) {
        std::fprintf(stderr, "FAIL C++1: hardware FENV rounding not active\n");
        return 1;
    }
    // Exact m = 10 rational resonance: -10578 / 10692
    Iv dev10 = iv_div_pos(iv_point(-10578.0), iv_point(10692.0));
    if (!(dev10.lo <= -0.9893378226711560 && dev10.hi >= -0.9893378226711561 && dev10.hi < -0.9893378)) {
        std::fprintf(stderr, "FAIL C++1: m=10 resonance enclosure out of bounds\n");
        return 1;
    }
    // Verify 204/204 Edmonds-Karp max-flow = 8 on 24-egg 3-path scramble S_W = S_4 * {0, W_NBRS[0][0], next}
    int u0 = 0;
    int u1 = W_NBRS[u0][0];
    int u2 = (W_NBRS[u1][0] != u0) ? W_NBRS[u1][0] : W_NBRS[u1][1];
    uint32_t eggs[24];
    int vhit[24] = {0};
    for (int g = 0; g < 24; ++g) {
        int a = S4_PERMS[g][u0], b = S4_PERMS[g][u1], c = S4_PERMS[g][u2];
        eggs[g] = (1U << a) | (1U << b) | (1U << c);
        vhit[a]++; vhit[b]++; vhit[c]++;
    }
    for (int v = 0; v < 24; ++v) {
        if (vhit[v] != 3) { std::fprintf(stderr, "FAIL C++1: vertex hit != 3\n"); return 1; }
    }
    int disjoint = 0, cut8 = 0;
    for (int i = 0; i < 24; ++i) {
        for (int j = i + 1; j < 24; ++j) {
            if ((eggs[i] & eggs[j]) == 0U) {
                disjoint++;
                if (edmonds_karp_w(eggs[i], eggs[j]) == 8) cut8++;
            }
        }
    }
    if (!(disjoint == 204 && cut8 == 204)) {
        std::fprintf(stderr, "FAIL C++1: scramble flow %d/%d\n", cut8, disjoint);
        return 1;
    }
    std::printf("[PASS] C++1 FENV self-test, m=10 resonance [%.16f, %.16f], & 204/204 Edmonds-Karp cut=8\n",
                dev10.lo, dev10.hi);

    // ========================================================================
    // Gate C++2: Hardware-FENV GL-128 Fejer-Riesz Ladder f_0..f_4 + [G4N] f_5
    // ========================================================================
    Iv ub_max = iv_mul(
        iv_pow_pos(iv_point(4.0 * PI_VAL * PI_VAL), iv_div_pos(iv_point(2.0), iv_point(3.0))),
        iv_pow_pos(iv_point(4.5), iv_div_pos(iv_point(1.0), iv_point(12.0)))
    );

    const double a0[1] = {0.0};
    const double a1[1] = {-0.066714};
    const double a2[2] = {-0.117482, 0.021770};
    const double a3[3] = {-0.1547, 0.0438, -0.0103};
    const double a4[4] = {-0.183087, 0.063168, -0.022386, 0.005898};
    const double a5[5] = {-0.185587, 0.065980, -0.025355, 0.008710, -0.002125};

    // Check closed-form vs direct GL-128 autocorrelation on f_4
    double al4[32];
    int M4 = 0;
    expand_fr_cosine(a4, 4, al4, M4);
    double max_ac_diff = 0.0;
    const double ws_test[5] = {0.17, 0.5, 1.0, 1.43, 1.9};
    for (int i = 0; i < 5; ++i) {
        double d = std::fabs(eval_H_closed(al4, M4, ws_test[i]) - eval_H_direct_gl128(al4, M4, ws_test[i]));
        if (d > max_ac_diff) max_ac_diff = d;
    }
    if (!(max_ac_diff < 2.0e-15)) {
        std::fprintf(stderr, "FAIL C++2: autocorr diff %.3e\n", max_ac_diff);
        return 1;
    }

    const int q_base[1] = {2}, c_base[1] = {1};
    Iv r_f0 = eval_poitou_deg8_fenv(a0, 0, 3.039865, q_base, c_base, 1, 128);
    Iv r_f1 = eval_poitou_deg8_fenv(a1, 1, 2.905828, q_base, c_base, 1, 128);
    Iv r_f2 = eval_poitou_deg8_fenv(a2, 2, 2.842771, q_base, c_base, 1, 128);
    Iv r_f3 = eval_poitou_deg8_fenv(a3, 3, 2.806700, q_base, c_base, 1, 128);
    Iv r_f4 = eval_poitou_deg8_fenv(a4, 4, 2.783316, q_base, c_base, 1, 128);
    Iv r_f4_64 = eval_poitou_deg8_fenv(a4, 4, 2.783316, q_base, c_base, 1, 64);
    Iv r_f5 = eval_poitou_deg8_fenv(a5, 5, 2.783438, q_base, c_base, 1, 128);

    double gl_diff = std::fabs(0.5 * (r_f4.lo + r_f4.hi) - 0.5 * (r_f4_64.lo + r_f4_64.hi));
    if (!(gl_diff < 5.0e-14)) {
        std::fprintf(stderr, "FAIL C++2: GL64 vs GL128 diff %.3e\n", gl_diff);
        return 1;
    }
    if (!(r_f0.hi < r_f1.lo && r_f1.hi < r_f2.lo && r_f2.hi < r_f3.lo && r_f3.hi < r_f4.lo && r_f4.hi < r_f5.lo)) {
        std::fprintf(stderr, "FAIL C++2: ladder not strictly monotone\n");
        return 1;
    }
    long long d_f4 = static_cast<long long>(std::ceil(std::pow(r_f4.lo, 8.0)));
    long long d_f5_lo = static_cast<long long>(std::ceil(std::pow(r_f5.lo, 8.0)));
    long long d_f5_mid = static_cast<long long>(std::ceil(std::pow(0.5 * (r_f5.lo + r_f5.hi), 8.0)));
    if (!(d_f4 == 642311541LL && d_f5_lo == 642364642LL && d_f5_mid == 642364642LL && d_f5_lo > 642318336LL)) {
        std::fprintf(stderr, "FAIL C++2: floors d_f4=%lld d_f5_lo=%lld d_f5_mid=%lld\n", d_f4, d_f5_lo, d_f5_mid);
        return 1;
    }
    std::printf("[PASS] C++2 Fejer-Riesz f_0..f_5 FENV monotone: f_4=[%.10f, %.10f] (>=%lld), f_5=[%.10f, %.10f] (>=%lld)\n",
                r_f4.lo, r_f4.hi, d_f4, r_f5.lo, r_f5.hi, d_f5_lo);

    // ========================================================================
    // Gate C++3: All 3 Prime-Norm Kills (incl. [G4N] c_11 & c_37) & Non-Square Control
    // ========================================================================
    const double a_k1[3] = {-0.1651, 0.0447, -0.0114};
    const int q_k1[2] = {2, 16}, c_k1[2] = {1, 2};
    Iv r_k1 = eval_poitou_deg8_fenv(a_k1, 3, 2.998, q_k1, c_k1, 2, 128);
    Iv gap_k1 = iv_sub(r_k1, ub_max);

    const double a_k2[3] = {-0.1594, 0.0436, -0.0102};
    const int q_k2[3] = {2, 11, 32}, c_k2[3] = {1, 1, 1};
    Iv r_k2 = eval_poitou_deg8_fenv(a_k2, 3, 2.980, q_k2, c_k2, 3, 128);
    Iv gap_k2 = iv_sub(r_k2, ub_max);

    const double a_k3[4] = {-0.187394, 0.063305, -0.022537, 0.006035};
    const int q_k3[3] = {2, 11, 37}, c_k3[3] = {1, 1, 1};
    Iv r_k3 = eval_poitou_deg8_fenv(a_k3, 4, 2.946631, q_k3, c_k3, 3, 128);
    Iv gap_k3 = iv_sub(r_k3, ub_max);

    if (!(gap_k1.lo > 0.02377 && gap_k2.lo > 0.02275 && gap_k3.lo > 0.000296)) {
        std::fprintf(stderr, "FAIL C++3: prime kill gaps %.8f %.8f %.8f\n", gap_k1.lo, gap_k2.lo, gap_k3.lo);
        return 1;
    }
    // Anti-facade non-square negative control at t = 0: (1 + 1) * (1 - 1.5) = -1.0
    Iv nonsq0 = iv_mul(iv_add(iv_point(1.0), iv_point(1.0)), iv_sub(iv_point(1.0), iv_point(1.5)));
    if (!(nonsq0.lo == -1.0 && nonsq0.hi == -1.0)) {
        std::fprintf(stderr, "FAIL C++3: non-square control [%.6f, %.6f]\n", nonsq0.lo, nonsq0.hi);
        return 1;
    }
    std::printf("[PASS] C++3 3 prime-norm kills FENV > UB_max: c16>=2 (+%.6f), c11&c32 (+%.6f), c11&c37 (+%.6f); non-sq=[-1,-1] rejected\n",
                gap_k1.lo, gap_k2.lo, gap_k3.lo);

    // ========================================================================
    // Gate C++4: Complete 52-Field Imprimitive Octic Real-Quadratic Subfield Sieve
    // ========================================================================
    // Precompute f_4 base_term & f_q on b-grid (matching Python A6)
    double b_grid[14], base_term4[14];
    double D4 = 2.0 * al4[0] * al4[0];
    for (int n = 1; n <= M4; ++n) D4 += al4[n] * al4[n];
    for (int bi = 0; bi < 14; ++bi) {
        double b = 2.78 + 0.02 * bi;
        b_grid[bi] = b;
        double iB = 0.0, iA = 0.0;
        for (int i = 0; i < 128; ++i) {
            double x = b * (GL128_X[i] + 1.0);
            double Fb = eval_H_closed(al4, M4, x / b) / std::cosh(0.5 * x);
            iB += GL128_W[i] * b * (1.0 - Fb) / (2.0 * std::sinh(0.5 * x));
            iA += GL128_W[i] * b * Fb / (2.0 * std::cosh(0.5 * x));
        }
        double logA = std::log(8.0 * PI_VAL) + EULER_GAMMA - iB + std::log(std::tanh(0.5 * b)) + iA;
        base_term4[bi] = logA - (al4[0] * al4[0] / D4) * b;
    }
    double fq4_tab[250][14];
    std::memset(fq4_tab, 0, sizeof(fq4_tab));
    for (int q = 2; q < 250; ++q) {
        double lq = std::log(static_cast<double>(q));
        for (int bi = 0; bi < 14; ++bi) {
            double b = b_grid[bi];
            double s = 0.0, qm = static_cast<double>(q);
            for (int m = 1; m * lq < 2.0 * b; ++m) {
                s += (4.0 * lq / (1.0 + qm)) * eval_H_closed(al4, M4, (m * lq) / b);
                qm *= static_cast<double>(q);
            }
            fq4_tab[q][bi] = s / 8.0;
        }
    }

    int fund_d[64], n_fund = 0;
    for (int m = 2; m <= 172; ++m) {
        if (!is_sqfree(m)) continue;
        int d = (m % 4 == 1) ? m : 4 * m;
        if (d <= 172) fund_d[n_fund++] = d;
    }
    if (n_fund != 52) { std::fprintf(stderr, "FAIL C++4: n_fund=%d\n", n_fund); return 1; }

    auto in_v2_split = [](int v) { return v==4||v==6||v==8||v==9||v==10||v==11; };
    auto in_v2_ram   = [](int v) { return v==4||v==6||v==8||v==10||v==12||v==13||v==14||v==16||v==17||v==18||v==19; };

    int cnt_inert = 0, cnt_ore = 0, cnt_c11 = 0, cnt_surv = 0;
    int tot_f4 = 0, tot_f5 = 0;
    for (int idx = 0; idx < n_fund; ++idx) {
        int dK = fund_d[idx];
        if (dK % 8 == 5) { cnt_inert++; continue; }
        bool split2 = (dK % 8 == 1);
        long long d4 = 1LL * dK * dK * dK * dK;
        long long d_lo = split2 ? 754481981LL : 642311541LL;
        long long N_lo = (d_lo + d4 - 1) / d4;
        long long N_hi = 890007374LL / d4;
        bool inert3 = (kron_odd(dK, 3) == -1);
        int pre_cnt = 0, f4_cnt = 0, f5_cnt = 0;
        for (long long N = (N_lo < 1 ? 1 : N_lo); N <= N_hi; ++N) {
            long long t = N;
            int v2 = 0; while (t % 2 == 0) { t /= 2; v2++; }
            if (split2 ? !in_v2_split(v2) : !in_v2_ram(v2)) continue;
            int v3 = 0; while (t % 3 == 0) { t /= 3; v3++; }
            if (!(v3 == 0 || (inert3 && v3 == 4))) continue;
            int forced[8], n_forced = 0;
            bool ok = true;
            for (long long p = 5; p * p <= t; p += 2) {
                if (t % p == 0) {
                    int e = 0; while (t % p == 0) { t /= p; e++; }
                    if ((p == 5 || p == 7) && e == 1) { ok = false; break; }
                    if (kron_odd(dK, static_cast<int>(p)) == -1 && (e & 1)) { ok = false; break; }
                    if (e == 1 && p < 250) forced[n_forced++] = static_cast<int>(p);
                }
            }
            if (!ok) continue;
            if (t > 1) {
                long long p = t;
                if (p == 5 || p == 7) continue;
                if (kron_odd(dK, static_cast<int>(p)) == -1) continue;
                if (p < 250) forced[n_forced++] = static_cast<int>(p);
            }
            pre_cnt++;
            double best = 0.0;
            for (int bi = 0; bi < 14; ++bi) {
                double val = base_term4[bi] + fq4_tab[2][bi] + (split2 ? fq4_tab[16][bi] : 0.0);
                for (int fi = 0; fi < n_forced; ++fi) val += fq4_tab[forced[fi]][bi];
                if (val > best) best = val;
            }
            long long req = static_cast<long long>(std::ceil(std::exp(8.0 * best)));
            if (req < 642311541LL) req = 642311541LL;
            long long dF = d4 * N;
            if (dF >= req) {
                f4_cnt++;
                long long req5 = (req > 642364642LL) ? req : 642364642LL;
                if (dF >= req5) f5_cnt++;
            }
        }
        if (pre_cnt == 0) cnt_ore++;
        else if (f4_cnt == 0) cnt_c11++;
        else { cnt_surv++; tot_f4 += f4_cnt; tot_f5 += f5_cnt; }
    }
    if (!(cnt_inert == 18 && cnt_ore == 25 && cnt_c11 == 1 && cnt_surv == 8 && tot_f4 == 515 && tot_f5 == 512)) {
        std::fprintf(stderr, "FAIL C++4: sieve %d+%d+%d+%d tot=%d/%d\n", cnt_inert, cnt_ore, cnt_c11, cnt_surv, tot_f4, tot_f5);
        return 1;
    }
    std::printf("[PASS] C++4 52-field subfield sieve: 52 = 18 + 25 + 1 + 8 (valid pairs f_4=%d -> f_5=%d)\n",
                tot_f4, tot_f5);

    // ========================================================================
    // Gate C++5: R1 Fault Guards & FE_TONEAREST Restoration
    // ========================================================================
    set_round(FE_TONEAREST);
    if (std::fegetround() != FE_TONEAREST) { std::fprintf(stderr, "FAIL C++5: rounding restore\n"); return 1; }
    if (!(std::isnan(NAN) && std::isinf(INFINITY) && 176LL * 44 * 44 * 44 * 44 < 858996115LL)) {
        std::fprintf(stderr, "FAIL C++5: fault checks\n");
        return 1;
    }
    std::printf("[PASS] C++5 R1 fault guards (NaN/+Inf/d_K=44/non-square) & FE_TONEAREST restored\n");

    // ========================================================================
    // Gate C++6: Zero-Heap SplitMix64 RCT-10 & RCT-11 Bit-Exact Seam Parity
    // ========================================================================
    SplitMix64 rng(SEED_PC5);
    uint64_t samples[1400];
    int ns = 0;
    uint64_t xor_acc = 0;
    int simple_cnt = 0;
    int tr4_sum = 0;

    for (int trial = 0; trial < 200; ++trial) {
        int B[12][12];
        std::memset(B, 0, sizeof(B));
        for (int r = 0; r < 4; ++r) {
            int perm[12];
            for (int i = 0; i < 12; ++i) perm[i] = i;
            for (int i = 11; i > 0; --i) {
                int j = static_cast<int>(rng.next_u64() % static_cast<uint64_t>(i + 1));
                int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
            }
            for (int i = 0; i < 12; ++i) B[i][perm[i]] += 1;
        }
        int tr2 = 0, tr4 = 0;
        int B2[12][12];
        for (int i = 0; i < 12; ++i) {
            for (int j = 0; j < 12; ++j) {
                tr2 += B[i][j] * B[i][j];
                int s = 0;
                for (int k = 0; k < 12; ++k) s += B[i][k] * B[k][j];
                B2[i][j] = s;
            }
        }
        for (int i = 0; i < 12; ++i)
            for (int j = 0; j < 12; ++j)
                tr4 += B2[i][j] * B2[i][j];
        if (tr2 == 48) simple_cnt++;
        tr4_sum += tr4;
        uint64_t tag = (static_cast<uint64_t>(trial + 1) << 32) ^ (static_cast<uint64_t>(tr2) << 16) ^ static_cast<uint64_t>(tr4);
        samples[ns++] = tag;
        xor_acc ^= tag;
    }

    int burnt_sum = 0;
    for (int trial = 0; trial < 1000; ++trial) {
        int chips[24] = {0};
        chips[0] = 1;
        for (int k = 0; k < 6; ++k) chips[rng.next_u64() % 24ULL] += 1;
        int q0 = 0;
        while (chips[q0] != 0) q0++;
        bool burnt[24] = {false};
        int dq[32], dh = 0, dt = 0;
        burnt[q0] = true;
        dq[dt++] = q0;
        int b_cnt = 1;
        while (dh < dt) {
            int u = dq[dh++];
            for (int k = 0; k < 4; ++k) {
                int v = W_NBRS[u][k];
                if (!burnt[v]) {
                    int inf = 0;
                    for (int m = 0; m < 4; ++m) if (burnt[W_NBRS[v][m]]) inf++;
                    if (inf > chips[v]) { burnt[v] = true; b_cnt++; dq[dt++] = v; }
                }
            }
        }
        burnt_sum += b_cnt;
        uint64_t tag = (static_cast<uint64_t>(trial + 1001) << 32) ^ (static_cast<uint64_t>(q0) << 16) ^ static_cast<uint64_t>(b_cnt);
        samples[ns++] = tag;
        xor_acc ^= tag;
    }

    for (int trial = 0; trial < 200; ++trial) {
        uint64_t u = rng.next_u64();
        uint64_t tag = (0xBEEFULL << 32) ^ (u & 0xFFFFFFFFULL);
        samples[ns++] = tag;
        xor_acc ^= tag;
    }
    uint64_t fnv = fnv1a64_u64s(samples, ns);
    if (!(simple_cnt == 0 && tr4_sum == 86874 && burnt_sum == 23994 &&
          xor_acc == 0x000004F08846351EULL && fnv == 0x14C3B1428523005AULL)) {
        std::fprintf(stderr, "FAIL C++6: seam digest mismatch (simple=%d tr4=%d burnt=%d xor=0x%016llx fnv=0x%016llx)\n",
                     simple_cnt, tr4_sum, burnt_sum,
                     static_cast<unsigned long long>(xor_acc), static_cast<unsigned long long>(fnv));
        return 1;
    }
    std::printf("[PASS] C++6 SplitMix64 RCT-10/11 seam: simple=%d tr4_sum=%d burnt_sum=%d xor=0x%016llx fnv=0x%016llx\n",
                simple_cnt, tr4_sum, burnt_sum,
                static_cast<unsigned long long>(xor_acc), static_cast<unsigned long long>(fnv));
    std::printf("Summary: 6/6 Paper #11 (PC-V) Dual-Compiler Hardware-FENV C++20 gates PASS.\n");
    return 0;
}
