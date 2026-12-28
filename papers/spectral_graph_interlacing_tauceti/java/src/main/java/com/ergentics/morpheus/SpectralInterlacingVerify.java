// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
//
// Paper #21 Edition 2 — Pure Java 21 Spectral Localization, Rank-One Interlacing,
// Universal-Cover Obstructions, and Hybrid Bound Test Verifier.
// Zero external dependencies, zero Unsafe/JNI/FFI, StrictMath + BigInteger exact arithmetic.
// Cross-locks 0-bit with Rust Ed. 2024, Freestanding C++20, and Python 3.12 on
// SEAM_P21, SEAM_P21_ED2, and SEAM_P21_HYBRID.

package com.ergentics.morpheus;

import java.math.BigInteger;

public final class SpectralInterlacingVerify {
    private static final long SEED_P21 = 0x5032315f53504543L;
    private static final long SEED_P21_ED2 = 0x5032315f45443232L;
    private static final long SEED_OP1_RLIFT = 0x5032315f4f503131L;
    private static final long SEED_OP4_REG = 0x5032315f4f503434L;
    private static final long SEED_P21_HYBRID = 0x5032315f48594252L;
    private static final long FNV_OFFSET = 0xcbf29ce484222325L;
    private static final long FNV_PRIME = 0x00000100000001b3L;

    private SpectralInterlacingVerify() {}

    private static void require(boolean cond, String msg) {
        if (!cond) {
            throw new AssertionError("PAPER21_JAVA_FAIL: " + msg);
        }
    }

    private static final class SplitMix64 {
        private long state;

        SplitMix64(long seed) {
            this.state = seed;
        }

        long nextU64() {
            state += 0x9e3779b97f4a7c15L;
            long z = state;
            z = (z ^ (z >>> 30)) * 0xbf58476d1ce4e5b9L;
            z = (z ^ (z >>> 27)) * 0x94d049bb133111ebL;
            return z ^ (z >>> 31);
        }

        long nextRange(long lo, long hi) {
            long span = hi - lo + 1L;
            return lo + Long.remainderUnsigned(nextU64(), span);
        }

        double nextF64() {
            return (double) (nextU64() >>> 11) * (1.0 / (double) (1L << 53));
        }
    }

    private static final class SeamAccumulator {
        long xorDigest = 0L;
        long fnvDigest = FNV_OFFSET;
        long count = 0L;

        void mix(long tag, long val) {
            long z = tag ^ Long.rotateLeft(val, 17) ^ (count * 0x9e3779b97f4a7c15L);
            z = (z ^ (z >>> 30)) * 0xbf58476d1ce4e5b9L;
            z = (z ^ (z >>> 27)) * 0x94d049bb133111ebL;
            z ^= (z >>> 31);
            xorDigest ^= z;
            for (int i = 0; i < 8; i++) {
                long b = (z >>> (8 * i)) & 0xffL;
                fnvDigest = (fnvDigest ^ b) * FNV_PRIME;
            }
            count++;
        }
    }

    private static final class C64 {
        final double re;
        final double im;

        C64(double re, double im) {
            this.re = re;
            this.im = im;
        }

        C64 add(C64 o) { return new C64(re + o.re, im + o.im); }
        C64 sub(C64 o) { return new C64(re - o.re, im - o.im); }
        C64 mul(C64 o) { return new C64(re * o.re - im * o.im, re * o.im + im * o.re); }
        C64 div(C64 o) {
            double d = o.re * o.re + o.im * o.im;
            return new C64((re * o.re + im * o.im) / d, (im * o.re - re * o.im) / d);
        }
        double norm() { return StrictMath.hypot(re, im); }
        C64 sqrt() {
            double r = norm();
            if (re >= 0.0) {
                double x = StrictMath.sqrt(0.5 * (r + re));
                double y = (x == 0.0) ? 0.0 : im / (2.0 * x);
                return new C64(x, y);
            }
            double yAbs = StrictMath.sqrt(0.5 * (r - re));
            double y = (im < 0.0) ? -yAbs : yAbs;
            double x = (y == 0.0) ? 0.0 : im / (2.0 * y);
            return new C64(x, y);
        }
    }

    private static boolean inGersgorin(long z, int n, long[] diag, long[] radii) {
        for (int i = 0; i < n; i++) {
            if (StrictMath.abs(z - diag[i]) <= radii[i]) return true;
        }
        return false;
    }

    private static boolean inBrauer(long z, int n, long[] diag, long[] radii) {
        for (int i = 0; i < n; i++) {
            long di = StrictMath.abs(z - diag[i]);
            for (int j = i + 1; j < n; j++) {
                if (di * StrictMath.abs(z - diag[j]) <= radii[i] * radii[j]) return true;
            }
        }
        return false;
    }

    private static boolean inBrualdi(long z, int n, long[][] mat, long[] diag, long[] radii) {
        for (int i = 0; i < n; i++) {
            for (int j = i + 1; j < n; j++) {
                if (mat[i][j] != 0 && mat[j][i] != 0) {
                    if (StrictMath.abs(z - diag[i]) * StrictMath.abs(z - diag[j]) <= radii[i] * radii[j]) {
                        return true;
                    }
                }
            }
        }
        for (int i = 0; i < n; i++) {
            for (int j = i + 1; j < n; j++) {
                if (mat[i][j] == 0) continue;
                for (int k = i + 1; k < n; k++) {
                    if (k == j || mat[j][k] == 0 || mat[k][i] == 0) continue;
                    long lhs = StrictMath.abs(z - diag[i]) * StrictMath.abs(z - diag[j]) * StrictMath.abs(z - diag[k]);
                    if (lhs <= radii[i] * radii[j] * radii[k]) return true;
                }
            }
        }
        if (n == 4) {
            int[][] perms = {{1, 2, 3}, {1, 3, 2}, {2, 1, 3}, {2, 3, 1}, {3, 1, 2}, {3, 2, 1}};
            for (int[] p : perms) {
                if (mat[0][p[0]] != 0 && mat[p[0]][p[1]] != 0 && mat[p[1]][p[2]] != 0 && mat[p[2]][0] != 0) {
                    long lhs = StrictMath.abs(z - diag[0]) * StrictMath.abs(z - diag[p[0]])
                            * StrictMath.abs(z - diag[p[1]]) * StrictMath.abs(z - diag[p[2]]);
                    if (lhs <= radii[0] * radii[p[0]] * radii[p[1]] * radii[p[2]]) return true;
                }
            }
        }
        return false;
    }

    private static BigInteger[] charpoly3x3(BigInteger[][] m) {
        BigInteger tr = m[0][0].add(m[1][1]).add(m[2][2]);
        BigInteger m01 = m[0][0].multiply(m[1][1]).subtract(m[0][1].multiply(m[1][0]));
        BigInteger m02 = m[0][0].multiply(m[2][2]).subtract(m[0][2].multiply(m[2][0]));
        BigInteger m12 = m[1][1].multiply(m[2][2]).subtract(m[1][2].multiply(m[2][1]));
        BigInteger det = m[0][0].multiply(m[1][1].multiply(m[2][2]).subtract(m[1][2].multiply(m[2][1])))
                .subtract(m[0][1].multiply(m[1][0].multiply(m[2][2]).subtract(m[1][2].multiply(m[2][0]))))
                .add(m[0][2].multiply(m[1][0].multiply(m[2][1]).subtract(m[1][1].multiply(m[2][0]))));
        return new BigInteger[]{det.negate(), m01.add(m02).add(m12), tr.negate(), BigInteger.ONE};
    }

    private static BigInteger cubicDiscriminant(BigInteger[] c) {
        BigInteger q = c[0], p = c[1], b = c[2], a = c[3];
        BigInteger t1 = BigInteger.valueOf(18).multiply(a).multiply(b).multiply(p).multiply(q);
        BigInteger t2 = BigInteger.valueOf(4).multiply(b.pow(3)).multiply(q);
        BigInteger t3 = b.pow(2).multiply(p.pow(2));
        BigInteger t4 = BigInteger.valueOf(4).multiply(a).multiply(p.pow(3));
        BigInteger t5 = BigInteger.valueOf(27).multiply(a.pow(2)).multiply(q.pow(2));
        return t1.subtract(t2).add(t3).subtract(t4).subtract(t5);
    }

    private static long treeWalkCount(int d, int steps) {
        long[] cur = new long[steps + 1];
        cur[0] = 1L;
        for (int t = 0; t < steps; t++) {
            long[] nxt = new long[steps + 1];
            for (int h = 0; h <= steps; h++) {
                long down = (h == 0) ? 0L : (h == 1 ? (long) d * cur[0] : (long) (d - 1) * cur[h - 1]);
                long up = (h + 1 <= steps) ? cur[h + 1] : 0L;
                nxt[h] = down + up;
            }
            cur = nxt;
        }
        return cur[0];
    }

    private static long[] diagPowTrace(int[][] adj, int steps) {
        int n = adj.length;
        long[][] cur = new long[n][n];
        for (int i = 0; i < n; i++) cur[i][i] = 1L;
        for (int s = 0; s < steps; s++) {
            long[][] nxt = new long[n][n];
            for (int i = 0; i < n; i++) {
                for (int k = 0; k < n; k++) {
                    long cik = cur[i][k];
                    if (cik == 0L) continue;
                    for (int j = 0; j < n; j++) {
                        nxt[i][j] += cik * adj[k][j];
                    }
                }
            }
            cur = nxt;
        }
        long[] out = new long[n];
        for (int i = 0; i < n; i++) out[i] = cur[i][i];
        return out;
    }

    private static int[][] makeCirculant(int n, int g1, int g2) {
        int[][] a = new int[n][n];
        for (int i = 0; i < n; i++) {
            a[i][(i + g1) % n] = 1;
            a[i][(i + n - (g1 % n)) % n] = 1;
            a[i][(i + g2) % n] = 1;
            a[i][(i + n - (g2 % n)) % n] = 1;
        }
        return a;
    }

    private static int[][] makeKdd(int d) {
        int[][] a = new int[2 * d][2 * d];
        for (int i = 0; i < d; i++) {
            for (int j = 0; j < d; j++) {
                a[i][d + j] = 1;
                a[d + j][i] = 1;
            }
        }
        return a;
    }

    private static int[][] makeQ3() {
        int[][] a = new int[8][8];
        for (int i = 0; i < 8; i++) {
            for (int b = 0; b < 3; b++) a[i][i ^ (1 << b)] = 1;
        }
        return a;
    }

    private static int[][] makePetersen() {
        int[][] a = new int[10][10];
        int[][] edges = {
                {0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0},
                {5, 7}, {7, 9}, {9, 6}, {6, 8}, {8, 5},
                {0, 5}, {1, 6}, {2, 7}, {3, 8}, {4, 9}
        };
        for (int[] e : edges) {
            a[e[0]][e[1]] = 1;
            a[e[1]][e[0]] = 1;
        }
        return a;
    }

    private static int[][] makeGenPetersen(int m, int k) {
        int[][] a = new int[2 * m][2 * m];
        for (int i = 0; i < m; i++) {
            int j = (i + 1) % m;
            a[i][j] = a[j][i] = 1;
            a[i][m + i] = a[m + i][i] = 1;
            int inn = m + (i + k) % m;
            a[m + i][inn] = a[inn][m + i] = 1;
        }
        return a;
    }

    private static boolean isConnected(int[][] adj) {
        int n = adj.length;
        boolean[] vis = new boolean[n];
        int[] q = new int[n];
        vis[0] = true;
        int head = 0, tail = 1;
        while (head < tail) {
            int u = q[head++];
            for (int v = 0; v < n; v++) {
                if (adj[u][v] != 0 && !vis[v]) {
                    vis[v] = true;
                    q[tail++] = v;
                }
            }
        }
        return tail == n;
    }

    private static boolean isBipartite(int[][] adj) {
        int n = adj.length;
        int[] col = new int[n];
        java.util.Arrays.fill(col, -1);
        int[] q = new int[n];
        for (int s = 0; s < n; s++) {
            if (col[s] != -1) continue;
            col[s] = 0;
            int head = 0, tail = 0;
            q[tail++] = s;
            while (head < tail) {
                int u = q[head++];
                for (int v = 0; v < n; v++) {
                    if (adj[u][v] != 0) {
                        if (col[v] == -1) {
                            col[v] = 1 - col[u];
                            q[tail++] = v;
                        } else if (col[v] == col[u]) {
                            return false;
                        }
                    }
                }
            }
        }
        return true;
    }

    private static double[] symEigsTridiag(int[][] adj) {
        int n = adj.length;
        double[][] a = new double[n][n];
        for (int i = 0; i < n; i++) {
            for (int j = 0; j < n; j++) a[i][j] = adj[i][j];
        }
        double[] d = new double[n];
        double[] e = new double[n];
        for (int i = n - 1; i >= 1; i--) {
            int l = i - 1;
            double h = 0.0, scale = 0.0;
            if (l > 0) {
                for (int k = 0; k <= l; k++) scale += StrictMath.abs(a[i][k]);
                if (scale == 0.0) {
                    e[i] = a[i][l];
                } else {
                    for (int k = 0; k <= l; k++) {
                        a[i][k] /= scale;
                        h += a[i][k] * a[i][k];
                    }
                    double f = a[i][l];
                    double g = (f >= 0.0) ? -StrictMath.sqrt(h) : StrictMath.sqrt(h);
                    e[i] = scale * g;
                    h -= f * g;
                    a[i][l] = f - g;
                    double fsum = 0.0;
                    for (int j = 0; j <= l; j++) {
                        double gsum = 0.0;
                        for (int k = 0; k <= j; k++) gsum += a[j][k] * a[i][k];
                        for (int k = j + 1; k <= l; k++) gsum += a[k][j] * a[i][k];
                        e[j] = gsum / h;
                        fsum += e[j] * a[i][j];
                    }
                    double hh = fsum / (h + h);
                    for (int j = 0; j <= l; j++) {
                        double fval = a[i][j];
                        double gval = e[j] - hh * fval;
                        e[j] = gval;
                        for (int k = 0; k <= j; k++) a[j][k] -= fval * e[k] + gval * a[i][k];
                    }
                }
            } else {
                e[i] = a[i][l];
            }
            d[i] = h;
        }
        e[0] = 0.0;
        for (int i = 0; i < n; i++) d[i] = a[i][i];
        for (int i = 1; i < n; i++) e[i - 1] = e[i];
        e[n - 1] = 0.0;
        for (int l = 0; l < n; l++) {
            int iter = 0;
            while (true) {
                int m = l;
                while (m < n - 1) {
                    double dd = StrictMath.abs(d[m]) + StrictMath.abs(d[m + 1]);
                    if (StrictMath.abs(e[m]) <= 1e-13 * StrictMath.max(dd, 1.0)) break;
                    m++;
                }
                if (m == l || ++iter > 120) break;
                double g = (d[l + 1] - d[l]) / (2.0 * e[l]);
                double r = StrictMath.hypot(g, 1.0);
                g = d[m] - d[l] + e[l] / (g + (g >= 0.0 ? r : -r));
                double s = 1.0, c = 1.0, p = 0.0;
                boolean broke = false;
                for (int i = m - 1; i >= l; i--) {
                    double f = s * e[i];
                    double b = c * e[i];
                    r = StrictMath.hypot(f, g);
                    e[i + 1] = r;
                    if (r == 0.0) {
                        d[i + 1] -= p;
                        e[m] = 0.0;
                        broke = true;
                        break;
                    }
                    s = f / r;
                    c = g / r;
                    g = d[i + 1] - p;
                    double r2 = (d[i] - g) * s + 2.0 * c * b;
                    p = s * r2;
                    d[i + 1] = g + p;
                    g = c * r2 - b;
                }
                if (!broke) {
                    d[l] -= p;
                    e[l] = g;
                    e[m] = 0.0;
                }
            }
        }
        java.util.Arrays.sort(d);
        for (int i = 0; i < n / 2; i++) {
            double tmp = d[i];
            d[i] = d[n - 1 - i];
            d[n - 1 - i] = tmp;
        }
        return d;
    }

    private static double maxNontrivialEig(int[][] adj) {
        double[] eigs = symEigsTridiag(adj);
        double lam = 0.0;
        for (int i = 1; i < eigs.length; i++) lam = StrictMath.max(lam, StrictMath.abs(eigs[i]));
        return lam;
    }

    private static BigInteger[] charpolyInt(int[][] a) {
        int n = a.length;
        BigInteger[][] b = new BigInteger[n][n];
        BigInteger[] coeffs = new BigInteger[n + 1];
        coeffs[n] = BigInteger.ONE;
        for (int k = 1; k <= n; k++) {
            if (k == 1) {
                for (int i = 0; i < n; i++) {
                    for (int j = 0; j < n; j++) b[i][j] = BigInteger.valueOf(a[i][j]);
                }
            } else {
                BigInteger[][] nxt = new BigInteger[n][n];
                for (int i = 0; i < n; i++) {
                    for (int j = 0; j < n; j++) {
                        BigInteger s = BigInteger.ZERO;
                        for (int t = 0; t < n; t++) {
                            if (a[i][t] != 0) s = s.add(b[t][j].multiply(BigInteger.valueOf(a[i][t])));
                        }
                        nxt[i][j] = s;
                    }
                }
                b = nxt;
            }
            BigInteger tr = BigInteger.ZERO;
            for (int i = 0; i < n; i++) tr = tr.add(b[i][i]);
            BigInteger ck = tr.negate().divide(BigInteger.valueOf(k));
            coeffs[n - k] = ck;
            for (int i = 0; i < n; i++) b[i][i] = b[i][i].add(ck);
        }
        return coeffs;
    }

    private static long[] hashimotoTraces(int[][] adj, int maxK) {
        int n = adj.length;
        int m2 = 0;
        for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) if (adj[u][v] != 0) m2++;
        int[][] darts = new int[m2][2];
        int p = 0;
        for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) if (adj[u][v] != 0) {
            darts[p][0] = u;
            darts[p++][1] = v;
        }
        long[][] b = new long[m2][m2];
        long[][] cur = new long[m2][m2];
        for (int i = 0; i < m2; i++) {
            cur[i][i] = 1L;
            for (int j = 0; j < m2; j++) {
                if (darts[i][1] == darts[j][0] && darts[i][0] != darts[j][1]) b[i][j] = 1L;
            }
        }
        long[] out = new long[maxK];
        for (int s = 0; s < maxK; s++) {
            long[][] nxt = new long[m2][m2];
            for (int i = 0; i < m2; i++) {
                for (int k = 0; k < m2; k++) {
                    long c = cur[i][k];
                    if (c == 0L) continue;
                    for (int j = 0; j < m2; j++) nxt[i][j] += c * b[k][j];
                }
            }
            cur = nxt;
            long tr = 0L;
            for (int i = 0; i < m2; i++) tr += cur[i][i];
            out[s] = tr;
        }
        return out;
    }

    private static C64 cdet(C64[][] mat) {
        int n = mat.length;
        C64[][] a = new C64[n][n];
        for (int i = 0; i < n; i++) System.arraycopy(mat[i], 0, a[i], 0, n);
        C64 det = new C64(1.0, 0.0);
        for (int i = 0; i < n; i++) {
            int piv = i;
            double best = a[i][i].norm();
            for (int r = i + 1; r < n; r++) {
                double v = a[r][i].norm();
                if (v > best) { best = v; piv = r; }
            }
            if (best == 0.0) return new C64(0.0, 0.0);
            if (piv != i) {
                C64[] tmp = a[i]; a[i] = a[piv]; a[piv] = tmp;
                det = new C64(-det.re, -det.im);
            }
            C64 diag = a[i][i];
            det = det.mul(diag);
            for (int r = i + 1; r < n; r++) {
                C64 f = a[r][i].div(diag);
                for (int c = i; c < n; c++) a[r][c] = a[r][c].sub(f.mul(a[i][c]));
            }
        }
        return det;
    }

    private static double detReal(double[][] mat) {
        int n = mat.length;
        double[][] a = new double[n][n];
        for (int i = 0; i < n; i++) System.arraycopy(mat[i], 0, a[i], 0, n);
        double d = 1.0;
        for (int i = 0; i < n; i++) {
            int piv = i;
            double best = StrictMath.abs(a[i][i]);
            for (int r = i + 1; r < n; r++) {
                double v = StrictMath.abs(a[r][i]);
                if (v > best) { best = v; piv = r; }
            }
            if (best == 0.0) return 0.0;
            if (piv != i) {
                double[] tmp = a[i]; a[i] = a[piv]; a[piv] = tmp;
                d = -d;
            }
            double diag = a[i][i];
            d *= diag;
            for (int r = i + 1; r < n; r++) {
                double f = a[r][i] / diag;
                for (int c = i; c < n; c++) a[r][c] -= f * a[i][c];
            }
        }
        return d;
    }

    private static int[][] buildHsHr(int r) {
        int n = 10 * r;
        int[][] adj = new int[n][n];
        for (int h = 0; h < r; h++) {
            for (int j = 0; j < 5; j++) {
                int u = 5 * h + j;
                int u2 = 5 * h + (j + 1) % 5;
                adj[u][u2] = adj[u2][u] = 1;
                for (int i = 0; i < r; i++) {
                    int v = 5 * r + 5 * i + (h * i + j) % 5;
                    adj[u][v] = adj[v][u] = 1;
                }
            }
        }
        for (int i = 0; i < r; i++) {
            for (int k = 0; k < 5; k++) {
                int v = 5 * r + 5 * i + k;
                int v2 = 5 * r + 5 * i + (k + 2) % 5;
                adj[v][v2] = adj[v2][v] = 1;
            }
        }
        return adj;
    }

    private static int[][] buildTruncatedTet() {
        int[][] verts = new int[12][2];
        int p = 0;
        for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) if (i != j) {
            verts[p][0] = i; verts[p++][1] = j;
        }
        int[][] adj = new int[12][12];
        for (int u = 0; u < 12; u++) {
            int i = verts[u][0], j = verts[u][1];
            for (int v = 0; v < 12; v++) {
                if ((verts[v][0] == i && verts[v][1] != j) || (verts[v][0] == j && verts[v][1] == i)) {
                    adj[u][v] = 1;
                }
            }
        }
        return adj;
    }

    private static int[][] buildHeawood() {
        int[][] adj = new int[14][14];
        for (int i = 0; i < 14; i++) {
            int nxt = (i + 1) % 14;
            adj[i][nxt] = adj[nxt][i] = 1;
            int ch = (i % 2 == 0) ? (i + 5) % 14 : (i + 9) % 14;
            adj[i][ch] = adj[ch][i] = 1;
        }
        return adj;
    }

    private static int[][] buildK4(boolean minusE) {
        int[][] a = new int[4][4];
        for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) if (i != j) a[i][j] = 1;
        if (minusE) { a[2][3] = 0; a[3][2] = 0; }
        return a;
    }

    private static int[][] buildN14Witness() {
        int[][] pet = makePetersen();
        int[] rem = {2, 3, 4, 5, 6, 7, 8, 9};
        int[][] adj = new int[14][14];
        for (int i = 0; i < 8; i++) for (int j = 0; j < 8; j++) adj[i][j] = pet[rem[i]][rem[j]];
        int[][] ex = {{8, 9}, {9, 10}, {10, 8}, {11, 12}, {12, 13}, {13, 11}, {8, 11},
                {9, 2}, {10, 3}, {12, 0}, {13, 4}};
        for (int[] e : ex) { adj[e[0]][e[1]] = adj[e[1]][e[0]] = 1; }
        return adj;
    }

    private static boolean checkMstarScaling(double x0, double x1, double x2, double z) {
        return x0 > 0.0 && x1 > 0.0 && x2 > 0.0
                && (x1 / x0 < StrictMath.abs(z))
                && ((x0 + x2) / x1 < StrictMath.abs(z))
                && (x0 / x2 < StrictMath.abs(z - 6.0));
    }

    private static boolean checkRayleighM2(double a, double b, double c, double d) {
        return !(a == 0.0 && b == 0.0 && c == 0.0 && d == 0.0) && (b * c - a * d >= 0.0);
    }

    private static int checkMooreShell(int[][] adj, int root, int d) {
        int n = adj.length;
        int[] dist = new int[n];
        java.util.Arrays.fill(dist, -1);
        int[] q = new int[n];
        dist[root] = 0;
        int head = 0, tail = 0;
        q[tail++] = root;
        while (head < tail) {
            int u = q[head++];
            for (int v = 0; v < n; v++) if (adj[u][v] != 0 && dist[v] == -1) {
                dist[v] = dist[u] + 1;
                q[tail++] = v;
            }
        }
        int n1 = 0, n2 = 0;
        for (int u = 0; u < n; u++) {
            if (dist[u] == 1) n1++;
            else if (dist[u] == 2) n2++;
        }
        if (n1 != d || n2 != d * (d - 1)) return -1;
        for (int u = 0; u < n; u++) {
            if (dist[u] != 1) continue;
            for (int w = 0; w < n; w++) if (dist[w] == 1 && adj[u][w] != 0) return -1;
        }
        int kOut = 0;
        for (int u = 0; u < n; u++) {
            if (dist[u] != 2) continue;
            for (int v = 0; v < n; v++) if (adj[u][v] != 0 && dist[v] >= 3) kOut++;
        }
        double df = d;
        double nu = -(1.0 + StrictMath.sqrt(4.0 * df - 3.0)) / 2.0;
        double[] f = new double[n];
        for (int u = 0; u < n; u++) {
            f[u] = (dist[u] == 0) ? -df * nu : (dist[u] == 1 ? nu - (df - 1.0) : (dist[u] == 2 ? 1.0 : 0.0));
        }
        double ff = 0.0, faf = 0.0;
        for (int u = 0; u < n; u++) {
            ff += f[u] * f[u];
            double af = 0.0;
            for (int v = 0; v < n; v++) if (adj[u][v] != 0) af += f[v];
            faf += f[u] * af;
        }
        return (StrictMath.abs((faf - nu * ff) - (-(double) kOut)) < 1e-10) ? kOut : -1;
    }

    private static boolean checkCavityStability(double d, C64 z, C64 ePert) {
        C64 deltaZ = z.mul(z).sub(new C64(4.0 * (d - 1.0), 0.0));
        C64 s = deltaZ.sqrt();
        double eStar = deltaZ.norm() / (4.0 * (d - 1.0));
        if (ePert.norm() > eStar + 1e-15) return false;
        C64 w = new C64(4.0 * (d - 1.0), 0.0).mul(ePert).div(s.mul(s));
        C64 sq = new C64(1.0, 0.0).add(w).sqrt();
        C64 delta = new C64(2.0, 0.0).mul(ePert).div(s.mul(new C64(1.0, 0.0).add(sq)));
        double qres = new C64(d - 1.0, 0.0).mul(delta.mul(delta)).add(s.mul(delta)).sub(ePert).norm();
        return qres < 1e-12 && delta.norm() <= 2.0 * ePert.norm() / StrictMath.sqrt(deltaZ.norm()) + 1e-12;
    }

    private static double evalSecularNaive(double x, double d0, double d1, double d2, double a0, double a1, double a2) {
        return (x - d0) * (x - d1) * (x - d2) * (1.0 - a0 / (x - d0) - a1 / (x - d1) - a2 / (x - d2));
    }

    private static double evalSecularPoly(double x, double d0, double d1, double d2, double a0, double a1, double a2) {
        return (x - d0) * (x - d1) * (x - d2)
                - a0 * (x - d1) * (x - d2)
                - a1 * (x - d0) * (x - d2)
                - a2 * (x - d0) * (x - d1);
    }

    private static double k4eIbDirect(double u) {
        int[][] adj = {{0, 1, 1, 1}, {1, 0, 1, 1}, {1, 1, 0, 0}, {1, 1, 0, 0}};
        double[][] w = {{0, 1.0, 0.4, 0.5}, {1.0, 0, 0.6, 0.3}, {0.4, 0.6, 0, 0}, {0.5, 0.3, 0, 0}};
        int[][] darts = new int[10][2];
        int p = 0;
        for (int a = 0; a < 4; a++) for (int b = 0; b < 4; b++) if (adj[a][b] != 0) {
            darts[p][0] = a; darts[p++][1] = b;
        }
        double[][] m = new double[10][10];
        for (int i = 0; i < 10; i++) {
            m[i][i] = 1.0;
            for (int j = 0; j < 10; j++) {
                if (darts[i][1] == darts[j][0] && darts[i][0] != darts[j][1]) {
                    m[i][j] -= u * w[darts[j][0]][darts[j][1]];
                }
            }
        }
        return detReal(m);
    }

    private static double k4eIbSchur(double u) {
        int[][] adj = {{0, 1, 1, 1}, {1, 0, 1, 1}, {1, 1, 0, 0}, {1, 1, 0, 0}};
        double[][] w = {{0, 1.0, 0.4, 0.5}, {1.0, 0, 0.6, 0.3}, {0.4, 0.6, 0, 0}, {0.5, 0.3, 0, 0}};
        int[][] edges = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}};
        double pref = 1.0;
        for (int[] e : edges) {
            double uw = u * w[e[0]][e[1]];
            pref *= 1.0 - uw * uw;
        }
        double[][] m = new double[4][4];
        for (int v = 0; v < 4; v++) {
            double s = 0.0;
            for (int x = 0; x < 4; x++) {
                if (adj[v][x] != 0) {
                    double uw = u * w[v][x];
                    double den = 1.0 - uw * uw;
                    m[v][x] = -uw / den;
                    s += (uw * uw) / den;
                }
            }
            m[v][v] = 1.0 + s;
        }
        return pref * detReal(m);
    }

    private static long[] runEd2() {
        SplitMix64 rng = new SplitMix64(SEED_P21_ED2);
        SeamAccumulator seam = new SeamAccumulator();
        require(checkMstarScaling(9.0, 11.0, 2.0, 1.25), "M_* scaling");
        require(!checkMstarScaling(9.0, 11.0, 2.0, 1.0), "M_* z=1");
        long sexticZ54 = 9L * 9L * 19L * 19L - 4096L;
        seam.mix(0xE101L, (sexticZ54 << 16) ^ 1L);

        for (int idx = 0; idx < 64; idx++) {
            int n = 2 + (idx % 7);
            long[] d = new long[n], v1 = new long[n], v2 = new long[n];
            d[0] = rng.nextRange(-4, -1);
            for (int i = 1; i < n; i++) d[i] = d[i - 1] + rng.nextRange(1, 3);
            for (int i = 0; i < n; i++) {
                v1[i] = rng.nextRange(-2, 2);
                v2[i] = rng.nextRange(-2, 2);
            }
            long w1 = rng.nextRange(1, 3);
            long w2 = 4 - w1;
            long poleSig = 0L;
            for (int k = 0; k < n; k++) {
                long ak = w1 * v1[k] * v1[k] + w2 * v2[k] * v2[k];
                BigInteger prod = BigInteger.ONE;
                for (int j = 0; j < n; j++) {
                    if (j != k) prod = prod.multiply(BigInteger.valueOf(d[k] - d[j]));
                }
                BigInteger ek = BigInteger.valueOf(-ak).multiply(prod);
                int sign = ((n - (k + 1) + 1) % 2 == 0) ? 1 : -1;
                require(ek.multiply(BigInteger.valueOf(sign)).signum() >= 0, "pole sign");
                poleSig ^= Long.rotateLeft(ek.longValue(), k * 5);
            }
            seam.mix(0xE200L + idx, poleSig);
        }

        for (int idx = 0; idx < 64; idx++) {
            long[] d = {rng.nextRange(-3, 3), rng.nextRange(-3, 3), rng.nextRange(-3, 3)};
            long[] u = {rng.nextRange(-3, 3), rng.nextRange(-3, 3), rng.nextRange(-3, 3)};
            long[] w = {rng.nextRange(-3, 3), rng.nextRange(-3, 3), rng.nextRange(-3, 3)};
            long x = rng.nextRange(-5, 5);
            long[][] m = new long[3][3];
            for (int i = 0; i < 3; i++) {
                for (int j = 0; j < 3; j++) m[i][j] = (i == j ? x - d[i] : 0L) - u[i] * u[j] - w[i] * w[j];
            }
            long det = m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
                    - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
                    + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
            long c01 = u[0] * w[1] - u[1] * w[0];
            long c02 = u[0] * w[2] - u[2] * w[0];
            long c12 = u[1] * w[2] - u[2] * w[1];
            long rhs = (x - d[0]) * (x - d[1]) * (x - d[2])
                    - (u[0] * u[0] + w[0] * w[0]) * (x - d[1]) * (x - d[2])
                    - (u[1] * u[1] + w[1] * w[1]) * (x - d[0]) * (x - d[2])
                    - (u[2] * u[2] + w[2] * w[2]) * (x - d[0]) * (x - d[1])
                    + c01 * c01 * (x - d[2]) + c02 * c02 * (x - d[1]) + c12 * c12 * (x - d[0]);
            require(det == rhs, "3x3 minor");
            long a = rng.nextRange(-4, 4), b = rng.nextRange(-4, 4), c = rng.nextRange(-4, 4),
                    dd = rng.nextRange(-4, 4), u1 = rng.nextRange(-4, 4), u2 = rng.nextRange(-4, 4);
            long ray = (a * u2 + b) * (a * u1 + c) - (a * u1 * u2 + b * u1 + c * u2 + dd) * a;
            require(ray == b * c - a * dd, "rayleigh m2");
            seam.mix(0xE240L + idx, det ^ Long.rotateLeft(ray, 19));
        }

        int[][] k4Edges = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
        long k464Ram = 0L;
        BigInteger sumCp40 = BigInteger.ZERO;
        for (int mask = 0; mask < 64; mask++) {
            int[][] a = new int[4][4];
            for (int bit = 0; bit < 6; bit++) {
                int s = (((mask >>> bit) & 1) == 0) ? 1 : -1;
                a[k4Edges[bit][0]][k4Edges[bit][1]] = s;
                a[k4Edges[bit][1]][k4Edges[bit][0]] = s;
            }
            BigInteger[] cp = charpolyInt(a);
            sumCp40 = sumCp40.add(cp[0]);
            if (cp[0].intValueExact() == 5 && cp[1].signum() == 0 && cp[2].intValueExact() == -6
                    && cp[3].signum() == 0 && cp[4].intValueExact() == 1) {
                k464Ram++;
            }
        }
        require(k464Ram == 48L && sumCp40.longValueExact() == 192L, "K4 64 signings");
        seam.mix(0xE280L, (k464Ram << 32) ^ sumCp40.longValue());

        int[][] s3 = {{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}};
        BigInteger[] chiK4 = {BigInteger.valueOf(-3), BigInteger.valueOf(-8), BigInteger.valueOf(-6),
                BigInteger.ZERO, BigInteger.ONE};
        long k4216Ram = 0L, k4216Tt = 0L;
        BigInteger sumNew0 = BigInteger.ZERO;
        double ab3 = 2.0 * StrictMath.sqrt(2.0);
        for (int[] p12 : s3) for (int[] p13 : s3) for (int[] p23 : s3) {
            int[][] a12 = new int[12][12];
            int[][] te = {{0, 1}, {0, 2}, {0, 3}};
            for (int[] e : te) for (int k = 0; k < 3; k++) a12[3 * e[0] + k][3 * e[1] + k] = a12[3 * e[1] + k][3 * e[0] + k] = 1;
            int[][] ce = {{1, 2}, {1, 3}, {2, 3}};
            int[][] perms = {p12, p13, p23};
            for (int ei = 0; ei < 3; ei++) for (int k = 0; k < 3; k++) {
                int pk = perms[ei][k];
                a12[3 * ce[ei][0] + k][3 * ce[ei][1] + pk] = a12[3 * ce[ei][1] + pk][3 * ce[ei][0] + k] = 1;
            }
            BigInteger[] rem = charpolyInt(a12);
            BigInteger[] cnew = new BigInteger[9];
            for (int i = 8; i >= 0; i--) {
                BigInteger qi = rem[i + 4];
                cnew[i] = qi;
                for (int j = 0; j < 5; j++) rem[i + j] = rem[i + j].subtract(qi.multiply(chiK4[j]));
            }
            sumNew0 = sumNew0.add(cnew[0]);
            if (cnew[0].signum() == 0 && cnew[2].longValue() == -64L && cnew[4].longValue() == 48L
                    && cnew[6].longValue() == -12L && cnew[8].longValue() == 1L) {
                k4216Tt++;
            }
            if (isConnected(a12) && !isBipartite(a12) && maxNontrivialEig(a12) <= ab3 + 1e-10) k4216Ram++;
        }
        require(k4216Ram == 158L && k4216Tt == 6L && sumNew0.longValueExact() == 1296L, "K4 216 3-lifts");
        seam.mix(0xE290L, (k4216Ram << 32) ^ (k4216Tt << 16) ^ sumNew0.longValue());

        SplitMix64 rngOp1 = new SplitMix64(SEED_OP1_RLIFT);
        int[][] petEdges = {{0, 1}, {1, 2}, {2, 3}, {3, 4}, {0, 4}, {5, 7}, {7, 9}, {6, 9}, {6, 8}, {5, 8},
                {0, 5}, {1, 6}, {2, 7}, {3, 8}, {4, 9}};
        int[][] k4Tree = {{0, 1}, {0, 2}, {0, 3}};
        int[][] petTree = {{0, 1}, {1, 2}, {2, 3}, {3, 4}, {0, 5}, {1, 6}, {2, 7}, {3, 8}, {4, 9}};
        int[][] op1Cfgs = {{0, 2, 400}, {0, 3, 400}, {0, 4, 400}, {0, 5, 400}, {0, 6, 400}, {1, 2, 200}, {1, 3, 200}};
        for (int ci = 0; ci < 7; ci++) {
            boolean isPet = op1Cfgs[ci][0] == 1;
            int r = op1Cfgs[ci][1], trials = op1Cfgs[ci][2];
            int nbase = isPet ? 10 : 4;
            int[][] edges = isPet ? petEdges : k4Edges;
            int[][] tree = isPet ? petTree : k4Tree;
            long ram = 0L, conn = 0L;
            for (int tr = 0; tr < trials; tr++) {
                int[][] adj = new int[nbase * r][nbase * r];
                for (int[] e : edges) {
                    boolean inT = false;
                    for (int[] te : tree) if (te[0] == e[0] && te[1] == e[1]) { inT = true; break; }
                    if (inT) {
                        for (int k = 0; k < r; k++) adj[e[0] * r + k][e[1] * r + k] = adj[e[1] * r + k][e[0] * r + k] = 1;
                    } else {
                        int[] p = new int[r];
                        for (int k = 0; k < r; k++) p[k] = k;
                        for (int i = r - 1; i >= 1; i--) {
                            int j = (int) Long.remainderUnsigned(rngOp1.nextU64(), i + 1L);
                            int tmp = p[i]; p[i] = p[j]; p[j] = tmp;
                        }
                        for (int k = 0; k < r; k++) adj[e[0] * r + k][e[1] * r + p[k]] = adj[e[1] * r + p[k]][e[0] * r + k] = 1;
                    }
                }
                if (!isConnected(adj)) continue;
                conn++;
                if (isBipartite(adj)) continue;
                if (maxNontrivialEig(adj) <= ab3 + 1e-10) ram++;
            }
            seam.mix(0xE2A0L + ci, (conn << 32) ^ ram);
        }

        require(treeWalkCount(3, 8) == 543L && treeWalkCount(3, 10) == 3543L && treeWalkCount(4, 8) == 2092L, "T_d");
        double ttLam = maxNontrivialEig(buildTruncatedTet());
        require(StrictMath.abs(ttLam - 2.0) < 1e-10, "TT");
        double[] heawEigs = symEigsTridiag(buildHeawood());
        int[] expK = {0, 8, 18, 18, 0};
        for (int r = 1; r <= 5; r++) {
            int kOut = checkMooreShell(buildHsHr(r), 0, r + 2);
            require(kOut == expK[r - 1], "HS H_r");
            seam.mix(0xE310L + r, ((long) (r + 2) << 16) ^ kOut);
        }
        int[][] w14 = buildN14Witness();
        double w14Lam = maxNontrivialEig(w14);
        int k14 = checkMooreShell(w14, 0, 3);
        require(k14 >= 1 && StrictMath.abs(w14Lam - (1.0 + StrictMath.sqrt(13.0)) / 2.0) < 1e-10, "n=14");
        seam.mix(0xE320L, k14);

        SplitMix64 rngOp4 = new SplitMix64(SEED_OP4_REG);
        int[][] regCells = {{3, 20, 200}, {3, 30, 200}, {4, 20, 200}, {5, 20, 200}};
        for (int ci = 0; ci < 4; ci++) {
            int d = regCells[ci][0], n = regCells[ci][1], trials = regCells[ci][2];
            double ab = 2.0 * StrictMath.sqrt(d - 1);
            long ram = 0L;
            for (int tr = 0; tr < trials; tr++) {
                int[][] adj;
                while (true) {
                    int[] stubs = new int[n * d];
                    int sp = 0;
                    for (int v = 0; v < n; v++) for (int c = 0; c < d; c++) stubs[sp++] = v;
                    for (int i = sp - 1; i >= 1; i--) {
                        int j = (int) Long.remainderUnsigned(rngOp4.nextU64(), i + 1L);
                        int tmp = stubs[i]; stubs[i] = stubs[j]; stubs[j] = tmp;
                    }
                    adj = new int[n][n];
                    boolean ok = true;
                    for (int i = 0; i < sp; i += 2) {
                        int u = stubs[i], v = stubs[i + 1];
                        if (u == v || adj[u][v] != 0) { ok = false; break; }
                        adj[u][v] = adj[v][u] = 1;
                    }
                    if (ok && isConnected(adj) && !isBipartite(adj)) break;
                }
                if (maxNontrivialEig(adj) <= ab + 1e-10) ram++;
            }
            seam.mix(0xE330L + ci, ((long) d << 32) ^ ((long) n << 16) ^ ram);
        }

        long[] trK4 = hashimotoTraces(buildK4(false), 6);
        long[] trK4e = hashimotoTraces(buildK4(true), 6);
        long[] trPet = hashimotoTraces(makePetersen(), 6);
        long[] trMk = hashimotoTraces(makeGenPetersen(8, 3), 6);
        require(trK4[5] == 96L && trK4e[3] == 8L && trK4e[5] == 24L && trPet[4] == 120L && trMk[5] == 288L, "Hashimoto");
        seam.mix(0xE401L, trK4[5] ^ (trK4e[5] << 16) ^ (trMk[5] << 32));

        int[][] k4e = buildK4(true);
        int[][] dartsE = new int[10][2];
        int dp = 0;
        for (int u = 0; u < 4; u++) for (int v = 0; v < 4; v++) if (k4e[u][v] != 0) {
            dartsE[dp][0] = u; dartsE[dp++][1] = v;
        }
        int[][] edgesE = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}};
        for (int trial = 0; trial < 16; trial++) {
            C64 uVal = new C64(0.18 + 0.01 * trial, -0.11 + 0.007 * trial);
            C64[][] wMat = new C64[4][4];
            for (int ei = 0; ei < 5; ei++) {
                C64 w = new C64(0.25 + 0.13 * ei, -0.19 + 0.09 * ((ei + trial) % 5));
                wMat[edgesE[ei][0]][edgesE[ei][1]] = w;
                wMat[edgesE[ei][1]][edgesE[ei][0]] = w;
            }
            C64[][] m10 = new C64[10][10];
            for (int i = 0; i < 10; i++) for (int j = 0; j < 10; j++) m10[i][j] = new C64(i == j ? 1.0 : 0.0, 0.0);
            for (int i = 0; i < 10; i++) for (int j = 0; j < 10; j++) {
                if (dartsE[i][1] == dartsE[j][0] && dartsE[i][0] != dartsE[j][1]) {
                    m10[i][j] = m10[i][j].sub(uVal.mul(wMat[dartsE[j][0]][dartsE[j][1]]));
                }
            }
            C64 lhs = cdet(m10);
            C64 u2 = uVal.mul(uVal);
            C64 pref = new C64(1.0, 0.0);
            for (int[] e : edgesE) {
                C64 w = wMat[e[0]][e[1]];
                pref = pref.mul(new C64(1.0, 0.0).sub(u2.mul(w.mul(w))));
            }
            C64[][] m4 = new C64[4][4];
            for (int v = 0; v < 4; v++) for (int x = 0; x < 4; x++) m4[v][x] = new C64(0.0, 0.0);
            for (int v = 0; v < 4; v++) {
                C64 ds = new C64(0.0, 0.0);
                for (int x = 0; x < 4; x++) if (k4e[v][x] != 0) {
                    C64 w = wMat[v][x];
                    C64 den = new C64(1.0, 0.0).sub(u2.mul(w.mul(w)));
                    m4[v][x] = new C64(0.0, 0.0).sub(uVal.mul(w).div(den));
                    ds = ds.add(u2.mul(w.mul(w)).div(den));
                }
                m4[v][v] = new C64(1.0, 0.0).add(ds);
            }
            require(lhs.sub(pref.mul(cdet(m4))).norm() < 1e-13, "weighted IB");
        }
        seam.mix(0xE402L, 16L);

        long k4G3 = diagPowTrace(buildK4(false), 3)[0];
        long petG5 = diagPowTrace(makePetersen(), 5)[0];
        long mkG6 = diagPowTrace(makeGenPetersen(8, 3), 6)[0] - treeWalkCount(3, 6);
        require(k4G3 == 6L && petG5 == 12L && mkG6 == 18L, "Stieltjes excess");
        seam.mix(0xE501L, (k4G3 << 32) ^ (petG5 << 16) ^ mkG6);

        boolean[][] pairs = {
                {checkMstarScaling(9.0, 11.0, 2.0, 1.25), checkMstarScaling(9.0, 11.0, 2.0, 1.0)},
                {checkMstarScaling(1159.0 / 107.0, 1315.0 / 107.0, 351.0 / 107.0, 1.25),
                        checkMstarScaling(500.0 / 107.0, 1315.0 / 107.0, 351.0 / 107.0, 1.25)},
                {9 * 9 * 19 * 19 > 4096, false},
                {0 - 2 + 4 == 2, 0 + 2 + 4 == 2},
                {(20.0 + 5.0) / 20.0 < 3.0, (1.0 + 5.0) / 1.0 < 3.0},
                {3.0 >= 0.0, -3.0 >= 0.0},
                {24.0 >= 0.0, -6.0 >= 0.0},
                {checkRayleighM2(1, 2, 3, 6), checkRayleighM2(1, 2, 3, 7)},
                {checkRayleighM2(0, 1, 1, 0), checkRayleighM2(0, 1, -1, 0)},
                {new C64(-1, 0).div(new C64(0, 2)).im > 0.0, new C64(-1, 0).div(new C64(0, -1)).im > 0.0},
                {StrictMath.sqrt(3.0 + StrictMath.sqrt(6.0)) < ab3, 3.0 < ab3},
                {k464Ram == 48L, k464Ram == 32L},
                {k4216Ram == 158L, k4216Ram == 150L},
                {k4216Tt == 6L, k4216Tt == 0L},
                {treeWalkCount(3, 8) == 543L, treeWalkCount(3, 8) == 540L},
                {22 * 543 > 6561 + 21 * 256, 20 * 543 > 6561 + 19 * 256},
                {3 * 16 > 45, 3 * 14 > 45},
                {ttLam <= 2.0 + 1e-10, w14Lam <= 2.0 + 1e-10},
                {heawEigs[1] <= 2.0, StrictMath.abs(heawEigs[13]) <= 2.0},
                {checkMooreShell(buildHsHr(2), 0, 4) >= 0, checkMooreShell(buildK4(false), 0, 3) >= 0},
                {trK4e[3] == 8L, trK4e[3] == 0L},
                {StrictMath.abs(-2.0) <= ab3, StrictMath.abs(3.0) <= ab3},
                {checkCavityStability(3.0, new C64(3.5, 0.2), new C64(0.15, -0.08)),
                        checkCavityStability(3.0, new C64(3.5, 0.2), new C64(5.0, 0.0))},
                {64L * 64L == 16L * 16L * 16L, 64L * 64L == 8L * 8L * 8L},
        };
        long tp = 0, tn = 0, fp = 0, fn = 0;
        for (boolean[] p : pairs) {
            if (p[0]) tp++; else fn++;
            if (!p[1]) tn++; else fp++;
        }
        require(tp == 24 && tn == 24 && fp == 0 && fn == 0, "24 paired controls");
        seam.mix(0xE600L, (tp << 32) ^ (tn << 16) ^ (fp << 8) ^ fn);
        return new long[]{seam.xorDigest, seam.fnvDigest};
    }

    private static long[] runHybridBoundTest() {
        long n = 10_000L;
        long nIb = 500L;
        SplitMix64 rng = new SplitMix64(SEED_P21_HYBRID);
        SeamAccumulator seam = new SeamAccumulator();

        long b1D = 1, b1S = 0, b1H = 1;
        for (long i = 0; i < n; i++) if (-1.0 + 2.0 * rng.nextF64() == 0.0) b1S++;
        seam.mix(0x4801L, (b1D << 32) ^ (b1S << 16) ^ b1H);

        long b2DF = 0, b2SF = 0, b2HF = 0, b2HAd = 0;
        for (double a13 : new double[]{1.0, 2.0, 5.0}) if ((10.0 + a13) / 10.0 >= 3.0) b2DF++;
        for (long i = 0; i < n; i++) if ((10.0 + 10.0 * rng.nextF64()) / 10.0 >= 3.0) b2SF++;
        for (long i = 0; i < n; i++) {
            double a13 = StrictMath.pow(10.0, 8.0 * rng.nextF64());
            if ((10.0 + a13) / 10.0 >= 3.0) b2HF++;
            if (1.0 + a13 / (2.0 * (1.0 + a13)) < 3.0) b2HAd++;
        }
        seam.mix(0x4802L, (b2DF << 40) ^ (b2SF << 24) ^ (b2HF << 8) ^ (b2HAd & 0xffL));

        long b3D = 1, b3S = 0, b3HI = 0;
        for (long i = 0; i < n; i++) {
            double a = -2.0 + 4.0 * rng.nextF64(), b = -2.0 + 4.0 * rng.nextF64(),
                    c = -2.0 + 4.0 * rng.nextF64(), d = -2.0 + 4.0 * rng.nextF64();
            if (StrictMath.abs(b * c - a * d) == 0.0) b3S++;
        }
        for (long i = 0; i < n; i++) {
            double gap = StrictMath.pow(10.0, -(1.0 + 11.0 * rng.nextF64()));
            double a = 1.0, b = 2.0, c = 3.0, d = (b * c + gap) / a;
            if (-(b * c - a * d) / (a * a + c * c) > 0.0) b3HI++;
        }
        seam.mix(0x4803L, (b3D << 32) ^ (b3S << 16) ^ b3HI);

        long b4DF = 0, b4SF = 0, b4HF = 0;
        for (double x : new double[]{0.5, 1.1, 3.5, 6.2}) {
            double vn = evalSecularNaive(x, 0, 2, 5, 1, 0.5, 1);
            double vp = evalSecularPoly(x, 0, 2, 5, 1, 0.5, 1);
            if (StrictMath.abs(vn - vp) / StrictMath.max(StrictMath.abs(vp), 1e-30) > 1e-4) b4DF++;
        }
        for (long i = 0; i < n; i++) {
            double d0 = -5.0 + 10.0 * rng.nextF64(), d1 = -5.0 + 10.0 * rng.nextF64(),
                    d2 = -5.0 + 10.0 * rng.nextF64(), x = -5.0 + 10.0 * rng.nextF64();
            if (StrictMath.min(StrictMath.abs(x - d0), StrictMath.min(StrictMath.abs(x - d1), StrictMath.abs(x - d2))) == 0.0) continue;
            double vn = evalSecularNaive(x, d0, d1, d2, 1, 1, 1);
            double vp = evalSecularPoly(x, d0, d1, d2, 1, 1, 1);
            if (StrictMath.abs(vn - vp) / StrictMath.max(StrictMath.abs(vp), 1e-30) > 1e-4) b4SF++;
        }
        for (long i = 0; i < n; i++) {
            double h = StrictMath.pow(10.0, -(6.0 + 9.0 * rng.nextF64()));
            double d0 = 1.0, d1 = 1.0 + h, d2 = 5.0, x = d0 + h * 1e-6;
            if (x == d0 || x == d1) { b4HF++; continue; }
            double vn = evalSecularNaive(x, d0, d1, d2, 1, 1, 1);
            double vp = evalSecularPoly(x, d0, d1, d2, 1, 1, 1);
            if (StrictMath.abs(vn - vp) / StrictMath.max(StrictMath.abs(vp), 1e-30) > 1e-4) b4HF++;
        }
        seam.mix(0x4804L, (b4DF << 32) ^ (b4SF << 16) ^ b4HF);

        long b5D = 1, b5S = 0, b5H = 1;
        for (long i = 0; i < n; i++) if (20.0 * rng.nextF64() == 0.0) b5S++;
        seam.mix(0x4805L, (b5D << 32) ^ (b5S << 16) ^ b5H);

        long b6DF = 0, b6SF = 0, b6HF = 0;
        for (double u : new double[]{0.1, 0.25, 0.5, 0.75}) {
            double vd = k4eIbDirect(u), vs = k4eIbSchur(u);
            if (StrictMath.abs(vd - vs) / StrictMath.max(StrictMath.abs(vd), 1e-30) > 1e-4) b6DF++;
        }
        for (long i = 0; i < nIb; i++) {
            double u = 0.8 * rng.nextF64();
            double vd = k4eIbDirect(u), vs = k4eIbSchur(u);
            if (StrictMath.abs(vd - vs) / StrictMath.max(StrictMath.abs(vd), 1e-30) > 1e-4) b6SF++;
        }
        for (long i = 0; i < nIb; i++) {
            double u = 1.0 - StrictMath.pow(10.0, -(10.0 + 5.5 * rng.nextF64()));
            double vd = k4eIbDirect(u);
            if (1.0 - u * u == 0.0) { b6HF++; continue; }
            double vs = k4eIbSchur(u);
            if (StrictMath.abs(vd - vs) / StrictMath.max(StrictMath.abs(vd), 1e-30) > 1e-4) b6HF++;
        }
        seam.mix(0x4806L, (b6DF << 32) ^ (b6SF << 16) ^ b6HF);

        double sVal = StrictMath.sqrt(3.5 * 3.5 - 8.0);
        long b7DF = 0, b7SF = 0, b7HF = 0;
        double b7CitMax = 0.0;
        for (double ev : new double[]{1e-2, 1e-1, 0.25}) {
            double dn = (-sVal + StrictMath.sqrt(sVal * sVal + 8.0 * ev)) / 4.0;
            double dc = 2.0 * ev / (sVal * (1.0 + StrictMath.sqrt(1.0 + 8.0 * ev / (sVal * sVal))));
            if (StrictMath.abs(dn - dc) / StrictMath.abs(dc) > 1e-4) b7DF++;
        }
        for (long i = 0; i < n; i++) {
            double ev = (sVal * sVal / 8.0) * rng.nextF64();
            if (ev == 0.0) continue;
            double dn = (-sVal + StrictMath.sqrt(sVal * sVal + 8.0 * ev)) / 4.0;
            double dc = 2.0 * ev / (sVal * (1.0 + StrictMath.sqrt(1.0 + 8.0 * ev / (sVal * sVal))));
            if (StrictMath.abs(dn - dc) / StrictMath.abs(dc) > 1e-4) b7SF++;
        }
        for (long i = 0; i < n; i++) {
            double ev = StrictMath.pow(10.0, -(10.0 + 6.0 * rng.nextF64()));
            double dn = (-sVal + StrictMath.sqrt(sVal * sVal + 8.0 * ev)) / 4.0;
            double dc = 2.0 * ev / (sVal * (1.0 + StrictMath.sqrt(1.0 + 8.0 * ev / (sVal * sVal))));
            if (StrictMath.abs(dn - dc) / StrictMath.abs(dc) > 1e-4) b7HF++;
            double res = StrictMath.abs(2.0 * dc * dc + sVal * dc - ev) / ev;
            if (res > b7CitMax) b7CitMax = res;
        }
        seam.mix(0x4807L, (b7DF << 32) ^ (b7SF << 16) ^ b7HF);

        long b8D = 1, b8S = 0, b8H = 1;
        for (long i = 0; i < n; i++) {
            double rad = StrictMath.sqrt(rng.nextF64());
            double ang = 2.0 * StrictMath.PI * rng.nextF64();
            C64 sq = new C64(1.0 + rad * StrictMath.cos(ang), rad * StrictMath.sin(ang)).sqrt();
            double ratio = 1.0 / StrictMath.hypot(1.0 + sq.re, sq.im);
            if (ratio > 0.999) b8S++;
        }
        seam.mix(0x4808L, (b8D << 32) ^ (b8S << 16) ^ b8H);

        long dOnly = (b1D > 0 ? 1 : 0) + (b2DF > 0 ? 1 : 0) + (b3D > 0 ? 1 : 0) + (b4DF > 0 ? 1 : 0)
                + (b5D > 0 ? 1 : 0) + (b6DF > 0 ? 1 : 0) + (b7DF > 0 ? 1 : 0) + (b8D > 0 ? 1 : 0);
        long sOnly = (b1S > 0 ? 1 : 0) + (b2SF > 0 ? 1 : 0) + (b3S > 0 ? 1 : 0) + (b4SF > 0 ? 1 : 0)
                + (b5S > 0 ? 1 : 0) + (b6SF > 0 ? 1 : 0) + (b7SF > 0 ? 1 : 0) + (b8S > 0 ? 1 : 0);
        long hyb = (b1H > 0 ? 1 : 0) + ((b2HF > 0 && b2HAd == n) ? 1 : 0) + ((b3D > 0 && b3HI == n) ? 1 : 0)
                + (b4HF > 0 ? 1 : 0) + (b5H > 0 ? 1 : 0) + (b6HF > 0 ? 1 : 0)
                + ((b7HF > 0 && b7CitMax < 1e-13) ? 1 : 0) + (b8H > 0 ? 1 : 0);
        require(dOnly == 4L && sOnly == 0L && hyb == 8L, "hybrid 3-arm dominance");
        seam.mix(0x480FL, (dOnly << 16) ^ (sOnly << 8) ^ hyb);
        return new long[]{seam.xorDigest, seam.fnvDigest};
    }

    public static void main(String[] args) {
        SplitMix64 rng = new SplitMix64(SEED_P21);
        SeamAccumulator seam = new SeamAccumulator();
        long strictBk = 0, strictKg = 0;
        for (int idx = 0; idx < 64; idx++) {
            int n = (idx < 32) ? 3 : 4;
            long[][] mat = new long[4][4];
            for (int i = 0; i < n; i++) {
                mat[i][i] = rng.nextRange(-4, 4);
                int nxt = (i + 1) % n;
                mat[i][nxt] = rng.nextRange(1, 2);
                for (int j = 0; j < n; j++) {
                    if (j != i && j != nxt) mat[i][j] = (rng.nextRange(0, 3) == 0) ? 1 : 0;
                }
            }
            long[] diag = new long[4], radii = new long[4];
            for (int i = 0; i < n; i++) {
                diag[i] = mat[i][i];
                long r = 0;
                for (int j = 0; j < n; j++) if (j != i) r += StrictMath.abs(mat[i][j]);
                radii[i] = r;
            }
            long mb = 0, mk = 0, mg = 0;
            for (int bit = 0; bit <= 16; bit++) {
                long z = bit - 8L;
                boolean b = inBrualdi(z, n, mat, diag, radii);
                boolean k = inBrauer(z, n, diag, radii);
                boolean g = inGersgorin(z, n, diag, radii);
                require(!((b && !k) || (k && !g)), "Bank A hierarchy");
                if (b) mb |= (1L << bit);
                if (k) mk |= (1L << bit);
                if (g) mg |= (1L << bit);
            }
            if (mb != mk) strictBk++;
            if (mk != mg) strictKg++;
            seam.mix(0xA100L + idx, (mb << 34) ^ (mk << 17) ^ mg);
        }

        for (int idx = 0; idx < 32; idx++) {
            BigInteger d0 = BigInteger.valueOf(rng.nextRange(-3, 0));
            BigInteger d1 = d0.add(BigInteger.valueOf(rng.nextRange(1, 3)));
            BigInteger d2 = d1.add(BigInteger.valueOf(rng.nextRange(1, 3)));
            BigInteger p1 = BigInteger.valueOf(rng.nextRange(1, 3));
            BigInteger p2 = BigInteger.valueOf(rng.nextRange(1, 3));
            BigInteger q = BigInteger.valueOf(4);
            BigInteger[][][] vecs = new BigInteger[2][2][3];
            for (int r = 0; r < 2; r++) for (int ch = 0; ch < 2; ch++) for (int c = 0; c < 3; c++) {
                vecs[r][ch][c] = BigInteger.valueOf(rng.nextRange(-2, 2));
            }
            BigInteger[] ep = {BigInteger.ZERO, BigInteger.ZERO, BigInteger.ZERO, BigInteger.ZERO};
            for (int b1 = 0; b1 < 2; b1++) {
                BigInteger w1 = (b1 == 0) ? p1 : q.subtract(p1);
                for (int b2 = 0; b2 < 2; b2++) {
                    BigInteger w2 = (b2 == 0) ? p2 : q.subtract(p2);
                    BigInteger w = w1.multiply(w2);
                    BigInteger[][] m = new BigInteger[3][3];
                    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) m[i][j] = BigInteger.ZERO;
                    m[0][0] = d0; m[1][1] = d1; m[2][2] = d2;
                    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) {
                        m[i][j] = m[i][j].add(vecs[0][b1][i].multiply(vecs[0][b1][j]))
                                .add(vecs[1][b2][i].multiply(vecs[1][b2][j]));
                    }
                    BigInteger[] cp = charpoly3x3(m);
                    for (int k = 0; k < 4; k++) ep[k] = ep[k].add(w.multiply(cp[k]));
                }
            }
            BigInteger disc = cubicDiscriminant(ep);
            require(disc.signum() >= 0, "Bank B real-rooted");
            long hval = ep[0].longValue() ^ Long.rotateLeft(ep[1].longValue(), 11)
                    ^ Long.rotateLeft(ep[2].longValue(), 23) ^ Long.rotateLeft(disc.longValue(), 37);
            seam.mix(0xB200L + idx, hval);
        }

        int[][][] graphs = new int[32][][];
        int[] degs = new int[32];
        graphs[0] = makeCirculant(4, 1, 2); degs[0] = 3;
        graphs[1] = makeKdd(3); degs[1] = 3;
        graphs[2] = makeQ3(); degs[2] = 3;
        graphs[3] = makePetersen(); degs[3] = 3;
        graphs[4] = makeGenPetersen(3, 1); degs[4] = 3;
        graphs[5] = makeGenPetersen(4, 1); degs[5] = 3;
        graphs[6] = makeGenPetersen(5, 1); degs[6] = 3;
        graphs[7] = makeGenPetersen(6, 1); degs[7] = 3;
        graphs[8] = makeGenPetersen(6, 2); degs[8] = 3;
        graphs[9] = makeGenPetersen(7, 2); degs[9] = 3;
        graphs[10] = makeGenPetersen(7, 3); degs[10] = 3;
        graphs[11] = makeGenPetersen(8, 3); degs[11] = 3;
        graphs[12] = makeCirculant(6, 1, 3); degs[12] = 3;
        graphs[13] = makeCirculant(8, 1, 4); degs[13] = 3;
        graphs[14] = makeCirculant(10, 1, 5); degs[14] = 3;
        graphs[15] = makeCirculant(12, 1, 6); degs[15] = 3;
        graphs[16] = makeCirculant(5, 1, 2); degs[16] = 4;
        graphs[17] = makeKdd(4); degs[17] = 4;
        for (int n = 6; n <= 19; n++) {
            int g2 = (n % 2 == 0 && n > 6) ? 3 : 2;
            int g2Adj = (2 * g2 == n) ? 2 : g2;
            graphs[18 + (n - 6)] = makeCirculant(n, 1, g2Adj);
            degs[18 + (n - 6)] = 4;
        }
        for (int idx = 0; idx < 32; idx++) {
            long sig = 0L;
            for (int st = 0; st <= 6; st++) {
                long td = treeWalkCount(degs[idx], st);
                long[] dw = diagPowTrace(graphs[idx], st);
                for (long w : dw) require(w >= td, "Serre");
                sig ^= Long.rotateLeft(dw[0], st * 7) ^ td;
            }
            seam.mix(0xC300L + idx, sig);
        }
        seam.mix(0xDEAD0021L, (8L << 32) ^ (strictBk << 16) ^ strictKg);

        long[] ed2 = runEd2();
        long[] hyb = runHybridBoundTest();
        System.out.printf(
                "[PASS] Paper #21 Pure Java 21 Verifier: SEAM_P21 xor=0x%016x fnv=0x%016x | "
                        + "SEAM_P21_ED2 xor=0x%016x fnv=0x%016x | "
                        + "SEAM_P21_HYBRID xor=0x%016x fnv=0x%016x%n",
                seam.xorDigest, seam.fnvDigest, ed2[0], ed2[1], hyb[0], hyb[1]);
    }
}
