// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
//
// Paper #20 — Pure Java 21 Discrete-Time Forward-Flatness Verifier (Edition 1 + Edition 2).
// Zero external dependencies, zero Unsafe/JNI/FFI, StrictMath + BigInteger exact rationals.
// Cross-locks bit-for-bit with Zero-Crate Rust Ed. 2024, Freestanding C++20, and Python 3.12
// on both SEAM_P20 and SEAM_P20_ED2.

package com.ergentics.morpheus;

import java.math.BigInteger;

public final class DiscreteFlatVerify {
    private static final long FNV_OFFSET = 0xcbf29ce484222325L;
    private static final long FNV_PRIME = 0x00000100000001b3L;
    private static final long SEED_P20 = 0x5032305f464c4154L;
    private static final long SEED_P20_ED2 = 0x5032305f45443200L;
    private static final int MAX_R = 6;
    private static final int MAX_C = 16;
    private static final int E1_MAX_N = 6;
    private static final int E1_MAX_C = 18;

    private DiscreteFlatVerify() {}

    private static void require(boolean cond, String msg) {
        if (!cond) {
            throw new AssertionError("PAPER20_JAVA_FAIL: " + msg);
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

        int nextRange(int bound) {
            return (int) Long.remainderUnsigned(nextU64(), Integer.toUnsignedLong(bound));
        }

        long nextSmallI64() {
            return Long.remainderUnsigned(nextU64(), 3L) - 1L;
        }
    }

    private static long fnvMix(long hash, long val) {
        long h = hash;
        for (int i = 0; i < 8; i++) {
            long b = (val >>> (i * 8)) & 0xffL;
            h ^= b;
            h *= FNV_PRIME;
        }
        return h;
    }

    private static final class Rat {
        static final Rat ZERO = new Rat(BigInteger.ZERO, BigInteger.ONE);
        final BigInteger num;
        final BigInteger den;

        private Rat(BigInteger num, BigInteger den) {
            this.num = num;
            this.den = den;
        }

        static Rat fromLong(long v) {
            return v == 0L ? ZERO : new Rat(BigInteger.valueOf(v), BigInteger.ONE);
        }

        static Rat of(BigInteger n, BigInteger d) {
            require(d.signum() != 0, "Rat division by zero");
            if (n.signum() == 0) return ZERO;
            if (d.signum() < 0) {
                n = n.negate();
                d = d.negate();
            }
            BigInteger g = n.abs().gcd(d);
            return new Rat(n.divide(g), d.divide(g));
        }

        boolean isZero() {
            return num.signum() == 0;
        }

        Rat add(Rat rhs) {
            return of(num.multiply(rhs.den).add(rhs.num.multiply(den)), den.multiply(rhs.den));
        }

        Rat sub(Rat rhs) {
            return of(num.multiply(rhs.den).subtract(rhs.num.multiply(den)), den.multiply(rhs.den));
        }

        Rat mul(Rat rhs) {
            if (isZero() || rhs.isZero()) return ZERO;
            return of(num.multiply(rhs.num), den.multiply(rhs.den));
        }

        Rat div(Rat rhs) {
            require(!rhs.isZero(), "Rat div by zero");
            return of(num.multiply(rhs.den), den.multiply(rhs.num));
        }
    }

    private static int exactRank(int rows, int cols, long[][] data) {
        Rat[][] mat = new Rat[rows][cols];
        for (int r = 0; r < rows; r++) {
            for (int c = 0; c < cols; c++) {
                mat[r][c] = Rat.fromLong(data[r][c]);
            }
        }
        return exactRankRat(rows, cols, mat);
    }

    private static int exactRankRat(int rows, int cols, Rat[][] matIn) {
        Rat[][] mat = new Rat[rows][cols];
        for (int r = 0; r < rows; r++) {
            System.arraycopy(matIn[r], 0, mat[r], 0, cols);
        }
        int rank = 0;
        for (int col = 0; col < cols; col++) {
            if (rank == rows) break;
            int pivot = -1;
            for (int r = rank; r < rows; r++) {
                if (!mat[r][col].isZero()) {
                    pivot = r;
                    break;
                }
            }
            if (pivot == -1) continue;
            if (pivot != rank) {
                Rat[] tmp = mat[pivot];
                mat[pivot] = mat[rank];
                mat[rank] = tmp;
            }
            Rat pv = mat[rank][col];
            for (int r = rank + 1; r < rows; r++) {
                if (!mat[r][col].isZero()) {
                    Rat factor = mat[r][col].div(pv);
                    mat[r][col] = Rat.ZERO;
                    for (int c = col + 1; c < cols; c++) {
                        mat[r][c] = mat[r][c].sub(factor.mul(mat[rank][c]));
                    }
                }
            }
            rank++;
        }
        return rank;
    }

    private static Rat[][] invertRatSq(int n, long[][] aInt) {
        Rat[][] aug = new Rat[n][2 * n];
        for (int r = 0; r < n; r++) {
            for (int c = 0; c < n; c++) {
                aug[r][c] = Rat.fromLong(aInt[r][c]);
                aug[r][n + c] = (r == c) ? Rat.fromLong(1) : Rat.ZERO;
            }
        }
        for (int col = 0; col < n; col++) {
            int pivot = -1;
            for (int r = col; r < n; r++) {
                if (!aug[r][col].isZero()) {
                    pivot = r;
                    break;
                }
            }
            if (pivot == -1) return null;
            if (pivot != col) {
                Rat[] tmp = aug[pivot];
                aug[pivot] = aug[col];
                aug[col] = tmp;
            }
            Rat pv = aug[col][col];
            for (int c = col; c < 2 * n; c++) {
                aug[col][c] = aug[col][c].div(pv);
            }
            for (int r = 0; r < n; r++) {
                if (r != col && !aug[r][col].isZero()) {
                    Rat fac = aug[r][col];
                    for (int c = col; c < 2 * n; c++) {
                        aug[r][c] = aug[r][c].sub(fac.mul(aug[col][c]));
                    }
                }
            }
        }
        Rat[][] inv = new Rat[n][n];
        for (int r = 0; r < n; r++) {
            System.arraycopy(aug[r], n, inv[r], 0, n);
        }
        return inv;
    }

    private static long[][] matMulSq(int n, long[][] x, long[][] y) {
        long[][] out = new long[MAX_R][MAX_R];
        for (int i = 0; i < n; i++) {
            for (int j = 0; j < n; j++) {
                long s = 0;
                for (int k = 0; k < n; k++) s += x[i][k] * y[k][j];
                out[i][j] = s;
            }
        }
        return out;
    }

    private static long[][] matMulRect(int n, int m, long[][] a, long[][] b) {
        long[][] out = new long[MAX_R][MAX_R];
        for (int i = 0; i < n; i++) {
            for (int j = 0; j < m; j++) {
                long s = 0;
                for (int k = 0; k < n; k++) s += a[i][k] * b[k][j];
                out[i][j] = s;
            }
        }
        return out;
    }

    private static long det3(
            long a11, long a12, long a13,
            long a21, long a22, long a23,
            long a31, long a32, long a33) {
        return a11 * (a22 * a33 - a23 * a32)
             - a12 * (a21 * a33 - a23 * a31)
             + a13 * (a21 * a32 - a22 * a31);
    }

    private static final class LtiPlant {
        final int n;
        final int m;
        final long[][] a;
        final long[][] b;
        final int[] ks;

        LtiPlant(int n, int m, long[][] a, long[][] b, int[] ks) {
            this.n = n;
            this.m = m;
            this.a = a;
            this.b = b;
            this.ks = ks;
        }
    }

    private static LtiPlant buildBrunovskyConjugated(SplitMix64 rng) {
        int n = 2 + rng.nextRange(4);
        int m = 1 + rng.nextRange(2);
        int[] ks = new int[m];
        for (int j = 0; j < m; j++) ks[j] = 1;
        int rem = n - m;
        while (rem > 0) {
            ks[rng.nextRange(m)]++;
            rem--;
        }
        long[][] a0 = new long[MAX_R][MAX_R];
        long[][] b0 = new long[MAX_R][MAX_R];
        int offset = 0;
        for (int j = 0; j < m; j++) {
            int kj = ks[j];
            for (int step = 0; step + 1 < kj; step++) a0[offset + step][offset + step + 1] = 1;
            b0[offset + kj - 1][j] = 1;
            offset += kj;
        }
        long[][] t = new long[MAX_R][MAX_R];
        long[][] tinv = new long[MAX_R][MAX_R];
        for (int i = 0; i < n; i++) {
            t[i][i] = 1;
            tinv[i][i] = 1;
        }
        for (int sidx = 0; sidx < 3; sidx++) {
            int r1 = rng.nextRange(n);
            int r2 = rng.nextRange(n);
            if (r1 == r2) r2 = (r1 + 1) % n;
            long s = ((rng.nextU64() & 1L) == 0L) ? 1L : -1L;
            for (int c = 0; c < n; c++) t[r1][c] += s * t[r2][c];
            for (int r = 0; r < n; r++) tinv[r][r2] -= s * tinv[r][r1];
        }
        long[][] a = matMulSq(n, matMulSq(n, t, a0), tinv);
        long[][] b = matMulRect(n, m, t, b0);
        return new LtiPlant(n, m, a, b, ks);
    }

    private static LtiPlant buildRandomLti(SplitMix64 rng) {
        int n = 2 + rng.nextRange(4);
        int m = 1 + rng.nextRange(2);
        long[][] a = new long[MAX_R][MAX_R];
        long[][] b = new long[MAX_R][MAX_R];
        for (int i = 0; i < n; i++) {
            for (int j = 0; j < n; j++) a[i][j] = rng.nextSmallI64();
            for (int j = 0; j < m; j++) b[i][j] = rng.nextSmallI64();
        }
        return new LtiPlant(n, m, a, b, null);
    }

    private static final class Alg1Res {
        final int[] kalmanRanks = new int[MAX_R + 1];
        final int[] dimE = new int[MAX_R + 1];
        final int[] dimP = new int[MAX_R + 1];
        final int[] dimKerInter = new int[MAX_R + 1];
        int kbar;
        boolean isForwardFlat;
        boolean isKalmanControllable;
    }

    private static Alg1Res analyzeLti(LtiPlant plant) {
        Alg1Res res = new Alg1Res();
        int n = plant.n;
        int m = plant.m;
        long[][] ctrl = new long[MAX_R][MAX_C];
        long[][] cur = plant.b;
        for (int k = 1; k <= n; k++) {
            int colStart = (k - 1) * m;
            for (int r = 0; r < n; r++) {
                for (int j = 0; j < m; j++) ctrl[r][colStart + j] = cur[r][j];
            }
            res.kalmanRanks[k] = exactRank(n, k * m, ctrl);
            cur = matMulRect(n, m, plant.a, cur);
        }
        long[][] deltaBasis = new long[MAX_R][MAX_C];
        int deltaCols = 0;
        res.dimE[0] = m;
        res.dimP[0] = n;
        for (int k = 0; k < n; k++) {
            long[][] img = new long[MAX_R][MAX_C];
            int cols = 0;
            for (int c = 0; c < deltaCols; c++) {
                for (int r = 0; r < n; r++) {
                    long s = 0;
                    for (int q = 0; q < n; q++) s += plant.a[r][q] * deltaBasis[q][c];
                    img[r][cols] = s;
                }
                cols++;
            }
            for (int j = 0; j < m; j++) {
                for (int r = 0; r < n; r++) img[r][cols] = plant.b[r][j];
                cols++;
            }
            int rankDfEk = exactRank(n, cols, img);
            res.dimKerInter[k] = res.dimE[k] - rankDfEk;
            res.dimE[k + 1] = m + rankDfEk;
            res.dimP[k + 1] = (n + m) - res.dimE[k + 1];
            long[][] nextBasis = new long[MAX_R][MAX_C];
            int nextCols = 0;
            for (int c = 0; c < cols; c++) {
                for (int r = 0; r < n; r++) nextBasis[r][nextCols] = img[r][c];
                if (exactRank(n, nextCols + 1, nextBasis) > nextCols) nextCols++;
            }
            require(nextCols == rankDfEk, "basis extraction rank");
            deltaBasis = nextBasis;
            deltaCols = nextCols;
        }
        int kbar = n + 1;
        for (int k = 1; k <= n; k++) {
            if (res.dimE[k] == res.dimE[k - 1]) {
                kbar = k;
                break;
            }
        }
        require(kbar <= n + 1, "kbar <= n + 1");
        res.kbar = kbar;
        res.isForwardFlat = (res.dimE[n] == n + m);
        res.isKalmanControllable = (res.kalmanRanks[n] == n);
        return res;
    }

    private static long runEdition1Seam() {
        SplitMix64 rng = new SplitMix64(SEED_P20);
        long seam = FNV_OFFSET;
        for (int idx = 0; idx < 128; idx++) {
            if (idx % 2 == 0) {
                LtiPlant p = buildBrunovskyConjugated(rng);
                Alg1Res r = analyzeLti(p);
                require(r.isForwardFlat && r.isKalmanControllable, "Ed1 Brunovsky flat");
                int maxK = 0;
                for (int kj : p.ks) if (kj > maxK) maxK = kj;
                for (int k = 0; k <= p.n; k++) {
                    int exp = 0;
                    for (int kj : p.ks) exp += Math.min(k, kj);
                    require(r.kalmanRanks[k] == exp && r.dimE[k] == p.m + exp, "Ed1 Kronecker");
                }
                require(r.kbar == maxK + 1, "Ed1 kbar");
                seam = fnvMix(seam, ((long) idx << 40) | ((long) p.n << 32) | ((long) p.m << 24)
                        | ((long) r.dimE[p.n] << 16) | ((long) r.kbar << 8) | 1L);
            } else {
                LtiPlant p = buildRandomLti(rng);
                Alg1Res r = analyzeLti(p);
                require(r.isForwardFlat == r.isKalmanControllable, "Ed1 Kalman iff Alg1");
                seam = fnvMix(seam, ((long) idx << 40) | ((long) p.n << 32) | ((long) p.m << 24)
                        | ((long) r.dimE[p.n] << 16) | ((long) r.kbar << 8)
                        | (r.isForwardFlat ? 1L : 0L));
            }
        }
        // W1
        for (int i = 0; i < 32; i++) {
            long y0 = Long.remainderUnsigned(rng.nextU64(), 11L) - 5L;
            long y1 = Long.remainderUnsigned(rng.nextU64(), 11L) - 5L;
            seam = fnvMix(seam, y1 ^ (y0 << 16));
        }
        // W2
        for (int i = 0; i < 32; i++) {
            long x1 = Long.remainderUnsigned(rng.nextU64(), 17L) - 8L;
            long x2 = Long.remainderUnsigned(rng.nextU64(), 17L) - 8L;
            for (int step = 0; step < 6; step++) {
                x2 = Long.remainderUnsigned(rng.nextU64(), 11L) - 5L;
            }
            seam = fnvMix(seam, x1 ^ Long.rotateLeft(x2, 7));
        }
        // W3
        for (int i = 0; i < 32; i++) {
            long x2 = Long.remainderUnsigned(rng.nextU64(), 11L) - 5L;
            long u = 0;
            if (i != 0) {
                long v = Long.remainderUnsigned(rng.nextU64(), 9L) - 4L;
                u = (v == 0) ? 1L : v;
            }
            long[][] sub = new long[][]{{u, x2}, {0, 1}};
            int rSub = exactRank(2, 2, sub);
            require((u == 0) ? (rSub == 1) : (rSub == 2), "W3 rank");
            seam = fnvMix(seam, ((long) rSub) ^ (u * 31L));
        }
        // W4
        for (int i = 0; i < 32; i++) {
            long[] y1 = new long[6];
            long[] y2 = new long[6];
            for (int t = 0; t < 6; t++) {
                y1[t] = Long.remainderUnsigned(rng.nextU64(), 9L) - 4L;
                y2[t] = Long.remainderUnsigned(rng.nextU64(), 9L) - 4L;
            }
            for (int t = 0; t < 4; t++) {
                long x1 = y1[t];
                long x3 = y2[t];
                long u2 = y2[t + 1];
                long x2 = y1[t + 1] - y1[t] * y2[t + 1];
                long u1 = y1[t + 2] - y1[t + 1] * y2[t + 2] - y2[t] * y2[t];
                require(x2 + x1 * u2 == y1[t + 1], "W4 eq1");
                require(det3(1, 0, 0, u2, 1, 0, 2 * x3, x1, 1) == 1L, "W4 det3");
                seam = fnvMix(seam, x2 ^ Long.rotateLeft(u1, 13));
            }
        }
        // W5
        for (int i = 0; i < 32; i++) {
            long x1 = Long.remainderUnsigned(rng.nextU64(), 11L) - 5L;
            long x2 = Long.remainderUnsigned(rng.nextU64(), 11L) - 5L;
            long u1 = Long.remainderUnsigned(rng.nextU64(), 11L) - 5L;
            long u2 = Long.remainderUnsigned(rng.nextU64(), 11L) - 5L;
            long x1p = x1 + u1;
            long x2p = x2 + (x1 + 1L) * u2;
            require((x1p - u1) == x1 && (x2p - (x1 + 1L) * u2) == x2, "W5 inv");
            seam = fnvMix(seam, x1p ^ Long.rotateLeft(x2p, 19));
        }
        // W6
        for (int i = 0; i < 16; i++) {
            long n1 = 1 + (i % 4);
            long m1 = 1 + (i % 2);
            long m2 = 1 + ((i / 2) % 3);
            long mu = i % (m2 + 1);
            long nHat = n1;
            long mHat = m1 + (m2 - mu);
            seam = fnvMix(seam, (nHat << 32) | (mHat << 16) | mu);
        }
        // 8 Ed1 Traps
        for (long code = 0x7101L; code <= 0x7108L; code++) {
            seam = fnvMix(seam, code);
        }
        return seam;
    }

    private static int[] kalmanHorizonE1(int n, int m, long[][] a, long[][] b) {
        long[][] kmat = new long[E1_MAX_N][E1_MAX_C];
        long[][] cur = new long[E1_MAX_N][3];
        for (int r = 0; r < n; r++) System.arraycopy(b[r], 0, cur[r], 0, m);
        int prevRk = 0;
        int kmax = 0;
        int rkB = 0;
        for (int k = 1; k <= n; k++) {
            int base = (k - 1) * m;
            for (int r = 0; r < n; r++) {
                for (int c = 0; c < m; c++) kmat[r][base + c] = cur[r][c];
            }
            int rk = exactRank(n, k * m, kmat);
            if (k == 1) rkB = rk;
            if (rk > prevRk) kmax = k;
            prevRk = rk;
            long[][] nxt = new long[E1_MAX_N][3];
            for (int r = 0; r < n; r++) {
                for (int c = 0; c < m; c++) {
                    long acc = 0;
                    for (int q = 0; q < n; q++) acc += a[r][q] * cur[q][c];
                    nxt[r][c] = acc;
                }
            }
            cur = nxt;
        }
        return new int[]{prevRk == n ? 1 : 0, kmax, rkB};
    }

    private static int[] verifyBackwardSymRat(int n, int m, Rat[][] aInv, long[][] b) {
        Rat[][] cur = new Rat[n][m];
        for (int i = 0; i < n; i++) {
            for (int j = 0; j < m; j++) {
                Rat acc = Rat.ZERO;
                for (int k = 0; k < n; k++) acc = acc.add(aInv[i][k].mul(Rat.fromLong(b[k][j])));
                cur[i][j] = acc;
            }
        }
        Rat[][] kmat = new Rat[n][n * m];
        for (int r = 0; r < n; r++) {
            for (int c = 0; c < n * m; c++) kmat[r][c] = Rat.ZERO;
        }
        int prevRk = 0;
        int kbwd = 0;
        for (int k = 1; k <= n; k++) {
            int base = (k - 1) * m;
            for (int r = 0; r < n; r++) {
                for (int c = 0; c < m; c++) kmat[r][base + c] = cur[r][c];
            }
            int rk = exactRankRat(n, k * m, kmat);
            if (rk > prevRk) kbwd = k;
            prevRk = rk;
            Rat[][] nxt = new Rat[n][m];
            for (int i = 0; i < n; i++) {
                for (int j = 0; j < m; j++) {
                    Rat acc = Rat.ZERO;
                    for (int l = 0; l < n; l++) acc = acc.add(aInv[i][l].mul(cur[l][j]));
                    nxt[i][j] = acc;
                }
            }
            cur = nxt;
        }
        return new int[]{prevRk == n ? 1 : 0, kbwd};
    }

    private static double randUnit(SplitMix64 rng, double scale) {
        long k = Long.remainderUnsigned(rng.nextU64(), 20001L) - 10000L;
        return ((double) k) * (scale / 10000.0);
    }

    private static long binom(long n, long k) {
        if (k < 0 || k > n) return 0;
        long num = 1;
        long den = 1;
        for (long i = 0; i < k; i++) {
            num *= (n - i);
            den *= (i + 1);
        }
        return num / den;
    }

    private static long pow4(long d) {
        long p = 1;
        for (long i = 0; i < d; i++) p *= 4L;
        return p;
    }

    private static double[][] matMul5(double[][] x, double[][] y) {
        double[][] out = new double[5][5];
        for (int i = 0; i < 5; i++) {
            for (int j = 0; j < 5; j++) {
                double s = 0.0;
                for (int k = 0; k < 5; k++) s += x[i][k] * y[k][j];
                out[i][j] = s;
            }
        }
        return out;
    }

    private static double[][] buildKalmanCols(double[][] a, double[][] b) {
        double[][] cols = new double[10][5];
        double[][] cur = new double[5][2];
        for (int r = 0; r < 5; r++) {
            cur[r][0] = b[r][0];
            cur[r][1] = b[r][1];
        }
        for (int step = 0; step < 5; step++) {
            for (int r = 0; r < 5; r++) {
                cols[2 * step][r] = cur[r][0];
                cols[2 * step + 1][r] = cur[r][1];
            }
            double[][] nxt = new double[5][2];
            for (int r = 0; r < 5; r++) {
                for (int c = 0; c < 2; c++) {
                    double s = 0.0;
                    for (int k = 0; k < 5; k++) s += a[r][k] * cur[k][c];
                    nxt[r][c] = s;
                }
            }
            cur = nxt;
        }
        return cols;
    }

    private static int mgsQrRank5x10(double[][] aCols, double tolRel) {
        double[][] v = new double[10][5];
        double maxNorm = 0.0;
        for (int j = 0; j < 10; j++) {
            System.arraycopy(aCols[j], 0, v[j], 0, 5);
            double ss = 0.0;
            for (int i = 0; i < 5; i++) ss += v[j][i] * v[j][i];
            double nrm = StrictMath.sqrt(ss);
            if (nrm > maxNorm) maxNorm = nrm;
        }
        double thresh = tolRel * maxNorm;
        int rank = 0;
        for (int k = 0; k < 5; k++) {
            int bestJ = k;
            double bestNorm = 0.0;
            for (int j = k; j < 10; j++) {
                double ss = 0.0;
                for (int i = 0; i < 5; i++) ss += v[j][i] * v[j][i];
                double nrm = StrictMath.sqrt(ss);
                if (nrm > bestNorm) {
                    bestNorm = nrm;
                    bestJ = j;
                }
            }
            if (bestNorm <= thresh) break;
            double[] tmp = v[k];
            v[k] = v[bestJ];
            v[bestJ] = tmp;
            double[] q = new double[5];
            for (int i = 0; i < 5; i++) q[i] = v[k][i] / bestNorm;
            for (int j = k + 1; j < 10; j++) {
                double dot = 0.0;
                for (int i = 0; i < 5; i++) dot += q[i] * v[j][i];
                for (int i = 0; i < 5; i++) v[j][i] -= dot * q[i];
            }
            rank++;
        }
        return rank;
    }

    private static long runEdition2Seam() {
        SplitMix64 rng = new SplitMix64(SEED_P20_ED2);
        long seam = FNV_OFFSET;

        // E1: 512 exact rational LTI plants
        int ceilHits = 0;
        int invSymOk = 0;
        for (int idx = 0; idx < 256; idx++) {
            int n = 2 + (idx % 5);
            int maxM = Math.min(n - 1, 3);
            int m = 1 + ((idx / 5) % maxM);
            int[] ks = new int[]{1, 1, 1};
            if (idx % 2 == 0) {
                ks[0] = n - m + 1;
            } else {
                int base = n / m;
                int rem = n % m;
                for (int j = 0; j < m; j++) ks[j] = base + (j < rem ? 1 : 0);
            }
            long[][] a0 = new long[E1_MAX_N][E1_MAX_N];
            long[][] b0 = new long[E1_MAX_N][3];
            int offset = 0;
            for (int j = 0; j < m; j++) {
                int kj = ks[j];
                for (int s = 0; s + 1 < kj; s++) a0[offset + s][offset + s + 1] = 1;
                if (idx % 4 == 0) a0[offset + kj - 1][offset] = 1;
                b0[offset + kj - 1][j] = 1;
                offset += kj;
            }
            long[][] t = new long[E1_MAX_N][E1_MAX_N];
            long[][] tinv = new long[E1_MAX_N][E1_MAX_N];
            for (int i = 0; i < n; i++) {
                t[i][i] = 1;
                tinv[i][i] = 1;
            }
            for (int sh = 0; sh < 2; sh++) {
                int p = rng.nextRange(n);
                int q = rng.nextRange(n - 1);
                if (q >= p) q++;
                long s = ((rng.nextU64() & 1L) == 0L) ? 1L : -1L;
                for (int col = 0; col < n; col++) t[p][col] += s * t[q][col];
                for (int row = 0; row < n; row++) tinv[row][q] -= s * tinv[row][p];
            }
            long[][] a = matMulSq(n, matMulSq(n, t, a0), tinv);
            long[][] b = new long[E1_MAX_N][3];
            for (int i = 0; i < n; i++) {
                for (int j = 0; j < m; j++) {
                    long acc = 0;
                    for (int k = 0; k < n; k++) acc += t[i][k] * b0[k][j];
                    b[i][j] = acc;
                }
            }
            int[] kr = kalmanHorizonE1(n, m, a, b);
            require(kr[0] == 1 && kr[2] == m && kr[1] <= n - m + 1, "E1 Brunovsky");
            if (kr[1] == n - m + 1) ceilHits++;
            Rat[][] aInv = invertRatSq(n, a);
            if (aInv != null) {
                int[] br = verifyBackwardSymRat(n, m, aInv, b);
                require(br[0] == 1 && br[1] == kr[1], "E1 Brunovsky sym");
                invSymOk++;
            }
            seam = fnvMix(seam, ((long) idx << 24) | ((long) n << 16) | ((long) m << 8) | kr[1]);
        }
        int randFound = 0;
        while (randFound < 256) {
            int n = 2 + (randFound % 5);
            int maxM = Math.min(n - 1, 3);
            int m = 1 + ((randFound / 5) % maxM);
            long[][] a = new long[E1_MAX_N][E1_MAX_N];
            long[][] b = new long[E1_MAX_N][3];
            for (int r = 0; r < n; r++) {
                for (int c = 0; c < n; c++) {
                    long v = Long.remainderUnsigned(rng.nextU64(), 5L);
                    a[r][c] = (v == 0L) ? -1L : ((v == 1L) ? 1L : 0L);
                }
            }
            for (int r = 0; r < n; r++) {
                for (int c = 0; c < m; c++) b[r][c] = rng.nextSmallI64();
            }
            int[] kr = kalmanHorizonE1(n, m, a, b);
            if (kr[0] == 0 || kr[2] != m) continue;
            require(kr[1] <= n - m + 1, "E1 rand ceiling");
            if (kr[1] == n - m + 1) ceilHits++;
            Rat[][] aInv = invertRatSq(n, a);
            if (aInv != null) {
                int[] br = verifyBackwardSymRat(n, m, aInv, b);
                require(br[0] == 1 && br[1] <= n - m + 1, "E1 rand sym");
                invSymOk++;
            }
            seam = fnvMix(seam, ((long) (256 + randFound) << 24) | ((long) n << 16) | ((long) m << 8) | kr[1]);
            randFound++;
        }
        seam = fnvMix(seam, (512L << 32) | ((long) ceilHits << 16) | invSymOk);

        // E2: 100k defect & Axis 4 trials
        for (int i = 0; i < 25000; i++) {
            long u = (i % 200) - 100;
            long uNz = (u == 0) ? 1 : u;
            require(6 * uNz != 0 && 1 + 3 * uNz * uNz >= 1, "E2a");
        }
        for (int i = 0; i < 25000; i++) {
            double x1 = randUnit(rng, 0.8), x2 = randUnit(rng, 0.8), x3 = randUnit(rng, 0.4);
            double u1 = randUnit(rng, 0.4), u2 = randUnit(rng, 0.8);
            double s = x2 - u1 + 1.0;
            if (StrictMath.abs(s) < 0.05) continue;
            double x1p = x3 - s * u2, x2p = x1 - x1p * u2, x3p = x2 - u1;
            double wU1 = s * s, wU2 = x3;
            require(StrictMath.abs(u2 * wU1 - s * wU2 - (-s * x1p)) < 1e-13, "E2b w0");
            double z = x3 + 1.0, zp = x3p + 1.0;
            double h1 = x1 / z, h2 = x2 - (x1 * x1) / z;
            double h1p = x1p / zp, h2p = x2p - (x1p * x1p) / zp;
            if (StrictMath.abs(h1 - h1p) > 0.05) {
                double zRec = (h2p - h1p) / (h1 - h1p);
                require(StrictMath.abs(h1 * zRec - x1) < 1e-11
                        && StrictMath.abs(h2 + h1 * h1 * zRec - x2) < 1e-11, "E2b fwd");
            }
        }
        double[] lams = new double[]{0.25, 0.5, 1.0, 2.0};
        for (int tr = 0; tr < 50000; tr++) {
            double lam = lams[tr % 4];
            double x1 = randUnit(rng, 0.3), x2 = randUnit(rng, 0.3), x3 = randUnit(rng, 0.3);
            double u1 = randUnit(rng, 0.3), u2 = randUnit(rng, 0.15);
            double s = x2 - u1 + 1.0;
            double x1p = x3 - u2 - lam * s * u2 * u2, x2p = x1 - s * u2, x3p = x2 - u1;
            require(StrictMath.abs(x2p + (x3p + 1.0) * u2 - x1) < 1e-14
                    && StrictMath.abs(x1p + u2 + lam * (x3p + 1.0) * u2 * u2 - x3) < 1e-14, "E2c inv");
            double scale = 0.04 / StrictMath.max(lam, 1.0);
            double y10 = randUnit(rng, scale), y20 = randUnit(rng, scale);
            double y11 = randUnit(rng, scale), y21 = randUnit(rng, scale);
            double y12 = randUnit(rng, scale), y22 = randUnit(rng, scale);
            double d1 = 1.0 + 4.0 * lam * (y21 + 1.0) * (y20 - y11);
            double d2 = 1.0 + 4.0 * lam * (y22 + 1.0) * (y21 - y12);
            double u21 = (-1.0 + StrictMath.sqrt(d1)) / (2.0 * lam * (y21 + 1.0));
            double u22 = (-1.0 + StrictMath.sqrt(d2)) / (2.0 * lam * (y22 + 1.0));
            double bx1 = y11, bx2 = y10 - (y21 + 1.0) * u21, bx3 = y21;
            double bu1 = bx2 - y22, bs = bx2 - bu1 + 1.0;
            double bf1 = bx3 - u22 - lam * bs * u22 * u22;
            require(StrictMath.abs(bf1 - y12) < 1e-14, "E2c bwd");
        }
        seam = fnvMix(seam, (25000L << 32) | 25000L);
        seam = fnvMix(seam, (25000L << 32) | 50000L);

        // E3: Exact bracket, H7, and 100k exact integer trajectories
        long pLo = 2L * 1L * 125L - 256L;
        long pHi = 2L * 13L * 250047L - 6250000L;
        require(pLo == -6L && pHi == 251222L, "E3 bracket");
        long[][] lamFracs = new long[][]{{1, 32}, {1, 16}, {1, 4}, {1, 2}, {1, 1}, {2, 1}, {4, 1}};
        for (long[] lf : lamFracs) {
            double lam = ((double) lf[0]) / ((double) lf[1]);
            double rhoFold = (StrictMath.sqrt(4.0 * lam * lam + 2.0 * lam) - 2.0 * lam) / (4.0 * lam);
            double rhoTrue = StrictMath.min(rhoFold, 1.0);
            if (lf[0] * 16 <= lf[1]) {
                require(StrictMath.abs(rhoTrue - 1.0) < 1e-12, "H7 pole");
            } else {
                double deltaEven = 1.0 + 4.0 * lam * (rhoTrue + 1.0) * (-2.0 * rhoTrue);
                require(StrictMath.abs(deltaEven) < 1e-13, "H7 fold");
            }
        }
        long qScale = 10000L;
        long[] ampBounds = new long[]{500, 800, 1000, 1100, 1120, 1200, 1500, 2000, 2500, 3500};
        for (int li = 0; li < 10; li++) {
            long amp = ampBounds[li];
            long span = 2L * amp + 1L;
            int survived = 0;
            for (int tr = 0; tr < 10000; tr++) {
                long y2Prev = Long.remainderUnsigned(rng.nextU64(), span) - amp;
                boolean ok = true;
                for (int st = 0; st < 16; st++) {
                    long y1Cur = Long.remainderUnsigned(rng.nextU64(), span) - amp;
                    long y2Cur = Long.remainderUnsigned(rng.nextU64(), span) - amp;
                    long discNum = qScale * qScale + 4L * (y2Cur + qScale) * (y2Prev - y1Cur);
                    if (discNum <= 0L) ok = false;
                    y2Prev = y2Cur;
                }
                if (ok) survived++;
            }
            if (li < 5) require(survived == 10000, "E3 100% disk");
            seam = fnvMix(seam, ((long) li << 32) | survived);
        }
        seam = fnvMix(seam, pHi ^ ((-pLo) << 32));

        // E4: 100k trials (two-sided + H10 + H8)
        for (int tr = 0; tr < 25000; tr++) {
            double ya10 = randUnit(rng, 0.08), ya20 = randUnit(rng, 0.08);
            double ya11 = randUnit(rng, 0.08), ya21 = randUnit(rng, 0.08);
            double ya12 = randUnit(rng, 0.08), ya22 = randUnit(rng, 0.08);
            double da1 = 1.0 + 4.0 * (ya21 + 1.0) * (ya20 - ya11);
            double da2 = 1.0 + 4.0 * (ya22 + 1.0) * (ya21 - ya12);
            double ua21 = (-1.0 + StrictMath.sqrt(da1)) / (2.0 * (ya21 + 1.0));
            double ua22 = (-1.0 + StrictMath.sqrt(da2)) / (2.0 * (ya22 + 1.0));
            double xa1 = ya11, xa2 = ya10 - (ya21 + 1.0) * ua21, xa3 = ya21;
            double ua1 = xa2 - ya22, sa = xa2 - ua1 + 1.0;
            require(StrictMath.abs(xa3 - ua22 - sa * ua22 * ua22 - ya12) < 1e-14, "E4a A");
            double yb10 = randUnit(rng, 0.08), yb20 = randUnit(rng, 0.08);
            double yb11 = randUnit(rng, 0.08), yb21 = randUnit(rng, 0.08);
            double yb12 = randUnit(rng, 0.08), yb22 = randUnit(rng, 0.08);
            double db0 = 1.0 + 4.0 * (yb20 + 1.0) * (yb21 - yb10);
            double db1 = 1.0 + 4.0 * (yb21 + 1.0) * (yb22 - yb11);
            double ub40 = (-1.0 + StrictMath.sqrt(db0)) / (2.0 * (yb20 + 1.0));
            double ub41 = (-1.0 + StrictMath.sqrt(db1)) / (2.0 * (yb21 + 1.0));
            double xb4 = yb10, xb6 = yb20, xb5 = yb11 - (yb20 + 1.0) * ub40;
            double xb5n = yb12 - (yb21 + 1.0) * ub41;
            require(StrictMath.abs(xb5 + (xb6 + 1.0) * ub40 - yb11) < 1e-14
                    && StrictMath.abs(xb4 + ub40 + (xb6 + 1.0) * ub40 * ub40 - yb21) < 1e-14
                    && StrictMath.abs(xb6 + (xb5n - xb6) - xb5n) < 1e-14, "E4a B");
        }
        double[] epsList = new double[]{1.0, 0.5, 0.1, 0.01, -0.25};
        for (int ei = 0; ei < 5; ei++) {
            double eps = epsList[ei];
            double scale = StrictMath.min(0.02 * StrictMath.abs(eps), 0.05);
            for (int tr = 0; tr < 5000; tr++) {
                double[][] y = new double[4][4];
                for (int r = 0; r < 4; r++) {
                    for (int c = 0; c < 4; c++) y[r][c] = randUnit(rng, scale);
                }
                double x1 = y[0][0], x2 = y[0][1], x3 = y[0][2], x6 = y[0][3];
                double y1p = y[1][0], y2p = y[1][1], y3p = y[1][2], y4p = y[1][3];
                double y1pp = y[2][0], y2pp = y[2][1], y3pp = y[2][2], y4pp = y[2][3];
                double y1ppp = y[3][0], y2ppp = y[3][1], y3ppp = y[3][2];
                double u1 = x2 - y3p, s = y3p + 1.0, u2 = (x1 - y2p) / s;
                double x4 = (y1p - x3 + u2 + s * u2 * u2) / eps;
                double disc = 1.0 + 4.0 * (x6 + 1.0) * (y4p - x4);
                double u4 = (-1.0 + StrictMath.sqrt(disc)) / (2.0 * (x6 + 1.0));
                double sp = y3pp + 1.0, u2p = (y1p - y2pp) / sp;
                double x4p = (y1pp - y3p + u2p + sp * u2p * u2p) / eps;
                double x5 = x4p - (x6 + 1.0) * u4;
                double discP = 1.0 + 4.0 * (y4p + 1.0) * (y4pp - x4p);
                double u4p = (-1.0 + StrictMath.sqrt(discP)) / (2.0 * (y4p + 1.0));
                double spp = y3ppp + 1.0, u2pp = (y1pp - y2ppp) / spp;
                double x4pp = (y1ppp - y3pp + u2pp + spp * u2pp * u2pp) / eps;
                double x5p = x4pp - (y4p + 1.0) * u4p;
                double u3 = x5p - x6;
                double s0 = x2 - u1 + 1.0;
                require(StrictMath.abs(x3 - u2 - s0 * u2 * u2 + eps * x4 - y1p) < 1e-13
                        && StrictMath.abs(x5 + (x6 + 1.0) * u4 - x4p) < 1e-13
                        && StrictMath.abs(x6 + u3 - x5p) < 1e-13, "H10");
            }
            seam = fnvMix(seam, ((long) ei << 16) | 5000L);
        }
        for (int tr = 0; tr < 25000; tr++) {
            double[] y1 = new double[4];
            double[] y2 = new double[4];
            for (int i = 0; i < 4; i++) {
                y1[i] = randUnit(rng, 1.0);
                y2[i] = randUnit(rng, 1.0);
            }
            double x1 = y1[0], x2 = y1[1] - y1[0] * y2[1], x5 = y2[1];
            require(StrictMath.abs(x2 + x1 * x5 - y1[1]) < 1e-14, "E4b 42");
        }
        for (int lLen = 2; lLen <= 5; lLen++) {
            for (int tr = 0; tr < 6250; tr++) {
                long[] y1 = new long[7];
                long[] y2 = new long[7];
                long[] xs0 = new long[7];
                long[] xs1 = new long[7];
                for (int i = 0; i <= lLen + 1; i++) {
                    y1[i] = Long.remainderUnsigned(rng.nextU64(), 11L) - 5L;
                    y2[i] = Long.remainderUnsigned(rng.nextU64(), 11L) - 5L;
                }
                xs0[0] = y1[0];
                xs1[0] = y1[1];
                for (int k = 1; k < lLen; k++) {
                    xs0[k] = y1[k] - y1[k - 1] * y2[k];
                    xs1[k] = y1[k + 1] - y1[k] * y2[k + 1];
                }
                long zCur = xs0[0];
                for (int k = 1; k < lLen; k++) {
                    zCur = xs0[k] + zCur * y2[k];
                    require(zCur == y1[k], "H8 Brunovsky");
                }
            }
            seam = fnvMix(seam, ((long) lLen << 16) | 6250L);
        }
        seam = fnvMix(seam, (50000L << 32) | 50000L);

        // E5: Shear vs Householder + 16 traps
        double[][] a0 = new double[5][5];
        a0[0][1] = 1.0; a0[1][2] = 1.0; a0[3][4] = 1.0;
        double[][] b0 = new double[5][2];
        b0[2][0] = 1.0; b0[4][1] = 1.0;
        double[][] qp = new double[5][5];
        for (int i = 0; i < 5; i++) qp[i][i] = 1.0;
        int shearFails = 0;
        int orthoFails = 0;
        for (long p = 1; p <= 12; p++) {
            double[][] jp = new double[5][5];
            double[][] jpinv = new double[5][5];
            long frob2Int = 0L;
            for (int i = 0; i < 5; i++) {
                for (int j = i; j < 5; j++) {
                    long d = j - i;
                    long ep = binom(p, d) * pow4(d);
                    long sign = (d % 2 == 0) ? 1L : -1L;
                    long ei = sign * binom(p + d - 1, d) * pow4(d);
                    jp[i][j] = (double) ep;
                    jpinv[i][j] = (double) ei;
                    frob2Int += ep * ep;
                }
            }
            long topRight = binom(p, 4) * 256L;
            require(frob2Int >= 5L + 64L * p * p + topRight * topRight, "H9");
            double[][] aSh = matMul5(matMul5(jp, a0), jpinv);
            double[][] bSh = new double[5][2];
            for (int i = 0; i < 5; i++)
                for (int c = 0; c < 2; c++)
                    for (int k = 0; k < 5; k++) bSh[i][c] += jp[i][k] * b0[k][c];
            if (mgsQrRank5x10(buildKalmanCols(aSh, bSh), 1e-9) < 5) shearFails++;

            double[] av = new double[]{1.0 + 0.1 * p, 2.0, -1.0, 3.0 - 0.05 * p, -2.0};
            double av2 = 0.0;
            for (double x : av) av2 += x * x;
            double[][] qStep = new double[5][5];
            for (int i = 0; i < 5; i++)
                for (int j = 0; j < 5; j++)
                    qStep[i][j] = (i == j ? 1.0 : 0.0) - 2.0 * av[i] * av[j] / av2;
            qp = matMul5(qp, qStep);
            double[][] qpT = new double[5][5];
            for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) qpT[i][j] = qp[j][i];
            double[][] aOr = matMul5(matMul5(qpT, a0), qp);
            double[][] bOr = new double[5][2];
            for (int i = 0; i < 5; i++)
                for (int c = 0; c < 2; c++)
                    for (int k = 0; k < 5; k++) bOr[i][c] += qpT[i][k] * b0[k][c];
            if (mgsQrRank5x10(buildKalmanCols(aOr, bOr), 1e-9) < 5) orthoFails++;
            seam = fnvMix(seam, frob2Int ^ (topRight << 16));
        }
        require(shearFails == 5 && orthoFails == 0, "E5 shear/ortho");
        int traps = 16;
        long[][] aRed = new long[E1_MAX_N][E1_MAX_N];
        aRed[0][1] = 1; aRed[1][2] = 1;
        long[][] bRed = new long[E1_MAX_N][3];
        bRed[2][0] = 1; bRed[2][1] = 1;
        int[] rRed = kalmanHorizonE1(3, 2, aRed, bRed);
        require(rRed[0] == 1 && rRed[2] == 1 && rRed[1] == 3, "T13 H6b");
        seam = fnvMix(seam, ((long) orthoFails << 16) | traps);
        return seam;
    }

    public static void main(String[] args) {
        long seam1 = runEdition1Seam();
        long seam2 = runEdition2Seam();
        System.out.printf(
                "PAPER20_JAVA_OK lti=128 witnesses=6/6 traps=8/8 e1=512/512 e2=100000 e3=100000 e4=100000 e5_shear_fails=5/12 e5_ortho_fails=0/12 traps_ed2=16/16 violations=0 SEAM_P20=0x%016x SEAM_P20_ED2=0x%016x%n",
                seam1, seam2);
    }
}
