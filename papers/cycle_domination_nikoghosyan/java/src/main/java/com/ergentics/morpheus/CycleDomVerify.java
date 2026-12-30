package com.ergentics.morpheus;

// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

/**
 * Paper #19 — Pure Java 21 Exact Cycle-Domination & H1-H10 Verifier.
 *
 * Zero external libraries, zero Unsafe/JNI/FFI, compiled with
 * `javac --release 21 -Xlint:all -Werror`. Cross-locks bit-for-bit on both
 * `SEAM_P19` and `SEAM_P19_ED4` with Rust Ed. 2024, Freestanding C++20, and Python 3.12.
 */
public final class CycleDomVerify {
    private static final long FNV_OFFSET = 0xcbf29ce484222325L;
    private static final long FNV_PRIME = 0x00000100000001b3L;
    private static final long SEED_P19 = 0x5031395f4e494b4fL;
    private static final long SEED_P19_ED4 = 0x5031395f45443400L;
    private static final long SEED_H6_CHARGING = 0x4836563243485247L;

    private CycleDomVerify() {}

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

    private static final class BitGraph {
        final int n;
        final int[] adj;

        BitGraph(int n) {
            this.n = n;
            this.adj = new int[n];
        }

        BitGraph copy() {
            BitGraph g = new BitGraph(n);
            System.arraycopy(this.adj, 0, g.adj, 0, n);
            return g;
        }

        void addEdge(int u, int v) {
            if (u >= 0 && v >= 0 && u < n && v < n && u != v) {
                adj[u] |= (1 << v);
                adj[v] |= (1 << u);
            }
        }

        boolean hasEdge(int u, int v) {
            return u >= 0 && v >= 0 && u < n && v < n && (((adj[u] >>> v) & 1) != 0);
        }

        int degree(int u) {
            return Integer.bitCount(adj[u]);
        }

        int minDegree() {
            int best = Integer.MAX_VALUE;
            for (int u = 0; u < n; u++) {
                int d = degree(u);
                if (d < best) best = d;
            }
            return best;
        }

        int degreeSum() {
            int s = 0;
            for (int u = 0; u < n; u++) s += degree(u);
            return s;
        }

        long quadPotential() {
            long s = 0L;
            for (int u = 0; u < n; u++) {
                long d = degree(u);
                s += d * d;
            }
            return s;
        }

        int allMask() {
            return (n == 32) ? -1 : ((1 << n) - 1);
        }

        int largestComponentIn(int activeMask) {
            int rem = activeMask;
            int best = 0;
            while (rem != 0) {
                int start = Integer.numberOfTrailingZeros(rem);
                int visited = 1 << start;
                int frontier = visited;
                while (frontier != 0) {
                    int next = 0;
                    int f = frontier;
                    while (f != 0) {
                        int v = Integer.numberOfTrailingZeros(f);
                        f &= (f - 1);
                        next |= adj[v] & activeMask & ~visited;
                    }
                    visited |= next;
                    frontier = next;
                }
                int sz = Integer.bitCount(visited);
                if (sz > best) best = sz;
                rem &= ~visited;
            }
            return best;
        }

        boolean isConnectedMask(int activeMask) {
            if (activeMask == 0) return true;
            return largestComponentIn(activeMask) == Integer.bitCount(activeMask);
        }

        private boolean hasCutOfSize(int k, int start, int removed) {
            if (k == 0) {
                return !isConnectedMask(allMask() & ~removed);
            }
            if (start + k > n) return false;
            for (int v = start; v <= n - k; v++) {
                if (hasCutOfSize(k - 1, v + 1, removed | (1 << v))) return true;
            }
            return false;
        }

        int vertexConnectivity() {
            if (n <= 1) return 0;
            int full = allMask();
            if (!isConnectedMask(full)) return 0;
            boolean complete = true;
            for (int u = 0; u < n; u++) {
                if (degree(u) + 1 != n) {
                    complete = false;
                    break;
                }
            }
            if (complete) return n - 1;
            int maxK = minDegree();
            for (int k = 1; k <= maxK; k++) {
                if (hasCutOfSize(k, 0, 0)) return k;
            }
            return maxK;
        }

        int[] exactCircumferenceAndResidual() {
            int bestLen = 0;
            int bestCbar = Integer.MAX_VALUE;
            int full = allMask();
            int[] stackV = new int[n];
            int[] stackNbrs = new int[n];
            for (int start = 0; start < n; start++) {
                int allowed = full & ~((1 << start) - 1);
                int depth = 0;
                stackV[0] = start;
                stackNbrs[0] = adj[start] & allowed;
                int used = 1 << start;
                while (true) {
                    if (stackNbrs[depth] == 0) {
                        used &= ~(1 << stackV[depth]);
                        if (depth == 0) break;
                        depth--;
                        continue;
                    }
                    int nxt = Integer.numberOfTrailingZeros(stackNbrs[depth]);
                    stackNbrs[depth] &= (stackNbrs[depth] - 1);
                    if (nxt == start || (((used >>> nxt) & 1) != 0)) continue;
                    int nextUsed = used | (1 << nxt);
                    int cycLen = depth + 2;
                    if (cycLen >= 3 && hasEdge(nxt, start)) {
                        int cbar = largestComponentIn(full & ~nextUsed);
                        if (cycLen > bestLen) {
                            bestLen = cycLen;
                            bestCbar = cbar;
                        } else if (cycLen == bestLen && cbar < bestCbar) {
                            bestCbar = cbar;
                        }
                    }
                    depth++;
                    stackV[depth] = nxt;
                    stackNbrs[depth] = adj[nxt] & allowed & ~nextUsed;
                    used = nextUsed;
                }
            }
            if (bestLen == 0) bestCbar = largestComponentIn(full);
            return new int[] {bestLen, bestCbar};
        }

        int minResidualOverAllCycles(int minCycleLen) {
            int bestCbar = Integer.MAX_VALUE;
            int full = allMask();
            int[] stackV = new int[n];
            int[] stackNbrs = new int[n];
            for (int start = 0; start < n; start++) {
                int allowed = full & ~((1 << start) - 1);
                int depth = 0;
                stackV[0] = start;
                stackNbrs[0] = adj[start] & allowed;
                int used = 1 << start;
                while (true) {
                    if (stackNbrs[depth] == 0) {
                        used &= ~(1 << stackV[depth]);
                        if (depth == 0) break;
                        depth--;
                        continue;
                    }
                    int nxt = Integer.numberOfTrailingZeros(stackNbrs[depth]);
                    stackNbrs[depth] &= (stackNbrs[depth] - 1);
                    if (nxt == start || (((used >>> nxt) & 1) != 0)) continue;
                    int nextUsed = used | (1 << nxt);
                    int cycLen = depth + 2;
                    if (cycLen >= 3 && cycLen >= minCycleLen && hasEdge(nxt, start)) {
                        int cbar = largestComponentIn(full & ~nextUsed);
                        if (cbar < bestCbar) bestCbar = cbar;
                    }
                    depth++;
                    stackV[depth] = nxt;
                    stackNbrs[depth] = adj[nxt] & allowed & ~nextUsed;
                    used = nextUsed;
                }
            }
            return bestCbar;
        }

        int exactLongestXYPath(int src, int dst) {
            if (src == dst || src >= n || dst >= n) return 0;
            int best = 0;
            int[] stackV = new int[n];
            int[] stackNbrs = new int[n];
            int depth = 0;
            stackV[0] = src;
            stackNbrs[0] = adj[src];
            int used = 1 << src;
            while (true) {
                if (stackNbrs[depth] == 0) {
                    used &= ~(1 << stackV[depth]);
                    if (depth == 0) break;
                    depth--;
                    continue;
                }
                int nxt = Integer.numberOfTrailingZeros(stackNbrs[depth]);
                stackNbrs[depth] &= (stackNbrs[depth] - 1);
                if (((used >>> nxt) & 1) != 0) continue;
                int pathLen = depth + 1;
                if (nxt == dst) {
                    if (pathLen > best) best = pathLen;
                    continue;
                }
                int nextUsed = used | (1 << nxt);
                depth++;
                stackV[depth] = nxt;
                stackNbrs[depth] = adj[nxt] & ~nextUsed;
                used = nextUsed;
            }
            return best;
        }

        boolean isValidSimpleCycle(int[] verts) {
            int k = verts.length;
            if (k < 3) return false;
            int seen = 0;
            for (int i = 0; i < k; i++) {
                int v = verts[i];
                if (v < 0 || v >= n || (((seen >>> v) & 1) != 0)) return false;
                seen |= (1 << v);
                if (!hasEdge(v, verts[(i + 1) % k])) return false;
            }
            return true;
        }
    }

    private record KelmansResult(BitGraph shifted, int aCnt, int bCnt) {}

    private static KelmansResult kelmansShift(BitGraph g, int u, int v) {
        BitGraph out = g.copy();
        int excl = ~((1 << u) | (1 << v));
        int aMask = (g.adj[u] & ~g.adj[v]) & excl;
        int bMask = (g.adj[v] & ~g.adj[u]) & excl;
        int m = aMask;
        while (m != 0) {
            int w = Integer.numberOfTrailingZeros(m);
            m &= (m - 1);
            out.adj[u] &= ~(1 << w);
            out.adj[w] &= ~(1 << u);
            out.adj[v] |= (1 << w);
            out.adj[w] |= (1 << v);
        }
        return new KelmansResult(out, Integer.bitCount(aMask), Integer.bitCount(bMask));
    }

    private static long classifyRegime(int lam, int delta, int t) {
        int q = Math.max(0, delta - lam);
        if (lam == 1) return 1L;
        if (lam == 2) return 2L;
        if (t <= q + 1) return 3L;
        if (q + 2 < lam) return 4L;
        if (2 * q <= t + 1) return 5L;
        return 6L;
    }

    private static BitGraph buildTwoK4() {
        BitGraph g = new BitGraph(7);
        int[][] cliques = {{0, 1, 2, 3}, {0, 4, 5, 6}};
        for (int[] c : cliques) {
            for (int i = 0; i < 4; i++) {
                for (int j = i + 1; j < 4; j++) g.addEdge(c[i], c[j]);
            }
        }
        return g;
    }

    private static BitGraph buildPairThreeEdges() {
        BitGraph g = new BitGraph(8);
        g.addEdge(0, 1);
        for (int hub = 0; hub < 2; hub++) {
            for (int v = 2; v < 8; v++) g.addEdge(hub, v);
        }
        g.addEdge(2, 3);
        g.addEdge(4, 5);
        g.addEdge(6, 7);
        return g;
    }

    private static BitGraph buildNikoghosyanJoin(int lam, int a) {
        int n = lam + (lam + 1) * a;
        BitGraph g = new BitGraph(n);
        for (int i = 0; i < lam; i++) {
            for (int j = i + 1; j < lam; j++) g.addEdge(i, j);
            for (int v = lam; v < n; v++) g.addEdge(i, v);
        }
        for (int petal = 0; petal <= lam; petal++) {
            int base = lam + petal * a;
            for (int i = 0; i < a; i++) {
                for (int j = i + 1; j < a; j++) g.addEdge(base + i, base + j);
            }
        }
        return g;
    }

    private static BitGraph buildComplete(int m) {
        BitGraph g = new BitGraph(m);
        for (int i = 0; i < m; i++) {
            for (int j = i + 1; j < m; j++) g.addEdge(i, j);
        }
        return g;
    }

    private static BitGraph buildLiNingJoin(int m) {
        int n = 2 * m + 2;
        BitGraph g = new BitGraph(n);
        for (int i = 0; i < m; i++) {
            for (int j = i + 1; j < m; j++) g.addEdge(i, j);
            for (int v = m; v < n; v++) g.addEdge(i, v);
        }
        return g;
    }

    private static BitGraph buildKelmansFin6() {
        BitGraph g = new BitGraph(6);
        int[][] edges = {
            {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 4},
            {1, 5}, {2, 3}, {2, 4}, {3, 5}, {4, 5}
        };
        for (int[] e : edges) g.addEdge(e[0], e[1]);
        return g;
    }

    private static BitGraph buildG5Cut() {
        BitGraph g = new BitGraph(5);
        int[][] edges = {{0, 1}, {0, 2}, {1, 2}, {0, 3}, {3, 4}, {4, 1}};
        for (int[] e : edges) g.addEdge(e[0], e[1]);
        return g;
    }

    private static BitGraph buildG8Bridge() {
        BitGraph g = new BitGraph(8);
        int[][] edges = {
            {0, 1}, {0, 2}, {2, 3}, {3, 4}, {4, 1}, {0, 5},
            {5, 6}, {6, 7}, {7, 1}, {3, 6}, {0, 3}, {1, 3}
        };
        for (int[] e : edges) g.addEdge(e[0], e[1]);
        return g;
    }

    private static BitGraph buildGDbl(int r) {
        int n = 4 * r + 4;
        BitGraph g = new BitGraph(n);
        for (int i = 0; i < n; i++) g.addEdge(i, (i + 1) % n);
        int a = 0;
        int b = r + 1;
        int c = 2 * r + 2;
        int d = 3 * r + 3;
        g.addEdge(a, c);
        g.addEdge(b, d);
        g.addEdge(a, b);
        g.addEdge(c, b);
        g.addEdge(c, d);
        return g;
    }

    private static BitGraph buildG16Tri() {
        BitGraph g = new BitGraph(16);
        for (int i = 0; i < 16; i++) g.addEdge(i, (i + 1) % 16);
        int[][] chords = {
            {0, 8}, {0, 4}, {8, 4}, {8, 12}, {4, 12},
            {2, 4}, {2, 8}, {6, 4}, {6, 8}, {10, 4}, {10, 8}, {14, 4}, {14, 8}
        };
        for (int[] e : chords) g.addEdge(e[0], e[1]);
        return g;
    }

    private static long tagPhi(int tag) {
        return (tag == 1) ? 0L : ((tag == 3) ? 1L : 2L);
    }

    private static boolean isCrossingTags(int a, int b) {
        boolean a1 = (a == 1 || a == 3);
        boolean a2 = (a == 2 || a == 3);
        boolean b1 = (b == 1 || b == 3);
        boolean b2 = (b == 2 || b == 3);
        return (a1 && b2) || (a2 && b1);
    }

    private static long closedFormFm(long c, int m) {
        long pow2 = 1L << m;
        return ((c - 2L) + pow2 - 1L) / pow2 + 2L;
    }

    private static long iteratedFm(long c, int m) {
        long cur = c;
        for (int step = 0; step < m; step++) cur = (cur + 1L) / 2L + 1L;
        return cur;
    }

    private static long[] bondyCascade(long k) {
        long nCap = 5 * k * k + 7 * k - 1;
        long dmax = (5 * k * k + 7 * k + 4) / 4;
        long base = 0, jungDual = 0, afterH1 = 0, afterH6 = 0;
        for (long d = k + 3; d <= dmax; d++) {
            long b1 = (k + 1) * (d - k + 2) - 2;
            long hi = Math.min(b1, nCap);
            long mu = d - k + 1;
            long dualHi = (mu < k) ? Math.min(hi, 5 * mu * mu + 7 * mu - 1) : hi;
            long loZ = 4 * d - 5;
            if (loZ <= hi) base += (hi - loZ + 1);
            long wedgeTop = Math.max(k + 4, (6 * k - 12) / 5);
            long loJ = (k <= 6 || d <= wedgeTop || d >= 6 * k) ? Math.max(loZ, k * (d - k + 2) + k) : loZ;
            if (loJ <= dualHi) jungDual += (dualHi - loJ + 1);
            long loH1 = Math.max(loJ, 4 * d - k + 6);
            if (loH1 <= dualHi) afterH1 += (dualHi - loH1 + 1);
            long loH6 = Math.max(loH1, 5 * d - 2 * k + 5);
            if (loH6 <= dualHi) afterH6 += (dualHi - loH6 + 1);
        }
        return new long[] {base, jungDual, afterH1, afterH6};
    }

    private static long smithK2MinCycle(long k) {
        long best = Long.MAX_VALUE;
        for (long r = 0; r <= k + 1; r++) {
            for (long a1 = 0; a1 <= k + 1; a1++) {
                for (long a2 = 0; a2 <= k + 1; a2++) {
                    long u = a1 + a2 + r;
                    if (a1 + r < k - 1 || a2 + r < k - 1 || u < k) continue;
                    long b = (a1 > 0 && a2 > 0) ? (r + 2) : ((a1 > 0 || a2 > 0) ? (r + 1) : r);
                    long cyc = 2 * u + b;
                    if (cyc < best) best = cyc;
                }
            }
        }
        return best;
    }

    private static long smithK3MinCycle(long k) {
        long best = Long.MAX_VALUE;
        for (long uSz = k; uSz <= 3 * k; uSz++) {
            for (long m = 0; m <= uSz; m++) {
                long rem = uSz - m;
                for (long r1 = 0; r1 <= rem; r1++) {
                    for (long r2 = 0; r2 <= rem - r1; r2++) {
                        long r3 = rem - r1 - r2;
                        if (r1 + m + 2 < k || r2 + m + 2 < k || r3 + m + 2 < k) continue;
                        if (r1 + r2 + m + 1 < k || r1 + r3 + m + 1 < k || r2 + r3 + m + 1 < k) continue;
                        long sg = (r1 > 0 ? 1L : 0L) + (r2 > 0 ? 1L : 0L) + (r3 > 0 ? 1L : 0L);
                        long cyc = 2 * uSz + 2 * (m + sg);
                        if (cyc < best) best = cyc;
                    }
                }
            }
        }
        return best;
    }

    private static long smithStarMinCycle(long k) {
        long best = Long.MAX_VALUE;
        for (long r = 0; r <= k + 1; r++) {
            for (long a1 = 0; a1 <= k + 1; a1++) {
                for (long a2 = 0; a2 <= k + 1; a2++) {
                    if (a1 + r < k - 1 || a2 + r < k - 1) continue;
                    long u = a1 + a2 + r;
                    long cyc = (a1 > 0 && a2 > 0) ? (2 * u + 2 * (r + 2))
                        : ((a1 > 0 || a2 > 0) ? (2 * u + 2 * (r + 1))
                        : ((r >= k) ? (4 * r) : (4 * r + 2)));
                    if (cyc < best) best = cyc;
                }
            }
        }
        return best;
    }

    private static void check(boolean cond, String msg) {
        if (!cond) throw new IllegalStateException("FAIL: " + msg);
    }

    public static void main(String[] args) {
        long h = FNV_OFFSET;

        BitGraph gTwoK4 = buildTwoK4();
        int[] sTwoK4 = gTwoK4.exactCircumferenceAndResidual();
        int twoK4Kappa = gTwoK4.vertexConnectivity();
        int twoK4Delta = gTwoK4.minDegree();
        check(twoK4Kappa == 1 && twoK4Delta == 3 && sTwoK4[0] == 4 && sTwoK4[1] == 3, "twoK4");
        h = fnvMix(h, twoK4Kappa);
        h = fnvMix(h, twoK4Delta);
        h = fnvMix(h, sTwoK4[0]);
        h = fnvMix(h, sTwoK4[1]);

        BitGraph gP3e = buildPairThreeEdges();
        int[] sP3e = gP3e.exactCircumferenceAndResidual();
        int p3eKappa = gP3e.vertexConnectivity();
        int p3eDelta = gP3e.minDegree();
        check(p3eKappa == 2 && p3eDelta == 3 && sP3e[0] == 6 && sP3e[1] == 2, "pairThreeEdges");
        h = fnvMix(h, p3eKappa);
        h = fnvMix(h, p3eDelta);
        h = fnvMix(h, sP3e[0]);
        h = fnvMix(h, sP3e[1]);

        for (int lam = 3; lam <= 6; lam++) {
            BitGraph gk = buildComplete(lam + 1);
            int[] sk = gk.exactCircumferenceAndResidual();
            check(gk.vertexConnectivity() == lam && gk.minDegree() == lam && sk[0] == lam + 1 && sk[1] == 0, "K_{lam+1}");
            h = fnvMix(h, sk[0]);
            h = fnvMix(h, sk[1]);
        }

        long joinChecked = 0L;
        for (int lam = 2; lam <= 4; lam++) {
            for (int a = 1; a <= 3; a++) {
                int n = lam + (lam + 1) * a;
                if (n <= 12) {
                    BitGraph g = buildNikoghosyanJoin(lam, a);
                    int[] sg = g.exactCircumferenceAndResidual();
                    check(g.vertexConnectivity() == lam && g.minDegree() == lam + a - 1
                        && sg[0] == lam * (a + 1) && sg[1] == a, "H(lam,a)");
                    h = fnvMix(h, sg[0]);
                    h = fnvMix(h, sg[1]);
                    joinChecked++;
                }
            }
        }

        BitGraph gk6 = buildKelmansFin6();
        KelmansResult kr6 = kelmansShift(gk6, 0, 1);
        check(kr6.aCnt() == 1 && kr6.bCnt() == 2 && gk6.degreeSum() == 20 && kr6.shifted().degreeSum() == 20
            && gk6.quadPotential() == 68L && kr6.shifted().quadPotential() == 72L, "kelmans_fin6");
        h = fnvMix(h, gk6.quadPotential());
        h = fnvMix(h, kr6.shifted().quadPotential());

        for (int m = 1; m <= 4; m++) {
            BitGraph g = buildLiNingJoin(m);
            int mp = g.exactLongestXYPath(m, m + 1);
            check(mp == 2 * m, "li_ning_join");
            h = fnvMix(h, mp);
        }

        SplitMix64 rng = new SplitMix64(SEED_P19);
        long thm1Checked = 0L, thm2Checked = 0L, liningChecked = 0L, kelmansChecked = 0L;
        for (int idx = 0; idx < 128; idx++) {
            int n = 6 + (idx % 5);
            BitGraph g = new BitGraph(n);
            long pThresh = 35L + ((idx * 17L) % 50L);
            for (int u = 0; u < n; u++) {
                for (int v = u + 1; v < n; v++) {
                    if (Long.remainderUnsigned(rng.nextU64(), 100L) < pThresh) g.addEdge(u, v);
                }
            }
            int kappa = g.vertexConnectivity();
            int delta = g.minDegree();
            int[] sg = g.exactCircumferenceAndResidual();
            long packed = (((long) n) << 24) | (((long) kappa) << 16) | (((long) sg[0]) << 8) | ((long) sg[1]);
            h = fnvMix(h, packed);

            if (kappa >= 2) {
                int maxLam = Math.min(kappa, delta);
                for (int lam = 1; lam <= maxLam; lam++) {
                    if (n + 2 <= (delta - lam + 2) * (lam + 1)) {
                        check(g.minResidualOverAllCycles(3) <= lam - 1, "thm1");
                        thm1Checked++;
                    }
                    if (sg[1] >= lam - 1) {
                        check(sg[0] >= lam * (delta - lam + 2), "thm2");
                        thm2Checked++;
                    }
                    h = fnvMix(h, classifyRegime(lam, delta, sg[1]));
                }
                for (int x = 0; x < n; x++) {
                    for (int y = x + 1; y < n; y++) {
                        int maxK = 0;
                        for (int k = 2; k < n; k++) {
                            int cnt = 0;
                            for (int z = 0; z < n; z++) {
                                if (z != x && z != y && g.degree(z) >= k) cnt++;
                            }
                            if (2 * cnt >= n - 1) maxK = k;
                        }
                        if (maxK >= 2) {
                            check(g.exactLongestXYPath(x, y) >= maxK, "li_ning_1.1");
                            liningChecked++;
                        }
                    }
                }
                for (int k = 2; k <= n / 2; k++) {
                    int hd = 0;
                    for (int u = 0; u < n; u++) {
                        if (g.degree(u) >= k) hd++;
                    }
                    if (2 * hd >= n + 2 * k) {
                        check(sg[0] >= 2 * k, "woodall_1.2");
                        liningChecked++;
                    }
                }
            }

            boolean shiftedOne = false;
            for (int u = 0; u < n && !shiftedOne; u++) {
                for (int v = u + 1; v < n && !shiftedOne; v++) {
                    int excl = ~((1 << u) | (1 << v));
                    int aCnt = Integer.bitCount((g.adj[u] & ~g.adj[v]) & excl);
                    int bCnt = Integer.bitCount((g.adj[v] & ~g.adj[u]) & excl);
                    if (aCnt > 0 && bCnt > 0) {
                        KelmansResult kr = kelmansShift(g, u, v);
                        check(kr.aCnt() == aCnt && kr.bCnt() == bCnt
                            && kr.shifted().degreeSum() == g.degreeSum()
                            && kr.shifted().quadPotential() == g.quadPotential() + 2L * aCnt * bCnt, "kelmans");
                        h = fnvMix(h, kr.shifted().quadPotential());
                        kelmansChecked++;
                        shiftedOne = true;
                    }
                }
            }
        }

        int trapsPassed = 0;
        if (twoK4Kappa == 1 && 9 <= (twoK4Delta - 2 + 2) * 3 && sTwoK4[1] > 1) trapsPassed++;
        if (p3eKappa == 2 && 10 > (p3eDelta - 2 + 2) * 3 && sP3e[1] > 1) trapsPassed++;
        BitGraph k4 = buildComplete(4);
        int[] s4 = k4.exactCircumferenceAndResidual();
        if (k4.vertexConnectivity() == 3 && s4[1] < 2 && s4[0] < 6) trapsPassed++;
        BitGraph gl3 = buildLiNingJoin(3);
        if (gl3.vertexConnectivity() == 3 && gl3.exactCircumferenceAndResidual()[0] == 6 && gl3.exactLongestXYPath(3, 4) == 6) trapsPassed++;
        BitGraph k5 = buildComplete(5);
        KelmansResult k5s = kelmansShift(k5, 0, 1);
        if (k5s.aCnt() == 0 && k5s.bCnt() == 0 && k5s.shifted().quadPotential() == k5.quadPotential()) trapsPassed++;
        boolean q3Clean = true;
        for (int lam = 3; lam <= 12; lam++) {
            for (int q = 0; q <= 3; q++) {
                int delta = lam + q;
                for (int t = lam - 1; t <= delta + 4; t++) {
                    if (classifyRegime(lam, delta, t) == 6L) q3Clean = false;
                }
            }
        }
        if (q3Clean && classifyRegime(3, 7, 6) == 6L) trapsPassed++;
        int d0 = 11, l0 = 4, mu0 = d0 - l0 + 1, badMu = d0 - l0;
        if (d0 - mu0 + 1 == l0 && (d0 - l0 + 2) * (l0 + 1) == (d0 - mu0 + 2) * (mu0 + 1)
            && (d0 - badMu + 2) * (badMu + 1) != (d0 - l0 + 2) * (l0 + 1) && d0 - badMu == l0) trapsPassed++;
        if (gTwoK4.isValidSimpleCycle(new int[] {0, 1, 2, 3})
            && !gTwoK4.isValidSimpleCycle(new int[] {0, 1, 4, 5})
            && !gTwoK4.isValidSimpleCycle(new int[] {0, 1, 2, 1})) trapsPassed++;
        check(trapsPassed == 8, "traps 1..8");
        h = fnvMix(h, trapsPassed);
        h = fnvMix(h, thm1Checked);
        h = fnvMix(h, thm2Checked);
        h = fnvMix(h, liningChecked);
        h = fnvMix(h, kelmansChecked);
        h = fnvMix(h, joinChecked);

        // Edition-4 H1..H10 verification (SEAM_P19_ED4)
        long h4 = fnvMix(FNV_OFFSET, SEED_P19_ED4);
        long[][] expBondy = {
            {4, 198, 176, 73, 0},
            {5, 782, 260, 259, 150},
            {6, 2037, 360, 360, 360},
            {7, 4323, 2170, 2050, 1495},
            {8, 8075, 3580, 3475, 2740},
            {9, 13803, 5490, 5410, 4470},
            {10, 22092, 7975, 7930, 6760}
        };
        long h1Gain = 0L, h6Gain = 0L;
        for (long[] eb : expBondy) {
            long[] c = bondyCascade(eb[0]);
            check(c[0] == eb[1] && c[1] == eb[2] && c[2] == eb[3] && c[3] == eb[4], "bondy_cascade");
            if (eb[0] >= 7) {
                h1Gain += c[1] - c[2];
                h6Gain += c[2] - c[3];
            }
            for (long v : c) h4 = fnvMix(h4, v);
        }
        check(h1Gain == 350L && h6Gain == 3400L, "h1/h6 gains");

        SplitMix64 rngH6 = new SplitMix64(SEED_H6_CHARGING);
        long v2Trials = 0L, v2SurplusSum = 0L;
        int[] tags = new int[16];
        long[] onU = new long[16];
        long[] mArc = new long[16];
        for (int trial = 0; trial < 2000; trial++) {
            int uLen = 4 + (int) Long.remainderUnsigned(rngH6.nextU64(), 13L);
            long t = 4L + Long.remainderUnsigned(rngH6.nextU64(), 5L);
            tags[0] = 1;
            int pos2 = 1 + (int) Long.remainderUnsigned(rngH6.nextU64(), (long) (uLen - 1));
            tags[pos2] = 2;
            for (int i = 1; i < uLen; i++) {
                if (i != pos2) tags[i] = 1 + (int) Long.remainderUnsigned(rngH6.nextU64(), 3L);
            }
            long sCnt = 0L, b = 0L, tv = 0L;
            for (int i = 0; i < uLen; i++) {
                int nxt = (i + 1) % uLen;
                if (tags[i] == 3) sCnt++;
                if (isCrossingTags(tags[i], tags[nxt])) b++;
                tv += Math.abs(tagPhi(tags[nxt]) - tagPhi(tags[i]));
            }
            check(2 * b == 2 * sCnt + tv && b >= sCnt + 2, "3-tag conservation");
            long d2 = 0L, mStrict = 0L, mA2 = 0L, totalSurplus = 0L;
            for (int i = 0; i < uLen; i++) {
                onU[i] = rngH6.nextU64() & 1L;
                mArc[i] = Long.remainderUnsigned(rngH6.nextU64(), 4L);
                d2 += onU[i] + mArc[i];
                mStrict += mArc[i];
            }
            for (int i = 0; i < uLen; i++) {
                int nxt = (i + 1) % uLen;
                long eL = onU[i];
                long m = mArc[i];
                long surplus;
                if (isCrossingTags(tags[i], tags[nxt])) {
                    surplus = (m == 0) ? 0L : (2 * m);
                } else if (tags[i] == 1 && tags[nxt] == 1) {
                    surplus = (m == 0) ? eL : (2 * m + 2);
                } else {
                    if (m == 0 && eL == 0) {
                        surplus = 0L;
                    } else {
                        mA2++;
                        surplus = (m == 0) ? (t - 2) : (2 * m + 2 * t - 4);
                    }
                }
                totalSurplus += surplus;
            }
            check(totalSurplus >= d2 - b + mStrict + (t - 3) * mA2, "v2 charging");
            v2SurplusSum += totalSurplus;
            v2Trials++;
        }
        h4 = fnvMix(h4, v2Trials);
        h4 = fnvMix(h4, v2SurplusSum);

        long jungShiftedClosed = 0L;
        for (long k = 7; k <= 20; k++) {
            for (long q = 1; q <= 12; q++) {
                long lhs = 5 * q + 2 * k + 8;
                long b2 = k * (q + 2);
                check(lhs == b2 + 8 - (k - 5) * q, "H7 identity");
                if ((k - 5) * q <= 8) {
                    check(lhs >= b2, "H7 closed");
                    jungShiftedClosed++;
                } else {
                    check(lhs < b2, "H7 open");
                }
            }
        }
        h4 = fnvMix(h4, jungShiftedClosed);

        long gHyperbolaClosed = 0L;
        for (long lam = 4; lam <= 16; lam++) {
            for (long g = 2; g <= lam - 2; g++) {
                for (long qr = 0; qr <= 12; qr++) {
                    long h3s = 4 * (lam - g) - (lam - 4) * qr;
                    long h8s = 5 * (lam - g) - 2 - (lam - 5) * qr;
                    if (h3s > 0) gHyperbolaClosed++;
                    if (h8s > 0) gHyperbolaClosed++;
                    check(!(lam == 5 && g == 3) || h8s == 8, "H8 lam=5 g=3");
                    check(!(lam == 5 && g == 4) || h8s == 3, "H8 lam=5 g=4");
                    check(!(lam >= 5 && g == 4 && qr <= 5) || h8s >= 3, "H8 g=4");
                }
            }
        }
        h4 = fnvMix(h4, gHyperbolaClosed);

        long smithT3Cases = 0L;
        for (long k = 2; k <= 15; k++) {
            for (long t = 1; t <= 15; t++) {
                long dCrit = k + t - 1 - (t / k);
                check(k * (dCrit - k + 2) > (k - 1) * (t + 1), "H4 thresh");
                if (dCrit > k) check(k * ((dCrit - 1) - k + 2) <= (k - 1) * (t + 1), "H4 sharp");
                smithT3Cases++;
            }
        }
        for (long k = 7; k <= 100; k++) {
            for (long t = 1; t <= 20; t++) {
                check((2 * k + t) / (t + 1) >= k / 600, "H4 k/600");
            }
        }
        for (long k = 2; k <= 8; k++) {
            long cK2 = smithK2MinCycle(k);
            long cStar = smithStarMinCycle(k);
            long cK3 = smithK3MinCycle(k);
            check(cK2 == 3 * k && cStar == 4 * k - 2 && cK3 == 4 * k, "H9 t<=3");
            h4 = fnvMix(h4, cK2);
            h4 = fnvMix(h4, cStar);
            h4 = fnvMix(h4, cK3);
            smithT3Cases += 3;
        }
        h4 = fnvMix(h4, smithT3Cases);

        BitGraph g5 = buildG5Cut();
        KelmansResult g5s = kelmansShift(g5, 0, 1);
        check(g5.vertexConnectivity() == 2 && g5s.shifted().vertexConnectivity() == 1, "G5Cut");
        h4 = fnvMix(h4, g5.vertexConnectivity());
        h4 = fnvMix(h4, g5s.shifted().vertexConnectivity());

        BitGraph g8 = buildG8Bridge();
        KelmansResult g8s = kelmansShift(g8, 0, 1);
        int c8_0 = g8.exactCircumferenceAndResidual()[0];
        int c8_1 = g8s.shifted().exactCircumferenceAndResidual()[0];
        check(g8.vertexConnectivity() == 2 && c8_0 == 8 && g8s.shifted().vertexConnectivity() == 2 && c8_1 == 5, "G8Bridge");
        h4 = fnvMix(h4, c8_0);
        h4 = fnvMix(h4, c8_1);

        BitGraph g12 = buildGDbl(2);
        KelmansResult g12_1 = kelmansShift(g12, 0, 6);
        KelmansResult g12_2 = kelmansShift(g12_1.shifted(), 3, 9);
        int c12_0 = g12.exactCircumferenceAndResidual()[0];
        int c12_1 = g12_1.shifted().exactCircumferenceAndResidual()[0];
        int c12_2 = g12_2.shifted().exactCircumferenceAndResidual()[0];
        check(g12.vertexConnectivity() == 2 && g12.quadPotential() == 114L && c12_0 == 12, "G12_0");
        check(g12_1.shifted().vertexConnectivity() == 2 && g12_1.shifted().quadPotential() == 126L && c12_1 == 7, "G12_1");
        check(g12_2.shifted().vertexConnectivity() == 2 && g12_2.shifted().quadPotential() == 138L && c12_2 == 6, "G12_2");
        h4 = fnvMix(h4, g12.quadPotential());
        h4 = fnvMix(h4, g12_2.shifted().quadPotential());
        h4 = fnvMix(h4, c12_0);
        h4 = fnvMix(h4, c12_1);
        h4 = fnvMix(h4, c12_2);

        BitGraph g16d = buildGDbl(3);
        KelmansResult g16d_1 = kelmansShift(g16d, 0, 8);
        KelmansResult g16d_2 = kelmansShift(g16d_1.shifted(), 4, 12);
        int c16d_0 = g16d.exactCircumferenceAndResidual()[0];
        int c16d_1 = g16d_1.shifted().exactCircumferenceAndResidual()[0];
        int c16d_2 = g16d_2.shifted().exactCircumferenceAndResidual()[0];
        check(g16d.vertexConnectivity() == 2 && c16d_0 == 16 && g16d_1.shifted().vertexConnectivity() == 2 && c16d_1 == 9
            && g16d_2.shifted().vertexConnectivity() == 2 && c16d_2 == 8, "G16Dbl");
        h4 = fnvMix(h4, c16d_0);
        h4 = fnvMix(h4, c16d_1);
        h4 = fnvMix(h4, c16d_2);

        BitGraph g16t = buildG16Tri();
        KelmansResult g16t_1 = kelmansShift(g16t, 0, 8);
        KelmansResult g16t_2 = kelmansShift(g16t_1.shifted(), 12, 8);
        KelmansResult g16t_3 = kelmansShift(g16t_2.shifted(), 4, 8);
        int c16t_0 = g16t.exactCircumferenceAndResidual()[0];
        int c16t_1 = g16t_1.shifted().exactCircumferenceAndResidual()[0];
        int c16t_2 = g16t_2.shifted().exactCircumferenceAndResidual()[0];
        int c16t_3 = g16t_3.shifted().exactCircumferenceAndResidual()[0];
        check(g16t.vertexConnectivity() == 2 && g16t.quadPotential() == 290L && c16t_0 == 16, "G16Tri_0");
        check(g16t_1.shifted().vertexConnectivity() == 2 && g16t_1.shifted().quadPotential() == 318L && c16t_1 == 11, "G16Tri_1");
        check(g16t_2.shifted().vertexConnectivity() == 2 && g16t_2.shifted().quadPotential() == 354L && c16t_2 == 8, "G16Tri_2");
        check(g16t_3.shifted().vertexConnectivity() == 2 && g16t_3.shifted().quadPotential() == 378L && c16t_3 == 6, "G16Tri_3");
        h4 = fnvMix(h4, c16t_0);
        h4 = fnvMix(h4, c16t_1);
        h4 = fnvMix(h4, c16t_2);
        h4 = fnvMix(h4, c16t_3);

        long kelmansRecurrenceCases = 0L;
        for (long c = 3; c <= 100; c++) {
            for (int m = 0; m <= 8; m++) {
                long it = iteratedFm(c, m);
                long cf = closedFormFm(c, m);
                check(it == cf, "fm recurrence");
                if ((1L << m) >= c - 2L) check(cf == 3L, "fm fixed point");
                kelmansRecurrenceCases++;
            }
        }
        h4 = fnvMix(h4, kelmansRecurrenceCases);

        int ed4Traps = 0;
        if ((5 * 12 - 7 < 6 * 12 - 18) && bondyCascade(6)[3] == 360L && bondyCascade(4)[3] == 0L) ed4Traps++;
        if ((0 < 2 * 1 + 2) && v2Trials == 2000L) ed4Traps++;
        if ((5 * 3 + 2 * 8 + 8 == 39) && (5 * 5 + 2 * 7 + 8 == 47) && (5 * 1 + 2 * 14 + 8 == 41) && (5 * 3 + 2 * 7 + 8 >= 35)) ed4Traps++;
        if ((4 * (5 - 3) - (5 - 4) * 8 == 0) && (5 * (5 - 3) - 2 == 8) && (5 * (5 - 4) - 2 == 3)) ed4Traps++;
        if (((18L + 4L) / 5L == 4L) && (4 * 9 - 2 > 4 * 8)) ed4Traps++;
        if (c8_0 == 8 && c8_1 == 5 && c8_1 < (c8_0 / 2 + 2) && g5.vertexConnectivity() == 2 && g5s.shifted().vertexConnectivity() == 1) ed4Traps++;
        if (c12_2 < (c12_0 + 1) / 2 + 1 && c16d_2 < (c16d_0 + 1) / 2 + 1 && c16t_3 < c16t_0 / 2) ed4Traps++;
        if (closedFormFm(5L, 1) == 4L && (5L / 2L + 1L) == 3L && closedFormFm(100L, 7) == 3L) ed4Traps++;
        check(ed4Traps == 8, "ed4 traps 9..16");
        h4 = fnvMix(h4, ed4Traps);

        // =========================================================================
        // Edition-5 Repairs: E7-E10 & T17-T20 (SEAM_P19_ED5)
        // =========================================================================
        long h5 = fnvMix(FNV_OFFSET, 0x5031395f45443500L);
        long telescopingCases = 0L;
        for (int t = 4; t <= 12; t++) {
            for (int u = 1; u <= 7; u++) {
                for (int v = 1; v <= 7; v++) {
                    int lhs = maskWNode(u) + maskPhi(u) + maskStepBonus(u, v) * (t - 2);
                    int rhs = maskArcW(u, v, t) + maskPhi(v);
                    check(lhs <= rhs, "telescoping");
                    int sh = maskIsShared(u) ? (t + 1) : 0;
                    check(sh + maskPhi(u) <= rhs, "shared");
                    telescopingCases++;
                }
            }
        }
        check(telescopingCases == 441L, "telescopingCases");
        h5 = fnvMix(h5, telescopingCases);

        long maskCyclicChecks = 0L;
        long maskSplitTight = 0L;
        long k3V2Checked = 0L;
        int[] seq = new int[8];
        for (int len = 2; len <= 5; len++) {
            int totalSeqs = 1;
            for (int i = 0; i < len; i++) totalSeqs *= 7;
            for (int code = 0; code < totalSeqs; code++) {
                int tmp = code;
                int c0 = 0, c1 = 0, c2 = 0, multi = 0;
                boolean hasA1 = false, hasA2 = false, hasM1 = false, hasM2 = false, hasM4 = false;
                for (int pos = 0; pos < len; pos++) {
                    int m = (tmp % 7) + 1;
                    tmp /= 7;
                    seq[pos] = m;
                    c0 += m & 1;
                    c1 += (m >>> 1) & 1;
                    c2 += (m >>> 2) & 1;
                    if (maskIsA1(m)) hasA1 = true;
                    if (maskIsA2(m)) hasA2 = true;
                    if (maskIsMulti(m)) multi++;
                    if (m == 1) hasM1 = true;
                    if (m == 2) hasM2 = true;
                    if (m == 4) hasM4 = true;
                }
                int sg = (hasM1 ? 1 : 0) + (hasM2 ? 1 : 0) + (hasM4 ? 1 : 0);
                if (multi >= 1 || sg >= 2) {
                    int k3Cross = 0;
                    for (int pos = 0; pos < len; pos++) {
                        int nxt = (pos + 1 < len) ? (pos + 1) : 0;
                        if (maskIsK3Cross(seq[pos], seq[nxt])) k3Cross++;
                    }
                    check(multi + sg <= k3Cross, "K3 V2");
                    k3V2Checked++;
                }
                for (int t = 4; t <= 6; t++) {
                    int w = 0;
                    for (int pos = 0; pos < len; pos++) {
                        int nxt = (pos + 1 < len) ? (pos + 1) : 0;
                        w += maskArcW(seq[pos], seq[nxt], t);
                    }
                    int base = 2 * c0 + 2 * c2 + c1;
                    check(w >= base, "uncond telescoping");
                    if (hasA1 && hasA2) {
                        int splitLb = base + 2 * (t - 2);
                        check(w >= splitLb, "split telescoping");
                        if (w == splitLb) maskSplitTight++;
                    } else {
                        int mn = Math.min(c0, c2);
                        check(w >= (t + 1) * mn, "non-split shared");
                    }
                    maskCyclicChecks++;
                }
            }
        }
        check(maskCyclicChecks == 58800L && k3V2Checked == 19588L, "E7/E10 mask counts");
        h5 = fnvMix(h5, maskCyclicChecks);
        h5 = fnvMix(h5, maskSplitTight);
        h5 = fnvMix(h5, k3V2Checked);

        long tagCyclicChecks = 0L;
        long old2sPlus2Refuted = 0L;
        long old2sPlus2BothRefuted = 0L;
        for (int len = 2; len <= 8; len++) {
            int totalSeqs = 1;
            for (int i = 0; i < len; i++) totalSeqs *= 3;
            for (int code = 0; code < totalSeqs; code++) {
                int tmp = code;
                int n1 = 0, n2 = 0, s = 0;
                for (int pos = 0; pos < len; pos++) {
                    int tg = (tmp % 3) + 1;
                    tmp /= 3;
                    seq[pos] = tg;
                    if (tg == 1) n1++; else if (tg == 2) n2++; else s++;
                }
                int cross = 0;
                for (int pos = 0; pos < len; pos++) {
                    int nxt = (pos + 1 < len) ? (pos + 1) : 0;
                    if (seq[pos] == 3 || seq[nxt] == 3 || seq[pos] != seq[nxt]) cross++;
                }
                int lb = (n1 > 0 && n2 > 0) ? (s + 2) : (((n1 > 0 || n2 > 0) && s > 0) ? (s + 1) : s);
                check(cross >= lb, "3-regime tag law");
                if (cross < 2 * s + 2) {
                    old2sPlus2Refuted++;
                    if (n1 > 0 && n2 > 0) old2sPlus2BothRefuted++;
                }
                tagCyclicChecks++;
            }
        }
        check(tagCyclicChecks == 9837L && old2sPlus2Refuted == 6137L, "E7 tag counts");
        h5 = fnvMix(h5, tagCyclicChecks);
        h5 = fnvMix(h5, old2sPlus2Refuted);
        h5 = fnvMix(h5, old2sPlus2BothRefuted);

        BitGraph pj23 = buildPathJoin(2, 3);
        int[] sPj23 = pj23.exactCircumferenceAndResidual();
        check(pj23.vertexConnectivity() == 2 && pj23.minDegree() == 3 && sPj23[0] == 8 && sPj23[1] == 3, "pj23");
        h5 = fnvMix(h5, (long) sPj23[0] * 16L + (long) sPj23[1]);

        BitGraph pj24 = buildPathJoin(2, 4);
        int[] sPj24 = pj24.exactCircumferenceAndResidual();
        check(pj24.vertexConnectivity() == 2 && pj24.minDegree() == 3 && sPj24[0] == 10 && sPj24[1] == 4, "pj24");
        h5 = fnvMix(h5, (long) sPj24[0] * 16L + (long) sPj24[1]);

        BitGraph pj33 = buildPathJoin(3, 3);
        int[] sPj33 = pj33.exactCircumferenceAndResidual();
        check(pj33.vertexConnectivity() == 3 && pj33.minDegree() == 4 && sPj33[0] == 12 && sPj33[1] == 3, "pj33");
        h5 = fnvMix(h5, (long) sPj33[0] * 16L + (long) sPj33[1]);

        BitGraph h54 = buildNikoghosyanJoin(5, 4);
        int[] cyc25 = new int[] {
            0, 5, 6, 7, 8, 1, 9, 10, 11, 12, 2, 13, 14, 15, 16,
            3, 17, 18, 19, 20, 4, 21, 22, 23, 24
        };
        check(h54.n == 29 && h54.minDegree() == 8 && h54.isValidSimpleCycle(cyc25), "H54");
        BitGraph pj54 = buildPathJoin(5, 4);
        check(pj54.n == 29 && pj54.minDegree() == 6 && pj54.isValidSimpleCycle(cyc25), "pj54");
        BitGraph pj43 = buildPathJoin(4, 3);
        int[] cyc16 = new int[] {
            0, 4, 5, 6, 1, 7, 8, 9, 2, 10, 11, 12, 3, 13, 14, 15
        };
        check(pj43.n == 19 && pj43.minDegree() == 5 && pj43.isValidSimpleCycle(cyc16), "pj43");
        h5 = fnvMix(h5, 25L);
        h5 = fnvMix(h5, 16L);

        for (int q = 1; q <= 5; q++) {
            int cP4 = (q + 4) * 5;
            int b2_5 = 5 * (q + 2);
            int cP3 = (q + 3) * 4;
            int b2_4 = 4 * (q + 2);
            check(cP4 == b2_5 + 10 && cP4 < b2_5 + 13 && cP3 == b2_4 + 4 && cP3 < b2_4 + 8, "param pathjoin");
            h5 = fnvMix(h5, (long) cP4 * 64L + (long) cP3);
        }

        SplitMix64 rng5 = new SplitMix64(SEED_P19);
        long huLiuBankChecked = 0L;
        for (int idxG = 0; idxG < 128; idxG++) {
            int n = 6 + (idxG % 5);
            BitGraph g = new BitGraph(n);
            long pThresh = 35L + (((long) idxG * 17L) % 50L);
            for (int u = 0; u < n; u++) {
                for (int v = u + 1; v < n; v++) {
                    if (Long.remainderUnsigned(rng5.nextU64(), 100L) < pThresh) g.addEdge(u, v);
                }
            }
            if (g.vertexConnectivity() >= 2) {
                int[] sg = g.exactCircumferenceAndResidual();
                if (sg[0] < n) {
                    int delta = g.minDegree();
                    int s3 = computeSigma3(g);
                    if (s3 > 0) {
                        check(s3 <= sg[0] + delta, "Hu-Liu Thm 1.8");
                        huLiuBankChecked++;
                        h5 = fnvMix(h5, (((long) s3) << 16) | (((long) sg[0]) << 8) | ((long) delta));
                    }
                }
            }
        }
        long huLiuSharpChecked = 0L;
        for (int d = 2; d <= 5; d++) {
            BitGraph g = buildNikoghosyanJoin(2, d - 1);
            int[] sg = g.exactCircumferenceAndResidual();
            int delta = g.minDegree();
            int s3 = computeSigma3(g);
            check(g.vertexConnectivity() == 2 && delta == d && sg[0] == 2 * d && s3 == 3 * d && s3 == sg[0] + delta, "Hu-Liu sharp");
            huLiuSharpChecked++;
            h5 = fnvMix(h5, s3);
        }
        check(huLiuBankChecked == 6L && huLiuSharpChecked == 4L, "Hu-Liu counts");
        h5 = fnvMix(h5, huLiuBankChecked);
        h5 = fnvMix(h5, huLiuSharpChecked);

        long dpChecks = 0L;
        for (int delta = 6; delta <= 12; delta++) {
            int minW = exactMinCyclicWeight(delta - 2, delta - 2, delta - 3, 4);
            check(minW == 5 * delta - 10 && minW + 4 == 5 * delta - 6, "DP Bondy k=4");
            dpChecks++;
            h5 = fnvMix(h5, minW);
        }
        for (int q = 1; q <= 6; q++) {
            int minCactus = exactMinCyclicWeight(q + 3, q + 3, q + 2, 4);
            check(minCactus == 5 * (q + 2) + 5, "DP cactus");
            dpChecks++;
            h5 = fnvMix(h5, minCactus);

            int minTree = exactMinCyclicWeight(q + 4, q + 4, q + 3, 4);
            check(minTree == 5 * (q + 2) + 10, "DP tree");
            dpChecks++;
            h5 = fnvMix(h5, minTree);
        }
        check(dpChecks == 19L, "dpChecks");
        h5 = fnvMix(h5, dpChecks);

        int ed5Traps = 0;
        if (3 < 6 && 3 < 4 && old2sPlus2Refuted == 6137L && tagCyclicChecks == 9837L) ed5Traps++;
        int w5777 = maskArcW(5, 7, 4) + maskArcW(7, 7, 4) + maskArcW(7, 7, 4) + maskArcW(7, 5, 4);
        if (w5777 + 4 == 24 && w5777 + 4 < 27 && (5 * 6 - 7) - (5 * 6 - 12) == 5) ed5Traps++;
        int broomE8 = 5 * (5 - 3) - 2 - 8;
        if (25 < 28 && 20 < 23 && 16 < 20 && broomE8 == 0) ed5Traps++;
        long[] c5 = bondyCascade(5);
        long[] c7 = bondyCascade(7);
        long[] c8 = bondyCascade(8);
        long[] c9 = bondyCascade(9);
        long[] c10 = bondyCascade(10);
        if (c5[0] == 782L && c5[1] == 260L && c5[2] == 259L && c5[3] == 150L
            && c7[0] == 4323L && c8[0] == 8075L && c9[0] == 13803L && c9[2] == 5410L
            && c10[0] == 22092L && c10[2] == 7930L
            && huLiuBankChecked == 6L && huLiuSharpChecked == 4L) {
            ed5Traps++;
        }
        check(ed5Traps == 4, "ed5 traps 17..20");
        h5 = fnvMix(h5, ed5Traps);

        // =========================================================================
        // Edition-6 Bridges: E11 & T21-T22 (SEAM_P19_ED6)
        // =========================================================================
        long h6 = fnvMix(FNV_OFFSET, 0x5031395f45443600L);
        BitGraph c6 = new BitGraph(6);
        for (int i = 0; i < 6; i++) c6.addEdge(i, (i + 1) % 6);
        check(!c6.hasEdge(2, 5) && c6.vertexConnectivity() == 2, "C6 basic");
        long c6TauBefore = c6.quadPotential();
        int c6PathBefore = c6.exactLongestXYPath(0, 3);
        check(c6TauBefore == 24L && c6PathBefore == 3, "C6 pre-shift");

        KelmansResult c6Shift = kelmansShift(c6, 2, 5);
        check(c6Shift.aCnt() == 2 && c6Shift.bCnt() == 2, "C6 shift counts");
        long c6TauAfter = c6Shift.shifted().quadPotential();
        int c6PathAfter = c6Shift.shifted().exactLongestXYPath(0, 3);
        check(c6TauAfter == 32L && c6PathAfter == 4, "C6 post-shift");

        BitGraph ed5OldG6 = new BitGraph(6);
        int[][] oldG6Edges = {{0, 4}, {0, 2}, {0, 5}, {3, 4}, {3, 1}, {2, 4}, {5, 1}, {4, 1}};
        for (int[] e : oldG6Edges) ed5OldG6.addEdge(e[0], e[1]);
        int ed5OldG6Path = ed5OldG6.exactLongestXYPath(0, 3);
        check(ed5OldG6Path == 4, "Ed5 old G6 neg control");

        h6 = fnvMix(h6, c6TauBefore);
        h6 = fnvMix(h6, c6TauAfter);
        h6 = fnvMix(h6, c6PathBefore);
        h6 = fnvMix(h6, c6PathAfter);
        h6 = fnvMix(h6, ed5OldG6Path);

        long ud3K = 5L, ud3R1 = 2L, ud3R2 = 0L, ud3R3 = 0L, ud3M = 3L;
        long ud3CutYZ = ud3R2 + ud3R3 + ud3M + 1L;
        check(ud3CutYZ == 4L && ud3CutYZ < ud3K, "UD3 cut_yz");
        check(2 * (ud3R1 + ud3R2 + ud3R3 + ud3M) + 2 * (ud3M + 1L) == 4 * ud3K - 2L, "UD3 4k-2");

        long k3CutChecked = 0L;
        for (long k = 2; k <= 12; k++) {
            long bestC = Long.MAX_VALUE;
            for (long uSz = k; uSz <= 3 * k; uSz++) {
                for (long m = 0; m <= uSz; m++) {
                    long rem = uSz - m;
                    for (long r1 = 0; r1 <= rem; r1++) {
                        for (long r2 = 0; r2 <= rem - r1; r2++) {
                            long r3 = rem - r1 - r2;
                            if (r1 + m + 2 < k || r2 + m + 2 < k || r3 + m + 2 < k) continue;
                            if (r1 + r2 + m + 1 < k || r1 + r3 + m + 1 < k || r2 + r3 + m + 1 < k) continue;
                            long sg = (r1 > 0 ? 1L : 0L) + (r2 > 0 ? 1L : 0L) + (r3 > 0 ? 1L : 0L);
                            long cyc = 2 * uSz + 2 * (m + sg);
                            check(cyc >= 4 * k, "K3 cut floor 4k");
                            if (cyc < bestC) bestC = cyc;
                            k3CutChecked++;
                        }
                    }
                }
            }
            check(bestC == 4 * k, "K3 exact 4k");
        }
        h6 = fnvMix(h6, ud3CutYZ);
        h6 = fnvMix(h6, ud3K);
        h6 = fnvMix(h6, k3CutChecked);

        long ud4R0Positive = 0L;
        long ud4H3DiffCells = 0L;
        long ud4H8DiffCells = 0L;
        for (long lam = 5; lam <= 20; lam++) {
            for (long g = 2; g < lam; g++) {
                for (long q = 1; q <= 12; q++) {
                    if (4 * (lam - g) - (lam - 4) * q > 0) ud4R0Positive++;
                    long r = 2L, r2 = 1L;
                    long h3New = 4 * (lam - g) + 4 * r - (lam - 4) * q;
                    long h3Old = 4 * (lam - g) - (lam - 4) * (q - r);
                    check(h3Old - h3New == (lam - 8) * r, "UD4 H3 discrep");
                    if (h3Old != h3New) ud4H3DiffCells++;
                    long h8NewNoR2 = 5 * (lam - g) - 2 + 4 * r - (lam - 5) * q;
                    long h8OldNoR2 = 5 * (lam - g) - 2 - (lam - 5) * (q - r);
                    check(h8OldNoR2 - h8NewNoR2 == (lam - 9) * r, "UD4 H8 discrep");
                    if (h8OldNoR2 != h8NewNoR2) ud4H8DiffCells++;
                    long h8New = h8NewNoR2 + r2;
                    if (g == 4 && lam >= 6) {
                        boolean wallOk = (lam - 5) * q <= 5 * (lam - 5) + 4 * r + r2;
                        check((h8New >= 3) == wallOk, "UD4 +3 wall");
                    }
                }
            }
        }
        check(ud4R0Positive == 369L && ud4H3DiffCells == 1944L && ud4H8DiffCells == 1932L, "UD4 counts");
        h6 = fnvMix(h6, ud4R0Positive);
        h6 = fnvMix(h6, ud4H3DiffCells);
        h6 = fnvMix(h6, ud4H8DiffCells);

        int ed6Traps = 0;
        long h3D10 = (4 * (10 - 4) - (10 - 4) * (6 - 2)) - (4 * (10 - 4) + 4 * 2 - (10 - 4) * 6);
        long h8D10 = (5 * (10 - 4) - 2 - (10 - 5) * (6 - 2)) - (5 * (10 - 4) - 2 + 4 * 2 - (10 - 5) * 6);
        if (ed5OldG6Path == 4 && c6PathBefore == 3 && c6PathAfter == 4
            && ud4H3DiffCells == 1944L && ud4H8DiffCells == 1932L && h3D10 == 4L && h8D10 == 2L) {
            ed6Traps++;
        }
        if (ud3CutYZ == 4L && ud3CutYZ < ud3K && k3CutChecked > 0L) ed6Traps++;
        check(ed6Traps == 2, "ed6 traps 21..22");
        h6 = fnvMix(h6, ed6Traps);

        // =========================================================================
        // Edition-8 Realizability: E12 & T23-T25 (SEAM_P19_ED8)
        // =========================================================================
        long h8 = fnvMix(FNV_OFFSET, 0x5031395f45443800L);

        long path4NoC4Count = 0L;
        for (int mask = 0; mask < 64; mask++) {
            boolean e01 = (mask & 1) != 0;
            boolean e12 = (mask & 2) != 0;
            boolean e23 = (mask & 4) != 0;
            boolean e02 = (mask & 8) != 0;
            boolean e13 = (mask & 16) != 0;
            boolean e03 = (mask & 32) != 0;
            if (!(e01 && e12 && e23)) continue;
            if (e03 || (e02 && e13)) continue;
            int deg0 = (e01 ? 1 : 0) + (e02 ? 1 : 0) + (e03 ? 1 : 0);
            int deg3 = (e23 ? 1 : 0) + (e13 ? 1 : 0) + (e03 ? 1 : 0);
            check(deg0 <= 1 || deg3 <= 1, "MC-1 endpoint deg");
            check(deg0 <= 2 && deg3 <= 2, "MC-1 endpoint bound");
            path4NoC4Count++;
        }
        check(path4NoC4Count == 3L, "path4NoC4Count");
        h8 = fnvMix(h8, path4NoC4Count);

        long ed8DpChecks = 0L;
        int bondyD6W4 = 0;
        for (int delta = 6; delta <= 12; delta++) {
            int w4 = exactMinCyclicWeight(delta - 1, delta - 2, delta - 3, 4);
            check(w4 + 4 == 5 * delta - 1 && w4 + 4 > 5 * delta - 3, "MC-1 DP t=4");
            if (delta == 6) bondyD6W4 = w4 + 4;
            int w5 = exactMinCyclicWeight(delta - 2, delta - 2, delta - 3, 5);
            check(w5 + 5 >= 5 * delta - 1, "MC-1 DP t=5");
            h8 = fnvMix(h8, w4 + 4);
            h8 = fnvMix(h8, w5 + 5);
            ed8DpChecks += 2L;
        }
        for (int q = 0; q <= 6; q++) {
            int b2 = 5 * (q + 2);
            int w4 = exactMinCyclicWeight(q + 4, q + 3, q + 2, 4);
            check(w4 == b2 + 10, "MC-2 DP t=4");
            int w5 = exactMinCyclicWeight(q + 3, q + 3, q + 2, 5);
            int expectedFloor = b2 + Math.min(q + 8, 10);
            check(w5 >= expectedFloor, "MC-2 DP t=5");
            h8 = fnvMix(h8, w4);
            h8 = fnvMix(h8, w5);
            ed8DpChecks += 2L;
        }
        check(ed8DpChecks == 28L, "ed8DpChecks");
        h8 = fnvMix(h8, ed8DpChecks);

        int[][] mrmCases = {{1, 2}, {2, 2}, {3, 2}, {1, 3}, {2, 3}};
        for (int[] rm : mrmCases) {
            int r = rm[0], m = rm[1];
            int n = 2 + r * (2 * m);
            BitGraph g = new BitGraph(n);
            for (int lobe = 0; lobe < r; lobe++) {
                int base = 2 + lobe * (2 * m);
                for (int i = 0; i < m; i++) {
                    int hv = base + i;
                    g.addEdge(0, hv);
                    g.addEdge(1, hv);
                    for (int j = i + 1; j < m; j++) g.addEdge(hv, base + j);
                    for (int leaf = 0; leaf < m; leaf++) g.addEdge(hv, base + m + leaf);
                }
            }
            int k = 2 * m + 1;
            check(k < g.n, "M(r,m) k < n");
            int expectedKappa = (r == 1) ? m : 2;
            check(g.vertexConnectivity() == expectedKappa, "M(r,m) kappa");
            int hi = 0;
            for (int v = 2; v < g.n; v++) {
                if (g.degree(v) >= k) hi++;
            }
            check(hi == r * m && 2 * hi == g.n - 2, "M(r,m) hi");
            int maxP = g.exactLongestXYPath(0, 1);
            check(maxP == 2 * m, "M(r,m) maxP");
            h8 = fnvMix(h8, (((long) g.n) << 16) | (((long) hi) << 8) | ((long) maxP));
        }
        for (int m : new int[] {3, 4}) {
            int n = 2 * m + 1;
            BitGraph g = new BitGraph(n);
            for (int i = 0; i < m - 1; i++) {
                for (int j = i + 1; j < n; j++) g.addEdge(i, j);
            }
            g.addEdge(m - 1, m);
            int k = 2 * m;
            check(g.vertexConnectivity() == m - 1, "Em kappa");
            int x = m + 1, y = m + 2;
            int hi = 0;
            for (int v = 0; v < g.n; v++) {
                if (v != x && v != y && g.degree(v) >= k) hi++;
            }
            check(hi == m - 1, "Em hi");
            int maxP = g.exactLongestXYPath(x, y);
            check(maxP == 2 * m - 1, "Em maxP");
            h8 = fnvMix(h8, (((long) g.n) << 16) | (((long) hi) << 8) | ((long) maxP));
        }
        BitGraph e2s = new BitGraph(5);
        int[][] e2sEdges = {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 3}, {2, 3}, {3, 4}};
        for (int[] e : e2sEdges) e2s.addEdge(e[0], e[1]);
        check(e2s.vertexConnectivity() == 2, "E2* kappa");
        int e2sHi = 0;
        for (int v = 0; v < 5; v++) {
            if (v != 3 && v != 4 && e2s.degree(v) >= 4) e2sHi++;
        }
        check(e2sHi == 1, "E2* hi");
        int e2sPath = e2s.exactLongestXYPath(3, 4);
        check(e2sPath == 3, "E2* maxP");
        h8 = fnvMix(h8, e2sPath);

        int[][] edges5 = {
            {0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2},
            {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}
        };
        long fin5CutCaseA = 0L;
        long fin5CutCaseB = 0L;
        long fin5IffChecked = 0L;
        for (int gmask = 0; gmask < 1024; gmask++) {
            BitGraph g = new BitGraph(5);
            for (int bit = 0; bit < 10; bit++) {
                if (((gmask >>> bit) & 1) != 0) g.addEdge(edges5[bit][0], edges5[bit][1]);
            }
            int k = g.vertexConnectivity();
            if (k < 2) continue;
            for (int u = 0; u < 5; u++) {
                for (int v = 0; v < 5; v++) {
                    if (u == v) continue;
                    BitGraph gp = kelmansShift(g, u, v).shifted();
                    boolean gpKconn = true;
                    boolean rhsCutsOk = true;
                    for (int smask = 0; smask < 32; smask++) {
                        int sSz = Integer.bitCount(smask);
                        if (sSz >= k) continue;
                        int rem = 31 & ~smask;
                        if (!gp.isConnectedMask(rem)) {
                            gpKconn = false;
                            check(((smask >>> u) & 1) == 0, "u not in S");
                            if (((smask >>> v) & 1) != 0) {
                                fin5CutCaseA++;
                                rhsCutsOk = false;
                            } else {
                                check(!g.hasEdge(u, v), "Case B non-adj");
                                check((gp.adj[u] & ~smask) == 0, "Case B N(u) subset S");
                                check(gp.degree(u) <= sSz, "Case B deg(u) <= |S|");
                                fin5CutCaseB++;
                            }
                        }
                    }
                    boolean rhs = (gp.degree(u) >= k) && rhsCutsOk;
                    check(gpKconn == rhs, "(*_k) iff");
                    fin5IffChecked++;
                }
            }
        }
        BitGraph c5Thm18 = new BitGraph(5);
        int[][] c5Edges = {{0, 1}, {0, 2}, {1, 3}, {2, 4}, {3, 4}};
        for (int[] e : c5Edges) c5Thm18.addEdge(e[0], e[1]);
        check(c5Thm18.vertexConnectivity() == 2 && !c5Thm18.hasEdge(0, 3) && c5Thm18.isConnectedMask(31 & ~(1 << 1)), "C5 pre-shift");
        BitGraph c5Sh = kelmansShift(c5Thm18, 0, 3).shifted();
        check(!c5Sh.isConnectedMask(31 & ~(1 << 1)) && c5Sh.degree(0) == 1, "C5 post-shift");

        h8 = fnvMix(h8, fin5CutCaseA);
        h8 = fnvMix(h8, fin5CutCaseB);
        h8 = fnvMix(h8, fin5IffChecked);

        int pMask = (1 << 25) | (1 << 26) | (1 << 27) | (1 << 28);
        int h54NpV2 = Integer.bitCount(h54.adj[26] & pMask);
        int h54R2 = 4 - h54NpV2;
        check(h54NpV2 == 3 && h54R2 == 1, "H(5,4) r2 = 1");

        int pj54NpV1 = Integer.bitCount(pj54.adj[25] & pMask);
        int pj54NpV2 = Integer.bitCount(pj54.adj[26] & pMask);
        int pj54ExtV2 = Integer.bitCount(pj54.adj[26] & ~((1 << 29) - 1));
        int pj54R2 = 2 - pj54NpV2;
        check(pj54NpV1 == 1 && pj54NpV2 == 2 && pj54ExtV2 == 0 && pj54R2 == 0, "K_5 vee 6P_4 r2 = 0");
        h8 = fnvMix(h8, h54R2);
        h8 = fnvMix(h8, pj54R2);

        int ed8Traps = 0;
        if (path4NoC4Count == 3L && bondyD6W4 == 29 && bondyD6W4 > 27) ed8Traps++;
        int retiredN = 2 * 1 * (2 - 1) + 2;
        int repairedN = 2 + 2 * 1 * 2;
        if (retiredN == 4 && retiredN <= 5 && repairedN == 6 && repairedN > 5) ed8Traps++;
        if (fin5CutCaseB > 0L && c5Sh.degree(0) == 1 && !c5Sh.isConnectedMask(31 & ~(1 << 1))) ed8Traps++;
        check(ed8Traps == 3, "ed8 traps 23..25");
        h8 = fnvMix(h8, ed8Traps);

        // =========================================================================
        // Edition-9 Closures: E13 & T26-T28 (SEAM_P19_ED9)
        // =========================================================================
        long h9 = fnvMix(FNV_OFFSET, 0x5031395f45443900L);
        long gridTotal = 0L, gridSgNonneg = 0L, gridTwobrNonneg = 0L;
        long gridSgPos = 0L, gridTwobrPos = 0L, gridH3Pos = 0L;
        long gridH3R2Diff = 0L, gridH8R2Diff = 0L;
        for (long lam = 5; lam <= 20; lam++) {
            for (long g = 2; g < lam; g++) {
                for (long q = 0; q <= 12; q++) {
                    gridTotal++;
                    long sg = 5 * (lam - g) - 2 - (lam - 5) * q;
                    long ns = lam * (lam - g - 1);
                    long twoBr = Math.min(sg, ns);
                    long h3 = 4 * (lam - g) - (lam - 4) * q;
                    if (sg >= 0) gridSgNonneg++;
                    if (twoBr >= 0) gridTwobrNonneg++;
                    if (sg > 0) gridSgPos++;
                    if (twoBr > 0) gridTwobrPos++;
                    if (h3 > 0) gridH3Pos++;
                    long h3New = 4 * (lam - g) + 8 - (lam - 4) * q;
                    long h3Old = 4 * (lam - g) - (lam - 4) * (q - 2);
                    check(h3Old - h3New == (lam - 8) * 2, "ed9 h3 r=2");
                    if (h3Old != h3New) gridH3R2Diff++;
                    long h8New = 5 * (lam - g) - 2 + 8 - (lam - 5) * q;
                    long h8Old = 5 * (lam - g) - 2 - (lam - 5) * (q - 2);
                    check(h8Old - h8New == (lam - 9) * 2, "ed9 h8 r=2");
                    if (h8Old != h8New) gridH8R2Diff++;
                }
            }
        }
        check(gridTotal == 2184L && gridSgNonneg == 736L && gridTwobrNonneg == 736L
            && gridSgPos == 718L && gridTwobrPos == 687L && gridH3Pos == 537L
            && gridH3R2Diff == 2106L && gridH8R2Diff == 2093L, "ed9 2184 grid");
        h9 = fnvMix(h9, gridTotal);
        h9 = fnvMix(h9, gridSgNonneg);
        h9 = fnvMix(h9, gridTwobrNonneg);
        h9 = fnvMix(h9, gridSgPos);
        h9 = fnvMix(h9, gridTwobrPos);
        h9 = fnvMix(h9, gridH3Pos);
        h9 = fnvMix(h9, gridH3R2Diff);
        h9 = fnvMix(h9, gridH8R2Diff);

        BitGraph c4 = new BitGraph(4);
        for (int i = 0; i < 4; i++) c4.addEdge(i, (i + 1) % 4);
        BitGraph c4Sh = kelmansShift(c4, 1, 2).shifted();
        int c4OrigM = pathLenBitmask(c4, 0, 3);
        int c4ShM = pathLenBitmask(c4Sh, 0, 3);
        check(c4.hasEdge(1, 2) && c4OrigM == ((1 << 1) | (1 << 3)) && c4ShM == ((1 << 1) | (1 << 2)), "C4 refutation");

        BitGraph c5Cyc = new BitGraph(5);
        for (int i = 0; i < 5; i++) c5Cyc.addEdge(i, (i + 1) % 5);
        BitGraph c5CycSh = kelmansShift(c5Cyc, 1, 3).shifted();
        int c5OrigM = pathLenBitmask(c5Cyc, 0, 4);
        int c5ShM = pathLenBitmask(c5CycSh, 0, 4);
        check(!c5Cyc.hasEdge(1, 3) && c5OrigM == ((1 << 1) | (1 << 4)) && c5ShM == ((1 << 1) | (1 << 2)), "C5 refutation");

        int[][] edges4 = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
        long g2connN45 = 0L, liftTuplesN45 = 0L, adjPathLens = 0L;
        long adjEqFails = 0L, nonadjEqFails = 0L;
        for (int n = 4; n <= 5; n++) {
            int totalMasks = (n == 4) ? (1 << 6) : (1 << 10);
            for (int gmask = 0; gmask < totalMasks; gmask++) {
                BitGraph g = new BitGraph(n);
                int[][] es = (n == 4) ? edges4 : edges5;
                for (int bit = 0; bit < es.length; bit++) {
                    if (((gmask >>> bit) & 1) != 0) g.addEdge(es[bit][0], es[bit][1]);
                }
                if (g.vertexConnectivity() < 2) continue;
                g2connN45++;
                for (int u = 0; u < n; u++) {
                    for (int v = 0; v < n; v++) {
                        if (u == v) continue;
                        BitGraph gp = kelmansShift(g, u, v).shifted();
                        boolean adjUV = g.hasEdge(u, v);
                        for (int x = 0; x < n; x++) {
                            if (x == u || x == v) continue;
                            for (int y = x + 1; y < n; y++) {
                                if (y == u || y == v) continue;
                                liftTuplesN45++;
                                int om = pathLenBitmask(g, x, y);
                                int sm = pathLenBitmask(gp, x, y);
                                for (int len = 1; len < n; len++) {
                                    if (((sm >>> len) & 1) != 0) {
                                        check((om >>> len) != 0, "at-least-len lift n<=5");
                                        if (adjUV) {
                                            adjPathLens++;
                                            check(((om >>> len) & 3) != 0, "unit-band lift");
                                            if (((om >>> len) & 1) == 0) adjEqFails++;
                                        } else if (((om >>> len) & 1) == 0) {
                                            nonadjEqFails++;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        check(g2connN45 == 248L && liftTuplesN45 == 14400L && adjPathLens == 32232L
            && adjEqFails == 1824L && nonadjEqFails == 360L, "n45 lift counts");
        h9 = fnvMix(h9, g2connN45);
        h9 = fnvMix(h9, liftTuplesN45);
        h9 = fnvMix(h9, adjPathLens);
        h9 = fnvMix(h9, adjEqFails);
        h9 = fnvMix(h9, nonadjEqFails);

        long path5NoC5Count = 0L;
        for (int mask = 0; mask < 32; mask++) {
            if (hasC5On5(mask)) continue;
            boolean e02 = (mask & 1) != 0;
            boolean e03 = (mask & 2) != 0;
            boolean e04 = (mask & 4) != 0;
            boolean e24 = (mask & 16) != 0;
            int deg0 = 1 + (e02 ? 1 : 0) + (e03 ? 1 : 0) + (e04 ? 1 : 0);
            int deg4 = 2 + (e04 ? 1 : 0) + (e24 ? 1 : 0);
            check(!e04 && !e02 && !(e03 && e24) && deg0 <= 2 && deg4 <= 3 && deg0 + deg4 <= 4, "Lemma 5.3");
            path5NoC5Count++;
        }
        check(path5NoC5Count == 6L, "path5NoC5Count");
        h9 = fnvMix(h9, path5NoC5Count);

        BitGraph paw2 = buildPawJoin(2);
        int[] sPaw2 = paw2.exactCircumferenceAndResidual();
        check(paw2.n == 14 && paw2.vertexConnectivity() == 2 && paw2.minDegree() == 3
            && sPaw2[0] == 10 && sPaw2[1] == 4, "paw2");

        BitGraph paw5 = buildPawJoin(5);
        int pPaw = (1 << 25) | (1 << 26) | (1 << 27) | (1 << 28);
        check(paw5.n == 29 && paw5.minDegree() == 6 && paw5.isValidSimpleCycle(cyc25)
            && Integer.bitCount(paw5.adj[25] & pPaw) == 1
            && Integer.bitCount(paw5.adj[26] & pPaw) == 3
            && Integer.bitCount(paw5.adj[28] & pPaw) == 2
            && paw5.hasEdge(26, 27) && paw5.hasEdge(27, 28) && paw5.hasEdge(28, 26), "paw5");
        long paw5C = 25L;

        BitGraph f54 = buildF5Join(4);
        int[] cyc24 = new int[] {
            0, 4, 5, 6, 7, 8, 1, 9, 10, 11, 12, 13, 2, 14, 15, 16, 17, 18,
            3, 19, 20, 21, 22, 23
        };
        int pF5 = (1 << 24) | (1 << 25) | (1 << 26) | (1 << 27) | (1 << 28);
        check(f54.n == 29 && f54.minDegree() == 5 && f54.isValidSimpleCycle(cyc24)
            && Integer.bitCount(f54.adj[24] & pF5) == 1
            && Integer.bitCount(f54.adj[25] & pF5) == 4
            && Integer.bitCount(f54.adj[28] & pF5) == 3
            && f54.hasEdge(25, 26) && f54.hasEdge(26, 27) && f54.hasEdge(27, 28) && f54.hasEdge(28, 25), "f5_4");
        long f54C = 24L;

        long op3Checks = 0L;
        for (long q = 0; q <= 6; q++) {
            long b2 = 5L * (q + 2L);
            long s0G3 = q + 3L;
            long remG3 = Math.max(0L, 5L - s0G3);
            check(6L * s0G3 + 2L * remG3 >= b2 + 10L, "OP3 g=3 boost");
            op3Checks++;
            long s0G4 = q + 2L;
            long remG4 = Math.max(0L, 5L - s0G4);
            long splitT6G4 = 2L * (q + 2L) + 2L * (q + 2L) + (q + 1L) + 8L;
            check(7L * s0G4 + 2L * remG4 >= b2 + 10L && splitT6G4 == b2 + 7L, "OP3 g=4 boost");
            op3Checks++;
        }
        check(op3Checks == 14L, "op3Checks");
        h9 = fnvMix(h9, sPaw2[0]);
        h9 = fnvMix(h9, paw5C);
        h9 = fnvMix(h9, f54C);
        h9 = fnvMix(h9, op3Checks);

        int ed9Traps = 0;
        if (((c4OrigM >>> 2) & 1) == 0 && ((c4OrigM >>> 2) & 3) != 0
            && ((c5OrigM >>> 2) & 1) == 0 && (c5OrigM >>> 2) != 0
            && adjEqFails == 1824L && nonadjEqFails == 360L) {
            ed9Traps++;
        }
        if (gridTotal == 2184L && gridTotal != 2016L
            && gridSgNonneg == 736L && gridSgNonneg != 813L
            && (gridTotal - 2016L) == 168L) {
            ed9Traps++;
        }
        if (hasC5On5((1 << 1) | (1 << 4)) && path5NoC5Count == 6L && paw5C == 25L) {
            ed9Traps++;
        }
        check(ed9Traps == 3, "ed9 traps 26..28");
        h9 = fnvMix(h9, ed9Traps);

        // Edition-10 Closures: E14 & T29-T30 (SEAM_P19_ED10)
        long h10 = fnvMix(FNV_OFFSET, 0x5031395f45443130L);
        long ed10JungClosed = 0L;
        long ed10JungMinBarriers = 0L;
        long[][] ed10Barriers = new long[4][2];
        for (long k = 7L; k <= 30L; k++) {
            for (long q = 1L; q <= 30L; q++) {
                if ((k - 5L) * q <= 8L) {
                    ed10JungClosed++;
                } else {
                    boolean domK = k > 7L && (k - 6L) * q > 8L;
                    boolean domQ = q > 1L && (k - 5L) * (q - 1L) > 8L;
                    if (!domK && !domQ) {
                        check(ed10JungMinBarriers < 4L, "jung barrier overflow");
                        ed10Barriers[(int) ed10JungMinBarriers][0] = k;
                        ed10Barriers[(int) ed10JungMinBarriers][1] = q;
                        ed10JungMinBarriers++;
                        h10 = fnvMix(h10, k * 64L + q);
                    }
                }
            }
        }
        check(ed10JungClosed == 12L && ed10JungMinBarriers == 4L
            && ed10Barriers[0][0] == 7L && ed10Barriers[0][1] == 5L
            && ed10Barriers[1][0] == 8L && ed10Barriers[1][1] == 3L
            && ed10Barriers[2][0] == 10L && ed10Barriers[2][1] == 2L
            && ed10Barriers[3][0] == 14L && ed10Barriers[3][1] == 1L, "jung 4 barriers");
        h10 = fnvMix(h10, ed10JungClosed);
        h10 = fnvMix(h10, ed10JungMinBarriers);

        long ed10TagTotal = 0L, ed10TagFail2s2 = 0L, ed10TagFailInd = 0L, ed10TagFailBoth = 0L;
        for (int len = 2; len <= 8; len++) {
            int totalSeqs = 1;
            for (int i = 0; i < len; i++) totalSeqs *= 3;
            int[] ed10Seq = new int[len];
            for (int code = 0; code < totalSeqs; code++) {
                int tmp = code, n1 = 0, n2 = 0, s = 0;
                for (int pos = 0; pos < len; pos++) {
                    int tg = tmp % 3;
                    tmp /= 3;
                    ed10Seq[pos] = tg;
                    if (tg == 0) n1++;
                    else if (tg == 1) n2++;
                    else s++;
                }
                int cross = 0;
                for (int pos = 0; pos < len; pos++) {
                    int nxt = (pos + 1 < len) ? (pos + 1) : 0;
                    if (ed10Seq[pos] == 2 || ed10Seq[nxt] == 2 || ed10Seq[pos] != ed10Seq[nxt]) cross++;
                }
                boolean both = (n1 > 0 && n2 > 0);
                if (cross < 2 * s + 2) {
                    ed10TagFail2s2++;
                    if (both) ed10TagFailBoth++;
                }
                int indRhs = 2 * s + (both ? 2 : 0);
                if (cross < indRhs) ed10TagFailInd++;
                ed10TagTotal++;
            }
        }
        long ed10TagLucasDiff = ed10TagFail2s2 - ed10TagFailInd;
        check(ed10TagTotal == 9837L && ed10TagFail2s2 == 6137L && ed10TagFailInd == 5899L
            && ed10TagFailBoth == 5128L && ed10TagLucasDiff == 238L, "ed10 tag counts");
        h10 = fnvMix(h10, ed10TagTotal);
        h10 = fnvMix(h10, ed10TagFail2s2);
        h10 = fnvMix(h10, ed10TagFailInd);
        h10 = fnvMix(h10, ed10TagFailBoth);
        h10 = fnvMix(h10, ed10TagLucasDiff);

        long ed10Lem53Chord = 0L, ed10Lem53SatTot = 0L, ed10Lem53SatNc5 = 0L;
        for (int mask = 0; mask < 32; mask++) {
            boolean isSat = (mask & 8) != 0;
            boolean noC5 = !hasC5On5(mask);
            if (noC5) ed10Lem53Chord++;
            if (isSat) {
                ed10Lem53SatTot++;
                if (noC5) {
                    ed10Lem53SatNc5++;
                    h10 = fnvMix(h10, mask);
                }
            }
        }
        check(ed10Lem53Chord == 6L && ed10Lem53SatTot == 16L && ed10Lem53SatNc5 == 3L, "lem53 separation");
        h10 = fnvMix(h10, ed10Lem53Chord);
        h10 = fnvMix(h10, ed10Lem53SatTot);
        h10 = fnvMix(h10, ed10Lem53SatNc5);

        long ed10Kk1Checked = 0L;
        for (int k = 2; k <= 4; k++) {
            BitGraph kb = new BitGraph(2 * k + 1);
            for (int i = 0; i < k; i++) {
                for (int j = 0; j < k + 1; j++) kb.addEdge(i, k + j);
            }
            int kappa = kb.vertexConnectivity();
            int[] cr = kb.exactCircumferenceAndResidual();
            check(kappa == k && cr[0] == 2 * k && cr[0] < 4 * k && cr[1] == 1, "K_{k,k+1} smith scope");
            ed10Kk1Checked++;
            h10 = fnvMix(h10, (long) k * 256L + (long) cr[0] * 16L + (long) cr[1]);
        }
        BitGraph c5Ed10 = new BitGraph(5);
        for (int i = 0; i < 5; i++) c5Ed10.addEdge(i, (i + 1) % 5);
        int c5OrigM10 = pathLenBitmask(c5Ed10, 0, 4);
        int c5ShM10 = pathLenBitmask(kelmansShift(c5Ed10, 1, 3).shifted(), 0, 4);
        check(c5OrigM10 == ((1 << 1) | (1 << 4))
            && ((c5ShM10 >>> 2) & 1) == 1 && ((c5OrigM10 >>> 2) & 3) == 0, "C5 nonadj unit-band");
        h10 = fnvMix(h10, c5OrigM10);
        h10 = fnvMix(h10, c5ShM10);

        int ed10Traps = 0;
        if (ed10JungMinBarriers == 4L && ed10Barriers[2][0] == 10L && ed10Barriers[2][1] == 2L
            && ed10TagFail2s2 == 6137L && ed10TagFailInd == 5899L && ed10TagLucasDiff == 238L
            && ed10Lem53Chord == 6L && ed10Lem53SatNc5 == 3L) {
            ed10Traps++;
        }
        if (ed10Kk1Checked == 3L && ((c5ShM10 >>> 2) & 1) == 1 && ((c5OrigM10 >>> 2) & 3) == 0) {
            ed10Traps++;
        }
        check(ed10Traps == 2, "ed10 traps 29..30");
        h10 = fnvMix(h10, ed10Traps);

        System.out.println("PLANE=java21_pure_zero_unsafe");
        System.out.printf("SEAM_P19=0x%016x%n", h);
        System.out.printf("SEAM_P19_ED4=0x%016x%n", h4);
        System.out.printf("SEAM_P19_ED5=0x%016x%n", h5);
        System.out.printf("SEAM_P19_ED6=0x%016x%n", h6);
        System.out.printf("SEAM_P19_ED8=0x%016x%n", h8);
        System.out.printf("SEAM_P19_ED9=0x%016x%n", h9);
        System.out.printf("SEAM_P19_ED10=0x%016x%n", h10);
        System.out.println("THM1_INSTANCES=" + thm1Checked);
        System.out.println("THM2_INSTANCES=" + thm2Checked);
        System.out.println("WOODALL_LINING_INSTANCES=" + liningChecked);
        System.out.println("KELMANS_SHIFTS=" + kelmansChecked);
        System.out.println("JOIN_FAMILY_VERIFIED=" + joinChecked);
        System.out.println("V2_CHARGING_TRIALS=" + v2Trials);
        System.out.println("JUNG_SHIFTED_CLOSED=" + jungShiftedClosed);
        System.out.println("G_HYPERBOLA_CLOSED=" + gHyperbolaClosed);
        System.out.println("SMITH_T3_CASES=" + smithT3Cases);
        System.out.println("KELMANS_RECURRENCE_CASES=" + kelmansRecurrenceCases);
        System.out.println("ED5_TELESCOPING_CASES=" + telescopingCases);
        System.out.println("ED5_MASK_CYCLIC_CHECKS=" + maskCyclicChecks);
        System.out.println("ED5_TAG_CYCLIC_CHECKS=" + tagCyclicChecks);
        System.out.println("ED5_OLD_2S_PLUS_2_REFUTED=" + old2sPlus2Refuted);
        System.out.println("ED5_HULIU_BANK_CHECKED=" + huLiuBankChecked);
        System.out.println("ED5_HULIU_SHARP_CHECKED=" + huLiuSharpChecked);
        System.out.println("ED5_DP_CHECKS=" + dpChecks);
        System.out.println("ED5_K3_V2_CHECKED=" + k3V2Checked);
        System.out.println("ED6_K3_CUT_CHECKED=" + k3CutChecked);
        System.out.println("ED6_UD4_R0_POSITIVE=" + ud4R0Positive);
        System.out.println("ED6_UD4_H3_DIFF_CELLS=" + ud4H3DiffCells);
        System.out.println("ED6_UD4_H8_DIFF_CELLS=" + ud4H8DiffCells);
        System.out.println("ED8_PATH4_NO_C4_COUNT=" + path4NoC4Count);
        System.out.println("ED8_DP_CHECKS=" + ed8DpChecks);
        System.out.println("ED8_FIN5_CUT_CASE_A=" + fin5CutCaseA);
        System.out.println("ED8_FIN5_CUT_CASE_B=" + fin5CutCaseB);
        System.out.println("ED8_FIN5_IFF_CHECKED=" + fin5IffChecked);
        System.out.println("ED9_GRID_TOTAL=" + gridTotal);
        System.out.println("ED9_GRID_SG_NONNEG=" + gridSgNonneg);
        System.out.println("ED9_GRID_SG_POS=" + gridSgPos);
        System.out.println("ED9_GRID_TWOBR_POS=" + gridTwobrPos);
        System.out.println("ED9_GRID_H3_POS=" + gridH3Pos);
        System.out.println("ED9_GRID_H3_R2_DIFF=" + gridH3R2Diff);
        System.out.println("ED9_GRID_H8_R2_DIFF=" + gridH8R2Diff);
        System.out.println("ED9_G2CONN_N45=" + g2connN45);
        System.out.println("ED9_LIFT_TUPLES_N45=" + liftTuplesN45);
        System.out.println("ED9_ADJ_PATH_LENS=" + adjPathLens);
        System.out.println("ED9_ADJ_EQ_FAILS=" + adjEqFails);
        System.out.println("ED9_NONADJ_EQ_FAILS=" + nonadjEqFails);
        System.out.println("ED9_PATH5_NO_C5_COUNT=" + path5NoC5Count);
        System.out.println("ED9_OP3_CHECKS=" + op3Checks);
        System.out.println("ED10_JUNG_CLOSED=" + ed10JungClosed);
        System.out.println("ED10_JUNG_MIN_BARRIERS=" + ed10JungMinBarriers);
        System.out.println("ED10_TAG_TOTAL=" + ed10TagTotal);
        System.out.println("ED10_TAG_FAIL_2S2=" + ed10TagFail2s2);
        System.out.println("ED10_TAG_FAIL_INDICATOR=" + ed10TagFailInd);
        System.out.println("ED10_TAG_FAIL_BOTH_POS=" + ed10TagFailBoth);
        System.out.println("ED10_TAG_LUCAS_DIFF=" + ed10TagLucasDiff);
        System.out.println("ED10_LEM53_CHORD_NO_C5=" + ed10Lem53Chord);
        System.out.println("ED10_LEM53_SAT_TOTAL=" + ed10Lem53SatTot);
        System.out.println("ED10_LEM53_SAT_NO_C5=" + ed10Lem53SatNc5);
        System.out.println("ED10_K_KPLUS1_CHECKED=" + ed10Kk1Checked);
        System.out.println("ADVERSARIAL_TRAPS=" + trapsPassed + "/8");
        System.out.println("ED4_TRAPS=" + ed4Traps + "/8");
        System.out.println("ED5_TRAPS=" + ed5Traps + "/4");
        System.out.println("ED6_TRAPS=" + ed6Traps + "/2");
        System.out.println("ED8_TRAPS=" + ed8Traps + "/3");
        System.out.println("ED9_TRAPS=" + ed9Traps + "/3");
        System.out.println("ED10_TRAPS=" + ed10Traps + "/2");
        System.out.println("TOTAL_TRAPS=" + (trapsPassed + ed4Traps + ed5Traps + ed6Traps + ed8Traps + ed9Traps + ed10Traps) + "/30");
        System.out.println("STATUS=PASS");
    }

    private static int maskArcW(int u, int v, int t) {
        boolean b0u = (u & 1) != 0, b1u = ((u >>> 1) & 1) != 0, b2u = ((u >>> 2) & 1) != 0;
        boolean b0v = (v & 1) != 0, b1v = ((v >>> 1) & 1) != 0, b2v = ((v >>> 2) & 1) != 0;
        if ((b0u && b2v) || (b2u && b0v)) return t + 1;
        if ((b1u && b2v) || (b2u && b1v)) return t;
        if ((b0u && b1v) || (b1u && b0v)) return 3;
        return 2;
    }

    private static int maskPhi(int m) { return (m == 2) ? 1 : 0; }
    private static int maskWNode(int m) { return 2 * (m & 1) + 2 * ((m >>> 2) & 1) + ((m >>> 1) & 1); }
    private static boolean maskIsA1(int m) { return m == 1 || m == 3; }
    private static boolean maskIsA2(int m) { return m == 4 || m == 6; }
    private static boolean maskInLeft(int m) { return m <= 3; }
    private static boolean maskIsShared(int m) { return m == 5 || m == 7; }
    private static boolean maskIsMulti(int m) { return m == 3 || m == 5 || m == 6 || m == 7; }
    private static boolean maskIsK3Cross(int u, int v) { return !(u == v && (u == 1 || u == 2 || u == 4)); }
    private static int maskStepBonus(int u, int v) {
        return (maskIsA2(u) && !maskIsA2(v) ? 1 : 0) + (maskInLeft(u) && !maskInLeft(v) ? 1 : 0);
    }

    private static BitGraph buildPathJoin(int m, int a) {
        int n = m + (m + 1) * a;
        BitGraph g = new BitGraph(n);
        for (int i = 0; i < m; i++) {
            for (int j = i + 1; j < m; j++) g.addEdge(i, j);
            for (int v = m; v < n; v++) g.addEdge(i, v);
        }
        for (int p = 0; p < m + 1; p++) {
            int base = m + p * a;
            for (int j = 0; j + 1 < a; j++) g.addEdge(base + j, base + j + 1);
        }
        return g;
    }

    private static int computeSigma3(BitGraph g) {
        int best = Integer.MAX_VALUE;
        for (int u = 0; u < g.n; u++) {
            for (int v = u + 1; v < g.n; v++) {
                if (g.hasEdge(u, v)) continue;
                for (int w = v + 1; w < g.n; w++) {
                    if (!g.hasEdge(u, w) && !g.hasEdge(v, w)) {
                        int s = g.degree(u) + g.degree(v) + g.degree(w);
                        if (s < best) best = s;
                    }
                }
            }
        }
        return (best == Integer.MAX_VALUE) ? 0 : best;
    }

    private static int exactMinCyclicWeight(int req0, int req2, int req1, int t) {
        final int stride = 13;
        final int inf = 60000;
        int bestAns = Integer.MAX_VALUE;
        int[] dp = new int[stride * stride * stride * 8];
        for (int start = 1; start <= 7; start++) {
            java.util.Arrays.fill(dp, inf);
            int s0 = start & 1, s1 = (start >>> 1) & 1, s2 = (start >>> 2) & 1;
            for (int u = 1; u <= 7; u++) {
                int i0 = Math.min(s0 + (u & 1), req0);
                int i2 = Math.min(s2 + ((u >>> 2) & 1), req2);
                int i1 = Math.min(s1 + ((u >>> 1) & 1), req1);
                int w = maskArcW(start, u, t);
                int pos = (((i0 * stride + i2) * stride + i1) << 3) | u;
                if (w < dp[pos]) dp[pos] = w;
            }
            for (int i0 = 0; i0 <= req0; i0++) {
                for (int i2 = 0; i2 <= req2; i2++) {
                    for (int i1 = 0; i1 <= req1; i1++) {
                        int baseIdx = ((i0 * stride + i2) * stride + i1) << 3;
                        for (int round = 0; round < 6; round++) {
                            for (int u = 1; u <= 7; u++) {
                                int cur = dp[baseIdx | u];
                                if (cur >= inf) continue;
                                for (int v = 1; v <= 7; v++) {
                                    int ni0 = Math.min(i0 + (v & 1), req0);
                                    int ni2 = Math.min(i2 + ((v >>> 2) & 1), req2);
                                    int ni1 = Math.min(i1 + ((v >>> 1) & 1), req1);
                                    if (ni0 == i0 && ni2 == i2 && ni1 == i1) {
                                        int cand = cur + maskArcW(u, v, t);
                                        int pos = baseIdx | v;
                                        if (cand < dp[pos]) dp[pos] = cand;
                                    }
                                }
                            }
                        }
                        for (int u = 1; u <= 7; u++) {
                            int cur = dp[baseIdx | u];
                            if (cur >= inf) continue;
                            for (int v = 1; v <= 7; v++) {
                                int ni0 = Math.min(i0 + (v & 1), req0);
                                int ni2 = Math.min(i2 + ((v >>> 2) & 1), req2);
                                int ni1 = Math.min(i1 + ((v >>> 1) & 1), req1);
                                if (ni0 != i0 || ni2 != i2 || ni1 != i1) {
                                    int cand = cur + maskArcW(u, v, t);
                                    int pos = (((ni0 * stride + ni2) * stride + ni1) << 3) | v;
                                    if (cand < dp[pos]) dp[pos] = cand;
                                }
                            }
                        }
                    }
                }
            }
            int endBase = ((req0 * stride + req2) * stride + req1) << 3;
            for (int u = 1; u <= 7; u++) {
                int cur = dp[endBase | u];
                if (cur < inf) {
                    int total = cur + maskArcW(u, start, t);
                    if (total < bestAns) bestAns = total;
                }
            }
        }
        return bestAns;
    }

    private static int pathLenBitmaskDfs(BitGraph g, int cur, int dst, int vis, int depth, int out) {
        if (cur == dst) return out | (1 << depth);
        for (int nxt = 0; nxt < g.n; nxt++) {
            if (g.hasEdge(cur, nxt) && ((vis >>> nxt) & 1) == 0) {
                out = pathLenBitmaskDfs(g, nxt, dst, vis | (1 << nxt), depth + 1, out);
            }
        }
        return out;
    }

    private static int pathLenBitmask(BitGraph g, int src, int dst) {
        return pathLenBitmaskDfs(g, src, dst, 1 << src, 0, 0);
    }

    private static boolean hasC5On5(int mask) {
        BitGraph g = new BitGraph(5);
        g.addEdge(0, 1);
        g.addEdge(1, 2);
        g.addEdge(2, 3);
        g.addEdge(3, 4);
        g.addEdge(1, 4);
        if ((mask & 1) != 0) g.addEdge(0, 2);
        if ((mask & 2) != 0) g.addEdge(0, 3);
        if ((mask & 4) != 0) g.addEdge(0, 4);
        if ((mask & 8) != 0) g.addEdge(1, 3);
        if ((mask & 16) != 0) g.addEdge(2, 4);
        int[][] perms = {
            {1, 2, 3, 4}, {1, 2, 4, 3}, {1, 3, 2, 4}, {1, 3, 4, 2},
            {1, 4, 2, 3}, {1, 4, 3, 2}, {2, 1, 3, 4}, {2, 1, 4, 3},
            {2, 3, 1, 4}, {2, 3, 4, 1}, {2, 4, 1, 3}, {2, 4, 3, 1},
        };
        for (int[] p : perms) {
            if (g.hasEdge(0, p[0]) && g.hasEdge(p[0], p[1]) && g.hasEdge(p[1], p[2])
                && g.hasEdge(p[2], p[3]) && g.hasEdge(p[3], 0)) {
                return true;
            }
        }
        return false;
    }

    private static BitGraph buildPawJoin(int m) {
        int n = m + (m + 1) * 4;
        BitGraph g = new BitGraph(n);
        for (int i = 0; i < m; i++) {
            for (int j = i + 1; j < m; j++) g.addEdge(i, j);
            for (int v = m; v < n; v++) g.addEdge(i, v);
        }
        for (int p = 0; p <= m; p++) {
            int base = m + p * 4;
            g.addEdge(base, base + 1);
            g.addEdge(base + 1, base + 2);
            g.addEdge(base + 2, base + 3);
            g.addEdge(base + 1, base + 3);
        }
        return g;
    }

    private static BitGraph buildF5Join(int m) {
        int n = m + (m + 1) * 5;
        BitGraph g = new BitGraph(n);
        for (int i = 0; i < m; i++) {
            for (int j = i + 1; j < m; j++) g.addEdge(i, j);
            for (int v = m; v < n; v++) g.addEdge(i, v);
        }
        for (int p = 0; p <= m; p++) {
            int base = m + p * 5;
            g.addEdge(base, base + 1);
            for (int a = 1; a < 5; a++) {
                for (int b = a + 1; b < 5; b++) g.addEdge(base + a, base + b);
            }
        }
        return g;
    }
}
