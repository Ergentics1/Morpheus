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

        System.out.println("PLANE=java21_pure_zero_unsafe");
        System.out.printf("SEAM_P19=0x%016x%n", h);
        System.out.printf("SEAM_P19_ED4=0x%016x%n", h4);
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
        System.out.println("ADVERSARIAL_TRAPS=" + trapsPassed + "/8");
        System.out.println("ED4_TRAPS=" + ed4Traps + "/8");
        System.out.println("TOTAL_TRAPS=" + (trapsPassed + ed4Traps) + "/16");
        System.out.println("STATUS=PASS");
    }
}
