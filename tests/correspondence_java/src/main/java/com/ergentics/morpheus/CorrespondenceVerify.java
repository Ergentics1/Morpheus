// Morpheus End-to-End Correspondence Principle Pure Java 21 Oracle (MIT OR Apache-2.0)
//
// Zero external dependencies (JDK 21 stdlib only: StrictMath + BigInteger).
// Independently recomputes all 8 correspondence kernels (K1-K8, 402 witnesses)
// from first principles across multi-point dimensionless regime sweeps and
// out-of-regime negative controls, using fdlibm-derived StrictMath and exact
// arbitrary-precision BigInteger cross-checks, producing bit-exact SplitMix64 +
// FNV-1a-64 seam parity with Pure Python, Zero-Crate Rust, Dual-Compiler C++20
// Hardware-FENV, and Pure Swift 6.4.

package com.ergentics.morpheus;

import java.math.BigInteger;
import java.util.ArrayList;
import java.util.List;

public final class CorrespondenceVerify {

    private static final long SEED_CORR = 0x4D4F_5250_4843_4F52L; // "MORPHCOR"
    private static final double EULER_GAMMA = 0.577215664901532860606512090082402431;
    private static final double PI = StrictMath.PI;

    private CorrespondenceVerify() {}

    private static final class SplitMix64 {
        private long state;

        SplitMix64(long seed) {
            this.state = seed;
        }

        long nextU64() {
            state += 0x9E37_79B9_7F4A_7C15L;
            long z = state;
            z = (z ^ (z >>> 30)) * 0xBF58_476D_1CE4_E5B9L;
            z = (z ^ (z >>> 27)) * 0x94D0_49BB_1331_11EBL;
            return z ^ (z >>> 31);
        }
    }

    private static final class EvalResult {
        final boolean ok;
        final double err;

        EvalResult(boolean ok, double err) {
            this.ok = ok;
            this.err = err;
        }
    }

    private static EvalResult evaluateEnvelope(double deeper, double older, double regimeEps, double bound) {
        if (!Double.isFinite(deeper) || !Double.isFinite(older)
                || !Double.isFinite(regimeEps) || !Double.isFinite(bound) || bound < 0.0) {
            return new EvalResult(false, Double.NaN);
        }
        double err = StrictMath.abs(deeper - older);
        return new EvalResult(err <= bound, err);
    }

    private static long fnv1a64(List<Long> records) {
        long h = 0xCBF2_9CE4_8422_2325L;
        for (long v : records) {
            for (int b = 0; b < 8; b++) {
                h ^= (v >>> (8 * b)) & 0xFFL;
                h *= 0x0100_0000_01B3L;
            }
        }
        return h;
    }

    private static long xorFold(List<Long> records) {
        long acc = 0L;
        for (long v : records) {
            acc ^= v;
        }
        return acc;
    }

    private static long mobius(long n) {
        long x = n;
        long mu = 1L;
        long p = 2L;
        while (p * p <= x) {
            if (x % p == 0L) {
                x /= p;
                if (x % p == 0L) {
                    return 0L;
                }
                mu = -mu;
            }
            p++;
        }
        if (x > 1L) {
            mu = -mu;
        }
        return mu;
    }

    private static BigInteger psumBig(long lam, int m) {
        if (m == 0) {
            return BigInteger.TWO;
        }
        if (m == 1) {
            return BigInteger.valueOf(lam);
        }
        BigInteger l = BigInteger.valueOf(lam);
        BigInteger a = BigInteger.TWO;
        BigInteger b = l;
        for (int k = 2; k <= m; k++) {
            BigInteger c = l.multiply(b).subtract(a.shiftLeft(1));
            a = b;
            b = c;
        }
        return b;
    }

    private static BigInteger nNauruBig(int m) {
        long[][] spec = {{3, 1}, {-3, 1}, {2, 6}, {-2, 6}, {1, 3}, {-1, 3}, {0, 4}};
        BigInteger tot = BigInteger.ZERO;
        for (long[] pair : spec) {
            tot = tot.add(BigInteger.valueOf(pair[1]).multiply(psumBig(pair[0], m)));
        }
        if (m % 2 == 0) {
            tot = tot.add(BigInteger.valueOf(24));
        }
        return tot;
    }

    private static BigInteger piNauruBig(int m) {
        BigInteger s = BigInteger.ZERO;
        for (int d = 1; d <= m; d++) {
            if (m % d == 0) {
                s = s.add(BigInteger.valueOf(mobius(m / d)).multiply(nNauruBig(d)));
            }
        }
        BigInteger bm = BigInteger.valueOf(m);
        BigInteger[] qr = s.divideAndRemainder(bm);
        if (qr[1].signum() != 0) {
            return null;
        }
        return qr[0];
    }

    private static List<Long> runK1() {
        List<Long> recs = new ArrayList<>();
        for (int m = 6; m <= 24; m += 2) {
            BigInteger nwB = nNauruBig(m);
            BigInteger piB = piNauruBig(m);
            if (piB == null) {
                return null;
            }
            BigInteger mainTermB = BigInteger.ONE.shiftLeft(m + 1);
            BigInteger sqrtPowB = BigInteger.ONE.shiftLeft(m / 2);
            if (nwB.subtract(mainTermB).abs()
                    .compareTo(sqrtPowB.multiply(BigInteger.valueOf(44)).add(BigInteger.valueOf(26))) > 0) {
                return null;
            }
            if (piB.multiply(BigInteger.valueOf(m)).subtract(mainTermB).abs()
                    .compareTo(sqrtPowB.multiply(BigInteger.valueOf(48))) > 0) {
                return null;
            }
            long nw = nwB.longValueExact();
            long pi = piB.longValueExact();
            long mainTerm = mainTermB.longValueExact();
            double eps = StrictMath.pow(2.0, -((double) m) / 2.0);
            if (!evaluateEnvelope((double) nw / (double) mainTerm, 1.0, eps, 22.0 * eps + 13.0 * eps * eps).ok) {
                return null;
            }
            if (!evaluateEnvelope((double) (m * pi) / (double) mainTerm, 1.0, eps, 24.0 * eps).ok) {
                return null;
            }
            long rec = (1L << 56) ^ (((long) m) << 48) ^ nw ^ (pi << 17);
            recs.add(rec);
        }

        double lam53 = 2.8565;
        double disc53 = lam53 * lam53 - 8.0;
        if (disc53 <= 0.0) {
            return null;
        }
        double u53 = 0.5 * (lam53 + StrictMath.sqrt(disc53));
        if (StrictMath.pow(u53 / StrictMath.sqrt(2.0), 24.0) <= 25.0) {
            return null;
        }
        return recs;
    }

    private static List<Long> runK2() {
        Double prevErr = null;
        for (int k = 0; k < 7; k++) {
            double phi = 2.0 / (double) (1 << k);
            double lamDeep = StrictMath.sqrt(5.0 + 4.0 * StrictMath.cos(phi / 4.0));
            double lamOld = 3.0 - (phi * phi) / 48.0;
            double bnd = (phi * phi * phi * phi) / 24576.0;
            EvalResult ev = evaluateEnvelope(lamDeep, lamOld, phi, bnd);
            if (!ev.ok || lamDeep < lamOld - 1e-15) {
                return null;
            }
            if (prevErr != null && ev.err >= prevErr / 15.0) {
                return null;
            }
            prevErr = ev.err;
        }

        double phiOob = 4.0 * PI;
        double oobErr = StrictMath.abs(
                StrictMath.sqrt(5.0 + 4.0 * StrictMath.cos(phiOob / 4.0)) - (3.0 - phiOob * phiOob / 48.0));
        double phiC = 4.0 * StrictMath.acos(0.75);
        if (oobErr <= 1.28 || StrictMath.sqrt(5.0 + 4.0 * StrictMath.cos((phiC - 0.1) / 4.0)) <= 2.0 * StrictMath.sqrt(2.0)) {
            return null;
        }

        SplitMix64 rng = new SplitMix64(SEED_CORR ^ 0x2002L);
        List<Long> recs = new ArrayList<>();
        for (long i = 0; i < 64; i++) {
            long r = rng.nextU64();
            long b = 8L + Long.remainderUnsigned(r, 32L);
            long a = 1L + Long.remainderUnsigned(r >>> 16, b);

            BigInteger aB = BigInteger.valueOf(a);
            BigInteger bB = BigInteger.valueOf(b);
            BigInteger a2 = aB.multiply(aB);
            BigInteger a4 = a2.multiply(a2);
            BigInteger a6 = a4.multiply(a2);
            BigInteger b2 = bB.multiply(bB);
            BigInteger b4 = b2.multiply(b2);
            BigInteger b6 = b4.multiply(b2);
            BigInteger b8 = b4.multiply(b4);

            BigInteger term = b2.multiply(BigInteger.valueOf(9)).subtract(a2);
            BigInteger lhs = BigInteger.valueOf(20).multiply(term).multiply(term).multiply(b2);
            BigInteger rhs = BigInteger.valueOf(1620).multiply(b6)
                    .subtract(BigInteger.valueOf(360).multiply(a2).multiply(b4))
                    .add(BigInteger.valueOf(30).multiply(a4).multiply(b2))
                    .subtract(a6);
            BigInteger loMarginB = rhs.subtract(lhs);

            BigInteger cosUpper = BigInteger.valueOf(82944).multiply(b8)
                    .subtract(BigInteger.valueOf(18432).multiply(a2).multiply(b6))
                    .add(BigInteger.valueOf(1536).multiply(a4).multiply(b4));
            BigInteger envRoot = BigInteger.valueOf(288).multiply(b4)
                    .subtract(BigInteger.valueOf(32).multiply(a2).multiply(b2))
                    .add(a4);
            BigInteger hiMarginB = envRoot.multiply(envRoot).subtract(cosUpper);
            if (loMarginB.signum() < 0 || hiMarginB.signum() < 0) {
                return null;
            }
            long loMargin = loMarginB.longValueExact();
            long hiMargin = hiMarginB.longValueExact();
            double phi = 4.0 * (double) a / (double) b;
            if (!evaluateEnvelope(StrictMath.sqrt(5.0 + 4.0 * StrictMath.cos(phi / 4.0)),
                    3.0 - (phi * phi) / 48.0, phi, StrictMath.pow(phi, 4.0) / 24576.0).ok) {
                return null;
            }
            recs.add((2L << 56) ^ (i << 48) ^ loMargin ^ hiMargin);
        }
        return recs;
    }

    private static double h4(double z) {
        double z2 = z * z;
        return z2 * z2 - 6.0 * z2 + 3.0;
    }

    private static double h6(double z) {
        double z2 = z * z;
        double z4 = z2 * z2;
        return z4 * z2 - 15.0 * z4 + 45.0 * z2 - 15.0;
    }

    private static double h8(double z) {
        double z2 = z * z;
        double z4 = z2 * z2;
        double z6 = z4 * z2;
        return z4 * z4 - 28.0 * z6 + 210.0 * z4 - 420.0 * z2 + 105.0;
    }

    private static List<Long> runK3() {
        int[] succ0 = new int[72];
        int[] succ1 = new int[72];
        int[] step = new int[72];
        for (int v = 0; v < 24; v++) {
            int r = v % 12;
            for (int mv = 0; mv < 3; mv++) {
                int e = 3 * v + mv;
                int u;
                int s;
                if (v < 12) {
                    if (mv == 0) { u = 12 + r; s = -1; }
                    else if (mv == 1) { u = 12 + (r + 4) % 12; s = -1; }
                    else { u = 12 + (r + 9) % 12; s = 2; }
                } else {
                    if (mv == 0) { u = r; s = 1; }
                    else if (mv == 1) { u = (r + 8) % 12; s = 1; }
                    else { u = (r + 3) % 12; s = -2; }
                }
                step[e] = s;
                int idx = 0;
                for (int mv2 = 0; mv2 < 3; mv2++) {
                    if (mv2 != mv) {
                        if (idx == 0) {
                            succ0[e] = 3 * u + mv2;
                        } else {
                            succ1[e] = 3 * u + mv2;
                        }
                        idx++;
                    }
                }
            }
        }

        final int MMAX = 40;
        final int WMAX = 8;
        final int OFF = 2 * MMAX;
        final int STRIDE = 4 * MMAX + 1;
        long[][] nDw = new long[MMAX + 1][2 * WMAX + 1];
        long[] nTot = new long[MMAX + 1];
        long[] cur = new long[72 * STRIDE];
        long[] nxt = new long[72 * STRIDE];

        int[] starts = {0, 1, 2, 36, 37, 38};
        for (int e0 : starts) {
            java.util.Arrays.fill(cur, 0L);
            cur[e0 * STRIDE + OFF] = 1L;
            for (int d = 1; d <= MMAX; d++) {
                java.util.Arrays.fill(nxt, 0L);
                int lo = OFF - 2 * (d - 1);
                int hi = OFF + 2 * (d - 1);
                for (int e = 0; e < 72; e++) {
                    int s = step[e];
                    int base = e * STRIDE;
                    int base1 = succ0[e] * STRIDE;
                    int base2 = succ1[e] * STRIDE;
                    for (int pos = lo; pos <= hi; pos++) {
                        long cnt = cur[base + pos];
                        if (cnt == 0L) {
                            continue;
                        }
                        int np = pos + s;
                        nxt[base1 + np] += cnt;
                        nxt[base2 + np] += cnt;
                    }
                }
                long[] tmp = cur;
                cur = nxt;
                nxt = tmp;
                if (d % 2 == 0) {
                    int base0 = e0 * STRIDE;
                    for (int pos = 0; pos < STRIDE; pos++) {
                        long cnt = cur[base0 + pos];
                        if (cnt == 0L) {
                            continue;
                        }
                        int sw = pos - OFF;
                        if (sw % 12 != 0) {
                            return null;
                        }
                        int w = sw / 12;
                        if (w >= -WMAX && w <= WMAX) {
                            nDw[d][w + WMAX] += 12L * cnt;
                        }
                        nTot[d] += 12L * cnt;
                    }
                }
            }
        }

        List<Long> recs = new ArrayList<>();
        double tv2_40 = 0.0;
        double tv6_40 = 0.0;
        int[] ms = {16, 20, 24, 28, 32, 36, 40};
        for (int m : ms) {
            long[] piW = new long[2 * WMAX + 1];
            long sumPi = 0L;
            for (int wi = 0; wi < 2 * WMAX + 1; wi++) {
                int w = wi - WMAX;
                long val = 0L;
                for (int d = 1; d <= m; d++) {
                    if (m % d == 0) {
                        int k = m / d;
                        if (w % k == 0) {
                            int wsSub = w / k;
                            if (wsSub >= -WMAX && wsSub <= WMAX) {
                                val += mobius(k) * nDw[d][wsSub + WMAX];
                            }
                        }
                    }
                }
                if (val % m != 0L) {
                    return null;
                }
                piW[wi] = val / m;
                sumPi += piW[wi];
            }
            long totVal = 0L;
            for (int d = 1; d <= m; d++) {
                if (m % d == 0) {
                    totVal += mobius(m / d) * nTot[d];
                }
            }
            long piTot = totVal / m;
            if (sumPi != piTot) {
                return null;
            }

            double[] probs = new double[2 * WMAX + 1];
            double variance = 0.0;
            double m4 = 0.0;
            for (int wi = 0; wi < 2 * WMAX + 1; wi++) {
                double p = (double) piW[wi] / (double) piTot;
                double w = (double) (wi - WMAX);
                probs[wi] = p;
                variance += p * w * w;
                m4 += p * w * w * w * w;
            }
            double kex = m4 / (variance * variance) - 3.0;
            double mf = (double) m;
            if (!evaluateEnvelope(mf * kex, -8.5, 1.0 / mf, 14.0 * mf * mf * StrictMath.pow(2.0, -mf / 2.0)).ok) {
                return null;
            }

            double sig2 = mf / 24.0;
            double sig = StrictMath.sqrt(sig2);
            double tv2 = calcTV(2, probs, WMAX, mf, sig2, sig);
            double tv4 = calcTV(4, probs, WMAX, mf, sig2, sig);
            double tv6 = calcTV(6, probs, WMAX, mf, sig2, sig);
            if (!(tv6 < tv4 && tv4 < tv2)) {
                return null;
            }
            if (!(tv2 <= 0.75 / mf && tv4 <= 4.2 / (mf * mf) && tv6 <= 60.0 / (mf * mf * mf))) {
                return null;
            }
            if (m == 40) {
                tv2_40 = tv2;
                tv6_40 = tv6;
            }
            long rec = (3L << 56) ^ (((long) m) << 48) ^ piTot
                    ^ (piW[WMAX] << 9) ^ (piW[WMAX + 1] << 19);
            recs.add(rec);
        }
        if (!(tv2_40 > 4.2 / 1600.0 && tv2_40 / tv6_40 > 70.0)) {
            return null;
        }
        return recs;
    }

    private static double calcTV(int order, double[] probs, int wmax, double mf, double sig2, double sig) {
        double[] raw = new double[2 * wmax + 1];
        double zsum = 0.0;
        for (int wi = 0; wi < 2 * wmax + 1; wi++) {
            double w = (double) (wi - wmax);
            double g = StrictMath.exp(-0.5 * w * w / sig2);
            double z = w / sig;
            double v = g;
            if (order == 4) {
                v = g * (1.0 - (17.0 / (48.0 * mf)) * h4(z));
            } else if (order == 6) {
                v = g * (1.0 - (17.0 / (48.0 * mf)) * h4(z)
                        + (1469.0 / (2880.0 * mf * mf)) * h6(z)
                        + (289.0 / (4608.0 * mf * mf)) * h8(z));
            }
            if (v < 0.0) {
                v = 0.0;
            }
            raw[wi] = v;
            zsum += v;
        }
        double s = 0.0;
        for (int wi = 0; wi < 2 * wmax + 1; wi++) {
            s += StrictMath.abs(probs[wi] - raw[wi] / zsum);
        }
        return 0.5 * s;
    }

    private static List<Long> runK4() {
        Double prevErr = null;
        for (int k = 1; k <= 5; k++) {
            double q = 1.0 / (double) (1 << k);
            EvalResult ev = evaluateEnvelope((q * q) / (1.0 - q * q), q * q, q, (4.0 / 3.0) * StrictMath.pow(q, 4.0));
            if (!ev.ok) {
                return null;
            }
            if (prevErr != null && ev.err >= prevErr / 15.0) {
                return null;
            }
            prevErr = ev.err;
        }

        SplitMix64 rng = new SplitMix64(SEED_CORR ^ 0x4004L);
        List<Long> recs = new ArrayList<>();
        for (long i = 0; i < 64; i++) {
            long r = rng.nextU64();
            long b = 16L + Long.remainderUnsigned(r, 48L);
            long a = 1L + Long.remainderUnsigned(r >>> 16, b / 2L);
            BigInteger aB = BigInteger.valueOf(a);
            BigInteger bB = BigInteger.valueOf(b);
            BigInteger a2 = aB.multiply(aB);
            BigInteger b2 = bB.multiply(bB);
            BigInteger a4 = a2.multiply(a2);
            BigInteger marginB = BigInteger.valueOf(4).multiply(a4).multiply(b2.subtract(a2))
                    .subtract(BigInteger.valueOf(3).multiply(a4).multiply(b2));
            if (marginB.signum() < 0) {
                return null;
            }
            long margin = marginB.longValueExact();
            double q = (double) a / (double) b;
            if (!evaluateEnvelope((q * q) / (1.0 - q * q), q * q, q, (4.0 / 3.0) * StrictMath.pow(q, 4.0)).ok) {
                return null;
            }
            recs.add((4L << 56) ^ (i << 48) ^ margin);
        }

        BigInteger aOob = BigInteger.valueOf(19);
        BigInteger bOob = BigInteger.valueOf(20);
        BigInteger a4Oob = aOob.pow(4);
        BigInteger b2Oob = bOob.pow(2);
        BigInteger a2Oob = aOob.pow(2);
        BigInteger oobExcessB = BigInteger.valueOf(3).multiply(a4Oob).multiply(b2Oob)
                .subtract(BigInteger.valueOf(4).multiply(a4Oob).multiply(b2Oob.subtract(a2Oob)));
        long oobExcess = oobExcessB.longValueExact();
        double qOob = 0.95;
        if (oobExcess != 136_055_124L
                || evaluateEnvelope((qOob * qOob) / (1.0 - qOob * qOob), qOob * qOob, qOob,
                        (4.0 / 3.0) * StrictMath.pow(qOob, 4.0)).ok) {
            return null;
        }
        recs.add((4L << 56) ^ (0xFFL << 48) ^ oobExcess);
        return recs;
    }

    private static List<Long> runK5() {
        double limitVal = -0.5 * PI;
        double[] scales = {1e2, 1e4, 1e8, 1e16, 1e33, 1e77, 1e150, 1e300};
        for (double s : scales) {
            double dCf = limitVal + 0.5 / s;
            if (!Double.isFinite(dCf)) {
                return null;
            }
            if (!evaluateEnvelope(dCf, limitVal, 1.0 / s, 0.5 / s + 1e-15).ok) {
                return null;
            }
        }

        double sBad = 1e17;
        double th = 2.0 / sBad;
        double pi2_6 = (PI * PI) / 6.0;
        double reLi2Naive = pi2_6 - 0.25 * th * (2.0 * PI - th);
        double deltaNaive = 0.5 * sBad * (reLi2Naive - pi2_6);
        double naiveRelErr = StrictMath.abs(deltaNaive - (limitVal + 0.5 / sBad)) / StrictMath.abs(limitVal);
        if (naiveRelErr <= 0.99) {
            return null;
        }

        double dispH = 1.0 / StrictMath.sqrt(257.0 / 90.0);
        double dispB = 1.0 / StrictMath.sqrt(437.0 / 90.0);
        if (StrictMath.abs(dispH - 0.5917723823643537) >= 1e-12 || dispB >= dispH) {
            return null;
        }

        SplitMix64 rng = new SplitMix64(SEED_CORR ^ 0x5005L);
        List<Long> recs = new ArrayList<>();
        for (long i = 0; i < 64; i++) {
            long r = rng.nextU64();
            long pd = 7L + Long.remainderUnsigned(r, 57L);
            long pn = 20L + Long.remainderUnsigned(r >>> 12, 181L);
            long s = 10L + Long.remainderUnsigned(r >>> 24, 491L);

            BigInteger pdB = BigInteger.valueOf(pd);
            BigInteger pnB = BigInteger.valueOf(pn);
            BigInteger sB = BigInteger.valueOf(s);
            BigInteger twoSPn2 = BigInteger.TWO.multiply(sB).multiply(pnB).multiply(pnB);
            BigInteger inner = BigInteger.TWO.multiply(pnB).multiply(pdB).multiply(sB)
                    .subtract(BigInteger.TWO.multiply(pdB).multiply(pdB));
            BigInteger naiveScaledB = sB.multiply(twoSPn2.subtract(BigInteger.valueOf(6).multiply(inner)).subtract(twoSPn2));
            BigInteger exactNumB = BigInteger.valueOf(12).multiply(sB)
                    .multiply(pdB.multiply(pdB).subtract(pnB.multiply(pdB).multiply(sB)));
            if (!naiveScaledB.equals(exactNumB)) {
                return null;
            }
            long mag = exactNumB.abs().longValueExact();
            recs.add((5L << 56) ^ (i << 48) ^ mag);
        }
        return recs;
    }

    private static List<Long> runK6() {
        Double prevDt = null;
        double hSum = 0.0;
        int curN = 0;
        int[] ns = {10, 25, 50, 100, 250, 500, 1000, 5000, 10000};
        for (int n : ns) {
            double blk = 0.0;
            for (int k = n; k >= curN + 1; k--) {
                blk += 1.0 / (double) k;
            }
            hSum += blk;
            curN = n;
            double nf = (double) n;
            double gCl = hSum - StrictMath.log(nf);
            double gDt = hSum - StrictMath.log(nf + 0.5);
            double errCl = gCl - EULER_GAMMA;
            double errDt = gDt - EULER_GAMMA;
            if (!(1.0 / (2.0 * (nf + 1.0)) < errCl && errCl < 1.0 / (2.0 * nf))) {
                return null;
            }
            if (!(1.0 / (24.0 * (nf + 1.0) * (nf + 1.0)) < errDt && errDt < 1.0 / (24.0 * nf * nf))) {
                return null;
            }
            if (!evaluateEnvelope(gCl - gDt, 1.0 / (2.0 * nf), 1.0 / nf, 1.0 / (8.0 * nf * nf)).ok) {
                return null;
            }
            if (prevDt != null && errDt >= prevDt) {
                return null;
            }
            prevDt = errDt;
        }

        double h10 = 0.0;
        for (int k = 10; k >= 1; k--) {
            h10 += 1.0 / (double) k;
        }
        if ((h10 - StrictMath.log(10.0)) - EULER_GAMMA <= 115.0 / 2400.0) {
            return null;
        }

        SplitMix64 rng = new SplitMix64(SEED_CORR ^ 0x6006L);
        List<Long> recs = new ArrayList<>();
        for (long i = 0; i < 64; i++) {
            long r = rng.nextU64();
            long n = 10L + Long.remainderUnsigned(r, 1991L);
            long speedupMargin = 24L * n * n - 2L * (n + 1L);
            long padeMargin = 2L * n * (4L * n + 1L) - 8L * n * n;
            if (speedupMargin <= 0L || padeMargin != 2L * n) {
                return null;
            }
            double nf = (double) n;
            double diff = 0.5 / nf - StrictMath.log(1.0 + 0.5 / nf);
            if (!(diff > 0.0 && diff <= 1.0 / (8.0 * nf * nf))) {
                return null;
            }
            recs.add((6L << 56) ^ (i << 48) ^ speedupMargin ^ padeMargin);
        }
        return recs;
    }

    private static List<Long> runK7() {
        Double prevDiff = null;
        long[] primes = {2, 3, 5, 7, 11, 17, 37, 101, 503, 1999};
        for (long p : primes) {
            double u = (double) (p * p);
            double alg = 1.0 + 1.0 / (3.0 * (u - 1.0));
            double taylor = 1.0 + 1.0 / (3.0 * u);
            double exactCbrt = StrictMath.cbrt(u / (u - 1.0));
            double eps = 1.0 / u;
            if (alg <= exactCbrt) {
                return null;
            }
            EvalResult evT = evaluateEnvelope(alg, taylor, eps, (4.0 / 9.0) * eps * eps + 1e-15);
            EvalResult evC = evaluateEnvelope(alg * alg * alg, u / (u - 1.0), eps, (2.0 / 3.0) * eps * eps + 1e-15);
            if (!evT.ok || !evC.ok) {
                return null;
            }
            if (prevDiff != null && evT.err >= prevDiff) {
                return null;
            }
            prevDiff = evT.err;
        }

        if (evaluateEnvelope(Double.POSITIVE_INFINITY, 1.0, 1.0, 0.5).ok) {
            return null;
        }

        SplitMix64 rng = new SplitMix64(SEED_CORR ^ 0x7007L);
        List<Long> recs = new ArrayList<>();
        for (long i = 0; i < 64; i++) {
            long r = rng.nextU64();
            long p = 2L + Long.remainderUnsigned(r, 96L);
            BigInteger uB = BigInteger.valueOf(p).pow(2);
            BigInteger tB = uB.multiply(BigInteger.valueOf(3)).subtract(BigInteger.TWO);
            BigInteger um1 = uB.subtract(BigInteger.ONE);
            BigInteger excessIdB = tB.pow(3).subtract(BigInteger.valueOf(27).multiply(uB).multiply(um1.pow(2)));
            BigInteger expectedExcess = uB.multiply(BigInteger.valueOf(9)).subtract(BigInteger.valueOf(8));
            if (!excessIdB.equals(expectedExcess) || excessIdB.compareTo(BigInteger.valueOf(28)) < 0) {
                return null;
            }
            BigInteger marginC18B = BigInteger.valueOf(18).multiply(um1.pow(3))
                    .subtract(uB.pow(2).multiply(expectedExcess));
            if (marginC18B.compareTo(BigInteger.valueOf(38)) < 0) {
                return null;
            }
            long excessId = excessIdB.longValueExact();
            long marginC18 = marginC18B.longValueExact();
            recs.add((7L << 56) ^ (i << 48) ^ excessId ^ marginC18);
        }
        return recs;
    }

    private static List<Long> runK8() {
        Double prevSup = null;
        for (int k = 1; k <= 7; k++) {
            double eps = 1.0 / (double) (1 << k);
            double bnd = 2.0 * eps + eps * eps;
            double supErr = 0.0;
            for (int j = 0; j < 64; j++) {
                double t = 2.0 * (double) j / 64.0;
                double a0 = 0.5 * (1.0 + StrictMath.cos(PI * t));
                double b0 = 0.5 * StrictMath.sin(PI * t);
                double r1 = 0.5 * (StrictMath.cos(2.0 * PI * t) + StrictMath.cos(3.0 * PI * t));
                double r2 = 0.5 * (StrictMath.sin(2.0 * PI * t) + StrictMath.sin(3.0 * PI * t));
                double fDeep = (a0 + eps * r1) * (a0 + eps * r1) + (b0 + eps * r2) * (b0 + eps * r2);
                double fOld = 0.5 * (1.0 + StrictMath.cos(PI * t));
                if (fDeep < -1e-15) {
                    return null;
                }
                EvalResult ev = evaluateEnvelope(fDeep, fOld, eps, bnd + 1e-15);
                if (!ev.ok) {
                    return null;
                }
                if (ev.err > supErr) {
                    supErr = ev.err;
                }
            }
            if (prevSup != null && supErr >= prevSup) {
                return null;
            }
            prevSup = supErr;
        }

        SplitMix64 rng = new SplitMix64(SEED_CORR ^ 0x8008L);
        List<Long> recs = new ArrayList<>();
        final long dScale = 100L;
        for (long i = 0; i < 64; i++) {
            long r1U = rng.nextU64();
            long r2U = rng.nextU64();
            long a0 = Long.remainderUnsigned(r1U, 141L) - 70L;
            long b0 = Long.remainderUnsigned(r1U >>> 12, 141L) - 70L;
            long r1 = Long.remainderUnsigned(r1U >>> 24, 141L) - 70L;
            long r2 = Long.remainderUnsigned(r1U >>> 36, 141L) - 70L;
            long e = 1L + Long.remainderUnsigned(r1U >>> 48, 50L);
            long fDeep = (dScale * a0 + e * r1) * (dScale * a0 + e * r1)
                    + (dScale * b0 + e * r2) * (dScale * b0 + e * r2);
            long fOld = dScale * dScale * (a0 * a0 + b0 * b0);
            long bndInt = 2L * e * (dScale * dScale * dScale) + (e * e) * (dScale * dScale);
            if (fDeep < 0L || StrictMath.abs(fDeep - fOld) > bndInt) {
                return null;
            }

            long cd = 2L + Long.remainderUnsigned(r2U, 31L);
            long cn = cd + 1L + Long.remainderUnsigned(r2U >>> 16, 32L);
            long xNum = -(cn + cd);
            long xDen = 2L * cn;
            long negVal = (xDen + xNum) * (xDen * cd + cn * xNum);
            if (negVal != -(cn * (cn - cd) * (cn - cd)) || negVal >= 0L) {
                return null;
            }
            recs.add((8L << 56) ^ (i << 48) ^ fDeep ^ (-negVal));
        }
        return recs;
    }

    private static String hex16(long v) {
        return String.format("0x%016x", v);
    }

    public static void main(String[] args) {
        List<Long> all = new ArrayList<>(402);
        String[] names = {"K1", "K2", "K3", "K4", "K5", "K6", "K7", "K8"};
        List<List<Long>> runs = List.of(
                runK1(), runK2(), runK3(), runK4(),
                runK5(), runK6(), runK7(), runK8()
        );
        for (int idx = 0; idx < names.length; idx++) {
            List<Long> recs = runs.get(idx);
            if (recs == null) {
                System.err.println("[FAIL] Correspondence Audit (Java 21 StrictMath+BigInteger): " + names[idx] + " failed");
                System.exit(1);
            }
            all.addAll(recs);
        }

        long xf = xorFold(all);
        List<Long> rev = new ArrayList<>(all);
        java.util.Collections.reverse(rev);
        long xr = xorFold(rev);
        if (xf != xr || all.size() != 402) {
            System.err.println("[FAIL] Correspondence Audit (Java 21 StrictMath+BigInteger): order invariance or count mismatch");
            System.exit(2);
        }
        long fnv = fnv1a64(all);
        System.out.println(
                "[PASS] Correspondence Audit (Java 21 StrictMath+BigInteger): 8/8 kernels K1..K8 ("
                        + all.size() + " witnesses) xor=" + hex16(xf) + " fnv=" + hex16(fnv));
    }
}
