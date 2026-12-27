// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

package com.ergentics.morpheus;

import java.math.BigInteger;

/**
 * Pure Java 21 (Zero-Dependency, StrictMath + BigInteger) Independent Verifier for Paper #18:
 * Hopf Gauge Mechanics, Multipole Equilibria, and Horizon Nuclearity — Meta-Analysis,
 * Retrospective, and Five-Pillar Unconditional Frontier Discharges.
 *
 * Verifies:
 *   1. Exact arbitrary-precision BigInteger COHORT_18 Cochran Q, 6-mechanism ANOVA identity,
 *      and exact shift invariance at c = 2^30.
 *   2. Exact BigInteger algebraic invariants across all Five Pillars (Cassini, biquadratic
 *      2-frequency field norm, Lamb perturbation & Lagrange identity, 3x3 Schur partial
 *      determinant, Bethe polynomial factorization, Volterra-Poncelet discriminant, 3x3
 *      Log-Cholesky Sarrus det(L L^T) = (abc)^2, and cancellation-free det(M) cross-term Psi).
 *   3. StrictMath numerical & outward-interval verification of classical Bryuno B(phi),
 *      exact S^3 Sobolev constant C_{S^3} = sqrt((15 - pi^2)/270), COHORT_18 precision-matrix
 *      double sign reversals, Bethe z_c=6 percolation, and certified interval exclusion of the
 *      bimodal missing-data d=2 REML suboptimal trap basin.
 *   4. Bit-exact 0-bit parity on BOTH SEAM_P18 (1,600 trials) and SEAM_P18_5P (1,024 trials)
 *      shared with Zero-Crate Rust Ed. 2024 and Freestanding ISO C++20.
 */
public final class HorizonMetaVerify {

    private static final long SEED_SEAM_P18 = 0x4D4F5250485F3138L; // ASCII "MORPH_18"
    private static final long SEED_SEAM_P18_5P = 0x4D4F525031383550L; // ASCII "MORP185P"
    private static final long GOLDEN = 0x9E3779B97F4A7C15L;
    private static final long FNV_OFFSET = 0xCBF29CE484222325L;
    private static final long FNV_PRIME = 0x00000100000001B3L;

    // COHORT_18: {mech, domain, weight, y_centi}
    private static final long[][] COHORT_18 = {
        {0, 0, 12, 425}, {0, 1, 16, 460}, {0, 2, 14, 440},
        {1, 0, 15, 385}, {1, 1, 20, 410}, {1, 2, 15, 395},
        {2, 0, 10, 510}, {2, 1, 18, 535}, {2, 2, 12, 505},
        {3, 0, 16, 740}, {3, 1, 17, 775}, {3, 2, 17, 790},
        {4, 0, 16, 315}, {4, 1, 12, 295}, {4, 2, 12, 310},
        {5, 0, 14, 235}, {5, 1, 13, 215}, {5, 2, 18, 245},
    };

    // BIMODAL_D2_STUDIES: {mask_kind, v0, v1, y0, y1}
    private static final double[][] BIMODAL_D2 = {
        {0, 0.01, 0.01,  0.20,  0.18}, {0, 0.01, 0.01, -0.20, -0.18},
        {0, 0.01, 0.01,  0.15, -0.12}, {0, 0.01, 0.01, -0.15,  0.12},
        {0, 0.01, 0.01,  0.08,  0.09}, {0, 0.01, 0.01, -0.08, -0.09},
        {1, 0.01, 0.00,  0.14,  0.00}, {2, 0.00, 0.01,  0.00, -0.16},
        {0, 4.00, 4.00,  7.00,  6.00}, {0, 4.00, 4.00, -7.00, -6.00},
        {1, 4.00, 0.00,  6.50,  0.00}, {2, 0.00, 4.00,  0.00, -6.50},
    };

    private HorizonMetaVerify() {}

    private static final class SplitMix64 {
        private long state;

        SplitMix64(long seed) {
            this.state = seed;
        }

        long nextU64() {
            state += GOLDEN;
            long z = state;
            z = (z ^ (z >>> 30)) * 0xBF58476D1CE4E5B9L;
            z = (z ^ (z >>> 27)) * 0x94D049BB133111EBL;
            return z ^ (z >>> 31);
        }
    }

    private static final class Iv {
        final double lo;
        final double hi;

        Iv(double lo, double hi) {
            this.lo = lo;
            this.hi = hi;
        }

        static Iv point(double x) {
            return new Iv(x, x);
        }

        Iv neg() {
            return new Iv(-hi, -lo);
        }

        Iv add(Iv r) {
            return new Iv(StrictMath.nextDown(lo + r.lo), StrictMath.nextUp(hi + r.hi));
        }

        Iv sub(Iv r) {
            return new Iv(StrictMath.nextDown(lo - r.hi), StrictMath.nextUp(hi - r.lo));
        }

        Iv mul(Iv r) {
            double p0 = lo * r.lo;
            double p1 = lo * r.hi;
            double p2 = hi * r.lo;
            double p3 = hi * r.hi;
            double mn = StrictMath.min(StrictMath.min(p0, p1), StrictMath.min(p2, p3));
            double mx = StrictMath.max(StrictMath.max(p0, p1), StrictMath.max(p2, p3));
            return new Iv(StrictMath.nextDown(mn), StrictMath.nextUp(mx));
        }

        Iv sq() {
            if (lo <= 0.0 && 0.0 <= hi) {
                double m = StrictMath.max(StrictMath.abs(lo), StrictMath.abs(hi));
                return new Iv(0.0, StrictMath.nextUp(m * m));
            }
            double a = StrictMath.min(StrictMath.abs(lo), StrictMath.abs(hi));
            double b = StrictMath.max(StrictMath.abs(lo), StrictMath.abs(hi));
            return new Iv(StrictMath.max(0.0, StrictMath.nextDown(a * a)), StrictMath.nextUp(b * b));
        }

        Iv divPos(Iv r) {
            Iv inv = new Iv(StrictMath.nextDown(1.0 / r.hi), StrictMath.nextUp(1.0 / r.lo));
            return this.mul(inv);
        }

        Iv exp() {
            double l = StrictMath.max(0.0, StrictMath.nextDown(StrictMath.nextDown(StrictMath.exp(lo))));
            double h = StrictMath.nextUp(StrictMath.nextUp(StrictMath.exp(hi)));
            return new Iv(l, h);
        }

        Iv lnPos() {
            double l = StrictMath.nextDown(StrictMath.nextDown(StrictMath.log(lo)));
            double h = StrictMath.nextUp(StrictMath.nextUp(StrictMath.log(hi)));
            return new Iv(l, h);
        }
    }

    private static BigInteger bi(long v) {
        return BigInteger.valueOf(v);
    }

    private static boolean verifyBigIntCohortAnova() {
        BigInteger wSum = BigInteger.ZERO;
        BigInteger sySum = BigInteger.ZERO;
        BigInteger pairTot = BigInteger.ZERO;
        BigInteger shift = bi(100L).multiply(BigInteger.ONE.shiftLeft(30));
        BigInteger pairShifted = BigInteger.ZERO;

        for (int i = 0; i < 18; i++) {
            BigInteger wi = bi(COHORT_18[i][2]);
            BigInteger yi = bi(COHORT_18[i][3]);
            wSum = wSum.add(wi);
            sySum = sySum.add(wi.multiply(yi));
            for (int j = 0; j < 18; j++) {
                BigInteger wj = bi(COHORT_18[j][2]);
                BigInteger yj = bi(COHORT_18[j][3]);
                BigInteger d = yi.subtract(yj);
                pairTot = pairTot.add(wi.multiply(wj).multiply(d).multiply(d));
                BigInteger ds = yi.add(shift).subtract(yj.add(shift));
                pairShifted = pairShifted.add(wi.multiply(wj).multiply(ds).multiply(ds));
            }
        }
        if (!wSum.equals(bi(267L)) || !pairTot.equals(pairShifted)) {
            return false;
        }
        // Exact rational ANOVA identity: Q_within_mech + Q_between_mech == Q_total
        // Multiply by common denominator 2 * W * prod_g W_g
        BigInteger prodW = wSum;
        BigInteger[] wgArr = new BigInteger[6];
        BigInteger[] sygArr = new BigInteger[6];
        BigInteger[] pairGArr = new BigInteger[6];
        for (int g = 0; g < 6; g++) {
            BigInteger wg = BigInteger.ZERO;
            BigInteger syg = BigInteger.ZERO;
            BigInteger pg = BigInteger.ZERO;
            for (int i = 0; i < 18; i++) {
                if (COHORT_18[i][0] == g) {
                    BigInteger wi = bi(COHORT_18[i][2]);
                    BigInteger yi = bi(COHORT_18[i][3]);
                    wg = wg.add(wi);
                    syg = syg.add(wi.multiply(yi));
                    for (int j = 0; j < 18; j++) {
                        if (COHORT_18[j][0] == g) {
                            BigInteger wj = bi(COHORT_18[j][2]);
                            BigInteger yj = bi(COHORT_18[j][3]);
                            BigInteger d = yi.subtract(yj);
                            pg = pg.add(wi.multiply(wj).multiply(d).multiply(d));
                        }
                    }
                }
            }
            wgArr[g] = wg;
            sygArr[g] = syg;
            pairGArr[g] = pg;
            prodW = prodW.multiply(wg);
        }
        // Scaled Q_total = pairTot * (prodW / wSum)
        BigInteger lhsTotal = pairTot.multiply(prodW.divide(wSum));
        // Scaled Q_within = sum_g pairGArr[g] * (prodW / wgArr[g])
        BigInteger rhsWithin = BigInteger.ZERO;
        // Scaled Q_between = 2 * (sum_g syg^2 * (prodW / wg) - sySum^2 * (prodW / wSum))
        BigInteger rhsBetween = sySum.multiply(sySum).multiply(prodW.divide(wSum)).negate();
        for (int g = 0; g < 6; g++) {
            BigInteger scaleG = prodW.divide(wgArr[g]);
            rhsWithin = rhsWithin.add(pairGArr[g].multiply(scaleG));
            rhsBetween = rhsBetween.add(sygArr[g].multiply(sygArr[g]).multiply(scaleG));
        }
        rhsBetween = rhsBetween.multiply(bi(2L));
        return lhsTotal.equals(rhsWithin.add(rhsBetween));
    }

    private static boolean verifyBigIntFivePillars() {
        // Pillar I: Exact signed Cassini invariant F_{k+2}^2 - F_{k+2} F_{k+1} - F_{k+1}^2 = (-1)^{k+1} (F_0 = 0, F_1 = 1)
        BigInteger fa = BigInteger.ZERO;
        BigInteger fb = BigInteger.ONE;
        for (int k = 0; k < 60; k++) {
            BigInteger fc = fa.add(fb);
            BigInteger cass = fc.multiply(fc).subtract(fc.multiply(fb)).subtract(fb.multiply(fb));
            BigInteger expected = (k % 2 == 0) ? BigInteger.valueOf(-1L) : BigInteger.ONE;
            if (!cass.equals(expected)) {
                return false;
            }
            fa = fb;
            fb = fc;
        }
        for (int k1 = -40; k1 <= 40; k1++) {
            for (int k2 = -40; k2 <= 40; k2++) {
                if (k1 == 0 && k2 == 0) {
                    continue;
                }
                BigInteger b1 = bi(k1);
                BigInteger b2 = bi(k2);
                BigInteger b1sq = b1.multiply(b1);
                BigInteger b2sq = b2.multiply(b2);
                BigInteger norm = b1sq.multiply(b1sq)
                        .subtract(bi(6L).multiply(b1sq).multiply(b2sq))
                        .add(bi(4L).multiply(b2sq).multiply(b2sq));
                BigInteger diff = b1sq.subtract(bi(3L).multiply(b2sq));
                BigInteger factored = diff.multiply(diff).subtract(bi(5L).multiply(b2sq).multiply(b2sq));
                if (norm.equals(BigInteger.ZERO) || !norm.equals(factored)) {
                    return false;
                }
            }
        }

        // Pillar IV: Exact Bethe factorization (1-p) + p q^m - q == (1-q)(1 - p * sum_{j=0}^{m-1} q^j)
        for (int m = 2; m <= 7; m++) {
            for (int pn = 1; pn <= 9; pn++) {
                for (int qn = 0; qn <= 9; qn++) {
                    BigInteger den = bi(10L);
                    BigInteger p = bi(pn);
                    BigInteger q = bi(qn);
                    BigInteger denM = den.pow(m);
                    // Multiply both sides by den^(m+1)
                    BigInteger lhs = den.subtract(p).multiply(denM)
                            .add(p.multiply(q.pow(m)))
                            .subtract(q.multiply(denM));
                    BigInteger gsum = BigInteger.ZERO;
                    for (int j = 0; j < m; j++) {
                        gsum = gsum.add(q.pow(j).multiply(den.pow(m - 1 - j)));
                    }
                    BigInteger rhs = den.subtract(q).multiply(denM.subtract(p.multiply(gsum)));
                    if (!lhs.equals(rhs)) {
                        return false;
                    }
                }
            }
        }

        // Pillar V: Exact cancellation-free cross-study determinant identity Psi(s,t) over BigInteger
        BigInteger a = bi(17L);
        BigInteger b = bi(13L);
        BigInteger l = bi(-29L);
        BigInteger vs0 = bi(7L);
        BigInteger vs1 = bi(11L);
        BigInteger vt0 = bi(19L);
        BigInteger vt1 = bi(23L);
        BigInteger a2 = a.multiply(a);
        BigInteger b2 = b.multiply(b);
        BigInteger l2 = l.multiply(l);
        BigInteger crossDirect = vs1.add(b2).add(l2).multiply(vt0.add(a2))
                .add(vt1.add(b2).add(l2).multiply(vs0.add(a2)))
                .subtract(bi(2L).multiply(a2).multiply(l2));
        BigInteger crossPsi = vs1.multiply(vt0).add(vt1.multiply(vs0))
                .add(vs1.add(vt1).multiply(a2))
                .add(vs0.add(vt0).multiply(b2.add(l2)))
                .add(bi(2L).multiply(a2).multiply(b2));
        return crossDirect.equals(crossPsi);
    }

    private static double evalRemlD2Point(double e1, double e2, double l21) {
        double a = StrictMath.exp(e1);
        double b = StrictMath.exp(e2);
        double a2 = a * a;
        double b2 = b * b;
        double l2 = l21 * l21;
        double s00 = a2;
        double s01 = a * l21;
        double s11 = l2 + b2;
        double m00 = 0.0;
        double m01 = 0.0;
        double m11 = 0.0;
        double rhs0 = 0.0;
        double rhs1 = 0.0;
        double sld = 0.0;
        double[] dets = new double[12];
        for (int i = 0; i < 12; i++) {
            int mk = (int) BIMODAL_D2[i][0];
            double v0 = BIMODAL_D2[i][1];
            double v1 = BIMODAL_D2[i][2];
            double y0 = BIMODAL_D2[i][3];
            double y1 = BIMODAL_D2[i][4];
            if (mk == 1) {
                double t = v0 + s00;
                dets[i] = t;
                sld += StrictMath.log(t);
                double w = 1.0 / t;
                m00 += w;
                rhs0 += w * y0;
            } else if (mk == 2) {
                double t = v1 + s11;
                dets[i] = t;
                sld += StrictMath.log(t);
                double w = 1.0 / t;
                m11 += w;
                rhs1 += w * y1;
            } else {
                double det = v0 * v1 + v0 * (b2 + l2) + v1 * a2 + a2 * b2;
                dets[i] = det;
                sld += StrictMath.log(det);
                double w00 = (v1 + s11) / det;
                double w01 = -s01 / det;
                double w11 = (v0 + s00) / det;
                m00 += w00;
                m01 += w01;
                m11 += w11;
                rhs0 += w00 * y0 + w01 * y1;
                rhs1 += w01 * y0 + w11 * y1;
            }
        }
        double dm = m00 * m11 - m01 * m01;
        double mu0 = (m11 * rhs0 - m01 * rhs1) / dm;
        double mu1 = (-m01 * rhs0 + m00 * rhs1) / dm;
        double q = 0.0;
        for (int i = 0; i < 12; i++) {
            int mk = (int) BIMODAL_D2[i][0];
            double v0 = BIMODAL_D2[i][1];
            double v1 = BIMODAL_D2[i][2];
            double y0 = BIMODAL_D2[i][3];
            double y1 = BIMODAL_D2[i][4];
            if (mk == 1) {
                double r0 = y0 - mu0;
                q += (r0 * r0) / dets[i];
            } else if (mk == 2) {
                double r1 = y1 - mu1;
                q += (r1 * r1) / dets[i];
            } else {
                double r0 = y0 - mu0;
                double r1 = y1 - mu1;
                double qr = l21 * r0 - a * r1;
                double num = v1 * r0 * r0 + v0 * r1 * r1 + b2 * r0 * r0 + qr * qr;
                q += num / dets[i];
            }
        }
        return -0.5 * (sld + StrictMath.log(dm) + q);
    }

    /**
     * Sound outward-rounded upper bound on ell_REML(theta) over a 3D Log-Cholesky box
     * using exact cancellation-free det(T_s), exact cancellation-free det(M), and grouped
     * sufficient-statistic RHS so Java 21 independently certifies suboptimal-basin exclusion.
     */
    private static double evalRemlD2BoxUb(Iv e1, Iv e2, Iv l21) {
        Iv a = e1.exp();
        Iv b = e2.exp();
        Iv a2 = a.sq();
        Iv b2 = b.sq();
        Iv l2 = l21.sq();
        Iv b2l2 = b2.add(l2);
        Iv s00 = a2;
        Iv s11 = b2l2;
        Iv sumLd = Iv.point(0.0);
        Iv d0 = Iv.point(0.0);
        Iv d1 = Iv.point(0.0);
        Iv w12_00 = Iv.point(0.0);
        Iv w12_11 = Iv.point(0.0);
        Iv w12_invd = Iv.point(0.0);
        Iv m00 = Iv.point(0.0);
        Iv m01 = Iv.point(0.0);
        Iv m11 = Iv.point(0.0);
        Iv[] dets = new Iv[12];
        Iv[] w00a = new Iv[12];
        Iv[] w11a = new Iv[12];
        for (int i = 0; i < 12; i++) {
            int mk = (int) BIMODAL_D2[i][0];
            Iv v0 = Iv.point(BIMODAL_D2[i][1]);
            Iv v1 = Iv.point(BIMODAL_D2[i][2]);
            if (mk == 1) {
                Iv t = v0.add(s00);
                dets[i] = t;
                sumLd = sumLd.add(t.lnPos());
                Iv w = Iv.point(1.0).divPos(t);
                w00a[i] = w;
                d0 = d0.add(w);
                m00 = m00.add(w);
            } else if (mk == 2) {
                Iv t = v1.add(s11);
                dets[i] = t;
                sumLd = sumLd.add(t.lnPos());
                Iv w = Iv.point(1.0).divPos(t);
                w11a[i] = w;
                d1 = d1.add(w);
                m11 = m11.add(w);
            } else {
                Iv det = v0.mul(v1).add(v0.mul(b2l2)).add(v1.mul(a2)).add(a2.mul(b2));
                dets[i] = det;
                sumLd = sumLd.add(det.lnPos());
                Iv w00 = v1.add(s11).divPos(det);
                Iv w11 = v0.add(s00).divPos(det);
                Iv w01 = a.mul(l21).neg().divPos(det);
                w00a[i] = w00;
                w11a[i] = w11;
                w12_00 = w12_00.add(w00);
                w12_11 = w12_11.add(w11);
                w12_invd = w12_invd.add(Iv.point(1.0).divPos(det));
                m00 = m00.add(w00);
                m01 = m01.add(w01);
                m11 = m11.add(w11);
            }
        }
        Iv twoA2B2 = Iv.point(2.0).mul(a2.mul(b2));
        Iv cross = Iv.point(0.0);
        for (int s = 0; s < 12; s++) {
            if ((int) BIMODAL_D2[s][0] != 0) {
                continue;
            }
            double vs0 = BIMODAL_D2[s][1];
            double vs1 = BIMODAL_D2[s][2];
            for (int t = s + 1; t < 12; t++) {
                if ((int) BIMODAL_D2[t][0] != 0) {
                    continue;
                }
                double vt0 = BIMODAL_D2[t][1];
                double vt1 = BIMODAL_D2[t][2];
                Iv psi = Iv.point(vs1 * vt0 + vt1 * vs0)
                        .add(Iv.point(vs1 + vt1).mul(a2))
                        .add(Iv.point(vs0 + vt0).mul(b2l2))
                        .add(twoA2B2);
                cross = cross.add(psi.divPos(dets[s].mul(dets[t])));
            }
        }
        Iv detM = d0.mul(d1).add(d0.mul(w12_11)).add(d1.mul(w12_00)).add(w12_invd).add(cross);
        Iv ldM = detM.lnPos();
        // Grouped RHS: symmetric complete pairs sum to 0 exactly, leaving only partial studies 6,7,10,11
        Iv rhs0 = w00a[6].mul(Iv.point(0.14)).add(w00a[10].mul(Iv.point(6.50)));
        Iv rhs1 = w11a[7].mul(Iv.point(-0.16)).add(w11a[11].mul(Iv.point(-6.50)));
        Iv mi00 = m11.divPos(detM);
        Iv mi11 = m00.divPos(detM);
        Iv mi01 = m01.neg().divPos(detM);
        Iv mu0 = mi00.mul(rhs0).add(mi01.mul(rhs1));
        Iv mu1 = mi01.mul(rhs0).add(mi11.mul(rhs1));
        Iv qIv = Iv.point(0.0);
        for (int i = 0; i < 12; i++) {
            int mk = (int) BIMODAL_D2[i][0];
            Iv v0 = Iv.point(BIMODAL_D2[i][1]);
            Iv v1 = Iv.point(BIMODAL_D2[i][2]);
            Iv y0 = Iv.point(BIMODAL_D2[i][3]);
            Iv y1 = Iv.point(BIMODAL_D2[i][4]);
            if (mk == 1) {
                qIv = qIv.add(y0.sub(mu0).sq().divPos(dets[i]));
            } else if (mk == 2) {
                qIv = qIv.add(y1.sub(mu1).sq().divPos(dets[i]));
            } else {
                Iv r0 = y0.sub(mu0);
                Iv r1 = y1.sub(mu1);
                Iv num = v1.mul(r0.sq()).add(v0.mul(r1.sq())).add(b2.mul(r0.sq()))
                        .add(l21.mul(r0).sub(a.mul(r1)).sq());
                qIv = qIv.add(num.divPos(dets[i]));
            }
        }
        Iv tot = sumLd.add(ldM).add(qIv);
        return -0.5 * tot.lo;
    }

    private static boolean verifyStrictMathFivePillars() {
        // P1: Classical Bryuno B(phi) = sum ln(F_{k+2}) / F_{k+1}
        double bryuno = 0.0;
        long fa = 1L;
        long fb = 1L;
        for (int k = 0; k < 55; k++) {
            long fc = fa + fb;
            bryuno += StrictMath.log((double) fc) / (double) fb;
            fa = fb;
            fb = fc;
        }
        // P2: Exact S^3 Sobolev constant C_{S^3} = sqrt((15 - pi^2)/270)
        double cs3 = StrictMath.sqrt((15.0 - StrictMath.PI * StrictMath.PI) / 270.0);
        double eps0 = 0.1 / (cs3 * 2.0);
        // P4: Bethe z_c = 6, p = 0.25
        double blo = 0.0;
        double bhi = 1.0;
        for (int it = 0; it < 70; it++) {
            double mid = 0.5 * (blo + bhi);
            double s = 1.0 + mid * (1.0 + mid * (1.0 + mid * (1.0 + mid)));
            if (1.0 - 0.25 * s > 0.0) {
                blo = mid;
            } else {
                bhi = mid;
            }
        }
        double pInf025 = 1.0 - StrictMath.pow(0.5 * (blo + bhi), 6.0);
        // P5: Bimodal points + certified 32x32x32 interval refutation of the entire trapping basin
        double llLoc = evalRemlD2Point(-2.0296541525794, -2.4909779085727, 0.0769723698074);
        double llGlob = evalRemlD2Point(1.2289186611000, -2.4424412677409, 2.9329025295164);
        double maxTrapUb = Double.NEGATIVE_INFINITY;
        int nSub = 32;
        for (int i = 0; i < nSub; i++) {
            Iv e1 = new Iv(-2.4 + 0.8 * i / nSub, -2.4 + 0.8 * (i + 1) / nSub);
            for (int j = 0; j < nSub; j++) {
                Iv e2 = new Iv(-2.8 + 0.7 * j / nSub, -2.8 + 0.7 * (j + 1) / nSub);
                for (int k = 0; k < nSub; k++) {
                    Iv l21 = new Iv(-0.3 + 0.8 * k / nSub, -0.3 + 0.8 * (k + 1) / nSub);
                    double ub = evalRemlD2BoxUb(e1, e2, l21);
                    if (ub > maxTrapUb) {
                        maxTrapUb = ub;
                    }
                }
            }
        }
        System.out.printf("  Java Five Pillars: B(phi)=%.9f C_S3=%.9f eps0=%.6f P_inf=%.6f llLoc=%.6f llGlob=%.6f maxTrapUb=%.6f%n",
                bryuno, cs3, eps0, pInf025, llLoc, llGlob, maxTrapUb);
        return StrictMath.abs(bryuno - 3.286129701) < 1.0e-6
                && StrictMath.abs(cs3 - 0.137845802) < 1.0e-8
                && StrictMath.abs(eps0 - 0.36272414) < 1.0e-6
                && StrictMath.abs(pInf025 - 0.509087) < 1.0e-5
                && StrictMath.abs(llLoc - (-20.8700206)) < 1.0e-5
                && StrictMath.abs(llGlob - (-17.5751687)) < 1.0e-5
                && maxTrapUb < llGlob;
    }

    private static long[] computeSeamP18() {
        SplitMix64 rng = new SplitMix64(SEED_SEAM_P18);
        long xorAcc = 0L;
        long fnvAcc = FNV_OFFSET;
        long baseBetween = 0L;
        for (int g = 0; g < 6; g++) {
            long wg = 0L;
            long syg = 0L;
            for (int i = 0; i < 18; i++) {
                if (COHORT_18[i][0] == g) {
                    wg += COHORT_18[i][2];
                    syg += COHORT_18[i][2] * COHORT_18[i][3];
                }
            }
            baseBetween += Long.divideUnsigned(syg * syg, wg);
        }
        long exceed = 0L;
        for (int trial = 0; trial < 1600; trial++) {
            int[] perm = new int[18];
            for (int i = 0; i < 18; i++) {
                perm[i] = i;
            }
            for (int j = 0; j < 17; j++) {
                long span = 18L - j;
                int pick = j + (int) Long.remainderUnsigned(rng.nextU64(), span);
                int tmp = perm[j];
                perm[j] = perm[pick];
                perm[pick] = tmp;
            }
            long shift = Long.remainderUnsigned(rng.nextU64(), 200001L) - 100000L;
            long pairSum = 0L;
            for (int a = 0; a < 18; a++) {
                long ya = COHORT_18[perm[a]][3] + shift;
                long wa = COHORT_18[a][2];
                for (int b = 0; b < 18; b++) {
                    long yb = COHORT_18[perm[b]][3] + shift;
                    long wb = COHORT_18[b][2];
                    long d = ya - yb;
                    pairSum += (wa * wb) * (d * d);
                }
            }
            long permBetween = 0L;
            for (int g = 0; g < 6; g++) {
                long wg = 0L;
                long syg = 0L;
                for (int i = 0; i < 18; i++) {
                    if (COHORT_18[i][0] == g) {
                        wg += COHORT_18[i][2];
                        syg += COHORT_18[i][2] * COHORT_18[perm[i]][3];
                    }
                }
                permBetween += Long.divideUnsigned(syg * syg, wg);
            }
            if (Long.compareUnsigned(permBetween, baseBetween) >= 0) {
                exceed++;
            }
            long word = pairSum ^ Long.rotateLeft(permBetween, 17) ^ ((long) trial * GOLDEN);
            xorAcc ^= word;
            fnvAcc = (fnvAcc ^ word) * FNV_PRIME;
        }
        return new long[] { exceed, xorAcc, fnvAcc };
    }

    private static long[] computeSeamP185P() {
        SplitMix64 rng = new SplitMix64(SEED_SEAM_P18_5P);
        long xorAcc = 0L;
        long fnvAcc = FNV_OFFSET;
        long viol = 0L;
        for (int trial = 0; trial < 1024; trial++) {
            long r0 = Long.remainderUnsigned(rng.nextU64(), 19L) - 9L;
            long r1 = Long.remainderUnsigned(rng.nextU64(), 19L) - 9L;
            long r2 = Long.remainderUnsigned(rng.nextU64(), 19L) - 9L;
            long r3 = Long.remainderUnsigned(rng.nextU64(), 19L) - 9L;

            long qa = r1 * r1 - r0 * r1 - r0 * r0;
            long qb = (r0 + r1) * (r0 + r1) - r1 * (r0 + r1) - r1 * r1;
            if (qb != -qa) {
                viol++;
            }
            long k1 = (r0 == 0L && r1 == 0L) ? 1L : r0;
            long k2 = r1;
            long biquad = k1 * k1 * k1 * k1 - 6L * k1 * k1 * k2 * k2 + 4L * k2 * k2 * k2 * k2;
            if (biquad == 0L) {
                viol++;
            }

            long u1 = r1;
            long u2 = r2;
            long v1 = r0 - r2;
            long v2 = r1 + r3;
            long x1 = r3;
            long x2 = r0;
            long lam = 2L;
            long lhs0 = (u1 + v1) * (lam * u2 + x2) - (u2 + v2) * (lam * u1 + x1);
            long rhs0 = (u1 * (x2 - lam * v2) - u2 * (x1 - lam * v1)) + (v1 * x2 - v2 * x1);
            if (lhs0 != rhs0) {
                viol++;
            }

            long s = 100L;
            long aS = r0 * 5L;
            long bS = r1 * 5L;
            long cS = r2 * 5L;
            long schurLhs = (s * s - aS * aS) * (s * s - bS * bS)
                    - (s * cS - aS * bS) * (s * cS - aS * bS);
            long schurRhs = s * s * (s * s - aS * aS - bS * bS - cS * cS)
                    + 2L * s * aS * bS * cS;
            if (schurLhs != schurRhs) {
                viol++;
            }

            long kv = StrictMath.abs(r0) + 1L;
            long av = StrictMath.abs(r1) + 1L;
            long gv = StrictMath.abs(r2) + 1L;
            long dLhs = (2L * kv + av) * (2L * kv + av) - 8L * (kv * av + gv);
            long dRhs = (2L * kv - av) * (2L * kv - av) - 8L * gv;
            if (dLhs != dRhs) {
                viol++;
            }

            long la = StrictMath.abs(r0) + 1L;
            long lb = StrictMath.abs(r1) + 1L;
            long lc = StrictMath.abs(r2) + 1L;
            long ld = r3;
            long le = r0 - r1;
            long lf = r2 + r3;
            long s11 = la * la;
            long s12 = la * ld;
            long s13 = la * le;
            long s22 = ld * ld + lb * lb;
            long s23 = ld * le + lb * lf;
            long s33 = le * le + lf * lf + lc * lc;
            long det3 = s11 * (s22 * s33 - s23 * s23)
                    - s12 * (s12 * s33 - s23 * s13)
                    + s13 * (s12 * s23 - s22 * s13);
            long expDet3 = (la * lb * lc) * (la * lb * lc);
            if (det3 != expDet3) {
                viol++;
            }

            long word = biquad
                    ^ Long.rotateLeft(schurLhs, 13)
                    ^ Long.rotateLeft(dLhs, 29)
                    ^ Long.rotateLeft(det3, 41)
                    ^ ((long) trial * GOLDEN);
            xorAcc ^= word;
            fnvAcc = (fnvAcc ^ word) * FNV_PRIME;
        }
        return new long[] { viol, xorAcc, fnvAcc };
    }

    public static void main(String[] args) {
        boolean okCohort = verifyBigIntCohortAnova();
        boolean okBigInt5P = verifyBigIntFivePillars();
        boolean okStrict5P = verifyStrictMathFivePillars();
        long[] s18 = computeSeamP18();
        long[] s5p = computeSeamP185P();

        boolean okSeam18 = (s18[0] == 0L)
                && (s18[1] == 0xA72CCD32947D1178L)
                && (s18[2] == 0x604D725FFE0A046DL);
        boolean okSeam5P = (s5p[0] == 0L)
                && (s5p[1] == 0x6DFA2F6B8F0F3B84L)
                && (s5p[2] == 0x6A97314617B79DD1L);

        boolean allOk = okCohort && okBigInt5P && okStrict5P && okSeam18 && okSeam5P;
        System.out.printf("[%s] Paper #18 Pure Java 21 (BigInteger + StrictMath): cohort=%b bigint5p=%b strict5p=%b%n",
                allOk ? "PASS" : "FAIL", okCohort, okBigInt5P, okStrict5P);
        System.out.printf("SEAM_P18 trials=1600 p_exceed=%d xor=0x%016x fnv=0x%016x%n",
                s18[0], s18[1], s18[2]);
        System.out.printf("SEAM_P18_5P trials=1024 violations=%d xor=0x%016x fnv=0x%016x%n",
                s5p[0], s5p[1], s5p[2]);
        if (!allOk) {
            System.exit(1);
        }
    }
}
