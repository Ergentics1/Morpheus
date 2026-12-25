#!/usr/bin/env python3
# Copyright (c) 2026 Ergentics LLC. All rights reserved.
# Author: Ashton Wilson (Ergentics, LLC)
# Released under Apache License 2.0 as described in the file LICENSE-APACHE.
# SPDX-License-Identifier: Apache-2.0
"""First-Principles Mathematical Pillar Coherence & Structural Self-Audit (M1-M5).

Zero external dependencies (Python 3.12+ standard library only). Independently
recomputes Paper #18's Five-Pillar analytical constants and enforces five
mathematical invariants (M1-M5) across manuscript LaTeX, C++20 hardware FENV
oracles, and calibration data, backed by 1 positive + 5 negative synthetic
controls so no gate can silently regress into a stub.

Usage:
    python3 -W error tests/integrity_lanes/math_coherence.py --self-test
"""

from __future__ import annotations

import math
import pathlib
import re
import sys
from typing import List, Tuple

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent

# Canonical unmodified 18-system cohort (mechanism 0..5, domain 0..2, w_g, y_g)
COHORT_18: Tuple[Tuple[int, int, int, float], ...] = (
    (0, 0, 12, 4.25), (1, 0, 15, 3.85), (2, 0, 10, 5.10),
    (3, 0, 16, 7.40), (4, 0, 16, 3.15), (5, 0, 14, 2.35),
    (0, 1, 16, 4.60), (1, 1, 20, 4.10), (2, 1, 18, 5.35),
    (3, 1, 17, 7.75), (4, 1, 12, 2.95), (5, 1, 13, 2.15),
    (0, 2, 14, 4.40), (1, 2, 15, 3.95), (2, 2, 12, 5.05),
    (3, 2, 17, 7.90), (4, 2, 12, 3.10), (5, 2, 18, 2.45),
)


def _det_nxn(mat: List[List[float]]) -> float:
    """Exact Gaussian-elimination determinant with partial pivoting."""
    n = len(mat)
    a = [row[:] for row in mat]
    sign = 1.0
    for i in range(n):
        piv = max(range(i, n), key=lambda r: abs(a[r][i]))
        if abs(a[piv][i]) < 1e-15:
            return 0.0
        if piv != i:
            a[i], a[piv] = a[piv], a[i]
            sign = -sign
        for r in range(i + 1, n):
            fac = a[r][i] / a[i][i]
            for c in range(i, n):
                a[r][c] -= fac * a[i][c]
    det = sign
    for i in range(n):
        det *= a[i][i]
    return det


def _inv_nxn(mat: List[List[float]]) -> List[List[float]]:
    """Gauss-Jordan inversion for small nonsingular square matrices."""
    n = len(mat)
    aug = [mat[i][:] + [1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for i in range(n):
        piv = max(range(i, n), key=lambda r: abs(aug[r][i]))
        if abs(aug[piv][i]) < 1e-15:
            raise ValueError("Singular matrix")
        aug[i], aug[piv] = aug[piv], aug[i]
        div = aug[i][i]
        aug[i] = [v / div for v in aug[i]]
        for r in range(n):
            if r != i:
                fac = aug[r][i]
                aug[r] = [aug[r][c] - fac * aug[i][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def _corr_matrix(cols: List[List[float]]) -> List[List[float]]:
    p = len(cols)
    n = len(cols[0])
    means = [sum(c) / n for c in cols]
    sds = [math.sqrt(sum((v - m) ** 2 for v in c)) for c, m in zip(cols, means)]
    out = [[0.0] * p for _ in range(p)]
    for i in range(p):
        for j in range(p):
            cov = sum((cols[i][k] - means[i]) * (cols[j][k] - means[j]) for k in range(n))
            out[i][j] = cov / (sds[i] * sds[j])
    return out


def _escoufier_rv(x_rows: List[List[float]], y_rows: List[List[float]], standardize: bool) -> float:
    """Compute true data-Gram Escoufier RV(X, Y) = tr(XX^T YY^T) / sqrt(tr((XX^T)^2) tr((YY^T)^2))."""
    n = len(x_rows)
    px, py = len(x_rows[0]), len(y_rows[0])

    def prep(rows: List[List[float]], p: int) -> List[List[float]]:
        cols = [[rows[r][c] for r in range(n)] for c in range(p)]
        out_cols = []
        for col in cols:
            mu = sum(col) / n
            centered = [v - mu for v in col]
            if standardize:
                sd = math.sqrt(sum(v * v for v in centered))
                centered = [v / sd for v in centered]
            out_cols.append(centered)
        return [[out_cols[c][r] for c in range(p)] for r in range(n)]

    xm, ym = prep(x_rows, px), prep(y_rows, py)

    def gram(m: List[List[float]]) -> List[List[float]]:
        return [
            [sum(m[i][k] * m[j][k] for k in range(len(m[0]))) for j in range(n)]
            for i in range(n)
        ]

    gx, gy = gram(xm), gram(ym)
    num = sum(gx[i][j] * gy[i][j] for i in range(n) for j in range(n))
    dx = sum(gx[i][j] * gx[i][j] for i in range(n) for j in range(n))
    dy = sum(gy[i][j] * gy[i][j] for i in range(n) for j in range(n))
    return num / math.sqrt(dx * dy)


def _compute_first_principles_witnesses() -> Tuple[bool, str]:
    """Independently verify M1-M5 numerical & structural laws from first principles."""
    # M1: Cohort 6-stratum summaries -> rank(R_6) <= 5 (det = 0), det(R_4) > 0, cos_F != R_V
    w_s, mu_s, q_s, y1_s, y2_s, y3_s = [], [], [], [], [], []
    for m_idx in range(6):
        rows = [(d, w, y) for m, d, w, y in COHORT_18 if m == m_idx]
        ws = float(sum(w for _, w, _ in rows))
        mus = sum(w * y for _, w, y in rows) / ws
        qs = sum(w * (y - mus) ** 2 for _, w, y in rows)
        by_d = {d: y for d, _, y in rows}
        w_s.append(ws)
        mu_s.append(mus)
        q_s.append(qs)
        y1_s.append(by_d[0])
        y2_s.append(by_d[1])
        y3_s.append(by_d[2])

    r6 = _corr_matrix([w_s, mu_s, q_s, y1_s, y2_s, y3_s])
    if abs(_det_nxn(r6)) > 1e-12:
        return False, f"M1 algebra violation: 6x6 sample correlation on n=6 must be singular, got det={_det_nxn(r6)}"

    r4 = _corr_matrix([w_s, mu_s, q_s, y2_s])
    det4 = _det_nxn(r4)
    if not (2.97e-4 < det4 < 2.99e-4):
        return False, f"M1 det(R_4) drift: {det4}"
    om4 = _inv_nxn(r4)
    r4_part = [
        [1.0 if i == j else -om4[i][j] / math.sqrt(om4[i][i] * om4[j][j]) for j in range(4)]
        for i in range(4)
    ]
    if not (r4[0][1] > 0.391 and r4_part[0][1] < -0.245):
        return False, f"M1 sign reversal (W_s, mu_s) drift: {r4[0][1]} -> {r4_part[0][1]}"
    if not (r4[2][3] > 0.864 and r4_part[2][3] < -0.663):
        return False, f"M1 sign reversal (Q_s, y_II) drift: {r4[2][3]} -> {r4_part[2][3]}"
    cos_f = sum(r4[i][j] * r4_part[i][j] for i in range(4) for j in range(4)) / math.sqrt(
        sum(r4[i][j] ** 2 for i in range(4) for j in range(4))
        * sum(r4_part[i][j] ** 2 for i in range(4) for j in range(4))
    )
    x_blk = [[w_s[i], mu_s[i], q_s[i]] for i in range(6)]
    y_blk = [[y1_s[i], y2_s[i], y3_s[i]] for i in range(6)]
    rv_std = _escoufier_rv(x_blk, y_blk, standardize=True)
    rv_cent = _escoufier_rv(x_blk, y_blk, standardize=False)
    if not (abs(cos_f - 0.706456) < 1e-5 and abs(rv_std - 0.829331) < 1e-5 and abs(rv_cent - 0.320402) < 1e-5):
        return False, f"M1 cos_F/RV drift: cos_F={cos_f}, rv_std={rv_std}, rv_cent={rv_cent}"

    # M2: Bryuno continued-fraction vs unshifted & shifted dyadic factor-of-2 parity
    fib = [0, 1]
    for _ in range(75):
        fib.append(fib[-1] + fib[-2])
    b_phi = sum(math.log(fib[k + 2]) / fib[k + 1] for k in range(70))
    s_k2 = sum((2.0 ** (-k)) * math.log(fib[k + 2]) for k in range(70))
    s_k3 = sum((2.0 ** (-k)) * math.log(fib[k + 3]) for k in range(70))
    if not (
        abs(b_phi - 3.286129701) < 1e-8
        and abs(s_k2 - 1.142713578) < 1e-8
        and abs(s_k3 - 2.285427155) < 1e-8
        and abs(s_k3 / s_k2 - 2.0) < 1e-12
    ):
        return False, f"M2 Bryuno parity drift: B={b_phi}, s_k2={s_k2}, s_k3={s_k3}"

    # M3: Exact Stokes discontinuity 4*pi*e^{-4}
    stokes = 4.0 * math.pi * math.exp(-4.0)
    if abs(stokes - 0.230161106314603) > 1e-12:
        return False, f"M3 Stokes drift: {stokes}"

    # M4: S^3 coexact Sobolev constant via Euler even-zeta & forced Beltrami threshold M0
    c_s3 = math.sqrt((15.0 - math.pi ** 2) / 270.0)
    m0 = (2.0 * math.pi ** 2) ** (-0.5)
    r_stab = (0.5 - m0) / c_s3
    if not (abs(c_s3 - 0.137845802) < 1e-8 and abs(r_stab - 1.994409) < 1e-6):
        return False, f"M4 S^3 Sobolev/Beltrami drift: C={c_s3}, R={r_stab}"

    # M5: Exact Table 3 pooled DerSimonian-Laird weight sum = 5.3932
    w_all = [float(w) for _, _, w, _ in COHORT_18]
    y_all = [y for _, _, _, y in COHORT_18]
    w_tot = sum(w_all)
    mu_fe = sum(w * y for w, y in zip(w_all, y_all)) / w_tot
    q_tot = sum(w * (y - mu_fe) ** 2 for w, y in zip(w_all, y_all))
    c_scale = w_tot - sum(w * w for w in w_all) / w_tot
    tau2_dl = (q_tot - 17.0) / c_scale
    w_star_sum = sum(1.0 / (1.0 / w + tau2_dl) for w in w_all)
    if abs(w_star_sum - 5.3931882188) > 1e-6:
        return False, f"M5 pooled DL weight sum drift: {w_star_sum}"

    return True, "M1-M5 analytical laws OK"


def check_manuscript_math_coherence(tex_text: str, cpp_text: str = "") -> List[str]:
    """Enforce M1-M5 mathematical truth invariants on Paper #18 LaTeX and C++20 oracle text."""
    errs: List[str] = []

    # M1: Reject 6x6 correlation inversion / Escoufier RV conflation with 0.706456
    if re.search(r"R_V\s*=\s*0\.706456|Escoufier\s+\$?R_V\s*=\s*0\.7065", tex_text):
        errs.append("M1: conflates matrix cosine cos_F=0.706456 with data-Gram Escoufier R_V (0.829331)")
    if "cos_F" not in tex_text or "0.829331" not in tex_text or r"\operatorname{rank}(\mathbf{R}_6)" not in tex_text:
        errs.append("M1: missing explicit rank(R_6) <= 5 boundary, cos_F=0.706456, or R_V^std=0.829331")

    # M2: Reject unshifted dyadic Bryuno index misattribution (2^{-k} ln F_{k+2} = 2.285427)
    if re.search(r"2\^\{-k\}\s*\\ln\s*F_\{k\+2\}\s*=\s*2\.285", tex_text):
        errs.append("M2: unshifted sum 2^{-k} ln F_{k+2} equals 1.142714, not 2.285427 (factor-of-2 index error)")
    if "1.142713578" not in tex_text or "2.285427155" not in tex_text:
        errs.append("M2: missing both unshifted (1.142713578) and shifted (2.285427155) dyadic Bryuno baselines")

    # M3: Reject stale Stokes jump 0.23016115; require exact 0.23016111 (4*pi*e^{-4})
    if "0.23016115" in tex_text:
        errs.append("M3: stale Stokes jump 0.23016115 in .tex (exact 4*pi*e^{-4} = 0.23016111)")
    if "0.23016111" not in tex_text:
        errs.append("M3: missing exact 8-digit Stokes jump 0.23016111 in .tex")
    if cpp_text and "0.23016115" in cpp_text:
        errs.append("M3: stale Stokes jump 0.23016115 in C++20 fenv_oracle.cpp")

    # M4: Reject Basel--Apery misattribution for zeta(2)/zeta(4); require forced Hodge-Laplacian nu > M_0
    if re.search(r"Basel--Ap\\'ery|Basel--Apéry|Basel--Apery", tex_text):
        errs.append("M4: misattributes Euler even-zeta difference zeta(2)-zeta(4) to Apery")
    if r"\mathbf{f} = \nu\lambda^2\bar{\mathbf{u}}" not in tex_text or "0.225079" not in tex_text:
        errs.append("M4: missing forced Hodge-Laplacian convention or nu > M_0 = 0.225079 threshold")

    # M5: Require Pillar V auxiliary precision sums, self-contained dataset table, and exact 5.3932 pooled weight sum
    for sym in (r"W_{00}^{\mathcal{C}}", r"W_{11}^{\mathcal{C}}", "S_{v0}", "S_{v1}", "tab:p5_dataset", "5.3932"):
        if sym not in tex_text:
            errs.append(f"M5: missing required Pillar V / Table 3 mathematical definition `{sym}`")

    return errs


def run_self_test() -> Tuple[bool, str]:
    """Verify M1-M5 live numerical laws plus 1 positive + 5 negative synthetic controls."""
    ok_fp, msg_fp = _compute_first_principles_witnesses()
    if not ok_fp:
        return False, msg_fp

    good_tex = (
        r"\operatorname{rank}(\mathbf{R}_6) \le 5; \cos_F = 0.706456; R_V^{\mathrm{std}} = 0.829331; "
        r"\sum 2^{-k}\ln F_{k+2} = 1.142713578; \sum 2^{-k}\ln F_{k+3} = 2.285427155; "
        r"\Delta_{\mathrm{Stokes}} = 0.23016111; \mathbf{f} = \nu\lambda^2\bar{\mathbf{u}}; M_0 = 0.225079; "
        r"W_{00}^{\mathcal{C}}, W_{11}^{\mathcal{C}}, S_{v0}, S_{v1}, \label{tab:p5_dataset}, \mathbf{5.3932}"
    )
    if check_manuscript_math_coherence(good_tex, "0.2301611063"):
        return False, f"Positive control failed: {check_manuscript_math_coherence(good_tex, '0.2301611063')}"

    negatives = [
        ("M1_rv_conflation", good_tex + " Escoufier R_V = 0.706456", "0.2301611063"),
        ("M2_bryuno_index", good_tex.replace("1.142713578", "2.285427"), "0.2301611063"),
        ("M3_stokes_stale", good_tex, "0.23016115"),
        ("M4_apery_misattrib", good_tex + r" exact Basel--Ap\'ery telescoping sum", "0.2301611063"),
        ("M5_missing_dataset", good_tex.replace("tab:p5_dataset", "tab:other"), "0.2301611063"),
    ]
    for label, bad_tex, bad_cpp in negatives:
        if not check_manuscript_math_coherence(bad_tex, bad_cpp):
            return False, f"Negative control {label} failed to trigger"

    return True, "M1-M5 first-principles laws + 1+5 synthetic math controls OK"


def verify_math_pillar_coherence() -> Tuple[bool, str]:
    """Run M1-M5 synthetic self-test and live Paper #18 manuscript/oracle audit."""
    ok_st, msg_st = run_self_test()
    if not ok_st:
        return False, msg_st

    tex_path = ROOT / "papers/horizon_dynamics_meta_analysis/paper/horizon_dynamics_meta_analysis.tex"
    cpp_path = ROOT / "papers/horizon_dynamics_meta_analysis/cpp/fenv_oracle.cpp"
    if not tex_path.is_file() or not cpp_path.is_file():
        return False, "Missing Paper #18 .tex or C++20 fenv_oracle.cpp"

    errs = check_manuscript_math_coherence(
        tex_path.read_text(encoding="utf-8"),
        cpp_path.read_text(encoding="utf-8"),
    )
    if errs:
        return False, "; ".join(errs[:5])
    return True, "5/5 Math Pillar Coherence checks (M1-M5 + 1+5 controls)"


if __name__ == "__main__":
    if "--self-test" in sys.argv:
        ok, detail = run_self_test()
    else:
        ok, detail = verify_math_pillar_coherence()
    print(f"[{'PASS' if ok else 'FAIL'}] math_coherence: {detail}")
    sys.exit(0 if ok else 1)
