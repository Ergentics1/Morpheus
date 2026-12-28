# Intersection-First Primal–Dual Flatness, Time-Reversal Symmetry, and Rank-Barrier Geometry in Discrete-Time Control

**Edition:** Edition 3 (`v1.26.0`, `PRISMA-Math v1.5` + APA 7th)  
**Author:** Ashton Wilson (Ergentics, LLC)  
**Date:** December 27, 2026  
**Rights:** © 2026 Ergentics, LLC. All rights reserved.  
**MSC (2020):** Primary 93B27, 93C55; Secondary 93B05, 93B18, 68V15  

---

## Abstract

We present a self-contained Edition 3 monograph on forward-, backward-, and two-sided difference-flatness for smooth submersive discrete-time systems $x^+ = f(x, u)$. Under APA 7th and **`PRISMA-Math v1.5`** (`80 -> 68 -> 56 -> 45` primary sources, `1934–2026`, `18` errata `ERR-01`–`ERR-18`), we prove **12 unifying theorems** covering **14 governing laws** (`G-01`–`G-14`) and **10 falsifiable hypotheses** (`H1`–`H10`):

1. **Intersection-First Primal–Dual Closure & Defect 1 Refutation (Theorems 1–2, `H1`):** Refutes un-intersected Lie closure on $x_1^+ = x_2,\ x_2^+ = x_1 + u + u^3$ ($\mathcal{L}_w(\mathrm{d}x_1) = 6u\,\mathrm{d}u \notin P_0$, `100%` false-negative collapse) and proves exact intersection-first duality $D_k^\perp = \mathfrak{I}_K(P_k) = P_k + \overline{P_k \cap K^\perp}^K$ (crediting Kolar et al., 2025, Algorithm 15).
2. **Kalman–Brunovský Ceiling & Universal Pushforward Ascent Horizon (Theorem 3, `H5`, `H6a`/`H6b`):** Establishes sharp multi-input LTI ceiling $\kappa_{\max} \le n - m + 1$ (`512/512` exact $\mathbb{Q}$ plants, `385` sharp hits, `163/163` invertible time-reversal symmetry), universal nonlinear ascent $r \le n - r_u + 1$, and redundant-input refutation of $r \le n - m + 1$ (`(3,2)`, $r_u = 1$, $r = 3 > 2$).
3. **Shift-Window Conservation, Lifting Inverses, & Kolar `(3,2)` Global Calculus (Theorems 4–5):** Proves bidirectional endpoint kernel conservation, block lower-triangular inverses, Proposition 12 rank conservation, and global non-projectability $[\partial_{u_2}, v_1] = -\partial_{x_2} \notin E_0 + K$ including at equilibrium $x_1 = 0$.
4. **Sharpness Axes, Time-Reversal Symmetry, Draft II Refutation, & Parametric Curved Axis 4 (Theorems 6–8, `H2`–`H3`):** Proves constant-rank Axis 3 replacement ($x_1^+ = x_1 + x_2^2 - 1$), universal SFL and single-input time-reversal symmetry, constructive refutation of Draft II (4.1) via $w_0 \in D_0$ and forward-flat inversion (`25,000` trials), and parametric curved Axis 4 family $f_\lambda$ ($\det \partial_x f_\lambda \equiv +1$, $D_0 \equiv \{0\}$ via minor $-4\lambda^2 s^3 \neq 0$, smooth Citardauq backward-flatness, `50,000` trials).
5. **Quartic Rank-Barrier Geometry, Smooth Citardauq Continuation Across $Y_2 = -1$, & Chart Boundary $\lambda_c = 1/16$ (Theorem 9, `H7`, `ERR-16`):** Proves $2\lambda^2 t(1+t)^3 = 1$, cleared-integer bracket $p(1,4) = -6 < 0 < 251{,}222 = p(13,50)$, $R_{\max}^{\mathrm{bwd}}(0; 1) = 0.437308625 < 1/\sqrt{2}$, smooth Citardauq inverse $u_2 = 2(Y_2^- - Y_1)/(1 + \sqrt{\Delta})$ across $Y_2 = -1$ (no pole), unrestricted global fold disk $\rho_{\mathrm{fold}}(\lambda) = (\sqrt{4\lambda^2 + 2\lambda} - 2\lambda)/(4\lambda)$ for all $\lambda > 0$ with $\lambda_c = 1/16$ marking solely positive-fiber chart crossing $\rho_{\mathrm{fold}} = 1$, verified over `100,000` `E3` runs (`1.6M` steps, Clopper–Pearson 95% CIs) and `10,000` `E3b` smooth-crossing runs at $(\lambda = 1/32, \rho = 1.25)$ (`16,068` negative-fiber steps, `8` exact $Y_2 = -1$ hits, max res `6.66e-16`).
6. **Swap-Duality, Strictly Two-Sided `(6,4)`, & Citardauq $\varepsilon$-Coupling Singular Perturbation (Theorem 10, `H4`, `H10`):** Establishes exact swap-duality $\mathfrak{J}_{E_0}$ (`3 -> 2 -> 0`, crediting Kolar et al., 2026, Algorithm 9), decoupled direct-sum dual stalls ($7 < 10$ forward, $3 > 0$ backward), and discontinuous forward-flat collapse $(2,2) \to (0,3)$ smoothly across $y_4 = -1$ under arbitrary $+\varepsilon x_4$ ($\varepsilon \neq 0$, `25,000` trials, max res `2.10e-17`).
7. **Universal `(L+1, 2)` Prolongation Scaling & Orthogonal Staircase Conditioning (Theorems 11–12, `H8`–`H9`):** Proves $\mathfrak{h}_{\mathrm{prol}}(L) = L - 1$ into balanced $(L, L)$ Brunovský chains (refuting $q \le 2$), and proves orthogonal Kalman invariance ($\kappa_F^{(5)} \equiv 1.0$, `0/12` QR fails) versus unimodular Jordan shear $O(p^8)$ blowup (`453.65 -> 9.01e9`, `5/12` MGS-QR rank collapses for $p \ge 8$).

## Scope-Stratified Verification Summary (`54` Lean 4 Proofs + `24` Paired Controls)

- **Mathlib4 Analytic & Linear-Algebra Suite (`v4.36.0`):** `14` theorems (`10` complete, `4` explicitly marked partial under disclosed dimension or algebraic hypotheses; `[propext, Classical.choice, Quot.sound]`, `0 sorryAx`).
- **Choice-Free Constructive Lean 4 Core (`4.36.0`, Zero Mathlib):** `40/40` algebraic and dimensional theorems (`6` `[]`, `3` `[propext]`, `31` `[propext, Quot.sound]`, `0 Classical.choice`, `0 sorryAx`).
- **Four Independent Exact/Interval Computational Implementations:** `0` discrepancies across `512` rational linear plants, `300,000` nonlinear trials, `1.76M` trajectory steps (`E3` + `E3b`), exact Clopper–Pearson 95% CIs, and `24` live paired positive/negative mutation controls (`TP = 24, TN = 24, FP = 0, FN = 0, MCC = 1.000`, $C_{\mathrm{cal}} = 1.00$).

See [`discrete_time_flatness.pdf`](paper/discrete_time_flatness.pdf) for the full 24-page APA 7th + `PRISMA-Math v1.5` monograph, 10 visually verified pure-vector `%PDF-1.4` figures, 5 structured tables, and 45 primary-source references.
