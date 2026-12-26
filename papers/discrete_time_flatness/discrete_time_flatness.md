# Intersection-First Primal–Dual Flatness, Time-Reversal Symmetry, and Certified Geometry in Discrete-Time Control

**Edition:** Edition 2 (`v1.20.0`, `PRISMA-M v1.0` + APA 7th)  
**Author:** Ashton Wilson (Ergentics, LLC)  
**Date:** December 26, 2026  
**Rights:** © 2026 Ergentics, LLC. All rights reserved.  
**MSC (2020):** Primary 93B27, 93C55; Secondary 93B05, 93B18, 68V15  

---

## Abstract

We present a self-contained geometric, algebraic, and formally verified Edition 2 monograph on forward-, backward-, and two-sided difference-flatness for smooth submersive discrete-time control systems $x^+ = f(x, u)$, building upon the upstream machine-checked discharge of Kolar–Schöberl–Diwold (`google-deepmind/formal-papers` PR `#103`, `9` modular Lean 4 files, `405` declarations, `0 sorryAx`). Conducted under APA 7th reporting standards (American Psychological Association, 2020) and **`PRISMA-M v1.0`** (Wilson, 2026, extending Page et al., 2021a, 2021b; `78` records screened through `66` and `54` to `47` verified primary sources from `1960` to `2026`, reconciling `15` errata `ERR-01`–`ERR-15`), this monograph proves **12 unifying theorems** covering **14 governing laws** (`G-01`–`G-14`) and discharges **10 falsifiable hypotheses** (`H1`–`H10`):

1. **Intersection-First Primal–Dual Closure & Defect 1 Refutation (Theorems 1–2, `H1`):** Refutes un-intersected Lie closure on $x_1^+ = x_2,\ x_2^+ = x_1 + u + u^3$ ($\mathcal{L}_w(\mathrm{d}x_1) = 6u\,\mathrm{d}u \notin P_0$, `100%` false-negative collapse) and proves exact intersection-first duality $D_k^\perp = \mathfrak{I}_K(P_k) = P_k + \overline{P_k \cap K^\perp}^K$ (crediting Kolar et al., 2025, Algorithm 15).
2. **Kalman–Brunovský Ceiling & Universal Pushforward Ascent Horizon (Theorem 3, `H5`, `H6a`/`H6b`):** Establishes sharp multi-input LTI ceiling $\kappa_{\max} \le n - m + 1$ (`512/512` exact $\mathbb{Q}$ plants, `385` sharp hits, `163/163` invertible time-reversal symmetry), universal nonlinear ascent $r \le n - r_u + 1$, and redundant-input refutation of $r \le n - m + 1$ (`(3,2)`, $r_u = 1$, $r = 3 > 2$).
3. **Shift-Window Conservation, Lifting Inverses, & Kolar `(3,2)` Global Calculus (Theorems 4–5):** Proves bidirectional endpoint kernel conservation, block lower-triangular inverses, Proposition 12 rank conservation, and global non-projectability $[\partial_{u_2}, v_1] = -\partial_{x_2} \notin E_0 + K$ including at equilibrium $x_1 = 0$.
4. **Sharpness Axes, Time-Reversal Symmetry, Draft II Refutation, & Parametric Curved Axis 4 (Theorems 6–8, `H2`–`H3`):** Proves constant-rank Axis 3 replacement ($x_1^+ = x_1 + x_2^2 - 1$), universal SFL and single-input time-reversal symmetry, constructive refutation of Draft II (4.1) via $w_0 \in D_0$ and forward-flat inversion (`25,000` trials), and parametric curved Axis 4 family $f_\lambda$ ($\det \partial_x f_\lambda \equiv +1$, $D_0 \equiv \{0\}$ via minor $-4\lambda^2 s^3 \neq 0$, exact backward-flatness, `50,000` trials).
5. **Quartic Rank-Barrier Geometry & Exact $\lambda_c = 1/16$ Phase Transition (Theorem 9, `H7`):** Proves $2\lambda^2 t(1+t)^3 = 1$, cleared-integer bracket $p(1,4) = -6 < 0 < 251{,}222 = p(13,50)$, $R_{\max}^{\mathrm{bwd}}(0; 1) = 0.437308625 < 1/\sqrt{2}$, and sharp pole-vs-fold transition $\rho_{\mathrm{fold}}(\lambda) < 1 \iff \lambda > 1/16$, verified over `100,000` 16-step trajectories (`1.6M` steps: `100.0% -> 2.42%`).
6. **Swap-Duality, Strictly Two-Sided `(6,4)`, & $\varepsilon$-Coupling Singular Perturbation (Theorem 10, `H4`, `H10`):** Establishes exact swap-duality $\mathfrak{J}_{E_0}$ (`3 -> 2 -> 0`, crediting Kolar et al., 2026, Algorithm 9), decoupled direct-sum dual stalls ($7 < 10$ forward, $3 > 0$ backward), and discontinuous forward-flat collapse $(2,2) \to (0,3)$ under arbitrary $+\varepsilon x_4$ ($\varepsilon \neq 0$, `25,000` trials, max res `9.20e-17`).
7. **Universal `(L+1, 2)` Prolongation Scaling & Orthogonal Staircase Conditioning (Theorems 11–12, `H8`–`H9`):** Proves $\mathfrak{h}_{\mathrm{prol}}(L) = L - 1$ into balanced $(L, L)$ Brunovský chains (refuting $q \le 2$), and proves orthogonal Kalman invariance ($\kappa_F^{(5)} \equiv 1.0$, `0/12` QR fails) versus unimodular Jordan shear $O(p^8)$ blowup (`453.65 -> 9.01e9`, `5/12` MGS-QR rank collapses for $p \ge 8$).

## Six-Plane Verification Summary

- **Plane 1 (Pure Lean 4.36.0, Zero Mathlib):** `40/40` choice-free theorems (`6` `[]`, `3` `[propext]`, `31` `[propext, Quot.sound]`, `0 Classical.choice`, `0 sorryAx`).
- **Plane 2 (Mathlib4 `v4.36.0`, 3-Kernel Comparator):** `14/14` universally quantified real-vector-space, matrix, Fréchet-calculus, and square-root theorems (`[propext, Classical.choice, Quot.sound]`, accepted across Lean 4.36.0, `nanoda_bin`, and `con-ron` inside `bwrap`, dual-language Gate `F8` PASS; Palomar status: self-assessed / staged / unregistered).
- **Plane 3 (Morpheus `.mph` `L4_Sealed`):** `16/16` LCF-sealed universal certificates (`DiscreteTimeFlatnessP20`, `xor=0xf8aae9e1fe6aef78`, `fnv=0xafd250227f7e34ad`, `291/291` TauCeti PASS).
- **Computational Planes (Rust Ed. 2024 = Freestanding C++20 `g++/clang++` = Pure Java 21 = Pure Python 3.12):** `0`-bit drift on Edition 1 `SEAM_P20=0x66b6f489d9ee080c` and Edition 2 `SEAM_P20_ED2=0x478874ac22963c6d` (`512` exact $\mathbb{Q}$ LTI plants, `300,000` nonlinear trials, `1.6M` `E3` steps, `16/16` live adversarial traps).

See [`discrete_time_flatness.pdf`](paper/discrete_time_flatness.pdf) for the full 22-page APA 7th + `PRISMA-M v1.0` monograph, 10 visually verified pure-vector `%PDF-1.4` figures, 5 structured tables, and 47 primary-source references.
