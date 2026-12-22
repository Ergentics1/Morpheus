# Geometric Forward-Flatness, Projectable Distributions, and Exact Sharpness in Discrete-Time Nonlinear Control

**Author:** Ashton Wilson (Ergentics, LLC)  
**Date:** December 2026  
**Rights:** © 2026 Ergentics, LLC. All rights reserved.  
**MSC (2020):** Primary 93B27, 93C55; Secondary 93B05, 93B18, 68V15  

---

## Abstract

We present a self-contained geometric, algebraic, and formally verified synthesis of forward-flatness for discrete-time nonlinear control systems $x^+ = f(x, u)$, extending the machine-checked discharge of the Kolar–Schöberl–Diwold triangular decomposition and involutive-distribution test (`google-deepmind/formal-papers` PR `#103`, `9` modular Lean 4 files, `405` declarations, `0 sorryAx`). Following a four-stage PRISMA systematic review protocol (`52` records screened to `38` verified primary sources from `1960` to `2026`), we establish seven unifying theorems:

1. **Distribution–Codistribution Annihilator Duality & Pushforward Rank–Nullity (Theorem 2.1):** $\dim E_k + \dim P_k = n + m$, $\dim E_k = n + m \iff P_k = \{0\}$, and $\dim(\ker(\mathrm{d}f|_{E_k})) + \dim(\mathrm{d}f(E_k)) + \dim P_k = n + m$.
2. **Sharp Stabilization Horizon & Submersive Decomposition Conservation (Theorem 2.2):** Strict ascent forces $r \le n$ ($\bar{k} \le n + 1$), and local triangular straightening with redundant-input elimination satisfies $\hat{n} + \hat{m} + (n_2 + \mu) = n + m$ and strict inductive descent $\hat{n} < n$.
3. **Kalman–Brunovský–Algorithm 1 Correspondence (Theorem 3.1):** Exact subspace identity $\Delta_k = \mathcal{K}_k(A,B) = \sum_{j=0}^{k-1} \operatorname{im}(A^j B)$, $\dim E_k = \dim \mathcal{K}_k(A,B) + m$, $\dim E_n = n + m \iff \operatorname{rank} \mathcal{K}_n(A,B) = n$, and Brunovský Kronecker saturation $\dim E_k = m + \sum_{j=1}^m \min(k, \kappa_j)$ at $\max_j \kappa_j \le n$.
4. **Shift-Window Trichotomy & Highest-Shift Rank Conservation (Theorem 3.2):** Exhaustive forward / backward / two-sided shift-window partition and Proposition 12 rank conservation $\operatorname{rank}(\partial_u f \circ \partial F_u) = \operatorname{rank}(\partial F_u) \le m$ for injective input Jacobians.
5. **Block-Triangular Lifting Determinant & Fréchet Input Insensitivity (Theorem 4.1):** Exact lower-triangular determinant factorization $a_{11} a_{22} a_{33}$ and Fréchet chain-rule proof that every lifted state-only flat output $\tilde{\varphi}(x, u) = \varphi(\pi(\Phi_x(x)))$ satisfies $\mathrm{d}\tilde{\varphi}_{(x_0,u_0)}(0, v) = 0$.
6. **Nonlinear Kolar Three-State Two-Input Benchmark (Theorem 4.2):** Exact global Fréchet derivative, global surjectivity, explicit kernel generators, strict non-projectability $D_0 \subsetneq E_0$ via $w(x) = ((0, -x_1, 0), (0, 1)) \mapsto (0, 0, 1)$, and zero-residual closed-form flat inversion from $y = (x_1, x_3)$.
7. **Four-Axis Exact Sharpness (Theorem 5.1):** Four explicit witnesses establishing individual necessity of equilibrium ($x^+ = u$), full-rank stabilization ($x_1^+ = x_1, x_2^+ = u$), constant-rank regularity ($x_1^+ = x_1 + x_2 u, x_2^+ = u$), and shift directionality ($x_1^+ = x_1 + u_1, x_2^+ = x_2 + (x_1 + 1) u_2$).

## Five-Plane Verification Summary

- **Plane 1 (Pure Lean 4.36.0, Zero Mathlib):** `12/12` choice-free theorems (`[]` and `[propext]`, `0 Classical.choice`, `0 sorryAx`).
- **Plane 2 (Mathlib4 `v4.36.0`, 3-Kernel Comparator):** `8/8` universally quantified control and Fréchet-calculus theorems (`[propext, Classical.choice, Quot.sound]`, accepted across Lean 4.36.0, `nanoda_bin`, and `con-ron` inside credential-stripped `bwrap`, dual-language Gate `F8` PASS).
- **Planes 3–5 (Zero-Crate Rust Ed. 2024 = Freestanding Dual-Compiler C++20 = Pure Python 3.12):** `128/128` exact rational LTI plants (`64` unimodular Brunovský flat + `60` random flat + `4` non-flat, `max_kbar = 6`), `6/6` nonlinear witnesses, and `8/8` adversarial traps with `0` violations (`SEAM_P20=0x66b6f489d9ee080c`).

See [`discrete_time_flatness.pdf`](paper/discrete_time_flatness.pdf) for the full 15-page APA 7th / AMS monograph, vector figures, worked examples, and 38 primary-source references.
