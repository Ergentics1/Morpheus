# Sharp Eigenvalue Localization, Rank-One Interlacing, and Universal-Cover Spectral Obstructions

**Author:** Ashton Wilson (Ergentics, LLC)  
**Date:** December 28, 2026 (Edition 2, `v1.27.0`)  
**Copyright:** Copyright (c) 2026 Ergentics, LLC. All rights reserved.  
**MSC 2020:** Primary 15A42, 05C50; Secondary 15A18, 26C10, 60B20, 68V15  
**Canonical LaTeX & PDF:** [`paper/spectral_graph_interlacing_tauceti.tex`](paper/spectral_graph_interlacing_tauceti.tex) · [`paper/spectral_graph_interlacing_tauceti.pdf`](paper/spectral_graph_interlacing_tauceti.pdf)  
**PRISMA-Math v1.5 Systematic Review & Audit Ledger:** [`AUDIT_INTAKE.md`](AUDIT_INTAKE.md)

---

## Abstract

We present a self-contained mathematical, experimental, and machine-checked synthesis unifying matrix eigenvalue localization, rank-one interlacing polynomial families, universal-cover tree-walk obstructions, and random regular graph edge rigidity under the **PRISMA-Math v1.5** (`84 -> 64 -> 48 -> 46`) reporting framework. Sixteen numbered results (**Theorems 1–16**) establish: (i) universal Brauer-in-Geršgorin and division-free Brualdi-in-Brauer inclusions, constructive Varga positive diagonal scaling, simultaneous four-link strict separation $\sigma(M_*) \subsetneq G^{\mathbb{R}}(M_*) \subsetneq B(M_*) \subsetneq K(M_*) \subsetneq G(M_*)$ on one $3\times 3$ strongly connected matrix, and equimodular boundary realization; (ii) rank-one secular collapse with strict pole alternation, unconditional $m = 2$ Rayleigh real-stability equivalence, and exact exhaustive $K_4$ edge-signing (`48/64`) and $3$-lift (`158/216`) spectral laws; (iii) Serre dart-reduction parity conservation, exact Kesten–McKay tree-walk moments through length $10$, the cubic obstruction cascade ($n \ge 30 \to 22 \to 16 \to 14$) closed exhaustively across all `509` connected $14$-vertex cubic graphs ($\min \lambda = (1+\sqrt{13})/2 \approx 2.3028$), and a universal girth-$\ge 5$ Moore-shell Rayleigh floor realizing the Hoffman–Singleton chain; and (iv) Ihara–Bass Ramanujan-circle rigidity, weighted irregular Schur identities, and a repaired Ward edge-scaling crossover $\eta \asymp n^{-2/3}$. Forty machine-checked Lean 4 proofs (`24` choice-free plus `16` universal Mathlib4 theorems), exact 95% Clopper–Pearson and Dvoretzky–Kiefer–Wolfowitz intervals across `3,200` sampled lifts and regular graphs, `24` paired positive and negative mutation controls (`MCC = 1.000`), and an eight-scenario hybrid deterministic–stochastic bound test (`8/8` vs. `4/8` deterministic-only and `0/8` uniform-stochastic-only) yield a composite Calibrations Metric $C_{\mathrm{cal}} = 1.00$.

---

## Main Theorems & Errata Reconciliation Summary (`Theorems 1–16`)

| Theorems | Scope & Exact Statement | Formal & Experimental Certification |
| :--- | :--- | :--- |
| **Theorems 1–5** (`Localization Hierarchy`) | Universal $K(A) \subseteq G(A)$, division-free $B(A) \subseteq K(A)$, constructive Varga scaling $G^{\mathbb{R}}(C) \subseteq B(C)$, simultaneous 4-link strict separation on $M_* = \begin{psmallmatrix}0&1&0\\1&0&1\\1&0&6\end{psmallmatrix}$ ($z = 2, \tfrac{23}{4}, \tfrac{5}{4}, 1$, scaling $(9,11,2)$ & exact Neumann $(1159,1315,351)/107$), equimodular realization on $M_b$, & $2$-SCC adaptive $\varepsilon(\alpha) < 2/\alpha$ (`ERR-SGI-03`) | `8` choice-free Pure Lean 4 + `5` universal Mathlib4 3-kernel + `64`-matrix bank + `B1`/`B2` |
| **Theorems 6–10** (`Interlacing & Lifts`) | $2\times 2$ rank-one splitting & Cauchy interlacing, rank-two complex obstruction $x^2 - 2x + 2 \ge 1$, arbitrary-$n$ secular pole alternation, $3\times 3$ Cauchy–Binet mixed-minor identity, unconditional $m = 2$ Rayleigh iff $bc - ad \ge 0$ & Pólya–Schur step, exact $K_4$ edge-signings (`48/64`), exhaustive $216$ $3$-lifts (`158` Ram / `6` TT / `22` disc / `36` non-Ram), & quartic $Q(y)$ root strip in $(-\sqrt{7}, \sqrt{7})$ | `6` choice-free Pure Lean 4 + `6` universal Mathlib4 3-kernel + `2,400` OP1 lifts + `B3`/`B4`/`B8` |
| **Theorems 11–13** (`Tree Walks, Cubic Cascade, Moore Shell`) | Serre parity conservation, $T_3(0..10) = (1,0,3,0,15,0,87,0,543,0,3543)$, $T_4(0..8) = (1,0,4,0,28,0,232,0,2092)$, girth excess (`+6/+12/+18`), cubic cascade $30 \to 22 \to 16 \to 14$ via $Q(x) = x^4 - 4x^2$ ($3n + 8c_4 \le 45$) & exhaustive `509/509` $n=14$ cubic census ($\min\lambda = (1+\sqrt{13})/2$, sharp vs. $12$-vtx TT, closing `ERR-SGI-02`), bipartite $n \ge 24/32$, & universal Moore-shell $f^\top A f - \nu_d\|f\|^2 = -k_{\mathrm{out}}$ on Hoffman–Singleton chain $H_1\dots H_5$ | `8` choice-free Pure Lean 4 + `3` universal Mathlib4 3-kernel + `800` OP4 graphs + `B5` |
| **Theorems 14–15** (`Ihara–Bass & Repaired Ward Scaling`) | Ihara–Bass Ramanujan circle $|u| = (d-1)^{-1/2}$, functional equation $\Xi_G(1/((d-1)u)) = \Xi_G(u)$, weighted irregular Schur identity (`ERR-SGI-03`), Citardauq cavity stability, & repaired Ward edge crossover $\eta \asymp n^{-2/3}$ vs. naive $(n\eta)^{-1} = \eta \Rightarrow n^{-1/2}$ ($64$: $\tfrac{1}{16}$ vs. $\tfrac{1}{8}$, closing `ERR-SGI-01`) | `2` choice-free Pure Lean 4 + `2` universal Mathlib4 3-kernel + `B6`/`B7` |
| **Theorem 16** (`Hybrid Bound Test & Calibrations`) | $N = 10{,}000$: $p_{\mathrm{upper}}(0,N;0.05) = 0.000300$, $\varepsilon_{\mathrm{DKW},95} = 0.013581$, `D-only = 4/8` vs. `S-only = 0/8` vs. `Hybrid = 8/8` (`B7` Citardauq residual $\le 4.45 \times 10^{-16}$ across `15` decades), `24` live paired mutation controls (`MCC = 1.000`), & composite $C_{\mathrm{cal}} = 1.00$ | Exact Rust Ed. 2024 + Freestanding C++20 + Pure Java 21 + Pure Python 3.12 (`0`-bit triple-seam parity) |

---

## Verification & Upstream Provenance Summary

- **Formal Proof Core (`40` Lean 4 Theorems, `0 sorryAx`):** `24/24` choice-free Pure Lean 4.36.0 theorems (`5` `[]`, `4` `[propext]`, `15` `[propext, Quot.sound]`, `0 Classical.choice`) plus `16/16` complete universally quantified Mathlib4 `v4.36.0` theorems (`[propext, Classical.choice, Quot.sound]`, `16/16 ACCEPTED` across Lean 4.36.0, Nanoda, and Con-Ron inside `bwrap --clearenv --unshare-net` + dual-language Gate `F8`).
- **Four-Language Exact Numerical Cross-Lock:** Zero-Crate Rust Ed. 2024 = dual-compiler Freestanding C++20 (`g++`/`clang++`/`ASan+UBSan` + `<cfenv>`) = Pure Java 21 (`StrictMath` + `BigInteger`) = Pure Python 3.12 (`-W error`) locked at `0`-bit parity across `SEAM_P21=0x15790d9c3efe1583`, `SEAM_P21_ED2=0x3f8cb91ddb74eaee`, and `SEAM_P21_HYBRID=0xb4887258cd25e310`.
- **Upstream `Tau Ceti` Integration (Hexagon Section `04 Formalization`):** Extends all four LIVE merged `TauCetiProject/TauCeti` PRs (`#54991`, `#59188`, `#59228`, `#59222`), with optional `Palomar` staged (`palomar_id: null`, `review.status: "self-assessed"`).
