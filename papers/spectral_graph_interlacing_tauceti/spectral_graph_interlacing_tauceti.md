# Sharp Eigenvalue Localization, Rank-One Interlacing, and Universal-Cover Tree-Walk Obstructions for Regular Graphs

**Author:** Ashton Wilson (Ergentics, LLC)  
**Date:** December 2026  
**Copyright:** Copyright (c) 2026 Ergentics, LLC. All rights reserved.  
**MSC 2020:** Primary 15A42, 05C50; Secondary 15A18, 26C10, 68V15  
**Canonical LaTeX & PDF:** [`paper/spectral_graph_interlacing_tauceti.tex`](paper/spectral_graph_interlacing_tauceti.tex) · [`paper/spectral_graph_interlacing_tauceti.pdf`](paper/spectral_graph_interlacing_tauceti.pdf)  
**Systematic Review & Governing-Equation Audit:** [`AUDIT_INTAKE.md`](AUDIT_INTAKE.md)

---

## Abstract

We present a self-contained spectral, algebraic, and formally verified synthesis unifying three pillars of matrix analysis and spectral graph theory: (i) the sharp eigenvalue localization chain $\sigma(A) \subseteq G^{\mathbb{R}}(A) \subseteq B(A) \subseteq K(A) \subseteq G(A)$ connecting Geršgorin disks, Brauer ovals of Cassini, Brualdi directed-circuit lemniscates, and Varga minimal diagonal-scaled sets; (ii) Cauchy rank-one interlacing and real-rootedness of expected characteristic polynomials for independent rank-one sums in the Marcus–Spielman–Srivastava interlacing-families method; and (iii) Serre's universal-cover dart reduction, exact regular-tree closed-walk floors $T_d(k) \le (A^k)_{vv}$, and the trace-method bridge to the Alon–Boppana threshold $2\sqrt{d-1}$. Using a four-stage PRISMA systematic review (`62` records screened to `44` verified primary sources, `1931–2026`) alongside an independent audit of four merged upstream Lean 4 formalizations (`TauCetiProject/TauCeti` PRs `#54991`, `#59188`, `#59228`, `#59222`), we separate prior literature from new proofs and obstructions.

Six theorems unify the framework: universal Brauer-in-Geršgorin and division-free Brualdi-in-Brauer containment with strict witnesses ($K(M_1) \subsetneq G(M_1)$, $B(M_2) \subsetneq K(M_2)$); constructive positive diagonal scaling outside directed cycles; $2\times 2$ rank-one expected characteristic polynomial splitting and Cauchy interlacing; Serre parity conservation and exact girth-excess counts on $K_4$, the Petersen graph, and the Möbius–Kantor graph; a universal Alon–Boppana trace floor yielding the sharp $n \ge 30$ cubic obstruction; and three counterexamples proving weak irreducibility, rank-one updates, and acyclicity are indispensable. Twenty Lean 4 theorems (`12` choice-free plus `8` Mathlib4 theorems audited across three kernels) match triplicate exact integer and interval checks across `64` matrices, `32` cubic mixtures, `32` regular graphs, and `8` adversarial traps with zero discrepancies.

---

## Main Theorems & Exact Sharpness Inventory

| Result | Scope & Exact Statement | Formal & Computational Certification |
| :--- | :--- | :--- |
| **Theorem 2.2** (`Brauer-in-Geršgorin`) | $K(A) \subseteq G(A)$ universally; strict $K(M_1) \subsetneq G(M_1)$ at $z = 5$ for $M_1 = \operatorname{tridiag}(1;[0,4,0];1)$ | Pure Lean 4 + Mathlib4 3-kernel + `64/64` strict $K \subsetneq G$ |
| **Theorem 2.3** (`Division-Free Brualdi-in-Brauer`) | Cyclic-shift identity $\prod (d_i d_{\tau(i)}) = (\prod d_i)^2 \le (\prod r_i)^2$ proves $B(A) \subseteq K(A)$ with zero division; strict $B(M_2) \subsetneq K(M_2)$ at $z = 1$ with $\sigma(M_2) \subset \partial B(M_2)$ | Pure Lean 4 + Mathlib4 3-kernel + `48/64` strict $B \subsetneq K$ |
| **Theorem 2.5** (`Constructive Varga Scaling`) | Explicit $t = (\prod d_j / \prod r_j)^{1/k} > 1$, $x_i = \prod_{j < i} d_j / (t r_j)$ contracts $r_i x_{\tau(i)} = (d_i/t) x_i < d_i x_i$ and preserves cycle products | Pure Lean 4 + Mathlib4 3-kernel + exact `M_2` witness |
| **Theorems 3.1 & 3.2** (`2x2 Rank-One Splitting & Cauchy`) | Sum-of-squares discriminant $\Delta(E) = (d_1 - d_2 + A - B)^2 + 4AB \ge 0$, real splitting, and Cauchy order $d_1 \le \lambda_1 \le d_2 \le \lambda_2$; `32/32` seeded cubic mixtures $\Delta_3(E) \ge 0$ | Pure Lean 4 + Mathlib4 3-kernel + `32/32` cubic exact bank |
| **Theorems 4.1–4.3** (`Serre Cover & Alon–Boppana Trace`) | Dart-reduction parity $T_d(2m+1)=0$, $T_3(0..6)=(1,0,3,0,15,0,87)$, $T_4(0..6)=(1,0,4,0,28,0,232)$, $K_4$/Petersen/$GP(8,3)$ girth excess, and $n T_d(2\ell) \le \operatorname{tr}(A^{2\ell}) \le d^{2\ell} + (n-1)\lambda^{2\ell}$ yielding $n \ge 30 \implies \lambda > 2$ | Pure Lean 4 + Mathlib4 3-kernel + `32/32` regular graphs + `8/8` `<cfenv>` brackets |
| **Theorem 5.1** (`Tripartite Sharpness`) | Reducible $M_{\mathrm{red}} = \operatorname{diag}(5,\sigma_x)$ ($\lambda=5 \notin B$), rank-two mixture $x^2 - 2x + 2 \ge 1$ ($1 \pm i$), cyclic $K_4$ excess (`6 > 0`, `183 > 87`) | Pure Lean 4 + Mathlib4 3-kernel + `8/8` adversarial traps |

---

## Five-Plane Verification Summary

- **Plane 1 (`lean/`):** `12/12` Pure Lean 4.36.0 constructive proofs (zero Mathlib, zero classical choice, literal axioms `[]`, `[propext]`, `[propext, Quot.sound]`).
- **Plane 2 (`formalization/`):** `8/8` universally quantified Mathlib4 `v4.36.0` theorems (`[propext, Classical.choice, Quot.sound]`, `0 sorryAx`), validated across Lean 4.36.0, Nanoda, and Con-Ron under `lake comparator` inside `bwrap --clearenv --unshare-net`.
- **Planes 3–5 (`rust/`, `cpp/`, `code/`):** Zero-crate Rust Ed. 2024, dual-compiler freestanding C++20 (`g++` + `clang++` + `<cfenv>` outward intervals), and Pure Python 3.12 `-W error` locked with `0`-bit drift (`SEAM_P21 xor=0x15790d9c3efe1583 fnv=0x770fb8728c02d9a0`).
