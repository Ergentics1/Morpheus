# Duality, Kelmans Potential, and Exact Sharpness in Cycle Domination and Path-Length Extremal Graph Theory

**Author:** Ashton Wilson (Ergentics, LLC)  
**Rights:** © 2026 Ergentics, LLC. All rights reserved.  
**Date:** December 2026  
**MSC 2020:** Primary `05C38`, `05C45`; Secondary `05C35`, `05C40`, `68V20`  
**Keywords:** cycle domination, Dirac-type theorem, longest cycles, Kelmans transformation, Woodall conjecture, Erdős–Gallai theorem, extremal sharpness, formal verification

---

## Abstract

We develop a unified structural, extremal, and machine-verified theory of cycle domination and prescribed-endpoint path length in finite simple graphs, synthesizing and extending Nikoghosyan's (2009) degree-threshold theorems and Li & Ning's (2021) resolution of Woodall's (1975) conjecture through the 2025–2026 frontier on Bondy's, Jung's, and Smith's conjectures.

First, we prove an exact integer duality involution $\lambda \leftrightarrow \mu = \delta - \lambda + 1$ that clears the rational degree threshold $\delta \ge \frac{n+2}{\lambda+1} + \lambda - 2$ to the symmetric bilinear form $(\lambda + 1)(\delta - \lambda + 2) \ge n + 2$, explaining the symmetric domination index $\min\{\lambda, \delta - \lambda + 1\}$ and separating the parameter plane $(q, t) = (\lambda, \delta - \lambda + 2)$ into six exhaustive regimes isolating the mixed-residual discharge box $q \ge 4$, $q + 2 \le t \le 2q - 2$. Second, we establish a closed-form quadratic domination barrier and an axiom-minimal cyclic arc-spacing inequality. Third, we prove a universal graph-level Kelmans potential theorem establishing degree-sum conservation and exact quadratic potential increment $\tau(K_{u,v}(G)) - \tau(G) = 2|A||B|$ with constructive path lifting. Fourth, we prove exact four-axis sharpness via the parametric join family $H(\lambda, a) = K_\lambda \vee (\lambda+1)K_a$ and finite witnesses $2K_4$, $K_2 \vee 3K_2$, $K_{\lambda+1}$, and $K_m \vee (m+2)K_1$. Through an integrated four-stage PRISMA systematic review (`94` records screened to `35` verified primary sources, `1927–2026`), every result is independently certified across choice-free Lean 4 proofs (`13` theorems), three-kernel universally quantified Mathlib4 proofs (`8` theorems), and triplicate exact enumeration over `128` graphs.

---

## Summary of Structural Theorems & Verification Surface

1. **Duality Involution, Quadratic Domination Barrier, and Six-Regime Partition (§2, Theorems 2.1–2.3):**
   - Exact equivalence $\delta \ge \frac{n+2}{\lambda+1} + \lambda - 2 \iff (\lambda + 1)(\delta - \lambda + 2) \ge n + 2$ invariant under the involution $\mu = \delta - \lambda + 1$, with strict descent below midpoint $B_1(\lambda + 1, \delta) < B_1(\lambda, \delta)$ whenever $2\lambda < \delta$.
   - Quadratic slack identity $(\delta - \lambda + 2)^2 - (\lambda + 1)(\delta - \lambda + 2) = (\delta - \lambda + 2)(\delta - 2\lambda + 1)$ bridging $\delta \ge \sqrt{n+2} + \lambda - 2$ to Nikoghosyan's Theorem 1 alongside a universal disjoint-subset obstruction.
   - Exhaustive six-regime trichotomy on $(q, t) = (\lambda, \delta - \lambda + 2)$ pinpointing the finite-width mixed-residual core $q \ge 4$, $q + 2 \le t \le 2q - 2$.
2. **Cyclic Arc-Spacing Inequality & Graph-Level Kelmans Potential (§3, Theorems 3.1–3.2):**
   - Constructive arc-partitioning lower bound $|C| \ge \sum s_i$ and uniform corollary $|C| \ge m s$.
   - Universal `SimpleGraph` Kelmans edge shift $K_{u,v}(G)$ preserving $d(u) + d(v)$ and all exterior degrees while increasing $\tau(G) = \sum_{x} d(x)^2$ by exactly $2|A||B|$, paired with an explicit $6$-vertex path-lifting witness.
3. **Four-Axis Exact Sharpness Atlas (§4, Theorems 4.1–4.2 & Proposition 4.3):**
   - Parametric join family $H(\lambda, a) = K_\lambda \vee (\lambda+1)K_a$ ($n = \lambda + (\lambda+1)a$, $\delta = \lambda + a - 1$, $\kappa = \lambda$) attains longest cycle $|C| = \lambda(a+1) = \lambda(\delta - \lambda + 2)$ with degree slack $1$ below $B_1$.
   - Finite witnesses $2K_4$ sharing cut-vertex $v_0$ ($n = 7, \kappa = 1 < 2, |C| = 4 < 6, \bar{c} = 3 > 1$), $K_2 \vee 3K_2$ ($\delta = 3 < 10/3$, $\bar{c}(G - V(C_6)) = 2 > 1$), $K_{\lambda+1}$ ($\bar{c} = 0 < \lambda - 1$), and $K_m \vee (m+2)K_1$ (Li–Ning / Woodall sharpness by $1$ high-degree vertex), plus classical Dirac–Nash-Williams–Bondy–Fraisse unification ($\lambda = 1..4$).
4. **Multi-Layer Verification & Upstream Registration (§5):**
   - Registers the upstream `google-deepmind/formal-papers` PR `#38` discharge (`24` Lean 4 modules / `26,409` lines) while separating Nikoghosyan (2000) from Nikoghosyan (2009) (`AUDIT_INTAKE.md` Item `R4`).
   - Independently verified across `13/13` choice-free Pure Lean 4.36.0 theorems (`[propext, Quot.sound]`), `8/8` universally quantified Mathlib4 `v4.36.0` theorems (`[propext, Classical.choice, Quot.sound]`, accepted by `Lean 4.36.0 + nanoda_bin + con-ron` under `lake comparator`), and triplicate Rust Ed. 2024 / Freestanding C++20 / Python 3.12 enumeration over `128` graphs (`SEAM_P19=0x9281c8cc5c5ce989`, `0` violations, `8/8` negative controls).

---

## Artifacts & Verification Surface

- **Canonical APA `%PDF-1.4` Monograph (`15 pp`):** [`paper/cycle_domination_nikoghosyan.pdf`](paper/cycle_domination_nikoghosyan.pdf) ([`paper/cycle_domination_nikoghosyan.tex`](paper/cycle_domination_nikoghosyan.tex), [`paper/references.bib`](paper/references.bib), [`paper/cycle_domination_nikoghosyan.typ`](paper/cycle_domination_nikoghosyan.typ))
- **Neutral `0/0` arXiv Source Bundle:** [`arxiv/cycle-domination-nikoghosyan-arxiv.tar.gz`](arxiv/cycle-domination-nikoghosyan-arxiv.tar.gz)
- **PRISMA 2020, Upstream PR `#38` Review & Palomar 3-Kernel Audit Ledger:** [`AUDIT_INTAKE.md`](AUDIT_INTAKE.md)
- **Plane 1 — Pure Lean 4.36.0 (`13/13` choice-free theorems, `[propext, Quot.sound]`, `0 Classical.choice`):** [`lean/`](lean/)
- **Plane 2 — Isolated Mathlib4 `v4.36.0` Palomar 3-Kernel Companion (`8/8` universal `SimpleGraph` theorems, `Lean + nanoda_bin + con-ron`):** [`formalization/`](formalization/)
- **Planes 3–5 — Zero-Crate Rust Ed. 2024, Freestanding C++20, & Pure Python 3.12 (`128` graphs, `8/8` traps, `SEAM_P19=0x9281c8cc5c5ce989`):** [`rust/`](rust/), [`cpp/cycle_dom_oracle.cpp`](cpp/cycle_dom_oracle.cpp), [`code/cycle_dom_verify.py`](code/cycle_dom_verify.py)
- **Calibration Data & Manifest:** [`data/cycle_domination_calibration.json`](data/cycle_domination_calibration.json) ([`data/MANIFEST.sha256`](data/MANIFEST.sha256))
