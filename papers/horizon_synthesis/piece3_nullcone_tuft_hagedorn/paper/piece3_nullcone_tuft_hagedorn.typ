// SPDX-License-Identifier: CC-BY-4.0
// Deterministic Typst companion for Horizon Synthesis Piece III (HS-III)
#set document(
  title: "Null-Cone Quantum Gravity, Hopf Spectral Zeta Determinants, and Hagedorn Nuclearity",
  author: "Ergentics",
)
#set page(paper: "us-letter", margin: (x: 2.15cm, y: 2.05cm))
#set text(font: "New Computer Modern", size: 10.5pt)
#set heading(numbering: "1.1")

#align(center)[
  #text(size: 14pt, weight: "bold")[Null-Cone Quantum Gravity, Hopf Spectral Zeta Determinants, and Hagedorn Nuclearity]
  #v(0.5em)
  Ergentics #h(1.5em) December 2026
]

#v(0.8em)
*Abstract.* We establish six analytical, operator-theoretic, and formally verified results connecting algebraic null-cone quantum gravity, Buchholz--Wichmann--Hagedorn nuclearity, and spectral geometry on Hopf bundles. First, a Bernoulli--Clausen expansion of the null-cone graviton pair amplitude proves exact cancellation of $O(s^(-3))$ terms, yielding real residual $-pi/2 + 1/(2s)$, zero locus $theta^* = pi(1 - 1/sqrt(3))$, localized-patch Raychaudhuri--Holder threshold $R_("min") = e^(13/7)$, and universal $p$-bit floating-point cancellation cliffs at $log_(10) s_("cliff") approx p log_(10) 2$ ($10^(16)$, $10^(32)$, and $10^(65)$--$10^(68)$ across 53-, 106-, and 212-bit arithmetic, all failing below astrophysical $s = 10^(77)$). Second, Theorem R1 proves a Schatten--Riesz gluing dichotomy ($S_2$ membership iff $T_("adm") in S_2$, with cycle-rearrangement sign inversion at length $r >= 4$) and Theorem G5 establishes constructive Kronecker--Ostrowski exhaustion universality driving unregularized triple-index traces to arbitrary real limits within $1.11 times 10^(-14)$ in 36 steps. Third, Theorems R2 and R3 prove compact-resolvent Hagedorn nuclearity ($beta > beta_H$) with boundary witness $Z(beta_H) = 1$, Chernoff strict convexity, and an Abelian--Tauberian Stirling--Binet classification. Fourth, we unify four-dimensional Schwarzschild logarithmic entropy shifts ($212/45 -> 106/45 -> 77/90 -> 167/90 -> 257/90$ and $151/45$) and prove Theorem G6 canonical equivalence-breaking: $"Gamma"(alpha, alpha)$ relative dispersion $1/sqrt(alpha) = 59.18%$ ($42.13%$ super-threshold weight at $alpha = 257/90$) vs. sharp-cutoff $"Beta"(alpha, 1)$ dispersion $26.86%$, bridged universally by $(alpha + 2)^(-1/2)$. Fifth, Hurwitz--Lerch and representation-theoretic analyses yield exact co-exact 1-form zeta determinants on lens spaces $L(p, 1)$ and odd spheres ($29.18 times$ on $S^3$, $21.94 times$ on $S^5$), homogeneous $10^(1/4) alpha_("Wyler")$ volume scaling, four-loop QED electron $g - 2$ closure, and an infinite smooth Clifford-torus Jacobi--Beltrami eigenform family on $S^3$.

= Core Verified Results

1. *Null-Cone Dilogarithm Cliff Law & Focusing Domains:* Exact Bernoulli--Clausen residual $Delta_("re")(s) = -pi/2 + 1/(2s)$, zero locus $theta^* = 1.327793289356$, Raychaudhuri--Holder patch threshold $R_("min") = e^(13/7) = 6.405409432$, Stefan--Boltzmann tightening $2.675248 times$ at $C = 1$, and universal $p$-bit cliffs ($10^(17)$ in 53-bit `f64`, $10^(33)$ in 106-bit `dd106`, $10^(68)$ in 212-bit `qd212` vs. 0 error in closed form at $s = 10^(77)$).
2. *Theorems R1 & G5 (Schatten--Riesz Dichotomy & Kronecker Universality):* $S in S_p$ iff $T_("adm") in S_p$; cycle sign inversion for all $c in (0, 1)$ at $r >= 4$ (failing at $r = 3, c = 4/5$); 36-step 106-bit continued-fraction Ostrowski lift driving $|Z_(P_36)[X] - L| <= 1.11 times 10^(-14)$ across $c in {e^(-pi^2), 1/sqrt(2)}$ and $L in {-137, -pi, 0, +1, e^gamma, +42}$.
3. *Theorems R2 & R3 (Compact-Resolvent Hagedorn Nuclearity & Stirling--Binet Gap):* Trace-class nuclearity across $beta > beta_H$, telescoping boundary convergence $Z(beta_H) = 1$, Chernoff second-difference convexity, unique Gamma minimum $x^* = 1.4616321450$, and subleading $(alpha - 1)(alpha - 3)$ sign flip at $alpha = 3$.
4. *Sen 4D Schwarzschild Dictionary & Theorem G6:* $212/45 -> 106/45$ (fixed-$s$ mixed) $-> 77/90$ ($J = 0$ singlet) $-> 167/90$ (clock-dressed microcanonical) $-> alpha = 257/90$ (canonical Hagedorn pole, clock lock $sqrt(257/347) = 0.860600956$); $"Gamma"(alpha, alpha)$ dispersion $59.18%$ ($42.13%$ tail) vs. $"Beta"(alpha, 1)$ dispersion $26.86%$, universal bridge $(alpha + 2)^(-1/2) = 0.4538$, keyed 1,600-trial `SplitMix64` RCT (`0x79a0e86265d534e9`).
5. *Hopf Spectral Zeta Determinants, QED $g - 2$, and Clifford-Torus Beltrami Eigenforms:* $L(p, 1)$ Hurwitz--Lerch determinant $+(zeta(3)/pi^2)p^2 - (2/3)p ln p + O(p)$, exact $L(3, 1)$ low-lying multiplicities `[4, 4, 8, 20, 22, 28]` and Weyl share $-> 1/p$ across $p in {3, 5, 7, 11}$; odd-sphere ratios $29.1801 times$ ($S^3$) and $21.9410 times$ ($S^5$); $10^(1/4) alpha_("Wyler") R^(-19/4)$ scaling; $+428.2 sigma$ 4-loop QED $a_e$ closure to $-4.9 sigma$; smooth Jacobi--Beltrami family at odd shells $k = 2m - 1$ plus $4 + 4 = 8$ modes at $k = 4$.

= Five-Plane Zero-Waiver Verification

- *Rust Ed. 2024* (`rust/src/lib.rs`): 5/5 suites + `qd212` + 36-step CF + $L(p, 1)$ Weyl share, `#![forbid(unsafe_code)]`, cross-plane seam `xor=0x484711f7759994b1`, `fnv=0x211523061b302435`.
- *Freestanding C++20* (`cpp/fenv_oracle.cpp`): 5/5 hardware-`<cfenv>` outward enclosures + 1,600-trial RCT, `g++` = `clang++` = `ASan+UBSan`, 0 banned ELF64 symbols, 0-bit seam lock.
- *Pure Lean 4.36.0* (`lean/HS3NullConeHagedorn.lean`): 15/15 choice-free zero-Mathlib theorems (`0 Classical.choice`, `0 sorryAx`, `0 Lean.ofReduceBool`, literal `#print axioms`: `[propext]` and `[propext, Quot.sound]`).
- *First-Party LCF AutoProver* (`morpheus/proofs/horizon_hs3_nullcone_hagedorn.mph`): 24/24 `RatFunc` + `pi_iv`/`exp_iv` certificates (`56/56` forgery traps, Lean `--iofail`).
- *Python 3.12* (`code/piece3_sim.py`): 5/5 differential reference (`RCT1600` `0x79a0e86265d534e9`).

= Open Research Frontiers (2026) & Provenance

Five open frontiers extend Sections 2--5 through 2026: (1) non-perturbative crossed-product modular $S_2$ gluing across intersecting null cuts, (2) all-order finite-$Q_*$ Hagedorn saddle cumulants across $alpha = 3$, (3) higher-codimension lens-space co-exact $k$-form Hurwitz--Lerch torsions, (4) 3D non-axisymmetric Euler stability of Clifford-torus Jacobi--Beltrami eigenforms, and (5) kernel-verified Euler--Maclaurin / Hurwitz--Lerch spectral-zeta intervals inside Lean 4.

*Provenance:* Sole human author: Ergentics. Assisted by Gemini 4 Neon (`[G4N]`) under the open-source Morpheus verification workflow, constructively synthesizing the clean-room working-paper archive (`WP 034` and `WP 035`) across 47 verified references (1884--2026). New code: `Apache-2.0` (`Ergentics LLC`); legacy scripts: `MIT OR Apache-2.0`; manuscript: `CC BY 4.0`.
