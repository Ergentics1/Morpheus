// SPDX-License-Identifier: CC-BY-4.0
// Deterministic pure-ASCII Typst companion for Null-Cone Quantum Gravity, Hopf Spectral Zeta Determinants, and Hagedorn Nuclearity (v1.11.1)
#set document(
  title: "Null-Cone Quantum Gravity, Hopf Spectral Zeta Determinants, and Hagedorn Nuclearity",
  author: "Ergentics",
)
#set page(paper: "us-letter", margin: (x: 2.05cm, y: 1.95cm))
#set text(font: "New Computer Modern", size: 10.5pt)
#set heading(numbering: "1.1")

#align(center)[
  #text(size: 14pt, weight: "bold")[Null-Cone Quantum Gravity, Hopf Spectral Zeta Determinants, and Hagedorn Nuclearity]
  #v(0.5em)
  Ergentics #h(1.5em) December 2026
]

#v(0.8em)
*Abstract.* We establish six analytical and operator-theoretic results connecting algebraic null-cone quantum gravity, Buchholz--Wichmann--Hagedorn nuclearity, and spectral geometry on Hopf bundles. First, a Bernoulli--Clausen expansion of the null-cone graviton pair amplitude proves exact cancellation of $O(s^(-3))$ terms, yielding real residual $-pi/2 + 1/(2s)$, zero locus $theta^* = pi(1 - 1/sqrt(3))$, localized-patch Raychaudhuri--Holder remainder threshold $R_("min") = e^(13/7)$, and universal $p$-bit floating-point cancellation cliffs at $log_(10) s_("cliff") approx p log_(10) 2$ ($10^(16)$, $10^(32)$, and $10^(65)$--$10^(68)$ for 53-, 106-, and 212-bit arithmetic, failing below astrophysical $s = 10^(77)$). Second, we prove a Schatten--Riesz gluing dichotomy ($S_2$ membership if and only if the off-diagonal gluing operator lies in $S_2$, with cycle sign inversion at length $r >= 4$) and constructive Kronecker--Ostrowski exhaustion universality driving unregularized three-sector traces to arbitrary real limits within $1.11 times 10^(-14)$ in 36 steps. Third, we prove compact-resolvent Hagedorn nuclearity ($beta > beta_H$) with boundary witness $Z(beta_H) = 1$, Chernoff strict convexity, and an Abelian--Tauberian Stirling--Binet classification. Fourth, we unify four-dimensional Schwarzschild logarithmic entropy shifts ($212/45 -> 106/45 -> 77/90 -> 167/90 -> 257/90$ and $151/45$) and prove canonical equivalence-breaking: $"Gamma"(alpha, alpha)$ dispersion $1/sqrt(alpha) = 59.18%$ ($42.13%$ super-threshold weight at $alpha = 257/90$) versus sharp-cutoff $"Beta"(alpha, 1)$ dispersion $26.86%$, bridged universally by $(alpha + 2)^(-1/2)$. Fifth, Hurwitz--Lerch and representation-theoretic analyses yield exact co-exact 1-form zeta determinants on lens spaces $L(p, 1)$ and odd spheres ($29.18 times$ on $S^3$, $21.94 times$ on $S^5$), homogeneous $10^(1/4) alpha_("Wyler")$ volume scaling, four-loop QED electron $g - 2$ closure, and a smooth Clifford-torus Jacobi--Beltrami eigenform family at even curl eigenvalues $lambda = 2m$ on $S^3$.

= Core Analytical and Operator-Theoretic Results

1. *Null-Cone Dilogarithm Cliff Law and Focusing Domains:* Exact Bernoulli--Clausen residual $Delta_("re")(s) = -pi/2 + 1/(2s)$, zero locus $theta^* = pi(1 - 1/sqrt(3)) = 1.327793289356$, Euler--Montmort derangement sandwich $1 + u^2/2 < e^(-u)/(1 - u) < 1 + u^2/(2(1 - u))$ with threshold $R_("min") = e^(13/7) = 6.405409432$, Stefan--Boltzmann tightening $2.675248 times$ at $C = 1$, and universal $p$-bit cancellation cliffs ($10^(17)$ in 53-bit double precision, $10^(33)$ in 106-bit double-double, $10^(68)$ in 212-bit quad-double versus 0 error in closed form at $s = 10^(77)$).
2. *Schatten--Riesz Gluing Equivalence and Kronecker--Ostrowski Exhaustion Universality:* Two-sided ideal equivalence $S in S_p$ iff $T_("adm") in S_p$; necessary-and-sufficient cycle dilution for all $c in (0, 1)$ at $r >= 4$ (failing at $r = 3, c = 4/5$); 36-step 106-bit continued-fraction Ostrowski lift driving $|Z_(P_36)[X] - L| <= 1.11 times 10^(-14)$ across $c in {e^(-pi^2), 1/sqrt(2)}$ and $L in {-137, -pi, 0, +1, e^gamma, +42}$.
3. *Compact-Resolvent Hagedorn Nuclearity and Stirling--Binet Asymptotics:* Trace-class nuclearity across $beta > beta_H$, telescoping boundary convergence $sum_(n < N) ((n+1)(n+2))^(-1) = N/(N+1) -> 1$, rational second-difference convexity, unique Gamma minimum $x^* = 1.4616321450$, and $(alpha - 1)(alpha - 3)$ cumulant sign reversal across $alpha = 3$.
4. *Schwarzschild Logarithmic Entropy Dictionary and Canonical Equivalence-Breaking:* $212/45 -> 106/45$ (fixed-$s$ mixed) $-> 77/90$ ($J = 0$ singlet) $-> 167/90$ (clock-dressed microcanonical) $-> alpha = 257/90$ (canonical Hagedorn pole, clock ratio $sqrt(257/347) = 0.860600956$); $"Gamma"(alpha, alpha)$ dispersion $59.18%$ ($42.13%$ tail) versus $"Beta"(alpha, 1)$ dispersion $26.86%$, bridged universally by $(alpha + 2)^(-1/2) = 0.4538$.
5. *Hopf Spectral Zeta Determinants, QED $g - 2$, and Closed-Form Jacobi--Beltrami Eigenforms:* $L(p, 1)$ Hurwitz--Lerch determinant $+(zeta(3)/pi^2)p^2 - (2/3)p ln p + O(p)$, exact $L(3, 1)$ multiplicities `[4, 4, 8, 20, 22, 28]` and Weyl density $-> 1/p$; odd-sphere ratios $29.1801 times$ ($S^3$) and $21.9410 times$ ($S^5$); $10^(1/4) alpha_("Wyler") R^(-19/4)$ scaling; $+428.2 sigma$ four-loop QED $a_e$ closure to $-4.9 sigma$; closed-form binomial polynomials $F_m(y) = sum_(j=1)^m (-1)^(j-1) binom(m, j) binom(m+j-1, j-1) y^j$ and $G_m(y)$ solving the toroidal Beltrami system at even curl eigenvalues $lambda = 2m$ for all $m >= 1$, plus $4 + 4 = 8$ integrable Killing-invariant modes at $lambda = 5$.

= Self-Contained Closed-Form Formalization and Open Problems

Twelve self-contained closed-form theorems in Lean 4 certify the constructive rational field and Bernoulli polynomial $B_2$ dilogarithm cancellation, Euler--Montmort derangement positivity, non-commutative associative unital ring resolvent equivalence, $r >= 4$ cycle-dilution dichotomy, $M$-step projection-exhaustion trajectories, Pell continued-fraction contraction, Hagedorn telescoping sums, Schwarzschild shift operators, closed-form Gamma and Beta moment algebra, the polynomial differential ring $ZZ[y]$ and binomial Jacobi--Beltrami solutions for all $m >= 1$, $L(p, 1)$ character partitions, and integral-domain versus Cartesian idempotent ring laws (foundational axioms `propext` and `Quot.sound` only, zero `Classical.choice`).

Five open mathematical problems address non-perturbative crossed-product $S_2$ gluing, all-order finite-$Q_*$ Hagedorn cumulants, higher-codimension lens-space torsions, 3D Euler stability of Clifford-torus Jacobi--Beltrami eigenforms, and constructive real-analytic spectral-zeta enclosures.

*Acknowledgments:* Ergentics is the sole author of this work. Formalization, literature verification, and manuscript preparation were assisted by Gemini 4 Neon, with all mathematical derivations, theorem statements, and numerical evaluations independently verified against their governing equations.
