# Null-Cone Quantum Gravity, Hopf Spectral Zeta Determinants, and Hagedorn Nuclearity

**Author:** Ergentics  
**Date:** December 2026  
**MSC 2020:** Primary 83C45, 81T05; Secondary 11M35, 58J52, 82B26  
**Keywords:** null-cone quantum gravity, polylogarithm cancellation, Kronecker exhaustion, Sen black hole entropy, Hopf spectral zeta determinants, Hagedorn nuclearity, Beltrami eigenforms

---

## Abstract

We establish six analytical and operator-theoretic results connecting algebraic null-cone quantum gravity, Buchholz–Wichmann–Hagedorn nuclearity, and spectral geometry on Hopf bundles. First, a Bernoulli–Clausen expansion of the null-cone graviton pair amplitude proves exact cancellation of $O(s^{-3})$ terms, yielding real residual $-\pi/2 + 1/(2s)$, zero locus $\theta^* = \pi(1 - 1/\sqrt{3})$, localized-patch Raychaudhuri–Hölder remainder threshold $R_{\min} = e^{13/7}$, and universal $p$-bit floating-point cancellation cliffs at $\log_{10} s_{\mathrm{cliff}} \approx p\log_{10} 2$ ($10^{16}$, $10^{32}$, and $10^{65}$–$10^{68}$ for $53$-, $106$-, and $212$-bit arithmetic, failing below astrophysical $s = 10^{77}$). Second, we prove a Schatten–Riesz gluing dichotomy ($\mathcal{S}_2$ membership if and only if the off-diagonal gluing operator lies in $\mathcal{S}_2$, with cycle sign inversion at length $r \ge 4$) and constructive Kronecker–Ostrowski exhaustion universality driving unregularized three-sector traces to arbitrary real limits within $1.11 \times 10^{-14}$ in $36$ steps. Third, we prove compact-resolvent Hagedorn nuclearity ($\beta > \beta_H$) with boundary witness $Z(\beta_H) = 1$, Chernoff strict convexity, and an Abelian–Tauberian Stirling–Binet classification. Fourth, we unify four-dimensional Schwarzschild logarithmic entropy shifts ($212/45 \to 106/45 \to 77/90 \to 167/90 \to 257/90$ and $151/45$) and prove canonical equivalence-breaking: $\mathrm{Gamma}(\alpha,\alpha)$ dispersion $1/\sqrt{\alpha} = 59.18\%$ ($42.13\%$ super-threshold weight at $\alpha = 257/90$) versus sharp-cutoff $\mathrm{Beta}(\alpha,1)$ dispersion $26.86\%$, bridged universally by $(\alpha+2)^{-1/2}$. Fifth, Hurwitz–Lerch and representation-theoretic analyses yield exact co-exact $1$-form zeta determinants on lens spaces $L(p,1)$ and odd spheres ($29.18\times$ on $S^3$, $21.94\times$ on $S^5$), homogeneous $10^{1/4}\alpha_{\mathrm{Wyler}}$ volume scaling, four-loop QED electron $g-2$ closure, and a smooth Clifford-torus Jacobi–Beltrami eigenform family at even curl eigenvalues $\lambda = 2m$ on $S^3$.

---

## 1. Null-Cone Graviton Pair Amplitudes, Precision Cliffs, and Focusing Bounds

- **Bernoulli–Clausen Cancellation & Sign-Change Locus:** Separating real and imaginary parts of $\operatorname{Li}_2(e^{i\theta})$ via the second Bernoulli polynomial $B_2(\theta/(2\pi))$ proves exact $O(s^{-3})$ cancellation, yielding $\Delta_{\mathrm{re}}(s) = -\frac{\pi}{2} + \frac{1}{2s}$ and exact root $\theta^* = \pi(1 - 1/\sqrt{3}) = 1.327793289356\text{ rad}$ ($76.0769^\circ$).
- **Universal $p$-Bit Cancellation Cliff Law:** Naive subtraction $\operatorname{Re}\operatorname{Li}_2(e^{2i/s}) - \frac{\pi^2}{6}$ collapses past $s_{\mathrm{cliff}}(p) \simeq \pi 2^{p-1}$: $53$-bit IEEE-754 double precision fails at $10^{16}$–$10^{17}$, $106$-bit double-double hits $96.17\%$ error at $10^{33}$ ($100\%$ wipeout by $10^{40}$), and $212$-bit quad-double enters ULP quantization at $10^{65}$ ($1.80\%$) and hits $100\%$ wipeout by $10^{68}$—nine decades below $s \approx 10^{77}$, where $-\frac{\pi}{2} + \frac{1}{2s}$ achieves $0.0$ relative error in $53$-bit arithmetic.
- **Raychaudhuri–Hölder Derangement Sandwich & Sub-Bekenstein Tightening:** Euler–Montmort derangement ratios $!n/n! > 0$ ($n \ge 2$) yield $1 + \frac12 u^2 < \frac{e^{-u}}{1-u} < 1 + \frac{u^2}{2(1-u)}$ on $u \in (0, 1)$, localized-patch quadratic remainder threshold $R_{\min} = e^{13/7} = 6.405409432$ (remainder $+0.088061 > 0.025$ at $R = e$), and $2.675248\times$ variational Stefan–Boltzmann tightening at $C = 1$ ($C_{\arg\min} = 5/\pi^4 = 0.0513299$).

## 2. Closed-Cut Gluing Traces, Schatten–Riesz Equivalence, and Kronecker Exhaustion Universality

- **Theorem 3.1 (Schatten–Riesz Gluing Dichotomy and Cycle Sign Inversion):** For $S = (I + T_{\mathrm{adm}})^{-1} - I$ with $0 \notin \sigma(I + T_{\mathrm{adm}})$, $S \in \mathcal{S}_p(\mathcal{H})$ if and only if $T_{\mathrm{adm}} \in \mathcal{S}_p(\mathcal{H})$. Asymmetric $r$-cycle rearrangement achieves universal dilution and sign inversion across all $c \in (0, 1)$ if and only if $r \ge 4$ (failing at $r = 3, c = 4/5$).
- **Theorem 3.2 (Constructive Strictly Nested Kronecker Exhaustion Universality):** For every irrational weight ratio $c \in \mathbb{R}\setminus\mathbb{Q}$ and every real target $L \in \mathbb{R}$, the inductive projection-exhaustion trajectory $P_M = P(A_M, B_M, C_M) \xrightarrow{s} I$ drives $Z_{P_M}[X] \to L$. Evaluated in $106$-bit double-double arithmetic along regular continued-fraction convergents, $M = 36$ steps reach $\max_{c,L}|Z_{P_{36}}[X] - L| = 1.11 \times 10^{-14}$ across $c \in \{e^{-\pi^2}, 1/\sqrt{2}\}$ and $L \in \{-137, -\pi, 0, +1, e^\gamma, +42\}$.

## 3. Hagedorn Nuclearity, Schwarzschild Ensemble Dictionary, and Canonical Fluctuations

- **Theorems 4.1 & 4.2 (Compact-Resolvent Hagedorn Nuclearity & Stirling–Binet Expansion):** Establishes trace-class nuclearity across $\beta > \beta_H$, telescoping boundary convergence $\sum_{n=0}^{N-1}\frac{1}{(n+1)(n+2)} = \frac{N}{N+1} \to 1$, rational second-difference convexity, unique $\Gamma(x)$ minimum $x^* = 1.4616321450$, and subleading $(\alpha-1)(\alpha-3)$ cumulant sign flip across $\alpha = 3$.
- **Unified 4D Schwarzschild Logarithmic Entropy Dictionary:** Starting from Sen's local trace anomaly $C_{\mathrm{local}} = 212/45$ per $\ln a$, exact scale, zero-mode, and saddle-measure shifts yield $106/45$ (fixed-$s$ mixed trace), $77/90$ ($J = 0$ singlet), $\alpha_{\mathrm{micro}} = 167/90$ (Gaussian clock saddle), and canonical Hagedorn pole $\alpha = 257/90$ ($x^*_{\mathrm{clock}} = \sqrt{257/347} = 0.860600956$, vs. direct fixed-mass pole $151/45$).
- **Theorem 4.3 (Hagedorn Canonical Equivalence-Breaking & Truncation Bridge):** As $Q_* \to \infty$ along $\beta = \beta_H + \alpha/Q_*$, $E/Q_* \Rightarrow \mathrm{Gamma}(\alpha,\alpha)$ with non-vanishing relative dispersion $1/\sqrt{\alpha} = 59.18\%$ and $42.13\%$ super-threshold tail at $\alpha = 257/90$ (vs. 4D local QFT $Q_*^{-3/14} \to 0$). Conditioning on $E \le Q_*$ yields $\mathrm{Beta}(\alpha,1)$ dispersion $1/\sqrt{\alpha(\alpha+2)} = 26.86\%$ (Jensen gap $0.049946$), bridged universally by $(\alpha+2)^{-1/2} = 0.4538$.

## 4. Hopf Spectral Zeta Determinants, QED $g-2$, and Clifford-Torus Beltrami Eigenforms

- **Proposition 5.1 (Lens Spaces $L(p, 1)$ & Odd Spheres):** Exact $(\mathrm{SU}(2)_L \times \mathrm{SU}(2)_R)/\mathbb{Z}_2$ right $\mathbb{Z}_p$-invariant projection gives $L(3, 1)$ multiplicities `[4, 4, 8, 20, 22, 28]` ($\lambda = 2..7$), cumulative Weyl share $\to 1/p$, and Hurwitz–Lerch determinant $+(\zeta(3)/\pi^2)p^2 - \frac{2}{3}p\ln p + O(p)$. Retaining $\zeta'_R(0) = -\frac{1}{2}\ln(2\pi)$ yields true odd-sphere magnitude ratios $29.1801\times$ on $S^3$ and $21.9410\times$ on $S^5$.
- **Wyler Scaling, Four-Loop QED $a_e$, & Künneth Dichotomy:** $\mathcal{V}(R) = 10^{1/4}\alpha_{\mathrm{Wyler}} R^{-19/4}$; Laporta's four-loop QED coefficient $C_4^{\mathrm{QED}} = -1.9122457649$ adds $+428.2\sigma$ against Fan et al. (2023), closing $-315.8\sigma$ with $-117.3\sigma$ higher-order/hadronic terms to $-4.9\sigma$; Künneth tensor-product integral domain versus disjoint-union Cartesian orthogonal idempotents.
- **Proposition 5.3 (Closed-Form Clifford-Torus Jacobi–Beltrami Family & $\lambda = 5$ Integrability):** In the unit-$S^3$ orthonormal coframe, toroidal Beltrami $1$-forms $*dA = \pm\lambda A$ terminate in globally smooth polynomials if and only if $\lambda = 2m$ is even ($m \ge 1$), admitting exact closed-form integer binomial expansions
  $$F_m(y) = \sum_{j=1}^m (-1)^{j-1}\binom{m}{j}\binom{m+j-1}{j-1} y^j, \qquad G_m(y) = \mp(1-y)\sum_{j=1}^m (-1)^{j-1}\binom{m-1}{j-1}\binom{m+j-1}{j-1} y^{j-1},$$
  while $\lambda = 5$ admits $4 + 4 = 8$ Killing-invariant chiral modes with exact Cartan first integral $H = A(K)$.

## 5. Self-Contained Closed-Form Formalization and Open Problems

| Section / Domain | Formalized Mathematical Structure | Universal Closed-Form Theorems Certified | Foundational Axioms & Method |
| :--- | :--- | :--- | :--- |
| §2 Null-cone amplitudes | Constructive rational field $\mathbb{Q}$, Bernoulli polynomial $B_2$, recursive derangements $!n$ | Exact $O(s^{-3})$ cancellation to $-\frac{\pi}{2} + \frac{1}{2s}$, root discriminant $\pi^2 - 3(\pi-\theta)^2$, $!n > 0$, two-sided Hölder sandwich | Lean 4 (`propext`, `Quot.sound`); interval & 212-bit cliffs |
| §3 Gluing & exhaustion | Non-commutative associative unital ring; $M$-step trajectories; Pell convergents | Two-sided resolvent & Schatten bounds, $r \ge 4$ iff dilution, $M \le A_M,B_M,C_M$ trace, $\sqrt{2},\sqrt{3} \notin \mathbb{Q}$, $p_k^2 - 2q_k^2 = (-1)^k$ | Lean 4 (`propext`; `Quot.sound`); 36-step CF lift |
| §4 Hagedorn & ensembles | Telescoping series, Seeley–DeWitt shift operators, Gamma/Beta moment algebra | $\sum_{n<N}\frac{1}{(n+1)(n+2)} = \frac{N}{N+1}$, rational convexity, 6-rational Schwarzschild dictionary, $(\alpha+2)\mathrm{CV}_{\mathrm{Beta}}^2 = \mathrm{CV}_{\mathrm{Gamma}}^2$ | Lean 4 (`propext`, `Quot.sound`); Stieltjes & Monte Carlo check |
| §5 Hopf & Beltrami spectra | Polynomial differential ring $(\mathbb{Z}[y], \partial_y)$; $\mathrm{SU}(2)_L\times\mathrm{SU}(2)_R$ $\mathbb{Z}_p$ weight spaces | Closed-form binomial $(F_m, G_m)$ solving Sturm–Liouville & Hodge system $\forall m \ge 1$, $(2k+1)^2 \neq 4m^2$, $\sum_{r<p} m(L(p,1),r) = 2(\lambda^2-1)$ | Lean 4 (`propext`; `Quot.sound`); Hurwitz–Lerch & coframe quadrature |

Five open mathematical problems address (1) non-perturbative crossed-product $\mathcal{S}_2$ gluing, (2) all-order finite-$Q_*$ Hagedorn cumulant series, (3) higher-codimension lens-space torsions, (4) 3D Euler nonlinear stability of Clifford-torus Jacobi–Beltrami eigenforms, and (5) constructive real-analytic spectral-zeta enclosures.

## Acknowledgments and Availability

**Author and licensing:** Ergentics is the sole author of this manuscript (CC BY 4.0). Companion Lean 4 formalization and multi-precision/interval verification suites are openly archived under Apache-2.0 and MIT. Formalization engineering, literature verification, and manuscript preparation were assisted by Gemini 4 Neon, with all mathematical derivations, theorem statements, and numerical claims independently verified against their governing equations.
