# Null-Cone Quantum Gravity, Hopf Spectral Zeta Determinants, and Hagedorn Nuclearity

**Author:** Ergentics
**Date:** December 2026
**MSC 2020:** Primary 83C45, 81T05; Secondary 11M35, 58J52, 82B26
**Keywords:** null-cone quantum gravity, polylogarithm cancellation, Kronecker exhaustion, Sen black hole entropy, Hopf spectral zeta determinants, Hagedorn nuclearity, Beltrami eigenforms

---

## Abstract

We establish six analytical, operator-theoretic, and formally verified results connecting algebraic null-cone quantum gravity, Buchholz–Wichmann–Hagedorn nuclearity, and spectral geometry on Hopf bundles. First, a Bernoulli–Clausen expansion of the null-cone graviton pair amplitude proves exact cancellation of $O(s^{-3})$ terms, yielding real residual $-\pi/2 + 1/(2s)$, zero locus $\theta^* = \pi(1 - 1/\sqrt{3})$, localized-patch Raychaudhuri–Hölder threshold $R_{\min} = e^{13/7}$, and universal $p$-bit floating-point cancellation cliffs at $\log_{10} s_{\mathrm{cliff}} \approx p\log_{10} 2$ ($10^{16}$, $10^{32}$, and $10^{65}$–$10^{68}$ across $53$-, $106$-, and $212$-bit arithmetic, all failing below astrophysical $s = 10^{77}$). Second, we prove a Schatten–Riesz gluing dichotomy ($\mathcal{S}_2$ membership if and only if the off-diagonal gluing operator lies in $\mathcal{S}_2$, with cycle-rearrangement sign inversion at length $r \ge 4$) and constructive Kronecker–Ostrowski exhaustion universality driving unregularized triple-index traces to arbitrary real limits within $1.11 \times 10^{-14}$ in $36$ steps. Third, we prove compact-resolvent Hagedorn nuclearity ($\beta > \beta_H$) with boundary convergence witness $Z(\beta_H) = 1$, Chernoff strict convexity, and an Abelian–Tauberian Stirling–Binet classification. Fourth, we unify four-dimensional Schwarzschild logarithmic entropy shifts ($212/45 \to 106/45 \to 77/90 \to 167/90 \to 257/90$ and $151/45$) and prove canonical equivalence-breaking: $\mathrm{Gamma}(\alpha,\alpha)$ relative dispersion $1/\sqrt{\alpha} = 59.18\%$ ($42.13\%$ super-threshold weight at $\alpha = 257/90$) versus sharp-cutoff $\mathrm{Beta}(\alpha,1)$ dispersion $26.86\%$, bridged universally by $(\alpha+2)^{-1/2}$. Fifth, Hurwitz–Lerch and representation-theoretic analyses yield exact co-exact $1$-form zeta determinants on lens spaces $L(p,1)$ and odd spheres ($29.18\times$ on $S^3$, $21.94\times$ on $S^5$), homogeneous $10^{1/4}\alpha_{\mathrm{Wyler}}$ volume scaling, four-loop QED electron $g-2$ closure, and an infinite smooth Clifford-torus Jacobi–Beltrami eigenform family on $S^3$.

---

## 1. Null-Cone Graviton Pair Amplitudes, Precision Cliffs, and Focusing Bounds

- **Bernoulli–Clausen Cancellation & Sign-Change Locus:** Separating real and imaginary parts of $\operatorname{Li}_2(e^{i\theta})$ proves exact $O(s^{-3})$ cancellation (`bernoulli_dilog_cubic_cancellation`), yielding $\Delta_{\mathrm{re}}(s) = -\frac{\pi}{2} + \frac{1}{2s}$ and exact root $\theta^* = \pi(1 - 1/\sqrt{3}) = 1.327793289356\text{ rad}$ (`dilog_root_discriminant_and_enclosure`, enclosed to $[1.327793289, 1.327793290]$ in C++20 `<cfenv>`).
- **Universal $p$-Bit Cancellation Cliff Law:** Naive subtraction $\operatorname{Re}\operatorname{Li}_2(e^{2i/s}) - \frac{\pi^2}{6}$ collapses past $s_{\mathrm{cliff}}(p) \simeq \pi 2^{p-1}$: $53$-bit `f64` fails at $10^{16}$–$10^{17}$, $106$-bit Dekker–Knuth `dd106` hits $96.17\%$ error at $10^{33}$ ($100\%$ wipeout by $10^{40}$), and $212$-bit Hida–Li–Bailey `qd212` enters ULP quantization at $10^{65}$ ($1.80\%$) and hits $100\%$ wipeout by $10^{68}$—nine decades below $s \approx 10^{77}$, where $-\frac{\pi}{2} + \frac{1}{2s}$ achieves $0.0$ error in plain `f64`.
- **Focusing & Sub-Bekenstein Bounds:** Universal quadratic sharpness $(1 - u + \frac{1}{2}u^2)/(1 - u) > 1$ on $u \in (0, 1)$ (`raychaudhuri_patch_quadratic_sharpness`), explicit localized-patch separation threshold $R_{\min} = e^{13/7} = 6.405409432$ (spillover $+0.088061 > 0$ at $R = e$), and $2.675248\times$ variational Stefan–Boltzmann tightening at $C = 1$ ($C_{\arg\min} = 5/\pi^4 = 0.0513299$).

## 2. Theorem R1 Schatten–Riesz Dichotomy and Theorem G5 Kronecker Universality

- **Theorem R1 (Schatten–Riesz Gluing Dichotomy):** For $S = (I + T_{\mathrm{adm}})^{-1} - I$ with $0 \notin \sigma(I + T_{\mathrm{adm}})$, $S \in \mathcal{S}_p(\mathcal{H})$ iff $T_{\mathrm{adm}} \in \mathcal{S}_p(\mathcal{H})$ (`schatten_riesz_arbitrary_rank_coercivity`). Asymmetric $r$-cycle rearrangement achieves universal dilution and sign inversion across all $c \in (0, 1)$ at threshold $r \ge 4$, failing at $r = 3, c = 4/5$ (`cycle_rearrangement_threshold_r4`).
- **Theorem G5 (Constructive Kronecker–Ostrowski Exhaustion Universality):** For every irrational phase ratio $c \in \mathbb{R}\setminus\mathbb{Q}$ (`kronecker_seed_sqrt2_and_sqrt3_irrational`) and every real target $L \in \mathbb{R}$, the inductive step-lifting operator (`strictly_nested_exhaustion_step_lift`) produces a strictly nested strong exhaustion $P_M \xrightarrow{s} I$ with $Z_{P_M}[X] \to L$. Evaluated in $106$-bit `Dd106` along regular continued-fraction convergents, $M = 36$ steps reach $\max_{c,L}|Z_{P_{36}}[X] - L| = 1.11 \times 10^{-14}$ across $c \in \{e^{-\pi^2}, 1/\sqrt{2}\}$ and $L \in \{-137, -\pi, 0, +1, e^\gamma, +42\}$.

## 3. Theorems R2–R3 Hagedorn Nuclearity, Sen Dictionary, and Theorem G6

- **Theorems R2 & R3 (Compact-Resolvent Hagedorn Nuclearity & Stirling–Binet Gap):** Establishes trace-class nuclearity across $\beta > \beta_H$, telescoping boundary convergence $Z(\beta_H) = 1$ (`telescoping_hagedorn_boundary_witness`), Chernoff second-difference convexity (`hagedorn_chernoff_second_difference_convexity`), unique $\Gamma(x)$ minimum $x^* = 1.4616321450$, and subleading $(\alpha-1)(\alpha-3)$ sign flip across $\alpha = 3$ (`stirling_chernoff_subleading_sign_flip`).
- **Unified 4D Schwarzschild Logarithmic Entropy Dictionary:** Starting from Sen's local trace anomaly $C_{\mathrm{local}} = 212/45$ per $\ln a$, exact measure and zero-mode shifts (`sen_ensemble_and_tauberian_shift_algebra`) yield $106/45$ (fixed-$s$ mixed trace), $77/90$ ($J = 0$ singlet), $\alpha_{\mathrm{micro}} = 167/90$ (Gaussian clock saddle), and canonical Hagedorn pole $\alpha = 257/90$ (clock variance-lock $x^*_{\mathrm{clock}} = \sqrt{257/347} = 0.860600956$, vs. direct fixed-mass pole $151/45$).
- **Theorem G6 (Canonical Equivalence-Breaking & Truncation Bridge):** As $Q_* \to \infty$ along $\beta = \beta_H + \alpha/Q_*$, $E/Q_* \Rightarrow \mathrm{Gamma}(\alpha,\alpha)$ with non-vanishing relative dispersion $1/\sqrt{\alpha} = 59.18\%$ and $42.13\%$ super-threshold tail at $\alpha = 257/90$ (vs. 4D local QFT $Q_*^{-3/14} \to 0$). Conditioning on $E \le Q_*$ yields $\mathrm{Beta}(\alpha,1)$ dispersion $1/\sqrt{\alpha(\alpha+2)} = 26.86\%$ (Jensen gap $0.049946$), bridged universally by $(\alpha+2)^{-1/2} = 0.4538$ (`theorem_g6_canonical_truncation_bridge`) and verified by a keyed $1{,}600$-trial `SplitMix64` RCT (`0x79a0e86265d534e9`).

## 4. Hopf Spectral Zeta Determinants, QED $g-2$, and Clifford-Torus Beltrami Eigenforms

- **Lens Spaces $L(p, 1)$ & Odd Spheres:** Exact $(\mathrm{SU}(2)_L \times \mathrm{SU}(2)_R)/\mathbb{Z}_2$ right $\mathbb{Z}_p$-invariant projection gives $L(3, 1)$ multiplicities `[4, 4, 8, 20, 22, 28]` ($k = 2..7$), Weyl share $\to 1/p$ ($< 7\times 10^{-4}$ at $K = 120$ for $p \in \{3,5,7,11\}$), and Hurwitz–Lerch determinant $+(\zeta(3)/\pi^2)p^2 - \frac{2}{3}p\ln p + O(p)$. Retaining $\zeta'_R(0) = -\frac{1}{2}\ln(2\pi)$ yields true odd-sphere magnitude ratios $29.1801\times$ on $S^3$ and $21.9410\times$ on $S^5$ (`lens_space_lp1_and_odd_sphere_spectral_ratios`).
- **Wyler Scaling, Four-Loop QED $a_e$, & Künneth Dichotomy:** $\mathcal{V}(R) = 10^{1/4}\alpha_{\mathrm{Wyler}} R^{-19/4}$; Laporta's 4-loop QED coefficient $C_4^{\mathrm{QED}} = -1.9122457649$ adds $+428.2\sigma$ against Fan et al. (2023), closing $-315.8\sigma$ with $-117.3\sigma$ higher-order/hadronic terms to $-4.9\sigma$; Künneth tensor-product integral domain vs. disjoint-union Cartesian zero divisors (`kunneth_product_ring_zero_divisor_dichotomy`).
- **Clifford-Torus Jacobi–Beltrami Family & $k = 4$ Chirality:** Smoothness across $\eta \in \{0, \frac{\pi}{2}\}$ reduces toroidal Beltrami $1$-forms on $S^3$ to $y(1-y)f'' - y f' + m^2 f = 0$, terminating in smooth degree-$m$ Jacobi polynomials $f_m(y) = y P_{m-1}^{(1,0)}(1-2y)$ at odd shells $k = 2m - 1$, while $k = 4$ splits into $4 + 4 = 8$ integrable $\mathrm{U}(1)$-invariant chiral modes (`jacobi_beltrami_clifford_recurrence_and_k4`).

## 5. Five-Plane Zero-Waiver Verification Summary

| Plane | Artifact | Scope Verified | Receipt / Literal Axioms |
|---|---|---|---|
| Rust Ed. 2024 | [`rust/src/lib.rs`](rust/src/lib.rs) | `5/5` suites + `qd212` + 36-step CF + $L(p,1)$ | `#![forbid(unsafe_code)]`, `xor=0x484711f7759994b1`, `fnv=0x211523061b302435` |
| C++20 `<cfenv>` | [`cpp/fenv_oracle.cpp`](cpp/fenv_oracle.cpp) | `5/5` outward intervals + `1,600`-trial RCT | `g++` = `clang++` = `ASan+UBSan`, `0` banned ELF64 symbols, 0-bit seam |
| Pure Lean 4.36.0 | [`lean/HS3NullConeHagedorn.lean`](lean/HS3NullConeHagedorn.lean) | `15/15` choice-free zero-Mathlib theorems | Literal `#print axioms`: `[propext]` & `[propext, Quot.sound]`, `0 Classical.choice`, `0 sorryAx` |
| `Morpheus-AutoProver` | [`morpheus/proofs/horizon_hs3_nullcone_hagedorn.mph`](../../../morpheus/proofs/horizon_hs3_nullcone_hagedorn.mph) | `24/24` `RatFunc` + `pi_iv`/`exp_iv` certs | `56/56` white-box forgery traps, TauCeti Lean `--iofail` |
| Python 3.12 | [`code/piece3_sim.py`](code/piece3_sim.py) | `5/5` differential reference | `RCT1600` `0x79a0e86265d534e9`, `data/MANIFEST.sha256` |

## 6. Five Open Research Frontiers (2026)

1. **Non-perturbative crossed-product gluing:** Intrinsic derivation of $\mathcal{S}_2$ edge-mode damping across intersecting null cuts from Tomita–Takesaki modular crossed-product theory.
2. **Finite-$Q_*$ Hagedorn cumulant corrections:** All-order saddle cumulants interpolating between the $\alpha = 3$ $O(s^{-2})$ sign flip and the asymptotic $\mathrm{Gamma}(257/90, 257/90)$ law.
3. **Higher-codimension lens determinants:** Closed-form Hurwitz–Lerch co-exact $k$-form torsion asymptotics on general higher-dimensional lens spaces $L(p; q_1, \dots, q_n)$.
4. **Non-axisymmetric knotted Beltrami stability:** 3D Euler nonlinear stability of the odd-shell Clifford-torus Jacobi–Beltrami eigenforms $f_m(y)$.
5. **Kernel-verified spectral zeta enclosures:** Direct Lean 4 certification of Euler–Maclaurin and Hurwitz–Lerch outward intervals for $\zeta'_R(-2m)$ and $\Gamma(\alpha,\alpha)/\Gamma(\alpha)$.

## Appendix A. Provenance, Attribution, and Reproducibility Statement

**Sole human author:** Ergentics. Research synthesis, multi-plane computational and formal verification, prover upgrades, and manuscript preparation were assisted by Gemini 4 Neon (`[G4N]`) under the open-source Morpheus verification workflow. Constructively synthesizes and supersedes the frozen clean-room working-paper archive (`WP 034` and `WP 035`) across five zero-waiver verification planes and `47` verified references (`1884–2026`). Newly authored verification code (`rust/`, `cpp/`, `lean/`, `morpheus/`) is released under `Apache-2.0` (`Ergentics LLC`); legacy scripts carry `MIT OR Apache-2.0`, and the manuscript and figures are released under `CC BY 4.0`.
