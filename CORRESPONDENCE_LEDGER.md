# Morpheus End-to-End Correspondence Principle Ledger

> **Auto-generated from [`data/correspondence/correspondence_ledger.json`](data/correspondence/correspondence_ledger.json)** by [`tests/correspondence_audit.py`](tests/correspondence_audit.py) and zero-crate Pure Rust [`tests/correspondence_rust/`](tests/correspondence_rust/). Do not hand-edit — regenerate via `--emit-md` and verify byte-exact parity in `CI-15`.

## Core Thesis Contract

> **Every deeper theory must smoothly contain the older theory inside its proven dimensionless regime, with a quantifiable error bound on the mismatch.**

- **Schema Version:** `1.0.0` (`CC-BY-4.0`)
- **Formal Oracle:** [`tests/correspondence_lean/`](tests/correspondence_lean/) (`leanprover/lean4:v4.36.0`, `0 sorryAx`, `0 Lean.ofReduceBool`)
- **Keyed Seam Seed:** `0x4d4f525048434f52` (`SplitMix64` + `FNV-1a64` bit-exact cross-language parity)
- **Verification Planes (5):** `Lean 4.36.0 (Zero-Mathlib Formal Oracle)` · `Pure Python 3.12+ (Zero External Dependencies)` · `Zero-Crate Pure Rust (#![forbid(unsafe_code)])` · `Freestanding Zero-Heap Hardware-FENV C++20 (g++ & clang++)` · `Pure Swift 6.4 (Zero External Dependencies)`

## Executable Multi-Language Correspondence Kernels (`K1`–`K8`)

| Kernel | Portfolio Coverage | Deeper Theory -> Older Limit | Dimensionless Regime | Quantifiable Error Bound | Lean 4 Proofs |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **K1** | `C-1`, `C-4`, `C-9` | Exact Nauru Y = GP(12,5) Ihara-Hashimoto closed walks N_Y(m) and Mobius prime cadences pi_Y(m) from spectrum {3^1, -3^1, 2^6, -2^6, 1^3, -1^3, 0^4} -> Bipartite 3-regular Graph Prime Number Theorem asymptotic 2^(m+1) (resp. 2^(m+1)/m) | `eps = 2^(-m/2)` on even m in [6, 24] (eps in [2^(-12), 2^(-3)]) | `|N_Y(m)/2^(m+1) - 1| <= 22*eps + 13*eps^2 and |m*pi_Y(m)/2^(m+1) - 1| <= 24*eps` | `c03_k1_nauru_spectrum_and_ramanujan_roots`, `c04_k1_nauru_hashimoto_walk_correspondence`, `c05_k1_non_ramanujan_53edo_obstruction` |
| **K2** | `C-3` | Exact dominant branch lambda_0(phi) = sqrt(5 + 4*cos(phi/4)) of flux-twisted triad adjacency A_phi -> Untwisted 3-regular spectrum + quadratic dispersion 3 - phi^2/48 | `eps = phi` on phi in (0, 2] subset [0, phi_c] (phi_c = 4*arccos(3/4)) | `0 <= lambda_0(phi) - (3 - phi^2/48) <= phi^4 / 24576` | `c06_k2_flux_quartic_envelope_lower`, `c07_k2_flux_quartic_envelope_upper`, `c08_k2_ramanujan_threshold_exact` |
| **K3** | `C-2`, `C-2'`, `C-2''` | Exact 24-vertex triad non-backtracking prime-cadence winding distribution P_m(w) = pi(m, w)/pi(m) -> Nested Gaussian CLT N(0, m/24) < 4th-order Edgeworth Q_m^(4) < 6th-order C6 Edgeworth Q_m^(6) | `eps = 1/m` on even m in [16, 40] (eps in [1/40, 1/16]) | `TV6 < TV4 < TV2 with TV2 <= 0.75/m, TV4 <= 4.2/m^2, TV6 <= 60/m^3 and |m*kappa_ex + 17/2| <= 14*m^2*2^(-m/2)` | `c09_k3_edgeworth_wick_algebraic_laws`, `c10_k3_hermite_basis_identities` |
| **K4** | `C-6`, `C-7` | Exact zero-spin equilateral-pole Hopf kinetic ratio R_deep(q) = q^2 / (1 - q^2) (Theorem G1) -> Small-amplitude linearized point-mass Kepler ratio R_old(q) = q^2 | `eps = q` on q in (0, 1/2] | `0 <= R_deep(q) - R_old(q) = q^4 / (1 - q^2) <= (4/3) * q^4` | `c11_k4_hopf_shape_quartic_envelope`, `c12_k4_hopf_out_of_regime_violation` |
| **K5** | `C-8` | Exact cancellation-free Delta_re(s) = -pi/2 + 1/(2s) and Hagedorn Gamma(alpha, alpha) dispersion 1/sqrt(alpha) -> Macroscopic asymptotic -pi/2 (1/s -> 0) and naive binary64 subtraction of pi^2/6 (NEG-W19) | `eps = 1/s` on s in [10^2, 10^300] (eps in [10^(-300), 10^(-2)]) | `|Delta_re(s) - (-pi/2)| = 1/(2s) = eps/2 (< 1 ULP across s <= 10^300)` | `c13_k5_cancellation_free_algebraic_identity`, `c14_k5_hagedorn_dispersion_monotone` |
| **K6** | `C-16` | DeTemple accelerated sequence gamma_N^DT = H_N - ln(N + 1/2) with O(1/N^2) error 1/(24*N^2) -> Classical Euler harmonic limit gamma_N^cl = H_N - ln(N) with O(1/N) error 1/(2*N) | `eps = 1/N` on N in [10, 10000] (eps in [10^(-4), 10^(-1)]) | `1/(24*(N+1)^2) < gamma_N^DT - gamma < 1/(24*N^2) and 0 < 1/(2N) - (gamma_N^cl - gamma_N^DT) <= 1/(8*N^2)` | `c15_k6_detemple_pade_containment_envelope`, `c16_k6_detemple_monotonic_contraction` |
| **K7** | `C-17` | Exact zero-libm algebraic cubic envelope (p^2/(p^2-1))^(1/3) < 1 + 1/(3*(p^2 - 1)) (lem:euler) -> First-order analytic Taylor expansion 1 + 1/(3p^2) of (1 - p^(-2))^(-1/3) | `eps = 1/p^2` on primes p in [2, 1999] (eps in [2.5e-7, 1/4]) | `0 < (1 + 1/(3*(p^2-1))) - (1 + 1/(3p^2)) <= (4/9)*eps^2 and cubic excess (9p^2-8)/(27*(p^2-1)^3) <= (2/3)*eps^2` | `c17_k7_euler_cubic_identity_and_taylor_recovery`, `c18_k7_euler_cubic_excess_envelope` |
| **K8** | `C-5`, `C-10`, `C-11`, `C-12`, `C-13`, `C-14`, `C-15` | Higher-order Bochner-positive Fejer-Riesz kernel f_eps(t) = |P_0(t) + eps*R(t)|^2 >= 0 -> Baseline single-cosine Odlyzko kernel f_0(t) = |P_0(t)|^2 = (1 + cos(pi*t))/2 | `eps = harmonic perturbation amplitude` on eps in [2^(-7), 1/2] with |P_0(t)| <= 1, |R(t)| <= 1 | `f_eps(t) >= 0 and sup_t |f_eps(t) - f_0(t)| <= 2*eps + eps^2` | `c19_k8_fejer_riesz_bochner_and_uniform_envelope`, `c20_k8_non_square_negativity_witness` |

## Out-of-Regime & Falsifier Negative Controls

| Kernel | Explicit Negative Control / Breakdown Boundary |
| :--- | :--- |
| **K1** | 53-EDO non-Ramanujan eigenvalue lam = 2.8565 > 2*sqrt(2) gives real Hashimoto root |u| > sqrt(2), breaking the Ramanujan corridor |
| **K2** | Out-of-regime flux phi = 4*pi violates quadratic dispersion (error > 1.28); flux phi < phi_c breaks Ramanujan threshold 2*sqrt(2) |
| **K3** | Naive Gaussian CLT fails the sharp O(1/m^2) 4th-order Edgeworth bound at m = 40 by > 10x (TV2 = 1.086e-2 vs TV4 = 9.951e-4) |
| **K4** | Out-of-regime q = 19/20 = 0.95 yields R_deep = 361/39 = 9.2564, violating the (4/3)*q^4 bound by > 7.69x |
| **K5** | Naive binary64 subtraction (s/2)*((pi^2/6 - th*(2*pi - th)/4) - pi^2/6) suffers 100% catastrophic cancellation at s = 10^17 (NEG-W19) |
| **K6** | Classical Euler sequence at N = 10 has error > 0.048, violating DeTemple's 1/(24*N^2) = 4.17e-4 bound by > 115x |
| **K7** | Out-of-regime singular pole p = 1 (p^2 - 1 = 0) rejected by R-Type domain guard |
| **K8** | Unsquared linear perturbation ((1+cos(pi*t))/2)*(1 + c*cos(pi*t)) for any c > 1 breaks Bochner positivity (< 0, NEG-M27 / RCT-9) |

## Portfolio `CALIBRATIONS.md` Coverage (`C-1`–`C-17`)

| ID | Paper / Track | Executable Kernel(s) | Correspondence Summary |
| :--- | :--- | :--- | :--- |
| **C-1** | Paper #01 | `K1` | 12-EDO Ihara prime cadences -> Graph PNT 2^(m+1)/m (eps = 2^(-m/2)) |
| **C-2** | Paper #01 | `K3` | Discrete winding P_m(w) -> Gaussian local CLT N(0, m/24) (O(1/m) TV) |
| **C-2'** | Paper #01 | `K3` | Discrete winding P_m(w) -> 4th-order Edgeworth (-17/(2m) kurtosis, O(1/m^2) TV) |
| **C-2''** | Paper #01 | `K3` | Discrete winding P_m(w) -> 6th-order C6 Edgeworth (O(1/m^3) TV, 75.3x over C-2) |
| **C-3** | Paper #01 | `K2` | Flux-twisted spectrum A_phi -> untwisted A_0 (3 - phi^2/48 + O(phi^4)) |
| **C-4** | Paper #01 | `K1` | General N-EDO tune reduction -> 12-EDO consonant-triad tune theorem (exact containment) |
| **C-5** | Paper #01 | `K8` | Three-Pincer Poitou-Odlyzko (n <= 8) -> single-field Odlyzko bound (n <= 14) |
| **C-6** | Horizon I (WP 030-031) | `K4` | Exact equilateral-pole Hopf law q^2/(1-q^2) -> small-q Kepler limit q^2 (<= (4/3)q^4) |
| **C-7** | Horizon II (WP 032-033) | `K4` | COM-shifted FDIR & Laplace-constrained 3D L2 -> fixed-COM/unconstrained baseline |
| **C-8** | Horizon III (WP 034-035) | `K5` | Cancellation-free Delta_re(s) = -pi/2 + 1/(2s) & Hagedorn Gamma -> asymptotic -pi/2 |
| **C-9** | Paper #08 (PC-II) | `K1` | Nauru GP(12,5) exact Ihara-Hashimoto corridor & B5 congruence -> bipartite Graph PNT |
| **C-10** | Paper #09 (PC-III) | `K8` | Q(sqrt(7)) congruence, metric gonality & FENV Poitou-Odlyzko -> discrete/FP baseline |
| **C-11** | Paper #10 (PC-IV) | `K8` | Q(sqrt(33)) level-(4) congruence, 9/9 Brandt B(3) & deg-8 FENV -> adjoint/single-plane |
| **C-12** | Paper #11 (PC-V) | `K8` | Fejer-Riesz f_0..f_5 ladder & 8+1 real-quadratic atlas -> single-cosine f_0 baseline |
| **C-13** | Paper #12 (PC-VI) | `K8` | All-degree Dic6 rigidity & Fejer-Riesz f_0..f_8 -> degree <= 2 / f_4 baseline |
| **C-14** | Deg8Closure (v1.2.0) | `K8` | 52/52 imprimitive & solvable primitive closure -> PC-VI 50/52 frontier |
| **C-15** | Paper #13 (PC-VII) | `K8` | Even-primitive 85-square closure & optimal sech(beta*u) tail guard -> Remark 7 floor |
| **C-16** | Paper #14 (Euler-Mascheroni) | `K6` | DeTemple accelerated H_N - ln(N+1/2) (1/(24N^2)) -> classical H_N - ln(N) (1/(2N)) |
| **C-17** | Paper #15 (PC-VIII) | `K7` | Zero-transcendental algebraic Euler bound 1 + 1/(3*(p^2-1)) -> Taylor 1 + 1/(3p^2) & libm |
