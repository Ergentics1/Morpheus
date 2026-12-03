# Morpheus End-to-End Formalization Ledger (`FORMALIZATION_LEDGER.md`)

<!-- DETERMINISTICALLY GENERATED FROM data/formalization/statement_ledger.json BY tests/formalization_audit.py --emit-md. DO NOT HAND-EDIT. -->

Machine-verified statement-to-proof traceability ledger linking canonical AMS `LaTeX` theorem statements directly to Morpheus's **zero-Mathlib Lean 4.36.0** kernel oracles, **Mathlib4 (`v4.36.0`)** companion formalization (`formalization/`), multi-plane compute gates (C++20 `FENV`, Pure Rust, Pure Python), and explicit trust-boundary disclosures (`NEG-W29` anti-facade discipline).

- **Schema:** `v1.0.0` · **Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577fe`)
- **Keyed `SplitMix64` Ledger Seal:** `xor=0x0717a45df86b1557` · `fnv=0x320305c37e61d680` · **License:** `CC-BY-4.0`

## Formalization Tier Definitions (`NEG-W29` Anti-Facade Standard)

| Tier | Meaning |
| :--- | :--- |
| `F1_symbolic_mathlib` | Universal symbolic / real-analytic / algebraic proof directly in Lean 4 + Mathlib4 (zero finite truncation; exact statement formalized over canonical Mathlib types). |
| `F1_symbolic_core` | Universal symbolic / algebraic / inductive proof directly in zero-Mathlib Lean 4.36.0. |
| `F2_kernel_cert_plus_3plane` | Exact Lean 4 kernel witnesses + Mathlib4 algebraic/real bridges paired with independent 3-plane exact/outward compute (C++20 FENV, Pure Rust, Pure Python); remaining search-kernel or classical literature bridge explicitly logged. |
| `F3_3plane_analytic_bridge` | Verified across independent C++20 FENV, Pure Rust, and Pure Python compute planes; formal Lean/Mathlib definition bridge logged as future target. |

## Registered Papers Summary

| Paper | Series | TeX Statements | Tier `F1` | Tier `F2` | Zero-Mathlib Lean | Mathlib4 (`v4.36.0`) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **#15** | `PC-VIII` | `8/8` (`100%`) | `1` | `7` | `40` theorems | `80` bridges |

## Paper #15 (`PC-VIII`): *Complete 50/50 Unconditional Zero-GRH Closure of Totally Real Degree-8 Nauru Free-Core Fields via Dual-Track E6/E7 Hunter-Minkowski Geometry of Numbers, Exact Hermite-Sylvester-Bareiss Certification, and Zassenhaus Round-2*

- **Canonical TeX:** [`papers/complete_deg8_nauru_closure/paper/complete_deg8_nauru_closure.tex`](papers/complete_deg8_nauru_closure/paper/complete_deg8_nauru_closure.tex)
- **Zero-Mathlib Lean 4.36.0:** [`papers/complete_deg8_nauru_closure/lean/`](papers/complete_deg8_nauru_closure/lean/)
- **Mathlib4 (`v4.36.0`) Companion:** [`formalization/`](formalization/) (`MorpheusMathlib.Paper15PC8`)
- **Calibration JSON:** [`papers/complete_deg8_nauru_closure/data/complete_deg8_calibration.json`](papers/complete_deg8_nauru_closure/data/complete_deg8_calibration.json)

### Statement-to-Proof Traceability Matrix

| ID | Statement (`LaTeX` Label) | Tier | Zero-Mathlib Lean | Mathlib4 (`v4.36.0`) | Compute Planes | Depends On |
| :---: | :--- | :---: | :---: | :---: | :--- | :--- |
| `PC8-S01` | **Theorem 3.1** (`\label{thm:slicing}`): Exact Integer E6/E7 Hunter-Schur Enclosures & Universal Power-Sum Laws | `F2_kernel_cert_plus_3plane` | `7` (`3` sym) | `15` (`14` sym) | Py `G1` · Rust `R1` · C++ `C1` | `Paper#01:thm:threepincer`, `PC-VI:thm:52of52`, `PC-VI:thm:solvableprim` |
| `PC8-S02` | **Proposition 3.2** (`\label{prop:luts}`): Universal Graded Characteristic Polynomial Tables -- Zero Index Assumption | `F2_kernel_cert_plus_3plane` | `1` (`1` sym) | `3` (`3` sym) | Py `G1` · Rust `R1` · C++ `C1` | `PC8-S01`, `PC-VII:thm:agl3-s123` |
| `PC8-S03` | **Lemma 3.3** (`\label{lem:euler}`): Universal Zero-Transcendental Algebraic Euler Bound | `F1_symbolic_mathlib` | `2` (`2` sym) | `1` (`1` sym) | Py `G1,P1` · Rust `R1,R6` · C++ `C1,C6` | *(root)* |
| `PC8-S04` | **Theorem 4.1** (`\label{thm:agl3}`): Complete Unconditional Closure of 8T48 = AGL_3(2) (85/85 -> 48/50) | `F2_kernel_cert_plus_3plane` | `5` (`0` sym) | `16` (`1` sym) | Py `G1,G2` · Rust `R1,R3` · C++ `C1,C3` | `PC8-S01`, `PC8-S02`, `PC-VII:thm:agl3-s123`, `PC-VII:thm:stage4` |
| `PC8-S05` | **Theorem 5.1** (`\label{thm:complete-50of50}`): Complete 50/50 Unconditional Zero-GRH Closure of Totally Real Degree-8 Nauru Free-Core Fields | `F2_kernel_cert_plus_3plane` | `13` (`0` sym) | `16` (`1` sym) | Py `G3` · Rust `R2,R3` · C++ `C2,C3` | `PC8-S01`, `PC8-S02`, `PC8-S03`, `PC-VI:thm:52of52`, `PC-VI:thm:solvableprim`, `PC-VII:thm:records` |
| `PC8-S06` | **Corollary 5.2** (`\label{cor:pure-arith}`): Track 1 Pure-Arithmetic Non-Existence Without \|zeta_F(-1)\| = 1,536 | `F2_kernel_cert_plus_3plane` | `9` (`0` sym) | `10` (`0` sym) | Py `G2` · Rust `R3` · C++ `C3` | `PC8-S01`, `PC8-S05`, `PC-VII:thm:records` |
| `PC8-S07` | **Theorem 6.1** (`\label{thm:neg-m51-m52}`): Dual Degree-8 Verification Traps NEG-M51 & NEG-M52 | `F2_kernel_cert_plus_3plane` | `2` (`0` sym) | `18` (`13` sym) | Py `G4,R1` · Rust `R4,R5` · C++ `C4,C5` | `PC8-S01` |
| `PC8-S08` | **Theorem 7.1** (`\label{thm:grand}`): Grand Unconditional 50/50 Degree-8 Nauru Free-Core Closure | `F2_kernel_cert_plus_3plane` | `1` (`0` sym) | `2` (`0` sym) | Py `G4,P1` · Rust `R4,R6` · C++ `C4,C6` | `PC8-S01`, `PC8-S02`, `PC8-S03`, `PC8-S04`, `PC8-S05`, `PC8-S06`, `PC8-S07`, `Paper#01:thm:threepincer`, `PC-VI:thm:52of52`, `PC-VI:thm:solvableprim`, `PC-VII:thm:records`, `PC-VII:thm:a8-36` |

### Trust-Boundary & Bridge Accounting (`NEG-W29` Disclosure)

- **`PC8-S01` (Theorem 3.1, `\label{thm:slicing}` — `F2_kernel_cert_plus_3plane`):**
  - **Proved in Lean 4 / Mathlib4:** Minkowski's Ball Theorem (minkowski_isHermiteBound), primitive-unit integral Z-basis (1, omega_1, ..., omega_{n-1}) of O_K, Hunter's Theorem (1957) (hunter_theorem_of_hermiteBound), unconditional Minkowski-Hunter (hunter_minkowski_totallyReal), and the degree-7 E6 (< 262/7) and degree-8 E7 (< 205/8) Hunter ceilings directly on Mathlib4 [NumberField K] [IsTotallyReal K]; plus all-degree R^n T2^cent invariance, Laguerre-Samuelson, shifted Hankel PSD, deg-8 AM-GM, slice counts (73 and 62), and Schur < 2^54.
  - **Explicit Bridge Boundary:** The sharp classical Hermite lattice constants gamma_6^6 = 64/3 (E6) and gamma_7^7 = 64 (E7) are passed as explicit IsHermiteBound hypotheses into hunter_theorem_of_hermiteBound (while Minkowski's unconditional ball constant is proved in Lean), and Schur's polynomial discriminant extremum theorem (1918) remains cited from literature.
  - **Zero-Mathlib Decls:** `t03_universal_deg8_laguerre_samuelson`, `t04_universal_deg8_hankel_psd`, `t05_universal_deg7_hankel_psd`, `t07_deg7_e6_hunter_ceiling`, `t08_deg8_e7_hunter_ceiling`, `t09_exact_slice_counts`, `t10_deg8_schur_and_amgm_bounds`
  - **Mathlib4 Decls:** `t2Cent_eq_sum_sq_sub`, `t2Cent_translate_invariant`, `t2Cent_neg_invariant`, `universal_laguerre_samuelson_real`, `universal_hankel_psd_real`, `deg8_amgm_constant_term_real`, `e6_e7_real_hunter_ceilings`, `sum_realEmbedding_eq_trace`, `t2CentField_eq_t2NormField_sub`, `minkowski_isHermiteBound`, `exists_integralBasis_zero_eq_one`, `hunter_theorem_of_hermiteBound`, `hunter_minkowski_totallyReal`, `paper15_deg7_e6_hunter_ceiling`, `paper15_deg8_e7_hunter_ceiling`
- **`PC8-S02` (Proposition 3.2, `\label{prop:luts}` — `F2_kernel_cert_plus_3plane`):**
  - **Proved in Lean 4 / Mathlib4:** Exact 2-inert sublattice contraction directly on RingOfIntegers K (two_inert_sublattice_contraction: alpha = c + 2*beta in O_K => T2^cent(beta) = (1/4) * T2^cent(alpha), beta notin Z); exact R^n 2-inert scaling; universal Polynomial Z -> ZMod p root-free divisibility barrier.
  - **Explicit Bridge Boundary:** Graded O_F / p O_F module Jordan-Holder decomposition for arbitrary non-maximal Z[alpha] and exhaustive enumeration of the 6 finite-field lookup tables (18/128, 432/2187, 17505/78125, 170625/823543, 89/256, 1668/6561) are cross-verified identically across C++20, Rust, and Python.
  - **Zero-Mathlib Decls:** `t06_universal_2inert_scaling`
  - **Mathlib4 Decls:** `two_inert_scaling_real`, `no_int_div_of_no_zmod_root`, `two_inert_sublattice_contraction`
- **`PC8-S03` (Lemma 3.3, `\label{lem:euler}` — `F1_symbolic_mathlib`):**
  - **Proved in Lean 4 / Mathlib4:** 100% literal real-analytic inequality (1 - 1/p^2)^(2/3) < 1 - 2/(3*p^2) for every integer p >= 2 over R in Mathlib4 (algebraic_euler_bound_real), plus exact integer cubic identity (3u-2)^3 - 27u(u-1)^2 = 9u-8 >= 28 in zero-Mathlib Lean 4.36.0.
  - **Explicit Bridge Boundary:** Core mathematical inequality is closed 100% end-to-end inside Lean 4 + Mathlib4 (Tier F1); IEEE-754 hardware FE_UPWARD outward rounding across all 303 primes p in [11, 2000] is verified live in dual-compiler C++20 and software-rounded Rust.
  - **Zero-Mathlib Decls:** `t01_universal_euler_cubic_identity`, `t02_universal_euler_positivity`
  - **Mathlib4 Decls:** `algebraic_euler_bound_real`
- **`PC8-S04` (Theorem 4.1, `\label{thm:agl3}` — `F2_kernel_cert_plus_3plane`):**
  - **Proved in Lean 4 / Mathlib4:** Genuine Mathlib Nat.Prime certification of all 6 primes & 7 semiprimes of M_13 (max proper divisor 1567, 1567^2 < 20,134,393); canonical Polynomial Z reducibility proofs (~Irreducible) for Hits #2 & #6; canonical Mathlib group orders |GL_3(F_2)| = 168 and |AGL_3(2)| = 1,344 with 5 not dividing either vs 5 | |A_7| = 2,520; exact Polynomial (ZMod 13) factorization and Mathlib4 Hermite-Sylvester total-reality (Splits & Separable) certification of f_29737 and all 5 cyclotomic/Pohst positive controls.
  - **Explicit Bridge Boundary:** Exhaustive 73-slice degree-7 outward-rounded Rolle-Sturm search (72,224,904 p=2-inert leaves, 632,227 certified TR, 0/13 hits) and Cohen Algorithm 6.1.8 Round-2 index k=1 for f_29737 are verified across dual-compiler C++20 FE_UPWARD, Pure Rust, and Pure Python (Remark rem:scope).
  - **Zero-Mathlib Decls:** `t11_m13_proper_divisor_rigidity`, `t13_positive_controls_bareiss_tr`, `t14_deg7_hits_2_and_6_reducible`, `t15_deg7_f29737_a7_galois_obstruction`, `t16_deg7_hits_1_3_5_exact`
  - **Mathlib4 Decls:** `not_irreducible_of_mul_pos_deg`, `deg7_hit2_not_irreducible`, `deg7_hit6_not_irreducible`, `deg7_f29737_mod13_and_a7_obstruction`, `m13_nat_prime_and_semiprime_rigidity`, `card_GL3_ZMod2`, `card_AGL3_2`, `not_five_dvd_card_GL3_ZMod2`, `not_five_dvd_card_AGL3_2`, `card_A7_and_five_dvd`, `pohst7_totallyReal_and_disc`, `q17_totallyReal_and_disc`, `q32_totallyReal_and_disc`, `q60_totallyReal_and_disc`, `q29Deg7_totallyReal_and_disc`, `f29737_totallyReal_and_disc`
- **`PC8-S05` (Theorem 5.1, `\label{thm:complete-50of50}` — `F2_kernel_cert_plus_3plane`):**
  - **Proved in Lean 4 / Mathlib4:** Canonical Polynomial Z reducibility proof (~Irreducible) of SQ115 Hit #4; universal even-octic composition symmetry q(x^2) over any CommRing R; exact Mathlib4 Hermite-Sylvester total-reality (Splits & Separable over R) and exact polynomial discriminant certification of all 13/13 Track-2 window hits with min d_F = 14,165,877,872 > 15.91 * D_MAX.
  - **Explicit Bridge Boundary:** Exhaustive 62-slice degree-8 outward-rounded Rolle-Sturm search (12,310,084 leaves -> 225,035 certified TR -> 13 window hits) and Cohen Algorithm 6.1.8 Round-2 maximal-order completeness for all 13/13 hits are independently verified across C++20 FE_UPWARD, Pure Rust, and Pure Python (Remark rem:scope).
  - **Zero-Mathlib Decls:** `t26_track2_r2_hit01`, `t27_track2_r2_hit02`, `t28_track2_r2_hit03`, `t29_track2_r2_hit04`, `t30_track2_r2_hit05`, `t31_track2_r2_hit06`, `t32_track2_r2_hit07`, `t33_track2_r2_hit08`, `t34_track2_r2_hit09_global_min`, `t35_track2_r2_hit10`, `t36_track2_r2_hit11_even`, `t37_track2_r2_hit12`, `t38_track2_r2_hit13_even_and_sq115_red`
  - **Mathlib4 Decls:** `sq115_hit4_not_irreducible`, `even_octic_comp_symm`, `track1_and_track2_round2_gap_ratios`, `track2Hit01_totallyReal_and_disc`, `track2Hit02_totallyReal_and_disc`, `track2Hit03_totallyReal_and_disc`, `track2Hit04_totallyReal_and_disc`, `track2Hit05_totallyReal_and_disc`, `track2Hit06_totallyReal_and_disc`, `track2Hit07_totallyReal_and_disc`, `track2Hit08_totallyReal_and_disc`, `track2Hit09_totallyReal_and_disc`, `track2Hit10_totallyReal_and_disc`, `track2Hit11_totallyReal_and_disc`, `track2Hit12_totallyReal_and_disc`, `track2Hit13_totallyReal_and_disc`
- **`PC8-S06` (Corollary 5.2, `\label{cor:pure-arith}` — `F2_kernel_cert_plus_3plane`):**
  - **Proved in Lean 4 / Mathlib4:** All 9/9 Track-1 (WP 095) pure-power-of-2 Lane A Round-2 candidates individually certified totally real (Splits & Separable over R) with exact discriminants in Mathlib4 via our universal Hermite-Sylvester theorem (and independently in zero-Mathlib Lean 4.36.0), with d_F >= 56,547,121,408 > 63.53 * D_MAX.
  - **Explicit Bridge Boundary:** Exhaustive zero-Euler 32,589,797-octic Track-1 enumeration and Cohen Algorithm 6.1.8 Round-2 maximal-order completeness for all 9/9 candidates are verified independently in Pure Rust and Pure Python.
  - **Zero-Mathlib Decls:** `t17_wp095_r2_hit1`, `t18_wp095_r2_hit2`, `t19_wp095_r2_hit3`, `t20_wp095_r2_hit4`, `t21_wp095_r2_hit5`, `t22_wp095_r2_hit6`, `t23_wp095_r2_hit7`, `t24_wp095_r2_hit8`, `t25_wp095_r2_hit9`
  - **Mathlib4 Decls:** `track1_and_track2_round2_gap_ratios`, `track1Hit1_totallyReal_and_disc`, `track1Hit2_totallyReal_and_disc`, `track1Hit3_totallyReal_and_disc`, `track1Hit4_totallyReal_and_disc`, `track1Hit5_totallyReal_and_disc`, `track1Hit6_totallyReal_and_disc`, `track1Hit7_totallyReal_and_disc`, `track1Hit8_totallyReal_and_disc`, `track1Hit9_totallyReal_and_disc`
- **`PC8-S07` (Theorem 6.1, `\label{thm:neg-m51-m52}` — `F2_kernel_cert_plus_3plane`):**
  - **Proved in Lean 4 / Mathlib4:** Complete universal Tier-F1 Mathlib4 proofs of Sylvester's Criterion, the Newton-Girard power-sum / Vandermonde bridge, and Hermite's Real-Root Theorem (1856) over R and C (Splits & Separable <-> H(f).PosDef <-> all leading principal minors > 0); native Mathlib4 refutations (~(Splits & Separable) despite disc > 0) for ALL 3/3 NEG-M51 ghosts (ghost8, ghost15, ghostA8) and BOTH NEG-M52 dual traps (trapFP non-TR, trapFR certified TR), plus direct Vieta real-analytic proof on ghostA8.
  - **Explicit Bridge Boundary:** Hermite (1856) + Sylvester Criterion total-reality equivalence is now proved 100% end-to-end inside Lean 4 + Mathlib4; reproduction of hardware signed 128-bit wrapping overflow (6->8 false positive, 8->6 false rejection in unchecked C/Rust Sturm kernels) remains verified live across dual-compiler C++20, Pure Rust, and Pure Python.
  - **Zero-Mathlib Decls:** `t12_neg_m51_signature42_ghosts_refuted`, `t39_neg_m52_traps_and_cyclotomic_controls`
  - **Mathlib4 Decls:** `neg_m51_ghostA8_shadow_pos_le_three_halves`, `neg_m51_ghostA8_shadow_at_most_two_real_roots`, `neg_m51_ghostA8_not_five_distinct_real_roots`, `posDef_iff_leadingPrincipalMinors_pos`, `posDef_iff_of_ldlt`, `posDef_and_det_of_rat_ldlt`, `newtonPowerSum_eq_sum_pow`, `polyHermiteMatrix_map_eq_vandermonde`, `polyHermiteMatrix_det_eq_vandermonde_sq`, `splits_real_and_separable_iff_hermiteMatrix_posDef`, `splits_real_and_separable_iff_leadingPrincipalMinors_pos`, `splits_real_and_separable_iff_of_rat_ldlt`, `splits_real_and_separable_and_det_of_checkCongruenceList`, `ghost8_not_totallyReal_and_disc`, `ghost15_not_totallyReal_and_disc`, `ghostA8_not_totallyReal_and_disc`, `negM52TrapFP_not_totallyReal_and_disc`, `negM52TrapFR_totallyReal_and_disc`
- **`PC8-S08` (Theorem 7.1, `\label{thm:grand}` — `F2_kernel_cert_plus_3plane`):**
  - **Proved in Lean 4 / Mathlib4:** Genuine canonical Mathlib4 finite-group orders |GL_3(F_2)| = 168, |AGL_3(2)| = 1,344 (via Matrix.card_GL_field and AffineEquiv), |A_8| = 20,160, and |S_8| = 40,320, together with strict corridor-to-Round-2 inequalities across both tracks.
  - **Explicit Bridge Boundary:** Per Remark rem:scope and NEG-E15, end-to-end formalization of Butler-McKay's 50-group classification of S_8, the continuous Poitou-Odlyzko explicit formula, Zassenhaus Round-2 maximal-order completeness on NumberField.discr, and the exhaustive C++/Rust search kernel remains explicitly separated outside Lean and verified across independent zero-shared-cache C++20/Rust/Python compute planes.
  - **Zero-Mathlib Decls:** `t40_master_50of50_unconditional_closure`
  - **Mathlib4 Decls:** `canonical_group_orders_and_corridor_bounds`, `card_A8_and_S8`
