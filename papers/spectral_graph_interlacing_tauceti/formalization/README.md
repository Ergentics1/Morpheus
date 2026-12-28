# Paper #21 Edition 3 Mathlib4 `v4.36.0` Palomar 3-Kernel Companion (`MorpheusSGI21`)

**Author:** Ashton Wilson (Ergentics, LLC)  
**Repository License:** MIT (`LICENSE` at repository root); individual Lean source files carry Apache License 2.0 (`LICENSE-APACHE`, `Copyright (c) 2026 Ergentics LLC. All rights reserved.`)  
**Toolchain:** `leanprover/lean4:v4.36.0` + `Mathlib4 v4.36.0` (`-DwarningAsError=true`, `-DautoImplicit=false`)

Isolated Mathlib4 `v4.36.0` statement–proof separated formalization backing **Morpheus Paper #21 Edition 3** (*Sharp Eigenvalue Localization, Rank-One Interlacing, and Universal-Cover Spectral Obstructions*) and unifying all four merged upstream `TauCetiProject/TauCeti` pull requests (`#54991`, `#59188`, `#59228`, `#59222`).

## Modular Reusable Library API (`MorpheusSGI21/API/`, `8` Modules)

- `MorpheusSGI21.API.MatrixLocalization` — Universal Brauer-in-Geršgorin, division-free cyclic-shift Brualdi-in-Brauer, constructive Varga cycle scaling, strict-upper-triangular acyclicity & exact Theorem 3 `M_red`, simultaneous 4-link separation on `M_*`, universal equimodular phase alignment, unconditional `M_b`/`B` boundary witness, and complete `A_{2SCC}(α)` adaptive scaling equivalence `ε < 2/α`.
- `MorpheusSGI21.API.InterlacingTheory` — Single-summand and arbitrary-finite-support two-summand independent `2×2` expected characteristic polynomial splitting, symmetric rank-2 obstruction (`0`, `2I_2`) + `ERR-SGI-04` refutation, universal `2×2` Cauchy interlacing, arbitrary-$n$ Matrix Determinant Lemma + pole alternation + IVT root existence, exact `3×3` mixed minors, unconditional $m = 2$ Rayleigh equivalence, and arbitrary-degree Pólya–Schur real-rootedness preservation.
- `MorpheusSGI21.API.K4LiftCensus` — Complete kernel-checked `64`-signing census and `216`-lift `3`-lift census of `K_4` directly from literal `4×4` and `12×12` adjacency matrices (`48+8+8=64`; `22` disconnected, `0` bipartite, `158` Ramanujan incl. `6` truncated tetrahedra, `36` non-Ramanujan; exact expected polynomials and 4-root IVT enclosure).
- `MorpheusSGI21.API.RegularGraphWalks` — Serre parity, Kesten–McKay tree-walk tables `T_3(0..10)` & `T_4(0..8)`, universal `SimpleGraph` closed-walk floor `T_d(k) ≤ (A^k)_{vv}`, exact `k = 3` triangle excess iff, minimal `8`-vertex connected cubic `ERR-SGI-05` witness `G_8^tri`, universal `SimpleGraph` Alon–Boppana trace floor & cubic `n ≤ 15` Tier-2 bound, universal `SimpleGraph` girth-`≥ 5` Moore-shell Rayleigh eigenvector theorem, and exact `n = 12` Truncated Tetrahedron & `n = 14` $G_{14}^*$ extremizers.
- `MorpheusSGI21.API.IharaLoop` — Local & $n$-eigenvalue Ihara–Bass Ramanujan circle iff and completed functional equation, weighted `2×2` Schur block, exact `12×12` `K_4` & `10×10` `K_4 - e` Hashimoto traces, Kesten–McKay cavity/root elimination, unconditional `upperHalfSqrt` principal Stieltjes branch, unconditional `rightHalfSqrt` perturbed cavity Citardauq construction & stability bound, and universal real-exponent Ward crossover `n^{-2/3} < n^{-1/2}`.
- `MorpheusSGI21.API.ResolventWard` — Polymorphic Hermitian spectral resolvent (`hermitianResolvent`, `normalizedStieltjes`), two-sided inverse, First Resolvent Identity, exact row-wise & tracial Ward identities, and universal deterministic edge-exclusion theorem (`eigenvalue_exclusion_of_stieltjes_im_lt`).
- `MorpheusSGI21.API.LoopHierarchy` — Arbitrary-order `k`-point resolvent loop products (`multiResolvent`), spectral trace collapse, recursive divided-difference loop-hierarchy identity, full `MeasureTheory.IsProbabilityMeasure` `L^{2p}(ℙ)` Markov loop-stability tail bound, end-to-end probabilistic spectral-edge rigidity theorem, and `N → ∞` asymptotic moment vanishing.
- `MorpheusSGI21.API.GraphSpectrum` — Minimal-polynomial spectral containment (`eigenvalue_isRoot_of_aeval_eq_zero`), Rayleigh–Ritz bounds, deflated `d`-regular Rayleigh–Ritz on `1^⊥`, exact `±√c` eigenvector extraction from `A^2 v = c v`, universal `SimpleGraph.adjMatrix` `d`-regular quartic-moment spectral floor, and `O(m)` sparse `Vec20` + `PolyFactor` polynomial annihilation engine.

## Targets (`20/20` Complete `proved` `V1`, Accepted under 3-Kernel `lake comparator`)

1. `MorpheusSGI21Challenge.brauer_oval_subset_gersgorin_and_strict_sharpening`
2. `MorpheusSGI21Challenge.brualdi_cycle_subset_brauer_and_strict_sharpening`
3. `MorpheusSGI21Challenge.varga_scaling_outside_brualdi_and_reducible_obstruction`
4. `MorpheusSGI21Challenge.rank_one_expected_charpoly_splits_2x2`
5. `MorpheusSGI21Challenge.cauchy_rank_one_interlacing_2x2`
6. `MorpheusSGI21Challenge.rank_two_mixture_breaks_real_splitting`
7. `MorpheusSGI21Challenge.k4_universal_cover_walk_excess`
8. `MorpheusSGI21Challenge.alon_boppana_trace_spectral_floor`
9. `MorpheusSGI21Challenge.mstar_four_link_separation_and_global_neumann_residual`
10. `MorpheusSGI21Challenge.equimodular_boundary_realization_universal`
11. `MorpheusSGI21Challenge.rank_one_secular_collapse_and_pole_alternation`
12. `MorpheusSGI21Challenge.rayleigh_m2_unconditional_iff_and_polya_schur_step`
13. `MorpheusSGI21Challenge.universal_moore_shell_obstruction_and_exact_n14_cubic_closure`
14. `MorpheusSGI21Challenge.ihara_bass_ramanujan_circle_and_completed_functional_eq`
15. `MorpheusSGI21Challenge.kesten_mckay_loop_equations_and_perturbed_stability_bound`
16. `MorpheusSGI21Challenge.k4_matching_poly_and_3lift_ramanujan_root_enclosure`
17. `MorpheusSGI21Challenge.op1_k4_lift_peak_mechanism_and_r5_onset`
18. `MorpheusSGI21Challenge.op2_extremal_cubic_n16_n18_n20_exact_sqrt5_plateau`
19. `MorpheusSGI21Challenge.op3_hermitian_resolvent_ward_and_edge_exclusion`
20. `MorpheusSGI21Challenge.op3_probabilistic_loop_hierarchy_edge_rigidity`

Literal permitted axioms: `[propext, Classical.choice, Quot.sound]` (`0 sorryAx`, `0 Lean.ofReduceBool`, `0 unsafe`/`partial`/`axiom`).
