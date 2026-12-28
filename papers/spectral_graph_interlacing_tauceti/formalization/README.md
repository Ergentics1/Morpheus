# Paper #21 Edition 2 Mathlib4 `v4.36.0` Palomar 3-Kernel Companion (`MorpheusSGI21`)

**Author:** Ashton Wilson (Ergentics, LLC)  
**Repository License:** MIT (`LICENSE` at repository root); individual Lean source files carry Apache License 2.0 (`LICENSE-APACHE`, `Copyright (c) 2026 Ergentics LLC. All rights reserved.`)  
**Toolchain:** `leanprover/lean4:v4.36.0` + `Mathlib4 v4.36.0` (`-DwarningAsError=true`, `-DautoImplicit=false`)

Isolated Mathlib4 `v4.36.0` statement–proof separated formalization backing **Morpheus Paper #21 Edition 2** (*Sharp Eigenvalue Localization, Rank-One Interlacing Families, and Universal-Cover Tree-Walk Obstructions for Regular Graphs*) and unifying all four merged upstream `TauCetiProject/TauCeti` pull requests (`#54991`, `#59188`, `#59228`, `#59222`).

## Targets (`16/16` Complete `proved` `V1`, Accepted under 3-Kernel `lake comparator`)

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

Literal permitted axioms: `[propext, Classical.choice, Quot.sound]` (`0 sorryAx`, `0 Lean.ofReduceBool`, `0 unsafe`/`partial`/`axiom`).
