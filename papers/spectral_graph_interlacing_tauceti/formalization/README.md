# Paper #21 Mathlib4 `v4.36.0` Palomar 3-Kernel Companion (`MorpheusSGI21`)

**Author:** Ashton Wilson (Ergentics, LLC)  
**License:** Apache License 2.0 (`LICENSE-APACHE`, `Copyright (c) 2026 Ergentics LLC. All rights reserved.`)  
**Toolchain:** `leanprover/lean4:v4.36.0` + `Mathlib4 v4.36.0` (`-DwarningAsError=true`, `-DautoImplicit=false`)

Isolated Mathlib4 `v4.36.0` statement–proof separated formalization backing **Morpheus Paper #21** (*Sharp Eigenvalue Localization, Rank-One Interlacing Families, and Universal-Cover Tree-Walk Obstructions for Regular Graphs*) and unifying all four merged `TauCetiProject/TauCeti` pull requests (`#54991`, `#59188`, `#59228`, `#59222`).

## Targets (`8/8` Accepted under 3-Kernel `lake comparator`)

1. `MorpheusSGI21Challenge.brauer_oval_subset_gersgorin_and_strict_sharpening`
2. `MorpheusSGI21Challenge.brualdi_cycle_subset_brauer_and_strict_sharpening`
3. `MorpheusSGI21Challenge.varga_scaling_outside_brualdi_and_reducible_obstruction`
4. `MorpheusSGI21Challenge.rank_one_expected_charpoly_splits_2x2`
5. `MorpheusSGI21Challenge.cauchy_rank_one_interlacing_2x2`
6. `MorpheusSGI21Challenge.rank_two_mixture_breaks_real_splitting`
7. `MorpheusSGI21Challenge.k4_universal_cover_walk_excess`
8. `MorpheusSGI21Challenge.alon_boppana_trace_spectral_floor`

Literal permitted axioms: `[propext, Classical.choice, Quot.sound]` (`0 sorryAx`, `0 Lean.ofReduceBool`, `0 unsafe`/`partial`/`axiom`).
