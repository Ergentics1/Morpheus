# Paper #19 — Mathlib4 `v4.36.0` Palomar 3-Kernel Companion (`MorpheusCD19`)

**Author:** Ashton Wilson (Ergentics, LLC)  
**Repository Snapshot License (`LICENSE`):** MIT (`project.license: "MIT"` per PalomarPolicy §2.5; individual Paper `#19` Lean files also carry `Copyright (c) 2026 Ergentics LLC. All rights reserved.` / `SPDX-License-Identifier: Apache-2.0`)  
**Toolchain:** `leanprover/lean4:v4.36.0` + `mathlib v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)  
**Primary Preprint:** Morpheus Paper `#19` Edition 8 (*Duality, Kelmans Potential, and Extremal Bounds in Cycle Domination and Path-Length Graph Theory*, GitHub Release [`v1.25.0`](https://github.com/Ergentics1/Morpheus/releases/tag/v1.25.0), Hexagon Math [`hexagon:2612.08120`](https://hexagonmath.org/2612.08120))  
**Prior Formalizations (`related_formalizations`):**
- Builds on merged `google-deepmind/formal-papers` PR `#38` (commit `1109232f8451`, `24` Lean modules, `26,409` lines) discharging Nikoghosyan (2009).
- Builds on the zero-Mathlib constructive companion [`papers/cycle_domination_nikoghosyan/lean/`](../lean/) (`66/66` choice-free Lean 4.36.0 theorems, `0 Classical.choice`, `0 sorryAx`).
- Independent of Lech Mazur's August 2026 public Lean 4 candidate proof of Bondy's conjecture on ProofAtlas (cited as concurrent prior art alongside Hu & Liu 2026, `arXiv:2612.41053`, Gutiérrez 2026, `arXiv:2611.07145`, and Csikvári 2011, `doi:10.37236/669`).

## Scope & Fidelity Summary (`15/19 proved`, `4/19 partial` — Explicit `V1`/`V2`/`V3` Stratification)

- **Completely proved (`15/19`):** Theorems 1–9 (`nikoghosyan_real_degree_equiv_and_duality`, `nikoghosyan_thm2_implies_thm1_bridge`, `six_regime_parameter_partition`, `kelmans_shift_graph_potential_and_sum`, `nikoghosyan_join_family_exact_extremality`, `twoK4_connectivity_sharpness_witness`, `pairThreeEdges_degree_sharpness_witness`, `li_ning_woodall_bipartite_sharpness_family`, and the upgraded `kelmans_shift_cut_transfer_kappa_monotone` proving the complete universal `SimpleGraph V` Kelmans cut dichotomy, exact `(*_k)` iff, and `G_5^cut = C_5` `S = {1}` witness), Theorem 14 (`iterated_kelmans_recurrence_and_g12dbl_witness`), Theorem 15 (`c6_kelmans_non_adj_path_lift_refutation`), Theorem 16 (`graph_v2_external_degree_and_order_bridge`), Theorem 17 (`k3_two_vertex_cut_connectivity_lemma`), Theorem 18 (`li_ning_multilobe_and_even_k_sharpness_families` covering `M(r, m)`, `E_m`, and `E_2^*`), and Theorem 19 (`four_vertex_longest_path_no_c4_endpoint_deg`).
- **Explicitly marked `partial` (`4/19`):**
  - Theorems 10–13 (`bondy_v2_charging_and_k4_dirac_annihilation`, `jung_shifted_hyperbola_and_minimal_barriers`, `shifted_master_g_hyperbola_and_lam5_wall`, `unconditional_smith_t_le_3_p4_free_closure`) prove the universal Tier-`V2` `List (Fin 7)` 3-bit attachment-mask charging inequalities (including one-sided `a_2 = 0` telescoping yielding `n ≥ 5δ - 1 > 5δ - 3` and graph-realizable `λ = 5, g = 3, e = 0` floor `B_2(5, 5 + q) + min(q + 8, 10)`) and Tier-`V1` `SimpleGraph` witnesses/separations (`H(5, 4)` `r_2 = 1 ≠ 0` vs `K_{q+4} ∨ (q+5) P_4` `r = r_2 = e = 0`, and `K_{q+3} ∨ (q+4) P_3`). Tier-`V1` Theorems 16, 17, and 19 prove the graph-level degree-partition, `-e / +e` order, `K_3` two-vertex cut connectivity, and 4-vertex no-`C_4` endpoint-asymmetry inequalities over arbitrary `SimpleGraph V`; the cyclic-order extraction of attachment masks around a longest cycle `C` linking `V1` Theorems 16, 17, 19 to `V2` Theorems 10–13 remains in the prose monograph.

## Verification Commands

```bash
lake build
lake env lean Audit.lean
```

Sandboxed 3-kernel replay (`Lean 4.36.0 + con-ron + nanoda_bin` inside `bwrap --clearenv --unshare-net`):

```bash
python3 -W error tests/palomar_audit.py --self-test --run-comparator \
  --package papers/cycle_domination_nikoghosyan/formalization
./tests/palomar_bot_lean/.lake/build/bin/morpheus-palomar-bot \
  --package papers/cycle_domination_nikoghosyan/formalization
```

## Theorem Inventory (`19/19` Comparator Targets — `15/19 proved`, `4/19 partial`)

| # | Declaration (`MorpheusCD19Challenge.*`) | Tier | Alignment | Paper `#19` Edition 8 Target |
| :---: | :--- | :---: | :---: | :--- |
| 1 | `nikoghosyan_real_degree_equiv_and_duality` | `V3` | `proved` | Thm 1: `ℝ`-to-`ℕ` equivalence & involution `μ = δ - λ + 1` |
| 2 | `nikoghosyan_thm2_implies_thm1_bridge` | `V1`/`V3` | `proved` | Thm 2: Quadratic order bound & disjoint-set exclusion over `SimpleGraph V` |
| 3 | `six_regime_parameter_partition` | `V3` | `proved` | Thm 3: Exhaustive 6-regime partition of `(λ, δ(G), t)` |
| 4 | `kelmans_shift_graph_potential_and_sum` | `V1` | `proved` | Thm 4: Kelmans degree invariance, sum conservation, `+2|A||B|` potential |
| 5 | `nikoghosyan_join_family_exact_extremality` | `V1` | `proved` | Thm 6: Parametric `H(λ, a) = K_λ ∨ (λ + 1) K_a` universal `Walk.IsCycle` cap |
| 6 | `twoK4_connectivity_sharpness_witness` | `V1` | `proved` | Thm 6: `2K_4` (`Fin 7`) cut-vertex sharpness (`c ≤ 4 < 6`) |
| 7 | `pairThreeEdges_degree_sharpness_witness` | `V1` | `proved` | Thm 6: `K_2 ∨ 3 K_2` (`Fin 8`) `2`-connected degree sharpness (`c ≤ 6`) |
| 8 | `li_ning_woodall_bipartite_sharpness_family` | `V1` | `proved` | Thm 7: `K_m ∨ (m + 2) K_1` (`m ≥ 2`) universal `Walk.IsPath` cap `≤ 2m` |
| 9 | `kelmans_shift_cut_transfer_kappa_monotone` | `V1` | `proved` | Thm 23 (`MC-4`): Universal Kelmans cut dichotomy, exact `(*_k)` iff, `G_5^cut = C_5` witness, & half-arc floor |
| 10 | `bondy_v2_charging_and_k4_dirac_annihilation` | `V2` | `partial` | Lemma 5.1 & Thm 24 (`MC-1`): `List (Fin 7)` 1-bit + one-sided telescoping (`n ≥ 5δ - 1 > 5δ - 3`), `N_box(6) = 2037` |
| 11 | `jung_shifted_hyperbola_and_minimal_barriers` | `V2`/`V3` | `partial` | Thm 25: Two-branch Jung charging with explicit `e = d_ext(v_2)` & barriers |
| 12 | `shifted_master_g_hyperbola_and_lam5_wall` | `V1`/`V2` | `partial` | Thm 26 (`MC-2`): `V1` `H(5,4)` `r_2 = 1` vs `K_{q+4} ∨ (q+5)P_4` `r = r_2 = e = 0` (+10 sharp), `K_{q+3} ∨ (q+4)P_3` + `V2` `+4r + r_2` Master-`g` & `g = 3` floor |
| 13 | `unconditional_smith_t_le_3_p4_free_closure` | `V2`/`V3` | `partial` | Thm 27 (`MC-6`): 4-case `P_4`-free closure + `List (Fin 7)` `K_3` cyclic cross-counting (compared with Gutiérrez 2026 Lemma 9) |
| 14 | `iterated_kelmans_recurrence_and_g12dbl_witness` | `V1`/`V3` | `proved` | Thm 28: Closed-form `f_m(c)` + `Fin 12` `G_12^dbl` 2-step safe decay (`12 → 6`) |
| 15 | `c6_kelmans_non_adj_path_lift_refutation` | `V1` | `proved` | Thm 5 (`ERR-CD-20`): Minimal `2`-connected `C_6` (`3 → 4`, `τ: 24 → 32`) + `ed5OldG6` control |
| 16 | `graph_v2_external_degree_and_order_bridge` | `V1` | `proved` | Thm 24 Graph Bridge: Universal `SimpleGraph V` `v_2` degree partition & `-e / +e` order bridge |
| 17 | `k3_two_vertex_cut_connectivity_lemma` | `V1` | `proved` | Thm 27(4) Graph Bridge: Universal `SimpleGraph V` `K_3` 2-vertex cut lemma forcing `4k ≤ c` |
| 18 | `li_ning_multilobe_and_even_k_sharpness_families` | `V1` | `proved` | Thm 7 (`MC-3`): Complete `SimpleGraph` verification of repaired `M(r, m)`, `E_m`, and `E_2^*` families |
| 19 | `four_vertex_longest_path_no_c4_endpoint_deg` | `V1` | `proved` | Thm 24 Graph Bridge (`MC-1`/`MC-2`): Universal `SimpleGraph V` 4-vertex no-`C_4` endpoint-asymmetry lemma |

## Upstream Mathlib4-Ready Library Modules (`PRISMA-Math v1.4` §10.6)

Two general, polymorphic, Mathlib4-idiomatic `SimpleGraph` modules extracted from Paper `#19` sit directly inside `MorpheusCD19/SimpleGraph/` — with minimal imports (`0` `Mathlib.Tactic`), lines `<= 100` chars, `0` declarations `> 30` lines, **`0` warnings under Mathlib4 `v4.36.0`'s `linter.mathlibStandardSet`** (`-DwarningAsError=true`), **`0/15` `#lint` errors**, `module` + `@[expose] public section`, zero paper-meta jargon, and compile-time `#print axioms` verification in `Audit.lean` — ready for optional upstream PRs to `leanprover-community/mathlib4`:

| Module | Drop-In Mathlib4 Target | Lines | Core General Definitions & Theorems (`{V W : Type*}`, Zero `sorry`) |
| :--- | :--- | :---: | :--- |
| [`MorpheusCD19/SimpleGraph/Kelmans.lean`](MorpheusCD19/SimpleGraph/Kelmans.lean) | `Mathlib/Combinatorics/SimpleGraph/Kelmans.lean` | `668` | `30` public theorems/lemmas (`2` defs; crediting Kelmans 1981 & Csikvári 2011 Remark 2.4 / Thm 5.10): `SimpleGraph.kelmans` (no `[DecidableEq]` on def), `kelmans_idem`, `kelmans_mono`, De Morgan `kelmans_compl : Gᶜ.kelmans u v = (G.kelmans v u)ᶜ`, `Iso.kelmansSwap : G.kelmans u v ≃g G.kelmans v u`, `kelmans_eq_self_iff`, exact `Connected.kelmans_iff`, atomic `kelmans_not_adj_left_of_not_adj` / `kelmans_not_adj_left_of_disjoint`, `CliqueFree.of_kelmans`, `cliqueNum_le_kelmans`, `indepNum_le_kelmans`, `degree_kelmans_of_ne`, `sum_degrees_kelmans`, `card_edgeFinset_kelmans`, `sum_sq_degrees_kelmans` (`+ 2 * #A * #B`), `sum_sq_degrees_lt_kelmans_iff` |
| [`MorpheusCD19/SimpleGraph/Join.lean`](MorpheusCD19/SimpleGraph/Join.lean) | `Mathlib/Combinatorics/SimpleGraph/Join.lean` | `597` | `40` public theorems/lemmas (`10` defs; `2` minimal imports `Finite`+`Sum`): `SimpleGraph.join` (`G ∨g H`, dual to `Sum.lean` `G ⊕g H`), `compl_join` / `compl_sum`, `sum_sup_completeBipartiteGraph`, `top_join_top`, `bot_join_bot : ⊥ ∨g ⊥ = completeBipartiteGraph V W`, `Iso.joinComm`/`joinAssoc`/`joinCongr`, `Hom.join`, `Embedding.join`/`joinInl`/`joinInr`, `edgeSetJoinEquiv`, `LocallyFinite`, `connected_join`, `isClique_join_iff`/`isClique_sum_iff`, `cliqueNum_join`/`cliqueNum_sum`, `isIndepSet_join_iff`, `indepNum_join`/`indepNum_sum`, polymorphic `Coloring.join`, `colorable_join_iff`, unconditional `chromaticNumber_join : (G ∨g H).chromaticNumber = G.chromaticNumber + H.chromaticNumber`, `degree_join_inl`/`inr`, `card_edgeFinset_join`, `minDegree_join` |

Paper `#19`'s `MorpheusCD19/DualityAndKelmans.lean` proves `kelmansShift_eq_kelmans : kelmansShift G u v = G.kelmans u v` and delegates Theorem 4 directly to `SimpleGraph.Kelmans` without altering `Challenge.lean` or `comparator.json`.

## Optional External Registry Status (`palomar_id: null` — Phase 1 Staged in Backlog)

This package is **staged in Phase 1** on top of Edition 8 (`v1.25.0`), with all `19/19` comparator targets (`15/19 proved`, `4/19 partial`), `formalization.yaml` (`v0.4`), and `lake-manifest.json` locks 100% intact and 3-kernel verified (`Lean 4.36.0 + con-ron + nanoda_bin`). Under Two-Phase Optional Registration (`PRISMA-Math v1.4` §10), `palomar_id` remains `null` and Hexagon Section `04 Formalization` remains empty until an external registry assigns a permanent identifier.

| Package Reference Field | Value |
| :--- | :--- |
| **Repository** | `https://github.com/Ergentics1/Morpheus` |
| **Project directory** | `papers/cycle_domination_nikoghosyan/formalization` |
| **Comparator config** | `papers/cycle_domination_nikoghosyan/formalization/comparator.json` |
| **Metadata file** | `papers/cycle_domination_nikoghosyan/formalization/formalization.yaml` |
| **Root license** | `LICENSE` (verbatim MIT at repository root, matching `project.license: "MIT"`) |
| **Responsible author** | `Ashton Wilson` (`Ergentics, LLC`) |
| **Registration status** | Phase 1 Staged in backlog (`palomar_id: null`; `review.status: "self-assessed"`; `19/19 ACCEPTED` across 3 kernels; upstream Mathlib4 modules at `0` `linter.mathlibStandardSet` warnings) |
| **Post-acceptance Hexagon step** | Only **after** Palomar (or another allowlisted host) assigns a permanent ID (e.g., `PALOMAR-YYYY-MM-DD-NNNNNN v1`), record it in `data/zenodo/paper_dois.json` and optionally populate Hexagon Section `04 Formalization` |
