# Paper #19 — Mathlib4 `v4.36.0` Palomar 3-Kernel Companion (`MorpheusCD19`)

**Author:** Ashton Wilson (Ergentics, LLC)  
**Repository Snapshot License (`LICENSE`):** MIT (`project.license: "MIT"` per PalomarPolicy §2.5; individual Paper `#19` Lean files also carry `Copyright (c) 2026 Ergentics LLC. All rights reserved.` / `SPDX-License-Identifier: Apache-2.0`)  
**Toolchain:** `leanprover/lean4:v4.36.0` + `mathlib v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)  
**Primary Preprint:** Morpheus Paper `#19` Edition 9 (*Duality, Kelmans Potential, and Extremal Bounds in Cycle Domination and Path-Length Graph Theory*, GitHub Release [`v1.29.0`](https://github.com/Ergentics1/Morpheus/releases/tag/v1.29.0), Hexagon Math [`hexagon:2612.08120`](https://hexagonmath.org/2612.08120))  
**Prior Formalizations (`related_formalizations`):**
- Builds on merged `google-deepmind/formal-papers` PR `#38` (commit `1109232f8451`, `24` Lean modules, `26,409` lines) discharging Nikoghosyan (2009).
- Builds on the zero-Mathlib constructive companion [`papers/cycle_domination_nikoghosyan/lean/`](../lean/) (`78/78` choice-free Lean 4.36.0 theorems, `0 Classical.choice`, `0 sorryAx`).
- Independent of Lech Mazur's August 2026 public Lean 4 candidate proof of Bondy's conjecture on ProofAtlas (cited as concurrent prior art alongside Hu & Liu 2026, `arXiv:2612.41053`, Gutiérrez 2026, `arXiv:2611.07145`, Li & Ning 2021 `arXiv:2002.04198`, and Csikvári 2011, `doi:10.37236/669`).

## Scope & Fidelity Summary (`22/22 proved`, `0 partial` — Exact Alignment, Explicit `V1`/`V2`/`V3` Stratification)

- **Completely proved (`22/22`, `0 partial`, `statement_alignment: "exact"`):**
  - **Theorems 1–9, 14–19 (`15` Tier-`V1`/`V3` theorems):** `nikoghosyan_real_degree_equiv_and_duality`, `nikoghosyan_thm2_implies_thm1_bridge`, `six_regime_parameter_partition`, `kelmans_shift_graph_potential_and_sum`, `nikoghosyan_join_family_exact_extremality`, `twoK4_connectivity_sharpness_witness`, `pairThreeEdges_degree_sharpness_witness`, `li_ning_woodall_bipartite_sharpness_family`, `kelmans_shift_cut_transfer_kappa_monotone`, `iterated_kelmans_recurrence_and_g12dbl_witness`, `c6_kelmans_non_adj_path_lift_refutation`, `graph_v2_external_degree_and_order_bridge`, `k3_two_vertex_cut_connectivity_lemma`, `li_ning_multilobe_and_even_k_sharpness_families` (explicitly crediting Li & Ning 2021 Section 4 after Conjecture 4 for `M(r, m)` alongside `E_m` and `E_2^*`), and `four_vertex_longest_path_no_c4_endpoint_deg`.
  - **Theorems 10–13 (`4` modular Tier-`V2`/`V1` charging & witness theorems, now composed end-to-end on `SimpleGraph V` by Theorem 21):** `bondy_v2_charging_and_k4_dirac_annihilation`, `jung_shifted_hyperbola_and_minimal_barriers`, `shifted_master_g_hyperbola_and_lam5_wall`, and `unconditional_smith_t_le_3_p4_free_closure`.
  - **Edition 9 Tier-`V1` Closures (Theorems 20–22):**
    - **Theorem 20 (`kelmans_unit_band_lift_and_c4_c5_c6_minimality`):** Universal unit-band Kelmans path lifting `|P| ∈ {|P'|, |P'| + 1}` for `uv ∈ E(G)` (refining Li & Ning 2021 Lemma 3.1(ii)), universal `n ≤ 5` `2`-connected at-least-length lifting certifying `C_6` minimality, plus `C_4` (adjacent) and `C_5` (non-adjacent) equal-length refutations (`ERR-CD-27`).
    - **Theorem 21 (`cycle_mask_extraction_and_end_to_end_graph_bounds`):** Complete Tier-`V1` cyclic-order attachment-mask extraction directly from `SimpleCycle G c` composing Bondy `k = 4`, Jung, Master-`g`, Smith `K_3`, and Lemma 5.4 (`kappa_extra_attachment_boost`) end-to-end over arbitrary finite `SimpleGraph V` — closing all `4` formerly `partial` theorems (`ERR-CD-29`).
    - **Theorem 22 (`lam5_op3_paw_sharp_plus10_and_g4_plus7_closures`):** Complete Tier-`V1` Open Problem 3 closures: sharp `+10` wall at `λ = 5, g = 3, e = 0` for all `q ≥ 0` attained tightly for all `q ≥ 1` by `H_paw(q) = K_{q+4} ∨ (q+5) Paw`, Lemma 5.3 (`five_vertex_no_c5_saturated_v2_endpoint_bound`), upgraded `+7` lower bound on `λ = 5, g = 4, r_2 = e = 0` for all `q ≥ 0`, and parametric inhabitation via `K_{q+4} ∨ (q+5) F_5`.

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

## Theorem Inventory (`22/22` Comparator Targets — `22/22 proved`, `0 partial`)

| # | Declaration (`MorpheusCD19Challenge.*`) | Tier | Alignment | Paper `#19` Edition 9 Target |
| :---: | :--- | :---: | :---: | :--- |
| 1 | `nikoghosyan_real_degree_equiv_and_duality` | `V3` | `proved` | Thm 1: `ℝ`-to-`ℕ` equivalence & involution `μ = δ - λ + 1` |
| 2 | `nikoghosyan_thm2_implies_thm1_bridge` | `V1`/`V3` | `proved` | Thm 2: Quadratic order bound & disjoint-set exclusion over `SimpleGraph V` |
| 3 | `six_regime_parameter_partition` | `V3` | `proved` | Thm 3: Exhaustive 6-regime partition of `(λ, δ(G), t)` |
| 4 | `kelmans_shift_graph_potential_and_sum` | `V1` | `proved` | Thm 4: Kelmans degree invariance, sum conservation, `+2|A||B|` potential |
| 5 | `nikoghosyan_join_family_exact_extremality` | `V1` | `proved` | Thm 6: Parametric `H(λ, a) = K_λ ∨ (λ + 1) K_a` universal `Walk.IsCycle` cap |
| 6 | `twoK4_connectivity_sharpness_witness` | `V1` | `proved` | Thm 6: `2K_4` (`Fin 7`) cut-vertex sharpness (`c ≤ 4 < 6`) |
| 7 | `pairThreeEdges_degree_sharpness_witness` | `V1` | `proved` | Thm 6: `K_2 ∨ 3 K_2` (`Fin 8`) `2`-connected degree sharpness (`c ≤ 6`) |
| 8 | `li_ning_woodall_bipartite_sharpness_family` | `V1` | `proved` | Thm 7: `K_m ∨ (m + 2) K_1` (`m ≥ 2`) universal `Walk.IsPath` cap `≤ 2m` |
| 9 | `kelmans_shift_cut_transfer_kappa_monotone` | `V1` | `proved` | Thm 23: Universal Kelmans cut dichotomy, exact `(*_k)` iff, `G_5^cut = C_5` witness, & half-arc floor |
| 10 | `bondy_v2_charging_and_k4_dirac_annihilation` | `V2` | `proved` | Lemma 5.1 & Thm 24: `List (Fin 7)` 1-bit + one-sided telescoping (`n ≥ 5δ - 1`), `N_box(6) = 2037` (composed on `SimpleGraph V` by #21) |
| 11 | `jung_shifted_hyperbola_and_minimal_barriers` | `V2`/`V3` | `proved` | Thm 25: Two-branch Jung charging with explicit `e` & barriers (composed on `SimpleGraph V` by #21) |
| 12 | `shifted_master_g_hyperbola_and_lam5_wall` | `V1`/`V2` | `proved` | Thm 26: `V1` `H(5,4)` `r_2 = 1` vs `P_4`-join (`+10` sharp), `P_3`-join + `V2` `+4r + r_2` Master-`g` (composed by #21 & #22) |
| 13 | `unconditional_smith_t_le_3_p4_free_closure` | `V2`/`V3` | `proved` | Thm 27: 4-case `P_4`-free closure + `List (Fin 7)` `K_3` cross-counting (composed on `SimpleGraph V` by #21) |
| 14 | `iterated_kelmans_recurrence_and_g12dbl_witness` | `V1`/`V3` | `proved` | Thm 28: Closed-form `f_m(c)` + `Fin 12` `G_12^dbl` 2-step safe decay (`12 → 6`) |
| 15 | `c6_kelmans_non_adj_path_lift_refutation` | `V1` | `proved` | Thm 5: Minimal `2`-connected `C_6` (`3 → 4`, `τ: 24 → 32`) + `ed5OldG6` control |
| 16 | `graph_v2_external_degree_and_order_bridge` | `V1` | `proved` | Thm 24 Graph Bridge: Universal `SimpleGraph V` `v_2` degree partition & `-e / +e` order bridge |
| 17 | `k3_two_vertex_cut_connectivity_lemma` | `V1` | `proved` | Thm 27(4) Graph Bridge: Universal `SimpleGraph V` `K_3` 2-vertex cut lemma forcing `4k ≤ c` |
| 18 | `li_ning_multilobe_and_even_k_sharpness_families` | `V1` | `proved` | Thm 7 (`ERR-CD-28`): Complete `SimpleGraph` verification of Li & Ning's `M(r, m)`, `E_m`, and `E_2^*` |
| 19 | `four_vertex_longest_path_no_c4_endpoint_deg` | `V1` | `proved` | Lemma 5.2: Universal `SimpleGraph V` 4-vertex no-`C_4` endpoint-asymmetry lemma |
| 20 | `kelmans_unit_band_lift_and_c4_c5_c6_minimality` | `V1` | `proved` | Thms 4(2) & 5 (`ERR-CD-27`): Unit-band lifting `|P| ∈ {|P'|, |P'|+1}`, `n ≤ 5` `2`-conn. lifting, `C_4/C_5` refutations |
| 21 | `cycle_mask_extraction_and_end_to_end_graph_bounds` | `V1` | `proved` | Lemma 5.4 & Thms 24–27 (`ERR-CD-29`): Full `SimpleCycle` cyclic-mask extraction composing Bondy/Jung/Master-`g`/Smith `K_3` + `κ`-boost |
| 22 | `lam5_op3_paw_sharp_plus10_and_g4_plus7_closures` | `V1` | `proved` | Lemma 5.3 & Thm 26(3) (OP 3): Sharp `+10` `g=3` `Paw`-join wall (all `q ≥ 0`), `+7` `g=4, r_2=e=0` bound, & `F_5`-join inhabitation |

## Upstream Mathlib4-Ready Library Modules (`PRISMA-Math v1.6` §10.6)

Two general, polymorphic, Mathlib4-idiomatic `SimpleGraph` modules extracted from Paper `#19` sit directly inside `MorpheusCD19/SimpleGraph/` (`70` theorems total, `0` `linter.mathlibStandardSet` warnings, `0/15` `#lint` errors, `module` + `@[expose] public section`), alongside Edition 9's `KelmansPathLift.lean`, `CycleMaskExtraction.lean`, `CycleComposition.lean`, and `Edition9Closures.lean`:

| Module | Drop-In Mathlib4 Target | Lines | Core General Definitions & Theorems (`{V W : Type*}`, Zero `sorry`) |
| :--- | :--- | :---: | :--- |
| [`MorpheusCD19/SimpleGraph/Kelmans.lean`](MorpheusCD19/SimpleGraph/Kelmans.lean) | `Mathlib/Combinatorics/SimpleGraph/Kelmans.lean` | `668` | `30` public theorems/lemmas (`2` defs; crediting Kelmans 1981 & Csikvári 2011 Remark 2.4 / Thm 5.10) |
| [`MorpheusCD19/SimpleGraph/Join.lean`](MorpheusCD19/SimpleGraph/Join.lean) | `Mathlib/Combinatorics/SimpleGraph/Join.lean` | `597` | `40` public theorems/lemmas (`10` defs; `2` minimal imports `Finite`+`Sum`) |

## Optional External Registry Status (`palomar_id: null` — Phase 1 Staged in Backlog)

This package is **staged in Phase 1** on top of Edition 9 (`v1.29.0`), with all **`22/22` comparator targets (`22/22 proved`, `0 partial`, `exact` alignment)**, `formalization.yaml` (`v0.4`), and `lake-manifest.json` locks 100% intact and 3-kernel verified (`Lean 4.36.0 + con-ron + nanoda_bin`). Under Two-Phase Optional Registration (`PRISMA-Math v1.6` §10), `palomar_id` remains `null` and Hexagon Section `04 Formalization` remains empty until an external registry assigns a permanent identifier.

| Package Reference Field | Value |
| :--- | :--- |
| **Repository** | `https://github.com/Ergentics1/Morpheus` |
| **Project directory** | `papers/cycle_domination_nikoghosyan/formalization` |
| **Comparator config** | `papers/cycle_domination_nikoghosyan/formalization/comparator.json` |
| **Metadata file** | `papers/cycle_domination_nikoghosyan/formalization/formalization.yaml` |
| **Root license** | `LICENSE` (verbatim MIT at repository root, matching `project.license: "MIT"`) |
| **Responsible author** | `Ashton Wilson` (`Ergentics, LLC`) |
| **Registration status** | Phase 1 Staged in backlog (`palomar_id: null`; `review.status: "self-assessed"`; `22/22 ACCEPTED` across 3 kernels; `0 partial`; upstream Mathlib4 modules at `0` `linter.mathlibStandardSet` warnings) |
| **Post-acceptance Hexagon step** | Only **after** Palomar (or another allowlisted host) assigns a permanent ID, record it in `data/zenodo/paper_dois.json` and optionally populate Hexagon Section `04 Formalization` |
