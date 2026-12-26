# Paper #19 — Mathlib4 `v4.36.0` Palomar 3-Kernel Companion (`MorpheusCD19`)

**Author:** Ashton Wilson (Ergentics, LLC)  
**License:** Apache License 2.0 (`LICENSE-APACHE`)  
**Toolchain:** `leanprover/lean4:v4.36.0` + `mathlib v4.36.0`  
**Upstream Discharge Reference:** `google-deepmind/formal-papers` PR `#38` (merged commit `1109232f8451`, `24` Lean modules, `26,409` lines)

## Verification Commands

```bash
lake build
lake env lean Audit.lean
```

Sandboxed 3-kernel replay (`Lean 4.36.0 + nanoda_bin + con-ron`):

```bash
python3 -W error tests/palomar_audit.py --self-test --run-comparator \
  --package papers/cycle_domination_nikoghosyan/formalization
./tests/palomar_bot_lean/.lake/build/bin/morpheus-palomar-bot \
  --package papers/cycle_domination_nikoghosyan/formalization
```

## Theorem Inventory (`17/17` Universal Mathlib4 Targets — Explicit `V1`/`V2`/`V3` Scope)

1. `MorpheusCD19Challenge.nikoghosyan_real_degree_equiv_and_duality` (`V3`)
2. `MorpheusCD19Challenge.nikoghosyan_thm2_implies_thm1_bridge` (`V1`/`V3`)
3. `MorpheusCD19Challenge.six_regime_parameter_partition` (`V3`)
4. `MorpheusCD19Challenge.kelmans_shift_graph_potential_and_sum` (`V1`)
5. `MorpheusCD19Challenge.nikoghosyan_join_family_exact_extremality` (`V1`)
6. `MorpheusCD19Challenge.twoK4_connectivity_sharpness_witness` (`V1`)
7. `MorpheusCD19Challenge.pairThreeEdges_degree_sharpness_witness` (`V1`)
8. `MorpheusCD19Challenge.li_ning_woodall_bipartite_sharpness_family` (`V1`)
9. `MorpheusCD19Challenge.kelmans_shift_cut_transfer_kappa_monotone` (`V1`)
10. `MorpheusCD19Challenge.bondy_v2_charging_and_k4_dirac_annihilation` (`V2`: `List (Fin 7)` 1-bit telescoping, zero-split `+5` & sharp `5*delta - 6` `k = 4` Bondy closure, `[5, 7, 7, 7]` refutation of `5*delta - 3`)
11. `MorpheusCD19Challenge.jung_shifted_hyperbola_and_minimal_barriers` (`V2`/`V3`: explicit `e = d_ext(v_2)` two-branch charging & barriers)
12. `MorpheusCD19Challenge.shifted_master_g_hyperbola_and_lam5_wall` (`V1`/`V2`: `SimpleGraph` refutations `H(5,4)`, `K_{q+4} ∨ (q+5) P_4`, `K_{q+3} ∨ (q+4) P_3` + repaired two-branch Master `g`-Hyperbola with exact `+4r + r2` & `(lam - 9)r` / `(lam - 8)r` discrepancy identities)
13. `MorpheusCD19Challenge.unconditional_smith_t_le_3_p4_free_closure` (`V2`/`V3`: 4-case `P_4`-free closure + `List (Fin 7)` `K_3` cyclic cross-counting)
14. `MorpheusCD19Challenge.iterated_kelmans_recurrence_and_g12dbl_witness` (`V1`/`V3`: `G_12^dbl` `Fin 12` 2-step safe refutation)
15. `MorpheusCD19Challenge.c6_kelmans_non_adj_path_lift_refutation` (`V1`: `SimpleGraph (Fin 6)` minimal `2`-connected `C_6` non-adjacent Kelmans refutation `3 -> 4`, `τ: 24 -> 32`, + `ed5OldG6` negative control)
16. `MorpheusCD19Challenge.graph_v2_external_degree_and_order_bridge` (`V1`: universal `SimpleGraph V` `v_2` external-degree partition and exact `-e / +e` Bondy order cancellation)
17. `MorpheusCD19Challenge.k3_two_vertex_cut_connectivity_lemma` (`V1`: universal `SimpleGraph V` `K_3` 2-vertex cut connectivity lemma from `k`-connectivity forcing `4k <= c` and refuting non-`k`-connected `4k - 2` claims)
