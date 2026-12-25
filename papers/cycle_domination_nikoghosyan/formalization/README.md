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

## Theorem Inventory (`14/14` Universal Mathlib4 `SimpleGraph` Targets)

1. `MorpheusCD19Challenge.nikoghosyan_real_degree_equiv_and_duality`
2. `MorpheusCD19Challenge.nikoghosyan_thm2_implies_thm1_bridge`
3. `MorpheusCD19Challenge.six_regime_parameter_partition`
4. `MorpheusCD19Challenge.kelmans_shift_graph_potential_and_sum`
5. `MorpheusCD19Challenge.nikoghosyan_join_family_exact_extremality`
6. `MorpheusCD19Challenge.twoK4_connectivity_sharpness_witness`
7. `MorpheusCD19Challenge.pairThreeEdges_degree_sharpness_witness`
8. `MorpheusCD19Challenge.li_ning_woodall_bipartite_sharpness_family`
9. `MorpheusCD19Challenge.kelmans_shift_cut_transfer_kappa_monotone`
10. `MorpheusCD19Challenge.bondy_v2_charging_and_k4_dirac_annihilation`
11. `MorpheusCD19Challenge.jung_shifted_hyperbola_and_minimal_barriers`
12. `MorpheusCD19Challenge.shifted_master_g_hyperbola_and_lam5_wall`
13. `MorpheusCD19Challenge.unconditional_smith_t_le_3_p4_free_closure`
14. `MorpheusCD19Challenge.iterated_kelmans_recurrence_and_g12dbl_witness`
