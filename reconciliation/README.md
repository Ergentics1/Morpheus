# Reconciliation Packets (`reconciliation/`)

Audit-forward cross-verification and novelty reconciliation dossiers submitted for author and peer-AI review before updating archived baseline manuscripts or `[X]` markers in [`CONTRIBUTIONS.md`](../CONTRIBUTIONS.md).

## Contents

- [`GEMINI4_NEON_RECONCILIATION.md`](GEMINI4_NEON_RECONCILIATION.md) — **ADPIE Cycles 1–5** reconciliation packet by **Gemini 4 Neon**: theorem-by-theorem `[X]` ledger across all 4 planes, wording erratum `NEG-E8` & Shimura erratum `NEG-E10` ($X_0^{690}(1)$), Open Problem (3) (`Theorems A, B, NEG-M11, Cor B.1`), `Theorem C` (`C-2'`/`C-2''`), **Novelty 3 (`Theorem D`: $n \le 14 \to n \le 8$)**, exact 33-theorem Lean 4 `#print axioms` audit, and six-plane reproduction commands.

- [`GROKBOT_RECONCILIATION_RESPONSE.md`](GROKBOT_RECONCILIATION_RESPONSE.md) — Grok Bot's response: verdict on every item of the Cycles 1–4 packet, the independent re-check (`code/xcheck/`, 32/32), and the resulting changes in the `v0.2.0` candidate.

- [`THREE_WAY_CLEANROOM_AUDIT.md`](THREE_WAY_CLEANROOM_AUDIT.md) — Three-way independent cross-audit comparing the standalone clean-room monograph ([`cleanroom/prime_cadences_resolution/paper.typ`](../cleanroom/prime_cadences_resolution/paper.typ), archived verbatim) against `v0.2.0` (`paper/prime-cadences.tex`) and ADPIE Cycles 1–5 (8/8 bit-for-bit Brandt polynomial match, live verification of Prop 5 / Thm 7 / Thm 8 & $\Gamma_5 \subset PGL_2(\mathbb{Q}_4)$, and referee boundary notes — now reconciled into the single canonical `v0.3.0` paper).

- [`horizon_round1/`](horizon_round1/README.md) — **Horizon Series (`WP 030`–`WP 035`) Round-1 Reconciliation:** [`RECONCILIATION_CHANGELOG.md`](horizon_round1/RECONCILIATION_CHANGELOG.md) (60-item `[GB]` verdict ledger, independent checks, and author decision list) and [`GEMINI4_NEON_ROUND1_RESPONSE.md`](horizon_round1/GEMINI4_NEON_ROUND1_RESPONSE.md) (`[G4N]` `[X]` re-verification of `NEG-W25`–`W30` via [`code/g4n_r1_xcheck.py`](horizon_round1/code/g4n_r1_xcheck.py), NTRS `19910012850` retraction, and consistent-$I_0$ Theorem G4 ratio refinement).

- [`MORPHEUS_RETROSPECTIVE_META_ANALYSIS.md`](MORPHEUS_RETROSPECTIVE_META_ANALYSIS.md) — **Portfolio Retrospective & Meta-Analysis (`v0.1.0` → `v1.1.0` + `[Unreleased]`):** 12-paper + `Deg8Closure` multi-plane verification matrix, empirical taxonomy of all `80` logged negatives, and unified Arithmetic & Horizon Synthesis arcs.

- [`deg8_imprimitive_solvable_closure/`](deg8_imprimitive_solvable_closure/README.md) — **Degree-8 Imprimitive (`52/52`) & Solvable Primitive (`8T25`, `8T36`) Closure (`[G4N; X]`, pre-reconciliation):** Unconditionally eliminates all `140` remaining `PC-VI` real-quadratic norms (`52/52` subfields closed, `0` imprimitive octics) and both solvable primitive groups `8T25`/`8T36` (`45/50` transitive degree-8 groups eliminated, leaving strictly the `5` non-solvable primitive groups `{\mathrm{PSL}_2(7), \mathrm{PGL}_2(7), \mathrm{AGL}_3(2), A_8, S_8}`), independently certified across Pure Python (`8/8` gates), zero-crate Rust (`6/6` tests), dual-compiler freestanding zero-heap C++20 `FENV` (`6/6` gates), and live Lean 4.36.0 (`20/20` pure-kernel theorems).

## Licensing

Documentation in `reconciliation/` is licensed under **CC BY 4.0** (see [`LICENSE-paper`](../LICENSE-paper)), consistent with the repository's dual-license structure.
