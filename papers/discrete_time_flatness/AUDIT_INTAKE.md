# AUDIT_INTAKE.md — Geometric Forward-Flatness of Discrete-Time Nonlinear Control Systems (`Paper #20`, `v1.15.0`)

Independent **PRISMA 2020** systematic review ledger, **Governing-Equation** first-principles derivation audit matrix, **Upstream `google-deepmind/formal-papers` PR `#103` Critical Review Log**, and **Palomar 3-Kernel Verification Summary** for `papers/discrete_time_flatness/` (`discrete-time-flatness`, Author: **Ashton Wilson**, Affiliation: **Ergentics, LLC**, `© 2026 Ergentics, LLC. All rights reserved.`).

---

## 1. PRISMA 2020 Four-Stage Systematic Literature & Discharge Synthesis

Following the **PRISMA 2020** statement (Page et al., 2021a, 2021b) and APA 7th reporting standards (American Psychological Association, 2020), both the primary discrete-time control literature (`1960–2026`) and the upstream formalization discharge (`google-deepmind/formal-papers` PR `#103`, merged commit `2d9a0b705f62`, Copybara `c8286e450b75`, `9` modular Lean 4 files, `405` declarations, `0 sorryAx`) were audited across four monotonic stages:

| PRISMA 2020 Stage | Primary Literature Records | Upstream Discharge & Companion Proof Artifacts | Exclusion / Filtering Criteria & Scope Disposition |
| :--- | :--- | :--- | :--- |
| **1. Identification** | `52` candidate records across IEEE Xplore, IFAC, SIAM, Automatica, arXiv (`1960–2026`), and formal-verification tools | `9` upstream Lean 4 modules (`405` declarations, `0 sorryAx`) and `5` review checkpoints from `google-deepmind/formal-papers` PR `#103` | Removed `8` records (`6` duplicate arXiv/journal preprints and `2` extended conference abstracts) |
| **2. Screening** | `44` deduplicated primary records screened by time domain, submersivity hypothesis, and shift-operator structure | Screened all `9` upstream modules for axiom boundaries, regularity assumptions, and theorem-type fidelity | Excluded `4` continuous-time-only papers lacking discrete-time shift operators or sampled-data maps |
| **3. Eligibility** | `40` full-text primary articles, books, and tool repositories verified against publisher DOIs, ORCID records, and theorem equations | Audited upstream PR `#103` review history, equilibrium hypotheses, $D_0 \subsetneq E_0$ geometry, and `formalization.yaml` v0.4 metadata | Excluded `2` records with unverified secondary metadata or superseded pagination; disambiguated `2025–2026` dual/backward Linz papers (`R4`) |
| **4. Included** | **`38` verified primary references** (`1960–2026`: `29` control-theory sources incl. `2025–2026` Kolar–Schrotshamer–Schöberl & Yang–Jones; `3` APA/PRISMA standards; `6` Lean 4 / Mathlib4 / 3-kernel / schema refs cited strictly as used) | **`20` standalone verified theorems** (`12` choice-free Pure Lean 4.36.0 + `8` universally quantified Mathlib4 `v4.36.0` across `3` kernels) + `128`-plant exact $\mathbb{Q}$ bank + `6` nonlinear witnesses + `8` adversarial traps | `100%` cross-checked with `0` unresolved citations, `0` unverified journal locations, `0 sorryAx`, and `0`-bit cross-plane seam drift (`SEAM_P20=0x66b6f489d9ee080c`) |

---

## 2. Governing-Equation First-Principles Derivation Audit Matrix (`8/8` Structural Laws)

Every theorem in the monograph is audited at the **Governing-Equation** and universal linear-algebra / Fréchet-calculus level rather than via floating-point heuristics or cached JSON assertions:

| ID | Mathematical Law / Governing Relation | Independent Analytic & Multi-Plane Oracle | Plane 1 (Pure Lean 4.36.0) | Plane 2 (Mathlib4 `v4.36.0` / 3-Kernel) | Audit Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `G-01` | **Annihilator Duality & Rank–Nullity** (`Thm 2.1`): $\dim E + \dim E^\perp = n + m$, $\dim E = n+m \iff E^\perp = \{0\}$, $\dim(\ker(\mathrm{d}f|_E)) + \dim(\mathrm{d}f(E)) + \dim E^\perp = n+m$ | Exact rational duality verification across `128/128` LTI plants (`0` violations) + universal Mathlib4 `Submodule.dualAnnihilator` | `distribution_codistribution_duality` (`[]`) | `MorpheusDTF20Challenge.distribution_codistribution_duality` (`[propext, Classical.choice, Quot.sound]`) | **VERIFIED** |
| `G-02` | **Sharp Stabilization Horizon** (`Thm 2.2(1)`): Strict ascent $m \le \dim E_0 < \dots < \dim E_r \le n + m \implies r \le n$ and $\bar{k} = r + 1 \le n + 1$ | Pigeonhole induction + `128/128` LTI bank (`13` plants attaining sharp bound $\bar{k} = 6 = n_{\max} + 1$) + trap `T6` | `algorithm_strict_ascent_termination_bound` (`[]`) | `MorpheusDTF20Challenge.algorithm_ascent_termination_and_submersive_drop` (`[propext, Classical.choice, Quot.sound]`) | **VERIFIED** |
| `G-03` | **Submersive Decomposition Conservation** (`Thm 2.2(2)–(3)`): $\hat{n} + \hat{m} + (n_2 + \mu) = n + m$ and $\hat{n} < n$ for $n_2 \ge 1, \mu \le m_2$ | Exact integer conservation across `16` parametric decomposition trials (`W6`) + trap `T5` | `submersive_decomposition_conservation` (`[]`) | `MorpheusDTF20Challenge.algorithm_ascent_termination_and_submersive_drop` (`[propext, Classical.choice, Quot.sound]`) | **VERIFIED** |
| `G-04` | **Kalman–Brunovský Correspondence** (`Thm 3.1`): $\Delta_k = \mathcal{K}_k(A,B) = \bigvee_{j<k} \operatorname{im}(A^j B)$, $\dim E_k = m + \sum \min(k,\kappa_j)$, $\dim E_n = n+m \iff \operatorname{rank} \mathcal{K}_n = n$ | Exact rational Gaussian elimination over $\mathbb{Q}$ on `64` unimodular Brunovský + `64` random LTI plants (`0` mismatches) + trap `T8` | `kalman_brunovsky_kronecker_sum_and_rank` (`[]`) | `MorpheusDTF20Challenge.kalman_controllability_forward_flat_iff` (`[propext, Classical.choice, Quot.sound]`) | **VERIFIED** |
| `G-05` | **Shift-Window Trichotomy & Prop. 12 Rank Conservation** (`Thm 3.2`): $W = R_1 + R_2 + 1$ trichotomy + injective $\partial_u f \implies \ker(\partial_u f \circ \partial F_u) = \ker(\partial F_u)$ and $\operatorname{rank}(\partial_u f \circ \partial F_u) = \operatorname{rank}(\partial F_u) \le m$ | Exact algebraic & universal finite-dimensional `LinearMap` rank–nullity proof + trap `T7` | `shift_jet_window_duality_and_rank_conservation` (`[propext]`) | `MorpheusDTF20Challenge.shift_jacobian_highest_order_rank_eq` (`[propext, Classical.choice, Quot.sound]`) | **VERIFIED** |
| `G-06` | **Block-Triangular Determinant & State-Only Fréchet Insensitivity** (`Thm 4.1`): $\det = a_{11}a_{22}a_{33}$ and $\mathrm{d}\tilde{\varphi}_{(x_0,u_0)}(0, v) = 0$ for $\tilde{\varphi}(x,u) = \varphi(\pi(\Phi_x(x)))$ | Exact integer determinant + outward `<cfenv>` C++20 bracket + universal `HasFDerivAt` chain rule + trap `T4` | `block_triangular_jacobian_det_and_invertibility`, `state_only_flat_pullback_zero_input_sensitivity` (`[]`) | `MorpheusDTF20Challenge.state_only_flat_lift_zero_input_fderiv` (`[propext, Classical.choice, Quot.sound]`) | **VERIFIED** |
| `G-07` | **Nonlinear Kolar 3-State 2-Input Triangular Plant** (`Thm 4.2`): Global `HasFDerivAt`, surjectivity, kernel basis, strict $D_0 \subsetneq E_0$ lift $w(x) \mapsto (0,0,1)$, and zero-residual flat inversion $y=(x_1,x_3)$ | Exact trajectory substitution across `32 x 4 = 128` nonlinear steps + rank-3 & `det3 = 1` checks (`W4`) | `kolar_triangular_exact_zero_residual` (`[]`) | `MorpheusDTF20Challenge.kolar_nonlinear_triangular_fderiv_and_inversion` (`[propext, Classical.choice, Quot.sound]`) | **VERIFIED** |
| `G-08` | **Four-Axis Exact Sharpness** (`Thm 5.1`): Delay equilibrium ($x^+ = u$), decoupled rank deficit ($\dim E_2 = 2 < 3$), bilinear origin singularity ($\det = u$), and backward-vs-forward inversion separation | Exact verification across `W1`–`W3`, `W5`, and adversarial traps `T1`–`T3` (`3/3` compiled/oracle planes) | `delay_plant_equilibrium_and_noneq_obstruction`, `decoupled_plant_invariant_mode_obstruction`, `bilinear_singular_origin_rank_drop`, `backward_vs_forward_shift_separation` (`[]`) | `MorpheusDTF20Challenge.delay_plant_equilibrium_and_noneq_obstruction`, `MorpheusDTF20Challenge.decoupled_plant_rank_deficit_and_obstruction` (`[propext, Classical.choice, Quot.sound]`) | **VERIFIED** |

---

## 3. Upstream Discharge (`google-deepmind/formal-papers` PR `#103`) Critical Audit Log

All five review and primary-source checkpoints from the upstream formalization discharge were critically verified before inclusion:

| Item | Upstream Checkpoint | Critical Evidence & Assessment | Resolution in `Paper #20` (`v1.15.0`) |
| :--- | :--- | :--- | :--- |
| `R1` | Upstream PR `#103` discharge of Kolar et al. (2021, 2023) (`DiscreteTimeFlatness`, merged commit `2d9a0b705f62`, Copybara `c8286e450b75`) | `9` modular Lean 4 files, `405` declarations, `0 sorryAx`, isolating coordinate straightening, invariant distributions, and strong induction. | Registered lineage accurately; extracted standalone universal duality, Kalman–Brunovský correspondence, and exact global Fréchet calculus theorems without weakening any hypothesis. |
| `R2` | Strict nonlinear separation $D_0 \subsetneq E_0$ vs. linear degeneracy $D_0 = E_0$ | Linear plants have constant Jacobians and automatically satisfy $D_0 = E_0$, obscuring why projectability is the central nonlinear obstruction in Algorithm 1. | Proved globally on the Kolar 3-state 2-input nonlinear plant (`Thm 4.2`) that $\partial_{u_2} \mapsto (x_1, 0, 1)$ is non-projectable while $w(x) = ((0,-x_1,0),(0,1)) \mapsto (0,0,1)$ certifies $D_0 \subsetneq E_0$. |
| `R3` | Statement–proof separation under 3-kernel `lake comparator` (`Lean 4.36.0 + nanoda_bin + con-ron`) | External kernels reject tactic-mode auxiliary helpers inside definitions and require pure term-mode `Challenge.lean` surfaces + `public import` in `Solution.lean`. | Authored all `8` Mathlib4 control/calculus surfaces in pure term mode (`MorpheusDTF20/`); `lake comparator` accepted `8/8` theorems inside `bwrap --clearenv --unshare-net` and `morpheus-palomar-bot` passed `15/15` rules. |
| `R4` | Primary-source DOI/ORCID disambiguation of `2025–2026` Linz control papers | Overlapping forward-dual and backward-flat titles across *Automatica*, *IFAC-PapersOnLine*, and arXiv risk bibliographic conflation or wrong pagination. | Verified every entry directly against publisher metadata and Johannes Schrotshamer's ORCID (`0009-0006-2447-2362`): separated `kolar2025dual` (*Automatica* 179:112425), `schrotshamer2025dual` (*IFAC-PapersOnLine* pp. 274–279), `schrotshamer2026backward` (`10.1016/j.ifacol.2026.09.007` / `arXiv:2602.08385`), and `kolar2026backward` (`arXiv:2612.13286`), and fixed `kaldmae2022` pagination to pp. 2307–2314. |
| `R5` | Four-axis sharpness verification (equilibrium, full-rank stabilization, constant rank, directionality) | Proving Algorithm 1 sufficiency alone does not prove necessity of individual local hypotheses. | Established four explicit boundary witnesses (`Thm 5.1`, `W1`–`W3`, `W5`, traps `T1`–`T3`) across all five verification planes. |

---

## 4. Palomar 3-Kernel Verification & Five-Plane Cross-Lock

- **Palomar Registry Status (`I30`):** **`self-assessed / staged / unregistered`** (`palomar_id: null` in `data/zenodo/paper_dois.json` — not yet submitted to the external Palomar Registry; Hexagon Section `04 Formalization` remains empty until an external allowlisted registry ID is assigned).
- **Package:** `papers/discrete_time_flatness/formalization/` (`lean-toolchain`: `leanprover/lean4:v4.36.0`, Mathlib4 pinned at `v4.36.0`, `lakefile.toml` with `-DwarningAsError=true`, `-DautoImplicit=false`).
- **Theorems Verified (`comparator.json`):** **`8/8` (`8 theorems`)** universally quantified Mathlib4 geometric control and Fréchet-calculus theorems (`MorpheusDTF20Challenge.distribution_codistribution_duality`, `MorpheusDTF20Challenge.algorithm_ascent_termination_and_submersive_drop`, `MorpheusDTF20Challenge.kalman_controllability_forward_flat_iff`, `MorpheusDTF20Challenge.shift_jacobian_highest_order_rank_eq`, `MorpheusDTF20Challenge.state_only_flat_lift_zero_input_fderiv`, `MorpheusDTF20Challenge.delay_plant_equilibrium_and_noneq_obstruction`, `MorpheusDTF20Challenge.decoupled_plant_rank_deficit_and_obstruction`, `MorpheusDTF20Challenge.kolar_nonlinear_triangular_fderiv_and_inversion`), `8/8` exact alignment in `formalization.yaml`.
- **Literal Permitted Axioms (`comparator.json` & live `Lean.collectAxioms`):** `propext`, `Classical.choice`, `Quot.sound` (`0 sorryAx`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`, `0` unused propositional hypotheses under dual-language Gate `F8` MetaM anti-vacuity).
- **Three-Kernel `lake comparator` Sandbox Verdict:** `[PASS] lake comparator ACCEPTED 8/8 theorems inside bwrap --clearenv --unshare-net (lean + nanoda_bin + con-ron)`.
- **Pure Lean 4.36.0 Constructive Core (`papers/discrete_time_flatness/lean/`):** `12/12` choice-free theorems (`[]` and `[propext]` only, `0 Classical.choice`, `0 sorryAx`).
- **Triplicate Exact Rational & Outward-Interval Seam Lock (`0`-bit drift):** Zero-Crate Rust Ed. 2024 (`papers/discrete_time_flatness/rust/`) = Freestanding ISO C++20 (`papers/discrete_time_flatness/cpp/`, dual-compiler `g++` + `clang++` + `ASan+UBSan` + `<cfenv>`) = Pure Python 3.12 `-W error` (`papers/discrete_time_flatness/code/flatness_verify.py`) over `128` LTI plants (`64` Brunovský + `60` random flat + `4` non-flat, `max_kbar = 6`), `6` nonlinear witnesses, and `8/8` adversarial traps: `SEAM_P20=0x66b6f489d9ee080c` (`papers/discrete_time_flatness/data/discrete_time_flatness_calibration.json`, verified via `MANIFEST.sha256`).

---

## 5. Primary Subject, Cross-List Subjects, & Cross-Links (`I39`)

- **Primary Subject:** `math.OC`
- **Cross-List Subjects:** `math.DS`, `math.DG`, `math.LO` (`3/8`, disjoint from primary)
- **MSC 2020 Classifications:** `93B27`, `93C55`, `93B05`, `93B18`, `68V15`
- **Section 04 Formalization (Allowlisted Hosts Only):** Empty on Hexagon form (`palomar_id: null`, staged for submission; upstream `google-deepmind/formal-papers` PR `#103` belongs under Cross-Links)
- **Cross-Links:**
  - Companion Papers: `piece1-propulsion-hardware` ([`hexagon:2612.00613v1`](https://hexagonmath.org/2612.00613v1)), `cycle-domination-nikoghosyan` (Paper `#19`)
  - Upstream Discharge PR: [`https://github.com/google-deepmind/formal-papers/pull/103`](https://github.com/google-deepmind/formal-papers/pull/103)
  - Repository Workspace: [`https://github.com/Ergentics1/Morpheus/tree/main/papers/discrete_time_flatness`](https://github.com/Ergentics1/Morpheus/tree/main/papers/discrete_time_flatness)
