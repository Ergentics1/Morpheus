# AUDIT_INTAKE.md — Sharp Eigenvalue Localization, Rank-One Interlacing Families, and Universal-Cover Tree-Walk Obstructions (`Paper #21`, Edition 2 Core & Formalization Audit)

Independent **`PRISMA-Math v1.5`** systematic review & zero-trust cleanroom audit ledger, **Governing-Equation** first-principles derivation matrix (`G-01`–`G-16`), **Cleanroom Intake & Zero-Trust Moderation Audit (`PR3report.pdf`, `PR3breport.pdf`, `NEG-M62`)**, **Upstream `TauCetiProject/TauCeti` Four-PR Critical Review Log** (PRs `#54991`, `#59188`, `#59228`, `#59222`), **Opt-In §12.4 Hybrid Bound Test (`B1`–`B8`)**, and **Palomar 3-Kernel Verification Summary** for `papers/spectral_graph_interlacing_tauceti/` (`spectral-graph-interlacing-tauceti`, Author: **Ashton Wilson**, Affiliation: **Ergentics, LLC**, `© 2026 Ergentics, LLC. All rights reserved.`).

---

## 1. PRISMA-Math v1.5 Four-Stage Systematic Literature & Cleanroom Audit Synthesis

Following **PRISMA-Math v1.5** (Wilson, 2026, `10.5281/zenodo.24727553`), **PRISMA 2020** (Page et al., 2021a, 2021b), and **APA 7th** (American Psychological Association, 2020), the primary spectral-graph, matrix-localization, interlacing-families, and random-matrix literature (`1931–2026`), all four merged upstream `TauCetiProject/TauCeti` pull requests (`#54991`, `#59188`, `#59228`, `#59222`), and the verbatim Rule-5 cleanroom intakes (`cleanroom/PR3report.pdf`, SHA-256 `24079afea42445ad57254d531975b3cbd6cfc9430b17f6ab408f5b330c9da4d7`; `cleanroom/PR3breport.pdf`, SHA-256 `0a583ac17f21b4f4ad19b871594ed71008ed8a1a75b0caf1ff468ad07c929282`) were independently audited under zero trust from first principles:

| PRISMA-Math Stage | Primary Literature & Cleanroom Records | Upstream Discharges & Companion Proof Artifacts | Exclusion / Filtering Criteria & Scope Disposition |
| :--- | :--- | :--- | :--- |
| **1. Identification** | `62` baseline manuscript records (`1931–2026`) plus `2` verbatim Rule-5 cleanroom reports (`PR3report.pdf`, `PR3breport.pdf`) | `4` merged `TauCetiProject/TauCeti` pull requests (`#54991`, `#59188`, `#59228`, `#59222`) + Edition-2 core/formal upgrades | Removed `8` duplicate arXiv/journal versions; quarantined `cleanroom/` PDFs verbatim (Rule 5) |
| **2. Screening** | `54` deduplicated manuscript records screened for explicit theorem statements, hypotheses, and verifiable DOIs/arXiv IDs | Audited all `4` merged PRs and every theorem/matrix/polynomial in `PR3breport.pdf` from first principles | Excluded `6` secondary summaries lacking primary proofs or verified identifiers |
| **3. Eligibility** | `48` full-text articles and monographs verified directly against publisher DOIs, ISBNs, and arXiv records | Zero-trust audit uncovered **`NEG-M62a`** (`PR3breport.pdf` Thm 7.6(3) `(nη)^{-1}` algebra error, repaired via Ward scaling `η ≍ n^{-2/3}`), **`NEG-M62b`** (baseline `v1.16.0` $n \ge 30 \to 14$ sharpness, bipartite $GP(8,3)$ $\lambda$ vs. $\lambda_{\mathrm{nt}}$, unproved tree limit), and **`NEG-M62c`** (4 Palomar §10 defects, unconditional $m=2$ Rayleigh, disconnected cubic extension) | Excluded `4` unmerged drafts/non-independent assertions; logged every cleanroom & baseline defect in `NEGATIVES.md` (`NEG-M62`) |
| **4. Included** | **`44` verified primary references** currently in `paper/references.bib` (to be purified to pure Layer A in PR Part 2 `v1.27.0`; `19` core primary sources sealed in `spectral_graph_interlacing_p21.mph`) | **`54` machine-checked theorems** (`24/24` choice-free Pure Lean 4.36.0 + **`16/16` proved (`0/16` partial)** Mathlib4 `v4.36.0` across `3` kernels + `14/14` `L4_Sealed` `.mph`) + `4`-language exact suites (`SEAM_P21`, `SEAM_P21_ED2`, `SEAM_P21_HYBRID`) + `24` live paired mutation controls (`MCC = 1.000`) | `100%` verified with `0 sorryAx`, `0` unused hypotheses (Gate `F8`), and `0`-bit cross-language drift across Rust Ed. 2024, Freestanding C++20, Pure Java 21, and Pure Python 3.12 |

---

## 2. Governing-Equation First-Principles Derivation Audit Matrix (`16/16` Structural Laws)

| ID | Mathematical Law / Governing Relation | Independent Analytic & Multi-Plane Oracle | Plane 1 (Pure Lean 4.36.0) | Plane 2 (Mathlib4 `v4.36.0` / 3-Kernel) | Audit Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `G-01` | **Brauer-in-Geršgorin & Strict Witness** (`Thm 2.2`): $K(A) \subseteq G(A)$; $5 \in G(M_1) \setminus K(M_1)$ | `64/64` matrices (`64` strict $K \subsetneq G$) + trap `T1` | `brauer_oval_subset_gersgorin_union`, `brauer_strict_sharpening_witness` | `MorpheusSGI21Challenge.brauer_oval_subset_gersgorin_and_strict_sharpening` | **VERIFIED (`V1`)** |
| `G-02` | **Brualdi-in-Brauer & Strict Witness** (`Thm 2.3`): $B(A) \subseteq K(A)$; $1 \in K(M_2) \setminus B(M_2)$ | `64/64` matrices (`48` strict $B \subsetneq K$) + trap `T2` | `brualdi_circuit_subset_gersgorin_and_strict_witness` | `MorpheusSGI21Challenge.brualdi_cycle_subset_brauer_and_strict_sharpening` | **VERIFIED (`V1`)** |
| `G-03` | **Constructive Varga–Brualdi Scaling & Reducible Obstruction** (`Thms 2.5, 5.1(i)`) | Exact scaling + $M_{\mathrm{red}} = \operatorname{diag}(5,\sigma_x)$ + trap `T3` | `diagonal_scaling_invariance_cycle_product`, `reducible_matrix_brualdi_obstruction` | `MorpheusSGI21Challenge.varga_scaling_outside_brualdi_and_reducible_obstruction` | **VERIFIED (`V1`)** |
| `G-04` | **Universal $2\times 2$ Rank-One Splitting** (`Thm 3.1`): $\Delta(E) = (d_1-d_2+A-B)^2 + 4AB \ge 0$ | `32/32` seeded $3\times 3$ cubic mixtures ($\Delta_3 \ge 0$) | `rank_one_mixture_2x2_discriminant_nonneg` | `MorpheusSGI21Challenge.rank_one_expected_charpoly_splits_2x2` | **VERIFIED (`V1`)** |
| `G-05` | **Universal $2\times 2$ Cauchy Interlacing** (`Thm 3.2`): $d_1 \le \lambda_1 \le d_2 \le \lambda_2$ | Exact discriminant & sign alternation | `cauchy_rank_one_interlacing_bracket` | `MorpheusSGI21Challenge.cauchy_rank_one_interlacing_2x2` | **VERIFIED (`V1`)** |
| `G-06` | **Rank-Two Non-Splitting Obstruction** (`Thm 5.1(ii)`): $x^2 - 2x + 2 \ge 1$ | Trap `T4` | `rank_two_mixture_complex_roots_obstruction` | `MorpheusSGI21Challenge.rank_two_mixture_breaks_real_splitting` | **VERIFIED (`V1`)** |
| `G-07` | **Serre Parity, $T_d(0..10)$ Moments, & $K_4$ Cover Excess** (`Thms 4.1–4.2`) | `32/32` regular graphs + $T_3(8)=543, T_3(10)=3543, T_4(8)=2092$ | `serre_dart_reduction_involution_and_parity`, `regular_tree_closed_walk_moments`, `p21_extended_tree_walk_moments_d3_d4` | `MorpheusSGI21Challenge.k4_universal_cover_walk_excess` | **VERIFIED (`V1`)** |
| `G-08` | **Alon–Boppana Trace Floor** (`Thm 4.3`): $n T_d(2\ell) \le d^{2\ell} + (n-1)\lambda^{2\ell}$ | `8/8` `<cfenv>` brackets + $n \ge 30$ degree-6 baseline | `alon_boppana_trace_bridge_inequality` | `MorpheusSGI21Challenge.alon_boppana_trace_spectral_floor` | **VERIFIED (`V1`)** |
| `G-09` | **Simultaneous 4-Link Separation on $M_*$ & Global Neumann Residual** (`Ed. 2 Thm 2.6`) | `E1` + exact scaling $x=(9,11,2)$ & $(1159,1315,351)/107$ + sextic curve | `p21_mstar_four_link_sextic_and_scaling`, `p21_neumann_exact_vector_and_mb_equimodular` | `MorpheusSGI21Challenge.mstar_four_link_separation_and_global_neumann_residual` | **VERIFIED (`V1`)** |
| `G-10` | **Universal Equimodular Boundary Realization** (`Ed. 2 Thm 2.7`) | Phase-flipped Perron matrix $B$ on $|z - a_{ii}| = r_i$ + `M_b` witness | `p21_reducible_two_scc_epsilon_scaling` | `MorpheusSGI21Challenge.equimodular_boundary_realization_universal` | **VERIFIED (`V1`)** |
| `G-11` | **Arbitrary-$n$ Secular Collapse, Pole Alternation, & $3\times 3$ Mixed-Minor Identity** (`Ed. 2 Thm 3.3`) | `64` exact $n=2..8$ checks (`E2a`) + `64` exact $3\times 3$ checks (`E2b`) | `p21_three_by_three_two_summand_mixed_minor` | `MorpheusSGI21Challenge.rank_one_secular_collapse_and_pole_alternation` | **VERIFIED (`V1`)** |
| `G-12` | **Unconditional $m=2$ Real Multiaffine Rayleigh Equivalence (`bc - ad >= 0`) & Pólya–Schur Step** (`Ed. 2 Thm 3.4`, `NEG-M62c`) | `64` exact checks (`E2b`) + paired controls `#8–#10` | `p21_rayleigh_m2_exact_discriminant_identity` | `MorpheusSGI21Challenge.rayleigh_m2_unconditional_iff_and_polya_schur_step` | **VERIFIED (`V1`)** |
| `G-13` | **Universal Moore-Shell Identity & Exact $n \ge 14$ Cubic Closure** (`Ed. 2 Thm 4.4`, `NEG-M62b`) | $30 \to 22 \to 16 \to 14$, `506/506` distinct charpolys of all `509` connected $n=14$ cubic graphs ($\min \lambda = (1+\sqrt{13})/2$), $H_1..H_5$, OP4 random $d$-regular sweep (`N=800`) | `p21_cubic_exact_threshold_cascade_n14_and_bipartite`, `p21_universal_moore_shell_algebraic_identity` | `MorpheusSGI21Challenge.universal_moore_shell_obstruction_and_exact_n14_cubic_closure` | **VERIFIED (`V1`)** |
| `G-14` | **Ihara–Bass Ramanujan Circle $|u| = (d-1)^{-1/2}$, Functional Eq, & Weighted Irregular Schur** (`Ed. 2 Thm 4.5`) | `E4`: exact Hashimoto traces (`K_4`, `K_4-e`, Petersen, `GP(8,3)`) + `16` complex weighted irregular Schur checks | `p21_k4_matching_and_3lift_quartic_brackets` | `MorpheusSGI21Challenge.ihara_bass_ramanujan_circle_and_completed_functional_eq` | **VERIFIED (`V1`)** |
| `G-15` | **Kesten–McKay Loop Equations, Non-Perturbative Bulk Bound, & Repaired Ward Edge Crossover $\eta \asymp n^{-2/3}$** (`Ed. 2 Thm 4.6`, `NEG-M62a`) | `E5`: Stieltjes girth excess `(6,12,18)`, Citardauq cavity stability, Ward exponent proof | `p21_kesten_mckay_cavity_root_and_shifted_quad`, `p21_ward_edge_scaling_exponent_separation` | `MorpheusSGI21Challenge.kesten_mckay_loop_equations_and_perturbed_stability_bound` | **VERIFIED (`V1`)** |
| `G-16` | **$K_4$ Matching Polynomial, Exhaustive `64`/`216` Coverings, & OP1 Higher-$r$ Lift Frontier** (`Ed. 2 Thm 3.5`) | `48/64` $K_4$ signings, `158/216` (`6` TT) $K_4$ 3-lifts, OP1 $r=2..6$ $K_4$ & $r=2,3$ Petersen sweeps (`2,400` lifts) with exact Clopper–Pearson 95% CIs | `p21_k4_matching_and_3lift_quartic_brackets` | `MorpheusSGI21Challenge.k4_matching_poly_and_3lift_ramanujan_root_enclosure` | **VERIFIED (`V1`)** |

---

## 3. Upstream `TauCetiProject/TauCeti` Four-PR Critical Audit Log

All four merged upstream pull requests and their critical review exchanges were verified independently prior to synthesis:

| PR ID | Upstream Discharged Scope | Critical Review Back-and-Forth & Subtle Points | Resolution in `Paper #21` |
| :--- | :--- | :--- | :--- |
| `#54991` | Brauer ovals of Cassini eigenvalue inclusion (Brauer, 1947) | Verified strict pair inequality $i \neq j$ and nonnegativity of deleted row sums $r_i(A)$ across normed fields. | Universal $K(A) \subseteq G(A)$, strict witness $M_1$, and full 4-link separation on $M_*$ (`Thms 2.2, 2.6`). |
| `#59188` | Minimal Geršgorin $\subseteq$ Brualdi directed-circuit set for weakly irreducible matrices (Varga, 1965; Brualdi, 1982) | Clarified weak irreducibility necessity and division-free cyclic-shift proof. | Universal $B(A) \subseteq K(A)$, global Neumann residual, equimodular realization, and reducible 2-SCC scaling (`Thms 2.3, 2.5–2.7, 5.1`). |
| `#59228` | Expected characteristic polynomial of independent rank-one updates splits over $\mathbb{R}$ (Marcus et al., 2015a, 2015b) | Contested reuse objection withdrawn after mathematical inspection (`11/11` rubrics green, merged cleanly). | Arbitrary-$n$ secular collapse, $3\times 3$ mixed-minor identity, unconditional $m=2$ Rayleigh equivalence, $K_4$ signings/3-lifts, & OP1 $r$-lift sweep (`Thms 3.1–3.5`). |
| `#59222` | Serre dart-reduction closed-walk comparison against infinite $d$-regular tree walk counts (Serre, 1980; Kesten, 1959) | Multi-round technical review tightened dart-lift injectivity and girth equality (`9e10a3ff2bef`). | Extended to $T_3(0..10), T_4(0..8)$, universal Moore-shell obstruction, exact $n \ge 14$ cubic closure, Ihara–Bass, and repaired Kesten–McKay Ward loop stability (`Thms 4.1–4.6`). |

---

## 4. Opt-In `PRISMA-Math v1.5` §12.4 Hybrid Bound Test (`B1`–`B8`) & Palomar 3-Kernel Cross-Lock

- **Fresh Opt-In §12.4 Hybrid Bound Test (`--hybrid-bound-test`, `SEAM_P21_HYBRID xor=0xb4887258cd25e310 fnv=0x3e8fbab08824e10c`, `0`-bit Rust Ed. 2024 = Pure Java 21 = Pure Python 3.12):**
  - Across `8` fresh spectral blindspot scenarios (`B1`–`B8`, $N = 10{,}000$, $p_{\mathrm{upper}}(0, N; 0.05) = 0.000300$, $\varepsilon_{\mathrm{DKW},95} = 0.013581$): **`D-only = 4/8` | `S-only = 0/8` | `Hybrid = 8/8`**.
  - Uncovers `4` concrete non-algebraic hazards invisible to `D-only` and `S-only`: `B2` fixed-$\varepsilon$ 2-SCC failure (`8,337/10,000` vs. adaptive `10,000/10,000`), `B4` secular pole-collision cancellation (`5,685/10,000`), `B6` weighted Ihara–Bass removable-pole cancellation (`303/500`), and `B7` cavity quadratic cancellation (`6,065/10,000` vs. Citardauq max residual `4.451e-16`), while deterministic anchors catch all `4` measure-zero strata (`B1`, `B3`, `B5`, `B8`) missed by `S-only` (`0/8`).
- **Palomar Registry Status (`I30` / `I47`):** **`self-assessed / staged / unregistered`** (`palomar_id: null` in `data/zenodo/paper_dois.json` — optional Two-Phase registration; Hexagon Section `04 Formalization` lists the four LIVE merged upstream `Tau Ceti` PRs `#54991`, `#59188`, `#59228`, `#59222`).
- **Package:** `papers/spectral_graph_interlacing_tauceti/formalization/` (`lean-toolchain`: `leanprover/lean4:v4.36.0`, Mathlib4 `v4.36.0`, `project.license: "MIT"` matching repository root `LICENSE`, `sources[0].type: "paper"`, `review.status: "self-assessed"`, `lake-manifest.json` package name parity fixed).
- **Theorems Verified (`comparator.json`):** **`16/16` (`16 theorems`, `16/16` proved, `0/16` partial)** universally quantified Mathlib4 theorems in `Challenge.lean` / `Solution.lean` (`0 sorryAx`, `0` unused propositional hypotheses under dual-language Gate `F8` MetaM anti-vacuity).
- **Literal Permitted Axioms (`comparator.json` & live `Lean.collectAxioms`):** `propext`, `Classical.choice`, `Quot.sound` (`0 sorryAx`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`).
- **Three-Kernel `lake comparator` Sandbox Verdict:** `[PASS] lake comparator ACCEPTED 16/16 theorems inside bwrap --clearenv --unshare-net (lean + nanoda_bin + con-ron)`.
- **Pure Lean 4.36.0 Constructive Core (`papers/spectral_graph_interlacing_tauceti/lean/`):** `24/24` choice-free theorems (`5` `[]`, `4` `[propext]`, `15` `[propext, Quot.sound]`, `0 Classical.choice`, `0 sorryAx`).
- **Morpheus Proof Language (`morpheus/proofs/spectral_graph_interlacing_p21.mph`):** `L4_Sealed`, `14` kernel-checked algebraic certificates, `19` verified primary APA sources.
- **Four-Language Exact Seam Cross-Lock (`0`-bit drift):** Zero-Crate Rust Ed. 2024 = Freestanding zero-heap C++20 (`g++` = `clang++` FullRELRO = `ASan+UBSan` + `<cfenv>`) = Pure Java 21 (`StrictMath` + `BigInteger`) = Pure Python 3.12 (`-W error`):
  - `SEAM_P21 xor=0x15790d9c3efe1583 fnv=0x770fb8728c02d9a0` (legacy Edition 1 lock preserved verbatim)
  - `SEAM_P21_ED2 xor=0x3f8cb91ddb74eaee fnv=0x2a9806b4e3b1ea67` (Edition 2 + OP1/OP4 frontiers + `24/24` live paired controls `TP=24, TN=24, FP=0, FN=0, MCC=1.000`)
  - `SEAM_P21_HYBRID xor=0xb4887258cd25e310 fnv=0x3e8fbab08824e10c` (Rust = Java 21 = Python 3.12 opt-in §12.4 Hybrid Bound Test)

---

## 5. Primary Subject, Cross-List Subjects, & Cross-Links (`I39`)

- **Primary Subject:** `math.SP`
- **Cross-List Subjects:** `math.CO`, `math.CA`, `math.NA`, `math.LO` (`4/8`, disjoint from primary)
- **MSC 2020 Classifications:** `15A42`, `05C50`, `15A18`, `26C10`, `68V15`
- **Section 04 Formalization (Allowlisted Hosts Only):** `Tau Ceti` — [`#54991`](https://github.com/TauCetiProject/TauCeti/pull/54991), [`#59188`](https://github.com/TauCetiProject/TauCeti/pull/59188), [`#59228`](https://github.com/TauCetiProject/TauCeti/pull/59228), [`#59222`](https://github.com/TauCetiProject/TauCeti/pull/59222)
- **Cross-Links:**
  - Companion Papers: `prime-cadences` ([`hexagon:2611.01373v1`](https://hexagonmath.org/2611.01373v1)), `triadic-wreath-nauru` ([`hexagon:2612.00371`](https://hexagonmath.org/2612.00371)), `cycle-domination-nikoghosyan` ([`hexagon:2612.08120`](https://hexagonmath.org/2612.08120)), `discrete-time-flatness` ([`hexagon:2612.08538`](https://hexagonmath.org/2612.08538))
  - Upstream Cooperative Registry: [`https://github.com/TauCetiProject/tauceti-claims`](https://github.com/TauCetiProject/tauceti-claims)
  - Repository Workspace: [`https://github.com/Ergentics1/Morpheus/tree/main/papers/spectral_graph_interlacing_tauceti`](https://github.com/Ergentics1/Morpheus/tree/main/papers/spectral_graph_interlacing_tauceti)
