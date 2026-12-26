# AUDIT_INTAKE.md — Cycle Domination, Kelmans Potential, and Exact Sharpness (`Paper #19`, Edition 4, `v1.19.0`)

Independent **PRISMA-M v1.0** (`M1`–`M27`, extending PRISMA 2020) systematic review ledger, **Governing-Equation** first-principles derivation audit matrix, **Verbatim Edition 3 Cleanroom Intake & `ERR-CD-01`–`ERR-CD-13` Reconciliation Log**, **Hypotheses $H_1$–$H_{10}$ Falsification Matrix**, and **Six-Plane / Palomar 3-Kernel Verification Summary** for `papers/cycle_domination_nikoghosyan/` (`cycle-domination-nikoghosyan`, Author: **Ashton Wilson**, Affiliation: **Ergentics, LLC**, `© 2026 Ergentics, LLC. All rights reserved.`).

---

## 1. PRISMA-M v1.0 Four-Stage Systematic Literature & Discharge Synthesis (`118 -> 47`)

Following **PRISMA-M v1.0** (Wilson, 2026, `https://doi.org/10.5281/zenodo.24727553`, [`PRISMA-M.md`](../../PRISMA-M.md)) extending **PRISMA 2020** (Page et al., 2021a, 2021b, `https://doi.org/10.1136/bmj.n71`) and APA 7th reporting standards (American Psychological Association, 2020, `https://doi.org/10.1037/0000165-000`), all primary extremal graph-theory literature (`1927–2026`), the upstream formalization discharge (`google-deepmind/formal-papers` PR `#38`, merged commit `1109232f8451`, `24` Lean 4 modules / `26,409` lines), and the verbatim Edition 3 archival intake (`PR1Archive.zip`) were audited across four monotonic stages:

| PRISMA 2020 / PRISMA-M Stage | Primary Literature Records | Upstream Discharge & Companion Proof Artifacts | Exclusion / Filtering Criteria & Scope Disposition |
| :--- | :--- | :--- | :--- |
| **1. Identification** | `118` archival candidate records on Dirac-type long cycles, dominating cycles ($\mathrm{CD}_\lambda$, $\mathrm{PD}_\lambda$), Erdős–Gallai path strengthening, Kelmans edge shifts, longest-cycle intersections (Smith's conjecture), and Lean 4 multi-kernel verification (`1927–2026`) | `24` upstream Lean 4 formalization modules (`26,409` lines, `223` declarations, `65` theorem annotations) + `5` PR `#38` checkpoints + `4` Edition 3 archival intake files (`PR1Archive.zip`) | Removed `20` duplicate preprints, overlapping secondary surveys, and expository notes lacking explicit extremal bounds |
| **2. Screening** | `98` deduplicated primary sources screened by graph model (finite simple undirected), parameter domain ($\delta, \kappa, \lambda, \bar{c}, \bar{p}$), and formalization scope | `24` upstream modules + `35` Edition 3 archive Lean theorems screened for reverse-cone integrity, axiom purity, vacuous premises, and algebraic vs. structural proof dependence | Excluded `36` directed-graph, hypergraph, weighted, or non-minimum-degree studies |
| **3. Eligibility** | `62` full-text primary articles and software repositories verified against original publisher metadata, DOIs, author names, and exact theorem statements | Audited PR `#38` review correspondence, maintainer approval (`"Thanks! LGTM."`), and verbatim Edition 3 archive (`report_ed3.typ`, `references_ed3.bib`, `Challenge.lean`, `Solution.lean`) | Excluded `15` superseded drafts and unverified secondary page citations; caught and resolved all `13` errata (`ERR-CD-01`–`ERR-CD-13`, including `ERR-CD-11` author spellings and `ERR-CD-13` `N_box(6)=2,037`) |
| **4. Included** | **`47` verified primary references** (`1927–2026`: `38` graph-theory milestones across 4 eras incl. Groenland et al. 2025, Ning & Yuan 2025, Ma–Ning–Zhao 2026a/2026b; `4` APA/PRISMA/PRISMA-M standards incl. dual-cited `wilson2026prismam` + `page2021`; `5` Lean 4 / Mathlib4 / 3-kernel references cited strictly as used) | **`83` standalone verified formal theorems** (`53` choice-free Pure Lean 4.36.0 + `14` universally quantified Mathlib4 `v4.36.0` across `3` kernels + `16` LCF-sealed `.mph` certificates) + `10` visually inspected pure-vector `%PDF-1.4` TikZ figures + `4`-plane combinatorial bank (`128` graphs, `2,000` seeded arc trials, `16/16` traps) | `100%` cross-checked with `0` unresolved citations, `0` unverified journal locations, `0` `sorryAx`, `0` raster/SVG figure embeds, and `0`-bit cross-plane seam drift (`SEAM_P19=0x9281c8cc5c5ce989`, `SEAM_P19_ED4=0x852284b9599ac351`) |

---

## 2. Verbatim Edition 3 Cleanroom Intake (`Rule 5`) & Complete Errata Reconciliation (`ERR-CD-01`–`ERR-CD-13`)

Incoming Omnibus Edition 3 archive `PR1Archive.zip` (`SHA-256: 635c2cbbe2db6cf9ba151871bc669305ec2aaf67f163d034c9e8b517e8db2d87`) was audited claim-by-claim prior to Edition 4 elevation. Per Rule 5 and repository `.lean` purity rules (`palomar_audit.py` scans every tracked `.lean` file), the verbatim manuscript and bibliography snapshots are frozen untouched inside `cleanroom/`, while all four archive SHA-256 digests are locked below:

| Archive File | Disposition | Exact SHA-256 Digest |
| :--- | :--- | :--- |
| `cleanroom/report_ed3.typ` (`1,319L`) | Frozen verbatim in `papers/cycle_domination_nikoghosyan/cleanroom/` | `6bd39e65f99d8b40a11d1f7aa2dfac0e4014a24af2c987b3224a3b66caac729a` |
| `cleanroom/references_ed3.bib` (`424L`) | Frozen verbatim in `papers/cycle_domination_nikoghosyan/cleanroom/` | `773758b3ee9a50f5cde904a8fcee483000b87d09f28828cb06857ef9e07cf024` |
| `PR1Archive.zip::lean/Challenge.lean` | Audited & refactored into modular `lean/` + `formalization/` (`ERR-CD-06`, `ERR-CD-07`) | `19dbf3e22e00d4694cc1e2c2139d317d7e2a59cfdc6295e475f23e0571493229` |
| `PR1Archive.zip::lean/Solution.lean` | Audited & refactored into modular `lean/` + `formalization/` (`ERR-CD-06`, `ERR-CD-07`) | `4e06c2ea635383f0271cede0da4b058d4eab2ad9ec8e62cacf7b7a56dc26caef` |

| ID | Source Stage | Audited Defect | Edition 4 Resolution (Theorems 1–28) |
| :--- | :--- | :--- | :--- |
| `ERR-CD-01` | Upstream PR `#38` | Title of Nikoghosyan (2000) conflated with *Discrete Math.* 309(8) venue of Nikoghosyan (2009) | Separated primary entries `nikoghosyan2000` and `nikoghosyan2009` |
| `ERR-CD-02` | Edition 1 draft | Reflection axes $\mu_1(\lambda) = \delta-\lambda+1$ ($B_1$) and $\mu_2(\lambda) = \delta-\lambda+2$ ($B_2$) conflated | Separated identically with offset $\mu_2 - \mu_1 = 1$ (Thm 1) |
| `ERR-CD-03` | Edition 1 draft | Substitution $t = \bar{c}-1$ produced negative quadratic slack in upper residual range | Repaired via tight nonnegative slack identity and upper discharge (Thm 2) |
| `ERR-CD-04` | Edition 2 census | Bondy $k=20$ right-tail count printed `138,765` | Repaired to exact sum `347,361` (Thm 14) |
| `ERR-CD-05` | Edition 3 draft | Non-constructive conjunction handling in Kelmans connectivity criterion | Proved constructively without `Classical.choice` (Thm 23) |
| `ERR-CD-06` | `PR1Archive.zip` | `Solution.lean` (`2,058L > 1,250L`) lacked `module`/Apache-2.0 headers and cited `sol_01..sol_16` for `35` theorems | Modularized `<= 1,250L` Lean 4.36.0 files (`53/53` choice-free theorems) |
| `ERR-CD-07` | `PR1Archive.zip` | Vacuous tautology `delta <= degInt + (delta - degInt)` in `chal_13`; weakened `2 <= q` in `chal_23` | Replaced with anti-vacuous non-tautological statements verified by Gate `F8` |
| `ERR-CD-08` | `PR1Archive.zip` | `report_ed3.typ` referenced missing `references_ed3.yml` and `10` `.svg` charts | Unified `47`-ref `references.bib` + `10` visually inspected pure-vector `%PDF-1.4` figures (`I44`) |
| `ERR-CD-09` | `PR1Archive.zip` | Clinical post-nominal credentials appeared in scholarly author metadata | Standardized sole scholarly attribution: `Ashton Wilson` (`Ergentics, LLC`) |
| `ERR-CD-10` | `PR1Archive.zip` | Theorem 23(3) Case C assumed common neighbors $m_1, m_2$ lie on $I_1, I_2$ without routing paths $Q_i$ | Added explicit shortest-path routing $Q_i$ and formal Mathlib4 cut-transfer proof |
| `ERR-CD-11` | `PR1Archive.zip` | Author typos `Qinghai Huo` (`gao2022`) and `Zixiang Zhao` (`ma2026dirac`) | Verified primary spellings **`Qingyi Huo`** and **`Ziyuan Zhao`** against *IMRN* records |
| `ERR-CD-12` | `PR1Archive.zip` | Cited only Grötschel (1984) ($k \le 6$), naming $k = 7$ minimal open | Incorporated Ma, Ning, & Zhao (2026b, $k \le 8$ known, minimal open $k = 9$) alongside Thm 27 |
| `ERR-CD-13` | `PR1Archive.zip` | Line 847 printed `N_box(6) = 2,079` (`82.7%` drop) from `21 * 45` instead of `21 * 43` | Repaired to exact $3\binom{28}{2} + 21 \cdot 43 = \mathbf{2{,}037}$ (`82.3%` drop; Thms 8 & 24, Fig 3) |

---

## 3. Governing-Equation Derivation Audit Matrix (`G-01`–`G-13`, Theorems 1–28 & $H_1$–$H_{10}$)

| ID | Mathematical Law / Hypothesis | Analytic & 4-Plane Oracle Audit | Pure Lean 4.36.0 (`53/53`) | Mathlib4 `v4.36.0` 3-Kernel (`14/14`) | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `G-01` | **Dual Involutions $\mu_1$ vs. $\mu_2$** (`Thm 1`, `ERR-CD-02`) | Real/int equivalence + `150` Thm 1 instances (`0` violations) | `nikoghosyan_degree_equiv_and_duality` | `nikoghosyan_real_degree_equiv_and_duality` | **VERIFIED** |
| `G-02` | **Tight Quadratic Domination** (`Thm 2`, `ERR-CD-03`) | Polynomial identity + disjoint `SimpleGraph` sets | `thm2_implies_thm1_quadratic_domination` | `nikoghosyan_thm2_implies_thm1_bridge` | **VERIFIED** |
| `G-03` | **6-Regime Partition, Arc Spacing, & $G_{27}$** (`Thm 3`) | Exhaustive trichotomy + `102` Thm 2 instances | `six_regime_partition_complete`, `cyclic_arc_partitioning_spacing_lb` | `six_regime_parameter_partition` | **VERIFIED** |
| `G-04` | **Kelmans Potential $\Delta\tau = 2|A||B|$ & Lifting** (`Thms 4–5`) | `121` nontrivial shifts + `Fin 6` constructive lift + $G_6$ | `kelmans_strict_quadratic_potential`, `exact_finite_kelmans_witness` | `kelmans_shift_graph_potential_and_sum` | **VERIFIED** |
| `G-05` | **Full-Domain Sharpness Atlas** (`Thms 6–7`) | $H(\lambda,a)$, $2K_4$, $K_2 \vee 3K_2$, $K_{\lambda+1}$, $L_m, M(r,m)$, `3,134` Woodall pairs | `parametric_nikoghosyan_extremal_attainment`, `li_ning_exact_threshold_sharpness` | `nikoghosyan_join_family_exact_extremality`, `twoK4_*`, `pairThreeEdges_*`, `li_ning_*` | **VERIFIED** |
| `G-06` | **Bondy Census, Jung $\mu_2$, 3-Tag, & $\mathrm{PD}_4\setminus\mathrm{CD}_4$** (`Thms 8–18`) | Exact strip sums (`198, 783, 2037`), $k=20$ `347,361`, `G_5^cut` | `ed3_bondy_jung_pd_smith_core` (`22` constructive proofs) | Coupled into universal `H5`–`H10` theorems | **VERIFIED** |
| `G-07` | **$H_1$–$H_4$ Edition 3 Reductions** (`Thms 19–22`) | $k=4$ `176 -> 73`, Jung 3-case, Master $g$, Smith $\delta_{\mathrm{crit}}$ | `ed3_h1_h4_constructive_suite` | Encompassed & sharpened by `H6`–`H9` universal theorems | **VERIFIED** |
| `G-08` | **$H_5$ Universal Kelmans $\kappa$-Monotonicity & $G_8^{\mathrm{bridge}}$** (`Thm 23`, `ERR-CD-05`, `ERR-CD-10`) | Bitmask $\kappa, c$ on $G_8^{\mathrm{bridge}}$ (`8 -> 5`) + cut transfer | `kelmans_cut_transfer_constructive` | `kelmans_shift_cut_transfer_kappa_monotone` | **VERIFIED** |
| `G-09` | **$H_6$ $v_2$-Charging & Complete $k=4$ Bondy Annihilation** (`Thm 24`, `ERR-CD-13`, `NEG-M54(1)`) | $n \ge 5\delta - 2k + 5$, `+9` $k=4$ (`73 -> 0`), `259 -> 150`, `360` plateau, `2,000/2,000` seeded arc trials | `ed4_h6_v2_charging_and_k4_annihilation` (`+` `.mph`) | `bondy_v2_charging_and_k4_dirac_annihilation` | **VERIFIED** |
| `G-10` | **$H_7$ Jung Shifted Hyperbola $(k-5)q \le 8$** (`Thm 25`, `NEG-M54(2)`) | `12` closed points (`+4`), sharp barriers `(8,3), (7,5), (14,1)` | `ed4_h7_jung_shifted_hyperbola` (`+` `.mph`) | `jung_shifted_hyperbola_and_minimal_barriers` | **VERIFIED** |
| `G-11` | **$H_8$ Shifted Master $g$-Hyperbola & $\lambda = 5$ Wall** (`Thm 26`, `NEG-M54(3)`) | `813` grid points, $\lambda = 5$ wall `+13/+8/+3`, $g=4, d\le 5$ `+3` band | `ed4_h8_shifted_master_g_hyperbola` (`+` `.mph`) | `shifted_master_g_hyperbola_and_lam5_wall` | **VERIFIED** |
| `G-12` | **$H_9$ Unconditional Smith $t \le 3$ $P_4$-Free Closure** (`Thm 27`, `NEG-M54(4)`) | Exhaustive $\{K_1, K_2, K_{1,m}, K_3\}$, sharp $4k-2$, `231/231` checks, frontier $P_4$ ($k \ge 9$) | `ed4_h9_smith_t_le_3_p4_free_closure` (`+` `.mph`) | `unconditional_smith_t_le_3_p4_free_closure` | **VERIFIED** |
| `G-13` | **$H_{10}$ Iterated Kelmans Floor & $G_{12}^{\mathrm{dbl}}, G_{16}^{\mathrm{tri}}$** (`Thm 28`, `NEG-M54(5)`) | `882/882` $f_m(c)$ checks + exact bitmask $G_{12}^{\mathrm{dbl}}$ (`12->7->6`), $G_{16}^{\mathrm{dbl}}$, $G_{16}^{\mathrm{tri}}$ (`16->11->8->6`) | `ed4_h10_iterated_kelmans_decay` (`+` `.mph`) | `iterated_kelmans_recurrence_and_g12dbl_witness` | **VERIFIED** |

---

## 4. PRISMA-M v1.0 Complete 27-Item Mathematical Checklist (`M1`–`M27`, Complete Domain Coverage, Zero Clinical Framing)

All 27 mathematical items of [`PRISMA-M.md`](../../PRISMA-M.md) (`PRISMA-M v1.0`, Wilson, 2026, extending Page et al., 2021a, 2021b) are fulfilled completely with mathematical domain customization and zero omitted-item placeholders:

- **`M1` (Title):** Identifies exact mathematical domain (`Duality, Kelmans Potential, and Exact Sharpness in Cycle Domination and Path-Length Extremal Graph Theory`) with `<= 50`-char running head.
- **`M2` (Structured Abstract):** Summarizes `PRISMA-M v1.0` corpus (`118 -> 98 -> 62 -> 47`), Theorems `1–28`, `H6`–`H10` verdicts & honest refutations, and `83`-theorem 6-plane verification.
- **`M3` (Rationale & Educational Lenses):** Section 1.1–1.2 maps the 4-Era (`1927–2026`) lineage and 3 Educational Intuition Lenses (Figure 1).
- **`M4` (Objectives & Falsifiable Hypotheses):** Explicit `RQ_1`–`RQ_19` and falsifiable hypotheses `H1`–`H10` across Sections 2–6.
- **`M5` (Inclusion/Exclusion Criteria):** Simple undirected finite graphs (`\delta, \kappa, \lambda, \bar{c}, \bar{p}`); directed, hypergraph, weighted, and superseded drafts excluded (`20 + 36 + 15 = 71`).
- **`M6` (Information Sources):** Primary mathematical journals (*PLMS*, *Discrete Math.*, *JCTB*, *Combinatorica*, *IMRN*, *BLMS*, *Graphs Combin.*), arXiv `math.CO`, and upstream `formal-papers` PR `#38`.
- **`M7` (Search & Archival Lineage):** Exhaustive forward/backward citation tracing from Menger (1927) & Dirac (1952) through Ma–Ning–Zhao (2026a,b) plus PR `#38` and verbatim `PR1Archive.zip` intake.
- **`M8` (Selection Process):** Four-stage monotonic screening (`118 -> 98 -> 62 -> 47`) verified against primary publisher DOIs and exact author names.
- **`M9` (Data & Theorem Extraction):** Exact closed-form extraction of `B_1`, `B_2`, 3-tag law, $v_2$-charging, Master $g$, Smith bridge, and Kelmans invariants (`G-01`–`G-13`).
- **`M10` (Mathematical Items & Definitions):** Explicit formal definitions of extended cycles, $\mathrm{CD}_\lambda$, $\mathrm{PD}_\lambda$, $\mu_1, \mu_2$, Kelmans shift $G[u\to v]$, $\tau(G)$, and $(*_k)$.
- **`M11` (Proof-Defect & Vacuity Audit):** Audited 4 logical failure modes (`ERR-CD-01`–`ERR-CD-13`) plus automated Gate `F8` MetaM anti-vacuity & transitive cone checks (`ERR-CD-07`).
- **`M12` (Effect / Surplus Measures):** Exact integer surpluses (`+9`, `8 - (k-5)q`, `5(\lambda - g) - 2 - (\lambda - 5)d`, `+2` star margin, $\Delta\tau = 2|A||B|$).
- **`M13` (Synthesis & Verification Planes):** Six independent planes: Rust Ed. 2024, Freestanding C++20, Pure Java 21 + Python 3.12, Pure Lean 4.36.0 (`53`), Mathlib4 3-Kernel (`14`), and `.mph` (`16`).
- **`M14` (Reporting & Bibliographic Bias Audit):** Caught and repaired `ERR-CD-01`, `ERR-CD-11` (`Qingyi Huo`, `Ziyuan Zhao`), and `ERR-CD-12` (Ma–Ning–Zhao 2026b $k \le 8$).
- **`M15` (Certainty & Axiom Footprint Audit):** Reports literal kernel axioms (`[propext, Quot.sound]` vs. `[propext, Classical.choice, Quot.sound]`, `0 sorryAx`, `0 Lean.ofReduceBool`).
- **`M16` (Study Selection Results):** Monotonic `118 -> 98 -> 62 -> 47` funnel rendered in pure-vector `%PDF-1.4` Figure 2 (`fig9`).
- **`M17` (Corpus & Lineage Characteristics):** 4-Era classification (`38` graph, `4` reporting standards, `5` Lean/checker tools) plus Table 1 edition progression.
- **`M18` (Errata & Risk-of-Defect Results):** Table 1 reconciles all `13` errata (`ERR-CD-01`–`ERR-CD-13`) with verbatim Rule-5 cleanroom preservation.
- **`M19` (Individual Theorem & Hypothesis Results):** Complete self-contained proofs of Theorems 1–28 across Sections 2–6.
- **`M20` (Falsification & Refutation Outcomes):** Honest refutations recorded in Theorems 5, 18, 19, 23, 24 ($k=6$ plateau), 25 (3 barriers), 26 ($d_{\mathrm{ext}} \ge 8$), 27 ($P_4$ frontier), and 28 ($G_{12}^{\mathrm{dbl}}$, $G_{16}^{\mathrm{tri}}$) + `NEG-M54` / `NEG-E47`.
- **`M21` (Pure-Vector Graphical Fidelity):** All `10` figures (`fig1`–`fig10`) compiled as strict `%PDF-1.4` (`0 /ObjStm`, `0 /Type3`, `0` `.svg`/raster embeds) and visually inspected page-by-page.
- **`M22` (Cross-Plane Correspondence Evidence):** Tables 3–4 certify `83` formal theorems, `128` graphs, `2,000` seeded arc trials, `882` $f_m(c)$ checks, and `16/16` traps at `0`-bit drift.
- **`M23` (Discussion & Five Open Problems):** Section 7.1 states five sharply scoped open problems beyond Edition 4.
- **`M24` (Lineage Registration & Amendments):** Preserves upstream `formal-papers` PR `#38` (`1109232f8451`) and cumulative Editions 1 -> 2 -> 3 -> 4 without altering frozen baselines; external Palomar submission staged (`palomar_id: null`).
- **`M25` (Support & Independence):** Independent research by Ashton Wilson (`Ergentics, LLC`); no external grant conflict.
- **`M26` (Authorship & AI Provenance):** Sole human author Ashton Wilson (`Ergentics, LLC`, `© 2026 Ergentics, LLC. All rights reserved.`), honest Gemini assistance disclosure in Acknowledgments & `PROVENANCE.md`.
- **`M27` (Data, Code & Artifact Availability):** All 6 planes, calibration JSON (`MANIFEST.sha256`), and neutral arXiv/Hexagon bundles tracked cleanly with strict Code-vs-Data separation; dual-cited per `PRISMA-M v1.0` Terms of Use (`wilson2026prismam` + `page2021`).

---

## 5. Palomar 3-Kernel Verification & Six-Plane Cross-Lock

- **Palomar Registry Status (`I30`):** **`self-assessed / staged / unregistered`** (`palomar_id: null` in `data/zenodo/paper_dois.json` — not yet submitted to the external Palomar Registry; Hexagon Section `04 Formalization` remains empty until an external allowlisted registry ID is assigned).
- **Package:** `papers/cycle_domination_nikoghosyan/formalization/` (`lean-toolchain`: `leanprover/lean4:v4.36.0`, Mathlib4 pinned at `v4.36.0`, `lakefile.toml` with `-DwarningAsError=true`, `-DautoImplicit=false`).
- **Theorems Verified (`comparator.json`):** **`14/14` (`14 theorems`)** universally quantified `SimpleGraph` / real-field theorems (`MorpheusCD19Challenge.nikoghosyan_real_degree_equiv_and_duality`, `MorpheusCD19Challenge.nikoghosyan_thm2_implies_thm1_bridge`, `MorpheusCD19Challenge.six_regime_parameter_partition`, `MorpheusCD19Challenge.kelmans_shift_graph_potential_and_sum`, `MorpheusCD19Challenge.nikoghosyan_join_family_exact_extremality`, `MorpheusCD19Challenge.twoK4_connectivity_sharpness_witness`, `MorpheusCD19Challenge.pairThreeEdges_degree_sharpness_witness`, `MorpheusCD19Challenge.li_ning_woodall_bipartite_sharpness_family`, `MorpheusCD19Challenge.kelmans_shift_cut_transfer_kappa_monotone`, `MorpheusCD19Challenge.bondy_v2_charging_and_k4_dirac_annihilation`, `MorpheusCD19Challenge.jung_shifted_hyperbola_and_minimal_barriers`, `MorpheusCD19Challenge.shifted_master_g_hyperbola_and_lam5_wall`, `MorpheusCD19Challenge.unconditional_smith_t_le_3_p4_free_closure`, `MorpheusCD19Challenge.iterated_kelmans_recurrence_and_g12dbl_witness`), `14/14` exact alignment in `formalization.yaml`.
- **Literal Permitted Axioms (`comparator.json` & live `Lean.collectAxioms`):** `propext`, `Classical.choice`, `Quot.sound` (`0 sorryAx`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`, `0` unused propositional hypotheses under Gate `F8` MetaM anti-vacuity).
- **Three-Kernel `lake comparator` Sandbox Verdict:** `[PASS] lake comparator ACCEPTED 14/14 theorems inside bwrap --clearenv --unshare-net (lean + nanoda_bin + con-ron)`.
- **Pure Lean 4.36.0 Constructive Core (`papers/cycle_domination_nikoghosyan/lean/`):** `53/53` choice-free theorems (`[propext, Quot.sound]` / `[]` only, `0 Classical.choice`, `0 sorryAx`, `0 Lean.ofReduceBool`).
- **Morpheus Proof Language (`morpheus/proofs/cycle_domination_p19.mph`):** `CycleDominationP19` (`level L4_Sealed`, `author "Ashton Wilson"`, `16/16` LCF-sealed universal certificates -> TauCeti Lean `4.36.0` `0 Classical.choice`, `xor=0xd80b7139ba45b76a`, `fnv=0xeb0f26b36020fb26`).
- **Four-Plane Numerical & Finite-Graph Seam Lock (`0`-bit drift):** Zero-Crate Rust Ed. 2024 (`papers/cycle_domination_nikoghosyan/rust/`) = Freestanding ISO C++20 (`papers/cycle_domination_nikoghosyan/cpp/`, dual-compiler `g++` + `clang++` + `ASan+UBSan`) = Pure Java 21 (`papers/cycle_domination_nikoghosyan/java/`, `javac --release 21 -Xlint:all -Werror`, zero `Unsafe`) = Pure Python 3.12 `-W error` (`papers/cycle_domination_nikoghosyan/code/cycle_dom_verify.py`) over `128` graphs + Edition-4 `H1`–`H10` experiments (`16/16` traps): `SEAM_P19=0x9281c8cc5c5ce989`, `SEAM_P19_ED4=0x852284b9599ac351` (`papers/cycle_domination_nikoghosyan/data/cycle_domination_calibration.json`, verified via `MANIFEST.sha256`).

---

## 6. Primary Subject, Cross-List Subjects, & Cross-Links (`I39`)

- **Hexagon Math Preprint:** [`hexagon:2612.08120`](https://hexagonmath.org/2612.08120) (`Hex 1.0`, `v1.19.0` upload bundle `cycle-domination-nikoghosyan-hexagon.zip` SHA-256 `549327bc6b5e2f543fdec14da383682eab1f347cfd2a6be8ccc112d35407376a`)
- **Primary Subject:** `math.CO`
- **Cross-List Subjects:** `math.LO`, `math.GM` (`2/8`, disjoint from primary)
- **MSC 2020 Classifications:** `05C38`, `05C45`, `05C35`, `05C40`, `68V20`
- **Section 04 Formalization (Allowlisted Hosts Only):** Empty on Hexagon form (`palomar_id: null`, staged for submission; upstream `google-deepmind/formal-papers` PR `#38` belongs under Cross-Links)
- **Cross-Links:**
  - Companion Papers: `spectral-graph-interlacing-tauceti` (Paper `#21`), `discrete-time-flatness` (Paper `#20`)
  - Upstream Discharge PR: [`https://github.com/google-deepmind/formal-papers/pull/38`](https://github.com/google-deepmind/formal-papers/pull/38)
  - Repository Workspace: [`https://github.com/Ergentics1/Morpheus/tree/main/papers/cycle_domination_nikoghosyan`](https://github.com/Ergentics1/Morpheus/tree/main/papers/cycle_domination_nikoghosyan)
