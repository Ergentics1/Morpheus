# AUDIT_INTAKE.md — Shape-Controlled Gravitational Propulsion (`HS-I`, `v1.7.8`)

**Workspace:** `papers/horizon_synthesis/piece1_propulsion_hardware/`  
**Preprint & Baseline Status:** Live published baseline [`hexagon:2612.00613v1`](https://hexagonmath.org/2612.00613v1) / Zenodo [`10.5281/zenodo.24955001`](https://doi.org/10.5281/zenodo.24955001) (`15 pp`, `%PDF-1.4`, frozen SHA-256 `09a646cde8cc989aba5ba909dbe2c14f14745a8005e935b8dd4724d6424f0ebc` preserved untouched per `Rule 5` / `CI-10`).  
**Cleanroom Foundations Preserved Untouched (`Rule 5`):**
- `papers/wp030_shape_propulsion/cleanroom/paper.typ` (`SHA-256: f2202e9e69861143c44a233e4d403ab266d0c47e0a8dd09ea8afc449e9ea914e`)
- `papers/wp031_3d_j2_hil/cleanroom/paper.typ` (`SHA-256: 2e30d56dbb545fbf323defd9b4d89b118d6db872468a7ef84c1e2e34515427ae`)

---

## 1. PRISMA 2020 Four-Stage Systematic Literature Review Flow (`I27`)

Following the **PRISMA 2020** reporting guideline (Page et al., 2021, *BMJ*, 372, n71), all references entering `paper/references.bib` were traced factually from the two frozen cleanroom working papers (`WP 030` and `WP 031`) plus Palomar Round-1–5 literature positioning additions:

| PRISMA 2020 Stage | Scope & Source Corpus | Record Counts & Exact Disposition |
| :--- | :--- | :--- |
| **1. Identification** | Numbered reference blocks inside frozen `WP 030` (`12` blocks expanding to `16` individual works) and `WP 031` (`12` blocks expanding to `17` individual works), plus `4` targeted primary additions during synthesis and Palomar Round-3 positioning (`montgomery1996`, `montgomery2015`, `littlejohn1997`, `mathlib2020`). | `37` candidate records identified (`16` `WP 030` + `17` `WP 031` + `4` added); `14` exact duplicates across `WP 030`/`WP 031` removed -> **`23` unique records** advanced to Screening. |
| **2. Screening** | Title, primary venue, and mathematical-model relevance screened against the paper's orbital-mechanics, Hopf gauge-geometry, interval-analysis, and formal-library scope. | `23` unique records screened -> `1` introductory web tutorial (`NASA / JPL Basics of Space Flight`, superseded by `martinez1987`, `brouwer1959`, `kaula1966`) excluded -> **`22` full-text records** assessed for Eligibility. |
| **3. Eligibility** | Full-text audit of exact conventions (zero-$J$ three-body shape sphere, MacCullagh quadrupole sign, WGS84 $J_2$, outward-rounded interval enclosures, and classical-vs-new theorem attribution per `NEG-E21`) and consolidation of internal working-paper provenance. | `22` full-text records assessed -> `1` internal predecessor (`WP 028 / Web Edition 029`) consolidated into the single legacy provenance entry `ergentics2026wp030` -> **`21` included bibliography entries**. |
| **4. Included** | Verified entries cited in frozen `paper/piece1_propulsion_hardware.tex` (`0` unresolved, `0` unused per `CI-5`). Note: `ergentics2026wp030` is retained strictly because `HS-I` `v1.7.8` is a frozen published baseline (`CI-10`); new APA/PRISMA editions exclude internal archive self-citations (`I29`). | **`21` included entries (`1959–2026`)**: `19` peer-reviewed/book/NASA-NTRS primary sources, `1` formal-library citation (`mathlib2020`, DOI `10.1145/3372885.3373824`), and `1` frozen legacy provenance record. |

---

## 2. Governing-Equation First-Principles Derivation Matrix (`I27` / `NEG-E29`)

Every canonical AMS statement in `paper/piece1_propulsion_hardware.tex` (`7/7`) is mapped to its governing equation, independent numerical/interval verification planes, and `MorpheusHS1Challenge` Lean 4 status:

| Audit ID | AMS Statement (`LaTeX` Label) | Governing Equation / First-Principles Check | Numerical Planes (Py / Rust / C++20) | Formalization Status (`formalization.yaml`) |
| :--- | :--- | :--- | :--- | :--- |
| **G-01** | Proposition 2.1 (`prop:cancelfree`) | Repaired exact 3D cancellation-free barycentric tidal acceleration (Eq. 2.1, `NEG-W31`), 3D MacCullagh quadrupole Taylor expansion (Eq. 2.2, `NEG-W32`, `NEG-E20`), Peano remainder `=o[nhds 0] t^2`, 1D dumbbell `<= 16 eps^4` | `D1`–`D5` / `C7` (`1,024`-triad FP32 wipeout vs. exact factored kernel) | **`proved`** (`6` theorems in `TidalCancellation.lean`) |
| **G-02** | Proposition 3.1 (`prop:hopf`) | Unitary equilateral-pole Hopf chart `w_+/- = (z_1 +/- i z_2)/sqrt(2)`, `rhoToJacobi` round-trip, `intervalIntegral` `C^1` horizontal lift, `-pi(1 - cos vartheta_0)` holonomy, sharp collision-free floor `sqrt(2 - sqrt(3)) L`, `NEG-W2`/`W25` counterexample | Verified across Py / Rust / C++20 `<cfenv>` | **`partial`** (`7` theorems in `HopfHolonomy.lean`; arbitrary non-latitude Stokes' theorem on $S^2$ cited classically) |
| **G-03** | Theorem 3.3 (`thm:G1`) | General zero-spin Hopf kinetic energy `K_int = 1/2 I_0 (q'^2/[4(1-q^2)] + theta'^2 q^2/[1-q^2])`, forced longitude circulation, universal lower bound `>= q^2/(1-q^2)`, `K4 <= (4/3) q^4`, `q -> 1-` blowup, boom-span cap `q <= 1/2` | Verified across Py / Rust / C++20 `<cfenv>` | **`proved`** (`4` theorems in `KineticWallG1.lean`) |
| **G-04** | Proposition 4.1 (`prop:K9`) & §5 | Perturbed Newtonian FTC work-energy/angmom rates, planar MacCullagh projection, Eq. (4.1)–(4.2) `K9`/`K8` unique roots, `SO(3)` `+2pi/3` Rodrigues 3-cycle, dynamical König/Noether/Grönwall plane-lock (`NEG-E19`, `NEG-E21`) | 5-orbit planar (`R1`) & 3D oblate `J_2` (`R2`) RK4 + WGS84 mission tables (`D5`/`C7`) | **`partial`** (`5` theorems in `SafePerigeeK9AndSO3.lean` + `OrbitalWorkBridge.lean`; dimensional WGS84 & RK4 tables in compute suite) |
| **G-05** | Theorem 4.2 (`thm:perturbed_orbit_gain`) | Quantitative 3D gravitational Lipschitz & octupole remainder `3500 mu rho_max^3 / ||R||^5`, Picard–Lindelöf global 3-body existence, bootstrap Grönwall `O(delta_p^2)` trajectory & `O(delta_p^3)` energy/angmom gain bounds (`NEG-E22`) | Empirical `O(delta_p^2)` / `O(delta_p^3)` scaling verified in `D5` / `C7` | **`proved`** (`2` theorems in `TrajectoryErrorBound.lean` & `PerturbedOrbitGain.lean`) |
| **G-06** | Theorem 6.1 (`thm:G4`) | Dynamical 3-arm centrifugal work `P_circ` & tidal `P_orb` integrals yielding `P_heat/P_orb = (2 k^3 f / 3) h_G4(e) / (1 - q^2)^(3/2)`, exact irrationals (`9.8468x`, `15.1601x`, `45.59x`, `118.90x`), and `740/33` bypass (`NEG-E21`, `NEG-E23` scope remark) | Dimensional Watt (`13.92 W`), Zylon tether (`3.93 kg`), & 5-yr Hall budgets | **`partial`** (`3` theorems in `MechanicalHubG4.lean` + `OrbitalWorkBridge.lean`; dimensional hardware budgets in compute suite) |
| **G-07** | Corollary 6.2 (`cor:G4_universal`) | Universal cancellation of `(I_0, mu, r_p, pi)`, strict cubic monotonicity `q_G4(e) = 2e^3 - 3e^2 + 6e - 1`, unique global minimizer `e_G4* in [0.1810828736, 0.1810828737]`, all-orbit floor `> 9.3215x` | Cross-locked across Py / Rust / C++20 `<cfenv>` (`0`-bit seam) | **`proved`** (`1` theorem in `MechanicalHubG4.lean`) |

---

## 3. Palomar 3-Kernel & Mathlib4 Verification Ledger (`I30`)

This section binds the PRISMA 2020 systematic audit directly to the machine-checked Mathlib4 `v4.36.0` companion package at [`formalization/`](formalization/) (`comparator.json` SHA-256 `a71f56b29e5370a4073138b62ed0bfd58449942c3bbca046eaa094e5a117374b`, `formalization.yaml` SHA-256 `5c8490860de1ba1656396078624c51bfac3c609b1659904eb3b4bc6d85ba6859`):

| Palomar Check Dimension | Audited Value | Verification Source & Honest Scope |
| :--- | :--- | :--- |
| **Registry Registration Status** | **`self-assessed` / staged (not yet registered)** | `data/zenodo/paper_dois.json` lists `palomar_id: null`; prior Palomar Round-1–5 automated editorial reviews closed in `NEG-E19`–`NEG-E23` (`formalization.yaml` `review.status: "self-assessed"`). Do **not** cite a Palomar ID or list `Palomar` in Hexagon Section `04` until registered. |
| **Challenge / Solution Surface** | `30/30` theorems (`Challenge.lean` ↔ `Solution.lean`) | `14/14` Lean files `<= 1,250` lines (`Challenge.lean` `943L`), `0 sorryAx`, `0 Lean.ofReduceBool`, `0` custom axioms. |
| **Permitted Kernel Axioms** | `["propext", "Quot.sound", "Classical.choice"]` | Literal `#print axioms` audited across all `30` declarations in `formalization/Audit.lean` and CI job `Dual-Language Live Lean.collectAxioms & Gate F8 Anti-Vacuity`. |
| **Statement-Coverage Split** | **`4/7` `proved`**, **`3/7` `partial`** | Completely proved: `prop:cancelfree`, `thm:G1`, `thm:perturbed_orbit_gain`, `cor:G4_universal`. Partially proved (analytic/dynamical core in Lean; classical Stokes' theorem or dimensional/ODE tables external): `prop:hopf`, `prop:K9` + §5, `thm:G4`. |
| **Automated Palomar / TauCeti Bot** | `26/26` traps (`L01`–`L26`) PASS | Live check: `tests/palomar_bot_lean/.lake/build/bin/morpheus-palomar-bot --package papers/horizon_synthesis/piece1_propulsion_hardware/formalization` (`fnv=0x1b653460fa758c20`). |
| **3-Kernel Sandboxed Comparator** | **LIVE PASS (`30/30` theorems)** | Verified **both** locally (`python3 -W error tests/palomar_audit.py --self-test --run-comparator --package papers/horizon_synthesis/piece1_propulsion_hardware/formalization` → `ACCEPTED 30/30 theorems inside bwrap --clearenv --unshare-net (lean + nanoda_bin + con-ron)`) and in GitHub Actions CI (`Mathlib4 & Palomar 3-Kernel (horizon-hs1)`). |
| **Three-Plane Correspondence Seam** | `xor=0x9d460e1367514351`, `fnv=0x47b7cea848629049` | `data/piece1_calibration.json` (`schema 1.2.0`, `MANIFEST.sha256` verified across Py `8/8`, Rust `9/9`, C++20 `7/7`). |

---

## 4. PRISMA 2020 (27-Item) ↔ Palomar Integration & Critical Back-and-Forth Protocol

This protocol establishes the reusable foundation for running **live Palomar Registry review rounds** and integrating their findings critically into the **PRISMA 2020 27-item checklist** (Page et al., 2021, *BMJ*, 372, n71) without blinding ourselves to inaccurate automated suggestions or weakening editorial rigor.

### 4.1 Mapping the 27 PRISMA 2020 Items to Palomar Checks

| PRISMA 2020 Items | Reporting Domain | Palomar / Morpheus Artifact & Gate | Concrete Check for `HS-I` |
| :--- | :--- | :--- | :--- |
| **Items 1–4** | Title, Abstract, Rationale, Objectives | `formalization.yaml` `project` + `Challenge.lean` docstring (`<= 1,000L`, `<= 100 KiB`) | `Challenge.lean` `944L / 53.1 KiB`; qualified scope (`4/7` proved, `3/7` partial) stated up front |
| **Items 5–7** | Eligibility criteria, Information sources, Search strategy | §1 PRISMA 2020 flow (`I27`) + `sources` in `formalization.yaml` + Mathlib4 `v4.36.0` pin | `37 -> 23 -> 22 -> 21` traced to `WP 030`/`WP 031` + `Iwai`/`Montgomery`/`Littlejohn–Reinsch`/`Mathlib4` |
| **Items 8–9** | Selection & Data collection process | **Blinded statement/proof separation:** `Challenge.lean` vs. `Solution.lean` via `comparator.json` | Imports Mathlib4/core only; zero custom `structure`/`inductive` encodings; `Solution.lean` cannot weaken `Challenge.lean` |
| **Item 10** | Data items (definitions & edge cases) | Elaborated type view (core notation, no author delaborators) + `NEG-W29` bridge table | Explicit non-vacuity (`Gate F8` `Meta.forallTelescope`), `0 < L <= L_sm, L_tan`, `|epsilon| <= 1/2`, `q in (0, 1)` |
| **Item 11** | Study risk of bias assessment | **3-Kernel replay + axiom whitelist + static scan (`L01`–`L26`)** | `Lean 4.36.0 + nanoda_bin + con-ron` inside `bwrap --clearenv --unshare-net`; `["propext", "Quot.sound", "Classical.choice"]` only |
| **Items 12–13** | Effect measures & Synthesis methods | Statement-to-theorem traceability (`FORMALIZATION_LEDGER.md`) + `I30` coverage split | Exact `4/7` `proved` vs. `3/7` `partial` split; classical Stokes' theorem & RK4/tether tables explicitly separated |
| **Items 14–15** | Reporting bias & Certainty assessment | **Three-tier certainty matrix** (*Mechanical* vs. *Claim-to-Type* vs. *Numerical*) + `NEGATIVES.md` | Mechanical certainty = 3-kernel proof; Claim-to-type = Palomar AI review + critical rebuttal; Numerical = Rust/C++20 `<cfenv>`/Py |
| **Items 16–19** | Study selection, characteristics, risk-of-bias & individual-study results | §2 Governing-Equation matrix (`G-01`–`G-07`) + `Audit.lean` (`30` `#print axioms`) | Every AMS statement mapped 1-to-1 to governing equation, numerical plane, and Lean module |
| **Items 20–22** | Synthesis results, reporting biases, certainty of evidence | Palomar Round Log (§4.3) + immutable `40`-hex `main` commit SHA + `PALOMAR-*` versioned URL | `I30` blocks citing any `PALOMAR-*` ID until merged; Hexagon Section `04` stays **empty** pre-acceptance |
| **Item 23** | Discussion — Limitations of evidence & review process | Honest Palomar scope boundary (`palomar-registry.org/about`) + `rem:G4_scope` (`NEG-E23`) | Discloses explicitly: Palomar is **not** human peer review, novelty certification, code-quality audit, or check of unformalized tables |
| **Items 24–27** | Registration, support, competing interests, availability | `formalization.yaml` (`v0.4`), `lake-manifest.json`, root `LICENSE` (MIT), AI disclosure | Public GitHub repo, `Gemini 4 Neon` disclosed in `automation.methods`, `Ergentics` sole maintainer, zero license bleed in `.tex` |

### 4.2 Four-Action Critical Triage Rubric (Avoiding Blind Acceptance)

Every Palomar AI-mediated editorial finding MUST be triaged independently against the mathematics, `Challenge.lean`'s elaborated Lean types, and `paper/piece1_propulsion_hardware.tex` before editing a single line:

1. **Accept & Fix (Real Mathematical or Type Gap):** Genuine missing hypothesis, weakened quantifier, edge-case gap, or missing classical derivation → strengthen the Lean theorem/statement directly, re-run 3-kernel `lake comparator` + `Gate F8`, and log the closure in `NEGATIVES.md` (examples: `NEG-E19`–`NEG-E22`).
2. **Scope & Disclose (Valid Limitation Outside Formal Scope):** Reviewer correctly notes a parametric modeling assumption or external classical theorem (e.g., `P_heat = f * P_circ` in `NEG-E23`, or arbitrary non-latitude Stokes' theorem on `S^2`) → keep `status: "partial"` honestly and state the boundary explicitly in `Challenge.lean`, `formalization.yaml`, and manuscript remark rather than over-claiming or hacking a vacuous proxy.
3. **Contest with Formal Evidence (Inaccurate or Misread Critique):** Reviewer misreads an elaborated Lean type, demands an unnecessary refactor (e.g., splitting a valid `<= 1,250L` file or removing a legitimate Mathlib hypothesis), or cites a wrong formula → **do not apply the bad edit**; reply in the Palomar review record with the exact elaborated declaration name, line range, and mathematical counter-check.
4. **Log & Re-verify (`NEGATIVES.md` + `I30` + `CI-14`):** Record every accepted, scoped, *and* contested finding with its exact scope boundary (`Rule 9`), keep `formalization.yaml` and `AUDIT_INTAKE.md` synchronized via `I30`, and only record a `PALOMAR-*` ID in `data/zenodo/paper_dois.json` and Hexagon Section `04 Formalization` **after** the Palomar database PR merges.

### 4.3 `HS-I` Palomar Review Round Log

| Round | Date | Trigger / Core Findings | Critical Triage Disposition | Status |
| :--- | :--- | :--- | :--- | :--- |
| **R1** | 2026-12-04 | `4` claim-to-type / horizontal-lift / plane-lock items (`NEG-E19`) | **Accepted & Fixed:** Explicit `C¹` horizontal lift via `intervalIntegral`, dynamical zero-spin wall, Grönwall plane-lock | Closed |
| **R2** | 2026-12-04 | `2` kinematic & Peano-Taylor remainder items (`NEG-E20`) | **Accepted & Fixed:** Local `HasDerivAt` link + literal `=o[nhds 0] t²` remainder + forced latitude circulation | Closed |
| **R3** | 2026-12-05 | `2` orbital-work bridge & gauge-literature items (`NEG-E21`) | **Accepted & Fixed:** Added `OrbitalWorkBridge.lean` (`P_circ`, `P_orb`, `K9`) + `Iwai`/`Montgomery`/`Littlejohn–Reinsch`/`Wisdom`/`Landis` positioning | Closed |
| **R4** | 2026-12-06 | Actual 3-body perturbed-orbit gain gap (`NEG-E22`) | **Accepted & Fixed:** Added `TrajectoryErrorBound.lean` + `PerturbedOrbitGain.lean` (`IsPicardLindelof`, bootstrap Grönwall, `L_sm`/`L_tan > 0`) | Closed |
| **R5** | 2026-12-06 | Endorsed Thm. 4.2; flagged `P_heat = f * P_circ` modeling assumption (`NEG-E23`) | **Scoped & Disclosed:** Added Remark 6.3 (`rem:G4_scope`) & kept `thm:G4` `partial` in `formalization.yaml` | Closed |
| **R6** | 2026-12-21 | **Live `submit.palomar-registry.org` submission attempt** on updated `main` `40`-hex SHA (`v1.7.8` metadata synced, `30/30` live 3-kernel `bwrap` PASS) | *Pending Palomar automated review output — triage via §4.2 rubric before deciding to register or revise* | **Ready to Submit** |

> **Upgrade Note for Future `HS-I` `v2` Edition:** `HS-I`'s published `v1.7.8` PDF predates `I27`–`I29` APA/PRISMA formatting. If `HS-I` is ever revised beyond `v1.7.8`, migrate `paper/references.bib` off `ergentics2026wp030`, switch to `natbib`/`apalike`, and add `2020–2026` peer-reviewed astrodynamics/gauge-geometry citations.

---

## 5. Primary Subject, Cross-List Subjects, & Cross-Links (`I39`)

- **Primary Subject:** `math.DS`
- **Cross-List Subjects:** `math.DG`, `math.MP`, `math.OC`, `math.SG` (`4/8`, disjoint from primary)
- **MSC 2020 Classifications:** `70F15`, `70E15`, `70G45`, `70K65`, `70Q05`, `68V15`
- **Section 04 Formalization (Allowlisted Hosts Only):** Empty on Hexagon form (`palomar_id: null`, staged for submission)
- **Cross-Links:**
  - Companion Papers: `piece2-smallbody-crtbp` ([`hexagon:2612.02569v1`](https://hexagonmath.org/2612.02569v1)), `piece3-nullcone-tuft-hagedorn` ([`hexagon:2612.04789v1`](https://hexagonmath.org/2612.04789v1)), `horizon-dynamics-meta-analysis` ([`hexagon:2612.04851`](https://hexagonmath.org/2612.04851))
  - Preprint & Zenodo DOI: [`hexagon:2612.00613v1`](https://hexagonmath.org/2612.00613v1), [`10.5281/zenodo.24955001`](https://doi.org/10.5281/zenodo.24955001)
  - Repository Workspace: [`https://github.com/Ergentics1/Morpheus/tree/main/papers/horizon_synthesis/piece1_propulsion_hardware`](https://github.com/Ergentics1/Morpheus/tree/main/papers/horizon_synthesis/piece1_propulsion_hardware)

