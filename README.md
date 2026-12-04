<div align="center">

# Morpheus

**Open-Sourced Multi-Plane Verified Research Program**
<br>
*by **Ergentics** (Open Sourced Living)*

[![Release](https://img.shields.io/github/v/release/Ergentics1/Morpheus?label=Release&color=1f6feb&style=flat)](https://github.com/Ergentics1/Morpheus/releases/latest)
[![Continuous Testing](https://github.com/Ergentics1/Morpheus/actions/workflows/continuous-testing.yml/badge.svg?branch=main)](https://github.com/Ergentics1/Morpheus/actions/workflows/continuous-testing.yml)
[![Security Hygiene](https://github.com/Ergentics1/Morpheus/actions/workflows/security.yml/badge.svg?branch=main)](https://github.com/Ergentics1/Morpheus/actions/workflows/security.yml)
<br>
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24727553.svg)](https://doi.org/10.5281/zenodo.24727553)
[![Lean 4.36.0](https://img.shields.io/badge/Lean%204.36.0-18%20projects%20%C2%B7%20Mathlib4%20%C2%B7%200%20sorryAx-238636?style=flat)](FORMALIZATION_LEDGER.md)
[![License](https://img.shields.io/badge/License-MIT%20%2F%20CC%20BY%204.0-8957e5?style=flat)](LICENSE)

<sub>[Portfolio](#research-portfolio) · [Paper #01](#paper-01-prime-cadences) · [Repository Layout](#repository-layout) · [Reproduce](#reproducing-audits-and-figures) · [Citation & DOIs](#citation--two-tier-zenodo-dois) · [Licensing & Governance](#licensing--governance)</sub>

</div>

---

Open-sourced research repository by **Ergentics** (*Open Sourced Living*), structured to host multiple open-source research papers under a uniform **ADPIE**, **Code-vs-Data**, and **multi-model verification** standard.

| Canonical Papers | Live CI Gates | Verification Planes | Lean 4.36.0 | Preserved Negatives | Data Manifests |
| :---: | :---: | :---: | :---: | :---: | :---: |
| **12** AMS `LaTeX` PDFs<br><sub>+ 6 WP intakes</sub> | **14/14** Integrity<br><sub>133/133 Python</sub> | **4 Independent**<br><sub>Py · Rust · C++20 · Lean</sub> | **18/18** Projects<br><sub>338 core + 192 Mathlib4 · `0 sorryAx`</sub> | **97** Logged<br><sub>`NEG-M / E / W`</sub> | **22/22** SHA-256<br><sub>CC BY 4.0</sub> |

---

## Research Portfolio

Browse the full multi-paper registry in [`papers/README.md`](papers/README.md) or jump directly to any manuscript, compiled PDF, or verification workspace below.

### Number Theory, Harmonic Analysis & Arithmetic Geometry

| # | Paper | Release & Preprints | Verification |
| :---: | :--- | :--- | :--- |
| **01** | **[Prime Cadences](prime_cadences_paper.md)**<br>*Ihara zeta, graphene, and voice-leading homology on the Tonnetz*<br><sub>[PDF](paper/prime-cadences.pdf) · [`paper/`](paper/) · [`arxiv/`](arxiv/)</sub> | **`v0.3.1`** *(35 pp)*<br>[`hexagon:2611.01373v1`](https://hexagonmath.org/2611.01373v1) | **3-way verified**<br><sub>`228+20` audits · Lean `33/33`<br>Swift++ · Rust</sub> |
| **PC-II** | **[Uniform Triadic Wreath Products, Nauru & Dual-Prime $D = 6$ Arithmeticity](papers/triadic_wreath_nauru/triadic_wreath_nauru.md)**<br>*Lewin $T/I$ vs. $\mathrm{UTT}$, Eisenstein–Nauru, $\mathrm{SU}(2)$ holonomy, $B_3/B_5$ & Hurwitz $B_2$*<br><sub>[PDF](papers/triadic_wreath_nauru/paper/triadic_wreath_nauru.pdf) · [Workspace](papers/triadic_wreath_nauru/) · [Mathlib4](papers/triadic_wreath_nauru/formalization/) · [Ledger](FORMALIZATION_LEDGER.md)</sub> | **`v1.6.0`** *(22 pp)*<br>[`hexagon:2612.00371`](https://hexagonmath.org/2612.00371)<br>[`10.5281/zenodo.24835234`](https://doi.org/10.5281/zenodo.24835234)<br>[`PALOMAR-2026-12-04-000029`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000029&version=1) | **4-plane + Mathlib4 CI**<br><sub>Py `15/15` · Rs `12/12`<br>Lean `38` + Mathlib4 `73`</sub> |
| **PC-III** | **[3-Adic Dicyclic Companion, Level $3\mathfrak{P}_5$/$(3)$ Nauru & Real-Quadratic Atlas](papers/triadic_3adic_frontier/triadic_3adic_frontier.md)**<br>*Twin duality, $\mathbb{Q}(\sqrt{7})$ level-$(3)$, metric gonality, $3$-adic $\mathrm{Dic}_6$, `FENV` audit*<br><sub>[PDF](papers/triadic_3adic_frontier/paper/triadic_3adic_frontier.pdf) · [Workspace](papers/triadic_3adic_frontier/)</sub> | **`v0.8.0`** *(22 pp)*<br><sub>`v0.9.0` SWE-hardened</sub> | **4-plane live CI**<br><sub>Py `10/10` · Rs `9/9`<br>C++ `8/8` · Lean `20/20`</sub> |
| **PC-IV** | **[Closing All Four Open Arithmetic Frontiers](papers/arithmetic_frontiers_closure/arithmetic_frontiers_closure.md)**<br>*Cubic Lamé (`0/8`), $\mathbb{Q}(\sqrt{33})$ level-$(4)$ (`8/128`), 9-curve genus-25 Brandt, deg-8 closure*<br><sub>[PDF](papers/arithmetic_frontiers_closure/paper/arithmetic_frontiers_closure.pdf) · [Workspace](papers/arithmetic_frontiers_closure/)</sub> | **`v0.9.0`** *(15 pp)* | **4-plane live CI**<br><sub>Py `7/7` · Rs `6/6`<br>C++ `6/6` · Lean `18/18`</sub> |
| **PC-V** | **[Complete Real-Quadratic $3$-Adic $\mathrm{Dic}_6$ Atlas, $X_0^{21}(16)$ & Deg-8 Squeeze](papers/realquad_x02116_deg8/realquad_x02116_deg8.md)**<br>*$8+1$ atlas (`8/144`), $W \cong L(Q_3)\times K_2$, pure-kernel SNF, `52`-field sieve (`512` pairs)*<br><sub>[PDF](papers/realquad_x02116_deg8/paper/realquad_x02116_deg8.pdf) · [Workspace](papers/realquad_x02116_deg8/)</sub> | **`v1.0.0`** *(19 pp)* | **4-plane live CI**<br><sub>Py `8/8` · Rs `6/6`<br>C++ `6/6` · Lean `22/22`</sub> |
| **PC-VI** | **[Resolution of the Triadic 3-Adic Open Frontiers](papers/triadic_open_frontiers/triadic_open_frontiers.md)**<br>*All-degree $\mathrm{Dic}_6$ rigidity (`14` moduli), `52/52` imprimitive & solvable primitive (`45/50`)*<br><sub>[PDF](papers/triadic_open_frontiers/paper/triadic_open_frontiers.pdf) · [Workspace](papers/triadic_open_frontiers/)</sub> | **`v1.2.0`** *(13 pp)* | **4-plane live CI**<br><sub>Py `8+8` · Rs `6+6`<br>C++ `6+6` · Lean `44/44`</sub> |
| **PC-VII** | **[Even-Primitive Octic Closure, Zero-Tail Bochner Compression & Portfolio Synthesis](papers/even_primitive_octic_closure/even_primitive_octic_closure.md)**<br>*$\mathrm{AGL}_3(2)$ `72/85`, $A_8$ `36/85`, Zero-GRH floor `883,130,516` (`97.22%`), `47/50` groups*<br><sub>[PDF](papers/even_primitive_octic_closure/paper/even_primitive_octic_closure.pdf) · [Workspace](papers/even_primitive_octic_closure/) · [Card](papers/even_primitive_octic_closure/README.md)</sub> | **`v1.3.0`** *(14 pp)* | **4-plane live CI**<br><sub>Py `9/9` · Rs `8/8`<br>C++ `7/7` · Lean `25/25`</sub> |
| **14** | **[The Euler–Mascheroni Frontier](papers/euler_mascheroni_frontier/euler_mascheroni_frontier.md)**<br>*`5,020`d Bessel, Thm EM2b, outward CF ($> 10^{2,507}$), `120` CA ($> 10^{220}$), $\Pi_1^0/\Pi_2^0$, `G4N-1`–`4`*<br><sub>[PDF](papers/euler_mascheroni_frontier/paper/euler_mascheroni_frontier.pdf) · [Workspace](papers/euler_mascheroni_frontier/) · [Card](papers/euler_mascheroni_frontier/README.md)</sub> | **`v1.4.0`** *(14 pp)*<br>[`hexagon:2612.00134v2`](https://hexagonmath.org/2612.00134v2)<br>[`10.5281/zenodo.24729152`](https://doi.org/10.5281/zenodo.24729152) | **4-plane live CI**<br><sub>Py `6/6` · Rs `5/5`<br>C++ `5/5` · Lean `40/40`</sub> |
| **PC-VIII** | **[Complete `50/50` Unconditional Zero-GRH Degree-8 Nauru Free-Core Closure](papers/complete_deg8_nauru_closure/complete_deg8_nauru_closure.md)**<br>*Dual-track $E_6$ deg-7 (`73` slices) & $E_7$ deg-8 (`62` slices), Bareiss PSD, Round-2 (`0/13`, `0/9`), **`50/50 = 100.0%`***<br><sub>[PDF](papers/complete_deg8_nauru_closure/paper/complete_deg8_nauru_closure.pdf) · [Workspace](papers/complete_deg8_nauru_closure/) · [Mathlib4](formalization/) · [Ledger](FORMALIZATION_LEDGER.md)</sub> | **`v1.5.1`** *(14 pp)*<br>[`hexagon:2612.00249v1`](https://hexagonmath.org/2612.00249v1)<br>[`10.5281/zenodo.24761753`](https://doi.org/10.5281/zenodo.24761753)<br>[`PALOMAR-2026-12-03-000102`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000102&version=1) | **4-plane + Mathlib4 CI**<br><sub>Py `6/6` · Rs `6/6` · C++ `6/6`<br>Lean `40` + Mathlib4 `120`</sub> |

### Orbital Mechanics, Astrodynamics & Quantum Gravity (Horizon Synthesis)

Reconciled meta-analysis and synthesized canonical working monographs consolidating `WP 030`–`WP 035` in place ([`papers/horizon_synthesis/`](papers/horizon_synthesis/) · [Index](papers/horizon_synthesis/README.md)). Resolves `NEG-W1`–`NEG-W30` with `3` AMS `LaTeX` PDFs (`0` warnings/hboxes), `3` standalone-verified neutral `0/0` arXiv bundles, `3` GFM mirrors, `9` vector PDF figures, and `3` open zero-dep simulators (`18/18` D/R/P gates PASS).

| # | Piece | Release | Verification |
| :---: | :--- | :--- | :--- |
| **HS-I** | **[Piece I: Shape-Controlled Gravitational Propulsion & Hardware](papers/horizon_synthesis/piece1_propulsion_hardware/piece1_propulsion_hardware.md)**<br>*Iso-inertial Hopf holonomy, 3D $J_2$ symmetry breaking & mechanical-hub sizing* (`WP 030` + `WP 031`)<br><sub>[PDF](papers/horizon_synthesis/piece1_propulsion_hardware/paper/piece1_propulsion_hardware.pdf) · [Workspace](papers/horizon_synthesis/piece1_propulsion_hardware/)</sub> | **`v0.4.0`**<br><sub>AMS `LaTeX` · `0` warn</sub> | **Open zero-dep sim**<br><sub>`7/7` D/R/P · `3` vector figs</sub> |
| **HS-II** | **[Piece II: Small-Body Triaxial Proximity & 3D CRTBP Manifolds](papers/horizon_synthesis/piece2_smallbody_crtbp/piece2_smallbody_crtbp.md)**<br>*Extended-body CRTBP Halo/Lissajous manifolds, Floquet control & Bennu TAG* (`WP 032` + `WP 033`)<br><sub>[PDF](papers/horizon_synthesis/piece2_smallbody_crtbp/paper/piece2_smallbody_crtbp.pdf) · [Workspace](papers/horizon_synthesis/piece2_smallbody_crtbp/)</sub> | **`v0.4.0`**<br><sub>AMS `LaTeX` · `0` warn</sub> | **Open zero-dep sim**<br><sub>`6/6` D/R/P · `3` vector figs</sub> |
| **HS-III** | **[Piece III: Null-Cone Quantum Gravity, TUFT & Hagedorn Repair](papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/piece3_nullcone_tuft_hagedorn.md)**<br>*Algebraic null-cone precision audit, spectral-zeta TUFT & Hagedorn nuclearity* (`WP 034` + `WP 035`)<br><sub>[PDF](papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/paper/piece3_nullcone_tuft_hagedorn.pdf) · [Workspace](papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/)</sub> | **`v0.4.0`**<br><sub>AMS `LaTeX` · `0` warn</sub> | **Open zero-dep sim**<br><sub>`5/5` D/P · `3` vector figs</sub> |

<details>
<summary><strong>Archived Horizon Working Papers (02–07 · WP 030–WP 035, Round 1 Reconciled)</strong></summary>

| # | Working Paper | Round-1 Verification (`[G4N]` + `[GB]`) |
| :---: | :--- | :--- |
| **02** | **[Working Paper 030 (Horizon Monograph I)](papers/wp030_shape_propulsion/README.md)**<br>*Shape-Controlled Gravitational Propulsion Resolved*<br><sub>[Workspace](papers/wp030_shape_propulsion/) · [`paper/`](papers/wp030_shape_propulsion/paper/)</sub> | Frozen `[E]` archive + annotated `paper/` · `[G4N]` 3-plane (`Python 9/9`, `Lean 4 15/15` integer/rational cores, `Rust 7/7`, Thm G1) & `[GB]` Round 1 (`NEG-W25`–`W27`, NTRS retracted) |
| **03** | **[Working Paper 032 (Horizon Monograph IC)](papers/wp032_bennu_3body/README.md)**<br>*Bennu Triaxial Proximity, 3D FEM/FDIR & Extended-Body 3-Body Problem*<br><sub>[Workspace](papers/wp032_bennu_3body/) · [`paper/`](papers/wp032_bennu_3body/paper/)</sub> | Frozen `[E]` archive + annotated `paper/` · `[G4N]` 3-plane (`Python 6/6`, `Lean 4 9/9` integer/rational cores, `Rust 5/5`, Thm G2) & `[GB]` Round 1 (`5/5` catches confirmed) |
| **04** | **[Working Paper 033 (Horizon Monograph ID)](papers/wp033_halo_tag_guidance/README.md)**<br>*3D CRTBP Halo/Lissajous Manifolds, Floquet Control & Bennu TAG Guidance*<br><sub>[Workspace](papers/wp033_halo_tag_guidance/) · [`paper/`](papers/wp033_halo_tag_guidance/paper/)</sub> | Frozen `[E]` archive + annotated `paper/` · `[G4N]` 3-plane (`Python 4/4`, `Lean 4 7/7` integer/rational cores, `Rust 4/4`, Thm G3) & `[GB]` Round 1 (independent 42-ODE halo & $W^u$ impact confirmed) |
| **05** | **[Working Paper 031 (Horizon Monograph IB)](papers/wp031_3d_j2_hil/README.md)**<br>*3D Non-Planar $J_2$ Breaking, Collinear-Bridge $\mathrm{SO}(3)$, Safe-Perigee `K9` & HIL Sizing*<br><sub>[Workspace](papers/wp031_3d_j2_hil/) · [`paper/`](papers/wp031_3d_j2_hil/paper/)</sub> | Frozen `[E]` archive + annotated `paper/` · `[G4N]` 3-plane (`Python 5/5`, `Lean 4 9/9` integer/rational cores, `Rust 5/5`, Thm G4) & `[GB]` Round 1 (`NEG-W27`, NTRS retracted) |
| **06** | **[Working Paper 034 (Horizon Monograph IE)](papers/wp034_null_cone_gravity/README.md)**<br>*Independent Precision Audit of Algebraic Null-Cone Quantum Gravity (`arXiv:2611.34924v1`)*<br><sub>[Workspace](papers/wp034_null_cone_gravity/) · [`paper/`](papers/wp034_null_cone_gravity/paper/)</sub> | Frozen `[E]` archive + annotated `paper/` · `[G4N]` 3-plane (`Python 5/5`, `Lean 4 9/9` integer/rational cores, `Rust 5/5`, Thm G5) & `[GB]` Round 1 (`NEG-W28`, `NEG-W30`) |
| **07** | **[Working Paper 035 (Horizon Monograph IF — Series Finale)](papers/wp035_tuft_hagedorn_repair/README.md)**<br>*Audit of Nielsen (2026) TUFT & Hagedorn Nuclearity Repair of Null-Cone Gravity*<br><sub>[Workspace](papers/wp035_tuft_hagedorn_repair/) · [`paper/`](papers/wp035_tuft_hagedorn_repair/paper/) · [Reconciliation](reconciliation/horizon_round1/)</sub> | Frozen `[E]` archive + annotated `paper/` · `[G4N]` 3-plane (`Python 5/5`, `Lean 4 9/9` integer/rational cores, `Rust 5/5`, Thm G6) & `[GB]` Round 1 ([`horizon_round1/`](reconciliation/horizon_round1/)) |

</details>

<details>
<summary><strong>Full Per-Paper Technical Highlights & Audit Specifications (Papers #01–#15)</strong></summary>

- **Paper #01 — *Prime Cadences* (`v0.3.1` · [`hexagon:2611.01373v1`](https://hexagonmath.org/2611.01373v1)):** Immutable GitHub Release · 3-way verified (35 pp PDF, 56 refs, `228/228` + `20/20` audits, `33/33` Lean 4 theorems, Swift++ `0.000e+00` delta, Rust zero-PARI Manin $T_2$).
- **Paper #08 (`PC-II`) — *Uniform Triadic Wreath Products, the Nauru Graph, and Dual-Prime $D = 6$ Arithmeticity* (`v1.6.0` · [`hexagon:2612.00371`](https://hexagonmath.org/2612.00371) · [`10.5281/zenodo.24835234`](https://doi.org/10.5281/zenodo.24835234) · [`PALOMAR-2026-12-04-000029`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000029&version=1), Mathlib4/Palomar & `POLICY.md §5.7`):** Lewin $T/I$ & $PLR$ vs. $\mathrm{UTT}$, Eisenstein–Nauru $\{6,3\}_{(2,2)}$, $\mathrm{SU}(2)$ Wilson holonomy, all-primes $B_3/B_5$ & $3$-adic Hurwitz $B_2$ resolution of $\mathrm{Dic}_6$. 22 pp AMS `LaTeX` PDF (`0` warnings/hboxes, `10` keywords incl. `Mathlib4`, graduated out of legacy editorial waivers), 8-member neutral `0/0` arXiv bundle, deterministic zero-`.bbl` Hexagon `.zip`, 5 vector PDF figures, GFM mirror, & 4-plane + Mathlib4 verification: pure Python (`15/15` D/R/P/Seam gates + `--check-only` CI), zero-Mathlib Lean 4.36.0 (`38/38` incl. unimodular `23×23` SNF & `NEG-M24` corridor, `0 sorryAx`), zero-crate Rust (`12/12` tests, `11/11` suites), **plus** isolated Mathlib4 `v4.36.0` + 3-kernel Palomar companion registered on the **Palomar Registry** ([`PALOMAR-2026-12-04-000029`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000029&version=1), `version=1`, commit `09ddfe3`; [`papers/triadic_wreath_nauru/formalization/`](papers/triadic_wreath_nauru/formalization/), `73` `#print axioms`-audited theorems across `6` modules covering `15/15` statements + `48`-theorem Mathlib4-only `Challenge`/`Solution` verified across `Lean 4.36.0 + nanoda_bin + con-ron`, `0 sorryAx`, [`FORMALIZATION_LEDGER.md`](FORMALIZATION_LEDGER.md)); logs `NEG-M15`–`NEG-M24`, `NEG-E16`–`NEG-E17`.
- **Paper #09 (`PC-III`) — *The 3-Adic Dicyclic Companion, Exact Level $3\mathfrak{P}_5$ and Level $(3)$ Congruence on Nauru, and the Real-Quadratic Lamé Shimura Curve Atlas* (`v0.8.0`, `v0.9.0` SWE-sweep hardened):** Twin duality $\tau((bt)a)=3-x$, $\mathbb{Q}(\sqrt{7})$ level $(3)$ congruence, metric gonality $\operatorname{sn}=\operatorname{gon}_{\mathrm{eq}} \in \{6, 8\}$, rational $3$-adic $\mathrm{Dic}_6$ Fricke–Vogt surface (`0/80`), & hardware-`FENV` Poitou–Odlyzko audit. 22 pp AMS `LaTeX` PDF (`0` warnings/hboxes), 7-member neutral `0/0` arXiv bundle, 4 vector PDF figures, GFM mirror, & **4-plane live CI verification**: pure Python (`10/10` D/R/P/Seam gates `F1`–`F8`, `R1`, `P1` + `--check-only`), zero-crate Rust (`9/9` tests + `9/9` suites), dual-compiler `g++`/`clang++` zero-heap hardware-`FENV` C++20 (`8/8` gates, bit-exact `SplitMix64` parity), live kernel-compiled zero-Mathlib Lean 4.36.0 (`20/20` theorems, `0 sorryAx`); logs `NEG-M25`–`NEG-M27`.
- **Paper #10 (`PC-IV`) — *Closing All Four Open Arithmetic Frontiers* (`v0.9.0`):** Cubic Lamé non-congruence (`0/8`), level $(4)$ full congruence on $\mathbb{Q}(\sqrt{33})$ (`8/128`) & $\mathbb{Q}(\sqrt{13})$ Riehm $C_5$ closure, complete 9-curve genus-25 Brandt spectra (`0/9`), & degree-8 explicit-formula closure. 15 pp AMS `LaTeX` PDF (`0` warnings/hboxes), 7-member neutral `0/0` arXiv bundle, 4 vector PDF figures, GFM mirror, & **4-plane live CI verification**: pure Python (`7/7` D/R/P/Seam gates `A1`–`A5`, `R1`, `P1` + `--check-only`), zero-crate Rust (`6/6` tests + `6/6` suites), dual-compiler `g++`/`clang++` zero-heap hardware-`FENV` C++20 (`6/6` gates, bit-exact `SplitMix64` parity), live kernel-compiled zero-Mathlib Lean 4.36.0 (`18/18` theorems, `0 sorryAx`); logs `NEG-M28`–`NEG-M30`.
- **Paper #11 (`PC-V`) — *Complete Real-Quadratic $3$-Adic $\mathrm{Dic}_6$ Atlas, Ultra-Ramanujan $X_0^{21}(16)$ Anatomy, and Degree-$8$ Fejér–Riesz Squeeze* (`v1.0.0`):** Complete $8+1$ real-quadratic atlas (`8/144`) & all-level $\mathbb{Q}(\sqrt{33})$ metabelian / $2$-rank closure, $W \cong L(Q_3)\times K_2$ coherent phase resonance ($m=10,20,30$), pure-kernel SNF $K(W)$, metric gonality `8`, & Fejér–Riesz $f_0\dots f_5$ + `52`-field subfield sieve (`512` pairs). 19 pp AMS `LaTeX` PDF (`0` warnings/hboxes), 7-member neutral `0/0` arXiv bundle, 4 vector PDF figures, GFM mirror (`0` `CI-12` aliases), & **4-plane live CI verification**: pure Python (`8/8` D/R/P/Seam gates `A1`–`A6`, `R1`, `P1` + `--check-only`), zero-crate Rust (`6/6` tests + `6/6` suites incl. `2,035,800` deg-8 Dhar in `2.51s`), dual-compiler `g++`/`clang++` zero-heap hardware-`FENV` C++20 (`6/6` gates, bit-exact `SplitMix64` parity), live kernel-compiled zero-Mathlib Lean 4.36.0 (`22/22` theorems incl. pure-kernel `23×23` `SnfW.lean`, `0 sorryAx`); logs `NEG-M31`–`NEG-M33`.
- **Paper #12 (`PC-VI`) — *Resolution of the Triadic 3-Adic Open Frontiers* (`v1.2.0`):** All-degree $\mathrm{Dic}_6$ rigidity (`14` moduli globally), Fejér–Riesz $f_0\dots f_8$, total zero-quartic & complete `52/52` imprimitive closure (`515 → 231 → 140 → 0`), & solvable primitive (`8T25`, `8T36` $\implies 45/50$ groups) elimination. 13 pp AMS `LaTeX` PDF (`0` warnings/hboxes, sole author + MSC 2020 + repo URL), 7-member neutral `0/0` arXiv bundle, 4 vector PDF figures, GFM mirror (`0` `CI-12` aliases), & **4-plane live CI verification**: pure Python (`8/8 + 8/8`), zero-crate Rust (`6/6 + 6/6`), dual-compiler `g++`/`clang++` zero-heap hardware-`FENV` C++20 (`6/6 + 6/6`), live kernel-compiled zero-Mathlib Lean 4.36.0 (`24 + 20 = 44` theorems, `0 sorryAx`); logs `NEG-M34`–`NEG-M39`.
- **Paper #13 (`PC-VII`) — *Even-Primitive Octic Closure, Fejér-Modulated Zero-Tail Bochner Compression, and a Thirteen-Paper Portfolio Synthesis* (`v1.3.0`):** `85`-square local `2-/3-adic` laws & Pass #10 audit, `AGL_3(2)` `72/85` waterfall (`13` surv., `NEG-M44`), optimal tail-guard calculus ($\beta^* = 1/\ln Q$, `10.28×`), record Zero-GRH floors (`883,130,516` Global / `97.22%` collapse), NEW 36th $A_8$ closure (`m = 29,735 -> 36/85`), & 13-paper ADPIE synthesis. 14 pp AMS `LaTeX` PDF (`0` warnings/hboxes, sole author `Ergentics`, `5` MSC 2020 codes, woven explainers), 7-member neutral `0/0` arXiv bundle, deterministic Hexagon `.zip`, 4 vector TikZ PDF figures, GFM mirror (`0` `CI-12` aliases), & **4-plane live CI verification**: pure Python (`9/9`), zero-crate Rust (`8/8` tests + `7/7` suites, `20/20` SWE-sweep), dual-compiler `g++`/`clang++` zero-heap hardware-`FENV` C++20 (`7/7` gates, `58/58` certs to `400k`), live kernel-compiled zero-Mathlib Lean 4.36.0 (`25/25` theorems incl. $\forall\mathbb{Z}^4$, `0 sorryAx`); `47/50` deg-8 groups closed; logs `NEG-M40`–`NEG-M44`, `NEG-E12`.
- **Paper #14 — *The Euler–Mascheroni Frontier: Certified 5,000-Digit Arithmetic, Sondow's Prime-Log Obstruction, the Epistemology of Open Problems, and Proposed Irrationality Frameworks* (`v1.4.0` · [`hexagon:2612.00134v2`](https://hexagonmath.org/2612.00134v2) · [`10.5281/zenodo.24729152`](https://doi.org/10.5281/zenodo.24729152)):** Algorithmic-diversity `5,020`d Bessel B1, universal Sondow Theorem EM2b (prime-log rank $\ge \pi(2n)-\pi(n)$), `150`-step Aptekarev/Gompertz, outward CF ($q > 10^{2,507}$–$10^{2,509}$ across `5` constants), `120` CA champions ($N_{120} > 10^{220}$), `50`d Stieltjes $\gamma_0\dots\gamma_6$, $10^7$ Robin–Lagarias / $10^8$ Mertens, open-problem epistemology ($\Pi_1^0$ vs. $\Pi_2^0$), & `[G4N]` frameworks `G4N-1`–`G4N-4`. 14 pp AMS `LaTeX` PDF (`0` warnings/hboxes, sole author `Ergentics`, `5` MSC 2020 codes, `27/27` refs), 7-member neutral `0/0` arXiv bundle, deterministic Hexagon `.zip`, 4 vector TikZ PDF figures, GFM mirror (`0` `CI-12` aliases), & **4-plane live CI verification**: pure Python (`6/6` gates + `12/12` `R1` + `RCT-18/19`), zero-crate `#![forbid(unsafe_code)]` Rust (`5/5` tests + `5/5` suites incl. $10^7$ Robin & $10^8$ Mertens), dual-compiler `g++`/`clang++` zero-heap hardware-`FENV` C++20 (`5/5` gates, static BSS `BigU`, bit-exact `SplitMix64` parity), live kernel-compiled zero-Mathlib Lean 4.36.0 (`40/40` theorems incl. universal `t01`/`t02`/`t32`/`t33`, `0 sorryAx`); logs `NEG-M45`–`NEG-M50`.
- **Paper #15 (`PC-VIII`) — *Complete `50/50` Unconditional Zero-GRH Closure of Totally Real Degree-8 Nauru Free-Core Fields via Dual-Track $E_6$/$E_7$ Hunter–Minkowski Geometry of Numbers, Exact Hermite–Sylvester–Bareiss Certification, and Zassenhaus Round-2* (`v1.5.1` · [`hexagon:2612.00249v1`](https://hexagonmath.org/2612.00249v1) · [`10.5281/zenodo.24761753`](https://doi.org/10.5281/zenodo.24761753) · [`PALOMAR-2026-12-03-000102`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000102&version=1)):** Unites and independently re-verifies from zero shared caches Track A (deg-7 $E_6$, `73` slices, `72.22M` $p=2$-inert leaves, `22` half-space squares, `0` hits + `f_29737 -> A_7` refutation $\implies \mathrm{AGL}_3(2)$ closed, `48/50`) and Track B (direct deg-8 $E_7$, `62` slices, `45×` contraction, `12.31M` leaves, `225,035` TR, `4` `SQ115` $\implies 0/49$ $A_8$, zero-`libm` Euler vs. `883,114,509`, Cohen Alg. 6.1.8 Round-2 on all `13/13` Track-2 $d_F \ge 14.17\text{B}$ + `9/9` Track-1 $d_F \ge 56.55\text{B}$ + positive control $2\cdot\mathbb{Q}(\zeta_{17})^+$ $k = 2^{28}$ $\implies$ **`50/50 = 100.0%` CLOSED**). 14 pp AMS `LaTeX` PDF (`0` warnings/hboxes, sole author `Ergentics`, `5` MSC 2020 codes, `10` keywords incl. `Mathlib4`, `32/32` refs), 7-member neutral `0/0` arXiv bundle, deterministic zero-`.bbl` Hexagon `.zip`, 4 vector TikZ PDF figures, GFM mirror (`0` `CI-12` aliases), & **4-plane + Mathlib4 live CI verification**: pure Python (`6/6` gates + `12/12` `R1` + `512`-trial `RCT-20`), zero-crate `#![forbid(unsafe_code)]` Rust (`6/6` tests + `6/6` suites), dual-compiler `g++`/`clang++` zero-heap hardware-`FENV` C++20 (`C1`–`C6` + `--full-scan`, `0`-byte `diff -u`, `0` heap allocs, bit-exact `SplitMix64` parity `xor=0x7ab693534b346761`, `fnv=0x216cd4e20628575a`), live kernel-compiled zero-Mathlib Lean 4.36.0 (`40/40` theorems incl. universal $\forall\mathbb{Z}^7/\mathbb{Z}^8$, `0 sorryAx`, `0 Lean.ofReduceBool`), **plus** isolated Mathlib4 `v4.36.0` formalization registered on the **Palomar Registry** ([`PALOMAR-2026-12-03-000102`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000102&version=1), `version=1`, commit `b027c25`) (`120` mapped Paper #15 theorems across [`HermiteSylvester.lean`](formalization/MorpheusMathlib/HermiteSylvester.lean), [`HunterMinkowski.lean`](formalization/MorpheusMathlib/HunterMinkowski.lean), [`DedekindGalois.lean`](formalization/MorpheusMathlib/DedekindGalois.lean), [`DedekindCriterion.lean`](formalization/MorpheusMathlib/DedekindCriterion.lean), [`GradedCharpoly.lean`](formalization/MorpheusMathlib/GradedCharpoly.lean), [`GroupOrders.lean`](formalization/MorpheusMathlib/GroupOrders.lean), [`Paper15HermiteCerts.lean`](formalization/MorpheusMathlib/Paper15HermiteCerts.lean), & [`Paper15PC8.lean`](formalization/MorpheusMathlib/Paper15PC8.lean) — proving all five `Tier F1` pillars: Sylvester's Criterion & Hermite's 1856 Real-Root Theorem, Minkowski's Ball Theorem & Hunter's 1957 Theorem on `NumberField`/`IsTotallyReal`, Dedekind–Frobenius Mod-$p$ Galois Divisibility (1880) + Rabin Irreducibility + exact non-embeddability of `Gal(f_29737/ℚ)` into `GL_3(𝔽_2)`/`AGL_3(2)` + universal even-octic imprimitivity, Cramer's Discriminant–Index Theorem + bidirectional Dedekind 1878 `p`-Maximality Criterion + Stickelberger's Theorem (1897) + manifest-witness `NumberField.discr` certs for `Pohst7`, `ℚ(ζ_17)^+`, `f_29737`, Track-2 Hit #09, and Track-2 Hit #10, and Proposition 3.2 zero-index-assumption graded characteristic polynomial factorization + inert irreducibility + norm-valuation barrier, plus canonical `|GL_3(𝔽_2)| = 168` & `|AGL_3(2)| = 1,344` and all `33/33` Paper #15 polynomial `Splits ∧ Separable` certs; `8/8` statements mapped in [`FORMALIZATION_LEDGER.md`](FORMALIZATION_LEDGER.md), live `Lean.collectAxioms` `160/160`, official Palomar 3-kernel `lake comparator` `81/81`); logs `NEG-M51`–`NEG-M52` & `NEG-E14`–`NEG-E15` (`97` total negatives).

</details>

---

## Paper #01: *Prime Cadences*

**[Prime cadences: Ihara zeta, graphene, and voice-leading homology on the Tonnetz](prime_cadences_paper.md)** *(Published on Hexagon Math: [`hexagon:2611.01373v1`](https://hexagonmath.org/2611.01373v1), November 2026)*

Studies the 3-regular neo-Riemannian triad graph $X$ and its Ihara zeta primes (*prime cadences*), linking the Tonnetz to the honeycomb/graphene tight-binding spectrum, Weil polynomials over $\mathbb{F}_2$, the tune theorem and its generalisation, voice-leading homology, a genus-13 2-adic Mumford curve, minimal genus-5 binary curves, and 2-adic arithmetic obstructions.

- **Hexagon Math (Published Preprint):** [`https://hexagonmath.org/2611.01373v1`](https://hexagonmath.org/2611.01373v1)
- **Read on GitHub:** [`prime_cadences_paper.md`](prime_cadences_paper.md) · **Compiled PDF:** [`paper/prime-cadences.pdf`](paper/prime-cadences.pdf)
- **Source & Bundle:** [`paper/prime-cadences.tex`](paper/prime-cadences.tex), [`paper/references.bib`](paper/references.bib), [`arxiv/prime-cadences-arxiv.tar.gz`](arxiv/prime-cadences-arxiv.tar.gz)

> [!NOTE]
> **`v0.3.1` released (`2026-11-25`) · live on Hexagon Math ([`hexagon:2611.01373v1`](https://hexagonmath.org/2611.01373v1))**
> - **Canonical manuscript:** Round-2 referee-hardened [`paper/prime-cadences.tex`](paper/prime-cadences.tex) (35 pp PDF, 56 references incl. Poitou 1976/77, immutable release assets `prime-cadences.pdf`, `prime-cadences-arxiv.tar.gz`, and `SHA256SUMS.txt`).
> - **`[GB]` baseline & `[G4N]` ADPIE Cycles 1–5:** Grok Bot (`code/`, `228/228` + `code/xcheck/round2/` `20/20`); Gemini 4 Neon (`lean/` 33/33 theorems, `swiftpp/` `0.000e+00` delta, `rust/` zero-PARI Manin $T_2$, `ergentics/`, **Theorem 7.21 / Theorem D** $n \le 14 \to n \le 8$, erratum `NEG-E10` $18 \to 19$ pairs).
> - **`[E]` clean-room monograph:** Standalone Research Monograph I ([`cleanroom/prime_cadences_resolution/paper.typ`](cleanroom/prime_cadences_resolution/paper.typ), archived verbatim: 3-way 8/8 Brandt confirmation, wild involution $\sigma(z)=3/z$, combinatorially sharp $M(\mathcal{O}) \ge 36$, and **Proposition 7.18** unramified cyclotomic obstruction + non-arithmetic $\Gamma_5 \subset PGL_2(\mathbb{Q}_4)$ with $\tau(s_4 s_5) = 49/4 > 4$). See [`CONTRIBUTIONS.md`](CONTRIBUTIONS.md) and [`reconciliation/`](reconciliation/README.md).

---

## Repository Layout

### Research & Manuscripts

| Path | Description |
| :--- | :--- |
| [`papers/`](papers/README.md) | Multi-paper research registry, frozen/annotated Horizon workspaces (`wp030`–`wp035`), maintained 3-piece Horizon Synthesis ([`horizon_synthesis/`](papers/horizon_synthesis/README.md)), Papers `PC-II`–`PC-VIII` ([`triadic_wreath_nauru/`](papers/triadic_wreath_nauru/README.md) through [`complete_deg8_nauru_closure/`](papers/complete_deg8_nauru_closure/README.md)), and Paper #14 ([`euler_mascheroni_frontier/`](papers/euler_mascheroni_frontier/README.md)) |
| [`paper/`](paper/) | Paper #01 (*Prime Cadences*) canonical LaTeX source (`prime-cadences.tex`), `.bbl`, compiled PDF (`v0.3.1`, 35 pp, 0 LaTeX warnings), `references.bib` (56 refs), and 8 vector PDF figures |
| [`prime_cadences_paper.md`](prime_cadences_paper.md) | GitHub Flavored Markdown mirror reconciled 1-to-1 with `paper/prime-cadences.tex` (`v0.3.1`, 56 refs) |
| [`figures/`](figures/README.md) | PNG figures 1–5 for `prime_cadences_paper.md` |
| [`arxiv/`](arxiv/) | Ready-to-upload arXiv source tarball (`prime-cadences-arxiv.tar.gz`, neutral `0/0` headers) |
| [`NOVELTY_GEMINI4_NEON.md`](NOVELTY_GEMINI4_NEON.md) | Audit-forward original mathematical novelties (ADPIE Cycles 4–5): Open Problem (3) resolution (Theorems A, B, Cor B.1, `NEG-M11`), 6th-order 2D cumulant/Edgeworth theory (Theorem C, `C-2'`/`C-2''`), & **Theorem D** (`Thm 7.21`: three-pincer Hilbert class field obstruction $n \le 8$ & sextic $u \in \{16, 32\}$ collapse) |
| [`cleanroom/`](cleanroom/README.md) | Standalone clean-room Research Monograph I ([`prime_cadences_resolution/paper.typ`](cleanroom/prime_cadences_resolution/paper.typ) & [`CONTRIBUTIONS_PATCH.md`](cleanroom/prime_cadences_resolution/CONTRIBUTIONS_PATCH.md)), archived verbatim on its own terms (`paper/prime-cadences.tex` is the single canonical reconciled manuscript) |
| [`reconciliation/`](reconciliation/README.md) | Multi-track reconciliation dossiers, portfolio synthesis, & frontier closures: *Prime Cadences* ([`GEMINI4_NEON_RECONCILIATION.md`](reconciliation/GEMINI4_NEON_RECONCILIATION.md), [`GROKBOT_RECONCILIATION_RESPONSE.md`](reconciliation/GROKBOT_RECONCILIATION_RESPONSE.md), [`THREE_WAY_CLEANROOM_AUDIT.md`](reconciliation/THREE_WAY_CLEANROOM_AUDIT.md)), Horizon `WP 030`–`WP 035` Round 1 ([`horizon_round1/`](reconciliation/horizon_round1/README.md)), [`deg8_imprimitive_solvable_closure/`](reconciliation/deg8_imprimitive_solvable_closure/README.md) (4-plane unconditional closure of `52/52` real-quadratic subfields, `43/43` imprimitive & `8T25`/`8T36` solvable primitive octics = `45/50` transitive groups), and the [**Portfolio Retrospective & Meta-Analysis**](reconciliation/MORPHEUS_RETROSPECTIVE_META_ANALYSIS.md) (incl. `v0.9.0`–`v1.5.0` Addenda) |
| [`media/`](media/README.md) | Gemini 4 Neon videos: 1:24 social reel (`gemini4_neon_prime_cadences.mp4`), 4:18 **Spoken-in-Harmony Educator Masterclass** with live Chess & Graph RH (`gemini4_neon_masterclass_chess_rh.mp4`), 4:08 **The Three-Pincer Symphony** (`gemini4_neon_cycle5_three_pincer_symphony.mp4`), zero-metadata posters, captions & MIT generators |

### Verification Planes, Data & Build

| Path | Description |
| :--- | :--- |
| [`tests/`](tests/README.md) | Permanent repo-wide zero-dependency content-integrity audit harness ([`content_integrity_audit.py`](tests/content_integrity_audit.py), `14/14` CI gates incl. `CI-11` `47`-seam cross-paper parity, `CI-12` [`lexicon_audit.py`](tests/lexicon_audit.py) / Rust [`lexicon_rust/`](tests/lexicon_rust/), `CI-13` `12/12` PDF+arXiv+Hexagon+Zenodo sync via [`build_hexagon_bundles.py`](tests/build_hexagon_bundles.py) and [`zenodo_paper_publisher.py`](tests/zenodo_paper_publisher.py), & `CI-14` [`formalization_audit.py`](tests/formalization_audit.py) + [`palomar_audit.py`](tests/palomar_audit.py) end-to-end statement-to-proof ledger, live `Lean.collectAxioms`, & 3-kernel `lake comparator`) backing [`.github/workflows/continuous-testing.yml`](.github/workflows/continuous-testing.yml) & [`.github/workflows/zenodo-paper-dois.yml`](.github/workflows/zenodo-paper-dois.yml) |
| [`formalization/`](formalization/README.md) & [`papers/triadic_wreath_nauru/formalization/`](papers/triadic_wreath_nauru/formalization/README.md) | Isolated **Mathlib4 (`v4.36.0`)** + 3-kernel Palomar companion formalization packages: Paper #15 (`PC-VIII`, **officially registered on Palomar Registry as [`PALOMAR-2026-12-03-000102`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000102&version=1)**, `127` audited theorems, `81`-theorem `Challenge`/`Solution` across all five `Tier F1` pillars) and Paper #08 (`PC-II`, **officially registered on Palomar Registry as [`PALOMAR-2026-12-04-000029`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000029&version=1)**, `73` audited theorems across `6` modules covering `15/15` statements + `48`-theorem Mathlib4-only `Challenge`/`Solution` verified across `Lean 4.36.0 + nanoda_bin + con-ron`; `0 sorryAx`, `0 ofReduceBool`), directly linked to [`FORMALIZATION_LEDGER.md`](FORMALIZATION_LEDGER.md) |
| [`lean/`](lean/) | Machine-checked Lean 4.36.0 formal proofs (**33/33 theorems**, zero Mathlib, 0 `sorryAx`, 0 `ofReduceBool`): `TriadGraph`, `TuneTheorem`, `ConductorTwo`, `WindingAndSchottky`, `NoveltyTheorems`, `Section7Obstructions` |
| [`swiftpp/`](swiftpp/) | **Swift++** Triple-Check verification suite (`ErgenticsCXX` C++20 `g++`/`clang++` 33/33 · `ErgenticsSwift` Pure Swift 6.4 16/16 · `ErgenticsInterop` live cross-check 22/22, `0.000e+00` delta) |
| [`rust/`](rust/) | Fourth-language exact verifier (Rust 1.100.0, zero external crates, 10/10 tests): $\mathbb{Z}[\zeta_{12}]$, Artin–Ihara tower, general $N$-EDO sweeps ($N \le 96$), Theorem C/D, & **zero-PARI Manin modular symbols $T_2$** across all 19 genus-13 curves |
| [`ergentics/`](ergentics/README.md) | Standalone from-scratch Python/PARI/SymPy verifiers (MIT, zero cached reads): `shimura_brandt_xcheck.py` (19 $X_0^D(N)$, 8/8 Brandt charpolys, quintic `106069`) & `open1_torsion_xcheck.py` ($\sigma(z)=3/z$, combinatorially sharp $M=36$ witness, $\Gamma_5 \subset PGL_2(\mathbb{Q}_4)$ & $\tau(s_4 s_5) = 49/4 > 4$) |
| [`data/`](data/README.md) | Immutable, SHA-256-checksummed Data Model calibration, lexicon, formalization ledger, & per-paper Zenodo DOI registry records (`22/22` manifests OK, CC BY 4.0) |
| [`code/`](code/) | Archived Grok Bot Python scripts (`math_audit.py`, `deep/`, `eisenstein2/`, `geometry/`, `open_q/` round 3, from-scratch `xcheck/` 32/32, and `xcheck/round2/` 20/20) |
| [`audits/`](audits/README.md) | Recorded reports from the six `code/` audit suites (31, 36, 23, 59, 47, and 32 checks = 228/228) |
| [`Makefile`](Makefile) & [`requirements.txt`](requirements.txt) | Build targets (`pdf`, `arxiv` neutral `0/0` headers, `audit`, `figures`) and pinned Python dependencies |

### Governance, Methodology & Policy

| Document | Scope |
| :--- | :--- |
| [`FORMALIZATION_LEDGER.md`](FORMALIZATION_LEDGER.md) | Auto-generated End-to-End Formalization Ledger mapping canonical AMS `LaTeX` statements to zero-Mathlib Lean 4.36.0, Mathlib4 `v4.36.0`, compute planes, `NEG-W29` trust boundaries, & Dependency DAG (byte-verified by `CI-14`) |
| [`LEXICON.md`](LEXICON.md) | Auto-generated Morpheus Standardized Universal Lexicon (`60` ISO 704 three-tier concepts, `120` deprecated-alias traps, `6` scoped symbols; byte-verified by `CI-12`) |
| [`CONTRIBUTIONS.md`](CONTRIBUTIONS.md) | Uniform symmetric contribution tags (`[E]`, `[GB]`, `[E→GB]`, `[G4N]`, `[E→G4N]`, `[lit.]`, `[X]`) and complete 3-way verification ledger |
| [`METHODOLOGY.md`](METHODOLOGY.md) | Core Thesis (Correspondence Principle), Code-vs-Data non-conflation, ADPIE, and D/R/P/Seam SWE-sweep standard |
| [`ARCHITECTURE.md`](ARCHITECTURE.md) | Four-plane Code-vs-Data architecture, `D ↔ R ↔ P` seams, and live multi-paper layout |
| [`CALIBRATIONS.md`](CALIBRATIONS.md) | Correspondence error-bound ledger (`C-1`–`C-17`, `C-2'`, `C-2''`), Rung-1 calibration metrics, RCT protocol (`RCT-1`–`RCT-20`), and output schema |
| [`ERGENTICS.md`](ERGENTICS.md) | Ergentics core library (`ergentics/`) and **Swift++** Triple-Check spec (`swiftpp/`: Pure C++20 · Pure Swift · Swift↔C++ interop) |
| [`NEGATIVES.md`](NEGATIVES.md) | Permanent ledger of refuted claims (`NEG-M1`–`NEG-M52`, `NEG-E1`–`NEG-E15`, `NEG-W1`–`NEG-W30`; `97` unique IDs), obstructions, negative controls, and engineering traps |
| [`PROVENANCE.md`](PROVENANCE.md) | Origin, AI-assistance disclosure, SHA-256 checksums, and revision log |
| [`CHANGELOG.md`](CHANGELOG.md) | Versioned release history (`v0.1.0`–`v1.6.0`) and `[Unreleased]` tracking |
| [`CITATION.cff`](CITATION.cff) | Machine-readable umbrella citation metadata (CFF 1.2.0, `type: software`, `v1.6.0`, Zenodo DOI `10.5281/zenodo.24727553`) |
| [`POLICY.md`](POLICY.md) | Research integrity, symmetric AI attribution, licensing, immutable releases, and Two-Tier DataCite/Zenodo DOI Architecture (§5.6) |
| [`SECURITY.md`](SECURITY.md) | Vulnerability reporting and secret/path-leak security policy |
| [`AGENTS.md`](AGENTS.md) | Rules for automated and AI agents working in this repository |
| [`LICENSE`](LICENSE), [`LICENSE-paper`](LICENSE-paper), [`LICENSES/`](LICENSES/) | Dual license: MIT (Code Model) and CC BY 4.0 (Paper & Data Model) |

---

## Reproducing Audits and Figures

Install the pinned Python dependencies from [`requirements.txt`](requirements.txt), then run either the Paper #01 [`Makefile`](Makefile) targets or the zero-dependency repository-wide CI checks:

```bash
# Paper #01 (Prime Cadences) audits, figures & build
make audit    # run all 6 computational audit scripts in code/ (228/228 checks)
make figures  # regenerate vector PDFs in paper/figures/
make pdf      # compile paper/prime-cadences.pdf (requires LaTeX + latexmk)
make arxiv    # build arxiv/prime-cadences-arxiv.tar.gz

# Repository-wide 14-gate integrity, formalization, Palomar, Hexagon & Zenodo self-tests (stdlib only)
python3 tests/content_integrity_audit.py
python3 tests/formalization_audit.py --self-test
python3 tests/palomar_audit.py --self-test
python3 tests/build_hexagon_bundles.py --self-test
python3 tests/zenodo_paper_publisher.py --self-test
```

---

## Citation & Two-Tier Zenodo DOIs

Morpheus uses a **Two-Tier DataCite/Zenodo DOI Architecture** ([`POLICY.md`](POLICY.md) §5.6):

- **Tier 1 (Umbrella Repository & Verification Suite):** GitHub reads [`CITATION.cff`](CITATION.cff) for the **Cite this repository** menu, backed by Zenodo repository archive DOI [`10.5281/zenodo.24727553`](https://doi.org/10.5281/zenodo.24727553):

```bibtex
@software{ergentics2026morpheus,
  author  = {Ergentics},
  title   = {Morpheus: Open-Sourced Multi-Plane Verified Research Program (Papers \#01--\#15)},
  version = {1.6.0},
  year    = {2026},
  month   = dec,
  doi     = {10.5281/zenodo.24727553},
  url     = {https://github.com/Ergentics1/Morpheus}
}
```

- **Tier 2 (Individual Paper Preprint DOIs):** Each of the `12/12` canonical AMS `LaTeX` manuscripts has its own standalone Preprint record definition in [`data/zenodo/paper_dois.json`](data/zenodo/paper_dois.json) (linked via DataCite `isSupplementedBy` → `10.5281/zenodo.24727553` and published via [`.github/workflows/zenodo-paper-dois.yml`](.github/workflows/zenodo-paper-dois.yml) / [`tests/zenodo_paper_publisher.py`](tests/zenodo_paper_publisher.py)). Live standalone Preprint DOIs include Paper #08 (`PC-II`): Version DOI [`10.5281/zenodo.24835234`](https://doi.org/10.5281/zenodo.24835234) (Concept DOI [`10.5281/zenodo.24835232`](https://doi.org/10.5281/zenodo.24835232)), Paper #14: Version DOI [`10.5281/zenodo.24729152`](https://doi.org/10.5281/zenodo.24729152) (Concept DOI [`10.5281/zenodo.24729151`](https://doi.org/10.5281/zenodo.24729151)), and Paper #15 (`PC-VIII`): Version DOI [`10.5281/zenodo.24761753`](https://doi.org/10.5281/zenodo.24761753) (Concept DOI [`10.5281/zenodo.24761752`](https://doi.org/10.5281/zenodo.24761752)).

---

## Licensing & Governance

| Model | Scope | License |
| :--- | :--- | :--- |
| **Code Model** | `code/`, `Makefile`, `ergentics/`, `swiftpp/`, `lean/`, `formalization/`, `rust/`, `tests/` | [MIT License](LICENSE) ([`LICENSES/MIT.txt`](LICENSES/MIT.txt)) |
| **Paper & Data Model** | `paper/`, `papers/`, `figures/`, `audits/`, `data/`, docs | [CC BY 4.0](LICENSE-paper) ([`LICENSES/CC-BY-4.0.txt`](LICENSES/CC-BY-4.0.txt)) |

**Governance & Specs:** [`METHODOLOGY.md`](METHODOLOGY.md) · [`ARCHITECTURE.md`](ARCHITECTURE.md) · [`CALIBRATIONS.md`](CALIBRATIONS.md) · [`ERGENTICS.md`](ERGENTICS.md) · [`NEGATIVES.md`](NEGATIVES.md) · [`CONTRIBUTIONS.md`](CONTRIBUTIONS.md) · [`PROVENANCE.md`](PROVENANCE.md) · [`POLICY.md`](POLICY.md) · [`SECURITY.md`](SECURITY.md)
