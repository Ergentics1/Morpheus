# Paper #20 — Intersection-First Primal–Dual Flatness, Time-Reversal Symmetry, and Rank-Barrier Geometry in Discrete-Time Control (Edition 4, `v1.32.0`)

**Title:** *Intersection-First Primal–Dual Flatness, Time-Reversal Symmetry, and Rank-Barrier Geometry in Discrete-Time Control*  
**Author:** Ashton Wilson (Ergentics, LLC)  
**Rights:** © 2026 Ergentics, LLC. All rights reserved.  
**Slug:** `discrete-time-flatness`  
**Release:** `v1.32.0` (`31 pp`, canonical APA 7th Professional Title Page & Frontmatter + **`PRISMA-Math v1.8`** `%PDF-1.4`, `45/45` verified primary references `1934–2026`, `10/10` end-to-end pure-TikZ `%PDF-1.4` figures passing dual `150/300 DPI` QA, `19` reconciled errata `ERR-01`–`ERR-19`, `0` `longtable`, `0` warnings, `I48` graduated, six-axis $C_{\mathrm{cal}} = 1.00$) · **Hexagon Math Preprint:** [`hexagon:2612.08538`](https://hexagonmath.org/2612.08538) (`Hex 1.0`; Edition 4 `v1.32.0` resubmission ZIP received by Hexagon Math on **December 30, 2026**, `SHA-256: a285c2df2b37f83862a7779a17ebc084f188077f6e4f96e60da611ac312419bf`, resolving Round-2 Moderation `MC-3` / `ERR-19` / `NEG-M82`; prior Edition 3 receipt `SHA-256: 0a6105a815a3943329beb4025ec872c1b4e4f8dd02026397fdde266732cde56c` preserved)  
**Manuscripts & Ledgers:** [Compiled PDF](paper/discrete_time_flatness.pdf) · [LaTeX Source](paper/discrete_time_flatness.tex) · [BibTeX (`45` refs)](paper/references.bib) · [Typst Companion](paper/discrete_time_flatness.typ) · [GFM Mirror](discrete_time_flatness.md) · [`PRISMA-Math v1.8` & Palomar Audit](AUDIT_INTAKE.md) · [Neutral `0/0` arXiv Bundle](arxiv/discrete-time-flatness-arxiv.tar.gz)  
**Upstream Formalization Discharge:** [`google-deepmind/formal-papers` PR `#103`](https://github.com/google-deepmind/formal-papers/pull/103) (merged commit `2d9a0b705f62`, Copybara `c8286e450b75`, `9` modular `module` Lean files, `405` declarations, `0 sorryAx`), discharging Kolar, Schöberl, & Diwold (2021, *Automatica* 132:109828) and Kolar, Diwold, & Schöberl (2023, *IEEE TAC* 68).

---

## Scope-Stratified Formal & Multi-Engine Verification Architecture (`56` Lean 4 Proofs + `4`-Engine Quad Seam + Hybrid Bound Test)

1. **Pure Lean 4.36.0 (`lean/`, Zero Mathlib, `0 Classical.choice`, `0 sorryAx`):** `42/42` choice-free algebraic/dimensional theorems across `5` modular files ([`GeometricDescent.lean`](lean/DiscreteTimeFlatCore/GeometricDescent.lean), [`NonlinearWitnesses.lean`](lean/DiscreteTimeFlatCore/NonlinearWitnesses.lean), [`OperatorDualityAndHorizon.lean`](lean/DiscreteTimeFlatCore/OperatorDualityAndHorizon.lean), [`Axis4BarrierAndPhase.lean`](lean/DiscreteTimeFlatCore/Axis4BarrierAndPhase.lean), [`TwoSidedProlongationAndShear.lean`](lean/DiscreteTimeFlatCore/TwoSidedProlongationAndShear.lean), [`Main.lean`](lean/Main.lean)), literally `6` `[]`, `3` `[propext]`, and `33` `[propext, Quot.sound]`, including the smooth Citardauq branch across $Y_2 = -1$ (`ERR-16`), unrestricted global fold disk $\rho_{\mathrm{fold}}(\lambda)$, and cleared equilibrium-local backward recovery + universal arbitrary-horizon ($R \in \mathbb{N}$) tangent obstruction on affine plant `(4.1)` (`ERR-19`).
2. **Isolated Mathlib4 `v4.36.0` Palomar 3-Kernel Companion (`formalization/`):** `14/14` compared declarations (**`14/14` complete `V1` `proved`, `0` partial**) across [`GeometricAndKalman.lean`](formalization/MorpheusDTF20/GeometricAndKalman.lean), [`CalculusAndWitnesses.lean`](formalization/MorpheusDTF20/CalculusAndWitnesses.lean), [`Edition2Frontiers.lean`](formalization/MorpheusDTF20/Edition2Frontiers.lean), [`EquilibriumObstruction.lean`](formalization/MorpheusDTF20/EquilibriumObstruction.lean), [`Challenge.lean`](formalization/Challenge.lean), [`Solution.lean`](formalization/Solution.lean), and [`Audit.lean`](formalization/Audit.lean), literally `[propext, Classical.choice, Quot.sound]`, `0 sorryAx`, `0 Lean.ofReduceBool`, accepted by 3-kernel `lake comparator` (`Lean 4.36.0 + nanoda_bin + con-ron` inside credential-stripped `bwrap`), `morpheus-palomar-bot`, and dual-language live Gate `F8`.
3. **Layer B Internal Morpheus `.mph` (`morpheus/proofs/discrete_time_flatness_p20.mph`):** `18/18` `L4_Sealed` algebraic certificates (`DiscreteTimeFlatnessP20`, `xor=0xb4d08650e3390b74`, `fnv=0x59b5817f6cadda75`) — kept strictly in Layer B tooling and excluded from the manuscript's `56`-theorem formal-proof count (`ERR-17`).
4. **Independent 4-Language Computational Core (`0`-bit drift, `26` live paired controls `TP=26, TN=26, FP=0, FN=0, MCC=1.000` + Opt-In Hybrid Bound Test):**
   - **Zero-Crate Rust Edition 2024 (`rust/`):** `#![forbid(unsafe_code)]`, `src/main.rs` + `src/ed2_suite.rs` + `src/hybrid_bound_test.rs` (`--hybrid-bound-test`, `SEAM_P20_HYBRID=0xdd1b38c597e90451`, `D-only=5/8`, `S-only=1/8`, `Hybrid=8/8` + `P3` FD-swamping discovery).
   - **Freestanding Zero-Heap ISO C++20 (`cpp/flatness_oracle.cpp`):** Dual-compiler (`g++` live `ASan+UBSan` = `clang++` PIE ELF64 with `<cfenv>` outward rounding, `0` banned ELF64 symbols).
   - **Pure Java 21 (`java/src/main/java/com/ergentics/morpheus/DiscreteFlatVerify.java`):** `javac --release 21 -Xlint:all -Werror`, `StrictMath` + `BigInteger`.
   - **Pure Python 3.12 `-W error` Differential Oracle (`code/flatness_verify.py`):** Zero third-party deps (including bit-exact `--hybrid-bound-test` mirror matching Rust `SEAM_P20_HYBRID=0xdd1b38c597e90451`).
   - **Keyed Quad-Seam Lock:** Edition 1 preserved `SEAM_P20=0x66b6f489d9ee080c` (`128` LTI, `6` nonlinear witnesses, `8` paired controls) + Edition 3 preserved `SEAM_P20_ED3=0x27daf2d4ec446bc2` (`512` exact $\mathbb{Q}$ LTI plants, `300,000` nonlinear trials, `1.6M` `E3` steps + `160,000` `E3b` smooth-crossing steps at $\lambda=1/32, \rho=1.25$) + Edition 4 **`SEAM_P20_ED4=0x118b7cbc294aa827`** (`25,000` `E2b_eq` backward-flat trajectories max res `3.33e-16` + `25,000` `E2b_fam` invariant-family/tangent trials `5.60e-17`/`2.22e-16` + `1,000/1,000` `E2b_div` equilibria `1.11e-16` + `26` live paired positive/negative mutation controls `TP=26, TN=26, FP=0, FN=0, MCC=1.000`).
5. **Data Model Calibration Snapshot:** [`data/discrete_time_flatness_calibration.json`](data/discrete_time_flatness_calibration.json) locked in [`data/MANIFEST.sha256`](data/MANIFEST.sha256).

## Reproducing All Verification Engines

```bash
# 1. Pure Lean 4.36.0 choice-free formal proofs (42/42 theorems, 0 Classical.choice)
(cd papers/discrete_time_flatness/lean && lake build && lake env lean Main.lean && ./.lake/build/bin/discrete-flat-lean)

# 2. Mathlib4 v4.36.0 Palomar 3-kernel companion (14/14 complete V1 proved, 0 partial)
(cd papers/discrete_time_flatness/formalization && lake build)
python3 -W error tests/palomar_audit.py --self-test --run-comparator --package papers/discrete_time_flatness/formalization

# 3. Layer B Morpheus .mph L4_Sealed suite (18/18 certificates)
cargo test --release --manifest-path morpheus/Cargo.toml

# 4. Zero-Crate Rust Ed. 2024 exact rational, Edition 4 suite, & P1-P4 Hybrid Bound Test
cargo test --release --manifest-path papers/discrete_time_flatness/rust/Cargo.toml
cargo run --release --manifest-path papers/discrete_time_flatness/rust/Cargo.toml
cargo run --release --manifest-path papers/discrete_time_flatness/rust/Cargo.toml -- --hybrid-bound-test

# 5. Dual-compiler Freestanding C++20 oracle
g++ -std=c++20 -O2 -frounding-math -ffp-contract=off -Wall -Wextra -Werror -Werror=deprecated -fsanitize=address,undefined \
  papers/discrete_time_flatness/cpp/flatness_oracle.cpp -o /tmp/p20_gxx && /tmp/p20_gxx

# 6. Pure Java 21 verifier
javac --release 21 -Xlint:all -Werror -d /tmp/p20_java papers/discrete_time_flatness/java/src/main/java/com/ergentics/morpheus/DiscreteFlatVerify.java
java -cp /tmp/p20_java com.ergentics.morpheus.DiscreteFlatVerify

# 7. Pure Python 3.12 differential oracle & bit-exact Hybrid Bound Test mirror
python3 -W error papers/discrete_time_flatness/code/flatness_verify.py --check-only
python3 -W error papers/discrete_time_flatness/code/flatness_verify.py --hybrid-bound-test
```
