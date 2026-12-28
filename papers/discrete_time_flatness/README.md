# Paper #20 — Intersection-First Primal–Dual Flatness, Time-Reversal Symmetry, and Rank-Barrier Geometry in Discrete-Time Control (Edition 3, `v1.26.0`)

**Title:** *Intersection-First Primal–Dual Flatness, Time-Reversal Symmetry, and Rank-Barrier Geometry in Discrete-Time Control*  
**Author:** Ashton Wilson (Ergentics, LLC)  
**Rights:** © 2026 Ergentics, LLC. All rights reserved.  
**Slug:** `discrete-time-flatness`  
**Release:** `v1.26.0` (`24 pp`, APA 7th + **`PRISMA-Math v1.5`** `%PDF-1.4`, `45/45` verified primary references `1934–2026`, `10` visually verified pure-vector `%PDF-1.4` TikZ figures, `18` reconciled errata `ERR-01`–`ERR-18`, `I48` graduated, $C_{\mathrm{cal}} = 1.00$) · **Hexagon Math Preprint:** [`hexagon:2612.08538`](https://hexagonmath.org/2612.08538) (`Hex 1.0`, Edition 3 **received by Hexagon Math** Dec 28, 2026 UTC, receipt ZIP SHA-256 `0a6105a815a3943329beb4025ec872c1b4e4f8dd02026397fdde266732cde56c`)  
**Manuscripts & Ledgers:** [Compiled PDF](paper/discrete_time_flatness.pdf) · [LaTeX Source](paper/discrete_time_flatness.tex) · [BibTeX (`45` refs)](paper/references.bib) · [Typst Companion](paper/discrete_time_flatness.typ) · [GFM Mirror](discrete_time_flatness.md) · [`PRISMA-Math v1.5` & Palomar Audit](AUDIT_INTAKE.md) · [Neutral `0/0` arXiv Bundle](arxiv/discrete-time-flatness-arxiv.tar.gz)  
**Upstream Formalization Discharge:** [`google-deepmind/formal-papers` PR `#103`](https://github.com/google-deepmind/formal-papers/pull/103) (merged commit `2d9a0b705f62`, Copybara `c8286e450b75`, `9` modular `module` Lean files, `405` declarations, `0 sorryAx`), discharging Kolar, Schöberl, & Diwold (2021, *Automatica* 132:109828) and Kolar, Diwold, & Schöberl (2023, *IEEE TAC* 68).

---

## Scope-Stratified Formal & Multi-Engine Verification Architecture (`54` Lean 4 Proofs + `4`-Engine Dual Seam + Hybrid Bound Test)

1. **Pure Lean 4.36.0 (`lean/`, Zero Mathlib, `0 Classical.choice`, `0 sorryAx`):** `40/40` choice-free algebraic/dimensional theorems across `5` modular files ([`GeometricDescent.lean`](lean/DiscreteTimeFlatCore/GeometricDescent.lean), [`NonlinearWitnesses.lean`](lean/DiscreteTimeFlatCore/NonlinearWitnesses.lean), [`OperatorDualityAndHorizon.lean`](lean/DiscreteTimeFlatCore/OperatorDualityAndHorizon.lean), [`Axis4BarrierAndPhase.lean`](lean/DiscreteTimeFlatCore/Axis4BarrierAndPhase.lean), [`TwoSidedProlongationAndShear.lean`](lean/DiscreteTimeFlatCore/TwoSidedProlongationAndShear.lean), [`Main.lean`](lean/Main.lean)), literally `6` `[]`, `3` `[propext]`, and `31` `[propext, Quot.sound]`, including the smooth Citardauq branch across $Y_2 = -1$ and unrestricted global fold disk $\rho_{\mathrm{fold}}(\lambda)$ (`ERR-16`).
2. **Isolated Mathlib4 `v4.36.0` Palomar 3-Kernel Companion (`formalization/`):** `14/14` compared declarations (**`14/14` complete `proved`, `0` partial** — post-submission companion upgrade discharging all four Edition 3 partials directly on Mathlib4 types via `alg1Filtration`, `inputPushforwardRank`, general Cartan 1-form `lieDeriv1Form`, Fréchet `lieBracket` $D_0(f_\lambda) = \bot$, and `Submodule.prod` direct-sum stall finranks, while keeping the submitted `v1.26.0` PDF frozen untouched) across [`GeometricAndKalman.lean`](formalization/MorpheusDTF20/GeometricAndKalman.lean), [`CalculusAndWitnesses.lean`](formalization/MorpheusDTF20/CalculusAndWitnesses.lean), [`Edition2Frontiers.lean`](formalization/MorpheusDTF20/Edition2Frontiers.lean), [`Challenge.lean`](formalization/Challenge.lean), [`Solution.lean`](formalization/Solution.lean), and [`Audit.lean`](formalization/Audit.lean), literally `[propext, Classical.choice, Quot.sound]`, `0 sorryAx`, `0 Lean.ofReduceBool`, accepted by 3-kernel `lake comparator` (`Lean 4.36.0 + nanoda_bin + con-ron` inside credential-stripped `bwrap`), `morpheus-palomar-bot`, and dual-language live Gate `F8`.
3. **Layer B Internal Morpheus `.mph` (`morpheus/proofs/discrete_time_flatness_p20.mph`):** `16/16` `L4_Sealed` algebraic certificates (`DiscreteTimeFlatnessP20`, `xor=0xafd4e6e2abb7bab6`, `fnv=0x7ea73cb5dda84991`) — kept strictly in Layer B tooling and excluded from the manuscript's `54`-theorem formal-proof count (`ERR-17`).
4. **Independent 4-Language Computational Core (`0`-bit drift, `24` live paired controls `TP=24, TN=24, FP=0, FN=0, MCC=1.0` + Opt-In Hybrid Bound Test):**
   - **Zero-Crate Rust Edition 2024 (`rust/`):** `#![forbid(unsafe_code)]`, `src/main.rs` + `src/ed2_suite.rs` + `src/hybrid_bound_test.rs` (`--hybrid-bound-test`, `SEAM_P20_HYBRID=0xdd1b38c597e90451`, `D-only=5/8`, `S-only=1/8`, `Hybrid=8/8` + `P3` FD-swamping discovery).
   - **Freestanding Zero-Heap ISO C++20 (`cpp/flatness_oracle.cpp`):** Dual-compiler (`g++` live `ASan+UBSan` = `clang++` PIE ELF64 with `<cfenv>` outward rounding, `0` banned ELF64 symbols).
   - **Pure Java 21 (`java/src/main/java/com/ergentics/morpheus/DiscreteFlatVerify.java`):** `javac --release 21 -Xlint:all -Werror`, `StrictMath` + `BigInteger`.
   - **Pure Python 3.12 `-W error` Differential Oracle (`code/flatness_verify.py`):** Zero third-party deps (including bit-exact `--hybrid-bound-test` mirror matching Rust `SEAM_P20_HYBRID=0xdd1b38c597e90451`).
   - **Keyed Dual-Seam Lock:** Edition 1 preserved `SEAM_P20=0x66b6f489d9ee080c` (`128` LTI, `6` nonlinear witnesses, `8` paired controls) + Edition 3 `SEAM_P20_ED3=0x27daf2d4ec446bc2` (`512` exact $\mathbb{Q}$ LTI plants, `300,000` nonlinear trials, `1.6M` integer-scaled `E3` steps with exact Clopper–Pearson 95% CIs, `160,000` `E3b` Citardauq smooth-crossing steps at $\lambda=1/32, \rho=1.25$ [`10,000/10,000` survival, `16,068` steps $Y_2 \le -1$, `8` exact $Y_2 = -1$ hits, max res `6.66e-16`], `12` shear/Householder powers, and `24` live paired positive/negative mutation controls `TP=24, TN=24, FP=0, FN=0, MCC=1.0`).
5. **Data Model Calibration Snapshot:** [`data/discrete_time_flatness_calibration.json`](data/discrete_time_flatness_calibration.json) locked in [`data/MANIFEST.sha256`](data/MANIFEST.sha256).

## Reproducing All Verification Engines

```bash
# 1. Pure Lean 4.36.0 choice-free formal proofs (40/40 theorems, 0 Classical.choice)
(cd papers/discrete_time_flatness/lean && lake build && lake env lean Main.lean && ./.lake/build/bin/discrete-flat-lean)

# 2. Mathlib4 v4.36.0 Palomar 3-kernel companion (14/14 proved, 0 partial)
(cd papers/discrete_time_flatness/formalization && lake build)
python3 -W error tests/palomar_audit.py --self-test --run-comparator --package papers/discrete_time_flatness/formalization

# 3. Layer B Morpheus .mph L4_Sealed suite (16/16 certificates)
cargo test --release --manifest-path morpheus/Cargo.toml

# 4. Zero-Crate Rust Ed. 2024 exact rational, Edition 3 suite, & P1-P4 Hybrid Bound Test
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
