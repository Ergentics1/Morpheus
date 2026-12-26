# Paper #20 — Intersection-First Primal–Dual Flatness, Time-Reversal Symmetry, and Certified Geometry in Discrete-Time Control (Edition 2, `v1.20.0`)

**Title:** *Intersection-First Primal–Dual Flatness, Time-Reversal Symmetry, and Certified Geometry in Discrete-Time Control*  
**Author:** Ashton Wilson (Ergentics, LLC)  
**Rights:** © 2026 Ergentics, LLC. All rights reserved.  
**Slug:** `discrete-time-flatness`  
**Release:** `v1.20.0` (`22 pp`, APA 7th + **`PRISMA-M v1.0`** `%PDF-1.4`, `47/47` verified primary references `1960–2026`, `10` visually verified pure-vector `%PDF-1.4` TikZ figures, `15` reconciled errata `ERR-01`–`ERR-15`) · **Hexagon Math Preprint:** [`hexagon:2612.08538`](https://hexagonmath.org/2612.08538) (`Hex 1.0`, ZIP SHA-256 `177e5ceb004811fe604e1455da4a5cedd6679e2a33acce41dab3b24087518d04`)  
**Manuscripts & Ledgers:** [Compiled PDF](paper/discrete_time_flatness.pdf) · [LaTeX Source](paper/discrete_time_flatness.tex) · [BibTeX (`47` refs)](paper/references.bib) · [Typst Companion](paper/discrete_time_flatness.typ) · [GFM Mirror](discrete_time_flatness.md) · [`PRISMA-M v1.0` & Palomar Audit](AUDIT_INTAKE.md) · [Neutral `0/0` arXiv Bundle](arxiv/discrete-time-flatness-arxiv.tar.gz)  
**Upstream Formalization Discharge:** [`google-deepmind/formal-papers` PR `#103`](https://github.com/google-deepmind/formal-papers/pull/103) (merged commit `2d9a0b705f62`, Copybara `c8286e450b75`, `9` modular `module` Lean files, `405` declarations, `0 sorryAx`), discharging Kolar, Schöberl, & Diwold (2021, *Automatica* 132:109828) and Kolar, Diwold, & Schöberl (2023, *IEEE TAC* 68).

---

## Six-Plane Formal & Computational Verification Architecture (`70` Proofs + `4`-Plane Dual Seam)

1. **Plane 1 — Pure Lean 4.36.0 (`lean/`, Zero Mathlib, `0 Classical.choice`, `0 sorryAx`):** `40/40` choice-free theorems across `5` modular files ([`GeometricDescent.lean`](lean/DiscreteTimeFlatCore/GeometricDescent.lean), [`NonlinearWitnesses.lean`](lean/DiscreteTimeFlatCore/NonlinearWitnesses.lean), [`OperatorDualityAndHorizon.lean`](lean/DiscreteTimeFlatCore/OperatorDualityAndHorizon.lean), [`Axis4BarrierAndPhase.lean`](lean/DiscreteTimeFlatCore/Axis4BarrierAndPhase.lean), [`TwoSidedProlongationAndShear.lean`](lean/DiscreteTimeFlatCore/TwoSidedProlongationAndShear.lean), [`Main.lean`](lean/Main.lean)), literally `6` `[]`, `3` `[propext]`, and `31` `[propext, Quot.sound]`.
2. **Plane 2 — Isolated Mathlib4 `v4.36.0` Palomar 3-Kernel Companion (`formalization/`):** `14/14` universally quantified Mathlib4 geometric control, matrix, Fréchet-calculus, and real square-root theorems ([`GeometricAndKalman.lean`](formalization/MorpheusDTF20/GeometricAndKalman.lean), [`CalculusAndWitnesses.lean`](formalization/MorpheusDTF20/CalculusAndWitnesses.lean), [`Edition2Frontiers.lean`](formalization/MorpheusDTF20/Edition2Frontiers.lean), [`Challenge.lean`](formalization/Challenge.lean), [`Solution.lean`](formalization/Solution.lean), [`Audit.lean`](formalization/Audit.lean)), literally `[propext, Classical.choice, Quot.sound]`, `0 sorryAx`, `0 Lean.ofReduceBool`, accepted by 3-kernel `lake comparator` (`Lean 4.36.0 + nanoda_bin + con-ron` inside credential-stripped `bwrap`), `morpheus-palomar-bot` (`28/28` traps), and dual-language live Gate `F8` MetaM anti-vacuity audit.
3. **Plane 3 — Morpheus Proof Language `L4_Sealed` (`morpheus/proofs/discrete_time_flatness_p20.mph`):** `16/16` LCF-sealed universal certificates (`DiscreteTimeFlatnessP20`, `xor=0xf8aae9e1fe6aef78`, `fnv=0xafd250227f7e34ad`), verified via TauCeti `lake build --iofail` (`291/291` total).
4. **Planes 4–7 — Independent 4-Language Computational Core (`0`-bit drift):**
   - **Zero-Crate Rust Edition 2024 (`rust/`):** `#![forbid(unsafe_code)]`, `src/main.rs` + `src/ed2_suite.rs`.
   - **Freestanding Zero-Heap ISO C++20 (`cpp/flatness_oracle.cpp`):** Dual-compiler (`g++` live `ASan+UBSan` = `clang++` PIE ELF64 with `<cfenv>` outward rounding, `0` banned ELF64 symbols).
   - **Pure Java 21 (`java/DiscreteFlatVerify.java`):** `javac --release 21 -Xlint:all -Werror`, `StrictMath` + `BigInteger`.
   - **Pure Python 3.12 `-W error` Differential Oracle (`code/flatness_verify.py`):** Zero third-party deps.
   - **Keyed Dual-Seam Lock:** Edition 1 preserved `SEAM_P20=0x66b6f489d9ee080c` (`128` LTI, `6` nonlinear witnesses, `8` traps) + Edition 2 `SEAM_P20_ED2=0x478874ac22963c6d` (`512` exact $\mathbb{Q}$ LTI plants, `300,000` nonlinear trials, `1.6M` integer-scaled `E3` steps, `12` shear/Householder powers, `16/16` live adversarial traps `T01`–`T16`).
5. **Data Model Calibration Snapshot:** [`data/discrete_time_flatness_calibration.json`](data/discrete_time_flatness_calibration.json) locked in [`data/MANIFEST.sha256`](data/MANIFEST.sha256).

## Reproducing All Verification Planes

```bash
# 1. Pure Lean 4.36.0 choice-free formal proofs (40/40 theorems, 0 Classical.choice)
(cd papers/discrete_time_flatness/lean && lake build && lake env lean Main.lean && ./.lake/build/bin/discrete-flat-lean)

# 2. Mathlib4 v4.36.0 Palomar 3-kernel companion (14/14 universal theorems)
(cd papers/discrete_time_flatness/formalization && lake build)
python3 -W error tests/palomar_audit.py --self-test --run-comparator --package papers/discrete_time_flatness/formalization

# 3. Morpheus .mph L4_Sealed suite (16/16 certificates -> 291/291 TauCeti)
cargo test --release --manifest-path morpheus/Cargo.toml

# 4. Zero-Crate Rust Ed. 2024 exact rational & Edition 2 suite
cargo test --release --manifest-path papers/discrete_time_flatness/rust/Cargo.toml
cargo run --release --manifest-path papers/discrete_time_flatness/rust/Cargo.toml

# 5. Dual-compiler Freestanding C++20 oracle
g++ -std=c++20 -O2 -frounding-math -ffp-contract=off -Wall -Wextra -Werror -Werror=deprecated -fsanitize=address,undefined \
  papers/discrete_time_flatness/cpp/flatness_oracle.cpp -o /tmp/p20_gxx && /tmp/p20_gxx

# 6. Pure Java 21 verifier
javac --release 21 -Xlint:all -Werror -d /tmp/p20_java papers/discrete_time_flatness/java/DiscreteFlatVerify.java
java -cp /tmp/p20_java DiscreteFlatVerify

# 7. Pure Python 3.12 differential oracle
python3 -W error papers/discrete_time_flatness/code/flatness_verify.py --check-only
```
