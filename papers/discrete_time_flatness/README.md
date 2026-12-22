# Paper #20 — Geometric Forward-Flatness of Discrete-Time Nonlinear Control Systems (`v1.15.0`)

**Title:** *Geometric Forward-Flatness, Projectable Distributions, and Exact Sharpness in Discrete-Time Nonlinear Control*  
**Author:** Ashton Wilson (Ergentics, LLC)  
**Rights:** © 2026 Ergentics, LLC. All rights reserved.  
**Slug:** `discrete-time-flatness`  
**Release:** `v1.15.0` (`15 pp`, APA 7th + integrated PRISMA `%PDF-1.4`, `38/38` verified primary references `1960–2026`, `3` visually audited pure-vector TikZ figures)  
**Manuscripts & Ledgers:** [Compiled PDF](paper/discrete_time_flatness.pdf) · [LaTeX Source](paper/discrete_time_flatness.tex) · [BibTeX (`38` refs)](paper/references.bib) · [Typst Companion](paper/discrete_time_flatness.typ) · [GFM Mirror](discrete_time_flatness.md) · [PRISMA 2020 & Palomar Audit](AUDIT_INTAKE.md) · [Neutral `0/0` arXiv Bundle](arxiv/discrete-time-flatness-arxiv.tar.gz)  
**Upstream Formalization Discharge:** [`google-deepmind/formal-papers` PR `#103`](https://github.com/google-deepmind/formal-papers/pull/103) (merged commit `2d9a0b705f62`, Copybara `c8286e450b75`, `9` modular `module` Lean files, `405` declarations, `0 sorryAx`), discharging Kolar, Schöberl, & Diwold (2021, *Automatica* 132:109828) and Kolar, Diwold, & Schöberl (2023, *IEEE TAC* 68).

---

## Multi-Plane Verification Architecture (All 5 Verification Planes)

1. **Plane 1 — Pure Lean 4.36.0 (`lean/`, Zero Mathlib, `0 Classical.choice`, `0 sorryAx`):** `12/12` choice-free theorems ([`GeometricDescent.lean`](lean/DiscreteTimeFlatCore/GeometricDescent.lean), [`NonlinearWitnesses.lean`](lean/DiscreteTimeFlatCore/NonlinearWitnesses.lean), [`Main.lean`](lean/Main.lean)) literally `[]`, `[propext]`, or `[propext, Quot.sound]`, proving distribution–codistribution annihilator duality (`dim E_k + dim P_k = n + m`), the sharp stabilization bound `kbar <= n + 1`, submersive decomposition conservation (`n_hat + m_hat + n2 + mu = n + m`), Kalman–Brunovský Kronecker-index correspondence, shift-jet window duality, block-triangular lifting Jacobian invertibility, state-only pullback zero input sensitivity, and five nonlinear/sharpness witnesses (delay equilibrium, decoupled uncontrollable mode, bilinear singular origin, Kolar 3-state 2-input nonlinear triangular flat inversion, backward-vs-forward shift separation).
2. **Plane 2 — Isolated Mathlib4 `v4.36.0` Palomar 3-Kernel Companion (`formalization/`):** `8/8` universally quantified Mathlib4 geometric control and Fréchet-calculus theorems ([`GeometricAndKalman.lean`](formalization/MorpheusDTF20/GeometricAndKalman.lean), [`CalculusAndWitnesses.lean`](formalization/MorpheusDTF20/CalculusAndWitnesses.lean), [`Challenge.lean`](formalization/Challenge.lean), [`Solution.lean`](formalization/Solution.lean), [`Audit.lean`](formalization/Audit.lean)) over canonical `Submodule.dualAnnihilator`, `Module.finrank`, `LinearMap.domRestrict`, `Matrix.mulVecLin`, `HasFDerivAt`, `fderiv`, and `ContinuousLinearMap`, literally `[propext, Classical.choice, Quot.sound]`, `0 sorryAx`, `0 Lean.ofReduceBool`, accepted by 3-kernel `lake comparator` (`Lean 4.36.0 + nanoda_bin + con-ron` inside credential-stripped `bwrap`), `morpheus-palomar-bot` (`15/15` rules), and dual-language live Gate `F8` MetaM anti-vacuity & transitive cone-purity audit.
3. **Plane 3 — Zero-Crate Rust Edition 2024 (`rust/`):** `#![forbid(unsafe_code)]`, exact rational Gaussian elimination over `ℚ`, `128`-system seeded `SplitMix64` LTI bank (`64` unimodular-conjugated Brunovský controllable plants + `64` random integer LTI plants: `60` controllable/forward-flat, `4` uncontrollable/non-flat, `max_kbar = 6`), `6/6` nonlinear/sharpness witnesses (including strict `D_0 ⊊ E_0` non-projectability on the Kolar 3-state 2-input triangular system), and `8/8` adversarial traps (`T1`–`T8`), `0` violations, `SEAM_P20=0x66b6f489d9ee080c`.
4. **Plane 4 — Freestanding Zero-Heap ISO C++20 (`cpp/flatness_oracle.cpp`):** Dual-compiler (`g++` live `ASan+UBSan` = `clang++` PIE ELF64 with `<cfenv>` outward-rounded lifting-determinant check), `0` banned ELF64 imports, `0`-bit `SEAM_P20` parity with Rust.
5. **Plane 5 — Pure Python 3.12 `-W error` Differential Oracle (`code/flatness_verify.py`):** Zero third-party dependencies (`fractions.Fraction`), `0`-bit `SEAM_P20` parity across all compiled planes.
6. **Data Model Calibration Snapshot:** [`data/discrete_time_flatness_calibration.json`](data/discrete_time_flatness_calibration.json) locked in [`data/MANIFEST.sha256`](data/MANIFEST.sha256).

## Reproducing All 5 Planes

```bash
# 1. Pure Lean 4.36.0 choice-free formal proofs (12/12 theorems, 0 Classical.choice)
(cd papers/discrete_time_flatness/lean && lake build && lake env lean Main.lean && ./.lake/build/bin/discrete-flat-lean)

# 2. Mathlib4 v4.36.0 Palomar 3-kernel companion (8/8 universal theorems)
(cd papers/discrete_time_flatness/formalization && lake build)
python3 -W error tests/palomar_audit.py --self-test --run-comparator --package papers/discrete_time_flatness/formalization

# 3. Zero-Crate Rust Ed. 2024 exact rational verifier & trap suite
cargo test --release --manifest-path papers/discrete_time_flatness/rust/Cargo.toml
cargo run --release --manifest-path papers/discrete_time_flatness/rust/Cargo.toml

# 4. Dual-compiler Freestanding C++20 oracle
g++ -std=c++20 -O2 -frounding-math -ffp-contract=off -Wall -Wextra -Werror -Werror=deprecated -fsanitize=address,undefined \
  papers/discrete_time_flatness/cpp/flatness_oracle.cpp -o /tmp/p20_gxx && /tmp/p20_gxx

# 5. Pure Python 3.12 differential oracle
python3 -W error papers/discrete_time_flatness/code/flatness_verify.py --check-only
```
