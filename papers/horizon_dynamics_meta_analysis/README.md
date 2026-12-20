# Paper #18 — Hopf Gauge Mechanics, Multipole Equilibria, and Horizon Nuclearity: Meta-Analysis and Retrospective

Standalone cross-domain meta-analysis and governing-equation retrospective synthesizing the three published Horizon monographs (`hexagon:2612.00613v1`, `hexagon:2612.02569`, and `hexagon:2612.04789`) under a PRISMA 2020 systematic review funnel, closed-form Pure Lean 4.36.0 formalization (`12/12` universal choice-free theorems), Zero-Crate Rust Edition 2024 governing-equation verification (`18/18` systems + `6/6` fault traps), and Freestanding ISO C++20 `<cfenv>` outward-interval enclosures (`0`-bit `SplitMix64` seam parity).

## Workspace Layout (Code vs. Data Strictly Separated)

- [`AUDIT_INTAKE.md`](AUDIT_INTAKE.md) — PRISMA 2020 four-stage systematic review funnel, 18-system Governing-Equation derivation matrix, and 33-discrepancy retrospective classification (`M1`–`M6`).
- [`lean/`](lean/) — Zero-Mathlib Pure Lean 4.36.0 formalization (`HorizonMetaAnalysis/CrossDomainHopfMechanics.lean` and `HorizonMetaAnalysis/AsymptoticsAndMetaAnalysis.lean`, `12/12` universal closed-form theorems, literal `#print axioms` = `[propext, Quot.sound]`, `0 Classical.choice`, `0 sorryAx`, `0 Lean.ofReduceBool`).
- [`rust/`](rust/) — Zero-crate `#![forbid(unsafe_code, deprecated, non_ascii_idents)]` Rust Edition 2024 verifier (`18/18` first-principles governing systems, 106-bit Dekker–Knuth `Dd106` cancellation oracle, Lagrange–Cochran pairwise $Q$, DerSimonian–Laird $\hat{\tau}_{\mathrm{DL}}^2$ & $I^2$, and 6-mechanism $\times$ 3-domain stratified ANOVA).
- [`cpp/fenv_oracle.cpp`](cpp/fenv_oracle.cpp) — Freestanding zero-heap zero-pointer ISO C++20 `<cfenv>` outward-rounded interval oracle (`g++` = `clang++` = `ASan+UBSan`, `0` banned ELF64 symbols, `0`-bit `SplitMix64` seam parity `xor=0xa72ccd32947d1178`, `fnv=0x604d725ffe0a046d`).
- [`data/`](data/) — Isolated Data Model (`horizon_dynamics_meta_analysis_calibration.json` + `MANIFEST.sha256`).

## Quick Reproduction

```bash
# 1. Pure Lean 4.36.0 (12/12 choice-free universal theorems)
(cd papers/horizon_dynamics_meta_analysis/lean && lake build && ./.lake/build/bin/horizon-meta-lean)

# 2. Zero-Crate Rust Edition 2024 (18/18 systems, 6/6 fault traps, DerSimonian-Laird & ANOVA)
cargo test --release --manifest-path papers/horizon_dynamics_meta_analysis/rust/Cargo.toml
cargo run --release --manifest-path papers/horizon_dynamics_meta_analysis/rust/Cargo.toml

# 3. Freestanding C++20 <cfenv> outward-interval oracle
g++ -std=c++20 -O3 -frounding-math -Wall -Wextra -Werror -Werror=deprecated \
  papers/horizon_dynamics_meta_analysis/cpp/fenv_oracle.cpp -o /tmp/p18_fenv && /tmp/p18_fenv
```
