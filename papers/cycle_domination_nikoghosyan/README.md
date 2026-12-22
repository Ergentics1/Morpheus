# Paper #19 — Cycle Domination, Kelmans Potential, and Exact Sharpness (`5`-Plane Core — Parts 1–2)

**Title:** *Duality, Kelmans Potential, and Exact Sharpness in Cycle Domination and Path-Length Extremal Graph Theory*  
**Author:** Ashton Wilson (Ergentics, LLC)  
**Rights:** © 2026 Ergentics, LLC. All rights reserved.  
**Slug:** `cycle-domination-nikoghosyan`  
**Upstream Formalization Discharge:** [`google-deepmind/formal-papers` PR `#38`](https://github.com/google-deepmind/formal-papers/pull/38) (merged commit `1109232f8451`, `24` Lean modules / `26,409` lines, approved `"Thanks! LGTM."` by `elkhrt`), discharging Nikoghosyan (2009) Theorems 1–2 and 5 corollaries alongside Li & Ning (2021) Theorem 1.1.

---

## Verification Architecture (All 5 Planes Active — `[Unreleased]`)

*(Part 3 adds the standalone APA 7th + integrated PRISMA 2020 `%PDF-1.4` monograph, 300 DPI TikZ vector figures, arXiv source tarball, and Hexagon bundle per Rule 11.)*

1. **Plane 1 — Pure Lean 4.36.0 (`lean/`, Zero Mathlib, `0 Classical.choice`, `0 sorryAx`):** `13/13` choice-free theorems ([`DualityAndThresholds.lean`](lean/CycleDominationCore/DualityAndThresholds.lean), [`FiniteSharpnessWitnesses.lean`](lean/CycleDominationCore/FiniteSharpnessWitnesses.lean), [`Main.lean`](lean/Main.lean)) literally `[propext, Quot.sound]`, proving Nikoghosyan's duality involution $\mu = \delta - \lambda + 1$, the Theorem $2 \to$ Theorem $1$ bridge, the exhaustive 6-regime mixed box ($3 \le \lambda \le q+2$, $q \ge 4$, $q+2 \le t \le 2q-2$), Kelmans quadratic potential $\Delta\tau = 2|A||B|$, parametric join extremality $H(\lambda, a)$, and finite sharpness witnesses.
2. **Plane 2 — Isolated Mathlib4 `v4.36.0` Palomar 3-Kernel Companion (`formalization/`):** `8/8` universally quantified `SimpleGraph` theorems ([`Challenge.lean`](formalization/Challenge.lean), [`Solution.lean`](formalization/Solution.lean), [`DualityAndKelmans.lean`](formalization/MorpheusCD19/DualityAndKelmans.lean), [`ExtremalFamilies.lean`](formalization/MorpheusCD19/ExtremalFamilies.lean), [`Audit.lean`](formalization/Audit.lean)), literally `[propext, Classical.choice, Quot.sound]`, `0 sorryAx`, accepted by `lake comparator` across `Lean 4.36.0 + nanoda_bin + con-ron` inside `bwrap --clearenv --unshare-net`, and verified live under dual-language Gate `F8` MetaM anti-vacuity & transitive cone purity (`10` Mathlib4 `SimpleGraph` kernel anchors).
3. **Plane 3 — Zero-Crate Rust Edition 2024 (`rust/`):** `#![forbid(unsafe_code)]`, exact bitmask finite-graph verifier (`128`-graph seeded `SplitMix64` RCT bank: `150` Thm 1 + `102` Thm 2 + `3,134` Li–Ning/Woodall + `121` Kelmans + `6` parametric join + `8/8` adversarial traps `T1`–`T8`, `0` violations, `SEAM_P19=0x9281c8cc5c5ce989`).
4. **Plane 4 — Freestanding Zero-Heap ISO C++20 (`cpp/cycle_dom_oracle.cpp`):** Dual-compiler (`g++` live `ASan+UBSan` = `clang++` PIE ELF64), `0` banned ELF64 imports, `0`-bit `SEAM_P19` parity with Rust.
5. **Plane 5 — Pure Python 3.12 `-W error` Differential Oracle (`code/cycle_dom_verify.py`):** Zero third-party dependencies, `0`-bit `SEAM_P19` parity across all compiled planes.
6. **Data Model Calibration Snapshot:** [`data/cycle_domination_calibration.json`](data/cycle_domination_calibration.json) locked in [`data/MANIFEST.sha256`](data/MANIFEST.sha256).

## Reproducing All 5 Verification Planes

```bash
# 1. Pure Lean 4.36.0 choice-free formal proofs (13/13 theorems, [propext, Quot.sound])
(cd papers/cycle_domination_nikoghosyan/lean && lake build && lake env lean Main.lean && ./.lake/build/bin/cycle-dom-lean)

# 2. Mathlib4 v4.36.0 3-kernel Palomar companion (8/8 universal SimpleGraph theorems)
python3 -W error tests/palomar_audit.py --self-test --run-comparator \
  --package papers/cycle_domination_nikoghosyan/formalization

# 3. Zero-Crate Rust Ed. 2024 exact bitmask RCT & trap suite
cargo test --release --manifest-path papers/cycle_domination_nikoghosyan/rust/Cargo.toml
cargo run --release --manifest-path papers/cycle_domination_nikoghosyan/rust/Cargo.toml

# 4. Dual-compiler Freestanding C++20 oracle
g++ -std=c++20 -O3 -Wall -Wextra -Werror -Werror=deprecated -fsanitize=address,undefined \
  papers/cycle_domination_nikoghosyan/cpp/cycle_dom_oracle.cpp -o /tmp/p19_gxx && /tmp/p19_gxx

# 5. Pure Python 3.12 differential oracle
python3 -W error papers/cycle_domination_nikoghosyan/code/cycle_dom_verify.py --check-only
```
