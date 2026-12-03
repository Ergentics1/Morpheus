# Paper #15 (`PC-VIII`): Complete `50/50` (`100.0%`) Unconditional Zero-GRH Closure of Totally Real Degree-8 Nauru Free-Core Fields

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24761753.svg)](https://doi.org/10.5281/zenodo.24761753)

- **Author:** Ergentics · **Release:** `v1.5.1` · **Hexagon Math:** [`hexagon:2612.00249v1`](https://hexagonmath.org/2612.00249v1) · **Palomar Registry:** [`PALOMAR-2026-12-03-000102`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000102&version=1) (`v1`, `81/81` 3-kernel theorems) · **License:** MIT (code & formal proofs) / CC BY 4.0 (manuscript & data)
- **Zenodo Preprint DOI (Standalone):** Version `v1.5.1`: [`10.5281/zenodo.24761753`](https://doi.org/10.5281/zenodo.24761753) · Concept DOI (all versions): [`10.5281/zenodo.24761752`](https://doi.org/10.5281/zenodo.24761752) (`isSupplementedBy` → Morpheus Repo Archive [`10.5281/zenodo.24727553`](https://doi.org/10.5281/zenodo.24727553))

Unites, reconciles, and independently re-verifies from zero shared caches both clean-room Hunter–Minkowski geometry-of-numbers tracks (`Track A`: `73`-slice degree-7 $E_6$ septic resolvents closing `8T48 = AGL_3(2) -> 48/50`; `Track B`: `62`-slice degree-8 $E_7$ direct enumeration + exact Cohen Algorithm 6.1.8 Zassenhaus Round-2 closing `AGL_3(2), A_8, S_8 -> 50/50 = 100.0%`), proving unconditionally without GRH that **zero totally real degree-8 Nauru free-core fields exist anywhere in mathematics**.

## Package Contents

- **Canonical Manuscript & Bundles:**
  - [`paper/complete_deg8_nauru_closure.pdf`](paper/complete_deg8_nauru_closure.pdf) — Zero-metadata compiled AMS LaTeX PDF (`4` vector TikZ figures in `paper/figures/`).
  - [`paper/complete_deg8_nauru_closure.tex`](paper/complete_deg8_nauru_closure.tex) & [`paper/references.bib`](paper/references.bib) — Canonical LaTeX source (`5` MSC 2020 codes, `10` keywords, `32` references).
  - [`arxiv/complete-deg8-nauru-closure-arxiv.tar.gz`](arxiv/complete-deg8-nauru-closure-arxiv.tar.gz) — Neutral `0/0` arXiv source bundle (includes `.bbl`).
  - [`complete_deg8_nauru_closure.md`](complete_deg8_nauru_closure.md) — 1-to-1 GitHub-Flavored Markdown mirror (`0` `CI-12` deprecated aliases).
- **Four Zero-Shared-Cache Verification Planes (`xor=0x7ab693534b346761`, `fnv=0x216cd4e20628575a`):**
  - **Plane 1 (Freestanding Zero-Heap Dual-Compiler C++20 Hardware-`FE_UPWARD`):** [`cpp/fenv_oracle.cpp`](cpp/fenv_oracle.cpp) (`C1`–`C6` + `--full-scan`, `0`-byte `g++` vs. `clang++` `diff -u`, `nm -u` zero-heap clean).
  - **Plane 2 (Zero-Crate `#![forbid(unsafe_code)]` Pure Rust):** [`rust/`](rust/) (`R1`–`R6`, `6/6` unit tests, software outward `f64::next_down`/`next_up`, exact Cohen Alg. 6.1.8 Round-2 on all `9` Track-1 + `13` Track-2 + `2*Q(zeta_17)^+` + `f_29737`).
  - **Plane 3 (Pure Python 3.12 stdlib):** [`code/complete_deg8_verify.py`](code/complete_deg8_verify.py) (`G1`–`G4`, `R1` `12/12`, `P1` `512`-trial `RCT-20`, `--check-only --no-figs`, TikZ PDF figure builder).
  - **Plane 4a (Live Zero-Mathlib Lean `4.36.0`):** [`lean/`](lean/) (`40/40` kernel-checked theorems `t01`–`t40`, `0 sorryAx`, `0 Lean.ofReduceBool`).
  - **Plane 4b (Isolated Mathlib4 `v4.36.0` Companion & Registered Palomar Package [`PALOMAR-2026-12-03-000102`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000102&version=1)):** [`../../formalization/`](../../formalization/) (`120` mapped Paper #15 theorems across all `5` `Tier F1` pillars — Hermite–Sylvester 1856, Hunter–Minkowski 1957, Dedekind–Frobenius Galois 1880 + Rabin + even-octic imprimitivity, Dedekind `p`-Maximality 1878 + Cramer + Stickelberger 1897 + `5` `NumberField.discr` certs, and Proposition 3.2 zero-index graded charpoly — `81/81` Palomar 3-kernel `lake comparator`) · [`../../FORMALIZATION_LEDGER.md`](../../FORMALIZATION_LEDGER.md) (`CI-14`, live `.olean` `Lean.collectAxioms` across all `160/160` Paper #15 theorems).
- **Immutable Data Model & Clean-Room Intakes:**
  - [`data/complete_deg8_calibration.json`](data/complete_deg8_calibration.json) & [`data/MANIFEST.sha256`](data/MANIFEST.sha256).
  - [`cleanroom/`](cleanroom/) — Verbatim unmodified clean-room `.typ` archives (`WP 095`, Track-1 Post-Hoc Synthesis, Track-2 Dual-Track Monograph) + [`cleanroom/README.md`](cleanroom/README.md).

## Quick Verification Commands

```bash
# Plane 3: Pure Python 3.12 stdlib verifier (6/6 gates)
python3 papers/complete_deg8_nauru_closure/code/complete_deg8_verify.py --check-only --no-figs

# Plane 2: Zero-crate Pure Rust verifier (6/6 tests + 6/6 live suites)
cargo test --release --manifest-path papers/complete_deg8_nauru_closure/rust/Cargo.toml
cargo run --release --manifest-path papers/complete_deg8_nauru_closure/rust/Cargo.toml

# Plane 1: Freestanding zero-heap C++20 hardware-FENV oracle (g++ & clang++)
g++ -O2 -std=c++20 -frounding-math -ffp-contract=off -Wall -Wextra -Werror \
  papers/complete_deg8_nauru_closure/cpp/fenv_oracle.cpp -o /tmp/pc8_gxx -lm && /tmp/pc8_gxx
# Optional full 62-slice deg-8 + 73-slice deg-7 zero-shared-cache rediscovery (~2-5 min):
# /tmp/pc8_gxx --full-scan

# Plane 4a: Live zero-Mathlib Lean 4.36.0 formal oracle (40/40 theorems, 0 sorryAx)
(cd papers/complete_deg8_nauru_closure/lean && lake build && .lake/build/bin/complete-deg8-lean)

# Plane 4b: Isolated Mathlib4 v4.36.0 companion, live Lean.collectAxioms (160/160), & Palomar 3-kernel comparator (81/81)
lake -d formalization exe cache get && lake -d formalization build
python3 tests/formalization_audit.py --self-test --live-lean
python3 tests/palomar_audit.py --self-test --run-comparator
```
