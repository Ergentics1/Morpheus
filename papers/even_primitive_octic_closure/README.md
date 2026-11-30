# Paper #13 (`PC-VII`): Even-Primitive Octic Closure, Fejér-Modulated Zero-Tail Bochner Compression, and Portfolio Synthesis

Canonical research package for **Morpheus Paper #13 (`PC-VII`, Release `v1.3.0`)**.

## Contents

- **Manuscript & Bundles:**
  - [`paper/even_primitive_octic_closure.pdf`](paper/even_primitive_octic_closure.pdf) — Compiled publication PDF (zero local-path metadata, strictly `5` MSC 2020 codes)
  - [`paper/even_primitive_octic_closure.tex`](paper/even_primitive_octic_closure.tex) & [`paper/references.bib`](paper/references.bib) — Canonical `amsart` source citing Paper #01 at [`hexagon:2611.01373v1`](https://hexagonmath.org/2611.01373v1)
  - [`paper/figures/`](paper/figures/) — Four zero-metadata vector TikZ PDF figures (`fig1`–`fig4`)
  - [`even_primitive_octic_closure.md`](even_primitive_octic_closure.md) — Synchronized GitHub-Flavored Markdown mirror
  - [`arxiv/even-primitive-octic-closure-arxiv.tar.gz`](arxiv/even-primitive-octic-closure-arxiv.tar.gz) — Neutral `0/0` arXiv source bundle (includes `.bbl`)
- **Four Zero-Shared-Cache Verification Planes (Code Model, MIT License):**
  - **Plane 1 (Pure Python 3.12 stdlib):** [`code/even_primitive_octic_verify.py`](code/even_primitive_octic_verify.py) (`9/9` gates, `20/20` SWE-sweep, `SplitMix64` RCT-16/RCT-17)
  - **Plane 2 (Zero-Crate Pure Rust):** [`rust/`](rust/) (`7/7` suites, `8/8` release unit tests, full $\mathrm{AGL}_3(2)$ construction & `225` Sylow-$2$ census)
  - **Plane 3 (Freestanding Zero-Heap Hardware-`FENV` C++20):** [`cpp/fenv_oracle.cpp`](cpp/fenv_oracle.cpp) (`7/7` gates, `58/58` sparse Zero-Tail certificates across $Q_{\max} = 400{,}000$, `g++` $\equiv$ `clang++`, `0` heap symbols)
  - **Plane 4 (Live Lean `4.36.0` Formal Oracle):** [`lean/`](lean/) (`25/25` kernel-checked theorems, `#print axioms` on all `25`, `0 sorryAx`, `0 Lean.ofReduceBool`)
- **Checksummed Calibration Artifact (Data Model, CC BY 4.0):**
  - [`data/even_primitive_octic_calibration.json`](data/even_primitive_octic_calibration.json) & [`data/MANIFEST.sha256`](data/MANIFEST.sha256)

## Reproduce Locally

```bash
# Plane 1: Pure Python 3.12 stdlib (zero external dependencies)
python3 papers/even_primitive_octic_closure/code/even_primitive_octic_verify.py --check-only --no-figs

# Plane 2: Zero-crate Pure Rust
cargo test --release --manifest-path papers/even_primitive_octic_closure/rust/Cargo.toml
cargo run --release --manifest-path papers/even_primitive_octic_closure/rust/Cargo.toml

# Plane 3: Dual-compiler freestanding zero-heap Hardware-FENV C++20
g++     -O2 -std=c++20 -frounding-math -ffp-contract=off -Wall -Wextra -Werror papers/even_primitive_octic_closure/cpp/fenv_oracle.cpp -o /tmp/pc7_gxx -lm
clang++ -O2 -std=c++20 -frounding-math -ffp-contract=off -Wall -Wextra -Werror papers/even_primitive_octic_closure/cpp/fenv_oracle.cpp -o /tmp/pc7_clang -lm
diff -u <(/tmp/pc7_gxx) <(/tmp/pc7_clang)

# Plane 4: Live Lean 4.36.0 formal oracle
(cd papers/even_primitive_octic_closure/lean && lake build && .lake/build/bin/even-primitive-octic-lean)
```
