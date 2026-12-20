# Paper #18 — Cross-Domain Horizon Meta-Analysis & Governing-Equation Retrospective (`v1.13.1`)

**Title:** *Hopf Gauge Mechanics, Multipole Equilibria, and Horizon Nuclearity: Meta-Analysis and Retrospective*  
**Author:** Ergentics  
**Slug:** `horizon-dynamics-meta-analysis`  
**Preprint:** [`hexagon:2612.04851`](https://hexagonmath.org/2612.04851) (`Hex 1.0`, `SHA-256: 1088c99e1a4301162fa12fca8a2c20ade4911c6a64e37619a20d06f011d63955`)  
**Companion Monographs Synthesized:**
1. **Domain I (`piece1-propulsion-hardware`):** [`hexagon:2612.00613v1`](https://hexagonmath.org/2612.00613v1) · Zenodo [`10.5281/zenodo.24955001`](https://doi.org/10.5281/zenodo.24955001)
2. **Domain II (`piece2-smallbody-crtbp`):** [`hexagon:2612.02569`](https://hexagonmath.org/2612.02569) · Zenodo [`10.5281/zenodo.25262946`](https://doi.org/10.5281/zenodo.25262946)
3. **Domain III (`piece3-nullcone-tuft-hagedorn`):** [`hexagon:2612.04789`](https://hexagonmath.org/2612.04789)

---

## Workspace Layout & Verification Planes

- **PRISMA 2020 & Governing-Equation Derivation Matrix:** [`AUDIT_INTAKE.md`](AUDIT_INTAKE.md) (`118 -> 97 -> 75 -> 60` literature records; `18`-system balanced `6 × 3` governing-equation cohort `S01`–`S18`; `24`-item self-contained discrepancy catalog `D01`–`D24`).
- **Standalone `20 pp` APA Author–Year `%PDF-1.4` Monograph:** [`paper/horizon_dynamics_meta_analysis.pdf`](paper/horizon_dynamics_meta_analysis.pdf) ([`paper/horizon_dynamics_meta_analysis.tex`](paper/horizon_dynamics_meta_analysis.tex), [`paper/references.bib`](paper/references.bib), [`paper/horizon_dynamics_meta_analysis.typ`](paper/horizon_dynamics_meta_analysis.typ), [`horizon_dynamics_meta_analysis.md`](horizon_dynamics_meta_analysis.md)), plus neutral `0/0` source bundle [`arxiv/horizon-dynamics-meta-analysis-arxiv.tar.gz`](arxiv/horizon-dynamics-meta-analysis-arxiv.tar.gz).
- **Pure Lean 4.36.0 Closed-Form Formalization (`0` Mathlib, `0 Classical.choice`, `0 sorryAx`):** [`lean/`](lean/) — `12/12` universally quantified theorems across [`CrossDomainHopfMechanics.lean`](lean/HorizonMetaAnalysis/CrossDomainHopfMechanics.lean) and [`AsymptoticsAndMetaAnalysis.lean`](lean/HorizonMetaAnalysis/AsymptoticsAndMetaAnalysis.lean) verified via live `#print axioms` (`[propext, Quot.sound]` only).
- **Zero-Crate Rust Edition 2024 Governing-Equation & Meta-Analysis Engine:** [`rust/`](rust/) — `#![forbid(unsafe_code)]`, `18/18` live ODE/quadrature/root-finding/operator systems, `6/6` `R1` adversarial fault traps, 106-bit Dekker–Knuth `Dd106`, two-regime Lagrange–Cochran pairwise $Q$ (`0` rational shift error & `1.304e-8` `53`-bit non-dyadic storage quantization at $c = 2^{30}$), DerSimonian–Laird $\hat{\tau}_{\mathrm{DL}}^2$ & $I^2$, and `1,600`-trial stratified ANOVA permutation replay (`SEAM_P18 trials=1600 p_exceed=0 xor=0xa72ccd32947d1178 fnv=0x604d725ffe0a046d`).
- **Freestanding ISO C++20 `<cfenv>` Outward-Interval & Seam Oracle:** [`cpp/fenv_oracle.cpp`](cpp/fenv_oracle.cpp) — dual-compiler (`g++`/`clang++` + live `ASan+UBSan`), `0` banned ELF64 imports, `0`-bit `SplitMix64` seam parity with Rust.
- **Data Model Calibration Snapshot:** [`data/horizon_dynamics_meta_analysis_calibration.json`](data/horizon_dynamics_meta_analysis_calibration.json) locked in [`data/MANIFEST.sha256`](data/MANIFEST.sha256).

## Reproducing All Verification Checks

```bash
# 1. Pure Lean 4.36.0 choice-free formal proofs (12/12 theorems, [propext, Quot.sound])
(cd papers/horizon_dynamics_meta_analysis/lean && lake build && ./.lake/build/bin/horizon-meta-lean)

# 2. Zero-Crate Rust Ed. 2024 governing-equation & meta-analysis suite
cargo test --release --manifest-path papers/horizon_dynamics_meta_analysis/rust/Cargo.toml
cargo run --release --manifest-path papers/horizon_dynamics_meta_analysis/rust/Cargo.toml

# 3. Dual-compiler Freestanding C++20 <cfenv> interval & 0-bit seam oracle
g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic -Werror -Werror=deprecated -frounding-math \
  papers/horizon_dynamics_meta_analysis/cpp/fenv_oracle.cpp -o /tmp/p18_fenv && /tmp/p18_fenv
```
