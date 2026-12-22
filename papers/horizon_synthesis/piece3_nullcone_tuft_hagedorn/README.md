# Null-Cone Quantum Gravity, Hopf Spectral Zeta Determinants, and Hagedorn Nuclearity (`HS-III`)

**Author:** Ashton Wilson (Ergentics, LLC) · **Rights:** © 2026 Ergentics, LLC. All rights reserved.  
**Hexagon Math Preprint:** [`hexagon:2612.04789`](https://hexagonmath.org/2612.04789) (`Hex 1.0` license) · **Release:** `v1.16.1` (APA Author–Year Zero-Unsafe `%PDF-1.4` monograph, Full-Document Jargon & License Firewall `I28`–`I33` clean, standalone `nullcone_hopf_hagedorn.tex`)

Constructively synthesizes and elevates frozen cleanroom working papers [`WP 034`](../../wp034_null_cone_gravity/) and [`WP 035`](../../wp035_tuft_hagedorn_repair/) with **end-to-end closed-form Pure Lean 4.36.0 formalization** (`12/12` modular zero-Mathlib theorems across `HS3NullConeHagedorn/{CoreAlgebra,SpectralHagedorn}.lean`, `0 Classical.choice`) and multi-plane numerical verification across zero-crate **Rust Edition 2024**, dual-compiler **Freestanding C++20 hardware-`<cfenv>`**, first-party **`Morpheus-AutoProver`** (`24/24` certificates), and **Python 3.12** differential reference.

## Files

| Path | Role |
|---|---|
| [`paper/piece3_nullcone_tuft_hagedorn.tex`](paper/piece3_nullcone_tuft_hagedorn.tex) | Canonical APA Author–Year AMS `LaTeX` source (`Ashton Wilson`, `Ergentics, LLC`, `natbib` `round,authoryear` + `apalike`, `6` Worked Examples, `5` Open Problems, Peralta-Salas & Slobodeanu 2023 attribution, exact Theorem 3.2 convergent bound, qualified Proposition 2.1 half-ULP proof, witness-scoped Theorem 4.1(2), conditional Hagedorn Schwarzschild framing in §4.2, self-contained Prop. 5.1 spectral determinants, `0` jargon/license leaks across `I28`–`I33`; packaged in Hexagon ZIP as standalone `nullcone_hopf_hagedorn.tex`) |
| [`paper/references.bib`](paper/references.bib) | Curated `43`-entry pure-ASCII primary mathematical physics & numerical analysis bibliography (`1884–2026`, incl. `peraltasalas2023`, `0` internal archive self-citations, `0` unused entries) |
| [`paper/piece3_nullcone_tuft_hagedorn.pdf`](paper/piece3_nullcone_tuft_hagedorn.pdf) | Compiled Zero-Unsafe `%PDF-1.4` monograph (`19` balanced pages, `0` `/ObjStm`, `0` `/Type3`, `0` transparency, `0` warnings / `0` overfull / `0` underfull across `pdflatex+bibtex` and `lualatex`) with `3` visually audited standalone `%PDF-1.4` TikZ figures (`fig1_dilog_dd_and_thm_g5`, `fig2_hopf_spectral_zeta_and_lens`, `fig3_hagedorn_g6_bridge`) |
| [`paper/piece3_nullcone_tuft_hagedorn.typ`](paper/piece3_nullcone_tuft_hagedorn.typ) | Pure-ASCII deterministic Typst companion |
| [`arxiv/piece3-nullcone-tuft-hagedorn-arxiv.tar.gz`](arxiv/piece3-nullcone-tuft-hagedorn-arxiv.tar.gz) | Neutral `0/0` arXiv source bundle (standalone `pdflatex`-verified) |
| [`piece3_nullcone_tuft_hagedorn.md`](piece3_nullcone_tuft_hagedorn.md) | 1-to-1 reconciled GitHub Flavored Markdown mirror |
| [`AUDIT_INTAKE.md`](AUDIT_INTAKE.md) | PRISMA 2020 systematic literature ledger (`75 -> 67 -> 56 -> 43` primary sources), Governing-Equation First-Principles Derivation Matrix (`G-01`–`G-07`), and Hexagon v3 Referee Audit Trail (`NEG-E38`) |
| [`lean/`](lean/) | **Self-Contained Closed-Form Pure Lean 4.36.0 Formalization** (`12/12` universal zero-Mathlib theorems across [`CoreAlgebra.lean`](lean/HS3NullConeHagedorn/CoreAlgebra.lean) & [`SpectralHagedorn.lean`](lean/HS3NullConeHagedorn/SpectralHagedorn.lean): constructive rational field `QVal` + Bernoulli $B_2$ cancellation, Euler–Montmort derangements, non-commutative associative ring resolvents, $r \ge 4$ iff cycle dilution, $M$-step projection trajectories, Pell continued-fraction contraction, Hagedorn witness telescoping & Seeley–DeWitt shifts, closed-form Gamma/Beta moments, polynomial differential ring `PolyZ` ($\mathbb{Z}[y]$) & closed-form binomial Jacobi–Beltrami family $\forall m \ge 1$, and $L(p,1)$ $\mathbb{Z}_p$-character partitions; `0 Classical.choice`, `0 sorryAx`, `0 Lean.ofReduceBool`) |
| [`rust/`](rust/) | Zero-crate **Rust Edition 2024** verifier (`#![forbid(unsafe_code)]`, `5/5` suites + `qd212` + 36-step 106-bit CF-Kronecker + $L(p,1)$ Weyl density & Euler–Maclaurin/Cheeger–Müller torsion + truncated-Gamma moments + $S^5$ 1-form vs 2-form torsion in [`rust/tests/verify_hs3.rs`](rust/tests/verify_hs3.rs), seam `xor=0x484711f7759994b1`, `fnv=0x211523061b302435`) |
| [`cpp/fenv_oracle.cpp`](cpp/fenv_oracle.cpp) | **Freestanding C++20** hardware-`<cfenv>` outward-interval oracle (`g++` = `clang++` = `ASan+UBSan`, `0` banned ELF64 symbols, 0-bit seam lock with Rust) |
| [`../../../morpheus/proofs/horizon_hs3_nullcone_hagedorn.mph`](../../../morpheus/proofs/horizon_hs3_nullcone_hagedorn.mph) | First-party **`Morpheus-AutoProver`** LCF proof module (`24/24` `RatFunc` + `pi_iv`/`exp_iv` certificates compiled to TauCeti Lean 4.36.0) |
| [`code/piece3_sim.py`](code/piece3_sim.py) | Zero-dependency Python 3.12 differential reference (`5/5` D/P gates) |
| [`data/piece3_calibration.json`](data/piece3_calibration.json) | Live-emitted calibration table (`MANIFEST.sha256` verified) |

## Reproducibility

```bash
cargo test --release --manifest-path papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/rust/Cargo.toml
cargo run --release --manifest-path papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/rust/Cargo.toml
env -C papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/lean lake build
./papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/lean/.lake/build/bin/hs3-nullcone-lean
cargo run --release --manifest-path morpheus/Cargo.toml -- check morpheus/proofs/horizon_hs3_nullcone_hagedorn.mph
python3 papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/code/piece3_sim.py
sha256sum -c papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/data/MANIFEST.sha256
```
