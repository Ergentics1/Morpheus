# Null-Cone Quantum Gravity, Hopf Spectral Zeta Determinants, and Hagedorn Nuclearity (`HS-III`)

**Author:** Ashton Wilson (Ergentics, LLC) · **Rights:** © 2026 Ergentics, LLC. All rights reserved.  
**Hexagon Math Preprint:** [`hexagon:2612.04789`](https://hexagonmath.org/2612.04789) (`Hex 1.0` license, `v1.17.1` Hexagon ZIP `SHA-256: 82ee4674607b0a51e259d64136c059d5bec64d127db70ff04a4b19d8466ba8b4`) · **Zenodo Preprint DOI:** [`10.5281/zenodo.25577611`](https://doi.org/10.5281/zenodo.25577611) (Concept DOI [`10.5281/zenodo.25577610`](https://doi.org/10.5281/zenodo.25577610)) · **Release:** `v1.17.1` (Full-Strength Closed-Form Resolutions of Referee Notes (1)–(5) & Open Problems 1–5, `NEG-E40` Table 1 & Machin/IEEE-53 Critical Audit, `39/39` Choice-Free Pure Lean 4 + `10/10` Mathlib4 Palomar 3-Kernel Companion, APA Author–Year Zero-Unsafe `%PDF-1.4` monograph, standalone `nullcone_hopf_hagedorn.tex`)

Constructively synthesizes and elevates frozen cleanroom working papers [`WP 034`](../../wp034_null_cone_gravity/) and [`WP 035`](../../wp035_tuft_hagedorn_repair/) with **end-to-end closed-form Pure Lean 4.36.0 formalization** (`39/39` modular zero-Mathlib theorems across `HS3NullConeHagedorn/{CoreAlgebra,SpectralHagedorn,ErrataClosedForms,IEEE53MachinBounds}.lean`, `0 Classical.choice`), an isolated **Mathlib4 `v4.36.0` Palomar 3-Kernel companion** (`formalization/`, `10/10` real-analysis/calculus/series theorems over `ℝ`), and multi-plane numerical verification across zero-crate **Rust Edition 2024** (`6/6` suites + all-5-row Table 1 checks, `0`-bit dual seam lock), dual-compiler **Freestanding C++20 hardware-`<cfenv>`**, first-party **`Morpheus-AutoProver`** (`L4_Sealed`, `36/36` proofs), and **Python 3.12** differential reference.

## Files

| Path | Role |
|---|---|
| [`paper/piece3_nullcone_tuft_hagedorn.tex`](paper/piece3_nullcone_tuft_hagedorn.tex) | Canonical APA Author–Year AMS `LaTeX` source (`Ashton Wilson`, `Ergentics, LLC`, `natbib` `round,authoryear` + `apalike`, full-strength resolutions of Referee Notes (1)–(5) & Open Problems 1–5, all 5 Table 1 rows certified, `0` jargon/license/injection leaks across `I01`–`I40`; packaged in Hexagon ZIP as standalone `nullcone_hopf_hagedorn.tex`) |
| [`paper/references.bib`](paper/references.bib) | Curated `57`-entry pure-ASCII primary mathematical physics, spectral geometry, fluid stability, & numerical analysis bibliography (`1884–2026`, `0` internal archive self-citations, `0` unused entries) |
| [`paper/piece3_nullcone_tuft_hagedorn.pdf`](paper/piece3_nullcone_tuft_hagedorn.pdf) | Compiled Zero-Unsafe `%PDF-1.4` monograph (`18` balanced pages, `0` `/ObjStm`, `0` `/Type3`, `0` transparency, `0` warnings / `0` overfull / `0` underfull across `pdflatex+bibtex` and `lualatex`) with `3` visually audited standalone `%PDF-1.4` TikZ figures (`fig1_dilog_dd_and_thm_g5`, `fig2_hopf_spectral_zeta_and_lens`, `fig3_hagedorn_g6_bridge`) |
| [`paper/piece3_nullcone_tuft_hagedorn.typ`](paper/piece3_nullcone_tuft_hagedorn.typ) | Pure-ASCII deterministic Typst companion (`v1.17.1`) |
| [`arxiv/piece3-nullcone-tuft-hagedorn-arxiv.tar.gz`](arxiv/piece3-nullcone-tuft-hagedorn-arxiv.tar.gz) | Neutral `0/0` arXiv source bundle (standalone `pdflatex`-verified) |
| [`piece3_nullcone_tuft_hagedorn.md`](piece3_nullcone_tuft_hagedorn.md) | 1-to-1 reconciled GitHub Flavored Markdown mirror (`v1.17.1`) |
| [`AUDIT_INTAKE.md`](AUDIT_INTAKE.md) | PRISMA 2020 systematic literature ledger (`93 -> 81 -> 70 -> 57` primary sources), Governing-Equation First-Principles Derivation Matrix (`G-01`–`G-05`), Primary/Cross-List Subjects & Cross-Links (`I39`), Full-Strength Errata Verification Trail (`NEG-E38`, `NEG-E39`, `NEG-E40`), & Palomar `I30` Disclosure |
| [`lean/`](lean/) | **Self-Contained Closed-Form Pure Lean 4.36.0 Formalization** (`39/39` universal zero-Mathlib theorems across [`CoreAlgebra.lean`](lean/HS3NullConeHagedorn/CoreAlgebra.lean), [`SpectralHagedorn.lean`](lean/HS3NullConeHagedorn/SpectralHagedorn.lean), [`ErrataClosedForms.lean`](lean/HS3NullConeHagedorn/ErrataClosedForms.lean), & [`IEEE53MachinBounds.lean`](lean/HS3NullConeHagedorn/IEEE53MachinBounds.lean): `12` zero-axiom, `3` `[propext]`, `24` `[propext, Quot.sound]`, `0 Classical.choice`, `0 sorryAx`, `0 Lean.ofReduceBool`) |
| [`formalization/`](formalization/) | **Isolated Mathlib4 `v4.36.0` Palomar 3-Kernel Companion** (`10/10` real-analysis/calculus/series theorems over `ℝ`, live-accepted by `Lean 4.36.0 + nanoda_bin + con-ron` inside `bwrap` and dual-language Gate `F8`, `0 sorryAx`, literal `[propext, Classical.choice, Quot.sound]`) |
| [`rust/`](rust/) | Zero-crate **Rust Edition 2024** verifier (`#![forbid(unsafe_code, deprecated, non_ascii_idents)]`, `6/6` suites incl. Suite `D6` for Notes (1)–(5), Open Problems 1–5, all 5 Table 1 rows, all 15 $L(p,q)$ determinants, & `NEG-E39`/`NEG-E40` guards in [`rust/tests/verify_hs3.rs`](rust/tests/verify_hs3.rs), seams `SEAM_HS3 xor=0x484711f7759994b1 fnv=0x211523061b302435` & `SEAM_HS3_D6 xor=0x83b2ef433101f190 fnv=0x4cce9760cb79ff29`) |
| [`cpp/fenv_oracle.cpp`](cpp/fenv_oracle.cpp) | **Freestanding C++20** hardware-`<cfenv>` outward-interval oracle (`g++` = `clang++` = `ASan+UBSan`, `0` banned ELF64 symbols, all 5 Table 1 rows, `0`-bit dual seam lock with Rust across `SEAM_HS3` & `SEAM_HS3_D6`) |
| [`../../../morpheus/proofs/horizon_hs3_nullcone_hagedorn.mph`](../../../morpheus/proofs/horizon_hs3_nullcone_hagedorn.mph) | First-party **`Morpheus-AutoProver`** `L4_Sealed` proof module (`author = "Ashton Wilson"`, `36/36` `RatFunc` + `pi_iv`/`exp_iv` certificates compiled to Lean 4.36.0) |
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
