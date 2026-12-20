# Horizon Synthesis — Piece III: Null-Cone Quantum Gravity, Hopf Spectral Zeta Determinants, and Hagedorn Nuclearity

**Release:** `v1.11.0` (`16 pp` Zero-Unsafe `%PDF-1.4` monograph, Hexagon Math submission-ready)

Constructively synthesizes and elevates frozen clean-room working papers [`WP 034`](../../wp034_null_cone_gravity/) and [`WP 035`](../../wp035_tuft_hagedorn_repair/) across **five zero-waiver verification planes**: zero-crate **Rust Edition 2024**, dual-compiler **Freestanding C++20 hardware-`<cfenv>`**, choice-free **Pure Lean 4.36.0** (`15/15` zero-Mathlib theorems, `0 Classical.choice`), first-party **`Morpheus-AutoProver`** (`24/24` `RatFunc` + `pi_iv`/`exp_iv` certificates), and **Python 3.12** differential reference.

## Files

| Path | Role |
|---|---|
| [`paper/piece3_nullcone_tuft_hagedorn.tex`](paper/piece3_nullcone_tuft_hagedorn.tex) | Canonical AMS `LaTeX` source (`16 pp`, `6` Worked Examples, `5` Open Research Frontiers, Appendix A Provenance; `0` warnings / `0` overfull / `0` underfull `max=0`, `pdflatex+bibtex` & `lualatex` clean, `POLICY.md §5.7` clean) |
| [`paper/references.bib`](paper/references.bib) | Curated `47`-entry pure-ASCII BibTeX bibliography (`1884–2026`, incl. crossed-product von Neumann gravity 2022–2026, zero-mode logarithmic black-hole entropy 2013–2025, QED $g-2$ & CODATA-2022 2017–2025, steady 3D Euler Beltrami tori 2012–2025) |
| [`paper/piece3_nullcone_tuft_hagedorn.pdf`](paper/piece3_nullcone_tuft_hagedorn.pdf) | Compiled Zero-Unsafe `%PDF-1.4` monograph (`16 pp`, `0` `/ObjStm`, `0` `/OpenAction`, `0` duplicate PDF keys, `0` local paths) with `3` visually audited standalone `%PDF-1.4` TikZ figures |
| [`paper/piece3_nullcone_tuft_hagedorn.typ`](paper/piece3_nullcone_tuft_hagedorn.typ) | Pure-ASCII deterministic Typst companion |
| [`arxiv/piece3-nullcone-tuft-hagedorn-arxiv.tar.gz`](arxiv/piece3-nullcone-tuft-hagedorn-arxiv.tar.gz) | Neutral `0/0` arXiv source bundle (standalone `pdflatex`-verified) |
| [`piece3_nullcone_tuft_hagedorn.md`](piece3_nullcone_tuft_hagedorn.md) | 1-to-1 reconciled GitHub Flavored Markdown mirror |
| [`AUDIT_INTAKE.md`](AUDIT_INTAKE.md) | Constructive claim-by-claim intake & five-plane elevation ledger |
| [`rust/`](rust/) | Zero-crate **Rust Edition 2024** verifier (`#![forbid(unsafe_code)]`, `5/5` suites + `qd212` + 36-step 106-bit CF-Kronecker + $L(p,1)$ Weyl density, seam `xor=0x484711f7759994b1`, `fnv=0x211523061b302435`) |
| [`cpp/fenv_oracle.cpp`](cpp/fenv_oracle.cpp) | **Freestanding C++20** hardware-`<cfenv>` outward-interval oracle (`g++` = `clang++` = `ASan+UBSan`, `0` banned ELF64 symbols, 0-bit seam lock with Rust) |
| [`lean/`](lean/) | **Pure Lean 4.36.0** choice-free zero-Mathlib proof core (`15/15` theorems, `0 Classical.choice`, `0 sorryAx`, `0 Lean.ofReduceBool`, literal `#print axioms`: `[propext]` & `[propext, Quot.sound]`) |
| [`../../../morpheus/proofs/horizon_hs3_nullcone_hagedorn.mph`](../../../morpheus/proofs/horizon_hs3_nullcone_hagedorn.mph) | First-party **`Morpheus-AutoProver`** LCF proof module (`24/24` `RatFunc` + `pi_iv`/`exp_iv` certificates compiled to TauCeti Lean 4.36.0) |
| [`code/piece3_sim.py`](code/piece3_sim.py) | Zero-dependency Python 3.12 differential reference (`5/5` D/P gates) |
| [`data/piece3_calibration.json`](data/piece3_calibration.json) | Live-emitted calibration table (`MANIFEST.sha256` verified) |

## Reproducibility

```bash
cargo test --release --manifest-path papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/rust/Cargo.toml
cargo run --release --manifest-path papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/rust/Cargo.toml
(cd papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/lean && lake build && ./.lake/build/bin/hs3-nullcone-lean)
cargo run --release --manifest-path morpheus/Cargo.toml -- check morpheus/proofs/horizon_hs3_nullcone_hagedorn.mph
python3 papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/code/piece3_sim.py
sha256sum -c papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/data/MANIFEST.sha256
```

## Core Contributions & Resolved Audit Items

Resolves `NEG-W19`–`NEG-W24` and `NEG-W28`–`NEG-W30` in place; establishes the universal $p$-bit dilogarithm cancellation cliff law (`53`/`106`/`212`-bit arithmetic vs. closed form through $s = 10^{77}$), **Theorem R1** (Schatten–Riesz gluing dichotomy & $r \ge 4$ cycle sign-inversion threshold), **Theorem G5** (constructive 36-step 106-bit continued-fraction Kronecker exhaustion universality to $1.11 \times 10^{-14}$), **Theorems R2–R3** (compact-resolvent Hagedorn nuclearity, $Z(\beta_H) = 1$, Stirling–Binet classification), the unified 4D Schwarzschild logarithmic entropy dictionary ($212/45 \to 106/45 \to 77/90 \to 167/90 \to 257/90$ & $151/45$), **Theorem G6** ($\mathrm{Gamma}(\alpha,\alpha)$ $59.18\%$ vs. $\mathrm{Beta}(\alpha,1)$ $26.86\%$ canonical dispersion bridge $(\alpha+2)^{-1/2}$), and exact $L(p,1)$/odd-sphere spectral zeta determinants plus the infinite smooth Clifford-torus Jacobi–Beltrami eigenform family on $S^3$.
