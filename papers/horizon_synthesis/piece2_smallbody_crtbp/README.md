# Horizon Synthesis — Piece II: Triaxial Small-Body Gravity, Extended-Body CRTBP Equilibria, Cislunar Halo Manifolds, and Bennu Touch-and-Go Guidance

**Author:** Ashton Wilson (Ergentics, LLC) · **Copyright:** © 2026 Ergentics, LLC. All rights reserved. · **Hexagon Math Preprint:** [`hexagon:2612.02569v1`](https://hexagonmath.org/2612.02569v1) (live published `v1.13.5` edition, `Hex 1.0`, `SHA-256: cce470f979163ecdd684a309654b6273ce0b151360254cb2d23c9afb41424557`) · **Zenodo Preprint DOI:** [`10.5281/zenodo.25262946`](https://doi.org/10.5281/zenodo.25262946)

Synthesizes and elevates frozen clean-room working papers [`WP 032`](../../wp032_bennu_3body/) and [`WP 033`](../../wp033_halo_tag_guidance/) across **five zero-waiver verification planes**: self-contained closed-form **Pure Lean 4.36.0** (`12/12` zero-Mathlib choice-free theorems), isolated **Mathlib4 `v4.36.0` + Palomar 3-Kernel** (`10/10` real-analysis/calculus/matrix/ODE theorems over `ℝ`), zero-crate **Rust Edition 2024**, dual-compiler **Freestanding C++20 hardware-`<cfenv>`**, and **Python 3.12** differential reference.

## Files

| Path | Role |
|---|---|
| [`AUDIT_INTAKE.md`](AUDIT_INTAKE.md) | PRISMA 2020 4-stage systematic review flow (`43` primary sources `1829–2026`), Governing-Equation First-Principles Derivation Matrix (`I27`), Palomar 3-Kernel Disclosure (`I30`), Primary/Cross-List Subjects & Cross-Links (`I39`), and `§4` Hexagon Referee Critical Back-and-Forth Triage Log (`v1 -> v2 -> v3`) |
| [`paper/piece2_smallbody_crtbp.tex`](paper/piece2_smallbody_crtbp.tex) | Standalone APA 7th Author–Year `LaTeX` monograph (`17 pp`, `natbib` + `apalike`, `6` Worked Examples, `5` Open Problems, `I28`–`I31` full-document jargon/license/rights firewall clean; `0` warnings / `0` overfull / `0` underfull across `pdflatex+bibtex` & `lualatex`, packaged in Hexagon ZIP as `smallbody_crtbp_manifolds_tag.tex`) |
| [`paper/references.bib`](paper/references.bib) | Curated `43`-ref pure-ASCII primary BibTeX bibliography (`1829–2026`, `0` internal self-archive entries) |
| [`paper/piece2_smallbody_crtbp.pdf`](paper/piece2_smallbody_crtbp.pdf) | Compiled Zero-Unsafe `%PDF-1.4` monograph (`17 pp`, `0` `/ObjStm`, `0` `/OpenAction`, `0` local paths) with `3` visually audited standalone `%PDF-1.4` TikZ vector figures |
| [`paper/piece2_smallbody_crtbp.typ`](paper/piece2_smallbody_crtbp.typ) | Deterministic pure-ASCII Typst companion (`Copyright (c) 2026 Ergentics, LLC. All rights reserved.`, zero license bleed) |
| [`arxiv/piece2-smallbody-crtbp-arxiv.tar.gz`](arxiv/piece2-smallbody-crtbp-arxiv.tar.gz) | Neutral `0/0` arXiv source bundle (standalone `pdflatex`-verified) |
| [`piece2_smallbody_crtbp.md`](piece2_smallbody_crtbp.md) | 1-to-1 reconciled GitHub Flavored Markdown mirror |
| [`lean/`](lean/) | **Pure Lean 4.36.0** end-to-end closed-form formal proof core (`12/12` theorems across `CoreMechanics.lean` & `ExtendedBodyTAG.lean`, `0 Classical.choice`, `0 sorryAx`, `0 Lean.ofReduceBool`; literal `#print axioms`: `[propext, Quot.sound]` across all `12/12` theorems) |
| [`formalization/`](formalization/) | **Mathlib4 `v4.36.0` + Palomar 3-Kernel** companion (`MorpheusHS2`: `10/10` universal `ℝ` theorems across [`TriaxialTetherL4Real.lean`](formalization/MorpheusHS2/TriaxialTetherL4Real.lean) & [`ExtendedL2SymplecticTAGReal.lean`](formalization/MorpheusHS2/ExtendedL2SymplecticTAGReal.lean), `lake comparator` `Lean 4.36.0 + nanoda_bin + con-ron` inside `bwrap --clearenv --unshare-net`, live Gate `F8` clean, `0 sorryAx`) |
| [`rust/`](rust/) | Zero-crate **Rust Edition 2024** verifier (`#![forbid(unsafe_code)]`, `6/6` gates + governing-equation differential tests, `SEAM_HS2 xor=0xc1c0b7e080be5a6d fnv=0x5549ea51ea688ae2`) |
| [`cpp/fenv_oracle.cpp`](cpp/fenv_oracle.cpp) | **Freestanding C++20** hardware-`<cfenv>` outward-interval oracle (`g++` = `clang++` = `ASan+UBSan`, `0` banned ELF64 symbols, 0-bit seam lock with Rust) |
| [`code/piece2_sim.py`](code/piece2_sim.py) | Zero-dependency Python 3.12 differential reference (`6/6` D/R/P gates + converged `dt_w = 0.0005` `W^u` scan + 2,000-step RK4 braking ODE check) |
| [`data/piece2_calibration.json`](data/piece2_calibration.json) | Live-emitted calibration table (`schema_version 1.3.0`, `MANIFEST.sha256` verified) |

## Reproducibility

```bash
RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo test --release --manifest-path papers/horizon_synthesis/piece2_smallbody_crtbp/rust/Cargo.toml
cargo run --release --manifest-path papers/horizon_synthesis/piece2_smallbody_crtbp/rust/Cargo.toml
(cd papers/horizon_synthesis/piece2_smallbody_crtbp/lean && lake build && ./.lake/build/bin/hs2-smallbody-lean)
python3 -W error tests/palomar_audit.py --run-comparator --package papers/horizon_synthesis/piece2_smallbody_crtbp/formalization
python3 -W error papers/horizon_synthesis/piece2_smallbody_crtbp/code/piece2_sim.py
sha256sum -c papers/horizon_synthesis/piece2_smallbody_crtbp/data/MANIFEST.sha256
```

## Resolved Audit Items (`v1.13.5`)

Resolves `NEG-W7`–`NEG-W14`, `NEG-W29`, `NEG-W33`, `NEG-E32`, `NEG-E34`, and `NEG-E35` in place: Kaula-unnormalized equatorial oblateness–ellipticity reinforcement from Scheeres et al. (2016, Table 3, $R_0 = 245.887\text{ m}$: $J_2 = 0.039156, C_{22} = 0.003756 \implies c_{\mathrm{eq}} = 3C_{22} + J_2/2 = +0.030846$, $8.287\times$ SRP at $600\text{ m}$, $R_{\mathrm{eq,full}} = 1{,}001.66\text{ m}$), four-body barycentric winch-jam tension inversion ($+28.1\%$ retraction overload vs. $-21.0\%$ extension relief), exact $4k_s^2$ $L_4$ discriminant cancellation vs. general axis-aligned passive planar quadrupole destabilization ($\delta U_{yy}^{(2)} > 0$) and equal-moment $11:1$ diagonal anisotropy, extended-body collinear $L_2$ equilibrium ($F_x = 0 \implies L_y^* = 39.07\text{ m}$ at $103.8\text{ m}$ Didymos–Dimorphos clearance), converged point-mass 42-ODE Halo $W^u$ phase selectivity ($\Delta t = 5\times 10^{-4}\text{ TU}$, $\max|\Delta C_J| = 1.38\times 10^{-5}$: $\tau = 0$ impact $1{,}051.0\text{ km}$ vs. non-impacting $\tau/T = 0.750$ lunar flyby at $+330.1\text{ km}$ altitude, $C_J < C_{L_2}$, $\Delta v_{L_2} = 11.43\text{ m/s}$ to close the $L_2$ Hill portal, $8{,}814\times$ Floquet suppression), fluidized Bennu TAG specialization of the Poncelet–Clark–Behringer stopping-depth law $z_{\mathrm{stop}}\ln(1+2\chi)/(2\chi) = 11.51\text{ cm}$ at $\rho = 600\text{ kg/m}^3$ (`200/200` safe trials, $18.81\text{ m}$ Coriolis drift), `Ergentics, LLC` affiliation & `© 2026 Ergentics, LLC. All rights reserved.` retention, and `.typ` zero-license-bleed enforcement (`B15`–`B18` & `I31`).
