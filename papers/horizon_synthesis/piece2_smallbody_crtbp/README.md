# Horizon Synthesis — Piece II: Triaxial Small-Body Proximity Operations, Extended-Body CRTBP Invariant Manifolds, and Bennu Touch-and-Go Guidance

**Hexagon Math Preprint:** [`hexagon:2612.02569`](https://hexagonmath.org/2612.02569) (`v1.13.2` Fix-and-Resubmit `v2` edition, `Hex 1.0`, `SHA-256: 5c7f2f0eb5b89222316ac04bf0d01b14438942233e167a33261a293d661f8a04`) · **Zenodo Preprint DOI:** [`10.5281/zenodo.25262946`](https://doi.org/10.5281/zenodo.25262946)

Synthesizes and elevates frozen clean-room working papers [`WP 032`](../../wp032_bennu_3body/) and [`WP 033`](../../wp033_halo_tag_guidance/) across **four zero-waiver verification planes**: self-contained closed-form **Pure Lean 4.36.0** (`12/12` zero-Mathlib choice-free theorems), zero-crate **Rust Edition 2024**, dual-compiler **Freestanding C++20 hardware-`<cfenv>`**, and **Python 3.12** differential reference.

## Files

| Path | Role |
|---|---|
| [`AUDIT_INTAKE.md`](AUDIT_INTAKE.md) | PRISMA 2020 4-stage systematic review flow (`37` primary sources `1843–2026`) & Governing-Equation First-Principles Derivation Matrix (`I27`) |
| [`paper/piece2_smallbody_crtbp.tex`](paper/piece2_smallbody_crtbp.tex) | Standalone APA Author–Year `LaTeX` monograph (`15 pp`, `natbib` + `apalike`, `6` Worked Examples, `5` Open Problems, `I28`–`I29` full-document jargon firewall clean; `0` warnings / `0` overfull / `0` underfull across `pdflatex+bibtex` & `lualatex`, packaged in Hexagon ZIP as `smallbody_crtbp_manifolds_tag.tex`) |
| [`paper/references.bib`](paper/references.bib) | Curated `37`-ref pure-ASCII primary BibTeX bibliography (`1843–2026`, `0` internal self-archive entries) |
| [`paper/piece2_smallbody_crtbp.pdf`](paper/piece2_smallbody_crtbp.pdf) | Compiled Zero-Unsafe `%PDF-1.4` monograph (`15 pp`, `0` `/ObjStm`, `0` `/OpenAction`, `0` local paths) with `3` visually audited standalone `%PDF-1.4` TikZ figures |
| [`paper/piece2_smallbody_crtbp.typ`](paper/piece2_smallbody_crtbp.typ) | Deterministic pure-ASCII Typst companion |
| [`arxiv/piece2-smallbody-crtbp-arxiv.tar.gz`](arxiv/piece2-smallbody-crtbp-arxiv.tar.gz) | Neutral `0/0` arXiv source bundle (standalone `pdflatex`-verified) |
| [`piece2_smallbody_crtbp.md`](piece2_smallbody_crtbp.md) | 1-to-1 reconciled GitHub Flavored Markdown mirror |
| [`lean/`](lean/) | **Pure Lean 4.36.0** end-to-end closed-form formal proof core (`12/12` theorems across `CoreMechanics.lean` & `ExtendedBodyTAG.lean`, `0 Classical.choice`, `0 sorryAx`, `0 Lean.ofReduceBool`; literal `#print axioms`: `[propext]` & `[propext, Quot.sound]`) |
| [`rust/`](rust/) | Zero-crate **Rust Edition 2024** verifier (`#![forbid(unsafe_code)]`, `6/6` gates + governing-equation differential tests, `SEAM_HS2 xor=0xc1c0b7e080be4472 fnv=0x23ea58cbd7b8d013`) |
| [`cpp/fenv_oracle.cpp`](cpp/fenv_oracle.cpp) | **Freestanding C++20** hardware-`<cfenv>` outward-interval oracle (`g++` = `clang++` = `ASan+UBSan`, `0` banned ELF64 symbols, 0-bit seam lock with Rust) |
| [`code/piece2_sim.py`](code/piece2_sim.py) | Zero-dependency Python 3.12 differential reference (`6/6` D/R/P gates + 2,000-step RK4 braking ODE check) |
| [`data/piece2_calibration.json`](data/piece2_calibration.json) | Live-emitted calibration table (`MANIFEST.sha256` verified) |

## Reproducibility

```bash
RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo test --release --manifest-path papers/horizon_synthesis/piece2_smallbody_crtbp/rust/Cargo.toml
cargo run --release --manifest-path papers/horizon_synthesis/piece2_smallbody_crtbp/rust/Cargo.toml
(cd papers/horizon_synthesis/piece2_smallbody_crtbp/lean && lake build && ./.lake/build/bin/hs2-smallbody-lean)
python3 -W error papers/horizon_synthesis/piece2_smallbody_crtbp/code/piece2_sim.py
sha256sum -c papers/horizon_synthesis/piece2_smallbody_crtbp/data/MANIFEST.sha256
```

## Resolved Audit Items (`v1.12.0`)

Resolves `NEG-W7`–`NEG-W14`, `NEG-W29`, and `NEG-W33` in place: equatorial oblateness–ellipticity reinforcement ($3C_{22} + J_2/2 = +0.02615$, $R_{\mathrm{eq,full}} = 1{,}000.97\text{ m}$), four-body barycentric winch-jam tension inversion ($+28.1\%$ retraction overload vs. $-21.0\%$ extension relief), exact $4k_s^2$ $L_4$ discriminant cancellation vs. $11:1$ passive anisotropy, extended-body collinear $L_2$ equilibrium ($F_x = 0 \implies L_y^* = 39.07\text{ m}$ at $103.8\text{ m}$ Didymos–Dimorphos clearance), safe $\tau/T = 0.750$ lunar-capture $W^u$ corridor (`+327.2 km` altitude, `8,814×` Floquet suppression), and kinetic-energy quadratic-drag TAG stopping depth $z_{\mathrm{stop}}\ln(1+2\chi)/(2\chi) = 11.51\text{ cm}$ at $\rho = 600\text{ kg/m}^3$ (`200/200` safe trials).
