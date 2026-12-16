# Horizon Synthesis — Piece II: Triaxial Small-Body Proximity Operations, Extended-Body CRTBP Invariant Manifolds, and Bennu Touch-and-Go Guidance

**Hexagon Math Preprint:** [`hexagon:2612.02569`](https://hexagonmath.org/2612.02569) (`v1.10.2`, Hexagon compiled PDF SHA-256 `654172fc16566f5d5cf178197a03362d5ba91be903a51b3f95252ff76faec053`) · **Zenodo Preprint DOI:** [`10.5281/zenodo.25262946`](https://doi.org/10.5281/zenodo.25262946)

Synthesizes and reconciles frozen clean-room working papers [`WP 032`](../../wp032_bennu_3body/) and [`WP 033`](../../wp033_halo_tag_guidance/) across **four zero-waiver verification planes**: zero-crate **Rust Edition 2024**, dual-compiler **Freestanding C++20 hardware-`<cfenv>`**, **Pure Lean 4.36.0** (`12/12` zero-Mathlib theorems), and **Python 3.12** differential reference.

## Files

| Path | Role |
|---|---|
| [`paper/piece2_smallbody_crtbp.tex`](paper/piece2_smallbody_crtbp.tex) | Canonical AMS `LaTeX` source (`11 pp`, `6` Worked Examples, `5` Open Research Frontiers, Appendix A Provenance; `0` warnings / `0` overfull / `0` underfull `max=0`, `pdflatex+bibtex` & `lualatex` clean, `POLICY.md §5.7` clean) |
| [`paper/references.bib`](paper/references.bib) | Curated `38`-ref pure-ASCII BibTeX bibliography (`1843–2026`, incl. OSIRIS-REx returned sample 2024–2025, DART/Dimorphos/Hera 2024–2026, cislunar Halo/MPC 2017–2025, asteroid MPC 2026) |
| [`paper/piece2_smallbody_crtbp.pdf`](paper/piece2_smallbody_crtbp.pdf) | Compiled Zero-Unsafe `%PDF-1.4` monograph (`11 pp`, `0` `/ObjStm`, `0` `/OpenAction`, `0` local paths) with `3` visually audited standalone `%PDF-1.4` TikZ figures |
| [`paper/piece2_smallbody_crtbp.typ`](paper/piece2_smallbody_crtbp.typ) | Deterministic Typst companion |
| [`arxiv/piece2-smallbody-crtbp-arxiv.tar.gz`](arxiv/piece2-smallbody-crtbp-arxiv.tar.gz) | Neutral `0/0` arXiv source bundle (standalone `pdflatex`-verified) |
| [`piece2_smallbody_crtbp.md`](piece2_smallbody_crtbp.md) | 1-to-1 reconciled GitHub Flavored Markdown mirror |
| [`rust/`](rust/) | Zero-crate **Rust Edition 2024** verifier (`#![forbid(unsafe_code)]`, `6/6` gates, bit-exact seam `xor=0xc1c0b7e080be0239`, `fnv=0x521cd92803274b72`) |
| [`cpp/fenv_oracle.cpp`](cpp/fenv_oracle.cpp) | **Freestanding C++20** hardware-`<cfenv>` outward-interval oracle (`g++` = `clang++` = `ASan+UBSan`, `0` banned ELF64 symbols, 0-bit seam lock with Rust) |
| [`lean/`](lean/) | **Pure Lean 4.36.0** zero-Mathlib formal proof core (`12/12` theorems, `0 sorryAx`, `0 Lean.ofReduceBool`, literal `#print axioms`: `[]` / `[propext]` / `[propext, Classical.choice, Quot.sound]`) |
| [`code/piece2_sim.py`](code/piece2_sim.py) | Zero-dependency Python 3.12 differential reference (`6/6` D/R/P gates) |
| [`data/piece2_calibration.json`](data/piece2_calibration.json) | Live-emitted calibration table (`MANIFEST.sha256` verified) |

## Reproducibility

```bash
cargo test --release --manifest-path papers/horizon_synthesis/piece2_smallbody_crtbp/rust/Cargo.toml
cargo run --release --manifest-path papers/horizon_synthesis/piece2_smallbody_crtbp/rust/Cargo.toml
(cd papers/horizon_synthesis/piece2_smallbody_crtbp/lean && lake build && ./.lake/build/bin/hs2-smallbody-lean)
python3 papers/horizon_synthesis/piece2_smallbody_crtbp/code/piece2_sim.py
sha256sum -c papers/horizon_synthesis/piece2_smallbody_crtbp/data/MANIFEST.sha256
```

## Resolved Audit Items

Resolves `NEG-W7`–`NEG-W14` and `NEG-W29` in place; proves **Theorem G2** (exact 3-arm+hub FDIR tension inversion) and **Theorem G3** (coupled 3D $L_2$ multipole tensor & Didymos $L_y^* = 40.44\text{ m}$), and discovers an elevated non-impacting lunar-capture $W^u$ branch ($\tau = 0.750 \to r_p = 2{,}064.6\text{ km}$, `+327.2 km` altitude) with `8,814×` Floquet station-keeping suppression.
