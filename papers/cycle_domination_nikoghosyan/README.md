# Paper #19 — Cycle Domination, Kelmans Potential, and Exact Sharpness (Edition 5, `v1.21.0`)

**Title:** *Duality, Kelmans Potential, and Exact Sharpness in Cycle Domination and Path-Length Extremal Graph Theory*  
**Author:** Ashton Wilson (Ergentics, LLC)  
**Rights:** © 2026 Ergentics, LLC. All rights reserved.  
**Slug:** `cycle-domination-nikoghosyan`  
**Release:** **`v1.21.0`** (2026-12-26)  
**Hexagon Math:** [`hexagon:2612.08120`](https://hexagonmath.org/2612.08120) (`Hex 1.0`, `cycle-domination-nikoghosyan-hexagon.zip` SHA-256 `df36a4c571df83e6fa3b08cd0c4c958bc2d3d18de8ca501113dce9d0e299fe58`)  
**Standard:** APA 7th + **`PRISMA-M v1.1`** ([`PRISMA-M.md`](../../PRISMA-M.md), Wilson 2026 `10.5281/zenodo.24727553`, extending PRISMA 2020 Page et al. 2021a, 2021b, incl. §8 zero-trust external moderation triage & `V1/V2/V3` scope stratification)  
**Upstream Formalization Discharge:** [`google-deepmind/formal-papers` PR `#38`](https://github.com/google-deepmind/formal-papers/pull/38) (merged commit `1109232f8451`, `24` Lean modules / `26,409` lines, approved `"Thanks! LGTM."` by `elkhrt`), discharging Nikoghosyan (2009) Theorems 1–2 and 5 corollaries alongside Li & Ning (2021) Theorem 1.1.

---

## Manuscript & Publication Artifacts (Edition 5, `v1.21.0`)

- **Canonical APA 7th + `PRISMA-M v1.1` `%PDF-1.4` Monograph (`24 pp`, `0` warnings / `0` overfull / `0` underfull across `pdflatex+bibtex` & `lualatex`, `0 /ObjStm`, `0 /Type3`, `49/49` verified primary refs `1927–2026` incl. Hu & Liu 2026 `arXiv:2612.41053` and Mazur 2026, `Theorems 1–28` + `Lemma 5.1`, `H1`–`H10`, `ERR-CD-01`–`ERR-CD-19`, `I01`–`I45` clean):** [`paper/cycle_domination_nikoghosyan.pdf`](paper/cycle_domination_nikoghosyan.pdf) ([`paper/cycle_domination_nikoghosyan.tex`](paper/cycle_domination_nikoghosyan.tex), [`paper/references.bib`](paper/references.bib), [`paper/cycle_domination_nikoghosyan.typ`](paper/cycle_domination_nikoghosyan.typ))
- **Visually Inspected Pure-Vector TikZ `%PDF-1.4` Figures (`10/10`, `0` raster/SVG embeds, `0` overlapping labels):**
  - [`fig1_duality_and_six_regime_box.pdf`](paper/figures/fig1_duality_and_six_regime_box.pdf), [`fig2_extremal_sharpness_atlas.pdf`](paper/figures/fig2_extremal_sharpness_atlas.pdf), [`fig3_bondy_k4_annihilation_and_cascade.pdf`](paper/figures/fig3_bondy_k4_annihilation_and_cascade.pdf), [`fig4_v2_clockwise_arc_charging_geometry.pdf`](paper/figures/fig4_v2_clockwise_arc_charging_geometry.pdf), [`fig5_jung_shifted_hyperbola_and_barriers.pdf`](paper/figures/fig5_jung_shifted_hyperbola_and_barriers.pdf), [`fig6_shifted_master_g_hyperbola_lam5_wall.pdf`](paper/figures/fig6_shifted_master_g_hyperbola_lam5_wall.pdf), [`fig7_smith_t_le_3_closure_and_frontier.pdf`](paper/figures/fig7_smith_t_le_3_closure_and_frontier.pdf), [`fig8_iterated_kelmans_decay_and_g12dbl.pdf`](paper/figures/fig8_iterated_kelmans_decay_and_g12dbl.pdf), [`fig9_prisma_m_funnel_and_6plane_architecture.pdf`](paper/figures/fig9_prisma_m_funnel_and_6plane_architecture.pdf), [`fig10_historical_roadmap_1927_2026.pdf`](paper/figures/fig10_historical_roadmap_1927_2026.pdf)
- **Frozen Rule-5 Cleanroom Intake (Omnibus Edition 3 Archive):** [`cleanroom/report_ed3.typ`](cleanroom/report_ed3.typ), [`cleanroom/references_ed3.bib`](cleanroom/references_ed3.bib)
- **Neutral `0/0` arXiv Source Bundle (`13` members):** [`arxiv/cycle-domination-nikoghosyan-arxiv.tar.gz`](arxiv/cycle-domination-nikoghosyan-arxiv.tar.gz)
- **Scholarly GFM Mirror:** [`cycle_domination_nikoghosyan.md`](cycle_domination_nikoghosyan.md)
- **`PRISMA-M v1.1` (`M1`–`M27` + §8 External Moderation Triage `MC-1`–`MC-5`, `MQ = 6/8`), Governing-Equation (`V1/V2/V3`), `ERR-CD-01`–`ERR-CD-19`, & Palomar 3-Kernel Ledger:** [`AUDIT_INTAKE.md`](AUDIT_INTAKE.md)

---

## Scope-Stratified Six-Plane Verification Architecture (`90` Formal Theorems + `20/20` Traps)

1. **Plane 1 — Zero-Crate Rust Edition 2024 (`rust/`):** `#![forbid(unsafe_code)]`, exact bitmask finite-graph verifier (`128`-graph bank + `E1`–`E10`: `441` telescoping transitions, `58,800` cyclic mask lists, `9,837` tag sequences, `19,588` cyclic $K_3$ sequences, Hu & Liu Theorem 1.8 bank, exact-DP refutations, `231` $P_4$-free Smith checks, `882` $f_m(c)$ checks, `20/20` traps `T1`–`T20`; `SEAM_P19=0x9281c8cc5c5ce989`, `SEAM_P19_ED4=0x852284b9599ac351`, `SEAM_P19_ED5=0x2060bab0d7700dd0`).
2. **Plane 2 — Freestanding Zero-Heap ISO C++20 (`cpp/cycle_dom_oracle.cpp`):** Dual-compiler (`g++` live `ASan+UBSan` = `clang++` PIE ELF64), `0` banned ELF64 imports, `0`-bit triple-seam parity with Rust.
3. **Plane 3 — Pure Java 21 (`java/CycleDomVerify.java`) & Pure Python 3.12 (`code/cycle_dom_verify.py`):** `javac --release 21 -Xlint:all -Werror` (zero `Unsafe`/JNI) & `python3 -W error` (zero external deps), `0`-bit triple-seam parity across all compiled planes.
4. **Plane 4 — Pure Lean 4.36.0 (`lean/`, Zero Mathlib, `0 Classical.choice`, `0 sorryAx`):** `60/60` choice-free theorems (`1 []` + `59 [propext, Quot.sound]`) across `8` modular `<= 1,128L` files covering Theorems 1–28, Lemma 5.1, and `H1`–`H10`.
5. **Plane 5 — Isolated Mathlib4 `v4.36.0` Palomar 3-Kernel Companion (`formalization/`):** `14/14` zero-shortcut universally quantified `V1` (`SimpleGraph`) and `V2` (`List (Fin 7)`) theorems (`[propext, Classical.choice, Quot.sound]`, `0 sorryAx`), accepted by `lake comparator` across `Lean 4.36.0 + nanoda_bin + con-ron` inside `bwrap --clearenv --unshare-net` and verified live under dual-language Gate `F8` MetaM anti-vacuity.
6. **Plane 6 — Sealed Morpheus Proof Language (`../../morpheus/proofs/cycle_domination_p19.mph`):** `16/16` `L4_Sealed` universal certificates (`0 Classical.choice`, `prisma=120/100/64/49`, `16` sources, `xor=0xab5313b3e8986932`, `fnv=0x882ec840f429d019`).
7. **Data Model Calibration Snapshot:** [`data/cycle_domination_calibration.json`](data/cycle_domination_calibration.json) locked in [`data/MANIFEST.sha256`](data/MANIFEST.sha256).

## Reproducing All 6 Verification Planes

```bash
# 1. Zero-Crate Rust Ed. 2024 exact bitmask & E1-E10 verifier (20/20 traps)
cargo test --release --manifest-path papers/cycle_domination_nikoghosyan/rust/Cargo.toml
cargo run --release --manifest-path papers/cycle_domination_nikoghosyan/rust/Cargo.toml

# 2. Dual-compiler Freestanding C++20 oracle
g++ -std=c++20 -O3 -Wall -Wextra -Werror -Werror=deprecated -fsanitize=address,undefined \
  papers/cycle_domination_nikoghosyan/cpp/cycle_dom_oracle.cpp -o /tmp/p19_gxx && /tmp/p19_gxx

# 3. Pure Java 21 & Pure Python 3.12 differential oracles
javac --release 21 -Xlint:all -Werror -d /tmp/p19_java papers/cycle_domination_nikoghosyan/java/CycleDomVerify.java && java -cp /tmp/p19_java CycleDomVerify
python3 -W error papers/cycle_domination_nikoghosyan/code/cycle_dom_verify.py --check-only

# 4. Pure Lean 4.36.0 choice-free formal proofs (60/60 theorems)
(cd papers/cycle_domination_nikoghosyan/lean && lake build && lake env lean Main.lean && ./.lake/build/bin/cycle-dom-lean)

# 5. Mathlib4 v4.36.0 3-kernel Palomar companion (14/14 zero-shortcut V1/V2 theorems)
python3 -W error tests/palomar_audit.py --self-test --run-comparator \
  --package papers/cycle_domination_nikoghosyan/formalization

# 6. Sealed Morpheus Proof Language certificate (16/16 L4_Sealed theorems)
./morpheus/target/release/morpheus-lang --check morpheus/proofs/cycle_domination_p19.mph
```
