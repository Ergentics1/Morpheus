# Paper #19 — Cycle Domination, Kelmans Potential, and Extremal Bounds (Edition 9, `v1.29.0`)

**Title:** *Duality, Kelmans Potential, and Extremal Bounds in Cycle Domination and Path-Length Graph Theory*  
**Author:** Ashton Wilson (Ergentics, LLC)  
**Rights:** © 2026 Ergentics, LLC. All rights reserved.  
**Slug:** `cycle-domination-nikoghosyan`  
**Release:** **`v1.29.0`** (2026-12-28)  
**Hexagon Math:** [`hexagon:2612.08120`](https://hexagonmath.org/2612.08120) (`Hex 1.0`; Edition 9 `v1.29.0` resubmission ZIP `SHA-256: ecb26afca6b327beb93c1c736a8732768bbdd16bcd39ee7e3b42d80b40e9e6f4` ready for upload under `hexagon:2612.08120`, resolving all three Dec 28, 2026 Round 3 moderation points `ERR-CD-27`–`ERR-CD-29` plus closing Open Problem 3 and all `4` formerly partial Mathlib4 theorems)  
**Standard:** APA 7th + **`PRISMA-Math v1.6`** ([`PRISMA-M.md`](../../PRISMA-M.md), Wilson 2026 `10.5281/zenodo.24727553`, extending PRISMA 2020 Page et al. 2021a, 2021b, incl. §8 zero-trust external moderation triage `MQ = 6/8, 8/8, 8/8`, `V1/V2/V3` scope stratification, §9 TeX/BibTeX/arXiv & abstract-claims auditing, §10 optional registry & upstream Mathlib4 readiness, §11 Layer A/B Research-vs-Engineering hygiene, & §12 constructive regression guards)  
**Upstream Formalization Discharge:** [`google-deepmind/formal-papers` PR `#38`](https://github.com/google-deepmind/formal-papers/pull/38) (merged commit `1109232f8451`, `24` Lean modules / `26,409` lines, approved `"Thanks! LGTM."` by `elkhrt`), discharging Nikoghosyan (2009) Theorems 1–2 and 5 corollaries alongside Li & Ning (2021) Theorem 1.1.

---

## Manuscript & Publication Artifacts (Edition 9, `v1.29.0`)

- **Canonical APA 7th + `PRISMA-Math v1.6` `%PDF-1.4` Monograph (`31 pp`, `0` warnings / `0` overfull / `0` underfull across `pdflatex+bibtex` & `lualatex`, `0 /ObjStm`, `0 /Type3`, `48/48` pure academic primary refs `1927–2026` incl. Csikvári 2011, Li & Ning 2021 `M(r,m)` credit, Gutiérrez 2026 `arXiv:2611.07145`, Hu & Liu 2026 `arXiv:2612.41053`, and Mazur 2026, `Theorems 1–30` + `Lemmas 5.1–5.4`, `H1`–`H10`, `ERR-CD-01`–`ERR-CD-29`, `170` Lean 4 theorems [`22/22` complete Mathlib4, `0` partial], `0` Layer-B tooling jargon hits, `I01`–`I48` clean):** [`paper/cycle_domination_nikoghosyan.pdf`](paper/cycle_domination_nikoghosyan.pdf) ([`paper/cycle_domination_nikoghosyan.tex`](paper/cycle_domination_nikoghosyan.tex), [`paper/references.bib`](paper/references.bib), [`paper/cycle_domination_nikoghosyan.typ`](paper/cycle_domination_nikoghosyan.typ))
- **Visually Inspected Pure-Vector TikZ `%PDF-1.4` Figures (`10/10`, `0` raster/SVG embeds, `0` overlapping labels):**
  - [`fig1_duality_and_six_regime_box.pdf`](paper/figures/fig1_duality_and_six_regime_box.pdf), [`fig2_extremal_sharpness_atlas.pdf`](paper/figures/fig2_extremal_sharpness_atlas.pdf), [`fig3_bondy_k4_annihilation_and_cascade.pdf`](paper/figures/fig3_bondy_k4_annihilation_and_cascade.pdf), [`fig4_v2_clockwise_arc_charging_geometry.pdf`](paper/figures/fig4_v2_clockwise_arc_charging_geometry.pdf), [`fig5_jung_shifted_hyperbola_and_barriers.pdf`](paper/figures/fig5_jung_shifted_hyperbola_and_barriers.pdf), [`fig6_shifted_master_g_hyperbola_lam5_wall.pdf`](paper/figures/fig6_shifted_master_g_hyperbola_lam5_wall.pdf), [`fig7_smith_t_le_3_closure_and_frontier.pdf`](paper/figures/fig7_smith_t_le_3_closure_and_frontier.pdf), [`fig8_iterated_kelmans_decay_and_g12dbl.pdf`](paper/figures/fig8_iterated_kelmans_decay_and_g12dbl.pdf), [`fig9_prisma_math_funnel_and_verification.pdf`](paper/figures/fig9_prisma_math_funnel_and_verification.pdf), [`fig10_historical_roadmap_1927_2026.pdf`](paper/figures/fig10_historical_roadmap_1927_2026.pdf)
- **Frozen Rule-5 Cleanroom Intake (Omnibus Edition 3 Archive):** [`cleanroom/report_ed3.typ`](cleanroom/report_ed3.typ), [`cleanroom/references_ed3.bib`](cleanroom/references_ed3.bib)
- **Neutral `0/0` arXiv Source Bundle (`13` members, incl. precompiled `.bbl` verified under simulated arXiv AutoTeX):** [`arxiv/cycle-domination-nikoghosyan-arxiv.tar.gz`](arxiv/cycle-domination-nikoghosyan-arxiv.tar.gz)
- **Scholarly GFM Mirror:** [`cycle_domination_nikoghosyan.md`](cycle_domination_nikoghosyan.md)
- **`PRISMA-Math v1.6` (`M1`–`M27` + §8 External Moderation Triage Rounds 1–3 `MQ = 6/8, 8/8, 8/8` + §9–§12 Guards), Governing-Equation (`G-01`–`G-17`, `V1/V2/V3`), `ERR-CD-01`–`ERR-CD-29`, & Layer B Ledger:** [`AUDIT_INTAKE.md`](AUDIT_INTAKE.md)

---

## Layer B Verification Architecture (`170` Lean 4 Theorems + `22` `.mph` + `28/28` Traps)

1. **Plane 1 — Zero-Crate Rust Edition 2024 (`rust/`):** `#![forbid(unsafe_code)]`, exact bitmask finite-graph verifier (`128` baseline + `248` small `2`-connected graphs + `E1`–`E13`: `441` telescoping transitions, `58,800` cyclic mask lists, `9,837` tag sequences, `19,588` cyclic $K_3$ sequences, `126,533` cut-respecting $K_3$ connectivity checks, exact `2,184`-cell Master-$g$ census [`736` closed $S_g \ge 0$, `718` $S_g > 0$, `687` strict two-branch $> 0$, `537` $H_3 > 0$, `2,106` $H_3$ & `2,093` $H_8$ `r = 2` diffs], `14,400` $n \le 5$ lifting tuples [`32,232` adj lengths, `1,824`/`360` equal-length fails, `0` at-least-length fails], `6/32` 5-vertex no-$C_5$ saturated-$v_2$ masks, `14` OP 3 checks, `28/28` traps `T1`–`T28`; `SEAM_P19=0x9281c8cc5c5ce989`, `SEAM_P19_ED4=0x852284b9599ac351`, `SEAM_P19_ED5=0x2060bab0d7700dd0`, `SEAM_P19_ED6=0xa0e884a60b002e25`, `SEAM_P19_ED8=0xda641bc9a43230e5`, `SEAM_P19_ED9=0x2b4b1fcb2628d730`).
2. **Plane 2 — Freestanding Zero-Heap ISO C++20 (`cpp/cycle_dom_oracle.cpp`):** Dual-compiler (`g++` live `ASan+UBSan` = `clang++` PIE ELF64), `0` banned ELF64 imports, `0`-bit 6-seam parity (`SEAM_P19_ED9=0x2b4b1fcb2628d730`) with Rust.
3. **Plane 3 — Pure Java 21 (`java/CycleDomVerify.java`) & Pure Python 3.12 (`code/cycle_dom_verify.py`):** `javac --release 21 -Xlint:all -Werror` (zero `Unsafe`/JNI) & `python3 -W error` (zero external deps), `0`-bit 6-seam parity across all compiled planes.
4. **Plane 4 — Pure Lean 4.36.0 (`lean/`, Zero Mathlib, `0 Classical.choice`, `0 sorryAx`):** `78/78` choice-free theorems (`4 []` + `74 [propext, Quot.sound]`) across `9` modular files (`<= 1,128L`) covering Theorems 1–28, Lemmas 5.1–5.4, `H1`–`H10`, and `ERR-CD-20`–`ERR-CD-29`.
5. **Plane 5 — Isolated Mathlib4 `v4.36.0` Companion & Upstream Libraries (`formalization/`):** `92` Mathlib4 theorems (**`22/22` complete manuscript comparator targets, `0 partial`, `exact` alignment**, accepted across `Lean 4.36.0 + nanoda_bin + con-ron` inside `bwrap --clearenv --unshare-net` and verified live under dual-language Gate `F8`, including universal unit-band lifting, $n \le 5$ minimality, full cyclic-order mask extraction from `SimpleCycle`, Lemma 5.3, Lemma 5.4, `Paw`-join $+10$ sharp wall, and `F_5`-join $+7$ closure, plus `70` upstream Mathlib4-ready polymorphic theorems in [`SimpleGraph/Kelmans.lean`](formalization/MorpheusCD19/SimpleGraph/Kelmans.lean) [`30`] and [`SimpleGraph/Join.lean`](formalization/MorpheusCD19/SimpleGraph/Join.lean) [`40`] proving Part V Theorems 29–30, `0 sorryAx`).
6. **Plane 6 — Sealed Morpheus Proof Language (`../../morpheus/proofs/cycle_domination_p19.mph`):** `22/22` `L4_Sealed` universal certificates (`0 Classical.choice`, `prisma=122/102/66/48`, `xor=0x214dc9b980624bf7`, `fnv=0x33984519ef23509e`).
7. **Data Model Calibration Snapshot:** [`data/cycle_domination_calibration.json`](data/cycle_domination_calibration.json) locked in [`data/MANIFEST.sha256`](data/MANIFEST.sha256).

## Reproducing All Verification Planes

```bash
# 1. Zero-Crate Rust Ed. 2024 exact bitmask & E1-E13 verifier (28/28 traps)
cargo test --release --manifest-path papers/cycle_domination_nikoghosyan/rust/Cargo.toml
cargo run --release --manifest-path papers/cycle_domination_nikoghosyan/rust/Cargo.toml

# 2. Dual-compiler Freestanding C++20 oracle
g++ -std=c++20 -O3 -Wall -Wextra -Werror -Werror=deprecated -fsanitize=address,undefined \
  papers/cycle_domination_nikoghosyan/cpp/cycle_dom_oracle.cpp -o /tmp/p19_gxx && /tmp/p19_gxx

# 3. Pure Java 21 & Pure Python 3.12 differential oracles
javac --release 21 -Xlint:all -Werror -d /tmp/p19_java papers/cycle_domination_nikoghosyan/java/CycleDomVerify.java && java -cp /tmp/p19_java CycleDomVerify
python3 -W error papers/cycle_domination_nikoghosyan/code/cycle_dom_verify.py --check-only

# 4. Pure Lean 4.36.0 choice-free formal proofs (78/78 theorems)
(cd papers/cycle_domination_nikoghosyan/lean && lake build && lake env lean Main.lean && ./.lake/build/bin/cycle-dom-lean)

# 5. Mathlib4 v4.36.0 3-kernel comparator + upstream Kelmans & Join libraries (92 theorems, 22/22 proved, 0 partial)
python3 -W error tests/palomar_audit.py --self-test --run-comparator \
  --package papers/cycle_domination_nikoghosyan/formalization

# 6. Sealed Morpheus Proof Language certificate (22/22 L4_Sealed theorems)
./morpheus/target/release/morpheus-lang --check morpheus/proofs/cycle_domination_p19.mph
```
