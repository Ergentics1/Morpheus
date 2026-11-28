# Paper #11 (`PC-V`): Complete Real-Quadratic $3$-Adic $\mathrm{Dic}_6$ Atlas, Ultra-Ramanujan $X_0^{21}(16)$ Anatomy, and Degree-$8$ Fejér–Riesz Squeeze

**Morpheus Paper #11 (`PC-V`)** resolves **Pillar V (Frontiers 5, 6, and 7)** following Paper #01 ([*Prime Cadences*](../../prime_cadences_paper.md)), Paper #08 ([`PC-II`](../triadic_wreath_nauru/README.md)), Paper #09 ([`PC-III`](../triadic_3adic_frontier/README.md)), and Paper #10 ([`PC-IV`](../arithmetic_frontiers_closure/README.md)), backed by four independent zero-shared-data live continuous-integration verification planes.

## Quick Links

- **Readable GFM Mirror:** [`realquad_x02116_deg8.md`](realquad_x02116_deg8.md)
- **Compiled PDF (19 pp, 0 LaTeX warnings / 0 overfull hboxes):** [`paper/realquad_x02116_deg8.pdf`](paper/realquad_x02116_deg8.pdf)
- **AMS LaTeX & BibTeX Source (30 references, 4 vector PDF figures):** [`paper/realquad_x02116_deg8.tex`](paper/realquad_x02116_deg8.tex), [`paper/references.bib`](paper/references.bib), [`paper/figures/`](paper/figures/)
- **Neutral-Header arXiv Bundle (standalone verified):** [`arxiv/realquad-x02116-deg8-arxiv.tar.gz`](arxiv/realquad-x02116-deg8-arxiv.tar.gz)
- **Immutable Data Model Record (CC BY 4.0):** [`data/realquad_x02116_deg8_calibration.json`](data/realquad_x02116_deg8_calibration.json), [`data/MANIFEST.sha256`](data/MANIFEST.sha256)

## Four Independent Zero-Shared-Data CI Planes (MIT Code Model)

| Plane | Implementation | Scope & Key Invariants | Run Command |
| :---: | :--- | :--- | :--- |
| **1** | **Pure Python 3.12 stdlib** ([`code/realquad_x02116_deg8_verify.py`](code/realquad_x02116_deg8_verify.py)) | `8/8` gates (`A1`–`A6`, `R1`, `P1`): `1,081`-poly scan + bonus $C_1$, mod-`(8)` on both twins `B1`/`B2`, `W` `88` reg.\ + SNF + `m=4..30`, `143` inv.\ + `144/144` metric Dhar + `204/204` flow, `f_0..f_5` + `3` prime kills, `52`-field sieve (`515->512`), `6/6` faults, `RCT-10/11` (`--check-only` `max_float_diff = 0.000e+00`) | `python3 papers/realquad_x02116_deg8/code/realquad_x02116_deg8_verify.py --check-only --no-figs` |
| **2** | **Zero-Crate Pure Rust** ([`rust/`](rust/)) | `6/6` integration tests + `6/6` suites (`R1`–`R6`, `RUSTFLAGS="-D warnings"`, `2.51s`): `8+1` atlas, `SL_2(Z/2^k Z)''`, mod-`(8)` + `64/64` $2$-rank, `W` `88` reg.\ & `143` inv., **exhaustive Dhar deg `4..8` (`3/2,035,800` hits!)**, `f_0..f_5` + `52`-field sieve, bit-exact `SplitMix64` seam | `cargo test --release --manifest-path papers/realquad_x02116_deg8/rust/Cargo.toml && cargo run --release --manifest-path papers/realquad_x02116_deg8/rust/Cargo.toml` |
| **3** | **Dual-Compiler Hardware-`FENV` C++20** ([`cpp/fenv_oracle.cpp`](cpp/fenv_oracle.cpp)) | `6/6` gates (`C++1`–`C++6`) freestanding zero-heap under both `g++` and `clang++` (`-O2 -std=c++20 -frounding-math -ffp-contract=off -Wall -Wextra -Werror`, `0`-byte `diff -u`): `m=10` `FENV`, `204/204` cut `8`, `f_0..f_5` `FENV`, `3` prime kills, `52`-field sieve, `R1` faults, bit-exact `SplitMix64` seam | `g++ -O2 -std=c++20 -frounding-math -ffp-contract=off -Wall -Wextra -Werror papers/realquad_x02116_deg8/cpp/fenv_oracle.cpp -lm -o /tmp/pc5_fenv && /tmp/pc5_fenv` |
| **4** | **Live Kernel-Compiled Zero-Mathlib Lean 4.36.0** ([`lean/`](lean/)) | `22/22` theorems (`thm01`–`thm22`, `-DwarningAsError=true -DautoImplicit=false`, `0 sorryAx`, `0 Lean.ofReduceBool`): universal $2$-rank obstruction, direct `wAdj` moments & `4xC_4` witness, **pure-kernel `23×23` unimodular SNF `SnfW.lean`**, universal Fejér–Riesz nonnegativity, constructive `52`-field sieve, & `f_5` trim | `(cd papers/realquad_x02116_deg8/lean && lake build && .lake/build/bin/realquad-x02116-deg8-lean)` |

- **Bit-Exact Keyed `SplitMix64` Cross-Language Seam (`seed = 0xf0271e2620260011`):**
  `xor_order_invariant_digest = 0x000004f08846351e`, `rct_splitmix64_digest = 0x14c3b1428523005a` (`simple = 0`, `tr4_sum = 86,874`, `burnt_sum = 23,994`).
- **Governance & Negatives:** Logs [`NEG-M31`](../../NEGATIVES.md), [`NEG-M32`](../../NEGATIVES.md), [`NEG-M33`](../../NEGATIVES.md) in [`NEGATIVES.md`](../../NEGATIVES.md) and [`C-12`](../../CALIBRATIONS.md) / [`RCT-10`–`RCT-11`](../../CALIBRATIONS.md) in [`CALIBRATIONS.md`](../../CALIBRATIONS.md).
