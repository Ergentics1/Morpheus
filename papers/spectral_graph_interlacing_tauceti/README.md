# Paper #21 — Sharp Eigenvalue Localization, Rank-One Interlacing, and Universal-Cover Spectral Obstructions

**Author:** Ashton Wilson (Ergentics, LLC)  
**Edition:** Edition 2 (`v1.27.0`, December 28, 2026) · **Hexagon Preprint:** [`hexagon:2612.10018`](https://hexagonmath.org/2612.10018) (`Hex 1.0`)  
**Copyright:** Copyright (c) 2026 Ergentics, LLC. All rights reserved.  
**Code License:** Apache License 2.0 (`LICENSE-APACHE`)  
**Upstream `Tau Ceti` Lineage (Hexagon Section `04 Formalization` — Immutable 40-Hex `main` Commit URLs, `NEG-E57`):** Unifies and extends all four LIVE merged `TauCetiProject/TauCeti` Lean 4 pull requests (`#54991` [`0b83c4658b6c`](https://github.com/TauCetiProject/TauCeti/commit/0b83c4658b6c5caf8ca2ab35223a1020d2526e81), `#59188` [`44fb815a9b4d`](https://github.com/TauCetiProject/TauCeti/commit/44fb815a9b4dcb234c1e71c1f8566b295de58592), `#59228` [`449f36297135`](https://github.com/TauCetiProject/TauCeti/commit/449f362971357bbac1563c23703c4be768978693), `#59222` [`9e10a3ff2bef`](https://github.com/TauCetiProject/TauCeti/commit/9e10a3ff2bef794409eaffe069213100d8d0b8f3)); optional `Palomar` package remains staged/unregistered (`palomar_id: null`, `review.status: "self-assessed"`).

## Workspace Architecture (Strict Code-vs-Data Separation — `v1.27.0` Edition 2 Pure Layer A + Six-Plane Verification)

| Directory / File | Role | Description |
| :--- | :--- | :--- |
| [`paper/`](paper/) | **Canonical Monograph (Layer A)** | `21 pp` APA 7th + `PRISMA-Math v1.5` pure-Layer-A `%PDF-1.4` monograph ([`spectral_graph_interlacing_tauceti.tex`](paper/spectral_graph_interlacing_tauceti.tex), [`spectral_graph_interlacing_tauceti.pdf`](paper/spectral_graph_interlacing_tauceti.pdf), [`references.bib`](paper/references.bib) `46/46` pure academic primary refs `1931–2026`, `8` visually audited pure-vector TikZ `%PDF-1.4` figures `fig1`–`fig8`, pure-ASCII [`spectral_graph_interlacing_tauceti.typ`](paper/spectral_graph_interlacing_tauceti.typ); `I43` & `I48` graduated, `0` warnings / `0` overfull / `0` underfull across `pdflatex+bibtex` & `lualatex`) |
| [`cleanroom/`](cleanroom/) | **Frozen Verbatim Intake (Rule 5)** | Frozen read-only verbatim intakes of `PR3report.pdf` (14 pp) and `PR3breport.pdf` (22 pp), audited under zero trust in `NEG-M62` |
| [`spectral_graph_interlacing_tauceti.md`](spectral_graph_interlacing_tauceti.md) | **GFM Mirror** | Web-readable scholarly summary mirror (`Theorems 1–16`, `ERR-SGI-01`–`ERR-SGI-03`, $C_{\mathrm{cal}} = 1.00$) |
| [`AUDIT_INTAKE.md`](AUDIT_INTAKE.md) | **PRISMA-Math & Audit Ledger (Layer B)** | Four-stage `PRISMA-Math v1.5` funnel (`84 -> 64 -> 48 -> 46`), `G-01`–`G-16` governing-equation audit, four-PR `TauCeti` review log, opt-in §12.4 Hybrid Bound Test (`B1`–`B8`), & Palomar `I30`/`I47` disclosure |
| [`arxiv/`](arxiv/) | **Neutral AutoTeX Bundle** | Deterministic `0/0` `mtime=0` `11`-member arXiv tarball WITH precompiled `.bbl` ([`spectral-graph-interlacing-tauceti-arxiv.tar.gz`](arxiv/spectral-graph-interlacing-tauceti-arxiv.tar.gz)) |
| [`lean/`](lean/) | **Plane 1 (Pure Lean 4)** | Choice-free Pure Lean 4.36.0 constructive core (`0` Mathlib, `24/24` choice-free theorems: `5` `[]`, `4` `[propext]`, `15` `[propext, Quot.sound]`, `0 Classical.choice`, `0 sorryAx`) |
| [`formalization/`](formalization/) | **Plane 2 (Mathlib4 3-Kernel)** | Isolated Mathlib4 `v4.36.0` Palomar 3-kernel companion (`16/16` complete proved `V1` universal theorems, `0` partial, `Lean 4.36.0 + nanoda_bin + con-ron` inside `bwrap` + dual-language live Gate `F8`) |
| [`rust/`](rust/) | **Plane 3 (Rust Ed. 2024)** | Zero-crate Rust Edition 2024 `#![forbid(unsafe_code)]` engine (`main.rs` + `ed2.rs` + `hybrid.rs`: `E1`–`E5`, `2,400` OP1 lifts, `800` OP4 graphs, `509/509` $n=14$ cubic census, `24` live paired controls `MCC=1.000`, `B1`–`B8` hybrid bound test) |
| [`cpp/`](cpp/) | **Plane 4 (Freestanding C++20)** | Dual-compiler freestanding zero-heap ISO C++20 engine (`g++` + `clang++` + `ASan+UBSan` + `<cfenv>` outward intervals, `0` banned ELF64 symbols) |
| [`java/`](java/) | **Plane 5 (Pure Java 21)** | Zero-dependency Pure Java 21 (`StrictMath` + `BigInteger`, `--release 21 -Xlint:all -Werror`, zero `Unsafe`/JNI/reflection) matching all three seams (`SEAM_P21`, `SEAM_P21_ED2`, `SEAM_P21_HYBRID`) |
| [`code/`](code/) | **Plane 6 (Pure Python 3.12)** | Zero-dependency Pure Python 3.12 `-W error` differential oracle (`--check-only` & `--hybrid-bound-test`) |
| [`data/`](data/) | **Data Model** | Calibration snapshot (`spectral_graph_interlacing_calibration.json`) + `MANIFEST.sha256` (`SEAM_P21=0x15790d9c3efe1583`, `SEAM_P21_ED2=0x3f8cb91ddb74eaee`, `SEAM_P21_HYBRID=0xb4887258cd25e310`) |
