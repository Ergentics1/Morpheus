# Paper #21 — Sharp Eigenvalue Localization, Rank-One Interlacing, and Universal-Cover Tree-Walk Obstructions for Regular Graphs

**Author:** Ashton Wilson (Ergentics, LLC)  
**Copyright:** Copyright (c) 2026 Ergentics, LLC. All rights reserved.  
**Code License:** Apache License 2.0 (`LICENSE-APACHE`)  
**Upstream Lineage:** Unifies and extends all four merged `TauCetiProject/TauCeti` Lean 4 pull requests (`#54991`, `#59188`, `#59228`, `#59222`)

## Workspace Architecture (Strict Code-vs-Data Separation — `v1.16.0` Full 5-Plane + APA 7th Monograph)

| Directory / File | Role | Description |
| :--- | :--- | :--- |
| [`paper/`](paper/) | **Canonical Monograph** | `15 pp` APA 7th + integrated PRISMA `%PDF-1.4` monograph ([`spectral_graph_interlacing_tauceti.tex`](paper/spectral_graph_interlacing_tauceti.tex), [`spectral_graph_interlacing_tauceti.pdf`](paper/spectral_graph_interlacing_tauceti.pdf), [`references.bib`](paper/references.bib) `44/44` primary refs `1931–2026`, `3` TikZ `%PDF-1.4` figures, pure-ASCII [`spectral_graph_interlacing_tauceti.typ`](paper/spectral_graph_interlacing_tauceti.typ)) |
| [`spectral_graph_interlacing_tauceti.md`](spectral_graph_interlacing_tauceti.md) | **GFM Mirror** | Web-readable scholarly summary mirror |
| [`AUDIT_INTAKE.md`](AUDIT_INTAKE.md) | **PRISMA & Audit Ledger** | Four-stage PRISMA 2020 funnel (`62 -> 44`), `G-01`–`G-08` governing-equation audit, four-PR `TauCeti` review log, & Palomar `I30` disclosure |
| [`arxiv/`](arxiv/) | **Neutral Bundle** | Deterministic `0/0` `mtime=0` arXiv bundle ([`spectral-graph-interlacing-tauceti-arxiv.tar.gz`](arxiv/spectral-graph-interlacing-tauceti-arxiv.tar.gz)) |
| [`lean/`](lean/) | **Plane 1** | Pure Lean 4.36.0 constructive core (`0` Mathlib, `12/12` choice-free theorems, `0 Classical.choice`, `0 sorryAx`) |
| [`formalization/`](formalization/) | **Plane 2** | Isolated Mathlib4 `v4.36.0` Palomar 3-kernel companion (`8/8` universal theorems, `Lean 4.36.0 + nanoda_bin + con-ron` + dual-language Gate `F8`) |
| [`rust/`](rust/) | **Plane 3** | Zero-crate Rust Edition 2024 exact integer & seam verifier (`#![forbid(unsafe_code)]`, `64/32/32` banks + `8/8` traps) |
| [`cpp/`](cpp/) | **Plane 4** | Dual-compiler freestanding ISO C++20 engine (`g++` + `clang++` + `ASan+UBSan` + `<cfenv>` outward intervals) |
| [`code/`](code/) | **Plane 5** | Zero-dependency Pure Python 3.12 `-W error` differential oracle |
| [`data/`](data/) | **Data Model** | Calibration snapshot (`spectral_graph_interlacing_calibration.json`) + `MANIFEST.sha256` (`SEAM_P21 xor=0x15790d9c3efe1583 fnv=0x770fb8728c02d9a0`) |
