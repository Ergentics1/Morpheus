# Paper #21 — Sharp Eigenvalue Localization, Rank-One Interlacing Families, and Universal-Cover Tree-Walk Obstructions for Regular Graphs

**Author:** Ashton Wilson (Ergentics, LLC)  
**Copyright:** Copyright (c) 2026 Ergentics, LLC. All rights reserved.  
**Code License:** Apache License 2.0 (`LICENSE-APACHE`)  
**Upstream Lineage:** Unifies and extends all four merged `TauCetiProject/TauCeti` Lean 4 pull requests (`#54991`, `#59188`, `#59228`, `#59222`)

## Workspace Architecture (Strict Code-vs-Data Separation — Parts 1–2 Five-Plane Suite)

| Directory | Plane | Description |
| :--- | :--- | :--- |
| [`lean/`](lean/) | **Plane 1** | Pure Lean 4.36.0 constructive core (`0` Mathlib, `12/12` choice-free theorems, `0 Classical.choice`, `0 sorryAx`) |
| [`formalization/`](formalization/) | **Plane 2** | Isolated Mathlib4 `v4.36.0` Palomar 3-kernel companion (`8/8` universal theorems, `Lean 4.36.0 + nanoda_bin + con-ron` + dual-language Gate `F8`) |
| [`rust/`](rust/) | **Plane 3** | Zero-crate Rust Edition 2024 exact integer & seam verifier (`#![forbid(unsafe_code)]`, `64/32/32` banks + `8/8` traps) |
| [`cpp/`](cpp/) | **Plane 4** | Dual-compiler freestanding ISO C++20 engine (`g++` + `clang++` + `ASan+UBSan` + `<cfenv>` outward intervals) |
| [`code/`](code/) | **Plane 5** | Zero-dependency Pure Python 3.12 `-W error` differential oracle |
| [`data/`](data/) | **Data Model** | Calibration snapshot (`spectral_graph_interlacing_calibration.json`) + `MANIFEST.sha256` (`SEAM_P21 xor=0x15790d9c3efe1583 fnv=0x770fb8728c02d9a0`) |

*(Part 3 APA 7th + integrated PRISMA monograph & Release `v1.16.0` queued next.)*
