# Paper #22 — Yang–Mills Correspondence, Dimensional Scaling, and Multi-Scale Lattice Verification

**Author:** Ashton Wilson (Ergentics, LLC)  
**Standard:** `PRISMA-Math v1.8` (`RG-1`–`RG-7`, 6-axis $C_{\mathrm{cal}}$, Pure Swift `6.4` Dimensional Analysis Verification, Opt-In §12.4 Hybrid Bound Testing, Source-Backed `22/22` Pure-TikZ Provenance §6.2, Zero Float-Clipping §6.3, Layer-A Errata Anti-Contamination §11.2, Zero-Trust `MPH-I7` Anti-Tautology Guard)  
**Status:** **`v1.31.1` Edition 2 Ready · [`hexagon:2612.10506`](https://hexagonmath.org/2612.10506) Moderation-Reconciled** — Verbatim Rule-5 cleanroom intake + zero-trust `NEG-M63`–`NEG-M71` & `NEG-M79`–`NEG-M81` audit (`ERR-YM-01`–`ERR-YM-17`) + 4-language `0`-bit numerical parity (`Python 3.12`, `Rust Ed. 2024`, `Freestanding C++20 <cfenv>`, `Pure Swift 6.4 SE-0458`; `39/39` directly evaluated controls `MCC = 1.000`, `18/18` hybrid) + **`151` Lean 4 propositions** (`135/135` strictly choice-free Pure Lean `4.36.0` across `7` modules + `16/16` Mathlib4 `v4.36.0` 3-kernel Palomar package atop `3` reusable API modules) + `44`-proof `L4_Sealed` `.mph` + `65 pp` APA 7th single-source `%PDF-1.4` monograph (`54` theorems, `32` hypotheses `H1`–`H32`, zero `longtable` / TL2025 `NEG-E59` clean) + `22/22` end-to-end pure-TikZ `%PDF-1.4` figures (paired `.tex` <-> `.pdf`) + `89`-entry verified pure academic bibliography + neutral `0/0` arXiv AutoTeX bundle + deterministic Hexagon `.zip` + `M12` mathematical coherence guard.

## Workspace Architecture

| Directory / File | Role | Model |
| :--- | :--- | :--- |
| `paper/` | Reconciled `65 pp` APA 7th + `PRISMA-Math v1.8` `%PDF-1.4` monograph (`yang_mills_correspondence.{tex,pdf,bbl,typ}`, `89`-entry `references.bib`, `22/22` paired pure-TikZ `%PDF-1.4` `figures/*.{tex,pdf}`) | Publication |
| `arxiv/` | Neutral `0/0` deterministic arXiv AutoTeX tarball (`yang-mills-correspondence-arxiv.tar.gz`, `25` members incl. precompiled `.bbl` and `22` vector PDFs) | Publication |
| `yang_mills_correspondence.md` | GitHub-Flavored Markdown companion mirror of the reconciled `v1.31.1` monograph | Publication |
| `cleanroom/` | Verbatim frozen Rule-5 intakes (Edition 1: `ym_correspondence_omnibus_v22.typ`, `references.bib`; Edition 2: `yang_mills_correspondence_v10_intake.tex`, `references_v10_intake.bib`) | Frozen Intake |
| `AUDIT_INTAKE.md` | `PRISMA-Math v1.8` zero-trust audit ledger (`160 -> 116 -> 94 -> 89`, `G-01`–`G-17`, `NEG-M63`–`NEG-M71`, `NEG-M79`–`NEG-M81`, `MC-1`–`MC-4` moderation triage, `I39` subjects/cross-links, seams) | Governance |
| `code/yang_mills_verify.py` | Zero-dependency Python `3.12 -W error` verifier (`S1`–`S9`, `39/39` `RG-3`, `18/18` hybrid `H1`–`H8`+`R1`–`R10`) | Code Model (`Apache-2.0`) |
| `rust/` | Zero-crate Rust Edition 2024 verifier (`#![forbid(unsafe_code, deprecated, ...)]`) | Code Model (`Apache-2.0`) |
| `cpp/yang_mills_verify.cpp` | Freestanding zero-heap C++20 (`<cfenv>`, `g++` = `clang++` = `ASan+UBSan`, `0` banned ELF64) | Code Model (`Apache-2.0`) |
| `swift/yang_mills_verify.swift` | Pure Swift `6.4` (`-O -warnings-as-errors -strict-memory-safety`, `SE-0458`) | Code Model (`Apache-2.0`) |
| `lean/` | Pure Lean `4.36.0` choice-free core (`YangMillsCore`, `7` modules, `135/135` paper propositions + `3` algebraic helpers, `0 Classical.choice`, `0 sorryAx`) | Code Model (`Apache-2.0`) |
| `formalization/` | Isolated Mathlib4 `v4.36.0` + Palomar 3-kernel package (`morpheus_ym22`, `3` reusable API modules, `16/16` proved, `0 partial`, `0 sorryAx`, `palomar_id: null`) | Code Model (`Apache-2.0`) |
| `data/` | Calibration snapshot `yang_mills_correspondence_calibration.json` (`schema_version 2.0.0`) + `MANIFEST.sha256` | Data Model |

## Quick Verification

```bash
python3 -W error papers/yang_mills_correspondence/code/yang_mills_verify.py --check-only
RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo run --release --manifest-path papers/yang_mills_correspondence/rust/Cargo.toml
g++ -std=c++20 -O2 -Wall -Wextra -Werror papers/yang_mills_correspondence/cpp/yang_mills_verify.cpp -o /tmp/ym_p22 -lm && /tmp/ym_p22
swiftc -O -warnings-as-errors -strict-memory-safety -Werror StrictMemorySafety papers/yang_mills_correspondence/swift/yang_mills_verify.swift -o /tmp/ym_p22_swift && /tmp/ym_p22_swift
lake -d papers/yang_mills_correspondence/lean build && ./papers/yang_mills_correspondence/lean/.lake/build/bin/yang-mills-correspondence-lean
python3 -W error tests/palomar_audit.py --self-test --run-comparator --package papers/yang_mills_correspondence/formalization
./morpheus/target/release/morpheus-lang --check morpheus/proofs/yang_mills_correspondence_p22.mph
```

All four numerical/lattice planes emit bit-exact seams (`0`-bit drift):
- `SEAM_P22 xor=0xcb2225386afd9e86 fnv=0xf4a4ab687248f663`
- `SEAM_P22_HYBRID xor=0x0d30e6061bc9107a fnv=0x7801cd60cf6c88e0`
- `SEAM_P22_ED2 xor=0x8d5be954390b1cfa fnv=0xcb2c8cf45e3f2fcb`

All three formal proof planes verify zero-waiver with `0 sorryAx` and `0 Lean.ofReduceBool`:
- Pure Lean `4.36.0` (`YangMillsCore`): `135/135` strictly choice-free paper propositions (`27` `[]`, `5` `[propext]`, `103` `[propext, Quot.sound]`, `0 Classical.choice`).
- Mathlib4 `v4.36.0` (`MorpheusYM22`): `16/16` proved (`1` `[propext, Quot.sound]`, `15` `[propext, Classical.choice, Quot.sound]`), 3-kernel `lake comparator` (`Lean 4.36.0 + nanoda_bin + con-ron`) & dual-language Gate `F8` clean.
- `.mph` (`morpheus/proofs/yang_mills_correspondence_p22.mph`): `44/44` `L4_Sealed` kernel-checked proofs (`40` theorems + `4` refutations, `prisma=160/116/94/89`, `xor=0x538dcd7bb5709657 fnv=0x52cb50b81f413dc3`).
