# Paper #22 — Yang–Mills Correspondence, Dimensional Scaling, and Multi-Scale Lattice Verification

**Author:** Ashton Wilson (Ergentics, LLC)  
**Standard:** `PRISMA-Math v1.6` (`RG-1`–`RG-6`, 6-axis $C_{\mathrm{cal}}$, Pure Swift `6.4` Dimensional Analysis Verification, Opt-In §12.4 Hybrid Bound Testing)  
**Status:** **`v1.28.0` Released · [`hexagon:2612.10506`](https://hexagonmath.org/2612.10506) Received** — Verbatim Rule-5 cleanroom intake + zero-trust `NEG-M63`–`NEG-M71` audit (`ERR-YM-01`–`ERR-YM-09`) + 4-language `0`-bit numerical parity (`Python 3.12`, `Rust Ed. 2024`, `Freestanding C++20 <cfenv>`, `Pure Swift 6.4 SE-0458`) + `32/32` choice-free Pure Lean `4.36.0` + `16/16` Mathlib4 `v4.36.0` 3-kernel Palomar package atop `3` reusable API modules + `16`-cert `L4_Sealed` `.mph` + `19 pp` APA 7th single-source `%PDF-1.4` monograph + `8/8` visually verified pure-vector TikZ figures + `48`-entry verified pure academic bibliography + neutral `0/0` arXiv AutoTeX bundle + deterministic Hexagon `.zip` + `M12` mathematical coherence guard.

## Workspace Architecture

| Directory / File | Role | Model |
| :--- | :--- | :--- |
| `paper/` | Reconciled `19 pp` APA 7th + `PRISMA-Math v1.6` `%PDF-1.4` monograph (`yang_mills_correspondence.{tex,pdf,bbl,typ}`, `48`-entry `references.bib`, `8` pure-vector TikZ `figures/*.{tex,pdf}`) | Publication |
| `arxiv/` | Neutral `0/0` deterministic arXiv AutoTeX tarball (`yang-mills-correspondence-arxiv.tar.gz`, `11` members incl. precompiled `.bbl`) | Publication |
| `yang_mills_correspondence.md` | GitHub-Flavored Markdown companion mirror of the reconciled monograph | Publication |
| `cleanroom/` | Verbatim frozen Rule-5 intake (`ym_correspondence_omnibus_v22.typ`, `references.bib`) | Frozen Intake |
| `AUDIT_INTAKE.md` | `PRISMA-Math v1.6` zero-trust audit ledger (`111 -> 72 -> 50 -> 48`, `G-01`–`G-16`, `NEG-M63`–`NEG-M71`, `I39` subjects/cross-links, seams) | Governance |
| `code/yang_mills_verify.py` | Zero-dependency Python `3.12 -W error` verifier (`S1`–`S6`, `24/24` `RG-3`, `H1`–`H8`) | Code Model (`Apache-2.0`) |
| `rust/` | Zero-crate Rust Edition 2024 verifier (`#![forbid(unsafe_code, deprecated, ...)]`) | Code Model (`Apache-2.0`) |
| `cpp/yang_mills_verify.cpp` | Freestanding zero-heap C++20 (`<cfenv>`, `g++` = `clang++` = `ASan+UBSan`, `0` banned ELF64) | Code Model (`Apache-2.0`) |
| `swift/yang_mills_verify.swift` | Pure Swift `6.4` (`-O -warnings-as-errors -strict-memory-safety`, `SE-0458`) | Code Model (`Apache-2.0`) |
| `lean/` | Pure Lean `4.36.0` choice-free core (`YangMillsCore`, `32/32` theorems, `0 Classical.choice`, `0 sorryAx`) | Code Model (`Apache-2.0`) |
| `formalization/` | Isolated Mathlib4 `v4.36.0` + Palomar 3-kernel package (`morpheus_ym22`, `3` reusable API modules, `16/16` proved, `0 partial`, `0 sorryAx`, `palomar_id: null`) | Code Model (`Apache-2.0`) |
| `data/` | Calibration snapshot `yang_mills_correspondence_calibration.json` + `MANIFEST.sha256` | Data Model |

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

All three formal proof planes verify zero-waiver with `0 sorryAx` and `0 Lean.ofReduceBool`:
- Pure Lean `4.36.0` (`YangMillsCore`): `32/32` choice-free (`7` `[]`, `2` `[propext]`, `23` `[propext, Quot.sound]`, `0 Classical.choice`).
- Mathlib4 `v4.36.0` (`MorpheusYM22`): `16/16` proved (`1` `[propext, Quot.sound]`, `15` `[propext, Classical.choice, Quot.sound]`), 3-kernel `lake comparator` (`Lean 4.36.0 + nanoda_bin + con-ron`) & dual-language Gate `F8` clean.
- `.mph` (`morpheus/proofs/yang_mills_correspondence_p22.mph`): `16/16` `L4_Sealed` kernel-checked certs (`xor=0x090972b49f00e343 fnv=0x55be339b6f190b4c`).
