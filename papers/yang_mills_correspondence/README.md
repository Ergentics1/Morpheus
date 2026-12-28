# Paper #22 — Yang–Mills Correspondence, Dimensional Scaling, and Multi-Scale Lattice Verification

**Author:** Ashton Wilson (Ergentics, LLC)  
**Standard:** `PRISMA-Math v1.6` (`RG-1`–`RG-6`, 6-axis $C_{\mathrm{cal}}$, Pure Swift `6.4` Dimensional Analysis Verification, Opt-In §12.4 Hybrid Bound Testing)  
**Status:** Part 1A staged (verbatim Rule-5 cleanroom intake + zero-trust `NEG-M63`–`NEG-M71` audit + live Python `3.12` oracle & calibration JSON; Part 1B compiled 3-language Rust/C++20/Swift lock, Part 1C Pure Lean + Mathlib4 3-kernel + `.mph`, and Part 2 reconciled `%PDF-1.4` monograph follow sequentially).

## Workspace Architecture

| Directory / File | Role | Model |
| :--- | :--- | :--- |
| `cleanroom/` | Verbatim frozen Rule-5 intake (`ym_correspondence_omnibus_v22.typ`, `references.bib`) | Frozen Intake |
| `AUDIT_INTAKE.md` | `PRISMA-Math v1.6` zero-trust audit ledger (`NEG-M63`–`NEG-M71`, subjects, seams) | Governance |
| `code/yang_mills_verify.py` | Zero-dependency Python `3.12 -W error` verifier (`S1`–`S6`, `24/24` `RG-3`, `H1`–`H8`) | Code Model (`Apache-2.0`) |
| `data/` | Calibration snapshot `yang_mills_correspondence_calibration.json` + `MANIFEST.sha256` | Data Model |

## Quick Verification

```bash
python3 -W error papers/yang_mills_correspondence/code/yang_mills_verify.py --check-only
```

Outputs bit-exact seams:
- `SEAM_P22 xor=0xcb2225386afd9e86 fnv=0xf4a4ab687248f663`
- `SEAM_P22_HYBRID xor=0x0d30e6061bc9107a fnv=0x7801cd60cf6c88e0`
