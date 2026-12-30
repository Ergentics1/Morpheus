# Morpheus ZFC Finite-Set Font & Document Egress Audit Ledger

> **Auto-generated from live zero-crate Rust Ed. 2024 sweeps** by [`tests/intake_bot_rust/src/main.rs`](tests/intake_bot_rust/src/main.rs) (`I32`–`I36`) and cross-locked diff-scoped on every PR by [`tests/pr_bot_rust/src/main.rs`](tests/pr_bot_rust/src/main.rs) (`B19`–`B23`). Do not hand-edit — regenerate via `morpheus-intake-bot --write-egress-ledger` and verify byte-exact parity in `--audit-all` / CI.

- **Formal Model:** `ZFC - Inf` Ackermann Hereditarily-Finite (`u64`) defect bitset `D <= 2^8 - 1`; a document or workspace is clean iff `D = 0` (empty set by Extensionality).
- **Keyed SplitMix64 Ledger Seed:** `0x5a46434547524531`
- **Deterministic Ledger Seal:** `xor=0x1ca14dd8f2a52469`, `fnv=0xa63d87df123b9c3c`
- **Portfolio Sweep Totals:** `24/24` paper workspaces clean · `139` PDFs (`98` uncompressed `%PDF-1.4` full font-object audit + `41` frozen `/ObjStm` baseline dictionary-egress audit) · `113` TeX/Typst sources · `2465/2465` inspected PDF font objects embedded (`0` unembedded, `0` `/Type3`) · `0` active PDF egress tokens · `11/11` external `/URI` links on scholarly HTTPS allowlist (`0` unallowlisted) · aggregate HF defect set `0x00`.

## 1. ZFC (`ZFC - Inf`) Finite-Set Defect Atoms (`E0`–`E7`)

| Bit | Atom | Formal Membership Criterion (Evaluated Outside `stream...endstream`) | Enforcement |
| :---: | :--- | :--- | :--- |
| `1 << 0` | `ZFC_E0_UNEMBEDDED_FONT` | Any `/Type /Font` object in an uncompressed (`0 /ObjStm`) PDF lacking an embedded `/FontFile`, `/FontFile2`, or `/FontFile3` stream (direct or via `/DescendantFonts` -> `CIDFont` -> `/FontDescriptor`), blocking Standard-14 / host font-substitution egress. | `I32`, `B19` |
| `1 << 1` | `ZFC_E1_TYPE3_BITMAP_FONT` | Any `/Subtype /Type3` bitmap font dictionary in maintained paper or vector-figure PDFs. | `I32`, `B19` |
| `1 << 2` | `ZFC_E2_ACTIVE_PDF_EGRESS` | Any exact PDF-delimiter-bounded active dictionary Name token (`/JavaScript`, `/JS`, `/OpenAction`, `/AA`, `/Launch`, `/SubmitForm`, `/ImportData`, `/GoToR`, `/GoToE`, `/RichMedia`, `/EmbeddedFile`, `/Filespec`, `/XFA`, `/AcroForm`, `/Sound`, `/Movie`, `/Rendition`). Delimiter parsing prevents false positives on subset font prefixes such as `/BaseFont/JSBZKE+...`. | `I32`, `B19` |
| `1 << 3` | `ZFC_E3_UNALLOWLISTED_URI` | Any PDF `/URI (...)` link whose scheme is not `https://` or whose host is outside the `16`-host scholarly allowlist (`doi.org`, `arxiv.org`, `hexagonmath.org`, `palomar-registry.org`, `zenodo.org`, `github.com`, `orcid.org`, `ntrs.nasa.gov`, `oeis.org`, `lmfdb.org`, etc.), or any hex-obfuscated `/URI <...>`. | `I32`, `B19` |
| `1 << 4` | `ZFC_E4_HOST_OR_CDN_FONT` | Any absolute OS font-directory path or remote web-font CDN host inside PDF dictionaries or TeX/Typst sources. | `I32`, `I33`, `B19`, `B20` |
| `1 << 5` | `ZFC_E5_SOURCE_REMOTE_OR_SHELL` | Any remote Typst `#import` / CSS `@import` URL, Typst `@preview/` network package import, TeX `\write18` shell escape, or active `javascript:` / `file://` / `data:` `\href` scheme in TeX/Typst sources. | `I33`, `B20` |
| `1 << 6` | `ZFC_E6_DYNAMIC_LOAD_OR_PLUGIN` | Any active TeX/Lua dynamic loader or pipe (`\directlua{`, `package.loadlib`, `ffi.load`, `os.execute`, `\openin`, `\openout`, `\input|`, `\input{|`) or Typst WASM `plugin(` / absolute or parent-traversal host `read`/`json`/`yaml`/`toml`/`csv`/`image` call. | `I36`, `B23` |
| `1 << 7` | `ZFC_E7_PROPRIETARY_FONT_FALLBACK` | Any active TeX/Typst font selector (`\setmainfont`, `\setsansfont`, `\setmonofont`, `\newfontfamily`, `font:`) referencing proprietary OS fonts (`Arial`, `Helvetica`, `Times New Roman`, `Segoe UI`, `Calibri`, `Cambria`, `Menlo`, `Consolas`, `Comic Sans`, `Trebuchet`, `Verdana`) instead of portable Computer/Latin Modern. | `I36`, `B23` |

## 2. Per-Workspace Font & Egress Audit Matrix

| Workspace | PDFs (`Uncomp / ObjStm`) | Fonts Embedded | `/Type3` | Active Egress | `/URI` Allowed | TeX/Typst Sources | HF Set `D` | Status |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `papers/arithmetic_frontiers_closure` | `5` (`0 / 5`) | *(ObjStm)* | `0` | `0` | `0/0` | `1` | `0x00` | **PASS** |
| `papers/complete_deg8_nauru_closure` | `5` (`0 / 5`) | *(ObjStm)* | `0` | `0` | `0/0` | `1` | `0x00` | **PASS** |
| `papers/cycle_domination_nikoghosyan` | `11` (`11 / 0`) | `330/330` | `0` | `0` | `0/0` | `12` | `0x00` | **PASS** |
| `papers/discrete_time_flatness` | `11` (`11 / 0`) | `348/348` | `0` | `0` | `0/0` | `12` | `0x00` | **PASS** |
| `papers/euler_mascheroni_frontier` | `5` (`0 / 5`) | *(ObjStm)* | `0` | `0` | `0/0` | `1` | `0x00` | **PASS** |
| `papers/even_primitive_octic_closure` | `5` (`0 / 5`) | *(ObjStm)* | `0` | `0` | `0/0` | `1` | `0x00` | **PASS** |
| `papers/horizon_dynamics_meta_analysis` | `11` (`11 / 0`) | `316/316` | `0` | `0` | `0/0` | `12` | `0x00` | **PASS** |
| `papers/horizon_synthesis/piece1_propulsion_hardware` | `4` (`4 / 0`) | `119/119` | `0` | `0` | `8/8` | `2` | `0x00` | **PASS** |
| `papers/horizon_synthesis/piece2_smallbody_crtbp` | `4` (`4 / 0`) | `107/107` | `0` | `0` | `0/0` | `5` | `0x00` | **PASS** |
| `papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn` | `11` (`11 / 0`) | `349/349` | `0` | `0` | `0/0` | `12` | `0x00` | **PASS** |
| `papers/navier_stokes_structure` | `4` (`4 / 0`) | `108/108` | `0` | `0` | `0/0` | `5` | `0x00` | **PASS** |
| `papers/ramanujan_music_in_numbers` | `4` (`4 / 0`) | `76/76` | `0` | `0` | `3/3` | `5` | `0x00` | **PASS** |
| `papers/realquad_x02116_deg8` | `5` (`0 / 5`) | *(ObjStm)* | `0` | `0` | `0/0` | `1` | `0x00` | **PASS** |
| `papers/spectral_graph_interlacing_tauceti` | `9` (`9 / 0`) | `205/205` | `0` | `0` | `0/0` | `10` | `0x00` | **PASS** |
| `papers/triadic_3adic_frontier` | `5` (`0 / 5`) | *(ObjStm)* | `0` | `0` | `0/0` | `1` | `0x00` | **PASS** |
| `papers/triadic_open_frontiers` | `5` (`0 / 5`) | *(ObjStm)* | `0` | `0` | `0/0` | `1` | `0x00` | **PASS** |
| `papers/triadic_wreath_nauru` | `6` (`0 / 6`) | *(ObjStm)* | `0` | `0` | `0/0` | `1` | `0x00` | **PASS** |
| `papers/wp030_shape_propulsion` | `1` (`1 / 0`) | `13/13` | `0` | `0` | `0/0` | `1` | `0x00` | **PASS** |
| `papers/wp031_3d_j2_hil` | `1` (`1 / 0`) | `11/11` | `0` | `0` | `0/0` | `1` | `0x00` | **PASS** |
| `papers/wp032_bennu_3body` | `1` (`1 / 0`) | `11/11` | `0` | `0` | `0/0` | `1` | `0x00` | **PASS** |
| `papers/wp033_halo_tag_guidance` | `1` (`1 / 0`) | `10/10` | `0` | `0` | `0/0` | `1` | `0x00` | **PASS** |
| `papers/wp034_null_cone_gravity` | `1` (`1 / 0`) | `16/16` | `0` | `0` | `0/0` | `1` | `0x00` | **PASS** |
| `papers/wp035_tuft_hagedorn_repair` | `1` (`1 / 0`) | `10/10` | `0` | `0` | `0/0` | `1` | `0x00` | **PASS** |
| `papers/yang_mills_correspondence` | `23` (`23 / 0`) | `436/436` | `0` | `0` | `0/0` | `24` | `0x00` | **PASS** |

## 3. Frozen-Baseline Scope & Epistemic Boundaries (`Rule 5` & `NEG-E36`)

1. **Uncompressed `%PDF-1.4` (`0 /ObjStm`) vs. Legacy `/ObjStm` Baselines:** All `98` zero-`ObjStm` PDFs across graduated `%PDF-1.4` manuscripts and vector TikZ figures undergo complete indirect-object `/Font` -> `/FontDescriptor` -> `/FontFile*` inspection (`E0`–`E4`). Earlier frozen `%PDF-1.5` baselines (`41` PDFs across `PC-II`..`PC-VIII` & Paper `#14`) store indirect font dictionaries inside FlateDecode `/ObjStm` streams; per `AGENTS.md` Rule 5 & Rule 6, they are preserved untouched and audited honestly on uncompressed top-level dictionaries (`E2`–`E4`) plus their `.tex`/`.typ` sources (`E4`–`E7`).
2. **Root Frozen Paper `#01` Figures & Verbatim `cleanroom/` Intakes:** Root `paper/figures/*.pdf` (`8` legacy `/Type3` matplotlib figures from frozen Paper `#01`) and `papers/*/cleanroom/` verbatim intakes are strictly exempted from diff-scoped PR mutation gates (`B19`–`B23`) per `AGENTS.md` Rule 5.
3. **Exact PDF Name Delimiter Boundary (`NEG-E36`):** PDF Name tokens are checked strictly on ISO 32000-1 delimiter boundaries outside `stream...endstream`, eliminating `/JS` false positives on real embedded subset font names (e.g. `/BaseFont/JSBZKE+DejaVuSansMono-Bold` in `wp031_3d_j2_hil`) while deterministically trapping every genuine `/JS` or `/JavaScript` dictionary key.

## 4. Adversarial Traps & Regeneration

- **Intake Bot (`tests/intake_bot_rust`):** `I32_ZFC_PDF_FONT_AND_EGRESS_SWEEP` (`E0`–`E4`), `I33_ZFC_SOURCE_FONT_AND_REMOTE_EGRESS_SWEEP` (`E4`–`E5`), `I34_CODING_LANGUAGE_JARGON_FIREWALL`, `I35_INTAKE_PROMPT_INJECTION_DEFENSE`, `I36_ZFC_DYNAMIC_LOAD_AND_PROPRIETARY_FONT_SWEEP` (`E6`–`E7`), `I37_ERRATA_CLAIM_VS_EQUATION_GUARD`, and `I38_ENV_AND_DYNAMIC_LOADER_HYGIENE`.
- **PR Gatekeeper (`tests/pr_bot_rust`):** `B19_ZFC_DIFF_PDF_FONT_AND_EGRESS_SWEEP`, `B20_ZFC_DIFF_SOURCE_FONT_EGRESS_SWEEP`, `B21_CODING_LANGUAGE_JARGON_IN_MANUSCRIPT`, `B22_INTAKE_PROMPT_INJECTION_BLOCKED`, and `B23_ZFC_E6_E7_DYNAMIC_LOAD_AND_FONT_FALLBACK` (diff-scoped on new/edited PDFs & sources, enforcing frozen-baseline exemptions).
- **Regenerate & Verify:**
  ```bash
  ./tests/intake_bot_rust/target/release/morpheus-intake-bot --write-egress-ledger
  ./tests/intake_bot_rust/target/release/morpheus-intake-bot --self-test --audit-all
  ```
