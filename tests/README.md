# Morpheus Continuous Testing & Content-Integrity Suite (`tests/`)

Permanent, zero-dependency continuous testing and content-integrity verification harness for **Morpheus** (MIT License; obeys [`AGENTS.md`](../AGENTS.md) and [`METHODOLOGY.md`](../METHODOLOGY.md)).

## Automated Gates (`content_integrity_audit.py`)

Run locally from the repository root:

```bash
python3 tests/content_integrity_audit.py
```

| Gate | Scope |
| :--- | :--- |
| **CI-1** | All `24/24` Data Model `MANIFEST.sha256` files verified from repo root (enforcing uniform repo-root-relative paths, incl. `data/zenodo/MANIFEST.sha256`, `data/formalization/MANIFEST.sha256`, `data/correspondence/MANIFEST.sha256`, & `data/safety/MANIFEST.sha256`) |
| **CI-2** | Every `Current SHA-256` inventory row in [`PROVENANCE.md`](../PROVENANCE.md) verified against disk (`0` stale hashes) |
| **CI-3** | All `12/12` canonical arXiv tarballs checked for strictly neutral `0/0` ownership headers and byte-for-byte parity vs. `paper/` |
| **CI-4** | All tracked `.png` and `.pdf` assets scanned for PNG text metadata chunks and local filesystem path leaks |
| **CI-5** | All `12/12` canonical AMS `LaTeX`/BibTeX papers checked for `0` duplicate/unresolved `\ref`/`\eqref`, `0` undefined `\cite`, `0` unused `.bib` entries (with Rule 5 waiver on frozen `v0.4.0` Horizon Piece II `farquhar1973`), `0` AI assistants in `\author`/`pdfauthor`, mandatory `\subjclass[2020]` & `\keywords`, **plus** automatic [`POLICY.md`](../POLICY.md) §5.7 **Title & Abstract Editorial Standard** enforcement for all new papers (`#16+`) and graduated papers (**Paper #08 `PC-II`** graduated at `v1.6.0` & **Horizon Synthesis Piece I `HS-I`** graduated at `v1.7.0`: title `<= 16` words / `<= 120` chars, abstract `<= 250` words / `<= 2` paragraphs, `0` internal IDs/telemetry/custom preamble macros in abstract, `<= 10` keywords; `10` remaining grandfathered papers per Rule 5; `1` positive + `10` adversarial negative self-test controls verified live) |
| **CI-6** | Every relative link across all tracked Markdown files verified to resolve on disk (`0` broken links) |
| **CI-7** | All `21/21` Lean 4.36.0 projects (`18` zero-Mathlib core incl. [`tests/correspondence_lean/`](correspondence_lean/) & [`tests/safety_lean/`](safety_lean/) + `3` Mathlib4 `v4.36.0` companions: [`formalization/`](../formalization/) for Paper #15, [`papers/triadic_wreath_nauru/formalization/`](../papers/triadic_wreath_nauru/formalization/) for Paper #08, & [`papers/horizon_synthesis/piece1_propulsion_hardware/formalization/`](../papers/horizon_synthesis/piece1_propulsion_hardware/formalization/) for `HS-I`; `lean-toolchain` pinned, Palomar repo-wide `module` header & `<= 10,000`-line enforcement on every `.lean` file, `0` forbidden tokens across all proved modules, deliberate `sorry` scoped strictly to `comparator.json`-declared `Challenge` surfaces) |
| **CI-8** | Governance ledger consistency (`NEGATIVES.md` `109` unique IDs, `CHANGELOG.md` strictly descending SemVer, umbrella `CITATION.cff` required fields & repository DOI) |
| **CI-9** | Code-vs-Data Model separation (Rule 2: zero `.json`/`.csv`/`.pkl`/`.npy` data blobs inside maintained `papers/` or `reconciliation/` `code/`, `cpp/`, `lean/`, `formalization/`, `rust/`, or top-level `lean/`, `formalization/`, `rust/`, `lattice/`, `morpheus/`, `swiftpp/`, `ergentics/`, `tests/`, allowlisting only official Lake/Comparator configs `lake-manifest.json` & `comparator.json`) |
| **CI-10** | Cryptographic SHA-256 immutability locks on frozen archived baselines (Rule 5: Paper #01 `v0.3.1`, Clean-Room Monograph I, `WP 030`–`WP 035` `cleanroom/`, Horizon Synthesis Piece I `v1.7.3` PDF, and Horizon Synthesis Pieces II–III `v0.4.0` PDFs) |
| **CI-11** | Cross-paper mathematical seam parity (`48` seams) across `Paper #01 ↔ PC-II ↔ PC-III ↔ PC-IV ↔ PC-V ↔ PC-VI ↔ Deg8Closure ↔ PC-VII ↔ PC-VIII` (complete `50/50` zero-GRH deg-8 closure, `E_6`/`E_7` Hunter–Minkowski funnels, `100`% Round-2 `14,165,877,872 > 890,007,374`, `NEG-M51`/`M52`, `SplitMix64` `RCT-20`), `Paper #14` (Euler–Mascheroni `5,020`d / Theorem EM2b / `q > 10^{2,507}` / `120` CA $> 10^{220}$ / `SplitMix64` `RCT-18/19`), `WP 030`–`WP 035 ↔ Horizon Synthesis` + `HS-I` (`NEG-W31`/`NEG-W32`/`NEG-E19`–`NEG-E23`, Corollary 6.2 `> 9.3215×`, 3-plane `SplitMix64` seam), and repo-wide Lean 4 `#print axioms` coverage (`>= 570`) |
| **CI-12** | Morpheus Standardized Universal Lexicon & Readability Gate ([`lexicon_audit.py`](lexicon_audit.py), `6/6` self-test gates `L1`–`L6` cross-checked bit-for-bit in zero-crate Rust [`lexicon_rust/`](lexicon_rust/)): `60` three-tier ISO 704 concepts (`120` deprecated-alias traps, `6` scoped symbol disambiguations) in [`data/lexicon/morpheus_universal_lexicon.json`](../data/lexicon/morpheus_universal_lexicon.json), byte-exact [`LEXICON.md`](../LEXICON.md) parity, `PC-IV`..`PC-VIII`, `Deg8Closure`, & `Paper #14` `0`-alias compliance, Negative Traps 1 & 2 (`4` injected aliases & Tier-3 `JWR = 40.0%`), positive JWR readability funnel (`40.0% -> 8.6% -> 0.0%`, `FK = 6.88`), and bit-exact `SplitMix64` seam parity (`xor=0x9f615b24f0dfd1d2`, `fnv=0x0345e6803850197e`) |
| **CI-13** | GitHub Actions workflow & release-asset synchronization (`4` workflows): 100% 40-hex commit-SHA pinning on all `uses:` actions with zero deprecated `# v1`–`# v4` core actions (`actions/checkout`, `actions/cache`, `actions/upload-artifact`), explicit least-privilege `permissions:`, `release-assets.yml` Bash/Python array parity against all `12/12` canonical papers + automated `*-hexagon.zip` builder & checksum wiring (`NEG-E12`), `zenodo-paper-dois.yml` 12/12 slug coverage & self-test wiring (`NEG-E13`), and 100% coverage of all `21` Lean `lakefile.toml` projects (`18` core incl. `tests/safety_lean/` + `3` Mathlib4 jobs), `23` Rust Edition `2024` `Cargo.toml` crates (incl. Apache-2.0 [`lattice/`](../lattice/) & [`morpheus/`](../morpheus/)), `RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings"`, live C++20 `ASan+UBSan` across `ErgenticsCXX` + all `11/11` freestanding oracles, `lattice --audit-elf` PIE/NX/Full-RELRO binary checks, `build_hexagon_bundles.py --self-test`, `zenodo_paper_publisher.py --self-test`, `formalization_audit.py --self-test`, `palomar_audit.py --self-test --run-comparator`, `correspondence_audit.py --self-test`, `unsafe_audit.py --self-test`, & `tests/safety_rust/` in `continuous-testing.yml` |
| **CI-14** | Multi-Paper End-to-End Formalization Ledger, `NEG-W29` Anti-Facade, `F7` Core Thesis Correspondence Contract, `F8` Live `Lean.Meta` Anti-Vacuity + Transitive Cone Purity & Palomar/TauCeti Platform Gate ([`formalization_audit.py`](formalization_audit.py) + [`palomar_audit.py`](palomar_audit.py), mirrored zero-Python in zero-crate `#![forbid(unsafe_code)]` Pure Rust [`formalization_rust/`](formalization_rust/)): `100%` TeX statement-to-proof mapping (`30/30` statements, `93` zero-Mathlib + `223` Mathlib4 theorems), mechanical `NEG-W29` guard, acyclic DAG, Gate `F7`, live Gate `F8` (`0` unused `Prop` hyps, `0` trivial `True`, transitive constant dependency-cone purity scan with `0` `isUnsafe`/`IO`/`Elab`/`Meta`/`sorryAx`), hard TauCeti `<= 1,250L` cap on unregistered Mathlib4 packages (`HS-I`: `14/14 <= 1,250L`), credential-stripped `bwrap --clearenv --unshare-net` 3-kernel `lake comparator`, byte-exact [`FORMALIZATION_LEDGER.md`](../FORMALIZATION_LEDGER.md) parity, `6/6` formalization + `11/11` Palomar/TauCeti traps (`P1`–`P11`), and `--compare-platforms` matrix |
| **CI-15** | End-to-End Multi-Language Correspondence Principle Engine ([`correspondence_audit.py`](correspondence_audit.py), zero-crate `#![forbid(unsafe_code)]` Pure Rust [`correspondence_rust/`](correspondence_rust/), freestanding zero-heap hardware-`FENV` C++20 [`correspondence_cpp/correspondence_fenv.cpp`](correspondence_cpp/correspondence_fenv.cpp), Pure Swift 6.4 [`correspondence_swift/correspondence_verify.swift`](correspondence_swift/correspondence_verify.swift), Pure Java 21 [`correspondence_java/`](correspondence_java/), & zero-Mathlib Lean 4.36.0 [`correspondence_lean/`](correspondence_lean/)): enforces the Core Thesis across `8/8` first-principles executable kernels (`K1`–`K8`, `402` witnesses) covering all `19/19` `CALIBRATIONS.md` entries, `20/20` Lean 4.36.0 theorems, byte-exact [`CORRESPONDENCE_LEDGER.md`](../CORRESPONDENCE_LEDGER.md) parity, `6/6` negative traps, and live multi-language bit-exact `SplitMix64` + `FNV-1a64` seam parity (`xor=0x07dbeeae37a54b3e`, `fnv=0x19eac4650afa0d2c`) |
| **CI-16** | Seven-Plane Forbid-Unsafe-Code, Deprecation-as-CVE, Active Model Allowlist, 4-Plane Security Lattice & Threat SWE-Sweep ([`unsafe_audit.py`](unsafe_audit.py) + Pure Rust [`safety_rust/`](safety_rust/) + Lean 4.36.0 [`safety_lean/`](safety_lean/) + Dual-Compiler C++20 [`safety_cpp/safety_oracle.cpp`](safety_cpp/safety_oracle.cpp) + Apache-2.0 [`lattice/`](../lattice/) & [`morpheus/`](../morpheus/)): enforces zero-unsafe, Deprecation-as-CVE, and Active Model Allowlist (`Gemini*` & first-party `Morpheus*` only) floors across `23/23` zero-crate Rust Edition `2024` crates (`91` `.rs` files), `21/21` Lean 4.36.0 projects (`-DwarningAsError=true -DautoImplicit=false`, `104` `.lean` files), `38` maintained Python `-W error` files (`+ 76` frozen `code/` baseline), `27` C++20 files (`19` zero-pointer incl. `12/12` `ErgenticsCXX` math core + `8` quarantined with `c_abi_shim.hpp` isolating all Swift↔C++20 raw pointers, PIE/NX/Full-RELRO verified via `lattice --audit-elf`), `17` Swift 6.4 files (`13` Pure Swift `SE-0458` + `4` FFI boundary), `1` Java 21 file, and `5` Shell/CI files (`16` workflow blocks `bash -n` + `set -euo pipefail`), plus `S8_THREAT_SWEEP`, `S10_LATTICE_SEAM` (`39`-record `xor=0x75950c92efd35aae`, `fnv=0xbd422c360c18531f`), `S11_MODEL_ALLOWLIST` (`3` `formalization.yaml` + `9` `.mph` + repo backend sweep), `15/15` adversarial traps (`T1`–`T15`), byte-exact [`SAFETY_LEDGER.md`](../SAFETY_LEDGER.md) parity, and live Python ↔ Rust `SplitMix64` seam parity |

## Hexagon Preprint Bundle Builder ([`build_hexagon_bundles.py`](build_hexagon_bundles.py))

Zero-dependency deterministic builder, validator, and clean-bundle diagnostic engine encoding the empirical arXiv vs. Hexagon packaging contract ([`NEG-E12`](../NEGATIVES.md)):

- **arXiv (`*-arxiv.tar.gz`):** Retains prebuilt `<main>.bbl` (arXiv does not run BibTeX).
- **Hexagon (`*-hexagon.zip`):** Built deterministically (`ZipInfo.extra = b""`, fixed Unix timestamps, zero `.DS_Store` / `__MACOSX/`) from each canonical `paper/` directory with `<main>.tex`, `references.bib`, and exact referenced `figures/*.pdf`, strictly rejecting `.bbl`, `.svg`, dangerous TeX primitives (`\write18`, `\input{|`, `\openin`/`\openout`, `\immediate\write`, `\includesvg`, `\ShellEscape`), PDF active objects (`/JavaScript`, `/JS`, `/OpenAction`, `/AA`, `/Launch`, `/RichMedia`, `/EmbeddedFile`, `/XFA`, `/SubmitForm`, `/ImportData`, `/GoToR`, `<svg`, local paths), build artifacts, and any data/script files outside `anc/`. Enforces **Zero-Unsafe Paper Formatting** (`0` waivers on `HS-I` `v1.7.7+` and any new/updated paper: guarded `\ifdefined\pdfinfo`, zero `xurl`/`\nolinkurl`, `0` non-ASCII, `%PDF-1.4` `0` `/ObjStm` / `0` `/OpenAction`, `0` ISO 32000-1 duplicate PDF dict keys, `0` warnings/overfull/underfull, dual `pdflatex+bibtex` & `lualatex` `rc=0`) alongside non-expanding `LEGACY_PAPER_FORMAT_WAIVERS` locking the `11` older papers (`15/15` adversarial negative controls + `1/1` `anc/` positive control). Supports `--diagnose` for multi-engine (`pdflatex+bibtex` & `lualatex`) comparison across all `12/12` bundles. Automatically built, verified, checksummed (`SHA256SUMS.txt`), and attached (`37` total release assets) by [`.github/workflows/release-assets.yml`](../.github/workflows/release-assets.yml).

```bash
python3 -W error tests/build_hexagon_bundles.py --self-test --compile-check
python3 -W error tests/build_hexagon_bundles.py --diagnose piece1
python3 -W error tests/build_hexagon_bundles.py --out-dir release-assets --verify
```

## Per-Paper Zenodo Preprint DOI Publisher ([`zenodo_paper_publisher.py`](zenodo_paper_publisher.py))

Zero-dependency pure-Python DataCite/Zenodo publisher and 6-gate offline validator (`Z1`–`Z6`) implementing the Two-Tier DOI Architecture ([`POLICY.md`](../POLICY.md) §5.6, [`NEG-E13`](../NEGATIVES.md)):

- **Data Model Registry:** Reads [`data/zenodo/paper_dois.json`](../data/zenodo/paper_dois.json) (`12/12` canonical AMS `LaTeX` papers, `CC BY 4.0`, SHA-256 manifested).
- **Strict 3-File Per-Paper Bundle & Fail-Fast DataCite Cleaner:** Extracts each paper's abstract cleanly to UTF-8/HTML (failing fast on any unmapped LaTeX macro or orphaned subscript), inspects staged PDFs with `inspect_pdf_cleanliness()` (`0` SVG / active PDF objects / local paths; `9/9` negative traps), stages strictly its own 3 files (PDF + neutral arXiv `.tar.gz` + zero-`.bbl` Hexagon `.zip`), links every standalone Preprint record via `isSupplementedBy` → `10.5281/zenodo.24727553`, and uploads/versions via Zenodo's Deposits + Bucket API with MD5 round-trip verification when triggered via [`.github/workflows/zenodo-paper-dois.yml`](../.github/workflows/zenodo-paper-dois.yml) (`dry-run` / `draft` / `publish`, `sandbox` / `production`).

```bash
python3 -W error tests/zenodo_paper_publisher.py --self-test
python3 -W error tests/zenodo_paper_publisher.py --paper piece1-propulsion-hardware --env sandbox --mode dry-run
```

## End-to-End Formalization & Palomar Comparator Auditors ([`formalization_audit.py`](formalization_audit.py), [`palomar_audit.py`](palomar_audit.py), [`formalization_rust/`](formalization_rust/))

Dual-plane zero-dependency auditors — Python 3.12 stdlib AND a standalone zero-crate `#![forbid(unsafe_code)]` Pure Rust binary ([`tests/formalization_rust/`](formalization_rust/), crate `morpheus-formalization-audit`, zero Python runtime) — linking canonical AMS `LaTeX` theorems, zero-Mathlib Lean 4.36.0 kernel oracles, all `3` Mathlib4 `v4.36.0` companion workspaces ([`formalization/`](../formalization/) for Paper #15, [`papers/triadic_wreath_nauru/formalization/`](../papers/triadic_wreath_nauru/formalization/) for Paper #08, & [`papers/horizon_synthesis/piece1_propulsion_hardware/formalization/`](../papers/horizon_synthesis/piece1_propulsion_hardware/formalization/) for `HS-I`, `14/14 <= 1,250L`), calibration JSONs, Gate `F7` Correspondence Principle contracts, Gate `F8` live `Lean.Meta` anti-vacuity + transitive constant dependency-cone purity, byte-identical [`FORMALIZATION_LEDGER.md`](../FORMALIZATION_LEDGER.md) emission, `MANIFEST.sha256` pure-Rust FIPS 180-4 SHA-256 verification, and credential-stripped `bwrap --clearenv --unshare-net` Palomar Registry verification:

```bash
# Pure Python plane
python3 -W error tests/formalization_audit.py --self-test --live-lean
python3 -W error tests/palomar_audit.py --self-test --compare-platforms --run-comparator

# Self-contained zero-crate Pure Rust plane (zero Python required)
RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo test --release --manifest-path tests/formalization_rust/Cargo.toml
RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo run --release --manifest-path tests/formalization_rust/Cargo.toml -- --self-test --live-lean
RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo run --release --manifest-path tests/formalization_rust/Cargo.toml -- --run-comparator
```

## Five-Language End-to-End Correspondence Principle Suite (`CI-15`: `K1`–`K8`)

Self-contained, zero-external-dependency executable engines verifying the Core Thesis across **five independent languages** against [`data/correspondence/correspondence_ledger.json`](../data/correspondence/correspondence_ledger.json) and [`CORRESPONDENCE_LEDGER.md`](../CORRESPONDENCE_LEDGER.md):

```bash
# 1. Zero-Mathlib Lean 4.36.0 Formal Oracle (20/20 theorems, 18 universal symbolic)
lake -d tests/correspondence_lean build && ./tests/correspondence_lean/.lake/build/bin/morpheus-correspondence-lean

# 2. Pure Python 3.12+ (6/6 gates, 8/8 kernels, 402 witnesses)
python3 -W error tests/correspondence_audit.py --self-test

# 3. Zero-Crate Pure Rust (Edition 2024, byte-exact MD + FIPS 180-4 SHA-256)
RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo test --release --manifest-path tests/correspondence_rust/Cargo.toml
RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo run --release --manifest-path tests/correspondence_rust/Cargo.toml -- --self-test

# 4. Freestanding Zero-Heap Hardware-FENV C++20 (g++ & clang++ + live ASan+UBSan, 0-byte diff, 0 heap allocs)
g++ -O2 -std=c++20 -frounding-math -ffp-contract=off -Wall -Wextra -Werror -Werror=deprecated -Werror=deprecated-declarations -Wcast-qual -Wformat=2 -fno-strict-aliasing -fstack-protector-strong -fstack-clash-protection -fcf-protection=full -U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=3 -fPIE -pie -Wl,-z,relro,-z,now -Wl,-z,noexecstack -fsanitize=address,undefined -fno-sanitize-recover=all tests/correspondence_cpp/correspondence_fenv.cpp -o /tmp/corr_fenv -lm && /tmp/corr_fenv

# 5. Pure Swift 6.4 (SE-0458 strict-memory-safety + warnings-as-errors, bit-exact 402-witness parity)
swiftc -O -warnings-as-errors -strict-memory-safety -Werror StrictMemorySafety tests/correspondence_swift/correspondence_verify.swift -o /tmp/corr_swift && /tmp/corr_swift
```

## Seven-Plane Forbid-Unsafe-Code, Deprecation-as-CVE, Active Model Allowlist, Security Lattice & Threat SWE-Sweep Suite (`CI-16`: `S1`–`S11` + `15/15` Traps)

Multi-plane zero-dependency safety auditors & formal security lattice enforcing zero-unsafe code, Deprecation-as-CVE, Active Model Allowlist (`Gemini*` & first-party `Morpheus*` only), and pointer quarantine across `Rust Edition 2024`, `Lean 4.36.0`, `Python 3.12+`, `C++20`, `Swift 6.4`, `Java 21`, and `Shell/CI` (`S1`–`S7`), plus `S8_THREAT_SWEEP`, `S9_LEDGER_PARITY`, `S10_LATTICE_SEAM` (`39`-record `xor=0x75950c92efd35aae`, `fnv=0xbd422c360c18531f`), and `S11_MODEL_ALLOWLIST` against [`data/safety/unsafe_policy.json`](../data/safety/unsafe_policy.json) (`v1.5.0`) and [`SAFETY_LEDGER.md`](../SAFETY_LEDGER.md):

```bash
# 1. Pure Python plane
python3 -W error tests/unsafe_audit.py --self-test

# 2. Self-contained zero-crate Pure Rust plane (Edition 2024 + forbid(unsafe_code, deprecated, non_ascii_idents))
RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo test --release --manifest-path tests/safety_rust/Cargo.toml
RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo run --release --manifest-path tests/safety_rust/Cargo.toml -- --self-test

# 3. Lean 4.36.0 Formal Security Lattice Kernel (20/20 theorems incl. s19_deprecated_is_cve_backdoor & s20_model_allowlist_enforced, 0 sorryAx)
lake -d tests/safety_lean build && ./tests/safety_lean/.lake/build/bin/morpheus-safety-lean

# 4. Dual-Compiler Zero-Heap C++20 Safety Lattice Oracle (g++ & clang++ + ASan/UBSan + PIE/NX/Full-RELRO, 0 raw ptrs, 14/14 traps)
g++ -O2 -std=c++20 -Wall -Wextra -Werror -Werror=deprecated -Werror=deprecated-declarations -Wshadow -fstack-protector-strong -fstack-clash-protection -fcf-protection=full -U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=3 -fPIE -pie -Wl,-z,relro,-z,now -Wl,-z,noexecstack -fsanitize=address,undefined -fno-sanitize-recover=all tests/safety_cpp/safety_oracle.cpp -o /tmp/safety_oracle && /tmp/safety_oracle

# 5. Apache-2.0 Morpheus Proof OS (zero-copy SHA-256 CAS + Paper/Code/Model-Allowlist Gates + ELF64 Auditor + cap-dropped bwrap, 10/10 traps)
RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo test --release --manifest-path lattice/Cargo.toml
RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo run --release --manifest-path lattice/Cargo.toml -- --self-test --benchmark --attest-paper papers/horizon_synthesis/piece1_propulsion_hardware --audit-elf lattice/target/release/morpheus-ci-lattice

# 6. First-Party Apache-2.0 Morpheus Proof Language & Morpheus-AutoProver-v0.3 (16/16 traps, 69 internal + 112 external benchmark = 181/181 proofs)
RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo test --release --manifest-path morpheus/Cargo.toml
RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo run --release --manifest-path morpheus/Cargo.toml -- --self-test --check-dir morpheus/proofs --benchmark-dir morpheus/benchmarks --emit-tauceti /tmp/morpheus-tauceti

# 7. Palomar Registry vs. TauCeti Platform Integrity comparison & First-Party PR Gatekeeper Bot (Rust Ed. 2024, 12/12 traps)
python3 -W error tests/palomar_audit.py --self-test --compare-platforms
cargo run --release --manifest-path tests/pr_bot_rust/Cargo.toml -- --self-test
```

## Continuous Integration ([`.github/workflows/continuous-testing.yml`](../.github/workflows/continuous-testing.yml) & [`.github/workflows/pr-gatekeeper.yml`](../.github/workflows/pr-gatekeeper.yml))

Runs automatically on every push to `main`, every pull request (with `concurrency:` cancellation of superseded PR runs and per-job `timeout-minutes:` guards), weekly schedule, and manual dispatch across five parallel jobs plus **Morpheus PR Gatekeeper** (`Track:`/`Model:`/`Scope-Guard:`/`Q1`–`Q5` Quality Pass, diff/header preflight, sticky scoreboard, auto `track/*` labeling):

1. **`content-integrity`**: Runs `python3 -W error tests/content_integrity_audit.py` (`16/16` gates), `python3 -W error tests/lexicon_audit.py --self-test`, `python3 -W error tests/build_hexagon_bundles.py --self-test`, `python3 -W error tests/zenodo_paper_publisher.py --self-test`, `python3 -W error tests/formalization_audit.py --self-test`, `python3 -W error tests/palomar_audit.py --self-test --compare-platforms`, `python3 -W error tests/correspondence_audit.py --self-test`, `python3 -W error tests/unsafe_audit.py --self-test`, `python3 -W error tests/new_paper_scaffold.py --self-test`, and `python3 -W error tests/cve_watchdog.py --self-test` (paired with compiled Rust `pr_bot_rust` + `intake_bot_rust` and freestanding C++20 `release_bot_cpp` + `integrity_cpp` FIPS-180-4 SHA-256 oracle).
2. **`python-verifiers`**: Runs `ruff` correctness/security checks (`E9,F63,F7,F82,S`), zero-dependency from-scratch Python `-W error` verifiers (`134/134` gates incl. `HS-I` Gate `D5`), and asserts zero unexpected working-tree drift (`git diff --exit-code`).
3. **`rust-and-cpp-verifiers`**: Builds and tests all `23/23` zero-crate Rust Edition `2024` crates (incl. Apache-2.0 [`lattice/`](../lattice/) & [`morpheus/`](../morpheus/) with live `--self-test --benchmark --attest-paper` on `HS-I` + `--audit-elf` + `--benchmark-dir morpheus/benchmarks` + `--emit-tauceti`) under `RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings"`, dual-compiler (`g++` & `clang++` + `clang-tidy` + live `g++` `ASan+UBSan` + `lattice --audit-elf`) `ErgenticsCXX` (`cmake` + `ctest`, `std::span` core + quarantined `c_abi_shim.hpp` + `2,500`-trial `SplitMix64` fuzz), all `11/11` freestanding zero-heap C++20 oracles (incl. `HS-I` Gate `C7` and `tests/safety_cpp/safety_oracle.cpp`) with `0`-byte `diff -u` parity, expanded `nm -u` zero-heap/deprecated-libc ban, `lattice --audit-elf` PIE/NX/Full-RELRO verification, live `ASan+UBSan` on ALL `11/11` oracles, Pure Java 21, Pure Swift 6.4 `SE-0458` + `-warnings-as-errors` when `swiftc` is present, and live cross-plane `SplitMix64` seam parity across all calibration JSONs, `CI-12`, `CI-14`, `CI-15`, `CI-16`, and the 4-plane Security Lattice (`S10_LATTICE_SEAM`).
4. **`lean-formal-oracles`**: Installs `elan` + `leanprover/lean4:v4.36.0` (cached), builds and executes all `18/18` zero-Mathlib Lean 4 `module`-system projects (`378/378` kernel-checked theorems, incl. `tests/correspondence_lean/` `20/20` and `tests/safety_lean/` `20/20`), emits and builds the full TauCeti-compliant Lean `4.36.0` package (`--emit-tauceti`, `lake build --iofail`, all files `<= 1,250L`, shared `MorpheusPrelude`, `-DwarningAsError=true -DautoImplicit=false`) across all `181/181` `.mph -> Lean 4.36.0` certificates (`69` internal across `5` modules + `112` external benchmark proofs across `5` suites via `Morpheus-AutoProver-v0.3`), and asserts `181/181` theorems audited in `AxiomAudit.lean` with `0` `sorryAx` and `0` `Lean.ofReduceBool`.
5. **`mathlib-formalization`**: Installs `bubblewrap`, fetches the prebuilt Mathlib4 `v4.36.0` `.olean` cache, builds all `3` pure-`.olean` Mathlib4 workspaces (`formalization/` `81/81`, `papers/triadic_wreath_nauru/formalization/` `48/48`, `papers/horizon_synthesis/piece1_propulsion_hardware/formalization/` `30/30` across `14/14 <= 1,250L` files) under `-DwarningAsError=true -DautoImplicit=false`, executes dual-language live kernel introspection (`Lean.collectAxioms` + Gate `F8` `Lean.Meta` anti-vacuity & transitive dependency-cone purity), and runs credential-stripped `bwrap --clearenv --unshare-net` 3-kernel **`lake comparator`** (**Lean 4.36.0 + `nanoda_bin` + `con-ron`**) across all `3` workspaces.
