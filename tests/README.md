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
| **CI-7** | All `20/20` Lean 4.36.0 projects (`17` zero-Mathlib core incl. [`tests/correspondence_lean/`](correspondence_lean/) + `3` Mathlib4 `v4.36.0` companions: [`formalization/`](../formalization/) for Paper #15, [`papers/triadic_wreath_nauru/formalization/`](../papers/triadic_wreath_nauru/formalization/) for Paper #08, & [`papers/horizon_synthesis/piece1_propulsion_hardware/formalization/`](../papers/horizon_synthesis/piece1_propulsion_hardware/formalization/) for `HS-I`; `lean-toolchain` pinned, Palomar repo-wide `module` header & `<= 10,000`-line enforcement on every `.lean` file, `0` forbidden tokens across all proved modules, deliberate `sorry` scoped strictly to `comparator.json`-declared `Challenge` surfaces) |
| **CI-8** | Governance ledger consistency (`NEGATIVES.md` `104` unique IDs, `CHANGELOG.md` strictly descending SemVer, umbrella `CITATION.cff` required fields & repository DOI) |
| **CI-9** | Code-vs-Data Model separation (Rule 2: zero `.json`/`.csv`/`.pkl`/`.npy` data blobs inside maintained `papers/` or `reconciliation/` `code/`, `cpp/`, `lean/`, `formalization/`, `rust/`, or top-level `lean/`, `formalization/`, `swiftpp/`, `ergentics/`, `tests/`, allowlisting only official Lake/Comparator configs `lake-manifest.json` & `comparator.json`) |
| **CI-10** | Cryptographic SHA-256 immutability locks on frozen archived baselines (Rule 5: Paper #01 `v0.3.1`, Clean-Room Monograph I, `WP 030`–`WP 035` `cleanroom/`, Horizon Synthesis Piece I `v1.7.3` PDF, and Horizon Synthesis Pieces II–III `v0.4.0` PDFs) |
| **CI-11** | Cross-paper mathematical seam parity (`48` seams) across `Paper #01 ↔ PC-II ↔ PC-III ↔ PC-IV ↔ PC-V ↔ PC-VI ↔ Deg8Closure ↔ PC-VII ↔ PC-VIII` (complete `50/50` zero-GRH deg-8 closure, `E_6`/`E_7` Hunter–Minkowski funnels, `100`% Round-2 `14,165,877,872 > 890,007,374`, `NEG-M51`/`M52`, `SplitMix64` `RCT-20`), `Paper #14` (Euler–Mascheroni `5,020`d / Theorem EM2b / `q > 10^{2,507}` / `120` CA $> 10^{220}$ / `SplitMix64` `RCT-18/19`), `WP 030`–`WP 035 ↔ Horizon Synthesis` + `HS-I` `v1.7.3` (`NEG-W31`/`NEG-W32`/`NEG-E19`/`NEG-E20`, Corollary 6.2 `> 9.3215×`, 3-plane `SplitMix64` seam), and repo-wide Lean 4 `#print axioms` coverage (`>= 570`: `358` core + `127` Paper #15 Mathlib4 + `73` Paper #08 Mathlib4 + `25` `HS-I` Mathlib4 = `583`) |
| **CI-12** | Morpheus Standardized Universal Lexicon & Readability Gate ([`lexicon_audit.py`](lexicon_audit.py), `6/6` self-test gates `L1`–`L6` cross-checked bit-for-bit in zero-crate Rust [`lexicon_rust/`](lexicon_rust/)): `60` three-tier ISO 704 concepts (`120` deprecated-alias traps, `6` scoped symbol disambiguations) in [`data/lexicon/morpheus_universal_lexicon.json`](../data/lexicon/morpheus_universal_lexicon.json), byte-exact [`LEXICON.md`](../LEXICON.md) parity, `PC-IV`..`PC-VIII`, `Deg8Closure`, & `Paper #14` `0`-alias compliance, Negative Traps 1 & 2 (`4` injected aliases & Tier-3 `JWR = 40.0%`), positive JWR readability funnel (`40.0% -> 8.6% -> 0.0%`, `FK = 6.88`), and bit-exact `SplitMix64` seam parity (`xor=0x9f615b24f0dfd1d2`, `fnv=0x0345e6803850197e`) |
| **CI-13** | GitHub Actions workflow & release-asset synchronization (`4` workflows): 100% 40-hex commit-SHA pinning on all `uses:` actions, explicit least-privilege `permissions:`, `release-assets.yml` Bash/Python array parity against all `12/12` canonical papers + automated `*-hexagon.zip` builder & checksum wiring (`NEG-E12`), `zenodo-paper-dois.yml` 12/12 slug coverage & self-test wiring (`NEG-E13`), and 100% coverage of all `20` Lean `lakefile.toml` projects (`17` core + `3` Mathlib4 jobs: `formalization/`, `papers/triadic_wreath_nauru/formalization/`, & `papers/horizon_synthesis/piece1_propulsion_hardware/formalization/`), `21` Rust `Cargo.toml` crates, `RUSTFLAGS="-F unsafe_code -D warnings"`, live C++20 UBSan (`-fsanitize=undefined -fno-sanitize-recover=all`), `build_hexagon_bundles.py --self-test`, `zenodo_paper_publisher.py --self-test`, `formalization_audit.py --self-test`, `palomar_audit.py --self-test --run-comparator`, `correspondence_audit.py --self-test`, `unsafe_audit.py --self-test`, `tests/correspondence_cpp/correspondence_fenv.cpp`, `tests/formalization_rust/`, `tests/correspondence_rust/`, & `tests/safety_rust/` in `continuous-testing.yml` |
| **CI-14** | Multi-Paper End-to-End Formalization Ledger, `NEG-W29` Anti-Facade, `F7` Core Thesis Correspondence Contract & Palomar/TauCeti Platform Gate ([`formalization_audit.py`](formalization_audit.py) + [`palomar_audit.py`](palomar_audit.py), mirrored zero-Python in zero-crate `#![forbid(unsafe_code)]` Pure Rust [`formalization_rust/`](formalization_rust/)): `100%` TeX statement-to-proof mapping across Paper #15 (`8/8`), Paper #08 (`15/15`), & `HS-I` (`6/6` → `29/29`) against [`data/formalization/statement_ledger.json`](../data/formalization/statement_ledger.json) (`v1.1.0`), `100%` zero-Mathlib (`93`) + Mathlib4 (`218`) declaration & `#print axioms` coverage, mechanical `NEG-W29` symbolic-vs-ground tier guard, acyclic cross-paper Dependency DAG + live upstream `.tex` label checks, Gate **`F7`** enforcing structured `correspondence` contracts (older theory, dimensionless regime, quantifiable error bound & `K1`–`K8` linkage) on all `29/29` statements, byte-exact [`FORMALIZATION_LEDGER.md`](../FORMALIZATION_LEDGER.md) parity, live Python ↔ Rust `SplitMix64` seam parity, `6/6` formalization + `10/10` Palomar/TauCeti adversarial negative controls (incl. `P7` `NEG-E17` claim-vs-type guard & `P10` TauCeti `--iofail`/IO-meta/injection), `--compare-platforms` Palomar Registry vs. TauCeti comparison matrix, repo-wide `module` + `Challenge`/`Solution`/`comparator.json`/`formalization.yaml` v0.4 validation across all `3` Mathlib4 workspaces, and live `.olean` `Lean.collectAxioms` + sandboxed 3-kernel `lake comparator` (`Lean` + `nanoda_bin` + `con-ron`) |
| **CI-15** | End-to-End Multi-Language Correspondence Principle Engine ([`correspondence_audit.py`](correspondence_audit.py), zero-crate `#![forbid(unsafe_code)]` Pure Rust [`correspondence_rust/`](correspondence_rust/), freestanding zero-heap hardware-`FENV` C++20 [`correspondence_cpp/correspondence_fenv.cpp`](correspondence_cpp/correspondence_fenv.cpp), Pure Swift 6.4 [`correspondence_swift/correspondence_verify.swift`](correspondence_swift/correspondence_verify.swift), & zero-Mathlib Lean 4.36.0 [`correspondence_lean/`](correspondence_lean/)): enforces the Core Thesis (*every deeper theory smoothly contains the older theory inside its proven dimensionless regime with a quantifiable error bound*) across `8/8` first-principles executable kernels (`K1`–`K8`, `402` witnesses) covering all `19/19` `CALIBRATIONS.md` (`C-1`–`C-17`) entries, `20/20` Lean 4.36.0 theorems (`18` universal symbolic + `2` exact ground anchors, `#print axioms` + `NEG-W29`), byte-exact [`CORRESPONDENCE_LEDGER.md`](../CORRESPONDENCE_LEDGER.md) parity, `6/6` adversarial negative controls, `0`-byte `g++`/`clang++` `diff -u` & `0` heap allocs, and live multi-language bit-exact `SplitMix64` + `FNV-1a64` seam parity (`xor=0x07dbeeae37a54b3e`, `fnv=0x19eac4650afa0d2c`) |
| **CI-16** | Seven-Plane Forbid-Unsafe-Code & Threat SWE-Sweep ([`unsafe_audit.py`](unsafe_audit.py) + zero-crate `#![forbid(unsafe_code)]` Pure Rust [`safety_rust/`](safety_rust/)): enforces zero-unsafe code across `21/21` zero-crate Rust crates (`[lints.rust] unsafe_code = "forbid"` + crate-root `#![forbid(unsafe_code)]` + `RUSTFLAGS="-F unsafe_code -D warnings"`), `20/20` Lean 4.36.0 projects (`0` `unsafe`/`partial`/`@[implemented_by]`/`@[extern]`/`lcProof`/`native_decide`/`axiom`), `38` maintained Python files (`0` `eval`/`exec`/`compile`/`__import__`/`ctypes`/`pickle`/`shell=True`/`extractall` + scoped network/env allowlist + `ruff` `E9,F63,F7,F82,S` + non-expanding `code/` baseline lock), `25` C++20 files (`0` `reinterpret_cast`/`const_cast`/`sprintf`/`malloc`/`new`/`delete`/`goto`/`asm`/`union`/`syscall`/`mmap`/`dlopen`/`getenv` + hardened `-Wshadow -fstack-protector-strong -D_FORTIFY_SOURCE=2` + `clang-tidy` + `2,500`-trial `SplitMix64` fuzz + live `g++` `ASan+UBSan`), `17` Swift 6.4 files (`13` Pure Swift with `SE-0458` `-strict-memory-safety -Werror StrictMemorySafety` + `4` non-expanding Lane-3 C++ ABI files), `1` Java 21 FFI harness, and `5` Shell/CI files (`15` workflow bash blocks `bash -n` + `set -euo pipefail`), plus `S8_THREAT_SWEEP` across `755` non-binary tracked files (credential harvesting, host fingerprinting, API harvesting, unsafe OS/asm/Lean IO-meta, Trojan-Source bidi/zero-width/tag Unicode, and prompt injections), `11/11` adversarial negative traps (`T1`–`T11`), byte-exact [`SAFETY_LEDGER.md`](../SAFETY_LEDGER.md) parity, and live Python ↔ Rust `SplitMix64` seam parity (`1,125` records; `xor=0x61a4e372168ebf6a`, `fnv=0xb0e77b486867e7e7`) |

## Hexagon Preprint Bundle Builder ([`build_hexagon_bundles.py`](build_hexagon_bundles.py))

Zero-dependency deterministic builder and validator encoding the empirical arXiv vs. Hexagon packaging contract ([`NEG-E12`](../NEGATIVES.md)):

- **arXiv (`*-arxiv.tar.gz`):** Retains prebuilt `<main>.bbl` (arXiv does not run BibTeX).
- **Hexagon (`*-hexagon.zip`):** Built deterministically (`ZipInfo.extra = b""`, fixed Unix timestamps, zero `.DS_Store` / `__MACOSX/`) from each canonical `paper/` directory with `<main>.tex`, `references.bib`, and exact referenced `figures/*.pdf`, strictly rejecting `.bbl`, build artifacts, and any data/script files outside `anc/`. Automatically built, verified, checksummed (`SHA256SUMS.txt`), and attached (`37` total release assets) by [`.github/workflows/release-assets.yml`](../.github/workflows/release-assets.yml).

```bash
python3 tests/build_hexagon_bundles.py --self-test
python3 tests/build_hexagon_bundles.py --out-dir release-assets --verify
```

## Per-Paper Zenodo Preprint DOI Publisher ([`zenodo_paper_publisher.py`](zenodo_paper_publisher.py))

Zero-dependency pure-Python DataCite/Zenodo publisher and 6-gate offline validator (`Z1`–`Z6`) implementing the Two-Tier DOI Architecture ([`POLICY.md`](../POLICY.md) §5.6, [`NEG-E13`](../NEGATIVES.md)):

- **Data Model Registry:** Reads [`data/zenodo/paper_dois.json`](../data/zenodo/paper_dois.json) (`12/12` canonical AMS `LaTeX` papers, `CC BY 4.0`, SHA-256 manifested).
- **Strict 3-File Per-Paper Bundle & Fail-Fast DataCite Cleaner:** Extracts each paper's abstract cleanly to UTF-8/HTML (failing fast on any unmapped LaTeX macro or orphaned subscript), stages strictly its own 3 files (PDF + neutral arXiv `.tar.gz` + zero-`.bbl` Hexagon `.zip`), links every standalone Preprint record via `isSupplementedBy` → `10.5281/zenodo.24727553`, and uploads/versions via Zenodo's Deposits + Bucket API with MD5 round-trip verification when triggered via [`.github/workflows/zenodo-paper-dois.yml`](../.github/workflows/zenodo-paper-dois.yml) (`dry-run` / `draft` / `publish`, `sandbox` / `production`).

```bash
python3 tests/zenodo_paper_publisher.py --self-test
python3 tests/zenodo_paper_publisher.py --paper piece1-propulsion-hardware --env sandbox --mode dry-run
```

## End-to-End Formalization & Palomar Comparator Auditors ([`formalization_audit.py`](formalization_audit.py), [`palomar_audit.py`](palomar_audit.py), [`formalization_rust/`](formalization_rust/))

Dual-plane zero-dependency auditors — Python 3.12 stdlib AND a standalone zero-crate `#![forbid(unsafe_code)]` Pure Rust binary ([`tests/formalization_rust/`](formalization_rust/), crate `morpheus-formalization-audit`, zero Python runtime) — linking canonical AMS `LaTeX` theorems, zero-Mathlib Lean 4.36.0 kernel oracles, all `3` Mathlib4 `v4.36.0` companion workspaces ([`formalization/`](../formalization/) for Paper #15, [`papers/triadic_wreath_nauru/formalization/`](../papers/triadic_wreath_nauru/formalization/) for Paper #08, & [`papers/horizon_synthesis/piece1_propulsion_hardware/formalization/`](../papers/horizon_synthesis/piece1_propulsion_hardware/formalization/) for `HS-I`), calibration JSONs, Gate `F7` Correspondence Principle contracts, byte-identical [`FORMALIZATION_LEDGER.md`](../FORMALIZATION_LEDGER.md) emission, `MANIFEST.sha256` pure-Rust FIPS 180-4 SHA-256 verification, and Palomar Registry submission artifacts (`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` `v0.4`):

```bash
# Pure Python plane
python3 tests/formalization_audit.py --self-test --live-lean
python3 tests/palomar_audit.py --self-test --run-comparator

# Self-contained zero-crate Pure Rust plane (zero Python required)
RUSTFLAGS="-F unsafe_code -D warnings" cargo test --release --manifest-path tests/formalization_rust/Cargo.toml
RUSTFLAGS="-F unsafe_code -D warnings" cargo run --release --manifest-path tests/formalization_rust/Cargo.toml -- --self-test --live-lean
RUSTFLAGS="-F unsafe_code -D warnings" cargo run --release --manifest-path tests/formalization_rust/Cargo.toml -- --run-comparator
```

## Five-Language End-to-End Correspondence Principle Suite (`CI-15`: `K1`–`K8`)

Self-contained, zero-external-dependency executable engines verifying the Core Thesis across **five independent languages** against [`data/correspondence/correspondence_ledger.json`](../data/correspondence/correspondence_ledger.json) and [`CORRESPONDENCE_LEDGER.md`](../CORRESPONDENCE_LEDGER.md):

```bash
# 1. Zero-Mathlib Lean 4.36.0 Formal Oracle (20/20 theorems, 18 universal symbolic)
lake -d tests/correspondence_lean build && ./tests/correspondence_lean/.lake/build/bin/morpheus-correspondence-lean

# 2. Pure Python 3.12+ (6/6 gates, 8/8 kernels, 402 witnesses)
python3 tests/correspondence_audit.py --self-test

# 3. Zero-Crate Pure Rust (#![forbid(unsafe_code)], byte-exact MD + FIPS 180-4 SHA-256)
RUSTFLAGS="-F unsafe_code -D warnings" cargo test --release --manifest-path tests/correspondence_rust/Cargo.toml
RUSTFLAGS="-F unsafe_code -D warnings" cargo run --release --manifest-path tests/correspondence_rust/Cargo.toml -- --self-test

# 4. Freestanding Zero-Heap Hardware-FENV C++20 (g++ & clang++ + live UBSan, 0-byte diff, 0 heap allocs)
g++ -O2 -std=c++20 -frounding-math -ffp-contract=off -Wall -Wextra -Werror -Wcast-qual -Wformat=2 -fno-strict-aliasing -fsanitize=undefined -fno-sanitize-recover=all tests/correspondence_cpp/correspondence_fenv.cpp -o /tmp/corr_fenv -lm && /tmp/corr_fenv

# 5. Pure Swift 6.4 (SE-0458 strict-memory-safety, bit-exact 402-witness parity)
swiftc -O -strict-memory-safety -Werror StrictMemorySafety tests/correspondence_swift/correspondence_verify.swift -o /tmp/corr_swift && /tmp/corr_swift
```

## Seven-Plane Forbid-Unsafe-Code & Threat SWE-Sweep Suite (`CI-16`: `S1`–`S9` + `11/11` Traps)

Dual-plane zero-dependency safety auditors enforcing zero-unsafe code across `Rust`, `Lean 4.36.0`, `Python 3.12+`, `C++20`, `Swift 6.4`, `Java 21`, and `Shell/CI` (`S1`–`S7`), plus repo-wide `S8_THREAT_SWEEP` and `S9_LEDGER_PARITY` against [`data/safety/unsafe_policy.json`](../data/safety/unsafe_policy.json) (`v1.2.0`) and [`SAFETY_LEDGER.md`](../SAFETY_LEDGER.md):

```bash
# Pure Python plane
python3 tests/unsafe_audit.py --self-test

# Self-contained zero-crate Pure Rust plane (#![forbid(unsafe_code)])
RUSTFLAGS="-F unsafe_code -D warnings" cargo test --release --manifest-path tests/safety_rust/Cargo.toml
RUSTFLAGS="-F unsafe_code -D warnings" cargo run --release --manifest-path tests/safety_rust/Cargo.toml -- --self-test

# Palomar Registry vs. TauCeti Platform Integrity comparison
python3 tests/palomar_audit.py --self-test --compare-platforms
```

## Continuous Integration ([`.github/workflows/continuous-testing.yml`](../.github/workflows/continuous-testing.yml))

Runs automatically on every push to `main`, every pull request (with `concurrency:` cancellation of superseded PR runs and per-job `timeout-minutes:` guards), weekly schedule, and manual dispatch across five parallel jobs:

1. **`content-integrity`**: Runs `python3 tests/content_integrity_audit.py` (`16/16` gates incl. `CI-11` `48`-seam mathematical parity, `CI-12` Universal Lexicon, `CI-13` workflow/release/DOI sync, `CI-14` multi-paper end-to-end formalization + `F7` correspondence + Palomar/TauCeti audit, `CI-15` Correspondence Principle engine, & `CI-16` Seven-Plane Forbid-Unsafe-Code & Threat SWE-Sweep), `python3 tests/lexicon_audit.py --self-test`, `python3 tests/build_hexagon_bundles.py --self-test`, `python3 tests/zenodo_paper_publisher.py --self-test`, `python3 tests/formalization_audit.py --self-test`, `python3 tests/palomar_audit.py --self-test --compare-platforms`, `python3 tests/correspondence_audit.py --self-test`, and `python3 tests/unsafe_audit.py --self-test`.
2. **`python-verifiers`**: Runs `ruff` correctness/security checks (`E9,F63,F7,F82,S`), zero-dependency from-scratch Python verifiers (`PC-II` `15`, `PC-III` `10`, `PC-IV` `7`, `PC-V` `8`, `PC-VI` `8`, `PC-VII` `9`, `Paper #14` `6`, `PC-VIII` `6`, `Deg8Closure` `8`, `Horizon Round 1` `4`, `wp030`–`wp035` `34`, and isolated Horizon Synthesis `piece{1,2,3}_sim.py` `18` = `133/133` gates), and asserts zero unexpected working-tree drift (`git diff --exit-code`).
3. **`rust-and-cpp-verifiers`**: Builds and tests all `21/21` zero-crate Rust crates under `RUSTFLAGS="-F unsafe_code -D warnings"` (`cargo test --release`, `131/131` tests + `HS-I`, `PC-II`..`PC-VIII`, `Paper #14`, `Deg8Closure`, `tests/lexicon_rust`, `tests/formalization_rust`, `tests/correspondence_rust`, & `tests/safety_rust` `cargo run --release`), dual-compiler (`g++` & `clang++` + `clang-tidy` + live `g++` `ASan+UBSan`) `ErgenticsCXX` (`cmake` + `ctest`, incl. `2,500`-trial `SplitMix64` fuzz/boundary harness) and all `10/10` freestanding zero-heap hardware-`FENV` C++20 oracles (`-O2 -std=c++20 -frounding-math -ffp-contract=off -Wall -Wextra -Werror -Wshadow -Wcast-qual -Wformat=2 -Wformat-security -Wnull-dereference -Wundef -fno-strict-aliasing -fstack-protector-strong -D_FORTIFY_SOURCE=2`) with strict `diff -u` parity, automated `nm -u` zero-heap verification, live `g++ -fsanitize=address,undefined -fno-sanitize-recover=all` (`hs1`/`corr`) + `-fsanitize=undefined` (`10/10` binaries) execution, Pure Swift 6.4 `SE-0458` `-strict-memory-safety -Werror StrictMemorySafety` verification when `swiftc` is present, and live multi-plane `SplitMix64` seam parity across all calibration JSONs, `CI-12`, `CI-14`, `CI-15`, & `CI-16`.
4. **`lean-formal-oracles`**: Installs `elan` + `leanprover/lean4:v4.36.0` (cached), builds and executes all `17/17` zero-Mathlib Lean 4 `module`-system projects (`358/358` kernel-checked theorems, incl. `tests/correspondence_lean/` `20/20`), and asserts `0` `sorryAx` and `0` `Lean.ofReduceBool` across live `#print axioms` output.
5. **`mathlib-formalization`**: Installs `bubblewrap` (enabling unprivileged userns on Ubuntu 24.04), fetches the prebuilt Mathlib4 `v4.36.0` `.olean` cache (`lake exe cache get`), builds all `3` pure-`.olean` Mathlib4 workspaces — [`formalization/`](../formalization/) (`127` theorems, `81/81` Palomar), [`papers/triadic_wreath_nauru/formalization/`](../papers/triadic_wreath_nauru/formalization/) (`73` theorems, `48/48` Palomar), and [`papers/horizon_synthesis/piece1_propulsion_hardware/formalization/`](../papers/horizon_synthesis/piece1_propulsion_hardware/formalization/) (`25` theorems, `25/25` Palomar: `3/6` complete, `3/6` partial) under `-DwarningAsError=true -DautoImplicit=false` — executes dual-language live kernel introspection (`python3 tests/formalization_audit.py --self-test --live-lean` AND zero-crate Pure Rust `cargo run --release --manifest-path tests/formalization_rust/Cargo.toml -- --self-test --live-lean`) via `Lean.collectAxioms`, and runs sandboxed 3-kernel **`lake comparator`** (`python3 tests/palomar_audit.py --self-test --run-comparator` replaying `Solution` against `Challenge` through **Lean 4.36.0 + `nanoda_bin` + `con-ron`** across all `3` workspaces).
