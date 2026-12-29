# Morpheus Continuous Testing & Content-Integrity Suite (`tests/`)

Permanent, zero-dependency continuous testing and content-integrity verification harness for **Morpheus** (MIT License; new Apache-2.0 tools carry `Ergentics LLC` SPDX headers; obeys [`AGENTS.md`](../AGENTS.md), [`GEMINI.md`](../GEMINI.md), [`MORPHEUS.md`](../MORPHEUS.md), [`PRISMA-M.md`](../PRISMA-M.md), [`LEGION.md`](../LEGION.md), and [`SKILLS.md`](../SKILLS.md)).

## Quick QoL Commands (`Makefile`)

Run locally from the repository root:

```bash
make preflight                    # SKILLS.md §5 preflight + audit-env + zfc-fuzz + bib-check + doc-check
make zfc-fuzz                     # Dedicated Fast ZFC Red/Blue pure-math dual fuzzer (ZF01-ZF16)
make audit-env                    # Cloud/remote env hygiene & dynamic-loader ban check
make bib-check                    # Offline BibTeX structural/DOI/eprint/duplicate sweep (19/19)
make bib-check BIB=path/to.bib    # Check a single references.bib before submission
make doc-check                    # Governance inline-path & live headline-count drift check
make hexagon-packet SLUG=piece2   # Print MathJax-ready Hexagon submission card
make hexagon-diagnose SLUG=meta   # Multi-engine (pdflatex+bibtex & lualatex) bundle check
python3 -W error tests/content_integrity_audit.py
```

## Automated 4-Lane Gates (`content_integrity_audit.py` + `tests/integrity_lanes/`)

[`content_integrity_audit.py`](content_integrity_audit.py) is a fault-isolated 4-lane orchestrator (`--lane provenance|publication|formal|math_seams`, `--list-lanes`, `--self-test`) dispatching `16` gates across `4` independent component modules under [`tests/integrity_lanes/`](integrity_lanes/) (`common.py`, `lane_provenance.py`, `lane_publication.py`, `lane_formal.py`, `lane_math_seams.py`, and first-principles [`math_coherence.py`](integrity_lanes/math_coherence.py)) with per-gate exception isolation and parallel CI execution (`fail-fast: false`).

| Gate | Lane | Scope |
| :--- | :---: | :--- |
| **CI-1** | `provenance` | All `34/34` Data Model `MANIFEST.sha256` files verified from repo root (`36` JSON entries, uniform repo-root-relative paths) |
| **CI-2** | `provenance` | Every `Current SHA-256` inventory row in [`PROVENANCE.md`](../PROVENANCE.md) verified against disk (non-greedy pipe-safe parsing, `0` all-zero placeholders, `0` stale hashes; `NEG-E51`) |
| **CI-3** | `publication` | All `19/19` canonical arXiv tarballs (`166` members) checked for neutral `0/0` ownership headers, byte-for-byte parity vs. `paper/`, mandatory precompiled `.bbl` whenever `\bibliography{...}` is used, `0` TeX/BibTeX/`.bbl` execution/obfuscation/macro-bomb risks, and `0` stripped figure `\caption` |
| **CI-4** | `publication` | All tracked `.png` (`7`) and `.pdf` (`128`) assets scanned for PNG CRC-32/IHDR/anti-bomb/`>= 300 DPI` `pHYs` hygiene (non-expanding frozen baseline exemptions), zero text/EXIF metadata chunks, and zero local filesystem path leaks (`1+5` adversarial controls) |
| **CI-5** | `publication` | All `19/19` canonical AMS/APA `LaTeX`/BibTeX papers checked for `0` duplicate/unresolved `\ref`/`\eqref`, `0` undefined `\cite`, `0` unused `.bib` entries (`0` waivers remaining), `0` AI assistants in `\author`/`pdfauthor`, mandatory `\subjclass[2020]` & `\keywords`, live `%PDF-1.4` float-into-References stream scan (`10` zero-`/ObjStm` PDFs, `0` intrusions, `1+2` controls), plus [`POLICY.md`](../POLICY.md) §5.7 **Title & Abstract Editorial Standard** (`11` enforced new/graduated papers, `8` strictly non-expanding legacy waivers, `1+10` self-test controls) |
| **CI-6** | `publication` | Every relative Markdown link across all tracked `.md` files verified to resolve on disk (`0` broken links) |
| **CI-7** | `formal` | All `39/39` Lean 4.36.0 projects (`258` `.lean` files, `12` Palomar Challenge surfaces, `0` forbidden tokens) |
| **CI-8** | `math_seams` | Governance ledger consistency (`NEGATIVES.md` `169` unique `NEG-*` IDs, `CHANGELOG.md` strictly descending SemVer, umbrella `CITATION.cff` required fields & repository DOI) |
| **CI-9** | `provenance` | Code-vs-Data Model separation (Rule 2: maintained Code Model files checked; zero stray `.json`/`.csv`/`.pkl`/`.npy` blobs outside `lake-manifest.json` & `comparator.json`) |
| **CI-10** | `provenance` | Declarative three-tier baseline registry [`data/baselines/baseline_registry.json`](../data/baselines/baseline_registry.json) & cryptographic SHA-256 immutability locks (`13/13` anchors: `10` Tier-0 immutable, `3` Tier-1 living edition locks, `8/8` Tier-2 non-expanding waivers, Rule 5) |
| **CI-11** | `math_seams` | Cross-paper mathematical seam parity (`60` seams) + first-principles **Math Pillar, Abstract-Claims, TeX-Security, Anti-Tautology, & Dimensional Coherence** ([`integrity_lanes/math_coherence.py`](integrity_lanes/math_coherence.py): `M1`–`M12` + `1+32` adversarial controls verifying Bryuno $2^{-k}$ parity & anchored Cassini `(-1)^{k+1}` sign, forced $S^3$ threshold $M_0$, $\operatorname{rank}(\mathbf{R}_6)\le 5$ / $\cos_F$ vs. $R_V^{\mathrm{std}}$, exact Stokes $4\pi e^{-4}$, Pillar V $\Psi(s,t)>0$, Paper `#19` Edition 9 `C_4`/`C_5`/`C_6`/telescoping/`K_3`/Master-$g$ (`2,184`/`736`)/4-vtx no-$C_4$ & 5-vtx no-$C_5$/Li–Ning/$C_5$-cut recomputation & `.tex` regression guard, Paper `#20` Citardauq smoothness, unrestricted fold disk, Clopper–Pearson/MCC, `.tex` regression, & static verifier anti-tautology guard, Paper `#21` Edition 3 $M_*$ 4-link separation, $K_4$ 3-lift quartic, cubic $n\ge 14$ cascade, Moore-shell Rayleigh, repaired Ward $\eta\asymp n^{-2/3}$, `ERR-SGI-04`–`07` (`0, 2I_2`, `G_8^tri`, `6`-dec `6,065` vs `15`-dec `2,423`), `.tex` regression, & quintuple verifier anti-tautology guard `M10`, `PRISMA-Math v1.6` `RG-6` dimensional/Derrick/anomaly/normalization guard `M11`, Paper `#22` Symanzik/$2I$/KS $-21/64$ & affine concavity/$\mathrm{SU}(4)$ quartic/`LTW04` $\eta_{6,3}=0.430$/`.tex` & verifier anti-tautology guard `M12`, universal Abstract-vs-Body claims consistency, and TeX/BibTeX execution hygiene) across all `19/19` canonical papers and repo-wide Lean 4 `#print axioms` coverage |
| **CI-12** | `publication` | Morpheus Standardized Universal Lexicon & Readability Gate ([`lexicon_audit.py`](lexicon_audit.py), `6/6` gates cross-checked bit-for-bit in zero-crate Rust [`lexicon_rust/`](lexicon_rust/)): `60` ISO 704 concepts, `120` deprecated-alias traps, `JWR 40.0% -> 8.6% -> 0.0%`, `FK = 6.88`, `xor=0x9f615b24f0dfd1d2`, `fnv=0x0345e6803850197e` |
| **CI-13** | `math_seams` | GitHub Actions workflow & release-asset synchronization (`8` workflows, `35` 40-hex SHA-pinned actions, `19/19` PDF+arXiv+Hexagon triplets = `58` release assets incl. `SHA256SUMS.txt`, `39` Lean projects & `39` Rust crates synchronized) |
| **CI-14** | `formal` | Multi-Paper End-to-End Formalization Ledger, `NEG-W29`, Gate `F7`, Gate `F8` live `Lean.Meta` anti-vacuity & transitive cone purity, and Palomar/TauCeti gate ([`formalization_audit.py`](formalization_audit.py), [`palomar_audit.py`](palomar_audit.py), [`formalization_rust/`](formalization_rust/)): `258/258` `module` headers, `12/12` Mathlib4 Palomar packages (`formalization/`, `HS-I`, `HS-II`, `HS-III`, `Paper #18`, `Paper #17`, `Paper #16`, `Paper #08`, `Paper #19`, `Paper #20`, `Paper #21`, `Paper #22`), `96/96` live `MetaM` traps + `3/3` choice-free Horizon Pure Lean `collectAxioms` suites, `106/106` unregistered `<= 1,250L`, `16/16` adversarial Palomar/TauCeti traps incl. `P16` `-trust` proof-prose quarantine + `--palomar-packet` |
| **CI-15** | `math_seams` | End-to-End Multi-Language Correspondence Principle Engine ([`correspondence_audit.py`](correspondence_audit.py), [`correspondence_rust/`](correspondence_rust/), [`correspondence_cpp/`](correspondence_cpp/), [`correspondence_swift/`](correspondence_swift/), [`correspondence_java/`](correspondence_java/), [`correspondence_lean/`](correspondence_lean/)): `8/8` kernels `K1`–`K8`, `402` witnesses, `19/19` `CALIBRATIONS.md` entries, `20/20` Lean theorems, `7/7` negative traps (incl. `NEG-E31(2)` raw-input IEEE-754 quantization), `xor=0x07dbeeae37a54b3e`, `fnv=0x19eac4650afa0d2c` |
| **CI-16** | `formal` | Seven-Plane Semantic Capability Forbid-Unsafe-Code, Python-Shaped AI Sabotage Defense, Deprecation-as-CVE, Dynamic-Loading Ban (`v2.1.0`), Active Model Allowlist (`Gemini*` / `Morpheus*`), 4-Plane Security Lattice, `LEGION` `24/24` clean-room matrix & Threat Sweep ([`unsafe_audit.py`](unsafe_audit.py), [`safety_rust/`](safety_rust/), [`safety_lean/`](safety_lean/) `24/24` theorems, [`safety_cpp/`](safety_cpp/), [`lattice/`](../lattice/), [`morpheus/`](../morpheus/)): `39` Rust crates (`137` `.rs`), `39` Lean (`258` `.lean`), `55` maintained Python (`-W error`, `0` sabotage hits), `43` C++20 (`35` zero-ptr + `8` quarantined), `18` pure Swift + `4` ABI, `7` Java 21, `6` Shell/Makefile (`24` workflow blocks, `0` `.sh`), `20/20` traps (incl. matched Rust+Python TeX/BibTeX execution-primitive & Python-sabotage sweeps `T18`–`T20`, `0` blind code skips, `0` `concat!` obfuscation, `12/12` auto-verified `formalization.yaml` manifests), byte-exact [`SAFETY_LEDGER.md`](../SAFETY_LEDGER.md) parity |

## Offline BibTeX & Doc-Drift Auditors (`bib_audit.py`, `doc_drift_audit.py`)

- **[`bib_audit.py`](bib_audit.py)** (Apache-2.0, zero external deps): Brace-aware BibTeX structural, identifier, canonical-source, and duplicate-entry validator (`1` clean + `13` negative controls: duplicate keys, URL-prefixed/malformed/duplicate DOIs, malformed arXiv `eprint`, `year < eprint` inversion, duplicate normalized titles, missing required venue fields, placeholders, unbalanced braces, legacy key aliases, and missing/mismatched canonical DOIs against [`data/citations/canonical_primary_sources.json`](../data/citations/canonical_primary_sources.json)). Holds strictly non-expanding read-only waivers for immutable/published baseline entries (Rules 5 & 11). Does **not** replace primary-source author/page/venue verification (`NEG-E31(5)`).
- **[`doc_drift_audit.py`](doc_drift_audit.py)** (Apache-2.0, zero external deps): Complements `CI-6` by checking inline backtick repo paths across `AGENTS.md`, `GEMINI.md`, `MORPHEUS.md`, `LEGION.md`, `PRISMA-M.md`, `SKILLS.md`, and `tests/README.md`, live headline & per-language file counts across `LEGION.md`, `MORPHEUS.md`, `SKILLS.md`, and `tests/README.md` against `git ls-files`, `CANONICAL_PAPERS`, `data/zenodo/paper_dois.json`, and `NEGATIVES.md`, plus `data/citations/canonical_primary_sources.json` integrity and lexical consistency across governance docs and `README.md` (unversioned `PALOMAR-*` display IDs, deprecated `ammkrn/nanoda` URLs, and non-canonical `PRISMA-Math` / tool spellings; `1` clean + `13` negative controls).

## Hexagon Preprint Bundle Builder ([`build_hexagon_bundles.py`](build_hexagon_bundles.py))

Zero-dependency deterministic builder, validator, and multi-engine diagnostic engine encoding the arXiv vs. Hexagon packaging contract ([`NEG-E12`](../NEGATIVES.md), [`NEG-E50`](../NEGATIVES.md), [`NEG-E57`](../NEGATIVES.md)):

- **arXiv (`*-arxiv.tar.gz`):** Retains prebuilt `<main>.bbl` (required by arXiv AutoTeX `pdflatex -no-shell-escape`), zero TeX/BibTeX execution/obfuscation/macro-bomb risks (`CI-3`).
- **Hexagon (`*-hexagon.zip`):** Built deterministically (`ZipInfo.extra = b""`, fixed Unix timestamps, zero `.bbl`, `.svg`, `.lean`, dangerous TeX/BibTeX primitives, stripped `\caption`, active PDF objects, local paths, or files outside `anc/`, `29/29` negative controls). Enforces zero-waiver `%PDF-1.4` formatting on `HS-I`, `HS-II`, `HS-III`, Paper #16, Paper #17, Paper #18, Paper #19, Paper #20, Paper #21, Paper #22, and all new/updated papers (`8` strictly non-expanding zero-`/ObjStm` legacy waivers under `papers/`). Validates official `math.*` Primary Subject (`32` codes), `1..=8` distinct Cross-List Subjects, 5-char MSC 2020 codes, `<= 10` tags, resolved `[CROSS-LINKS]`, Section `04` 4-host allowlist (`Mathlib`, `Palomar`, `Prove2.me`, `Tau Ceti`, requiring immutable 40-hex `TauCeti/commit/<40-hex>` URLs per `NEG-E57`; `NEG-E30`), and live `[PRE-SUBMIT CHECKLIST]` inside copy-pasteable `Hex 1.0` submission cards.
- Automatically built, verified, checksummed (`SHA256SUMS.txt`), and attached (`58` total assets = `3 * 19 + 1`) by [`.github/workflows/release-assets.yml`](../.github/workflows/release-assets.yml).

```bash
python3 -W error tests/build_hexagon_bundles.py --self-test --compile-check
python3 -W error tests/build_hexagon_bundles.py --diagnose piece2
python3 -W error tests/build_hexagon_bundles.py --hexagon-packet meta
```

## Per-Paper Zenodo Preprint DOI Publisher ([`zenodo_paper_publisher.py`](zenodo_paper_publisher.py))

Reads [`data/zenodo/paper_dois.json`](../data/zenodo/paper_dois.json) (`19/19` canonical papers, SHA-256 manifested; `14/19` papers with Hexagon IDs, `19/19` `math.*` primary/cross-list subjects & cross-links, plus `8` consolidated public `upstream_scholarly_registries`) and stages strictly 3 files per paper (PDF + arXiv `.tar.gz` + Hexagon `.zip`) with DataCite cleaning, PDF cleanliness inspection, and MD5 round-trip checks via [`.github/workflows/zenodo-paper-dois.yml`](../.github/workflows/zenodo-paper-dois.yml).

```bash
python3 -W error tests/zenodo_paper_publisher.py --self-test
python3 -W error tests/zenodo_paper_publisher.py --paper piece2-smallbody-crtbp --env sandbox --mode dry-run
```

## End-to-End Formalization & Palomar Auditors ([`formalization_audit.py`](formalization_audit.py), [`palomar_audit.py`](palomar_audit.py), [`formalization_rust/`](formalization_rust/), [`palomar_bot_lean/`](palomar_bot_lean/))

Dual-plane Python + zero-crate Pure Rust auditors plus Pure Lean 4.36.0 `morpheus-palomar-bot` (`30/30` kernel-proved traps `L01`–`L30`) checking `12/12` Mathlib4 `v4.36.0` companion packages (`formalization/`, `HS-I`, `HS-II`, `HS-III`, `Paper #18`, `Paper #08`, `Paper #16`, `Paper #17`, `Paper #19`, `Paper #20`, `Paper #21`, `Paper #22`), `PRISMA-Math v1.6` §10 / `PalomarPolicy` readiness (`16/16` traps + `--palomar-packet` + `--plan-ci-matrix`), Gate `F8` live `Lean.Meta` anti-vacuity & transitive cone purity (`96/96` live `MetaM` traps, shardable via `--package <pkg>` or `--core-only`), and `bwrap --clearenv --unshare-net` 3-kernel `lake comparator` (`Lean 4.36.0 + nanoda_bin + con-ron`).

```bash
python3 -W error tests/formalization_audit.py --self-test --live-lean --core-only
python3 -W error tests/formalization_audit.py --self-test --live-lean --package <pkg>
python3 -W error tests/palomar_audit.py --self-test --compare-platforms --run-comparator --package <pkg>
python3 -W error tests/palomar_audit.py --palomar-packet papers/cycle_domination_nikoghosyan/formalization
./tests/formalization_rust/target/release/morpheus-formalization-audit --self-test --live-lean --core-only
./tests/palomar_bot_lean/.lake/build/bin/morpheus-palomar-bot --package <pkg>
```

## Sovereign 17-Bot Fleet & Multi-Language Verification Suites

| Surface | Engine(s) | Verification Command |
| :--- | :--- | :--- |
| Fleet Health (`297/297` traps, `H01`–`H09`, `RC1`–`RC15`, `morpheus.verdict.v1`) | [`bot_health_rust/`](bot_health_rust/) + all 17 engines across 6 languages (`--json`; `-DMORPHEUS_VERDICT_JSON=1` on zero-ptr C++20) | `./tests/bot_health_rust/target/release/morpheus-bot-health` |
| Dimensional Analysis & Normalization Verifier (`D01`–`D16` `RG-6`, `MCC = 1.000`, `SE-0458` Pure Swift `6.4`) | [`dimension_bot_swift/dimension_verifier_bot.swift`](dimension_bot_swift/dimension_verifier_bot.swift) (`16/16` paired traps, `xor=0xb45613a4c8b063dc`, `PRISMA-Math v1.6` §12.5) | `swiftc -O -warnings-as-errors -strict-memory-safety -Werror StrictMemorySafety tests/dimension_bot_swift/dimension_verifier_bot.swift -o /tmp/dim && /tmp/dim --self-test --audit-repo` |
| Fast ZFC Red/Blue Pure-Math Dual-Fuzz (`ZF01`–`ZF16`, `0`-bit Rust ↔ C++20 parity) | [`zfc_redblue_fuzz_rust/`](zfc_redblue_fuzz_rust/), [`zfc_redblue_fuzz_cpp/`](zfc_redblue_fuzz_cpp/) (`16/16` traps, `xor=0xe5ad49f430265e16`, `fnv=0x2ce78a5b3dfd2f8a`) | `./tests/zfc_redblue_fuzz_rust/target/release/morpheus-zfc-redblue-fuzz --self-test --fuzz 256` |
| Megatheorem-Obstruction Verifier (`MT01`–`MT18`: Papers `#19`/`#20`/`#21` real-vs-fake proofs & obstructions) | [`megatheorem_bot_rust/`](megatheorem_bot_rust/) (`18/18` traps, `xor=0x4e08e008b817290d`, `3/3` live paper locks) | `./tests/megatheorem_bot_rust/target/release/morpheus-megatheorem-bot --self-test --audit-all` |
| Celestial-Spectral-JWST Domain & Physics-vs-Neural A/B (`22` Rust + `12` C++20, `0`-bit parity) | [`celestial_spectral_rust/`](celestial_spectral_rust/), [`celestial_spectral_cpp/`](celestial_spectral_cpp/) | `./tests/celestial_spectral_rust/target/release/morpheus-celestial-spectral --ab-neural --audit-horizon` |
| Spectral-Wave-Luminosity Physics (`18` Rust + `12` C++20, zero neural weights, `0`-bit parity) | [`spectral_wave_lum_rust/`](spectral_wave_lum_rust/), [`spectral_wave_lum_cpp/`](spectral_wave_lum_cpp/) | `./tests/spectral_wave_lum_rust/target/release/morpheus-spectral-wave-lum --audit-hs1` |
| Safety & `LEGION` Clean-Room Matrix (`20/20` + `24/24` vs `0/24`) | [`safety_rust/`](safety_rust/), [`safety_lean/`](safety_lean/) (`24/24` theorems), [`safety_cpp/`](safety_cpp/), [`unsafe_audit.py`](unsafe_audit.py) | `./tests/safety_rust/target/release/morpheus-safety-rust --legion-matrix` |
| Intake / PR Gatekeeper, Editorial (`I43`), `PRISMA-Math v1.6` (`I44`–`I48`, `B27`), ZFC Egress & Honest Audit-Depth Ledgers (`I01`–`I48`, `B01`–`B27`, `E0`–`E7`, [`ZFC_EGRESS_LEDGER.md`](../ZFC_EGRESS_LEDGER.md), [`AUDIT_DEPTH_LEDGER.md`](../AUDIT_DEPTH_LEDGER.md)) | [`intake_bot_rust/`](intake_bot_rust/), [`pr_bot_rust/`](pr_bot_rust/) | `./tests/intake_bot_rust/target/release/morpheus-intake-bot --self-test --audit-all` (`--write-egress-ledger` / `--write-depth-ledger` to refresh) |
| Correspondence (`CI-15`: `K1`–`K8`, `402` witnesses) | [`correspondence_rust/`](correspondence_rust/), [`correspondence_cpp/`](correspondence_cpp/), [`correspondence_swift/`](correspondence_swift/), [`correspondence_java/`](correspondence_java/), [`correspondence_lean/`](correspondence_lean/), [`correspondence_audit.py`](correspondence_audit.py) | `python3 -W error tests/correspondence_audit.py --self-test` |
| Lexicon (`CI-12`) & Soundness C++20 / Swift / Java | [`lexicon_rust/`](lexicon_rust/), [`integrity_cpp/`](integrity_cpp/), [`release_bot_cpp/`](release_bot_cpp/), [`proof_soundness_cpp/`](proof_soundness_cpp/), [`core_thesis_bot_swift/`](core_thesis_bot_swift/), [`dimension_bot_swift/`](dimension_bot_swift/), [`ramanujan_bot_java/`](ramanujan_bot_java/) | `python3 -W error tests/lexicon_audit.py --self-test` |
| Proof OS & `.mph` Language (`14/14` + `42/42` traps incl. `L4_Sealed` `author`, `--audit-env`, `--zfc-red-blue-fuzz`) | [`lattice/`](../lattice/), [`morpheus/`](../morpheus/) | `make lattice && make morpheus` |

## Continuous Integration ([`.github/workflows/continuous-testing.yml`](../.github/workflows/continuous-testing.yml), [`.github/workflows/mathlib-formalization.yml`](../.github/workflows/mathlib-formalization.yml) & [`.github/workflows/pr-gatekeeper.yml`](../.github/workflows/pr-gatekeeper.yml))

- **`continuous-testing.yml`:** Runs automatically on every push to `main`, every pull request, weekly schedule, and manual dispatch across parallel jobs (`content-integrity-lanes` 4-lane fault-isolated matrix [`provenance`, `publication`, `formal`, `math_seams`], `content-integrity` incl. `bib_audit.py`, `doc_drift_audit.py`, and `math_coherence.py`, `python-verifiers`, `rust-and-cpp-verifiers`, `lean-formal-oracles` incl. dual-language `--live-lean --core-only`, and **Morpheus PR Gatekeeper** `Track:`/`Model:`/`Scope-Guard:`/`Q1`–`Q5`).
- **`mathlib-formalization.yml`:** Path-filtered dedicated workflow triggering on `pull_request` / `push: main` only when Mathlib4 packages, `statement_ledger.json`, or formalization auditors change (plus unconditional weekly `schedule` and `workflow_dispatch`). Its `plan` job runs `palomar_audit.py --plan-ci-matrix` (expanding fail-safe to all `12/12` packages on shared verifier/manifest changes, or scoping strictly to changed package(s)), and each warm `mathlib-formalization` shard runs `lake build`, 3-kernel `lake comparator`, and **inline dual-language Gate `F8`** (`--live-lean --package`) with zero serial downstream tail runner.
