# Architecture

System layout, Code-vs-Data model boundaries, and six-language toolchain organization for **Morpheus**. See [`MORPHEUS.md`](MORPHEUS.md) for the live Foundation Integrity & 6-stage Paper Intake/Reconciliation Playbook and [`GEMINI.md`](GEMINI.md) for the `[G4N]` agent execution contract.

## 1. Four-Plane Separation

Morpheus separates research artifacts into four non-overlapping planes so **Code** and **Data** are never conflated and archived baselines remain auditable:

| Plane | Directories | License | Role |
| :--- | :--- | :--- | :--- |
| **Manuscript** | `paper/`, `prime_cadences_paper.md`, `figures/`, `arxiv/`, `papers/<slug>/{paper,arxiv}/`, `papers/<slug>/*.md` | CC BY 4.0 | Canonical AMS `LaTeX`/PDFs (`14` papers), GFM mirrors, Typst companions, auto-sizing `%PDF-1.4` vector TikZ figures, neutral `0/0` arXiv bundles |
| **Archived Baseline** | `code/`, `audits/`, `cleanroom/`, `papers/*/cleanroom/` | MIT / CC BY 4.0 | Frozen upstream & clean-room baselines (`13/13` cryptographic SHA-256 locks enforced by `CI-10`, preserved unmodified per Rule 5) |
| **Code Model** *(maintained `[X]` work)* | `ergentics/`, `swiftpp/`, `lean/`, `rust/`, `lattice/`, `morpheus/`, `formalization/`, `tests/`, `papers/<slug>/{code,cpp,lean,rust,swift,java,formalization}/`, `reconciliation/*/code/` | MIT / Apache-2.0 | Deep, self-contained executable logic, formal proofs, Apache-2.0 Proof OS & `.mph` prover, freestanding hardware-`FENV` C++20 kernels, and `9/9` Sovereign Bots — **zero stray data blobs** (enforced by `CI-9`) |
| **Data Model** *(maintained `[X]` work)* | `data/`, `papers/<slug>/data/` | CC BY 4.0 | Immutable, schema-typed, SHA-256-checksummed calibration, safety, lexicon, correspondence, & Zenodo JSONs (`27` repo-root-relative `MANIFEST.sha256` files, enforced by `CI-1` & `CI-11`) |

## 2. Boundary Flows (`Code ↔ Data`, `D ↔ R ↔ P`, & Live CI)

```mermaid
flowchart LR
    subgraph CodeModel["Code Model (MIT / Apache-2.0)"]
        RUST["Zero-Crate Rust Ed. 2024\n28 Crates · lattice/ · morpheus/"]
        CPP["Freestanding C++20 & Swift++\n33 C++20 (g++ & clang++ ASan+UBSan)\n16 Pure Swift 6.4 · 3 Pure Java 21"]
        LEAN["Lean 4.36.0 & Mathlib4 v4.36.0\n25 Projects / 138 .lean / 5 Palomar Pkgs"]
        PY["Pure Python 3.12 (-W error)\n16-Gate Audit & Differential Oracles"]
    end

    subgraph Boundary["Guarded Seam (R-Type + Keyed PRNG + 9 Bots)"]
        RGUARD["R-Type Global Invariants\n(PD/Cholesky, PSD, NaN/Inf, Fault Injection)"]
        KPRNG["Keyed SplitMix64 + FNV-1a64\n(Bit-Exact 6-Language Replay)"]
        AUDIT["16-Gate CI & 9-Bot Fleet\n(content_integrity_audit.py · 126/126 Traps)"]
    end

    subgraph DataModel["Data Model (CC BY 4.0)"]
        DATA["27 MANIFEST.sha256 Files\n(data/ & papers/<slug>/data/)"]
        CAL["Immutable Calibration, Policy & DOI JSONs"]
    end

    RUST <-->|"Bit-Exact SplitMix64 Digest"| CPP
    RUST <-->|"Bit-Exact SplitMix64 Digest"| PY
    LEAN -->|"Exact D-Type Kernel Ground Truth"| RUST
    KPRNG -->|"Order-Invariant Streams"| CodeModel
    CodeModel -->|"Validated Emission + SHA-256"| DATA
    CodeModel -->|"Calibration & RCT Records"| CAL
    DATA -->|"CI-1 + CI-11 Seam Gate"| AUDIT
    CAL -->|"Schema + Parity Gate"| RGUARD
    RGUARD -->|"Guarded Input Only"| CodeModel
```

### Mandatory Seam Rules

1. **No circular audits:** Code modules recompute from axioms or first principles; they never assert on cached JSON outputs as proof of execution (`--check-only` recomputes from scratch and compares against the manifest-locked artifact).
2. **Guarded ingestion (`Data → R → Code`):** Any data read by executable code must pass `R-Type` schema, finiteness (`NaN`/`±Inf`), and global structural invariants (e.g. $\lambda_{\min} > 0$, Cholesky, Laplacian nullity-1, Bochner positivity) before reaching deterministic kernels.
3. **Keyed replay (`D ↔ P`):** Probabilistic tests, RCT splits, and randomized sweeps receive explicit local keyed `SplitMix64` PRNG streams; global RNG state is forbidden in new code.
4. **Clean build boundaries:** Build outputs (`.lake/`, `target/`, `.build/`, `build/`, `__pycache__/`) are excluded by [`.gitignore`](.gitignore) and never committed.

## 3. Six-Language Role Allocation

| Layer | Directories | Primary Responsibilities |
| :--- | :--- | :--- |
| **Systems, Proof OS, & `.mph` Prover (Rust Ed. 2024)** | `rust/`, `lattice/`, `morpheus/`, `papers/<slug>/rust/`, `tests/*_rust/` | `28` zero-crate `#![forbid(unsafe_code)]` Rust packages: exact arithmetic/DNS/oracles, Apache-2.0 `L0`–`L4` Security Lattice + ELF64 auditor, `.mph` LCF prover, PR/Intake/Safety/Bot-Health engines |
| **Dual-Compiler C++20, Swift 6.4, & Java 21** | `swiftpp/`, `papers/<slug>/{cpp,swift,java}/`, `tests/*_{cpp,swift,java}/` | Freestanding zero-heap hardware-`FENV` C++20 oracles (`g++` = `clang++` = `ASan+UBSan`, `0` banned ELF64 symbols), `SE-0458` Pure Swift 6.4 + `swiftpp` 3-lane interop, and Pure Java 21 `StrictMath` + `BigInteger` oracles |
| **Formal Verification (Lean 4.36.0 & Mathlib4 `v4.36.0`)** | `lean/`, `formalization/`, `papers/<slug>/{lean,formalization}/`, `tests/*_lean/` | `25` Lean 4.36.0 projects (`138` `.lean` files, `0 sorryAx`, `0 Lean.ofReduceBool`): choice-free zero-Mathlib oracles, `5` Mathlib4 `v4.36.0` + 3-kernel Palomar packages, Pure Lean Palomar/TauCeti Bot (`26/26` traps), and dual-language live Gate `F8` MetaM purity |
| **Audit Harness & Differential Oracles (Python 3.12)** | `ergentics/`, `papers/<slug>/code/`, `tests/` | Zero-dependency `-W error` `16`-gate content-integrity harness ([`tests/content_integrity_audit.py`](tests/content_integrity_audit.py)), Hexagon/Zenodo bundlers, CVE watchdog, and optional differential verifiers |

## 4. Live Multi-Paper Repository Layout

```text
Morpheus/
├── README.md, MORPHEUS.md, GEMINI.md, AGENTS.md, METHODOLOGY.md, ARCHITECTURE.md, POLICY.md
├── CALIBRATIONS.md, ERGENTICS.md, LEXICON.md, NEGATIVES.md, CONTRIBUTING.md, CONTRIBUTIONS.md
├── PROVENANCE.md, SAFETY_LEDGER.md, FORMALIZATION_LEDGER.md, CORRESPONDENCE_LEDGER.md, CHANGELOG.md
├── LICENSE, LICENSE-MIT, LICENSE-APACHE, LICENSE-paper, LICENSES/, CITATION.cff, Makefile
├── .github/workflows/                                  # CI: continuous-testing, pr-gatekeeper, security, release-assets, zenodo, cve-watchdog
├── lattice/ & morpheus/                                # Apache-2.0 Proof OS (L0-L4) & .mph LCF Prover
├── tests/                                              # Code Model: 16-gate CI harness + 9 Sovereign Bots (126/126 traps)
├── paper/, figures/, arxiv/, prime_cadences_paper.md   # Paper #01 Manuscript Plane (CC BY 4.0)
├── code/, audits/, cleanroom/                          # Archived Baseline Plane (frozen per Rule 5)
├── ergentics/, swiftpp/, lean/, rust/, formalization/  # Paper #01 & Paper #15 Code/Formalization Models
├── data/                                               # Repo-level Data Model (CC BY 4.0, MANIFEST.sha256)
├── reconciliation/                                     # Audit dossiers, Round-1 packets & Retrospective
├── media/                                              # Educational videos, posters & MIT generators
└── papers/                                             # Multi-Paper Registry (14 Canonical Monographs + Cleanroom Intakes)
    ├── horizon_synthesis/                              # Pieces I (Hexagon v1), II (Next), & III
    ├── triadic_wreath_nauru/ ... complete_deg8_nauru_closure/  # Papers PC-II..PC-VIII & Paper #14
    ├── ramanujan_music_in_numbers/                     # Paper #16 (Hexagon v2, 5-plane + Mathlib4)
    └── navier_stokes_structure/                        # Paper #17 (Hexagon v2, 5-language + Mathlib4 Round-3)
```

## 5. Cloud & Local Toolchain Baseline

Verified toolchain configuration on Ubuntu 24.04 (`x86_64`):

- **Lean 4:** `4.36.0` (`lake 5.0.0`, Mathlib4 `v4.36.0`, managed by `elan`)
- **Rust:** `rustc 1.100.0`, `cargo 1.100.0` (Edition `2024`, zero external crates)
- **C++:** `g++ 13.3.0`, `clang++ 18.1.3` (`cmake`, `make`, `ninja`, `ASan+UBSan`)
- **Swift:** `6.4.3` (`swift`, `swiftc`, SwiftPM via `swiftly`, `SE-0458` `-strict-memory-safety`)
- **Java:** OpenJDK `21` (`javac --release 21 -Xlint:all -Werror`, Maven)
- **LaTeX:** TeX Live (`pdflatex`, `bibtex`, `lualatex`, `lmodern`, TikZ/PGF)
