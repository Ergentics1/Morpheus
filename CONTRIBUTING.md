# Contributing to Morpheus

Contributions to **Morpheus** — mathematical proofs, multi-language verifiers, first-party `.mph` modules, Lean 4 / Mathlib4 formalizations, and security/CI infrastructure — are welcome under the standards below.

## 1. Licensing & Scope Boundaries

- **Code Model:** Dual-licensed **`MIT OR Apache-2.0`** ([`LICENSE`](LICENSE), [`LICENSE-MIT`](LICENSE-MIT), [`LICENSE-APACHE`](LICENSE-APACHE)). The Apache-2.0 Proof OS ([`lattice/`](lattice/)) and first-party Morpheus Proof Language ([`morpheus/`](morpheus/)) are licensed **`Apache-2.0`**.
- **Data Model & Documentation:** Licensed **`CC BY 4.0`** ([`LICENSE-paper`](LICENSE-paper)). Keep Code and Data strictly separated (`CI-9`, [`METHODOLOGY.md`](METHODOLOGY.md)).
- **Frozen Baselines (`13/13`):** Never modify archived baseline papers, upstream `code/` artifacts, registered Palomar snapshots, or the verbatim root MIT [`LICENSE`](LICENSE) unless explicitly requested by the maintainer (`CI-10`, [`AGENTS.md`](AGENTS.md) Rule 5).
- **Active Model Allowlist (`AGENTS.md` Rule 12):** Active AI agents, automated workers, and formalization backends operating on this repository must be **Gemini** (`Gemini*`) or **first-party Morpheus** (`Morpheus*`) models only. External third-party agent CLIs/SDKs are mechanically rejected by `CI-16` (`S11_MODEL_ALLOWLIST`), [`lattice/`](lattice/), [`morpheus/`](morpheus/), and [`tests/pr_bot_rust/`](tests/pr_bot_rust/).

## 2. File Header & Language Floors

Every newly added or modified source file must satisfy the zero-unsafe, zero-warning, and header floors:

| Language | Required Header / Floor |
| :--- | :--- |
| **Lean 4.36.0 (`.lean`)** | Standard Mathlib4/TauCeti header (`Copyright` + Apache-2.0/MIT + `module` + `public import` + `/-! # Title -/`), `-DwarningAsError=true -DautoImplicit=false`, `<= 1,250` lines for new files, `0 sorry` (outside Palomar `Challenge.lean`), `0 unsafe`/`partial`/`native_decide`/`axiom`/`Lean.ofReduceBool`, no `.1`/`.2` numeric projections. |
| **Rust Edition 2024 (`.rs`)** | Zero external crates, `[lints.rust]` `forbid` keys in `Cargo.toml`, `#![forbid(unsafe_code, deprecated, non_ascii_idents)]` on every crate root (`lib.rs`/`main.rs`), clean under `RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings"`. |
| **Morpheus Language (`.mph`)** | Pure ASCII, explicit `module`, allowlisted `model "Gemini ..."` or `model "Morpheus-..."`, `level L3_Kernel` (or higher), zero floating-point literals, zero `sorry`/`unsafe`. |
| **Python 3.12+ (`.py`)** | Zero third-party dependencies, clean under `python3 -W error` and `ruff check --select E9,F63,F7,F82,S`, no forbidden imports/network/env reads outside audited allowlists. |
| **C++20 (`.cpp`/`.hpp`)** | Dual-compiler clean (`g++` & `clang++` `-Wall -Wextra -Werror -Werror=deprecated`), `ASan+UBSan`, `PIE+NX+Full-RELRO`, zero raw pointers outside quarantined `c_abi_shim.hpp`. |

## 3. Pull Request Format & Automated Gatekeeper Bot

Keep PR descriptions **tight, clean, and bulleted** ([`AGENTS.md`](AGENTS.md) Rule 1). Every PR must fill out [`.github/pull_request_template.md`](.github/pull_request_template.md), which is checked automatically by **Morpheus PR Gatekeeper** ([`tests/pr_bot_rust/`](tests/pr_bot_rust/), [`.github/workflows/pr-gatekeeper.yml`](.github/workflows/pr-gatekeeper.yml)):

1. **Header Metadata (top of PR body):**
   - `Track:` one of `morpheus`, `lattice`, `formalization`, `paper`, `tests`, `docs`, `infra` (auto-labels `track/<name>`).
   - `Model:` `human`, `Gemini ...`, or `Morpheus-...` (enforced against `S11_MODEL_ALLOWLIST`).
   - `Scope-Guard:` `no-frozen-baselines-edited` (or `explicit-maintainer-override` if approved).
2. **Quality Pass (`Q1`–`Q5`):** Every line must begin with `checked`, `changed`, `declined`, or `n/a` followed by `—` and a brief note (placeholders like `…` or contradictory `n/a` when code changed are rejected):
   - `Q1 Duplicates & reuse` — checked existing Morpheus/Mathlib modules before adding new code.
   - `Q2 Hypotheses & scope` — statements are non-vacuous with minimal hypotheses and clear scope boundaries.
   - `Q3 Zero-unsafe & warnings` — zero `unsafe`, zero deprecations, zero warnings across all touched planes.
   - `Q4 Correspondence & determinism` — deterministic replay (`SplitMix64`/SHA-256) and Code/Data separation preserved.
   - `Q5 Proof / file modularity` — new `.lean` files `<= 1,250L`, concise proofs, no dead stubs or superseded scaffolding.

## 4. Local Pre-PR Verification

Run these before pushing (all must pass with exit code `0`):

```bash
# 1. PR Gatekeeper Bot (Rust Ed. 2024) self-test + local diff/header preflight against main
cargo run --release --manifest-path tests/pr_bot_rust/Cargo.toml -- --self-test
cargo run --release --manifest-path tests/pr_bot_rust/Cargo.toml -- --check-diff --base main

# 2. Full 16-gate content-integrity & 7-plane safety audit
python3 -W error tests/content_integrity_audit.py
python3 -W error tests/unsafe_audit.py --self-test

# 3. Morpheus Proof Language & Apache-2.0 Proof OS (when touching morpheus/ or lattice/)
RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" \
  cargo test --release --manifest-path morpheus/Cargo.toml
RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" \
  cargo test --release --manifest-path lattice/Cargo.toml
```

Whenever you update `PROVENANCE.md`-tracked files, refresh their SHA-256 rows and verify `CI-2` passes via `python3 -W error tests/content_integrity_audit.py`. Whenever you update a paper manuscript, cut a new versioned GitHub release (`AGENTS.md` Rule 11).
