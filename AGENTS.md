# Agent & Security Guidelines

Instructions for AI coding/research agents and automated tools operating on **Morpheus**. See [`GEMINI.md`](GEMINI.md) for the Gemini 4 Neon (`[G4N]`) operational checklist, [`MORPHEUS.md`](MORPHEUS.md) for the six-language Foundation Integrity & Intake/Reconciliation Playbook, [`PRISMA-M.md`](PRISMA-M.md) for the `PRISMA-Math v1.4` mathematical audit, graphical-fidelity, moderation-triage, zero-trust TeX/arXiv/claims, optional registry submission, and Research-vs-Engineering hygiene standard, [`LEGION.md`](LEGION.md) for the Morpheus-native isolation charter and `24/24` in-silico clean-room matrix, and [`SKILLS.md`](SKILLS.md) for the recurring gap taxonomy, precision skill cards, and gap-closure backlog.

## Core Rules

1. **Deep code, tight comments:** Lay out open-source code deeply, clearly, and thoroughly for auditability and mathematical rigor; keep comments tight and to the point. Avoid unnecessary boilerplate or heavy dependencies.
2. **Do not conflate data with code:** Code (algorithms, proofs, verifiers) and Data (cached tables, empirical outputs, external snapshots, audit logs) are two different models. Keep them strictly separated and never treat assertions over cached data files as independent code verification (see [`METHODOLOGY.md`](METHODOLOGY.md)).
3. **No credential exposures:** Never commit, print, or embed API keys, tokens, passwords, private keys, `.env` files, or personal contact details.
4. **No local path leaks:** Never write absolute local filesystem paths, workstation usernames, or host-specific paths into repository files, comments, configs, or generated image/PDF metadata. Use repository-relative paths or `$HOME` in shell examples.
5. **Preserve baselines & verbatim cleanroom intakes:** Do not modify archived baseline papers, figures, upstream `code/` artifacts, or frozen `papers/<slug>/cleanroom/` intakes (listed in [`PROVENANCE.md`](PROVENANCE.md)) unless the maintainer explicitly asks for edits. Incoming papers (under Apache-2.0 / CC BY 4.0 / MIT) are intaked verbatim into `cleanroom/`, audited claim-by-claim, and reconciled in full into `paper/` for Hexagon Math.
6. **Log provenance:** Record AI-assisted derivations, code, proofs, and verification status honestly in [`PROVENANCE.md`](PROVENANCE.md) and [`CONTRIBUTIONS.md`](CONTRIBUTIONS.md). Never present unverified statements as verified.
7. **Check licenses before adding dependencies:** All code dependencies must be compatible with the repository's [MIT License](LICENSE).
8. **Verify by Correspondence & D/R/P/Seam SWE-sweeps:** Follow [`METHODOLOGY.md`](METHODOLOGY.md) — quantify error bounds in dimensionless regimes, test Deterministic (`D`), Runtime global-invariant (`R`), Probabilistic calibration/RCT (`P`), and `D ↔ R ↔ P` boundary seams (including keyed PRNGs for bit-exact replay).
9. **Keep negatives:** Never discard refuted hypotheses, negative controls, or failed assumptions; log and recheck them in [`NEGATIVES.md`](NEGATIVES.md) with their exact scope boundaries.
10. **Follow ADPIE & eliminate superseded scaffolding:** Execute every work unit via **Assess → Diagnose → Plan → Implement → Evaluate** ([`METHODOLOGY.md`](METHODOLOGY.md)). Build real foundations directly; audit for and remove hardcoded shortcuts, superseded scaffolding, or temporary fixtures rather than letting them linger.
11. **Release on paper updates:** Cut a new versioned GitHub release whenever the paper manuscript is updated.
12. **Active Model Allowlist (`Gemini` + First-Party `Morpheus` Only):** Only **Gemini** models (`Gemini*`) and **first-party Morpheus-built models/provers** (`Morpheus*`, e.g., `Morpheus-AutoProver`) are allowed as active AI agents, automated workers, or formalization backends operating on this repository (enforced mechanically by `S11_MODEL_ALLOWLIST` in `CI-16`, `lattice/`, `morpheus/`, `tests/safety_lean/`, and `tests/safety_cpp/`). This allowlist governs active automation backends only — it is **not** a paper ban or name ban on historical attribution (`[GB]` / `Epsilon`) or verbatim `cleanroom/` intakes preserved per Rule 5; external third-party agent CLIs/SDKs remain forbidden.

## Pre-Commit Security Checklist

Before committing or opening a pull request, verify:

- `git status` and `git diff` contain no secrets, tokens, personal info, or local filesystem paths.
- Code and Data models remain cleanly separated (no stray data blobs dropped into new source directories).
- Active automation, `.mph` modules, and `formalization.yaml` manifests declare only allowlisted `Gemini*` or `Morpheus*` models (`S11_MODEL_ALLOWLIST`), and all maintained Python files pass `CI-16 v2.1.0` sabotage checks (`T18`–`T20`, `LEGION 24/24`: aliased sensitive imports, non-`False` `shell=`, builtin/dunder reflection, `sys.*` hook hijacks, silent/bare `except`, `.pth`/`sitecustomize` startup hooks).
- Every `.tex`, `.bib`, `.bbl`, arXiv `.tar.gz`, and Hexagon `.zip` passes zero-trust TeX execution/obfuscation/macro-bomb hygiene (`CI-3`, `S8`, `I46`, `M8`, `LEGION 24/24`) with mandatory precompiled `.bbl` in arXiv bundles, single-source PDF equivalence (zero Dual-Truth packaging), verified Abstract-vs-Body claims (`M7`), and clean Layer A Research-vs-Engineering separation (`PRISMA-Math v1.4` §11, `I48`, `B27`: zero tooling/sandbox/verification-harness jargon bundled inside mathematical manuscripts or standalone figures).
- Every staged optional formalization registry package (Palomar, Prove2.me, Mathlib, Tau Ceti) passes `PRISMA-Math v1.4` §10 (`I47`, `L29`–`L30`, `P13`–`P15`: root `LICENSE` parity, schema-valid `sources[].type`, honest `review.status` & `proved`/`partial` alignment, minimal documented `Challenge.lean`, `lake-manifest.json` parity, sandboxed 3-kernel `lake comparator`, and Two-Phase Optional Registration keeping Hexagon Section `04` empty until an external registry assigns an ID or when voluntarily withdrawn).
- Every external draft, moderation note, or cross-session bundle is audited under zero trust from first principles (verifying every integer, counterexample, primary citation, and `V1`/`V2`/`V3` formal-proof scope before adopting or refuting any claim).
- No superseded scaffolding, hardcoded placeholder fixtures, or dead stubs are left behind.
- Build artifacts (`.lake/`, `target/`, `.build/`, `build/`, `__pycache__/`) are untracked and ignored via [`.gitignore`](.gitignore).
- Any newly added PNG/PDF assets contain no local path metadata.
- Automated hygiene checks in [`.github/workflows/security.yml`](.github/workflows/security.yml) pass.
