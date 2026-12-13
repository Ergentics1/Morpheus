<!-- Keep PR descriptions tight, clean, and bulleted (AGENTS.md Rule 1).
     Morpheus PR Gatekeeper (tests/pr_bot_rust) validates Track, Model, Scope-Guard,
     and the Quality pass (Q1-Q5) block automatically. -->

Track: <morpheus | lattice | formalization | paper | tests | docs | infra>
Model: <Gemini 4 Neon | Morpheus-AutoProver-v0.3 | human>
Scope-Guard: no-frozen-baselines-edited

## Summary
-

## Verification
- [ ] `cargo run --release --manifest-path tests/pr_bot_rust/Cargo.toml -- --self-test`
- [ ] `cargo run --release --manifest-path tests/pr_bot_rust/Cargo.toml -- --check-body <pr-body.md> --base main --head HEAD`
- [ ] `python3 -W error tests/content_integrity_audit.py`
- [ ] `python3 -W error tests/unsafe_audit.py --self-test`
- [ ] All affected Rust / Lean / C++20 / Python suites pass with zero warnings

Quality pass:
- Q1 Duplicates & reuse: <checked | changed | declined | n/a> — …
- Q2 Hypotheses & scope: <checked | changed | declined | n/a> — …
- Q3 Zero-unsafe & warnings: <checked | changed | declined | n/a> — …
- Q4 Correspondence & determinism: <checked | changed | declined | n/a> — …
- Q5 Proof / file modularity: <checked | changed | declined | n/a> — …
