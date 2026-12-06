# Security Policy

## Scope

This repository is an open-source research project. Security concerns in scope include:

- Accidental exposure of credentials, API keys, tokens, private keys, or personal data.
- Accidental leakage of local filesystem paths, hostnames, or embedded binary metadata.
- Vulnerabilities in repository scripts, build configurations, or CI workflows.

## Reporting a Vulnerability or Leak

Please **do not** open a public issue or pull request containing sensitive data, secrets, or exploit details.

Instead, report privately through **GitHub Security Advisories** on `Ergentics1/Morpheus` (under the **Security** tab → **Report a vulnerability**). Include the affected file or commit and a brief description so it can be rotated or remediated promptly.

## Preventive Controls

- No secrets, tokens, `.env` files, or local absolute paths may be committed (see [`POLICY.md`](POLICY.md) and [`AGENTS.md`](AGENTS.md)).
- Pull requests and pushes run automated hygiene and security checks ([`.github/workflows/security.yml`](.github/workflows/security.yml)) that scan for leaked credential patterns, local path leaks, forbidden credential filenames, embedded PNG text metadata, Trojan-Source bidirectional/zero-width/tag Unicode across all tracked UTF-8 files, and enforce `CI-16` 7-plane zero-unsafe guarantees ([`tests/unsafe_audit.py`](tests/unsafe_audit.py)).
- `S8_THREAT_SWEEP` audits maintained files against credential harvesting, host fingerprinting, unauthorized network/API harvesting, unsafe instructions and Lean `#eval`/`IO.Process`/`Lean.Elab` metaprogramming in proof modules, Trojan-Source bidi Unicode, and prompt-injection/rubric-forgery attempts.
- Continuous integration ([`.github/workflows/continuous-testing.yml`](.github/workflows/continuous-testing.yml)) enforces `bash -n` + `set -euo pipefail` on workflow shell blocks, `ruff` security/correctness lint (`E9,F63,F7,F82,S`) on maintained Python verifiers, `clang-tidy` + hardened `-Wshadow -fstack-protector-strong -D_FORTIFY_SOURCE=2` C++20 compilation, `2,500`-trial `SplitMix64` fuzzing, and live `g++ -fsanitize=address,undefined -fno-sanitize-recover=all` execution.
- Workflow jobs run with minimal read-only token permissions (`contents: read`).
