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
- Pull requests and pushes run automated hygiene and security checks ([`.github/workflows/security.yml`](.github/workflows/security.yml)) that scan for leaked credential patterns, local path leaks, forbidden credential filenames, embedded PNG text metadata, Trojan-Source bidirectional/zero-width/tag Unicode across all tracked UTF-8 files, and enforce `CI-16` 7-plane zero-unsafe, Deprecation-as-CVE, Active Model Allowlist (`S11_MODEL_ALLOWLIST`), & 4-plane Security Lattice guarantees ([`tests/unsafe_audit.py`](tests/unsafe_audit.py), [`tests/safety_rust/`](tests/safety_rust/), [`tests/safety_lean/`](tests/safety_lean/) `20/20` theorems, [`tests/safety_cpp/safety_oracle.cpp`](tests/safety_cpp/safety_oracle.cpp) `14/14` traps, Apache-2.0 [`lattice/`](lattice/) `10/10` OS traps, and Apache-2.0 [`morpheus/`](morpheus/) `11/11` traps).
- **Active Model Allowlist (`S11_MODEL_ALLOWLIST` + `MorpheusSafety.s20_model_allowlist_enforced` + `T15_DISALLOWED_MODEL_BACKEND`):** Only **Gemini** (`Gemini*`) and **first-party Morpheus-built models/provers** (`Morpheus*`) are allowed as active models in `formalization.yaml`, `.mph` proof modules, and Proof OS intake (`lattice::audit_model_allowlist`). Third-party agent CLIs/SDKs (`tauceti-fleet`, `tauceti work`, `claude-code`, `codex-cli`, `anthropic.Anthropic`, `openai.OpenAI`, `xai_sdk`) are blocked repo-wide.
- **Deprecation-as-CVE & Backdoor Policy (`S8_THREAT_SWEEP` + `lattice::audit_cve_deprecated_backdoor` + `15/15` traps):** Deprecated APIs, PEP 594 removed stdlib modules, broken cryptography (`SHA-1`, `SSLv2`/`SSLv3`/`TLSv1`, unscoped `MD5`, disabled TLS verification), deprecated GitHub Action versions (`# v1`–`# v4` on core actions), warning/deprecation suppression pragmas (`allow(deprecated)`, `-Wno-deprecated`, `@SuppressWarnings("deprecation")`, `set_option linter.deprecated false`), and OS/CI backdoor primitives (`LD_PRELOAD`, `/dev/tcp`, `chmod +s`, legacy `::set-output` workflow commands) are rejected identically as hard CVEs alongside credential harvesting, host fingerprinting, API harvesting, Lean `#eval`/`IO.Process`/`Lean.Elab` escapes, Trojan-Source bidi Unicode, and prompt injections.
- C++20 math internals in `ErgenticsCXX` use `std::span`/`std::array`/`std::string_view` with `0` raw pointers; all Swift↔C++20 C-ABI raw pointers are quarantined in [`swiftpp/Sources/ErgenticsCXX/include/c_abi_shim.hpp`](swiftpp/Sources/ErgenticsCXX/include/c_abi_shim.hpp) under a non-expanding `S4_CPP` ceiling (`T12_CPP_POINTER_QUARANTINE`).
- Continuous integration ([`.github/workflows/continuous-testing.yml`](.github/workflows/continuous-testing.yml)) enforces Rust Edition `2024` (`rust-version = "1.85"`) under `RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings"`, Lean 4.36.0 `-DwarningAsError=true -DautoImplicit=false` across `21/21` projects, `python3 -W error` + `ruff` security/correctness lint (`E9,F63,F7,F82,S`), `bash -n` + `set -euo pipefail`, `clang-tidy` + dual-compiler `g++`/`clang++` hardened C++20 (`-Werror=deprecated -Werror=deprecated-declarations -fstack-protector-strong -fstack-clash-protection -fcf-protection=full -U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=3 -fPIE -pie -Wl,-z,relro,-z,now -Wl,-z,noexecstack`), pure-Rust ELF64 PIE/NX/Full-RELRO auditing (`lattice --audit-elf`), `2,500`-trial `SplitMix64` fuzzing, live `g++ -fsanitize=address,undefined -fno-sanitize-recover=all` across `ErgenticsCXX` and all `11/11` freestanding oracles, Lean `F8` transitive dependency-cone purity, and credential-stripped capability-dropped `bwrap --clearenv --unshare-net --unshare-ipc --unshare-uts --unshare-pid --die-with-parent --new-session --cap-drop ALL` sandboxing.
- Workflow jobs run with minimal read-only token permissions (`contents: read`) and 40-hex commit-SHA-pinned non-deprecated actions.
