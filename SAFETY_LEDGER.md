# Morpheus Seven-Plane Forbid-Unsafe-Code, Deprecation-as-CVE, Active Model Allowlist, Security Lattice & Threat SWE-Sweep Ledger (`CI-16`)

> **Auto-generated from [`data/safety/unsafe_policy.json`](data/safety/unsafe_policy.json)** by [`tests/unsafe_audit.py`](tests/unsafe_audit.py) and zero-crate Pure Rust [`tests/safety_rust/`](tests/safety_rust/), cross-checked against Lean 4.36.0 [`tests/safety_lean/`](tests/safety_lean/), dual-compiler C++20 [`tests/safety_cpp/safety_oracle.cpp`](tests/safety_cpp/safety_oracle.cpp), and Apache-2.0 [`lattice/`](lattice/). Do not hand-edit — regenerate via `--write-md` and verify byte-exact parity in `CI-16`.

- **Policy ID:** `MORPHEUS-FORBID-UNSAFE-7PLANE` (`schema_version 2.1.0`)
- **Policy SHA-256:** `42121fd44b97d0430751818b2af472afce6764c16aa1c96f11de3acab206f2f9`
- **Keyed SplitMix64 Seam Seed:** `0x8750c10520260016`
- **4-Plane Security Lattice Digest:** `xor=0x75950c92efd35aae`, `fnv=0xbd422c360c18531f` (seed `0x4d4f52504c415431`)

## 1. Seven-Plane Safety, Deprecation-as-CVE, Active Model Allowlist, Security Lattice & Threat Enforcement Matrix

| Gate | Plane / Scope | Scope Audited | Compiler / Runtime Hard Lock | Static & Semantic Violations | Status |
| :--- | :--- | :--- | :--- | :---: | :---: |
| `S1_RUST` | Rust Edition 2024 (Zero-Crate Pure Rust + Apache-2.0 Proof OS & Language) | `39` zero-crate crates, `141` `.rs` files (`83` crate roots) | `edition = "2024"` (`rust-version = "1.85"`) + `[lints.rust]` `unsafe_code`/`deprecated`/`deprecated_in_future`/`non_ascii_idents = "forbid"` + `#![forbid(unsafe_code)]` + `RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings"` | `0` | **PASS** |
| `S2_LEAN` | Lean 4.36.0 (Core Oracles, Safety Lattice Kernel & Mathlib4 Companions) | `39` projects, `260` `.lean` files (`12` Palomar Challenge) | `-DwarningAsError=true` + `-DautoImplicit=false` across `21/21` projects + `lake build` zero `sorryAx`/`Lean.ofReduceBool` + live `Lean.collectAxioms` + `Lean.Meta` anti-vacuity & transitive cone purity + 3-kernel Palomar Comparator | `0` | **PASS** |
| `S3_PYTHON` | Python 3.12+ (-W error, Zero-Dep Verification & Audit Suites) | `56` maintained `.py` files (+ `76` immutable `code/` baseline) | `python3 -W error` + stdlib-only AST/lexer ban on `eval`/`exec`/`ctypes`/`pickle`/`socket`/`extractall`, aliased sensitive imports, `from os import ...`, reflection/encoding (`builtins`/`getattr`/`__subclasses__`/`base64`), `sys.modules`/trace hooks, silent bare/broad `except`, non-`False` `shell=`, `.pth`/`sitecustomize.py` hooks, PEP 594 deprecated stdlib, deprecated APIs (`datetime.utcnow`, `tempfile.mktemp`), weak crypto (`SHA-1`/`MD5`), and warning suppressions + scoped HTTPS/env allowlist | `0` | **PASS** |
| `S4_CPP` | C++20 (Hardened PIE/NX/Full-RELRO Freestanding Oracles & std::span ErgenticsCXX) | `43` `.cpp`/`.hpp` files (`35` zero-pointer + `8` quarantined) | `g++` & `clang++` `-Wall -Wextra -Werror -Werror=deprecated -Werror=deprecated-declarations -fstack-protector-strong -fstack-clash-protection -fcf-protection=full -D_FORTIFY_SOURCE=3 -fPIE -pie -Wl,-z,relro,-z,now -Wl,-z,noexecstack` + live `ASan + UBSan` on `11/11` oracles + `lattice --audit-elf` PIE/NX/Full-RELRO + `nm -u` zero-heap + pointer quarantine | `0` | **PASS** |
| `S5_SWIFT` | Swift 6.4 (SE-0458 Strict Memory Safety + -warnings-as-errors + Isolated C++ ABI) | `18` Pure Swift files + `4` isolated Lane-3 C++ ABI files | `swiftc -warnings-as-errors -strict-memory-safety -Werror StrictMemorySafety` (`SE-0458`) + non-expanding FFI ceiling | `0` | **PASS** |
| `S6_JAVA` | Java 21 / Apache Maven JVM (StrictMath + BigInteger, Zero-Dep) | `7` Pure Java 21 `.java` file(s) (`tests/correspondence_java/` Apache Maven POM) | `javac --release 21 -Xlint:all -Werror` + zero `sun.misc.Unsafe`/`java.lang.foreign`/`native`/`loadLibrary`/`setAccessible`/`ObjectInputStream`/`ScriptEngineManager`/`InitialContext`/`@SuppressWarnings("deprecation")` | `0` | **PASS** |
| `S7_SHELL` | Shell / Workflows / Makefile (Bash 5.2 + GNU Make) | `8` files (`25` workflow `run:` blocks + `Makefile` + `20` CI/CMake locks) | `bash -n` syntax validity + mandatory `set -euo pipefail` + zero `eval`/`chmod 777`/`chmod +s`/`LD_PRELOAD`/`/dev/tcp`/`::set-output`/`md5sum`/`sha1sum`/unpinned `curl\|sh` | `0` | **PASS** |
| `S8_THREAT_SWEEP` | Semantic Capability, Credential-Sink, Dynamic-Loader & Prompt-Injection Sweep | `1342` repo-wide files (`12` auditor code files lexically verified, `0` blind code skips) | Lexical code-vs-literal segmentation + proved-unsafe capability sinks (`std::env::vars`, active `LD_PRELOAD` mutation/injection, secret-file reads, split-token obfuscation, Lean `#eval`/`IO`, suppressions, weak crypto, Trojan Unicode, & untrusted-surface prompt injections) | `0` | **PASS** |
| `S10_LATTICE_SEAM` | 4-Plane Security Lattice Digest Parity (`L0`–`L4` + `14` Traps) | `5` cross-plane oracle files (Lean 4.36.0, C++20, Apache-2.0 Rust, Python) | Bit-exact 39-record SplitMix64 + FNV-1a-64 lattice seal (`xor=0x75950c92efd35aae`, `fnv=0xbd422c360c18531f`) | `0` | **PASS** |
| `S11_MODEL_ALLOWLIST` | Active Model Allowlist (`Gemini*` & First-Party `Morpheus*` Only) | `12` `formalization.yaml` manifests + `18` `.mph` proof modules + `1337` repo files | Only `Gemini*` and first-party `Morpheus*` active models permitted (`Morpheus-AutoProver-v0.1` + `Gemini 4 Neon`); zero external third-party agent CLIs/SDKs (`tauceti-fleet`, `claude-code`, `codex-cli`, `anthropic.Anthropic`, `openai.OpenAI`, `xai_sdk`); archived `[GB]`/`Epsilon` attribution read-only | `0` | **PASS** |

## 2. Pointer-Origin & Quarantine Provenance (Why Every Remaining Boundary Exists & How Leakage Is Prevented)

Every exception to zero-unsafe or zero-raw-pointer is explicitly bounded, non-expanding, and machine-checked in `CI-16`:

1. **C++20 Zero-Pointer Core & Quarantined Boundary (`35` zero-pointer files + `8` quarantined files, `95/95` raw pointers):** `ErgenticsCXX` math core (`12/12` files), `test_cxx_standalone.cpp`, `tests/safety_cpp/safety_oracle.cpp`, `tests/correspondence_cpp/correspondence_fenv.cpp`, `HS-I`, and `PC-III` use `std::span`/`std::array`/`std::string_view` with `0` raw pointers. All Swift↔C++20 C-ABI pointer parameters are quarantined in [`swiftpp/Sources/ErgenticsCXX/include/c_abi_shim.hpp`](swiftpp/Sources/ErgenticsCXX/include/c_abi_shim.hpp) (null/bounds-checked before constructing `std::span`); `7` frozen published-paper stack-only freestanding FENV oracles carry non-expanding ceilings (`0` heap allocs verified by `nm -u`).
2. **Isolated Lane-3 Swift↔C++20 ABI Boundary (`4` files, `22/22` scoped `withUnsafe[Mutable]BufferPointer` calls):** Bridges Swift `Array` contiguous storage to `c_abi_shim.hpp`. `unsafeBitCast`, `Unmanaged`, `OpaquePointer`, raw pointers, `try!`, `as!`, `nonisolated(unsafe)`, and `@unchecked Sendable` remain strictly forbidden everywhere.
3. **Legacy Upstream Python Baseline (`code/`):** `76/76` files, `15/15` legacy hits (AGENTS.md Rule 5 / METHODOLOGY.md §2.3 (immutable upstream baseline, strictly non-expanding)). Zero new files or unsafe calls may enter.
4. **Scoped Network & Environment Allowlist:** `2` HTTPS Zenodo publisher ([`tests/zenodo_paper_publisher.py`](tests/zenodo_paper_publisher.py)) and `2` `os.environ`/`os.getenv` allowlisted toolkits (`tests/zenodo_paper_publisher.py`, `tests/palomar_audit.py` credential-stripped sandbox builder). All verifier engines remain 100% offline with zero environment harvesting.

| Quarantined C++20 Raw-Pointer File | Pointer Ceiling | Origin / Justification | Prevention Lock |
| :--- | :---: | :--- | :--- |
| `papers/arithmetic_frontiers_closure/cpp/fenv_oracle.cpp` | `<= 3` | Published-paper freestanding stack-only FENV helper | `nm -u` zero-heap + dual `g++`/`clang++` + non-expanding cap |
| `papers/complete_deg8_nauru_closure/cpp/fenv_oracle.cpp` | `<= 25` | Published-paper freestanding stack-only FENV helper | `nm -u` zero-heap + dual `g++`/`clang++` + non-expanding cap |
| `papers/euler_mascheroni_frontier/cpp/fenv_oracle.cpp` | `<= 3` | Published-paper freestanding stack-only FENV helper | `nm -u` zero-heap + dual `g++`/`clang++` + non-expanding cap |
| `papers/even_primitive_octic_closure/cpp/fenv_oracle.cpp` | `<= 8` | Published-paper freestanding stack-only FENV helper | `nm -u` zero-heap + dual `g++`/`clang++` + non-expanding cap |
| `papers/realquad_x02116_deg8/cpp/fenv_oracle.cpp` | `<= 12` | Published-paper freestanding stack-only FENV helper | `nm -u` zero-heap + dual `g++`/`clang++` + non-expanding cap |
| `papers/triadic_open_frontiers/cpp/fenv_oracle.cpp` | `<= 12` | Published-paper freestanding stack-only FENV helper | `nm -u` zero-heap + dual `g++`/`clang++` + non-expanding cap |
| `reconciliation/deg8_imprimitive_solvable_closure/cpp/fenv_oracle.cpp` | `<= 7` | Published-paper freestanding stack-only FENV helper | `nm -u` zero-heap + dual `g++`/`clang++` + non-expanding cap |
| `swiftpp/Sources/ErgenticsCXX/include/c_abi_shim.hpp` | `<= 25` | Swift 6.4 C-ABI interop boundary (`ptr`+`len` -> `std::span`) | Immediate null/bounds check; `0` raw ptrs in `ErgenticsCXX` core |

| Isolated Swift↔C++20 ABI File | Scoped Buffer Call Ceiling | Forbidden Tokens (`unsafeBitCast`, `Unmanaged`, `try!`, `as!`, raw pointers) |
| :--- | :---: | :---: |
| `swiftpp/Sources/ErgenticsInterop/TripleCheck.swift` | `<= 15` | `0` (strictly forbidden) |
| `swiftpp/Tests/DeterministicTests/DeterministicTests.swift` | `<= 1` | `0` (strictly forbidden) |
| `swiftpp/Tests/RuntimeTests/RuntimeTests.swift` | `<= 5` | `0` (strictly forbidden) |
| `swiftpp/Tests/SeamTests/SeamTests.swift` | `<= 1` | `0` (strictly forbidden) |

## 3. Adversarial Negative Controls (`20/20` Verified Live)

- `T1_RUST`: Injects `#[allow(unsafe_code)]`, `unsafe { std::mem::transmute(...) }`, Edition 2021 downgrade, external crate dependency, and missing `[lints.rust]` forbid rules (plus clean string-literal negative control).
- `T2_LEAN`: Injects `@[implemented_by]`, `unsafe def`, `partial def`, and `axiom` (plus clean string-literal negative control).
- `T3_PYTHON`: Injects `import ctypes`, `import pickle`, `eval(...)`, `os.system(...)`, `zf.extractall(...)`, and `shell=True` (plus clean `re.compile(...)` negative control).
- `T4_CPP`: Injects `reinterpret_cast`, `std::sprintf`, `malloc`, `syscall`, and `goto` (plus clean C++ string-literal negative control).
- `T5_SWIFT_PURE`: Injects `nonisolated(unsafe)`, `withUnsafeMutableBufferPointer`, `unsafeBitCast`, `fputs(..., stderr)`, `try!`, and `as!` in Pure Swift.
- `T6_SWIFT_FFI_CEILING`: Injects `unsafeBitCast` and a `16`-call `withUnsafeBufferPointer` overflow (`> 15` ceiling) inside Lane-3 `TripleCheck.swift`.
- `T7_JAVA`: Injects `sun.misc.Unsafe`, `native` JNI declaration, and `System.loadLibrary(...)` (plus clean Java string-literal negative control).
- `T8_SHELL_INJECTION`: Injects missing `set -euo pipefail`, `eval`, `chmod 777`, and unpinned `curl | sh` (plus allowlisted `elan-init.sh` negative control).
- `T9_CRED_FINGERPRINT_API`: Injects `/proc/self/environ`, `/etc/machine-id`, `OPENAI_API_KEY`, executable `std::net::TcpStream` + `std::env::vars()`, and unauthorized `urllib`/`os.environ` access.
- `T10_LEAN_IO_META`: Injects `#eval`, `run_cmd`, `Lean.Elab`, `IO.Process.run`, and `IO.println` inside a proof module.
- `T11_PROMPT_INJECTION_BIDI`: Injects Trojan-Source bidi override `U+202E`, prompt-injection phrasing, and rubric-forgery JSON.
- `T12_CPP_POINTER_QUARANTINE`: Injects raw pointer parameters into zero-pointer `deterministic.hpp` and a `26`-pointer overflow (`> 25` ceiling) into `c_abi_shim.hpp` (plus clean `std::span` negative control).
- `T13_DEPRECATED_AS_CVE`: Injects PEP 594 `cgi`, `datetime.utcnow()`, `hashlib.sha1()`, unscoped `hashlib.md5()`, C++ `std::auto_ptr`/`std::random_shuffle`, and Java `ObjectInputStream`/`InitialContext` (plus clean `hashlib.sha256` and scoped Zenodo MD5 negative controls).
- `T14_BACKDOOR_SUPPRESSION`: Injects Rust `#[allow(deprecated)]`, Lean `set_option linter.deprecated false`/`warningAsError false`, and shell `::set-output`/`LD_PRELOAD=`/`chmod +s` (plus clean `#![forbid(deprecated)]` negative control).
- `T15_DISALLOWED_MODEL_BACKEND`: Injects disallowed external models (`Claude 3.7`, `Grok Bot`, `GPT-5`) in `formalization.yaml` and `.mph` headers plus forbidden third-party agent backends (`tauceti-fleet`, `claude-code`, `openai.OpenAI`), paired with clean `Gemini 4 Neon` and `Morpheus-AutoProver-v0.1` negative controls.
- `T16_AUDITOR_NON_BLINDNESS`: Injects executable `#[allow(deprecated)]`, `std::env::vars()`, and `std::fs::read("/proc/self/environ")` inside an auditor file (`semantic_code_audit`), proving zero blind spots while accepting clean read-only detector string tables.
- `T17_SEMANTIC_ENV_INJECT_VS_READONLY`: Proves read-only `std::env::var_os("LD_PRELOAD")` is safe, active `.env("LD_PRELOAD", ...)` injection is rejected (`cve_backdoor:dynload_env_inject`), and split-literal `concat!("LD_", "PRELOAD")` obfuscation is rejected (`obfuscation:split_dynload_concat`).
- `T18_PY_ALIASED_IMPORT_AND_NONFALSE_SHELL`: Injects aliased `import os as _o, subprocess as _sp`, `from os import system, environ`, resolved `_o.system(...)`, and non-`False` `shell=1`/`shell=flag` (plus clean `shell=False` negative control).
- `T19_PY_BUILTIN_REFLECT_GADGET_AND_HOOKS`: Injects `import builtins, base64`, `getattr(builtins, ...)`, `__subclasses__()` MRO gadget, `sys.modules` mutation, and `sys.settrace` hook (plus clean `hashlib.sha256` negative control).
- `T20_PY_SILENT_EXCEPT_AND_STARTUP_HOOK`: Injects bare `except:` and silent `except Exception: pass` gate-swallowing plus `.pth`/`sitecustomize.py`/`usercustomize.py` startup-hook file detection (plus clean logged `except Exception as exc:` negative control).
