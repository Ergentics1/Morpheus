# Morpheus Seven-Plane Forbid-Unsafe-Code & Threat SWE-Sweep Ledger (`CI-16`)

> **Auto-generated from [`data/safety/unsafe_policy.json`](data/safety/unsafe_policy.json)** by [`tests/unsafe_audit.py`](tests/unsafe_audit.py) and zero-crate Pure Rust [`tests/safety_rust/`](tests/safety_rust/). Do not hand-edit — regenerate via `--write-md` and verify byte-exact parity in `CI-16`.

- **Policy ID:** `MORPHEUS-FORBID-UNSAFE-7PLANE` (`schema_version 1.2.0`)
- **Policy SHA-256:** `34307308a4b9ec9cb71028d22611d62fb812fbd58eb5fe13795fde98c8092d13`
- **Keyed SplitMix64 Seam Seed:** `0x8750c10520260016`

## 1. Seven-Plane Safety & Threat Enforcement Matrix

| Gate | Plane / Scope | Scope Audited | Compiler / Runtime Hard Lock | Static & Semantic Violations | Status |
| :--- | :--- | :--- | :--- | :---: | :---: |
| `S1_RUST` | Rust (Zero-Crate Pure Rust) | `21` zero-crate crates, `65` `.rs` files (`52` crate roots) | `[lints.rust] unsafe_code = "forbid"` + `#![forbid(unsafe_code)]` + `RUSTFLAGS="-F unsafe_code -D warnings"` | `0` | **PASS** |
| `S2_LEAN` | Lean 4.36.0 (Core Oracles & Mathlib4 Companions) | `20` projects, `100` `.lean` files (`3` Palomar Challenge) | `lake build` zero `sorryAx`/`Lean.ofReduceBool` + live `Lean.collectAxioms` + `Lean.Meta` anti-vacuity + 3-kernel Palomar Comparator | `0` | **PASS** |
| `S3_PYTHON` | Python 3.12+ (Zero-Dependency Verification & Audit Suites) | `38` maintained `.py` files (+ `76` immutable `code/` baseline) | Stdlib-only AST + lexer ban on `eval`/`exec`/`compile`/`__import__`/`ctypes`/`pickle`/`socket`/`pty`/`extractall`/`shell=True` + scoped HTTPS/env allowlist | `0` | **PASS** |
| `S4_CPP` | C++20 (Freestanding Zero-Heap Hardware-FENV & ErgenticsCXX) | `25` `.cpp`/`.hpp` files (`10` freestanding FENV + `ErgenticsCXX`) | `g++` & `clang++` `-Wall -Wextra -Werror -Wshadow -Wformat-security -Wnull-dereference -Wundef -fstack-protector-strong` + live `ASan + UBSan` + `clang-tidy` + 2,500-trial `SplitMix64` fuzz | `0` | **PASS** |
| `S5_SWIFT` | Swift 6.4 (SE-0458 Strict Memory Safety + Isolated C++ ABI Boundary) | `13` Pure Swift files + `4` isolated Lane-3 C++ ABI files | `swiftc -strict-memory-safety -Werror StrictMemorySafety` (`SE-0458`) + non-expanding FFI ceiling | `0` | **PASS** |
| `S6_JAVA` | Java 21 / Apache Maven JVM (StrictMath + BigInteger, Zero-Dep) | `1` Pure Java 21 `.java` file(s) (`tests/correspondence_java/` Apache Maven POM) | `javac --release 21 -Xlint:all -Werror` + zero `sun.misc.Unsafe`/`java.lang.foreign`/`native`/`loadLibrary`/`setAccessible` | `0` | **PASS** |
| `S7_SHELL` | Shell / Workflows / Makefile (Bash 5.2 + GNU Make) | `5` files (`15` workflow `run:` blocks + `Makefile` + `11` CI/CMake locks) | `bash -n` syntax validity + mandatory `set -euo pipefail` + zero `eval`/`chmod 777`/unpinned `curl\|sh` | `0` | **PASS** |
| `S8_THREAT_SWEEP` | Credential, Fingerprint, API, Instruction & Prompt-Injection Sweep | `755` repo-wide text/code/LaTeX/workflow files | Zero credential harvesting, host fingerprinting, API key harvesting, Lean `#eval`/`run_cmd`/`IO` meta escapes, Trojan-Source bidi Unicode, or prompt injections | `0` | **PASS** |

## 2. Explicit Non-Expanding Legacy, Network/Env, & FFI Boundary Locks

Every exception to zero-unsafe is explicitly bounded, non-expanding, and machine-checked in `CI-16`:

1. **Legacy Upstream Python Baseline (`code/`):** `76/76` files, `15/15` legacy hits (AGENTS.md Rule 5 / METHODOLOGY.md §2.3 (immutable upstream baseline, strictly non-expanding)). Zero new files or unsafe calls may enter.
2. **Scoped Network & Environment Allowlist:** `1` HTTPS Zenodo publisher ([`tests/zenodo_paper_publisher.py`](tests/zenodo_paper_publisher.py)) and `2` `os.environ`/`os.getenv` allowlisted toolkits (`tests/zenodo_paper_publisher.py`, `tests/palomar_audit.py`). All verifier engines remain 100% offline with zero environment harvesting.
3. **Isolated Lane-3 Swift↔C++20 ABI Boundary (`4` files, `22/22` scoped `withUnsafe[Mutable]BufferPointer` calls):** `unsafeBitCast`, `Unmanaged`, `OpaquePointer`, raw pointers, `try!`, `as!`, `nonisolated(unsafe)`, and `@unchecked Sendable` remain strictly forbidden everywhere.

| Isolated Swift↔C++20 ABI File | Scoped Buffer Call Ceiling | Forbidden Tokens (`unsafeBitCast`, `Unmanaged`, `try!`, `as!`, raw pointers) |
| :--- | :---: | :---: |
| `swiftpp/Sources/ErgenticsInterop/TripleCheck.swift` | `<= 15` | `0` (strictly forbidden) |
| `swiftpp/Tests/DeterministicTests/DeterministicTests.swift` | `<= 1` | `0` (strictly forbidden) |
| `swiftpp/Tests/RuntimeTests/RuntimeTests.swift` | `<= 5` | `0` (strictly forbidden) |
| `swiftpp/Tests/SeamTests/SeamTests.swift` | `<= 1` | `0` (strictly forbidden) |

## 3. Adversarial Negative Controls (`11/11` Verified Live)

- `T1_RUST`: Injects `#[allow(unsafe_code)]`, `unsafe { std::mem::transmute(...) }`, external crate dependency, and missing `[lints.rust]` (plus clean string-literal negative control).
- `T2_LEAN`: Injects `@[implemented_by]`, `unsafe def`, `partial def`, and `axiom` (plus clean string-literal negative control).
- `T3_PYTHON`: Injects `import ctypes`, `import pickle`, `eval(...)`, `os.system(...)`, `zf.extractall(...)`, and `shell=True` (plus clean `re.compile(...)` negative control).
- `T4_CPP`: Injects `reinterpret_cast`, `std::sprintf`, `malloc`, `syscall`, and `goto` (plus clean C++ string-literal negative control).
- `T5_SWIFT_PURE`: Injects `nonisolated(unsafe)`, `withUnsafeMutableBufferPointer`, `unsafeBitCast`, `fputs(..., stderr)`, `try!`, and `as!` in Pure Swift.
- `T6_SWIFT_FFI_CEILING`: Injects `unsafeBitCast` and a `16`-call `withUnsafeBufferPointer` overflow (`> 15` ceiling) inside Lane-3 `TripleCheck.swift`.
- `T7_JAVA`: Injects `sun.misc.Unsafe`, `native` JNI declaration, and `System.loadLibrary(...)` (plus clean Java string-literal negative control).
- `T8_SHELL_INJECTION`: Injects missing `set -euo pipefail`, `eval`, `chmod 777`, and unpinned `curl | sh` (plus allowlisted `elan-init.sh` negative control).
- `T9_CRED_FINGERPRINT_API`: Injects `/proc/self/environ`, `/etc/machine-id`, `OPENAI_API_KEY`, `std::net::TcpStream`, and unauthorized `urllib`/`os.environ` access.
- `T10_LEAN_IO_META`: Injects `#eval`, `run_cmd`, `Lean.Elab`, `IO.Process.run`, and `IO.println` inside a proof module.
- `T11_PROMPT_INJECTION_BIDI`: Injects Trojan-Source bidi override `U+202E`, prompt-injection phrasing, and rubric-forgery JSON.
