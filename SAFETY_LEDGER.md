# Morpheus Seven-Plane Forbid-Unsafe-Code, Security Lattice & Threat SWE-Sweep Ledger (`CI-16`)

> **Auto-generated from [`data/safety/unsafe_policy.json`](data/safety/unsafe_policy.json)** by [`tests/unsafe_audit.py`](tests/unsafe_audit.py) and zero-crate Pure Rust [`tests/safety_rust/`](tests/safety_rust/), cross-checked against Lean 4.36.0 [`tests/safety_lean/`](tests/safety_lean/), dual-compiler C++20 [`tests/safety_cpp/safety_oracle.cpp`](tests/safety_cpp/safety_oracle.cpp), and Apache-2.0 [`lattice/`](lattice/). Do not hand-edit — regenerate via `--write-md` and verify byte-exact parity in `CI-16`.

- **Policy ID:** `MORPHEUS-FORBID-UNSAFE-7PLANE` (`schema_version 1.3.0`)
- **Policy SHA-256:** `3aaaf6c0975324cb8ec0b7da472f6c9af29d900663c07af237a1140eb4ac7c04`
- **Keyed SplitMix64 Seam Seed:** `0x8750c10520260016`
- **4-Plane Security Lattice Digest:** `xor=0xf0347f820963301c`, `fnv=0x79da1ec063e2de76` (seed `0x4d4f52504c415431`)

## 1. Seven-Plane Safety, Security Lattice & Threat Enforcement Matrix

| Gate | Plane / Scope | Scope Audited | Compiler / Runtime Hard Lock | Static & Semantic Violations | Status |
| :--- | :--- | :--- | :--- | :---: | :---: |
| `S1_RUST` | Rust (Zero-Crate Pure Rust + Apache-2.0 CI Lattice) | `22` zero-crate crates, `68` `.rs` files (`55` crate roots) | `[lints.rust] unsafe_code = "forbid"` + `#![forbid(unsafe_code)]` + `RUSTFLAGS="-F unsafe_code -D warnings"` | `0` | **PASS** |
| `S2_LEAN` | Lean 4.36.0 (Core Oracles, Safety Lattice Kernel & Mathlib4 Companions) | `21` projects, `104` `.lean` files (`3` Palomar Challenge) | `lake build` zero `sorryAx`/`Lean.ofReduceBool` + live `Lean.collectAxioms` + `Lean.Meta` anti-vacuity & transitive cone purity + 3-kernel Palomar Comparator | `0` | **PASS** |
| `S3_PYTHON` | Python 3.12+ (Zero-Dependency Verification & Audit Suites) | `38` maintained `.py` files (+ `76` immutable `code/` baseline) | Stdlib-only AST + lexer ban on `eval`/`exec`/`compile`/`__import__`/`ctypes`/`pickle`/`socket`/`pty`/`extractall`/`shell=True` + scoped HTTPS/env allowlist | `0` | **PASS** |
| `S4_CPP` | C++20 (Freestanding Zero-Heap Oracles & std::span ErgenticsCXX) | `27` `.cpp`/`.hpp` files (`19` zero-pointer + `8` quarantined) | `g++` & `clang++` `-Wall -Wextra -Werror -Wshadow -Wformat-security -Wnull-dereference -Wundef -fstack-protector-strong` + live `ASan + UBSan` + `clang-tidy` + `nm -u` zero-heap + pointer quarantine | `0` | **PASS** |
| `S5_SWIFT` | Swift 6.4 (SE-0458 Strict Memory Safety + Isolated C++ ABI Boundary) | `13` Pure Swift files + `4` isolated Lane-3 C++ ABI files | `swiftc -strict-memory-safety -Werror StrictMemorySafety` (`SE-0458`) + non-expanding FFI ceiling | `0` | **PASS** |
| `S6_JAVA` | Java 21 / Apache Maven JVM (StrictMath + BigInteger, Zero-Dep) | `1` Pure Java 21 `.java` file(s) (`tests/correspondence_java/` Apache Maven POM) | `javac --release 21 -Xlint:all -Werror` + zero `sun.misc.Unsafe`/`java.lang.foreign`/`native`/`loadLibrary`/`setAccessible` | `0` | **PASS** |
| `S7_SHELL` | Shell / Workflows / Makefile (Bash 5.2 + GNU Make) | `5` files (`15` workflow `run:` blocks + `Makefile` + `14` CI/CMake locks) | `bash -n` syntax validity + mandatory `set -euo pipefail` + zero `eval`/`chmod 777`/unpinned `curl\|sh` | `0` | **PASS** |
| `S8_THREAT_SWEEP` | Credential, Fingerprint, API, Instruction & Prompt-Injection Sweep | `771` repo-wide text/code/LaTeX/workflow files | Zero credential harvesting, host fingerprinting, API key harvesting, Lean `#eval`/`run_cmd`/`IO` meta escapes, Trojan-Source bidi Unicode, or prompt injections | `0` | **PASS** |
| `S10_LATTICE_SEAM` | 4-Plane Security Lattice Digest Parity (`L0`–`L4` + `11` Traps) | `5` cross-plane oracle files (Lean 4.36.0, C++20, Apache-2.0 Rust, Python) | Bit-exact 36-record SplitMix64 + FNV-1a-64 lattice seal (`xor=0xf0347f820963301c`, `fnv=0x79da1ec063e2de76`) | `0` | **PASS** |

## 2. Pointer-Origin & Quarantine Provenance (Why Every Remaining Boundary Exists & How Leakage Is Prevented)

Every exception to zero-unsafe or zero-raw-pointer is explicitly bounded, non-expanding, and machine-checked in `CI-16`:

1. **C++20 Zero-Pointer Core & Quarantined Boundary (`19` zero-pointer files + `8` quarantined files, `95/95` raw pointers):** `ErgenticsCXX` math core (`12/12` files), `test_cxx_standalone.cpp`, `tests/safety_cpp/safety_oracle.cpp`, `tests/correspondence_cpp/correspondence_fenv.cpp`, `HS-I`, and `PC-III` use `std::span`/`std::array`/`std::string_view` with `0` raw pointers. All Swift↔C++20 C-ABI pointer parameters are quarantined in [`swiftpp/Sources/ErgenticsCXX/include/c_abi_shim.hpp`](swiftpp/Sources/ErgenticsCXX/include/c_abi_shim.hpp) (null/bounds-checked before constructing `std::span`); `7` frozen published-paper stack-only freestanding FENV oracles carry non-expanding ceilings (`0` heap allocs verified by `nm -u`).
2. **Isolated Lane-3 Swift↔C++20 ABI Boundary (`4` files, `22/22` scoped `withUnsafe[Mutable]BufferPointer` calls):** Bridges Swift `Array` contiguous storage to `c_abi_shim.hpp`. `unsafeBitCast`, `Unmanaged`, `OpaquePointer`, raw pointers, `try!`, `as!`, `nonisolated(unsafe)`, and `@unchecked Sendable` remain strictly forbidden everywhere.
3. **Legacy Upstream Python Baseline (`code/`):** `76/76` files, `15/15` legacy hits (AGENTS.md Rule 5 / METHODOLOGY.md §2.3 (immutable upstream baseline, strictly non-expanding)). Zero new files or unsafe calls may enter.
4. **Scoped Network & Environment Allowlist:** `1` HTTPS Zenodo publisher ([`tests/zenodo_paper_publisher.py`](tests/zenodo_paper_publisher.py)) and `2` `os.environ`/`os.getenv` allowlisted toolkits (`tests/zenodo_paper_publisher.py`, `tests/palomar_audit.py` credential-stripped sandbox builder). All verifier engines remain 100% offline with zero environment harvesting.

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

## 3. Adversarial Negative Controls (`12/12` Verified Live)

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
- `T12_CPP_POINTER_QUARANTINE`: Injects raw pointer parameters into zero-pointer `deterministic.hpp` and a `26`-pointer overflow (`> 25` ceiling) into `c_abi_shim.hpp` (plus clean `std::span` negative control).
