# Morpheus CI Security Lattice (`lattice/`, Apache-2.0)

Licensed under the **Apache License, Version 2.0** (see [`../LICENSE-APACHE`](../LICENSE-APACHE); root Morpheus [`../LICENSE`](../LICENSE) remains verbatim MIT).

A lean, zero-dependency, Rust Edition `2024` (`rust-version = "1.85"`), `#![forbid(unsafe_code)]`, `#![forbid(deprecated)]`, `#![forbid(non_ascii_idents)]` Proof OS & CI substrate enforcing **information-flow immutability**, **Deprecation-as-CVE rejection**, **ELF64 binary hardening verification**, and **kernel-namespace capability-dropped sandboxed execution** across Morpheus's multi-language proof & verification pipelines.

## Security Lattice (`L0` → `L4`)

Every verification artifact and execution cell carries a monotonic security label whose algebraic laws, non-interference, Deprecation-as-CVE floor (`s19_deprecated_is_cve_backdoor`), and Active Model Allowlist (`s20_model_allowlist_enforced`) are formally kernel-proved in [`../tests/safety_lean/MorpheusSafety.lean`](../tests/safety_lean/MorpheusSafety.lean) (`20/20` theorems, `0 sorryAx`, `0 Lean.ofReduceBool`) and cross-verified bit-for-bit in [`../tests/safety_cpp/safety_oracle.cpp`](../tests/safety_cpp/safety_oracle.cpp) (`g++` & `clang++` zero-heap, `0` raw pointers, `14/14` traps):

| Level | Rank | Role in Morpheus CI | Raw Pointers / FFI | Network / Host Env |
| :--- | :---: | :--- | :---: | :---: |
| **`L0_Untrusted`** | `0` | Raw external inputs, unverified uploads, untrusted archives | Forbidden | Stripped |
| **`L1_Sanitized`** | `1` | UTF-8/bidi/CVE/AST-sanitized inputs & quarantined C-ABI boundary (`c_abi_shim.hpp` / Swift Lane-3) | Quarantined only | Stripped |
| **`L2_Deterministic`** | `2` | Dual-compiler `g++`/`clang++` zero-heap C++20, Rust 2024, Python `-W error` deterministic verifiers | **Forbidden** | Stripped |
| **`L3_FormalKernel`** | `3` | Lean 4.36.0 + `nanoda_bin` + `con-ron` proof verification (`--unshare-net --cap-drop ALL --clearenv`) | **Forbidden** | Stripped |
| **`L4_Sealed`** | `4` | Immutable SHA-256 content-addressed Merkle receipt & byte-exact ledgers | **Forbidden** | Stripped |

## Guarantees

1. **No skip-promotion or downgrade:** Compile-time Rust typestate + runtime policy enforce `dst.rank ∈ {src.rank, src.rank + 1}` (`L0 -> L3`, `L0 -> L4`, and `L4 -> L1` are rejected; `10/10` adversarial OS traps).
2. **Zero-Copy Streaming SHA-256 CAS (`0 B` hash-copy heap):** Fixed 64-byte stack-block streaming FIPS 180-4 `Sha256Hasher` eliminates whole-buffer `to_vec()` heap copies (`4.0 MiB` saved per `4 MiB` artifact; `~140–200 MB/s` in release builds, bit-exact NIST test vectors across chunk sizes `{1, 7, 13, 63, 64, 65}`) and seals workspace artifacts into an immutable Merkle receipt.
3. **Native Zero-Unsafe Paper Formatting & Typst Safety Gate (`L0 -> L1`):** `audit_tex_safety` + `audit_pdf_safety` + `audit_typst_safety` reject `\write18`, `\input{|`, `\openin`/`\openout`, `\immediate\write`, `\includesvg`, deprecated LaTeX2e (`\documentstyle`, `epsfig`, `a4wide`, `psfrag`), unguarded `\pdfinfo`, `xurl`/`\nolinkurl`, non-ASCII, active PDF objects, ISO 32000-1 duplicate dictionary keys, `datetime.today()`, Wasm `plugin(...)`, local paths, Trojan-Source Unicode, and strict `/ObjStm` streams before promotion.
4. **Native OS Deprecation-as-CVE, Model Allowlist & Backdoor Intake Gate (`L0 -> L1`):** `audit_model_allowlist` + `audit_cve_deprecated_backdoor` + `CasStore::promote_code_l0_to_l1` reject non-`Gemini*`/non-`Morpheus*` active models, third-party agent CLIs/SDKs, deprecated APIs, weak cryptography (`SHA-1`, `SSLv2`/`SSLv3`/`TLSv1`, disabled TLS verification), warning/deprecation suppression pragmas, and OS/CI supply-chain backdoors (`LD_PRELOAD`, `/dev/tcp`, `chmod +s`, legacy GHA workflow commands) on every code artifact entering `attest_paper_workspace` (Traps `8` & `10`).
5. **Pure-Rust Zero-Unsafe ELF64 Binary Hardening Auditor (`--audit-elf`):** `audit_elf_hardening` parses ELF64 headers and `PT_DYNAMIC` tables natively (zero `unsafe`, zero external crates) to enforce PIE (`ET_DYN`), non-executable stack (`PT_GNU_STACK` with `PF_X == 0`), and Full RELRO (`PT_GNU_RELRO` + `BIND_NOW` / `DF_BIND_NOW` / `DF_1_NOW`) on every compiled CI binary (Trap `9`).
6. **Zero credential leakage & kernel-hardened sandboxing:** Every cell executes via `Command::env_clear()` with a minimal allowlist (`PATH`, `HOME`, `TMPDIR`), escalating to full Linux kernel namespace + capability isolation (`bwrap --clearenv --unshare-net --unshare-ipc --unshare-uts --unshare-pid --die-with-parent --new-session --cap-drop ALL`) with verified tiered probe fallback wherever `bubblewrap` is present.
7. **4-Plane Bit-Exact Seam Parity:** `SplitMix64` + `FNV-1a64` digest over all `25` lattice pairs + `14` threat classes (`39` records) matches Lean 4, Dual-Compiler C++20, Pure Rust, and Python (`xor=0x75950c92efd35aae`, `fnv=0xbd422c360c18531f`).

## Usage

```bash
RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" \
  cargo test --release --manifest-path lattice/Cargo.toml
RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" \
  cargo run --release --manifest-path lattice/Cargo.toml -- \
  --self-test --benchmark --attest-paper papers/horizon_synthesis/piece1_propulsion_hardware \
  --audit-elf lattice/target/release/morpheus-ci-lattice
```
