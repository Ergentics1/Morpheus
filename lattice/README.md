# Morpheus CI Security Lattice (`lattice/`, Apache-2.0)

Licensed under the **Apache License, Version 2.0** (see [`../LICENSE-APACHE`](../LICENSE-APACHE); root Morpheus [`../LICENSE`](../LICENSE) remains verbatim MIT).

A lean, zero-dependency, `#![forbid(unsafe_code)]` Rust CI substrate enforcing **information-flow immutability** and **clean-environment sandboxed execution** across Morpheus's multi-language proof & verification pipelines.

## Security Lattice (`L0` → `L4`)

Every verification artifact and execution cell carries a monotonic security label whose algebraic laws and non-interference properties are formally kernel-proved in [`../tests/safety_lean/MorpheusSafety.lean`](../tests/safety_lean/MorpheusSafety.lean) (`18/18` theorems, `0 sorryAx`, `0 Lean.ofReduceBool`) and cross-verified bit-for-bit in [`../tests/safety_cpp/safety_oracle.cpp`](../tests/safety_cpp/safety_oracle.cpp) (`g++` & `clang++` zero-heap, `0` raw pointers):

| Level | Rank | Role in Morpheus CI | Raw Pointers / FFI | Network / Host Env |
| :--- | :---: | :--- | :---: | :---: |
| **`L0_Untrusted`** | `0` | Raw external inputs, unverified uploads, untrusted archives | Forbidden | Stripped |
| **`L1_Sanitized`** | `1` | UTF-8/bidi/AST-sanitized inputs & quarantined C-ABI boundary (`c_abi_shim.hpp` / Swift Lane-3) | Quarantined only | Stripped |
| **`L2_Deterministic`** | `2` | Dual-compiler `g++`/`clang++` zero-heap C++20, Rust, Python deterministic verifiers | **Forbidden** | Stripped |
| **`L3_FormalKernel`** | `3` | Lean 4.36.0 + `nanoda_bin` + `con-ron` proof verification (`--unshare-net --clearenv`) | **Forbidden** | Stripped |
| **`L4_Sealed`** | `4` | Immutable SHA-256 content-addressed Merkle receipt & byte-exact ledgers | **Forbidden** | Stripped |

## Guarantees

1. **No skip-promotion or downgrade:** Compile-time Rust typestate + runtime policy enforce `dst.rank ∈ {src.rank, src.rank + 1}` (`L0 -> L3`, `L0 -> L4`, and `L4 -> L1` are rejected; `6/6` adversarial traps).
2. **Zero-Copy Streaming SHA-256 CAS (`0 B` hash-copy heap):** Fixed 64-byte stack-block streaming FIPS 180-4 `Sha256Hasher` eliminates whole-buffer `to_vec()` heap copies (`4.0 MiB` saved per `4 MiB` artifact; `~140–200 MB/s` in release builds, bit-exact NIST test vectors across chunk sizes `{1, 7, 13, 63, 64, 65}`) and seals workspace artifacts into an immutable Merkle receipt.
3. **Native Zero-Unsafe Paper Formatting Safety Gate (`L0 -> L1`):** `audit_tex_safety` + `audit_pdf_safety` + `CasStore::promote_paper_l0_to_l1` reject `\write18`, `\input{|`, `\openin`/`\openout`, `\immediate\write`, `\includesvg`, unguarded `\pdfinfo`, `xurl`/`\nolinkurl`, non-ASCII, active PDF objects (`/JavaScript`, `/JS`, `/OpenAction`, `/AA`, `/Launch`, `/RichMedia`, `/EmbeddedFile`, `/XFA`, `/SubmitForm`, `/GoToR`), local paths, Trojan-Source Unicode, and strict `/ObjStm` streams before promotion.
4. **Zero credential leakage into child verifiers:** Every cell executes via `Command::env_clear()` with a minimal allowlist (`PATH`, `HOME`, `TMPDIR`), escalating to capability-scoped `bwrap --clearenv --unshare-net` sandboxing wherever `bubblewrap` is available.
5. **4-Plane Bit-Exact Seam Parity:** `SplitMix64` + `FNV-1a64` digest over all `25` lattice pairs + `11` adversarial traps matches Lean 4, Dual-Compiler C++20, Pure Rust, and Python (`xor=0xf0347f820963301c`, `fnv=0x79da1ec063e2de76`).

## Usage

```bash
RUSTFLAGS="-F unsafe_code -D warnings" cargo test --release --manifest-path lattice/Cargo.toml
RUSTFLAGS="-F unsafe_code -D warnings" cargo run --release --manifest-path lattice/Cargo.toml -- \
  --self-test --benchmark --attest-paper papers/horizon_synthesis/piece1_propulsion_hardware
```
