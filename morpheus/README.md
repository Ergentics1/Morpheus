# Morpheus Proof Language (`morpheus/`, `.mph`, Apache-2.0)

First-party, zero-crate, zero-`unsafe` mathematical proof programming language written in **Rust Edition 2024** (`license = "Apache-2.0"`), pairing exact native mathematical primitives with a small LCF-style proof kernel and a standalone zero-`sorry`, zero-Mathlib **Lean 4.36.0** certificate compiler.

## Architecture

| Layer | Files | Responsibility |
|---|---|---|
| **Exact Math Primitives** | [`src/math/`](src/math/) | Arbitrary-precision `BigInt`, canonical `BigRat`, `Q[x]` `Poly` (Euclidean GCD, square-free, exact Sturm chain), `RatMatrix` (Bareiss fraction-free `det`, Sylvester PD, exact `LDL^T`, Hermite matrix `H(f)`), and certified rational `Interval` (`sqrt_iv` Newton/Heron brackets, zero IEEE-754 floats) |
| **Language Frontend** | [`src/lang/`](src/lang/) | Pure-ASCII `.mph` lexer, parser, and deterministic evaluator with hard syntax-floor bans on floats, Trojan-Source bidi Unicode, and escape keywords (`sorry`, `admit`, `axiom`, `unsafe`, `extern`, `eval`, `deprecated`) |
| **Model Allowlist & Prover** | [`src/agent.rs`](src/agent.rs) | Enforces the repo Active Model Allowlist (`Gemini*` & first-party `Morpheus*` models only) and provides the deterministic LCF auto-prover `Morpheus-AutoProver-v0.1` (`by auto`, zero external APIs) |
| **Proof Kernel & Traps** | [`src/kernel.rs`](src/kernel.rs) | Small LCF-style verifier for `theorem`, first-class `refute` (`NEG-*`), and first-class `correspondence` (`C-*`), deterministic `SplitMix64`/`FNV-1a64`/`SHA-256` receipts, and `11/11` adversarial negative controls (incl. `T11_DISALLOWED_MODEL_ALLOWLIST`) |
| **Lean 4.36.0 Compiler** | [`src/lean_emit.rs`](src/lean_emit.rs) | Compiles verified `.mph` modules into standalone Lean 4.36.0 `.lean` certificates (`-DwarningAsError=true -DautoImplicit=false`, `0 sorryAx`, `0 Lean.ofReduceBool`, `#print axioms` per theorem) |

## Verified Proof Corpus (`proofs/`, `69` Proofs)

| Module | Source / Model | Certified Results |
|---|---|---|
| [`hexagon_2612_00134_euler_mascheroni.mph`](proofs/hexagon_2612_00134_euler_mascheroni.mph) | [`hexagon:2612.00134v2`](https://hexagonmath.org/2612.00134v2) · `Gemini 4 Neon` | Aptekarev `n=2,4` exact steps, `NEG-M45` refutation, Sondow `n=3`, Robin `n=10080`, `NEG-M50` DeTemple sign, `p_19/q_19` correspondence |
| [`hexagon_2612_00249_deg8_closure.mph`](proofs/hexagon_2612_00249_deg8_closure.mph) | [`hexagon:2612.00249v1`](https://hexagonmath.org/2612.00249v1) · `Gemini 4 Neon` | `|GL_3(F_2)|=168`, `|AGL_3(2)|=1344`, exact Hermite–Sylvester + Sturm + discriminant for `pohst7`, `f_29737`, `Q(zeta_17)^+`, `Q(zeta_32)^+`, `NEG-M51` non-real refutation |
| [`hexagon_2612_00371_triadic_wreath_nauru.mph`](proofs/hexagon_2612_00371_triadic_wreath_nauru.mph) | [`hexagon:2612.00371`](https://hexagonmath.org/2612.00371) · `Gemini 4 Neon` | `|UTT|=288`, Nauru Ramanujan gap `2 < sqrt(5) < sqrt(8)`, `NEG-M24` refutation, `B_5` Gram `det=25` & `LDL^T` PD |
| [`hexagon_2612_00613_horizon_hs1.mph`](proofs/hexagon_2612_00613_horizon_hs1.mph) | [`hexagon:2612.00613`](https://hexagonmath.org/2612.00613) · `Gemini 4 Neon` | `NEG-W31`/`NEG-W32` refutations, `G1` kinetic wall (`361/39 > 9`), Hopf min-sep `> 0.5176`, `G4` floor & `740/33` bypass, `K4` & MacCullagh `O(eps^4)` correspondences |
| [`morpheus_autoprover_benchmark.mph`](proofs/morpheus_autoprover_benchmark.mph) | `Morpheus-AutoProver-v0.1` (`by auto`) | `9/9` goals across `BigInt`, `Poly`, Hermite–Sylvester, Sturm, `RatMatrix`, `Interval`, `refute`, & `correspondence` synthesized zero-API by first-party `Morpheus-AutoProver-v0.1` |

## Usage

```bash
RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" \
  cargo test --release --manifest-path morpheus/Cargo.toml

RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" \
  cargo run --release --manifest-path morpheus/Cargo.toml -- \
  --self-test --check-dir morpheus/proofs --emit-lean /tmp/morpheus-lean
```
