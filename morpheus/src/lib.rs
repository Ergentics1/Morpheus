// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
#![forbid(unsafe_code)]
#![forbid(deprecated)]
#![forbid(non_ascii_idents)]

//! First-party Apache-2.0 Morpheus mathematical proof language (`.mph`).
//!
//! Zero external crates, zero `unsafe`, zero floating-point proof terms:
//! - `math`: arbitrary-precision `BigInt`, canonical `BigRat`, `Q[x]` `Poly`
//!   (Euclidean GCD + exact Sturm real-root count), `RatMatrix` (Bareiss det,
//!   Sylvester PD, `LDL^T`, Hermite `H(f)`), and certified rational `Interval`.
//! - `lang`: strict pure-ASCII `.mph` lexer/parser/evaluator banning floats,
//!   Trojan-Source bidi/tag Unicode, prompt-injection directives, and escape keywords.
//! - `prover`: untrusted first-party `Morpheus-AutoProver-v0.4` synthesis portfolio
//!   (Farkas linear arithmetic, Exact Polynomial Ideal Membership, Rational SOS / Putinar Ideal /
//!   Positivstellensatz / Artin Hilbert-17th, Universal Rational-Function Clearing incl. rational
//!   hypotheses, polynomial / rational telescoping / rational geometric summation & modular
//!   periodicity induction, Bezout coprimality, irrational sqrt descent).
//! - `fol`: deep-embedded de Bruijn Hilbert FOL kernel for `PA`, `ZFC - Inf`, and `ZFC`,
//!   Ackermann bijection (`Nat <-> HF`), and standalone Lean 4.36.0 soundness emitter.
//! - `kernel`: small LCF-style proof verifier, deterministic receipts, `46/46` traps.
//! - `datacite`: zero-crate DataCite Schema 4.5 drift guard (`DC01`–`DC07`) & deterministic emitter.
//! - `intake`: native `.mph` zero-trust formal assistant & paper intake/edit engine (`MPH-I1`–`MPH-I6`).
//! - `zfc_fuzz`: fast ZFC (`ZFC - Inf`) Ackermann HF & pure-math Red/Blue dual fuzzer.
//! - `lean_emit`: standalone zero-`sorry`, zero-Mathlib Lean 4.36.0 exporter.

pub mod agent;
pub mod datacite;
pub mod fol;
pub mod intake;
pub mod kernel;
pub mod lang;
pub mod lean_emit;
pub mod math;
pub mod prover;
pub mod zfc_fuzz;
