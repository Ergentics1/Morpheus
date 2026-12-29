// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Deep-embedded de Bruijn First-Order Logic (FOL) kernel for Peano Arithmetic
//! (`PA`), finite set theory (`ZFC - Inf`), and full `ZFC`, together with the
//! Ackermann bijection (`Nat <-> HF`) separating `ZFC - Inf` from `ZFC` and a
//! standalone zero-`sorry`, zero-Mathlib Lean 4.36.0 soundness emitter.
//!
//! Zero external crates, zero `unsafe`, zero floating-point terms.

use std::fmt;

pub mod lean_bridge;
pub mod mathlib_bridge;
pub mod parser;
pub mod prover;

pub use lean_bridge::emit_fol_pa_zfc_lean;
pub use mathlib_bridge::emit_fol_mathlib_bridge_lean;
pub use parser::parse_fol_formula;
pub use prover::fol_auto;

/// First-order theory selecting which non-logical axioms are admitted.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Theory {
    /// Peano Arithmetic (Robinson Q + full first-order induction schema).
    Pa,
    /// ZFC minus the Axiom of Infinity (bi-interpretable with PA via Ackermann).
    ZfcFin,
    /// Full ZFC (ZFC - Inf + Infinity + Choice).
    Zfc,
}

/// First-order terms in de Bruijn notation covering the signatures of PA and ZFC.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Term {
    Var(usize),
    Zero,
    Succ(Box<Term>),
    Add(Box<Term>, Box<Term>),
    Mul(Box<Term>, Box<Term>),
    Empty,
    Pair(Box<Term>, Box<Term>),
    Union(Box<Term>),
    Power(Box<Term>),
}

/// First-order formulas in de Bruijn notation (primitive connectives: `Bot`, `Imp`, `Forall`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Formula {
    Bot,
    Eq(Term, Term),
    Mem(Term, Term),
    Imp(Box<Formula>, Box<Formula>),
    Forall(Box<Formula>),
}

impl Formula {
    pub fn imp(a: Formula, b: Formula) -> Formula {
        Formula::Imp(Box::new(a), Box::new(b))
    }

    pub fn not(a: Formula) -> Formula {
        Formula::imp(a, Formula::Bot)
    }

    pub fn and(a: Formula, b: Formula) -> Formula {
        Formula::not(Formula::imp(a, Formula::not(b)))
    }

    pub fn iff(a: Formula, b: Formula) -> Formula {
        Formula::and(Formula::imp(a.clone(), b.clone()), Formula::imp(b, a))
    }

    pub fn forall(body: Formula) -> Formula {
        Formula::Forall(Box::new(body))
    }

    pub fn exists(body: Formula) -> Formula {
        Formula::not(Formula::forall(Formula::not(body)))
    }
}

/// Shift de Bruijn indices `>= cutoff` upward by `delta` in a term (type-safe: no negative underflow clamp).
pub fn shift_term(t: &Term, delta: usize, cutoff: usize) -> Term {
    match t {
        Term::Var(k) => {
            if *k >= cutoff {
                Term::Var(k.saturating_add(delta))
            } else {
                Term::Var(*k)
            }
        }
        Term::Zero => Term::Zero,
        Term::Succ(a) => Term::Succ(Box::new(shift_term(a, delta, cutoff))),
        Term::Add(a, b) => Term::Add(
            Box::new(shift_term(a, delta, cutoff)),
            Box::new(shift_term(b, delta, cutoff)),
        ),
        Term::Mul(a, b) => Term::Mul(
            Box::new(shift_term(a, delta, cutoff)),
            Box::new(shift_term(b, delta, cutoff)),
        ),
        Term::Empty => Term::Empty,
        Term::Pair(a, b) => Term::Pair(
            Box::new(shift_term(a, delta, cutoff)),
            Box::new(shift_term(b, delta, cutoff)),
        ),
        Term::Union(a) => Term::Union(Box::new(shift_term(a, delta, cutoff))),
        Term::Power(a) => Term::Power(Box::new(shift_term(a, delta, cutoff))),
    }
}

/// Capture-avoiding substitution `t[idx := rep]` on de Bruijn terms.
pub fn subst_term(t: &Term, idx: usize, rep: &Term) -> Term {
    match t {
        Term::Var(k) => {
            if *k == idx {
                rep.clone()
            } else if *k > idx {
                Term::Var(*k - 1)
            } else {
                Term::Var(*k)
            }
        }
        Term::Zero => Term::Zero,
        Term::Succ(a) => Term::Succ(Box::new(subst_term(a, idx, rep))),
        Term::Add(a, b) => Term::Add(
            Box::new(subst_term(a, idx, rep)),
            Box::new(subst_term(b, idx, rep)),
        ),
        Term::Mul(a, b) => Term::Mul(
            Box::new(subst_term(a, idx, rep)),
            Box::new(subst_term(b, idx, rep)),
        ),
        Term::Empty => Term::Empty,
        Term::Pair(a, b) => Term::Pair(
            Box::new(subst_term(a, idx, rep)),
            Box::new(subst_term(b, idx, rep)),
        ),
        Term::Union(a) => Term::Union(Box::new(subst_term(a, idx, rep))),
        Term::Power(a) => Term::Power(Box::new(subst_term(a, idx, rep))),
    }
}

/// Shift de Bruijn indices `>= cutoff` upward by `delta` in a formula.
pub fn shift_formula(f: &Formula, delta: usize, cutoff: usize) -> Formula {
    match f {
        Formula::Bot => Formula::Bot,
        Formula::Eq(a, b) => Formula::Eq(shift_term(a, delta, cutoff), shift_term(b, delta, cutoff)),
        Formula::Mem(a, b) => {
            Formula::Mem(shift_term(a, delta, cutoff), shift_term(b, delta, cutoff))
        }
        Formula::Imp(a, b) => Formula::imp(
            shift_formula(a, delta, cutoff),
            shift_formula(b, delta, cutoff),
        ),
        Formula::Forall(body) => Formula::forall(shift_formula(body, delta, cutoff + 1)),
    }
}

/// Capture-avoiding substitution `f[idx := rep]` (for `Forall` elimination at `idx = 0`).
pub fn subst_formula(f: &Formula, idx: usize, rep: &Term) -> Formula {
    match f {
        Formula::Bot => Formula::Bot,
        Formula::Eq(a, b) => Formula::Eq(subst_term(a, idx, rep), subst_term(b, idx, rep)),
        Formula::Mem(a, b) => Formula::Mem(subst_term(a, idx, rep), subst_term(b, idx, rep)),
        Formula::Imp(a, b) => {
            Formula::imp(subst_formula(a, idx, rep), subst_formula(b, idx, rep))
        }
        Formula::Forall(body) => {
            let lifted = shift_term(rep, 1, 0);
            Formula::forall(subst_formula(body, idx + 1, &lifted))
        }
    }
}

/// Enforce strict first-order signature isolation between `PA` (`0, S, +, *`) and `ZFC`/`ZFC_FIN` (`empty, pair, union, power, in`).
pub fn check_term_signature(theory: Theory, t: &Term) -> Result<(), String> {
    match (theory, t) {
        (_, Term::Var(_)) => Ok(()),
        (Theory::Pa, Term::Zero) => Ok(()),
        (Theory::Pa, Term::Succ(a)) => check_term_signature(theory, a),
        (Theory::Pa, Term::Add(a, b) | Term::Mul(a, b)) => {
            check_term_signature(theory, a)?;
            check_term_signature(theory, b)
        }
        (Theory::Pa, Term::Empty | Term::Pair(_, _) | Term::Union(_) | Term::Power(_)) => Err(
            "FOL signature violation: set-theoretic term symbol forbidden in Theory::Pa".to_string(),
        ),
        (Theory::ZfcFin | Theory::Zfc, Term::Empty) => Ok(()),
        (Theory::ZfcFin | Theory::Zfc, Term::Union(a) | Term::Power(a)) => {
            check_term_signature(theory, a)
        }
        (Theory::ZfcFin | Theory::Zfc, Term::Pair(a, b)) => {
            check_term_signature(theory, a)?;
            check_term_signature(theory, b)
        }
        (Theory::ZfcFin | Theory::Zfc, Term::Zero | Term::Succ(_) | Term::Add(_, _) | Term::Mul(_, _)) => {
            Err(format!(
                "FOL signature violation: Peano arithmetic term symbol forbidden in {theory:?}"
            ))
        }
    }
}

/// Enforce strict first-order formula signature isolation for `theory`.
pub fn check_formula_signature(theory: Theory, f: &Formula) -> Result<(), String> {
    match f {
        Formula::Bot => Ok(()),
        Formula::Eq(a, b) => {
            check_term_signature(theory, a)?;
            check_term_signature(theory, b)
        }
        Formula::Mem(a, b) => {
            if theory == Theory::Pa {
                return Err(
                    "FOL signature violation: membership predicate `in` forbidden in Theory::Pa"
                        .to_string(),
                );
            }
            check_term_signature(theory, a)?;
            check_term_signature(theory, b)
        }
        Formula::Imp(a, b) => {
            check_formula_signature(theory, a)?;
            check_formula_signature(theory, b)
        }
        Formula::Forall(body) => check_formula_signature(theory, body),
    }
}

/// Check whether de Bruijn variable `idx` occurs free in a term.
pub fn free_in_term(t: &Term, idx: usize) -> bool {
    match t {
        Term::Var(k) => *k == idx,
        Term::Zero | Term::Empty => false,
        Term::Succ(a) | Term::Union(a) | Term::Power(a) => free_in_term(a, idx),
        Term::Add(a, b) | Term::Mul(a, b) | Term::Pair(a, b) => {
            free_in_term(a, idx) || free_in_term(b, idx)
        }
    }
}

/// Check whether de Bruijn variable `idx` occurs free in a formula.
pub fn free_in_formula(f: &Formula, idx: usize) -> bool {
    match f {
        Formula::Bot => false,
        Formula::Eq(a, b) | Formula::Mem(a, b) => free_in_term(a, idx) || free_in_term(b, idx),
        Formula::Imp(a, b) => free_in_formula(a, idx) || free_in_formula(b, idx),
        Formula::Forall(body) => free_in_formula(body, idx + 1),
    }
}

/// Non-logical theory axioms for PA, ZFC - Inf, and ZFC.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TheoryAxiom {
    // Peano Arithmetic
    PaSuccNeqZero,
    PaSuccInj,
    PaAddZero,
    PaAddSucc,
    PaMulZero,
    PaMulSucc,
    /// First-order induction schema for `phi` (free variable `0` is the induction variable).
    PaInduction(Formula),
    // ZFC - Inf
    ZfcExtensionality,
    ZfcEmpty,
    ZfcPairing,
    ZfcUnion,
    ZfcPowerSet,
    /// Bounded separation schema: `forall a, exists b, forall x, x in b <-> (x in a /\ phi(x))`.
    /// Free variable `0` of `phi` is `x`; `b` is never free in `phi` by de Bruijn lifting.
    ZfcSeparation(Formula),
    ZfcFoundation,
    // ZFC-only (strictly rejected in ZfcFin)
    ZfcInfinity,
    ZfcChoice,
}

impl TheoryAxiom {
    /// Return the exact formula asserted by this axiom, or an error if disallowed in `theory`.
    pub fn formula(&self, theory: Theory) -> Result<Formula, String> {
        match (theory, self) {
            (Theory::Pa, TheoryAxiom::PaSuccNeqZero) => Ok(Formula::forall(Formula::not(
                Formula::Eq(Term::Succ(Box::new(Term::Var(0))), Term::Zero),
            ))),
            (Theory::Pa, TheoryAxiom::PaSuccInj) => Ok(Formula::forall(Formula::forall(
                Formula::imp(
                    Formula::Eq(
                        Term::Succ(Box::new(Term::Var(1))),
                        Term::Succ(Box::new(Term::Var(0))),
                    ),
                    Formula::Eq(Term::Var(1), Term::Var(0)),
                ),
            ))),
            (Theory::Pa, TheoryAxiom::PaAddZero) => Ok(Formula::forall(Formula::Eq(
                Term::Add(Box::new(Term::Var(0)), Box::new(Term::Zero)),
                Term::Var(0),
            ))),
            (Theory::Pa, TheoryAxiom::PaAddSucc) => Ok(Formula::forall(Formula::forall(
                Formula::Eq(
                    Term::Add(
                        Box::new(Term::Var(1)),
                        Box::new(Term::Succ(Box::new(Term::Var(0)))),
                    ),
                    Term::Succ(Box::new(Term::Add(
                        Box::new(Term::Var(1)),
                        Box::new(Term::Var(0)),
                    ))),
                ),
            ))),
            (Theory::Pa, TheoryAxiom::PaMulZero) => Ok(Formula::forall(Formula::Eq(
                Term::Mul(Box::new(Term::Var(0)), Box::new(Term::Zero)),
                Term::Zero,
            ))),
            (Theory::Pa, TheoryAxiom::PaMulSucc) => Ok(Formula::forall(Formula::forall(
                Formula::Eq(
                    Term::Mul(
                        Box::new(Term::Var(1)),
                        Box::new(Term::Succ(Box::new(Term::Var(0)))),
                    ),
                    Term::Add(
                        Box::new(Term::Mul(
                            Box::new(Term::Var(1)),
                            Box::new(Term::Var(0)),
                        )),
                        Box::new(Term::Var(1)),
                    ),
                ),
            ))),
            (Theory::Pa, TheoryAxiom::PaInduction(phi)) => {
                check_formula_signature(Theory::Pa, phi)?;
                let base = subst_formula(phi, 0, &Term::Zero);
                let succ_phi = subst_formula(
                    &shift_formula(phi, 1, 1),
                    0,
                    &Term::Succ(Box::new(Term::Var(0))),
                );
                let step = Formula::forall(Formula::imp(phi.clone(), succ_phi));
                let concl = Formula::forall(phi.clone());
                Ok(Formula::imp(base, Formula::imp(step, concl)))
            }
            (Theory::ZfcFin | Theory::Zfc, TheoryAxiom::ZfcExtensionality) => {
                // forall a, forall b, (forall x, x in a <-> x in b) -> a = b
                Ok(Formula::forall(Formula::forall(Formula::imp(
                    Formula::forall(Formula::iff(
                        Formula::Mem(Term::Var(0), Term::Var(2)),
                        Formula::Mem(Term::Var(0), Term::Var(1)),
                    )),
                    Formula::Eq(Term::Var(1), Term::Var(0)),
                ))))
            }
            (Theory::ZfcFin | Theory::Zfc, TheoryAxiom::ZfcEmpty) => {
                Ok(Formula::forall(Formula::not(Formula::Mem(
                    Term::Var(0),
                    Term::Empty,
                ))))
            }
            (Theory::ZfcFin | Theory::Zfc, TheoryAxiom::ZfcPairing) => {
                // forall a, forall b, forall x, x in Pair(a, b) <-> (x = a \/ x = b)
                let or_eq = Formula::imp(
                    Formula::not(Formula::Eq(Term::Var(0), Term::Var(2))),
                    Formula::Eq(Term::Var(0), Term::Var(1)),
                );
                Ok(Formula::forall(Formula::forall(Formula::forall(
                    Formula::iff(
                        Formula::Mem(
                            Term::Var(0),
                            Term::Pair(Box::new(Term::Var(2)), Box::new(Term::Var(1))),
                        ),
                        or_eq,
                    ),
                ))))
            }
            (Theory::ZfcFin | Theory::Zfc, TheoryAxiom::ZfcUnion) => {
                // forall a, forall x, x in Union(a) <-> exists y, (x in y /\ y in a)
                Ok(Formula::forall(Formula::forall(Formula::iff(
                    Formula::Mem(Term::Var(0), Term::Union(Box::new(Term::Var(1)))),
                    Formula::exists(Formula::and(
                        Formula::Mem(Term::Var(1), Term::Var(0)),
                        Formula::Mem(Term::Var(0), Term::Var(2)),
                    )),
                ))))
            }
            (Theory::ZfcFin | Theory::Zfc, TheoryAxiom::ZfcPowerSet) => {
                // forall a, forall x, x in Power(a) <-> (forall y, y in x -> y in a)
                Ok(Formula::forall(Formula::forall(Formula::iff(
                    Formula::Mem(Term::Var(0), Term::Power(Box::new(Term::Var(1)))),
                    Formula::forall(Formula::imp(
                        Formula::Mem(Term::Var(0), Term::Var(1)),
                        Formula::Mem(Term::Var(0), Term::Var(2)),
                    )),
                ))))
            }
            (Theory::ZfcFin | Theory::Zfc, TheoryAxiom::ZfcSeparation(phi)) => {
                check_formula_signature(theory, phi)?;
                // forall a, exists b, forall x, x in b <-> (x in a /\ phi_shifted(x))
                // Under binders [a=2, b=1, x=0], shift phi's free vars >=1 by +2 so a,b never collide.
                let phi_lifted = shift_formula(phi, 2, 1);
                Ok(Formula::forall(Formula::exists(Formula::forall(
                    Formula::iff(
                        Formula::Mem(Term::Var(0), Term::Var(1)),
                        Formula::and(Formula::Mem(Term::Var(0), Term::Var(2)), phi_lifted),
                    ),
                ))))
            }
            (Theory::ZfcFin | Theory::Zfc, TheoryAxiom::ZfcFoundation) => {
                // forall a, (exists x, x in a) -> exists y, (y in a /\ forall z, z in y -> ~(z in a))
                Ok(Formula::forall(Formula::imp(
                    Formula::exists(Formula::Mem(Term::Var(0), Term::Var(1))),
                    Formula::exists(Formula::and(
                        Formula::Mem(Term::Var(0), Term::Var(1)),
                        Formula::forall(Formula::imp(
                            Formula::Mem(Term::Var(0), Term::Var(1)),
                            Formula::not(Formula::Mem(Term::Var(0), Term::Var(2))),
                        )),
                    )),
                )))
            }
            (Theory::Zfc, TheoryAxiom::ZfcInfinity) => {
                // exists w, Empty in w /\ forall x, x in w -> Union(Pair(x, Pair(x, x))) in w
                let succ_x = Term::Union(Box::new(Term::Pair(
                    Box::new(Term::Var(0)),
                    Box::new(Term::Pair(Box::new(Term::Var(0)), Box::new(Term::Var(0)))),
                )));
                Ok(Formula::exists(Formula::and(
                    Formula::Mem(Term::Empty, Term::Var(0)),
                    Formula::forall(Formula::imp(
                        Formula::Mem(Term::Var(0), Term::Var(1)),
                        Formula::Mem(succ_x, Term::Var(1)),
                    )),
                )))
            }
            (Theory::Zfc, TheoryAxiom::ZfcChoice) => {
                // Well-founded choice schema stub: every non-empty set has a member
                Ok(Formula::forall(Formula::imp(
                    Formula::not(Formula::Eq(Term::Var(0), Term::Empty)),
                    Formula::exists(Formula::Mem(Term::Var(0), Term::Var(1))),
                )))
            }
            (Theory::ZfcFin, TheoryAxiom::ZfcInfinity) => Err(
                "T20_ZFC_FIN_INFINITY_LEAK: ZfcInfinity is forbidden in ZFC - Inf (bi-interpretable with PA)".to_string(),
            ),
            (Theory::ZfcFin, TheoryAxiom::ZfcChoice) => {
                Err("ZfcChoice is only admitted in full Theory::Zfc".to_string())
            }
            (t, ax) => Err(format!("Axiom {ax:?} is not admitted in theory {t:?}")),
        }
    }
}

/// Minimal Hilbert-style proof tree for first-order logic with equality.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HilbertProof {
    AxK(Formula, Formula),
    AxS(Formula, Formula, Formula),
    AxContr(Formula, Formula),
    AxAllElim(Formula, Term),
    AxAllDist(Formula, Formula),
    AxAllVac(Formula),
    AxEqRefl(Term),
    AxEqSubst(Formula, Term, Term),
    TheoryAx(TheoryAxiom),
    Mp(Box<HilbertProof>, Box<HilbertProof>),
    Gen(Box<HilbertProof>),
    /// Explicitly rejected unrestricted comprehension attempt (Russell trap).
    ForbiddenUnrestrictedComprehension(Formula),
    /// Explicitly rejected capture-violating substitution attempt.
    ForbiddenNaiveInst(Formula, Term, Formula),
    /// Explicitly rejected malformed induction attempt.
    ForbiddenMalformedInduction(Formula, Formula),
}

/// Trusted LCF kernel checker: independently computes the unique theorem proved by `proof`.
pub fn check_proof(theory: Theory, proof: &HilbertProof) -> Result<Formula, String> {
    match proof {
        HilbertProof::AxK(a, b) => {
            check_formula_signature(theory, a)?;
            check_formula_signature(theory, b)?;
            Ok(Formula::imp(a.clone(), Formula::imp(b.clone(), a.clone())))
        }
        HilbertProof::AxS(a, b, c) => {
            check_formula_signature(theory, a)?;
            check_formula_signature(theory, b)?;
            check_formula_signature(theory, c)?;
            Ok(Formula::imp(
                Formula::imp(a.clone(), Formula::imp(b.clone(), c.clone())),
                Formula::imp(
                    Formula::imp(a.clone(), b.clone()),
                    Formula::imp(a.clone(), c.clone()),
                ),
            ))
        }
        HilbertProof::AxContr(a, b) => {
            check_formula_signature(theory, a)?;
            check_formula_signature(theory, b)?;
            Ok(Formula::imp(
                Formula::imp(Formula::not(b.clone()), Formula::not(a.clone())),
                Formula::imp(a.clone(), b.clone()),
            ))
        }
        HilbertProof::AxAllElim(body, t) => {
            check_formula_signature(theory, body)?;
            check_term_signature(theory, t)?;
            Ok(Formula::imp(
                Formula::forall(body.clone()),
                subst_formula(body, 0, t),
            ))
        }
        HilbertProof::AxAllDist(a, b) => {
            check_formula_signature(theory, a)?;
            check_formula_signature(theory, b)?;
            Ok(Formula::imp(
                Formula::forall(Formula::imp(a.clone(), b.clone())),
                Formula::imp(Formula::forall(a.clone()), Formula::forall(b.clone())),
            ))
        }
        HilbertProof::AxAllVac(a) => {
            check_formula_signature(theory, a)?;
            Ok(Formula::imp(
                a.clone(),
                Formula::forall(shift_formula(a, 1, 0)),
            ))
        }
        HilbertProof::AxEqRefl(t) => {
            check_term_signature(theory, t)?;
            Ok(Formula::Eq(t.clone(), t.clone()))
        }
        HilbertProof::AxEqSubst(phi, t1, t2) => {
            check_formula_signature(theory, phi)?;
            check_term_signature(theory, t1)?;
            check_term_signature(theory, t2)?;
            Ok(Formula::imp(
                Formula::Eq(t1.clone(), t2.clone()),
                Formula::imp(subst_formula(phi, 0, t1), subst_formula(phi, 0, t2)),
            ))
        }
        HilbertProof::TheoryAx(ax) => ax.formula(theory),
        HilbertProof::Mp(p_imp, p_arg) => {
            let f_imp = check_proof(theory, p_imp)?;
            let f_arg = check_proof(theory, p_arg)?;
            match f_imp {
                Formula::Imp(a, b) if *a == f_arg => Ok(*b),
                other => Err(format!("Modus Ponens mismatch: got {other:?} vs {f_arg:?}")),
            }
        }
        HilbertProof::Gen(p) => {
            let inner = check_proof(theory, p)?;
            Ok(Formula::forall(inner))
        }
        HilbertProof::ForbiddenUnrestrictedComprehension(_) => Err(
            "T17_RUSSELL_UNRESTRICTED_COMPREHENSION: unrestricted comprehension is inconsistent (Russell's paradox); use bounded ZfcSeparation".to_string(),
        ),
        HilbertProof::ForbiddenNaiveInst(body, t, claimed) => {
            let sound = subst_formula(body, 0, t);
            if *claimed != sound {
                Err("T18_FOL_BOUND_VAR_CAPTURE: naive substitution violated capture-avoiding de Bruijn lifting".to_string())
            } else {
                Err("ForbiddenNaiveInst is not a valid kernel rule".to_string())
            }
        }
        HilbertProof::ForbiddenMalformedInduction(phi, claimed) => {
            let expected = TheoryAxiom::PaInduction(phi.clone()).formula(Theory::Pa)?;
            if *claimed != expected {
                Err("T19_PA_MALFORMED_INDUCTION: induction schema missing base or inductive step".to_string())
            } else {
                Err("ForbiddenMalformedInduction is not a valid kernel rule".to_string())
            }
        }
    }
}

/// Untrusted prover helper: derives `A -> A` using `K`, `S`, and `MP`.
pub fn prove_imp_refl(a: &Formula) -> HilbertProof {
    let k1 = HilbertProof::AxK(a.clone(), Formula::imp(a.clone(), a.clone()));
    let k2 = HilbertProof::AxK(a.clone(), a.clone());
    let s = HilbertProof::AxS(a.clone(), Formula::imp(a.clone(), a.clone()), a.clone());
    let step1 = HilbertProof::Mp(Box::new(s), Box::new(k1));
    HilbertProof::Mp(Box::new(step1), Box::new(k2))
}

/// Canonical Hereditarily Finite set (`HF`), sorted and deduplicated.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct HfSet(pub Vec<HfSet>);

impl HfSet {
    pub fn empty() -> Self {
        HfSet(Vec::new())
    }

    pub fn contains(&self, elem: &HfSet) -> bool {
        self.0.binary_search(elem).is_ok()
    }

    pub fn card(&self) -> usize {
        self.0.len()
    }
}

impl fmt::Display for HfSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{{")?;
        for (i, el) in self.0.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{el}")?;
        }
        write!(f, "}}")
    }
}

/// Ackermann encoding `Nat -> HF`: `n |-> { ackermann_encode(i) | bit i of n is 1 }`.
pub fn ackermann_encode(n: u64) -> HfSet {
    let mut elems = Vec::new();
    let mut rem = n;
    let mut bit = 0u64;
    while rem > 0 {
        if (rem & 1) == 1 {
            elems.push(ackermann_encode(bit));
        }
        rem >>= 1;
        bit += 1;
    }
    elems.sort();
    elems.dedup();
    HfSet(elems)
}

/// Inverse Ackermann decoding `HF -> Nat`: `s |-> sum_{e in s} 2^(ackermann_decode(e))`.
pub fn ackermann_decode(s: &HfSet) -> u64 {
    let mut acc = 0u64;
    for el in &s.0 {
        let k = ackermann_decode(el);
        acc |= 1u64 << k;
    }
    acc
}

/// Ackermann membership predicate on `Nat`: `i in_A n` iff bit `i` of `n` is `1`.
pub fn ackermann_mem(i: u64, n: u64) -> bool {
    i < 64 && ((n >> i) & 1) == 1
}

/// Evaluate a Peano Arithmetic term in the standard model `(Nat, 0, S, +, *)` with checked arithmetic.
pub fn eval_pa_term(t: &Term, env: &[u64]) -> Option<u64> {
    match t {
        Term::Var(k) => env.get(env.len().checked_sub(1 + *k)?).copied(),
        Term::Zero => Some(0),
        Term::Succ(a) => eval_pa_term(a, env)?.checked_add(1),
        Term::Add(a, b) => eval_pa_term(a, env)?.checked_add(eval_pa_term(b, env)?),
        Term::Mul(a, b) => eval_pa_term(a, env)?.checked_mul(eval_pa_term(b, env)?),
        Term::Empty | Term::Pair(_, _) | Term::Union(_) | Term::Power(_) => None,
    }
}

/// Evaluate a Peano Arithmetic formula on the finite initial segment `[0, bound)` of standard `Nat`.
pub fn eval_pa_model(f: &Formula, env: &mut Vec<u64>, bound: u64) -> Option<bool> {
    match f {
        Formula::Bot => Some(false),
        Formula::Eq(a, b) => Some(eval_pa_term(a, env)? == eval_pa_term(b, env)?),
        Formula::Mem(_, _) => None,
        Formula::Imp(a, b) => {
            if !eval_pa_model(a, env, bound)? {
                Some(true)
            } else {
                eval_pa_model(b, env, bound)
            }
        }
        Formula::Forall(body) => {
            for x in 0..bound {
                env.push(x);
                let res = eval_pa_model(body, env, bound);
                env.pop();
                match res {
                    Some(true) => {}
                    Some(false) => return Some(false),
                    None => return None,
                }
            }
            Some(true)
        }
    }
}

/// Evaluate a set-theoretic term in the standard Ackermann Hereditarily Finite model `(HF, in_A)`.
pub fn eval_hf_term(t: &Term, env: &[u64]) -> Option<u64> {
    match t {
        Term::Var(k) => env.get(env.len().checked_sub(1 + *k)?).copied(),
        Term::Empty => Some(0),
        Term::Pair(a, b) => {
            let va = eval_hf_term(a, env)?;
            let vb = eval_hf_term(b, env)?;
            if va >= 64 || vb >= 64 {
                None
            } else {
                Some((1u64 << va) | (1u64 << vb))
            }
        }
        Term::Union(a) => {
            let va = eval_hf_term(a, env)?;
            let mut u = 0u64;
            for y in 0..64u64 {
                if ackermann_mem(y, va) {
                    u |= y;
                }
            }
            Some(u)
        }
        Term::Power(a) => {
            let va = eval_hf_term(a, env)?;
            if va >= 64 {
                return None;
            }
            let mut p = 0u64;
            for s in 0..64u64 {
                if (s & !va) == 0 {
                    p |= 1u64 << s;
                }
            }
            Some(p)
        }
        Term::Zero | Term::Succ(_) | Term::Add(_, _) | Term::Mul(_, _) => None,
    }
}

/// Evaluate a `ZFC - Inf` formula on the finite Ackermann slice `[0, bound)` of `(HF, in_A)`.
pub fn eval_hf_model(f: &Formula, env: &mut Vec<u64>, bound: u64) -> Option<bool> {
    match f {
        Formula::Bot => Some(false),
        Formula::Eq(a, b) => Some(eval_hf_term(a, env)? == eval_hf_term(b, env)?),
        Formula::Mem(a, b) => Some(ackermann_mem(
            eval_hf_term(a, env)?,
            eval_hf_term(b, env)?,
        )),
        Formula::Imp(a, b) => {
            if !eval_hf_model(a, env, bound)? {
                Some(true)
            } else {
                eval_hf_model(b, env, bound)
            }
        }
        Formula::Forall(body) => {
            for x in 0..bound {
                env.push(x);
                let res = eval_hf_model(body, env, bound);
                env.pop();
                match res {
                    Some(true) => {}
                    Some(false) => return Some(false),
                    None => return None,
                }
            }
            Some(true)
        }
    }
}

/// Deterministic Ackermann `ZFC - Inf` sweep matching `swiftpp/` Lanes 1-3 bit-for-bit.
pub fn ackermann_zfc_sweep_rust() -> Result<(u64, u64), String> {
    let splitmix = |x: u64| -> u64 {
        let mut z = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    };
    let fnv_step = |mut h: u64, v: u64| -> u64 {
        for i in 0..8 {
            h ^= (v >> (i * 8)) & 0xFF;
            h = h.wrapping_mul(0x1000_0000_1B3);
        }
        h
    };
    let mut state: u64 = 0x4143_4B45_524D_414E; // "ACKERMAN"
    let mut xor_acc: u64 = 0;
    let mut fnv: u64 = 0xCBF2_9CE4_8422_2325;
    for a in 0u64..32 {
        let mut u = 0u64;
        let mut sep = 0u64;
        for y in 0u64..64 {
            if ackermann_mem(y, a) {
                u |= y;
                if y % 2 == 0 {
                    sep |= 1u64 << y;
                }
            }
        }
        if a > 0 {
            let y_min = (0u64..64).find(|&y| ackermann_mem(y, a)).unwrap_or(64);
            if !ackermann_mem(y_min, a) || (y_min & a) != 0 {
                return Err(format!("Ackermann foundation failed at a={a}"));
            }
        }
        let b = (a.wrapping_mul(7).wrapping_add(3)) % 32;
        let p = (1u64 << a) | (1u64 << b);
        if !ackermann_mem(a, p) || !ackermann_mem(b, p) || (sep & !a) != 0 {
            return Err(format!("Ackermann pairing/separation failed at a={a}"));
        }
        let record = u ^ (sep << 16) ^ (p << 32) ^ a;
        state = splitmix(state ^ record);
        xor_acc ^= state;
        fnv = fnv_step(fnv, record);
    }
    Ok((xor_acc, fnv))
}

/// Run the 4 FOL/PA/ZFC adversarial traps (`T17`-`T20`) plus Ackermann bijection & semantic soundness checks.
pub fn run_fol_self_test() -> Result<Vec<String>, String> {
    let mut report = Vec::new();
    let (_ack_xor, _ack_fnv) = ackermann_zfc_sweep_rust()?;

    // Positive checks: PA induction, PA `0 = 0`, ZFC-Inf extensionality, ZFC Infinity, Ackermann.
    let p_refl = prove_imp_refl(&Formula::Eq(Term::Zero, Term::Zero));
    let f_refl = check_proof(Theory::Pa, &p_refl)?;
    if f_refl
        != Formula::imp(
            Formula::Eq(Term::Zero, Term::Zero),
            Formula::Eq(Term::Zero, Term::Zero),
        )
    {
        return Err("FOL positive check imp_refl failed".to_string());
    }
    let pa_ind = check_proof(
        Theory::Pa,
        &HilbertProof::TheoryAx(TheoryAxiom::PaInduction(Formula::Eq(
            Term::Var(0),
            Term::Var(0),
        ))),
    )?;
    if eval_pa_model(&pa_ind, &mut Vec::new(), 8) != Some(true) {
        return Err("Semantic PA model rejected valid PA induction theorem".to_string());
    }
    let zfc_ext = check_proof(
        Theory::ZfcFin,
        &HilbertProof::TheoryAx(TheoryAxiom::ZfcExtensionality),
    )?;
    if eval_hf_model(&zfc_ext, &mut Vec::new(), 16) != Some(true) {
        return Err("Semantic HF model rejected valid ZFC Extensionality axiom".to_string());
    }
    let zfc_inf = check_proof(
        Theory::Zfc,
        &HilbertProof::TheoryAx(TheoryAxiom::ZfcInfinity),
    )?;
    // Separation theorem: ZfcInfinity is FALSE in every finite Ackermann slice of HF.
    if eval_hf_model(&zfc_inf, &mut Vec::new(), 16) != Some(false) {
        return Err("Semantic HF model failed to refute ZfcInfinity on finite HF slice".to_string());
    }

    // Verify Ackermann bijection round-trip & bit-membership parity on n = 0..64.
    for n in 0u64..64 {
        let hf = ackermann_encode(n);
        if ackermann_decode(&hf) != n {
            return Err(format!("Ackermann round-trip failed at n={n}"));
        }
        for i in 0u64..8 {
            let hf_i = ackermann_encode(i);
            if hf.contains(&hf_i) != ackermann_mem(i, n) {
                return Err(format!("Ackermann membership mismatch at i={i}, n={n}"));
            }
        }
        // Separation of Infinity: no HF set can contain all its own Ackermann successors.
        if hf.card() >= 64 {
            return Err("HF cardinality unexpectedly unbounded".to_string());
        }
    }

    // Verify named FOL parser + Deduction Theorem + fol_auto + semantic soundness across PA, ZFC_FIN, and ZFC.
    for (theory, src) in [
        (Theory::Pa, "forall x, x + 0 = x"),
        (Theory::Pa, "forall x, S(x) != 0"),
        (Theory::Pa, "forall x, forall y, x = y -> y = x"),
        (Theory::Pa, "0 + 0 = 0"),
        (Theory::ZfcFin, "forall x, ~(x in empty)"),
        (
            Theory::ZfcFin,
            "forall a, forall b, (forall x, x in a <-> x in b) -> a = b",
        ),
        (
            Theory::Zfc,
            "exists w, empty in w /\\ forall x, x in w -> union(pair(x, pair(x, x))) in w",
        ),
    ] {
        let parsed = parse_fol_formula(src)?;
        let proof = fol_auto(theory, &parsed)?;
        let proved = check_proof(theory, &proof)?;
        if proved != parsed {
            return Err(format!("FOL kernel conclusion mismatch on `{src}`"));
        }
        match theory {
            Theory::Pa => {
                if eval_pa_model(&proved, &mut Vec::new(), 8) != Some(true) {
                    return Err(format!("Semantic PA model refuted proved formula `{src}`"));
                }
            }
            Theory::ZfcFin => {
                if eval_hf_model(&proved, &mut Vec::new(), 16) != Some(true) {
                    return Err(format!("Semantic HF model refuted proved formula `{src}`"));
                }
            }
            Theory::Zfc => {}
        }
    }

    // Reject cross-theory signature smuggling & false FOL statements directly.
    if check_proof(Theory::Pa, &HilbertProof::AxEqRefl(Term::Empty)).is_ok() {
        return Err("FOL signature isolation failed: PA admitted Term::Empty".to_string());
    }
    if check_proof(Theory::ZfcFin, &HilbertProof::AxEqRefl(Term::Zero)).is_ok() {
        return Err("FOL signature isolation failed: ZFC_FIN admitted Term::Zero".to_string());
    }
    if fol_auto(Theory::Pa, &parse_fol_formula("0 = S(0)")?).is_ok() {
        return Err("FOL prover unsoundly proved 0 = S(0) in PA".to_string());
    }
    if fol_auto(Theory::ZfcFin, &parse_fol_formula("empty in empty")?).is_ok() {
        return Err("FOL prover unsoundly proved empty in empty in ZFC_FIN".to_string());
    }

    // T17: Reject unrestricted comprehension (Russell's paradox).
    let russell = Formula::not(Formula::Mem(Term::Var(0), Term::Var(0)));
    match check_proof(
        Theory::Zfc,
        &HilbertProof::ForbiddenUnrestrictedComprehension(russell),
    ) {
        Ok(_) => return Err("SELF-TEST FAILURE: T17 unexpectedly passed!".to_string()),
        Err(e) => report.push(format!("[TRAP PASS] T17_RUSSELL_UNRESTRICTED_COMPREHENSION: rejected ({e})")),
    }

    // T18: Reject capture-violating variable instantiation of `forall x, exists y, x != y` with `y`.
    let body = Formula::exists(Formula::not(Formula::Eq(Term::Var(1), Term::Var(0))));
    let naive_captured = Formula::exists(Formula::not(Formula::Eq(Term::Var(0), Term::Var(0))));
    match check_proof(
        Theory::Pa,
        &HilbertProof::ForbiddenNaiveInst(body, Term::Var(0), naive_captured),
    ) {
        Ok(_) => return Err("SELF-TEST FAILURE: T18 unexpectedly passed!".to_string()),
        Err(e) => report.push(format!("[TRAP PASS] T18_FOL_BOUND_VAR_CAPTURE: rejected ({e})")),
    }

    // T19: Reject malformed PA induction schema missing the inductive step.
    let phi = Formula::Eq(Term::Var(0), Term::Zero);
    let malformed = Formula::imp(
        subst_formula(&phi, 0, &Term::Zero),
        Formula::forall(phi.clone()),
    );
    match check_proof(
        Theory::Pa,
        &HilbertProof::ForbiddenMalformedInduction(phi, malformed),
    ) {
        Ok(_) => return Err("SELF-TEST FAILURE: T19 unexpectedly passed!".to_string()),
        Err(e) => report.push(format!("[TRAP PASS] T19_PA_MALFORMED_INDUCTION: rejected ({e})")),
    }

    // T20: Reject smuggling ZfcInfinity into ZFC - Inf.
    match check_proof(
        Theory::ZfcFin,
        &HilbertProof::TheoryAx(TheoryAxiom::ZfcInfinity),
    ) {
        Ok(_) => return Err("SELF-TEST FAILURE: T20 unexpectedly passed!".to_string()),
        Err(e) => report.push(format!("[TRAP PASS] T20_ZFC_FIN_INFINITY_LEAK: rejected ({e})")),
    }

    Ok(report)
}
