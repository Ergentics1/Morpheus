// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Untrusted first-order proof synthesis (`fol_auto`) and Deduction Theorem
//! compiler for the Morpheus de Bruijn Hilbert kernel (`PA`, `ZFC - Inf`, `ZFC`).
//!
//! Every proof returned by this module is independently re-verified by the
//! trusted `crate::fol::check_proof` LCF kernel before acceptance.

use super::{
    Formula, HilbertProof, Term, Theory, TheoryAxiom, check_proof, free_in_formula,
    prove_imp_refl, shift_formula, subst_formula,
};

/// Proof tree that may reference a single local hypothesis `Hyp`.
#[derive(Debug, Clone)]
pub enum AssumedProof {
    Hyp,
    Closed(HilbertProof),
    Mp(Box<AssumedProof>, Box<AssumedProof>),
}

/// Constructive Deduction Theorem: transforms a derivation of `B` under hypothesis `A`
/// into a closed Hilbert proof of `A -> B` using `K`, `S`, and `MP`.
pub fn deduction_theorem(hyp: &Formula, proof: &AssumedProof) -> Result<HilbertProof, String> {
    match proof {
        AssumedProof::Hyp => Ok(prove_imp_refl(hyp)),
        AssumedProof::Closed(p) => {
            let concl = infer_closed_formula(p)?;
            let k = HilbertProof::AxK(concl, hyp.clone());
            Ok(HilbertProof::Mp(Box::new(k), Box::new(p.clone())))
        }
        AssumedProof::Mp(p_imp, p_arg) => {
            let d_imp = deduction_theorem(hyp, p_imp)?;
            let d_arg = deduction_theorem(hyp, p_arg)?;
            let f_imp = infer_closed_formula(&d_imp)?;
            let (a_form, b_form) = match f_imp {
                Formula::Imp(_, rhs) => match *rhs {
                    Formula::Imp(a, b) => (*a, *b),
                    other => {
                        return Err(format!(
                            "Deduction theorem MP expected implication RHS, got {other:?}"
                        ));
                    }
                },
                other => {
                    return Err(format!(
                        "Deduction theorem MP expected implication, got {other:?}"
                    ));
                }
            };
            let s = HilbertProof::AxS(hyp.clone(), a_form, b_form);
            let step1 = HilbertProof::Mp(Box::new(s), Box::new(d_imp));
            Ok(HilbertProof::Mp(Box::new(step1), Box::new(d_arg)))
        }
    }
}

/// Helper to read the conclusion formula of a closed proof without selecting a theory.
fn infer_closed_formula(proof: &HilbertProof) -> Result<Formula, String> {
    if let Ok(f) = check_proof(Theory::Pa, proof) {
        return Ok(f);
    }
    if let Ok(f) = check_proof(Theory::Zfc, proof) {
        return Ok(f);
    }
    Err("Cannot infer formula from invalid closed proof".to_string())
}

/// Derive `t1 = t2 -> t2 = t1` (equality symmetry) from `AxEqRefl` + `AxEqSubst`.
pub fn prove_eq_symm(t1: &Term, t2: &Term) -> HilbertProof {
    // phi(v0) := (v0 = t1_lifted); subst(phi, 0, t1) = (t1 = t1), subst(phi, 0, t2) = (t2 = t1)
    let phi = Formula::Eq(Term::Var(0), super::shift_term(t1, 1, 0));
    let eq_subst = HilbertProof::AxEqSubst(phi, t1.clone(), t2.clone());
    let refl = HilbertProof::AxEqRefl(t1.clone());
    let h = Formula::Eq(t1.clone(), t2.clone());
    let body = AssumedProof::Mp(
        Box::new(AssumedProof::Mp(
            Box::new(AssumedProof::Closed(eq_subst)),
            Box::new(AssumedProof::Hyp),
        )),
        Box::new(AssumedProof::Closed(refl)),
    );
    deduction_theorem(&h, &body).unwrap_or_else(|_| prove_imp_refl(&h))
}

/// Derive `(A -> B) -> ((B -> C) -> (A -> C))` via nested Deduction Theorem.
pub fn prove_imp_trans(a: &Formula, b: &Formula, c: &Formula) -> Result<HilbertProof, String> {
    let ab = Formula::imp(a.clone(), b.clone());
    let bc = Formula::imp(b.clone(), c.clone());
    // Under A, (A -> B) and (B -> C) yield C; build directly with S and K.
    // K: (B -> C) -> (A -> (B -> C))
    // S: (A -> (B -> C)) -> ((A -> B) -> (A -> C))
    let k_bc = HilbertProof::AxK(bc.clone(), a.clone());
    let s_abc = HilbertProof::AxS(a.clone(), b.clone(), c.clone());
    // Under hyp `ab`, prove `(bc -> (a -> c))`:
    // Under hyp `bc`, we have `a -> (b -> c)` via `MP(k_bc, bc)`,
    // then `MP(s_abc, a -> (b -> c))` gives `(a -> b) -> (a -> c)`.
    let inner_a_to_bc = AssumedProof::Mp(
        Box::new(AssumedProof::Closed(k_bc)),
        Box::new(AssumedProof::Hyp),
    );
    let inner_ab_to_ac = AssumedProof::Mp(
        Box::new(AssumedProof::Closed(s_abc)),
        Box::new(inner_a_to_bc),
    );
    let bc_to_ab_to_ac = deduction_theorem(&bc, &inner_ab_to_ac)?;
    // Flip arguments `(bc -> (ab -> ac))` to `(ab -> (bc -> ac))` via Deduction Theorem.
    let ac = Formula::imp(a.clone(), c.clone());
    let bc_to_ac = Formula::imp(bc.clone(), ac.clone());
    let s_flip = HilbertProof::AxS(bc.clone(), ab.clone(), ac);
    let k_ab_under_bc = HilbertProof::AxK(ab.clone(), bc.clone());
    let under_ab = AssumedProof::Mp(
        Box::new(AssumedProof::Closed(HilbertProof::Mp(
            Box::new(s_flip),
            Box::new(bc_to_ab_to_ac),
        ))),
        Box::new(AssumedProof::Mp(
            Box::new(AssumedProof::Closed(k_ab_under_bc)),
            Box::new(AssumedProof::Hyp),
        )),
    );
    let _ = bc_to_ac;
    deduction_theorem(&ab, &under_ab)
}

/// Try matching `goal` directly against an axiom of `theory` or a 1-step instantiation.
fn try_theory_axiom(theory: Theory, goal: &Formula) -> Option<HilbertProof> {
    let candidates: &[TheoryAxiom] = match theory {
        Theory::Pa => &[
            TheoryAxiom::PaSuccNeqZero,
            TheoryAxiom::PaSuccInj,
            TheoryAxiom::PaAddZero,
            TheoryAxiom::PaAddSucc,
            TheoryAxiom::PaMulZero,
            TheoryAxiom::PaMulSucc,
        ],
        Theory::ZfcFin => &[
            TheoryAxiom::ZfcExtensionality,
            TheoryAxiom::ZfcEmpty,
            TheoryAxiom::ZfcPairing,
            TheoryAxiom::ZfcUnion,
            TheoryAxiom::ZfcPowerSet,
            TheoryAxiom::ZfcFoundation,
        ],
        Theory::Zfc => &[
            TheoryAxiom::ZfcExtensionality,
            TheoryAxiom::ZfcEmpty,
            TheoryAxiom::ZfcPairing,
            TheoryAxiom::ZfcUnion,
            TheoryAxiom::ZfcPowerSet,
            TheoryAxiom::ZfcFoundation,
            TheoryAxiom::ZfcInfinity,
            TheoryAxiom::ZfcChoice,
        ],
    };

    for ax in candidates {
        if let Ok(f) = ax.formula(theory) {
            if f == *goal {
                return Some(HilbertProof::TheoryAx(ax.clone()));
            }
            // Try 1-step universal instantiation `forall x, body(x) |- body(t)` for ground terms
            if let Formula::Forall(body) = &f {
                for ground in [
                    Term::Zero,
                    Term::Succ(Box::new(Term::Zero)),
                    Term::Empty,
                    Term::Var(0),
                ] {
                    if subst_formula(body, 0, &ground) == *goal {
                        let elim = HilbertProof::AxAllElim((**body).clone(), ground);
                        return Some(HilbertProof::Mp(
                            Box::new(elim),
                            Box::new(HilbertProof::TheoryAx(ax.clone())),
                        ));
                    }
                }
            }
        }
    }
    None
}

/// Untrusted first-order prover `fol_auto`: synthesizes a Hilbert proof for `goal` in `theory`
/// and verifies it with the trusted `check_proof` kernel before returning.
pub fn fol_auto(theory: Theory, goal: &Formula) -> Result<HilbertProof, String> {
    let proof = synthesize(theory, goal, 0)?;
    let proved = check_proof(theory, &proof)?;
    if proved != *goal {
        return Err(format!(
            "fol_auto kernel mismatch: proved {proved:?} != goal {goal:?}"
        ));
    }
    Ok(proof)
}

fn synthesize(theory: Theory, goal: &Formula, depth: usize) -> Result<HilbertProof, String> {
    if depth > 6 {
        return Err("fol_auto depth limit exceeded".to_string());
    }

    if let Some(p) = try_theory_axiom(theory, goal) {
        return Ok(p);
    }

    match goal {
        Formula::Eq(a, b) if a == b => Ok(HilbertProof::AxEqRefl(a.clone())),
        Formula::Imp(a, b) if a == b => Ok(prove_imp_refl(a)),
        Formula::Imp(a, b) => {
            // Check K: A -> (B -> A)
            if let Formula::Imp(b1, a2) = b.as_ref()
                && a == a2
            {
                return Ok(HilbertProof::AxK((**a).clone(), (**b1).clone()));
            }
            // Check equality symmetry: t1 = t2 -> t2 = t1
            if let (Formula::Eq(t1, t2), Formula::Eq(s1, s2)) = (a.as_ref(), b.as_ref())
                && t1 == s2
                && t2 == s1
            {
                return Ok(prove_eq_symm(t1, t2));
            }
            // Check transitivity: (A -> B) -> ((B -> C) -> (A -> C))
            if let (Formula::Imp(a1, b1), Formula::Imp(bc, ac)) = (a.as_ref(), b.as_ref())
                && let (Formula::Imp(b2, c1), Formula::Imp(a2, c2)) = (bc.as_ref(), ac.as_ref())
                && a1 == a2
                && b1 == b2
                && c1 == c2
            {
                return prove_imp_trans(a1, b1, c1);
            }
            // Check vacuous generalization: A -> forall (shift A 1 0)
            if let Formula::Forall(inner) = b.as_ref()
                && **inner == shift_formula(a, 1, 0)
                && !free_in_formula(inner, 0)
            {
                return Ok(HilbertProof::AxAllVac((**a).clone()));
            }
            // If RHS is independently provable, apply K + MP.
            if let Ok(pb) = synthesize(theory, b, depth + 1) {
                let k = HilbertProof::AxK((**b).clone(), (**a).clone());
                return Ok(HilbertProof::Mp(Box::new(k), Box::new(pb)));
            }
            Err(format!("fol_auto cannot derive implication {goal:?} in {theory:?}"))
        }
        Formula::Forall(body) => {
            let inner = synthesize(theory, body, depth + 1)?;
            Ok(HilbertProof::Gen(Box::new(inner)))
        }
        _ => Err(format!("fol_auto cannot derive {goal:?} in {theory:?}")),
    }
}
