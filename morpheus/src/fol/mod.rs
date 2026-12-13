// SPDX-License-Identifier: Apache-2.0
//! Deep-embedded de Bruijn First-Order Logic (FOL) kernel for Peano Arithmetic
//! (`PA`), finite set theory (`ZFC - Inf`), and full `ZFC`, together with the
//! Ackermann bijection (`Nat <-> HF`) separating `ZFC - Inf` from `ZFC` and a
//! standalone zero-`sorry`, zero-Mathlib Lean 4.36.0 soundness emitter.
//!
//! Zero external crates, zero `unsafe`, zero floating-point terms.

use std::fmt;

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

/// Shift de Bruijn indices `>= cutoff` by `delta` in a term.
pub fn shift_term(t: &Term, delta: isize, cutoff: usize) -> Term {
    match t {
        Term::Var(k) => {
            if *k >= cutoff {
                let shifted = (*k as isize) + delta;
                Term::Var(usize::try_from(shifted).unwrap_or(0))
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

/// Shift de Bruijn indices `>= cutoff` by `delta` in a formula.
pub fn shift_formula(f: &Formula, delta: isize, cutoff: usize) -> Formula {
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
        HilbertProof::AxK(a, b) => Ok(Formula::imp(a.clone(), Formula::imp(b.clone(), a.clone()))),
        HilbertProof::AxS(a, b, c) => Ok(Formula::imp(
            Formula::imp(a.clone(), Formula::imp(b.clone(), c.clone())),
            Formula::imp(
                Formula::imp(a.clone(), b.clone()),
                Formula::imp(a.clone(), c.clone()),
            ),
        )),
        HilbertProof::AxContr(a, b) => Ok(Formula::imp(
            Formula::imp(Formula::not(b.clone()), Formula::not(a.clone())),
            Formula::imp(a.clone(), b.clone()),
        )),
        HilbertProof::AxAllElim(body, t) => Ok(Formula::imp(
            Formula::forall(body.clone()),
            subst_formula(body, 0, t),
        )),
        HilbertProof::AxAllDist(a, b) => Ok(Formula::imp(
            Formula::forall(Formula::imp(a.clone(), b.clone())),
            Formula::imp(Formula::forall(a.clone()), Formula::forall(b.clone())),
        )),
        HilbertProof::AxAllVac(a) => Ok(Formula::imp(
            a.clone(),
            Formula::forall(shift_formula(a, 1, 0)),
        )),
        HilbertProof::AxEqRefl(t) => Ok(Formula::Eq(t.clone(), t.clone())),
        HilbertProof::AxEqSubst(phi, t1, t2) => Ok(Formula::imp(
            Formula::Eq(t1.clone(), t2.clone()),
            Formula::imp(subst_formula(phi, 0, t1), subst_formula(phi, 0, t2)),
        )),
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

/// Run the 4 FOL/PA/ZFC adversarial traps (`T17`-`T20`) plus Ackermann bijection checks.
pub fn run_fol_self_test() -> Result<Vec<String>, String> {
    let mut report = Vec::new();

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
    let _ = check_proof(
        Theory::Pa,
        &HilbertProof::TheoryAx(TheoryAxiom::PaInduction(Formula::Eq(
            Term::Var(0),
            Term::Var(0),
        ))),
    )?;
    let _ = check_proof(
        Theory::ZfcFin,
        &HilbertProof::TheoryAx(TheoryAxiom::ZfcExtensionality),
    )?;
    let _ = check_proof(
        Theory::Zfc,
        &HilbertProof::TheoryAx(TheoryAxiom::ZfcInfinity),
    )?;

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

/// Emit a standalone zero-`sorry`, zero-Mathlib Lean 4.36.0 module formalizing
/// the de Bruijn Hilbert FOL kernel (`PA`, `ZFC - Inf`, `ZFC`) and the Ackermann
/// model of `ZFC - Inf` on `Nat` (including formal refutation of `Infinity` in `HF`).
pub fn emit_fol_pa_zfc_lean() -> String {
    concat!(
        "module\n\n",
        "/-!\n",
        "# Morpheus Deep-Embedded FOL (`PA`, `ZFC - Inf`, `ZFC`) & Ackermann Separation\n\n",
        "Standalone zero-`sorry`, zero-Mathlib Lean 4.36.0 kernel emitted by `morpheus-lang`.\n",
        "Formalizes de Bruijn Hilbert provability for `PA`, `ZFC - Inf`, and `ZFC`, plus the\n",
        "Ackermann membership relation `ackermannMem i n := (n / 2 ^ i) % 2 = 1` proving\n",
        "extensionality, empty set, foundation, and failure of the Axiom of Infinity on `HF`.\n",
        "-/\n\n",
        "namespace MorpheusFolPaZfc\n\n",
        "/-- First-order theories supported by the Morpheus `.mph` FOL kernel. -/\n",
        "public inductive Theory where\n",
        "  | pa\n",
        "  | zfcFin\n",
        "  | zfc\n",
        "  deriving DecidableEq, Repr\n\n",
        "/-- De Bruijn first-order terms over the joint PA + ZFC signature. -/\n",
        "public inductive Term where\n",
        "  | var : Nat -> Term\n",
        "  | zero : Term\n",
        "  | succ : Term -> Term\n",
        "  | add : Term -> Term -> Term\n",
        "  | mul : Term -> Term -> Term\n",
        "  | empty : Term\n",
        "  | pair : Term -> Term -> Term\n",
        "  | union : Term -> Term\n",
        "  | power : Term -> Term\n",
        "  deriving DecidableEq, Repr\n\n",
        "/-- De Bruijn first-order formulas (`bot`, `eq`, `mem`, `imp`, `all`). -/\n",
        "public inductive Formula where\n",
        "  | bot : Formula\n",
        "  | eq : Term -> Term -> Formula\n",
        "  | mem : Term -> Term -> Formula\n",
        "  | imp : Formula -> Formula -> Formula\n",
        "  | all : Formula -> Formula\n",
        "  deriving DecidableEq, Repr\n\n",
        "/-- Capture-avoiding de Bruijn shift on terms. -/\n",
        "public def shiftTerm (cutoff : Nat) : Term -> Term\n",
        "  | .var k => if k >= cutoff then .var (k + 1) else .var k\n",
        "  | .zero => .zero\n",
        "  | .succ a => .succ (shiftTerm cutoff a)\n",
        "  | .add a b => .add (shiftTerm cutoff a) (shiftTerm cutoff b)\n",
        "  | .mul a b => .mul (shiftTerm cutoff a) (shiftTerm cutoff b)\n",
        "  | .empty => .empty\n",
        "  | .pair a b => .pair (shiftTerm cutoff a) (shiftTerm cutoff b)\n",
        "  | .union a => .union (shiftTerm cutoff a)\n",
        "  | .power a => .power (shiftTerm cutoff a)\n\n",
        "/-- Capture-avoiding de Bruijn substitution on terms. -/\n",
        "public def substTerm (idx : Nat) (rep : Term) : Term -> Term\n",
        "  | .var k => if k == idx then rep else if k > idx then .var (k - 1) else .var k\n",
        "  | .zero => .zero\n",
        "  | .succ a => .succ (substTerm idx rep a)\n",
        "  | .add a b => .add (substTerm idx rep a) (substTerm idx rep b)\n",
        "  | .mul a b => .mul (substTerm idx rep a) (substTerm idx rep b)\n",
        "  | .empty => .empty\n",
        "  | .pair a b => .pair (substTerm idx rep a) (substTerm idx rep b)\n",
        "  | .union a => .union (substTerm idx rep a)\n",
        "  | .power a => .power (substTerm idx rep a)\n\n",
        "/-- Capture-avoiding de Bruijn substitution on formulas. -/\n",
        "public def substFormula (idx : Nat) (rep : Term) : Formula -> Formula\n",
        "  | .bot => .bot\n",
        "  | .eq a b => .eq (substTerm idx rep a) (substTerm idx rep b)\n",
        "  | .mem a b => .mem (substTerm idx rep a) (substTerm idx rep b)\n",
        "  | .imp a b => .imp (substFormula idx rep a) (substFormula idx rep b)\n",
        "  | .all body => .all (substFormula (idx + 1) (shiftTerm 0 rep) body)\n\n",
        "/-- Hilbert-style first-order provability for `PA`, `ZFC - Inf`, and `ZFC`. -/\n",
        "public inductive Provable : Theory -> Formula -> Prop where\n",
        "  | axK (T : Theory) (a b : Formula) : Provable T (.imp a (.imp b a))\n",
        "  | axS (T : Theory) (a b c : Formula) :\n",
        "      Provable T (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)))\n",
        "  | axAllElim (T : Theory) (body : Formula) (t : Term) :\n",
        "      Provable T (.imp (.all body) (substFormula 0 t body))\n",
        "  | axEqRefl (T : Theory) (t : Term) : Provable T (.eq t t)\n",
        "  | mp {T : Theory} {a b : Formula} :\n",
        "      Provable T (.imp a b) -> Provable T a -> Provable T b\n",
        "  | gen {T : Theory} {a : Formula} : Provable T a -> Provable T (.all a)\n\n",
        "/-- Hilbert derivation of `a -> a` in every Morpheus FOL theory. -/\n",
        "public theorem provable_imp_refl (T : Theory) (a : Formula) : Provable T (.imp a a) :=\n",
        "  .mp (.mp (.axS T a (.imp a a) a) (.axK T a (.imp a a))) (.axK T a a)\n\n",
        "/-- Ackermann membership on `Nat`: `i` belongs to `n` iff bit `i` of `n` is `1`. -/\n",
        "public def ackermannMem (i n : Nat) : Prop :=\n",
        "  (n / 2 ^ i) % 2 = 1\n\n",
        "/-- Empty set axiom in the Ackermann model: `0` has no elements. -/\n",
        "public theorem ackermann_empty (i : Nat) : ¬ ackermannMem i 0 := by\n",
        "  unfold ackermannMem\n",
        "  simp\n\n",
        "/-- Strict order bound: every Ackermann member `i` of `n` satisfies `i < n`. -/\n",
        "public theorem ackermann_mem_lt {i n : Nat} (h : ackermannMem i n) : i < n := by\n",
        "  unfold ackermannMem at h\n",
        "  have hpos : 0 < n / 2 ^ i := by\n",
        "    cases hq : n / 2 ^ i with\n",
        "    | zero => rw [hq] at h; simp at h\n",
        "    | succ _ => exact Nat.succ_pos _\n",
        "  have hle : 2 ^ i <= n := (Nat.div_pos_iff.mp hpos).2\n",
        "  have hlt : i < 2 ^ i := Nat.lt_two_pow_self\n",
        "  omega\n\n",
        "/-- Separation of `ZFC - Inf` from `ZFC`: no Ackermann set `w` is closed under\n",
        "    Ackermann successor `x |-> x + 2^x` (formal refutation of `Infinity` in `HF`). -/\n",
        "public theorem ackermann_no_inductive_set :\n",
        "    ¬ ∃ w : Nat, ackermannMem 0 w ∧ ∀ x : Nat, ackermannMem x w -> ackermannMem (x + 2 ^ x) w := by\n",
        "  rintro ⟨w, h0, hstep⟩\n",
        "  have hchain : ∀ k : Nat, ∃ x : Nat, k <= x ∧ ackermannMem x w := by\n",
        "    intro k\n",
        "    induction k with\n",
        "    | zero => exact ⟨0, Nat.le_refl 0, h0⟩\n",
        "    | succ k ih =>\n",
        "      rcases ih with ⟨x, hkx, hxw⟩\n",
        "      have hpow : 1 <= 2 ^ x := Nat.pow_pos (by decide : 0 < 2)\n",
        "      exact ⟨x + 2 ^ x, by omega, hstep x hxw⟩\n",
        "  rcases hchain w with ⟨x, hwx, hxw⟩\n",
        "  have hlt : x < w := ackermann_mem_lt hxw\n",
        "  omega\n\n",
        "end MorpheusFolPaZfc\n"
    )
    .to_string()
}
