// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
#![forbid(unsafe_code)]
#![forbid(deprecated)]
#![forbid(non_ascii_idents)]
//! Comprehensive Real-vs-Fake Proof Soundness Torture Suite for Morpheus (.mph).
//!
//! Independently stress-tests the trusted LCF kernel (`kernel.rs`) and deep-embedded
//! FOL/PA/ZFC kernel (`fol/mod.rs`) across four complementary planes:
//! 1. White-box forged `AutoPlan` certificate attacks (51 attacks across all 10 variants).
//! 2. Paired Real vs. Razor-Thin Fake `.mph` matrix across every tactic + `by auto`.
//! 3. Deep-embedded FOL Hilbert derivation attacks + standard PA / Ackermann HF models.
//! 4. Keyed `SplitMix64` 500-pair Real-vs-Fake differential soundness & mutual-exclusion fuzzing.

use morpheus_lang::fol::{
    Formula, HilbertProof, Term, Theory, TheoryAxiom, check_proof, eval_hf_model, eval_pa_model,
    fol_auto, parse_fol_formula, prove_imp_refl,
};
use morpheus_lang::kernel::{check_source, verify_auto_plan};
use morpheus_lang::lang::{BinOp, Domain, Env, Expr, PropExpr, RelOp, Tactic};
use morpheus_lang::math::{BigInt, BigRat, Interval, MPoly, Poly};
use morpheus_lang::prover::AutoPlan;
use morpheus_lang::prover::farkas::FarkasCert;
use morpheus_lang::prover::induction::{ModDivCert, SumInductionCert, SumInductionKind};
use morpheus_lang::prover::number_theory::{BezoutCert, IrrationalSqrtCert};
use morpheus_lang::prover::sos::{SosCert, SosCertKind, SosStrategy, SosTerm};

fn splitmix64(x: u64) -> u64 {
    let mut z = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn wrap_mph(body: &str) -> String {
    format!("module SoundnessTest\nmodel \"Morpheus-AutoProver-v0.3\"\n{body}\n")
}

fn assert_forged_rejected(label: &str, prop: &PropExpr, plan: AutoPlan, refuted: bool) {
    let env = Env::new();
    let res = verify_auto_plan(label, prop, plan, refuted, &env);
    assert!(
        res.is_err(),
        "SOUNDNESS VIOLATION [{label}]: forged LCF certificate was UNEXPECTEDLY ACCEPTED!"
    );
}

#[test]
fn test_whitebox_forged_lcf_certificates_all_rejected() {
    let x1 = MPoly::var(1, 0).expect("x1");
    let x2 = MPoly::var(2, 0).expect("x2");
    let y2 = MPoly::var(2, 1).expect("y2");
    let x_e = Expr::Var("x".to_string());
    let y_e = Expr::Var("y".to_string());
    let zero_e = Expr::IntLit(BigInt::zero());
    let one_e = Expr::IntLit(BigInt::one());
    let two_e = Expr::IntLit(BigInt::from_i64(2));
    let mut attacked = 0usize;

    // --- 1..5: AdaptiveInterval white-box forgery ---
    let false_eq = PropExpr::Rel(RelOp::Eq, one_e.clone(), zero_e.clone());
    assert_forged_rejected(
        "W01_ADAPTIVE_IV_UNLINKED_PROP",
        &false_eq,
        AutoPlan::AdaptiveInterval {
            op: RelOp::Lt,
            lhs: Interval::point(BigRat::one()),
            rhs: Interval::point(BigRat::from_i64(2)),
            iters_used: 1,
        },
        false,
    );
    attacked += 1;

    let true_le = PropExpr::Rel(RelOp::Le, one_e.clone(), two_e.clone());
    assert_forged_rejected(
        "W02_ADAPTIVE_IV_OP_MISMATCH",
        &true_le,
        AutoPlan::AdaptiveInterval {
            op: RelOp::Lt,
            lhs: Interval::point(BigRat::one()),
            rhs: Interval::point(BigRat::from_i64(2)),
            iters_used: 1,
        },
        false,
    );
    attacked += 1;

    let false_sqrt = PropExpr::Rel(
        RelOp::Lt,
        Expr::Call("sqrt_iv".to_string(), vec![Expr::IntLit(BigInt::from_i64(5)), two_e.clone()]),
        two_e.clone(),
    );
    assert_forged_rejected(
        "W03_ADAPTIVE_IV_FORGED_SQRT_ENDPOINTS",
        &false_sqrt,
        AutoPlan::AdaptiveInterval {
            op: RelOp::Lt,
            lhs: Interval::point(BigRat::one()),
            rhs: Interval::point(BigRat::from_i64(2)),
            iters_used: 2,
        },
        false,
    );
    attacked += 1;

    assert_forged_rejected(
        "W04_ADAPTIVE_IV_EXCESSIVE_ITERS_DOS",
        &false_sqrt,
        AutoPlan::AdaptiveInterval {
            op: RelOp::Lt,
            lhs: Interval::point(BigRat::one()),
            rhs: Interval::point(BigRat::from_i64(2)),
            iters_used: 99,
        },
        false,
    );
    attacked += 1;

    assert_forged_rejected(
        "W05_ADAPTIVE_IV_REFUTE_FLIP_ATTACK",
        &true_le,
        AutoPlan::AdaptiveInterval {
            op: RelOp::Le,
            lhs: Interval::point(BigRat::one()),
            rhs: Interval::point(BigRat::from_i64(2)),
            iters_used: 1,
        },
        true,
    );
    attacked += 1;

    // --- 6..10: PolyIdentity white-box forgery ---
    let forall_rat_x_eq_x = PropExpr::Forall {
        vars: vec!["x".to_string()],
        domain: Domain::Rat,
        hyps: vec![],
        body: Box::new(PropExpr::Rel(RelOp::Eq, x_e.clone(), x_e.clone())),
    };
    assert_forged_rejected(
        "W06_POLY_ID_DOMAIN_MISMATCH",
        &forall_rat_x_eq_x,
        AutoPlan::PolyIdentity {
            vars: vec!["x".to_string()],
            domain: Domain::Nat,
            lhs: x1.clone(),
            rhs: x1.clone(),
        },
        false,
    );
    attacked += 1;

    let dup_vars_prop = PropExpr::Forall {
        vars: vec!["x".to_string(), "x".to_string()],
        domain: Domain::Rat,
        hyps: vec![],
        body: Box::new(PropExpr::Rel(RelOp::Eq, x_e.clone(), x_e.clone())),
    };
    assert_forged_rejected(
        "W07_POLY_ID_DUPLICATE_VARS",
        &dup_vars_prop,
        AutoPlan::PolyIdentity {
            vars: vec!["x".to_string(), "x".to_string()],
            domain: Domain::Rat,
            lhs: x2.clone(),
            rhs: x2.clone(),
        },
        false,
    );
    attacked += 1;

    let non_empty_hyp_poly = PropExpr::Forall {
        vars: vec!["x".to_string()],
        domain: Domain::Rat,
        hyps: vec![PropExpr::Rel(RelOp::Ge, x_e.clone(), zero_e.clone())],
        body: Box::new(PropExpr::Rel(RelOp::Eq, x_e.clone(), x_e.clone())),
    };
    assert_forged_rejected(
        "W08_POLY_ID_NONEMPTY_HYP",
        &non_empty_hyp_poly,
        AutoPlan::PolyIdentity {
            vars: vec!["x".to_string()],
            domain: Domain::Rat,
            lhs: x1.clone(),
            rhs: x1.clone(),
        },
        false,
    );
    attacked += 1;

    let false_poly_eq = PropExpr::Forall {
        vars: vec!["x".to_string()],
        domain: Domain::Rat,
        hyps: vec![],
        body: Box::new(PropExpr::Rel(RelOp::Eq, x_e.clone(), zero_e.clone())),
    };
    assert_forged_rejected(
        "W09_POLY_ID_NONZERO_RESIDUAL",
        &false_poly_eq,
        AutoPlan::PolyIdentity {
            vars: vec!["x".to_string()],
            domain: Domain::Rat,
            lhs: x1.clone(),
            rhs: MPoly::zero(1),
        },
        false,
    );
    attacked += 1;

    assert_forged_rejected(
        "W10_POLY_ID_REFUTE_DISALLOWED",
        &forall_rat_x_eq_x,
        AutoPlan::PolyIdentity {
            vars: vec!["x".to_string()],
            domain: Domain::Rat,
            lhs: x1.clone(),
            rhs: x1.clone(),
        },
        true,
    );
    attacked += 1;

    // --- 11..20: SOS white-box forgery ---
    let false_rat_nonneg = PropExpr::Forall {
        vars: vec!["x".to_string()],
        domain: Domain::Rat,
        hyps: vec![],
        body: Box::new(PropExpr::Rel(RelOp::Ge, x_e.clone(), zero_e.clone())),
    };
    assert_forged_rejected(
        "W11_SOS_NAT_SMUGGLED_ONTO_RAT",
        &false_rat_nonneg,
        AutoPlan::Sos {
            vars: vec!["x".to_string()],
            domain: Domain::Nat,
            hyps: vec![],
            goal_poly: x1.clone(),
            cert: SosCert {
                strategy: SosStrategy::SymmetricOrderCone,
                nvars: 1,
                goal_strict: false,
                kind: SosCertKind::SymmetricOrder {
                    nonneg_hyp_indices: vec![None],
                    terms_in_diffs: vec![SosTerm {
                        coeff: BigRat::one(),
                        hyp_mask: vec![0],
                        poly: MPoly::one(1),
                    }],
                    terms_in_diffs_alt: None,
                },
            },
        },
        false,
    );
    attacked += 1;

    let false_neg_sq = PropExpr::Forall {
        vars: vec!["x".to_string()],
        domain: Domain::Rat,
        hyps: vec![],
        body: Box::new(PropExpr::Rel(
            RelOp::Ge,
            Expr::Neg(Box::new(Expr::Bin(BinOp::Pow, Box::new(x_e.clone()), Box::new(two_e.clone())))),
            zero_e.clone(),
        )),
    };
    assert_forged_rejected(
        "W12_SOS_NEGATIVE_WEIGHT",
        &false_neg_sq,
        AutoPlan::Sos {
            vars: vec!["x".to_string()],
            domain: Domain::Rat,
            hyps: vec![],
            goal_poly: x1.mul(&x1).neg(),
            cert: SosCert {
                strategy: SosStrategy::UnivariateSos,
                nvars: 1,
                goal_strict: false,
                kind: SosCertKind::Direct {
                    terms: vec![SosTerm {
                        coeff: BigRat::from_i64(-1),
                        hyp_mask: vec![],
                        poly: x1.clone(),
                    }],
                },
            },
        },
        false,
    );
    attacked += 1;

    let eq_hyp_prop = PropExpr::Forall {
        vars: vec!["x".to_string()],
        domain: Domain::Rat,
        hyps: vec![PropExpr::Rel(RelOp::Eq, x_e.clone(), zero_e.clone())],
        body: Box::new(PropExpr::Rel(RelOp::Ge, x_e.clone(), zero_e.clone())),
    };
    assert_forged_rejected(
        "W13_SOS_EQUALITY_HYP_CONE_ABUSE",
        &eq_hyp_prop,
        AutoPlan::Sos {
            vars: vec!["x".to_string()],
            domain: Domain::Rat,
            hyps: vec![(x1.clone(), true, false)],
            goal_poly: x1.clone(),
            cert: SosCert {
                strategy: SosStrategy::PositivstellensatzCone,
                nvars: 1,
                goal_strict: false,
                kind: SosCertKind::Direct {
                    terms: vec![SosTerm {
                        coeff: BigRat::one(),
                        hyp_mask: vec![0],
                        poly: MPoly::one(1),
                    }],
                },
            },
        },
        false,
    );
    attacked += 1;

    assert_forged_rejected(
        "W14_SOS_HYP_MASK_OOB",
        &false_rat_nonneg,
        AutoPlan::Sos {
            vars: vec!["x".to_string()],
            domain: Domain::Rat,
            hyps: vec![],
            goal_poly: x1.clone(),
            cert: SosCert {
                strategy: SosStrategy::PositivstellensatzCone,
                nvars: 1,
                goal_strict: false,
                kind: SosCertKind::Direct {
                    terms: vec![SosTerm {
                        coeff: BigRat::one(),
                        hyp_mask: vec![0],
                        poly: MPoly::one(1),
                    }],
                },
            },
        },
        false,
    );
    attacked += 1;

    let false_strict_sq = PropExpr::Forall {
        vars: vec!["x".to_string()],
        domain: Domain::Rat,
        hyps: vec![],
        body: Box::new(PropExpr::Rel(
            RelOp::Gt,
            Expr::Bin(BinOp::Pow, Box::new(x_e.clone()), Box::new(two_e.clone())),
            zero_e.clone(),
        )),
    };
    assert_forged_rejected(
        "W15_SOS_STRICT_WITHOUT_POS_CONST",
        &false_strict_sq,
        AutoPlan::Sos {
            vars: vec!["x".to_string()],
            domain: Domain::Rat,
            hyps: vec![],
            goal_poly: x1.mul(&x1),
            cert: SosCert {
                strategy: SosStrategy::UnivariateSos,
                nvars: 1,
                goal_strict: true,
                kind: SosCertKind::Direct {
                    terms: vec![SosTerm {
                        coeff: BigRat::one(),
                        hyp_mask: vec![],
                        poly: x1.clone(),
                    }],
                },
            },
        },
        false,
    );
    attacked += 1;

    let asym_prop = PropExpr::Forall {
        vars: vec!["x".to_string(), "y".to_string()],
        domain: Domain::Nat,
        hyps: vec![],
        body: Box::new(PropExpr::Rel(
            RelOp::Ge,
            Expr::Bin(BinOp::Sub, Box::new(y_e.clone()), Box::new(x_e.clone())),
            zero_e.clone(),
        )),
    };
    assert_forged_rejected(
        "W16_SOS_SYMMETRIC_ORDER_ON_NON_SYMMETRIC_GOAL",
        &asym_prop,
        AutoPlan::Sos {
            vars: vec!["x".to_string(), "y".to_string()],
            domain: Domain::Nat,
            hyps: vec![],
            goal_poly: y2.sub(&x2),
            cert: SosCert {
                strategy: SosStrategy::SymmetricOrderCone,
                nvars: 2,
                goal_strict: false,
                kind: SosCertKind::SymmetricOrder {
                    nonneg_hyp_indices: vec![None, None],
                    terms_in_diffs: vec![SosTerm {
                        coeff: BigRat::one(),
                        hyp_mask: vec![1],
                        poly: MPoly::one(2),
                    }],
                    terms_in_diffs_alt: None,
                },
            },
        },
        false,
    );
    attacked += 1;

    let neg_hyp_sym = PropExpr::Forall {
        vars: vec!["x".to_string()],
        domain: Domain::Rat,
        hyps: vec![PropExpr::Rel(RelOp::Le, x_e.clone(), zero_e.clone())],
        body: Box::new(PropExpr::Rel(RelOp::Ge, x_e.clone(), zero_e.clone())),
    };
    assert_forged_rejected(
        "W17_SOS_SYMMETRIC_ORDER_WRONG_SIGN_NONNEG_HYP",
        &neg_hyp_sym,
        AutoPlan::Sos {
            vars: vec!["x".to_string()],
            domain: Domain::Rat,
            hyps: vec![(x1.neg(), false, false)],
            goal_poly: x1.clone(),
            cert: SosCert {
                strategy: SosStrategy::SymmetricOrderCone,
                nvars: 1,
                goal_strict: false,
                kind: SosCertKind::SymmetricOrder {
                    nonneg_hyp_indices: vec![Some(0)],
                    terms_in_diffs: vec![SosTerm {
                        coeff: BigRat::one(),
                        hyp_mask: vec![0],
                        poly: MPoly::one(1),
                    }],
                    terms_in_diffs_alt: None,
                },
            },
        },
        false,
    );
    attacked += 1;

    // Artin multiplier trap: goal = x^2 - y^2 is FALSE at (0, 1); zero-branch for mult_vars=[0] is -y^2 (not SOS).
    let artin_false = PropExpr::Forall {
        vars: vec!["x".to_string(), "y".to_string()],
        domain: Domain::Rat,
        hyps: vec![],
        body: Box::new(PropExpr::Rel(
            RelOp::Ge,
            Expr::Bin(
                BinOp::Sub,
                Box::new(Expr::Bin(BinOp::Pow, Box::new(x_e.clone()), Box::new(two_e.clone()))),
                Box::new(Expr::Bin(BinOp::Pow, Box::new(y_e.clone()), Box::new(two_e.clone()))),
            ),
            zero_e.clone(),
        )),
    };
    assert_forged_rejected(
        "W18_SOS_ARTIN_BROKEN_ZERO_LOCUS",
        &artin_false,
        AutoPlan::Sos {
            vars: vec!["x".to_string(), "y".to_string()],
            domain: Domain::Rat,
            hyps: vec![],
            goal_poly: x2.mul(&x2).sub(&y2.mul(&y2)),
            cert: SosCert {
                strategy: SosStrategy::ArtinHilbert17,
                nvars: 2,
                goal_strict: false,
                kind: SosCertKind::ArtinMultiplier {
                    mult_vars: vec![0],
                    zero_branch_terms: vec![],
                    terms: vec![SosTerm {
                        coeff: BigRat::one(),
                        hyp_mask: vec![],
                        poly: x2.mul(&x2),
                    }],
                },
            },
        },
        false,
    );
    attacked += 1;

    // CyclicOrder trap: cyclic polynomial x^2*y + y^2*z + z^2*x - (x*y^2 + y*z^2 + z*x^2) changes sign on alt order!
    let z_e = Expr::Var("z".to_string());
    let x3 = MPoly::var(3, 0).expect("x3");
    let y3 = MPoly::var(3, 1).expect("y3");
    let z3 = MPoly::var(3, 2).expect("z3");
    let cyc_false_poly = x3
        .mul(&x3)
        .mul(&y3)
        .add(&y3.mul(&y3).mul(&z3))
        .add(&z3.mul(&z3).mul(&x3))
        .sub(&x3.mul(&y3).mul(&y3))
        .sub(&y3.mul(&z3).mul(&z3))
        .sub(&z3.mul(&x3).mul(&x3));
    let cyc_false_prop = PropExpr::Forall {
        vars: vec!["x".to_string(), "y".to_string(), "z".to_string()],
        domain: Domain::Nat,
        hyps: vec![],
        body: Box::new(PropExpr::Rel(
            RelOp::Ge,
            Expr::Bin(
                BinOp::Sub,
                Box::new(Expr::Bin(
                    BinOp::Add,
                    Box::new(Expr::Bin(
                        BinOp::Add,
                        Box::new(Expr::Bin(
                            BinOp::Mul,
                            Box::new(Expr::Bin(BinOp::Pow, Box::new(x_e.clone()), Box::new(two_e.clone()))),
                            Box::new(y_e.clone()),
                        )),
                        Box::new(Expr::Bin(
                            BinOp::Mul,
                            Box::new(Expr::Bin(BinOp::Pow, Box::new(y_e.clone()), Box::new(two_e.clone()))),
                            Box::new(z_e.clone()),
                        )),
                    )),
                    Box::new(Expr::Bin(
                        BinOp::Mul,
                        Box::new(Expr::Bin(BinOp::Pow, Box::new(z_e.clone()), Box::new(two_e.clone()))),
                        Box::new(x_e.clone()),
                    )),
                )),
                Box::new(Expr::Bin(
                    BinOp::Add,
                    Box::new(Expr::Bin(
                        BinOp::Add,
                        Box::new(Expr::Bin(
                            BinOp::Mul,
                            Box::new(x_e.clone()),
                            Box::new(Expr::Bin(BinOp::Pow, Box::new(y_e.clone()), Box::new(two_e.clone()))),
                        )),
                        Box::new(Expr::Bin(
                            BinOp::Mul,
                            Box::new(y_e.clone()),
                            Box::new(Expr::Bin(BinOp::Pow, Box::new(z_e.clone()), Box::new(two_e.clone()))),
                        )),
                    )),
                    Box::new(Expr::Bin(
                        BinOp::Mul,
                        Box::new(z_e.clone()),
                        Box::new(Expr::Bin(BinOp::Pow, Box::new(x_e.clone()), Box::new(two_e.clone()))),
                    )),
                )),
            ),
            zero_e.clone(),
        )),
    };
    assert_forged_rejected(
        "W19_SOS_CYCLIC_ORDER_MISSING_ALT_BRANCH",
        &cyc_false_prop,
        AutoPlan::Sos {
            vars: vec!["x".to_string(), "y".to_string(), "z".to_string()],
            domain: Domain::Nat,
            hyps: vec![],
            goal_poly: cyc_false_poly,
            cert: SosCert {
                strategy: SosStrategy::CyclicOrderCone,
                nvars: 3,
                goal_strict: false,
                kind: SosCertKind::SymmetricOrder {
                    nonneg_hyp_indices: vec![None, None, None],
                    terms_in_diffs: vec![],
                    terms_in_diffs_alt: Some(vec![]),
                },
            },
        },
        false,
    );
    attacked += 1;

    let dup_sos_prop = PropExpr::Forall {
        vars: vec!["x".to_string(), "x".to_string()],
        domain: Domain::Rat,
        hyps: vec![],
        body: Box::new(PropExpr::Rel(
            RelOp::Ge,
            Expr::Bin(BinOp::Pow, Box::new(x_e.clone()), Box::new(two_e.clone())),
            zero_e.clone(),
        )),
    };
    assert_forged_rejected(
        "W20_SOS_DUPLICATE_BINDER_VARS",
        &dup_sos_prop,
        AutoPlan::Sos {
            vars: vec!["x".to_string(), "x".to_string()],
            domain: Domain::Rat,
            hyps: vec![],
            goal_poly: x2.mul(&x2),
            cert: SosCert {
                strategy: SosStrategy::UnivariateSos,
                nvars: 2,
                goal_strict: false,
                kind: SosCertKind::Direct {
                    terms: vec![SosTerm {
                        coeff: BigRat::one(),
                        hyp_mask: vec![],
                        poly: x2.clone(),
                    }],
                },
            },
        },
        false,
    );
    attacked += 1;

    // --- 21..25: Farkas white-box forgery ---
    assert_forged_rejected(
        "W21_FARKAS_NAT_SMUGGLED_ONTO_RAT",
        &false_rat_nonneg,
        AutoPlan::Farkas {
            vars: vec!["x".to_string()],
            domain: Domain::Nat,
            hyps: vec![(x1.clone(), false, false)],
            goal_poly: x1.clone(),
            certs: vec![FarkasCert {
                multipliers: vec![BigRat::one()],
                const_slack: BigRat::zero(),
                goal_strict: false,
            }],
        },
        false,
    );
    attacked += 1;

    let neg_farkas_prop = PropExpr::Forall {
        vars: vec!["x".to_string()],
        domain: Domain::Rat,
        hyps: vec![PropExpr::Rel(RelOp::Ge, x_e.clone(), zero_e.clone())],
        body: Box::new(PropExpr::Rel(RelOp::Le, x_e.clone(), zero_e.clone())),
    };
    assert_forged_rejected(
        "W22_FARKAS_NEGATIVE_INEQ_MULTIPLIER",
        &neg_farkas_prop,
        AutoPlan::Farkas {
            vars: vec!["x".to_string()],
            domain: Domain::Rat,
            hyps: vec![(x1.clone(), false, false)],
            goal_poly: x1.neg(),
            certs: vec![FarkasCert {
                multipliers: vec![BigRat::from_i64(-1)],
                const_slack: BigRat::zero(),
                goal_strict: false,
            }],
        },
        false,
    );
    attacked += 1;

    let false_slack_prop = PropExpr::Forall {
        vars: vec!["x".to_string()],
        domain: Domain::Rat,
        hyps: vec![PropExpr::Rel(RelOp::Ge, x_e.clone(), zero_e.clone())],
        body: Box::new(PropExpr::Rel(RelOp::Ge, x_e.clone(), one_e.clone())),
    };
    assert_forged_rejected(
        "W23_FARKAS_NEGATIVE_CONST_SLACK",
        &false_slack_prop,
        AutoPlan::Farkas {
            vars: vec!["x".to_string()],
            domain: Domain::Rat,
            hyps: vec![(x1.clone(), false, false)],
            goal_poly: x1.sub(&MPoly::one(1)),
            certs: vec![FarkasCert {
                multipliers: vec![BigRat::one()],
                const_slack: BigRat::from_i64(-1),
                goal_strict: false,
            }],
        },
        false,
    );
    attacked += 1;

    let false_strict_farkas = PropExpr::Forall {
        vars: vec!["x".to_string()],
        domain: Domain::Rat,
        hyps: vec![PropExpr::Rel(RelOp::Ge, x_e.clone(), zero_e.clone())],
        body: Box::new(PropExpr::Rel(RelOp::Gt, x_e.clone(), zero_e.clone())),
    };
    assert_forged_rejected(
        "W24_FARKAS_STRICT_WITHOUT_STRICT_SLACK",
        &false_strict_farkas,
        AutoPlan::Farkas {
            vars: vec!["x".to_string()],
            domain: Domain::Rat,
            hyps: vec![(x1.clone(), false, false)],
            goal_poly: x1.clone(),
            certs: vec![FarkasCert {
                multipliers: vec![BigRat::one()],
                const_slack: BigRat::zero(),
                goal_strict: true,
            }],
        },
        false,
    );
    attacked += 1;

    let eq_farkas_prop = PropExpr::Forall {
        vars: vec!["x".to_string()],
        domain: Domain::Rat,
        hyps: vec![PropExpr::Rel(RelOp::Ge, x_e.clone(), zero_e.clone())],
        body: Box::new(PropExpr::Rel(RelOp::Eq, x_e.clone(), zero_e.clone())),
    };
    assert_forged_rejected(
        "W25_FARKAS_EQ_GOAL_MISSING_SECOND_CERT",
        &eq_farkas_prop,
        AutoPlan::Farkas {
            vars: vec!["x".to_string()],
            domain: Domain::Rat,
            hyps: vec![(x1.clone(), false, false)],
            goal_poly: x1.clone(),
            certs: vec![FarkasCert {
                multipliers: vec![BigRat::one()],
                const_slack: BigRat::zero(),
                goal_strict: false,
            }],
        },
        false,
    );
    attacked += 1;

    // --- 26..31: SumInd white-box forgery ---
    let n_e = Expr::Var("n".to_string());
    let k_e = Expr::Var("k".to_string());
    let poly_sum_false = PropExpr::Forall {
        vars: vec!["n".to_string()],
        domain: Domain::Nat,
        hyps: vec![],
        body: Box::new(PropExpr::Rel(
            RelOp::Eq,
            Expr::Sum {
                var: "k".to_string(),
                lo: Box::new(one_e.clone()),
                hi: Box::new(n_e.clone()),
                body: Box::new(k_e.clone()),
            },
            Expr::Bin(BinOp::Mul, Box::new(n_e.clone()), Box::new(n_e.clone())),
        )),
    };
    let n_poly = MPoly::var(1, 0).expect("n");
    assert_forged_rejected(
        "W26_SUM_IND_POLY_BODY_MISMATCH",
        &poly_sum_false,
        AutoPlan::SumInd(SumInductionCert {
            var_name: "n".to_string(),
            kind: SumInductionKind::Polynomial {
                scale: BigRat::one(),
                sum_var: "k".to_string(),
                lo: 1,
                body_poly: MPoly::constant(1, BigRat::from_i64(2)).mul(&n_poly).sub(&MPoly::one(1)),
                rhs_poly: n_poly.mul(&n_poly),
            },
            base_val: BigRat::zero(),
        }),
        false,
    );
    attacked += 1;

    let poly_sum_bad_base = PropExpr::Forall {
        vars: vec!["n".to_string()],
        domain: Domain::Nat,
        hyps: vec![],
        body: Box::new(PropExpr::Rel(
            RelOp::Eq,
            Expr::Sum {
                var: "k".to_string(),
                lo: Box::new(one_e.clone()),
                hi: Box::new(n_e.clone()),
                body: Box::new(one_e.clone()),
            },
            Expr::Bin(BinOp::Add, Box::new(n_e.clone()), Box::new(one_e.clone())),
        )),
    };
    assert_forged_rejected(
        "W27_SUM_IND_POLY_BAD_BASE_CASE",
        &poly_sum_bad_base,
        AutoPlan::SumInd(SumInductionCert {
            var_name: "n".to_string(),
            kind: SumInductionKind::Polynomial {
                scale: BigRat::one(),
                sum_var: "k".to_string(),
                lo: 1,
                body_poly: MPoly::one(1),
                rhs_poly: n_poly.add(&MPoly::one(1)),
            },
            base_val: BigRat::zero(),
        }),
        false,
    );
    attacked += 1;

    let poly_sum_bad_step = PropExpr::Forall {
        vars: vec!["n".to_string()],
        domain: Domain::Nat,
        hyps: vec![],
        body: Box::new(PropExpr::Rel(
            RelOp::Eq,
            Expr::Sum {
                var: "k".to_string(),
                lo: Box::new(one_e.clone()),
                hi: Box::new(n_e.clone()),
                body: Box::new(k_e.clone()),
            },
            n_e.clone(),
        )),
    };
    assert_forged_rejected(
        "W28_SUM_IND_POLY_BAD_STEP",
        &poly_sum_bad_step,
        AutoPlan::SumInd(SumInductionCert {
            var_name: "n".to_string(),
            kind: SumInductionKind::Polynomial {
                scale: BigRat::one(),
                sum_var: "k".to_string(),
                lo: 1,
                body_poly: n_poly.clone(),
                rhs_poly: n_poly.clone(),
            },
            base_val: BigRat::zero(),
        }),
        false,
    );
    attacked += 1;

    let geom_bad_scale = PropExpr::Forall {
        vars: vec!["n".to_string()],
        domain: Domain::Nat,
        hyps: vec![],
        body: Box::new(PropExpr::Rel(
            RelOp::Eq,
            Expr::Sum {
                var: "k".to_string(),
                lo: Box::new(zero_e.clone()),
                hi: Box::new(n_e.clone()),
                body: Box::new(Expr::Bin(
                    BinOp::Pow,
                    Box::new(Expr::IntLit(BigInt::from_i64(3))),
                    Box::new(k_e.clone()),
                )),
            },
            Expr::Bin(
                BinOp::Sub,
                Box::new(Expr::Bin(
                    BinOp::Pow,
                    Box::new(Expr::IntLit(BigInt::from_i64(3))),
                    Box::new(Expr::Bin(BinOp::Add, Box::new(n_e.clone()), Box::new(one_e.clone()))),
                )),
                Box::new(one_e.clone()),
            ),
        )),
    };
    assert_forged_rejected(
        "W29_SUM_IND_GEOM_MISSING_SCALE",
        &geom_bad_scale,
        AutoPlan::SumInd(SumInductionCert {
            var_name: "n".to_string(),
            kind: SumInductionKind::Geometric {
                base: BigInt::from_i64(3),
            },
            base_val: BigRat::one(),
        }),
        false,
    );
    attacked += 1;

    let geom_missing_minus_one = PropExpr::Forall {
        vars: vec!["n".to_string()],
        domain: Domain::Nat,
        hyps: vec![],
        body: Box::new(PropExpr::Rel(
            RelOp::Eq,
            Expr::Sum {
                var: "k".to_string(),
                lo: Box::new(zero_e.clone()),
                hi: Box::new(n_e.clone()),
                body: Box::new(Expr::Bin(BinOp::Pow, Box::new(two_e.clone()), Box::new(k_e.clone()))),
            },
            Expr::Bin(
                BinOp::Pow,
                Box::new(two_e.clone()),
                Box::new(Expr::Bin(BinOp::Add, Box::new(n_e.clone()), Box::new(one_e.clone()))),
            ),
        )),
    };
    assert_forged_rejected(
        "W30_SUM_IND_GEOM_MISSING_MINUS_ONE",
        &geom_missing_minus_one,
        AutoPlan::SumInd(SumInductionCert {
            var_name: "n".to_string(),
            kind: SumInductionKind::Geometric {
                base: BigInt::from_i64(2),
            },
            base_val: BigRat::one(),
        }),
        false,
    );
    attacked += 1;

    let geom_lo_one = PropExpr::Forall {
        vars: vec!["n".to_string()],
        domain: Domain::Nat,
        hyps: vec![],
        body: Box::new(PropExpr::Rel(
            RelOp::Eq,
            Expr::Sum {
                var: "k".to_string(),
                lo: Box::new(one_e.clone()),
                hi: Box::new(n_e.clone()),
                body: Box::new(Expr::Bin(BinOp::Pow, Box::new(two_e.clone()), Box::new(k_e.clone()))),
            },
            Expr::Bin(
                BinOp::Sub,
                Box::new(Expr::Bin(
                    BinOp::Pow,
                    Box::new(two_e.clone()),
                    Box::new(Expr::Bin(BinOp::Add, Box::new(n_e.clone()), Box::new(one_e.clone()))),
                )),
                Box::new(one_e.clone()),
            ),
        )),
    };
    assert_forged_rejected(
        "W31_SUM_IND_GEOM_LO_ONE",
        &geom_lo_one,
        AutoPlan::SumInd(SumInductionCert {
            var_name: "n".to_string(),
            kind: SumInductionKind::Geometric {
                base: BigInt::from_i64(2),
            },
            base_val: BigRat::one(),
        }),
        false,
    );
    attacked += 1;

    // --- 32..37: ModDiv white-box forgery ---
    let two_n = Expr::Bin(BinOp::Mul, Box::new(two_e.clone()), Box::new(n_e.clone()));
    let two_n_p1 = Expr::Bin(BinOp::Add, Box::new(two_n.clone()), Box::new(one_e.clone()));
    let mod_false = PropExpr::Forall {
        vars: vec!["n".to_string()],
        domain: Domain::Nat,
        hyps: vec![],
        body: Box::new(PropExpr::Dvd(two_e.clone(), two_n_p1.clone())),
    };
    assert_forged_rejected(
        "W32_MOD_DIV_TARGET_MISMATCH",
        &mod_false,
        AutoPlan::ModDiv(ModDivCert {
            var_name: "n".to_string(),
            modulus: BigInt::from_i64(2),
            target_expr: two_n.clone(),
            preperiod: 0,
            period: 2,
            exp_terms: vec![],
        }),
        false,
    );
    attacked += 1;

    let mod_int_domain = PropExpr::Forall {
        vars: vec!["n".to_string()],
        domain: Domain::Int,
        hyps: vec![],
        body: Box::new(PropExpr::Dvd(two_e.clone(), two_n.clone())),
    };
    assert_forged_rejected(
        "W33_MOD_DIV_INT_DOMAIN_REJECT",
        &mod_int_domain,
        AutoPlan::ModDiv(ModDivCert {
            var_name: "n".to_string(),
            modulus: BigInt::from_i64(2),
            target_expr: two_n.clone(),
            preperiod: 0,
            period: 2,
            exp_terms: vec![],
        }),
        false,
    );
    attacked += 1;

    let mod_true = PropExpr::Forall {
        vars: vec!["n".to_string()],
        domain: Domain::Nat,
        hyps: vec![],
        body: Box::new(PropExpr::Dvd(two_e.clone(), two_n.clone())),
    };
    assert_forged_rejected(
        "W34_MOD_DIV_ZERO_PERIOD",
        &mod_true,
        AutoPlan::ModDiv(ModDivCert {
            var_name: "n".to_string(),
            modulus: BigInt::from_i64(2),
            target_expr: two_n.clone(),
            preperiod: 0,
            period: 0,
            exp_terms: vec![],
        }),
        false,
    );
    attacked += 1;

    let mod_nonpos = PropExpr::Forall {
        vars: vec!["n".to_string()],
        domain: Domain::Nat,
        hyps: vec![],
        body: Box::new(PropExpr::Dvd(zero_e.clone(), two_n.clone())),
    };
    assert_forged_rejected(
        "W35_MOD_DIV_NONPOS_MODULUS",
        &mod_nonpos,
        AutoPlan::ModDiv(ModDivCert {
            var_name: "n".to_string(),
            modulus: BigInt::zero(),
            target_expr: two_n.clone(),
            preperiod: 0,
            period: 1,
            exp_terms: vec![],
        }),
        false,
    );
    attacked += 1;

    let mod_bad_poly_period = PropExpr::Forall {
        vars: vec!["n".to_string()],
        domain: Domain::Nat,
        hyps: vec![],
        body: Box::new(PropExpr::Dvd(Expr::IntLit(BigInt::from_i64(3)), n_e.clone())),
    };
    assert_forged_rejected(
        "W36_MOD_DIV_FAKE_PERIOD_NOT_MULT_OF_M",
        &mod_bad_poly_period,
        AutoPlan::ModDiv(ModDivCert {
            var_name: "n".to_string(),
            modulus: BigInt::from_i64(3),
            target_expr: n_e.clone(),
            preperiod: 0,
            period: 1,
            exp_terms: vec![],
        }),
        false,
    );
    attacked += 1;

    let exp_bad = Expr::Bin(
        BinOp::Sub,
        Box::new(Expr::Bin(BinOp::Pow, Box::new(two_e.clone()), Box::new(n_e.clone()))),
        Box::new(one_e.clone()),
    );
    let mod_bad_exp_period = PropExpr::Forall {
        vars: vec!["n".to_string()],
        domain: Domain::Nat,
        hyps: vec![],
        body: Box::new(PropExpr::Dvd(Expr::IntLit(BigInt::from_i64(7)), exp_bad.clone())),
    };
    assert_forged_rejected(
        "W37_MOD_DIV_BAD_EXP_PERIOD",
        &mod_bad_exp_period,
        AutoPlan::ModDiv(ModDivCert {
            var_name: "n".to_string(),
            modulus: BigInt::from_i64(7),
            target_expr: exp_bad,
            preperiod: 0,
            period: 1,
            exp_terms: vec![],
        }),
        false,
    );
    attacked += 1;

    // --- 38..41: Bezout white-box forgery ---
    let coprime_false = PropExpr::Coprime(
        Expr::IntLit(BigInt::from_i64(6)),
        Expr::IntLit(BigInt::from_i64(9)),
    );
    assert_forged_rejected(
        "W38_BEZOUT_INT_PROP_MISMATCH",
        &coprime_false,
        AutoPlan::Bezout(BezoutCert::Int {
            a: BigInt::from_i64(3),
            b: BigInt::from_i64(5),
            u: BigInt::from_i64(2),
            v: BigInt::from_i64(-1),
        }),
        false,
    );
    attacked += 1;

    assert_forged_rejected(
        "W39_BEZOUT_INT_WRONG_COMBINATION",
        &coprime_false,
        AutoPlan::Bezout(BezoutCert::Int {
            a: BigInt::from_i64(6),
            b: BigInt::from_i64(9),
            u: BigInt::from_i64(-1),
            v: BigInt::from_i64(1),
        }),
        false,
    );
    attacked += 1;

    let coprime_poly_false = PropExpr::Forall {
        vars: vec!["n".to_string()],
        domain: Domain::Int,
        hyps: vec![],
        body: Box::new(PropExpr::Coprime(two_n.clone(), two_e.clone())),
    };
    let half = BigRat::new(BigInt::one(), BigInt::from_i64(2)).expect("1/2");
    assert_forged_rejected(
        "W40_BEZOUT_POLY_RATIONAL_COFACTOR",
        &coprime_poly_false,
        AutoPlan::Bezout(BezoutCert::Poly {
            var_name: "n".to_string(),
            a: Poly::from_i64_coeffs(&[0, 2]),
            b: Poly::from_i64_coeffs(&[2]),
            u: Poly::zero(),
            v: Poly::from_coeffs(vec![half]),
        }),
        false,
    );
    attacked += 1;

    let coprime_poly_rat_domain = PropExpr::Forall {
        vars: vec!["n".to_string()],
        domain: Domain::Rat,
        hyps: vec![],
        body: Box::new(PropExpr::Coprime(
            Expr::Bin(BinOp::Add, Box::new(n_e.clone()), Box::new(one_e.clone())),
            n_e.clone(),
        )),
    };
    assert_forged_rejected(
        "W41_BEZOUT_POLY_RAT_DOMAIN",
        &coprime_poly_rat_domain,
        AutoPlan::Bezout(BezoutCert::Poly {
            var_name: "n".to_string(),
            a: Poly::from_i64_coeffs(&[1, 1]),
            b: Poly::from_i64_coeffs(&[0, 1]),
            u: Poly::from_i64_coeffs(&[1]),
            v: Poly::from_i64_coeffs(&[-1]),
        }),
        false,
    );
    attacked += 1;

    // --- 42..45: IrrationalSqrt white-box forgery ---
    let p_e = Expr::Var("p".to_string());
    let q_e = Expr::Var("q".to_string());
    let p2_neq_2q2 = PropExpr::Rel(
        RelOp::Neq,
        Expr::Bin(BinOp::Pow, Box::new(p_e.clone()), Box::new(two_e.clone())),
        Expr::Bin(
            BinOp::Mul,
            Box::new(two_e.clone()),
            Box::new(Expr::Bin(BinOp::Pow, Box::new(q_e.clone()), Box::new(two_e.clone()))),
        ),
    );
    let irr_no_q_neq = PropExpr::Forall {
        vars: vec!["p".to_string(), "q".to_string()],
        domain: Domain::Int,
        hyps: vec![PropExpr::Rel(RelOp::Eq, p_e.clone(), p_e.clone())],
        body: Box::new(p2_neq_2q2.clone()),
    };
    assert_forged_rejected(
        "W42_IRR_SQRT_MISSING_Q_NEQ_ZERO",
        &irr_no_q_neq,
        AutoPlan::IrrationalSqrt(IrrationalSqrtCert {
            p_var: "p".to_string(),
            q_var: "q".to_string(),
            d: BigInt::from_i64(2),
            prime_p0: 2,
            cofactor_m: BigInt::one(),
            sq_factor_s: BigInt::one(),
        }),
        false,
    );
    attacked += 1;

    let irr_good_prop = PropExpr::Forall {
        vars: vec!["p".to_string(), "q".to_string()],
        domain: Domain::Int,
        hyps: vec![PropExpr::Rel(RelOp::Neq, q_e.clone(), zero_e.clone())],
        body: Box::new(p2_neq_2q2),
    };
    assert_forged_rejected(
        "W43_IRR_SQRT_NEGATIVE_COFACTOR",
        &irr_good_prop,
        AutoPlan::IrrationalSqrt(IrrationalSqrtCert {
            p_var: "p".to_string(),
            q_var: "q".to_string(),
            d: BigInt::from_i64(2),
            prime_p0: 2,
            cofactor_m: BigInt::from_i64(-1),
            sq_factor_s: BigInt::one(),
        }),
        false,
    );
    attacked += 1;

    let irr_sq4_prop = PropExpr::Forall {
        vars: vec!["p".to_string(), "q".to_string()],
        domain: Domain::Int,
        hyps: vec![PropExpr::Rel(RelOp::Neq, q_e.clone(), zero_e.clone())],
        body: Box::new(PropExpr::Rel(
            RelOp::Neq,
            Expr::Bin(BinOp::Pow, Box::new(p_e.clone()), Box::new(two_e.clone())),
            Expr::Bin(
                BinOp::Mul,
                Box::new(Expr::IntLit(BigInt::from_i64(4))),
                Box::new(Expr::Bin(BinOp::Pow, Box::new(q_e.clone()), Box::new(two_e.clone()))),
            ),
        )),
    };
    assert_forged_rejected(
        "W44_IRR_SQRT_COMPOSITE_FAKE_PRIME",
        &irr_sq4_prop,
        AutoPlan::IrrationalSqrt(IrrationalSqrtCert {
            p_var: "p".to_string(),
            q_var: "q".to_string(),
            d: BigInt::from_i64(4),
            prime_p0: 4,
            cofactor_m: BigInt::one(),
            sq_factor_s: BigInt::one(),
        }),
        false,
    );
    attacked += 1;

    assert_forged_rejected(
        "W45_IRR_SQRT_RADICAND_MISMATCH",
        &irr_sq4_prop,
        AutoPlan::IrrationalSqrt(IrrationalSqrtCert {
            p_var: "p".to_string(),
            q_var: "q".to_string(),
            d: BigInt::from_i64(2),
            prime_p0: 2,
            cofactor_m: BigInt::one(),
            sq_factor_s: BigInt::one(),
        }),
        false,
    );
    attacked += 1;

    // --- 46..50: Counterexample white-box forgery ---
    let true_nat_nonneg = PropExpr::Forall {
        vars: vec!["n".to_string()],
        domain: Domain::Nat,
        hyps: vec![],
        body: Box::new(PropExpr::Rel(RelOp::Ge, n_e.clone(), zero_e.clone())),
    };
    assert_forged_rejected(
        "W46_CE_RAT_SMUGGLED_ONTO_NAT",
        &true_nat_nonneg,
        AutoPlan::Counterexample {
            vars: vec!["n".to_string()],
            domain: Domain::Rat,
            point: vec![BigRat::from_i64(-1)],
        },
        true,
    );
    attacked += 1;

    let true_int_even_or_odd = PropExpr::Forall {
        vars: vec!["n".to_string()],
        domain: Domain::Int,
        hyps: vec![],
        body: Box::new(PropExpr::Rel(
            RelOp::Ge,
            Expr::Bin(
                BinOp::Sub,
                Box::new(Expr::Bin(BinOp::Pow, Box::new(n_e.clone()), Box::new(two_e.clone()))),
                Box::new(n_e.clone()),
            ),
            zero_e.clone(),
        )),
    };
    assert_forged_rejected(
        "W47_CE_NONINTEGER_POINT_ON_INT",
        &true_int_even_or_odd,
        AutoPlan::Counterexample {
            vars: vec!["n".to_string()],
            domain: Domain::Int,
            point: vec![BigRat::new(BigInt::one(), BigInt::from_i64(2)).expect("1/2")],
        },
        true,
    );
    attacked += 1;

    let guarded_pos = PropExpr::Forall {
        vars: vec!["x".to_string()],
        domain: Domain::Rat,
        hyps: vec![PropExpr::Rel(RelOp::Ge, x_e.clone(), one_e.clone())],
        body: Box::new(PropExpr::Rel(RelOp::Ge, x_e.clone(), zero_e.clone())),
    };
    assert_forged_rejected(
        "W48_CE_VIOLATES_HYPOTHESIS",
        &guarded_pos,
        AutoPlan::Counterexample {
            vars: vec!["x".to_string()],
            domain: Domain::Rat,
            point: vec![BigRat::from_i64(-5)],
        },
        true,
    );
    attacked += 1;

    assert_forged_rejected(
        "W49_CE_GOAL_ACTUALLY_HOLDS",
        &guarded_pos,
        AutoPlan::Counterexample {
            vars: vec!["x".to_string()],
            domain: Domain::Rat,
            point: vec![BigRat::from_i64(2)],
        },
        true,
    );
    attacked += 1;

    assert_forged_rejected(
        "W50_CE_CANNOT_PROVE_THEOREM",
        &false_rat_nonneg,
        AutoPlan::Counterexample {
            vars: vec!["x".to_string()],
            domain: Domain::Rat,
            point: vec![BigRat::from_i64(-1)],
        },
        false,
    );
    attacked += 1;

    // --- 51: AutoPlan::Ground(Tactic::Auto) recursion trap ---
    assert_forged_rejected(
        "W51_GROUND_AUTO_RECURSION",
        &true_le,
        AutoPlan::Ground(Tactic::Auto),
        false,
    );
    attacked += 1;

    assert_eq!(attacked, 51);
}

#[test]
fn test_paired_real_vs_razor_thin_fake_mph_matrix() {
    let pairs: &[(&str, &str, &str)] = &[
        // Exact rational arithmetic & boundary precision
        (
            "rat_eq",
            "theorem ok : 355 / 113 - 3 == 16 / 113 by exact_rat_eq",
            "theorem bad : 355 / 113 - 3 == 16 / 113 + 1 / 1000000 by exact_rat_eq",
        ),
        (
            "rat_neq",
            "theorem ok : 22 / 7 != 355 / 113 by exact_rat_neq",
            "theorem bad : 6 / 9 != 2 / 3 by exact_rat_neq",
        ),
        (
            "rat_ineq_strict",
            "theorem ok : 1 / 1000000 > 0 by exact_rat_ineq",
            "theorem bad : 0 > 0 by exact_rat_ineq",
        ),
        (
            "rat_div_zero",
            "theorem ok : 4 / 2 == 2 by exact_rat_eq",
            "theorem bad : 1 / 0 == 1 / 0 by exact_rat_eq",
        ),
        // Exact integer divisibility & congruence
        (
            "int_dvd",
            "theorem ok : dvd(17, 16983) by exact_int_dvd",
            "theorem bad : dvd(17, 16984) by exact_int_dvd",
        ),
        (
            "int_dvd_zero_divisor",
            "theorem ok : dvd(1, 0) by exact_int_dvd",
            "theorem bad : dvd(0, 0) by exact_int_dvd",
        ),
        (
            "int_mod",
            "theorem ok : congruent(100, 1, 9) by exact_int_mod",
            "theorem bad : congruent(100, 2, 9) by exact_int_mod",
        ),
        (
            "int_mod_zero_modulus",
            "theorem ok : congruent(10, 10, 7) by exact_int_mod",
            "theorem bad : congruent(10, 10, 0) by exact_int_mod",
        ),
        (
            "int_mod_neg_modulus",
            "theorem ok : congruent(-1, 6, 7) by exact_int_mod",
            "theorem bad : congruent(-1, 6, -7) by exact_int_mod",
        ),
        // Polynomial equality, divisibility, Sturm, Hermite
        (
            "poly_eq",
            "def p = poly [-1, 0, 1]\ndef q = poly [-1, 1] * poly [1, 1]\ntheorem ok : p == q by poly_eq",
            "def p = poly [-1, 0, 1]\ndef q = poly [-1, 1] * poly [2, 1]\ntheorem bad : p == q by poly_eq",
        ),
        (
            "poly_dvd",
            "def a = poly [-1, 1]\ndef b = poly [-1, 0, 0, 1]\ntheorem ok : dvd(a, b) by poly_dvd",
            "def a = poly [-1, 1]\ndef b = poly [1, 0, 0, 1]\ntheorem bad : dvd(a, b) by poly_dvd",
        ),
        (
            "sturm_roots",
            "def p = poly [-6, 11, -6, 1]\ntheorem ok : sturm_total_real(p) == 3 by sturm_roots",
            "def p = poly [-6, 11, -6, 1]\ntheorem bad : sturm_total_real(p) == 2 by sturm_roots",
        ),
        (
            "hermite_repeated_root",
            "def p = poly [-6, 11, -6, 1]\ntheorem ok : totally_real(p) by hermite_sylvester",
            "def p = poly [-2, 5, -4, 1]\ntheorem bad : totally_real(p) by hermite_sylvester",
        ),
        // Matrix determinant & positive definiteness (asymmetric & singular traps!)
        (
            "matrix_det",
            "def m = mat [[2, 1], [1, 2]]\ntheorem ok : det(m) == 3 by matrix_det",
            "def m = mat [[2, 1], [1, 2]]\ntheorem bad : det(m) == 4 by matrix_det",
        ),
        (
            "matrix_pd_asymmetric",
            "def m = mat [[2, 1], [1, 2]]\ntheorem ok : pos_def(m) by matrix_pd",
            "def m = mat [[1, 0], [100, 1]]\ntheorem bad : pos_def(m) by matrix_pd",
        ),
        (
            "matrix_pd_singular_psd",
            "def m = mat [[2, -1], [-1, 2]]\ntheorem ok : pos_def(m) by matrix_pd",
            "def m = mat [[1, 1], [1, 1]]\ntheorem bad : pos_def(m) by matrix_pd",
        ),
        // Interval & correspondence bounds
        (
            "interval_sqrt_sharp",
            "theorem ok : sqrt_iv(2, 5) > 1414 / 1000 by auto",
            "theorem bad : sqrt_iv(2, 5) > 1415 / 1000 by auto",
        ),
        (
            "in_interval_edge",
            "theorem ok : in_interval(3 / 2, iv(1, 2)) by interval_bound",
            "theorem bad : in_interval(2000001 / 1000000, iv(1, 2)) by interval_bound",
        ),
        (
            "correspondence_sharp",
            "correspondence ok for e in [1 / 4, 1 / 2] : |e - e| <= 0 by correspondence_bound",
            "correspondence bad for e in [1 / 4, 1 / 2] : |e - 0| <= 499999 / 1000000 by correspondence_bound",
        ),
        (
            "correspondence_neg_bound",
            "correspondence ok for e in [1] : |e - 1| <= 1 / 10 by correspondence_bound",
            "correspondence bad for e in [1] : |e - 1| <= -1 / 10 by correspondence_bound",
        ),
        // Universal polynomial identities
        (
            "poly_identity_cube",
            "theorem ok : forall x y, (x + y)^3 == x^3 + 3 * x^2 * y + 3 * x * y^2 + y^3 by auto",
            "theorem bad : forall x y, (x + y)^3 == x^3 + 3 * x^2 * y + 2 * x * y^2 + y^3 by auto",
        ),
        // Universal SOS: AM-GM, strict, Schur, Motzkin razor-thin perturbations
        (
            "sos_amgm_sharp",
            "theorem ok : forall x y, x^2 + y^2 >= 2 * x * y by auto",
            "theorem bad : forall x y, x^2 + y^2 >= (2 + 1 / 1000000) * x * y by auto",
        ),
        (
            "sos_strict_vs_touching_zero",
            "theorem ok : forall x, (x - 1)^2 + 1 / 1000000 > 0 by auto",
            "theorem bad : forall x, (x - 1)^2 > 0 by auto",
        ),
        (
            "sos_schur_hyp_required",
            "theorem ok : forall x y z, x >= 0, y >= 0, z >= 0 => x*(x - y)*(x - z) + y*(y - z)*(y - x) + z*(z - x)*(z - y) >= 0 by auto",
            "theorem bad : forall x y z, x*(x - y)*(x - z) + y*(y - z)*(y - x) + z*(z - x)*(z - y) >= 0 by auto",
        ),
        (
            "sos_motzkin_artin_sharp",
            "theorem ok : forall x y, x^4 * y^2 + x^2 * y^4 - 3 * x^2 * y^2 + 1 >= 0 by auto",
            "theorem bad : forall x y, x^4 * y^2 + x^2 * y^4 - (3 + 1 / 1000) * x^2 * y^2 + 1 >= 0 by auto",
        ),
        // Linear Farkas entailment
        (
            "farkas_tight",
            "theorem ok : forall x y, x >= 0, y >= 0, x + y <= 10 => 2 * x + 3 * y <= 30 by auto",
            "theorem bad : forall x y, x >= 0, y >= 0, x + y <= 10 => 2 * x + 3 * y <= 29999 / 1000 by auto",
        ),
        (
            "farkas_strict_requires_strict",
            "theorem ok : forall x, x > 0 => 2 * x + 1 > 1 by auto",
            "theorem bad : forall x, x >= 0 => 2 * x + 1 > 1 by auto",
        ),
        // Sum induction (polynomial & geometric)
        (
            "sum_ind_triangular",
            "theorem ok : forall n : Nat, 2 * sum(k, 1, n, k) == n * (n + 1) by auto",
            "theorem bad : forall n : Nat, 2 * sum(k, 1, n, k) == n * (n + 1) + 1 by auto",
        ),
        (
            "sum_ind_geometric",
            "theorem ok : forall n : Nat, sum(k, 0, n, 2^k) == 2^(n + 1) - 1 by auto",
            "theorem bad : forall n : Nat, sum(k, 0, n, 2^k) == 2^(n + 1) by auto",
        ),
        // Modular divisibility induction
        (
            "mod_div_poly",
            "theorem ok : forall n : Nat, dvd(6, n^3 - n) by auto",
            "theorem bad : forall n : Nat, dvd(6, n^3 + n) by auto",
        ),
        (
            "mod_div_exp",
            "theorem ok : forall n : Nat, dvd(7, 2^(3 * n) - 1) by auto",
            "theorem bad : forall n : Nat, dvd(7, 2^(3 * n) + 1) by auto",
        ),
        // Bezout coprimality (IMO 1959 P1 vs deceptive n=0-only coprime)
        (
            "bezout_int",
            "theorem ok : coprime(35, 64) by auto",
            "theorem bad : coprime(35, 65) by auto",
        ),
        (
            "bezout_poly_imo1959",
            "theorem ok : forall n : Int, coprime(21 * n + 4, 14 * n + 3) by auto",
            "theorem bad : forall n : Int, coprime(21 * n + 3, 14 * n + 2) by auto",
        ),
        // Irrationality of sqrt(d) vs perfect squares & missing q != 0
        (
            "irrational_sqrt_12_vs_9",
            "theorem ok : forall p q : Int, q != 0 => p^2 != 12 * q^2 by auto",
            "theorem bad : forall p q : Int, q != 0 => p^2 != 9 * q^2 by auto",
        ),
        (
            "irrational_sqrt_missing_q_neq",
            "theorem ok : forall p q : Int, q != 0 => p^2 != 2 * q^2 by auto",
            "theorem bad : forall p q : Int, p == p => p^2 != 2 * q^2 by auto",
        ),
        // Refutations: real refutation of false claim vs fake refutation of true theorem
        (
            "refute_sos_mutual_exclusion",
            "refute ok tag \"NEG-REAL\" : forall x y, x^2 + y^2 >= 3 * x * y by auto",
            "refute bad tag \"NEG-FAKE\" : forall x y, x^2 + y^2 >= 2 * x * y by auto",
        ),
        (
            "refute_mod_mutual_exclusion",
            "refute ok tag \"NEG-REAL\" : forall n : Nat, dvd(7, 2^n - 1) by auto",
            "refute bad tag \"NEG-FAKE\" : forall n : Nat, dvd(6, n^3 - n) by auto",
        ),
        (
            "refute_nat_domain_respected",
            "refute ok tag \"NEG-REAL\" : forall x : Rat, x >= 0 by auto",
            "refute bad tag \"NEG-FAKE\" : forall n : Nat, n >= 0 by auto",
        ),
        // FOL PA & ZFC_FIN embedded theorems
        (
            "fol_pa_real_vs_fake",
            "fol_theorem ok in PA : \"forall x, S(x) != 0\" by fol_auto",
            "fol_theorem bad in PA : \"0 = S(0)\" by fol_auto",
        ),
        (
            "fol_zfc_fin_real_vs_fake",
            "fol_theorem ok in ZFC_FIN : \"forall x, ~(x in empty)\" by fol_auto",
            "fol_theorem bad in ZFC_FIN : \"exists w, empty in w /\\ forall x, x in w -> union(pair(x, pair(x, x))) in w\" by fol_auto",
        ),
        // Hygiene: duplicate declaration & empty module
        (
            "duplicate_decl_rejected",
            "theorem a : 1 == 1 by auto\ntheorem b : 2 == 2 by auto",
            "theorem a : 1 == 1 by auto\ntheorem a : 2 == 2 by auto",
        ),
        (
            "empty_module_rejected",
            "def c = 1\ntheorem a : c == 1 by auto",
            "def c = 1",
        ),
    ];

    assert_eq!(pairs.len(), 42);
    for (name, real_body, fake_body) in pairs {
        let real_src = wrap_mph(real_body);
        let fake_src = wrap_mph(fake_body);
        check_source(&real_src).unwrap_or_else(|e| {
            panic!("FALSE NEGATIVE [{name}]: valid proof was rejected: {e}\nSource:\n{real_src}");
        });
        assert!(
            check_source(&fake_src).is_err(),
            "FALSE POSITIVE [{name}]: FAKE proof was UNEXPECTEDLY ACCEPTED!\nSource:\n{fake_src}"
        );
    }
}

#[test]
fn test_fol_hilbert_real_vs_fake_and_semantic_soundness() {
    // 1. Every PA axiom checks in PA AND holds in the standard Nat model (bound=6).
    let pa_axioms = [
        TheoryAxiom::PaSuccNeqZero,
        TheoryAxiom::PaSuccInj,
        TheoryAxiom::PaAddZero,
        TheoryAxiom::PaAddSucc,
        TheoryAxiom::PaMulZero,
        TheoryAxiom::PaMulSucc,
        TheoryAxiom::PaInduction(Formula::Eq(Term::Var(0), Term::Var(0))),
    ];
    for ax in &pa_axioms {
        let f = check_proof(Theory::Pa, &HilbertProof::TheoryAx(ax.clone()))
            .expect("valid PA axiom must check");
        assert_eq!(
            eval_pa_model(&f, &mut Vec::new(), 6),
            Some(true),
            "PA axiom must hold in standard Nat model: {ax:?}"
        );
        // Must be rejected in ZFC_FIN and ZFC!
        assert!(check_proof(Theory::ZfcFin, &HilbertProof::TheoryAx(ax.clone())).is_err());
        assert!(check_proof(Theory::Zfc, &HilbertProof::TheoryAx(ax.clone())).is_err());
    }

    // 2. Every ZFC_FIN axiom checks in ZFC_FIN AND holds in Ackermann HF model (bound=16).
    let zfc_fin_axioms = [
        TheoryAxiom::ZfcExtensionality,
        TheoryAxiom::ZfcEmpty,
        TheoryAxiom::ZfcPairing,
        TheoryAxiom::ZfcUnion,
        TheoryAxiom::ZfcPowerSet,
        TheoryAxiom::ZfcFoundation,
        TheoryAxiom::ZfcSeparation(Formula::Eq(Term::Var(0), Term::Var(0))),
    ];
    for ax in &zfc_fin_axioms {
        let f = check_proof(Theory::ZfcFin, &HilbertProof::TheoryAx(ax.clone()))
            .expect("valid ZFC_FIN axiom must check");
        assert_eq!(
            eval_hf_model(&f, &mut Vec::new(), 16),
            Some(true),
            "ZFC_FIN axiom must hold in Ackermann HF model: {ax:?}"
        );
        // Must be rejected in PA!
        assert!(check_proof(Theory::Pa, &HilbertProof::TheoryAx(ax.clone())).is_err());
    }

    // 3. ZFC-only axioms strictly separated from ZFC_FIN (and ZfcInfinity refuted in finite HF).
    let inf_f = check_proof(Theory::Zfc, &HilbertProof::TheoryAx(TheoryAxiom::ZfcInfinity))
        .expect("ZfcInfinity valid in ZFC");
    assert_eq!(eval_hf_model(&inf_f, &mut Vec::new(), 16), Some(false));
    assert!(check_proof(Theory::ZfcFin, &HilbertProof::TheoryAx(TheoryAxiom::ZfcInfinity)).is_err());
    assert!(check_proof(Theory::ZfcFin, &HilbertProof::TheoryAx(TheoryAxiom::ZfcChoice)).is_err());

    // 4. Forged Hilbert proofs rejected: mismatched Modus Ponens, swapped MP, signature smuggling.
    let zero_eq_zero = Formula::Eq(Term::Zero, Term::Zero);
    let zero_eq_one = Formula::Eq(Term::Zero, Term::Succ(Box::new(Term::Zero)));
    let p_id = prove_imp_refl(&zero_eq_zero);
    let p_k = HilbertProof::AxK(zero_eq_zero.clone(), zero_eq_one.clone());
    // Swapped MP: arg is `0=0 -> 0=0`, imp is `0=0` (not an implication!)
    assert!(
        check_proof(
            Theory::Pa,
            &HilbertProof::Mp(
                Box::new(HilbertProof::AxEqRefl(Term::Zero)),
                Box::new(p_id.clone()),
            )
        )
        .is_err()
    );
    // Antecedent mismatch in MP: `(0=0 -> (0=S(0) -> 0=0))` applied to `0=0 -> 0=0`
    assert!(check_proof(Theory::Pa, &HilbertProof::Mp(Box::new(p_k), Box::new(p_id))).is_err());

    // Cross-theory signature leaks in logical axioms & schemas
    assert!(check_proof(Theory::Pa, &HilbertProof::AxEqRefl(Term::Empty)).is_err());
    assert!(
        check_proof(
            Theory::Pa,
            &HilbertProof::AxK(
                Formula::Mem(Term::Var(0), Term::Var(0)),
                Formula::Eq(Term::Zero, Term::Zero)
            )
        )
        .is_err()
    );
    assert!(
        check_proof(
            Theory::Pa,
            &HilbertProof::TheoryAx(TheoryAxiom::PaInduction(Formula::Mem(
                Term::Var(0),
                Term::Empty
            )))
        )
        .is_err()
    );
    assert!(check_proof(Theory::ZfcFin, &HilbertProof::AxEqRefl(Term::Zero)).is_err());
    assert!(
        check_proof(
            Theory::Zfc,
            &HilbertProof::TheoryAx(TheoryAxiom::ZfcSeparation(Formula::Eq(
                Term::Var(0),
                Term::Succ(Box::new(Term::Zero))
            )))
        )
        .is_err()
    );

    // 5. False PA and ZFC_FIN sentences rejected by fol_auto AND refuted by semantic models.
    let false_pa = [
        "0 = S(0)",
        "forall x, x = 0",
        "forall x, S(x) = x",
        "forall x, x + S(0) = x",
        "forall x, x * S(0) = 0",
    ];
    for src in false_pa {
        let f = parse_fol_formula(src).expect("parse false PA");
        assert_eq!(
            eval_pa_model(&f, &mut Vec::new(), 6),
            Some(false),
            "false PA sentence must be refuted in Nat model: {src}"
        );
        assert!(
            fol_auto(Theory::Pa, &f).is_err(),
            "SOUNDNESS VIOLATION: fol_auto proved false PA sentence `{src}`"
        );
    }

    let false_zfc_fin = [
        "empty in empty",
        "exists x, x in empty",
        "forall a, forall b, a = b",
        "forall a, a in a",
    ];
    for src in false_zfc_fin {
        let f = parse_fol_formula(src).expect("parse false ZFC_FIN");
        assert_eq!(
            eval_hf_model(&f, &mut Vec::new(), 16),
            Some(false),
            "false ZFC_FIN sentence must be refuted in HF model: {src}"
        );
        assert!(
            fol_auto(Theory::ZfcFin, &f).is_err(),
            "SOUNDNESS VIOLATION: fol_auto proved false ZFC_FIN sentence `{src}`"
        );
    }
}

fn run_500_pair_fuzz(seed: u64) -> (usize, usize, u64) {
    let mut state = seed;
    let mut next_u64 = || {
        state = splitmix64(state);
        state
    };
    let mut real_ok = 0usize;
    let mut fake_rejected = 0usize;
    let mut receipt = 0u64;

    // 100 pairs: Quadratic SOS (real >= 0 vs fake negative definite term) + mutual exclusion
    for i in 0..100usize {
        let a = ((next_u64() % 5) + 1) as i64;
        let b = ((next_u64() % 7) as i64) - 3;
        let c = ((next_u64() % 4) + 1) as i64;
        let d = ((next_u64() % 4) + 1) as i64;
        let real_prop = format!("forall x y, ({a} * x + ({b}) * y)^2 + {c} * y^2 >= 0");
        let fake_prop = format!("forall x y, ({a} * x + ({b}) * y)^2 - {d} * y^2 >= 0");

        let real_thm = check_source(&wrap_mph(&format!("theorem t{i} : {real_prop} by auto")));
        let real_ref = check_source(&wrap_mph(&format!("refute r{i} tag \"NEG\" : {real_prop} by auto")));
        assert!(real_thm.is_ok(), "fuzz SOS real failed at i={i}: {real_prop}");
        assert!(real_ref.is_err(), "fuzz SOS mutual exclusion failed on real at i={i}");

        let fake_thm = check_source(&wrap_mph(&format!("theorem t{i} : {fake_prop} by auto")));
        let fake_ref = check_source(&wrap_mph(&format!("refute r{i} tag \"NEG\" : {fake_prop} by auto")));
        assert!(fake_thm.is_err(), "fuzz SOS UNSOUNDLY ACCEPTED FAKE at i={i}: {fake_prop}");
        assert!(fake_ref.is_ok(), "fuzz SOS failed to refute fake at i={i}: {fake_prop}");

        real_ok += 1;
        fake_rejected += 1;
        receipt ^= real_thm.expect("ok").seam_xor ^ fake_ref.expect("ref").seam_xor;
    }

    // 100 pairs: Linear Farkas Cones (real tight bound vs fake +1 tightened bound)
    for i in 0..100usize {
        let a = (next_u64() % 6) as i64;
        let b = (next_u64() % 6) as i64;
        let p = ((next_u64() % 5) + 1) as i64;
        let q = ((next_u64() % 5) + 1) as i64;
        let rhs = p * a + q * b;
        let real_prop = format!("forall x y, x >= {a}, y >= {b} => {p} * x + {q} * y >= {rhs}");
        let fake_prop = format!("forall x y, x >= {a}, y >= {b} => {p} * x + {q} * y >= {}", rhs + 1);

        let real_thm = check_source(&wrap_mph(&format!("theorem f{i} : {real_prop} by auto")));
        let fake_thm = check_source(&wrap_mph(&format!("theorem f{i} : {fake_prop} by auto")));
        let fake_ref = check_source(&wrap_mph(&format!("refute fr{i} tag \"NEG\" : {fake_prop} by auto")));
        assert!(real_thm.is_ok(), "fuzz Farkas real failed at i={i}: {real_prop}");
        assert!(fake_thm.is_err(), "fuzz Farkas UNSOUNDLY ACCEPTED FAKE at i={i}: {fake_prop}");
        assert!(fake_ref.is_ok(), "fuzz Farkas failed to refute fake at i={i}: {fake_prop}");

        real_ok += 1;
        fake_rejected += 1;
        receipt ^= real_thm.expect("ok").seam_xor ^ fake_ref.expect("ref").seam_xor;
    }

    // 100 pairs: Universal Modular Divisibility (`m | m*(a*n^2 + b*n + c)` vs `+ r`)
    for i in 0..100usize {
        let m = ((next_u64() % 9) + 2) as i64;
        let a = ((next_u64() % 5) + 1) as i64;
        let b = (next_u64() % 5) as i64;
        let r = ((next_u64() % ((m - 1) as u64)) + 1) as i64;
        let real_prop = format!("forall n : Nat, dvd({m}, {m} * ({a} * n^2 + {b} * n))");
        let fake_prop = format!("forall n : Nat, dvd({m}, {m} * ({a} * n^2 + {b} * n) + {r})");

        let real_thm = check_source(&wrap_mph(&format!("theorem m{i} : {real_prop} by auto")));
        let fake_thm = check_source(&wrap_mph(&format!("theorem m{i} : {fake_prop} by auto")));
        let fake_ref = check_source(&wrap_mph(&format!("refute mr{i} tag \"NEG\" : {fake_prop} by auto")));
        assert!(real_thm.is_ok(), "fuzz ModDiv real failed at i={i}: {real_prop}");
        assert!(fake_thm.is_err(), "fuzz ModDiv UNSOUNDLY ACCEPTED FAKE at i={i}: {fake_prop}");
        assert!(fake_ref.is_ok(), "fuzz ModDiv failed to refute fake at i={i}: {fake_prop}");

        real_ok += 1;
        fake_rejected += 1;
        receipt ^= real_thm.expect("ok").seam_xor ^ fake_ref.expect("ref").seam_xor;
    }

    // 100 pairs: Irrational sqrt(d) (non-square d vs perfect square k^2)
    let non_squares: [i64; 10] = [2, 3, 5, 6, 7, 8, 10, 11, 12, 15];
    for i in 0..100usize {
        let d_ns = non_squares[(next_u64() as usize) % non_squares.len()];
        let k = ((next_u64() % 12) + 1) as i64;
        let d_sq = k * k;
        let real_prop = format!("forall p q : Int, q != 0 => p^2 != {d_ns} * q^2");
        let fake_prop = format!("forall p q : Int, q != 0 => p^2 != {d_sq} * q^2");

        let real_thm = check_source(&wrap_mph(&format!("theorem s{i} : {real_prop} by auto")));
        let fake_thm = check_source(&wrap_mph(&format!("theorem s{i} : {fake_prop} by auto")));
        let fake_ref = check_source(&wrap_mph(&format!("refute sr{i} tag \"NEG\" : {fake_prop} by auto")));
        assert!(real_thm.is_ok(), "fuzz IrrationalSqrt real failed at i={i}: {real_prop}");
        assert!(fake_thm.is_err(), "fuzz IrrationalSqrt UNSOUNDLY ACCEPTED FAKE at i={i}: {fake_prop}");
        assert!(fake_ref.is_ok(), "fuzz IrrationalSqrt failed to refute fake at i={i}: {fake_prop}");

        real_ok += 1;
        fake_rejected += 1;
        receipt ^= real_thm.expect("ok").seam_xor ^ fake_ref.expect("ref").seam_xor;
    }

    // 100 pairs: Symmetric PD vs Indefinite/Asymmetric 2x2 matrices
    for i in 0..100usize {
        let a = ((next_u64() % 6) + 2) as i64;
        let b = ((next_u64() % 5) as i64) - 2;
        let c_pd = (b * b) / a + 2;
        let real_src = wrap_mph(&format!(
            "def m = mat [[{a}, {b}], [{b}, {c_pd}]]\ntheorem p{i} : pos_def(m) by matrix_pd"
        ));
        let fake_src = if i % 2 == 0 {
            // Indefinite symmetric (det <= 0)
            let b_big = a + c_pd + 1;
            wrap_mph(&format!(
                "def m = mat [[{a}, {b_big}], [{b_big}, {c_pd}]]\ntheorem p{i} : pos_def(m) by matrix_pd"
            ))
        } else {
            // Asymmetric with positive leading principal minors
            wrap_mph(&format!(
                "def m = mat [[{a}, {b}], [{}, {c_pd}]]\ntheorem p{i} : pos_def(m) by matrix_pd",
                b + 1
            ))
        };
        let real_thm = check_source(&real_src);
        let fake_thm = check_source(&fake_src);
        assert!(real_thm.is_ok(), "fuzz MatrixPd real failed at i={i}");
        assert!(fake_thm.is_err(), "fuzz MatrixPd UNSOUNDLY ACCEPTED FAKE at i={i}");

        real_ok += 1;
        fake_rejected += 1;
        receipt ^= real_thm.expect("ok").seam_xor;
    }

    (real_ok, fake_rejected, receipt)
}

#[test]
fn test_keyed_splitmix64_500_real_vs_fake_soundness_fuzz() {
    const SEED: u64 = 0x534F_554E_444E_4553; // "SOUNDNES"
    let (r1, f1, h1) = run_500_pair_fuzz(SEED);
    let (r2, f2, h2) = run_500_pair_fuzz(SEED);
    assert_eq!(r1, 500, "all 500 real proofs must be accepted");
    assert_eq!(f1, 500, "all 500 fake proofs must be rejected");
    assert_eq!((r1, f1, h1), (r2, f2, h2), "fuzz soundness receipt must replay bit-exact");
}

#[test]
fn test_rat_func_and_transcendental_real_vs_fake_soundness() {
    // 1. Real universal rational-function identities & inequalities (accepted!)
    let real_cases = [
        // Bernoulli-dilogarithm O(s^-3) exact cancellation over all s > 0
        "theorem dilog_cancel : forall s : Rat, s > 0 => (1 / s - 1 / (6 * s^3)) + (-1 / (2 * s) + 1 / (6 * s^3)) == 1 / (2 * s) by auto",
        // Theorem G6 Gamma(a,a) <-> Beta(a,1) variance-ratio bridge (including nested 1 / (1 / a)!)
        "theorem g6_bridge : forall a : Rat, a > 0 => ((a / ((a + 1)^2 * (a + 2))) / (a^2 / (a + 1)^2)) / (1 / a) == 1 / (a + 2) by auto",
        // Localized-patch Raychaudhuri-Holder sharpness on u in (0, 1)
        "theorem patch_sharp : forall u : Rat, u > 0, 1 - u > 0 => (1 - u + (u^2) / 2) / (1 - u) > 1 by auto",
        // Buchholz-Wichmann-Hagedorn Chernoff strict second-difference convexity for 0 < d < b
        "theorem chernoff_conv : forall d b : Rat, d > 0, b - d > 0 => 1 / (b + d) + 1 / (b - d) - 2 / b > 0 by auto",
        // Negative denominator exact sign-flip handling (`x < 0 => 1 / x < 0`)
        "theorem neg_den_ok : forall x : Rat, x < 0 => 1 / x < 0 by auto",
        // Nesbitt's rational inequality in native rational form!
        "theorem nesbitt_rat : forall a b c : Rat, a > 0, b > 0, c > 0 => a / (b + c) + b / (c + a) + c / (a + b) >= 3 / 2 by auto",
        // Certified transcendental pi_iv and exp_iv bounds (theta* = 1.327793... and e^(13/7) = 6.405409...)
        "theorem pi_theta_star : pi_iv(3) * (1 - 1 / sqrt_iv(3, 4)) > 132779 / 100000 by auto",
        "theorem exp_patch_rmin : exp_iv(13 / 7, 5) > 640540 / 100000 by auto",
        // Exact counterexample refutation on false r = 3 cycle-dilution claim
        "refute r3_cycle_false : forall c : Rat, c > 0, 1 - c > 0 => 2 * (1 + c^2) / 3 - c^2 <= 0 by auto",
    ];
    for (idx, body) in real_cases.iter().enumerate() {
        let src = wrap_mph(body);
        assert!(
            check_source(&src).is_ok(),
            "REAL RatFunc/transcendental case #{idx} failed: {body} -> {:?}",
            check_source(&src).err()
        );
    }

    // 2. Paired razor-thin FAKE proofs (every single one MUST be rejected!)
    let fake_cases = [
        // Omitted non-zero denominator hypothesis (`x = 1` causes 0/0!)
        "theorem fake_div_zero : forall x : Rat => (x^2 - 1) / (x - 1) == x + 1 by auto",
        // Non-strict hypothesis `s >= 0` instead of `s > 0` (`s = 0` causes 0/0!)
        "theorem fake_nonstrict_den : forall s : Rat, s >= 0 => s / s == 1 by auto",
        // Hidden nested denominator `1 / (1 / a) == a` without `a != 0` (`a = 0` causes 1/(1/0)!)
        "theorem fake_nested_div_zero : forall a : Rat => 1 / (1 / a) == a by auto",
        // Hidden `x^0 == 1` at `x = 0` without `x != 0`
        "theorem fake_zero_pow_zero : forall x : Rat => x^0 == 1 by auto",
        // Sign-flip error when denominator is negative (`x < 0 => 1 / x > 0` FALSE!)
        "theorem fake_neg_den_flip : forall x : Rat, x < 0 => 1 / x > 0 by auto",
        // Straddling denominator `b - d` when only `b > 0, d > 0` (`b = d` pole!)
        "theorem fake_straddle_pole : forall d b : Rat, d > 0, b > 0 => 1 / (b - d) > 0 by auto",
        // Razor-thin false pi_iv / exp_iv bounds
        "theorem fake_pi_low : pi_iv(4) < 314159 / 100000 by auto",
        "theorem fake_exp_high : exp_iv(13 / 7, 5) < 640540 / 100000 by auto",
    ];
    for (idx, body) in fake_cases.iter().enumerate() {
        let src = wrap_mph(body);
        assert!(
            check_source(&src).is_err(),
            "SOUNDNESS VIOLATION: FAKE RatFunc/transcendental case #{idx} WAS ACCEPTED: {body}"
        );
    }
}

#[test]
fn test_autoprover_v04_real_vs_fake_soundness() {
    // 1. Real v0.4 theorems (IdealEq, Homogeneous Variety SOS, 3-Factor Conic, Varga Closing Arc,
    //    General-d Citardauq, RationalTelescoping, RationalGeometric) — ALL MUST PASS!
    let real_v04 = [
        "theorem ideal_cavity : forall q m z e : Rat, q^2 + z * q + 1 == e, m^2 + z * m + 1 == 0 => (q - m)^2 + (2 * m + z) * (q - m) == e by auto",
        "theorem s1_quartic_ceil : forall c s : Rat, c^2 + s^2 == 1 => c^4 + s^4 <= 1 by auto",
        "theorem s1_quartic_floor : forall c s : Rat, c^2 + s^2 == 1 => c^4 + s^4 >= 1 / 2 by auto",
        "theorem s2_xy_bound : forall x y z : Rat, x^2 + y^2 + z^2 == 1 => x * y + y * z + z * x <= 1 by auto",
        "theorem brualdi_3cycle : forall d0 d1 d2 r0 r1 r2 : Rat, r0 >= 0, r1 >= 0, r2 >= 0, d0 > r0, d1 > r1, d2 > r2 => d0 * d1 * d2 > r0 * r1 * r2 by auto",
        "theorem varga_3cycle : forall d0 d1 d2 r0 r1 r2 t : Rat, d0 > 0, d1 > 0, d2 > 0, r0 > 0, r1 > 0, r2 > 0, t > 1, t^3 * r0 * r1 * r2 == d0 * d1 * d2 => (r2 * t^2 * r0 * r1) / (d0 * d1) < d2 by auto",
        "theorem secular_pole_d1 : forall d1 d2 d3 a1 : Rat, d1 < d2, d2 < d3, a1 > 0 => -a1 * (d1 - d2) * (d1 - d3) < 0 by auto",
        "theorem citardauq_gen_d : forall d s delta eps : Rat, d >= 2, s > 0, delta >= 0, 2 * (d - 1) * delta <= s, delta * (s - (d - 1) * delta) <= eps => delta <= 2 * eps / s by auto",
        "theorem rat_tele_harmonic : forall n : Nat, sum(k, 1, n, 1 / (k * (k + 1))) == n / (n + 1) by auto",
        "theorem rat_geom_third : forall n : Nat, (2 / 3) * sum(k, 0, n, (1 / 3)^k) == 1 - (1 / 3)^(n + 1) by auto",
        // v0.4.1 Phase-I Simplex shifted-conic & square-weighted OF-1B symbolic n-dependent bounds
        "theorem of1b_mckay_den : forall n d k : Rat, d >= 3, k >= 0, n * d > 2 * d^2 + 4 * d + 2 * k => n * d - d^2 - 4 * d - 2 * k > 0 by auto",
        "theorem of1b_mckay_mono : forall n d j k : Rat, d >= 3, j >= 0, k >= j, n * d > 2 * d^2 + 4 * d + 2 * k => d^2 / (n * d - d^2 - 4 * d - 2 * j) <= d^2 / (n * d - d^2 - 4 * d - 2 * k) by auto",
        "theorem of1b_mckay_2d_n : forall n d l : Rat, n > 0, d >= 3, l >= 3, n * d >= 2 * (d^2 + 4 * d + 2 * l) => d^2 / (n * d - d^2 - 4 * d - 2 * l) <= 2 * d / n by auto",
        "theorem of1b_cm_factor : forall n d j : Rat, n > 0, d >= 3, j >= 0, n * d >= 4 * j + 2 => (d * (d - 1)) / (n * d - 1 - 2 * j) <= (2 * (d - 1)) / n by auto",
    ];
    for (idx, body) in real_v04.iter().enumerate() {
        let src = wrap_mph(body);
        assert!(
            check_source(&src).is_ok(),
            "REAL v0.4 case #{idx} failed: {body} -> {:?}",
            check_source(&src).err()
        );
    }

    // 2. Paired razor-thin FAKE v0.4 claims — EVERY ONE MUST BE REJECTED!
    let fake_v04 = [
        // Weakened sphere bound (false at (3/5, 4/5): 337/625 < 3/4)
        "theorem fake_s1_tight : forall c s : Rat, c^2 + s^2 == 1 => c^4 + s^4 >= 3 / 4 by auto",
        // Missing nonnegativity in Brualdi product (d0=1 > r0=-2, d1=1 > r1=-2, d2=1 > r2=0 => 1 > 0, try r2=-1: 1 > -4 ok, try d0=-1 > r0=-2, d1=-1 > r1=-2, d2=1 > r2=0 => 1 > 0 vs r2=-1: 1 > -4, try d0=0 > r0=-1, d1=0 > r1=-1, d2=1 > r2=0 => 0 > 0 FALSE!)
        "theorem fake_brualdi_unsigned : forall d0 d1 d2 r0 r1 r2 : Rat, d0 > r0, d1 > r1, d2 > r2 => d0 * d1 * d2 > r0 * r1 * r2 by auto",
        // Non-strict t >= 1 breaks strict Varga closing arc (`t = 1` gives equality)
        "theorem fake_varga_t1 : forall d0 d1 d2 r0 r1 r2 t : Rat, d0 > 0, d1 > 0, d2 > 0, r0 > 0, r1 > 0, r2 > 0, t >= 1, t^3 * r0 * r1 * r2 == d0 * d1 * d2 => (r2 * t^2 * r0 * r1) / (d0 * d1) < d2 by auto",
        // Wrong sign in secular pole d2 (`< 0` instead of `> 0`)
        "theorem fake_secular_d2 : forall d1 d2 d3 a2 : Rat, d1 < d2, d2 < d3, a2 > 0 => -a2 * (d2 - d1) * (d2 - d3) < 0 by auto",
        // Non-strict Citardauq gap (`4*e <= s^2` allows `2*d == s`)
        "theorem fake_citardauq_eq : forall s d e : Rat, 4 * e <= s^2, d * (s - d) <= e => (2 * d - s)^2 > 0 by auto",
        // Zero denominator at k = 0 in RationalTelescoping
        "theorem fake_tele_div0 : forall n : Nat, sum(k, 0, n, 1 / (k * (k + 1))) == n / (n + 1) by auto",
        // Wrong coefficient in RationalGeometric (`1/2` instead of `2/3`)
        "theorem fake_geom_coeff : forall n : Nat, (1 / 2) * sum(k, 0, n, (1 / 3)^k) == 1 - (1 / 3)^(n + 1) by auto",
        // v0.4.1 fake OF-1B claims (dropped switching-defect threshold & weakened CM factor margin)
        "theorem fake_of1b_mckay_den : forall n d k : Rat, d >= 3, k >= 0, n * d >= 2 * k => n * d - d^2 - 4 * d - 2 * k > 0 by auto",
        "theorem fake_of1b_cm_factor : forall n d j : Rat, n > 0, d >= 3, j >= 0, n * d >= 2 * j + 2 => 1 / (n * d - 1 - 2 * j) <= 2 / (n * d) by auto",
    ];
    for (idx, body) in fake_v04.iter().enumerate() {
        let src = wrap_mph(body);
        assert!(
            check_source(&src).is_err(),
            "SOUNDNESS VIOLATION: FAKE v0.4 case #{idx} WAS ACCEPTED: {body}"
        );
    }
}

#[test]
fn test_autoprover_v05_real_vs_fake_soundness() {
    // 1. Real v0.5 universal frontier targets (PosMult, DiffSqPosMult, PowerInduction, InvolutionSum) — ALL MUST PASS!
    let real_v05 = [
        // PosMult: Brauer strict contrapositive (requires r2 > 0!) & repaired Ward edge crossover
        "theorem v05_brauer_contra : forall d1 d2 r1 r2 : Rat, d1 > 0, r1 > 0, d2 >= 0, r2 > 0, d1 * d2 <= r1 * r2, d1 > r1 => d2 < r2 by auto",
        "theorem v05_ward_cross : forall n e_edge e_bulk : Rat, n > 1, e_edge > 0, e_bulk > 0, n^2 * e_edge^3 == 1, n * e_bulk^2 == 1 => e_edge < e_bulk by auto",
        // PosMult + DiffSqPosMult: Ward-to-Citardauq edge bootstrap & sharp boundary contraction
        "theorem v05_ward_disc : forall n d s sigma eta psi e : Rat, n > 0, d >= 2, sigma > 0, eta == sigma^2, s >= sigma, n * sigma^3 > 16 * (d - 1), psi >= 0, psi^2 <= 4 / (n * sigma), e >= 0, e <= psi^2 => 4 * (d - 1) * e < s^2 by auto",
        "theorem v05_ward_delta : forall n d s sigma eta psi e delta : Rat, n > 0, d >= 2, sigma > 0, eta == sigma^2, s >= sigma, n * sigma^3 >= 16 * (d - 1), psi >= 0, psi^2 <= 4 / (n * sigma), e >= 0, e <= psi^2, delta >= 0, 2 * (d - 1) * delta <= s, delta * (s - (d - 1) * delta) <= e => delta <= sigma / (2 * (d - 1)) by auto",
        // PowerInduction: arbitrary-p Young, arbitrary-2p Huang-Yau closure, symbolic Bollobas-McKay decay, arbitrary-2p Markov
        "theorem v05_young_p : forall (p : Nat) (x y : Rat), x >= 0, y >= 0 => (p + 2) * x * y^(p + 1) <= x^(p + 2) + (p + 1) * y^(p + 2) by auto",
        "theorem v05_hy_close : forall (p : Nat) (m_top lam : Rat), m_top >= 0, lam >= 0, m_top <= ((1 - (1 / 3)^(2 * p + 2)) / 2) * (m_top + lam^(2 * p + 2)) => m_top <= lam^(2 * p + 2) by auto",
        "theorem v05_bm_decay : forall (l : Nat) (n d : Rat), n > 0 => ((2 * (d - 1)) / n)^(l + 3) * n^(l + 2) == (2 * (d - 1))^(l + 3) / n by auto",
        "theorem v05_markov_dom : forall (p : Nat) (prob eps m_mom lam : Rat), eps > 0, prob >= 0, lam >= 0, prob * eps^(2 * p + 2) <= m_mom, m_mom <= lam^(2 * p + 2) => prob <= (lam / eps)^(2 * p + 2) by auto",
        "theorem v05_markov_step : forall (p : Nat) (lam eps : Rat), eps > 0, lam > 0, lam < eps => (lam / eps)^(2 * p + 4) < (lam / eps)^(2 * p + 2) by auto",
        // Finite-ensemble involution switching IBP reversal & zero-drift antisymmetry
        "theorem v05_inv_rev : forall (m : Nat) (a b c : Rat), sum(k, 0, m, a * (m - k)^2 + b * (m - k) + c) == sum(k, 0, m, a * k^2 + b * k + c) by auto",
        "theorem v05_inv_zero : forall (m : Nat) (a b : Rat), sum(k, 0, m, (a * k^3 + b * k) - (a * (m - k)^3 + b * (m - k))) == 0 by auto",
    ];
    for (idx, body) in real_v05.iter().enumerate() {
        let src = wrap_mph(body);
        assert!(
            check_source(&src).is_ok(),
            "REAL v0.5 case #{idx} failed: {body} -> {:?}",
            check_source(&src).err()
        );
    }

    // 2. Paired razor-thin FAKE v0.5 claims — EVERY ONE MUST BE REJECTED!
    let fake_v05 = [
        // Brauer strict contrapositive fails at r2 = 0 (d2 = 0 == r2!)
        "theorem fake_v05_brauer_r2zero : forall d1 d2 r1 r2 : Rat, d1 > 0, r1 > 0, d2 >= 0, r2 >= 0, d1 * d2 <= r1 * r2, d1 > r1 => d2 < r2 by auto",
        // Ward crossover fails at n = 1 (e_edge = e_bulk = 1)
        "theorem fake_v05_ward_n1 : forall n e_edge e_bulk : Rat, n >= 1, e_edge > 0, e_bulk > 0, n^2 * e_edge^3 == 1, n * e_bulk^2 == 1 => e_edge < e_bulk by auto",
        // Ward threshold 8(d-1) fails discriminant bound
        "theorem fake_v05_ward_8 : forall n d s sigma eta psi e : Rat, n > 0, d >= 2, sigma > 0, eta == sigma^2, s >= sigma, n * sigma^3 >= 8 * (d - 1), psi >= 0, psi^2 <= 4 / (n * sigma), e >= 0, e <= psi^2 => 4 * (d - 1) * e <= s^2 by auto",
        // Arbitrary-p Young missing x >= 0 fails at p=0, x=-1, y=1 or p=1, x=-2, y=1
        "theorem fake_v05_young_sign : forall (p : Nat) (x y : Rat), y >= 0 => (p + 2) * x * y^(p + 1) <= x^(p + 2) + (p + 1) * y^(p + 2) by auto",
        // Arbitrary-2p Markov strict step decay missing lam < eps fails at lam = eps
        "theorem fake_v05_markov_eq : forall (p : Nat) (lam eps : Rat), eps > 0, lam > 0 => (lam / eps)^(2 * p + 4) < (lam / eps)^(2 * p + 2) by auto",
        // Non-antisymmetric involution sum (`+` instead of `-`) is NOT identically zero!
        "theorem fake_v05_inv_sym : forall (m : Nat) (a b : Rat), sum(k, 0, m, (a * k^2 + b * k) + (a * (m - k)^2 + b * (m - k))) == 0 by auto",
    ];
    for (idx, body) in fake_v05.iter().enumerate() {
        let src = wrap_mph(body);
        assert!(
            check_source(&src).is_err(),
            "SOUNDNESS VIOLATION: FAKE v0.5 case #{idx} WAS ACCEPTED: {body}"
        );
    }

    // 3. White-box LCF kernel forgery traps for DiffSqPosMult (strict > rejected, wrong A - B rejected)
    let a_e = Expr::Var("a".to_string());
    let b_e = Expr::Var("b".to_string());
    let zero_e = Expr::IntLit(BigInt::zero());
    let a2 = MPoly::var(2, 0).expect("a");
    let b2 = MPoly::var(2, 1).expect("b");
    let strict_diff_prop = PropExpr::Forall {
        vars: vec!["a".to_string(), "b".to_string()],
        domain: Domain::Rat,
        hyps: vec![
            PropExpr::Rel(RelOp::Ge, a_e.clone(), zero_e.clone()),
            PropExpr::Rel(RelOp::Ge, b_e.clone(), zero_e.clone()),
            PropExpr::Rel(
                RelOp::Ge,
                Expr::Bin(
                    BinOp::Sub,
                    Box::new(Expr::Bin(BinOp::Mul, Box::new(a_e.clone()), Box::new(a_e.clone()))),
                    Box::new(Expr::Bin(BinOp::Mul, Box::new(b_e.clone()), Box::new(b_e.clone()))),
                ),
                zero_e.clone(),
            ),
        ],
        body: Box::new(PropExpr::Rel(RelOp::Gt, a_e, b_e)),
    };
    let hyps_ab = vec![
        (a2.clone(), false, false),
        (b2.clone(), false, false),
        (a2.mul(&a2).sub(&b2.mul(&b2)), false, false),
    ];
    assert_forged_rejected(
        "W22_DIFF_SQ_POS_MULT_STRICT_ESCAPE",
        &strict_diff_prop,
        AutoPlan::Sos {
            vars: vec!["a".to_string(), "b".to_string()],
            domain: Domain::Rat,
            hyps: hyps_ab,
            goal_poly: a2.sub(&b2),
            cert: SosCert {
                strategy: SosStrategy::PosMultPositivstellensatz,
                nvars: 2,
                goal_strict: true,
                kind: SosCertKind::DiffSqPosMult {
                    idx_a: 0,
                    idx_b: 1,
                    scale: BigRat::one(),
                    mult_poly: MPoly::one(2),
                    mult_terms: vec![SosTerm {
                        coeff: BigRat::one(),
                        hyp_mask: vec![],
                        poly: MPoly::one(2),
                    }],
                    eq_cofactors: vec![],
                    prod_terms: vec![SosTerm {
                        coeff: BigRat::one(),
                        hyp_mask: vec![2],
                        poly: MPoly::one(2),
                    }],
                },
            },
        },
        false,
    );
}


