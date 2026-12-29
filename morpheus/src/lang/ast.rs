// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
//! AST definitions for the Morpheus mathematical proof language (.mph).

use crate::math::BigInt;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum LatticeLevel {
    L0Untrusted = 0,
    L1Sanitized = 1,
    L2Numeric = 2,
    L3Kernel = 3,
    L4Sealed = 4,
}

impl LatticeLevel {
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "L0_Untrusted" | "L0" => Some(Self::L0Untrusted),
            "L1_Sanitized" | "L1" => Some(Self::L1Sanitized),
            "L2_Numeric" | "L2" => Some(Self::L2Numeric),
            "L3_Kernel" | "L3" => Some(Self::L3Kernel),
            "L4_Sealed" | "L4" => Some(Self::L4Sealed),
            _ => None,
        }
    }

    pub fn as_str(&self) -> &'static str {
        match self {
            Self::L0Untrusted => "L0_Untrusted",
            Self::L1Sanitized => "L1_Sanitized",
            Self::L2Numeric => "L2_Numeric",
            Self::L3Kernel => "L3_Kernel",
            Self::L4Sealed => "L4_Sealed",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Pow,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RelOp {
    Eq,
    Neq,
    Lt,
    Le,
    Gt,
    Ge,
}

impl RelOp {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Eq => "==",
            Self::Neq => "!=",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Domain {
    Rat,
    Int,
    Nat,
}

impl Domain {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Rat => "Rat",
            Self::Int => "Int",
            Self::Nat => "Nat",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Expr {
    IntLit(BigInt),
    Var(String),
    Neg(Box<Expr>),
    Abs(Box<Expr>),
    Bin(BinOp, Box<Expr>, Box<Expr>),
    PolyLit(Vec<Expr>),
    MatLit(Vec<Vec<Expr>>),
    Call(String, Vec<Expr>),
    Sum {
        var: String,
        lo: Box<Expr>,
        hi: Box<Expr>,
        body: Box<Expr>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PropExpr {
    Rel(RelOp, Expr, Expr),
    Dvd(Expr, Expr),
    Congruent(Expr, Expr, Expr),
    Coprime(Expr, Expr),
    TotallyReal(Expr),
    PosDef(Expr),
    InInterval(Expr, Expr),
    Forall {
        vars: Vec<String>,
        domain: Domain,
        hyps: Vec<PropExpr>,
        body: Box<PropExpr>,
    },
    /// Multi-domain universal quantifier `forall (p : Nat) (x y : Rat), hyps => body` (`v0.5`).
    MultiForall {
        binders: Vec<(Vec<String>, Domain)>,
        hyps: Vec<PropExpr>,
        body: Box<PropExpr>,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Tactic {
    Auto,
    ExactRatEq,
    ExactRatNeq,
    ExactRatIneq,
    ExactIntDvd,
    ExactIntMod,
    PolyEq,
    PolyDvd,
    SturmRoots,
    HermiteSylvester,
    MatrixDet,
    MatrixPd,
    IntervalBound,
    CorrespondenceBound,
    PolyIdentity,
    IdealEq,
    SosCert,
    FarkasLinear,
    SumInduction,
    PowerInduction,
    ModDivInduction,
    BezoutCoprime,
    IrrationalSqrt,
    RatFunc,
    Counterexample,
    FolAuto,
}

impl Tactic {
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "auto" => Some(Self::Auto),
            "exact_rat_eq" => Some(Self::ExactRatEq),
            "exact_rat_neq" => Some(Self::ExactRatNeq),
            "exact_rat_ineq" => Some(Self::ExactRatIneq),
            "exact_int_dvd" => Some(Self::ExactIntDvd),
            "exact_int_mod" => Some(Self::ExactIntMod),
            "poly_eq" => Some(Self::PolyEq),
            "poly_dvd" => Some(Self::PolyDvd),
            "sturm_roots" => Some(Self::SturmRoots),
            "hermite_sylvester" => Some(Self::HermiteSylvester),
            "matrix_det" => Some(Self::MatrixDet),
            "matrix_pd" => Some(Self::MatrixPd),
            "interval_bound" => Some(Self::IntervalBound),
            "correspondence_bound" => Some(Self::CorrespondenceBound),
            "poly_identity" => Some(Self::PolyIdentity),
            "ideal_eq" => Some(Self::IdealEq),
            "sos_cert" => Some(Self::SosCert),
            "farkas_linear" => Some(Self::FarkasLinear),
            "sum_induction" => Some(Self::SumInduction),
            "power_induction" => Some(Self::PowerInduction),
            "mod_div_induction" => Some(Self::ModDivInduction),
            "bezout_coprime" => Some(Self::BezoutCoprime),
            "irrational_sqrt" => Some(Self::IrrationalSqrt),
            "rat_func" => Some(Self::RatFunc),
            "counterexample" => Some(Self::Counterexample),
            "fol_auto" => Some(Self::FolAuto),
            _ => None,
        }
    }

    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::ExactRatEq => "exact_rat_eq",
            Self::ExactRatNeq => "exact_rat_neq",
            Self::ExactRatIneq => "exact_rat_ineq",
            Self::ExactIntDvd => "exact_int_dvd",
            Self::ExactIntMod => "exact_int_mod",
            Self::PolyEq => "poly_eq",
            Self::PolyDvd => "poly_dvd",
            Self::SturmRoots => "sturm_roots",
            Self::HermiteSylvester => "hermite_sylvester",
            Self::MatrixDet => "matrix_det",
            Self::MatrixPd => "matrix_pd",
            Self::IntervalBound => "interval_bound",
            Self::CorrespondenceBound => "correspondence_bound",
            Self::PolyIdentity => "poly_identity",
            Self::IdealEq => "ideal_eq",
            Self::SosCert => "sos_cert",
            Self::FarkasLinear => "farkas_linear",
            Self::SumInduction => "sum_induction",
            Self::PowerInduction => "power_induction",
            Self::ModDivInduction => "mod_div_induction",
            Self::BezoutCoprime => "bezout_coprime",
            Self::IrrationalSqrt => "irrational_sqrt",
            Self::RatFunc => "rat_func",
            Self::Counterexample => "counterexample",
            Self::FolAuto => "fol_auto",
        }
    }
}

#[derive(Clone, Debug)]
pub enum Decl {
    Def {
        name: String,
        expr: Expr,
        line: usize,
    },
    Theorem {
        name: String,
        prop: PropExpr,
        tactic: Tactic,
        line: usize,
    },
    FolTheorem {
        name: String,
        theory: String,
        formula_src: String,
        line: usize,
    },
    Refute {
        name: String,
        tag: Option<String>,
        prop: PropExpr,
        tactic: Tactic,
        line: usize,
    },
    Correspondence {
        name: String,
        tag: Option<String>,
        var_name: Option<String>,
        witnesses: Vec<Expr>,
        diff_expr: Expr,
        bound_expr: Expr,
        tactic: Tactic,
        line: usize,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PrismaFlow {
    pub identified: u64,
    pub screened: u64,
    pub eligible: u64,
    pub included: u64,
    pub line: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SourceId {
    Doi(String),
    Id(String),
    Url(String),
}

impl SourceId {
    pub fn kind_str(&self) -> &'static str {
        match self {
            Self::Doi(_) => "doi",
            Self::Id(_) => "id",
            Self::Url(_) => "url",
        }
    }

    pub fn value(&self) -> &str {
        match self {
            Self::Doi(s) | Self::Id(s) | Self::Url(s) => s.as_str(),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PrimarySource {
    pub key: String,
    pub apa: String,
    pub identifier: SourceId,
    pub line: usize,
}

#[derive(Clone, Debug)]
pub struct Module {
    pub name: String,
    pub paper: Option<String>,
    pub author: Option<String>,
    pub model: Option<String>,
    pub level: LatticeLevel,
    pub prisma: Option<PrismaFlow>,
    pub sources: Vec<PrimarySource>,
    pub decls: Vec<Decl>,
}
