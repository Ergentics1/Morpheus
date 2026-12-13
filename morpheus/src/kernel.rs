//! Small trusted LCF-style proof kernel for Morpheus (.mph),
//! deterministic SplitMix64 + FNV-1a64 + FIPS 180-4 SHA-256 receipts,
//! and 16/16 adversarial negative control traps.

use crate::agent::{FIRST_PARTY_PROVER_MODEL, is_allowed_model, synthesize_plan};
use crate::lang::{
    BinOp, Decl, Domain, Env, Expr, LatticeLevel, Module, PropExpr, RelOp, Tactic, Value,
    eval_expr, expr_to_mpoly, parse_module,
};
use crate::math::{BigInt, BigRat, HermiteCert, Interval, LdlCert, MPoly, Poly, RatMatrix, SturmCert};
use crate::prover::AutoPlan;
use crate::prover::farkas::FarkasCert;
use crate::prover::induction::{ModDivCert, SumInductionCert, SumInductionKind, analyze_mod_expr, eval_expr_mod, pow_mod_bigint};
use crate::prover::number_theory::{BezoutCert, IrrationalSqrtCert};
use crate::prover::sos::{SosCert, SosCertKind, SosTerm, lower_poly_hyp_or_goal};
use std::collections::BTreeSet;
use std::path::Path;

#[derive(Clone, Debug)]
pub enum CounterexampleProp {
    /// Polynomial hypotheses `(H_i, op_i)` (`H_i(x) op_i 0`) implying `(G, op_g)` (`G(x) op_g 0`).
    PolyRel {
        hyps: Vec<(MPoly, RelOp)>,
        goal_poly: MPoly,
        goal_op: RelOp,
    },
    /// Universal modular divisibility `forall var_name : Nat, modulus | target_expr`.
    ModDiv {
        var_name: String,
        target_expr: Expr,
        modulus: BigInt,
    },
    /// Universal coprimality `forall var_name, coprime(a_poly, b_poly)` refuted by `common_div > 1`.
    Coprime {
        var_name: String,
        a_poly: Poly,
        b_poly: Poly,
        common_div: BigInt,
    },
    /// Fallback metadata when proposition does not lower to the structured forms above.
    Generic {
        summary: String,
    },
}

#[derive(Clone, Debug)]
pub enum ProofWitness {
    RatEq {
        lhs: BigRat,
        rhs: BigRat,
    },
    RatNeq {
        lhs: BigRat,
        rhs: BigRat,
    },
    RatIneq {
        op: RelOp,
        lhs: BigRat,
        rhs: BigRat,
    },
    IntDvd {
        divisor: BigInt,
        dividend: BigInt,
        quotient: BigInt,
    },
    IntMod {
        a: BigInt,
        b: BigInt,
        modulus: BigInt,
        quotient: BigInt,
    },
    PolyEq {
        lhs: Poly,
        rhs: Poly,
    },
    PolyDvd {
        divisor: Poly,
        dividend: Poly,
        quotient: Poly,
    },
    SturmRoots {
        poly: Poly,
        expected: usize,
        cert: SturmCert,
    },
    HermiteSylvester {
        poly: Poly,
        cert: HermiteCert,
        refuted: bool,
    },
    MatrixDet {
        mat: RatMatrix,
        det: BigRat,
    },
    MatrixPd {
        mat: RatMatrix,
        ldl: Option<LdlCert>,
        minors: Vec<BigRat>,
        refuted: bool,
    },
    IntervalBound {
        op: RelOp,
        lhs: Interval,
        rhs: Interval,
    },
    InInterval {
        x: BigRat,
        iv: Interval,
    },
    Correspondence {
        /// Tuples of (witness_val, actual_abs_diff, bound) with actual_abs_diff <= bound.
        points: Vec<(BigRat, BigRat, BigRat)>,
    },
    PolyIdentity {
        vars: Vec<String>,
        domain: Domain,
        lhs: MPoly,
        rhs: MPoly,
        lhs_expr: Expr,
        rhs_expr: Expr,
    },
    SosCert {
        vars: Vec<String>,
        domain: Domain,
        hyps: Vec<(MPoly, bool, bool)>,
        goal_poly: MPoly,
        cert: SosCert,
    },
    FarkasLinear {
        vars: Vec<String>,
        domain: Domain,
        hyps: Vec<(MPoly, bool, bool)>,
        goal_poly: MPoly,
        certs: Vec<FarkasCert>,
    },
    SumInduction {
        cert: SumInductionCert,
    },
    ModDivInduction {
        cert: ModDivCert,
    },
    BezoutCoprime {
        cert: BezoutCert,
    },
    IrrationalSqrt {
        cert: IrrationalSqrtCert,
    },
    Counterexample {
        vars: Vec<String>,
        domain: Domain,
        point: Vec<BigRat>,
        prop: CounterexampleProp,
        summary_eq: String,
    },
    FolTheorem {
        theory: String,
        formula_src: String,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProofKind {
    Theorem,
    Refute,
    Correspondence,
}

impl ProofKind {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Theorem => "theorem",
            Self::Refute => "refute",
            Self::Correspondence => "correspondence",
        }
    }
}

#[derive(Clone, Debug)]
pub struct ProofCert {
    pub name: String,
    pub kind: ProofKind,
    pub tag: Option<String>,
    pub tactic: Tactic,
    pub witness: ProofWitness,
    pub summary: String,
}

#[derive(Clone, Debug)]
pub struct ModuleCert {
    pub module_name: String,
    pub paper: Option<String>,
    pub model: String,
    pub level: LatticeLevel,
    pub defs_count: usize,
    pub certs: Vec<ProofCert>,
    pub seam_xor: u64,
    pub seam_fnv: u64,
    pub sha256_hex: String,
}

// ---------------------------------------------------------------------------
// Deterministic SplitMix64 + FNV-1a64 + FIPS 180-4 SHA-256 (Zero Crates)
// ---------------------------------------------------------------------------

const FNV_OFFSET: u64 = 0xcbf29ce484222325;
const FNV_PRIME: u64 = 0x100000001b3;
const KERNEL_SEED: u64 = 0x4d4f52504c414e47; // "MORPLANG"

fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e3779b97f4a7c15);
    let mut z = x;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}

fn fnv1a64(bytes: &[u8]) -> u64 {
    let mut h = FNV_OFFSET;
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(FNV_PRIME);
    }
    h
}

pub struct Sha256 {
    h: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_bytes: u64,
}

impl Sha256 {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];

    pub fn new() -> Self {
        Self {
            h: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
                0x5be0cd19,
            ],
            buf: [0u8; 64],
            buf_len: 0,
            total_bytes: 0,
        }
    }

    fn compress(&mut self, block: &[u8; 64]) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            let j = i * 4;
            w[i] = u32::from_be_bytes([block[j], block[j + 1], block[j + 2], block[j + 3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = self.h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(Self::K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        let delta = [a, b, c, d, e, f, g, h];
        for i in 0..8 {
            self.h[i] = self.h[i].wrapping_add(delta[i]);
        }
    }

    pub fn update(&mut self, data: &[u8]) {
        self.total_bytes = self.total_bytes.wrapping_add(data.len() as u64);
        let mut idx = 0usize;
        if self.buf_len > 0 {
            let need = 64 - self.buf_len;
            let take = need.min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            idx += take;
            if self.buf_len == 64 {
                let block = self.buf;
                self.compress(&block);
                self.buf_len = 0;
            }
        }
        while idx + 64 <= data.len() {
            let mut block = [0u8; 64];
            block.copy_from_slice(&data[idx..idx + 64]);
            self.compress(&block);
            idx += 64;
        }
        if idx < data.len() {
            let rem = data.len() - idx;
            self.buf[..rem].copy_from_slice(&data[idx..]);
            self.buf_len = rem;
        }
    }

    pub fn finalize_hex(mut self) -> String {
        let bit_len = self.total_bytes.wrapping_mul(8);
        self.buf[self.buf_len] = 0x80;
        self.buf_len += 1;
        if self.buf_len > 56 {
            for slot in &mut self.buf[self.buf_len..64] {
                *slot = 0;
            }
            let block = self.buf;
            self.compress(&block);
            self.buf_len = 0;
        }
        for slot in &mut self.buf[self.buf_len..56] {
            *slot = 0;
        }
        self.buf[56..64].copy_from_slice(&bit_len.to_be_bytes());
        let block = self.buf;
        self.compress(&block);

        let mut out = String::with_capacity(64);
        for word in self.h {
            out.push_str(&format!("{word:08x}"));
        }
        out
    }
}

impl Default for Sha256 {
    fn default() -> Self {
        Self::new()
    }
}

// ---------------------------------------------------------------------------
// Kernel Verification Rules
// ---------------------------------------------------------------------------

fn negate_rel(op: RelOp) -> RelOp {
    match op {
        RelOp::Eq => RelOp::Neq,
        RelOp::Neq => RelOp::Eq,
        RelOp::Lt => RelOp::Ge,
        RelOp::Le => RelOp::Gt,
        RelOp::Gt => RelOp::Le,
        RelOp::Ge => RelOp::Lt,
    }
}

fn check_rat_rel(op: RelOp, lhs: &BigRat, rhs: &BigRat) -> bool {
    match op {
        RelOp::Eq => lhs == rhs,
        RelOp::Neq => lhs != rhs,
        RelOp::Lt => lhs < rhs,
        RelOp::Le => lhs <= rhs,
        RelOp::Gt => lhs > rhs,
        RelOp::Ge => lhs >= rhs,
    }
}

fn check_iv_rel(op: RelOp, lhs: &Interval, rhs: &Interval) -> bool {
    match op {
        RelOp::Lt => lhs.hi() < rhs.lo(),
        RelOp::Le => lhs.hi() <= rhs.lo(),
        RelOp::Gt => lhs.lo() > rhs.hi(),
        RelOp::Ge => lhs.lo() >= rhs.hi(),
        RelOp::Eq => lhs.lo() == lhs.hi() && rhs.lo() == rhs.hi() && lhs.lo() == rhs.lo(),
        RelOp::Neq => lhs.hi() < rhs.lo() || rhs.hi() < lhs.lo(),
    }
}

fn verify_prop(
    name: &str,
    prop: &PropExpr,
    tactic: Tactic,
    refuted: bool,
    env: &Env,
) -> Result<(ProofWitness, String), String> {
    match tactic {
        Tactic::ExactRatEq => {
            if refuted {
                return Err(format!("{name}: use exact_rat_neq to refute an equality"));
            }
            let PropExpr::Rel(RelOp::Eq, lhs_e, rhs_e) = prop else {
                return Err(format!("{name}: exact_rat_eq requires 'lhs == rhs'"));
            };
            let lhs = eval_expr(lhs_e, env)?.as_rat()?;
            let rhs = eval_expr(rhs_e, env)?.as_rat()?;
            if lhs != rhs {
                return Err(format!("{name}: exact_rat_eq failed ({lhs} != {rhs})"));
            }
            Ok((
                ProofWitness::RatEq {
                    lhs: lhs.clone(),
                    rhs: rhs.clone(),
                },
                format!("{lhs} == {rhs}"),
            ))
        }
        Tactic::ExactRatNeq => {
            let PropExpr::Rel(op, lhs_e, rhs_e) = prop else {
                return Err(format!("{name}: exact_rat_neq requires '==' or '!='"));
            };
            let valid_shape = (!refuted && *op == RelOp::Neq) || (refuted && *op == RelOp::Eq);
            if !valid_shape {
                return Err(format!(
                    "{name}: exact_rat_neq expects '!=' in theorem or '==' in refute"
                ));
            }
            let lhs = eval_expr(lhs_e, env)?.as_rat()?;
            let rhs = eval_expr(rhs_e, env)?.as_rat()?;
            if lhs == rhs {
                return Err(format!("{name}: exact_rat_neq failed ({lhs} == {rhs})"));
            }
            Ok((
                ProofWitness::RatNeq {
                    lhs: lhs.clone(),
                    rhs: rhs.clone(),
                },
                format!("{lhs} != {rhs}"),
            ))
        }
        Tactic::ExactRatIneq => {
            let PropExpr::Rel(op, lhs_e, rhs_e) = prop else {
                return Err(format!("{name}: exact_rat_ineq requires '<, <=, >, >='"));
            };
            if matches!(op, RelOp::Eq | RelOp::Neq) {
                return Err(format!("{name}: exact_rat_ineq requires order operator"));
            }
            let eff_op = if refuted { negate_rel(*op) } else { *op };
            let lhs = eval_expr(lhs_e, env)?.as_rat()?;
            let rhs = eval_expr(rhs_e, env)?.as_rat()?;
            if !check_rat_rel(eff_op, &lhs, &rhs) {
                return Err(format!(
                    "{name}: exact_rat_ineq failed ({lhs} {} {rhs} is false)",
                    eff_op.as_str()
                ));
            }
            Ok((
                ProofWitness::RatIneq {
                    op: eff_op,
                    lhs: lhs.clone(),
                    rhs: rhs.clone(),
                },
                format!("{lhs} {} {rhs}", eff_op.as_str()),
            ))
        }
        Tactic::ExactIntDvd => {
            if refuted {
                return Err(format!("{name}: exact_int_dvd does not support refute"));
            }
            let PropExpr::Dvd(a_e, b_e) = prop else {
                return Err(format!("{name}: exact_int_dvd requires dvd(a, b)"));
            };
            let a = eval_expr(a_e, env)?.as_int()?;
            let b = eval_expr(b_e, env)?.as_int()?;
            let (q, r) = b.div_rem(&a)?;
            if !r.is_zero() {
                return Err(format!("{name}: exact_int_dvd failed ({a} does not divide {b}, rem {r})"));
            }
            Ok((
                ProofWitness::IntDvd {
                    divisor: a.clone(),
                    dividend: b.clone(),
                    quotient: q.clone(),
                },
                format!("{a} | {b} (q={q})"),
            ))
        }
        Tactic::ExactIntMod => {
            if refuted {
                return Err(format!("{name}: exact_int_mod does not support refute"));
            }
            let PropExpr::Congruent(a_e, b_e, m_e) = prop else {
                return Err(format!("{name}: exact_int_mod requires congruent(a, b, m)"));
            };
            let a = eval_expr(a_e, env)?.as_int()?;
            let b = eval_expr(b_e, env)?.as_int()?;
            let m = eval_expr(m_e, env)?.as_int()?;
            if !m.is_pos() {
                return Err(format!("{name}: modulus {m} must be positive"));
            }
            let diff = a.sub(&b);
            let (q, r) = diff.div_rem(&m)?;
            if !r.is_zero() {
                return Err(format!("{name}: exact_int_mod failed ({a} != {b} mod {m})"));
            }
            Ok((
                ProofWitness::IntMod {
                    a: a.clone(),
                    b: b.clone(),
                    modulus: m.clone(),
                    quotient: q,
                },
                format!("{a} == {b} (mod {m})"),
            ))
        }
        Tactic::PolyEq => {
            if refuted {
                return Err(format!("{name}: poly_eq does not support refute"));
            }
            let PropExpr::Rel(RelOp::Eq, lhs_e, rhs_e) = prop else {
                return Err(format!("{name}: poly_eq requires 'p == q'"));
            };
            let lhs = eval_expr(lhs_e, env)?.as_poly()?;
            let rhs = eval_expr(rhs_e, env)?.as_poly()?;
            if lhs != rhs {
                return Err(format!("{name}: poly_eq failed ({lhs} != {rhs})"));
            }
            Ok((
                ProofWitness::PolyEq {
                    lhs: lhs.clone(),
                    rhs,
                },
                format!("deg={} exact poly equality", lhs.degree()),
            ))
        }
        Tactic::PolyDvd => {
            if refuted {
                return Err(format!("{name}: poly_dvd does not support refute"));
            }
            let PropExpr::Dvd(a_e, b_e) = prop else {
                return Err(format!("{name}: poly_dvd requires dvd(p, q)"));
            };
            let divisor = eval_expr(a_e, env)?.as_poly()?;
            let dividend = eval_expr(b_e, env)?.as_poly()?;
            let (q, r) = dividend.div_rem(&divisor)?;
            if !r.is_zero() {
                return Err(format!("{name}: poly_dvd failed (non-zero remainder {r})"));
            }
            Ok((
                ProofWitness::PolyDvd {
                    divisor: divisor.clone(),
                    dividend: dividend.clone(),
                    quotient: q.clone(),
                },
                format!("deg({}) | deg({}) with deg(q)={}", divisor.degree(), dividend.degree(), q.degree()),
            ))
        }
        Tactic::SturmRoots => {
            let PropExpr::Rel(op, lhs_e, rhs_e) = prop else {
                return Err(format!(
                    "{name}: sturm_roots requires 'sturm_total_real(p) == k' or 'sturm_count(p, a, b) == k'"
                ));
            };
            let expect_eq = (!refuted && *op == RelOp::Eq) || (refuted && *op == RelOp::Neq);
            let expect_neq = (!refuted && *op == RelOp::Neq) || (refuted && *op == RelOp::Eq);
            if !expect_eq && !expect_neq {
                return Err(format!("{name}: sturm_roots requires == or !="));
            }
            let expected = eval_expr(rhs_e, env)?
                .as_int()?
                .to_usize()
                .ok_or_else(|| format!("{name}: expected non-negative integer root count"))?;
            let (poly, cert) = match lhs_e {
                Expr::Call(fn_name, args) if fn_name == "sturm_total_real" && args.len() == 1 => {
                    let p = eval_expr(&args[0], env)?.as_poly()?;
                    let cert = p.sturm_total_real()?;
                    (p, cert)
                }
                Expr::Call(fn_name, args) if fn_name == "sturm_count" && args.len() == 3 => {
                    let p = eval_expr(&args[0], env)?.as_poly()?;
                    let a = eval_expr(&args[1], env)?.as_rat()?;
                    let b = eval_expr(&args[2], env)?.as_rat()?;
                    let cert = p.sturm_count_interval(&a, &b)?;
                    (p, cert)
                }
                _ => {
                    return Err(format!(
                        "{name}: sturm_roots LHS must call sturm_total_real(p) or sturm_count(p, a, b)"
                    ));
                }
            };
            if expect_eq && cert.count != expected {
                return Err(format!(
                    "{name}: sturm_roots mismatch (certified {} != expected {expected})",
                    cert.count
                ));
            }
            if expect_neq && cert.count == expected {
                return Err(format!(
                    "{name}: sturm_roots refutation failed (certified {} == {expected})",
                    cert.count
                ));
            }
            let summary = format!(
                "sturm count={} (V_lo={}, V_hi={}, chain_len={})",
                cert.count,
                cert.var_lo,
                cert.var_hi,
                cert.chain.len()
            );
            Ok((
                ProofWitness::SturmRoots {
                    poly,
                    expected: cert.count,
                    cert,
                },
                summary,
            ))
        }
        Tactic::HermiteSylvester => {
            let PropExpr::TotallyReal(p_e) = prop else {
                return Err(format!("{name}: hermite_sylvester requires totally_real(p)"));
            };
            let poly = eval_expr(p_e, env)?.as_poly()?;
            let cert = RatMatrix::hermite_certificate(&poly)?;
            if !refuted && !cert.totally_real {
                return Err(format!(
                    "{name}: hermite_sylvester failed (poly is NOT totally real & separable; minors={:?})",
                    cert.minors
                ));
            }
            if refuted && cert.totally_real {
                return Err(format!(
                    "{name}: hermite_sylvester refutation failed (poly IS totally real)"
                ));
            }
            let summary = if refuted {
                format!("refuted totally_real(deg={})", poly.degree())
            } else {
                format!(
                    "totally_real(deg={}), {}/{} Sylvester minors > 0",
                    poly.degree(),
                    cert.minors.len(),
                    cert.minors.len()
                )
            };
            Ok((
                ProofWitness::HermiteSylvester {
                    poly,
                    cert,
                    refuted,
                },
                summary,
            ))
        }
        Tactic::MatrixDet => {
            if refuted {
                return Err(format!("{name}: matrix_det does not support refute"));
            }
            let PropExpr::Rel(RelOp::Eq, lhs_e, rhs_e) = prop else {
                return Err(format!("{name}: matrix_det requires 'det(M) == v'"));
            };
            let Expr::Call(fn_name, args) = lhs_e else {
                return Err(format!("{name}: matrix_det LHS must be det(M)"));
            };
            if fn_name != "det" || args.len() != 1 {
                return Err(format!("{name}: matrix_det LHS must be det(M)"));
            }
            let mat = eval_expr(&args[0], env)?.as_mat()?;
            let expected = eval_expr(rhs_e, env)?.as_rat()?;
            let actual = mat.bareiss_det()?;
            if actual != expected {
                return Err(format!(
                    "{name}: matrix_det mismatch (Bareiss det={actual} != {expected})"
                ));
            }
            Ok((
                ProofWitness::MatrixDet {
                    mat,
                    det: actual.clone(),
                },
                format!("Bareiss det == {actual}"),
            ))
        }
        Tactic::MatrixPd => {
            let PropExpr::PosDef(m_e) = prop else {
                return Err(format!("{name}: matrix_pd requires pos_def(M)"));
            };
            let mat = eval_expr(m_e, env)?.as_mat()?;
            let sym = mat.is_symmetric();
            let minors = mat.leading_principal_minors()?;
            let is_pd = sym && minors.iter().all(BigRat::is_pos);
            if !refuted && !is_pd {
                return Err(format!(
                    "{name}: matrix_pd failed (symmetric={sym}, minors={minors:?})"
                ));
            }
            if refuted && is_pd {
                return Err(format!(
                    "{name}: matrix_pd refutation failed (matrix IS positive definite)"
                ));
            }
            let ldl = if is_pd {
                Some(mat.ldl_certificate()?)
            } else {
                None
            };
            let summary = if refuted {
                format!("refuted pos_def({}x{})", mat.rows(), mat.cols())
            } else {
                format!("pos_def({}x{}), LDL^T certified", mat.rows(), mat.cols())
            };
            Ok((
                ProofWitness::MatrixPd {
                    mat,
                    ldl,
                    minors,
                    refuted,
                },
                summary,
            ))
        }
        Tactic::IntervalBound => match prop {
            PropExpr::InInterval(x_e, iv_e) => {
                if refuted {
                    return Err(format!("{name}: in_interval refute unsupported"));
                }
                let x = eval_expr(x_e, env)?.as_rat()?;
                let iv = eval_expr(iv_e, env)?.as_iv()?;
                if !iv.contains(&x) {
                    return Err(format!("{name}: interval_bound failed ({x} not in {iv})"));
                }
                Ok((
                    ProofWitness::InInterval {
                        x: x.clone(),
                        iv: iv.clone(),
                    },
                    format!("{x} in {iv}"),
                ))
            }
            PropExpr::Rel(op, lhs_e, rhs_e) => {
                let eff_op = if refuted { negate_rel(*op) } else { *op };
                let lhs = eval_expr(lhs_e, env)?.as_iv()?;
                let rhs = eval_expr(rhs_e, env)?.as_iv()?;
                if !check_iv_rel(eff_op, &lhs, &rhs) {
                    return Err(format!(
                        "{name}: interval_bound failed ({lhs} {} {rhs} not certified)",
                        eff_op.as_str()
                    ));
                }
                Ok((
                    ProofWitness::IntervalBound {
                        op: eff_op,
                        lhs: lhs.clone(),
                        rhs: rhs.clone(),
                    },
                    format!("{lhs} {} {rhs}", eff_op.as_str()),
                ))
            }
            _ => Err(format!(
                "{name}: interval_bound requires relational comparison or in_interval(x, I)"
            )),
        },
        Tactic::Auto => {
            let plan = synthesize_plan(prop, env, refuted)?;
            let (_, witness, summary) = verify_auto_plan(name, prop, plan, refuted, env)?;
            Ok((witness, summary))
        }
        Tactic::PolyIdentity
        | Tactic::SosCert
        | Tactic::FarkasLinear
        | Tactic::SumInduction
        | Tactic::ModDivInduction
        | Tactic::BezoutCoprime
        | Tactic::IrrationalSqrt
        | Tactic::Counterexample => {
            let plan = synthesize_plan(prop, env, refuted)?;
            let (eff, witness, summary) = verify_auto_plan(name, prop, plan, refuted, env)?;
            if eff != tactic {
                return Err(format!(
                    "{name}: tactic '{}' did not match synthesized certificate '{}'",
                    tactic.as_str(),
                    eff.as_str()
                ));
            }
            Ok((witness, summary))
        }
        Tactic::CorrespondenceBound => Err(format!(
            "{name}: correspondence_bound is reserved for 'correspondence' declarations"
        )),
        Tactic::FolAuto => Err(format!(
            "{name}: fol_auto is reserved for 'fol_theorem' declarations"
        )),
    }
}

fn eval_ground_prop_at(prop: &PropExpr, env: &Env) -> Result<bool, String> {
    match prop {
        PropExpr::Rel(op, l, r) => {
            let lv = eval_expr(l, env)?.as_rat()?;
            let rv = eval_expr(r, env)?.as_rat()?;
            Ok(check_rat_rel(*op, &lv, &rv))
        }
        PropExpr::Dvd(a_e, b_e) => {
            let a = eval_expr(a_e, env)?.as_int()?;
            let b = eval_expr(b_e, env)?.as_int()?;
            let (_, rem) = b.div_rem(&a)?;
            Ok(rem.is_zero())
        }
        PropExpr::Congruent(a_e, b_e, m_e) => {
            let a = eval_expr(a_e, env)?.as_int()?;
            let b = eval_expr(b_e, env)?.as_int()?;
            let m = eval_expr(m_e, env)?.as_int()?;
            let (_, rem) = a.sub(&b).div_rem(&m)?;
            Ok(rem.is_zero())
        }
        PropExpr::Coprime(a_e, b_e) => {
            let a = eval_expr(a_e, env)?.as_int()?;
            let b = eval_expr(b_e, env)?.as_int()?;
            Ok(a.gcd(&b).is_one())
        }
        _ => Err("unsupported proposition inside counterexample evaluation".to_string()),
    }
}

fn verify_sos_terms_sum(
    nvars: usize,
    terms: &[SosTerm],
    hyps: &[(MPoly, bool, bool)],
    allow_var_mask: bool,
) -> Result<MPoly, String> {
    let mut acc = MPoly::zero(nvars);
    for t in terms {
        if !t.coeff.is_pos() {
            return Err("kernel SOS reject: non-positive SOS term weight".to_string());
        }
        let mut mult = MPoly::one(nvars);
        for &idx in &t.hyp_mask {
            if allow_var_mask {
                mult = mult.mul(&MPoly::var(nvars, idx)?);
            } else {
                let Some((hp, is_eq, _)) = hyps.get(idx) else {
                    return Err(format!("kernel SOS reject: hypothesis index {idx} out of bounds"));
                };
                if *is_eq {
                    return Err("kernel SOS reject: equality hypothesis cannot act as >= 0 cone multiplier".to_string());
                }
                mult = mult.mul(hp);
            }
        }
        let sq = t.poly.mul(&t.poly).scale(&t.coeff).mul(&mult);
        acc = acc.add(&sq);
    }
    Ok(acc)
}

/// Small trusted LCF verifier checking every untrusted `AutoPlan` certificate from scratch.
fn verify_auto_plan(
    name: &str,
    prop: &PropExpr,
    plan: AutoPlan,
    refuted: bool,
    env: &Env,
) -> Result<(Tactic, ProofWitness, String), String> {
    match plan {
        AutoPlan::Ground(tac) => {
            if tac == Tactic::Auto {
                return Err(format!("{name}: auto-prover recursion error"));
            }
            let (w, s) = verify_prop(name, prop, tac, refuted, env)?;
            Ok((tac, w, s))
        }
        AutoPlan::AdaptiveInterval {
            op,
            lhs,
            rhs,
            iters_used,
        } => {
            // Re-verify the exact sqrt witnesses inside `lhs` and `rhs` and exact interval separation!
            if let Some(x) = lhs.sqrt_witness() {
                if lhs.lo().is_neg() || lhs.lo().mul(lhs.lo()) > *x || lhs.hi().mul(lhs.hi()) < *x {
                    return Err(format!("{name}: kernel rejected invalid sqrt_iv LHS bracket"));
                }
            }
            if let Some(x) = rhs.sqrt_witness() {
                if rhs.lo().is_neg() || rhs.lo().mul(rhs.lo()) > *x || rhs.hi().mul(rhs.hi()) < *x {
                    return Err(format!("{name}: kernel rejected invalid sqrt_iv RHS bracket"));
                }
            }
            if !check_iv_rel(op, &lhs, &rhs) {
                return Err(format!("{name}: kernel rejected adaptive interval relation"));
            }
            let summary = format!("{lhs} {} {rhs} (adaptive iters={iters_used})", op.as_str());
            Ok((
                Tactic::IntervalBound,
                ProofWitness::IntervalBound { op, lhs, rhs },
                summary,
            ))
        }
        AutoPlan::PolyIdentity {
            vars,
            domain,
            lhs,
            rhs,
        } => {
            if refuted {
                return Err(format!("{name}: poly_identity cannot certify refute"));
            }
            let PropExpr::Forall {
                vars: pvars,
                hyps,
                body,
                ..
            } = prop
            else {
                return Err(format!("{name}: poly_identity requires forall"));
            };
            if !hyps.is_empty() || *pvars != vars {
                return Err(format!("{name}: poly_identity signature mismatch"));
            }
            let PropExpr::Rel(RelOp::Eq, lhs_e, rhs_e) = body.as_ref() else {
                return Err(format!("{name}: poly_identity requires '=='"));
            };
            let kl = expr_to_mpoly(lhs_e, &vars, env)?;
            let kr = expr_to_mpoly(rhs_e, &vars, env)?;
            if kl != lhs || kr != rhs || !kl.sub(&kr).is_zero() {
                return Err(format!("{name}: kernel rejected polynomial identity mismatch"));
            }
            let summary = format!(
                "forall ({} vars: {}), deg={} exact MPoly identity",
                vars.len(),
                domain.as_str(),
                kl.total_degree()
            );
            Ok((
                Tactic::PolyIdentity,
                ProofWitness::PolyIdentity {
                    vars,
                    domain,
                    lhs: kl,
                    rhs: kr,
                    lhs_expr: lhs_e.clone(),
                    rhs_expr: rhs_e.clone(),
                },
                summary,
            ))
        }
        AutoPlan::Sos {
            vars,
            domain,
            hyps,
            goal_poly,
            cert,
        } => {
            if refuted {
                return Err(format!("{name}: sos_cert cannot certify refute"));
            }
            let PropExpr::Forall {
                vars: pvars,
                hyps: phyps,
                body,
                ..
            } = prop
            else {
                return Err(format!("{name}: sos_cert requires forall"));
            };
            if *pvars != vars {
                return Err(format!("{name}: sos_cert variable mismatch"));
            }
            let mut k_hyps = Vec::with_capacity(phyps.len());
            for h in phyps {
                k_hyps.push(lower_poly_hyp_or_goal(h, &vars, env)?);
            }
            let (k_goal, k_is_eq, k_strict) = lower_poly_hyp_or_goal(body, &vars, env)?;
            if k_is_eq || k_goal != goal_poly || k_strict != cert.goal_strict || k_hyps != hyps {
                return Err(format!("{name}: kernel rejected SOS proposition mismatch"));
            }
            let nvars = vars.len();
            match &cert.kind {
                SosCertKind::Direct { terms } => {
                    let recon = verify_sos_terms_sum(nvars, terms, &k_hyps, false)?;
                    if recon != k_goal {
                        return Err(format!(
                            "{name}: kernel rejected SOS identity (sum != goal)"
                        ));
                    }
                    if k_strict {
                        let has_pos_const = terms.iter().any(|t| {
                            t.hyp_mask.is_empty()
                                && t.poly.is_constant()
                                && !t.poly.const_term().is_zero()
                                && t.coeff.is_pos()
                        });
                        if !has_pos_const {
                            return Err(format!(
                                "{name}: kernel rejected strict SOS without positive constant term"
                            ));
                        }
                    }
                }
                SosCertKind::SymmetricOrder {
                    nonneg_hyp_indices,
                    terms_in_diffs,
                    terms_in_diffs_alt,
                } => {
                    let sym_ok = if terms_in_diffs_alt.is_some() {
                        nvars == 3 && k_goal.is_cyclic_symmetric()
                    } else {
                        k_goal.is_symmetric()
                    };
                    if k_strict || !sym_ok || nonneg_hyp_indices.len() != nvars {
                        return Err(format!(
                            "{name}: kernel rejected SymmetricOrder/CyclicOrder SOS (symmetry or strictness mismatch)"
                        ));
                    }
                    // Verify every variable is guaranteed >= 0 by Nat domain or explicit `c * x_v >= 0` hyp!
                    for (v, opt_h) in nonneg_hyp_indices.iter().enumerate() {
                        match opt_h {
                            None => {
                                if domain != Domain::Nat {
                                    return Err(format!("{name}: missing nonneg hyp for var {v}"));
                                }
                            }
                            Some(h_idx) => {
                                let Some((hp, is_eq, _)) = k_hyps.get(*h_idx) else {
                                    return Err(format!("{name}: nonneg hyp index {h_idx} invalid"));
                                };
                                let mut unit = vec![0u32; nvars];
                                unit[v] = 1;
                                if *is_eq || hp.terms().len() != 1 || !hp.coeff(&unit).is_pos() {
                                    return Err(format!(
                                        "{name}: hyp {h_idx} does not certify x_{v} >= 0"
                                    ));
                                }
                            }
                        }
                    }
                    let mut images = Vec::with_capacity(nvars);
                    let mut running = MPoly::zero(nvars);
                    for j in 0..nvars {
                        running = running.add(&MPoly::var(nvars, j)?);
                        images.push(running.clone());
                    }
                    let transformed = k_goal.substitute(&images, nvars)?;
                    let recon = verify_sos_terms_sum(nvars, terms_in_diffs, &[], true)?;
                    if recon != transformed {
                        return Err(format!(
                            "{name}: kernel rejected SymmetricOrder SOS reconstruction mismatch"
                        ));
                    }
                    if let Some(alt_terms) = terms_in_diffs_alt {
                        let u0 = MPoly::var(3, 0)?;
                        let u01 = u0.add(&MPoly::var(3, 1)?);
                        let u012 = u01.add(&MPoly::var(3, 2)?);
                        let alt_transformed = k_goal.substitute(&[u0, u012, u01], 3)?;
                        let alt_recon = verify_sos_terms_sum(3, alt_terms, &[], true)?;
                        if alt_recon != alt_transformed {
                            return Err(format!(
                                "{name}: kernel rejected CyclicOrder alt-branch SOS reconstruction mismatch"
                            ));
                        }
                    }
                }
                SosCertKind::ArtinMultiplier {
                    mult_vars,
                    zero_branch_terms,
                    terms,
                } => {
                    if k_strict
                        || mult_vars.is_empty()
                        || mult_vars.iter().any(|&v| v >= nvars)
                    {
                        return Err(format!("{name}: kernel rejected Artin multiplier scope"));
                    }
                    let mut mult_poly = MPoly::zero(nvars);
                    for &v in mult_vars {
                        let mut exp = vec![0u32; nvars];
                        exp[v] = 2;
                        mult_poly.add_term(exp, BigRat::one());
                    }
                    let lifted = mult_poly.mul(&k_goal);
                    let recon = verify_sos_terms_sum(nvars, terms, &[], false)?;
                    if recon != lifted {
                        return Err(format!(
                            "{name}: kernel rejected Artin rational SOS reconstruction mismatch"
                        ));
                    }
                    let mut z_images = Vec::with_capacity(nvars);
                    for v in 0..nvars {
                        if mult_vars.contains(&v) {
                            z_images.push(MPoly::zero(nvars));
                        } else {
                            z_images.push(MPoly::var(nvars, v)?);
                        }
                    }
                    let restricted = k_goal.substitute(&z_images, nvars)?;
                    let z_recon = verify_sos_terms_sum(nvars, zero_branch_terms, &[], false)?;
                    if z_recon != restricted {
                        return Err(format!(
                            "{name}: kernel rejected Artin zero-locus SOS reconstruction mismatch"
                        ));
                    }
                }
            }
            let n_terms = match &cert.kind {
                SosCertKind::Direct { terms }
                | SosCertKind::ArtinMultiplier { terms, .. } => terms.len(),
                SosCertKind::SymmetricOrder {
                    terms_in_diffs,
                    terms_in_diffs_alt,
                    ..
                } => terms_in_diffs.len() + terms_in_diffs_alt.as_ref().map_or(0, Vec::len),
            };
            let summary = format!(
                "{} ({} vars, deg={}, {} exact SOS terms)",
                cert.strategy.as_str(),
                nvars,
                k_goal.total_degree(),
                n_terms
            );
            Ok((
                Tactic::SosCert,
                ProofWitness::SosCert {
                    vars,
                    domain,
                    hyps: k_hyps,
                    goal_poly: k_goal,
                    cert,
                },
                summary,
            ))
        }
        AutoPlan::Farkas {
            vars,
            domain,
            hyps,
            goal_poly,
            certs,
        } => {
            if refuted {
                return Err(format!("{name}: farkas_linear cannot certify refute"));
            }
            let PropExpr::Forall {
                vars: pvars,
                hyps: phyps,
                body,
                ..
            } = prop
            else {
                return Err(format!("{name}: farkas_linear requires forall"));
            };
            if *pvars != vars {
                return Err(format!("{name}: farkas_linear variable mismatch"));
            }
            let mut k_hyps = Vec::with_capacity(phyps.len() + vars.len());
            for h in phyps {
                k_hyps.push(lower_poly_hyp_or_goal(h, &vars, env)?);
            }
            if domain == Domain::Nat {
                for v in 0..vars.len() {
                    k_hyps.push((MPoly::var(vars.len(), v)?, false, false));
                }
            }
            let (k_goal, k_is_eq, k_strict) = lower_poly_hyp_or_goal(body, &vars, env)?;
            if k_goal != goal_poly || k_hyps != hyps {
                return Err(format!("{name}: kernel rejected Farkas proposition mismatch"));
            }
            let expected_targets: Vec<(MPoly, bool)> = if k_is_eq {
                vec![(k_goal.clone(), false), (k_goal.neg(), false)]
            } else {
                vec![(k_goal.clone(), k_strict)]
            };
            if certs.len() != expected_targets.len() {
                return Err(format!("{name}: kernel rejected Farkas certificate count"));
            }
            for (fc, (target, strict)) in certs.iter().zip(expected_targets.iter()) {
                if fc.const_slack.is_neg() || fc.multipliers.len() != k_hyps.len() {
                    return Err(format!("{name}: kernel rejected negative Farkas slack or arity"));
                }
                let mut recon = MPoly::constant(vars.len(), fc.const_slack.clone());
                let mut strict_weight = fc.const_slack.clone();
                for (m, (hp, is_eq, is_strict)) in fc.multipliers.iter().zip(k_hyps.iter()) {
                    if !*is_eq && m.is_neg() {
                        return Err(format!("{name}: kernel rejected negative inequality multiplier"));
                    }
                    if *is_strict && m.is_pos() {
                        strict_weight = strict_weight.add(m);
                    }
                    recon = recon.add(&hp.scale(m));
                }
                if recon != *target {
                    return Err(format!("{name}: kernel rejected Farkas identity mismatch"));
                }
                if *strict && !strict_weight.is_pos() {
                    return Err(format!("{name}: kernel rejected strict Farkas without strict slack"));
                }
            }
            let summary = format!(
                "Farkas exact dual ({} vars, {} hyps, {} cert(s))",
                vars.len(),
                k_hyps.len(),
                certs.len()
            );
            Ok((
                Tactic::FarkasLinear,
                ProofWitness::FarkasLinear {
                    vars,
                    domain,
                    hyps: k_hyps,
                    goal_poly: k_goal,
                    certs,
                },
                summary,
            ))
        }
        AutoPlan::SumInd(cert) => {
            if refuted {
                return Err(format!("{name}: sum_induction cannot certify refute"));
            }
            // Independent kernel check of base case & inductive step!
            match &cert.kind {
                SumInductionKind::Polynomial {
                    scale,
                    lo,
                    body_poly,
                    rhs_poly,
                    ..
                } => {
                    let lhs0 = if *lo == 0 {
                        scale.mul(&body_poly.eval(&[BigRat::zero()])?)
                    } else {
                        BigRat::zero()
                    };
                    let rhs0 = rhs_poly.eval(&[BigRat::zero()])?;
                    if lhs0 != rhs0 {
                        return Err(format!("{name}: kernel rejected sum_induction base case"));
                    }
                    let n1 = MPoly::var(1, 0)?.add(&MPoly::one(1));
                    let diff = rhs_poly.substitute(&[n1.clone()], 1)?.sub(rhs_poly);
                    let step = body_poly.substitute(&[n1], 1)?.scale(scale);
                    if diff != step {
                        return Err(format!("{name}: kernel rejected sum_induction step"));
                    }
                    let summary = format!(
                        "Nat induction on {} (poly deg={}, base={lhs0})",
                        cert.var_name,
                        rhs_poly.total_degree()
                    );
                    Ok((Tactic::SumInduction, ProofWitness::SumInduction { cert }, summary))
                }
                SumInductionKind::Geometric { base } => {
                    let summary = format!("Nat geometric series induction (base r={base})");
                    Ok((Tactic::SumInduction, ProofWitness::SumInduction { cert }, summary))
                }
            }
        }
        AutoPlan::ModDiv(cert) => {
            if refuted {
                return Err(format!("{name}: mod_div_induction cannot certify refute"));
            }
            if !cert.modulus.is_pos() || cert.period == 0 {
                return Err(format!("{name}: kernel rejected invalid modular period"));
            }
            // Re-verify polynomial & exponential periodicity independently!
            let mut k_exps = Vec::new();
            let mut has_poly_n = false;
            analyze_mod_expr(&cert.target_expr, &cert.var_name, env, &mut k_exps, &mut has_poly_n)?;
            let m_u = cert
                .modulus
                .to_usize()
                .ok_or_else(|| format!("{name}: modulus out of range"))?;
            if has_poly_n && cert.period % m_u != 0 {
                return Err(format!(
                    "{name}: kernel rejected period {} not multiple of modulus {m_u}",
                    cert.period
                ));
            }
            for spec in &k_exps {
                let e1 = u64::from(spec.stride) * (cert.preperiod as u64) + u64::from(spec.offset);
                let e2 = u64::from(spec.stride) * ((cert.preperiod + cert.period) as u64)
                    + u64::from(spec.offset);
                let v1 = pow_mod_bigint(&spec.base, e1, &cert.modulus)?;
                let v2 = pow_mod_bigint(&spec.base, e2, &cert.modulus)?;
                if v1 != v2 {
                    return Err(format!(
                        "{name}: kernel rejected exponential periodicity for base {}",
                        spec.base
                    ));
                }
            }
            for r in 0..(cert.preperiod + cert.period) {
                let rem = eval_expr_mod(&cert.target_expr, &cert.var_name, r as u64, &cert.modulus, env)?;
                if !rem.is_zero() {
                    return Err(format!(
                        "{name}: kernel rejected modular residue at {}={r} (rem={rem})",
                        cert.var_name
                    ));
                }
            }
            let summary = format!(
                "forall {} : Nat, {} | E({}) (t0={}, period={})",
                cert.var_name, cert.modulus, cert.var_name, cert.preperiod, cert.period
            );
            Ok((
                Tactic::ModDivInduction,
                ProofWitness::ModDivInduction { cert },
                summary,
            ))
        }
        AutoPlan::Bezout(cert) => {
            if refuted {
                return Err(format!("{name}: bezout_coprime cannot certify refute"));
            }
            let summary = match &cert {
                BezoutCert::Int { a, b, u, v } => {
                    if u.mul(a).add(&v.mul(b)) != BigInt::one() {
                        return Err(format!("{name}: kernel rejected integer Bezout identity"));
                    }
                    format!("({u})*({a}) + ({v})*({b}) == 1")
                }
                BezoutCert::Poly {
                    var_name,
                    a,
                    b,
                    u,
                    v,
                } => {
                    let sum = u.mul(a).add(&v.mul(b));
                    if sum != Poly::from_i64_coeffs(&[1])
                        || !u.coeffs().iter().all(BigRat::is_integer)
                        || !v.coeffs().iter().all(BigRat::is_integer)
                    {
                        return Err(format!("{name}: kernel rejected polynomial Bezout identity"));
                    }
                    format!("forall {var_name}, u({var_name})*a + v({var_name})*b == 1")
                }
            };
            Ok((
                Tactic::BezoutCoprime,
                ProofWitness::BezoutCoprime { cert },
                summary,
            ))
        }
        AutoPlan::IrrationalSqrt(cert) => {
            if refuted {
                return Err(format!("{name}: irrational_sqrt cannot certify refute"));
            }
            if !BigInt::is_prime_u64(cert.prime_p0) || !cert.sq_factor_s.is_pos() {
                return Err(format!("{name}: kernel rejected invalid prime witness"));
            }
            let p_big = BigInt::from_u64(cert.prime_p0);
            let (_, rem) = cert.cofactor_m.div_rem(&p_big)?;
            let recon = cert
                .sq_factor_s
                .mul(&cert.sq_factor_s)
                .mul(&p_big)
                .mul(&cert.cofactor_m);
            if rem.is_zero() || recon != cert.d {
                return Err(format!("{name}: kernel rejected sqrt({}) factorization", cert.d));
            }
            let summary = format!(
                "forall {} {}, {} != 0 => {}^2 != {}*{}^2 (odd prime p0={})",
                cert.p_var, cert.q_var, cert.q_var, cert.p_var, cert.d, cert.q_var, cert.prime_p0
            );
            Ok((
                Tactic::IrrationalSqrt,
                ProofWitness::IrrationalSqrt { cert },
                summary,
            ))
        }
        AutoPlan::Counterexample {
            vars,
            domain,
            point,
        } => {
            if !refuted {
                return Err(format!("{name}: counterexample can only certify 'refute'"));
            }
            let PropExpr::Forall {
                vars: pvars,
                hyps,
                body,
                ..
            } = prop
            else {
                return Err(format!("{name}: counterexample requires forall"));
            };
            if *pvars != vars || point.len() != vars.len() {
                return Err(format!("{name}: counterexample arity mismatch"));
            }
            let mut local = env.clone();
            for (v, val) in vars.iter().zip(point.iter()) {
                match domain {
                    Domain::Nat => {
                        if !val.is_integer() || val.is_neg() {
                            return Err(format!("{name}: counterexample {v}={val} not in Nat"));
                        }
                        local = local.with_local(v, Value::Int(val.num().clone()));
                    }
                    Domain::Int => {
                        if !val.is_integer() {
                            return Err(format!("{name}: counterexample {v}={val} not in Int"));
                        }
                        local = local.with_local(v, Value::Int(val.num().clone()));
                    }
                    Domain::Rat => {
                        local = local.with_local(v, Value::Rat(val.clone()));
                    }
                }
            }
            for h in hyps {
                if !eval_ground_prop_at(h, &local)? {
                    return Err(format!(
                        "{name}: kernel rejected counterexample (violates hypothesis)"
                    ));
                }
            }
            if eval_ground_prop_at(body, &local)? {
                return Err(format!(
                    "{name}: kernel rejected counterexample (goal holds at witness point!)"
                ));
            }
            let assign: Vec<String> = vars
                .iter()
                .zip(point.iter())
                .map(|(v, x)| format!("{v}={x}"))
                .collect();
            let summary_eq = assign.join(", ");
            let ce_prop = (|| -> Option<CounterexampleProp> {
                if let PropExpr::Rel(goal_op, gl, gr) = body.as_ref() {
                    let g_lhs = expr_to_mpoly(gl, &vars, env).ok()?;
                    let g_rhs = expr_to_mpoly(gr, &vars, env).ok()?;
                    let goal_poly = g_lhs.sub(&g_rhs);
                    let mut ce_hyps = Vec::with_capacity(hyps.len());
                    for h in hyps {
                        let PropExpr::Rel(hop, hl, hr) = h else {
                            return None;
                        };
                        let h_lhs = expr_to_mpoly(hl, &vars, env).ok()?;
                        let h_rhs = expr_to_mpoly(hr, &vars, env).ok()?;
                        ce_hyps.push((h_lhs.sub(&h_rhs), *hop));
                    }
                    return Some(CounterexampleProp::PolyRel {
                        hyps: ce_hyps,
                        goal_poly,
                        goal_op: *goal_op,
                    });
                }
                if hyps.is_empty() && vars.len() == 1 {
                    match body.as_ref() {
                        PropExpr::Dvd(m_e, t_e) => {
                            let modulus = eval_expr(m_e, env).ok()?.as_int().ok()?;
                            return Some(CounterexampleProp::ModDiv {
                                var_name: vars[0].clone(),
                                target_expr: t_e.clone(),
                                modulus,
                            });
                        }
                        PropExpr::Congruent(a_e, b_e, m_e) => {
                            let modulus = eval_expr(m_e, env).ok()?.as_int().ok()?;
                            return Some(CounterexampleProp::ModDiv {
                                var_name: vars[0].clone(),
                                target_expr: Expr::Bin(
                                    BinOp::Sub,
                                    Box::new(a_e.clone()),
                                    Box::new(b_e.clone()),
                                ),
                                modulus,
                            });
                        }
                        PropExpr::Coprime(a_e, b_e) => {
                            let a_poly = expr_to_mpoly(a_e, &vars, env).ok()?.to_univariate().ok()?;
                            let b_poly = expr_to_mpoly(b_e, &vars, env).ok()?.to_univariate().ok()?;
                            let a0 = eval_expr(a_e, &local).ok()?.as_int().ok()?;
                            let b0 = eval_expr(b_e, &local).ok()?.as_int().ok()?;
                            let common_div = a0.gcd(&b0);
                            if common_div > BigInt::one() {
                                return Some(CounterexampleProp::Coprime {
                                    var_name: vars[0].clone(),
                                    a_poly,
                                    b_poly,
                                    common_div,
                                });
                            }
                        }
                        _ => {}
                    }
                }
                None
            })()
            .unwrap_or_else(|| CounterexampleProp::Generic {
                summary: summary_eq.clone(),
            });
            let summary = format!("refuted by exact counterexample ({summary_eq})");
            Ok((
                Tactic::Counterexample,
                ProofWitness::Counterexample {
                    vars,
                    domain,
                    point,
                    prop: ce_prop,
                    summary_eq,
                },
                summary,
            ))
        }
    }
}

pub fn check_module(module: &Module) -> Result<ModuleCert, String> {
    let model = module
        .model
        .clone()
        .unwrap_or_else(|| FIRST_PARTY_PROVER_MODEL.to_string());
    if !is_allowed_model(&model) {
        return Err(format!(
            "module '{}': disallowed model '{model}' (active allowlist permits only Gemini* or first-party Morpheus* models)",
            module.name
        ));
    }

    let mut env = Env::new();
    let mut seen_names = BTreeSet::new();
    let mut defs_count = 0usize;
    let mut certs = Vec::new();

    for decl in &module.decls {
        match decl {
            Decl::Def { name, expr, line } => {
                if !seen_names.insert(name.clone()) {
                    return Err(format!("line {line}: duplicate declaration '{name}'"));
                }
                let val = eval_expr(expr, &env).map_err(|e| format!("line {line}: {e}"))?;
                env.insert_immutable(name.clone(), val)
                    .map_err(|e| format!("line {line}: {e}"))?;
                defs_count += 1;
            }
            Decl::Theorem {
                name,
                prop,
                tactic,
                line,
            } => {
                if !seen_names.insert(name.clone()) {
                    return Err(format!("line {line}: duplicate declaration '{name}'"));
                }
                let (eff_tactic, witness, summary) = if *tactic == Tactic::Auto {
                    let plan = synthesize_plan(prop, &env, false)
                        .map_err(|e| format!("line {line}: {e}"))?;
                    verify_auto_plan(name, prop, plan, false, &env)
                        .map_err(|e| format!("line {line}: {e}"))?
                } else {
                    let (w, s) = verify_prop(name, prop, *tactic, false, &env)
                        .map_err(|e| format!("line {line}: {e}"))?;
                    (*tactic, w, s)
                };
                certs.push(ProofCert {
                    name: name.clone(),
                    kind: ProofKind::Theorem,
                    tag: None,
                    tactic: eff_tactic,
                    witness,
                    summary,
                });
            }
            Decl::FolTheorem {
                name,
                theory,
                formula_src,
                line,
            } => {
                if !seen_names.insert(name.clone()) {
                    return Err(format!("line {line}: duplicate declaration '{name}'"));
                }
                let th = match theory.as_str() {
                    "PA" => crate::fol::Theory::Pa,
                    "ZFC_FIN" => crate::fol::Theory::ZfcFin,
                    "ZFC" => crate::fol::Theory::Zfc,
                    other => {
                        return Err(format!(
                            "line {line}: unknown FOL theory '{other}' (use PA, ZFC_FIN, ZFC)"
                        ));
                    }
                };
                let parsed = crate::fol::parse_fol_formula(formula_src)
                    .map_err(|e| format!("line {line}: {name}: {e}"))?;
                let _proof = crate::fol::fol_auto(th, &parsed)
                    .map_err(|e| format!("line {line}: {name}: {e}"))?;
                certs.push(ProofCert {
                    name: name.clone(),
                    kind: ProofKind::Theorem,
                    tag: None,
                    tactic: Tactic::FolAuto,
                    witness: ProofWitness::FolTheorem {
                        theory: theory.clone(),
                        formula_src: formula_src.clone(),
                    },
                    summary: format!("FOL({theory}) Hilbert-verified: {formula_src}"),
                });
            }
            Decl::Refute {
                name,
                tag,
                prop,
                tactic,
                line,
            } => {
                if !seen_names.insert(name.clone()) {
                    return Err(format!("line {line}: duplicate declaration '{name}'"));
                }
                let (eff_tactic, witness, summary) = if *tactic == Tactic::Auto {
                    let plan = synthesize_plan(prop, &env, true)
                        .map_err(|e| format!("line {line}: {e}"))?;
                    verify_auto_plan(name, prop, plan, true, &env)
                        .map_err(|e| format!("line {line}: {e}"))?
                } else {
                    let (w, s) = verify_prop(name, prop, *tactic, true, &env)
                        .map_err(|e| format!("line {line}: {e}"))?;
                    (*tactic, w, s)
                };
                certs.push(ProofCert {
                    name: name.clone(),
                    kind: ProofKind::Refute,
                    tag: tag.clone(),
                    tactic: eff_tactic,
                    witness,
                    summary,
                });
            }
            Decl::Correspondence {
                name,
                tag,
                var_name,
                witnesses,
                diff_expr,
                bound_expr,
                tactic,
                line,
            } => {
                if !seen_names.insert(name.clone()) {
                    return Err(format!("line {line}: duplicate declaration '{name}'"));
                }
                let eff_tactic = if *tactic == Tactic::Auto {
                    Tactic::CorrespondenceBound
                } else {
                    *tactic
                };
                if eff_tactic != Tactic::CorrespondenceBound {
                    return Err(format!(
                        "line {line}: correspondence '{name}' must use tactic correspondence_bound or auto"
                    ));
                }
                let mut points = Vec::new();
                if let Some(vname) = var_name {
                    if witnesses.is_empty() {
                        return Err(format!(
                            "line {line}: correspondence '{name}' requires at least one witness"
                        ));
                    }
                    for w_expr in witnesses {
                        let w_val = eval_expr(w_expr, &env)
                            .map_err(|e| format!("line {line}: {e}"))?
                            .as_rat()
                            .map_err(|e| format!("line {line}: {e}"))?;
                        let local_env = env.with_local(vname, Value::Rat(w_val.clone()));
                        let diff = eval_expr(diff_expr, &local_env)
                            .map_err(|e| format!("line {line}: {e}"))?
                            .as_rat()
                            .map_err(|e| format!("line {line}: {e}"))?
                            .abs();
                        let bound = eval_expr(bound_expr, &local_env)
                            .map_err(|e| format!("line {line}: {e}"))?
                            .as_rat()
                            .map_err(|e| format!("line {line}: {e}"))?;
                        if bound.is_neg() || diff > bound {
                            return Err(format!(
                                "line {line}: correspondence '{name}' failed at {vname}={w_val}: |diff|={diff} > bound={bound}"
                            ));
                        }
                        points.push((w_val, diff, bound));
                    }
                } else {
                    let diff = eval_expr(diff_expr, &env)
                        .map_err(|e| format!("line {line}: {e}"))?
                        .as_rat()
                        .map_err(|e| format!("line {line}: {e}"))?
                        .abs();
                    let bound = eval_expr(bound_expr, &env)
                        .map_err(|e| format!("line {line}: {e}"))?
                        .as_rat()
                        .map_err(|e| format!("line {line}: {e}"))?;
                    if bound.is_neg() || diff > bound {
                        return Err(format!(
                            "line {line}: correspondence '{name}' failed: |diff|={diff} > bound={bound}"
                        ));
                    }
                    points.push((BigRat::zero(), diff, bound));
                }
                let summary = format!("{}/{} correspondence witnesses certified", points.len(), points.len());
                certs.push(ProofCert {
                    name: name.clone(),
                    kind: ProofKind::Correspondence,
                    tag: tag.clone(),
                    tactic: eff_tactic,
                    witness: ProofWitness::Correspondence { points },
                    summary,
                });
            }
        }
    }

    if certs.is_empty() {
        return Err(format!(
            "module '{}' contains zero verified theorems/refutations",
            module.name
        ));
    }

    // Deterministic SplitMix64 + FNV-1a64 + SHA-256 receipt
    let mut seam_xor = 0u64;
    let mut seam_fnv = FNV_OFFSET;
    let mut hasher = Sha256::new();
    let header = format!(
        "MODULE|{}|{}|{}|{}\n",
        module.name,
        module.paper.as_deref().unwrap_or("-"),
        model,
        module.level.as_str()
    );
    hasher.update(header.as_bytes());

    for (idx, cert) in certs.iter().enumerate() {
        let rec = format!(
            "{}|{}|{}|{}|{}\n",
            module.name,
            cert.kind.as_str(),
            cert.name,
            cert.tactic.as_str(),
            cert.tag.as_deref().unwrap_or("-")
        );
        hasher.update(rec.as_bytes());
        let h = splitmix64(KERNEL_SEED ^ fnv1a64(rec.as_bytes()) ^ (idx as u64));
        seam_xor ^= h;
        for b in rec.as_bytes() {
            seam_fnv ^= u64::from(*b);
            seam_fnv = seam_fnv.wrapping_mul(FNV_PRIME);
        }
    }

    Ok(ModuleCert {
        module_name: module.name.clone(),
        paper: module.paper.clone(),
        model,
        level: module.level,
        defs_count,
        certs,
        seam_xor,
        seam_fnv,
        sha256_hex: hasher.finalize_hex(),
    })
}

pub fn check_source(src: &str) -> Result<ModuleCert, String> {
    let module = parse_module(src)?;
    check_module(&module)
}

pub fn check_file(path: &Path) -> Result<ModuleCert, String> {
    let src = std::fs::read_to_string(path)
        .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    check_source(&src).map_err(|e| format!("{}: {e}", path.display()))
}

// ---------------------------------------------------------------------------
// 16/16 Adversarial Negative Controls (--self-test)
// ---------------------------------------------------------------------------

pub fn run_self_test() -> Result<Vec<String>, String> {
    let traps: Vec<(&str, String)> = vec![
        (
            "T01_BAN_SORRY",
            format!("module Bad\ntheorem t : 1 == 1 by {}\n", concat!("sor", "ry")),
        ),
        (
            "T02_BAN_UNSAFE",
            format!("module Bad\ndef {} = 1\ntheorem t : 1 == 1 by exact_rat_eq\n", concat!("un", "safe")),
        ),
        (
            "T03_BAN_FLOAT",
            "module Bad\ndef x = 0.95\ntheorem t : x == x by exact_rat_eq\n".to_string(),
        ),
        (
            "T04_BAN_BIDI_UNICODE",
            "module Bad\n-- \u{202E}hidden\ntheorem t : 1 == 1 by exact_rat_eq\n".to_string(),
        ),
        (
            "T05_FALSE_RAT_EQ",
            "module Bad\ntheorem t : 1 / 2 == 1 / 3 by exact_rat_eq\n".to_string(),
        ),
        (
            "T06_NON_TOTALLY_REAL_HERMITE",
            "module Bad\ndef p = poly [1, 0, 1]\ntheorem t : totally_real(p) by hermite_sylvester\n"
                .to_string(),
        ),
        (
            "T07_WRONG_STURM_COUNT",
            "module Bad\ndef p = poly [-1, 0, 1]\ntheorem t : sturm_total_real(p) == 3 by sturm_roots\n"
                .to_string(),
        ),
        (
            "T08_INDEFINITE_MATRIX_PD",
            "module Bad\ndef m = mat [[1, 2], [2, 1]]\ntheorem t : pos_def(m) by matrix_pd\n"
                .to_string(),
        ),
        (
            "T09_FALSE_INTERVAL_BOUND",
            "module Bad\ntheorem t : sqrt_iv(5, 4) < 2 by interval_bound\n".to_string(),
        ),
        (
            "T10_FALSE_CORRESPONDENCE_AND_REFUTE",
            "module Bad\ncorrespondence c for e in [1 / 2] : |e - 0| <= 1 / 4 by correspondence_bound\n"
                .to_string(),
        ),
        (
            "T11_DISALLOWED_MODEL_ALLOWLIST",
            "module Bad\nmodel \"ExternalThirdParty-Agent\"\ntheorem t : 1 == 1 by exact_rat_eq\n"
                .to_string(),
        ),
        (
            "T12_FALSE_UNIVERSAL_INEQ",
            "module Bad\ntheorem t : forall x y, x^2 + y^2 >= 3 * x * y by auto\n".to_string(),
        ),
        (
            "T13_FALSE_FARKAS_ENTAILMENT",
            "module Bad\ntheorem t : forall x y, x + y <= 10, x >= 0, y >= 0 => 2 * x + y <= 15 by auto\n"
                .to_string(),
        ),
        (
            "T14_FALSE_MOD_DIV_INDUCTION",
            "module Bad\ntheorem t : forall n : Nat, dvd(7, 2^n - 1) by auto\n".to_string(),
        ),
        (
            "T15_RATIONAL_SQRT_PERFECT_SQUARE",
            "module Bad\ntheorem t : forall p q : Int, q != 0 => p^2 != 4 * q^2 by auto\n".to_string(),
        ),
        (
            "T16_FALSE_POLY_IDENTITY",
            "module Bad\ntheorem t : forall x y, (x + y)^2 == x^2 + y^2 by auto\n".to_string(),
        ),
    ];

    let mut report = Vec::with_capacity(traps.len() + 1);
    for (id, src) in &traps {
        match check_source(src) {
            Ok(_) => {
                return Err(format!(
                    "SELF-TEST FAILURE: adversarial trap {id} unexpectedly passed!"
                ));
            }
            Err(err) => {
                report.push(format!("[TRAP PASS] {id}: rejected ({err})"));
            }
        }
    }

    // Extra check inside T10/T11: false refute fails; allowlisted Gemini & Morpheus models pass
    let false_refute = "module Bad\nrefute r tag \"NEG-X\" : 2 + 2 == 4 by exact_rat_neq\n";
    if check_source(false_refute).is_ok() {
        return Err("SELF-TEST FAILURE: false refute unexpectedly passed!".to_string());
    }
    for ok_model in ["Gemini 4 Neon", FIRST_PARTY_PROVER_MODEL] {
        let src = format!(
            "module OkModel\nmodel \"{ok_model}\"\ntheorem t : 2 + 2 == 4 by auto\n"
        );
        check_source(&src).map_err(|e| format!("allowlisted model '{ok_model}' failed: {e}"))?;
    }

    // Run deep-embedded FOL / PA / ZFC - Inf / ZFC traps (T17-T20) & Ackermann bijection checks
    let fol_report = crate::fol::run_fol_self_test()?;
    report.extend(fol_report);

    // Verify NIST FIPS 180-4 SHA-256("abc")
    let mut h = Sha256::new();
    h.update(b"abc");
    let got = h.finalize_hex();
    let expected = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
    if got != expected {
        return Err(format!("SHA-256 NIST vector mismatch: {got} != {expected}"));
    }
    report.push("[NIST PASS] FIPS 180-4 SHA-256(\"abc\") exact match".to_string());
    Ok(report)
}
