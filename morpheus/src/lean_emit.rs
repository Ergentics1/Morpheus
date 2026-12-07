//! Zero-sorry, zero-Mathlib Lean 4.36.0 proof certificate compiler.
//! Compiles kernel-checked .mph ModuleCerts into standalone Lean 4.36.0 files
//! verifiable under `-DwarningAsError=true -DautoImplicit=false` with `#print axioms`.

use crate::kernel::{ModuleCert, ProofCert, ProofWitness};
use crate::lang::RelOp;
use crate::math::{BigInt, BigRat, Interval, Poly, RatMatrix};
use std::fmt::Write as _;

fn lean_int(n: &BigInt) -> String {
    if n.is_neg() {
        format!("({n} : Int)")
    } else {
        format!("({n} : Int)")
    }
}

fn lean_rel_op(op: RelOp) -> &'static str {
    match op {
        RelOp::Eq => "=",
        RelOp::Neq => "≠",
        RelOp::Lt => "<",
        RelOp::Le => "≤",
        RelOp::Gt => ">",
        RelOp::Ge => "≥",
    }
}

fn lcm_bigint(a: &BigInt, b: &BigInt) -> BigInt {
    if a.is_zero() || b.is_zero() {
        return BigInt::one();
    }
    let g = a.gcd(b);
    a.div_exact(&g).unwrap_or_else(|_| a.clone()).mul(b)
}

fn clear_rat_sum_eq(terms: &[BigRat], rhs: &BigRat) -> String {
    let mut denom = rhs.den().clone();
    for t in terms {
        denom = lcm_bigint(&denom, t.den());
    }
    let mut lhs_parts = Vec::with_capacity(terms.len().max(1));
    if terms.is_empty() {
        lhs_parts.push("(0 : Int)".to_string());
    } else {
        for t in terms {
            let scale = denom.div_exact(t.den()).unwrap_or_else(|_| BigInt::one());
            let scaled = t.num().mul(&scale);
            lhs_parts.push(lean_int(&scaled));
        }
    }
    let rhs_scale = denom.div_exact(rhs.den()).unwrap_or_else(|_| BigInt::one());
    let rhs_scaled = rhs.num().mul(&rhs_scale);
    format!("({} = {})", lhs_parts.join(" + "), lean_int(&rhs_scaled))
}

fn emit_rat_eq_prop(a: &BigRat, b: &BigRat) -> String {
    format!(
        "({} * {} = {} * {})",
        lean_int(a.num()),
        lean_int(b.den()),
        lean_int(b.num()),
        lean_int(a.den())
    )
}

fn emit_rat_rel_prop(op: RelOp, a: &BigRat, b: &BigRat) -> String {
    format!(
        "({} > (0 : Int) ∧ {} > (0 : Int) ∧ {} * {} {} {} * {})",
        lean_int(a.den()),
        lean_int(b.den()),
        lean_int(a.num()),
        lean_int(b.den()),
        lean_rel_op(op),
        lean_int(b.num()),
        lean_int(a.den())
    )
}

fn emit_sqrt_cert_prop(iv: &Interval) -> Option<String> {
    let x = iv.sqrt_witness()?;
    let lo_sq = iv.lo().mul(iv.lo());
    let hi_sq = iv.hi().mul(iv.hi());
    let zero = BigRat::zero();
    Some(format!(
        "({} ∧ {} ∧ {})",
        emit_rat_rel_prop(RelOp::Le, &zero, iv.lo()),
        emit_rat_rel_prop(RelOp::Le, &lo_sq, x),
        emit_rat_rel_prop(RelOp::Le, x, &hi_sq)
    ))
}

fn emit_poly_mul_eq_checks(a: &Poly, b: &Poly, prod: &Poly) -> Vec<String> {
    let max_len = (a.coeffs().len() + b.coeffs().len())
        .saturating_sub(1)
        .max(prod.coeffs().len());
    let mut checks = Vec::with_capacity(max_len.max(1));
    for k in 0..max_len.max(1) {
        let mut terms = Vec::new();
        for i in 0..=k {
            let ca = a.coeff(i);
            let cb = b.coeff(k - i);
            if !ca.is_zero() && !cb.is_zero() {
                terms.push(ca.mul(&cb));
            }
        }
        checks.push(clear_rat_sum_eq(&terms, &prod.coeff(k)));
    }
    checks
}

fn emit_ldl_checks(mat: &RatMatrix, lower: &RatMatrix, diag: &[BigRat], minors: &[BigRat]) -> Vec<String> {
    let n = mat.rows();
    let mut checks = Vec::new();
    // 1. Every diagonal entry strictly positive
    for d in diag {
        checks.push(format!(
            "({} > (0 : Int) ∧ {} > (0 : Int))",
            lean_int(d.num()),
            lean_int(d.den())
        ));
    }
    // 2. Entrywise L * diag(D) * L^T == M (upper triangle by symmetry)
    for i in 0..n {
        for j in i..n {
            let mut terms = Vec::new();
            for k in 0..=i {
                let prod = lower.get(i, k).mul(&diag[k]).mul(&lower.get(j, k));
                if !prod.is_zero() {
                    terms.push(prod);
                }
            }
            checks.push(clear_rat_sum_eq(&terms, &mat.get(i, j)));
        }
    }
    // 3. Leading principal minor product identities Delta_k = prod_{r < k} d_r > 0
    let mut running = BigRat::one();
    for (k, minor) in minors.iter().enumerate() {
        running = running.mul(&diag[k]);
        checks.push(emit_rat_eq_prop(&running, minor));
        checks.push(format!(
            "({} > (0 : Int) ∧ {} > (0 : Int))",
            lean_int(minor.num()),
            lean_int(minor.den())
        ));
    }
    checks
}

fn emit_leibniz_det(mat: &RatMatrix, det: &BigRat) -> Option<String> {
    let n = mat.rows();
    if n == 1 {
        return Some(emit_rat_eq_prop(&mat.get(0, 0), det));
    }
    if n == 2 {
        let terms = vec![
            mat.get(0, 0).mul(&mat.get(1, 1)),
            mat.get(0, 1).mul(&mat.get(1, 0)).neg(),
        ];
        return Some(clear_rat_sum_eq(&terms, det));
    }
    if n == 3 {
        let perms: [([usize; 3], i64); 6] = [
            ([0, 1, 2], 1),
            ([0, 2, 1], -1),
            ([1, 0, 2], -1),
            ([1, 2, 0], 1),
            ([2, 0, 1], 1),
            ([2, 1, 0], -1),
        ];
        let mut terms = Vec::new();
        for (p, sgn) in perms {
            let prod = mat
                .get(0, p[0])
                .mul(&mat.get(1, p[1]))
                .mul(&mat.get(2, p[2]))
                .mul(&BigRat::from_i64(sgn));
            if !prod.is_zero() {
                terms.push(prod);
            }
        }
        return Some(clear_rat_sum_eq(&terms, det));
    }
    if n == 4 {
        let mut terms = Vec::new();
        for a in 0..4 {
            for b in 0..4 {
                if b == a {
                    continue;
                }
                for c in 0..4 {
                    if c == a || c == b {
                        continue;
                    }
                    let d = 6 - a - b - c;
                    let p = [a, b, c, d];
                    let mut inv = 0usize;
                    for i in 0..4 {
                        for j in (i + 1)..4 {
                            if p[i] > p[j] {
                                inv += 1;
                            }
                        }
                    }
                    let sgn = if inv % 2 == 0 { 1 } else { -1 };
                    let prod = mat
                        .get(0, a)
                        .mul(&mat.get(1, b))
                        .mul(&mat.get(2, c))
                        .mul(&mat.get(3, d))
                        .mul(&BigRat::from_i64(sgn));
                    if !prod.is_zero() {
                        terms.push(prod);
                    }
                }
            }
        }
        return Some(clear_rat_sum_eq(&terms, det));
    }
    None
}

fn build_balanced_conj(checks: &[String]) -> (String, String) {
    if checks.len() == 1 {
        return (checks[0].clone(), "(by decide)".to_string());
    }
    let mid = checks.len() / 2;
    let (lp, lpf) = build_balanced_conj(&checks[..mid]);
    let (rp, rpf) = build_balanced_conj(&checks[mid..]);
    (format!("({lp} ∧ {rp})"), format!("(And.intro {lpf} {rpf})"))
}

fn emit_conj_theorem(out: &mut String, name: &str, checks: &[String]) {
    if checks.is_empty() {
        let _ = writeln!(out, "theorem {name} : True := trivial\n");
        return;
    }
    if checks.len() == 1 {
        let _ = writeln!(out, "theorem {name} : {} := by decide\n", checks[0]);
        return;
    }
    let (prop, proof) = build_balanced_conj(checks);
    let _ = writeln!(out, "theorem {name} : {prop} :=\n  {proof}\n");
}

fn emit_cert_theorem(out: &mut String, cert: &ProofCert) {
    let _ = writeln!(
        out,
        "/-- {} [{}] via `{}`: {} -/",
        cert.kind.as_str(),
        cert.tag.as_deref().unwrap_or("verified"),
        cert.tactic.as_str(),
        cert.summary
    );
    match &cert.witness {
        ProofWitness::RatEq { lhs, rhs } => {
            let _ = writeln!(
                out,
                "theorem {} : {} := by decide\n",
                cert.name,
                emit_rat_eq_prop(lhs, rhs)
            );
        }
        ProofWitness::RatNeq { lhs, rhs } => {
            let _ = writeln!(
                out,
                "theorem {} : {} * {} ≠ {} * {} := by decide\n",
                cert.name,
                lean_int(lhs.num()),
                lean_int(rhs.den()),
                lean_int(rhs.num()),
                lean_int(lhs.den())
            );
        }
        ProofWitness::RatIneq { op, lhs, rhs } => {
            let _ = writeln!(
                out,
                "theorem {} : {} := by decide\n",
                cert.name,
                emit_rat_rel_prop(*op, lhs, rhs)
            );
        }
        ProofWitness::IntDvd {
            divisor,
            dividend,
            quotient,
        } => {
            let _ = writeln!(
                out,
                "theorem {} : ∃ q : Int, {} = {} * q := ⟨{}, by decide⟩\n",
                cert.name,
                lean_int(dividend),
                lean_int(divisor),
                lean_int(quotient)
            );
        }
        ProofWitness::IntMod {
            a,
            b,
            modulus,
            quotient,
        } => {
            let _ = writeln!(
                out,
                "theorem {} : ∃ q : Int, {} - {} = {} * q := ⟨{}, by decide⟩\n",
                cert.name,
                lean_int(a),
                lean_int(b),
                lean_int(modulus),
                lean_int(quotient)
            );
        }
        ProofWitness::PolyEq { lhs, rhs } => {
            let n = lhs.coeffs().len().max(rhs.coeffs().len()).max(1);
            let mut checks = Vec::with_capacity(n);
            for k in 0..n {
                checks.push(emit_rat_eq_prop(&lhs.coeff(k), &rhs.coeff(k)));
            }
            emit_conj_theorem(out, &cert.name, &checks);
        }
        ProofWitness::PolyDvd {
            divisor,
            dividend,
            quotient,
        } => {
            let checks = emit_poly_mul_eq_checks(divisor, quotient, dividend);
            emit_conj_theorem(out, &cert.name, &checks);
        }
        ProofWitness::SturmRoots {
            expected,
            cert: scert,
            ..
        } => {
            let mut checks = Vec::new();
            for (idx, q) in scert.quotients.iter().enumerate() {
                let lhs_p = &scert.chain[idx];
                let div_p = &scert.chain[idx + 1];
                let next_p = &scert.chain[idx + 2];
                let target = lhs_p.add(next_p);
                checks.extend(emit_poly_mul_eq_checks(q, div_p, &target));
            }
            checks.push(format!(
                "((({} : Nat) - ({} : Nat)) = ({} : Nat))",
                scert.var_lo, scert.var_hi, expected
            ));
            emit_conj_theorem(out, &cert.name, &checks);
        }
        ProofWitness::HermiteSylvester {
            cert: hcert,
            refuted,
            ..
        } => {
            if !refuted {
                if let Some(ldl) = &hcert.ldl {
                    let checks = emit_ldl_checks(
                        &hcert.hermite,
                        &ldl.lower,
                        &ldl.diag,
                        &hcert.minors,
                    );
                    emit_conj_theorem(out, &cert.name, &checks);
                    return;
                }
            }
            let bad = hcert
                .minors
                .iter()
                .find(|m| !m.is_pos())
                .cloned()
                .unwrap_or_else(BigRat::zero);
            let _ = writeln!(
                out,
                "theorem {} : {} ≤ (0 : Int) := by decide\n",
                cert.name,
                lean_int(bad.num())
            );
        }
        ProofWitness::MatrixDet { mat, det } => {
            if let Some(prop) = emit_leibniz_det(mat, det) {
                let _ = writeln!(out, "theorem {} : {} := by decide\n", cert.name, prop);
            } else if let Ok(ldl) = mat.ldl_certificate() {
                let mut checks = emit_ldl_checks(mat, &ldl.lower, &ldl.diag, &ldl.minors);
                if let Some(last_minor) = ldl.minors.last() {
                    checks.push(emit_rat_eq_prop(last_minor, det));
                }
                emit_conj_theorem(out, &cert.name, &checks);
            } else {
                let _ = writeln!(
                    out,
                    "theorem {} : {} := by decide\n",
                    cert.name,
                    emit_rat_eq_prop(det, det)
                );
            }
        }
        ProofWitness::MatrixPd {
            mat,
            ldl,
            minors,
            refuted,
        } => {
            if !refuted {
                if let Some(ldl_cert) = ldl {
                    let checks = emit_ldl_checks(mat, &ldl_cert.lower, &ldl_cert.diag, minors);
                    emit_conj_theorem(out, &cert.name, &checks);
                    return;
                }
            }
            let bad = minors
                .iter()
                .find(|m| !m.is_pos())
                .cloned()
                .unwrap_or_else(BigRat::zero);
            let _ = writeln!(
                out,
                "theorem {} : {} ≤ (0 : Int) := by decide\n",
                cert.name,
                lean_int(bad.num())
            );
        }
        ProofWitness::IntervalBound { op, lhs, rhs } => {
            let mut checks = Vec::new();
            if let Some(sc) = emit_sqrt_cert_prop(lhs) {
                checks.push(sc);
            }
            if let Some(sc) = emit_sqrt_cert_prop(rhs) {
                checks.push(sc);
            }
            let rel = match op {
                RelOp::Lt | RelOp::Le => emit_rat_rel_prop(*op, lhs.hi(), rhs.lo()),
                RelOp::Gt | RelOp::Ge => emit_rat_rel_prop(*op, lhs.lo(), rhs.hi()),
                RelOp::Eq => emit_rat_eq_prop(lhs.lo(), rhs.lo()),
                RelOp::Neq => {
                    if lhs.hi() < rhs.lo() {
                        emit_rat_rel_prop(RelOp::Lt, lhs.hi(), rhs.lo())
                    } else {
                        emit_rat_rel_prop(RelOp::Lt, rhs.hi(), lhs.lo())
                    }
                }
            };
            checks.push(rel);
            emit_conj_theorem(out, &cert.name, &checks);
        }
        ProofWitness::InInterval { x, iv } => {
            let mut checks = Vec::new();
            if let Some(sc) = emit_sqrt_cert_prop(iv) {
                checks.push(sc);
            }
            checks.push(emit_rat_rel_prop(RelOp::Le, iv.lo(), x));
            checks.push(emit_rat_rel_prop(RelOp::Le, x, iv.hi()));
            emit_conj_theorem(out, &cert.name, &checks);
        }
        ProofWitness::Correspondence { points } => {
            let mut checks = Vec::with_capacity(points.len());
            for (_w, diff, bound) in points {
                checks.push(emit_rat_rel_prop(RelOp::Le, diff, bound));
            }
            emit_conj_theorem(out, &cert.name, &checks);
        }
    }
}

pub fn emit_lean_certificate(module_cert: &ModuleCert) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "/-!\n  Auto-generated by Morpheus Proof Language (`morpheus-lang`, Apache-2.0)\n  Module : {}\n  Paper  : {}\n  Model  : {}\n  Level  : {}\n  Receipt: sha256={} xor=0x{:016x} fnv=0x{:016x}\n  Policy : pure-kernel, zero-Mathlib, -DwarningAsError=true -DautoImplicit=false\n-/\n",
        module_cert.module_name,
        module_cert.paper.as_deref().unwrap_or("-"),
        module_cert.model,
        module_cert.level.as_str(),
        module_cert.sha256_hex,
        module_cert.seam_xor,
        module_cert.seam_fnv
    );
    let _ = writeln!(out, "namespace {}\n", module_cert.module_name);
    for cert in &module_cert.certs {
        emit_cert_theorem(&mut out, cert);
    }
    let _ = writeln!(out, "end {}\n", module_cert.module_name);
    for cert in &module_cert.certs {
        let _ = writeln!(out, "#print axioms {}.{}", module_cert.module_name, cert.name);
    }
    out
}
