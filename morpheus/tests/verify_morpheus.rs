#![forbid(unsafe_code)]
#![forbid(deprecated)]
#![forbid(non_ascii_idents)]

use morpheus_lang::kernel::{check_file, check_source, run_self_test};
use morpheus_lang::lean_emit::{emit_lean_certificate, emit_tauceti_package};
use morpheus_lang::math::{BigInt, BigRat, Interval, MPoly, Poly, RatMatrix};
use std::path::Path;

#[test]
fn test_bigint_and_rat_primitives() {
    let a = BigInt::parse_dec("123456789012345678901234567890").expect("parse a");
    let b = BigInt::parse_dec("98765432109876543210987654321").expect("parse b");
    let prod = a.mul(&b);
    let (q, r) = prod.div_rem(&a).expect("div_rem");
    assert_eq!(q, b);
    assert!(r.is_zero());

    let n = BigInt::parse_dec("1000000000000000000000000000000000000").expect("10^36");
    let root = n.isqrt().expect("isqrt");
    assert_eq!(root.to_string(), "1000000000000000000");

    let r1 = BigRat::new(BigInt::from_i64(-14), BigInt::from_i64(16)).expect("rat");
    assert_eq!(r1.to_string(), "-7/8");

    // v0.2 Extended GCD & squarefree odd-prime witness
    let (g, u, v) = BigInt::from_i64(252).ext_gcd(&BigInt::from_i64(105));
    assert_eq!(g, BigInt::from_i64(21));
    assert_eq!(
        u.mul(&BigInt::from_i64(252)).add(&v.mul(&BigInt::from_i64(105))),
        g
    );
    let (p0, m, s) = BigInt::from_i64(12)
        .squarefree_odd_prime_factor()
        .expect("12 = 2^2 * 3");
    assert_eq!((p0, m, s), (3, BigInt::one(), BigInt::from_i64(2)));
    assert!(BigInt::from_i64(9).squarefree_odd_prime_factor().is_none());

    // Continued-fraction rational reconstruction
    let cf = BigRat::from_f64_cf(0.75, 1000);
    assert_eq!(cf, BigRat::new(BigInt::from_i64(3), BigInt::from_i64(4)).expect("3/4"));
}

#[test]
fn test_poly_sturm_hermite_and_mpoly_primitives() {
    // (x - 1)(x - 2)(x - 3) = x^3 - 6x^2 + 11x - 6
    let p = Poly::from_i64_coeffs(&[-6, 11, -6, 1]);
    let st = p.sturm_total_real().expect("sturm");
    assert_eq!(st.count, 3);
    let st_sub = p
        .sturm_count_interval(&BigRat::from_i64(0), &BigRat::from_i64(2))
        .expect("sturm sub");
    assert_eq!(st_sub.count, 2);

    let hc = RatMatrix::hermite_certificate(&p).expect("hermite");
    assert!(hc.totally_real);
    assert_eq!(hc.hermite.bareiss_det().expect("det"), BigRat::from_i64(4));

    // x^2 + 1 has 0 real roots
    let cpx = Poly::from_i64_coeffs(&[1, 0, 1]);
    assert_eq!(cpx.sturm_total_real().expect("sturm cpx").count, 0);
    assert!(!RatMatrix::hermite_certificate(&cpx).expect("hermite cpx").totally_real);

    // Polynomial extended GCD: gcd(21n + 4, 14n + 3) = 1 (IMO 1959 P1)
    let a = Poly::from_i64_coeffs(&[4, 21]);
    let b = Poly::from_i64_coeffs(&[3, 14]);
    let one = Poly::from_i64_coeffs(&[1]);
    let (g, u, v) = a.ext_gcd(&b).expect("poly ext_gcd");
    assert_eq!(g, one);
    assert_eq!(u.mul(&a).add(&v.mul(&b)), one);

    // Yun square-free decomposition: (x - 1)^2 (x + 2) = x^3 - 3x + 2
    let sf_poly = Poly::from_i64_coeffs(&[2, -3, 0, 1]);
    let (lc, decomp) = sf_poly.squarefree_decomp().expect("yun");
    let mut rebuilt = Poly::from_coeffs(vec![lc]);
    for (fac, mult) in decomp {
        for _ in 0..mult {
            rebuilt = rebuilt.mul(&fac);
        }
    }
    assert_eq!(rebuilt, sf_poly);

    // Rank-deficient PSD congruent diagonalization: [[1, -1], [-1, 1]]
    let psd = RatMatrix::from_rows(vec![
        vec![BigRat::one(), BigRat::from_i64(-1)],
        vec![BigRat::from_i64(-1), BigRat::one()],
    ])
    .expect("psd mat");
    let terms = psd
        .psd_sum_of_squares()
        .expect("psd call")
        .expect("psd decomp");
    assert_eq!(terms.len(), 1);
    assert_eq!(terms[0].0, BigRat::one());
    assert_eq!(terms[0].1, vec![BigRat::one(), BigRat::from_i64(-1)]);

    // Multivariate polynomial ring Q[x, y, z] symmetry & cyclic checks
    let x = MPoly::var(3, 0).expect("x");
    let y = MPoly::var(3, 1).expect("y");
    let z = MPoly::var(3, 2).expect("z");
    let cyc = x.mul(&x).mul(&y).add(&y.mul(&y).mul(&z)).add(&z.mul(&z).mul(&x));
    assert!(cyc.is_cyclic_symmetric());
    assert!(!cyc.is_symmetric());
    let sym = x.add(&y).add(&z);
    assert!(sym.is_symmetric());
}

#[test]
fn test_interval_sqrt_certified_bounds() {
    let five = BigRat::from_i64(5);
    let iv = Interval::sqrt_bounds(&five, 5).expect("sqrt 5");
    assert!(iv.lo().mul(iv.lo()) <= five);
    assert!(iv.hi().mul(iv.hi()) >= five);
    assert!(iv.lo() > &BigRat::from_i64(2));
    let eight = Interval::sqrt_bounds(&BigRat::from_i64(8), 5).expect("sqrt 8");
    assert!(iv.hi() < eight.lo());
}

#[test]
fn test_adversarial_self_test_traps() {
    let report = run_self_test().expect("all 30 adversarial & white-box forgery traps must pass");
    assert_eq!(report.len(), 31);
    assert!(morpheus_lang::agent::is_allowed_model("Gemini 4 Neon"));
    assert!(morpheus_lang::agent::is_allowed_model("Morpheus-AutoProver-v0.1"));
    assert!(morpheus_lang::agent::is_allowed_model("Morpheus-AutoProver-v0.2"));
    assert!(morpheus_lang::agent::is_allowed_model("Morpheus-AutoProver-v0.3"));
    assert!(!morpheus_lang::agent::is_allowed_model("ExternalThirdParty"));
    assert!(!morpheus_lang::agent::is_allowed_model(""));
}

#[test]
fn test_all_five_proof_modules_and_lean_export() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let proofs_dir = manifest_dir.join("proofs");
    let expected = [
        ("hexagon_2612_00134_euler_mascheroni.mph", 14usize),
        ("hexagon_2612_00249_deg8_closure.mph", 18usize),
        ("hexagon_2612_00371_triadic_wreath_nauru.mph", 14usize),
        ("hexagon_2612_00613_horizon_hs1.mph", 14usize),
        ("horizon_hs3_nullcone_hagedorn.mph", 24usize),
        ("morpheus_autoprover_benchmark.mph", 9usize),
    ];
    for (fname, min_certs) in expected {
        let cert = check_file(&proofs_dir.join(fname)).expect(fname);
        assert_eq!(cert.certs.len(), min_certs, "unexpected cert count in {fname}");
        assert!(morpheus_lang::agent::is_allowed_model(&cert.model));
        let lean = emit_lean_certificate(&cert);
        assert!(lean.contains("\nmodule\n"));
        assert!(lean.contains(&format!("namespace {}", cert.module_name)));
        assert!(lean.contains("#print axioms "));
        assert!(!lean.contains(concat!("sor", "ry")));
        assert!(!lean.contains(concat!("native_", "decide")));
    }

    // Verify deterministic replay of source check
    let sample = "module Replay\nmodel \"Morpheus-AutoProver-v0.3\"\ndef x = 361 / 39\ntheorem t : x > 9 by auto\n";
    let c1 = check_source(sample).expect("replay 1");
    let c2 = check_source(sample).expect("replay 2");
    assert_eq!(c1.sha256_hex, c2.sha256_hex);
    assert_eq!(c1.seam_xor, c2.seam_xor);
    assert_eq!(c1.seam_fnv, c2.seam_fnv);
}

#[test]
fn test_all_five_external_benchmark_suites_and_tauceti_export() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let bench_dir = manifest_dir.join("benchmarks");
    let expected = [
        ("external_wiedijk100.mph", 29usize, "Morpheus-AutoProver-v0.2"),
        ("external_minif2f_olympiad.mph", 24usize, "Morpheus-AutoProver-v0.2"),
        ("external_smtlib_real_alg.mph", 23usize, "Morpheus-AutoProver-v0.2"),
        ("external_putnam_hilbert17.mph", 16usize, "Morpheus-AutoProver-v0.2"),
        ("external_tauceti_stress.mph", 20usize, "Morpheus-AutoProver-v0.3"),
    ];
    let mut certs = Vec::with_capacity(expected.len());
    let mut total = 0usize;
    for (fname, count, expected_model) in expected {
        let cert = check_file(&bench_dir.join(fname)).expect(fname);
        assert_eq!(cert.certs.len(), count, "unexpected cert count in {fname}");
        assert_eq!(cert.model, expected_model);
        let lean = emit_lean_certificate(&cert);
        assert!(lean.contains("\nmodule\n"));
        assert!(lean.contains(&format!("namespace {}", cert.module_name)));
        assert!(lean.contains("namespace MorpheusPrelude"));
        assert!(lean.contains("#print axioms "));
        assert!(!lean.contains(concat!("sor", "ry")));
        assert!(!lean.contains(concat!("native_", "decide")));
        total += cert.certs.len();
        certs.push(cert);
    }
    assert_eq!(total, 112);

    // Verify TauCeti `--emit-tauceti` workspace invariants:
    // shared MorpheusPrelude, `module` header, zero `#print axioms` inside library modules (`--iofail`),
    // every file <= 1,250L, non-vacuous `¬ (∀` refutations, `symm4_nonneg`, and `prime_of_noDivisorPow2`.
    let out_dir = std::env::temp_dir().join(format!("morpheus_tauceti_test_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&out_dir);
    let written = emit_tauceti_package(&certs, &out_dir).expect("emit_tauceti_package");
    assert!(written.len() >= 10);
    assert!(out_dir.join("lean-toolchain").is_file());
    assert!(out_dir.join("lakefile.toml").is_file());
    assert!(out_dir.join("MorpheusCerts.lean").is_file());
    assert!(out_dir.join("AxiomAudit.lean").is_file());

    let prelude = std::fs::read_to_string(out_dir.join("MorpheusCerts/MorpheusPrelude.lean"))
        .expect("read prelude");
    assert!(prelude.lines().count() <= 1250, "prelude exceeded TauCeti 1,250L cap");
    assert!(prelude.contains("\nmodule\n"));
    assert!(prelude.contains("prime_of_noDivisorPow2"));
    assert!(prelude.contains("symm4_nonneg"));
    assert!(!prelude.contains(".1"));
    assert!(!prelude.contains(".2"));

    for cert in &certs {
        let mod_src = std::fs::read_to_string(
            out_dir.join(format!("MorpheusCerts/{}.lean", cert.module_name)),
        )
        .expect("read module");
        assert!(
            mod_src.lines().count() <= 1250,
            "{} exceeded TauCeti 1,250L cap",
            cert.module_name
        );
        assert!(mod_src.contains("\nmodule\n"));
        assert!(mod_src.contains("public import MorpheusCerts.MorpheusPrelude"));
        assert!(!mod_src.contains("#print axioms"), "library module must have zero stdout for --iofail");
        assert!(mod_src.contains("¬ (∀"), "{} must emit non-vacuous counterexamples", cert.module_name);
    }

    let stress_src =
        std::fs::read_to_string(out_dir.join("MorpheusCerts/ExternalTauCetiStress.lean"))
            .expect("read stress module");
    assert!(stress_src.contains("MorpheusPrelude.symm4_nonneg"));
    assert!(stress_src.contains("MorpheusPrelude.prime_of_noDivisorPow2 1000003 10"));

    let audit_src = std::fs::read_to_string(out_dir.join("AxiomAudit.lean")).expect("read audit");
    assert_eq!(audit_src.matches("#print axioms ").count(), 112);

    let _ = std::fs::remove_dir_all(&out_dir);
}
