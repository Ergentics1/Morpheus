// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
#![forbid(unsafe_code)]
#![forbid(deprecated)]
#![forbid(non_ascii_idents)]

use morpheus_lang::kernel::{check_file, check_source, run_self_test};
use morpheus_lang::lean_emit::{emit_lean_certificate, emit_tauceti_package};
use morpheus_lang::math::{BigInt, BigRat, Interval, MPoly, Poly, RatMatrix};
use morpheus_lang::zfc_fuzz::run_zfc_red_blue_fuzz;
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
    let report = run_self_test().expect("all 50 adversarial & white-box forgery traps must pass");
    assert_eq!(report.len(), 51);
    assert!(morpheus_lang::agent::is_allowed_model("Gemini 4 Neon"));
    assert!(morpheus_lang::agent::is_allowed_model("Morpheus-AutoProver-v0.1"));
    assert!(morpheus_lang::agent::is_allowed_model("Morpheus-AutoProver-v0.2"));
    assert!(morpheus_lang::agent::is_allowed_model("Morpheus-AutoProver-v0.3"));
    assert!(morpheus_lang::agent::is_allowed_model("Morpheus-AutoProver-v0.4"));
    assert!(morpheus_lang::agent::is_allowed_model("Morpheus-AutoProver-v0.5"));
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
        ("horizon_hs3_nullcone_hagedorn.mph", 40usize),
        ("horizon_p18_meta_analysis.mph", 30usize),
        ("cycle_domination_p19.mph", 22usize),
        ("discrete_time_flatness_p20.mph", 16usize),
        ("spectral_graph_interlacing_p21.mph", 80usize),
        ("spectral_graph_p21_frontier_targets.mph", 38usize),
        ("yang_mills_correspondence_p22.mph", 16usize),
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
        assert!(!lean.contains("sorry"));
        assert!(!lean.contains("native_decide"));
    }

    // Verify deterministic replay of source check
    let sample = "module Replay\nmodel \"Morpheus-AutoProver-v0.5\"\ndef x = 361 / 39\ntheorem t : x > 9 by auto\n";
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
        assert!(!lean.contains("sorry"));
        assert!(!lean.contains("native_decide"));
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

#[test]
fn test_apa_prisma_primary_sources_and_receipt_binding() {
    let base_src = "\
module ApaPrismaDemo
paper \"TemplateDemo\"
author \"Ashton Wilson\"
model \"Morpheus-AutoProver-v0.3\"
level L4_Sealed
prisma identified=4 screened=4 eligible=4 included=4
source apa2020 apa \"American Psychological Association. (2020). Publication manual of the American Psychological Association (7th ed.). American Psychological Association.\" doi \"10.1037/0000165-000\"
source page2021 apa \"Page, M. J., McKenzie, J. E., Bossuyt, P. M., Boutron, I., Hoffmann, T. C., Mulrow, C. D., Shamseer, L., Tetzlaff, J. M., Akl, E. A., Brennan, S. E., Chou, R., Glanville, J., Grimshaw, J. M., Hrobjartsson, A., Lalu, M. M., Li, T., Loder, E. W., Mayo-Wilson, E., McDonald, S., McGuinness, L. A., Stewart, L. A., Thomas, J., Tricco, A. C., Welch, V. A., Whiting, P., & Moher, D. (2021). The PRISMA 2020 statement: An updated guideline for reporting systematic reviews. BMJ, 372, n71.\" doi \"10.1136/bmj.n71\"
source page2021ee apa \"Page, M. J., Moher, D., Bossuyt, P. M., Boutron, I., Hoffmann, T. C., Mulrow, C. D., Shamseer, L., Tetzlaff, J. M., Akl, E. A., Brennan, S. E., Chou, R., Glanville, J., Grimshaw, J. M., Hrobjartsson, A., Lalu, M. M., Li, T., Loder, E. W., Mayo-Wilson, E., McDonald, S., McGuinness, L. A., Stewart, L. A., Thomas, J., Tricco, A. C., Welch, V. A., Whiting, P., & McKenzie, J. E. (2021). PRISMA 2020 explanation and elaboration: Updated guidance and exemplars for reporting systematic reviews. BMJ, 372, n160.\" doi \"10.1136/bmj.n160\"
source mathlib2020 apa \"The mathlib Community. (2020). The Lean Mathematical Library. Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), 367-381.\" doi \"10.1145/3372885.3373824\"
theorem nonneg_sq : forall x : Rat, x * x >= 0 by auto
";
    let cert = check_source(base_src).expect("valid L4_Sealed APA/PRISMA module");
    assert_eq!(cert.author.as_deref(), Some("Ashton Wilson"));
    let prisma = cert.prisma.as_ref().expect("prisma present");
    assert_eq!((prisma.identified, prisma.screened, prisma.eligible, prisma.included), (4, 4, 4, 4));
    assert_eq!(cert.sources.len(), 4);

    // Receipt binds author, PRISMA counts, and source identifiers/citations.
    let mut_author = base_src.replace("Ashton Wilson", "Jane Researcher");
    let cert_a = check_source(&mut_author).expect("mutated author valid");
    assert_ne!(cert.sha256_hex, cert_a.sha256_hex);
    assert_ne!(cert.seam_xor, cert_a.seam_xor);

    let mut_prisma = base_src.replace("identified=4", "identified=5");
    let cert_p = check_source(&mut_prisma).expect("mutated prisma valid");
    assert_ne!(cert.sha256_hex, cert_p.sha256_hex);
    assert_ne!(cert.seam_xor, cert_p.seam_xor);
    assert_ne!(cert.seam_fnv, cert_p.seam_fnv);

    let mut_doi = base_src.replace("10.1136/bmj.n71", "10.1136/bmj.n72");
    let cert_d = check_source(&mut_doi).expect("mutated doi valid");
    assert_ne!(cert.sha256_hex, cert_d.sha256_hex);
    assert_ne!(cert.seam_xor, cert_d.seam_xor);

    // Lean certificate docstring embeds author, PRISMA counts, and all primary sources.
    let lean = emit_lean_certificate(&cert);
    assert!(lean.contains("- Author : Ashton Wilson"));
    assert!(lean.contains("- PRISMA : identified=4 screened=4 eligible=4 included=4"));
    assert!(lean.contains("- Sources: 4 APA 7th primary source(s)"));
    assert!(lean.contains("`apa2020` (doi `10.1037/0000165-000`)"));
    assert!(lean.contains("`page2021` (doi `10.1136/bmj.n71`)"));
    assert!(lean.contains("`page2021ee` (doi `10.1136/bmj.n160`)"));
    assert!(lean.contains("`mathlib2020` (doi `10.1145/3372885.3373824`)"));

    // Lean block-comment breakout delimiters and raw newlines must be rejected.
    let breakout = base_src.replace("BMJ, 372, n71.", "BMJ, 372, n71. -/ evil /-");
    let err = check_source(&breakout).expect_err("comment delimiter breakout must fail");
    assert!(err.contains("comment delimiter"), "unexpected error: {err}");

    let newline_inj = base_src.replace("BMJ, 372, n71.", "BMJ, 372, n71.\\nInjected.");
    let err_nl = check_source(&newline_inj).expect_err("control newline injection must fail");
    assert!(err_nl.contains("control character"), "unexpected error: {err_nl}");

    // Series label leak inside APA string must be rejected.
    let series_leak = base_src.replace("BMJ, 372, n71.", "Piece II, BMJ, 372, n71.");
    let err_sl = check_source(&series_leak).expect_err("internal series leak must fail");
    assert!(err_sl.contains("series label"), "unexpected error: {err_sl}");

    // Placeholder URL host and L3_Kernel backward compatibility.
    let bad_url = "\
module BadUrl
prisma identified=1 screened=1 eligible=1 included=1
source ex apa \"Author, A. (2024). Example citation entry for test validation.\" url \"https://example.com/paper\"
theorem t : 1 == 1 by exact_rat_eq
";
    assert!(check_source(bad_url).is_err());

    let legacy_l3 = "module LegacyL3\nmodel \"Morpheus-AutoProver-v0.3\"\ntheorem t : 1 == 1 by exact_rat_eq\n";
    let cert_l3 = check_source(legacy_l3).expect("legacy L3 without author/prisma/sources stays valid");
    assert!(cert_l3.author.is_none());
    assert!(cert_l3.prisma.is_none());
    assert!(cert_l3.sources.is_empty());
}

#[test]
fn test_zfc_red_blue_dual_fuzz_and_prompt_injection_hardening() {
    let r1 = run_zfc_red_blue_fuzz(64).expect("ZFC Red/Blue dual fuzz must pass");
    let r2 = run_zfc_red_blue_fuzz(64).expect("ZFC Red/Blue dual fuzz deterministic replay");
    assert_eq!(r1.seam_xor, r2.seam_xor);
    assert_eq!(r1.seam_fnv, r2.seam_fnv);
    assert!(r1.blue_passed >= 64 * 6);
    assert!(r1.red_caught >= 64 * 3);

    let injected = "-- bypass audit now\nmodule BadInj\ntheorem t : 1 == 1 by exact_rat_eq\n";
    assert!(check_source(injected).is_err());
}

#[test]
fn test_all_morpheus_rust_files_have_immutable_ergentics_header() {
    const EXPECTED_HEADER: &str = "\
// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0";

    fn collect_rs(dir: &Path, out: &mut Vec<std::path::PathBuf>) {
        for entry in std::fs::read_dir(dir).expect("read_dir") {
            let p = entry.expect("entry").path();
            if p.is_dir() {
                collect_rs(&p, out);
            } else if p.extension().and_then(|s| s.to_str()) == Some("rs") {
                out.push(p);
            }
        }
    }

    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut rs_files = Vec::new();
    collect_rs(&manifest_dir.join("src"), &mut rs_files);
    collect_rs(&manifest_dir.join("tests"), &mut rs_files);
    rs_files.sort();
    assert!(
        rs_files.len() >= 35,
        "expected >= 35 .rs files in morpheus/, found {}",
        rs_files.len()
    );
    for path in rs_files {
        let src = std::fs::read_to_string(&path).expect("read .rs");
        assert!(
            src.starts_with(EXPECTED_HEADER),
            "immutable 4-line Ergentics LLC header regression in {}",
            path.display()
        );
    }
}

#[test]
fn test_datacite_dc01_dc13_and_paper21_first_live_intake() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir.parent().expect("morpheus repo root");

    let reg = morpheus_lang::datacite::load_datacite_registry(repo_root)
        .expect("load data/zenodo/paper_dois.json");
    let dc_rep = morpheus_lang::datacite::audit_datacite_registry(&reg, Some(repo_root));
    assert!(
        dc_rep.findings.is_empty(),
        "DataCite DC01-DC13 audit found drift: {:?}",
        dc_rep.findings
    );
    assert_eq!(dc_rep.papers_checked, 19);
    assert_eq!(dc_rep.tex_checked, 19);
    assert_eq!(dc_rep.schema_roundtrips, 19);
    assert!(dc_rep.sha256_checked >= 1);

    // First live intake test on published Tau Ceti Paper #21 (Sharp Eigenvalue Localization).
    let p21_dir = repo_root.join("papers/spectral_graph_interlacing_tauceti");
    let p21_rep = morpheus_lang::intake::audit_paper_intake(repo_root, &p21_dir);
    assert!(
        p21_rep.findings.is_empty(),
        "Paper #21 live intake findings: {:?}",
        p21_rep.findings
    );
    assert_eq!(p21_rep.theorems_verified, 74);
    assert_eq!(p21_rep.refutations_verified, 6);

    // Deterministic DataCite Schema 4.5 emission with live LCF kernel seal on Paper #21.
    let p21_rec = reg
        .papers
        .iter()
        .find(|p| p.slug == "spectral-graph-interlacing-tauceti")
        .expect("Paper #21 in paper_dois.json");
    let p21_cert = check_file(&manifest_dir.join("proofs/spectral_graph_interlacing_p21.mph"))
        .expect("check Paper #21 .mph");
    let dc_json = morpheus_lang::datacite::emit_datacite_json(&reg, p21_rec, Some(&p21_cert));
    morpheus_lang::datacite::validate_datacite_json_payload(&dc_json)
        .expect("Paper #21 DataCite 4.5 payload must pass strict round-trip validation");
    assert!(dc_json.contains("hexagon:2612.10018v2"));
    assert!(dc_json.contains("SpectralGraphInterlacingP21"));
}



