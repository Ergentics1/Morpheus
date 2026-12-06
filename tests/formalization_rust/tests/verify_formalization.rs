#![forbid(unsafe_code)]
//! Integration & unit test suite for `morpheus-formalization-audit` (`CI-14`).
//! Covers FIPS 180-4 SHA-256, `SplitMix64`/`FNV-1a64` seam parity, order-preserving
//! JSON, YAML `v0.4`, Lean 4 lexer, gates `F1`–`F6`, byte-exact `FORMALIZATION_LEDGER.md`
//! parity, `5/5` formalization negative traps, Palomar static audit, and `6/6`
//! Palomar adversarial traps (`P1`–`P6`).

use std::fs;

use morpheus_formalization_audit::crypto::{fnv1a64, sha256_hex, splitmix64_step, SEED_FORMAL};
use morpheus_formalization_audit::find_repo_root;
use morpheus_formalization_audit::json::parse_json;
use morpheus_formalization_audit::lean_lex::{
    extract_imports, extract_lean_declarations, find_forbidden_tokens, has_module_header,
    physical_lines, strip_lean_comments_compact, strip_lean_comments_preserve_newlines,
};
use morpheus_formalization_audit::ledger::{
    gate_f1_tex_coverage, gate_f2_lean_symbols, gate_f3_antifacade_tiers,
    gate_f4_dag_and_md_parity, gate_f5_negative_traps, gate_f6_splitmix64_digest,
    gate_f7_correspondence_contract, load_ledger, render_markdown, verify_ledger_manifest,
};
use morpheus_formalization_audit::palomar::{
    check_palomar_package, check_tauceti_integrity, find_palomar_packages, run_palomar_self_test,
};
use morpheus_formalization_audit::yaml::{find_template_sentinels, parse_simple_yaml};

#[test]
fn sha256_nist_vectors() {
    assert_eq!(
        sha256_hex(b""),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
}

#[test]
fn crypto_splitmix64_and_fnv1a64_deterministic() {
    let (s1, z1) = splitmix64_step(SEED_FORMAL);
    let (s2, z2) = splitmix64_step(SEED_FORMAL);
    assert_eq!(s1, s2);
    assert_eq!(z1, z2);
    assert_ne!(z1, 0);
    assert_eq!(fnv1a64(b""), 0xCBF2_9CE4_8422_2325);
    assert_eq!(fnv1a64(b"foobar"), 0x8594_4171_F739_67E8);
}

#[test]
fn json_preserves_key_order_and_utf8_escapes() {
    let raw = r#"{"z": 1, "a": "\u03b1\u2192\u03b2", "m": [true, false, null, -42]}"#;
    let val = parse_json(raw).expect("valid JSON");
    let keys: Vec<&str> = val
        .as_obj()
        .expect("object")
        .iter()
        .map(|(k, _)| k.as_str())
        .collect();
    assert_eq!(keys, vec!["z", "a", "m"]);
    assert_eq!(val.get("a").and_then(|v| v.as_str().ok()), Some("α→β"));
    assert_eq!(
        val.get("m")
            .and_then(|v| v.as_arr().ok())
            .and_then(|a| a.get(3))
            .and_then(|v| v.as_i64().ok()),
        Some(-42)
    );
}

#[test]
fn yaml_parser_handles_folded_scalars_with_hash_and_sentinels() {
    let sample = "\
version: \"v0.4\"
project:
  name: Paper #15 Test
  description: >-
    Paper #15 preserves literal # inside folded blocks
    across lines.
  authors: [\"Ergentics\"]
status:
  sorry_count: 0
  note: \"TEMPLATE: replace me\"
";
    let doc = parse_simple_yaml(sample).expect("parse YAML");
    assert_eq!(doc.get("version").and_then(|v| v.as_str().ok()), Some("v0.4"));
    let desc = doc
        .get("project")
        .and_then(|p| p.get("description"))
        .and_then(|v| v.as_str().ok())
        .unwrap_or("");
    assert!(desc.contains("Paper #15 preserves literal #"), "desc={}", desc);
    let mut sentinels = Vec::new();
    find_template_sentinels(&doc, "$", &mut sentinels);
    assert_eq!(sentinels, vec!["$.status.note"]);
}

#[test]
fn lean_lexer_edge_cases() {
    assert!(has_module_header("-- header\n/- nested /- block -/ -/\nmodule\nimport Mathlib\n"));
    assert!(!has_module_header("/-- doc comment -/\nmodule\n"));
    assert!(!has_module_header("/-! module doc -/\nmodule\n"));
    assert!(!has_module_header("module_extra\n"));
    assert!(!has_module_header("import Mathlib\n"));

    assert_eq!(physical_lines(""), 0);
    assert_eq!(physical_lines("a\nb\n"), 2);
    assert_eq!(physical_lines("a\nb"), 2);

    let sample = "module\npublic import Mathlib.Algebra.Ring.Basic\n/- sorry -/\nnamespace Foo\n  theorem bar (n : Nat) : n = n := rfl\nend Foo\n";
    let decls = extract_lean_declarations(sample);
    assert!(decls.contains("Foo.bar"));
    let code = strip_lean_comments_preserve_newlines(sample);
    assert_eq!(extract_imports(&code), vec!["Mathlib.Algebra.Ring.Basic"]);
    assert!(find_forbidden_tokens(&code, &["sorry"], false).is_empty());

    let quoted = "def msg := \"zero sorry here\"\n";
    assert!(find_forbidden_tokens(&strip_lean_comments_compact(quoted), &["sorry"], true).is_empty());
}

#[test]
fn ledger_manifest_and_gates_f1_to_f7_pass() {
    let root = find_repo_root(None).expect("repo root");
    let manifest_msg = verify_ledger_manifest(&root).expect("MANIFEST.sha256 must verify");
    assert!(manifest_msg.contains("OK"));

    let ledger = load_ledger(&root).expect("load statement_ledger.json");

    let (ok1, d1) = gate_f1_tex_coverage(&root, &ledger);
    assert!(ok1, "F1 failed: {}", d1);

    let (ok2, d2) = gate_f2_lean_symbols(&root, &ledger);
    assert!(ok2, "F2 failed: {}", d2);

    let (ok3, d3) = gate_f3_antifacade_tiers(&root, &ledger);
    assert!(ok3, "F3 failed: {}", d3);

    let (ok4, d4) = gate_f4_dag_and_md_parity(&root, &ledger, true);
    assert!(ok4, "F4 failed: {}", d4);

    let (ok5, d5) = gate_f5_negative_traps(&root, &ledger);
    assert!(ok5, "F5 failed: {}", d5);

    let (ok6, d6, xhex, fhex) = gate_f6_splitmix64_digest(&ledger);
    assert!(ok6, "F6 failed: {}", d6);
    assert!(xhex.starts_with("0x") && xhex.len() == 18);
    assert!(fhex.starts_with("0x") && fhex.len() == 18);

    let (ok7, d7) = gate_f7_correspondence_contract(&root, &ledger);
    assert!(ok7, "F7 failed: {}", d7);
}

#[test]
fn emitted_markdown_matches_disk_byte_for_byte() {
    let root = find_repo_root(None).expect("repo root");
    let ledger = load_ledger(&root).expect("load ledger");
    let rendered = render_markdown(&ledger);
    let on_disk = fs::read_to_string(root.join("FORMALIZATION_LEDGER.md"))
        .expect("read FORMALIZATION_LEDGER.md");
    assert_eq!(
        sha256_hex(rendered.as_bytes()),
        sha256_hex(on_disk.as_bytes()),
        "Rust rendered FORMALIZATION_LEDGER.md SHA-256 differs from disk"
    );
    assert_eq!(rendered, on_disk);
}

#[test]
fn palomar_static_audit_and_eleven_traps_pass() {
    let root = find_repo_root(None).expect("repo root");
    let pkgs = find_palomar_packages(&root).expect("discover Palomar packages");
    assert!(
        pkgs.len() >= 3,
        "expected >= 3 Palomar packages (Paper #15 + Paper #08 + HS-I), found {}",
        pkgs.len()
    );
    let (ok_pkg, msg_pkg, errs) = check_palomar_package(&root);
    assert!(ok_pkg, "Palomar package check failed: {} ({:?})", msg_pkg, errs);

    let (ok_tau, msg_tau, tau_errs) = check_tauceti_integrity(&root);
    assert!(ok_tau, "TauCeti check failed: {} ({:?})", msg_tau, tau_errs);

    let (ok_self, msg_self) = run_palomar_self_test(&root);
    assert!(ok_self, "Palomar self-test failed: {}", msg_self);
    assert!(msg_self.contains("11/11 adversarial Palomar/TauCeti traps PASS"));
}
