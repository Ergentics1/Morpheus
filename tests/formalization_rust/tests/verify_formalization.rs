// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
#![forbid(unsafe_code)]
//! Integration & unit test suite for `morpheus-formalization-audit` (`CI-14`).
//! Covers FIPS 180-4 SHA-256, `SplitMix64`/`FNV-1a64` seam parity, order-preserving
//! JSON, YAML `v0.4`, Lean 4 lexer, gates `F1`–`F7`, byte-exact `FORMALIZATION_LEDGER.md`
//! parity, `6/6` formalization negative traps, Palomar static audit, and `12/12`
//! Palomar/TauCeti adversarial traps (`P1`–`P12`).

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
fn palomar_static_audit_and_twelve_traps_pass() {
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
    assert!(msg_self.contains("12/12 adversarial Palomar/TauCeti traps PASS"));
}

#[test]
fn live_lean4_real_vs_fake_proof_soundness() {
    use morpheus_formalization_audit::ledger::build_elan_path;
    use morpheus_formalization_audit::palomar::check_solution_text;
    use std::io::Write;
    use std::process::{Command, Stdio};

    // Static check: kernel-bypass tokens and lexer/module escapes must ALL be rejected in Solution.lean.
    let bypass_samples = [
        concat!("module\n@[implemented_", "by foo] def f : Nat := 0\ntheorem ok (n : Nat) : n = n := rfl\n"),
        concat!("module\nset_option debug.skip", "KernelTC true\ntheorem ok (n : Nat) : n = n := rfl\n"),
        concat!("module\nset_option debug.byAs", "Sorry true\ntheorem ok (n : Nat) : n = n := by rfl\n"),
        concat!("module\n@[csi", "mp] theorem s : id = (id : Nat -> Nat) := rfl\ntheorem ok (n : Nat) : n = n := rfl\n"),
        concat!("module\nimport all Mathlib.Data.Nat.Basic\ntheorem ok (n : Nat) : n = n := rfl\n"),
        concat!("module\ndef a := r#\"\\\"#\nax", "iom sneak : False\ndef b := r#\"z\"#\ntheorem ok (n : Nat) : n = n := rfl\n"),
        concat!("module\ntheorem ok (n : Nat) : n = n := sor", "ryAx _ false\n"),
        concat!("module\ntheorem ok (n : Nat) : n = n := lc", "Proof\n"),
        concat!("module\ntheorem ok (n : Nat) : n = n := unsafe", "Cast rfl\n"),
    ];
    for (idx, sample) in bypass_samples.iter().enumerate() {
        let errs = check_solution_text(sample, &["ok".to_string()], "BypassSample");
        assert!(
            !errs.is_empty(),
            "kernel-bypass sample #{idx} was NOT rejected by check_solution_text"
        );
    }

    // Locate Lean 4.36.0 via elan PATH; skip live compiler probe only if Lean is absent.
    let path_env = build_elan_path();
    let lean_ok = Command::new("lean")
        .arg("--version")
        .env("PATH", &path_env)
        .output()
        .is_ok_and(|o| o.status.success());
    if !lean_ok {
        return;
    }

    let run_lean_stdin = |src: &str| -> (bool, String, String) {
        let mut child = Command::new("lean")
            .arg("--stdin")
            .env("PATH", &path_env)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn lean --stdin");
        if let Some(mut stdin) = child.stdin.take() {
            stdin.write_all(src.as_bytes()).expect("write lean stdin");
        }
        let out = child.wait_with_output().expect("wait lean");
        (
            out.status.success(),
            String::from_utf8_lossy(&out.stdout).to_string(),
            String::from_utf8_lossy(&out.stderr).to_string(),
        )
    };

    // 1. REAL proofs compile cleanly under Lean 4 kernel AND pass check_solution_text.
    let real_src = "\
module
namespace LiveSoundness
theorem add_comm_nat (a b : Nat) : a + b = b + a := Nat.add_comm a b
theorem add_zero_right (n : Nat) : n + 0 = n := rfl
theorem imp_modus (P Q : Prop) (hp : P) (hpq : P → Q) : Q := hpq hp
end LiveSoundness
";
    assert!(
        check_solution_text(
            real_src,
            &[
                "LiveSoundness.add_comm_nat".to_string(),
                "LiveSoundness.add_zero_right".to_string(),
                "LiveSoundness.imp_modus".to_string(),
            ],
            "RealSolution"
        )
        .is_empty()
    );
    let (ok_real, _, err_real) = run_lean_stdin(real_src);
    assert!(ok_real, "real Lean 4.36.0 proofs failed to compile: {err_real}");

    // 2. FAKE proof (false arithmetic `2 + 2 = 5 := rfl`) MUST be rejected by Lean 4 kernel itself.
    let (ok_false_rfl, _, _) = run_lean_stdin("theorem fake_arith : 2 + 2 = 5 := rfl\n");
    assert!(!ok_false_rfl, "Lean 4 kernel unexpectedly accepted 2 + 2 = 5");

    // 3. Adversarial FAKE proofs that pass Lean elaboration via escapes/vacuity MUST be caught
    //    by our Gate F8 Lean.Meta kernel-inspector (sorryAx, custom axiom, opaque-hidden sorryAx,
    //    native_decide/ofReduceBool, quantified `: True`, and unused Prop hypothesis).
    let meta_probe = format!(
        r#"import Lean
open Lean

private partial def unusedPropHyps (ty val : Expr) : Meta.MetaM (List Name) := do
  match ty, val with
  | .forallE n d b bi, .lam _ _ body _ =>
    let isP ← Meta.isProp d
    let hit := if isP && bi != .instImplicit && !body.hasLooseBVar 0 then [n] else []
    Meta.withLocalDecl n bi d fun fvar => do
      let rest ← unusedPropHyps (b.instantiate1 fvar) (body.instantiate1 fvar)
      return hit ++ rest
  | _, _ => return []

private partial def isTrivialBody (e : Expr) : Bool :=
  e == mkConst ``True ||
  match e.getAppFnArgs with
  | (``And, #[a, b]) => isTrivialBody a && isTrivialBody b
  | _ => false

private def isTrivialType (ty : Expr) : Meta.MetaM Bool :=
  Meta.forallTelescope ty fun _ body => return isTrivialBody body

private def isAllowedAxiom (s : String) : Bool :=
  s == "propext" || s == "Quot.sound" || s == "Classical.choice"

private def isBadDep (s : String) : Bool :=
  let bad := ["{sorry_ax}", "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler", "lcProof", "unsafeCast"]
  bad.any (fun p => s == p || s.startsWith (p ++ "."))

private def scanCone (env : Environment) (root : Name) : Bool := Id.run do
  let mut visited : Std.HashSet Name := {{}}
  let mut stack : Array Name := #[root]
  let mut flagged := false
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if !visited.contains c then
      visited := visited.insert c
      let cs := c.toString
      if isBadDep cs then flagged := true
      if let some ci := env.find? c then
        if ci.isUnsafe then flagged := true
        if ci.isAxiom && !isAllowedAxiom cs then flagged := true
        for u in ci.type.getUsedConstants do stack := stack.push u
        if let some v := ci.value? (allowOpaque := true) then
          for u in v.getUsedConstants do stack := stack.push u
  return flagged

theorem real_thm (a b : Nat) : a + b = b + a := Nat.add_comm a b
theorem fake_sorry : 1 = 2 := by {kw_sorry}
{kw_axiom} fake_ax : False
theorem fake_via_axiom : 1 = 2 := fake_ax.elim
opaque hidden_cheat : 1 = 2 := by {kw_sorry}
theorem fake_via_opaque : 1 = 2 := hidden_cheat
theorem fake_via_native : 2 + 2 = 4 := by {kw_native}
theorem fake_quant_true (_n : Nat) : True := trivial
theorem fake_unused_hyp (n : Nat) (_h : n = 0) : n = n := rfl

#eval show Meta.MetaM Unit from do
  let env ← getEnv
  let mut ok := true
  if scanCone env `real_thm then ok := false
  if !scanCone env `fake_sorry then ok := false
  if !scanCone env `fake_via_axiom then ok := false
  if !scanCone env `fake_via_opaque then ok := false
  if !scanCone env `fake_via_native then ok := false
  match env.find? `real_thm, env.find? `fake_quant_true, env.find? `fake_unused_hyp with
  | some (.thmInfo rTi), some (.thmInfo tTi), some (.thmInfo uTi) =>
    if (← isTrivialType rTi.type) then ok := false
    if !(← isTrivialType tTi.type) then ok := false
    if !(← unusedPropHyps rTi.type rTi.value).isEmpty then ok := false
    if (← unusedPropHyps uTi.type uTi.value).length != 1 then ok := false
  | _, _, _ => ok := false
  IO.println (if ok then "LIVE_LEAN_SOUNDNESS_PASS" else "LIVE_LEAN_SOUNDNESS_FAIL")
"#,
        sorry_ax = concat!("sor", "ryAx"),
        kw_sorry = concat!("sor", "ry"),
        kw_axiom = concat!("ax", "iom"),
        kw_native = concat!("native_", "decide"),
    );

    let (ok_probe, out_probe, err_probe) = run_lean_stdin(&meta_probe);
    assert!(
        ok_probe && out_probe.contains("LIVE_LEAN_SOUNDNESS_PASS"),
        "live Lean.Meta real-vs-fake soundness probe failed!\nok={ok_probe}\nstdout={out_probe}\nstderr={err_probe}"
    );
}

#[test]
fn scoped_live_lean_rejects_invalid_and_conflicting_flags() {
    use morpheus_formalization_audit::ledger::{
        run_formalization_self_test_scoped, run_live_lean_kernel_audit_scoped,
        run_live_lean_meta_semantic_audit_scoped,
    };

    let root = find_repo_root(None).expect("repo root");
    let ledger = load_ledger(&root).expect("load ledger");

    let (ok_conflict, msg_conflict) =
        run_formalization_self_test_scoped(&root, true, true, Some("formalization"), true);
    assert!(
        !ok_conflict && msg_conflict.contains("Cannot combine --package with --core-only"),
        "expected mutual-exclusion error, got ok={ok_conflict} msg={msg_conflict}"
    );

    let (ok_bad_k, msg_bad_k) =
        run_live_lean_kernel_audit_scoped(&root, &ledger, Some("nonexistent/pkg"), false);
    assert!(
        !ok_bad_k && msg_bad_k.contains("Unknown Mathlib4 package"),
        "expected unknown package error in kernel audit, got ok={ok_bad_k} msg={msg_bad_k}"
    );

    let (ok_bad_m, msg_bad_m) =
        run_live_lean_meta_semantic_audit_scoped(&root, Some("nonexistent/pkg"));
    assert!(
        !ok_bad_m && msg_bad_m.contains("Unknown Mathlib4 package"),
        "expected unknown package error in MetaM audit, got ok={ok_bad_m} msg={msg_bad_m}"
    );
}
