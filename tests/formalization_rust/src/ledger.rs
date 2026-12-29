// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! End-to-End Formalization Ledger Auditor (`F1`–`F8`), deterministic
//! `FORMALIZATION_LEDGER.md` emitter, `MANIFEST.sha256` verifier, and live
//! Lean 4.36.0 `Lean.collectAxioms` + `Lean.Meta` kernel inspector.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::env;
use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

use crate::crypto::{fnv1a64, sha256_hex, splitmix64_step, FNV_OFFSET, GOLDEN_GAMMA, SEED_FORMAL};
use crate::json::{parse_json, JsonVal};
use crate::lean_lex::parse_lean_project;

pub const STANDARD_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];
pub const CHOICE_FREE_AXIOMS: &[&str] = &["propext", "Quot.sound"];
pub const FORBIDDEN_AXIOMS: &[&str] = &[
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.ofReduceNat",
    "Lean.trustCompiler",
];
pub const PURE_LEAN_CHOICE_FREE_SUITES: &[(&str, &str)] = &[
    ("papers/horizon_synthesis/piece2_smallbody_crtbp/lean", "HS2SmallBodyCRTBP"),
    ("papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/lean", "HS3NullConeHagedorn"),
    ("papers/horizon_dynamics_meta_analysis/lean", "HorizonMetaAnalysis"),
];

pub const UPSTREAM_TEX_MAP: &[(&str, &str)] = &[
    ("Paper#01", "paper/prime-cadences.tex"),
    (
        "HS-I",
        "papers/horizon_synthesis/piece1_propulsion_hardware/paper/piece1_propulsion_hardware.tex",
    ),
    (
        "HS-II",
        "papers/horizon_synthesis/piece2_smallbody_crtbp/paper/piece2_smallbody_crtbp.tex",
    ),
    (
        "HS-III",
        "papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/paper/piece3_nullcone_tuft_hagedorn.tex",
    ),
    (
        "PC-II",
        "papers/triadic_wreath_nauru/paper/triadic_wreath_nauru.tex",
    ),
    (
        "PC-III",
        "papers/triadic_3adic_frontier/paper/triadic_3adic_frontier.tex",
    ),
    (
        "PC-IV",
        "papers/arithmetic_frontiers_closure/paper/arithmetic_frontiers_closure.tex",
    ),
    (
        "PC-V",
        "papers/realquad_x02116_deg8/paper/realquad_x02116_deg8.tex",
    ),
    (
        "PC-VI",
        "papers/triadic_open_frontiers/paper/triadic_open_frontiers.tex",
    ),
    (
        "PC-VII",
        "papers/even_primitive_octic_closure/paper/even_primitive_octic_closure.tex",
    ),
    (
        "Paper#14",
        "papers/euler_mascheroni_frontier/paper/euler_mascheroni_frontier.tex",
    ),
    (
        "PC-VIII",
        "papers/complete_deg8_nauru_closure/paper/complete_deg8_nauru_closure.tex",
    ),
];

fn lookup_upstream_tex(key: &str) -> Option<&'static str> {
    UPSTREAM_TEX_MAP
        .iter()
        .find(|(k, _)| *k == key)
        .map(|(_, v)| *v)
}

pub fn load_ledger(root: &Path) -> Result<JsonVal, String> {
    let path = root.join("data/formalization/statement_ledger.json");
    let text = fs::read_to_string(&path)
        .map_err(|e| format!("failed reading {}: {}", path.display(), e))?;
    parse_json(&text)
}

/// Verify `data/formalization/MANIFEST.sha256` using pure-Rust FIPS 180-4 SHA-256.
pub fn verify_ledger_manifest(root: &Path) -> Result<String, String> {
    let manifest_path = root.join("data/formalization/MANIFEST.sha256");
    let text = fs::read_to_string(&manifest_path)
        .map_err(|e| format!("missing {}: {}", manifest_path.display(), e))?;
    let mut checked = 0usize;
    for raw in text.lines() {
        let line = raw.trim();
        if line.is_empty() {
            continue;
        }
        let mut parts = line.split_whitespace();
        let expected = parts
            .next()
            .ok_or_else(|| format!("malformed manifest line: {}", line))?;
        let rel = parts
            .next()
            .ok_or_else(|| format!("malformed manifest path: {}", line))?;
        let bytes = fs::read(root.join(rel))
            .map_err(|e| format!("failed reading {}: {}", rel, e))?;
        let actual = sha256_hex(&bytes);
        if actual != expected {
            return Err(format!(
                "SHA-256 mismatch for {}: actual {} != manifest {}",
                rel, actual, expected
            ));
        }
        checked += 1;
    }
    if checked == 0 {
        return Err("data/formalization/MANIFEST.sha256 is empty".into());
    }
    Ok(format!("data/formalization/MANIFEST.sha256 ({}/{} OK)", checked, checked))
}

/// Extract ordered `(env, label)` for every `\begin{theorem|proposition|lemma|corollary}` in `tex_path`.
pub fn extract_tex_statements(tex_path: &Path) -> Result<Vec<(String, String)>, String> {
    let src = fs::read_to_string(tex_path)
        .map_err(|e| format!("read {}: {}", tex_path.display(), e))?;
    let mut out = Vec::new();
    let needle = "\\begin{";
    let mut pos = 0;
    while let Some(rel) = src[pos..].find(needle) {
        let start = pos + rel + needle.len();
        let Some(end_brace_rel) = src[start..].find('}') else {
            break;
        };
        let env = &src[start..start + end_brace_rel];
        let mut cursor = start + end_brace_rel + 1;
        if matches!(env, "theorem" | "proposition" | "lemma" | "corollary") {
            // Optional `[...]` title argument
            if src[cursor..].starts_with('[') {
                if let Some(close_br) = src[cursor + 1..].find(']') {
                    cursor = cursor + 1 + close_br + 1;
                }
            }
            // Immediate `\label{...}` after optional whitespace, else search next 250 chars
            let mut lbl = String::new();
            let ws_skipped = src[cursor..].trim_start();
            if let Some(after_lbl) = ws_skipped.strip_prefix("\\label{") {
                if let Some(close_l) = after_lbl.find('}') {
                    lbl = after_lbl[..close_l].to_string();
                }
            } else {
                let chunk: String = src[cursor..].chars().take(250).collect();
                if let Some(lpos) = chunk.find("\\label{") {
                    let after = &chunk[lpos + 7..];
                    if let Some(close_l) = after.find('}') {
                        lbl = after[..close_l].to_string();
                    }
                }
            }
            out.push((env.to_string(), lbl));
        }
        pos = cursor;
    }
    Ok(out)
}

fn extract_all_tex_labels(src: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut pos = 0;
    while let Some(rel) = src[pos..].find("\\label{") {
        let start = pos + rel + 7;
        if let Some(end_rel) = src[start..].find('}') {
            out.insert(src[start..start + end_rel].to_string());
            pos = start + end_rel + 1;
        } else {
            break;
        }
    }
    out
}

pub fn resolve_dotted_key(obj: &JsonVal, dotted: &str) -> bool {
    let mut cur = obj;
    for part in dotted.split('.') {
        match cur.get(part) {
            Some(next) => cur = next,
            None => return false,
        }
    }
    true
}

fn req_str<'a>(v: &'a JsonVal, key: &str) -> &'a str {
    v.get(key).and_then(|x| x.as_str().ok()).unwrap_or("")
}

pub fn gate_f1_tex_coverage(root: &Path, ledger: &JsonVal) -> (bool, String) {
    let mut errors = Vec::new();
    let papers = match ledger.get("papers").and_then(|v| v.as_arr().ok()) {
        Some(p) if !p.is_empty() => p,
        _ => return (false, "No papers registered in statement_ledger.json".into()),
    };

    let mut total_stmts = 0usize;
    let mut total_keys = 0usize;

    for paper in papers {
        let slug = req_str(paper, "slug");
        let tex_rel = req_str(paper, "tex_path");
        let tex_path = root.join(tex_rel);
        if !tex_path.is_file() {
            errors.push(format!("{}: missing tex_path {}", slug, tex_rel));
            continue;
        }
        let tex_stmts = match extract_tex_statements(&tex_path) {
            Ok(s) => s,
            Err(e) => {
                errors.push(e);
                continue;
            }
        };
        let led_stmts = paper
            .get("statements")
            .and_then(|v| v.as_arr().ok())
            .unwrap_or(&[]);
        let led_pairs: Vec<(String, String)> = led_stmts
            .iter()
            .map(|s| (req_str(s, "env").to_string(), req_str(s, "tex_label").to_string()))
            .collect();
        if tex_stmts != led_pairs {
            let tex_set: BTreeSet<_> = tex_stmts.iter().cloned().collect();
            let led_set: BTreeSet<_> = led_pairs.iter().cloned().collect();
            let missing: Vec<_> = tex_set.difference(&led_set).collect();
            let extra: Vec<_> = led_set.difference(&tex_set).collect();
            errors.push(format!(
                "{}: TeX/ledger statement mismatch (tex={}, ledger={}, missing={:?}, extra={:?})",
                slug,
                tex_stmts.len(),
                led_pairs.len(),
                missing,
                extra
            ));
        }
        total_stmts += led_stmts.len();

        let cal_rel = req_str(paper, "calibration_json");
        let cal_path = root.join(cal_rel);
        if !cal_path.is_file() {
            errors.push(format!("{}: missing calibration_json {}", slug, cal_rel));
        } else {
            match fs::read_to_string(&cal_path).and_then(|s| {
                parse_json(&s)
                    .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))
            }) {
                Ok(cal_obj) => {
                    for s in led_stmts {
                        let sid = req_str(s, "id");
                        if let Some(keys) = s
                            .get("compute_planes")
                            .and_then(|cp| cp.get("calibration_keys"))
                            .and_then(|k| k.as_arr().ok())
                        {
                            for key_v in keys {
                                let key = key_v.as_str().unwrap_or("");
                                total_keys += 1;
                                if !resolve_dotted_key(&cal_obj, key) {
                                    errors.push(format!(
                                        "{}/{}: missing calibration key '{}'",
                                        slug, sid, key
                                    ));
                                }
                            }
                        }
                    }
                }
                Err(e) => errors.push(format!("{}: invalid calibration JSON ({})", slug, e)),
            }
        }
    }

    if !errors.is_empty() {
        return (false, errors.into_iter().take(5).collect::<Vec<_>>().join("; "));
    }
    (
        true,
        format!(
            "{} paper(s), {}/{} TeX statements 100% mapped, {} calibration keys verified",
            papers.len(),
            total_stmts,
            total_stmts,
            total_keys
        ),
    )
}

pub fn gate_f2_lean_symbols(root: &Path, ledger: &JsonVal) -> (bool, String) {
    let mut errors = Vec::new();
    let mut total_core = 0usize;
    let mut total_mathlib = 0usize;

    let papers = ledger
        .get("papers")
        .and_then(|v| v.as_arr().ok())
        .unwrap_or(&[]);

    for paper in papers {
        let slug = req_str(paper, "slug");
        let core_proj = root.join(req_str(paper, "zero_mathlib_lean_project"));
        let math_proj = root.join(req_str(paper, "mathlib_lean_project"));
        let math_mod = req_str(paper, "mathlib_module");

        let core_scan = match parse_lean_project(root, &core_proj) {
            Ok(s) => s,
            Err(e) => {
                errors.push(e);
                continue;
            }
        };
        let math_scan = match parse_lean_project(root, &math_proj) {
            Ok(s) => s,
            Err(e) => {
                errors.push(e);
                continue;
            }
        };
        errors.extend(core_scan.forbidden_hits);
        errors.extend(math_scan.forbidden_hits);

        let mut seen_core = BTreeSet::new();
        let mut seen_math = BTreeSet::new();
        let stmts = paper
            .get("statements")
            .and_then(|v| v.as_arr().ok())
            .unwrap_or(&[]);
        for s in stmts {
            let sid = req_str(s, "id");
            for item in s
                .get("zero_mathlib_lean")
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[])
            {
                let d = req_str(item, "decl");
                seen_core.insert(d.to_string());
                if !core_scan.decls.contains_key(d) {
                    errors.push(format!("{}/{}: missing zero-Mathlib decl '{}'", slug, sid, d));
                }
                if !core_scan.printed.contains(d) {
                    errors.push(format!(
                        "{}/{}: zero-Mathlib decl '{}' not in #print axioms",
                        slug, sid, d
                    ));
                }
            }
            for item in s
                .get("mathlib_lean")
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[])
            {
                let d = req_str(item, "decl");
                seen_math.insert(d.to_string());
                if !math_scan.decls.contains_key(d) {
                    errors.push(format!("{}/{}: missing Mathlib decl '{}'", slug, sid, d));
                }
                if !math_scan.printed.contains(d) {
                    errors.push(format!(
                        "{}/{}: Mathlib decl '{}' not in #print axioms",
                        slug, sid, d
                    ));
                }
            }
        }

        let unmapped_core: Vec<&String> = core_scan
            .decls
            .iter()
            .filter(|(_, m)| !m.is_private)
            .map(|(k, _)| k)
            .filter(|k| !seen_core.contains(*k))
            .collect();
        if !unmapped_core.is_empty() {
            errors.push(format!(
                "{}: unmapped zero-Mathlib theorems {:?}",
                slug,
                &unmapped_core[..unmapped_core.len().min(4)]
            ));
        }

        if !math_mod.is_empty() {
            let prefix = format!("{}.", math_mod);
            let unmapped_math: Vec<&String> = math_scan
                .decls
                .iter()
                .filter(|(k, m)| !m.is_private && k.starts_with(&prefix))
                .map(|(k, _)| k)
                .filter(|k| !seen_math.contains(*k))
                .collect();
            if !unmapped_math.is_empty() {
                errors.push(format!(
                    "{}: unmapped Mathlib theorems in {}: {:?}",
                    slug,
                    math_mod,
                    &unmapped_math[..unmapped_math.len().min(4)]
                ));
            }
        }

        total_core += seen_core.len();
        total_mathlib += seen_math.len();
    }

    if !errors.is_empty() {
        return (false, errors.into_iter().take(5).collect::<Vec<_>>().join("; "));
    }
    (
        true,
        format!(
            "{} zero-Mathlib + {} Mathlib4 theorems verified (100% mapped, 100% #print axioms, 0 forbidden tokens)",
            total_core, total_mathlib
        ),
    )
}

pub fn gate_f3_antifacade_tiers(root: &Path, ledger: &JsonVal) -> (bool, String) {
    let mut errors = Vec::new();
    let valid_tiers: BTreeSet<String> = ledger
        .get("tiers")
        .and_then(|v| v.as_obj().ok())
        .map(|entries| entries.iter().map(|(k, _)| k.clone()).collect())
        .unwrap_or_default();

    let mut sym_checked = 0usize;
    let mut f1_count = 0usize;

    for paper in ledger
        .get("papers")
        .and_then(|v| v.as_arr().ok())
        .unwrap_or(&[])
    {
        let slug = req_str(paper, "slug");
        let core_scan = match parse_lean_project(root, &root.join(req_str(paper, "zero_mathlib_lean_project"))) {
            Ok(s) => s,
            Err(e) => {
                errors.push(e);
                continue;
            }
        };
        let math_scan = match parse_lean_project(root, &root.join(req_str(paper, "mathlib_lean_project"))) {
            Ok(s) => s,
            Err(e) => {
                errors.push(e);
                continue;
            }
        };

        for s in paper
            .get("statements")
            .and_then(|v| v.as_arr().ok())
            .unwrap_or(&[])
        {
            let sid = req_str(s, "id");
            let tier = req_str(s, "tier");
            if !valid_tiers.contains(tier) {
                errors.push(format!("{}/{}: invalid tier '{}'", slug, sid, tier));
            }
            if req_str(s, "proved_in_lean").trim().is_empty() {
                errors.push(format!("{}/{}: empty proved_in_lean summary", slug, sid));
            }
            if req_str(s, "bridge_boundary").trim().is_empty() {
                errors.push(format!("{}/{}: empty bridge_boundary disclosure", slug, sid));
            }

            let mut has_sym_core = false;
            for item in s
                .get("zero_mathlib_lean")
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[])
            {
                if item.get("symbolic").and_then(|b| b.as_bool().ok()).unwrap_or(false) {
                    sym_checked += 1;
                    has_sym_core = true;
                    let decl = req_str(item, "decl");
                    let ok_sym = core_scan
                        .decls
                        .get(decl)
                        .map(|m| m.has_binders && !m.is_bare_decide)
                        .unwrap_or(false);
                    if !ok_sym {
                        errors.push(format!(
                            "NEG-W29 trap: {}/{} marks ground/decide decl '{}' as symbolic",
                            slug, sid, decl
                        ));
                    }
                }
            }

            let mut has_sym_math = false;
            for item in s
                .get("mathlib_lean")
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[])
            {
                if item.get("symbolic").and_then(|b| b.as_bool().ok()).unwrap_or(false) {
                    sym_checked += 1;
                    has_sym_math = true;
                    let decl = req_str(item, "decl");
                    let ok_sym = math_scan
                        .decls
                        .get(decl)
                        .map(|m| m.has_binders && !m.is_bare_decide)
                        .unwrap_or(false);
                    if !ok_sym {
                        errors.push(format!(
                            "NEG-W29 trap: {}/{} marks ground/decide Mathlib decl '{}' as symbolic",
                            slug, sid, decl
                        ));
                    }
                }
            }

            if tier == "F1_symbolic_mathlib" {
                f1_count += 1;
                if !has_sym_math {
                    errors.push(format!(
                        "NEG-W29 trap: {}/{} claims F1_symbolic_mathlib without symbolic Mathlib proof",
                        slug, sid
                    ));
                }
            } else if tier == "F1_symbolic_core" {
                f1_count += 1;
                if !has_sym_core {
                    errors.push(format!(
                        "NEG-W29 trap: {}/{} claims F1_symbolic_core without symbolic core proof",
                        slug, sid
                    ));
                }
            }
        }
    }

    if !errors.is_empty() {
        return (false, errors.into_iter().take(5).collect::<Vec<_>>().join("; "));
    }
    (
        true,
        format!(
            "{} symbolic Lean theorems & {} Tier-F1 claims verified against NEG-W29 anti-facade guard",
            sym_checked, f1_count
        ),
    )
}

pub fn validate_kernel_axioms(
    decl: &str,
    actual: &BTreeSet<String>,
    allowed: &BTreeSet<String>,
) -> Option<String> {
    let bad: Vec<&String> = actual
        .iter()
        .filter(|a| FORBIDDEN_AXIOMS.contains(&a.as_str()))
        .collect();
    if !bad.is_empty() {
        return Some(format!("{}: forbidden kernel axiom(s) {:?}", decl, bad));
    }
    let non_std: Vec<&String> = actual
        .iter()
        .filter(|a| !STANDARD_AXIOMS.contains(&a.as_str()))
        .collect();
    if !non_std.is_empty() {
        return Some(format!("{}: non-standard axiom(s) {:?}", decl, non_std));
    }
    let extra: Vec<&String> = actual.iter().filter(|a| !allowed.contains(*a)).collect();
    if !extra.is_empty() {
        return Some(format!(
            "{}: axioms {:?} exceed allowed {:?}",
            decl, extra, allowed
        ));
    }
    None
}

pub fn gate_f6_splitmix64_digest(ledger: &JsonVal) -> (bool, String, String, String) {
    let mut records: Vec<String> = Vec::new();
    for paper in ledger
        .get("papers")
        .and_then(|v| v.as_arr().ok())
        .unwrap_or(&[])
    {
        let slug = req_str(paper, "slug");
        for s in paper
            .get("statements")
            .and_then(|v| v.as_arr().ok())
            .unwrap_or(&[])
        {
            let core_names: Vec<&str> = s
                .get("zero_mathlib_lean")
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[])
                .iter()
                .map(|x| req_str(x, "decl"))
                .collect();
            let math_names: Vec<&str> = s
                .get("mathlib_lean")
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[])
                .iter()
                .map(|x| req_str(x, "decl"))
                .collect();
            let deps: Vec<&str> = s
                .get("depends_on")
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[])
                .iter()
                .filter_map(|x| x.as_str().ok())
                .collect();
            let c_ids: Vec<&str> = s
                .get("correspondence")
                .and_then(|c| c.get("correspondence_ids"))
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[])
                .iter()
                .filter_map(|x| x.as_str().ok())
                .collect();
            let k_ids: Vec<&str> = s
                .get("correspondence")
                .and_then(|c| c.get("kernel_ids"))
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[])
                .iter()
                .filter_map(|x| x.as_str().ok())
                .collect();
            records.push(format!(
                "{}|{}|{}|{}|{}|{}|{}|{}|{}",
                slug,
                req_str(s, "id"),
                req_str(s, "tex_label"),
                req_str(s, "tier"),
                core_names.join(","),
                math_names.join(","),
                deps.join(","),
                c_ids.join(","),
                k_ids.join(",")
            ));
        }
    }

    let mut xor_fwd: u64 = 0;
    let mut xor_rev: u64 = 0;
    let mut fnv_acc: u64 = FNV_OFFSET;

    for (idx, rec) in records.iter().enumerate() {
        let h = fnv1a64(rec.as_bytes());
        let seed_in = SEED_FORMAL ^ h ^ ((idx as u64).wrapping_mul(GOLDEN_GAMMA));
        let (_, tag) = splitmix64_step(seed_in);
        xor_fwd ^= tag;
        let mut buf = [0u8; 16];
        buf[..8].copy_from_slice(&fnv_acc.to_le_bytes());
        buf[8..].copy_from_slice(&tag.to_le_bytes());
        fnv_acc = fnv1a64(&buf);
    }

    for idx in (0..records.len()).rev() {
        let h = fnv1a64(records[idx].as_bytes());
        let seed_in = SEED_FORMAL ^ h ^ ((idx as u64).wrapping_mul(GOLDEN_GAMMA));
        let (_, tag) = splitmix64_step(seed_in);
        xor_rev ^= tag;
    }

    if xor_fwd != xor_rev || records.is_empty() {
        return (
            false,
            "Order-invariant SplitMix64 digest mismatch".into(),
            String::new(),
            String::new(),
        );
    }
    let xhex = format!("0x{:016x}", xor_fwd);
    let fhex = format!("0x{:016x}", fnv_acc);
    (
        true,
        format!(
            "order_inv=True ({} statements, xor={}, fnv={})",
            records.len(),
            xhex,
            fhex
        ),
        xhex,
        fhex,
    )
}

fn title_case_word(s: &str) -> String {
    let mut chars = s.chars();
    match chars.next() {
        None => String::new(),
        Some(first) => {
            let mut out = first.to_uppercase().to_string();
            out.push_str(&chars.as_str().to_lowercase());
            out
        }
    }
}

/// Deterministically render `FORMALIZATION_LEDGER.md` byte-for-byte identically
/// to `tests/formalization_audit.py::render_markdown`.
pub fn render_markdown(ledger: &JsonVal) -> String {
    let (_, _, xhex, fhex) = gate_f6_splitmix64_digest(ledger);
    let schema = req_str(ledger, "schema_version");
    let toolchain = req_str(ledger, "lean_toolchain");
    let math_rev = req_str(ledger, "mathlib_rev");
    let math_commit = req_str(ledger, "mathlib_commit");
    let math_commit_12: String = math_commit.chars().take(12).collect();
    let license = req_str(ledger, "license");

    let mut lines: Vec<String> = vec![
        "# Morpheus End-to-End Formalization Ledger (`FORMALIZATION_LEDGER.md`)".into(),
        "".into(),
        "<!-- DETERMINISTICALLY GENERATED FROM data/formalization/statement_ledger.json BY tests/formalization_audit.py --emit-md. DO NOT HAND-EDIT. -->".into(),
        "".into(),
        "Machine-verified statement-to-proof traceability ledger linking canonical AMS `LaTeX` theorem statements directly to Morpheus's **zero-Mathlib Lean 4.36.0** kernel oracles, **Mathlib4 (`v4.36.0`)** companion formalizations (`formalization/`, `papers/*/formalization/`), multi-plane compute gates (C++20 `FENV`, Pure Rust, Pure Python), and explicit trust-boundary disclosures (`NEG-W29` anti-facade discipline).".into(),
        "".into(),
        format!("- **Schema:** `v{}` · **Toolchain:** `{}` · **Mathlib4:** `{}` (`{}`)", schema, toolchain, math_rev, math_commit_12),
        format!("- **Keyed `SplitMix64` Ledger Seal:** `xor={}` · `fnv={}` · **License:** `{}`", xhex, fhex, license),
        "".into(),
        "## Formalization Tier Definitions (`NEG-W29` Anti-Facade Standard)".into(),
        "".into(),
        "| Tier | Meaning |".into(),
        "| :--- | :--- |".into(),
    ];

    if let Some(tiers) = ledger.get("tiers").and_then(|v| v.as_obj().ok()) {
        for (tid, desc_v) in tiers {
            let desc = desc_v.as_str().unwrap_or("");
            lines.push(format!("| `{}` | {} |", tid, desc));
        }
    }

    lines.push("".into());
    lines.push("## Registered Papers Summary".into());
    lines.push("".into());
    lines.push("| Paper | Series | TeX Statements | Tier `F1` | Tier `F2` | Zero-Mathlib Lean | Mathlib4 (`v4.36.0`) |".into());
    lines.push("| :---: | :---: | :---: | :---: | :---: | :---: | :---: |".into());

    let papers = ledger
        .get("papers")
        .and_then(|v| v.as_arr().ok())
        .unwrap_or(&[]);

    for paper in papers {
        let stmts = paper
            .get("statements")
            .and_then(|v| v.as_arr().ok())
            .unwrap_or(&[]);
        let f1 = stmts
            .iter()
            .filter(|s| req_str(s, "tier").starts_with("F1_"))
            .count();
        let f2 = stmts
            .iter()
            .filter(|s| req_str(s, "tier").starts_with("F2_"))
            .count();
        let mut c_set = BTreeSet::new();
        let mut m_set = BTreeSet::new();
        for s in stmts {
            for x in s
                .get("zero_mathlib_lean")
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[])
            {
                c_set.insert(req_str(x, "decl"));
            }
            for x in s
                .get("mathlib_lean")
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[])
            {
                m_set.insert(req_str(x, "decl"));
            }
        }
        let pnum = paper
            .get("paper_number")
            .and_then(|v| v.as_i64().ok())
            .map(|n| n.to_string())
            .unwrap_or_else(|| req_str(paper, "paper_number").to_string());
        lines.push(format!(
            "| **#{}** | `{}` | `{}/{}` (`100%`) | `{}` | `{}` | `{}` theorems | `{}` theorems |",
            pnum,
            req_str(paper, "series_id"),
            stmts.len(),
            stmts.len(),
            f1,
            f2,
            c_set.len(),
            m_set.len()
        ));
    }

    for paper in papers {
        let pnum = paper
            .get("paper_number")
            .and_then(|v| v.as_i64().ok())
            .map(|n| n.to_string())
            .unwrap_or_else(|| req_str(paper, "paper_number").to_string());
        let tex_path = req_str(paper, "tex_path");
        let core_proj = req_str(paper, "zero_mathlib_lean_project");
        let math_proj = req_str(paper, "mathlib_lean_project");
        let math_mod = req_str(paper, "mathlib_module");
        let cal_json = req_str(paper, "calibration_json");

        lines.push("".into());
        lines.push(format!(
            "## Paper #{} (`{}`): *{}*",
            pnum,
            req_str(paper, "series_id"),
            req_str(paper, "title")
        ));
        lines.push("".into());
        lines.push(format!("- **Canonical TeX:** [`{}`]({})", tex_path, tex_path));
        lines.push(format!(
            "- **Zero-Mathlib Lean 4.36.0:** [`{}/`]({}/)",
            core_proj, core_proj
        ));
        lines.push(format!(
            "- **Mathlib4 (`v4.36.0`) Companion:** [`{}/`]({}/) (`{}`)",
            math_proj, math_proj, math_mod
        ));
        lines.push(format!(
            "- **Calibration JSON:** [`{}`]({})",
            cal_json, cal_json
        ));
        lines.push("".into());
        lines.push("### Statement-to-Proof Traceability Matrix".into());
        lines.push("".into());
        lines.push("| ID | Statement (`LaTeX` Label) | Tier | Zero-Mathlib Lean | Mathlib4 (`v4.36.0`) | Compute Planes | Depends On |".into());
        lines.push("| :---: | :--- | :---: | :---: | :---: | :--- | :--- |".into());

        let stmts = paper
            .get("statements")
            .and_then(|v| v.as_arr().ok())
            .unwrap_or(&[]);

        for s in stmts {
            let core_arr = s
                .get("zero_mathlib_lean")
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[]);
            let math_arr = s
                .get("mathlib_lean")
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[]);
            let c_n = core_arr.len();
            let c_sym = core_arr
                .iter()
                .filter(|x| x.get("symbolic").and_then(|b| b.as_bool().ok()).unwrap_or(false))
                .count();
            let m_n = math_arr.len();
            let m_sym = math_arr
                .iter()
                .filter(|x| x.get("symbolic").and_then(|b| b.as_bool().ok()).unwrap_or(false))
                .count();

            let cp = s.get("compute_planes");
            let py_gates: Vec<&str> = cp
                .and_then(|c| c.get("python_gates"))
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[])
                .iter()
                .filter_map(|g| g.as_str().ok())
                .map(|g| g.split('_').next().unwrap_or(g))
                .collect();
            let rust_suites: Vec<&str> = cp
                .and_then(|c| c.get("rust_suites"))
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[])
                .iter()
                .filter_map(|g| g.as_str().ok())
                .collect();
            let cpp_gates: Vec<&str> = cp
                .and_then(|c| c.get("cpp_gates"))
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[])
                .iter()
                .filter_map(|g| g.as_str().ok())
                .collect();

            let mut plane_parts = vec![
                format!("Py `{}`", py_gates.join(",")),
                format!("Rust `{}`", rust_suites.join(",")),
            ];
            if !cpp_gates.is_empty() {
                plane_parts.push(format!("C++ `{}`", cpp_gates.join(",")));
            }
            let planes_str = plane_parts.join(" · ");

            let mut all_deps: Vec<String> = Vec::new();
            for d in s
                .get("depends_on")
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[])
            {
                if let Ok(ds) = d.as_str() {
                    all_deps.push(format!("`{}`", ds));
                }
            }
            for d in s
                .get("external_upstream")
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[])
            {
                if let Ok(ds) = d.as_str() {
                    all_deps.push(format!("`{}`", ds));
                }
            }
            let deps_str = if all_deps.is_empty() {
                "*(root)*".to_string()
            } else {
                all_deps.join(", ")
            };
            let safe_title = req_str(s, "title").replace('|', "\\|");
            lines.push(format!(
                "| `{}` | **{} {}** (`\\label{{{}}}`): {} | `{}` | `{}` (`{}` sym) | `{}` (`{}` sym) | {} | {} |",
                req_str(s, "id"),
                title_case_word(req_str(s, "env")),
                req_str(s, "number"),
                req_str(s, "tex_label"),
                safe_title,
                req_str(s, "tier"),
                c_n,
                c_sym,
                m_n,
                m_sym,
                planes_str,
                deps_str
            ));
        }

        lines.push("".into());
        lines.push("### Trust-Boundary & Bridge Accounting (`NEG-W29` Disclosure)".into());
        lines.push("".into());

        for s in stmts {
            lines.push(format!(
                "- **`{}` ({} {}, `\\label{{{}}}` — `{}`):**",
                req_str(s, "id"),
                title_case_word(req_str(s, "env")),
                req_str(s, "number"),
                req_str(s, "tex_label"),
                req_str(s, "tier")
            ));
            lines.push(format!(
                "  - **Proved in Lean 4 / Mathlib4:** {}",
                req_str(s, "proved_in_lean")
            ));
            lines.push(format!(
                "  - **Explicit Bridge Boundary:** {}",
                req_str(s, "bridge_boundary")
            ));
            let c_list: Vec<String> = s
                .get("zero_mathlib_lean")
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[])
                .iter()
                .map(|x| {
                    let d = req_str(x, "decl");
                    format!("`{}`", d.rsplit('.').next().unwrap_or(d))
                })
                .collect();
            let m_list: Vec<String> = s
                .get("mathlib_lean")
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[])
                .iter()
                .map(|x| {
                    let d = req_str(x, "decl");
                    format!("`{}`", d.rsplit('.').next().unwrap_or(d))
                })
                .collect();
    if let Some(c_obj) = s.get("correspondence") {
                let c_ids: Vec<&str> = c_obj
                    .get("correspondence_ids")
                    .and_then(|v| v.as_arr().ok())
                    .unwrap_or(&[])
                    .iter()
                    .filter_map(|x| x.as_str().ok())
                    .collect();
                let k_ids: Vec<&str> = c_obj
                    .get("kernel_ids")
                    .and_then(|v| v.as_arr().ok())
                    .unwrap_or(&[])
                    .iter()
                    .filter_map(|x| x.as_str().ok())
                    .collect();
                let c_tag = c_ids
                    .iter()
                    .map(|x| format!("`{}`", x))
                    .collect::<Vec<_>>()
                    .join(", ");
                let k_tag = k_ids
                    .iter()
                    .map(|x| format!("`{}`", x))
                    .collect::<Vec<_>>()
                    .join(", ");
                lines.push(format!(
                    "  - **Correspondence Contract:** {} ({}) — *Older:* {} | *Regime:* {} | *Error Bound:* `{}`",
                    c_tag,
                    k_tag,
                    req_str(c_obj, "older_theory"),
                    req_str(c_obj, "dimensionless_regime"),
                    req_str(c_obj, "error_bound")
                ));
            }
            lines.push(format!("  - **Zero-Mathlib Decls:** {}", c_list.join(", ")));
            lines.push(format!("  - **Mathlib4 Decls:** {}", m_list.join(", ")));
        }
    }

    lines.push("".into());
    lines.join("\n")
}

pub fn gate_f7_correspondence_contract(root: &Path, ledger: &JsonVal) -> (bool, String) {
    let corr_path = root.join("data/correspondence/correspondence_ledger.json");
    let raw = match fs::read_to_string(&corr_path) {
        Ok(s) => s,
        Err(e) => return (false, format!("missing correspondence_ledger.json: {}", e)),
    };
    let corr_doc = match parse_json(&raw) {
        Ok(v) => v,
        Err(e) => return (false, format!("invalid correspondence_ledger.json: {}", e)),
    };
    let valid_c: BTreeSet<String> = corr_doc
        .get("calibrations_coverage")
        .and_then(|v| v.as_arr().ok())
        .unwrap_or(&[])
        .iter()
        .filter_map(|x| x.get("id").and_then(|v| v.as_str().ok()).map(String::from))
        .collect();
    let valid_k: BTreeSet<String> = corr_doc
        .get("kernels")
        .and_then(|v| v.as_arr().ok())
        .unwrap_or(&[])
        .iter()
        .filter_map(|x| x.get("id").and_then(|v| v.as_str().ok()).map(String::from))
        .collect();

    let mut errors: Vec<String> = Vec::new();
    let mut total_stmts = 0usize;
    let mut non_exact_cnt = 0usize;
    let mut all_kernels_used: BTreeSet<String> = BTreeSet::new();

    for paper in ledger
        .get("papers")
        .and_then(|v| v.as_arr().ok())
        .unwrap_or(&[])
    {
        let slug = req_str(paper, "slug");
        let mut paper_kernels: BTreeSet<String> = BTreeSet::new();
        for s in paper
            .get("statements")
            .and_then(|v| v.as_arr().ok())
            .unwrap_or(&[])
        {
            total_stmts += 1;
            let sid = req_str(s, "id");
            let Some(cobj) = s.get("correspondence") else {
                errors.push(format!("{}/{}: missing correspondence contract", slug, sid));
                continue;
            };
            if cobj.as_obj().is_err() {
                errors.push(format!("{}/{}: correspondence must be an object", slug, sid));
                continue;
            }
            for fld in ["older_theory", "dimensionless_regime", "error_bound"] {
                if req_str(cobj, fld).trim().is_empty() {
                    errors.push(format!("{}/{}: empty correspondence.{}", slug, sid, fld));
                }
            }
            let err_bnd = req_str(cobj, "error_bound");
            if !err_bnd.bytes().any(|b| b.is_ascii_digit()) {
                errors.push(format!(
                    "{}/{}: unquantified error_bound (no numeric bound): '{}'",
                    slug, sid, err_bnd
                ));
            }
            let exact_limit = match cobj.get("exact_limit").and_then(|v| v.as_bool().ok()) {
                Some(b) => b,
                None => {
                    errors.push(format!("{}/{}: missing boolean exact_limit", slug, sid));
                    true
                }
            };
            let cids = cobj
                .get("correspondence_ids")
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[]);
            if cids.is_empty() {
                errors.push(format!("{}/{}: empty correspondence_ids", slug, sid));
            }
            for cv in cids {
                let cid = cv.as_str().unwrap_or("");
                if !valid_c.contains(cid) {
                    errors.push(format!("{}/{}: unknown correspondence_id '{}'", slug, sid, cid));
                }
            }
            let kids = cobj
                .get("kernel_ids")
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[]);
            for kv in kids {
                let kid = kv.as_str().unwrap_or("");
                if !valid_k.contains(kid) {
                    errors.push(format!("{}/{}: unknown kernel_id '{}'", slug, sid, kid));
                } else {
                    paper_kernels.insert(kid.to_string());
                    all_kernels_used.insert(kid.to_string());
                }
            }
            if !exact_limit {
                non_exact_cnt += 1;
                if kids.is_empty() {
                    errors.push(format!(
                        "{}/{}: non-exact asymptotic statement must bind >= 1 executable kernel K1..K8",
                        slug, sid
                    ));
                }
                let has_rate = err_bnd.contains("<=")
                    || err_bnd.contains('<')
                    || err_bnd.contains("O(")
                    || err_bnd.contains("eps")
                    || err_bnd.contains('/')
                    || err_bnd.contains('^');
                if !has_rate {
                    errors.push(format!(
                        "{}/{}: non-exact error_bound lacks quantitative rate/inequality",
                        slug, sid
                    ));
                }
            }
        }
        if paper_kernels.is_empty() {
            errors.push(format!("{}: paper must link >= 1 executable correspondence kernel", slug));
        }
    }

    if !errors.is_empty() {
        return (false, errors.into_iter().take(5).collect::<Vec<_>>().join("; "));
    }
    (
        true,
        format!(
            "{}/{} statements carry verified Correspondence contracts ({} asymptotic + {} exact, {} executable kernels linked)",
            total_stmts,
            total_stmts,
            non_exact_cnt,
            total_stmts - non_exact_cnt,
            all_kernels_used.len()
        ),
    )
}

pub fn gate_f4_dag_and_md_parity(
    root: &Path,
    ledger: &JsonVal,
    check_md_file: bool,
) -> (bool, String) {
    let mut errors = Vec::new();
    let mut all_ids = BTreeSet::new();
    let mut adj: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut indeg: BTreeMap<String, usize> = BTreeMap::new();
    let mut upstream_cache: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut ext_edges = 0usize;

    let papers = ledger
        .get("papers")
        .and_then(|v| v.as_arr().ok())
        .unwrap_or(&[]);

    for paper in papers {
        for s in paper
            .get("statements")
            .and_then(|v| v.as_arr().ok())
            .unwrap_or(&[])
        {
            let sid = req_str(s, "id").to_string();
            if !all_ids.insert(sid.clone()) {
                errors.push(format!("Duplicate statement ID: {}", sid));
            }
            adj.entry(sid.clone()).or_default();
            indeg.entry(sid).or_insert(0);
        }
    }

    let mut internal_edges = 0usize;
    for paper in papers {
        for s in paper
            .get("statements")
            .and_then(|v| v.as_arr().ok())
            .unwrap_or(&[])
        {
            let sid = req_str(s, "id").to_string();
            for dep_v in s
                .get("depends_on")
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[])
            {
                let dep = dep_v.as_str().unwrap_or("");
                internal_edges += 1;
                if !all_ids.contains(dep) {
                    errors.push(format!("{}: dangling depends_on '{}'", sid, dep));
                } else {
                    adj.entry(dep.to_string()).or_default().push(sid.clone());
                    *indeg.entry(sid.clone()).or_insert(0) += 1;
                }
            }
            for ext_v in s
                .get("external_upstream")
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[])
            {
                let ext = ext_v.as_str().unwrap_or("");
                ext_edges += 1;
                let Some((up_key, up_lbl)) = ext.split_once(':') else {
                    errors.push(format!("{}: malformed external_upstream '{}'", sid, ext));
                    continue;
                };
                let Some(tex_rel) = lookup_upstream_tex(up_key) else {
                    errors.push(format!("{}: unknown external upstream paper '{}'", sid, up_key));
                    continue;
                };
                if !upstream_cache.contains_key(up_key) {
                    match fs::read_to_string(root.join(tex_rel)) {
                        Ok(src) => {
                            upstream_cache.insert(up_key.to_string(), extract_all_tex_labels(&src));
                        }
                        Err(e) => {
                            errors.push(format!("{}: failed reading {}: {}", sid, tex_rel, e));
                            continue;
                        }
                    }
                }
                if let Some(lbls) = upstream_cache.get(up_key) {
                    if !lbls.contains(up_lbl) {
                        errors.push(format!(
                            "{}: upstream label '{}' not found in {}",
                            sid, up_lbl, tex_rel
                        ));
                    }
                }
            }
        }
    }

    // Kahn's topological sort for strict acyclicity
    let mut q: VecDeque<String> = indeg
        .iter()
        .filter(|(_, d)| **d == 0)
        .map(|(k, _)| k.clone())
        .collect();
    let mut visited = 0usize;
    while let Some(u) = q.pop_front() {
        visited += 1;
        if let Some(nbrs) = adj.get(&u) {
            for v in nbrs {
                if let Some(d) = indeg.get_mut(v) {
                    *d -= 1;
                    if *d == 0 {
                        q.push_back(v.clone());
                    }
                }
            }
        }
    }
    if visited != all_ids.len() {
        errors.push(format!(
            "Dependency DAG cycle detected (visited {}/{} nodes)",
            visited,
            all_ids.len()
        ));
    }

    if check_md_file {
        let rendered = render_markdown(ledger);
        let md_path = root.join("FORMALIZATION_LEDGER.md");
        if !md_path.is_file() {
            errors.push("Missing FORMALIZATION_LEDGER.md (run --emit-md)".into());
        } else {
            match fs::read_to_string(&md_path) {
                Ok(on_disk) => {
                    if on_disk != rendered {
                        errors.push(
                            "FORMALIZATION_LEDGER.md drift vs. data/formalization/statement_ledger.json"
                                .into(),
                        );
                    }
                }
                Err(e) => errors.push(format!("read FORMALIZATION_LEDGER.md failed: {}", e)),
            }
        }
    }

    if !errors.is_empty() {
        return (false, errors.into_iter().take(5).collect::<Vec<_>>().join("; "));
    }
    (
        true,
        format!(
            "DAG acyclic ({} nodes, {} internal + {} live upstream .tex edges), FORMALIZATION_LEDGER.md byte-exact",
            all_ids.len(),
            internal_edges,
            ext_edges
        ),
    )
}

pub fn gate_f5_negative_traps(root: &Path, ledger: &JsonVal) -> (bool, String) {
    let mut caught = 0usize;

    // Trap 1: Drop a TeX statement -> F1 must fail
    let mut t1 = ledger.clone();
    if let Some(stmts) = t1
        .get_mut("papers")
        .and_then(|p| p.as_arr_mut().ok())
        .and_then(|a| a.get_mut(0))
        .and_then(|p| p.get_mut("statements"))
        .and_then(|s| s.as_arr_mut().ok())
    {
        stmts.pop();
    }
    if !gate_f1_tex_coverage(root, &t1).0 {
        caught += 1;
    }

    // Trap 2: Phantom Lean declaration -> F2 must fail
    let mut t2 = ledger.clone();
    if let Some(item) = t2
        .get_mut("papers")
        .and_then(|p| p.as_arr_mut().ok())
        .and_then(|a| a.get_mut(0))
        .and_then(|p| p.get_mut("statements"))
        .and_then(|s| s.as_arr_mut().ok())
        .and_then(|a| a.get_mut(0))
        .and_then(|s| s.get_mut("mathlib_lean"))
        .and_then(|m| m.as_arr_mut().ok())
        .and_then(|a| a.get_mut(0))
    {
        let _ = item.set(
            "decl",
            JsonVal::Str("MorpheusMathlib.Paper15PC8.phantom_theorem".into()),
        );
    }
    if !gate_f2_lean_symbols(root, &t2).0 {
        caught += 1;
    }

    // Trap 3: NEG-W29 facade escalation (ground decide theorem marked symbolic + F1) -> F3 must fail
    let mut t3 = ledger.clone();
    if let Some(stmt) = t3
        .get_mut("papers")
        .and_then(|p| p.as_arr_mut().ok())
        .and_then(|a| a.get_mut(0))
        .and_then(|p| p.get_mut("statements"))
        .and_then(|s| s.as_arr_mut().ok())
        .and_then(|a| a.get_mut(5))
    {
        let _ = stmt.set("tier", JsonVal::Str("F1_symbolic_core".into()));
        if let Some(item) = stmt
            .get_mut("zero_mathlib_lean")
            .and_then(|z| z.as_arr_mut().ok())
            .and_then(|a| a.get_mut(0))
        {
            let _ = item.set("symbolic", JsonVal::Bool(true));
        }
    }
    if !gate_f3_antifacade_tiers(root, &t3).0 {
        caught += 1;
    }

    // Trap 4: Circular dependency cycle -> F4 must fail
    let mut t4 = ledger.clone();
    if let Some(deps) = t4
        .get_mut("papers")
        .and_then(|p| p.as_arr_mut().ok())
        .and_then(|a| a.get_mut(0))
        .and_then(|p| p.get_mut("statements"))
        .and_then(|s| s.as_arr_mut().ok())
        .and_then(|a| a.get_mut(0))
        .and_then(|s| s.get_mut("depends_on"))
        .and_then(|d| d.as_arr_mut().ok())
    {
        deps.push(JsonVal::Str("PC8-S08".into()));
    }
    if !gate_f4_dag_and_md_parity(root, &t4, false).0 {
        caught += 1;
    }

    // Trap 5: Forbidden kernel axioms (sorryAx & Lean.ofReduceBool)
    let std_set: BTreeSet<String> = STANDARD_AXIOMS.iter().map(|s| s.to_string()).collect();
    let bad_a: BTreeSet<String> = ["propext", "sorryAx"].iter().map(|s| s.to_string()).collect();
    let bad_b: BTreeSet<String> = ["propext", "Lean.ofReduceBool"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let bad_c: BTreeSet<String> = ["propext", "Lean.ofReduceNat"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    if validate_kernel_axioms("fake_decl", &bad_a, &std_set).is_some()
        && validate_kernel_axioms("fake_decl", &bad_b, &std_set).is_some()
        && validate_kernel_axioms("fake_decl", &bad_c, &std_set).is_some()
    {
        caught += 1;
    }

    // Trap 6: Unquantified / unlinked correspondence contract -> F7 must fail
    let mut t6 = ledger.clone();
    if let Some(cobj) = t6
        .get_mut("papers")
        .and_then(|p| p.as_arr_mut().ok())
        .and_then(|a| a.get_mut(0))
        .and_then(|p| p.get_mut("statements"))
        .and_then(|s| s.as_arr_mut().ok())
        .and_then(|a| a.get_mut(2))
        .and_then(|s| s.get_mut("correspondence"))
    {
        let _ = cobj.set("error_bound", JsonVal::Str("approximately small".into()));
        let _ = cobj.set("kernel_ids", JsonVal::Arr(Vec::new()));
    }
    if !gate_f7_correspondence_contract(root, &t6).0 {
        caught += 1;
    }

    if caught != 6 {
        return (
            false,
            format!("Only {}/6 adversarial formalization traps caught", caught),
        );
    }
    (
        true,
        "6/6 adversarial traps caught (orphan TeX, phantom Lean, NEG-W29 facade, DAG cycle, sorryAx/ofReduceBool/Nat, correspondence)".into(),
    )
}

pub fn build_elan_path() -> String {
    let cur = env::var("PATH").unwrap_or_default();
    if let Ok(home) = env::var("HOME") {
        let elan = format!("{}/.elan/bin", home);
        if !cur.split(':').any(|p| p == elan) {
            return if cur.is_empty() {
                elan
            } else {
                format!("{}:{}", elan, cur)
            };
        }
    }
    cur
}

const KNOWN_MATHLIB_PACKAGES: [&str; 12] = [
    "formalization",
    "papers/cycle_domination_nikoghosyan/formalization",
    "papers/discrete_time_flatness/formalization",
    "papers/horizon_dynamics_meta_analysis/formalization",
    "papers/horizon_synthesis/piece1_propulsion_hardware/formalization",
    "papers/horizon_synthesis/piece2_smallbody_crtbp/formalization",
    "papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/formalization",
    "papers/navier_stokes_structure/formalization",
    "papers/ramanujan_music_in_numbers/formalization",
    "papers/spectral_graph_interlacing_tauceti/formalization",
    "papers/triadic_wreath_nauru/formalization",
    "papers/yang_mills_correspondence/formalization",
];

fn normalize_pkg_rel(package: &str) -> String {
    package
        .trim()
        .replace('\\', "/")
        .trim_end_matches('/')
        .to_string()
}

/// Live `.olean` kernel introspection directly via `lake -d <proj> env lean --stdin`
/// executing Lean 4's `Lean.collectAxioms`.
pub fn run_live_lean_kernel_audit(root: &Path, ledger: &JsonVal) -> (bool, String) {
    run_live_lean_kernel_audit_scoped(root, ledger, None, false)
}

/// Scoped live `.olean` kernel audit supporting `--package <relpath>` and `--core-only`.
pub fn run_live_lean_kernel_audit_scoped(
    root: &Path,
    ledger: &JsonVal,
    package: Option<&str>,
    core_only: bool,
) -> (bool, String) {
    if package.is_some() && core_only {
        return (
            false,
            "Cannot combine --package with --core-only in live Lean kernel audit".to_string(),
        );
    }
    let norm_pkg = package.map(normalize_pkg_rel);
    if let Some(ref pkg) = norm_pkg {
        if !KNOWN_MATHLIB_PACKAGES.contains(&pkg.as_str()) {
            return (
                false,
                format!(
                    "Unknown Mathlib4 package '{}' for --live-lean --package (expected one of {:?})",
                    pkg, KNOWN_MATHLIB_PACKAGES
                ),
            );
        }
    }

    let mut errors = Vec::new();
    let mut audited_count = 0usize;
    let path_env = build_elan_path();

    let mut inspect_project =
        |proj_dir: &Path, imports: &[String], targets: &[(String, BTreeSet<String>)]| {
            let imp_lines: Vec<String> = imports.iter().map(|m| format!("import {}", m)).collect();
            let decl_list: Vec<String> = targets.iter().map(|(d, _)| format!("`{}", d)).collect();
            let script = format!(
                "{}\nimport Lean\n\nopen Lean in\n#eval show CoreM Unit from do\n  let env ← getEnv\n  let decls : List Name := [{}]\n  for d in decls do\n    if !env.contains d then\n      IO.println s!\"MISSING\\t{{d}}\"\n    else\n      let axs ← collectAxioms d\n      let s := String.intercalate \",\" (axs.toList.map (·.toString))\n      IO.println s!\"OK\\t{{d}}\\t{{s}}\"\n",
                imp_lines.join("\n"),
                decl_list.join(", ")
            );

            let rel_proj = proj_dir
                .strip_prefix(root)
                .unwrap_or(proj_dir)
                .to_string_lossy()
                .replace('\\', "/");

            let mut child = match Command::new("lake")
                .args(["-d", &proj_dir.to_string_lossy(), "env", "lean", "--stdin"])
                .env("PATH", &path_env)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
            {
                Ok(c) => c,
                Err(e) => {
                    errors.push(format!("failed spawning lake in {}: {}", rel_proj, e));
                    return;
                }
            };

            if let Some(mut stdin) = child.stdin.take() {
                let _ = stdin.write_all(script.as_bytes());
            }
            let output = match child.wait_with_output() {
                Ok(o) => o,
                Err(e) => {
                    errors.push(format!("failed waiting on lake in {}: {}", rel_proj, e));
                    return;
                }
            };
            if !output.status.success() {
                let err_txt = String::from_utf8_lossy(&output.stderr);
                let out_txt = String::from_utf8_lossy(&output.stdout);
                let msg = if err_txt.trim().is_empty() {
                    out_txt.trim()
                } else {
                    err_txt.trim()
                };
                let snippet: String = msg.chars().take(300).collect();
                errors.push(format!(
                    "Live Lean kernel inspector failed in {}: {}",
                    rel_proj, snippet
                ));
                return;
            }

            let stdout = String::from_utf8_lossy(&output.stdout);
            let mut found: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
            for line in stdout.lines() {
                let parts: Vec<&str> = line.split('\t').collect();
                if parts.len() >= 2 && parts[0] == "MISSING" {
                    errors.push(format!(
                        "Live kernel missing decl '{}' in {}",
                        parts[1], rel_proj
                    ));
                } else if parts.len() >= 3 && parts[0] == "OK" {
                    let axs: BTreeSet<String> = parts[2]
                        .split(',')
                        .filter(|a| !a.is_empty())
                        .map(|a| a.to_string())
                        .collect();
                    found.insert(parts[1].to_string(), axs);
                }
            }
            for (decl, allowed) in targets {
                match found.get(decl) {
                    None => errors.push(format!(
                        "Live kernel omitted '{}' in {}",
                        decl, rel_proj
                    )),
                    Some(actual) => {
                        audited_count += 1;
                        if let Some(err) = validate_kernel_axioms(decl, actual, allowed) {
                            errors.push(err);
                        }
                    }
                }
            }
        };

    for paper in ledger
        .get("papers")
        .and_then(|v| v.as_arr().ok())
        .unwrap_or(&[])
    {
        let mut core_mods = BTreeSet::new();
        let mut core_targets = Vec::new();
        let mut seen_c = BTreeSet::new();
        let mut math_mods = BTreeSet::new();
        let mut math_targets = Vec::new();
        let mut seen_m = BTreeSet::new();

        for s in paper
            .get("statements")
            .and_then(|v| v.as_arr().ok())
            .unwrap_or(&[])
        {
            for item in s
                .get("zero_mathlib_lean")
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[])
            {
                let m = req_str(item, "module").to_string();
                let d = req_str(item, "decl").to_string();
                core_mods.insert(m);
                if seen_c.insert(d.clone()) {
                    let allowed: BTreeSet<String> = item
                        .get("allowed_axioms")
                        .and_then(|v| v.as_arr().ok())
                        .unwrap_or(&[])
                        .iter()
                        .filter_map(|x| x.as_str().ok().map(|s| s.to_string()))
                        .collect();
                    core_targets.push((d, allowed));
                }
            }
            for item in s
                .get("mathlib_lean")
                .and_then(|v| v.as_arr().ok())
                .unwrap_or(&[])
            {
                let m = req_str(item, "module").to_string();
                let d = req_str(item, "decl").to_string();
                math_mods.insert(m);
                if seen_m.insert(d.clone()) {
                    let allowed: BTreeSet<String> = item
                        .get("allowed_axioms")
                        .and_then(|v| v.as_arr().ok())
                        .unwrap_or(&[])
                        .iter()
                        .filter_map(|x| x.as_str().ok().map(|s| s.to_string()))
                        .collect();
                    math_targets.push((d, allowed));
                }
            }
        }
        if !core_targets.is_empty() && norm_pkg.is_none() {
            let mods: Vec<String> = core_mods.into_iter().collect();
            inspect_project(
                &root.join(req_str(paper, "zero_mathlib_lean_project")),
                &mods,
                &core_targets,
            );
        }
        let math_proj_rel = normalize_pkg_rel(req_str(paper, "mathlib_lean_project"));
        let match_math = !core_only
            && match norm_pkg.as_deref() {
                None => true,
                Some(p) => p == math_proj_rel,
            };
        if !math_targets.is_empty() && match_math {
            let mods: Vec<String> = math_mods.into_iter().collect();
            inspect_project(&root.join(&math_proj_rel), &mods, &math_targets);
        }
    }

    if norm_pkg.is_none() {
        let cf_allowed: BTreeSet<String> =
            CHOICE_FREE_AXIOMS.iter().map(|s| s.to_string()).collect();
        let mut cf_errs: Vec<String> = Vec::new();
        for &(proj_rel, root_mod) in PURE_LEAN_CHOICE_FREE_SUITES {
            let pdir = root.join(proj_rel);
            if !pdir.is_dir() {
                cf_errs.push(format!("Missing choice-free Pure Lean project: {}", proj_rel));
                continue;
            }
            match parse_lean_project(root, &pdir) {
                Err(e) => cf_errs.push(e),
                Ok(parsed) => {
                    if !parsed.forbidden_hits.is_empty() {
                        cf_errs.extend(parsed.forbidden_hits.into_iter().take(5));
                        continue;
                    }
                    if parsed.printed.is_empty() {
                        cf_errs.push(format!(
                            "{}: zero `#print axioms` targets discovered for choice-free live audit",
                            proj_rel
                        ));
                        continue;
                    }
                    if !pdir.join(".lake/build/lib").is_dir() {
                        let bres = Command::new("lake")
                            .arg("build")
                            .current_dir(&pdir)
                            .env("PATH", &path_env)
                            .output();
                        match bres {
                            Err(e) => {
                                cf_errs.push(format!(
                                    "lake build failed to launch in {}: {}",
                                    proj_rel, e
                                ));
                                continue;
                            }
                            Ok(out) if !out.status.success() => {
                                let stderr = String::from_utf8_lossy(&out.stderr);
                                cf_errs.push(format!(
                                    "lake build failed in {}: {}",
                                    proj_rel,
                                    stderr.trim().chars().take(240).collect::<String>()
                                ));
                                continue;
                            }
                            Ok(_) => {}
                        }
                    }
                    let cf_targets: Vec<(String, BTreeSet<String>)> = parsed
                        .printed
                        .into_iter()
                        .map(|d| (d, cf_allowed.clone()))
                        .collect();
                    inspect_project(&pdir, &[root_mod.to_string()], &cf_targets);
                }
            }
        }
        errors.extend(cf_errs);
    }

    if !errors.is_empty() {
        return (false, errors.into_iter().take(5).collect::<Vec<_>>().join("; "));
    }
    if let Some(pkg) = norm_pkg {
        if audited_count > 0 {
            return (
                true,
                format!(
                    "{} declarations live-audited via Lean.collectAxioms for package '{}' (0 sorryAx, 0 Lean.ofReduceBool/Nat, 0 custom axioms)",
                    audited_count, pkg
                ),
            );
        }
        return (
            true,
            format!(
                "0 ledger mathlib_lean declarations scoped to '{}' (covered by F8 Lean.Meta & 3-kernel comparator)",
                pkg
            ),
        );
    }
    if core_only {
        return (
            true,
            format!(
                "{} core Pure Lean declarations live-audited via Lean.collectAxioms (incl. {} choice-free Horizon suites; 0 sorryAx, 0 Lean.ofReduceBool/Nat, 0 custom axioms)",
                audited_count,
                PURE_LEAN_CHOICE_FREE_SUITES.len()
            ),
        );
    }
    (
        true,
        format!(
            "{} declarations live-audited via Lean.collectAxioms (incl. {} choice-free Horizon Pure Lean suites; 0 sorryAx, 0 Lean.ofReduceBool/Nat, 0 custom axioms)",
            audited_count,
            PURE_LEAN_CHOICE_FREE_SUITES.len()
        ),
    )
}

pub fn run_live_lean_meta_semantic_audit(root: &Path) -> (bool, String) {
    run_live_lean_meta_semantic_audit_scoped(root, None)
}

pub fn run_live_lean_meta_semantic_audit_scoped(
    root: &Path,
    package: Option<&str>,
) -> (bool, String) {
    let packages: [(&str, &[&str]); 12] = [
        (
            "formalization",
            &[
                "NumberField.RingOfIntegers",
                "Polynomial.Gal",
                "Matrix.det",
                "Algebra.trace",
            ],
        ),
        (
            "papers/cycle_domination_nikoghosyan/formalization",
            &[
                "SimpleGraph",
                "SimpleGraph.Connected",
                "SimpleGraph.minDegree",
                "SimpleGraph.degree",
                "SimpleGraph.induce",
                "SimpleGraph.Walk.IsCycle",
                "SimpleGraph.Walk.IsPath",
                "SimpleGraph.neighborFinset",
                "Fintype.card",
                "Real",
            ],
        ),
        (
            "papers/discrete_time_flatness/formalization",
            &[
                "Submodule.dualAnnihilator",
                "Module.finrank",
                "LinearMap.domRestrict",
                "LinearMap.ker",
                "LinearMap.range",
                "Matrix",
                "HasFDerivAt",
                "fderiv",
                "ContinuousLinearMap.fst",
                "ContinuousLinearMap.snd",
            ],
        ),
        (
            "papers/horizon_dynamics_meta_analysis/formalization",
            &[
                "Real",
                "Real.pi",
                "Real.sqrt",
                "Real.exp",
                "Real.log",
                "Real.cos",
                "Real.sin",
                "Real.cosh",
                "Real.sinh",
                "Complex",
                "Complex.normSq",
                "HasDerivAt",
                "HasSum",
                "Matrix.trace",
                "Matrix.det",
                "Matrix.transpose",
                "Set.Ioo",
                "Finset",
                "Finset.sum",
                "Finset.erase",
                "Finset.Icc",
                "Int",
            ],
        ),
        (
            "papers/spectral_graph_interlacing_tauceti/formalization",
            &[
                "Matrix",
                "Matrix.charpoly",
                "Matrix.mulVec",
                "Polynomial",
                "Polynomial.eval",
                "Polynomial.C",
                "Polynomial.X",
                "SimpleGraph.adjMatrix",
                "Complex",
                "Real",
            ],
        ),
        (
            "papers/yang_mills_correspondence/formalization",
            &[
                "Real",
                "Real.sqrt",
                "Real.exp",
                "Real.log",
                "HasDerivAt",
                "Matrix",
                "Matrix.trace",
                "Nat",
            ],
        ),
        (
            "papers/horizon_synthesis/piece2_smallbody_crtbp/formalization",
            &[
                "Real",
                "Real.sqrt",
                "Real.cos",
                "Real.log",
                "HasDerivAt",
                "Matrix",
                "Matrix.trace",
                "Matrix.transpose",
                "Finset.sum",
            ],
        ),
        (
            "papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/formalization",
            &[
                "Real.pi",
                "Real.sqrt",
                "Real.exp",
                "Real.cosh",
                "Real.sinh",
                "Real.log",
                "HasDerivAt",
                "HasSum",
                "Finset.Icc",
                "Real",
            ],
        ),
        (
            "papers/horizon_synthesis/piece1_propulsion_hardware/formalization",
            &[
                "HasDerivAt",
                "Asymptotics.IsLittleO",
                "Filter.Tendsto",
                "intervalIntegral",
                "Complex.exp",
                "Real.cos",
            ],
        ),
        (
            "papers/navier_stokes_structure/formalization",
            &[
                "HasDerivAt",
                "ContDiffAt",
                "MeasureTheory.lintegral",
                "MeasureTheory.eLpNorm",
                "intervalIntegral",
                "Matrix.trace",
                "Real.sqrt",
                "Real.exp",
                "ZMod",
                "Summable",
            ],
        ),
        (
            "papers/ramanujan_music_in_numbers/formalization",
            &[
                "Nat.Prime",
                "Nat.divisors",
                "Nat.totient",
                "ZMod",
                "bernoulli",
                "Matrix.det",
            ],
        ),
        (
            "papers/triadic_wreath_nauru/formalization",
            &["WeierstrassCurve", "IsIntegral", "Subring", "RingHom", "ZMod"],
        ),
    ];

    let path_env = build_elan_path();
    let inspect_one = |rel: &str, required_anchors: &[&str]| -> (Vec<String>, usize, usize, usize, usize) {
        let mut local_errs = Vec::new();
        let pkg_dir = root.join(rel);
        let cfg_path = pkg_dir.join("comparator.json");
        let cfg_txt = match fs::read_to_string(&cfg_path) {
            Ok(t) => t,
            Err(e) => {
                local_errs.push(format!("{}/comparator.json read failed: {}", rel, e));
                return (local_errs, 0, 0, 0, 0);
            }
        };
        let cfg = match parse_json(&cfg_txt) {
            Ok(v) => v,
            Err(e) => {
                local_errs.push(format!("{}/comparator.json parse failed: {}", rel, e));
                return (local_errs, 0, 0, 0, 0);
            }
        };
        let sol_mod = req_str(&cfg, "solution_module");
        let thms: Vec<&str> = cfg
            .get("theorem_names")
            .and_then(|v| v.as_arr().ok())
            .unwrap_or(&[])
            .iter()
            .filter_map(|x| x.as_str().ok())
            .collect();
        let decl_list = thms
            .iter()
            .map(|t| format!("`{}", t))
            .collect::<Vec<_>>()
            .join(", ");
        let anchor_list = required_anchors
            .iter()
            .map(|a| format!("\"{}\"", a))
            .collect::<Vec<_>>()
            .join(", ");

        let script = r#"import __SOL_MOD__
import Lean

open Lean

private partial def morpheusUnusedPropHyps (ty val : Expr) : Meta.MetaM (List Name) := do
  match ty, val with
  | .forallE n d b bi, .lam _ _ body _ =>
    let isP ← Meta.isProp d
    let hit := if isP && bi != .instImplicit && !body.hasLooseBVar 0 then [n] else []
    Meta.withLocalDecl n bi d fun fvar => do
      let rest ← morpheusUnusedPropHyps (b.instantiate1 fvar) (body.instantiate1 fvar)
      return hit ++ rest
  | _, _ => return []

private partial def morpheusForallEscapeIssues (ty : Expr) : Meta.MetaM (List String) := do
  match ty with
  | .forallE n d b bi =>
    let isP ← Meta.isProp d
    let falseHit := if d.isConstOf ``False then [s!"false_hyp:{n}"] else []
    let unusedDataHit :=
      if !isP && bi != .instImplicit && !b.hasLooseBVar 0 then [s!"unused_data_binder:{n}"] else []
    Meta.withLocalDecl n bi d fun fvar => do
      let rest ← morpheusForallEscapeIssues (b.instantiate1 fvar)
      return falseHit ++ unusedDataHit ++ rest
  | _ =>
    let hit := match ty.getAppFnArgs with
      | (``Eq, #[_, lhs, rhs]) => if lhs == rhs then ["refl_eq_tautology"] else []
      | (``Iff, #[lhs, rhs]) => if lhs == rhs then ["refl_iff_tautology"] else []
      | _ => []
    return hit

private partial def morpheusIsTrivialBody (e : Expr) : Bool :=
  e == mkConst ``True ||
  match e.getAppFnArgs with
  | (``And, #[a, b]) => morpheusIsTrivialBody a && morpheusIsTrivialBody b
  | _ => false

private def morpheusIsTrivialType (ty : Expr) : Meta.MetaM Bool :=
  Meta.forallTelescope ty fun _ body => return morpheusIsTrivialBody body

private def morpheusIsAllowedAxiom (s : String) : Bool :=
  s == "propext" || s == "Quot.sound" || s == "Classical.choice"

private def morpheusIsPureCoreLemma (s : String) : Bool :=
  s == "Lean.Elab.Tactic.nonempty_to_inhabited" ||
  s == "Lean.Meta.FastSubsingleton" ||
  s.startsWith "Lean.Meta.FastSubsingleton." ||
  s.startsWith "Lean.Meta.instFastSubsingleton" ||
  s == "Lean.Meta.FastIsEmpty" ||
  s.startsWith "Lean.Meta.FastIsEmpty." ||
  s.startsWith "Lean.Meta.instFastIsEmpty"

private def morpheusIsForbiddenDep (s : String) : Bool :=
  if morpheusIsPureCoreLemma s then false
  else
    let badPrefixes : List String := [
      "sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler",
      "csimp", "Lean.Compiler.CSimp", "lcProof", "lcErased", "lcUnreachable", "lcAny",
      "unsafeCast", "unsafeIO", "unsafeBaseIO", "unsafeEIO", "reallyUnsafePtrEq",
      "loadDynlib", "importModules",
      "IO.Process", "IO.FS", "IO.println", "System.FilePath",
      "Lean.Elab", "Lean.Meta"
    ]
    badPrefixes.any (fun p => s == p || s.startsWith (p ++ "."))

theorem morpheusMetaTrapUnused (x : Nat) (_h_dead : x = 0) : x = x := rfl
theorem morpheusMetaTrapQuantTrue (_n : Nat) : True := trivial
theorem morpheusMetaTrapNonTrivial (n : Nat) : n + 0 = n := Nat.add_zero n
theorem morpheusMetaTrapFalseHyp (h : False) : 0 = 1 := False.elim h
theorem morpheusMetaTrapUnusedData (_ghost : Nat) (n : Nat) : n + 0 = n := Nat.add_zero n
theorem morpheusMetaTrapReflEq (n : Nat) : n = n := rfl
theorem morpheusMetaTrapReflIff (P : Prop) : P ↔ P := Iff.rfl
opaque morpheusMetaTrapOpaque : Nat := 0
axiom morpheusMetaTrapCustomAxiom : Nat

#eval show Meta.MetaM Unit from do
  let env ← getEnv
  match env.find? `morpheusMetaTrapUnused with
  | some (.thmInfo trapTi) =>
    let trapUnused ← morpheusUnusedPropHyps trapTi.type trapTi.value
    if trapUnused.length == 1 then
      IO.println "TRAP_OK"
    else
      IO.println s!"TRAP_FAIL\t{trapUnused}"
  | _ => IO.println "TRAP_MISSING"

  match env.find? `morpheusMetaTrapQuantTrue, env.find? `morpheusMetaTrapNonTrivial with
  | some (.thmInfo qTi), some (.thmInfo rTi) =>
    let qTriv ← morpheusIsTrivialType qTi.type
    let rTriv ← morpheusIsTrivialType rTi.type
    if qTriv && !rTriv then
      IO.println "TRIVIAL_TRAP_OK"
    else
      IO.println s!"TRIVIAL_TRAP_FAIL\t{qTriv}\t{rTriv}"
  | _, _ => IO.println "TRIVIAL_TRAP_MISSING"

  match env.find? `morpheusMetaTrapOpaque with
  | some ci =>
    if ci.value?.isNone && (ci.value? (allowOpaque := true)).isSome then
      IO.println "OPAQUE_TRAP_OK"
    else
      IO.println "OPAQUE_TRAP_FAIL"
  | _ => IO.println "OPAQUE_TRAP_MISSING"

  match env.find? `morpheusMetaTrapCustomAxiom with
  | some ci =>
    if ci.isAxiom
       && !morpheusIsAllowedAxiom "morpheusMetaTrapCustomAxiom"
       && morpheusIsAllowedAxiom "propext"
       && morpheusIsAllowedAxiom "Quot.sound"
       && morpheusIsAllowedAxiom "Classical.choice" then
      IO.println "AXIOM_TRAP_OK"
    else
      IO.println "AXIOM_TRAP_FAIL"
  | _ => IO.println "AXIOM_TRAP_MISSING"

  if morpheusIsForbiddenDep "IO.Process.run"
     && morpheusIsForbiddenDep "sorryAx"
     && morpheusIsForbiddenDep "Lean.ofReduceBool"
     && morpheusIsForbiddenDep "Lean.ofReduceNat"
     && morpheusIsForbiddenDep "Lean.Compiler.CSimp"
     && morpheusIsForbiddenDep "reallyUnsafePtrEq"
     && morpheusIsForbiddenDep "lcProof"
     && morpheusIsForbiddenDep "lcUnreachable"
     && morpheusIsForbiddenDep "unsafeCast"
     && morpheusIsForbiddenDep "Lean.Elab.Command.liftIO"
     && !morpheusIsForbiddenDep "Nat.add" then
    IO.println "PURITY_TRAP_OK"
  else
    IO.println "PURITY_TRAP_FAIL"

  match env.find? `morpheusMetaTrapFalseHyp, env.find? `morpheusMetaTrapNonTrivial with
  | some (.thmInfo fTi), some (.thmInfo okTi) =>
    let fIss ← morpheusForallEscapeIssues fTi.type
    let okIss ← morpheusForallEscapeIssues okTi.type
    if fIss.any (fun s => s.startsWith "false_hyp:") && okIss.isEmpty then
      IO.println "FALSE_HYP_TRAP_OK"
    else
      IO.println s!"FALSE_HYP_TRAP_FAIL\t{fIss}\t{okIss}"
  | _, _ => IO.println "FALSE_HYP_TRAP_MISSING"

  match env.find? `morpheusMetaTrapUnusedData, env.find? `morpheusMetaTrapNonTrivial with
  | some (.thmInfo uTi), some (.thmInfo okTi) =>
    let uIss ← morpheusForallEscapeIssues uTi.type
    let okIss ← morpheusForallEscapeIssues okTi.type
    if uIss.any (fun s => s.startsWith "unused_data_binder:") && okIss.isEmpty then
      IO.println "UNUSED_DATA_TRAP_OK"
    else
      IO.println s!"UNUSED_DATA_TRAP_FAIL\t{uIss}\t{okIss}"
  | _, _ => IO.println "UNUSED_DATA_TRAP_MISSING"

  match env.find? `morpheusMetaTrapReflEq, env.find? `morpheusMetaTrapReflIff, env.find? `morpheusMetaTrapNonTrivial with
  | some (.thmInfo eTi), some (.thmInfo iTi), some (.thmInfo okTi) =>
    let eIss ← morpheusForallEscapeIssues eTi.type
    let iIss ← morpheusForallEscapeIssues iTi.type
    let okIss ← morpheusForallEscapeIssues okTi.type
    if eIss.contains "refl_eq_tautology" && iIss.contains "refl_iff_tautology" && okIss.isEmpty then
      IO.println "REFL_TRAP_OK"
    else
      IO.println s!"REFL_TRAP_FAIL\t{eIss}\t{iIss}\t{okIss}"
  | _, _, _ => IO.println "REFL_TRAP_MISSING"

  let decls : List Name := [__DECLS__]
  let mut checked := 0
  let mut allConsts : Std.HashSet String := {}
  let mut visited : Std.HashSet Name := {}
  let mut stack : Array Name := #[]
  for d in decls do
    match env.find? d with
    | some (.thmInfo ti) =>
      checked := checked + 1
      let unused ← morpheusUnusedPropHyps ti.type ti.value
      let isTrivial ← morpheusIsTrivialType ti.type
      let typeEscapes ← morpheusForallEscapeIssues ti.type
      if !unused.isEmpty then
        IO.println s!"UNUSED_PROP\t{d}\t{unused}"
      if isTrivial then
        IO.println s!"TRIVIAL_TRUE\t{d}"
      for esc in typeEscapes do
        IO.println s!"TYPE_ESCAPE\t{d}\t{esc}"
      for c in ti.type.getUsedConstants do
        allConsts := allConsts.insert c.toString
        if !visited.contains c then
          visited := visited.insert c
          stack := stack.push c
      for c in ti.value.getUsedConstants do
        if !visited.contains c then
          visited := visited.insert c
          stack := stack.push c
    | _ =>
      IO.println s!"MISSING\t{d}"

  let mut impureCount := 0
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    let cs := c.toString
    if morpheusIsForbiddenDep cs then
      impureCount := impureCount + 1
      IO.println s!"FORBIDDEN_DEP\t{cs}"
    if let some ci := env.find? c then
      if ci.isUnsafe then
        impureCount := impureCount + 1
        IO.println s!"UNSAFE_CONST\t{cs}"
      if ci.isAxiom && !morpheusIsAllowedAxiom cs then
        impureCount := impureCount + 1
        IO.println s!"CUSTOM_AXIOM\t{cs}"
      for u in ci.type.getUsedConstants do
        if !visited.contains u then
          visited := visited.insert u
          stack := stack.push u
      if let some v := ci.value? (allowOpaque := true) then
        for u in v.getUsedConstants do
          if !visited.contains u then
            visited := visited.insert u
            stack := stack.push u

  let anchors : List String := [__ANCHORS__]
  let mut anchorsOk := 0
  for a in anchors do
    let found := allConsts.toList.any (fun s => s == a || s.startsWith (a ++ "."))
    if found then
      anchorsOk := anchorsOk + 1
    else
      IO.println s!"MISSING_ANCHOR\t{a}"
  IO.println s!"PURITY_SUMMARY\t{visited.size}\t{impureCount}"
  IO.println s!"META_SUMMARY\t{checked}\t{decls.length}\t{anchorsOk}\t{anchors.length}"
"#
        .replace("__SOL_MOD__", sol_mod)
        .replace("__DECLS__", &decl_list)
        .replace("__ANCHORS__", &anchor_list);

        let mut child = match Command::new("lake")
            .arg("-d")
            .arg(&pkg_dir)
            .arg("env")
            .arg("lean")
            .arg("--stdin")
            .env("PATH", &path_env)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
        {
            Ok(c) => c,
            Err(e) => {
                local_errs.push(format!("Failed to spawn lake in {}: {}", rel, e));
                return (local_errs, 0, 0, 0, 0);
            }
        };
        if let Some(mut stdin) = child.stdin.take() {
            let _ = stdin.write_all(script.as_bytes());
        }
        let output = match child.wait_with_output() {
            Ok(o) => o,
            Err(e) => {
                local_errs.push(format!("Wait failed for lake in {}: {}", rel, e));
                return (local_errs, 0, 0, 0, 0);
            }
        };
        if !output.status.success() {
            let err_txt = String::from_utf8_lossy(&output.stderr);
            local_errs.push(format!(
                "Live Lean.Meta auditor failed in {}: {}",
                rel,
                err_txt.trim().chars().take(240).collect::<String>()
            ));
            return (local_errs, 0, 0, 0, 0);
        }
        let stdout = String::from_utf8_lossy(&output.stdout);
        let expected_ok_tags = [
            "TRAP_OK",
            "TRIVIAL_TRAP_OK",
            "OPAQUE_TRAP_OK",
            "AXIOM_TRAP_OK",
            "PURITY_TRAP_OK",
            "FALSE_HYP_TRAP_OK",
            "UNUSED_DATA_TRAP_OK",
            "REFL_TRAP_OK",
        ];
        let mut seen_ok_tags = BTreeSet::new();
        let mut saw_purity_summary = false;
        let mut saw_summary = false;
        let mut loc_checked = 0usize;
        let mut loc_anchors = 0usize;
        let mut loc_cone = 0usize;
        let mut loc_traps = 0usize;
        for line in stdout.lines() {
            let parts: Vec<&str> = line.split('\t').collect();
            let tag = parts.first().copied().unwrap_or("");
            if expected_ok_tags.contains(&tag) {
                seen_ok_tags.insert(tag.to_string());
                loc_traps += 1;
            } else if tag.ends_with("_FAIL") || tag.ends_with("_MISSING") {
                local_errs.push(format!("{}: live MetaM trap failed ({})", rel, line));
            } else {
                match tag {
                    "UNUSED_PROP" if parts.len() >= 3 => {
                        local_errs.push(format!(
                            "{}: unused Prop hypothesis in {}: {}",
                            rel, parts[1], parts[2]
                        ));
                    }
                    "TRIVIAL_TRUE" if parts.len() >= 2 => {
                        local_errs.push(format!("{}: trivial True theorem {}", rel, parts[1]));
                    }
                    "TYPE_ESCAPE" if parts.len() >= 3 => {
                        local_errs.push(format!(
                            "{}: theorem type escape in {}: {}",
                            rel, parts[1], parts[2]
                        ));
                    }
                    "MISSING" if parts.len() >= 2 => {
                        local_errs.push(format!(
                            "{}: missing theorem in Solution.olean: {}",
                            rel, parts[1]
                        ));
                    }
                    "FORBIDDEN_DEP" if parts.len() >= 2 => {
                        local_errs.push(format!(
                            "{}: forbidden transitive dependency `{}`",
                            rel, parts[1]
                        ));
                    }
                    "UNSAFE_CONST" if parts.len() >= 2 => {
                        local_errs.push(format!(
                            "{}: unsafe transitive constant `{}`",
                            rel, parts[1]
                        ));
                    }
                    "CUSTOM_AXIOM" if parts.len() >= 2 => {
                        local_errs.push(format!(
                            "{}: non-whitelisted custom axiom `{}` in transitive cone",
                            rel, parts[1]
                        ));
                    }
                    "MISSING_ANCHOR" if parts.len() >= 2 => {
                        local_errs.push(format!(
                            "{}: missing required kernel-type Mathlib anchor `{}`",
                            rel, parts[1]
                        ));
                    }
                    "PURITY_SUMMARY" if parts.len() == 3 => {
                        saw_purity_summary = true;
                        let cone_n: usize = parts[1].parse().unwrap_or(0);
                        let impure_n: usize = parts[2].parse().unwrap_or(1);
                        if cone_n == 0 || impure_n != 0 {
                            local_errs.push(format!(
                                "{}: transitive purity cone failed (visited={}, impure={})",
                                rel, cone_n, impure_n
                            ));
                        }
                        loc_cone += cone_n;
                    }
                    "META_SUMMARY" if parts.len() == 5 => {
                        saw_summary = true;
                        let c_n: usize = parts[1].parse().unwrap_or(0);
                        let c_tot: usize = parts[2].parse().unwrap_or(0);
                        let a_n: usize = parts[3].parse().unwrap_or(0);
                        let a_tot: usize = parts[4].parse().unwrap_or(0);
                        if c_n != c_tot {
                            local_errs.push(format!("{}: checked {}/{} theorems", rel, c_n, c_tot));
                        }
                        if a_n != a_tot {
                            local_errs.push(format!(
                                "{}: verified {}/{} kernel-type anchors",
                                rel, a_n, a_tot
                            ));
                        }
                        loc_checked += c_n;
                        loc_anchors += a_n;
                    }
                    _ => {}
                }
            }
        }
        for req_tag in expected_ok_tags {
            if !seen_ok_tags.contains(req_tag) {
                local_errs.push(format!(
                    "{}: live MetaM adversarial trap did not emit {}",
                    rel, req_tag
                ));
            }
        }
        if !saw_purity_summary {
            local_errs.push(format!(
                "{}: live MetaM purity scan did not emit PURITY_SUMMARY",
                rel
            ));
        }
        if !saw_summary {
            local_errs.push(format!(
                "{}: live MetaM auditor did not emit META_SUMMARY",
                rel
            ));
        }
        (local_errs, loc_checked, loc_anchors, loc_cone, loc_traps)
    };

    let selected_packages: Vec<(&str, &[&str])> = match package {
        Some(raw) => {
            let norm = normalize_pkg_rel(raw);
            let found: Vec<(&str, &[&str])> = packages
                .iter()
                .copied()
                .filter(|&(rel, _)| rel == norm)
                .collect();
            if found.is_empty() {
                return (
                    false,
                    format!(
                        "Unknown Mathlib4 package '{}' for F8 Lean.Meta audit (expected one of {:?})",
                        norm, KNOWN_MATHLIB_PACKAGES
                    ),
                );
            }
            found
        }
        None => packages.to_vec(),
    };

    let mut errors: Vec<String> = Vec::new();
    let mut total_checked: usize = 0;
    let mut total_anchors: usize = 0;
    let mut total_cone_consts: usize = 0;
    let mut traps_verified: usize = 0;

    for chunk in selected_packages.chunks(4) {
        let chunk_res: Vec<(Vec<String>, usize, usize, usize, usize)> = std::thread::scope(|s| {
            let handles: Vec<_> = chunk
                .iter()
                .map(|&(rel, anchors)| s.spawn(move || inspect_one(rel, anchors)))
                .collect();
            handles
                .into_iter()
                .map(|h| {
                    h.join().unwrap_or_else(|_| {
                        (vec!["worker thread panicked".to_string()], 0, 0, 0, 0)
                    })
                })
                .collect()
        });
        for (loc_errs, c_n, a_n, cone_n, t_n) in chunk_res {
            errors.extend(loc_errs);
            total_checked += c_n;
            total_anchors += a_n;
            total_cone_consts += cone_n;
            traps_verified += t_n;
        }
    }

    if !errors.is_empty() {
        return (false, errors.into_iter().take(5).collect::<Vec<_>>().join("; "));
    }
    let expected_traps = 8 * selected_packages.len();
    if traps_verified != expected_traps {
        return (
            false,
            format!(
                "F8 MetaM trap count mismatch: verified {}/{}",
                traps_verified, expected_traps
            ),
        );
    }
    let scope_tag = if package.is_some() {
        format!(" [{}]", selected_packages[0].0)
    } else {
        format!(" [{} packages]", selected_packages.len())
    };
    (
        true,
        format!(
            "{}/{} Palomar theorems MetaM-audited{} (0 unused Prop/data binders, 0 False hyps, 0 trivial True/refl, {} transitive cone constants 0 unsafe/custom-axiom/csimp/IO/Elab, {}/{} kernel-type anchors, {}/{} live MetaM traps PASS)",
            total_checked,
            total_checked,
            scope_tag,
            total_cone_consts,
            total_anchors,
            total_anchors,
            traps_verified,
            expected_traps
        ),
    )
}

pub fn run_formalization_self_test(
    root: &Path,
    check_md_file: bool,
    live_lean: bool,
) -> (bool, String) {
    run_formalization_self_test_scoped(root, check_md_file, live_lean, None, false)
}

pub fn run_formalization_self_test_scoped(
    root: &Path,
    check_md_file: bool,
    live_lean: bool,
    package: Option<&str>,
    core_only: bool,
) -> (bool, String) {
    if package.is_some() && core_only {
        return (
            false,
            "Cannot combine --package with --core-only".to_string(),
        );
    }
    let ledger = match load_ledger(root) {
        Ok(l) => l,
        Err(e) => return (false, e),
    };
    if let Err(e) = verify_ledger_manifest(root) {
        return (false, format!("MANIFEST: {}", e));
    }

    let mut results: Vec<(&str, bool, String)> = Vec::new();
    let (ok1, d1) = gate_f1_tex_coverage(root, &ledger);
    results.push(("F1", ok1, d1.clone()));
    let (ok2, d2) = gate_f2_lean_symbols(root, &ledger);
    results.push(("F2", ok2, d2.clone()));
    let (ok3, d3) = gate_f3_antifacade_tiers(root, &ledger);
    results.push(("F3", ok3, d3));
    let (ok4, d4) = gate_f4_dag_and_md_parity(root, &ledger, check_md_file);
    results.push(("F4", ok4, d4));
    let (ok5, d5) = gate_f5_negative_traps(root, &ledger);
    results.push(("F5", ok5, d5));
    let (ok6, d6, xhex, fhex) = gate_f6_splitmix64_digest(&ledger);
    results.push(("F6", ok6, d6));
    let (ok7, d7) = gate_f7_correspondence_contract(root, &ledger);
    results.push(("F7", ok7, d7));

    let mut live_notes: Vec<String> = Vec::new();
    if live_lean {
        let (okl, dl) = run_live_lean_kernel_audit_scoped(root, &ledger, package, core_only);
        live_notes.push(format!("LIVE-LEAN: {}", dl));
        results.push(("LIVE-LEAN", okl, dl));
        if !core_only {
            let (ok8, d8) = run_live_lean_meta_semantic_audit_scoped(root, package);
            live_notes.push(format!("F8-LEAN-META: {}", d8));
            results.push(("F8-LEAN-META", ok8, d8));
        }
    }

    let failed: Vec<String> = results
        .iter()
        .filter(|(_, ok, _)| !ok)
        .map(|(g, _, d)| format!("{}: {}", g, d))
        .collect();
    if !failed.is_empty() {
        return (false, failed.join("; "));
    }
    let suffix = if live_notes.is_empty() {
        String::new()
    } else {
        format!(" + {}", live_notes.join(" | "))
    };
    (
        true,
        format!(
            "{}/{} gates PASS ({}; {}; xor={}, fnv={}{})",
            results.len(),
            results.len(),
            d1,
            d2,
            xhex,
            fhex,
            suffix
        ),
    )
}
