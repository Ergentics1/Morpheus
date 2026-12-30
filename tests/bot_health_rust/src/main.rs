// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
#![forbid(unsafe_code)]
#![forbid(deprecated, deprecated_in_future, non_ascii_idents)]
//! Morpheus Bot Fleet Health, Rule-Consistency & Performance Telemetry Harness.
//!
//! Measures and enforces Speed (wall-clock ms vs hard budget ceilings + <85% headroom guard),
//! Consistency (2-run 0-byte stdout determinism + bit-exact SplitMix64 xor receipts),
//! Precision (356/356 adversarial traps across all 20 bot/integrity/soundness/domain/megatheorem/zfc-fuzz/dimension/mph-intake/zenodo engines in 6 languages), and
//! Cross-Bot Rule Consistency (RC1-RC18 across AGENTS.md, MORPHEUS.md, PRISMA-M.md v1.7, CALIBRATIONS.md, Rust/C++20/Lean/Swift bots, Morpheus .mph Auto-Prover v0.5 & DataCite DC01-DC13, Zenodo 3-language parity, workflows, env hygiene, and live cross-plane parity).

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

fn splitmix64(x: u64) -> u64 {
    let mut z = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn fnv1a_64(data: &[u8]) -> u64 {
    let mut h: u64 = 0xCBF2_9CE4_8422_2325;
    for &b in data {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01B3);
    }
    h
}

fn find_repo_root() -> PathBuf {
    let mut cur = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    loop {
        if cur.join("PROVENANCE.md").is_file() && cur.join("AGENTS.md").is_file() {
            return cur;
        }
        if !cur.pop() {
            return PathBuf::from(".");
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
enum JsonScalar {
    Str(String),
    UInt(usize),
}

fn skip_ws(b: &[u8], i: &mut usize) {
    while *i < b.len() && matches!(b[*i], b' ' | b'\t' | b'\r' | b'\n') {
        *i += 1;
    }
}

fn parse_json_str(b: &[u8], i: &mut usize) -> Result<String, String> {
    if b.get(*i) != Some(&b'"') {
        return Err("expected '\"'".to_string());
    }
    *i += 1;
    let mut out = String::new();
    while *i < b.len() {
        let ch = b[*i];
        *i += 1;
        if ch == b'"' {
            return Ok(out);
        }
        if ch < 0x20 {
            return Err("unescaped control byte in JSON string".to_string());
        }
        if ch == b'\\' {
            let esc = *b.get(*i).ok_or_else(|| "truncated escape".to_string())?;
            *i += 1;
            match esc {
                b'"' => out.push('"'),
                b'\\' => out.push('\\'),
                b'/' => out.push('/'),
                b'b' => out.push('\u{0008}'),
                b'f' => out.push('\u{000C}'),
                b'n' => out.push('\n'),
                b'r' => out.push('\r'),
                b't' => out.push('\t'),
                b'u' => {
                    if *i + 4 > b.len() {
                        return Err("truncated \\u escape".to_string());
                    }
                    let hex = std::str::from_utf8(&b[*i..*i + 4])
                        .map_err(|_| "invalid \\u UTF-8".to_string())?;
                    let code = u32::from_str_radix(hex, 16)
                        .map_err(|_| "invalid \\u hex".to_string())?;
                    let c = char::from_u32(code).ok_or_else(|| "invalid \\u scalar".to_string())?;
                    out.push(c);
                    *i += 4;
                }
                _ => return Err("invalid JSON escape sequence".to_string()),
            }
        } else {
            let rest = std::str::from_utf8(&b[*i - 1..])
                .map_err(|_| "invalid UTF-8 in JSON string".to_string())?;
            let c = rest
                .chars()
                .next()
                .ok_or_else(|| "truncated UTF-8 char".to_string())?;
            out.push(c);
            *i += c.len_utf8() - 1;
        }
    }
    Err("unterminated JSON string".to_string())
}

fn parse_json_uint(b: &[u8], i: &mut usize) -> Result<usize, String> {
    let start = *i;
    if *i >= b.len() || !b[*i].is_ascii_digit() {
        return Err("expected unsigned integer".to_string());
    }
    if b[*i] == b'0' {
        *i += 1;
        if *i < b.len() && b[*i].is_ascii_digit() {
            return Err("leading zero not permitted in RFC 8259 integer".to_string());
        }
    } else {
        while *i < b.len() && b[*i].is_ascii_digit() {
            *i += 1;
        }
    }
    if *i < b.len() && matches!(b[*i], b'.' | b'e' | b'E') {
        return Err("expected integer, not floating-point number".to_string());
    }
    let s = std::str::from_utf8(&b[start..*i]).map_err(|_| "bad number UTF-8".to_string())?;
    s.parse::<usize>()
        .map_err(|_| "integer overflow in verdict".to_string())
}

#[derive(Debug, PartialEq, Eq)]
struct VerdictV1 {
    schema: String,
    engine: String,
    language: String,
    status: String,
    traps_passed: usize,
    traps_total: usize,
    digest: String,
}

fn parse_verdict_v1(raw: &str) -> Result<VerdictV1, String> {
    let b = raw.as_bytes();
    let mut i = 0usize;
    skip_ws(b, &mut i);
    if b.get(i) != Some(&b'{') {
        return Err("verdict must start with '{'".to_string());
    }
    i += 1;
    skip_ws(b, &mut i);
    let mut map: BTreeMap<String, JsonScalar> = BTreeMap::new();
    if b.get(i) != Some(&b'}') {
        loop {
            skip_ws(b, &mut i);
            let key = parse_json_str(b, &mut i)?;
            skip_ws(b, &mut i);
            if b.get(i) != Some(&b':') {
                return Err("expected ':' after JSON key".to_string());
            }
            i += 1;
            skip_ws(b, &mut i);
            let val = match b.get(i) {
                Some(&b'"') => JsonScalar::Str(parse_json_str(b, &mut i)?),
                Some(c) if c.is_ascii_digit() => JsonScalar::UInt(parse_json_uint(b, &mut i)?),
                _ => return Err(format!("unsupported or invalid value for key '{key}'")),
            };
            if map.insert(key.clone(), val).is_some() {
                return Err(format!("duplicate JSON key '{key}'"));
            }
            skip_ws(b, &mut i);
            match b.get(i) {
                Some(&b',') => i += 1,
                Some(&b'}') => break,
                _ => return Err("expected ',' or '}' in JSON object".to_string()),
            }
        }
    }
    i += 1;
    skip_ws(b, &mut i);
    if i != b.len() {
        return Err("unexpected trailing data after JSON verdict".to_string());
    }
    if map.len() != 7 {
        return Err(format!("expected exactly 7 verdict keys, got {}", map.len()));
    }
    let get_str = |k: &str| -> Result<String, String> {
        match map.get(k) {
            Some(JsonScalar::Str(s)) => Ok(s.clone()),
            _ => Err(format!("missing or non-string key '{k}'")),
        }
    };
    let get_uint = |k: &str| -> Result<usize, String> {
        match map.get(k) {
            Some(JsonScalar::UInt(n)) => Ok(*n),
            _ => Err(format!("missing or non-integer key '{k}'")),
        }
    };
    Ok(VerdictV1 {
        schema: get_str("schema")?,
        engine: get_str("engine")?,
        language: get_str("language")?,
        status: get_str("status")?,
        traps_passed: get_uint("traps_passed")?,
        traps_total: get_uint("traps_total")?,
        digest: get_str("digest")?,
    })
}

fn validate_verdict_v1(
    raw: &str,
    expected_engine: &str,
    expected_lang: &str,
    expected_traps: usize,
    expected_digest: &str,
) -> Result<VerdictV1, String> {
    let v = parse_verdict_v1(raw)?;
    if v.schema != "morpheus.verdict.v1" {
        return Err(format!("bad schema '{}'", v.schema));
    }
    if v.engine != expected_engine {
        return Err(format!("engine mismatch '{}' != '{expected_engine}'", v.engine));
    }
    if v.language != expected_lang {
        return Err(format!("language mismatch '{}' != '{expected_lang}'", v.language));
    }
    if v.status != "PASS" {
        return Err(format!("status '{}' != 'PASS'", v.status));
    }
    if v.traps_total != expected_traps || v.traps_passed != v.traps_total {
        return Err(format!(
            "trap count mismatch {}/{} (expected {expected_traps}/{expected_traps})",
            v.traps_passed, v.traps_total
        ));
    }
    if v.digest != expected_digest {
        return Err(format!("digest mismatch '{}' != '{expected_digest}'", v.digest));
    }
    Ok(v)
}

struct BotMetric {
    name: &'static str,
    lang: &'static str,
    traps: usize,
    budget_ms: u128,
    min_ms: u128,
    deterministic: bool,
    schema_ok: bool,
    digest: String,
}

fn check_budget(elapsed_ms: u128, budget_ms: u128) -> bool {
    elapsed_ms <= budget_ms
}

fn check_headroom(elapsed_ms: u128, budget_ms: u128) -> bool {
    budget_ms > 0 && elapsed_ms.saturating_mul(100) < budget_ms.saturating_mul(85)
}

fn check_cross_plane_parity(digest_a: &str, digest_b: &str) -> bool {
    !digest_a.is_empty() && digest_a == digest_b
}

fn check_fleet_floor(
    engines: usize,
    traps: usize,
    min_engines: usize,
    min_traps: usize,
) -> bool {
    engines >= min_engines && traps >= min_traps
}

fn check_determinism(run1: &[u8], run2: &[u8]) -> bool {
    run1 == run2 && !run1.is_empty()
}

fn measure_cmd(
    root: &Path,
    name: &'static str,
    lang: &'static str,
    traps: usize,
    budget_ms: u128,
    expected_digest: &str,
    program: &str,
    args: &[&str],
) -> Result<BotMetric, String> {
    let mut best_ms = u128::MAX;
    let mut first_out: Option<Vec<u8>> = None;
    let mut deterministic = true;

    for trial in 0..2 {
        let t0 = Instant::now();
        let out = Command::new(program)
            .args(args)
            .current_dir(root)
            .output()
            .map_err(|e| format!("{name}: failed to execute {program}: {e}"))?;
        let ms = t0.elapsed().as_millis();
        if ms < best_ms {
            best_ms = ms;
        }
        if !out.status.success() {
            return Err(format!(
                "{name}: trial {} exited non-zero ({}): {}",
                trial + 1,
                out.status,
                String::from_utf8_lossy(&out.stderr)
            ));
        }
        if let Some(ref prev) = first_out {
            if !check_determinism(prev, &out.stdout) {
                deterministic = false;
            }
        } else {
            first_out = Some(out.stdout);
        }
    }

    let stdout_str = std::str::from_utf8(first_out.as_deref().unwrap_or(&[]))
        .map_err(|_| format!("{name}: non-UTF-8 stdout in JSON verdict mode"))?;
    let verdict = validate_verdict_v1(stdout_str, name, lang, traps, expected_digest)
        .map_err(|e| format!("{name}: invalid morpheus.verdict.v1 JSON: {e}"))?;
    if !deterministic {
        return Err(format!("{name}: non-deterministic JSON verdict between 2 runs"));
    }
    if !check_budget(best_ms, budget_ms) {
        return Err(format!(
            "{name}: latency {best_ms}ms exceeded budget {budget_ms}ms"
        ));
    }

    Ok(BotMetric {
        name,
        lang,
        traps,
        budget_ms,
        min_ms: best_ms,
        deterministic,
        schema_ok: true,
        digest: verdict.digest,
    })
}

fn check_workflow_sha_pinned(text: &str) -> bool {
    let mut seen_uses = false;
    for raw in text.lines() {
        let line = raw.trim();
        if let Some(rest) = line.strip_prefix("uses:").or_else(|| line.strip_prefix("- uses:")) {
            seen_uses = true;
            let spec = rest.trim();
            let Some((_, ref_part)) = spec.split_once('@') else {
                return false;
            };
            let sha = ref_part.split_whitespace().next().unwrap_or("");
            if sha.len() != 40 || !sha.bytes().all(|b| b.is_ascii_hexdigit()) {
                return false;
            }
        }
    }
    seen_uses
}

fn check_rule_consistency(root: &Path) -> Result<Vec<&'static str>, String> {
    let agents = fs::read_to_string(root.join("AGENTS.md"))
        .map_err(|e| format!("Cannot read AGENTS.md: {e}"))?;
    let pr_rs = fs::read_to_string(root.join("tests/pr_bot_rust/src/main.rs"))
        .map_err(|e| format!("Cannot read pr_bot_rust/src/main.rs: {e}"))?;
    let intake_rs = fs::read_to_string(root.join("tests/intake_bot_rust/src/main.rs"))
        .map_err(|e| format!("Cannot read intake_bot_rust/src/main.rs: {e}"))?;
    let safety_rs = fs::read_to_string(root.join("tests/safety_rust/src/lib.rs"))
        .map_err(|e| format!("Cannot read safety_rust/src/lib.rs: {e}"))?;

    let rc1 = agents.contains("S11_MODEL_ALLOWLIST")
        && agents.contains("cleanroom/")
        && agents.contains("not")
        && agents.contains("paper ban");

    let rc2 = pr_rs.contains("is_paper_cleanroom_path")
        && pr_rs.contains("B12_NEW_VERBATIM_CLEANROOM_INTAKE_ALLOWED")
        && intake_rs.contains("I10_CLEANROOM_PROSE_NOT_BANNED_BY_ALLOWLIST");

    let safety_lower = safety_rs.to_ascii_lowercase();
    let rc3 = pr_rs.contains("\"Gemini\"")
        && pr_rs.contains("\"Morpheus\"")
        && safety_lower.contains("gemini")
        && safety_lower.contains("morpheus");

    let bot_wfs = [
        ".github/workflows/pr-gatekeeper.yml",
        ".github/workflows/paper-intake-bot.yml",
        ".github/workflows/release-readiness-bot.yml",
        ".github/workflows/cve-watchdog.yml",
    ];
    let mut rc4 = true;
    for wf in bot_wfs {
        let content = fs::read_to_string(root.join(wf)).unwrap_or_default();
        if !check_workflow_sha_pinned(&content) {
            rc4 = false;
        }
    }

    let rust_crates = [
        "tests/pr_bot_rust",
        "tests/intake_bot_rust",
        "tests/bot_health_rust",
        "tests/celestial_spectral_rust",
        "tests/spectral_wave_lum_rust",
        "tests/megatheorem_bot_rust",
        "tests/zfc_redblue_fuzz_rust",
        "tests/zenodo_publisher_rust",
    ];
    let mut rc5 = true;
    for c in rust_crates {
        let toml = fs::read_to_string(root.join(c).join("Cargo.toml")).unwrap_or_default();
        let src = fs::read_to_string(root.join(c).join("src/main.rs")).unwrap_or_default();
        if !toml.contains("[lints.rust]")
            || !toml.contains("unsafe_code = \"forbid\"")
            || !src.contains("#![forbid(unsafe_code)]")
        {
            rc5 = false;
        }
    }

    let cpp_files = [
        "tests/release_bot_cpp/release_bot.cpp",
        "tests/integrity_cpp/integrity_oracle.cpp",
        "tests/proof_soundness_cpp/proof_soundness_oracle.cpp",
        "tests/celestial_spectral_cpp/celestial_spectral_oracle.cpp",
        "tests/spectral_wave_lum_cpp/spectral_wave_lum_oracle.cpp",
        "tests/zfc_redblue_fuzz_cpp/zfc_redblue_fuzz.cpp",
    ];
    let mut rc6 = true;
    for f in cpp_files {
        let src = fs::read_to_string(root.join(f)).unwrap_or_default();
        if !src.contains("int main()")
            || src.contains("reinterpret_cast")
            || src.contains("malloc(")
        {
            rc6 = false;
        }
    }

    let lean_bot_core = fs::read_to_string(root.join("tests/palomar_bot_lean/PalomarBot.lean")).unwrap_or_default();
    let lean_bot_lexer = fs::read_to_string(root.join("tests/palomar_bot_lean/PalomarBot/Lexer.lean")).unwrap_or_default();
    let lean_bot_tc = fs::read_to_string(root.join("tests/palomar_bot_lean/PalomarBot/TauCetiRules.lean")).unwrap_or_default();
    let lean_bot_main = fs::read_to_string(root.join("tests/palomar_bot_lean/Main.lean")).unwrap_or_default();
    let lean_bot_toml = fs::read_to_string(root.join("tests/palomar_bot_lean/lakefile.toml")).unwrap_or_default();
    let ct_wf = fs::read_to_string(root.join(".github/workflows/continuous-testing.yml")).unwrap_or_default();
    let has_lean_mod_and_hdr = |s: &str| -> bool {
        s.contains("Ergentics LLC. All rights reserved.")
            && s.lines()
                .find(|l| {
                    let t = l.trim();
                    !t.is_empty() && !t.starts_with("--")
                })
                == Some("module")
    };
    let rc7 = has_lean_mod_and_hdr(&lean_bot_core)
        && has_lean_mod_and_hdr(&lean_bot_lexer)
        && has_lean_mod_and_hdr(&lean_bot_tc)
        && has_lean_mod_and_hdr(&lean_bot_main)
        && lean_bot_toml.contains("-DwarningAsError=true")
        && lean_bot_toml.contains("-DautoImplicit=false")
        && ct_wf.contains("tests/palomar_bot_lean:morpheus-palomar-bot");

    let rc8 = intake_rs.contains("I16_NEARLY_BLANK_PDF_PAGE_OR_MIDBODY_CLEARPAGE_REJECTED")
        && intake_rs.contains("I17_ABSTRACT_SELF_REFERENTIAL_JARGON_REJECTED")
        && intake_rs.contains("I18_PROSE_BRACKET_TAG_AND_CI_JARGON_REJECTED")
        && intake_rs.contains("I19_STALE_BIBLIOGRAPHY_RECENCY_REJECTED")
        && intake_rs.contains("I20_UNADDRESSED_OPEN_TABLE_STUB_REJECTED")
        && intake_rs.contains("I21_TIKZ_HARDCODED_TEXT_RECT_AND_WIDE_CAPTION_REJECTED")
        && intake_rs.contains("I22_HEXAGON_ABSTRACT_WORD_CAP_AND_CUSTOM_MACRO_REJECTED")
        && intake_rs.contains("I23_HEXAGON_UNGUARDED_LUATEX_REJECTED")
        && intake_rs.contains("I24_HEXAGON_EMBEDDED_LEAN_IN_TEX_REJECTED")
        && intake_rs.contains("I25_HEXAGON_PDFINFO_HYPERREF_DUP_KEY_REJECTED")
        && intake_rs.contains("I26_TEXLIVE2025_BARE_MICROTYPE_REJECTED")
        && intake_rs.contains("I27_PRISMA2020_AND_GOVERNING_DERIVATION_LEDGER_REQUIRED")
        && intake_rs.contains("I28_SERIES_LABEL_OR_INLINE_IDENTIFIER_RHETORIC_REJECTED")
        && intake_rs.contains("I29_FULL_DOCUMENT_ENGINEERING_AND_PROCESS_JARGON_FIREWALL")
        && intake_rs.contains("I30_PRISMA_PALOMAR_INTEGRATION_VERIFIED")
        && intake_rs.contains("I31_TYP_LICENSE_BLEED_AND_ERGENTICS_RIGHTS_RETENTION")
        && intake_rs.contains("I32_ZFC_PDF_FONT_AND_EGRESS_SWEEP")
        && intake_rs.contains("I33_ZFC_SOURCE_FONT_AND_REMOTE_EGRESS_SWEEP")
        && intake_rs.contains("I34_CODING_LANGUAGE_JARGON_FIREWALL")
        && intake_rs.contains("I35_INTAKE_PROMPT_INJECTION_DEFENSE")
        && intake_rs.contains("I36_ZFC_DYNAMIC_LOAD_AND_PROPRIETARY_FONT_SWEEP")
        && intake_rs.contains("I37_ERRATA_CLAIM_VS_EQUATION_GUARD")
        && intake_rs.contains("I38_ENV_AND_DYNAMIC_LOADER_HYGIENE")
        && intake_rs.contains("I39_PRISMA_PRIMARY_SUBJECT_AND_CROSSLINKS")
        && intake_rs.contains("I40_ANTI_SHALLOW_DEPTH_AND_OPTIN_GATE_AUDIT")
        && intake_rs.contains("I41_OPEN_PROBLEM_OVERCLAIM_AND_PROOF_SCOPE")
        && intake_rs.contains("I42_MORPHEUS_PRISMA_CUSTOMIZATION_ZERO_NA_AND_CLINICAL")
        && intake_rs.contains("I43_APA_EDITORIAL_FLOAT_BARRIER_LEXICAL_AND_PRISMA_PARITY")
        && intake_rs.contains("I44_PRISMA_M_STANDARD_AND_GRAPHICAL_FIDELITY_GUARD")
        && intake_rs.contains("I45_MODERATION_TRIAGE_AND_VERIFICATION_SCOPE_GUARD")
        && intake_rs.contains("I46_TEX_SECURITY_ARXIV_AND_ABSTRACT_CONSISTENCY_GUARD")
        && intake_rs.contains("I47_PRISMA_MATH_PALOMAR_SUBMISSION_GUARD")
        && intake_rs.contains("I48_RESEARCH_VS_ENGINEERING_HYGIENE_GUARD")
        && intake_rs.contains("I49_MPH_ZERO_TRUST_INTAKE_AND_DATACITE_ASSISTANT")
        && root.join("PRISMA-M.md").is_file()
        && root.join("AUDIT_DEPTH_LEDGER.md").is_file()
        && pr_rs.contains("B15_NEW_CODE_IMMUTABLE_ERGENTICS_APACHE_HEADER")
        && pr_rs.contains("B16_EDITED_CODE_COPYRIGHT_RIGHTS_RETENTION")
        && pr_rs.contains("B17_TYP_AND_TEX_ZERO_LICENSE_BLEED")
        && pr_rs.contains("B18_MANUSCRIPT_AUTHOR_AFFILIATION_AND_RIGHTS_RETENTION")
        && pr_rs.contains("B19_ZFC_DIFF_PDF_FONT_AND_EGRESS_SWEEP")
        && pr_rs.contains("B20_ZFC_DIFF_SOURCE_FONT_EGRESS_SWEEP")
        && pr_rs.contains("B21_CODING_LANGUAGE_JARGON_IN_MANUSCRIPT")
        && pr_rs.contains("B22_INTAKE_PROMPT_INJECTION_BLOCKED")
        && pr_rs.contains("B23_ZFC_E6_E7_DYNAMIC_LOAD_AND_FONT_FALLBACK")
        && pr_rs.contains("B24_L4_SEALED_MPH_AUTHOR_REQUIRED")
        && pr_rs.contains("B25_OPEN_PROBLEM_OVERCLAIM_AND_PROOF_SCOPE")
        && pr_rs.contains("B26_MORPHEUS_PRISMA_ZERO_NA_AND_CLINICAL_FRAMING")
        && pr_rs.contains("B27_RESEARCH_VS_ENGINEERING_JARGON_IN_MANUSCRIPT")
        && lean_bot_core.contains("hasNoGroundInstanceStubs")
        && lean_bot_core.contains("trap_L29_palomar_license_and_source_type_rejected")
        && lean_bot_core.contains("trap_L30_challenge_tactic_bloat_and_undoc_rejected")
        && safety_rs.contains("T18_PY_ALIASED_IMPORT_AND_NONFALSE_SHELL")
        && safety_rs.contains("T19_PY_BUILTIN_REFLECT_GADGET_AND_HOOKS")
        && safety_rs.contains("T20_PY_SILENT_EXCEPT_AND_STARTUP_HOOK");

    let swift_bot = fs::read_to_string(root.join("tests/core_thesis_bot_swift/core_thesis_bot.swift")).unwrap_or_default();
    let rc9 = swift_bot.contains("SEED_CORR")
        && swift_bot.contains("S11_TAUCETI_EIGENVALUE_LOCALIZATION_HIERARCHY")
        && swift_bot.contains("S12_TAUCETI_REGULAR_TREE_WALK_CORRESPONDENCE")
        && ct_wf.contains("tests/core_thesis_bot_swift/core_thesis_bot.swift")
        && ct_wf.contains("tests/parser_fuzz_audit.py")
        && lean_bot_lexer.contains("stripLeanCommentsAndStringsChars")
        && lean_bot_tc.contains("auditTauCetiRun")
        && lean_bot_tc.contains("hasCleanTauCetiNamespaces")
        && lean_bot_tc.contains("hasHonestTheoremNaming")
        && lean_bot_tc.contains("hasNoTauCetiCompatShims")
        && lean_bot_tc.contains("hasRigorousQualityPass")
        && lean_bot_tc.contains("hasNoBareChangeOrShow")
        && lean_bot_tc.contains("hasCleanModuleDocstring")
        && lean_bot_main.contains("--audit-tauceti-stdin")
        && lean_bot_main.contains("--lex-batch");

    let kernel_rs = fs::read_to_string(root.join("morpheus/src/kernel.rs")).unwrap_or_default();
    let torture_rs = fs::read_to_string(root.join("morpheus/tests/proof_soundness_torture.rs")).unwrap_or_default();
    let ps_cpp = fs::read_to_string(root.join("tests/proof_soundness_cpp/proof_soundness_oracle.cpp")).unwrap_or_default();
    let formal_py = fs::read_to_string(root.join("tests/formalization_audit.py")).unwrap_or_default();
    let rc10 = kernel_rs.contains("T21_FORGED_ADAPTIVE_INTERVAL_UNLINKED")
        && kernel_rs.contains("T28_FORGED_COUNTEREXAMPLE_RAT_ON_NAT")
        && torture_rs.contains("test_whitebox_forged_lcf_certificates_all_rejected")
        && torture_rs.contains("test_keyed_splitmix64_500_real_vs_fake_soundness_fuzz")
        && ps_cpp.contains("PS16_FAKE_ZFC_INFINITY_IN_HF_REJECTED")
        && lean_bot_core.contains("trap_L25_kernel_bypass_escape_rejected")
        && lean_bot_core.contains("trap_L26_vacuous_or_trivial_theorem_rejected")
        && lean_bot_core.contains("trap_L27_raw_string_desync_and_guillemet_rejected")
        && lean_bot_core.contains("trap_L28_module_import_all_escape_rejected")
        && formal_py.contains("morpheusIsTrivialType")
        && formal_py.contains("morpheusForallEscapeIssues")
        && formal_py.contains("allowOpaque := true")
        && formal_py.contains("CUSTOM_AXIOM")
        && ct_wf.contains("tests/proof_soundness_cpp/proof_soundness_oracle.cpp");

    let rc11 = [
        "tests/pr_bot_rust/src/main.rs",
        "tests/intake_bot_rust/src/main.rs",
        "tests/release_bot_cpp/release_bot.cpp",
        "tests/integrity_cpp/integrity_oracle.cpp",
        "tests/proof_soundness_cpp/proof_soundness_oracle.cpp",
        "tests/ramanujan_bot_java/src/main/java/com/ergentics/morpheus/RamanujanBotTrainer.java",
        "tests/cve_watchdog.py",
        "tests/palomar_bot_lean/Main.lean",
        "tests/core_thesis_bot_swift/core_thesis_bot.swift",
        "tests/dimension_bot_swift/dimension_verifier_bot.swift",
        "tests/celestial_spectral_rust/src/main.rs",
        "tests/celestial_spectral_cpp/celestial_spectral_oracle.cpp",
        "tests/spectral_wave_lum_rust/src/main.rs",
        "tests/spectral_wave_lum_cpp/spectral_wave_lum_oracle.cpp",
        "tests/megatheorem_bot_rust/src/main.rs",
        "tests/zfc_redblue_fuzz_rust/src/main.rs",
        "tests/zfc_redblue_fuzz_cpp/zfc_redblue_fuzz.cpp",
        "tests/zenodo_publisher_rust/src/main.rs",
        "tests/zenodo_publisher_swift/zenodo_publisher_bot.swift",
        "morpheus/src/main.rs",
    ]
    .iter()
    .all(|p| fs::read_to_string(root.join(p)).unwrap_or_default().contains("morpheus.verdict.v1"));

    let mega_rs = fs::read_to_string(root.join("tests/megatheorem_bot_rust/src/main.rs")).unwrap_or_default();
    let rc13 = mega_rs.contains("MT01_P19_TWO_K4_CUT_VERTEX_OBSTRUCTION")
        && mega_rs.contains("MT07_P20_ANNIHILATOR_DUALITY_RANK_NULLITY")
        && mega_rs.contains("MT12_P20_KOLAR_NONLINEAR_INVERSION_AND_D0_NEQ_E0")
        && mega_rs.contains("MT13_P21_BRAUER_STRICT_SHARPENING_M1")
        && mega_rs.contains("MT18_P21_ALON_BOPPANA_CUBIC_N30_OBSTRUCTION")
        && mega_rs.contains("run_audit_all")
        && ct_wf.contains("tests/megatheorem_bot_rust/Cargo.toml");

    let prisma_md = fs::read_to_string(root.join("PRISMA-M.md")).unwrap_or_default();
    let dim_swift = fs::read_to_string(root.join("tests/dimension_bot_swift/dimension_verifier_bot.swift"))
        .unwrap_or_default();
    let math_coh_py = fs::read_to_string(root.join("tests/integrity_lanes/math_coherence.py")).unwrap_or_default();
    let rc15 = prisma_md.contains("PRISMA-Math v1.6")
        && prisma_md.contains("RG-6")
        && prisma_md.contains("c_{\\mathrm{dim}}")
        && dim_swift.contains("Ergentics LLC. All rights reserved.")
        && dim_swift.contains("D08_DERRICK_EUCLIDEAN_VS_SPATIAL_SOLITON")
        && dim_swift.contains("D10_CHIRAL_ANOMALY_DEGREE_D6_QUARTIC_VS_D4_CUBIC")
        && dim_swift.contains("morpheus.verdict.v1")
        && math_coh_py.contains("_compute_m11_dimensional_coherence")
        && ct_wf.contains("tests/dimension_bot_swift/dimension_verifier_bot.swift");

    let morpheus_md = fs::read_to_string(root.join("MORPHEUS.md")).unwrap_or_default();
    let mph_intake = fs::read_to_string(root.join("morpheus/src/intake.rs")).unwrap_or_default();
    let mph_datacite = fs::read_to_string(root.join("morpheus/src/datacite.rs")).unwrap_or_default();
    let mph_changelog = fs::read_to_string(root.join("morpheus/CHANGELOG.md")).unwrap_or_default();
    let intake_wf = fs::read_to_string(root.join(".github/workflows/paper-intake-bot.yml")).unwrap_or_default();
    let rc16 = morpheus_md.contains("## 6. Morpheus")
        && morpheus_md.contains("Morpheus-AutoProver-v0.4")
        && morpheus_md.contains("DC01")
        && morpheus_md.contains("DC13")
        && mph_intake.contains("MPH-I1")
        && mph_intake.contains("MPH-I6")
        && mph_intake.contains("MA20_")
        && mph_datacite.contains("DC01")
        && mph_datacite.contains("DC13")
        && mph_datacite.contains("emit_datacite_json")
        && mph_changelog.contains("0.4.0")
        && mph_changelog.contains("DC01")
        && mph_changelog.contains("DC13")
        && intake_wf.contains("--intake-self-test")
        && intake_wf.contains("--datacite-audit")
        && intake_wf.contains("--intake-pr")
        && ct_wf.contains("--intake-self-test")
        && ct_wf.contains("--datacite-audit")
        && ct_wf.contains("--intake-all");

    let checks = [
        ("RC1_AGENTS_CLEANROOM_AND_ALLOWLIST", rc1),
        ("RC2_CLEANROOM_INTAKE_PARITY", rc2),
        ("RC3_ALLOWLIST_PREFIX_PARITY", rc3),
        ("RC4_BOT_WORKFLOWS_SHA_PINNED", rc4),
        ("RC5_RUST_BOTS_FORBID_UNSAFE", rc5),
        ("RC6_CPP_ENGINES_ZERO_POINTER", rc6),
        ("RC7_LEAN_PALOMAR_BOT_PARITY", rc7),
        ("RC8_EDITORIAL_LAYOUT_AND_ZERO_STUB_PARITY", rc8),
        ("RC9_CORE_THESIS_SWIFT_AND_TAUCETI_PREFLIGHT_PARITY", rc9),
        ("RC10_PROOF_SOUNDNESS_REAL_VS_FAKE_PARITY", rc10),
        ("RC11_VERDICT_V1_SCHEMA_PARITY", rc11),
        ("RC13_MEGATHEOREM_OBSTRUCTION_COVERAGE", rc13),
        ("RC15_PRISMA_V16_DIMENSION_VERIFIER_PARITY", rc15),
        ("RC16_MPH_AUTOPROVER_V04_INTAKE_AND_DATACITE_PARITY", rc16),
    ];

    let mut passed = Vec::new();
    for (name, ok) in checks {
        if !ok {
            return Err(format!("Rule-consistency invariant failed: {name}"));
        }
        passed.push(name);
    }
    Ok(passed)
}

fn run_self_test() -> Result<String, String> {
    let valid_json = r#"{"schema":"morpheus.verdict.v1","engine":"pr_bot_rust","language":"Rust Ed. 2024","status":"PASS","traps_passed":25,"traps_total":25,"digest":"xor=0x2fe8c32ad86081fc"}"#;
    let bad_schema = r#"{"schema":"morpheus.verdict.v0","engine":"pr_bot_rust","language":"Rust Ed. 2024","status":"PASS","traps_passed":25,"traps_total":25,"digest":"xor=0x2fe8c32ad86081fc"}"#;
    let bad_traps = r#"{"schema":"morpheus.verdict.v1","engine":"pr_bot_rust","language":"Rust Ed. 2024","status":"PASS","traps_passed":24,"traps_total":25,"digest":"xor=0x2fe8c32ad86081fc"}"#;
    let trailing = format!("{valid_json} [PASS] spoof");
    let dup_key = r#"{"schema":"morpheus.verdict.v1","engine":"pr_bot_rust","language":"Rust Ed. 2024","status":"FAIL","status":"PASS","traps_passed":25,"traps_total":25,"digest":"xor=0x2fe8c32ad86081fc"}"#;

    let traps = [
        ("H01_LATENCY_BUDGET_REJECT", !check_budget(501, 500)),
        (
            "H02_DETERMINISM_DRIFT_REJECT",
            !check_determinism(b"run1-ok", b"run2-drift"),
        ),
        (
            "H03_UNPINNED_WORKFLOW_REJECT",
            !check_workflow_sha_pinned("      - uses: actions/checkout@v4\n"),
        ),
        (
            "H04_SHA_PINNED_WORKFLOW_ACCEPT",
            check_workflow_sha_pinned(
                "      - uses: actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1 # v7.0.1\n",
            ),
        ),
        (
            "H05_VERDICT_VALID_ACCEPT",
            validate_verdict_v1(valid_json, "pr_bot_rust", "Rust Ed. 2024", 25, "xor=0x2fe8c32ad86081fc").is_ok(),
        ),
        (
            "H06_VERDICT_BAD_SCHEMA_REJECT",
            validate_verdict_v1(bad_schema, "pr_bot_rust", "Rust Ed. 2024", 25, "xor=0x2fe8c32ad86081fc").is_err(),
        ),
        (
            "H07_VERDICT_TRAP_MISMATCH_REJECT",
            validate_verdict_v1(bad_traps, "pr_bot_rust", "Rust Ed. 2024", 25, "xor=0x2fe8c32ad86081fc").is_err(),
        ),
        (
            "H08_VERDICT_TRAILING_GARBAGE_REJECT",
            validate_verdict_v1(&trailing, "pr_bot_rust", "Rust Ed. 2024", 25, "xor=0x2fe8c32ad86081fc").is_err(),
        ),
        (
            "H09_VERDICT_DUPLICATE_KEY_REJECT",
            validate_verdict_v1(dup_key, "pr_bot_rust", "Rust Ed. 2024", 25, "xor=0x2fe8c32ad86081fc").is_err(),
        ),
        (
            "H10_BUDGET_HEADROOM_SATURATION_REJECT",
            !check_headroom(672, 750) && !check_headroom(638, 750) && check_headroom(260, 500),
        ),
        (
            "H11_CROSS_PLANE_DIGEST_DRIFT_REJECT",
            !check_cross_plane_parity("xor=0x1111", "xor=0x2222")
                && !check_cross_plane_parity("", "")
                && check_cross_plane_parity("xor=0xd71b34694f784e9e", "xor=0xd71b34694f784e9e"),
        ),
        (
            "H12_FLEET_FLOOR_REGRESSION_REJECT",
            !check_fleet_floor(19, 336, 20, 356)
                && !check_fleet_floor(20, 355, 20, 356)
                && check_fleet_floor(20, 356, 20, 356),
        ),
    ];

    let mut state: u64 = 0x424F_5448_4C54_4831;
    let mut acc: u64 = 0;
    for (name, ok) in traps {
        if !ok {
            return Err(format!("Bot health meta-trap failed: {name}"));
        }
        state = splitmix64(state ^ fnv1a_64(name.as_bytes()));
        acc ^= state;
    }
    Ok(format!(
        "[PASS] Morpheus Bot Fleet Health self-test: {}/{} meta-traps (H01-H12) OK (xor=0x{acc:016x})",
        traps.len(),
        traps.len()
    ))
}

fn compiler_version_fingerprint(program: &str, flag: &str) -> String {
    match Command::new(program).arg(flag).output() {
        Ok(o) => {
            let mut s = String::from_utf8_lossy(&o.stdout).into_owned();
            s.push_str(&String::from_utf8_lossy(&o.stderr));
            s
        }
        Err(_) => String::new(),
    }
}

fn cache_key_hex(
    root: &Path,
    src_rel: &str,
    flags: &[&str],
    compiler_ver: &str,
) -> Result<String, String> {
    let bytes = fs::read(root.join(src_rel))
        .map_err(|e| format!("Cannot read source for cache key ({src_rel}): {e}"))?;
    let mut h1 = fnv1a_64(src_rel.as_bytes());
    h1 = splitmix64(h1 ^ fnv1a_64(&bytes));
    for f in flags {
        h1 = splitmix64(h1 ^ fnv1a_64(f.as_bytes()));
    }
    h1 = splitmix64(h1 ^ fnv1a_64(compiler_ver.as_bytes()));
    let h2 = splitmix64(h1 ^ (bytes.len() as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
    Ok(format!("{h1:016x}{h2:016x}"))
}

enum CompileKind {
    Cpp {
        src: &'static str,
        out_path: PathBuf,
    },
    Java {
        src: &'static str,
        out_dir: PathBuf,
    },
    Swift {
        swiftc: String,
        src: &'static str,
        out_path: PathBuf,
    },
    Cargo {
        manifest: &'static str,
    },
}

struct CompileJob {
    label: &'static str,
    kind: CompileKind,
}

fn execute_compile_job(root: &Path, job: &CompileJob) -> Result<(), String> {
    let pid = std::process::id();
    match &job.kind {
        CompileKind::Cpp { src, out_path } => {
            let tmp_path = out_path.with_extension(format!("tmp.{pid}"));
            let status = Command::new("g++")
                .args([
                    "-std=c++20",
                    "-O2",
                    "-Wall",
                    "-Wextra",
                    "-Wpedantic",
                    "-Werror",
                    "-DMORPHEUS_VERDICT_JSON=1",
                    src,
                    "-o",
                ])
                .arg(&tmp_path)
                .current_dir(root)
                .status()
                .map_err(|e| format!("g++ failed to spawn for {src}: {e}"))?;
            if !status.success() {
                let _ = fs::remove_file(&tmp_path);
                return Err(format!("g++ failed compiling {src}"));
            }
            if fs::rename(&tmp_path, out_path).is_err() && !out_path.is_file() {
                let _ = fs::remove_file(&tmp_path);
                return Err(format!("failed installing compiled binary {}", job.label));
            }
            Ok(())
        }
        CompileKind::Java { src, out_dir } => {
            let tmp_dir = out_dir.with_extension(format!("tmp.{pid}"));
            let _ = fs::remove_dir_all(&tmp_dir);
            fs::create_dir_all(&tmp_dir)
                .map_err(|e| format!("mkdir failed for {}: {e}", tmp_dir.display()))?;
            let jst = Command::new("javac")
                .args(["--release", "21", "-Xlint:all", "-Werror", "-d"])
                .arg(&tmp_dir)
                .arg(src)
                .current_dir(root)
                .status()
                .map_err(|e| format!("javac failed for {src}: {e}"))?;
            if !jst.success() {
                let _ = fs::remove_dir_all(&tmp_dir);
                return Err(format!("javac failed compiling {src}"));
            }
            if fs::rename(&tmp_dir, out_dir).is_err() {
                let _ = fs::remove_dir_all(&tmp_dir);
                if !out_dir.is_dir() {
                    return Err(format!("failed installing compiled Java dir {}", job.label));
                }
            }
            Ok(())
        }
        CompileKind::Swift {
            swiftc,
            src,
            out_path,
        } => {
            let tmp_path = out_path.with_extension(format!("tmp.{pid}"));
            let sst = Command::new(swiftc)
                .args([
                    "-O",
                    "-warnings-as-errors",
                    "-strict-memory-safety",
                    "-Werror",
                    "StrictMemorySafety",
                    src,
                    "-o",
                ])
                .arg(&tmp_path)
                .current_dir(root)
                .status()
                .map_err(|e| format!("swiftc failed to spawn for {src}: {e}"))?;
            if !sst.success() {
                let _ = fs::remove_file(&tmp_path);
                return Err(format!("swiftc failed compiling {src}"));
            }
            if fs::rename(&tmp_path, out_path).is_err() && !out_path.is_file() {
                let _ = fs::remove_file(&tmp_path);
                return Err(format!("failed installing compiled Swift binary {}", job.label));
            }
            Ok(())
        }
        CompileKind::Cargo { manifest } => {
            let st = Command::new("cargo")
                .args(["build", "--release", "--manifest-path", manifest])
                .current_dir(root)
                .status()
                .map_err(|e| format!("cargo build {manifest} failed: {e}"))?;
            if !st.success() {
                return Err(format!("cargo build {manifest} exited non-zero"));
            }
            Ok(())
        }
    }
}

fn run_parallel_compiles(root: &Path, jobs: &[CompileJob]) -> Result<(), String> {
    if jobs.is_empty() {
        return Ok(());
    }
    let n_workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(2)
        .min(jobs.len());
    if n_workers <= 1 {
        for job in jobs {
            execute_compile_job(root, job)?;
        }
        return Ok(());
    }
    let next_idx = AtomicUsize::new(0);
    let next_ref = &next_idx;
    let errs: Vec<String> = std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(n_workers);
        for _ in 0..n_workers {
            handles.push(s.spawn(move || {
                let mut local_errs = Vec::new();
                loop {
                    let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                    if idx >= jobs.len() {
                        break;
                    }
                    if let Err(e) = execute_compile_job(root, &jobs[idx]) {
                        local_errs.push(e);
                    }
                }
                local_errs
            }));
        }
        let mut all = Vec::new();
        for h in handles {
            all.extend(h.join().expect("compiler worker panicked"));
        }
        all
    });
    if let Some(first) = errs.into_iter().next() {
        return Err(first);
    }
    Ok(())
}

fn find_swiftc(root: &Path) -> Option<(String, String)> {
    if let Ok(o) = Command::new("swiftc").arg("--version").output() {
        if o.status.success() {
            let mut v = String::from_utf8_lossy(&o.stdout).into_owned();
            v.push_str(&String::from_utf8_lossy(&o.stderr));
            return Some(("swiftc".to_string(), v));
        }
    }
    for anc in root.ancestors() {
        let cand = anc.join(".local/share/swiftly/bin/swiftc");
        if cand.is_file() {
            if let Ok(o) = Command::new(&cand).arg("--version").output() {
                if o.status.success() {
                    let mut v = String::from_utf8_lossy(&o.stdout).into_owned();
                    v.push_str(&String::from_utf8_lossy(&o.stderr));
                    return Some((cand.to_string_lossy().to_string(), v));
                }
            }
        }
    }
    None
}

fn resolve_python3() -> String {
    if let Ok(o) = Command::new("python3")
        .args(["-c", "import sys; print(sys.executable)"])
        .output()
    {
        if o.status.success() {
            let exe = String::from_utf8_lossy(&o.stdout).trim().to_string();
            if !exe.is_empty() && Path::new(&exe).is_file() {
                return exe;
            }
        }
    }
    "python3".to_string()
}

fn run_fleet_telemetry(root: &Path, use_cache: bool) -> Result<String, String> {
    let total_t0 = Instant::now();
    let rc_passed = check_rule_consistency(root)?;

    let compile_t0 = Instant::now();
    let work_dir = if use_cache {
        env::temp_dir().join("morpheus_health_cache")
    } else {
        env::temp_dir().join(format!("morpheus_health_nocache_{}", std::process::id()))
    };
    fs::create_dir_all(&work_dir)
        .map_err(|e| format!("Cannot create build dir {}: {e}", work_dir.display()))?;

    let (swiftc_opt, javac_ver, gpp_ver, python3_exe) = std::thread::scope(|s| {
        let h_sw = s.spawn(|| find_swiftc(root));
        let h_jv = s.spawn(|| compiler_version_fingerprint("javac", "-version"));
        let h_gp = s.spawn(|| compiler_version_fingerprint("g++", "--version"));
        let h_py = s.spawn(resolve_python3);
        (
            h_sw.join().expect("swiftc probe panicked"),
            h_jv.join().expect("javac probe panicked"),
            h_gp.join().expect("g++ probe panicked"),
            h_py.join().expect("python3 probe panicked"),
        )
    });

    let pr_bin = root.join("tests/pr_bot_rust/target/release/morpheus-pr-bot");
    let intake_bin = root.join("tests/intake_bot_rust/target/release/morpheus-intake-bot");
    let cel_bin = root.join("tests/celestial_spectral_rust/target/release/morpheus-celestial-spectral");
    let swl_bin = root.join("tests/spectral_wave_lum_rust/target/release/morpheus-spectral-wave-lum");
    let mega_bin = root.join("tests/megatheorem_bot_rust/target/release/morpheus-megatheorem-bot");
    let zfcrb_bin = root.join("tests/zfc_redblue_fuzz_rust/target/release/morpheus-zfc-redblue-fuzz");
    let zenodo_rust_bin = root.join("tests/zenodo_publisher_rust/target/release/morpheus-zenodo-publisher");
    let mph_bin = root.join("morpheus/target/release/morpheus-lang");

    let mut compile_jobs: Vec<CompileJob> = Vec::new();
    let mut compile_total = 0usize;
    let mut cache_hits = 0usize;

    // Schedule longest jobs first (LPT) so parallel makespan is minimized.
    let mut swift_bins: Option<(PathBuf, PathBuf, PathBuf)> = None;
    if let Some((ref swiftc, ref swift_ver)) = swiftc_opt {
        let swift_flags = [
            "-O",
            "-warnings-as-errors",
            "-strict-memory-safety",
            "-Werror",
            "StrictMemorySafety",
        ];
        let swift_specs = [
            ("zenodo_publisher_swift", "tests/zenodo_publisher_swift/zenodo_publisher_bot.swift"),
            ("core_thesis_swift", "tests/core_thesis_bot_swift/core_thesis_bot.swift"),
            ("dimension_verifier_swift", "tests/dimension_bot_swift/dimension_verifier_bot.swift"),
        ];
        let mut resolved = Vec::with_capacity(3);
        for (lbl, src) in swift_specs {
            compile_total += 1;
            let key = cache_key_hex(root, src, &swift_flags, swift_ver)?;
            let out_path = work_dir.join(format!("{lbl}_{key}"));
            if use_cache && out_path.is_file() {
                cache_hits += 1;
            } else {
                compile_jobs.push(CompileJob {
                    label: lbl,
                    kind: CompileKind::Swift {
                        swiftc: swiftc.clone(),
                        src,
                        out_path: out_path.clone(),
                    },
                });
            }
            resolved.push(out_path);
        }
        swift_bins = Some((resolved[0].clone(), resolved[1].clone(), resolved[2].clone()));
    }

    let cargo_specs = [
        ("pr_bot_rust", &pr_bin, "tests/pr_bot_rust/Cargo.toml"),
        ("intake_bot_rust", &intake_bin, "tests/intake_bot_rust/Cargo.toml"),
        ("celestial_spectral_rust", &cel_bin, "tests/celestial_spectral_rust/Cargo.toml"),
        ("spectral_wave_lum_rust", &swl_bin, "tests/spectral_wave_lum_rust/Cargo.toml"),
        ("megatheorem_bot_rust", &mega_bin, "tests/megatheorem_bot_rust/Cargo.toml"),
        ("zfc_redblue_fuzz_rust", &zfcrb_bin, "tests/zfc_redblue_fuzz_rust/Cargo.toml"),
        ("zenodo_publisher_rust", &zenodo_rust_bin, "tests/zenodo_publisher_rust/Cargo.toml"),
        ("morpheus_lang", &mph_bin, "morpheus/Cargo.toml"),
    ];
    for (lbl, bin_path, manifest) in cargo_specs {
        if !bin_path.is_file() {
            compile_total += 1;
            compile_jobs.push(CompileJob {
                label: lbl,
                kind: CompileKind::Cargo { manifest },
            });
        }
    }

    let java_src =
        "tests/ramanujan_bot_java/src/main/java/com/ergentics/morpheus/RamanujanBotTrainer.java";
    let java_flags = ["--release", "21", "-Xlint:all", "-Werror"];
    compile_total += 1;
    let java_key = cache_key_hex(root, java_src, &java_flags, &javac_ver)?;
    let java_dir = work_dir.join(format!("ramanujan_java_{java_key}"));
    let java_class_marker =
        java_dir.join("com/ergentics/morpheus/RamanujanBotTrainer.class");
    if use_cache && java_class_marker.is_file() {
        cache_hits += 1;
    } else {
        compile_jobs.push(CompileJob {
            label: "ramanujan_java",
            kind: CompileKind::Java {
                src: java_src,
                out_dir: java_dir.clone(),
            },
        });
    }

    let cpp_flags = [
        "-std=c++20",
        "-O2",
        "-Wall",
        "-Wextra",
        "-Wpedantic",
        "-Werror",
        "-DMORPHEUS_VERDICT_JSON=1",
    ];
    let cpp_specs = [
        ("integrity_cpp", "tests/integrity_cpp/integrity_oracle.cpp"),
        ("celestial_spec_cpp", "tests/celestial_spectral_cpp/celestial_spectral_oracle.cpp"),
        ("swl_cpp", "tests/spectral_wave_lum_cpp/spectral_wave_lum_oracle.cpp"),
        ("release_bot_cpp", "tests/release_bot_cpp/release_bot.cpp"),
        ("zfcrb_cpp", "tests/zfc_redblue_fuzz_cpp/zfc_redblue_fuzz.cpp"),
        ("proof_sound_cpp", "tests/proof_soundness_cpp/proof_soundness_oracle.cpp"),
    ];
    let mut cpp_bins: BTreeMap<&'static str, PathBuf> = BTreeMap::new();
    for (lbl, src) in cpp_specs {
        compile_total += 1;
        let key = cache_key_hex(root, src, &cpp_flags, &gpp_ver)?;
        let out_path = work_dir.join(format!("{lbl}_{key}"));
        if use_cache && out_path.is_file() {
            cache_hits += 1;
        } else {
            compile_jobs.push(CompileJob {
                label: lbl,
                kind: CompileKind::Cpp {
                    src,
                    out_path: out_path.clone(),
                },
            });
        }
        cpp_bins.insert(lbl, out_path);
    }

    run_parallel_compiles(root, &compile_jobs)?;
    let compile_ms = compile_t0.elapsed().as_millis();

    let run_t0 = Instant::now();
    let pr_bin_s = pr_bin.to_string_lossy().to_string();
    let intake_bin_s = intake_bin.to_string_lossy().to_string();
    let cel_bin_s = cel_bin.to_string_lossy().to_string();
    let swl_bin_s = swl_bin.to_string_lossy().to_string();
    let mega_bin_s = mega_bin.to_string_lossy().to_string();
    let zfcrb_bin_s = zfcrb_bin.to_string_lossy().to_string();
    let zenodo_rust_bin_s = zenodo_rust_bin.to_string_lossy().to_string();
    let mph_bin_s = mph_bin.to_string_lossy().to_string();
    let rel_bin_s = cpp_bins["release_bot_cpp"].to_string_lossy().to_string();
    let int_bin_s = cpp_bins["integrity_cpp"].to_string_lossy().to_string();
    let ps_bin_s = cpp_bins["proof_sound_cpp"].to_string_lossy().to_string();
    let cel_cpp_bin_s = cpp_bins["celestial_spec_cpp"].to_string_lossy().to_string();
    let swl_cpp_bin_s = cpp_bins["swl_cpp"].to_string_lossy().to_string();
    let zfcrb_cpp_bin_s = cpp_bins["zfcrb_cpp"].to_string_lossy().to_string();
    let java_dir_s = java_dir.to_string_lossy().to_string();

    let mut metrics = vec![
        measure_cmd(
            root,
            "pr_bot_rust",
            "Rust Ed. 2024",
            27,
            250,
            "xor=0x25ad4ac28500eb9d",
            &pr_bin_s,
            &["--self-test", "--json"],
        )?,
        measure_cmd(
            root,
            "intake_bot_rust",
            "Rust Ed. 2024",
            49,
            600,
            "xor=0xe665ede1dc62f1d1",
            &intake_bin_s,
            &["--self-test", "--audit-all", "--json"],
        )?,
        measure_cmd(
            root,
            "mph_intake_assistant_rust",
            "Rust Ed. 2024",
            22,
            500,
            "xor=0x85f62f3b69615e95",
            &mph_bin_s,
            &["--intake-self-test", "--json"],
        )?,
        measure_cmd(
            root,
            "celestial_spectral_rust",
            "Rust Ed. 2024",
            22,
            350,
            "xor=0x098d36b436ff727d",
            &cel_bin_s,
            &["--audit-horizon", "--json"],
        )?,
        measure_cmd(
            root,
            "spectral_wave_lum_rust",
            "Rust Ed. 2024",
            18,
            500,
            "xor=0x5890b8cb194a878c",
            &swl_bin_s,
            &["--audit-hs1", "--json"],
        )?,
        measure_cmd(
            root,
            "megatheorem_bot_rust",
            "Rust Ed. 2024",
            18,
            500,
            "xor=0x4e08e008b817290d",
            &mega_bin_s,
            &["--self-test", "--audit-all", "--json"],
        )?,
        measure_cmd(
            root,
            "zfc_redblue_fuzz_rust",
            "Rust Ed. 2024",
            16,
            500,
            "xor=0xe5ad49f430265e16",
            &zfcrb_bin_s,
            &["--self-test", "--json"],
        )?,
        measure_cmd(
            root,
            "zenodo_publisher_rust",
            "Rust Ed. 2024",
            18,
            250,
            "xor=0xd71b34694f784e9e",
            &zenodo_rust_bin_s,
            &["--verdict-json"],
        )?,
        measure_cmd(
            root,
            "release_bot_cpp",
            "Freestanding C++20",
            8,
            250,
            "xor=0x5d36c3ac389e3001",
            &rel_bin_s,
            &[],
        )?,
        measure_cmd(
            root,
            "integrity_cpp",
            "Freestanding C++20",
            8,
            1500,
            "xor=0xa7d7e57864a936f6",
            &int_bin_s,
            &[],
        )?,
        measure_cmd(
            root,
            "proof_sound_cpp",
            "Freestanding C++20",
            16,
            250,
            "xor=0xe3e72848c7f5edb1",
            &ps_bin_s,
            &[],
        )?,
        measure_cmd(
            root,
            "celestial_spec_cpp",
            "Freestanding C++20",
            12,
            500,
            "xor=0x098d36b436ff727d",
            &cel_cpp_bin_s,
            &[],
        )?,
        measure_cmd(
            root,
            "swl_cpp",
            "Freestanding C++20",
            12,
            500,
            "xor=0x5890b8cb194a878c",
            &swl_cpp_bin_s,
            &[],
        )?,
        measure_cmd(
            root,
            "zfc_redblue_fuzz_cpp",
            "Freestanding C++20",
            16,
            500,
            "xor=0xe5ad49f430265e16",
            &zfcrb_cpp_bin_s,
            &[],
        )?,
        measure_cmd(
            root,
            "ramanujan_java",
            "Pure Java 21",
            10,
            2000,
            "xor=0x5f9eb9d0d6e1ed49",
            "java",
            &["-cp", &java_dir_s, "com.ergentics.morpheus.RamanujanBotTrainer", "--json"],
        )?,
        measure_cmd(
            root,
            "cve_watchdog_py",
            "Python 3.12",
            8,
            600,
            "xor=0x91075df55f50d19f",
            &python3_exe,
            &["-W", "error", "tests/cve_watchdog.py", "--self-test", "--json"],
        )?,
    ];

    let mut lang_count = 4usize;
    let lean_bin = root.join("tests/palomar_bot_lean/.lake/build/bin/morpheus-palomar-bot");
    let has_lean = lean_bin.is_file();
    if has_lean {
        let lean_bin_s = lean_bin.to_string_lossy().to_string();
        metrics.push(measure_cmd(
            root,
            "palomar_bot_lean",
            "Pure Lean 4.36.0",
            30,
            250,
            "fnv=0x42e30caeef228851",
            &lean_bin_s,
            &["--self-test", "--json"],
        )?);
        lang_count += 1;
    }

    let has_swift = swift_bins.is_some();
    if let Some((zenodo_swift_bin, core_swift_bin, dim_swift_bin)) = swift_bins {
        let core_s = core_swift_bin.to_string_lossy().to_string();
        let dim_s = dim_swift_bin.to_string_lossy().to_string();
        let zen_s = zenodo_swift_bin.to_string_lossy().to_string();
        metrics.push(measure_cmd(
            root,
            "core_thesis_swift",
            "Pure Swift 6.4",
            12,
            500,
            "xor=0xf1f89e369eab5917",
            &core_s,
            &["--self-test", "--audit-repo", "--json"],
        )?);
        metrics.push(measure_cmd(
            root,
            "dimension_verifier_swift",
            "Pure Swift 6.4",
            16,
            500,
            "xor=0xb45613a4c8b063dc",
            &dim_s,
            &["--self-test", "--audit-repo", "--json"],
        )?);
        metrics.push(measure_cmd(
            root,
            "zenodo_publisher_swift",
            "Pure Swift 6.4",
            18,
            600,
            "xor=0xd71b34694f784e9e",
            &zen_s,
            &["--verdict-json"],
        )?);
        lang_count += 1;
    }
    let run_ms = run_t0.elapsed().as_millis();

    if !use_cache {
        let _ = fs::remove_dir_all(&work_dir);
    }

    let find_digest = |eng: &str| -> Option<&str> {
        metrics.iter().find(|m| m.name == eng).map(|m| m.digest.as_str())
    };
    let cs_parity = match (find_digest("celestial_spectral_rust"), find_digest("celestial_spec_cpp")) {
        (Some(a), Some(b)) if check_cross_plane_parity(a, b) => true,
        _ => return Err("RC12_DOMAIN_BOT_CROSS_PLANE_PARITY failed: celestial_spectral Rust != C++20 digest".to_string()),
    };
    let swl_parity = match (find_digest("spectral_wave_lum_rust"), find_digest("swl_cpp")) {
        (Some(a), Some(b)) if check_cross_plane_parity(a, b) => true,
        _ => return Err("RC12_DOMAIN_BOT_CROSS_PLANE_PARITY failed: spectral_wave_lum Rust != C++20 digest".to_string()),
    };
    let ct_wf = fs::read_to_string(root.join(".github/workflows/continuous-testing.yml")).unwrap_or_default();
    let zfcrb_wiring = root.join("morpheus/src/zfc_fuzz.rs").is_file()
        && ct_wf.contains("tests/zfc_redblue_fuzz_rust/Cargo.toml")
        && ct_wf.contains("tests/zfc_redblue_fuzz_cpp/zfc_redblue_fuzz.cpp")
        && ct_wf.contains("--audit-env");
    let zfcrb_parity = match (find_digest("zfc_redblue_fuzz_rust"), find_digest("zfc_redblue_fuzz_cpp")) {
        (Some(a), Some(b)) if check_cross_plane_parity(a, b) && zfcrb_wiring => true,
        _ => return Err("RC14_ZFC_REDBLUE_CROSS_PLANE_PARITY_AND_ENV failed: zfc_redblue_fuzz Rust != C++20 digest or CI env wiring missing".to_string()),
    };

    let zen_py = fs::read_to_string(root.join("tests/zenodo_paper_publisher.py")).unwrap_or_default();
    let zen_swift_src =
        fs::read_to_string(root.join("tests/zenodo_publisher_swift/zenodo_publisher_bot.swift"))
            .unwrap_or_default();
    let zen_wf =
        fs::read_to_string(root.join(".github/workflows/zenodo-paper-dois.yml")).unwrap_or_default();
    let zen_static_ok = zen_py.contains("E_POST_RETRY_FORBIDDEN")
        && zen_py.contains("verify_no_midrun_mutation")
        && zen_py.contains("bundle_policy")
        && zen_swift_src.contains("E_POST_RETRY_FORBIDDEN")
        && zen_swift_src.contains("Ergentics LLC. All rights reserved.")
        && zen_wf.contains("bundle_policy")
        && zen_wf.contains("retry_idempotent")
        && ct_wf.contains("tests/zenodo_publisher_rust/Cargo.toml")
        && ct_wf.contains("tests/zenodo_publisher_swift/zenodo_publisher_bot.swift");
    let zen_parity = match (
        find_digest("zenodo_publisher_rust"),
        find_digest("zenodo_publisher_swift"),
    ) {
        (Some(a), Some(b)) if check_cross_plane_parity(a, b) && zen_static_ok => true,
        (Some(a), None) if !has_swift && a == "xor=0xd71b34694f784e9e" && zen_static_ok => true,
        _ => {
            return Err(
                "RC17_ZENODO_THREE_LANGUAGE_PARITY_AND_SINGLE_SHOT_POST failed: Zenodo Rust/Swift parity or single-shot POST guard missing"
                    .to_string(),
            );
        }
    };

    let prisma_md = fs::read_to_string(root.join("PRISMA-M.md")).unwrap_or_default();
    let calib_md = fs::read_to_string(root.join("CALIBRATIONS.md")).unwrap_or_default();
    let mph_toml = fs::read_to_string(root.join("morpheus/Cargo.toml")).unwrap_or_default();
    let prisma_v17_ok = prisma_md.contains("PRISMA-Math v1.7")
        && prisma_md.contains("PRISMA-Math v1.8")
        && prisma_md.contains("RG-7")
        && prisma_md.contains("§11.1")
        && prisma_md.contains("11.2 Errata-Ledger Anti-Contamination")
        && prisma_md.contains("§13")
        && calib_md.contains("RCAL-01")
        && calib_md.contains("RCAL-12")
        && calib_md.contains("RCAL-13")
        && mph_toml.contains("0.5.1")
        && root
            .join("morpheus/proofs/spectral_graph_p21_frontier_targets.mph")
            .is_file();

    let total_traps: usize = metrics.iter().map(|m| m.traps).sum();
    let engine_count = metrics.len();
    let min_engines = 16 + usize::from(has_lean) + 3 * usize::from(has_swift);
    let min_traps = 280 + 30 * usize::from(has_lean) + 46 * usize::from(has_swift);
    if !check_fleet_floor(engine_count, total_traps, min_engines, min_traps) {
        return Err(format!(
            "RC18_PRISMA_V17_ZERO_TRUST_AND_BOT_BUDGET_HEADROOM failed: fleet floor regression ({engine_count}/{min_engines} engines, {total_traps}/{min_traps} traps)"
        ));
    }
    for m in &metrics {
        if !check_headroom(m.min_ms, m.budget_ms) {
            let pct = (m.min_ms.saturating_mul(100)) / m.budget_ms.max(1);
            return Err(format!(
                "RC18_PRISMA_V17_ZERO_TRUST_AND_BOT_BUDGET_HEADROOM failed: {} at {}ms/{}ms ({}% >= 85% headroom ceiling)",
                m.name, m.min_ms, m.budget_ms, pct
            ));
        }
    }
    if !prisma_v17_ok {
        return Err(
            "RC18_PRISMA_V17_ZERO_TRUST_AND_BOT_BUDGET_HEADROOM failed: PRISMA-Math v1.7/v1.8 / CALIBRATIONS.md (RCAL-13) / morpheus v0.5.1 parity missing"
                .to_string(),
        );
    }
    let rc18_ok = true;

    let rc_total = rc_passed.len()
        + usize::from(cs_parity && swl_parity)
        + usize::from(zfcrb_parity)
        + usize::from(zen_parity)
        + usize::from(rc18_ok);

    let total_ms = total_t0.elapsed().as_millis();
    let mut lines = Vec::new();
    for m in &metrics {
        let util_pct = (m.min_ms.saturating_mul(100)) / m.budget_ms.max(1);
        lines.push(format!(
            "  [OK] {:<26} ({:<18}) traps={:>2}/{:<2} latency={:>4}ms/{:<4}ms util={:>2}% det={} schema_v1={}",
            m.name,
            m.lang,
            m.traps,
            m.traps,
            m.min_ms,
            m.budget_ms,
            util_pct,
            m.deterministic,
            m.schema_ok
        ));
    }
    lines.push(format!(
        "[PASS] Morpheus Bot Fleet Health: {engine_count}/{engine_count} engines ({lang_count} languages), {total_traps}/{total_traps} traps (100% TPR, 0% FPR), {rc_total}/{rc_total} rule-consistency invariants (RC1-RC18), morpheus.verdict.v1 RFC 8259 verified, 100% 2-run bit-exact determinism (compile={compile_ms}ms cached={cache_hits}/{compile_total}, run={run_ms}ms, total={total_ms}ms)"
    ));
    Ok(lines.join("\n"))
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let root = find_repo_root();
    let no_cache = args.iter().any(|a| a == "--no-cache");
    let has_mode_flag = args.iter().any(|a| a == "--self-test" || a == "--measure");
    let do_self_test = !has_mode_flag || args.iter().any(|a| a == "--self-test");
    let do_measure = !has_mode_flag || args.iter().any(|a| a == "--measure");

    if do_self_test {
        match run_self_test() {
            Ok(msg) => println!("{msg}"),
            Err(err) => {
                eprintln!("[FAIL] {err}");
                return ExitCode::FAILURE;
            }
        }
    }
    if do_measure {
        match run_fleet_telemetry(&root, !no_cache) {
            Ok(msg) => println!("{msg}"),
            Err(err) => {
                eprintln!("[FAIL] {err}");
                return ExitCode::FAILURE;
            }
        }
    }
    ExitCode::SUCCESS
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bot_health_meta_traps() {
        let msg = run_self_test().expect("all 12 health meta-traps must pass");
        assert!(msg.contains("12/12 meta-traps (H01-H12) OK"));
    }
}
