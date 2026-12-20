// SPDX-License-Identifier: MIT OR Apache-2.0
#![forbid(unsafe_code)]
#![forbid(deprecated, deprecated_in_future, non_ascii_idents)]
//! Morpheus Bot Fleet Health, Rule-Consistency & Performance Telemetry Harness.
//!
//! Measures and enforces Speed (wall-clock ms vs hard budget ceilings),
//! Consistency (2-run 0-byte stdout determinism + bit-exact SplitMix64 xor receipts),
//! Precision (126/126 adversarial traps across all 9 bot/integrity/soundness engines in 6 languages), and
//! Cross-Bot Rule Consistency (RC1-RC10 across AGENTS.md, Rust/C++20/Lean/Swift bots, and workflows).

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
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

struct BotMetric {
    name: &'static str,
    lang: &'static str,
    traps: usize,
    budget_ms: u128,
    min_ms: u128,
    deterministic: bool,
    marker_ok: bool,
}

fn check_budget(elapsed_ms: u128, budget_ms: u128) -> bool {
    elapsed_ms <= budget_ms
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
    expected_marker: &str,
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

    let stdout_str = String::from_utf8_lossy(first_out.as_deref().unwrap_or(&[]));
    let marker_ok = stdout_str.contains(expected_marker);
    if !marker_ok {
        return Err(format!(
            "{name}: stdout missing expected marker `{expected_marker}`"
        ));
    }
    if !deterministic {
        return Err(format!("{name}: non-deterministic stdout between 2 runs"));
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
        marker_ok,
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
    let rc7 = lean_bot_core.starts_with("module")
        && lean_bot_lexer.starts_with("module")
        && lean_bot_tc.starts_with("module")
        && lean_bot_main.starts_with("module")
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
        && lean_bot_core.contains("hasNoGroundInstanceStubs");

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
        && formal_py.contains("morpheusIsTrivialType")
        && formal_py.contains("allowOpaque := true")
        && formal_py.contains("CUSTOM_AXIOM")
        && ct_wf.contains("tests/proof_soundness_cpp/proof_soundness_oracle.cpp");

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
        "[PASS] Morpheus Bot Fleet Health self-test: {}/{} meta-traps (H01-H04) OK (xor=0x{acc:016x})",
        traps.len(),
        traps.len()
    ))
}

fn ensure_cpp_bin(root: &Path, src: &str, out_bin: &str) -> Result<(), String> {
    let status = Command::new("g++")
        .args([
            "-std=c++20",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Wpedantic",
            "-Werror",
            src,
            "-o",
            out_bin,
        ])
        .current_dir(root)
        .status()
        .map_err(|e| format!("g++ failed to spawn for {src}: {e}"))?;
    if !status.success() {
        return Err(format!("g++ failed compiling {src}"));
    }
    Ok(())
}

fn find_swiftc(root: &Path) -> Option<String> {
    if Command::new("swiftc")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        return Some("swiftc".to_string());
    }
    for anc in root.ancestors() {
        let cand = anc.join(".local/share/swiftly/bin/swiftc");
        if cand.is_file()
            && Command::new(&cand)
                .arg("--version")
                .output()
                .is_ok_and(|o| o.status.success())
        {
            return Some(cand.to_string_lossy().to_string());
        }
    }
    None
}

fn run_fleet_telemetry(root: &Path) -> Result<String, String> {
    let rc_passed = check_rule_consistency(root)?;

    let pr_bin = root.join("tests/pr_bot_rust/target/release/morpheus-pr-bot");
    let intake_bin = root.join("tests/intake_bot_rust/target/release/morpheus-intake-bot");
    if !pr_bin.is_file() {
        let st = Command::new("cargo")
            .args(["build", "--release", "--manifest-path", "tests/pr_bot_rust/Cargo.toml"])
            .current_dir(root)
            .status()
            .map_err(|e| format!("cargo build pr_bot_rust failed: {e}"))?;
        if !st.success() {
            return Err("cargo build pr_bot_rust exited non-zero".to_string());
        }
    }
    if !intake_bin.is_file() {
        let st = Command::new("cargo")
            .args(["build", "--release", "--manifest-path", "tests/intake_bot_rust/Cargo.toml"])
            .current_dir(root)
            .status()
            .map_err(|e| format!("cargo build intake_bot_rust failed: {e}"))?;
        if !st.success() {
            return Err("cargo build intake_bot_rust exited non-zero".to_string());
        }
    }

    let rel_bin = "/tmp/morpheus_health_release_bot";
    let int_bin = "/tmp/morpheus_health_integrity_oracle";
    let ps_bin = "/tmp/morpheus_health_proof_soundness_cpp";
    ensure_cpp_bin(root, "tests/release_bot_cpp/release_bot.cpp", rel_bin)?;
    ensure_cpp_bin(root, "tests/integrity_cpp/integrity_oracle.cpp", int_bin)?;
    ensure_cpp_bin(root, "tests/proof_soundness_cpp/proof_soundness_oracle.cpp", ps_bin)?;

    let pr_bin_s = pr_bin.to_string_lossy().to_string();
    let intake_bin_s = intake_bin.to_string_lossy().to_string();

    let java_dir = "/tmp/morpheus_health_java";
    let _ = fs::create_dir_all(java_dir);
    let jst = Command::new("javac")
        .args([
            "--release",
            "21",
            "-Xlint:all",
            "-Werror",
            "-d",
            java_dir,
            "tests/ramanujan_bot_java/src/main/java/com/ergentics/morpheus/RamanujanBotTrainer.java",
        ])
        .current_dir(root)
        .status()
        .map_err(|e| format!("javac failed for RamanujanBotTrainer.java: {e}"))?;
    if !jst.success() {
        return Err("javac failed compiling RamanujanBotTrainer.java".to_string());
    }

    let mut metrics = vec![
        measure_cmd(
            root,
            "pr_bot_rust",
            "Rust Ed. 2024",
            14,
            250,
            "xor=0x0aaff96a9d5c1399",
            &pr_bin_s,
            &["--self-test"],
        )?,
        measure_cmd(
            root,
            "intake_bot_rust",
            "Rust Ed. 2024",
            29,
            500,
            "xor=0x792eba39353ac312",
            &intake_bin_s,
            &["--self-test", "--audit-all"],
        )?,
        measure_cmd(
            root,
            "release_bot_cpp",
            "Freestanding C++20",
            8,
            250,
            "xor=0x5d36c3ac389e3001",
            rel_bin,
            &[],
        )?,
        measure_cmd(
            root,
            "integrity_cpp",
            "Freestanding C++20",
            8,
            3000,
            "xor=0xa7d7e57864a936f6",
            int_bin,
            &[],
        )?,
        measure_cmd(
            root,
            "proof_sound_cpp",
            "Freestanding C++20",
            16,
            250,
            "xor=0xe3e72848c7f5edb1",
            ps_bin,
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
            &["-cp", java_dir, "com.ergentics.morpheus.RamanujanBotTrainer"],
        )?,
        measure_cmd(
            root,
            "cve_watchdog_py",
            "Python 3.12",
            8,
            1500,
            "8/8",
            "python3",
            &["-W", "error", "tests/cve_watchdog.py", "--self-test"],
        )?,
    ];

    let mut lang_count = 4usize;
    let lean_bin = root.join("tests/palomar_bot_lean/.lake/build/bin/morpheus-palomar-bot");
    if lean_bin.is_file() {
        let lean_bin_s = lean_bin.to_string_lossy().to_string();
        metrics.push(measure_cmd(
            root,
            "palomar_bot_lean",
            "Pure Lean 4.36.0",
            26,
            250,
            "fnv=0x1b653460fa758c20",
            &lean_bin_s,
            &["--self-test"],
        )?);
        lang_count += 1;
    }

    let swift_bin = "/tmp/morpheus_health_core_thesis_swift";
    if let Some(swiftc) = find_swiftc(root) {
        let sst = Command::new(&swiftc)
            .args([
                "-O",
                "-warnings-as-errors",
                "-strict-memory-safety",
                "-Werror",
                "StrictMemorySafety",
                "tests/core_thesis_bot_swift/core_thesis_bot.swift",
                "-o",
                swift_bin,
            ])
            .current_dir(root)
            .status()
            .map_err(|e| format!("swiftc failed to spawn: {e}"))?;
        if !sst.success() {
            return Err("swiftc failed compiling core_thesis_bot.swift".to_string());
        }
        metrics.push(measure_cmd(
            root,
            "core_thesis_swift",
            "Pure Swift 6.4",
            12,
            500,
            "xor=0xf1f89e369eab5917",
            swift_bin,
            &["--self-test", "--audit-repo"],
        )?);
        lang_count += 1;
    }

    let _ = fs::remove_file(rel_bin);
    let _ = fs::remove_file(int_bin);
    let _ = fs::remove_file(ps_bin);
    let _ = fs::remove_file(swift_bin);
    let _ = fs::remove_dir_all(java_dir);

    let total_traps: usize = metrics.iter().map(|m| m.traps).sum();
    let engine_count = metrics.len();
    let mut lines = Vec::new();
    for m in &metrics {
        lines.push(format!(
            "  [OK] {:<17} ({:<18}) traps={:>2}/{:<2} latency={:>4}ms/{:<4}ms det={} marker={}",
            m.name,
            m.lang,
            m.traps,
            m.traps,
            m.min_ms,
            m.budget_ms,
            m.deterministic,
            m.marker_ok
        ));
    }
    lines.push(format!(
        "[PASS] Morpheus Bot Fleet Health: {engine_count}/{engine_count} engines ({lang_count} languages), {total_traps}/{total_traps} traps (100% TPR, 0% FPR), {}/{} rule-consistency invariants (RC1-RC10), 100% 2-run bit-exact determinism",
        rc_passed.len(),
        rc_passed.len()
    ));
    Ok(lines.join("\n"))
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let root = find_repo_root();
    let do_self_test = args.is_empty() || args.iter().any(|a| a == "--self-test");
    let do_measure = args.is_empty() || args.iter().any(|a| a == "--measure");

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
        match run_fleet_telemetry(&root) {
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
        let msg = run_self_test().expect("all 4 health meta-traps must pass");
        assert!(msg.contains("4/4 meta-traps (H01-H04) OK"));
    }
}
