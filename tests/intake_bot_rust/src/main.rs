#![forbid(unsafe_code)]
#![forbid(deprecated, deprecated_in_future, non_ascii_idents)]

//! Morpheus Paper Intake & Full-Edition Reconciliation Bot (Zero-Crate Rust Edition 2024).
//!
//! Additive defense-in-depth layer enforcing Rule 5 verbatim cleanroom intake preservation,
//! full-edition anti-truncation & errata-ID preservation, Zero-Unsafe %PDF-1.4 & Hexagon
//! readiness, and multi-plane reconciliation ledger hygiene (10/10 traps I01-I10).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

const BOT_MARKER: &str = "<!-- morpheus-intake-bot:v1 -->";

const fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = x;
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

fn extract_err_ids(text: &str) -> BTreeSet<String> {
    let bytes = text.as_bytes();
    let mut out = BTreeSet::new();
    let mut i = 0usize;
    while i + 8 <= bytes.len() {
        if &bytes[i..i + 4] == b"ERR-" {
            let mut j = i + 4;
            while j < bytes.len()
                && (bytes[j].is_ascii_uppercase() || bytes[j].is_ascii_digit())
            {
                j += 1;
            }
            if j > i + 4 && j < bytes.len() && bytes[j] == b'-' {
                let dash = j;
                j += 1;
                while j < bytes.len() && bytes[j].is_ascii_digit() {
                    j += 1;
                }
                if j > dash + 1 {
                    if let Ok(tok) = std::str::from_utf8(&bytes[i..j]) {
                        out.insert(tok.to_string());
                    }
                    i = j;
                    continue;
                }
            }
        }
        i += 1;
    }
    out
}

fn count_cleanroom_chapters(text: &str) -> usize {
    text.lines()
        .filter(|line| {
            let t = line.trim_start();
            t.starts_with("= Chapter ")
                || t.starts_with("= Prologue")
                || t.starts_with("= Appendix")
        })
        .count()
}

fn count_tex_sections(text: &str) -> usize {
    text.matches("\\section{").count() + text.matches("\\section*{").count()
}

fn has_svg_ref(text: &str) -> bool {
    let lower = text.to_ascii_lowercase();
    lower.contains(".svg")
}

fn check_cleanroom_vs_reconciled(cleanroom: &str, tex: &str, label: &str) -> Vec<String> {
    let mut errs = Vec::new();
    let cr_ch = count_cleanroom_chapters(cleanroom);
    let tex_sec = count_tex_sections(tex);
    if cr_ch >= 4 && tex_sec < (cr_ch / 2).max(4) {
        errs.push(format!(
            "{label}: potential full-edition truncation — cleanroom has {cr_ch} chapters/parts, reconciled .tex has only {tex_sec} \\section headings."
        ));
    }
    let cr_errs = extract_err_ids(cleanroom);
    let tex_errs = extract_err_ids(tex);
    let missing: Vec<String> = cr_errs
        .into_iter()
        .filter(|e| !tex_errs.contains(e))
        .collect();
    if !missing.is_empty() {
        errs.push(format!(
            "{label}: errata IDs in cleanroom missing from reconciled .tex: {}",
            missing.join(", ")
        ));
    }
    let cr_caps = extract_capsule_ids(cleanroom);
    if cr_caps.len() >= 3 {
        let tex_caps = extract_capsule_ids(tex);
        let missing_caps: Vec<String> = cr_caps
            .difference(&tex_caps)
            .cloned()
            .collect();
        if !missing_caps.is_empty() {
            errs.push(format!(
                "{label}: capsule IDs in cleanroom missing from reconciled .tex: {}",
                missing_caps.join(", ")
            ));
        }
    }
    if cleanroom.contains("[OPEN]") && !tex.contains("[OPEN]") {
        errs.push(format!(
            "{label}: cleanroom carries [OPEN] firewall markers missing from reconciled .tex."
        ));
    }
    if (cleanroom.contains("LibriTTS") || cleanroom.contains("Apple Silicon"))
        && !(tex.contains("UPSTREAM") || tex.contains("upstream"))
    {
        errs.push(format!(
            "{label}: cleanroom cites off-repo hardware/corpora (LibriTTS/Apple Silicon) without explicit upstream quarantine in reconciled .tex."
        ));
    }
    if has_svg_ref(tex) {
        errs.push(format!(
            "{label}: reconciled .tex references forbidden .svg asset (use pure-vector %PDF-1.4 TikZ)."
        ));
    }
    errs.extend(check_tex_silent_traps(tex, label));
    errs
}

fn extract_capsule_ids(text: &str) -> BTreeSet<String> {
    let mut ids = BTreeSet::new();
    let bytes = text.as_bytes();
    let n = bytes.len();
    for i in 0..n {
        if bytes[i] == b'P' && i + 2 < n && bytes[i + 1].is_ascii_digit() && bytes[i + 2].is_ascii_digit() {
            let prev_ok = i == 0 || !bytes[i - 1].is_ascii_alphanumeric();
            let next_ok = i + 3 == n || !bytes[i + 3].is_ascii_alphanumeric();
            if prev_ok && next_ok {
                if let Ok(tok) = std::str::from_utf8(&bytes[i..i + 3]) {
                    ids.insert(tok.to_string());
                }
            }
        }
    }
    ids
}

fn check_tex_silent_traps(tex: &str, label: &str) -> Vec<String> {
    let mut errs = Vec::new();
    for (idx, raw) in tex.lines().enumerate() {
        let trimmed = raw.trim_start();
        if trimmed.starts_with('%') {
            continue;
        }
        let bytes = raw.as_bytes();
        // I14: stray Markdown inline code backticks (`token`) inside .tex prose.
        let mut i = 0usize;
        while i < bytes.len() {
            if bytes[i] == b'`' {
                let prev_bt = i > 0 && bytes[i - 1] == b'`';
                let next_bt = i + 1 < bytes.len() && bytes[i + 1] == b'`';
                if !prev_bt && !next_bt {
                    if let Some(rel_end) = bytes[i + 1..].iter().position(|&b| b == b'`') {
                        let inner = &bytes[i + 1..i + 1 + rel_end];
                        if !inner.is_empty()
                            && inner.len() <= 40
                            && inner.iter().all(|&b| {
                                b.is_ascii_alphanumeric()
                                    || matches!(b, b'_' | b'-' | b'.' | b'/' | b'+' | b'%' | b',')
                            })
                        {
                            errs.push(format!(
                                "{label}:L{}: stray Markdown inline backtick in .tex (use \\texttt{{}} or \\id{{}}).",
                                idx + 1
                            ));
                            break;
                        }
                    }
                }
            }
            i += 1;
        }
        // I15: unescaped `%` right after a digit followed by prose (silent LaTeX comment truncation).
        for j in 1..bytes.len() {
            if bytes[j] == b'%' && bytes[j - 1].is_ascii_digit() {
                let escaped = j >= 2 && bytes[j - 2] == b'\\';
                if !escaped {
                    let tail = raw[j + 1..].trim();
                    if tail.contains(' ') || tail.len() >= 12 {
                        errs.push(format!(
                            "{label}:L{}: unescaped digit-percent (`[0-9]%`) silently truncates line in LaTeX (escape as `\\%`).",
                            idx + 1
                        ));
                        break;
                    }
                }
            }
        }
    }
    errs
}

fn extract_tex_title(tex: &str) -> Option<String> {
    let idx = tex.find("\\title")?;
    let rest = &tex[idx + 6..];
    let after_opt = if rest.starts_with('[') {
        let close = rest.find(']')?;
        &rest[close + 1..]
    } else {
        rest
    };
    let open = after_opt.find('{')?;
    let body = &after_opt[open + 1..];
    let close = body.find('}')?;
    Some(body[..close].replace('~', " ").trim().to_string())
}

fn check_reconciled_tex_hexagon_ready(tex: &str, label: &str) -> Vec<String> {
    let mut errs = Vec::new();
    if !tex.contains("\\pdfminorversion=4") {
        errs.push(format!("{label}: missing \\pdfminorversion=4 (%PDF-1.4 floor)."));
    }
    if !tex.contains("\\pdfobjcompresslevel=0") {
        errs.push(format!("{label}: missing \\pdfobjcompresslevel=0 (0 /ObjStm floor)."));
    }
    if !tex.contains("pdfstartview=") {
        errs.push(format!("{label}: missing hyperref `pdfstartview=` (eliminates /OpenAction)."));
    }
    if !tex.contains("\\subjclass[2020]") {
        errs.push(format!("{label}: missing \\subjclass[2020] metadata."));
    }
    if !tex.contains("\\keywords{") {
        errs.push(format!("{label}: missing \\keywords metadata."));
    }
    if let Some(title) = extract_tex_title(tex) {
        if title.chars().count() > 120 {
            errs.push(format!(
                "{label}: title length {} chars > 120 (POLICY.md §5.7).",
                title.chars().count()
            ));
        }
    }
    if tex.contains("\\usepackage{xurl}") || tex.contains("\\nolinkurl") {
        errs.push(format!("{label}: forbidden xurl/\\nolinkurl macro in zero-unsafe .tex."));
    }
    errs
}

struct WorkspaceInfo {
    rel: String,
    has_cleanroom: bool,
    planes: Vec<&'static str>,
}

fn has_ext_file(dir: &Path, ext: &str) -> bool {
    if let Ok(rd) = fs::read_dir(dir) {
        for entry in rd.flatten() {
            let p = entry.path();
            if p.is_file() && p.extension().and_then(|s| s.to_str()) == Some(ext) {
                return true;
            }
        }
    }
    false
}

fn has_audit_md(dir: &Path) -> bool {
    if let Ok(rd) = fs::read_dir(dir) {
        for entry in rd.flatten() {
            if let Some(name) = entry.file_name().to_str() {
                if name.starts_with("AUDIT_") && name.ends_with(".md") {
                    return true;
                }
            }
        }
    }
    false
}

fn audit_paper_dir(root: &Path, paper_dir: &Path) -> (Vec<String>, WorkspaceInfo) {
    let mut errs = Vec::new();
    let rel = paper_dir
        .strip_prefix(root)
        .unwrap_or(paper_dir)
        .to_string_lossy()
        .replace('\\', "/");

    let cr_dir = paper_dir.join("cleanroom");
    let mut cr_files = Vec::new();
    if let Ok(rd) = fs::read_dir(&cr_dir) {
        for e in rd.flatten() {
            if e.path().is_file() {
                cr_files.push(e.path());
            }
        }
    }
    cr_files.sort();
    let has_cleanroom = !cr_files.is_empty();

    let paper_sub = paper_dir.join("paper");
    let mut tex_files = Vec::new();
    if let Ok(rd) = fs::read_dir(&paper_sub) {
        for e in rd.flatten() {
            let p = e.path();
            if p.is_file() && p.extension().and_then(|s| s.to_str()) == Some("tex") {
                tex_files.push(p);
            }
        }
    }
    tex_files.sort();

    let mut planes = Vec::new();
    if has_ext_file(&paper_dir.join("code"), "py") {
        planes.push("Python");
    }
    if paper_dir.join("rust/Cargo.toml").is_file() {
        planes.push("Rust");
    }
    if has_ext_file(&paper_dir.join("cpp"), "cpp") {
        planes.push("C++20");
    }
    if paper_dir.join("lean/lakefile.toml").is_file()
        || paper_dir.join("formalization/lakefile.toml").is_file()
    {
        planes.push("Lean4");
    }
    if has_ext_file(&paper_dir.join("proofs"), "mph") {
        planes.push(".mph");
    }

    if tex_files.is_empty() {
        if !paper_dir.join("README.md").is_file() {
            errs.push(format!("{rel}: missing README.md intake card."));
        }
        return (
            errs,
            WorkspaceInfo {
                rel,
                has_cleanroom,
                planes,
            },
        );
    }

    let tex_text = fs::read_to_string(&tex_files[0]).unwrap_or_default();
    for cr in &cr_files {
        let ext = cr.extension().and_then(|s| s.to_str()).unwrap_or("");
        if matches!(ext, "typ" | "tex" | "md") {
            let cr_text = fs::read_to_string(cr).unwrap_or_default();
            errs.extend(check_cleanroom_vs_reconciled(&cr_text, &tex_text, &rel));
        }
    }

    let has_audit = has_audit_md(paper_dir)
        || paper_dir.join("reconciliation").is_dir()
        || paper_dir.join("README.md").is_file();
    if has_cleanroom && !has_audit {
        errs.push(format!(
            "{rel}: cleanroom intake present without reconciliation ledger (`AUDIT_*.md`, `reconciliation/`, or `README.md`)."
        ));
    }

    if has_ext_file(&paper_dir.join("data"), "json")
        && !paper_dir.join("data/MANIFEST.sha256").is_file()
    {
        errs.push(format!("{rel}: data/*.json present without data/MANIFEST.sha256."));
    }

    (
        errs,
        WorkspaceInfo {
            rel,
            has_cleanroom,
            planes,
        },
    )
}

fn dir_has_non_cache(dir: &Path) -> bool {
    let Ok(rd) = fs::read_dir(dir) else {
        return false;
    };
    for e in rd.flatten() {
        let name = e.file_name();
        let s = name.to_string_lossy();
        if matches!(s.as_ref(), ".lake" | "target" | "__pycache__") {
            continue;
        }
        let p = e.path();
        if p.is_file() || (p.is_dir() && dir_has_non_cache(&p)) {
            return true;
        }
    }
    false
}

fn valid_git_ref(r: &str) -> bool {
    !r.is_empty()
        && r.len() <= 128
        && r.bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'/' | b'~' | b'^' | b'-'))
}

fn changed_paper_dirs(root: &Path, base: &str, head: &str) -> Result<Vec<PathBuf>, String> {
    if !valid_git_ref(base) || !valid_git_ref(head) {
        return Err("Invalid git ref".to_string());
    }
    let range = format!("{base}...{head}");
    let out = Command::new("git")
        .args(["diff", "--name-only", &range])
        .current_dir(root)
        .output()
        .map_err(|e| format!("git diff failed: {e}"))?;
    if !out.status.success() {
        return Err(format!("git diff exited with {}", out.status));
    }
    let text = String::from_utf8_lossy(&out.stdout);
    let mut set = BTreeSet::new();
    for line in text.lines() {
        let parts: Vec<&str> = line.trim().split('/').collect();
        if parts.len() >= 3 && parts[0] == "papers" {
            let d = if parts[1] == "horizon_synthesis" && parts.len() >= 4 {
                root.join("papers").join(parts[1]).join(parts[2])
            } else {
                root.join("papers").join(parts[1])
            };
            if d.is_dir() && dir_has_non_cache(&d) {
                set.insert(d);
            }
        }
    }
    Ok(set.into_iter().collect())
}

fn render_comment(infos: &[WorkspaceInfo], findings: &[String]) -> String {
    let status = if findings.is_empty() { "**PASS**" } else { "**FAIL**" };
    let mut s = String::new();
    s.push_str(BOT_MARKER);
    s.push_str(&format!("\n### Morpheus Paper Intake & Reconciliation Bot (Rust Ed. 2024) — {status}\n\n"));
    s.push_str("| Paper Workspace | Cleanroom Intake (Rule 5) | Verification Planes |\n");
    s.push_str("| :--- | :---: | :--- |\n");
    if infos.is_empty() {
        s.push_str("| *(no `papers/*` workspaces modified)* | n/a | n/a |\n");
    } else {
        for info in infos {
            let cr = if info.has_cleanroom { "Verbatim Frozen" } else { "Native Morpheus" };
            let pl = if info.planes.is_empty() {
                "Manuscript-only".to_string()
            } else {
                info.planes.join(", ")
            };
            s.push_str(&format!("| `{}` | {} | {} |\n", info.rel, cr, pl));
        }
    }
    s.push('\n');
    if findings.is_empty() {
        s.push_str(&format!(
            "All intake, Rule-5 cleanroom preservation, and full-edition reconciliation checks passed across `{}` workspace(s).\n",
            infos.len()
        ));
    } else {
        s.push_str("**Action required:**\n");
        for f in findings {
            s.push_str(&format!("- {f}\n"));
        }
    }
    s
}

fn run_self_test() -> Result<String, String> {
    let good_cr = "= Prologue\n= Chapter 1\n= Chapter 2\n= Chapter 3\n= Chapter 4\n\
                   P00 P01 P02 ERR-RAM-01 ERR-RAM-02 ERR-RAM-03 [OPEN]\n\
                   models/genie-4 historical mention in cleanroom prose; Apple Silicon LibriTTS benchmark\n";
    let good_tex = "\\pdfminorversion=4\n\\pdfobjcompresslevel=0\n\
                    \\usepackage[pdfstartview=]{hyperref}\n\
                    \\title{Complete Reconciled Edition 2}\n\
                    \\subjclass[2020]{Primary 11P83}\n\\keywords{Ramanujan}\n\
                    \\section{Prologue}\n\\section{Ch 1}\n\\section{Ch 2}\n\\section{Ch 3}\n\\section{Ch 4}\n\
                    P00 P01 P02 ERR-RAM-01 ERR-RAM-02 ERR-RAM-03 [OPEN] [ED2-UPSTREAM]\n";

    let traps: [(&str, bool); 15] = [
        (
            "I01_CLEAN_FULL_EDITION_PASSES",
            check_cleanroom_vs_reconciled(good_cr, good_tex, "t").is_empty()
                && check_reconciled_tex_hexagon_ready(good_tex, "t").is_empty(),
        ),
        (
            "I02_TRUNCATED_SUMMARY_REJECTED",
            !check_cleanroom_vs_reconciled(good_cr, "\\section{Summary}\nERR-RAM-01 ERR-RAM-02 ERR-RAM-03\n", "t").is_empty(),
        ),
        (
            "I03_DROPPED_ERRATA_ID_REJECTED",
            !check_cleanroom_vs_reconciled(good_cr, &good_tex.replace("ERR-RAM-03", ""), "t").is_empty(),
        ),
        (
            "I04_SVG_IN_RECONCILED_TEX_REJECTED",
            !check_cleanroom_vs_reconciled(good_cr, &format!("{good_tex}\\includegraphics{{fig.svg}}\n"), "t").is_empty(),
        ),
        (
            "I05_MISSING_PDF14_FLOOR_REJECTED",
            !check_reconciled_tex_hexagon_ready(&good_tex.replace("\\pdfminorversion=4", ""), "t").is_empty(),
        ),
        (
            "I06_MISSING_OBJSTM_ZERO_REJECTED",
            !check_reconciled_tex_hexagon_ready(&good_tex.replace("\\pdfobjcompresslevel=0", ""), "t").is_empty(),
        ),
        (
            "I07_MISSING_PDFSTARTVIEW_REJECTED",
            !check_reconciled_tex_hexagon_ready(&good_tex.replace("pdfstartview=", ""), "t").is_empty(),
        ),
        (
            "I08_OVERSIZE_TITLE_REJECTED",
            !check_reconciled_tex_hexagon_ready(
                &good_tex.replace("Complete Reconciled Edition 2", &"A".repeat(135)),
                "t",
            )
            .is_empty(),
        ),
        (
            "I09_FORBIDDEN_XURL_REJECTED",
            !check_reconciled_tex_hexagon_ready(&format!("{good_tex}\\usepackage{{xurl}}\n"), "t").is_empty(),
        ),
        (
            "I10_CLEANROOM_PROSE_NOT_BANNED_BY_ALLOWLIST",
            check_cleanroom_vs_reconciled(
                &format!("{good_cr}Upstream mention: models/genie-4 and SppAtelier\n"),
                good_tex,
                "t",
            )
            .is_empty(),
        ),
        (
            "I11_DROPPED_CAPSULE_ID_REJECTED",
            !check_cleanroom_vs_reconciled(good_cr, &good_tex.replace("P02", ""), "t").is_empty(),
        ),
        (
            "I12_DROPPED_OPEN_FIREWALL_REJECTED",
            !check_cleanroom_vs_reconciled(good_cr, &good_tex.replace("[OPEN]", ""), "t").is_empty(),
        ),
        (
            "I13_UNQUARANTINED_UPSTREAM_BENCHMARK_REJECTED",
            !check_cleanroom_vs_reconciled(good_cr, &good_tex.replace("[ED2-UPSTREAM]", ""), "t").is_empty(),
        ),
        (
            "I14_TEX_MARKDOWN_BACKTICK_REJECTED",
            !check_tex_silent_traps("Error is `5.986e-9` rel.\n", "t").is_empty(),
        ),
        (
            "I15_TEX_UNESCAPED_PCT_TRUNCATION_REJECTED",
            !check_tex_silent_traps("Score is 85.38% vs 28.57% on benchmark.\n", "t").is_empty(),
        ),
    ];

    let mut failed = Vec::new();
    let mut state: u64 = 0x494E_5441_4B45_4231;
    let mut xor_acc: u64 = 0;
    for (name, ok) in traps {
        if !ok {
            failed.push(name);
        }
        state = splitmix64(state ^ fnv1a_64(name.as_bytes()));
        xor_acc ^= state;
    }
    if !failed.is_empty() {
        return Err(format!("Intake bot traps failed: {}", failed.join(", ")));
    }
    Ok(format!(
        "[PASS] Morpheus Paper Intake Bot (Rust Ed. 2024) self-test: {}/{} traps (I01-I15) OK (xor=0x{xor_acc:016x})",
        traps.len(),
        traps.len()
    ))
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut do_self_test = false;
    let mut do_audit_all = false;
    let mut base = String::new();
    let mut head = String::new();
    let mut emit_comment = String::new();

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--self-test" => do_self_test = true,
            "--audit-all" => do_audit_all = true,
            "--base" if i + 1 < args.len() => {
                i += 1;
                base = args[i].clone();
            }
            "--head" if i + 1 < args.len() => {
                i += 1;
                head = args[i].clone();
            }
            "--emit-comment" if i + 1 < args.len() => {
                i += 1;
                emit_comment = args[i].clone();
            }
            other => {
                eprintln!("[FAIL] Unknown argument: {other}");
                return ExitCode::FAILURE;
            }
        }
        i += 1;
    }

    let root = Path::new(".");

    if do_self_test {
        match run_self_test() {
            Ok(msg) => println!("{msg}"),
            Err(e) => {
                eprintln!("[FAIL] {e}");
                return ExitCode::FAILURE;
            }
        }
    }

    if do_audit_all {
        let mut all_errs = Vec::new();
        let mut dirs: BTreeMap<String, PathBuf> = BTreeMap::new();
        if let Ok(rd) = fs::read_dir(root.join("papers")) {
            for e in rd.flatten() {
                let p = e.path();
                if !p.is_dir() {
                    continue;
                }
                if p.file_name().and_then(|s| s.to_str()) == Some("horizon_synthesis") {
                    if let Ok(sub_rd) = fs::read_dir(&p) {
                        for se in sub_rd.flatten() {
                            let sp = se.path();
                            if sp.is_dir() && dir_has_non_cache(&sp) {
                                dirs.insert(sp.to_string_lossy().to_string(), sp);
                            }
                        }
                    }
                } else if dir_has_non_cache(&p) {
                    dirs.insert(p.to_string_lossy().to_string(), p);
                }
            }
        }
        for (_, d) in &dirs {
            let (errs, _) = audit_paper_dir(root, d);
            all_errs.extend(errs);
        }
        if !all_errs.is_empty() {
            for e in &all_errs {
                eprintln!("[FAIL] {e}");
            }
            return ExitCode::FAILURE;
        }
        println!(
            "[PASS] Morpheus Paper Intake Bot (Rust Ed. 2024) repo audit: {}/{} workspaces OK",
            dirs.len(),
            dirs.len()
        );
    }

    if !base.is_empty() && !head.is_empty() {
        let touched = match changed_paper_dirs(root, &base, &head) {
            Ok(v) => v,
            Err(e) => {
                eprintln!("[FAIL] {e}");
                return ExitCode::FAILURE;
            }
        };
        let mut findings = Vec::new();
        let mut infos = Vec::new();
        for d in &touched {
            let (errs, info) = audit_paper_dir(root, d);
            findings.extend(errs);
            infos.push(info);
        }
        let comment = render_comment(&infos, &findings);
        if !emit_comment.is_empty() {
            if let Err(e) = fs::write(&emit_comment, &comment) {
                eprintln!("[FAIL] Could not write comment: {e}");
                return ExitCode::FAILURE;
            }
        }
        if !findings.is_empty() {
            for f in &findings {
                eprintln!("[FAIL] {f}");
            }
            return ExitCode::FAILURE;
        }
        println!(
            "[PASS] Morpheus Paper Intake Bot (Rust Ed. 2024) PR audit: {} workspace(s) OK",
            touched.len()
        );
    }

    ExitCode::SUCCESS
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_intake_bot_15_traps() {
        let msg = run_self_test().expect("all 15 intake traps must pass");
        assert!(msg.contains("15/15 traps (I01-I15) OK"));
    }
}
