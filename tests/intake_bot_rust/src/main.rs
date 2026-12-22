// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// SPDX-License-Identifier: MIT OR Apache-2.0
#![forbid(unsafe_code)]
#![forbid(deprecated, deprecated_in_future, non_ascii_idents)]

//! Morpheus Paper Intake & Full-Edition Reconciliation Bot (Zero-Crate Rust Edition 2024).
//!
//! Additive defense-in-depth layer enforcing Rule 5 verbatim cleanroom intake preservation,
//! full-edition anti-truncation & errata-ID preservation, Zero-Unsafe %PDF-1.4 & page-density
//! layout hygiene, TikZ figure box-overflow & caption-width hygiene, Hexagon pdfLaTeX/MathJax
//! abstract & no-Lean rules, TeX Live 2025 safe-PDF rules (`\pdfinfo`+`hyperref` dup-key ban &
//! `microtype[expansion=false]`), APA/PRISMA 2020 & Palomar verification integration, companion
//! `.typ` zero-license-bleed & `Ergentics, LLC` rights retention, scholarly lexical consistency,
//! bibliography recency, and [OPEN] frontier citation coverage (31/31 traps I01-I31).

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
        && !tex.to_ascii_lowercase().contains("upstream")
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
        // Strip trailing unescaped LaTeX comment before scanning commands on this line.
        let active = strip_tex_comment(raw);
        // I16a: mid-body \clearpage or \newpage causes nearly-blank sparse spillover pages.
        if contains_tex_cmd(active, "\\clearpage") || contains_tex_cmd(active, "\\newpage") {
            errs.push(format!(
                "{label}:L{}: hardcoded \\clearpage/\\newpage forbidden in reconciled .tex (causes nearly-blank spillover pages; let TeX float naturally).",
                idx + 1
            ));
        }
        let bytes = active.as_bytes();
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
        let raw_bytes = raw.as_bytes();
        for j in 1..raw_bytes.len() {
            if raw_bytes[j] == b'%' && raw_bytes[j - 1].is_ascii_digit() {
                let escaped = j >= 2 && raw_bytes[j - 2] == b'\\';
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
    errs.extend(check_prose_lexical_cleanliness(tex, true, label));
    errs.extend(check_open_table_citations(tex, label));
    errs
}

fn strip_tex_comment(line: &str) -> &str {
    let bytes = line.as_bytes();
    for i in 0..bytes.len() {
        if bytes[i] == b'%' {
            let mut backslashes = 0usize;
            let mut k = i;
            while k > 0 && bytes[k - 1] == b'\\' {
                backslashes += 1;
                k -= 1;
            }
            if backslashes % 2 == 0 {
                return &line[..i];
            }
        }
    }
    line
}

fn contains_tex_cmd(haystack: &str, cmd: &str) -> bool {
    let hb = haystack.as_bytes();
    let cb = cmd.as_bytes();
    if cb.is_empty() || hb.len() < cb.len() {
        return false;
    }
    let mut i = 0usize;
    while i + cb.len() <= hb.len() {
        if &hb[i..i + cb.len()] == cb {
            let next_alpha = i + cb.len() < hb.len() && hb[i + cb.len()].is_ascii_alphabetic();
            if !next_alpha {
                return true;
            }
        }
        i += 1;
    }
    false
}

fn has_long_hex_literal(text: &str) -> bool {
    let b = text.as_bytes();
    let mut i = 0usize;
    while i + 10 <= b.len() {
        if b[i] == b'0' && (b[i + 1] == b'x' || b[i + 1] == b'X') {
            let mut j = i + 2;
            while j < b.len() && b[j].is_ascii_hexdigit() {
                j += 1;
            }
            if j - (i + 2) >= 8 {
                return true;
            }
            i = j;
            continue;
        }
        i += 1;
    }
    false
}

/// I17: Scholarly Four-Move Abstract must be free of internal repo/CI/PRNG/compiler jargon (POLICY.md §5.7).
fn check_abstract_editorial_hygiene(tex: &str, label: &str) -> Vec<String> {
    let mut errs = Vec::new();
    let Some(start) = tex.find("\\begin{abstract}") else {
        return errs;
    };
    let rest = &tex[start + "\\begin{abstract}".len()..];
    let Some(end) = rest.find("\\end{abstract}") else {
        return errs;
    };
    let mut clean_lines = Vec::new();
    for raw in rest[..end].lines() {
        let t = raw.trim_start();
        if !t.starts_with('%') {
            clean_lines.push(strip_tex_comment(raw));
        }
    }
    let abstract_body = clean_lines.join("\n");
    let forbidden_abstract_tokens = [
        "SplitMix64",
        "sorryAx",
        "ofReduceBool",
        "S11_MODEL_ALLOWLIST",
        "L3_Kernel",
        "Morpheus Gate",
        "[HIST-PRIMARY]",
        "[MODERN-LIFT]",
        "[KERNEL-CERT]",
        "[ED2-UPSTREAM]",
        "[ERRATA]",
        "-DwarningAsError",
        "-DautoImplicit",
        "ERR-",
        "NEG-",
    ];
    for tok in forbidden_abstract_tokens {
        if abstract_body.contains(tok) {
            errs.push(format!(
                "{label}: scholarly abstract contains self-referential repo/CI jargon `{tok}` (POLICY.md §5.7 requires clean mathematical prose)."
            ));
        }
    }
    if has_long_hex_literal(&abstract_body) {
        errs.push(format!(
            "{label}: scholarly abstract contains raw hexadecimal seed/hash literal (`0x...`); move reproducibility telemetry to Appendix."
        ));
    }
    errs
}

/// I21: Standalone TikZ figures must enforce %PDF-1.4, avoid hardcoded rounded-corner
/// `\draw ... rectangle` text cards (silent overflow without LaTeX warnings), and constrain
/// wide multi-line caption nodes with `text width=` or styled `draw=` borders.
fn check_tikz_figure_hygiene(tikz: &str, label: &str) -> Vec<String> {
    let mut errs = Vec::new();
    if !tikz.contains("\\begin{tikzpicture}") {
        return errs;
    }
    if !tikz.contains("\\pdfminorversion=4") || !tikz.contains("\\pdfobjcompresslevel=0") {
        errs.push(format!(
            "{label}: standalone TikZ figure missing \\pdfminorversion=4 and \\pdfobjcompresslevel=0 (%PDF-1.4 floor)."
        ));
    }

    let mut active_lines: Vec<String> = Vec::new();
    for (idx, raw) in tikz.lines().enumerate() {
        let trimmed = raw.trim_start();
        if trimmed.starts_with('%') {
            continue;
        }
        let active = strip_tex_comment(raw);
        active_lines.push(active.to_string());
        if active.contains("\\draw[")
            && active.contains("rounded corners")
            && active.contains("rectangle")
        {
            errs.push(format!(
                "{label}:L{}: hardcoded \\draw[...rounded corners...] rectangle risks silent TikZ text overflow (use styled \\node[draw=..., rounded corners=..., inner sep=..., text width=...] or fit).",
                idx + 1
            ));
        }
    }

    let joined = active_lines.join("\n");
    let mut rest = joined.as_str();
    while let Some(pos) = rest.find("\\node[") {
        let after = &rest[pos + 6..];
        let Some(stmt_end) = after.find(';') else {
            break;
        };
        let stmt = &after[..stmt_end];
        if let Some(opt_end) = stmt.find(']') {
            let opts = &stmt[..opt_end];
            let tail = &stmt[opt_end + 1..];
            if opts.contains("align=")
                && !opts.contains("text width")
                && !opts.contains("draw")
                && !opts.contains("fit=")
            {
                if let Some(body_open) = tail.find('{') {
                    let body = &tail[body_open + 1..];
                    if body.contains("\\\\") {
                        let max_seg = body
                            .split("\\\\")
                            .map(|seg| seg.trim().chars().count())
                            .max()
                            .unwrap_or(0);
                        if max_seg >= 52 {
                            errs.push(format!(
                                "{label}: unconstrained multi-line TikZ \\node ({max_seg} chars >= 52) lacks `text width=` or `draw=` (risks adjacent bracket/label collision)."
                            ));
                        }
                    }
                }
            }
        }
        rest = &after[stmt_end + 1..];
    }
    errs
}

fn extract_preamble_custom_macros(tex: &str) -> Vec<String> {
    let preamble = tex.split("\\begin{document}").next().unwrap_or("");
    let mut macros = BTreeSet::new();
    let prefixes = [
        "\\newcommand*",
        "\\newcommand",
        "\\renewcommand*",
        "\\renewcommand",
        "\\DeclareMathOperator*",
        "\\DeclareMathOperator",
    ];
    for raw in preamble.lines() {
        let trimmed = raw.trim_start();
        if trimmed.starts_with('%') {
            continue;
        }
        let active = strip_tex_comment(raw);
        for pref in prefixes {
            let mut scan = active;
            while let Some(p) = scan.find(pref) {
                let mut tail = scan[p + pref.len()..].trim_start();
                if let Some(stripped) = tail.strip_prefix('{') {
                    tail = stripped.trim_start();
                }
                if tail.starts_with('\\') {
                    let bytes = tail.as_bytes();
                    let mut k = 1usize;
                    while k < bytes.len() && bytes[k].is_ascii_alphabetic() {
                        k += 1;
                    }
                    if k > 1 {
                        macros.insert(tail[..k].to_string());
                    }
                }
                scan = &scan[p + pref.len()..];
            }
        }
    }
    macros.into_iter().collect()
}

/// I22: POLICY.md §5.7 & Hexagon abstract web-form rules — word count <= 250 and zero
/// custom preamble macros inside `\begin{abstract}...\end{abstract}` (Hexagon MathJax has
/// no access to macros defined in the .tex preamble).
fn check_abstract_hexagon_ready(tex: &str, label: &str) -> Vec<String> {
    let mut errs = Vec::new();
    let Some(start) = tex.find("\\begin{abstract}") else {
        return errs;
    };
    let rest = &tex[start + "\\begin{abstract}".len()..];
    let Some(end) = rest.find("\\end{abstract}") else {
        return errs;
    };
    let mut clean_lines = Vec::new();
    for raw in rest[..end].lines() {
        let t = raw.trim_start();
        if !t.starts_with('%') {
            clean_lines.push(strip_tex_comment(raw));
        }
    }
    let abstract_body = clean_lines.join("\n");
    let word_count = abstract_body.split_whitespace().count();
    if word_count > 250 {
        errs.push(format!(
            "{label}: abstract has {word_count} words > 250 ceiling (POLICY.md §5.7)."
        ));
    }
    for mc in extract_preamble_custom_macros(tex) {
        if contains_tex_cmd(&abstract_body, &mc) {
            errs.push(format!(
                "{label}: abstract invokes custom preamble macro `{mc}` (Hexagon MathJax abstract does not load TeX preamble macros; expand inline)."
            ));
        }
    }
    errs
}

/// I23: Hexagon Math accepts pdfLaTeX sources only; reject unguarded LuaLaTeX/XeLaTeX
/// fontspec/luacode/directlua primitives outside `\ifLuaTeX`/`\ifXeTeX` engine branches.
fn check_hexagon_pdflatex_only(tex: &str, label: &str) -> Vec<String> {
    let mut errs = Vec::new();
    let luatex_tokens = [
        "\\usepackage{fontspec}",
        "\\usepackage{luacode}",
        "\\usepackage{unicode-math}",
        "\\directlua",
        "\\setmainfont",
        "\\setsansfont",
        "\\setmonofont",
    ];
    let mut guard_depth = 0usize;
    let mut in_pdf_else = false;
    let mut pdf_if_depth = 0usize;
    for (idx, raw) in tex.lines().enumerate() {
        let trimmed = raw.trim_start();
        if trimmed.starts_with('%') {
            continue;
        }
        let active = strip_tex_comment(raw);
        if contains_tex_cmd(active, "\\ifLuaTeX") || contains_tex_cmd(active, "\\ifXeTeX") {
            guard_depth += 1;
        } else if contains_tex_cmd(active, "\\ifPDFTeX") {
            pdf_if_depth += 1;
        }
        if contains_tex_cmd(active, "\\else") && pdf_if_depth > 0 {
            in_pdf_else = true;
        }
        let guarded = guard_depth > 0 || in_pdf_else;
        let is_directlua_probe = active.contains("\\ifdefined\\directlua");
        if !guarded {
            for tok in luatex_tokens {
                if tok == "\\directlua" && is_directlua_probe && !active.contains("\\directlua{") {
                    continue;
                }
                if active.contains(tok) {
                    errs.push(format!(
                        "{label}:L{}: unguarded LuaTeX/XeTeX directive `{tok}` forbidden (Hexagon accepts pdfLaTeX sources only).",
                        idx + 1
                    ));
                }
            }
        }
        if contains_tex_cmd(active, "\\fi") {
            if guard_depth > 0 {
                guard_depth -= 1;
            } else if pdf_if_depth > 0 {
                pdf_if_depth -= 1;
                if pdf_if_depth == 0 {
                    in_pdf_else = false;
                }
            }
        }
    }
    errs
}

/// I24: Hexagon rejects formalization code (`.lean`) embedded in TeX source submissions
/// (formalizations must be linked externally to an allowlisted host).
fn check_no_embedded_lean_in_tex(tex: &str, label: &str) -> Vec<String> {
    let mut errs = Vec::new();
    let cmds = ["\\input{", "\\include{", "\\lstinputlisting", "\\verbatiminput{"];
    for (idx, raw) in tex.lines().enumerate() {
        let trimmed = raw.trim_start();
        if trimmed.starts_with('%') {
            continue;
        }
        let active = strip_tex_comment(raw);
        let lower = active.to_ascii_lowercase();
        for cmd in cmds {
            if let Some(pos) = lower.find(cmd) {
                let tail = &lower[pos + cmd.len()..];
                if let Some(brace_open) = if cmd.ends_with('{') { Some(0) } else { tail.find('{').map(|k| k + 1) } {
                    let inner = &tail[brace_open..];
                    if let Some(close) = inner.find('}') {
                        let path = inner[..close].trim();
                        if path.ends_with(".lean") {
                            errs.push(format!(
                                "{label}:L{}: TeX source embeds Lean formalization file `{path}` (Hexagon forbids Lean code in TeX submissions; link via Formalization section).",
                                idx + 1
                            ));
                        }
                    }
                }
            }
        }
    }
    errs
}

/// I25: `\pdfinfo{...}` alongside `hyperref` injects duplicate `/Creator` or `/Producer` keys
/// into the PDF `/Info` dictionary (ISO 32000-1 §7.3.7), which Hexagon's TeX Live 2025 safe-PDF
/// sanitizer rejects (`Hexagon could not prepare a safe preview PDF from this output`).
fn check_pdfinfo_hyperref_collision(tex: &str, label: &str) -> Vec<String> {
    let mut errs = Vec::new();
    let mut has_hyperref = false;
    let mut pdfinfo_lines: Vec<usize> = Vec::new();
    for (idx, raw) in tex.lines().enumerate() {
        let trimmed = raw.trim_start();
        if trimmed.starts_with('%') {
            continue;
        }
        let active = strip_tex_comment(raw);
        if active.contains("\\usepackage") && active.contains("hyperref") {
            has_hyperref = true;
        }
        if active.contains("\\pdfinfo{") || active.contains("\\pdfinfo {") {
            pdfinfo_lines.push(idx + 1);
        }
    }
    if has_hyperref {
        for ln in pdfinfo_lines {
            errs.push(format!(
                "{label}:L{ln}: \\pdfinfo{{...}} combined with hyperref injects ISO 32000-1 duplicate /Creator or /Producer keys (rejected by Hexagon safe-PDF sanitizer); remove \\pdfinfo."
            ));
        }
    }
    errs
}

/// I26: Bare `\usepackage{microtype}` (without `expansion=false`) triggers TeX Live 2025
/// `pdfTeX warning (font expansion): font should be expanded before its first use`.
fn check_microtype_expansion_false(tex: &str, label: &str) -> Vec<String> {
    let mut errs = Vec::new();
    for (idx, raw) in tex.lines().enumerate() {
        let trimmed = raw.trim_start();
        if trimmed.starts_with('%') {
            continue;
        }
        let active = strip_tex_comment(raw);
        if active.contains("\\usepackage") && active.contains("{microtype}") {
            if !active.contains("expansion=false") {
                errs.push(format!(
                    "{label}:L{}: \\usepackage{{microtype}} without [expansion=false] triggers TeX Live 2025 font-expansion warning.",
                    idx + 1
                ));
            }
        }
    }
    errs
}

/// I18: Narrative prose must use clean mathematical/historical lexicon without raw internal bracket tags or CI telemetry flags.
fn check_prose_lexical_cleanliness(tex: &str, strict_compiler_flags: bool, label: &str) -> Vec<String> {
    let mut errs = Vec::new();
    let universal_tokens = [
        "[HIST-PRIMARY]",
        "[MODERN-LIFT]",
        "[KERNEL-CERT]",
        "[ED2-UPSTREAM]",
        "[ERRATA]",
        "Morpheus Gate",
        "S11_MODEL_ALLOWLIST",
        "0 banned ELF64",
    ];
    let compiler_tokens = ["-DwarningAsError=true", "-DautoImplicit=false"];
    for (idx, raw) in tex.lines().enumerate() {
        let trimmed = raw.trim_start();
        if trimmed.starts_with('%') {
            continue;
        }
        let active = strip_tex_comment(raw);
        for tok in universal_tokens {
            if active.contains(tok) {
                errs.push(format!(
                    "{label}:L{}: self-referential internal tag/CI jargon `{tok}` in manuscript prose (use natural scholarly terminology).",
                    idx + 1
                ));
            }
        }
        if strict_compiler_flags {
            for tok in compiler_tokens {
                if active.contains(tok) {
                    errs.push(format!(
                        "{label}:L{}: self-referential compiler flag `{tok}` in manuscript prose (use natural scholarly terminology).",
                        idx + 1
                    ));
                }
            }
        }
    }
    errs
}

/// I20: Every LaTeX table row carrying an `[OPEN]` marker must anchor the open frontier with an explicit `\cite`/`\citep`/`\citet`.
fn check_open_table_citations(tex: &str, label: &str) -> Vec<String> {
    let mut errs = Vec::new();
    for (idx, raw) in tex.lines().enumerate() {
        let trimmed = raw.trim_start();
        if trimmed.starts_with('%') {
            continue;
        }
        let active = strip_tex_comment(raw);
        let has_cite = active.contains("\\cite{")
            || active.contains("\\citep{")
            || active.contains("\\citet{")
            || active.contains("\\citealp{")
            || active.contains("\\cite[")
            || active.contains("\\citep[")
            || active.contains("\\citet[");
        if active.contains('&') && active.contains("[OPEN]") && !has_cite {
            errs.push(format!(
                "{label}:L{}: table row marks problem `[OPEN]` without an explicit `\\cite`/`\\citep`/`\\citet` literature anchor.",
                idx + 1
            ));
        }
    }
    errs
}

/// I19: Parse BibTeX entries and `year = {YYYY}` fields to enforce contemporary literature recency.
fn check_bib_recency(bib: &str, label: &str) -> Vec<String> {
    let mut errs = Vec::new();
    let mut entry_count = 0usize;
    let mut years = Vec::new();
    for raw in bib.lines() {
        let t = raw.trim_start();
        if t.starts_with('%') {
            continue;
        }
        if t.starts_with('@') && t.contains('{') {
            let lower = t.to_ascii_lowercase();
            if !lower.starts_with("@comment") && !lower.starts_with("@preamble") && !lower.starts_with("@string") {
                entry_count += 1;
            }
        }
        let lower = t.to_ascii_lowercase();
        if let Some(pos) = lower.find("year") {
            let after = &t[pos + 4..].trim_start();
            if let Some(eq_rest) = after.strip_prefix('=') {
                let digits: String = eq_rest
                    .chars()
                    .skip_while(|c| !c.is_ascii_digit())
                    .take_while(|c| c.is_ascii_digit())
                    .collect();
                if digits.len() == 4 {
                    if let Ok(yr) = digits.parse::<u32>() {
                        if (1500..=2100).contains(&yr) {
                            years.push(yr);
                        }
                    }
                }
            }
        }
    }
    if entry_count < 10 {
        errs.push(format!(
            "{label}: bibliography has only {entry_count} entries (minimum 10 curated references required)."
        ));
        return errs;
    }
    let max_year = years.iter().copied().max().unwrap_or(0);
    let modern_2020 = years.iter().filter(|&&y| y >= 2020).count();
    let min_modern = if entry_count >= 25 { 3 } else { 2 };
    if max_year < 2022 || modern_2020 < min_modern {
        errs.push(format!(
            "{label}: stale bibliography recency (entries={entry_count}, max_year={max_year}, count>=2020 is {modern_2020} < {min_modern}; include contemporary 2020-2026 literature)."
        ));
    }
    errs
}

fn find_subslice(hay: &[u8], needle: &[u8]) -> Option<usize> {
    if needle.is_empty() || hay.len() < needle.len() {
        return None;
    }
    hay.windows(needle.len()).position(|w| w == needle)
}

fn parse_leading_usize(bytes: &[u8]) -> Option<(usize, usize)> {
    let mut i = 0usize;
    while i < bytes.len() && matches!(bytes[i], b' ' | b'\t' | b'\r' | b'\n') {
        i += 1;
    }
    let start = i;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        i += 1;
    }
    if i == start {
        return None;
    }
    let val = std::str::from_utf8(&bytes[start..i]).ok()?.parse::<usize>().ok()?;
    Some((val, i))
}

/// Extract uncompressed `%PDF-1.4` `/Type /Page` content stream byte lengths in pure safe Rust.
fn extract_pdf_page_stream_lengths(pdf: &[u8]) -> Vec<usize> {
    let mut objs: BTreeMap<usize, &[u8]> = BTreeMap::new();
    let mut i = 0usize;
    while i < pdf.len() {
        let line_start = i == 0 || matches!(pdf[i - 1], b'\n' | b'\r');
        if line_start && pdf[i].is_ascii_digit() {
            if let Some((oid, used1)) = parse_leading_usize(&pdf[i..]) {
                let after_id = &pdf[i + used1..];
                if let Some((gen_num, used2)) = parse_leading_usize(after_id) {
                    let after_gen = &after_id[used2..];
                    let mut k = 0usize;
                    while k < after_gen.len() && matches!(after_gen[k], b' ' | b'\t') {
                        k += 1;
                    }
                    if gen_num == 0 && after_gen[k..].starts_with(b"obj") {
                        let body_start = i + used1 + used2 + k + 3;
                        if let Some(rel_end) = find_subslice(&pdf[body_start..], b"endobj") {
                            objs.insert(oid, &pdf[body_start..body_start + rel_end]);
                            i = body_start + rel_end + 6;
                            continue;
                        }
                    }
                }
            }
        }
        i += 1;
    }

    let resolve_stream_len = |cid: usize| -> usize {
        let Some(cbody) = objs.get(&cid) else {
            return 0;
        };
        let Some(pos) = find_subslice(cbody, b"/Length") else {
            return 0;
        };
        let rest = &cbody[pos + 7..];
        let Some((first_num, used)) = parse_leading_usize(rest) else {
            return 0;
        };
        if let Some((gen_num, used2)) = parse_leading_usize(&rest[used..]) {
            let tail = &rest[used + used2..];
            let mut k = 0usize;
            while k < tail.len() && matches!(tail[k], b' ' | b'\t') {
                k += 1;
            }
            if gen_num == 0 && tail.get(k) == Some(&b'R') {
                if let Some(lbody) = objs.get(&first_num) {
                    return parse_leading_usize(lbody).map(|(v, _)| v).unwrap_or(0);
                }
            }
        }
        first_num
    };

    let mut page_lens = Vec::new();
    for (&_oid, &body) in &objs {
        // Match `/Type /Page` (and not `/Type /Pages`).
        let mut is_page = false;
        let mut search = body;
        while let Some(p) = find_subslice(search, b"/Type") {
            let after_type = &search[p + 5..];
            let mut k = 0usize;
            while k < after_type.len() && matches!(after_type[k], b' ' | b'\t' | b'\r' | b'\n') {
                k += 1;
            }
            if after_type[k..].starts_with(b"/Page") {
                let next = after_type.get(k + 5).copied().unwrap_or(b' ');
                if !next.is_ascii_alphabetic() {
                    is_page = true;
                    break;
                }
            }
            search = &after_type[k..];
        }
        if !is_page {
            continue;
        }
        if let Some(cpos) = find_subslice(body, b"/Contents") {
            let mut rest = &body[cpos + 9..];
            while !rest.is_empty() && matches!(rest[0], b' ' | b'\t' | b'\r' | b'\n') {
                rest = &rest[1..];
            }
            if rest.first() == Some(&b'[') {
                if let Some(close) = find_subslice(&rest[1..], b"]") {
                    let arr = &rest[1..1 + close];
                    let mut total = 0usize;
                    let mut idx = 0usize;
                    while idx < arr.len() {
                        if let Some((cid, u1)) = parse_leading_usize(&arr[idx..]) {
                            if let Some((g, u2)) = parse_leading_usize(&arr[idx + u1..]) {
                                let t = &arr[idx + u1 + u2..];
                                let mut m = 0usize;
                                while m < t.len() && matches!(t[m], b' ' | b'\t') {
                                    m += 1;
                                }
                                if g == 0 && t.get(m) == Some(&b'R') {
                                    total += resolve_stream_len(cid);
                                    idx += u1 + u2 + m + 1;
                                    continue;
                                }
                            }
                        }
                        idx += 1;
                    }
                    page_lens.push(total);
                }
            } else if let Some((cid, _)) = parse_leading_usize(rest) {
                page_lens.push(resolve_stream_len(cid));
            }
        }
    }
    page_lens
}

/// I16b: Reject nearly-blank interior PDF pages (`< 1200` stream bytes, e.g. 2-line `\clearpage` orphans)
/// and nearly-empty 2-3 line final spillover pages (`< 850` stream bytes).
fn check_pdf_page_density(pdf: &[u8], require_uncompressed_pages: bool, label: &str) -> Vec<String> {
    let mut errs = Vec::new();
    let lens = extract_pdf_page_stream_lengths(pdf);
    if lens.is_empty() {
        if require_uncompressed_pages {
            errs.push(format!(
                "{label}: %PDF-1.4 (`\\pdfobjcompresslevel=0`) manuscript exposed 0 uncompressed `/Type /Page` objects."
            ));
        }
        return errs;
    }
    let n = lens.len();
    for (idx, &bytes) in lens.iter().enumerate() {
        let page_no = idx + 1;
        let is_last = page_no == n;
        if !is_last && bytes < 1200 {
            errs.push(format!(
                "{label}: interior PDF page {page_no}/{n} is nearly blank ({bytes} stream bytes < 1200 floor; check for `\\clearpage` or oversized float barriers)."
            ));
        } else if is_last && n >= 2 && bytes < 850 {
            errs.push(format!(
                "{label}: final PDF page {page_no}/{n} is a sparse 1-3 line spillover ({bytes} stream bytes < 850 floor; tighten float/bibliography balance)."
            ));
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
    errs.extend(check_abstract_editorial_hygiene(tex, label));
    errs.extend(check_abstract_hexagon_ready(tex, label));
    errs.extend(check_hexagon_pdflatex_only(tex, label));
    errs.extend(check_no_embedded_lean_in_tex(tex, label));
    errs.extend(check_pdfinfo_hyperref_collision(tex, label));
    errs.extend(check_microtype_expansion_false(tex, label));
    errs
}

fn extract_first_pos_uint(s: &str) -> Option<u64> {
    let bytes = s.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i].is_ascii_digit() {
            let start = i;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            if let Ok(v) = s[start..i].parse::<u64>()
                && v > 0
            {
                return Some(v);
            }
        } else {
            i += 1;
        }
    }
    None
}

fn extract_prisma_row_count(row: &str) -> Option<u64> {
    let cols: Vec<&str> = row.split('|').map(str::trim).filter(|c| !c.is_empty()).collect();
    if cols.len() >= 3 {
        let c1 = cols[1].trim_start_matches('`').trim_start_matches('*');
        if c1.as_bytes().first().is_some_and(u8::is_ascii_digit) {
            return extract_first_pos_uint(cols[1]);
        }
        return extract_first_pos_uint(cols[2]);
    }
    cols.get(1).and_then(|c| extract_first_pos_uint(c))
}

/// I27: PRISMA 2020 4-stage systematic literature flow (with monotone count checks)
/// & populated Governing-Equation first-principles derivation ledger (NEG-E29).
fn check_prisma2020_and_governing_derivation_audit(audit_md: &str, label: &str) -> Vec<String> {
    let mut errs = Vec::new();
    if audit_md.trim().is_empty() {
        errs.push(format!(
            "{label}: missing AUDIT_INTAKE.md required for APA/PRISMA-graduated workspace (I27)."
        ));
        return errs;
    }
    if !audit_md.contains("PRISMA 2020") {
        errs.push(format!(
            "{label}: AUDIT_INTAKE.md missing `PRISMA 2020` systematic literature review section (I27)."
        ));
    }
    for phase in ["Identification", "Screening", "Eligibility", "Included"] {
        if !audit_md.contains(phase) {
            errs.push(format!(
                "{label}: AUDIT_INTAKE.md PRISMA 2020 ledger missing `{phase}` phase (I27)."
            ));
        }
    }
    if !audit_md.contains("Governing-Equation") && !audit_md.contains("Governing Equation") {
        errs.push(format!(
            "{label}: AUDIT_INTAKE.md missing `Governing-Equation` first-principles derivation audit matrix (I27 / NEG-E29)."
        ));
    }
    let mut counts: [Option<u64>; 4] = [None, None, None, None];
    let mut has_matrix_row = false;
    for raw in audit_md.lines() {
        let line = raw.trim();
        if line.starts_with('|') {
            if line.contains("**1. Identification**") || line.starts_with("| 1. Identification") {
                counts[0] = extract_prisma_row_count(line);
            } else if line.contains("**2. Screening**") || line.starts_with("| 2. Screening") {
                counts[1] = extract_prisma_row_count(line);
            } else if line.contains("**3. Eligibility**") || line.starts_with("| 3. Eligibility") {
                counts[2] = extract_prisma_row_count(line);
            } else if line.contains("**4. Included**") || line.starts_with("| 4. Included") {
                counts[3] = extract_prisma_row_count(line);
            } else if line.starts_with("| **G-")
                || line.starts_with("| **S")
                || line.starts_with("| `S")
                || line.starts_with("| `G-")
            {
                has_matrix_row = true;
            }
        }
    }
    if let [Some(id_n), Some(sc_n), Some(el_n), Some(inc_n)] = counts
        && (id_n < sc_n || sc_n < el_n || el_n < inc_n || inc_n == 0)
    {
        errs.push(format!(
            "{label}: AUDIT_INTAKE.md PRISMA 2020 counts are not monotonically non-increasing ({id_n} -> {sc_n} -> {el_n} -> {inc_n}) (I27)."
        ));
    }
    if !has_matrix_row {
        errs.push(format!(
            "{label}: AUDIT_INTAKE.md Governing-Equation matrix has zero populated rows (I27)."
        ));
    }
    for stub in ["Replace with governing", "Replace with the canonical", "| Pending |"] {
        if audit_md.contains(stub) {
            errs.push(format!(
                "{label}: AUDIT_INTAKE.md retains unfilled scaffold placeholder `{stub}` (I27)."
            ));
        }
    }
    errs
}

struct PalomarMeta {
    theorem_count: usize,
    permitted_axioms: Vec<String>,
    review_status: Option<String>,
    proved_n: usize,
    partial_n: usize,
}

fn extract_json_string_array(json: &str, key: &str) -> Option<Vec<String>> {
    let needle = format!("\"{key}\"");
    let pos = json.find(&needle)?;
    let rest = &json[pos + needle.len()..];
    let bracket_open = rest.find('[')?;
    let after_open = &rest[bracket_open + 1..];
    let bracket_close = after_open.find(']')?;
    let body = &after_open[..bracket_close];
    let mut items = Vec::new();
    let mut chars = body.chars();
    while let Some(ch) = chars.next() {
        if ch == '"' {
            let mut s = String::new();
            let mut esc = false;
            for c in chars.by_ref() {
                if esc {
                    s.push(c);
                    esc = false;
                } else if c == '\\' {
                    esc = true;
                } else if c == '"' {
                    break;
                } else {
                    s.push(c);
                }
            }
            items.push(s);
        }
    }
    Some(items)
}

fn parse_palomar_yaml_meta(yaml: &str) -> (Option<String>, usize, usize) {
    let mut review_status = None;
    let mut proved_n = 0usize;
    let mut partial_n = 0usize;
    let mut section = "";
    for raw in yaml.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if !raw.starts_with(' ') && !raw.starts_with('\t') {
            if raw.starts_with("review:") {
                section = "review";
            } else if raw.starts_with("alignment:") {
                section = "alignment";
            } else {
                section = "";
            }
            continue;
        }
        if let Some(val) = line.strip_prefix("status:") {
            let clean = val.trim().trim_matches('"').trim_matches('\'');
            if section == "review" && review_status.is_none() && !clean.is_empty() {
                review_status = Some(clean.to_string());
            } else if section == "alignment" {
                if clean == "proved" {
                    proved_n += 1;
                } else if clean == "partial" {
                    partial_n += 1;
                }
            }
        }
    }
    (review_status, proved_n, partial_n)
}

fn lookup_paper_palomar_id(paper_dois_json: &str, repo_subpath: &str) -> Option<String> {
    let needle = format!("\"repo_subpath\": \"{repo_subpath}\"");
    let pos = paper_dois_json.find(&needle)?;
    let start = paper_dois_json[..pos].rfind('{').unwrap_or(0);
    let end = paper_dois_json[pos..]
        .find('}')
        .map(|off| pos + off)
        .unwrap_or(paper_dois_json.len());
    let block = &paper_dois_json[start..end];
    let key = "\"palomar_id\":";
    let kp = block.find(key)?;
    let val = block[kp + key.len()..].trim_start();
    if val.starts_with("null") {
        return None;
    }
    if let Some(after_q) = val.strip_prefix('"') {
        let close = after_q.find('"')?;
        let pid = after_q[..close].trim();
        if !pid.is_empty() {
            return Some(pid.to_string());
        }
    }
    None
}

fn validate_comparator_json(comp_json: &str, label: &str) -> Result<PalomarMeta, Vec<String>> {
    let mut errs = Vec::new();
    for req in ["\"challenge_module\"", "\"solution_module\""] {
        if !comp_json.contains(req) {
            errs.push(format!("{label}: comparator.json missing {req} (I30)."));
        }
    }
    let thms = extract_json_string_array(comp_json, "theorem_names").unwrap_or_default();
    if thms.is_empty() {
        errs.push(format!(
            "{label}: comparator.json has empty or missing `theorem_names` (I30)."
        ));
    }
    let axioms = extract_json_string_array(comp_json, "permitted_axioms").unwrap_or_default();
    if axioms.is_empty() {
        errs.push(format!(
            "{label}: comparator.json missing `permitted_axioms` allowlist (I30)."
        ));
    }
    for ax in &axioms {
        if !matches!(ax.as_str(), "propext" | "Quot.sound" | "Classical.choice") {
            errs.push(format!(
                "{label}: comparator.json permits disallowed axiom `{ax}` (I30)."
            ));
        }
    }
    if !errs.is_empty() {
        return Err(errs);
    }
    Ok(PalomarMeta {
        theorem_count: thms.len(),
        permitted_axioms: axioms,
        review_status: None,
        proved_n: 0,
        partial_n: 0,
    })
}

/// I30: PRISMA 2020 <-> Palomar 3-Kernel integration & honest status check.
fn check_palomar_prisma_integration(
    comp_json: &str,
    yaml_text: Option<&str>,
    palomar_id: Option<&str>,
    audit_md: &str,
    label: &str,
) -> Vec<String> {
    let mut meta = match validate_comparator_json(comp_json, label) {
        Ok(m) => m,
        Err(errs) => return errs,
    };
    if let Some(yml) = yaml_text {
        let (rev, proved, partial) = parse_palomar_yaml_meta(yml);
        meta.review_status = rev;
        meta.proved_n = proved;
        meta.partial_n = partial;
    }
    if audit_md.trim().is_empty() {
        return Vec::new();
    }
    let mut errs = Vec::new();
    let has_palomar_heading = audit_md
        .lines()
        .any(|l| l.trim_start().starts_with('#') && l.contains("Palomar"));
    if !has_palomar_heading {
        errs.push(format!(
            "{label}: AUDIT_INTAKE.md missing `Palomar` verification section alongside formalization/comparator.json (I30)."
        ));
    }
    let n = meta.theorem_count;
    let count_ok = audit_md.contains(&format!("{n}/{n}"))
        || audit_md.contains(&format!("`{n}`"))
        || audit_md.contains(&format!("{n} theorems"));
    if !count_ok {
        errs.push(format!(
            "{label}: AUDIT_INTAKE.md does not record comparator.json theorem count `{n}` (I30)."
        ));
    }
    for ax in &meta.permitted_axioms {
        if !audit_md.contains(ax.as_str()) {
            errs.push(format!(
                "{label}: AUDIT_INTAKE.md omits literal permitted axiom `{ax}` from comparator.json (I30)."
            ));
        }
    }
    let audit_lower = audit_md.to_ascii_lowercase();
    match palomar_id {
        Some(pid) => {
            if !audit_md.contains(pid) {
                errs.push(format!(
                    "{label}: AUDIT_INTAKE.md missing registered Palomar ID `{pid}` from paper_dois.json (I30)."
                ));
            }
        }
        None => {
            if audit_md.contains("PALOMAR-202") {
                errs.push(format!(
                    "{label}: AUDIT_INTAKE.md cites a `PALOMAR-202*` ID while paper_dois.json lists palomar_id=null (I30)."
                ));
            }
            if !(audit_lower.contains("self-assessed")
                || audit_lower.contains("unregistered")
                || audit_lower.contains("staged")
                || audit_lower.contains("not yet registered"))
            {
                errs.push(format!(
                    "{label}: AUDIT_INTAKE.md must disclose unregistered/staged/self-assessed Palomar status when palomar_id=null (I30)."
                ));
            }
        }
    }
    if meta.proved_n > 0 || meta.partial_n > 0 {
        let total = meta.proved_n + meta.partial_n;
        let proved_tag = format!("{}/{total}", meta.proved_n);
        let partial_tag = format!("{}/{total}", meta.partial_n);
        if !audit_md.contains(&proved_tag) || !audit_md.contains(&partial_tag) {
            errs.push(format!(
                "{label}: AUDIT_INTAKE.md must disclose exact proved/partial coverage (`{proved_tag}` proved, `{partial_tag}` partial) from formalization.yaml (I30)."
            ));
        }
    }
    if meta.review_status.as_deref() == Some("self-assessed")
        && !audit_lower.contains("self-assessed")
    {
        errs.push(format!(
            "{label}: AUDIT_INTAKE.md must disclose `self-assessed` review status matching formalization.yaml (I30)."
        ));
    }
    errs
}

fn line_has_long_hex_digest(s: &str) -> bool {
    let bytes = s.as_bytes();
    let mut i = 0usize;
    while i + 10 <= bytes.len() {
        if bytes[i] == b'0' && (bytes[i + 1] == b'x' || bytes[i + 1] == b'X') {
            let mut k = i + 2;
            while k < bytes.len() && bytes[k].is_ascii_hexdigit() {
                k += 1;
            }
            if k - (i + 2) >= 8 {
                return true;
            }
            i = k;
        } else {
            i += 1;
        }
    }
    false
}

fn line_find_snake_case_texttt(line: &str) -> Option<&str> {
    let mut rest = line;
    while let Some(tt_pos) = rest.find("\\texttt{") {
        let after = &rest[tt_pos + 8..];
        if let Some(end_brace) = after.find('}') {
            let inner = &after[..end_brace];
            if inner.contains("\\_") || inner.contains('_') {
                return Some(inner);
            }
            rest = &after[end_brace + 1..];
        } else {
            break;
        }
    }
    None
}

const APA_MANUSCRIPT_BANNED_JARGON: &[&str] = &[
    // Internal theorem & agent tags
    "Theorem R1",
    "Theorem R2",
    "Theorem R3",
    "Theorem~R1",
    "Theorem~R2",
    "Theorem~R3",
    "Theorem G1",
    "Theorem G2",
    "Theorem G3",
    "Theorem G4",
    "Theorem G5",
    "Theorem G6",
    "Theorem~G1",
    "Theorem~G2",
    "Theorem~G3",
    "Theorem~G4",
    "Theorem~G5",
    "Theorem~G6",
    "[G4N]",
    "[E->G4N]",
    "[GB]",
    // Repository paths, source filenames, and internal ledgers
    "rust/",
    "cpp/",
    "lean/",
    "morpheus/",
    "code/",
    "tests/",
    "data/",
    "lib.rs",
    "main.rs",
    "fenv_oracle",
    "Cargo.toml",
    "lakefile",
    ".mph",
    "MANIFEST.sha256",
    "AUDIT_INTAKE",
    "PROVENANCE.md",
    "NEGATIVES.md",
    // Cleanroom / workflow / meta-process bleed
    "cleanroom",
    "clean-room",
    "clean room",
    "Cleanroom",
    "Clean-room",
    "Clean room",
    "PRISMA 2020",
    "PRISMA~2020",
    "legacy differential",
    "prover upgrade",
    "software plane",
    "reconciliation pass",
    // Compiler flags, sanitizers, CI, PRNGs, and internal prover/type jargon
    "forbid(",
    "unsafe_code",
    "<cfenv>",
    "cfenv",
    "ASan",
    "UBSan",
    "g++",
    "clang++",
    "banned ELF",
    "ELF64",
    "--iofail",
    "-{}-iofail",
    "forgery trap",
    "0-bit seam",
    "bit-exact",
    "Bit-exact",
    "seam digest",
    "SplitMix64",
    "FNV-1a",
    "RCT1600",
    "RCT",
    "{f64}",
    " f64",
    "{binary64}",
    "dd106",
    "qd212",
    "RatFunc",
    "AutoProver",
    "LCF",
    "zero-Mathlib",
    "zero-crate",
    "Zero-crate",
    "dual-compiler",
    "Dual-compiler",
    "freestanding",
    "Freestanding",
    "ofReduceBool",
    "sorryAx",
    // Repository software / hosting license bleed (licenses belong on hosting form & GitHub SPDX headers, not inside .tex)
    "Author and licensing",
    "Creative Commons",
    "CC BY",
    "CC~BY",
    "Apache License",
    "MIT License",
    "SPDX-License-Identifier",
    "Hex 1.0",
];

const APA_SERIES_LEAKS: &[&str] = &[
    "Horizon Synthesis Piece",
    "Piece~I",
    "Piece~II",
    "Piece~III",
    "Piece I",
    "Piece II",
    "Piece III",
    "piece1_",
    "piece2_",
    "piece3_",
    "WP 03",
    "WP~03",
    "wp032",
    "wp034",
];

/// I28: APA author-year formatting (`natbib` + `apalike`/`apacite`), standalone framing (zero multipart series leaks),
/// and full-document identifier/digest hygiene (zero `snake_case` `\texttt{foo\_bar}` and zero raw hex digests anywhere
/// in the manuscript, including Verification and Appendix sections; NEG-E29).
fn check_apa_standalone_and_scope_honesty(tex: &str, label: &str) -> Vec<String> {
    let mut errs = Vec::new();
    let has_natbib_authoryear = tex.contains("{natbib}") && tex.contains("authoryear");
    let has_apa_bst =
        tex.contains("\\bibliographystyle{apalike}") || tex.contains("\\bibliographystyle{apacite}");
    if !has_natbib_authoryear || !has_apa_bst {
        errs.push(format!(
            "{label}: APA manuscript must load `natbib` (`authoryear`) and `\\bibliographystyle{{apalike}}` (or `apacite`) (I28)."
        ));
    }

    for (idx, raw) in tex.lines().enumerate() {
        let trimmed = raw.trim_start();
        if trimmed.starts_with('%') {
            continue;
        }
        let active = strip_tex_comment(raw);
        for series_leak in APA_SERIES_LEAKS {
            if active.contains(series_leak) {
                errs.push(format!(
                    "{label}:L{}: multipart series or working-paper label `{series_leak}` leaked into standalone monograph (I28 / NEG-E29).",
                    idx + 1
                ));
            }
        }
        if let Some(inner) = line_find_snake_case_texttt(&active) {
            errs.push(format!(
                "{label}:L{}: `snake_case` code identifier `\\texttt{{{inner}}}` leaked into manuscript (keep repository symbols in `AUDIT_INTAKE.md` / `PROVENANCE.md`; I28 / NEG-E29).",
                idx + 1
            ));
        }
        if line_has_long_hex_digest(&active) {
            errs.push(format!(
                "{label}:L{}: raw hex digest leaked into manuscript (keep hash/seam receipts in `AUDIT_INTAKE.md` / `PROVENANCE.md`; I28 / NEG-E29).",
                idx + 1
            ));
        }
    }
    errs
}

/// I29: Full-document engineering, repository, compiler, PRNG, and workflow-process jargon firewall across the entire
/// `.tex` manuscript, `paper/figures/*.tex`, and `paper/references.bib`.
fn check_full_document_jargon_firewall(tex_or_tikz: &str, label: &str) -> Vec<String> {
    let mut errs = Vec::new();
    for (idx, raw) in tex_or_tikz.lines().enumerate() {
        let trimmed = raw.trim_start();
        if trimmed.starts_with('%') {
            continue;
        }
        let active = strip_tex_comment(raw);
        for series_leak in APA_SERIES_LEAKS {
            if active.contains(series_leak) {
                errs.push(format!(
                    "{label}:L{}: series/working-paper token `{series_leak}` forbidden by full-document firewall (I29).",
                    idx + 1
                ));
            }
        }
        for tok in APA_MANUSCRIPT_BANNED_JARGON {
            if active.contains(tok) {
                errs.push(format!(
                    "{label}:L{}: engineering/process jargon `{tok}` forbidden in mathematical manuscript or figure (I29).",
                    idx + 1
                ));
            }
        }
        if let Some(inner) = line_find_snake_case_texttt(&active) {
            errs.push(format!(
                "{label}:L{}: `snake_case` code identifier `\\texttt{{{inner}}}` forbidden in figure/manuscript (I29).",
                idx + 1
            ));
        }
        if line_has_long_hex_digest(&active) {
            errs.push(format!(
                "{label}:L{}: raw hex digest forbidden in figure/manuscript (I29).",
                idx + 1
            ));
        }
    }
    errs
}

fn check_bib_no_process_bleed(bib: &str, label: &str) -> Vec<String> {
    let mut errs = Vec::new();
    for (idx, raw) in bib.lines().enumerate() {
        for series_leak in APA_SERIES_LEAKS {
            if raw.contains(series_leak) {
                errs.push(format!(
                    "{label}:references.bib:L{}: internal working-paper/series reference `{series_leak}` forbidden in bibliography (I29).",
                    idx + 1
                ));
            }
        }
        for tok in [
            "cleanroom",
            "clean-room",
            "clean room",
            "Cleanroom",
            "Clean-room",
            "Clean room",
            "[G4N]",
            "[GB]",
            "AUDIT_INTAKE",
            "PROVENANCE.md",
            "NEGATIVES.md",
        ] {
            if raw.contains(tok) {
                errs.push(format!(
                    "{label}:references.bib:L{}: internal archive/process token `{tok}` forbidden in bibliography (I29).",
                    idx + 1
                ));
            }
        }
    }
    errs
}

fn strip_typ_comment_line(raw: &str) -> &str {
    let bytes = raw.as_bytes();
    let mut i = 0;
    while i + 1 < bytes.len() {
        if bytes[i] == b'/' && bytes[i + 1] == b'/' && (i == 0 || bytes[i - 1] != b':') {
            return &raw[..i];
        }
        i += 1;
    }
    raw
}

fn extract_tex_braced_cmd(tex: &str, cmd: &str) -> Option<String> {
    let mut active = String::with_capacity(tex.len());
    for raw in tex.lines() {
        active.push_str(&strip_tex_comment(raw));
        active.push('\n');
    }
    let pos = active.find(cmd)?;
    let mut rest = &active[pos + cmd.len()..];
    if rest.starts_with('[') {
        let close_br = rest.find(']')?;
        rest = &rest[close_br + 1..];
    }
    let after_open = rest.strip_prefix('{')?;
    let mut depth = 1usize;
    for (idx, ch) in after_open.char_indices() {
        match ch {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    return Some(after_open[..idx].trim().to_string());
                }
            }
            _ => {}
        }
    }
    None
}

/// I31: Companion `.typ` zero-license-bleed guard (including `//` comment lines)
/// and personal-author `Ergentics, LLC` affiliation + `All rights reserved` retention
/// across maintained APA manuscripts and their Typst companions.
fn check_typ_companion_and_author_rights(
    tex: &str,
    typ: Option<&str>,
    label: &str,
) -> Vec<String> {
    let mut errs = Vec::new();
    let mut tex_active = String::with_capacity(tex.len());
    for raw in tex.lines() {
        tex_active.push_str(&strip_tex_comment(raw));
        tex_active.push('\n');
    }
    let tex_lower = tex.to_ascii_lowercase();
    if tex_lower.contains("spdx-license-identifier:")
        || tex_lower.contains("cc-by-4.0")
        || tex_lower.contains("cc-by-")
    {
        errs.push(format!(
            "{label}: forbidden SPDX / CC-BY license tag in `.tex` manuscript (I31)."
        ));
    }

    if let Some(typ_text) = typ {
        for (idx, raw) in typ_text.lines().enumerate() {
            let lower_raw = raw.to_ascii_lowercase();
            if lower_raw.contains("spdx-license-identifier:")
                || lower_raw.contains("cc-by-4.0")
                || lower_raw.contains("cc-by-")
            {
                errs.push(format!(
                    "{label}:paper/*.typ:L{}: forbidden SPDX / CC-BY license tag in Typst companion (I31).",
                    idx + 1
                ));
            }
            let active_lower = strip_typ_comment_line(raw).to_ascii_lowercase();
            for bad_lic in ["cc by 4.0", "apache license 2.0", "mit license", "hex 1.0"] {
                if active_lower.contains(bad_lic) {
                    errs.push(format!(
                        "{label}:paper/*.typ:L{}: forbidden software/hosting license bleed `{bad_lic}` in Typst companion (I31).",
                        idx + 1
                    ));
                }
            }
        }
    }

    if let Some(author) = extract_tex_braced_cmd(tex, "\\author")
        && !author.is_empty()
        && author != "Ergentics"
    {
        let tex_header: String = tex.lines().take(25).collect::<Vec<_>>().join("\n");
        let has_tex_header_rights = tex_header.contains("Copyright (c)")
            && (tex_header.contains("Ergentics, LLC") || tex_header.contains("Ergentics LLC"))
            && tex_header.contains("All rights reserved.");
        if !has_tex_header_rights {
            errs.push(format!(
                "{label}: personal-author `.tex` (`\\author{{{author}}}`) missing `Copyright (c) ... Ergentics, LLC. All rights reserved.` header (I31)."
            ));
        }
        let addr_ok = extract_tex_braced_cmd(tex, "\\address")
            .is_some_and(|a| a.contains("Ergentics"));
        let tex_active_llc =
            tex_active.contains("Ergentics, LLC") || tex_active.contains("Ergentics LLC");
        let tex_active_rights = tex_active.to_ascii_lowercase().contains("all rights reserved");
        if !addr_ok || !tex_active_llc || !tex_active_rights {
            errs.push(format!(
                "{label}: personal-author `.tex` (`\\author{{{author}}}`) must retain `\\address{{Ergentics, LLC}}`, `Ergentics, LLC`, and `All rights reserved` in rendered text (I31)."
            ));
        }
        if let Some(typ_text) = typ {
            let typ_header: String = typ_text.lines().take(25).collect::<Vec<_>>().join("\n");
            let has_typ_header_rights = typ_header.contains("Copyright (c)")
                && (typ_header.contains("Ergentics, LLC") || typ_header.contains("Ergentics LLC"))
                && typ_header.contains("All rights reserved.");
            let mut typ_active = String::with_capacity(typ_text.len());
            for raw in typ_text.lines() {
                typ_active.push_str(strip_typ_comment_line(raw));
                typ_active.push('\n');
            }
            let typ_active_llc =
                typ_active.contains("Ergentics, LLC") || typ_active.contains("Ergentics LLC");
            let typ_active_rights = typ_active.to_ascii_lowercase().contains("all rights reserved");
            let typ_has_author = typ_active.contains(&author);
            if !has_typ_header_rights || !typ_active_llc || !typ_active_rights || !typ_has_author {
                errs.push(format!(
                    "{label}: companion `.typ` for `\\author{{{author}}}` must retain matching author, `Ergentics, LLC`, and `All rights reserved` in header and rendered text (I31)."
                ));
            }
        }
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
    let mut typ_files = Vec::new();
    if let Ok(rd) = fs::read_dir(&paper_sub) {
        for e in rd.flatten() {
            let p = e.path();
            if p.is_file() {
                match p.extension().and_then(|s| s.to_str()) {
                    Some("tex") => tex_files.push(p),
                    Some("typ") => typ_files.push(p),
                    _ => {}
                }
            }
        }
    }
    tex_files.sort();
    typ_files.sort();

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

    let mut pdf_files = Vec::new();
    let mut bib_files = Vec::new();
    if let Ok(rd) = fs::read_dir(&paper_sub) {
        for e in rd.flatten() {
            let p = e.path();
            if p.is_file() {
                match p.extension().and_then(|s| s.to_str()) {
                    Some("pdf") => pdf_files.push(p),
                    Some("bib") => bib_files.push(p),
                    _ => {}
                }
            }
        }
    }
    pdf_files.sort();
    bib_files.sort();

    if tex_files.is_empty() {
        if !paper_dir.join("README.md").is_file() {
            errs.push(format!("{rel}: missing README.md intake card."));
        }
        for pf in &pdf_files {
            if let Ok(pdf_bytes) = fs::read(pf) {
                errs.extend(check_pdf_page_density(&pdf_bytes, false, &rel));
            }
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
    let typ_text = typ_files
        .first()
        .and_then(|p| fs::read_to_string(p).ok());
    let is_zero_objstm_edition = tex_text.contains("\\pdfobjcompresslevel=0");

    let mut ran_cleanroom_tex_traps = false;
    for cr in &cr_files {
        let ext = cr.extension().and_then(|s| s.to_str()).unwrap_or("");
        if matches!(ext, "typ" | "tex" | "md") {
            let cr_text = fs::read_to_string(cr).unwrap_or_default();
            errs.extend(check_cleanroom_vs_reconciled(&cr_text, &tex_text, &rel));
            ran_cleanroom_tex_traps = true;
        }
    }
    if !ran_cleanroom_tex_traps {
        if is_zero_objstm_edition {
            errs.extend(check_tex_silent_traps(&tex_text, &rel));
        } else {
            errs.extend(check_prose_lexical_cleanliness(&tex_text, false, &rel));
            errs.extend(check_open_table_citations(&tex_text, &rel));
        }
    }

    if is_zero_objstm_edition {
        errs.extend(check_reconciled_tex_hexagon_ready(&tex_text, &rel));
    }

    let audit_md = fs::read_to_string(paper_dir.join("AUDIT_INTAKE.md")).unwrap_or_default();
    let is_apa_prisma_edition = tex_text.contains("{natbib}") || tex_text.contains("{apalike}");
    if is_apa_prisma_edition {
        errs.extend(check_apa_standalone_and_scope_honesty(&tex_text, &rel));
        errs.extend(check_full_document_jargon_firewall(&tex_text, &rel));
        errs.extend(check_prisma2020_and_governing_derivation_audit(&audit_md, &rel));
        errs.extend(check_typ_companion_and_author_rights(
            &tex_text,
            typ_text.as_deref(),
            &rel,
        ));
    } else if audit_md.contains("PRISMA 2020") {
        errs.extend(check_prisma2020_and_governing_derivation_audit(&audit_md, &rel));
    }

    let comp_path = paper_dir.join("formalization/comparator.json");
    if comp_path.is_file() {
        let comp_json = fs::read_to_string(&comp_path).unwrap_or_default();
        let yaml_text = fs::read_to_string(paper_dir.join("formalization/formalization.yaml")).ok();
        let dois_json = fs::read_to_string(root.join("data/zenodo/paper_dois.json")).unwrap_or_default();
        let pid = lookup_paper_palomar_id(&dois_json, &rel);
        errs.extend(check_palomar_prisma_integration(
            &comp_json,
            yaml_text.as_deref(),
            pid.as_deref(),
            &audit_md,
            &rel,
        ));
    }

    for bf in &bib_files {
        let bib_text = fs::read_to_string(bf).unwrap_or_default();
        errs.extend(check_bib_recency(&bib_text, &rel));
        if is_apa_prisma_edition {
            errs.extend(check_bib_no_process_bleed(&bib_text, &rel));
        }
    }

    for pf in &pdf_files {
        if let Ok(pdf_bytes) = fs::read(pf) {
            errs.extend(check_pdf_page_density(&pdf_bytes, is_zero_objstm_edition, &rel));
        }
    }

    let fig_dir = paper_sub.join("figures");
    let mut fig_texs = Vec::new();
    if let Ok(rd) = fs::read_dir(&fig_dir) {
        for e in rd.flatten() {
            let p = e.path();
            if p.is_file() && p.extension().and_then(|s| s.to_str()) == Some("tex") {
                fig_texs.push(p);
            }
        }
    }
    fig_texs.sort();
    for ft in &fig_texs {
        if let Ok(tikz_text) = fs::read_to_string(ft) {
            let flabel = ft
                .strip_prefix(root)
                .unwrap_or(ft)
                .to_string_lossy()
                .replace('\\', "/");
            errs.extend(check_tikz_figure_hygiene(&tikz_text, &flabel));
            if is_apa_prisma_edition {
                errs.extend(check_full_document_jargon_firewall(&tikz_text, &flabel));
            }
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

fn build_synthetic_pdf(page_lengths: &[usize]) -> Vec<u8> {
    let mut out = String::from("%PDF-1.4\n");
    let mut oid = 1usize;
    for &len in page_lengths {
        let page_id = oid;
        let stream_id = oid + 1;
        oid += 2;
        out.push_str(&format!(
            "{page_id} 0 obj\n<< /Type /Page /Contents {stream_id} 0 R >>\nendobj\n"
        ));
        out.push_str(&format!(
            "{stream_id} 0 obj\n<< /Length {len} >>\nstream\nendstream\nendobj\n"
        ));
    }
    out.push_str("%%EOF\n");
    out.into_bytes()
}

fn run_self_test_core() -> Result<(String, usize, u64), String> {
    let good_cr = "= Prologue\n= Chapter 1\n= Chapter 2\n= Chapter 3\n= Chapter 4\n\
                   P00 P01 P02 ERR-RAM-01 ERR-RAM-02 ERR-RAM-03 [OPEN]\n\
                   models/genie-4 historical mention in cleanroom prose; Apple Silicon LibriTTS benchmark\n";
    let good_tex = "\\pdfminorversion=4\n\\pdfobjcompresslevel=0\n\
                    \\usepackage[pdfstartview=]{hyperref}\n\
                    \\title{Complete Reconciled Edition 2}\n\
                    \\subjclass[2020]{Primary 11P83}\n\\keywords{Ramanujan}\n\
                    \\begin{abstract}\n\
                    We present a scholarly mathematical reconciliation of Srinivasa Ramanujan's\n\
                    notebooks, published papers, and modern number-theoretic developments.\n\
                    \\end{abstract}\n\
                    \\section{Prologue}\n\\section{Ch 1}\n\\section{Ch 2}\n\\section{Ch 3}\n\\section{Ch 4}\n\
                    Upstream Edition 2 benchmark note: P00 P01 P02 ERR-RAM-01 ERR-RAM-02 ERR-RAM-03.\n\
                    \\id{P00} & Riemann Hypothesis & \\id{[OPEN]}~\\cite{robin1984grandes} \\\\\n";
    let mut good_bib = String::new();
    for k in 0..10 {
        let yr = if k < 7 { 1916 + k } else { 2021 + (k - 7) * 2 };
        good_bib.push_str(&format!("@article{{ref{k},\n  title = {{Paper {k}}},\n  year = {{{yr}}}\n}}\n"));
    }
    let mut stale_bib = String::new();
    for k in 0..12 {
        let yr = 1914 + k;
        stale_bib.push_str(&format!("@article{{old{k},\n  title = {{Historical {k}}},\n  year = {{{yr}}}\n}}\n"));
    }
    let good_pdf = build_synthetic_pdf(&[4200, 3950, 2600]);
    let blank_interior_pdf = build_synthetic_pdf(&[4200, 436, 2600]);
    let sparse_final_pdf = build_synthetic_pdf(&[4200, 3950, 736]);

    let good_tikz = "\\pdfminorversion=4\n\\pdfobjcompresslevel=0\n\
                     \\begin{tikzpicture}\n\
                     \\node[draw=blue!50!black, fill=gray!8, rounded corners=3pt, inner sep=5pt, align=center, text width=6cm] at (0,0) {Clean\\\\Box};\n\
                     \\draw[fill=green!50!black!65, draw=green!40!black] (0,0) rectangle (1,2);\n\
                     \\end{tikzpicture}\n";
    let bad_tikz_rect = "\\pdfminorversion=4\n\\pdfobjcompresslevel=0\n\
                         \\begin{tikzpicture}\n\
                         \\draw[fill=blue!4, draw=blue!45!black, rounded corners=2pt] (0,0) rectangle (1.3,1.1);\n\
                         \\node[align=center] at (0.65,0.55) {Overflowing Box};\n\
                         \\end{tikzpicture}\n";
    let bad_tikz_caption = "\\pdfminorversion=4\n\\pdfobjcompresslevel=0\n\
                            \\begin{tikzpicture}\n\
                            \\node[below, align=center, text=blue!55!black] at (7,1.9) {\\textbf{Header}\\\\CKN, ESS, Lei--Lin/Koch--Tataru, Aczel MLTT (nsA213) and Bounded Collection (nsA232)};\n\
                            \\end{tikzpicture}\n";
    let over_250_words = format!(
        "\\begin{{abstract}}\n{}\n\\end{{abstract}}\n",
        (0..260).map(|_| "word").collect::<Vec<_>>().join(" ")
    );
    let custom_macro_abs = "\\newcommand{\\RR}{\\mathbb{R}}\n\\begin{document}\n\
                            \\begin{abstract}\nWe work on $\\RR^3$.\n\\end{abstract}\n";
    let guarded_luatex = "\\ifLuaTeX\n\\usepackage{fontspec}\n\\fi\n";
    let unguarded_luatex = "\\documentclass{amsart}\n\\usepackage{fontspec}\n\\begin{document}\n";

    let traps: [(&str, bool); 31] = [
        (
            "I01_CLEAN_FULL_EDITION_PASSES",
            check_cleanroom_vs_reconciled(good_cr, good_tex, "t").is_empty()
                && check_reconciled_tex_hexagon_ready(good_tex, "t").is_empty()
                && check_bib_recency(&good_bib, "t").is_empty()
                && check_pdf_page_density(&good_pdf, true, "t").is_empty()
                && check_tikz_figure_hygiene(good_tikz, "t").is_empty()
                && check_hexagon_pdflatex_only(guarded_luatex, "t").is_empty(),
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
            !check_cleanroom_vs_reconciled(good_cr, &good_tex.replace("[OPEN]", "OPEN"), "t").is_empty(),
        ),
        (
            "I13_UNQUARANTINED_UPSTREAM_BENCHMARK_REJECTED",
            !check_cleanroom_vs_reconciled(good_cr, &good_tex.replace("Upstream", "Reported"), "t").is_empty(),
        ),
        (
            "I14_TEX_MARKDOWN_BACKTICK_REJECTED",
            !check_tex_silent_traps("Error is `5.986e-9` rel.\n", "t").is_empty(),
        ),
        (
            "I15_TEX_UNESCAPED_PCT_TRUNCATION_REJECTED",
            !check_tex_silent_traps("Score is 85.38% vs 28.57% on benchmark.\n", "t").is_empty(),
        ),
        (
            "I16_NEARLY_BLANK_PDF_PAGE_OR_MIDBODY_CLEARPAGE_REJECTED",
            !check_pdf_page_density(&blank_interior_pdf, true, "t").is_empty()
                && !check_pdf_page_density(&sparse_final_pdf, true, "t").is_empty()
                && !check_tex_silent_traps("\\section{Intro}\n\\clearpage\n", "t").is_empty(),
        ),
        (
            "I17_ABSTRACT_SELF_REFERENTIAL_JARGON_REJECTED",
            !check_abstract_editorial_hygiene(
                "\\begin{abstract}\nVerified with SplitMix64 seed 0x52414d414e554a41 and 0 sorryAx.\n\\end{abstract}\n",
                "t",
            )
            .is_empty(),
        ),
        (
            "I18_PROSE_BRACKET_TAG_AND_CI_JARGON_REJECTED",
            !check_prose_lexical_cleanliness(
                "This section carries [HIST-PRIMARY] and passes Morpheus Gate D1.\n",
                true,
                "t",
            )
            .is_empty(),
        ),
        (
            "I19_STALE_BIBLIOGRAPHY_RECENCY_REJECTED",
            !check_bib_recency(&stale_bib, "t").is_empty(),
        ),
        (
            "I20_UNADDRESSED_OPEN_TABLE_STUB_REJECTED",
            !check_open_table_citations(
                "\\id{P18} & Lehmer non-vanishing & \\id{[OPEN]} \\\\\n",
                "t",
            )
            .is_empty(),
        ),
        (
            "I21_TIKZ_HARDCODED_TEXT_RECT_AND_WIDE_CAPTION_REJECTED",
            !check_tikz_figure_hygiene(bad_tikz_rect, "t").is_empty()
                && !check_tikz_figure_hygiene(bad_tikz_caption, "t").is_empty(),
        ),
        (
            "I22_HEXAGON_ABSTRACT_WORD_CAP_AND_CUSTOM_MACRO_REJECTED",
            !check_abstract_hexagon_ready(&over_250_words, "t").is_empty()
                && !check_abstract_hexagon_ready(custom_macro_abs, "t").is_empty(),
        ),
        (
            "I23_HEXAGON_UNGUARDED_LUATEX_REJECTED",
            !check_hexagon_pdflatex_only(unguarded_luatex, "t").is_empty(),
        ),
        (
            "I24_HEXAGON_EMBEDDED_LEAN_IN_TEX_REJECTED",
            !check_no_embedded_lean_in_tex("\\lstinputlisting{../lean/Core.lean}\n", "t").is_empty(),
        ),
        (
            "I25_HEXAGON_PDFINFO_HYPERREF_DUP_KEY_REJECTED",
            !check_pdfinfo_hyperref_collision(
                "\\usepackage[hidelinks]{hyperref}\n\\ifdefined\\pdfinfo\\pdfinfo{/Producer () /Creator ()}\\fi\n",
                "t",
            )
            .is_empty(),
        ),
        (
            "I26_TEXLIVE2025_BARE_MICROTYPE_REJECTED",
            !check_microtype_expansion_false("\\usepackage{microtype}\n", "t").is_empty(),
        ),
        (
            "I27_PRISMA2020_AND_GOVERNING_DERIVATION_LEDGER_REQUIRED",
            !check_prisma2020_and_governing_derivation_audit(
                "## Literature Review\nIdentification and Screening only.\n",
                "t",
            )
            .is_empty()
                && !check_prisma2020_and_governing_derivation_audit(
                    "## PRISMA 2020 Systematic Review\n| **1. Identification** | x | `10` |\n| **2. Screening** | x | `20` |\n| **3. Eligibility** | x | `15` |\n| **4. Included** | x | `12` |\n## Governing-Equation Derivation Matrix\n| **G-01** | eq | ok |\n",
                    "t",
                )
                .is_empty()
                && !check_prisma2020_and_governing_derivation_audit(
                    "## PRISMA 2020 Systematic Review\nIdentification -> Screening -> Eligibility -> Included\n## Governing-Equation Derivation Matrix\n",
                    "t",
                )
                .is_empty()
                && !check_prisma2020_and_governing_derivation_audit(
                    "## PRISMA 2020 Systematic Review\nIdentification -> Screening -> Eligibility -> Included\n## Governing-Equation Derivation Matrix\n| `S01` | Replace with governing PDE |\n",
                    "t",
                )
                .is_empty()
                && check_prisma2020_and_governing_derivation_audit(
                    "## PRISMA 2020 Systematic Review\n| **1. Identification** | x | `40` |\n| **2. Screening** | x | `30` |\n| **3. Eligibility** | x | `20` |\n| **4. Included** | x | `15` |\n## Governing-Equation Derivation Matrix\n| **G-01** | eq | ok |\n",
                    "t",
                )
                .is_empty(),
        ),
        (
            "I28_SERIES_LABEL_OR_INLINE_IDENTIFIER_RHETORIC_REJECTED",
            !check_apa_standalone_and_scope_honesty(
                "\\usepackage[round,authoryear]{natbib}\n\\section{Model}\nHorizon Synthesis Piece III uses \\texttt{foo\\_bar} and 0x79a0e86265d534e9.\n\\bibliographystyle{apalike}\n",
                "t",
            )
            .is_empty()
                && !check_apa_standalone_and_scope_honesty(
                    "\\usepackage[round,authoryear]{natbib}\n\\section{Verification}\n\\texttt{foo\\_bar} 0x79a0e86265d534e9\n\\bibliographystyle{apalike}\n",
                    "t",
                )
                .is_empty()
                && check_apa_standalone_and_scope_honesty(
                    "\\usepackage[round,authoryear]{natbib}\n\\section{Model}\nClean math prose \\citep{hopf1931}.\n\\section{Formalization}\nUses \\texttt{propext} and \\texttt{Quot.sound}.\n\\bibliographystyle{apalike}\n",
                    "t",
                )
                .is_empty(),
        ),
        (
            "I29_FULL_DOCUMENT_ENGINEERING_AND_PROCESS_JARGON_FIREWALL",
            !check_full_document_jargon_firewall(
                "\\appendix\n\\section{Provenance}\nrust/src/lib.rs forbid(unsafe_code) 0-bit seam SplitMix64 [G4N]\n",
                "t",
            )
            .is_empty()
                && !check_full_document_jargon_firewall(
                    "\\node {Theorem G5 and 1,600-trial SplitMix64 RCT};\n",
                    "fig",
                )
                .is_empty()
                && !check_full_document_jargon_firewall(
                    "\\subsection*{Acknowledgments}\nAuthor and licensing: Creative Commons CC BY 4.0 and Apache License 2.0 and MIT License.\n",
                    "t",
                )
                .is_empty()
                && !check_bib_no_process_bleed(
                    "@misc{ergentics2026wp034, title={Frozen clean-room working archive}}\n",
                    "t",
                )
                .is_empty()
                && check_full_document_jargon_firewall(
                    "\\section{Closed-Form Formalization}\nAll twelve algebraic and differential identities hold over the rational field and polynomial ring \\citep{hopf1931}.\n",
                    "t",
                )
                .is_empty()
                && check_bib_no_process_bleed(
                    "@article{hopf1931, author={Hopf, Heinz}, year={1931}}\n",
                    "t",
                )
                .is_empty(),
        ),
        (
            "I30_PRISMA_PALOMAR_INTEGRATION_VERIFIED",
            {
                let comp_ok = r#"{"challenge_module":"Challenge","solution_module":"Solution","theorem_names":["A.t1","A.t2"],"permitted_axioms":["propext","Quot.sound","Classical.choice"]}"#;
                let comp_bad_ax = r#"{"challenge_module":"Challenge","solution_module":"Solution","theorem_names":["A.t1"],"permitted_axioms":["propext","Lean.ofReduceBool"]}"#;
                let yml_ok = "review:\n  status: \"self-assessed\"\nalignment:\n  statements:\n    - source: \"S1\"\n      status: \"proved\"\n    - source: \"S2\"\n      status: \"partial\"\n";
                let audit_ok = "## 3. Palomar Verification\nStatus: self-assessed / staged.\nTheorems: 2/2 (`propext`, `Quot.sound`, `Classical.choice`).\nCoverage: 1/2 proved, 1/2 partial.\n";
                let audit_no_sec = "## 1. Summary\nTheorems: 2/2 propext Quot.sound Classical.choice self-assessed 1/2 proved 1/2 partial\n";
                let audit_bad_cnt = "## Palomar Verification\nStatus: self-assessed.\nTheorems: 9/9 (`propext`, `Quot.sound`, `Classical.choice`). 1/2 proved, 1/2 partial.\n";
                let audit_no_ax = "## Palomar Verification\nStatus: self-assessed.\nTheorems: 2/2 (`propext`, `Quot.sound`). 1/2 proved, 1/2 partial.\n";
                let audit_fake_id = "## Palomar Verification\nRegistered as PALOMAR-2026-12-99-999999 (self-assessed). 2/2 (`propext`, `Quot.sound`, `Classical.choice`). 1/2 proved, 1/2 partial.\n";
                let audit_reg_ok = "## Palomar Verification\nRegistered as PALOMAR-2026-12-04-000029 (self-assessed). 2/2 (`propext`, `Quot.sound`, `Classical.choice`). 1/2 proved, 1/2 partial.\n";
                !check_palomar_prisma_integration(comp_bad_ax, None, None, audit_ok, "t").is_empty()
                    && !check_palomar_prisma_integration(comp_ok, Some(yml_ok), None, audit_no_sec, "t").is_empty()
                    && !check_palomar_prisma_integration(comp_ok, Some(yml_ok), None, audit_bad_cnt, "t").is_empty()
                    && !check_palomar_prisma_integration(comp_ok, Some(yml_ok), None, audit_no_ax, "t").is_empty()
                    && !check_palomar_prisma_integration(comp_ok, Some(yml_ok), None, audit_fake_id, "t").is_empty()
                    && !check_palomar_prisma_integration(comp_ok, Some(yml_ok), Some("PALOMAR-2026-12-04-000029"), audit_ok, "t").is_empty()
                    && check_palomar_prisma_integration(comp_ok, Some(yml_ok), None, audit_ok, "t").is_empty()
                    && check_palomar_prisma_integration(comp_ok, Some(yml_ok), Some("PALOMAR-2026-12-04-000029"), audit_reg_ok, "t").is_empty()
            },
        ),
        (
            "I31_TYP_LICENSE_BLEED_AND_ERGENTICS_RIGHTS_RETENTION",
            {
                let tex_good = concat!(
                    "% Copyright (c) 2026 Ergentics, LLC. All rights reserved.\n",
                    "\\documentclass{amsart}\n",
                    "\\author{Ashton Wilson}\n",
                    "\\address{Ergentics, LLC}\n",
                    "\\thanks{\\textcopyright\\ 2026 Ergentics, LLC. All rights reserved.}\n",
                    "\\begin{document}\nAshton Wilson (Ergentics, LLC). All rights reserved.\n\\end{document}\n",
                );
                let typ_good = concat!(
                    "// Copyright (c) 2026 Ergentics, LLC. All rights reserved.\n",
                    "#set document(title: \"Demo\", author: \"Ashton Wilson\")\n",
                    "Ashton Wilson (Ergentics, LLC). Copyright (c) 2026 Ergentics, LLC. All rights reserved.\n",
                );
                let typ_cc_by = concat!(
                    "// SPDX-License-Identifier: CC-BY-4.0\n",
                    "// Copyright (c) 2026 Ergentics, LLC. All rights reserved.\n",
                    "#set document(title: \"Demo\", author: \"Ashton Wilson\")\n",
                    "Ashton Wilson (Ergentics, LLC). All rights reserved.\n",
                );
                let tex_stripped = concat!(
                    "\\documentclass{amsart}\n",
                    "\\author{Ashton Wilson}\n",
                    "\\begin{document}\nAshton Wilson is the sole author.\n\\end{document}\n",
                );
                let tex_legacy = "\\documentclass{amsart}\n\\author{Ergentics}\n\\begin{document}\nLegacy.\n\\end{document}\n";
                let typ_legacy = "// Clean Typst companion\n#set document(title: \"Legacy\", author: \"Ergentics\")\n";
                !check_typ_companion_and_author_rights(tex_good, Some(typ_cc_by), "t").is_empty()
                    && !check_typ_companion_and_author_rights(tex_stripped, Some(typ_good), "t")
                        .is_empty()
                    && !check_typ_companion_and_author_rights(
                        tex_good,
                        Some("// Copyright (c) 2026 Ergentics, LLC. All rights reserved.\nAshton Wilson\n"),
                        "t",
                    )
                    .is_empty()
                    && check_typ_companion_and_author_rights(tex_good, Some(typ_good), "t")
                        .is_empty()
                    && check_typ_companion_and_author_rights(tex_legacy, Some(typ_legacy), "t")
                        .is_empty()
            },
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
    let msg = format!(
        "[PASS] Morpheus Paper Intake Bot (Rust Ed. 2024) self-test: {}/{} traps (I01-I31) OK (xor=0x{xor_acc:016x})",
        traps.len(),
        traps.len()
    );
    Ok((msg, traps.len(), xor_acc))
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut do_self_test = false;
    let mut do_audit_all = false;
    let mut do_json = false;
    let mut base = String::new();
    let mut head = String::new();
    let mut emit_comment = String::new();

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--self-test" => do_self_test = true,
            "--audit-all" => do_audit_all = true,
            "--json" => do_json = true,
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
    let mut self_verdict: Option<(usize, u64)> = None;

    if do_self_test {
        match run_self_test_core() {
            Ok((msg, count, xor_acc)) => {
                self_verdict = Some((count, xor_acc));
                if !do_json {
                    println!("{msg}");
                }
            }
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
        if !do_json {
            println!(
                "[PASS] Morpheus Paper Intake Bot (Rust Ed. 2024) repo audit: {}/{} workspaces OK",
                dirs.len(),
                dirs.len()
            );
        }
    }

    if do_json {
        if let Some((count, xor_acc)) = self_verdict {
            println!(
                "{{\"schema\":\"morpheus.verdict.v1\",\"engine\":\"intake_bot_rust\",\"language\":\"Rust Ed. 2024\",\"status\":\"PASS\",\"traps_passed\":{count},\"traps_total\":{count},\"digest\":\"xor=0x{xor_acc:016x}\"}}"
            );
        } else {
            eprintln!("[FAIL] --json requires --self-test on morpheus-intake-bot");
            return ExitCode::FAILURE;
        }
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
    fn test_intake_bot_30_traps() {
        let (msg, _, _) = run_self_test_core().expect("all 30 intake traps must pass");
        assert!(msg.contains("30/30 traps (I01-I30) OK"));
    }
}
