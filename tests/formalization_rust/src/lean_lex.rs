// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Pure-Rust Lean 4 lexical analyzer matching `PalomarTemplate`,
//! `tests/palomar_audit.py`, and `tests/formalization_audit.py`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::json::parse_json;

pub const MAX_LEAN_PHYSICAL_LINES: usize = 10_000;

#[derive(Debug, Clone)]
pub struct LeanDeclMeta {
    pub file: String,
    pub kind: String,
    pub is_private: bool,
    pub has_binders: bool,
    pub is_bare_decide: bool,
}

#[derive(Debug, Clone)]
pub struct LeanProjectScan {
    pub decls: BTreeMap<String, LeanDeclMeta>,
    pub printed: BTreeSet<String>,
    pub forbidden_hits: Vec<String>,
}

/// Count physical lines matching Python/PalomarTemplate semantics.
pub fn physical_lines(text: &str) -> usize {
    let newlines = text.bytes().filter(|&b| b == b'\n').count();
    newlines + usize::from(!text.is_empty() && !text.ends_with('\n'))
}

fn is_id_first(c: char) -> bool {
    let u = c as u32;
    c.is_ascii_alphabetic()
        || c == '_'
        || (0x0391..=0x03A9).contains(&u)
        || (0x03B1..=0x03C9).contains(&u)
        || (0x03CA..=0x03FB).contains(&u)
        || (0x1F00..=0x1FFE).contains(&u)
        || (0x2100..=0x214F).contains(&u)
}

fn is_id_rest(c: char) -> bool {
    let u = c as u32;
    is_id_first(c)
        || c.is_ascii_digit()
        || matches!(c, '\'' | '!' | '?')
        || (0x2080..=0x2089).contains(&u)
        || (0x2090..=0x209C).contains(&u)
        || (0x1D62..=0x1D6A).contains(&u)
        || u == 0x2C7C
}

fn has_identifier_continuation(rest: &str) -> bool {
    let mut chars = rest.chars();
    match chars.next() {
        Some(c) if is_id_rest(c) => true,
        Some('.') => matches!(chars.next(), Some(c) if is_id_first(c) || c == '«'),
        _ => false,
    }
}

/// Exact Lean 4 `module` header check matching PalomarTemplate's `check-lean-sources.py`.
/// Only ASCII whitespace (` `, `\r`, `\n`), `--` comments, and plain nested `/- ... -/`
/// block comments (NOT `/--` or `/-!` doc comments) may precede `module`.
pub fn has_module_header(text: &str) -> bool {
    let bytes = text.as_bytes();
    let n = bytes.len();
    let mut i = 0;
    while i < n {
        if matches!(bytes[i], b' ' | b'\r' | b'\n') {
            i += 1;
        } else if text[i..].starts_with("--") {
            match text[i + 2..].find('\n') {
                Some(rel) => i = i + 2 + rel + 1,
                None => i = n,
            }
        } else if text[i..].starts_with("/-")
            && !text[i..].starts_with("/--")
            && !text[i..].starts_with("/-!")
        {
            i += 2;
            let mut depth: usize = 1;
            while depth > 0 && i < n {
                if text[i..].starts_with("/-") {
                    depth += 1;
                    i += 2;
                } else if text[i..].starts_with("-/") {
                    depth -= 1;
                    i += 2;
                } else {
                    let ch = text[i..].chars().next().unwrap();
                    i += ch.len_utf8();
                }
            }
            if depth > 0 {
                return false;
            }
        } else {
            return text[i..].starts_with("module")
                && !has_identifier_continuation(&text[i + 6..]);
        }
    }
    false
}

/// Strip `--` comments, nested `/- ... -/` block comments, `"..."` strings, and
/// `r#+"..."#+` raw string literals while preserving newlines.
pub fn strip_lean_comments_preserve_newlines(text: &str) -> String {
    strip_lean_comments_and_strings(text)
}

/// Strip `--` comments, nested `/- ... -/` block comments, `"..."` strings, and
/// `r#+"..."#+` raw string literals matching `formalization_audit.py`.
pub fn strip_lean_comments_compact(text: &str) -> String {
    strip_lean_comments_and_strings(text)
}

#[inline]
fn is_ascii_word(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Find word-bounded occurrences of any token in `tokens`, optionally ignoring
/// matches that only appear inside double-quoted string literals on a line.
pub fn find_forbidden_tokens(
    code: &str,
    tokens: &[&str],
    skip_quoted_strings: bool,
) -> Vec<String> {
    let mut hits = Vec::new();
    for line in code.lines() {
        let search_line: String = if skip_quoted_strings && line.contains('"') {
            strip_double_quoted(line)
        } else {
            line.to_string()
        };
        let bytes = search_line.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            if is_ascii_word(bytes[i]) {
                let start = i;
                while i < bytes.len() && is_ascii_word(bytes[i]) {
                    i += 1;
                }
                let word = &search_line[start..i];
                if tokens.contains(&word) {
                    hits.push(word.to_string());
                }
            } else {
                i += 1;
            }
        }
    }
    hits
}

fn strip_double_quoted(line: &str) -> String {
    let mut out = String::with_capacity(line.len());
    let mut in_str = false;
    let mut prev_bs = false;
    for ch in line.chars() {
        if in_str {
            if ch == '"' && !prev_bs {
                in_str = false;
                out.push(' ');
            }
            prev_bs = ch == '\\' && !prev_bs;
        } else if ch == '"' {
            in_str = true;
            prev_bs = false;
        } else {
            out.push(ch);
        }
    }
    out
}

fn take_ident(s: &str, allow_dot: bool) -> &str {
    let mut end = 0;
    for (i, ch) in s.char_indices() {
        let ok = ch.is_ascii_alphanumeric()
            || ch == '_'
            || ch == '\''
            || (allow_dot && ch == '.');
        if ok {
            end = i + ch.len_utf8();
        } else {
            break;
        }
    }
    &s[..end]
}

fn parse_namespace_line(trimmed: &str) -> Option<&str> {
    let rest = trimmed.strip_prefix("namespace")?;
    let first = rest.chars().next()?;
    if !first.is_whitespace() {
        return None;
    }
    let name = take_ident(rest.trim_start(), true);
    if name.is_empty() {
        None
    } else {
        Some(name)
    }
}

fn parse_end_line(trimmed: &str) -> Option<Option<&str>> {
    let rest = trimmed.strip_prefix("end")?;
    if rest.is_empty() {
        return Some(None);
    }
    let first = rest.chars().next()?;
    if !first.is_whitespace() {
        return None;
    }
    let name = take_ident(rest.trim_start(), true);
    if name.is_empty() {
        Some(None)
    } else {
        Some(Some(name))
    }
}

/// Extract fully qualified `theorem`/`lemma`/`def`/`abbrev` names for Palomar Challenge/Solution.
pub fn extract_lean_declarations(text: &str) -> BTreeSet<String> {
    let code = strip_lean_comments_preserve_newlines(text);
    let mut ns_stack: Vec<(String, Vec<String>)> = Vec::new();
    let mut decls = BTreeSet::new();

    for raw in code.lines() {
        let line = raw.trim();
        if line.is_empty() {
            continue;
        }
        if let Some(ns) = parse_namespace_line(line) {
            let parts = ns.split('.').map(|s| s.to_string()).collect();
            ns_stack.push((ns.to_string(), parts));
            continue;
        }
        if let Some(target) = parse_end_line(line) {
            if let Some((top, _)) = ns_stack.last() {
                if target.is_none() || target == Some(top.as_str()) {
                    ns_stack.pop();
                }
            }
            continue;
        }
        // Strip leading modifiers: private|protected|public|noncomputable|unsafe
        let mut rest = line;
        loop {
            let mut matched = false;
            for kw in &["private", "protected", "public", "noncomputable", "unsafe"] {
                if let Some(after) = rest.strip_prefix(kw) {
                    if after.starts_with(char::is_whitespace) {
                        rest = after.trim_start();
                        matched = true;
                        break;
                    }
                }
            }
            if !matched {
                break;
            }
        }
        for kw in &["theorem", "lemma", "def", "abbrev"] {
            if let Some(after) = rest.strip_prefix(kw) {
                if after.starts_with(char::is_whitespace) {
                    let name = take_ident(after.trim_start(), true);
                    if !name.is_empty() {
                        let mut full_parts: Vec<&str> = Vec::new();
                        for (_, parts) in &ns_stack {
                            for p in parts {
                                full_parts.push(p.as_str());
                            }
                        }
                        full_parts.push(name);
                        decls.insert(full_parts.join("."));
                    }
                    break;
                }
            }
        }
    }
    decls
}

/// Extract all imported module names (`import ...`, `public import ...`, `meta import ...`).
pub fn extract_imports(code: &str) -> Vec<String> {
    let mut out = Vec::new();
    for raw in code.lines() {
        let mut s = raw.trim_start();
        for pref in &["public", "meta"] {
            if let Some(after) = s.strip_prefix(pref) {
                if after.starts_with(char::is_whitespace) {
                    s = after.trim_start();
                    break;
                }
            }
        }
        if let Some(after) = s.strip_prefix("import") {
            if after.starts_with(char::is_whitespace) {
                let mod_name = take_ident(after.trim_start(), true);
                if !mod_name.is_empty() {
                    out.push(mod_name.to_string());
                }
            }
        }
    }
    out
}

fn is_decl_boundary_line(trimmed: &str) -> bool {
    let s = trimmed
        .strip_prefix("private")
        .and_then(|r| if r.starts_with(char::is_whitespace) { Some(r.trim_start()) } else { None })
        .unwrap_or(trimmed);
    for kw in &[
        "theorem",
        "lemma",
        "def",
        "noncomputable def",
        "structure",
        "inductive",
        "namespace",
        "end",
        "#print",
    ] {
        if let Some(after) = s.strip_prefix(kw) {
            if after.is_empty() || after.starts_with(char::is_whitespace) {
                return true;
            }
        }
    }
    false
}

fn detect_has_binders(after_name: &str) -> bool {
    if after_name.contains('∀') {
        return true;
    }
    // Check word-bounded `forall`
    let bytes = after_name.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if is_ascii_word(bytes[i]) {
            let start = i;
            while i < bytes.len() && is_ascii_word(bytes[i]) {
                i += 1;
            }
            if &after_name[start..i] == "forall" {
                return true;
            }
        } else {
            i += 1;
        }
    }
    // Check `[\(\{\[]\s*[A-Za-z0-9_ ]+:`
    for (idx, b) in bytes.iter().enumerate() {
        if matches!(*b, b'(' | b'{' | b'[') {
            let mut j = idx + 1;
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            let name_start = j;
            while j < bytes.len()
                && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_' || bytes[j] == b' ')
            {
                j += 1;
            }
            if j > name_start && j < bytes.len() && bytes[j] == b':' {
                return true;
            }
        }
    }
    false
}

fn detect_is_bare_decide(body: &str) -> bool {
    let trimmed = body.trim();
    if let Some(rest) = trimmed.strip_prefix("by") {
        if rest.starts_with(char::is_whitespace) && rest.trim() == "decide" {
            return true;
        }
    }
    false
}

pub fn iter_lean_files(dir: &Path, skip_git: bool) -> Result<Vec<PathBuf>, String> {
    let mut out = Vec::new();
    fn walk(cur: &Path, skip_git: bool, out: &mut Vec<PathBuf>) -> Result<(), String> {
        let mut entries: Vec<PathBuf> = fs::read_dir(cur)
            .map_err(|e| format!("read_dir {}: {}", cur.display(), e))?
            .filter_map(|e| e.ok().map(|de| de.path()))
            .collect();
        entries.sort();
        let mut subdirs = Vec::new();
        for path in entries {
            let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
            let meta = fs::symlink_metadata(&path)
                .map_err(|e| format!("symlink_metadata {}: {}", path.display(), e))?;
            if meta.file_type().is_symlink() {
                if name.ends_with(".lean") {
                    out.push(path);
                }
                continue;
            }
            if meta.is_dir() {
                if name == ".lake" || (skip_git && name == ".git") {
                    continue;
                }
                subdirs.push(path);
            } else if meta.is_file() && name.ends_with(".lean") {
                out.push(path);
            }
        }
        for sd in subdirs {
            walk(&sd, skip_git, out)?;
        }
        Ok(())
    }
    walk(dir, skip_git, &mut out)?;
    Ok(out)
}

/// Parse Lean declarations, `#print axioms` targets, and forbidden tokens in `proj_dir`,
/// mirroring `tests/formalization_audit.py::parse_lean_project`.
pub fn parse_lean_project(root: &Path, proj_dir: &Path) -> Result<LeanProjectScan, String> {
    let mut decls = BTreeMap::new();
    let mut printed = BTreeSet::new();
    let mut forbidden_hits = Vec::new();

    let mut challenge_paths: BTreeSet<PathBuf> = BTreeSet::new();
    let cmp_cfg_path = proj_dir.join("comparator.json");
    if cmp_cfg_path.is_file() {
        let rel_cfg = cmp_cfg_path
            .strip_prefix(root)
            .unwrap_or(&cmp_cfg_path)
            .to_string_lossy()
            .replace('\\', "/");
        match fs::read_to_string(&cmp_cfg_path).and_then(|s| {
            parse_json(&s).map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))
        }) {
            Ok(cfg) => {
                if let Some(ch_mod) = cfg.get("challenge_module").and_then(|v| v.as_str().ok()) {
                    if !ch_mod.is_empty() {
                        let ch_rel = format!("{}.lean", ch_mod.replace('.', "/"));
                        if let Ok(canon) = proj_dir.join(ch_rel).canonicalize() {
                            challenge_paths.insert(canon);
                        }
                    }
                }
            }
            Err(e) => forbidden_hits.push(format!("{}: invalid JSON ({})", rel_cfg, e)),
        }
    }

    let files = iter_lean_files(proj_dir, false)?;
    for lean_file in files {
        let raw = fs::read_to_string(&lean_file)
            .map_err(|e| format!("read {}: {}", lean_file.display(), e))?;
        let code = strip_lean_comments_compact(&raw);
        let rel = lean_file
            .strip_prefix(root)
            .unwrap_or(&lean_file)
            .to_string_lossy()
            .replace('\\', "/");
        let is_challenge = lean_file
            .canonicalize()
            .map(|c| challenge_paths.contains(&c))
            .unwrap_or(false);

        let tokens: &[&str] = if is_challenge {
            &[
                "sorryAx",
                "admit",
                "native_decide",
                "unsafe",
                "axiom",
                "partial",
                "extern",
                "implemented_by",
                "csimp",
                "skipKernelTC",
                "byAsSorry",
                "ofReduceBool",
                "ofReduceNat",
                "trustCompiler",
                "lcProof",
                "lcErased",
                "lcUnreachable",
                "lcAny",
                "unsafeCast",
                "unsafeIO",
                "unsafeBaseIO",
                "unsafeEIO",
                "reallyUnsafePtrEq",
                "loadDynlib",
                "importModules",
            ]
        } else {
            &[
                "sorry",
                "sorryAx",
                "admit",
                "native_decide",
                "unsafe",
                "axiom",
                "partial",
                "extern",
                "implemented_by",
                "csimp",
                "skipKernelTC",
                "byAsSorry",
                "ofReduceBool",
                "ofReduceNat",
                "trustCompiler",
                "lcProof",
                "lcErased",
                "lcUnreachable",
                "lcAny",
                "unsafeCast",
                "unsafeIO",
                "unsafeBaseIO",
                "unsafeEIO",
                "reallyUnsafePtrEq",
                "loadDynlib",
                "importModules",
            ]
        };
        for tok in find_forbidden_tokens(&code, tokens, true) {
            forbidden_hits.push(format!("{}: forbidden token '{}'", rel, tok));
        }

        if is_challenge {
            continue;
        }

        // Collect `#print axioms <decl>`
        for line in code.lines() {
            let tr = line.trim_start();
            if let Some(after) = tr.strip_prefix("#print") {
                if after.starts_with(char::is_whitespace) {
                    let after_p = after.trim_start();
                    if let Some(after_ax) = after_p.strip_prefix("axioms") {
                        if after_ax.starts_with(char::is_whitespace) {
                            let target = take_ident(after_ax.trim_start(), true);
                            if !target.is_empty() {
                                printed.insert(target.to_string());
                            }
                        }
                    }
                }
            }
        }

        // Line-wise namespace + theorem/lemma scan
        let mut ns_stack: Vec<String> = Vec::new();
        let lines: Vec<&str> = code.lines().collect();
        let mut idx = 0;
        while idx < lines.len() {
            let line = lines[idx];
            let trimmed = line.trim_start();
            if let Some(ns) = parse_namespace_line(trimmed) {
                ns_stack.push(ns.to_string());
                idx += 1;
                continue;
            }
            if let Some(Some(end_ns)) = parse_end_line(trimmed) {
                if ns_stack.last().map(|s| s.as_str()) == Some(end_ns) {
                    ns_stack.pop();
                    idx += 1;
                    continue;
                }
            }
            let (is_private, after_priv) = if let Some(after) = trimmed.strip_prefix("private") {
                if after.starts_with(char::is_whitespace) {
                    (true, after.trim_start())
                } else {
                    (false, trimmed)
                }
            } else {
                (false, trimmed)
            };
            let matched_thm = ["theorem", "lemma"].iter().find_map(|&kw| {
                let after = after_priv.strip_prefix(kw)?;
                if !after.starts_with(char::is_whitespace) {
                    return None;
                }
                let name = take_ident(after.trim_start(), false);
                if name.is_empty() {
                    None
                } else {
                    Some((kw, name))
                }
            });
            if let Some((kind, short_name)) = matched_thm {
                let full_name = if ns_stack.is_empty() {
                    short_name.to_string()
                } else {
                    format!("{}.{}", ns_stack.join("."), short_name)
                };
                let mut block_lines = vec![line];
                let mut j = idx + 1;
                while j < lines.len() {
                    if is_decl_boundary_line(lines[j].trim_start()) {
                        break;
                    }
                    block_lines.push(lines[j]);
                    j += 1;
                }
                let block = block_lines.join("\n");
                let (header, body) = match block.split_once(":=") {
                    Some((h, b)) => (h, b),
                    None => (block.as_str(), ""),
                };
                let after_name = header
                    .split_once(short_name)
                    .map(|(_, r)| r)
                    .unwrap_or(header);
                let has_binders = detect_has_binders(after_name);
                let is_bare_decide = detect_is_bare_decide(body);
                decls.insert(
                    full_name,
                    LeanDeclMeta {
                        file: rel.clone(),
                        kind: kind.to_string(),
                        is_private,
                        has_binders,
                        is_bare_decide,
                    },
                );
                idx = j;
                continue;
            }
            idx += 1;
        }
    }

    Ok(LeanProjectScan {
        decls,
        printed,
        forbidden_hits,
    })
}

/// Canonical 3-language (Lean 4 / Rust / Python) linear-time state-machine lexer.
fn is_lean_ident_char_lex(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '\''
}

/// Matches `PalomarBot.Lexer.stripLeanCommentsAndStrings` byte-for-byte:
/// strips nested `/- ... -/` block comments, `-- ...` line comments, `"..."`
/// string literals, and `r#+"..."#+` raw string literals (emitting `""` and
/// preserving `\n`).
pub fn strip_lean_comments_and_strings(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let n = chars.len();
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    let mut depth: usize = 0;
    let mut in_line = false;
    let mut in_str = false;
    let mut raw_hashes: usize = 0;
    let mut prev_ident = false;

    while i < n {
        let c = chars[i];
        if in_line {
            if c == '\n' {
                in_line = false;
                prev_ident = false;
                out.push('\n');
            }
            i += 1;
        } else if depth > 0 {
            if c == '/' && i + 1 < n && chars[i + 1] == '-' {
                depth += 1;
                i += 2;
            } else if c == '-' && i + 1 < n && chars[i + 1] == '/' {
                depth -= 1;
                if depth == 0 {
                    prev_ident = false;
                }
                i += 2;
            } else {
                if c == '\n' {
                    out.push('\n');
                }
                i += 1;
            }
        } else if in_str {
            if c == '\\' && i + 1 < n {
                if chars[i + 1] == '\n' {
                    out.push('\n');
                }
                i += 2;
            } else if c == '\\' {
                i += 1;
            } else if c == '"' {
                in_str = false;
                prev_ident = false;
                out.push('"');
                i += 1;
            } else {
                if c == '\n' {
                    out.push('\n');
                }
                i += 1;
            }
        } else if raw_hashes > 0 {
            if c == '"' && i + raw_hashes < n && chars[i + 1..=i + raw_hashes].iter().all(|&h| h == '#') {
                out.push('"');
                i += 1 + raw_hashes;
                raw_hashes = 0;
                prev_ident = false;
            } else {
                if c == '\n' {
                    out.push('\n');
                }
                i += 1;
            }
        } else if c == '/' && i + 1 < n && chars[i + 1] == '-' {
            depth = 1;
            i += 2;
        } else if c == '-' && i + 1 < n && chars[i + 1] == '-' {
            in_line = true;
            i += 2;
        } else if c == '"' {
            in_str = true;
            out.push('"');
            i += 1;
        } else if !prev_ident && c == 'r' && i + 1 < n && chars[i + 1] == '#' {
            let mut j = i + 1;
            while j < n && chars[j] == '#' {
                j += 1;
            }
            if j < n && chars[j] == '"' {
                raw_hashes = j - (i + 1);
                out.push('"');
                i = j + 1;
            } else {
                prev_ident = true;
                out.push('r');
                i += 1;
            }
        } else {
            prev_ident = is_lean_ident_char_lex(c);
            out.push(c);
            i += 1;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    struct SplitMix64(u64);
    impl SplitMix64 {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
            z ^ (z >> 31)
        }
    }

    #[test]
    fn strip_lean_comments_and_strings_edge_cases() {
        assert_eq!(strip_lean_comments_and_strings("a /- /- nested -/ -/ b"), "a  b");
        assert_eq!(strip_lean_comments_and_strings("def s := \"-- not comment /- nope\""), "def s := \"\"");
        assert_eq!(strip_lean_comments_and_strings("x -- \"quote\" in comment\ny"), "x \ny");
        assert_eq!(strip_lean_comments_and_strings("s = \"a\\\"b\\\\c\""), "s = \"\"");
        assert_eq!(
            strip_lean_comments_and_strings("def a := r#\"\\\"#\ntheorem t : 1 = 1 := rfl\ndef b := r#\"x\"y\"#"),
            "def a := \"\"\ntheorem t : 1 = 1 := rfl\ndef b := \"\""
        );
        assert_eq!(strip_lean_comments_and_strings("def s := r##\"foo \"# bar\"##"), "def s := \"\"");
        assert_eq!(strip_lean_comments_and_strings("bar#\"x\"#"), "bar#\"\"#");
    }

    #[test]
    fn splitmix64_lean_lex_fuzz_preserves_newlines_and_never_panics() {
        let mut rng = SplitMix64(0x1EA4_2026_1212);
        let atoms = ["/-", "-/", "--", "\"", "\\\"", "\\\\", "r#\"", "\"#", "r##\"", "\"##", "\n", "theorem ", "sorry", "change ", "α", "↔", " "];
        for _ in 0..500usize {
            let len = (rng.next() % 24) as usize + 1;
            let mut s = String::new();
            for _ in 0..len {
                s.push_str(atoms[(rng.next() as usize) % atoms.len()]);
            }
            let out = strip_lean_comments_and_strings(&s);
            assert_eq!(
                s.matches('\n').count(),
                out.matches('\n').count(),
                "newline count mismatch for {:?}",
                s
            );
            let _ = has_module_header(&s);
            let _ = strip_lean_comments_preserve_newlines(&s);
        }
    }
}

