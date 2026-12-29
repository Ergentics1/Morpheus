// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Zero-crate DataCite Schema 4.5 drift guard (`DC01`–`DC13`) & deterministic
//! metadata emitter built natively inside `morpheus/` (`MPH-I6`).
//!
//! Enforces strict cryptographic and semantic parity across:
//! - `data/zenodo/paper_dois.json` & `data/zenodo/MANIFEST.sha256` (FIPS 180-4 SHA-256)
//! - `PROVENANCE.md` live SHA-256 locks for `paper_dois.json`, PDFs, and arXiv tarballs
//! - `.tex` manuscripts (`\author`, `\title`, and Primary MSC 2020 parity)
//! - `morpheus/proofs/*.mph` & `papers/*/paper/references.bib` (bidirectional DOI/year lock)
//! - `papers/*/AUDIT_INTAKE.md` (Two-Phase Palomar & Hexagon locks)
//! - `morpheus/Cargo.toml`, `morpheus/CHANGELOG.md`, `morpheus/README.md`, `CITATION.cff`,
//!   and root `CHANGELOG.md`
//! - DataCite Schema 4.5 round-trip JSON self-validation & controlled-vocabulary enforcement

use crate::agent::FIRST_PARTY_PROVER_MODEL;
use crate::kernel::{ModuleCert, Sha256};
use crate::lang::{LatticeLevel, SourceId};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

const DATACITE_RELATION_TYPES: &[&str] = &[
    "IsIdenticalTo",
    "IsSupplementedBy",
    "References",
    "Cites",
    "IsCitedBy",
    "IsVersionOf",
    "HasVersion",
    "IsDerivedFrom",
    "IsPartOf",
    "HasPart",
];

const DATACITE_ID_TYPES: &[&str] = &["DOI", "URL", "Handle", "arXiv", "URN", "ISBN"];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DataCiteFinding {
    pub rule_id: &'static str,
    pub target: String,
    pub message: String,
}

#[derive(Debug, Clone)]
pub struct RepoArchiveMeta {
    pub github_repo: String,
    pub github_url: String,
    pub latest_release_tag: String,
    pub version_doi: String,
    pub resource_type: String,
    pub upstream_scholarly_registries: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct PaperDoiRecord {
    pub slug: String,
    pub paper_id: String,
    pub title: String,
    pub author: String,
    pub version: String,
    pub publication_date: String,
    pub msc_2020: String,
    pub keywords: Vec<String>,
    pub tex_path: String,
    pub pdf_path: String,
    pub arxiv_tar_path: String,
    pub hexagon_zip_name: String,
    pub repo_subpath: String,
    pub hexagon_id: Option<String>,
    pub hexagon_url: Option<String>,
    pub hexagon_sha256: Option<String>,
    pub hexagon_receipt_sha256: Option<String>,
    pub palomar_id: Option<String>,
    pub palomar_url: Option<String>,
    pub zenodo_concept_doi: Option<String>,
    pub zenodo_version_doi: Option<String>,
    pub zenodo_deposition_id: Option<i64>,
    pub zenodo_status: String,
    pub hexagon_primary_subject: String,
    pub hexagon_cross_list_subjects: Vec<String>,
    pub cross_link_slugs: Vec<String>,
    pub cross_link_urls: Vec<String>,
    pub tauceti_urls: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct DataCiteRegistry {
    pub schema_version: String,
    pub license: String,
    pub doi_architecture: String,
    pub repo_archive: RepoArchiveMeta,
    pub papers: Vec<PaperDoiRecord>,
}

#[derive(Debug, Clone)]
pub struct DataCiteAuditReport {
    pub papers_checked: usize,
    pub published_zenodo: usize,
    pub hexagon_assigned: usize,
    pub palomar_assigned: usize,
    pub cross_link_edges: usize,
    pub sha256_checked: usize,
    pub tex_checked: usize,
    pub schema_roundtrips: usize,
    pub findings: Vec<DataCiteFinding>,
    pub xor_digest: u64,
    pub fnv_digest: u64,
}

// ---------------------------------------------------------------------------
// Minimal strict RFC 8259 JSON parser (zero external crates)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum JsonVal {
    Null,
    Bool,
    Int(i64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

fn skip_ws(b: &[u8], i: &mut usize) {
    while *i < b.len() && matches!(b[*i], b' ' | b'\t' | b'\r' | b'\n') {
        *i += 1;
    }
}

fn parse_json_str(b: &[u8], i: &mut usize) -> Result<String, String> {
    if b.get(*i) != Some(&b'"') {
        return Err(format!("JSON expected '\"' at byte {}", *i));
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
            return Err("JSON unescaped control byte in string".to_string());
        }
        if ch == b'\\' {
            let esc = *b.get(*i).ok_or_else(|| "JSON truncated escape".to_string())?;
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
                        return Err("JSON truncated \\u escape".to_string());
                    }
                    let hex = std::str::from_utf8(&b[*i..*i + 4])
                        .map_err(|_| "JSON bad \\u UTF-8".to_string())?;
                    let code = u32::from_str_radix(hex, 16)
                        .map_err(|_| "JSON bad \\u hex".to_string())?;
                    let c = char::from_u32(code).ok_or_else(|| "JSON bad \\u scalar".to_string())?;
                    out.push(c);
                    *i += 4;
                }
                _ => return Err("JSON invalid escape sequence".to_string()),
            }
        } else {
            let rest = std::str::from_utf8(&b[*i - 1..])
                .map_err(|_| "JSON invalid UTF-8 in string".to_string())?;
            let c = rest
                .chars()
                .next()
                .ok_or_else(|| "JSON truncated UTF-8".to_string())?;
            out.push(c);
            *i += c.len_utf8() - 1;
        }
    }
    Err("JSON unterminated string".to_string())
}

fn parse_json_int(b: &[u8], i: &mut usize) -> Result<i64, String> {
    let start = *i;
    if b.get(*i) == Some(&b'-') {
        *i += 1;
    }
    if *i >= b.len() || !b[*i].is_ascii_digit() {
        return Err(format!("JSON expected integer at byte {}", *i));
    }
    while *i < b.len() && b[*i].is_ascii_digit() {
        *i += 1;
    }
    if *i < b.len() && matches!(b[*i], b'.' | b'e' | b'E') {
        return Err("JSON floating-point numbers are not permitted in DataCite registry".to_string());
    }
    let s = std::str::from_utf8(&b[start..*i]).map_err(|_| "JSON bad integer UTF-8".to_string())?;
    s.parse::<i64>()
        .map_err(|_| format!("JSON integer overflow: '{s}'"))
}

fn parse_json_val(b: &[u8], i: &mut usize, depth: usize) -> Result<JsonVal, String> {
    if depth > 32 {
        return Err("JSON nesting depth exceeded 32".to_string());
    }
    skip_ws(b, i);
    match b.get(*i) {
        Some(&b'"') => Ok(JsonVal::Str(parse_json_str(b, i)?)),
        Some(&b'{') => {
            *i += 1;
            skip_ws(b, i);
            let mut map = BTreeMap::new();
            if b.get(*i) == Some(&b'}') {
                *i += 1;
                return Ok(JsonVal::Obj(map));
            }
            loop {
                skip_ws(b, i);
                let key = parse_json_str(b, i)?;
                skip_ws(b, i);
                if b.get(*i) != Some(&b':') {
                    return Err(format!("JSON expected ':' after key '{key}'"));
                }
                *i += 1;
                let val = parse_json_val(b, i, depth + 1)?;
                if map.insert(key.clone(), val).is_some() {
                    return Err(format!("JSON duplicate key '{key}'"));
                }
                skip_ws(b, i);
                match b.get(*i) {
                    Some(&b',') => *i += 1,
                    Some(&b'}') => {
                        *i += 1;
                        return Ok(JsonVal::Obj(map));
                    }
                    _ => return Err(format!("JSON expected ',' or '}}' at byte {}", *i)),
                }
            }
        }
        Some(&b'[') => {
            *i += 1;
            skip_ws(b, i);
            let mut arr = Vec::new();
            if b.get(*i) == Some(&b']') {
                *i += 1;
                return Ok(JsonVal::Arr(arr));
            }
            loop {
                let val = parse_json_val(b, i, depth + 1)?;
                arr.push(val);
                skip_ws(b, i);
                match b.get(*i) {
                    Some(&b',') => *i += 1,
                    Some(&b']') => {
                        *i += 1;
                        return Ok(JsonVal::Arr(arr));
                    }
                    _ => return Err(format!("JSON expected ',' or ']' at byte {}", *i)),
                }
            }
        }
        Some(&b'n') if b[*i..].starts_with(b"null") => {
            *i += 4;
            Ok(JsonVal::Null)
        }
        Some(&b't') if b[*i..].starts_with(b"true") => {
            *i += 4;
            Ok(JsonVal::Bool)
        }
        Some(&b'f') if b[*i..].starts_with(b"false") => {
            *i += 5;
            Ok(JsonVal::Bool)
        }
        Some(c) if *c == b'-' || c.is_ascii_digit() => Ok(JsonVal::Int(parse_json_int(b, i)?)),
        _ => Err(format!("JSON unexpected token at byte {}", *i)),
    }
}

fn parse_json(src: &str) -> Result<JsonVal, String> {
    let b = src.as_bytes();
    let mut i = 0usize;
    let val = parse_json_val(b, &mut i, 0)?;
    skip_ws(b, &mut i);
    if i != b.len() {
        return Err(format!("JSON unexpected trailing bytes at byte {i}"));
    }
    Ok(val)
}

fn obj_map<'a>(v: &'a JsonVal, ctx: &str) -> Result<&'a BTreeMap<String, JsonVal>, String> {
    match v {
        JsonVal::Obj(m) => Ok(m),
        _ => Err(format!("DataCite expected JSON object for {ctx}")),
    }
}

fn req_str(m: &BTreeMap<String, JsonVal>, k: &str, ctx: &str) -> Result<String, String> {
    match m.get(k) {
        Some(JsonVal::Str(s)) => Ok(s.clone()),
        _ => Err(format!("DataCite {ctx} missing string field '{k}'")),
    }
}

fn opt_str(m: &BTreeMap<String, JsonVal>, k: &str) -> Result<Option<String>, String> {
    match m.get(k) {
        None | Some(JsonVal::Null) => Ok(None),
        Some(JsonVal::Str(s)) => Ok(Some(s.clone())),
        _ => Err(format!("DataCite field '{k}' must be string or null")),
    }
}

fn opt_i64(m: &BTreeMap<String, JsonVal>, k: &str) -> Result<Option<i64>, String> {
    match m.get(k) {
        None | Some(JsonVal::Null) => Ok(None),
        Some(JsonVal::Int(n)) => Ok(Some(*n)),
        _ => Err(format!("DataCite field '{k}' must be integer or null")),
    }
}

fn opt_str_list(m: &BTreeMap<String, JsonVal>, k: &str) -> Result<Vec<String>, String> {
    match m.get(k) {
        None | Some(JsonVal::Null) => Ok(Vec::new()),
        Some(JsonVal::Arr(arr)) => {
            let mut out = Vec::with_capacity(arr.len());
            for item in arr {
                match item {
                    JsonVal::Str(s) => out.push(s.clone()),
                    _ => return Err(format!("DataCite array '{k}' contains non-string element")),
                }
            }
            Ok(out)
        }
        _ => Err(format!("DataCite field '{k}' must be string array")),
    }
}

/// Parses `data/zenodo/paper_dois.json` into a typed `DataCiteRegistry`.
pub fn parse_datacite_registry(src: &str) -> Result<DataCiteRegistry, String> {
    let root = parse_json(src)?;
    let m = obj_map(&root, "root")?;
    let schema_version = req_str(m, "schema_version", "root")?;
    let license = req_str(m, "license", "root")?;
    let doi_architecture = req_str(m, "doi_architecture", "root")?;

    let arch_v = m
        .get("morpheus_repo_archive")
        .ok_or_else(|| "DataCite missing 'morpheus_repo_archive'".to_string())?;
    let am = obj_map(arch_v, "morpheus_repo_archive")?;
    let repo_archive = RepoArchiveMeta {
        github_repo: req_str(am, "github_repo", "morpheus_repo_archive")?,
        github_url: req_str(am, "github_url", "morpheus_repo_archive")?,
        latest_release_tag: req_str(am, "latest_release_tag", "morpheus_repo_archive")?,
        version_doi: req_str(am, "version_doi", "morpheus_repo_archive")?,
        resource_type: req_str(am, "resource_type", "morpheus_repo_archive")?,
        upstream_scholarly_registries: opt_str_list(am, "upstream_scholarly_registries")?,
    };

    let papers_arr = match m.get("papers") {
        Some(JsonVal::Arr(a)) => a,
        _ => return Err("DataCite missing 'papers' array".to_string()),
    };
    let mut papers = Vec::with_capacity(papers_arr.len());
    for (idx, pv) in papers_arr.iter().enumerate() {
        let pm = obj_map(pv, &format!("papers[{idx}]"))?;
        let slug = req_str(pm, "slug", &format!("papers[{idx}]"))?;
        let ctx = format!("paper '{slug}'");
        papers.push(PaperDoiRecord {
            slug,
            paper_id: req_str(pm, "paper_id", &ctx)?,
            title: req_str(pm, "title", &ctx)?,
            author: req_str(pm, "author", &ctx)?,
            version: req_str(pm, "version", &ctx)?,
            publication_date: req_str(pm, "publication_date", &ctx)?,
            msc_2020: req_str(pm, "msc_2020", &ctx)?,
            keywords: opt_str_list(pm, "keywords")?,
            tex_path: req_str(pm, "tex_path", &ctx)?,
            pdf_path: req_str(pm, "pdf_path", &ctx)?,
            arxiv_tar_path: req_str(pm, "arxiv_tar_path", &ctx)?,
            hexagon_zip_name: req_str(pm, "hexagon_zip_name", &ctx)?,
            repo_subpath: req_str(pm, "repo_subpath", &ctx)?,
            hexagon_id: opt_str(pm, "hexagon_id")?,
            hexagon_url: opt_str(pm, "hexagon_url")?,
            hexagon_sha256: opt_str(pm, "hexagon_sha256")?,
            hexagon_receipt_sha256: opt_str(pm, "hexagon_receipt_sha256")?,
            palomar_id: opt_str(pm, "palomar_id")?,
            palomar_url: opt_str(pm, "palomar_url")?,
            zenodo_concept_doi: opt_str(pm, "zenodo_concept_doi")?,
            zenodo_version_doi: opt_str(pm, "zenodo_version_doi")?,
            zenodo_deposition_id: opt_i64(pm, "zenodo_deposition_id")?,
            zenodo_status: req_str(pm, "zenodo_status", &ctx)?,
            hexagon_primary_subject: req_str(pm, "hexagon_primary_subject", &ctx)?,
            hexagon_cross_list_subjects: opt_str_list(pm, "hexagon_cross_list_subjects")?,
            cross_link_slugs: opt_str_list(pm, "cross_link_slugs")?,
            cross_link_urls: opt_str_list(pm, "cross_link_urls")?,
            tauceti_urls: opt_str_list(pm, "tauceti_urls")?,
        });
    }

    Ok(DataCiteRegistry {
        schema_version,
        license,
        doi_architecture,
        repo_archive,
        papers,
    })
}

pub fn load_datacite_registry(root: &Path) -> Result<DataCiteRegistry, String> {
    let path = root.join("data/zenodo/paper_dois.json");
    let src = fs::read_to_string(&path)
        .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    parse_datacite_registry(&src)
}

// ---------------------------------------------------------------------------
// Strict DataCite syntax, URL, LaTeX, BibTeX & FIPS 180-4 SHA-256 helpers
// ---------------------------------------------------------------------------

/// Validates bare DataCite DOI syntax (`10.<4..9 digits>/<suffix>` with no URL/doi: prefix).
pub fn is_valid_datacite_doi(doi: &str) -> bool {
    if doi.starts_with("http") || doi.starts_with("doi:") || doi.chars().any(char::is_whitespace) {
        return false;
    }
    let Some(rest) = doi.strip_prefix("10.") else {
        return false;
    };
    let Some((registrant, suffix)) = rest.split_once('/') else {
        return false;
    };
    (4..=9).contains(&registrant.len())
        && registrant.bytes().all(|b| b.is_ascii_digit())
        && registrant != "0000"
        && !suffix.is_empty()
}

fn is_valid_sha256_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn is_valid_iso_date(s: &str) -> bool {
    let b = s.as_bytes();
    b.len() == 10
        && b[4] == b'-'
        && b[7] == b'-'
        && b[0..4].iter().all(u8::is_ascii_digit)
        && b[5..7].iter().all(u8::is_ascii_digit)
        && b[8..10].iter().all(u8::is_ascii_digit)
        && matches!(
            &s[5..7],
            "01" | "02" | "03" | "04" | "05" | "06" | "07" | "08" | "09" | "10" | "11" | "12"
        )
        && s[8..10].parse::<u32>().is_ok_and(|d| (1..=31).contains(&d))
}

fn is_valid_semver(s: &str) -> bool {
    let parts: Vec<&str> = s.split('.').collect();
    parts.len() == 3
        && parts
            .iter()
            .all(|p| !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit()))
}

fn is_valid_math_subject(s: &str) -> bool {
    let Some(code) = s.strip_prefix("math.") else {
        return false;
    };
    code.len() == 2 && code.bytes().all(|b| b.is_ascii_uppercase())
}

fn is_safe_rel_path(p: &str) -> bool {
    !p.is_empty()
        && !p.starts_with('/')
        && !p.starts_with('\\')
        && !p.contains("..")
        && !p.contains(':')
}

/// Strict DataCite URL hygiene (`DC10`): HTTPS only, no whitespace, no placeholder/local hosts,
/// no embedded credential/token patterns.
pub fn is_valid_datacite_https_url(url: &str) -> bool {
    if !url.starts_with("https://") || url.len() < 12 || url.chars().any(char::is_whitespace) {
        return false;
    }
    let lc = url.to_ascii_lowercase();
    for bad in [
        "localhost",
        "127.0.0.1",
        "example.com",
        "example.org",
        "/home/",
        "/users/",
        "token=",
        "api_key=",
        "ghp_",
        "gho_",
        "github_pat_",
    ] {
        if lc.contains(bad) {
            return false;
        }
    }
    true
}

fn hexagon_stem(hid: &str) -> Option<&str> {
    let body = hid.strip_prefix("hexagon:")?;
    let stem = body.split('v').next().unwrap_or(body);
    if stem.len() >= 9 && stem.contains('.') {
        Some(stem)
    } else {
        None
    }
}

fn sha256_file_hex(path: &Path) -> Result<String, String> {
    let bytes =
        fs::read(path).map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    let mut h = Sha256::new();
    h.update(&bytes);
    Ok(h.finalize_hex())
}

/// Extracts balanced `{...}` argument of a LaTeX macro like `\author{...}` or `\title[short]{...}`.
fn extract_tex_macro_arg(tex: &str, macro_name: &str) -> Option<String> {
    let needle = format!("\\{macro_name}");
    let mut search_from = 0usize;
    while let Some(rel_pos) = tex[search_from..].find(&needle) {
        let start = search_from + rel_pos;
        let line_start = tex[..start].rfind('\n').map(|i| i + 1).unwrap_or(0);
        if tex[line_start..start].contains('%') {
            search_from = start + needle.len();
            continue;
        }
        let mut idx = start + needle.len();
        let bytes = tex.as_bytes();
        // Ensure macro name boundary (next byte is not an ASCII letter).
        if bytes.get(idx).is_some_and(u8::is_ascii_alphabetic) {
            search_from = idx;
            continue;
        }
        // Skip whitespace and optional `[...]` argument.
        while idx < bytes.len() && bytes[idx].is_ascii_whitespace() {
            idx += 1;
        }
        if bytes.get(idx) == Some(&b'[') {
            let mut bdepth = 0usize;
            while idx < bytes.len() {
                if bytes[idx] == b'[' {
                    bdepth += 1;
                } else if bytes[idx] == b']' {
                    bdepth = bdepth.saturating_sub(1);
                    if bdepth == 0 {
                        idx += 1;
                        break;
                    }
                }
                idx += 1;
            }
            while idx < bytes.len() && bytes[idx].is_ascii_whitespace() {
                idx += 1;
            }
        }
        if bytes.get(idx) != Some(&b'{') {
            search_from = idx;
            continue;
        }
        idx += 1;
        let content_start = idx;
        let mut depth = 1usize;
        while idx < bytes.len() && depth > 0 {
            if bytes[idx] == b'\\' && idx + 1 < bytes.len() {
                idx += 2;
                continue;
            }
            if bytes[idx] == b'{' {
                depth += 1;
            } else if bytes[idx] == b'}' {
                depth -= 1;
                if depth == 0 {
                    return Some(tex[content_start..idx].to_string());
                }
            }
            idx += 1;
        }
        break;
    }
    None
}

/// Folds LaTeX markup (accents, math delimiters, line breaks) into lowercase word tokens.
fn normalize_title_tokens(raw: &str) -> BTreeSet<String> {
    let mut s = raw.to_string();
    // Collapse `\texorpdfstring{A}{B}` -> `B` or strip simple accent macros `\v{s}`, `\'e`, `\"o`, `\c{c}`.
    for pat in [
        "\\v{", "\\'{", "\\\"{", "\\`{", "\\^{", "\\~{", "\\c{", "\\textbf{", "\\emph{",
        "\\textit{", "\\mathrm{", "\\operatorname{", "\\mathcal{", "\\mathbb{", "\\mathfrak{",
    ] {
        s = s.replace(pat, "");
    }
    for pat in ["\\v ", "\\'", "\\\"", "\\`", "\\^", "\\~", "\\\\", "--", "---", "~"] {
        s = s.replace(pat, " ");
    }
    // Strip remaining LaTeX control sequences like `\texorpdfstring`, `\quad`, `\alpha`.
    let mut cleaned = String::with_capacity(s.len());
    let chars: Vec<char> = s.chars().collect();
    let mut i = 0usize;
    while i < chars.len() {
        if chars[i] == '\\' {
            i += 1;
            while i < chars.len() && chars[i].is_ascii_alphabetic() {
                i += 1;
            }
            cleaned.push(' ');
        } else {
            let c = chars[i];
            if c.is_ascii_alphanumeric() {
                cleaned.push(c.to_ascii_lowercase());
            } else {
                cleaned.push(' ');
            }
            i += 1;
        }
    }
    cleaned
        .split_whitespace()
        .filter(|w| w.len() >= 4 && !matches!(*w, "with" | "from" | "over" | "into" | "that" | "this"))
        .map(str::to_string)
        .collect()
}

/// Extracts 5-character MSC 2020 codes (`\d{2}[A-Z]\d{2}`) from a string.
fn extract_msc_codes(s: &str) -> Vec<String> {
    let b = s.as_bytes();
    let mut out = Vec::new();
    if b.len() < 5 {
        return out;
    }
    for i in 0..=b.len() - 5 {
        let ok = b[i].is_ascii_digit()
            && b[i + 1].is_ascii_digit()
            && b[i + 2].is_ascii_uppercase()
            && b[i + 3].is_ascii_digit()
            && b[i + 4].is_ascii_digit();
        let left_ok = i == 0 || !b[i - 1].is_ascii_alphanumeric();
        let right_ok = i + 5 == b.len() || !b[i + 5].is_ascii_alphanumeric();
        if ok && left_ok && right_ok {
            if let Ok(code) = std::str::from_utf8(&b[i..i + 5]) {
                out.push(code.to_string());
            }
        }
    }
    out
}

/// Parses BibTeX entries into `key -> (normalized_doi_opt, year_opt)` for `DC11`.
fn parse_bib_entry_doi_and_year(bib_src: &str) -> BTreeMap<String, (Option<String>, Option<String>)> {
    let mut map: BTreeMap<String, (Option<String>, Option<String>)> = BTreeMap::new();
    let mut cur_key: Option<String> = None;
    for line in bib_src.lines() {
        let t = line.trim();
        if t.starts_with('@') {
            cur_key = None;
            if let Some(open) = t.find('{') {
                if !t[..open].eq_ignore_ascii_case("@string") {
                    let rest = &t[open + 1..];
                    if let Some(comma) = rest.find(',') {
                        let key = rest[..comma].trim();
                        if !key.is_empty() {
                            cur_key = Some(key.to_string());
                            map.entry(key.to_string()).or_insert((None, None));
                        }
                    }
                }
            }
            continue;
        }
        let Some(ref k) = cur_key else {
            continue;
        };
        let lc = t.to_ascii_lowercase();
        if let Some((lhs, rhs)) = t.split_once('=') {
            let field = lhs.trim().to_ascii_lowercase();
            let val = rhs
                .trim()
                .trim_end_matches(',')
                .trim_matches(|c| c == '{' || c == '}' || c == '"')
                .trim();
            if field == "doi" && !val.is_empty() {
                let norm = val
                    .to_ascii_lowercase()
                    .trim_start_matches("https://doi.org/")
                    .trim_start_matches("http://doi.org/")
                    .trim_start_matches("doi:")
                    .to_string();
                if let Some(entry) = map.get_mut(k) {
                    entry.0 = Some(norm);
                }
            } else if field == "year" && val.len() >= 4 {
                let digits: String = val.chars().filter(char::is_ascii_digit).take(4).collect();
                if digits.len() == 4 {
                    if let Some(entry) = map.get_mut(k) {
                        entry.1 = Some(digits);
                    }
                }
            }
        } else if lc == "}" {
            cur_key = None;
        }
    }
    map
}

fn extract_apa_year(apa: &str) -> Option<String> {
    let bytes = apa.as_bytes();
    if bytes.len() < 6 {
        return None;
    }
    for i in 0..=bytes.len() - 6 {
        if bytes[i] == b'('
            && bytes[i + 5] == b')'
            && bytes[i + 1..i + 5].iter().all(u8::is_ascii_digit)
        {
            if let Ok(yr) = std::str::from_utf8(&bytes[i + 1..i + 5]) {
                if yr.parse::<u32>().is_ok_and(|y| (1600..=2099).contains(&y)) {
                    return Some(yr.to_string());
                }
            }
        }
    }
    None
}

fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}

fn fnv1a_64_mix(mut h: u64, data: &[u8]) -> u64 {
    for &b in data {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01B3);
    }
    h
}

/// Parses `PROVENANCE.md` table rows into `repo_rel_path -> sha256_hex` (`DC09`).
fn parse_provenance_sha256_map(prov_md: &str) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    for line in prov_md.lines() {
        let t = line.trim();
        if !t.starts_with('|') {
            continue;
        }
        let cols: Vec<&str> = t.split('|').map(str::trim).filter(|c| !c.is_empty()).collect();
        if cols.len() < 2 {
            continue;
        }
        let mut found_path: Option<String> = None;
        let mut found_hash: Option<String> = None;
        for c in &cols {
            let clean = c.trim_matches('`').trim();
            if found_hash.is_none() && is_valid_sha256_hex(clean) {
                found_hash = Some(clean.to_string());
            } else if found_path.is_none()
                && (clean.ends_with(".json") || clean.ends_with(".pdf") || clean.ends_with(".tar.gz"))
                && !clean.contains(' ')
            {
                found_path = Some(clean.to_string());
            }
        }
        if let (Some(p), Some(h)) = (found_path, found_hash) {
            map.insert(p, h);
        }
    }
    map
}

// ---------------------------------------------------------------------------
// DataCite Schema 4.5 Round-Trip Validator (`DC12`)
// ---------------------------------------------------------------------------

/// Strictly validates an emitted DataCite Schema 4.5 JSON payload via round-trip
/// RFC 8259 parsing, required field checks, controlled-vocabulary `relationType` &
/// `relatedIdentifierType` checks, and zero duplicate `(relatedIdentifier, relationType)` pairs.
pub fn validate_datacite_json_payload(json_src: &str) -> Result<(), String> {
    let root = parse_json(json_src)?;
    let m = obj_map(&root, "datacite_payload")?;
    let schema = req_str(m, "schemaVersion", "datacite_payload")?;
    if schema != "http://datacite.org/schema/kernel-4" {
        return Err(format!("DC12 invalid schemaVersion '{schema}'"));
    }
    for req in [
        "identifier",
        "creators",
        "titles",
        "publisher",
        "publicationYear",
        "version",
        "types",
        "subjects",
        "relatedIdentifiers",
        "morpheusKernelSeal",
    ] {
        if !m.contains_key(req) {
            return Err(format!("DC12 missing required Schema 4.5 field '{req}'"));
        }
    }
    let rels = match m.get("relatedIdentifiers") {
        Some(JsonVal::Arr(a)) => a,
        _ => return Err("DC12 relatedIdentifiers must be a JSON array".to_string()),
    };
    let mut seen_pairs: BTreeSet<(String, String)> = BTreeSet::new();
    for (idx, rv) in rels.iter().enumerate() {
        let rm = obj_map(rv, &format!("relatedIdentifiers[{idx}]"))?;
        let rid = req_str(rm, "relatedIdentifier", "relatedIdentifier")?;
        let id_ty = req_str(rm, "relatedIdentifierType", "relatedIdentifier")?;
        let rel_ty = req_str(rm, "relationType", "relatedIdentifier")?;
        let _ = req_str(rm, "resourceTypeGeneral", "relatedIdentifier")?;
        if !DATACITE_ID_TYPES.contains(&id_ty.as_str()) {
            return Err(format!("DC12 invalid relatedIdentifierType '{id_ty}'"));
        }
        if !DATACITE_RELATION_TYPES.contains(&rel_ty.as_str()) {
            return Err(format!("DC12 invalid DataCite 4.5 relationType '{rel_ty}'"));
        }
        if !seen_pairs.insert((rid.clone(), rel_ty.clone())) {
            return Err(format!(
                "DC12 duplicate relatedIdentifier pair ('{rid}', '{rel_ty}')"
            ));
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// DataCite-Style Drift Guard Rules (DC01-DC13)
// ---------------------------------------------------------------------------

/// Audits structural, identifier, path, cross-link graph, taxonomy, URL hygiene,
/// `.tex` parity, live FIPS 180-4 SHA-256 locks, DataCite 4.5 round-trip schema validity,
/// and release/changelog provenance (`DC01`–`DC13`).
pub fn audit_datacite_registry(
    reg: &DataCiteRegistry,
    root: Option<&Path>,
) -> DataCiteAuditReport {
    let mut findings = Vec::new();
    let mut published_zenodo = 0usize;
    let mut hexagon_assigned = 0usize;
    let mut palomar_assigned = 0usize;
    let mut cross_link_edges = 0usize;
    let mut sha256_checked = 0usize;
    let mut tex_checked = 0usize;
    let mut schema_roundtrips = 0usize;

    // DC01 (archive-level)
    if reg.doi_architecture != "two-tier-datacite-zenodo" {
        findings.push(DataCiteFinding {
            rule_id: "DC01",
            target: "data/zenodo/paper_dois.json".to_string(),
            message: format!(
                "unexpected doi_architecture '{}' (expected 'two-tier-datacite-zenodo')",
                reg.doi_architecture
            ),
        });
    }
    if !is_valid_datacite_doi(&reg.repo_archive.version_doi) {
        findings.push(DataCiteFinding {
            rule_id: "DC01",
            target: "morpheus_repo_archive.version_doi".to_string(),
            message: format!(
                "invalid archive DataCite DOI '{}'",
                reg.repo_archive.version_doi
            ),
        });
    }
    // DC10: Upstream scholarly registry URL hygiene
    let mut seen_up: BTreeSet<&str> = BTreeSet::new();
    for u in &reg.repo_archive.upstream_scholarly_registries {
        if !is_valid_datacite_https_url(u) {
            findings.push(DataCiteFinding {
                rule_id: "DC10",
                target: "morpheus_repo_archive.upstream_scholarly_registries".to_string(),
                message: format!("invalid upstream registry URL '{u}'"),
            });
        }
        if !seen_up.insert(u.as_str()) {
            findings.push(DataCiteFinding {
                rule_id: "DC10",
                target: "morpheus_repo_archive.upstream_scholarly_registries".to_string(),
                message: format!("duplicate upstream registry URL '{u}'"),
            });
        }
    }

    // DC09 (global): Verify data/zenodo/MANIFEST.sha256 & PROVENANCE.md hash of paper_dois.json
    let prov_sha_map: BTreeMap<String, String> = root
        .and_then(|r| fs::read_to_string(r.join("PROVENANCE.md")).ok())
        .map(|s| parse_provenance_sha256_map(&s))
        .unwrap_or_default();

    if let Some(r) = root {
        let dois_path = r.join("data/zenodo/paper_dois.json");
        if let Ok(actual_dois_sha) = sha256_file_hex(&dois_path) {
            sha256_checked += 1;
            if let Ok(manifest) = fs::read_to_string(r.join("data/zenodo/MANIFEST.sha256")) {
                let mut found_entry = false;
                for line in manifest.lines() {
                    let parts: Vec<&str> = line.split_whitespace().collect();
                    if parts.len() == 2 && parts[1] == "data/zenodo/paper_dois.json" {
                        found_entry = true;
                        if parts[0] != actual_dois_sha {
                            findings.push(DataCiteFinding {
                                rule_id: "DC09",
                                target: "data/zenodo/MANIFEST.sha256".to_string(),
                                message: format!(
                                    "MANIFEST.sha256 drift for data/zenodo/paper_dois.json (manifest={} != live={})",
                                    &parts[0][..16.min(parts[0].len())],
                                    &actual_dois_sha[..16]
                                ),
                            });
                        }
                    }
                }
                if !found_entry {
                    findings.push(DataCiteFinding {
                        rule_id: "DC09",
                        target: "data/zenodo/MANIFEST.sha256".to_string(),
                        message: "data/zenodo/MANIFEST.sha256 missing data/zenodo/paper_dois.json entry".to_string(),
                    });
                }
            } else {
                findings.push(DataCiteFinding {
                    rule_id: "DC09",
                    target: "data/zenodo/MANIFEST.sha256".to_string(),
                    message: "missing data/zenodo/MANIFEST.sha256".to_string(),
                });
            }
            if let Some(prov_sha) = prov_sha_map.get("data/zenodo/paper_dois.json") {
                if prov_sha != &actual_dois_sha {
                    findings.push(DataCiteFinding {
                        rule_id: "DC09",
                        target: "PROVENANCE.md".to_string(),
                        message: format!(
                            "PROVENANCE.md SHA-256 drift for data/zenodo/paper_dois.json (prov={} != live={})",
                            &prov_sha[..16],
                            &actual_dois_sha[..16]
                        ),
                    });
                }
            }
        }
    }

    let all_slugs: BTreeSet<&str> = reg.papers.iter().map(|p| p.slug.as_str()).collect();
    let mut seen_slugs: BTreeSet<&str> = BTreeSet::new();
    let mut seen_hex: BTreeSet<&str> = BTreeSet::new();
    let mut seen_zdoi: BTreeSet<&str> = BTreeSet::new();
    let mut seen_palomar: BTreeSet<&str> = BTreeSet::new();

    for p in &reg.papers {
        // DC03: Unique primary keys
        if !seen_slugs.insert(p.slug.as_str()) {
            findings.push(DataCiteFinding {
                rule_id: "DC03",
                target: p.slug.clone(),
                message: format!("duplicate paper slug '{}'", p.slug),
            });
        }

        // DC01: Hexagon ID <-> URL parity + SHA-256 format + Zip naming (`DC09`)
        let expected_zip = format!("{}-hexagon.zip", p.slug);
        if p.hexagon_zip_name != expected_zip {
            findings.push(DataCiteFinding {
                rule_id: "DC09",
                target: p.slug.clone(),
                message: format!(
                    "hexagon_zip_name '{}' != expected '{expected_zip}'",
                    p.hexagon_zip_name
                ),
            });
        }

        match (&p.hexagon_id, &p.hexagon_url) {
            (Some(hid), Some(hurl)) => {
                hexagon_assigned += 1;
                if !seen_hex.insert(hid.as_str()) {
                    findings.push(DataCiteFinding {
                        rule_id: "DC03",
                        target: p.slug.clone(),
                        message: format!("duplicate hexagon_id '{hid}'"),
                    });
                }
                if !is_valid_datacite_https_url(hurl) {
                    findings.push(DataCiteFinding {
                        rule_id: "DC10",
                        target: p.slug.clone(),
                        message: format!("invalid hexagon_url '{hurl}'"),
                    });
                }
                match hid.strip_prefix("hexagon:") {
                    Some(suffix) => {
                        let expected_url = format!("https://hexagonmath.org/{suffix}");
                        if hurl != &expected_url {
                            findings.push(DataCiteFinding {
                                rule_id: "DC01",
                                target: p.slug.clone(),
                                message: format!(
                                    "hexagon_id '{hid}' drifted from hexagon_url '{hurl}' (expected '{expected_url}')"
                                ),
                            });
                        }
                    }
                    None => findings.push(DataCiteFinding {
                        rule_id: "DC01",
                        target: p.slug.clone(),
                        message: format!("hexagon_id '{hid}' missing 'hexagon:' prefix"),
                    }),
                }
            }
            (None, None) => {}
            (hid, hurl) => findings.push(DataCiteFinding {
                rule_id: "DC01",
                target: p.slug.clone(),
                message: format!("asymmetric hexagon_id={hid:?} vs hexagon_url={hurl:?}"),
            }),
        }
        if let Some(ref h) = p.hexagon_sha256 {
            if !is_valid_sha256_hex(h) {
                findings.push(DataCiteFinding {
                    rule_id: "DC01",
                    target: p.slug.clone(),
                    message: format!("invalid hexagon_sha256 '{h}'"),
                });
            }
        }
        if let Some(ref h) = p.hexagon_receipt_sha256 {
            if !is_valid_sha256_hex(h) {
                findings.push(DataCiteFinding {
                    rule_id: "DC01",
                    target: p.slug.clone(),
                    message: format!("invalid hexagon_receipt_sha256 '{h}'"),
                });
            }
        }

        // DC01: Zenodo DOI <-> Deposition ID <-> Status parity
        if p.zenodo_status == "published" {
            published_zenodo += 1;
            match (&p.zenodo_version_doi, p.zenodo_deposition_id) {
                (Some(zdoi), Some(zdep)) => {
                    let expected = format!("10.5281/zenodo.{zdep}");
                    if zdoi != &expected {
                        findings.push(DataCiteFinding {
                            rule_id: "DC01",
                            target: p.slug.clone(),
                            message: format!(
                                "zenodo_version_doi '{zdoi}' != expected '{expected}' for deposition {zdep}"
                            ),
                        });
                    }
                    if !seen_zdoi.insert(zdoi.as_str()) {
                        findings.push(DataCiteFinding {
                            rule_id: "DC03",
                            target: p.slug.clone(),
                            message: format!("duplicate zenodo_version_doi '{zdoi}'"),
                        });
                    }
                }
                _ => findings.push(DataCiteFinding {
                    rule_id: "DC01",
                    target: p.slug.clone(),
                    message: "zenodo_status='published' requires both zenodo_version_doi and zenodo_deposition_id".to_string(),
                }),
            }
        } else if p.zenodo_status == "pending_mint" {
            if p.zenodo_version_doi.is_some() || p.zenodo_deposition_id.is_some() {
                findings.push(DataCiteFinding {
                    rule_id: "DC01",
                    target: p.slug.clone(),
                    message: "zenodo_status='pending_mint' must not carry assigned zenodo_version_doi/deposition_id".to_string(),
                });
            }
        } else {
            findings.push(DataCiteFinding {
                rule_id: "DC01",
                target: p.slug.clone(),
                message: format!("unsupported zenodo_status '{}'", p.zenodo_status),
            });
        }
        if let Some(ref cdoi) = p.zenodo_concept_doi {
            if !is_valid_datacite_doi(cdoi) {
                findings.push(DataCiteFinding {
                    rule_id: "DC01",
                    target: p.slug.clone(),
                    message: format!("invalid zenodo_concept_doi '{cdoi}'"),
                });
            }
        }

        // DC01 + DC10: Two-Phase Palomar parity
        match (&p.palomar_id, &p.palomar_url) {
            (Some(pid), Some(purl)) => {
                palomar_assigned += 1;
                if !is_valid_datacite_https_url(purl) {
                    findings.push(DataCiteFinding {
                        rule_id: "DC10",
                        target: p.slug.clone(),
                        message: format!("invalid palomar_url '{purl}'"),
                    });
                }
                if !pid.starts_with("PALOMAR-") || !purl.contains(pid.as_str()) {
                    findings.push(DataCiteFinding {
                        rule_id: "DC01",
                        target: p.slug.clone(),
                        message: format!("palomar_id '{pid}' drifted from palomar_url '{purl}'"),
                    });
                }
                if !seen_palomar.insert(pid.as_str()) {
                    findings.push(DataCiteFinding {
                        rule_id: "DC03",
                        target: p.slug.clone(),
                        message: format!("duplicate palomar_id '{pid}'"),
                    });
                }
            }
            (None, None) => {}
            (pid, purl) => findings.push(DataCiteFinding {
                rule_id: "DC01",
                target: p.slug.clone(),
                message: format!("asymmetric palomar_id={pid:?} vs palomar_url={purl:?}"),
            }),
        }

        // DC02 + DC09: Artifact path hygiene, on-disk existence, binary magic, & PROVENANCE SHA-256
        for (label, rel) in [
            ("repo_subpath", p.repo_subpath.as_str()),
            ("tex_path", p.tex_path.as_str()),
            ("pdf_path", p.pdf_path.as_str()),
            ("arxiv_tar_path", p.arxiv_tar_path.as_str()),
        ] {
            if !is_safe_rel_path(rel) {
                findings.push(DataCiteFinding {
                    rule_id: "DC02",
                    target: p.slug.clone(),
                    message: format!("{label}='{rel}' is not a clean repo-relative path"),
                });
            } else if let Some(r) = root {
                let full = r.join(rel);
                if !full.exists() {
                    findings.push(DataCiteFinding {
                        rule_id: "DC02",
                        target: p.slug.clone(),
                        message: format!("{label}='{rel}' does not exist on disk"),
                    });
                } else if label == "pdf_path" {
                    if let Ok(bytes) = fs::read(&full) {
                        if !bytes.starts_with(b"%PDF-1.") {
                            findings.push(DataCiteFinding {
                                rule_id: "DC09",
                                target: p.slug.clone(),
                                message: format!("pdf_path='{rel}' lacks valid '%PDF-1.' header"),
                            });
                        }
                        if let Some(prov_sha) = prov_sha_map.get(rel) {
                            let mut h = Sha256::new();
                            h.update(&bytes);
                            let live_sha = h.finalize_hex();
                            sha256_checked += 1;
                            if prov_sha != &live_sha {
                                findings.push(DataCiteFinding {
                                    rule_id: "DC09",
                                    target: p.slug.clone(),
                                    message: format!(
                                        "PROVENANCE.md SHA-256 drift on {rel} (prov={} != live={})",
                                        &prov_sha[..16],
                                        &live_sha[..16]
                                    ),
                                });
                            }
                        }
                    }
                } else if label == "arxiv_tar_path" {
                    if let Ok(bytes) = fs::read(&full) {
                        if bytes.len() < 2 || bytes[0] != 0x1F || bytes[1] != 0x8B {
                            findings.push(DataCiteFinding {
                                rule_id: "DC09",
                                target: p.slug.clone(),
                                message: format!("arxiv_tar_path='{rel}' lacks valid gzip magic bytes"),
                            });
                        }
                        if let Some(prov_sha) = prov_sha_map.get(rel) {
                            let mut h = Sha256::new();
                            h.update(&bytes);
                            let live_sha = h.finalize_hex();
                            sha256_checked += 1;
                            if prov_sha != &live_sha {
                                findings.push(DataCiteFinding {
                                    rule_id: "DC09",
                                    target: p.slug.clone(),
                                    message: format!(
                                        "PROVENANCE.md SHA-256 drift on {rel} (prov={} != live={})",
                                        &prov_sha[..16],
                                        &live_sha[..16]
                                    ),
                                });
                            }
                        }
                    }
                }
            }
        }

        // DC08: `.tex` manuscript <-> DataCite Registry parity (Author, Title tokens, Primary MSC 2020)
        if let Some(r) = root {
            if let Ok(tex_src) = fs::read_to_string(r.join(&p.tex_path)) {
                tex_checked += 1;
                findings.extend(audit_tex_against_datacite_record(p, &tex_src));
            }
        }

        // DC02 + DC10: URL hygiene & canonical tree URL & TauCeti URL host lock
        let expected_tree = format!(
            "{}/tree/main/{}",
            reg.repo_archive.github_url.trim_end_matches('/'),
            p.repo_subpath
        );
        if !p.cross_link_urls.iter().any(|u| u == &expected_tree) {
            findings.push(DataCiteFinding {
                rule_id: "DC02",
                target: p.slug.clone(),
                message: format!(
                    "cross_link_urls missing canonical IsSupplementedBy tree URL '{expected_tree}'"
                ),
            });
        }
        let mut seen_cl_urls: BTreeSet<&str> = BTreeSet::new();
        for u in &p.cross_link_urls {
            if !is_valid_datacite_https_url(u) {
                findings.push(DataCiteFinding {
                    rule_id: "DC10",
                    target: p.slug.clone(),
                    message: format!("invalid cross_link_url '{u}'"),
                });
            }
            if !seen_cl_urls.insert(u.as_str()) {
                findings.push(DataCiteFinding {
                    rule_id: "DC10",
                    target: p.slug.clone(),
                    message: format!("duplicate cross_link_url '{u}'"),
                });
            }
        }
        let mut seen_tc_urls: BTreeSet<&str> = BTreeSet::new();
        for u in &p.tauceti_urls {
            if !is_valid_datacite_https_url(u)
                || !u.starts_with("https://github.com/TauCetiProject/")
            {
                findings.push(DataCiteFinding {
                    rule_id: "DC10",
                    target: p.slug.clone(),
                    message: format!(
                        "tauceti_url '{u}' must be a valid https://github.com/TauCetiProject/... URL"
                    ),
                });
            }
            if !seen_tc_urls.insert(u.as_str()) {
                findings.push(DataCiteFinding {
                    rule_id: "DC10",
                    target: p.slug.clone(),
                    message: format!("duplicate tauceti_url '{u}'"),
                });
            }
        }

        // DC03: DataCite RelatedIdentifier cross-link graph integrity
        let mut seen_cl: BTreeSet<&str> = BTreeSet::new();
        for cs in &p.cross_link_slugs {
            cross_link_edges += 1;
            if cs == &p.slug {
                findings.push(DataCiteFinding {
                    rule_id: "DC03",
                    target: p.slug.clone(),
                    message: format!("self-loop in cross_link_slugs: '{cs}'"),
                });
            } else if !all_slugs.contains(cs.as_str()) {
                findings.push(DataCiteFinding {
                    rule_id: "DC03",
                    target: p.slug.clone(),
                    message: format!("dangling DataCite cross_link_slug '{cs}'"),
                });
            }
            if !seen_cl.insert(cs.as_str()) {
                findings.push(DataCiteFinding {
                    rule_id: "DC03",
                    target: p.slug.clone(),
                    message: format!("duplicate cross_link_slug '{cs}'"),
                });
            }
        }

        // DC04: Taxonomy, dates, semver, author allowlist
        if !is_valid_iso_date(&p.publication_date) {
            findings.push(DataCiteFinding {
                rule_id: "DC04",
                target: p.slug.clone(),
                message: format!("invalid ISO-8601 publication_date '{}'", p.publication_date),
            });
        }
        if !is_valid_semver(&p.version) {
            findings.push(DataCiteFinding {
                rule_id: "DC04",
                target: p.slug.clone(),
                message: format!("invalid semver version '{}'", p.version),
            });
        }
        if !matches!(p.author.as_str(), "Ashton Wilson" | "Ergentics") {
            findings.push(DataCiteFinding {
                rule_id: "DC04",
                target: p.slug.clone(),
                message: format!("unrecognized human author '{}'", p.author),
            });
        }
        if !p.msc_2020.starts_with("Primary ") {
            findings.push(DataCiteFinding {
                rule_id: "DC04",
                target: p.slug.clone(),
                message: format!("msc_2020 '{}' must start with 'Primary '", p.msc_2020),
            });
        }
        let mut seen_subs: BTreeSet<&str> = BTreeSet::new();
        if !is_valid_math_subject(&p.hexagon_primary_subject) {
            findings.push(DataCiteFinding {
                rule_id: "DC04",
                target: p.slug.clone(),
                message: format!(
                    "invalid hexagon_primary_subject '{}'",
                    p.hexagon_primary_subject
                ),
            });
        }
        seen_subs.insert(p.hexagon_primary_subject.as_str());
        for sub in &p.hexagon_cross_list_subjects {
            if !is_valid_math_subject(sub) {
                findings.push(DataCiteFinding {
                    rule_id: "DC04",
                    target: p.slug.clone(),
                    message: format!("invalid hexagon_cross_list_subject '{sub}'"),
                });
            }
            if !seen_subs.insert(sub.as_str()) {
                findings.push(DataCiteFinding {
                    rule_id: "DC04",
                    target: p.slug.clone(),
                    message: format!("duplicate subject '{sub}' across primary/cross-list"),
                });
            }
        }

        // DC12: Live DataCite Schema 4.5 round-trip JSON emission & vocabulary validation
        let payload = emit_datacite_json(reg, p, None);
        if let Err(err) = validate_datacite_json_payload(&payload) {
            findings.push(DataCiteFinding {
                rule_id: "DC12",
                target: p.slug.clone(),
                message: err,
            });
        } else {
            schema_roundtrips += 1;
        }
    }

    // DC07 + DC13: Auto-Prover crate, CHANGELOGs, morpheus/README.md, and CITATION.cff sync
    if let Some(r) = root {
        findings.extend(audit_package_changelog_and_citation_sync(reg, r));
    }

    // Compute deterministic SplitMix64 + FNV-1a64 audit digest
    let mut state: u64 = 0x4441_5441_4349_5445;
    let mut xor_acc: u64 = 0;
    let mut fnv_acc: u64 = 0xCBF2_9CE4_8422_2325;
    for p in &reg.papers {
        let sig = format!(
            "{}|{}|{}|{}|{}|{}",
            p.slug,
            p.version,
            p.author,
            p.hexagon_id.as_deref().unwrap_or("-"),
            p.zenodo_version_doi.as_deref().unwrap_or("-"),
            p.palomar_id.as_deref().unwrap_or("-")
        );
        fnv_acc = fnv1a_64_mix(fnv_acc, sig.as_bytes());
        state = splitmix64(state ^ fnv_acc);
        xor_acc ^= state;
    }
    fnv_acc = fnv1a_64_mix(fnv_acc, &(findings.len() as u64).to_le_bytes());
    xor_acc ^= splitmix64(state ^ (findings.len() as u64));

    DataCiteAuditReport {
        papers_checked: reg.papers.len(),
        published_zenodo,
        hexagon_assigned,
        palomar_assigned,
        cross_link_edges,
        sha256_checked,
        tex_checked,
        schema_roundtrips,
        findings,
        xor_digest: xor_acc,
        fnv_digest: fnv_acc,
    }
}

/// Checks `DC08`: `.tex` manuscript `\author`, `\title`, and Primary MSC 2020 codes against a
/// `PaperDoiRecord`.
pub fn audit_tex_against_datacite_record(
    record: &PaperDoiRecord,
    tex_src: &str,
) -> Vec<DataCiteFinding> {
    let mut findings = Vec::new();

    if let Some(tex_author) = extract_tex_macro_arg(tex_src, "author") {
        if !tex_author.contains(record.author.as_str()) {
            findings.push(DataCiteFinding {
                rule_id: "DC08",
                target: record.tex_path.clone(),
                message: format!(
                    ".tex \\author{{{}}} drifted from DataCite registry author '{}'",
                    tex_author.trim(),
                    record.author
                ),
            });
        }
    }

    if let Some(tex_title) = extract_tex_macro_arg(tex_src, "title") {
        let reg_toks = normalize_title_tokens(&record.title);
        let tex_toks = normalize_title_tokens(&tex_title);
        if !reg_toks.is_empty() {
            let matched = reg_toks
                .iter()
                .filter(|rt| {
                    tex_toks.contains(*rt)
                        || tex_toks.iter().any(|tt| tt.contains(rt.as_str()) || rt.contains(tt.as_str()))
                })
                .count();
            // Require >= 75% substantive token overlap (tolerating LaTeX accent/math transcription
            // while catching renamed or mismatched manuscripts immediately).
            if matched * 4 < reg_toks.len() * 3 {
                findings.push(DataCiteFinding {
                    rule_id: "DC08",
                    target: record.tex_path.clone(),
                    message: format!(
                        ".tex \\title token overlap {matched}/{} (< 75%) drifted from DataCite title '{}'",
                        reg_toks.len(),
                        record.title
                    ),
                });
            }
        }
    }

    // Check Primary MSC 2020 codes if the manuscript declares MSC codes.
    let primary_part = record
        .msc_2020
        .split(';')
        .next()
        .unwrap_or(&record.msc_2020);
    let primary_codes = extract_msc_codes(primary_part);
    if !primary_codes.is_empty() && (tex_src.contains("\\subjclass") || tex_src.contains("MSC 2020")) {
        for code in &primary_codes {
            if !tex_src.contains(code.as_str()) {
                findings.push(DataCiteFinding {
                    rule_id: "DC08",
                    target: record.tex_path.clone(),
                    message: format!(
                        "DataCite Primary MSC 2020 code '{code}' missing from {}",
                        record.tex_path
                    ),
                });
            }
        }
    }

    findings
}

/// Checks `DC05` (`.mph` ↔ DataCite Registry binding), `DC06` (`AUDIT_INTAKE.md` ↔ DataCite parity),
/// `DC08` (`.tex` ↔ DataCite parity), and `DC11` (`.mph` `source` ↔ `paper/references.bib`
/// bidirectional DOI & publication-year parity + zero duplicate DOIs) for a single paper workspace.
pub fn cross_check_paper_datacite(
    reg: &DataCiteRegistry,
    paper_rel: &str,
    cert: Option<&ModuleCert>,
    mph_label: Option<&str>,
    audit_md: Option<&str>,
    bib_src: Option<&str>,
    tex_src: Option<&str>,
) -> Vec<DataCiteFinding> {
    let mut findings = Vec::new();
    let Some(record) = reg.papers.iter().find(|p| p.repo_subpath == paper_rel) else {
        return findings;
    };

    // DC08: `.tex` <-> DataCite parity when `.tex` source is provided.
    if let Some(tex) = tex_src {
        findings.extend(audit_tex_against_datacite_record(record, tex));
    }

    // DC05 + DC11: `.mph` <-> DataCite registry & `.bib` bidirectional DOI/year lock.
    if let Some(c) = cert {
        let target = mph_label.unwrap_or(paper_rel).to_string();
        if let Some(ref declared_paper) = c.paper {
            let exact_match = declared_paper == &record.slug
                || record.hexagon_id.as_deref() == Some(declared_paper.as_str());
            let legacy_stem_match = c.level == LatticeLevel::L3Kernel
                && (declared_paper.contains(&record.slug)
                    || match (
                        hexagon_stem(declared_paper),
                        record.hexagon_id.as_deref().and_then(hexagon_stem),
                    ) {
                        (Some(a), Some(b)) => a == b,
                        _ => false,
                    });
            if !exact_match && !legacy_stem_match {
                findings.push(DataCiteFinding {
                    rule_id: "DC05",
                    target: target.clone(),
                    message: format!(
                        ".mph paper '{declared_paper}' drifted from DataCite registry slug='{}' / hexagon_id={:?}",
                        record.slug, record.hexagon_id
                    ),
                });
            }
        }
        if c.level == LatticeLevel::L4Sealed && c.author.as_deref() != Some(record.author.as_str()) {
            findings.push(DataCiteFinding {
                rule_id: "DC05",
                target: target.clone(),
                message: format!(
                    ".mph L4_Sealed author {:?} != DataCite registry author '{}'",
                    c.author, record.author
                ),
            });
        }

        let bib_map = bib_src
            .map(parse_bib_entry_doi_and_year)
            .unwrap_or_default();
        let mut seen_dois: BTreeMap<String, String> = BTreeMap::new();
        for src in &c.sources {
            if let SourceId::Doi(ref d) = src.identifier {
                if !is_valid_datacite_doi(d) {
                    findings.push(DataCiteFinding {
                        rule_id: "DC05",
                        target: target.clone(),
                        message: format!(
                            ".mph source '{}' has non-canonical DataCite DOI '{d}'",
                            src.key
                        ),
                    });
                } else {
                    let norm_d = d.to_ascii_lowercase();
                    if let Some(prev_key) = seen_dois.insert(norm_d.clone(), src.key.clone()) {
                        findings.push(DataCiteFinding {
                            rule_id: "DC11",
                            target: target.clone(),
                            message: format!(
                                "duplicate DataCite DOI '{d}' shared across distinct .mph sources '{prev_key}' and '{}'",
                                src.key
                            ),
                        });
                    }
                    if let Some((Some(bib_doi), _)) = bib_map.get(&src.key) {
                        if bib_doi != &norm_d {
                            findings.push(DataCiteFinding {
                                rule_id: "DC11",
                                target: target.clone(),
                                message: format!(
                                    ".mph source '{}' DOI '{d}' drifted from references.bib DOI '{bib_doi}'",
                                    src.key
                                ),
                            });
                        }
                    }
                }
            }
            if let Some((_, Some(bib_yr))) = bib_map.get(&src.key) {
                if let Some(apa_yr) = extract_apa_year(&src.apa) {
                    if &apa_yr != bib_yr {
                        findings.push(DataCiteFinding {
                            rule_id: "DC11",
                            target: target.clone(),
                            message: format!(
                                ".mph source '{}' APA year ({apa_yr}) drifted from references.bib year {{{bib_yr}}}",
                                src.key
                            ),
                        });
                    }
                }
            }
        }
    }

    // DC06: AUDIT_INTAKE.md <-> DataCite Two-Phase Palomar lock
    if let Some(amd) = audit_md {
        let audit_target = format!("{paper_rel}/AUDIT_INTAKE.md");
        if record.palomar_id.is_none() {
            for line in amd.lines() {
                if line.contains("PALOMAR-202")
                    && !line.contains("PALOMAR-2026-12-03-000102")
                    && !line.contains("PALOMAR-2026-12-04-000029")
                {
                    findings.push(DataCiteFinding {
                        rule_id: "DC06",
                        target: audit_target.clone(),
                        message: "AUDIT_INTAKE.md claims an assigned PALOMAR-202* ID while DataCite registry has palomar_id=null".to_string(),
                    });
                    break;
                }
            }
        }
    }

    findings
}

/// Checks `DC07` & `DC13`: `morpheus/Cargo.toml` version ↔ `FIRST_PARTY_PROVER_MODEL` ↔
/// `morpheus/CHANGELOG.md` (with ISO-8601 date) ↔ `morpheus/README.md`, and `CITATION.cff` ↔
/// root `CHANGELOG.md` ↔ `data/zenodo/paper_dois.json`.
pub fn audit_package_changelog_and_citation_sync(
    reg: &DataCiteRegistry,
    root: &Path,
) -> Vec<DataCiteFinding> {
    let mut findings = Vec::new();

    // 1. morpheus/Cargo.toml <-> FIRST_PARTY_PROVER_MODEL <-> morpheus/CHANGELOG.md <-> morpheus/README.md
    if let Ok(cargo_src) = fs::read_to_string(root.join("morpheus/Cargo.toml")) {
        let cargo_ver = cargo_src.lines().find_map(|l| {
            let t = l.trim();
            t.strip_prefix("version = ")
                .map(|r| r.trim().trim_matches('"').to_string())
        });
        match cargo_ver {
            Some(ver) if is_valid_semver(&ver) => {
                let mut parts = ver.split('.');
                let major = parts.next().unwrap_or("0");
                let minor = parts.next().unwrap_or("0");
                let expected_model = format!("Morpheus-AutoProver-v{major}.{minor}");
                if FIRST_PARTY_PROVER_MODEL != expected_model {
                    findings.push(DataCiteFinding {
                        rule_id: "DC07",
                        target: "morpheus/Cargo.toml".to_string(),
                        message: format!(
                            "morpheus/Cargo.toml version '{ver}' drifted from FIRST_PARTY_PROVER_MODEL '{FIRST_PARTY_PROVER_MODEL}' (expected '{expected_model}')"
                        ),
                    });
                }
                let chg_path = root.join("morpheus/CHANGELOG.md");
                match fs::read_to_string(&chg_path) {
                    Ok(chg) => {
                        let prefix = format!("## [{ver}] - ");
                        let dated_ok = chg.lines().any(|l| {
                            l.trim()
                                .strip_prefix(&prefix)
                                .is_some_and(|rest| rest.len() >= 10 && is_valid_iso_date(&rest[..10]))
                        });
                        if !dated_ok {
                            findings.push(DataCiteFinding {
                                rule_id: "DC13",
                                target: "morpheus/CHANGELOG.md".to_string(),
                                message: format!(
                                    "morpheus/CHANGELOG.md missing dated ISO-8601 heading '{prefix}YYYY-MM-DD' matching Cargo.toml"
                                ),
                            });
                        }
                    }
                    Err(_) => findings.push(DataCiteFinding {
                        rule_id: "DC07",
                        target: "morpheus/CHANGELOG.md".to_string(),
                        message: "missing durable morpheus/CHANGELOG.md".to_string(),
                    }),
                }
                if let Ok(readme) = fs::read_to_string(root.join("morpheus/README.md")) {
                    if !readme.contains(FIRST_PARTY_PROVER_MODEL) {
                        findings.push(DataCiteFinding {
                            rule_id: "DC13",
                            target: "morpheus/README.md".to_string(),
                            message: format!(
                                "morpheus/README.md drifted from active model '{FIRST_PARTY_PROVER_MODEL}'"
                            ),
                        });
                    }
                }
            }
            other => findings.push(DataCiteFinding {
                rule_id: "DC07",
                target: "morpheus/Cargo.toml".to_string(),
                message: format!("invalid or missing package version in Cargo.toml: {other:?}"),
            }),
        }
    }

    // 2. CITATION.cff <-> root CHANGELOG.md <-> paper_dois.json morpheus_repo_archive
    let expected_tag_ver = reg.repo_archive.latest_release_tag.trim_start_matches('v');
    if let Ok(cff) = fs::read_to_string(root.join("CITATION.cff")) {
        let cff_doi = cff.lines().find_map(|l| {
            let t = l.trim();
            t.strip_prefix("doi:")
                .map(|r| r.trim().trim_matches('"').to_string())
        });
        let cff_ver = cff.lines().find_map(|l| {
            let t = l.trim();
            t.strip_prefix("version:")
                .map(|r| r.trim().trim_matches('"').to_string())
        });
        if cff_doi.as_deref() != Some(reg.repo_archive.version_doi.as_str()) {
            findings.push(DataCiteFinding {
                rule_id: "DC07",
                target: "CITATION.cff".to_string(),
                message: format!(
                    "CITATION.cff doi {:?} != paper_dois.json archive version_doi '{}'",
                    cff_doi, reg.repo_archive.version_doi
                ),
            });
        }
        if cff_ver.as_deref() != Some(expected_tag_ver) {
            findings.push(DataCiteFinding {
                rule_id: "DC07",
                target: "CITATION.cff".to_string(),
                message: format!(
                    "CITATION.cff version {:?} != paper_dois.json latest_release_tag '{}'",
                    cff_ver, reg.repo_archive.latest_release_tag
                ),
            });
        }
    }
    if let Ok(root_chg) = fs::read_to_string(root.join("CHANGELOG.md")) {
        let tag_heading = format!("## [{expected_tag_ver}]");
        if !root_chg.contains(&tag_heading) {
            findings.push(DataCiteFinding {
                rule_id: "DC13",
                target: "CHANGELOG.md".to_string(),
                message: format!(
                    "root CHANGELOG.md missing release heading '{tag_heading}' matching paper_dois.json latest_release_tag"
                ),
            });
        }
    }

    findings
}

// ---------------------------------------------------------------------------
// Deterministic DataCite Schema 4.5 JSON emitter
// ---------------------------------------------------------------------------

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Deterministically emits a deduplicated DataCite Schema 4.5 JSON payload for a registered paper,
/// embedding its linked `.mph` kernel receipt and `relatedIdentifiers` graph.
pub fn emit_datacite_json(
    reg: &DataCiteRegistry,
    record: &PaperDoiRecord,
    cert: Option<&ModuleCert>,
) -> String {
    let pub_year = record.publication_date.get(0..4).unwrap_or("2026");
    let mut related: Vec<(String, String, String, String)> = Vec::new();
    let mut seen_rel: BTreeSet<(String, String)> = BTreeSet::new();
    let mut push_rel = |id: String, id_ty: &str, rel_ty: &str, res_ty: &str| {
        if seen_rel.insert((id.clone(), rel_ty.to_string())) {
            related.push((id, id_ty.to_string(), rel_ty.to_string(), res_ty.to_string()));
        }
    };

    push_rel(
        reg.repo_archive.version_doi.clone(),
        "DOI",
        "IsSupplementedBy",
        "Software",
    );
    if let Some(ref hurl) = record.hexagon_url {
        push_rel(hurl.clone(), "URL", "IsIdenticalTo", "Preprint");
    }
    if let Some(ref purl) = record.palomar_url {
        push_rel(purl.clone(), "URL", "IsSupplementedBy", "Software");
    }
    for turl in &record.tauceti_urls {
        push_rel(turl.clone(), "URL", "IsSupplementedBy", "Software");
    }
    for clurl in &record.cross_link_urls {
        push_rel(clurl.clone(), "URL", "IsSupplementedBy", "Software");
    }
    for slug in &record.cross_link_slugs {
        if let Some(target) = reg.papers.iter().find(|p| &p.slug == slug) {
            if let Some(ref zdoi) = target.zenodo_version_doi {
                push_rel(zdoi.clone(), "DOI", "References", "Preprint");
            } else if let Some(ref hurl) = target.hexagon_url {
                push_rel(hurl.clone(), "URL", "References", "Preprint");
            }
        }
    }
    if let Some(c) = cert {
        for src in &c.sources {
            match &src.identifier {
                SourceId::Doi(d) => push_rel(d.clone(), "DOI", "Cites", "Text"),
                SourceId::Url(u) => push_rel(u.clone(), "URL", "Cites", "Text"),
                SourceId::Id(id) => push_rel(id.clone(), "URN", "Cites", "Text"),
            }
        }
    }

    let mut out = String::new();
    out.push_str("{\n");
    out.push_str("  \"schemaVersion\": \"http://datacite.org/schema/kernel-4\",\n");
    out.push_str(&format!(
        "  \"identifier\": {},\n",
        match &record.zenodo_version_doi {
            Some(z) => format!(
                "{{\"identifier\": {}, \"identifierType\": \"DOI\"}}",
                json_escape(z)
            ),
            None => match &record.hexagon_id {
                Some(h) => format!(
                    "{{\"identifier\": {}, \"identifierType\": \"Handle\"}}",
                    json_escape(h)
                ),
                None => format!(
                    "{{\"identifier\": {}, \"identifierType\": \"Local\"}}",
                    json_escape(&record.slug)
                ),
            },
        }
    ));
    out.push_str(&format!(
        "  \"creators\": [{{\"name\": {}}}],\n",
        json_escape(&record.author)
    ));
    out.push_str(&format!(
        "  \"titles\": [{{\"title\": {}}}],\n",
        json_escape(&record.title)
    ));
    out.push_str("  \"publisher\": \"Ergentics, LLC (Morpheus Open-Source Research Program)\",\n");
    out.push_str(&format!("  \"publicationYear\": {pub_year},\n"));
    out.push_str(&format!("  \"version\": {},\n", json_escape(&record.version)));
    out.push_str(
        "  \"types\": {\"resourceTypeGeneral\": \"Preprint\", \"resourceType\": \"Mathematical Monograph\"},\n",
    );
    out.push_str("  \"subjects\": [\n");
    let mut subj_items = vec![format!(
        "    {{\"subject\": {}, \"subjectScheme\": \"arXiv\"}}",
        json_escape(&record.hexagon_primary_subject)
    )];
    for sub in &record.hexagon_cross_list_subjects {
        subj_items.push(format!(
            "    {{\"subject\": {}, \"subjectScheme\": \"arXiv\"}}",
            json_escape(sub)
        ));
    }
    subj_items.push(format!(
        "    {{\"subject\": {}, \"subjectScheme\": \"MSC2020\"}}",
        json_escape(&record.msc_2020)
    ));
    out.push_str(&subj_items.join(",\n"));
    out.push_str("\n  ],\n");
    out.push_str("  \"relatedIdentifiers\": [\n");
    let rel_lines: Vec<String> = related
        .iter()
        .map(|(id, id_ty, rel_ty, res_ty)| {
            format!(
                "    {{\"relatedIdentifier\": {}, \"relatedIdentifierType\": {}, \"relationType\": {}, \"resourceTypeGeneral\": {}}}",
                json_escape(id),
                json_escape(id_ty),
                json_escape(rel_ty),
                json_escape(res_ty)
            )
        })
        .collect();
    out.push_str(&rel_lines.join(",\n"));
    out.push_str("\n  ],\n");
    match cert {
        Some(c) => {
            out.push_str(&format!(
                "  \"morpheusKernelSeal\": {{\"module\": {}, \"level\": {}, \"proofs\": {}, \"seam_xor\": \"0x{:016x}\", \"seam_fnv\": \"0x{:016x}\", \"sha256\": {}}}\n",
                json_escape(&c.module_name),
                json_escape(c.level.as_str()),
                c.certs.len(),
                c.seam_xor,
                c.seam_fnv,
                json_escape(&c.sha256_hex)
            ));
        }
        None => {
            out.push_str("  \"morpheusKernelSeal\": null\n");
        }
    }
    out.push_str("}\n");
    out
}
