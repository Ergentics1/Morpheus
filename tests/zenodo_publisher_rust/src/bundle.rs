// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Zenodo registry loader, PDF cleanliness scanner, metadata payload builder,
//! bundle policy enforcement (`triad` vs `pdf-only`), and TOCTOU-immune
//! `SealedUploadPlan` with mid-run disk-mutation detection.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::crypto::{
    build_deterministic_stored_zip, fnv1a64_bytes, sha256_hex, validate_stored_hexagon_zip,
    wire_md5_hex,
};
use crate::json::{JsonVal, parse_json};
use crate::latex::{extract_clean_abstract_html, extract_referenced_figures};

pub const MAX_SINGLE_FILE_BYTES: usize = 100 * 1024 * 1024;
pub const MAX_TOTAL_BUNDLE_BYTES: usize = 250 * 1024 * 1024;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BundlePolicy {
    /// Compiled PDF + arXiv `.tar.gz` + deterministic Hexagon `.zip` (3 files).
    Triad,
    /// Compiled PDF only (1 file — eliminates redundant source archives on Zenodo).
    PdfOnly,
}

impl BundlePolicy {
    pub fn as_str(self) -> &'static str {
        match self {
            BundlePolicy::Triad => "triad",
            BundlePolicy::PdfOnly => "pdf-only",
        }
    }

    pub fn expected_file_count(self) -> usize {
        match self {
            BundlePolicy::Triad => 3,
            BundlePolicy::PdfOnly => 1,
        }
    }
}

#[derive(Debug, Clone)]
pub struct RepoMeta {
    pub github_url: String,
    pub latest_release_tag: String,
    pub version_doi: String,
}

#[derive(Debug, Clone)]
pub struct PaperEntry {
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
    pub hexagon_url: Option<String>,
    pub palomar_id: Option<String>,
    pub palomar_url: Option<String>,
    pub tauceti_urls: Vec<String>,
    pub tauceti_url: Option<String>,
    pub zenodo_version_doi: Option<String>,
    pub zenodo_deposition_id: Option<i64>,
    pub cross_link_slugs: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct ZenodoRegistry {
    pub schema_version: String,
    pub registry_sha256: String,
    pub repo_meta: RepoMeta,
    pub papers: Vec<PaperEntry>,
}

#[derive(Debug, Clone)]
pub struct SealedFile {
    pub filename: String,
    pub disk_source: Option<PathBuf>,
    pub bytes: Vec<u8>,
    pub size: usize,
    pub sha256: String,
    pub md5: String,
    pub fnv64: u64,
}

#[derive(Debug, Clone)]
pub struct SealedUploadPlan {
    pub slug: String,
    pub paper_id: String,
    pub version: String,
    pub policy: BundlePolicy,
    pub registry_sha256: String,
    pub metadata_json: String,
    pub payload_fnv64: u64,
    pub files: Vec<SealedFile>,
    pub total_bytes: usize,
    pub plan_sha256: String,
}

pub fn load_registry(path: &Path) -> Result<ZenodoRegistry, String> {
    let raw_bytes = fs::read(path).map_err(|e| format!("Read {}: {e}", path.display()))?;
    let registry_sha256 = sha256_hex(&raw_bytes);
    let text = String::from_utf8(raw_bytes).map_err(|_| "Registry is not valid UTF-8".to_string())?;
    let root = parse_json(&text)?;
    let schema = root
        .get("schema_version")
        .ok_or("Missing schema_version")?
        .as_str()?
        .to_string();
    if schema != "1.0.0" {
        return Err(format!("Unsupported schema_version: {schema}"));
    }
    let rm = root.get("morpheus_repo_archive").ok_or("Missing morpheus_repo_archive")?;
    let repo_meta = RepoMeta {
        github_url: rm.get("github_url").ok_or("Missing github_url")?.as_str()?.to_string(),
        latest_release_tag: rm
            .get("latest_release_tag")
            .ok_or("Missing latest_release_tag")?
            .as_str()?
            .to_string(),
        version_doi: rm
            .get("version_doi")
            .and_then(|v| v.as_opt_str().ok().flatten())
            .unwrap_or("")
            .to_string(),
    };
    let arr = root.get("papers").ok_or("Missing papers array")?.as_arr()?;
    let mut papers = Vec::with_capacity(arr.len());
    for item in arr {
        let kw_arr = item.get("keywords").ok_or("Missing keywords")?.as_arr()?;
        let mut keywords = Vec::with_capacity(kw_arr.len());
        for k in kw_arr {
            let ks = k.as_str()?.trim().to_string();
            if !ks.is_empty() {
                keywords.push(ks);
            }
        }
        let mut tauceti_urls = Vec::new();
        if let Some(arr_tc) = item.get("tauceti_urls") {
            for u in arr_tc.as_arr()? {
                let us = u.as_str()?.trim().to_string();
                if !us.is_empty() {
                    tauceti_urls.push(us);
                }
            }
        }
        let mut cross_link_slugs = Vec::new();
        if let Some(arr_cl) = item.get("cross_link_slugs") {
            for c in arr_cl.as_arr()? {
                cross_link_slugs.push(c.as_str()?.to_string());
            }
        }
        papers.push(PaperEntry {
            slug: item.get("slug").ok_or("Missing slug")?.as_str()?.to_string(),
            paper_id: item.get("paper_id").ok_or("Missing paper_id")?.as_str()?.to_string(),
            title: item.get("title").ok_or("Missing title")?.as_str()?.to_string(),
            author: item.get("author").ok_or("Missing author")?.as_str()?.to_string(),
            version: item.get("version").ok_or("Missing version")?.as_str()?.to_string(),
            publication_date: item
                .get("publication_date")
                .ok_or("Missing publication_date")?
                .as_str()?
                .to_string(),
            msc_2020: item.get("msc_2020").ok_or("Missing msc_2020")?.as_str()?.to_string(),
            keywords,
            tex_path: item.get("tex_path").ok_or("Missing tex_path")?.as_str()?.to_string(),
            pdf_path: item.get("pdf_path").ok_or("Missing pdf_path")?.as_str()?.to_string(),
            arxiv_tar_path: item
                .get("arxiv_tar_path")
                .ok_or("Missing arxiv_tar_path")?
                .as_str()?
                .to_string(),
            hexagon_zip_name: item
                .get("hexagon_zip_name")
                .ok_or("Missing hexagon_zip_name")?
                .as_str()?
                .to_string(),
            repo_subpath: item
                .get("repo_subpath")
                .ok_or("Missing repo_subpath")?
                .as_str()?
                .to_string(),
            hexagon_url: item
                .get("hexagon_url")
                .and_then(|v| v.as_opt_str().ok().flatten())
                .map(|s| s.to_string()),
            palomar_id: item
                .get("palomar_id")
                .and_then(|v| v.as_opt_str().ok().flatten())
                .map(|s| s.to_string()),
            palomar_url: item
                .get("palomar_url")
                .and_then(|v| v.as_opt_str().ok().flatten())
                .map(|s| s.to_string()),
            tauceti_urls,
            tauceti_url: item
                .get("tauceti_url")
                .and_then(|v| v.as_opt_str().ok().flatten())
                .map(|s| s.to_string()),
            zenodo_version_doi: item
                .get("zenodo_version_doi")
                .and_then(|v| v.as_opt_str().ok().flatten())
                .map(|s| s.to_string()),
            zenodo_deposition_id: item
                .get("zenodo_deposition_id")
                .and_then(|v| v.as_opt_i64().ok().flatten()),
            cross_link_slugs,
        });
    }
    Ok(ZenodoRegistry {
        schema_version: schema,
        registry_sha256,
        repo_meta,
        papers,
    })
}

pub fn is_valid_doi(s: &str) -> bool {
    let Some(rest) = s.strip_prefix("10.") else {
        return false;
    };
    let Some(slash) = rest.find('/') else {
        return false;
    };
    let prefix = &rest[..slash];
    let suffix = &rest[slash + 1..];
    (4..=9).contains(&prefix.len())
        && prefix.bytes().all(|b| b.is_ascii_digit())
        && !suffix.is_empty()
        && suffix
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'.' | b'_' | b';' | b'(' | b')' | b'/' | b':'))
}

pub fn is_valid_iso_date(s: &str) -> bool {
    let b = s.as_bytes();
    b.len() == 10
        && b[0..4].iter().all(|c| c.is_ascii_digit())
        && b[4] == b'-'
        && b[5..7].iter().all(|c| c.is_ascii_digit())
        && b[7] == b'-'
        && b[8..10].iter().all(|c| c.is_ascii_digit())
}

pub fn is_valid_semver_tag(s: &str) -> bool {
    let Some(rest) = s.strip_prefix('v') else {
        return false;
    };
    let parts: Vec<&str> = rest.split('.').collect();
    parts.len() == 3 && parts.iter().all(|p| !p.is_empty() && p.bytes().all(|c| c.is_ascii_digit()))
}

pub fn is_valid_palomar_id(s: &str) -> bool {
    let Some(rest) = s.strip_prefix("PALOMAR-") else {
        return false;
    };
    let b = rest.as_bytes();
    b.len() == 17
        && b[0..4].iter().all(|c| c.is_ascii_digit())
        && b[4] == b'-'
        && b[5..7].iter().all(|c| c.is_ascii_digit())
        && b[7] == b'-'
        && b[8..10].iter().all(|c| c.is_ascii_digit())
        && b[10] == b'-'
        && b[11..17].iter().all(|c| c.is_ascii_digit())
}

pub fn extract_palomar_url_id(url: &str) -> Option<&str> {
    let rest = url.strip_prefix("https://palomar-registry.org/entry.html?id=")?;
    let (id, tail) = match rest.find('&') {
        Some(idx) => (&rest[..idx], Some(&rest[idx..])),
        None => (rest, None),
    };
    if !is_valid_palomar_id(id) {
        return None;
    }
    if let Some(t) = tail {
        let ver = t.strip_prefix("&version=")?;
        if ver.is_empty() || !ver.bytes().all(|c| c.is_ascii_digit()) {
            return None;
        }
    }
    Some(id)
}

fn contains_ai_author_word(author: &str) -> bool {
    let low = author.to_ascii_lowercase();
    for tok in ["gemini", "grok", "claude", "chatgpt", "copilot"] {
        if low.contains(tok) {
            return true;
        }
    }
    low.contains("gpt-") || low.contains("gpt4") || low.contains("gpt5")
}

/// Build and validate canonical Zenodo Deposit API metadata JSON matching Python bit-for-bit.
pub fn build_zenodo_metadata(
    root: &Path,
    entry: &PaperEntry,
    repo_meta: &RepoMeta,
    all_papers: &[PaperEntry],
) -> Result<JsonVal, String> {
    let slug = &entry.slug;
    let title = entry.title.trim();
    let author = entry.author.trim();
    let version = entry.version.trim();
    let pub_date = entry.publication_date.trim();
    let msc = entry.msc_2020.trim();

    if title.is_empty() || title.contains('\\') {
        return Err(format!("{slug}: invalid or raw-LaTeX title: {title}"));
    }
    if (author != "Ergentics" && author != "Ashton Wilson") || contains_ai_author_word(author) {
        return Err(format!("{slug}: sole human authorship violated: {author}"));
    }
    if !is_valid_iso_date(pub_date) {
        return Err(format!("{slug}: invalid ISO publication_date: {pub_date}"));
    }
    if entry.keywords.is_empty() {
        return Err(format!("{slug}: keywords list is empty"));
    }
    if entry.keywords.len() > 10 {
        return Err(format!(
            "{slug}: {} keywords exceeds Hexagon's 10-tag maximum",
            entry.keywords.len()
        ));
    }

    let tex_path = root.join(&entry.tex_path);
    let tex_text = fs::read_to_string(&tex_path)
        .map_err(|e| format!("{slug}: missing tex_path {}: {e}", entry.tex_path))?;
    let (_plain, desc_html) = extract_clean_abstract_html(&tex_text, &entry.tex_path)?;

    let repo_doi = repo_meta.version_doi.trim();
    if !is_valid_doi(repo_doi) {
        return Err(format!("Invalid Morpheus repository archive DOI: {repo_doi}"));
    }
    let gh_url = repo_meta.github_url.trim_end_matches('/');
    let rel_tag = repo_meta.latest_release_tag.trim();
    if !is_valid_semver_tag(rel_tag) {
        return Err(format!("Invalid Morpheus latest_release_tag: {rel_tag}"));
    }
    let subpath = entry.repo_subpath.trim_matches('/');

    let palomar_pair: Option<(String, String)> = match (&entry.palomar_id, &entry.palomar_url) {
        (None, None) => None,
        (Some(pid_raw), Some(purl_raw)) => {
            let pid = pid_raw.trim();
            let purl = purl_raw.trim();
            if !is_valid_palomar_id(pid) {
                return Err(format!("{slug}: invalid palomar_id: {pid}"));
            }
            if extract_palomar_url_id(purl) != Some(pid) {
                return Err(format!("{slug}: invalid or mismatched palomar_url {purl} for {pid}"));
            }
            Some((pid.to_string(), purl.to_string()))
        }
        _ => return Err(format!("{slug}: palomar_id and palomar_url must both be set or both null")),
    };

    let mut related: Vec<JsonVal> = Vec::new();
    let mut seen_rel: BTreeSet<(String, String)> = BTreeSet::new();
    let mut add_rel = |identifier: &str, relation: &str, resource_type: &str, scheme: &str| {
        if identifier.is_empty() {
            return;
        }
        let key = (relation.to_string(), identifier.to_string());
        if seen_rel.insert(key) {
            let mut obj = BTreeMap::new();
            obj.insert("identifier".into(), JsonVal::Str(identifier.into()));
            obj.insert("relation".into(), JsonVal::Str(relation.into()));
            obj.insert("resource_type".into(), JsonVal::Str(resource_type.into()));
            obj.insert("scheme".into(), JsonVal::Str(scheme.into()));
            related.push(JsonVal::Obj(obj));
        }
    };

    add_rel(repo_doi, "isSupplementedBy", "software", "doi");
    add_rel(
        &format!("{gh_url}/tree/{rel_tag}/{subpath}"),
        "isSupplementedBy",
        "software",
        "url",
    );
    if let Some(hex_url) = &entry.hexagon_url {
        add_rel(hex_url.trim(), "isIdenticalTo", "publication-preprint", "url");
    }
    if let Some((_, purl)) = &palomar_pair {
        add_rel(purl, "isSupplementedBy", "software", "url");
    }
    for tc_url in &entry.tauceti_urls {
        add_rel(tc_url.trim(), "isSupplementedBy", "software", "url");
    }
    if let Some(tc_url) = &entry.tauceti_url {
        add_rel(tc_url.trim(), "isSupplementedBy", "software", "url");
    }
    for cslug in &entry.cross_link_slugs {
        if let Some(comp) = all_papers.iter().find(|p| &p.slug == cslug) {
            if let Some(cdoi) = &comp.zenodo_version_doi {
                if is_valid_doi(cdoi.trim()) {
                    add_rel(cdoi.trim(), "references", "publication-preprint", "doi");
                    continue;
                }
            }
            if let Some(chex) = &comp.hexagon_url {
                add_rel(chex.trim(), "references", "publication-preprint", "url");
            }
        }
    }

    let palomar_note = match &palomar_pair {
        Some((pid, purl)) => format!(" Palomar Registry Mathlib4 formalization: {pid} ({purl})."),
        None => String::new(),
    };
    let notes = if author == "Ashton Wilson" {
        format!(
            "Part of the Morpheus research program ({}, {gh_url}). \
             Copyright (c) 2026 Ergentics, LLC. All rights reserved. \
             MSC 2020: {msc}. \
             Code, formal proofs, calibration data, and SHA-256 provenance archive: \
             https://doi.org/{repo_doi}.{palomar_note}",
            entry.paper_id
        )
    } else {
        format!(
            "Part of the open-source Morpheus research program ({}, {gh_url}). \
             MSC 2020: {msc}. \
             Code, formal proofs, calibration data, and SHA-256 provenance archive: \
             https://doi.org/{repo_doi} (Code Model: MIT; Paper & Data Model: CC BY 4.0).{palomar_note}",
            entry.paper_id
        )
    };

    let mut creator = BTreeMap::new();
    creator.insert("name".into(), JsonVal::Str(author.into()));
    let mut md = BTreeMap::new();
    md.insert("title".into(), JsonVal::Str(title.into()));
    md.insert("upload_type".into(), JsonVal::Str("publication".into()));
    md.insert("publication_type".into(), JsonVal::Str("preprint".into()));
    md.insert("publication_date".into(), JsonVal::Str(pub_date.into()));
    md.insert("description".into(), JsonVal::Str(desc_html));
    md.insert("creators".into(), JsonVal::Arr(vec![JsonVal::Obj(creator)]));
    md.insert("access_right".into(), JsonVal::Str("open".into()));
    md.insert("license".into(), JsonVal::Str("cc-by-4.0".into()));
    md.insert("version".into(), JsonVal::Str(version.into()));
    md.insert("language".into(), JsonVal::Str("eng".into()));
    md.insert(
        "keywords".into(),
        JsonVal::Arr(entry.keywords.iter().map(|k| JsonVal::Str(k.clone())).collect()),
    );
    md.insert("notes".into(), JsonVal::Str(notes));
    md.insert("related_identifiers".into(), JsonVal::Arr(related));

    let mut outer = BTreeMap::new();
    outer.insert("metadata".into(), JsonVal::Obj(md));
    Ok(JsonVal::Obj(outer))
}

fn detect_duplicate_pdf_dict_keys(payload: &[u8]) -> Vec<String> {
    const CHECKED: &[&[u8]] = &[
        b"Producer",
        b"Creator",
        b"Author",
        b"Title",
        b"Subject",
        b"Keywords",
        b"CreationDate",
        b"ModDate",
        b"Trapped",
        b"Type",
        b"Pages",
        b"Root",
        b"Info",
    ];
    let mut dups = Vec::new();
    let n = payload.len();
    let mut i = 0;
    while i + 3 < n {
        if payload[i] == b'<' && payload[i + 1] == b'<' {
            let start = i + 2;
            let mut j = start;
            let mut valid = false;
            while j + 1 < n {
                if payload[j] == b'<' || (payload[j] == b'>' && payload[j + 1] != b'>') {
                    break;
                }
                if payload[j] == b'>' && payload[j + 1] == b'>' {
                    valid = true;
                    break;
                }
                j += 1;
            }
            if valid {
                let dict = &payload[start..j];
                // Strip parenthesized PDF strings before scanning /Key tokens
                let mut cleaned = Vec::with_capacity(dict.len());
                let mut k = 0;
                while k < dict.len() {
                    if dict[k] == b'(' {
                        k += 1;
                        while k < dict.len() && dict[k] != b')' {
                            if dict[k] == b'\\' && k + 1 < dict.len() {
                                k += 2;
                            } else {
                                k += 1;
                            }
                        }
                        if k < dict.len() {
                            k += 1;
                        }
                        cleaned.extend_from_slice(b"()");
                    } else {
                        cleaned.push(dict[k]);
                        k += 1;
                    }
                }
                let mut counts: BTreeMap<&[u8], usize> = BTreeMap::new();
                let mut m = 0;
                while m < cleaned.len() {
                    if cleaned[m] == b'/' {
                        let ks = m + 1;
                        let mut ke = ks;
                        while ke < cleaned.len()
                            && (cleaned[ke].is_ascii_alphanumeric()
                                || matches!(cleaned[ke], b'_' | b'.' | b'+' | b'-'))
                        {
                            ke += 1;
                        }
                        let key = &cleaned[ks..ke];
                        if CHECKED.contains(&key) {
                            *counts.entry(key).or_insert(0) += 1;
                        }
                        m = ke;
                    } else {
                        m += 1;
                    }
                }
                for (k_bytes, cnt) in counts {
                    if cnt > 1 {
                        dups.push(format!(
                            "/{} (x{cnt})",
                            String::from_utf8_lossy(k_bytes)
                        ));
                    }
                }
                i = j + 2;
                continue;
            }
        }
        i += 1;
    }
    dups
}

pub fn legacy_dup_key_ceiling(hex_zip_name: &str) -> usize {
    const WAIVED_DUP1: &[&str] = &[
        "triadic-wreath-nauru-hexagon.zip",
        "triadic-3adic-frontier-hexagon.zip",
        "arithmetic-frontiers-closure-hexagon.zip",
        "realquad-x02116-deg8-hexagon.zip",
        "triadic-open-frontiers-hexagon.zip",
        "even-primitive-octic-closure-hexagon.zip",
        "euler-mascheroni-frontier-hexagon.zip",
        "complete-deg8-nauru-closure-hexagon.zip",
    ];
    if WAIVED_DUP1.contains(&hex_zip_name) {
        1
    } else {
        0
    }
}

pub fn inspect_pdf_cleanliness(payload: &[u8], name: &str, max_dup_keys: usize) -> Result<(), String> {
    const FORBIDDEN: &[&[u8]] = &[
        b"/JavaScript",
        b"/JS ",
        b"/JS(",
        b"/JS<",
        b"/OpenAction",
        b"/AA ",
        b"/AA<<",
        b"/Launch",
        b"/RichMedia",
        b"/EmbeddedFile",
        b"/XFA",
        b"/SubmitForm",
        b"/ImportData",
        b"/GoToR",
    ];
    if !payload.starts_with(b"%PDF-") {
        return Err(format!("Invalid PDF header in {name}"));
    }
    // Single-pass scan for forbidden active tokens, local filesystem path leaks, and `<svg`.
    let n = payload.len();
    for i in 0..n {
        match payload[i] {
            b'/' => {
                let tail = &payload[i..];
                if tail.starts_with(b"/home/") || tail.starts_with(b"/Users/") {
                    return Err(format!("Local filesystem path metadata leak in {name}"));
                }
                for tok in FORBIDDEN {
                    if tail.starts_with(tok) {
                        return Err(format!(
                            "Forbidden active/unsafe PDF token {} in {name}",
                            String::from_utf8_lossy(tok)
                        ));
                    }
                }
            }
            b'f' => {
                let tail = &payload[i..];
                if tail.starts_with(b"file:") && tail.get(5..8) == Some(b"///") {
                    return Err(format!("Local filesystem path metadata leak in {name}"));
                }
            }
            b':' => {
                if payload[i..].starts_with(b":\\Users\\") {
                    return Err(format!("Local filesystem path metadata leak in {name}"));
                }
            }
            b'<' => {
                if i + 3 < n
                    && payload[i + 1].to_ascii_lowercase() == b's'
                    && payload[i + 2].to_ascii_lowercase() == b'v'
                    && payload[i + 3].to_ascii_lowercase() == b'g'
                {
                    return Err(format!("Embedded SVG markup detected inside PDF {name}"));
                }
            }
            _ => {}
        }
    }
    let dups = detect_duplicate_pdf_dict_keys(payload);
    if dups.len() > max_dup_keys {
        return Err(format!(
            "ISO 32000-1 duplicate PDF dictionary keys in {name}: {} (ceiling {max_dup_keys})",
            dups.join(", ")
        ));
    }
    Ok(())
}

fn standalone_tex_name(tex_filename: &str) -> &str {
    match tex_filename {
        "piece1_propulsion_hardware.tex" => "propulsion_hardware_guidance.tex",
        "piece2_smallbody_crtbp.tex" => "smallbody_crtbp_manifolds_tag.tex",
        "piece3_nullcone_tuft_hagedorn.tex" => "nullcone_hopf_hagedorn.tex",
        other => other,
    }
}

/// Snapshot all inputs into an immutable, TOCTOU-sealed upload plan.
pub fn seal_upload_plan(
    root: &Path,
    reg: &ZenodoRegistry,
    entry: &PaperEntry,
    policy: BundlePolicy,
) -> Result<SealedUploadPlan, String> {
    let payload_val = build_zenodo_metadata(root, entry, &reg.repo_meta, &reg.papers)?;
    let metadata_json = payload_val.to_canonical_json();
    let payload_fnv64 = fnv1a64_bytes(metadata_json.as_bytes());

    let pdf_src = root.join(&entry.pdf_path);
    let pdf_bytes = fs::read(&pdf_src)
        .map_err(|e| format!("{}: missing pdf_path {}: {e}", entry.slug, entry.pdf_path))?;
    inspect_pdf_cleanliness(
        &pdf_bytes,
        &entry.pdf_path,
        legacy_dup_key_ceiling(&entry.hexagon_zip_name),
    )?;
    let pdf_name = pdf_src
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or("Invalid pdf filename")?
        .to_string();

    let mut files = Vec::new();
    files.push(make_sealed_file(pdf_name, Some(pdf_src), pdf_bytes)?);

    if policy == BundlePolicy::Triad {
        let tar_src = root.join(&entry.arxiv_tar_path);
        let tar_bytes = fs::read(&tar_src).map_err(|e| {
            format!(
                "{}: missing arxiv_tar_path {}: {e}",
                entry.slug, entry.arxiv_tar_path
            )
        })?;
        let tar_name = tar_src
            .file_name()
            .and_then(|s| s.to_str())
            .ok_or("Invalid tar filename")?
            .to_string();
        if !tar_name.ends_with("-arxiv.tar.gz") {
            return Err(format!("{}: unexpected tarball name {tar_name}", entry.slug));
        }
        let expected_hex = format!(
            "{}-hexagon.zip",
            tar_name.trim_end_matches("-arxiv.tar.gz")
        );
        if expected_hex != entry.hexagon_zip_name {
            return Err(format!(
                "{}: hexagon_zip_name mismatch ({} != {expected_hex})",
                entry.slug, entry.hexagon_zip_name
            ));
        }
        files.push(make_sealed_file(tar_name, Some(tar_src), tar_bytes)?);

        // Assemble deterministic Hexagon ZIP from canonical paper/ sources and validate structurally.
        let tex_src = root.join(&entry.tex_path);
        let paper_dir = tex_src.parent().ok_or("Invalid tex parent dir")?;
        let bib_src = paper_dir.join("references.bib");
        let tex_bytes = fs::read(&tex_src)
            .map_err(|e| format!("{}: missing tex {}: {e}", entry.slug, entry.tex_path))?;
        let bib_bytes = fs::read(&bib_src)
            .map_err(|e| format!("{}: missing references.bib: {e}", entry.slug))?;
        let tex_fname = tex_src
            .file_name()
            .and_then(|s| s.to_str())
            .ok_or("Invalid tex filename")?;
        let tex_text = String::from_utf8(tex_bytes.clone())
            .map_err(|_| format!("{}: non-UTF-8 TeX source", entry.slug))?;

        let mut zip_members: BTreeMap<String, Vec<u8>> = BTreeMap::new();
        zip_members.insert(standalone_tex_name(tex_fname).to_string(), tex_bytes);
        zip_members.insert("references.bib".to_string(), bib_bytes);
        for fig_rel in extract_referenced_figures(&tex_text) {
            let fig_path = paper_dir.join(&fig_rel);
            let fig_bytes = fs::read(&fig_path)
                .map_err(|e| format!("{}: missing figure {fig_rel}: {e}", entry.slug))?;
            zip_members.insert(fig_rel, fig_bytes);
        }
        let zip_bytes = build_deterministic_stored_zip(&zip_members);
        let _members = validate_stored_hexagon_zip(&zip_bytes)?;
        files.push(make_sealed_file(entry.hexagon_zip_name.clone(), None, zip_bytes)?);
    }

    finalize_sealed_plan(
        entry.slug.clone(),
        entry.paper_id.clone(),
        entry.version.clone(),
        policy,
        reg.registry_sha256.clone(),
        metadata_json,
        payload_fnv64,
        files,
    )
}

pub fn make_sealed_file(
    filename: String,
    disk_source: Option<PathBuf>,
    bytes: Vec<u8>,
) -> Result<SealedFile, String> {
    if filename.is_empty() || filename.contains('/') || filename.contains('\\') || filename.contains("..") {
        return Err(format!("E_BUNDLE_POLICY_VIOLATION: invalid staged filename '{filename}'"));
    }
    if bytes.is_empty() {
        return Err(format!("E_BUNDLE_POLICY_VIOLATION: empty 0-byte staged file '{filename}'"));
    }
    if bytes.len() > MAX_SINGLE_FILE_BYTES {
        return Err(format!(
            "E_BUNDLE_POLICY_VIOLATION: file '{filename}' exceeds {} bytes",
            MAX_SINGLE_FILE_BYTES
        ));
    }
    let size = bytes.len();
    let sha256 = sha256_hex(&bytes);
    let md5 = wire_md5_hex(&bytes);
    let fnv64 = fnv1a64_bytes(&bytes);
    Ok(SealedFile {
        filename,
        disk_source,
        bytes,
        size,
        sha256,
        md5,
        fnv64,
    })
}

#[allow(clippy::too_many_arguments)]
pub fn finalize_sealed_plan(
    slug: String,
    paper_id: String,
    version: String,
    policy: BundlePolicy,
    registry_sha256: String,
    metadata_json: String,
    payload_fnv64: u64,
    files: Vec<SealedFile>,
) -> Result<SealedUploadPlan, String> {
    if files.len() != policy.expected_file_count() {
        return Err(format!(
            "E_BUNDLE_POLICY_VIOLATION: policy '{}' requires {} file(s), got {}",
            policy.as_str(),
            policy.expected_file_count(),
            files.len()
        ));
    }
    let mut seen_names = BTreeSet::new();
    let mut total_bytes = 0usize;
    let mut manifest = format!(
        "slug={slug}\nversion={version}\npolicy={}\nreg={registry_sha256}\npayload=0x{payload_fnv64:016x}\n",
        policy.as_str()
    );
    for f in &files {
        if f.bytes.is_empty() {
            return Err(format!("E_BUNDLE_POLICY_VIOLATION: empty file '{}'", f.filename));
        }
        if !seen_names.insert(f.filename.as_str()) {
            return Err(format!("E_BUNDLE_POLICY_VIOLATION: duplicate staged filename '{}'", f.filename));
        }
        total_bytes = total_bytes.saturating_add(f.size);
        manifest.push_str(&format!(
            "file={} size={} sha256={} md5={}\n",
            f.filename, f.size, f.sha256, f.md5
        ));
    }
    if total_bytes > MAX_TOTAL_BUNDLE_BYTES {
        return Err(format!(
            "E_BUNDLE_POLICY_VIOLATION: total bundle bytes {total_bytes} exceed limit {MAX_TOTAL_BUNDLE_BYTES}"
        ));
    }
    let plan_sha256 = sha256_hex(manifest.as_bytes());
    Ok(SealedUploadPlan {
        slug,
        paper_id,
        version,
        policy,
        registry_sha256,
        metadata_json,
        payload_fnv64,
        files,
        total_bytes,
        plan_sha256,
    })
}

impl SealedUploadPlan {
    /// Re-verify disk inputs against the immutable snapshot immediately prior to transport.
    /// Catches mid-run TOCTOU edits to either `paper_dois.json` or any staged source file.
    pub fn verify_no_midrun_mutation(&self, registry_path: &Path) -> Result<(), String> {
        let cur_reg_bytes = fs::read(registry_path)
            .map_err(|e| format!("E_REGISTRY_DRIFT: cannot re-read {}: {e}", registry_path.display()))?;
        let cur_reg_sha = sha256_hex(&cur_reg_bytes);
        if cur_reg_sha != self.registry_sha256 {
            return Err(format!(
                "E_REGISTRY_DRIFT: registry mutated mid-run (sealed={} != live={})",
                &self.registry_sha256[..12],
                &cur_reg_sha[..12]
            ));
        }
        for f in &self.files {
            if let Some(src) = &f.disk_source {
                let live_bytes = fs::read(src).map_err(|e| {
                    format!("E_MIDRUN_MUTATION: cannot re-read {}: {e}", src.display())
                })?;
                let live_sha = sha256_hex(&live_bytes);
                if live_bytes.len() != f.size || live_sha != f.sha256 {
                    return Err(format!(
                        "E_MIDRUN_MUTATION: file '{}' changed mid-run (sealed {}B/{} != live {}B/{})",
                        f.filename,
                        f.size,
                        &f.sha256[..12],
                        live_bytes.len(),
                        &live_sha[..12]
                    ));
                }
            }
        }
        Ok(())
    }
}
