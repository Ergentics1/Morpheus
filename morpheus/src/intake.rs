// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Morpheus `.mph` Zero-Trust (0-Trust) Formal Assistant & Paper Intake Engine.
//!
//! Built natively on Morpheus's first-party `.mph` LCF proof kernel (`kernel.rs`),
//! `Morpheus-AutoProver-v0.4` (`prover/`), DataCite Schema 4.5 drift guard (`datacite.rs`),
//! and zero-`sorry` Lean 4.36.0 emitter (`lean_emit.rs`) to fire automatically on every
//! paper intake and edit (`papers/**`, `morpheus/**`).
//!
//! Core zero-trust invariant: every candidate proof synthesized by an agent,
//! prover, or human is treated as untrusted until independently re-verified by
//! the small LCF kernel (`0` cached assertions, `0` floating-point proof terms,
//! `0` social-trust prose inside `.mph` proofs).

use crate::agent::FIRST_PARTY_PROVER_MODEL;
use crate::datacite::{
    audit_datacite_registry, audit_tex_against_datacite_record, cross_check_paper_datacite,
    emit_datacite_json, load_datacite_registry, parse_datacite_registry,
    validate_datacite_json_payload,
};
use crate::kernel::{ModuleCert, ProofKind, ProofWitness, check_file, check_module};
use crate::lang::lexer::check_bidi_and_injection;
use crate::lang::{LatticeLevel, SourceId, parse_module};
use crate::lean_emit::emit_lean_certificate;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const MPH_INTAKE_COMMENT_MARKER: &str = "<!-- morpheus-mph-intake:v1 -->";

/// Canonical standard bibliography keys permitted inside `.mph` `source` blocks
/// even on earlier monographs that predate PRISMA-Math v1.6 citation upgrades.
const CANONICAL_STANDARD_KEYS: &[&str] = &[
    "apa2020",
    "page2021",
    "page2021ee",
    "mathlib2020",
    "wilson2026prismam",
];

/// Quarantined social-trust prose stems disallowed inside `.mph` proof artifacts
/// under Morpheus's zero-trust (0-trust) kernel model (`NEG-E58`, `MPH-I4`).
const QUARANTINED_TRUST_PROSE: &[(&str, &str)] = &[
    ("honestly", "use `explicitly conditioned` or `hypothesis-scoped`"),
    ("honesty", "use `claim-to-type parity` or `explicit hypothesis boundary`"),
    ("dishonestly", "use `unverified` or `claim-to-type mismatch`"),
    ("dishonesty", "use `claim-to-type mismatch`"),
    ("dishonest", "use `unverified` or `falsified claim`"),
    ("honest", "use `explicit hypothesis boundary` or `kernel-verified`"),
    ("trustworthy", "use `kernel-checked`"),
    ("good faith", "use `explicitly typed hypothesis`"),
    ("trust me", "use `LCF kernel certificate`"),
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IntakeFinding {
    pub check_id: &'static str,
    pub path: String,
    pub line: usize,
    pub message: String,
}

#[derive(Debug, Clone)]
pub struct PaperMphReport {
    pub paper_rel: String,
    pub mph_path: Option<String>,
    pub module_name: Option<String>,
    pub level: Option<LatticeLevel>,
    pub model: Option<String>,
    pub theorems_verified: usize,
    pub refutations_verified: usize,
    pub prisma_included: Option<usize>,
    pub bib_entries: usize,
    pub sources_declared: usize,
    pub lean_emit_lines: usize,
    pub seam_xor: u64,
    pub seam_fnv: u64,
    pub findings: Vec<IntakeFinding>,
    pub notes: Vec<String>,
}

#[derive(Debug, Clone)]
pub enum AssistOutcome {
    Proved {
        strategy: String,
        mph_snippet: String,
        lean_snippet: String,
        seam_xor: u64,
    },
    Refuted {
        counterexample: String,
        mph_snippet: String,
        seam_xor: u64,
    },
    Undecided {
        prove_err: String,
        refute_err: String,
    },
}

#[derive(Debug, Clone)]
pub struct IntakeSelfTestReport {
    pub passed: usize,
    pub total: usize,
    pub tp: usize,
    pub tn: usize,
    pub fp: usize,
    pub fn_count: usize,
    pub xor_digest: u64,
    pub fnv_digest: u64,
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

fn fnv1a_64(data: &[u8]) -> u64 {
    fnv1a_64_mix(0xCBF2_9CE4_8422_2325, data)
}

fn is_word_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn rel_posix(root: &Path, path: &Path) -> String {
    path.strip_prefix(root)
        .unwrap_or(path)
        .to_string_lossy()
        .replace('\\', "/")
}

/// Scans `.mph` source text for quarantined social-trust prose (`MPH-I4`, zero-trust).
pub fn scan_mph_zero_trust_prose(src: &str, path_label: &str) -> Vec<IntakeFinding> {
    let mut findings = Vec::new();
    if let Some(err) = check_bidi_and_injection(src) {
        findings.push(IntakeFinding {
            check_id: "MPH-I4",
            path: path_label.to_string(),
            line: 1,
            message: err,
        });
    }
    for (idx, line) in src.lines().enumerate() {
        let lc = line.to_ascii_lowercase();
        let bytes = lc.as_bytes();
        for &(stem, hint) in QUARANTINED_TRUST_PROSE {
            let sb = stem.as_bytes();
            let mut start = 0usize;
            while start + sb.len() <= bytes.len() {
                if let Some(pos) = lc[start..].find(stem) {
                    let abs = start + pos;
                    let end = abs + sb.len();
                    let left_ok = abs == 0 || !is_word_byte(bytes[abs - 1]);
                    let right_ok = end == bytes.len() || !is_word_byte(bytes[end]);
                    if left_ok && right_ok {
                        findings.push(IntakeFinding {
                            check_id: "MPH-I4",
                            path: path_label.to_string(),
                            line: idx + 1,
                            message: format!(
                                "quarantined social-trust prose `{stem}` inside .mph proof module ({hint})"
                            ),
                        });
                        break;
                    }
                    start = abs + 1;
                } else {
                    break;
                }
            }
        }
    }
    findings
}

/// Scans a paper verifier source file (Python, Rust, C++20, or Swift) for hardcoded boolean
/// tautologies inside paired positive/negative control tables (`MPH-I7`, `RG-2` / `RG-3`).
/// Catches inline constant conjunction/disjunction sabotages (`and False`, `or True`,
/// `&& false`, `|| true`) and literal boolean pair entries (`{true, false}`, `(true, false)`,
/// `(_, false)`, `(_, False)`) inside paired-control arrays (`pairs = [`, `let pairs`, `pairs{{`).
pub fn scan_verifier_paired_control_tautologies(src: &str, path_label: &str) -> Vec<IntakeFinding> {
    let mut findings = Vec::new();
    let mut in_pairs_block = false;
    let mut brace_depth: i32 = 0;

    for (idx, raw_line) in src.lines().enumerate() {
        let line_no = idx + 1;
        let code = if path_label.ends_with(".py") {
            raw_line.split('#').next().unwrap_or("")
        } else {
            raw_line.split("//").next().unwrap_or("")
        };
        let trimmed = code.trim();
        if trimmed.is_empty() {
            continue;
        }

        // 1. Direct constant-boolean sabotage conjunctions/disjunctions anywhere in verifier predicates.
        for &(pat, desc) in &[
            (" and False", "hardcoded `and False` tautological negative-control rejection"),
            (" or True", "hardcoded `or True` tautological positive-control acceptance"),
            (" && false", "hardcoded `&& false` tautological negative-control rejection"),
            (" || true", "hardcoded `|| true` tautological positive-control acceptance"),
        ] {
            if code.contains(pat) {
                findings.push(IntakeFinding {
                    check_id: "MPH-I7",
                    path: path_label.to_string(),
                    line: line_no,
                    message: format!("{desc} detected in verifier control (RG-2 / MPH-I7)"),
                });
            }
        }

        // 2. Track paired-control array blocks (`pairs = [`, `let pairs = [`, `let pairs: ... = [`, `pairs{{`).
        if !in_pairs_block {
            let starts_pairs = (trimmed.starts_with("pairs = [")
                || trimmed.starts_with("let pairs = [")
                || trimmed.starts_with("let pairs:")
                || trimmed.contains("pairs{{"))
                && (trimmed.contains('[') || trimmed.contains("{{"));
            if starts_pairs {
                in_pairs_block = true;
                brace_depth = 0;
                for ch in code.chars() {
                    match ch {
                        '[' | '{' => brace_depth += 1,
                        ']' | '}' => brace_depth -= 1,
                        _ => {}
                    }
                }
                if brace_depth <= 0 {
                    in_pairs_block = false;
                }
                continue;
            }
        } else {
            let compact: String = trimmed.chars().filter(|c| !c.is_whitespace()).collect();
            let has_lit_pair = compact.contains("{true,false}")
                || compact.contains("(true,false)")
                || compact.contains("(True,False)")
                || compact.contains(",false),")
                || compact.contains(",false},")
                || compact.contains(",False),")
                || compact.contains("(true,")
                || compact.contains("{true,")
                || compact.contains("(True,");
            if has_lit_pair {
                findings.push(IntakeFinding {
                    check_id: "MPH-I7",
                    path: path_label.to_string(),
                    line: line_no,
                    message: "literal boolean (`true`/`false`) slot inside paired-control array — evaluate a live governing-equation predicate instead (RG-2 / MPH-I7)".to_string(),
                });
            }
            for ch in code.chars() {
                match ch {
                    '[' | '{' => brace_depth += 1,
                    ']' | '}' => brace_depth -= 1,
                    _ => {}
                }
            }
            if brace_depth <= 0 {
                in_pairs_block = false;
            }
        }
    }
    findings
}

fn audit_paper_verifiers_antitautology(root: &Path, paper_dir: &Path) -> Vec<IntakeFinding> {
    let mut findings = Vec::new();
    let subdirs = [
        ("code", ".py"),
        ("rust/src", ".rs"),
        ("cpp", ".cpp"),
        ("swift", ".swift"),
    ];
    for (sub, ext) in subdirs {
        let dir = paper_dir.join(sub);
        let Ok(rd) = fs::read_dir(&dir) else {
            continue;
        };
        let mut paths: Vec<PathBuf> = rd
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.is_file() && p.to_string_lossy().ends_with(ext))
            .collect();
        paths.sort();
        for p in paths {
            if let Ok(src) = fs::read_to_string(&p) {
                let rel = rel_posix(root, &p);
                findings.extend(scan_verifier_paired_control_tautologies(&src, &rel));
            }
        }
    }
    findings
}

/// Parses BibTeX entry keys and normalized DOIs / eprints / URLs / titles from `paper/references.bib`.
pub fn parse_bib_keys_and_dois(bib_src: &str) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut keys = BTreeSet::new();
    let mut ids = BTreeSet::new();
    for line in bib_src.lines() {
        let t = line.trim();
        if t.starts_with('@') {
            if let Some(open) = t.find('{') {
                let rest = &t[open + 1..];
                if let Some(comma) = rest.find(',') {
                    let key = rest[..comma].trim();
                    if !key.is_empty() && !t[..open].eq_ignore_ascii_case("@string") {
                        keys.insert(key.to_string());
                    }
                }
            }
        }
        let lc = t.to_ascii_lowercase();
        let is_id_field = (lc.starts_with("doi")
            || lc.starts_with("eprint")
            || lc.starts_with("url")
            || lc.starts_with("title"))
            && lc.contains('=');
        if is_id_field {
            if let Some((_, rhs)) = t.split_once('=') {
                let clean = rhs
                    .trim()
                    .trim_end_matches(',')
                    .trim_matches(|c| c == '{' || c == '}' || c == '"')
                    .trim()
                    .to_ascii_lowercase();
                if !clean.is_empty() {
                    if lc.starts_with("title") {
                        let norm_title: String = clean
                            .chars()
                            .filter(|c| c.is_ascii_alphanumeric() || *c == ' ')
                            .collect();
                        if norm_title.len() >= 18 {
                            ids.insert(format!("title:{norm_title}"));
                        }
                    } else {
                        ids.insert(clean);
                    }
                }
            }
        }
    }
    (keys, ids)
}

/// Extracts `(identified, screened, eligible, included)` PRISMA counts from `AUDIT_INTAKE.md`
/// when present in standard Morpheus markdown table format (2-column or 3-column summary tables).
pub fn parse_audit_intake_prisma(audit_md: &str) -> Option<(usize, usize, usize, usize)> {
    let mut ident = None;
    let mut screen = None;
    let mut elig = None;
    let mut incl = None;
    for line in audit_md.lines() {
        let t = line.trim();
        if !t.starts_with('|') {
            continue;
        }
        let cols: Vec<&str> = t.split('|').map(str::trim).filter(|c| !c.is_empty()).collect();
        if cols.len() < 2 {
            continue;
        }
        let phase_lc = cols[0].to_ascii_lowercase();
        let extract_cell_num = |cell: &str| -> Option<usize> {
            cell.split(|ch: char| !ch.is_ascii_digit())
                .filter(|tok| !tok.is_empty())
                .filter_map(|tok| tok.parse::<usize>().ok())
                .find(|&n| !(1900..=2099).contains(&n))
        };
        let col1_leads_count = {
            let trimmed = cols[1].trim_start_matches(['*', '`', ' ']);
            trimmed.starts_with(|c: char| c.is_ascii_digit())
                || trimmed.starts_with("N =")
                || trimmed.starts_with("n =")
        };
        let first_num = if col1_leads_count {
            extract_cell_num(cols[1])
        } else {
            extract_cell_num(cols.last().copied().unwrap_or(""))
        };
        let Some(val) = first_num else {
            continue;
        };
        if phase_lc.contains("identification") && ident.is_none() {
            ident = Some(val);
        } else if phase_lc.contains("screening") && screen.is_none() {
            screen = Some(val);
        } else if phase_lc.contains("eligibility") && elig.is_none() {
            elig = Some(val);
        } else if phase_lc.contains("included") && incl.is_none() {
            incl = Some(val);
        }
    }
    Some((ident?, screen?, elig?, incl?))
}

/// Cross-checks a verified `.mph` certificate against paper workspace PRISMA,
/// bibliography, deterministic Lean 4.36.0 emission, and frontier derivations
/// (`MPH-I1`..`MPH-I5`).
pub fn cross_check_mph_against_paper(
    cert: &ModuleCert,
    mph_src: &str,
    mph_label: &str,
    paper_rel: &str,
    audit_md: Option<&str>,
    bib_src: Option<&str>,
) -> (usize, usize, Vec<IntakeFinding>, Vec<String>) {
    let mut findings = Vec::new();
    let mut notes = Vec::new();

    // MPH-I4: Zero-trust prose & bidi/prompt-injection audit on `.mph` source.
    findings.extend(scan_mph_zero_trust_prose(mph_src, mph_label));

    // MPH-I1 & MPH-I2: PRISMA counts & primary sources vs. AUDIT_INTAKE.md and references.bib.
    let mut bib_count = 0usize;
    if let Some(bib) = bib_src {
        let (bib_keys, bib_ids) = parse_bib_keys_and_dois(bib);
        bib_count = bib_keys.len();

        if let Some(p) = &cert.prisma {
            if !(p.identified >= p.screened
                && p.screened >= p.eligible
                && p.eligible >= p.included)
            {
                findings.push(IntakeFinding {
                    check_id: "MPH-I1",
                    path: mph_label.to_string(),
                    line: 1,
                    message: format!(
                        "non-monotone .mph PRISMA flow {}/{}/{}/{}",
                        p.identified, p.screened, p.eligible, p.included
                    ),
                });
            }
            if bib_count > 0 && (p.included as usize) != bib_count {
                findings.push(IntakeFinding {
                    check_id: "MPH-I1",
                    path: mph_label.to_string(),
                    line: 1,
                    message: format!(
                        ".mph PRISMA included={} != paper/references.bib entries ({bib_count})",
                        p.included
                    ),
                });
            }
            if let Some(amd) = audit_md {
                if let Some((ai, as_, ae, ak)) = parse_audit_intake_prisma(amd) {
                    if (
                        p.identified as usize,
                        p.screened as usize,
                        p.eligible as usize,
                        p.included as usize,
                    ) != (ai, as_, ae, ak)
                    {
                        findings.push(IntakeFinding {
                            check_id: "MPH-I1",
                            path: mph_label.to_string(),
                            line: 1,
                            message: format!(
                                ".mph PRISMA {}/{}/{}/{} != AUDIT_INTAKE.md {ai}/{as_}/{ae}/{ak}",
                                p.identified, p.screened, p.eligible, p.included
                            ),
                        });
                    }
                }
            }
        }

        // MPH-I2: Every declared `.mph` source must match bib key, DOI, URL/eprint, normalized title, or canonical registry key.
        for src in &cert.sources {
            let key_ok = bib_keys.contains(&src.key)
                || CANONICAL_STANDARD_KEYS.contains(&src.key.as_str());
            let id_ok = match &src.identifier {
                SourceId::Doi(d) => bib_ids.contains(&d.to_ascii_lowercase()),
                SourceId::Url(u) => {
                    let ul = u.to_ascii_lowercase();
                    let last_seg = ul.rsplit('/').next().unwrap_or("");
                    bib_ids.contains(&ul) || (!last_seg.is_empty() && bib_ids.contains(last_seg))
                }
                _ => false,
            };
            let apa_norm: String = src
                .apa
                .to_ascii_lowercase()
                .chars()
                .filter(|c| c.is_ascii_alphanumeric() || *c == ' ')
                .collect();
            let title_ok = bib_ids.iter().any(|entry| {
                entry
                    .strip_prefix("title:")
                    .is_some_and(|t| t.len() >= 18 && apa_norm.contains(t))
            });
            if !key_ok && !id_ok && !title_ok {
                findings.push(IntakeFinding {
                    check_id: "MPH-I2",
                    path: mph_label.to_string(),
                    line: 1,
                    message: format!(
                        ".mph source `{}` not found by key or DOI in {paper_rel}/paper/references.bib",
                        src.key
                    ),
                });
            }
        }
    }

    // MPH-I3: Zero-trust deterministic Lean 4.36.0 certificate emission check.
    let lean_a = emit_lean_certificate(cert);
    let lean_b = emit_lean_certificate(cert);
    let lean_lines = lean_a.lines().count();
    if lean_a != lean_b || lean_lines == 0 {
        findings.push(IntakeFinding {
            check_id: "MPH-I3",
            path: mph_label.to_string(),
            line: 1,
            message: "non-deterministic or empty Lean 4.36.0 emission from .mph kernel".to_string(),
        });
    } else {
        for bad in ["sorry", "admit", "native_decide", "axiom ", "unsafe "] {
            let has_code_hit = lean_a.lines().any(|l| {
                let t = l.trim();
                !t.starts_with("--") && !t.starts_with("/-") && t.contains(bad)
            });
            if has_code_hit {
                findings.push(IntakeFinding {
                    check_id: "MPH-I3",
                    path: mph_label.to_string(),
                    line: 1,
                    message: format!("emitted Lean 4.36.0 certificate contained forbidden `{bad}`"),
                });
            }
        }
    }

    // MPH-I5: Frontier derivation `.mph` coverage check (MORPHEUS.md Section 5.1 OF-1).
    if paper_rel == "papers/spectral_graph_interlacing_tauceti" {
        let of1_count = cert
            .certs
            .iter()
            .filter(|c| c.name.starts_with("p21_of1_"))
            .count();
        if of1_count < 6 {
            findings.push(IntakeFinding {
                check_id: "MPH-I5",
                path: mph_label.to_string(),
                line: 1,
                message: format!(
                    "MORPHEUS.md §5.1 OF-1 derivation requires >= 6 kernel-checked `p21_of1_*` .mph theorems (found {of1_count})"
                ),
            });
        } else {
            notes.push(format!(
                "MORPHEUS.md §5.1 OF-1 derivation spine verified live in .mph ({of1_count} LCF theorems)"
            ));
        }
    }

    (bib_count, lean_lines, findings, notes)
}

/// Resolves a linked `.mph` module for a paper workspace (checks workspace-local
/// `proofs/*.mph` first, then `morpheus/proofs/*.mph` via `paper "..."` header or slug).
pub fn find_paper_mph_file(root: &Path, paper_dir: &Path) -> Option<PathBuf> {
    let local_dir = paper_dir.join("proofs");
    if local_dir.is_dir() {
        if let Ok(rd) = fs::read_dir(&local_dir) {
            let mut local_files: Vec<PathBuf> = rd
                .flatten()
                .map(|e| e.path())
                .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("mph"))
                .collect();
            local_files.sort();
            if let Some(first) = local_files.into_iter().next() {
                return Some(first);
            }
        }
    }

    let mph_dir = root.join("morpheus/proofs");
    let Ok(rd) = fs::read_dir(&mph_dir) else {
        return None;
    };
    let paper_rel = rel_posix(root, paper_dir);
    let basename = paper_rel.rsplit('/').next().unwrap_or(&paper_rel);
    let kebab = basename.replace('_', "-");
    let tokens: Vec<String> = basename
        .split('_')
        .filter(|t| t.len() >= 4)
        .map(|t| t.to_ascii_lowercase())
        .collect();

    let mut files: Vec<PathBuf> = rd
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("mph"))
        .collect();
    files.sort();

    let mut explicit_paper: Vec<(PathBuf, Option<String>)> = Vec::with_capacity(files.len());
    for p in files {
        let mut declared = None;
        if let Ok(txt) = fs::read_to_string(&p) {
            for line in txt.lines().take(24) {
                let t = line.trim();
                if let Some(rest) = t.strip_prefix("paper ") {
                    let val = rest.trim().trim_matches('"').to_string();
                    if val == kebab || val == basename {
                        return Some(p);
                    }
                    declared = Some(val);
                    break;
                }
            }
        }
        explicit_paper.push((p, declared));
    }

    if basename.starts_with("wp0") {
        return None;
    }

    for (p, declared) in &explicit_paper {
        if let Some(dp) = declared {
            if !dp.starts_with("hexagon:") && dp != &kebab && dp != basename {
                continue;
            }
        }
        let stem = p
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("")
            .to_ascii_lowercase();
        let hit_n = tokens.iter().filter(|tok| stem.contains(tok.as_str())).count();
        if (tokens.len() >= 2 && hit_n >= 2)
            || (basename == "piece1_propulsion_hardware" && stem.contains("horizon_hs1"))
            || (basename == "complete_deg8_nauru_closure" && stem.contains("deg8_closure"))
        {
            return Some(p.clone());
        }
    }
    None
}

/// Audits a single paper workspace through the Morpheus `.mph` zero-trust formal assistant.
pub fn audit_paper_intake(root: &Path, paper_dir: &Path) -> PaperMphReport {
    let paper_rel = rel_posix(root, paper_dir);
    let audit_md = fs::read_to_string(paper_dir.join("AUDIT_INTAKE.md")).ok();
    let bib_src = fs::read_to_string(paper_dir.join("paper/references.bib")).ok();
    let mut findings = audit_paper_verifiers_antitautology(root, paper_dir);
    let mut notes = Vec::new();

    let datacite_reg = load_datacite_registry(root).ok();
    let tex_src = datacite_reg.as_ref().and_then(|reg| {
        reg.papers
            .iter()
            .find(|p| p.repo_subpath == paper_rel)
            .and_then(|p| fs::read_to_string(root.join(&p.tex_path)).ok())
    });

    let Some(mph_path) = find_paper_mph_file(root, paper_dir) else {
        if let Some(ref reg) = datacite_reg {
            for df in cross_check_paper_datacite(
                reg,
                &paper_rel,
                None,
                None,
                audit_md.as_deref(),
                bib_src.as_deref(),
                tex_src.as_deref(),
            ) {
                findings.push(IntakeFinding {
                    check_id: "MPH-I6",
                    path: df.target,
                    line: 1,
                    message: format!("[{}] {}", df.rule_id, df.message),
                });
            }
        }
        let bib_entries = bib_src
            .as_deref()
            .map(|b| parse_bib_keys_and_dois(b).0.len())
            .unwrap_or(0);
        notes.push(format!(
            "No linked .mph certificate yet (generate starter via `morpheus-lang --intake-scaffold {paper_rel}`)"
        ));
        let fnv = fnv1a_64(format!("{paper_rel}|none|{bib_entries}").as_bytes());
        return PaperMphReport {
            paper_rel,
            mph_path: None,
            module_name: None,
            level: None,
            model: None,
            theorems_verified: 0,
            refutations_verified: 0,
            prisma_included: None,
            bib_entries,
            sources_declared: 0,
            lean_emit_lines: 0,
            seam_xor: splitmix64(fnv ^ 0x4D50_4849_4E54_414B),
            seam_fnv: fnv,
            findings,
            notes,
        };
    };

    let mph_rel = rel_posix(root, &mph_path);
    let mph_src = match fs::read_to_string(&mph_path) {
        Ok(s) => s,
        Err(e) => {
            findings.push(IntakeFinding {
                check_id: "MPH-IO",
                path: mph_rel.clone(),
                line: 1,
                message: format!("failed to read .mph file: {e}"),
            });
            let fnv = fnv1a_64(mph_rel.as_bytes());
            return PaperMphReport {
                paper_rel,
                mph_path: Some(mph_rel),
                module_name: None,
                level: None,
                model: None,
                theorems_verified: 0,
                refutations_verified: 0,
                prisma_included: None,
                bib_entries: 0,
                sources_declared: 0,
                lean_emit_lines: 0,
                seam_xor: splitmix64(fnv),
                seam_fnv: fnv,
                findings,
                notes,
            };
        }
    };

    match check_file(&mph_path) {
        Ok(cert) => {
            let n_thm = cert
                .certs
                .iter()
                .filter(|c| c.kind == ProofKind::Theorem)
                .count();
            let n_ref = cert
                .certs
                .iter()
                .filter(|c| c.kind == ProofKind::Refute)
                .count();
            let (bib_entries, lean_emit_lines, x_findings, x_notes) = cross_check_mph_against_paper(
                &cert,
                &mph_src,
                &mph_rel,
                &paper_rel,
                audit_md.as_deref(),
                bib_src.as_deref(),
            );
            findings.extend(x_findings);
            notes.extend(x_notes);
            // MPH-I6: Bidirectional DataCite Schema 4.5 drift guard (`DC05`/`DC06`/`DC08`/`DC11`).
            if let Some(ref reg) = datacite_reg {
                for df in cross_check_paper_datacite(
                    reg,
                    &paper_rel,
                    Some(&cert),
                    Some(&mph_rel),
                    audit_md.as_deref(),
                    bib_src.as_deref(),
                    tex_src.as_deref(),
                ) {
                    findings.push(IntakeFinding {
                        check_id: "MPH-I6",
                        path: df.target,
                        line: 1,
                        message: format!("[{}] {}", df.rule_id, df.message),
                    });
                }
            }
            PaperMphReport {
                paper_rel,
                mph_path: Some(mph_rel),
                module_name: Some(cert.module_name),
                level: Some(cert.level),
                model: Some(cert.model),
                theorems_verified: n_thm,
                refutations_verified: n_ref,
                prisma_included: cert.prisma.as_ref().map(|p| p.included as usize),
                bib_entries,
                sources_declared: cert.sources.len(),
                lean_emit_lines,
                seam_xor: cert.seam_xor,
                seam_fnv: cert.seam_fnv,
                findings,
                notes,
            }
        }
        Err(e) => {
            findings.push(IntakeFinding {
                check_id: "MPH-LCF",
                path: mph_rel.clone(),
                line: 1,
                message: format!("zero-trust .mph LCF kernel replay failed: {e}"),
            });
            let fnv = fnv1a_64(format!("{mph_rel}|ERR").as_bytes());
            PaperMphReport {
                paper_rel,
                mph_path: Some(mph_rel),
                module_name: None,
                level: None,
                model: None,
                theorems_verified: 0,
                refutations_verified: 0,
                prisma_included: None,
                bib_entries: 0,
                sources_declared: 0,
                lean_emit_lines: 0,
                seam_xor: splitmix64(fnv),
                seam_fnv: fnv,
                findings,
                notes,
            }
        }
    }
}

/// Interactive zero-trust `.mph` goal synthesizer (`--assist-goal "<prop>"`).
/// Attempts `theorem ... by auto` via `Morpheus-AutoProver-v0.4` + LCF kernel;
/// if unprovable, attempts `refute ... by auto` for a kernel-checked counterexample.
pub fn assist_goal(prop_text: &str) -> AssistOutcome {
    let clean_prop = prop_text.trim();
    let prove_src = format!(
        "module AssistGoal\nmodel \"{FIRST_PARTY_PROVER_MODEL}\"\nlevel L3_Kernel\ntheorem intake_goal :\n    {clean_prop}\n    by auto\n"
    );
    match parse_module(&prove_src).and_then(|m| check_module(&m)) {
        Ok(cert) => {
            let strategy = cert
                .certs
                .first()
                .map(|c| c.tactic.as_str().to_string())
                .unwrap_or_else(|| "auto".to_string());
            let lean_snippet = emit_lean_certificate(&cert);
            let mph_snippet = format!("theorem intake_goal :\n    {clean_prop}\n    by auto");
            return AssistOutcome::Proved {
                strategy,
                mph_snippet,
                lean_snippet,
                seam_xor: cert.seam_xor,
            };
        }
        Err(prove_err) => {
            let refute_src = format!(
                "module AssistRefute\nmodel \"{FIRST_PARTY_PROVER_MODEL}\"\nlevel L3_Kernel\nrefute intake_goal :\n    {clean_prop}\n    by auto\n"
            );
            match parse_module(&refute_src).and_then(|m| check_module(&m)) {
                Ok(cert) => {
                    let cex = cert
                        .certs
                        .first()
                        .map(|c| match &c.witness {
                            ProofWitness::Counterexample { vars, point, .. } => {
                                let parts: Vec<String> = vars
                                    .iter()
                                    .zip(point.iter())
                                    .map(|(v, val)| format!("{v} = {val}"))
                                    .collect();
                                parts.join(", ")
                            }
                            other => format!("{other:?}"),
                        })
                        .unwrap_or_else(|| "verified counterexample".to_string());
                    let mph_snippet =
                        format!("refute intake_goal :\n    {clean_prop}\n    by auto");
                    return AssistOutcome::Refuted {
                        counterexample: cex,
                        mph_snippet,
                        seam_xor: cert.seam_xor,
                    };
                }
                Err(refute_err) => AssistOutcome::Undecided {
                    prove_err,
                    refute_err,
                },
            }
        }
    }
}

/// Emits a Day-1 `L4_Sealed` `.mph` starter module synchronized with a paper
/// workspace's `AUDIT_INTAKE.md` PRISMA counts and `paper/references.bib` entries.
pub fn scaffold_mph_for_paper(root: &Path, paper_dir: &Path) -> Result<String, String> {
    let paper_rel = rel_posix(root, paper_dir);
    let slug = paper_rel.rsplit('/').next().unwrap_or(&paper_rel);
    let kebab = slug.replace('_', "-");
    let mod_name: String = slug
        .split('_')
        .filter(|s| !s.is_empty())
        .map(|part| {
            let mut cs = part.chars();
            match cs.next() {
                Some(first) => first.to_ascii_uppercase().to_string() + cs.as_str(),
                None => String::new(),
            }
        })
        .collect();

    let audit_md = fs::read_to_string(paper_dir.join("AUDIT_INTAKE.md")).ok();
    let bib_src = fs::read_to_string(paper_dir.join("paper/references.bib")).ok();
    let (bib_keys, _) = bib_src
        .as_deref()
        .map(parse_bib_keys_and_dois)
        .unwrap_or_default();
    let (ident, screen, elig, incl) = audit_md
        .as_deref()
        .and_then(parse_audit_intake_prisma)
        .unwrap_or((bib_keys.len(), bib_keys.len(), bib_keys.len(), bib_keys.len()));

    let mut out = String::new();
    out.push_str("-- Copyright (c) 2026 Ergentics LLC. All rights reserved.\n");
    out.push_str("-- Author: Ashton Wilson (Ergentics, LLC)\n");
    out.push_str("-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.\n");
    out.push_str("-- SPDX-License-Identifier: Apache-2.0\n\n");
    out.push_str(&format!("module {mod_name}\n"));
    out.push_str(&format!("paper \"{kebab}\"\n"));
    out.push_str("author \"Ashton Wilson\"\n");
    out.push_str("model \"Gemini 4 Neon\"\n");
    out.push_str("level L4_Sealed\n");
    out.push_str(&format!(
        "prisma identified={ident} screened={screen} eligible={elig} included={incl}\n"
    ));
    out.push_str("source apa2020 apa \"American Psychological Association. (2020). Publication manual of the American Psychological Association (7th ed.).\" doi \"10.1037/0000165-000\"\n");
    out.push_str("source page2021 apa \"Page, M. J., et al. (2021). The PRISMA 2020 statement. BMJ, 372, n71.\" doi \"10.1136/bmj.n71\"\n");
    out.push_str("source wilson2026prismam apa \"Wilson, A. (2026). PRISMA-Math v1.6. Ergentics, LLC.\" doi \"10.5281/zenodo.24727553\"\n\n");
    out.push_str("-- Replace with governing-equation theorems and counterexample refutations (`by auto`):\n");
    out.push_str("theorem intake_identity_anchor :\n");
    out.push_str("    forall x y : Rat, (x + y)^2 - (x - y)^2 == 4 * x * y\n");
    out.push_str("    by auto\n");
    Ok(out)
}

fn dir_has_non_cache_files(dir: &Path) -> bool {
    let Ok(rd) = fs::read_dir(dir) else {
        return false;
    };
    for e in rd.flatten() {
        let p = e.path();
        if let Some(name) = p.file_name().and_then(|s| s.to_str()) {
            if matches!(
                name,
                ".lake" | ".git" | "target" | "build" | ".build" | "__pycache__"
            ) {
                continue;
            }
        }
        return true;
    }
    false
}

/// Discovers all maintained paper workspaces under `papers/` deterministically.
pub fn discover_paper_workspaces(root: &Path) -> Vec<PathBuf> {
    let mut dirs = BTreeMap::new();
    let papers_root = root.join("papers");
    if let Ok(rd) = fs::read_dir(&papers_root) {
        for e in rd.flatten() {
            let p = e.path();
            if !p.is_dir() {
                continue;
            }
            if p.file_name().and_then(|s| s.to_str()) == Some("horizon_synthesis") {
                if let Ok(srd) = fs::read_dir(&p) {
                    for se in srd.flatten() {
                        let sp = se.path();
                        if sp.is_dir() && dir_has_non_cache_files(&sp) {
                            dirs.insert(rel_posix(root, &sp), sp);
                        }
                    }
                }
            } else if dir_has_non_cache_files(&p) {
                dirs.insert(rel_posix(root, &p), p);
            }
        }
    }
    dirs.into_values().collect()
}

/// Resolves all paper workspaces touched directly under `papers/**` OR indirectly
/// via a linked `morpheus/proofs/*.mph` edit between `base..head`.
pub fn changed_paper_workspaces(
    root: &Path,
    base: &str,
    head: &str,
) -> Result<Vec<PathBuf>, String> {
    let range = format!("{base}..{head}");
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
    let mut touched_mph: BTreeSet<PathBuf> = BTreeSet::new();
    for line in text.lines() {
        let trimmed = line.trim();
        let parts: Vec<&str> = trimmed.split('/').collect();
        if parts.len() >= 3 && parts[0] == "papers" {
            let d = if parts[1] == "horizon_synthesis" && parts.len() >= 4 {
                root.join("papers").join(parts[1]).join(parts[2])
            } else {
                root.join("papers").join(parts[1])
            };
            if d.is_dir() && dir_has_non_cache_files(&d) {
                set.insert(d);
            }
        } else if trimmed.starts_with("morpheus/proofs/") && trimmed.ends_with(".mph") {
            let mp = root.join(trimmed);
            if mp.is_file() {
                touched_mph.insert(mp);
            }
        }
    }
    if !touched_mph.is_empty() {
        for ws in discover_paper_workspaces(root) {
            if let Some(linked) = find_paper_mph_file(root, &ws) {
                if touched_mph.contains(&linked) {
                    set.insert(ws);
                }
            }
        }
    }
    Ok(set.into_iter().collect())
}

/// Renders a compact sticky Markdown section for `.github/workflows/paper-intake-bot.yml`.
pub fn render_intake_pr_comment(reports: &[PaperMphReport]) -> String {
    let total_findings: usize = reports.iter().map(|r| r.findings.len()).sum();
    let status = if total_findings == 0 {
        "**PASS**"
    } else {
        "**FAIL**"
    };
    let mut out = String::new();
    out.push_str(MPH_INTAKE_COMMENT_MARKER);
    out.push_str(&format!(
        "\n### Morpheus `.mph` Zero-Trust Formal Assistant (Intake & Edit) — {status}\n\n"
    ));
    out.push_str(
        "| Paper Workspace | `.mph` Module | Level | LCF Proofs (Thm / Refute) | PRISMA / Bib | Lean 4 Emit | Findings |\n",
    );
    out.push_str("| :--- | :--- | :---: | :---: | :---: | :---: | :---: |\n");
    if reports.is_empty() {
        out.push_str(
            "| *(no `papers/*` or linked `.mph` modules modified)* | none | — | `0 / 0` | — | `0L` | `0` |\n",
        );
    } else {
        for r in reports {
            let mname = r.module_name.as_deref().unwrap_or("*(unlinked)*");
            let lvl = r.level.map(|l| l.as_str()).unwrap_or("—");
            let pb = match r.prisma_included {
                Some(k) => format!("`{k} / {}`", r.bib_entries),
                None => format!("`— / {}`", r.bib_entries),
            };
            out.push_str(&format!(
                "| `{}` | `{}` | `{}` | `{} / {}` | {} | `{}L` | `{}` |\n",
                r.paper_rel,
                mname,
                lvl,
                r.theorems_verified,
                r.refutations_verified,
                pb,
                r.lean_emit_lines,
                r.findings.len()
            ));
        }
    }
    out.push('\n');
    if total_findings == 0 {
        out.push_str(
            "Zero-trust `.mph` LCF kernel replay, PRISMA/source cross-locks (`MPH-I1`–`MPH-I2`), deterministic Lean 4.36.0 emission (`MPH-I3`), proof-surface quarantine (`MPH-I4`), frontier derivation checks (`MPH-I5`), and DataCite Schema 4.5 drift guard (`MPH-I6` / `DC01`–`DC13`) passed.\n",
        );
    } else {
        out.push_str("#### Blocking Zero-Trust `.mph` Findings\n");
        for r in reports {
            for f in &r.findings {
                out.push_str(&format!(
                    "- **`{}`** `{}:{}`: {}\n",
                    f.check_id, f.path, f.line, f.message
                ));
            }
        }
    }
    let notes: Vec<&String> = reports.iter().flat_map(|r| r.notes.iter()).collect();
    if !notes.is_empty() {
        out.push_str("\n#### Assistant Notes\n");
        for n in notes.iter().take(8) {
            out.push_str(&format!("- {n}\n"));
        }
    }
    out
}

/// Runs the `16/16` paired zero-trust self-test suite (`MA01`–`MA16`, incl. DataCite `DC01`–`DC06`
/// drift controls) computing live `TP = 12, TN = 4, FP = 0, FN = 0` (`MCC = 1.000`).
pub fn run_intake_self_test() -> Result<IntakeSelfTestReport, String> {
    // Live positive controls (TN = 4):
    // MA01: Live `--assist-goal` proves Paper #21 general-d Citardauq gap-barrier theorem & emits zero-sorry Lean 4.
    let ma01_ok = matches!(
        assist_goal(
            "forall d s delta eps : Rat, d >= 2, 4 * (d - 1) * eps < s^2, delta * (s - (d - 1) * delta) <= eps => (2 * (d - 1) * delta - s)^2 > 0"
        ),
        AssistOutcome::Proved { ref lean_snippet, .. }
            if !lean_snippet.is_empty() && !lean_snippet.contains("sorry")
    );

    // MA02: Live `--assist-goal` refutes a false polynomial inequality with a verified counterexample.
    let ma02_ok = matches!(
        assist_goal("forall x : Rat, x^2 - 4 * x + 3 >= 0"),
        AssistOutcome::Refuted { ref counterexample, .. } if !counterexample.is_empty()
    );

    // MA03: Clean L4_Sealed .mph passes all MPH-I1..MPH-I4 cross-checks against matching AUDIT_INTAKE.md & references.bib.
    let clean_mph = "module CleanIntake\npaper \"clean-intake\"\nauthor \"Ashton Wilson\"\nmodel \"Gemini 4 Neon\"\nlevel L4_Sealed\nprisma identified=10 screened=8 eligible=4 included=2\nsource alpha2026 apa \"Author, A. (2026). Title.\" doi \"10.1000/alpha\"\nsource beta2026 apa \"Author, B. (2026). Title.\" doi \"10.1000/beta\"\ntheorem sq_id : forall x : Rat, (x + 1)^2 == x^2 + 2 * x + 1 by auto\n";
    let clean_audit = "| Phase | Count |\n| :--- | :---: |\n| **Identification** | 10 |\n| **Screening** | 8 |\n| **Eligibility** | 4 |\n| **Included** | 2 |\n";
    let clean_bib = "@article{alpha2026,\n  title={A},\n  doi={10.1000/alpha}\n}\n@article{beta2026,\n  title={B},\n  doi={10.1000/beta}\n}\n";
    let clean_cert = parse_module(clean_mph)
        .and_then(|m| check_module(&m))
        .map_err(|e| format!("MA03 clean_mph failed: {e}"))?;
    let (_, clean_lean_l, clean_errs, _) = cross_check_mph_against_paper(
        &clean_cert,
        clean_mph,
        "clean.mph",
        "papers/clean_intake",
        Some(clean_audit),
        Some(clean_bib),
    );
    let ma03_ok = clean_errs.is_empty() && clean_lean_l > 5;

    // MA13: Clean synthetic DataCite 4.5 registry + linked L4_Sealed .mph passes DC01-DC06 & emits deterministic DataCite JSON.
    let clean_dc_json = r#"{
  "schema_version": "1.0.0",
  "license": "CC BY 4.0",
  "doi_architecture": "two-tier-datacite-zenodo",
  "morpheus_repo_archive": {
    "github_repo": "Ergentics1/Morpheus",
    "github_url": "https://github.com/Ergentics1/Morpheus",
    "latest_release_tag": "v1.30.0",
    "version_doi": "10.5281/zenodo.24727553",
    "resource_type": "software"
  },
  "papers": [
    {
      "slug": "clean-intake",
      "paper_id": "Paper #99",
      "title": "Clean DataCite Control Paper",
      "author": "Ashton Wilson",
      "version": "1.0.0",
      "publication_date": "2026-12-29",
      "msc_2020": "Primary 15A42; Secondary 05C50",
      "keywords": ["spectral graph theory"],
      "tex_path": "papers/clean_intake/paper/clean_intake.tex",
      "pdf_path": "papers/clean_intake/paper/clean_intake.pdf",
      "arxiv_tar_path": "papers/clean_intake/arxiv/clean-intake-arxiv.tar.gz",
      "hexagon_zip_name": "clean-intake-hexagon.zip",
      "repo_subpath": "papers/clean_intake",
      "hexagon_id": "hexagon:2612.99999v1",
      "hexagon_url": "https://hexagonmath.org/2612.99999v1",
      "palomar_id": null,
      "palomar_url": null,
      "zenodo_concept_doi": null,
      "zenodo_version_doi": "10.5281/zenodo.99999999",
      "zenodo_deposition_id": 99999999,
      "zenodo_status": "published",
      "hexagon_primary_subject": "math.SP",
      "hexagon_cross_list_subjects": ["math.CO"],
      "cross_link_slugs": [],
      "cross_link_urls": ["https://github.com/Ergentics1/Morpheus/tree/main/papers/clean_intake"]
    }
  ]
}"#;
    let clean_tex = "\\title{Clean DataCite Control Paper}\n\\author{Ashton Wilson}\nMSC 2020: Primary 15A42; Secondary 05C50\n";
    let clean_dc_reg =
        parse_datacite_registry(clean_dc_json).map_err(|e| format!("MA13 parse failed: {e}"))?;
    let clean_dc_rep = audit_datacite_registry(&clean_dc_reg, None);
    let clean_dc_cross = cross_check_paper_datacite(
        &clean_dc_reg,
        "papers/clean_intake",
        Some(&clean_cert),
        Some("clean.mph"),
        Some(clean_audit),
        Some(clean_bib),
        Some(clean_tex),
    );
    let dc_payload_a = emit_datacite_json(&clean_dc_reg, &clean_dc_reg.papers[0], Some(&clean_cert));
    let dc_payload_b = emit_datacite_json(&clean_dc_reg, &clean_dc_reg.papers[0], Some(&clean_cert));
    let ma13_ok = clean_dc_rep.findings.is_empty()
        && clean_dc_cross.is_empty()
        && dc_payload_a == dc_payload_b
        && validate_datacite_json_payload(&dc_payload_a).is_ok()
        && dc_payload_a.contains("IsIdenticalTo")
        && dc_payload_a.contains("morpheusKernelSeal");

    // Live negative controls (TP = 16):
    // MA04: MPH-I1 catches PRISMA included count mismatch against references.bib.
    let bad_bib_1 = "@article{alpha2026,\n  title={A},\n  doi={10.1000/alpha}\n}\n";
    let ma04_caught = cross_check_mph_against_paper(
        &clean_cert,
        clean_mph,
        "ma04.mph",
        "papers/clean_intake",
        Some(clean_audit),
        Some(bad_bib_1),
    )
    .2
    .iter()
    .any(|f| f.check_id == "MPH-I1");

    // MA05: MPH-I1 catches PRISMA flow drift against AUDIT_INTAKE.md.
    let bad_audit = "| Phase | Count |\n| :--- | :---: |\n| **Identification** | 12 |\n| **Screening** | 8 |\n| **Eligibility** | 4 |\n| **Included** | 2 |\n";
    let ma05_caught = cross_check_mph_against_paper(
        &clean_cert,
        clean_mph,
        "ma05.mph",
        "papers/clean_intake",
        Some(bad_audit),
        Some(clean_bib),
    )
    .2
    .iter()
    .any(|f| f.check_id == "MPH-I1");

    // MA06: MPH-I2 catches ghost source key/DOI absent from references.bib.
    let ghost_bib = "@article{other1,\n  title={O1}\n}\n@article{other2,\n  title={O2}\n}\n";
    let ma06_caught = cross_check_mph_against_paper(
        &clean_cert,
        clean_mph,
        "ma06.mph",
        "papers/clean_intake",
        Some(clean_audit),
        Some(ghost_bib),
    )
    .2
    .iter()
    .any(|f| f.check_id == "MPH-I2");

    // MA07: MPH-I4 rejects quarantined social-trust ("honest") prose inside `.mph` proof module.
    let social_trust_mph = format!("-- Honest proof scope declaration.\n{clean_mph}");
    let ma07_caught = scan_mph_zero_trust_prose(&social_trust_mph, "ma07.mph")
        .iter()
        .any(|f| f.check_id == "MPH-I4");

    // MA08: MPH-I4 rejects Trojan-Source bidi override inside `.mph` proof module.
    let bidi_mph = format!("-- \u{202E}hidden\n{clean_mph}");
    let ma08_caught = scan_mph_zero_trust_prose(&bidi_mph, "ma08.mph")
        .iter()
        .any(|f| f.check_id == "MPH-I4");

    // MA09: Zero-trust LCF kernel rejects false theorem claim.
    let false_mph = "module BadFalse\nmodel \"Gemini 4 Neon\"\nlevel L3_Kernel\ntheorem bad : 2 + 2 == 5 by auto\n";
    let ma09_caught = parse_module(false_mph)
        .and_then(|m| check_module(&m))
        .is_err();

    // MA10: Zero-trust model allowlist rejects disallowed third-party agent model in `.mph`.
    let bad_model_mph = "module BadModel\nmodel \"ExternalAgent-9\"\nlevel L3_Kernel\ntheorem ok : 1 == 1 by auto\n";
    let ma10_caught = parse_module(bad_model_mph)
        .and_then(|m| check_module(&m))
        .is_err();

    // MA11: L4_Sealed rejects missing human `author` declaration.
    let no_author_mph = "module NoAuthor\nmodel \"Gemini 4 Neon\"\nlevel L4_Sealed\ntheorem ok : 1 == 1 by auto\n";
    let ma11_caught = parse_module(no_author_mph)
        .and_then(|m| check_module(&m))
        .is_err();

    // MA12: MPH-I5 catches missing OF-1 derivation theorems on Paper #21 workspace.
    let ma12_caught = cross_check_mph_against_paper(
        &clean_cert,
        clean_mph,
        "ma12.mph",
        "papers/spectral_graph_interlacing_tauceti",
        Some(clean_audit),
        Some(clean_bib),
    )
    .2
    .iter()
    .any(|f| f.check_id == "MPH-I5");

    // MA14: DC01 catches hexagon_id vs hexagon_url version drift & Zenodo DOI/deposition mismatch.
    let mut bad_dc1 = clean_dc_reg.clone();
    bad_dc1.papers[0].hexagon_url = Some("https://hexagonmath.org/2612.99999v2".to_string());
    bad_dc1.papers[0].zenodo_deposition_id = Some(88888888);
    let ma14_findings = audit_datacite_registry(&bad_dc1, None).findings;
    let ma14_caught = ma14_findings.iter().filter(|f| f.rule_id == "DC01").count() >= 2;

    // MA15: DC03 catches dangling cross_link_slugs edge & self-loop in DataCite relation graph.
    let mut bad_dc3 = clean_dc_reg.clone();
    bad_dc3.papers[0].cross_link_slugs =
        vec!["ghost-missing-paper".to_string(), "clean-intake".to_string()];
    let ma15_findings = audit_datacite_registry(&bad_dc3, None).findings;
    let ma15_caught = ma15_findings.iter().filter(|f| f.rule_id == "DC03").count() >= 2;

    // MA16: DC05 + DC06 (MPH-I6) catches `.mph` author/slug drift & unallocated Palomar claim in AUDIT_INTAKE.md.
    let mut bad_dc5 = clean_dc_reg.clone();
    bad_dc5.papers[0].author = "Ergentics".to_string();
    let bad_palomar_audit = format!("{clean_audit}\nPalomar ID: PALOMAR-2026-12-29-999999\n");
    let ma16_findings = cross_check_paper_datacite(
        &bad_dc5,
        "papers/clean_intake",
        Some(&clean_cert),
        Some("clean.mph"),
        Some(&bad_palomar_audit),
        Some(clean_bib),
        None,
    );
    let ma16_caught = ma16_findings.iter().any(|f| f.rule_id == "DC05")
        && ma16_findings.iter().any(|f| f.rule_id == "DC06");

    // MA17: DC08 catches `.tex` `\author`, `\title`, and Primary MSC 2020 drift against DataCite registry.
    let drifted_tex = "\\title{Completely Unrelated Renamed Monograph}\n\\author{Wrong Author}\nMSC 2020: Primary 99Z99\n";
    let ma17_findings = audit_tex_against_datacite_record(&clean_dc_reg.papers[0], drifted_tex);
    let ma17_caught = ma17_findings.iter().filter(|f| f.rule_id == "DC08").count() >= 3;

    // MA18: DC10 catches non-HTTPS / placeholder / token-leaking URLs and off-org TauCeti links.
    let mut bad_dc10 = clean_dc_reg.clone();
    bad_dc10.papers[0]
        .cross_link_urls
        .push("http://example.com/leak?token=ghp_12345".to_string());
    bad_dc10.papers[0]
        .tauceti_urls
        .push("https://evil.org/fake-tauceti".to_string());
    let ma18_findings = audit_datacite_registry(&bad_dc10, None).findings;
    let ma18_caught = ma18_findings.iter().filter(|f| f.rule_id == "DC10").count() >= 2;

    // MA19: DC11 catches `.mph` `source` DOI/year drift against `references.bib` + duplicate DOI across keys.
    let drifted_bib = "@article{alpha2026,\n  title={A},\n  year={2024},\n  doi={10.1000/wrong_alpha}\n}\n@article{beta2026,\n  title={B},\n  year={2026},\n  doi={10.1000/beta}\n}\n";
    let ma19_findings = cross_check_paper_datacite(
        &clean_dc_reg,
        "papers/clean_intake",
        Some(&clean_cert),
        Some("clean.mph"),
        Some(clean_audit),
        Some(drifted_bib),
        Some(clean_tex),
    );
    let dup_doi_mph = clean_mph.replace("10.1000/beta", "10.1000/alpha");
    let dup_doi_cert = parse_module(&dup_doi_mph)
        .and_then(|m| check_module(&m))
        .map_err(|e| format!("MA19 dup_doi_mph parse failed: {e}"))?;
    let ma19_dup = cross_check_paper_datacite(
        &clean_dc_reg,
        "papers/clean_intake",
        Some(&dup_doi_cert),
        Some("dup.mph"),
        Some(clean_audit),
        Some(clean_bib),
        Some(clean_tex),
    );
    let ma19_caught = ma19_findings.iter().filter(|f| f.rule_id == "DC11").count() >= 2
        && ma19_dup.iter().any(|f| f.rule_id == "DC11");

    // MA20: DC12 rejects non-standard DataCite 4.5 relationType and duplicate relatedIdentifier pairs.
    let bad_rel_json = dc_payload_a.replace("IsIdenticalTo", "InventedBogusRelation");
    let ma20_caught = validate_datacite_json_payload(&bad_rel_json).is_err();

    // MA21: Positive MPH-I7 clean multi-language paired controls + AutoProver v0.5.1 shifted-Taylor/hyp-residual SOS.
    let clean_py_ver = "pairs = [\n    (((1 + 2 * 0) + (1 + 2 * 0)) % 3 == (0 + 2 * 1) % 3, ((1 + 2 * 0) + (1 + 2 * 0)) % 3 == (0 + 2 * 0) % 3),\n]\n";
    let clean_cpp_ver = "const std::array<std::array<bool, 2>, 1> pairs{{\n    {42 == 7 * 6, 36 == 7 * 6},\n}};\n";
    let ma21_worp = matches!(
        assist_goal("forall m : Rat, m >= 5 => (4*m^2 - 14) * (4*(m + 1)^2 - 14) > 174 * 64"),
        AssistOutcome::Proved { .. }
    );
    let ma21_leilin = matches!(
        assist_goal("forall a b D y : Rat, 4*a*b > D^2, b > 0 => 4*b*(a + b*y^2 - D*y) > 0"),
        AssistOutcome::Proved { .. }
    );
    let ma21_ok = scan_verifier_paired_control_tautologies(clean_py_ver, "code/verify.py").is_empty()
        && scan_verifier_paired_control_tautologies(clean_cpp_ver, "cpp/verify.cpp").is_empty()
        && ma21_worp
        && ma21_leilin;

    // MA22: Negative MPH-I7 catches Python `and False`, Rust `(_, false)`, C++20 `{true, false}`, and Swift `(true, false)`.
    let bad_py = "pairs = [\n    (3 * 3 == 9, 1 + 8 == 9 and False),\n]\n";
    let bad_rs = "let pairs = [\n    (3 * 3 == 9, false),\n];\n";
    let bad_cpp = "const std::array<std::array<bool, 2>, 1> pairs{{\n    {true, false},\n}};\n";
    let bad_swift = "let pairs: [(Bool, Bool)] = [\n    (true, false),\n]\n";
    let ma22_caught = !scan_verifier_paired_control_tautologies(bad_py, "code/v.py").is_empty()
        && !scan_verifier_paired_control_tautologies(bad_rs, "rust/src/main.rs").is_empty()
        && !scan_verifier_paired_control_tautologies(bad_cpp, "cpp/v.cpp").is_empty()
        && !scan_verifier_paired_control_tautologies(bad_swift, "swift/v.swift").is_empty();

    let pos_cases = [
        ("MA01_ASSIST_PROVE_P21_GENERAL_D_CITARDAUQ_AND_LEAN", ma01_ok),
        ("MA02_ASSIST_REFUTE_FALSE_POLY_COUNTEREXAMPLE", ma02_ok),
        ("MA03_CLEAN_L4_SEALED_INTAKE_CROSS_LOCK", ma03_ok),
        ("MA13_CLEAN_DATACITE_45_REGISTRY_AND_EMIT", ma13_ok),
        ("MA21_MPH_I7_CLEAN_CONTROLS_AND_SHIFTED_TAYLOR_SOS", ma21_ok),
    ];
    let neg_cases = [
        ("MA04_MPH_I1_PRISMA_VS_BIB_MISMATCH_REJECT", ma04_caught),
        ("MA05_MPH_I1_PRISMA_VS_AUDIT_MISMATCH_REJECT", ma05_caught),
        ("MA06_MPH_I2_GHOST_SOURCE_KEY_REJECT", ma06_caught),
        ("MA07_MPH_I4_SOCIAL_TRUST_PROSE_REJECT", ma07_caught),
        ("MA08_MPH_I4_BIDI_OVERRIDE_REJECT", ma08_caught),
        ("MA09_LCF_FALSE_THEOREM_REJECT", ma09_caught),
        ("MA10_DISALLOWED_MODEL_REJECT", ma10_caught),
        ("MA11_L4_SEALED_MISSING_AUTHOR_REJECT", ma11_caught),
        ("MA12_MPH_I5_MISSING_OF1_DERIVATION_REJECT", ma12_caught),
        ("MA14_DC01_HEXAGON_ZENODO_ID_DRIFT_REJECT", ma14_caught),
        ("MA15_DC03_DANGLING_CROSS_LINK_GRAPH_REJECT", ma15_caught),
        ("MA16_MPH_I6_DC05_DC06_AUTHOR_PALOMAR_DRIFT_REJECT", ma16_caught),
        ("MA17_DC08_TEX_AUTHOR_TITLE_MSC_DRIFT_REJECT", ma17_caught),
        ("MA18_DC10_DATACITE_URL_AND_TAUCETI_HYGIENE_REJECT", ma18_caught),
        ("MA19_DC11_MPH_VS_BIB_DOI_YEAR_AND_DUP_REJECT", ma19_caught),
        ("MA20_DC12_DATACITE_45_VOCABULARY_REJECT", ma20_caught),
        ("MA22_MPH_I7_VERIFIER_PAIRED_CONTROL_TAUTOLOGY_REJECT", ma22_caught),
    ];

    let mut tp = 0usize;
    let mut fn_count = 0usize;
    let mut tn = 0usize;
    let mut fp = 0usize;
    let mut failed = Vec::new();
    let mut state: u64 = 0x4D50_4849_4E54_4131;
    let mut xor_acc: u64 = 0;
    let mut fnv_acc: u64 = 0xCBF2_9CE4_8422_2325;

    for (name, ok) in neg_cases {
        if ok {
            tp += 1;
        } else {
            fn_count += 1;
            failed.push(name);
        }
        state = splitmix64(state ^ fnv1a_64(name.as_bytes()));
        xor_acc ^= state;
        fnv_acc = fnv1a_64_mix(fnv_acc, name.as_bytes());
    }
    for (name, ok) in pos_cases {
        if ok {
            tn += 1;
        } else {
            fp += 1;
            failed.push(name);
        }
        state = splitmix64(state ^ fnv1a_64(name.as_bytes()));
        xor_acc ^= state;
        fnv_acc = fnv1a_64_mix(fnv_acc, name.as_bytes());
    }

    let total = neg_cases.len() + pos_cases.len();
    if !failed.is_empty() || fp != 0 || fn_count != 0 {
        return Err(format!(
            "Morpheus .mph intake assistant self-test failed ({}/{total}): {}",
            tp + tn,
            failed.join(", ")
        ));
    }

    Ok(IntakeSelfTestReport {
        passed: tp + tn,
        total,
        tp,
        tn,
        fp,
        fn_count,
        xor_digest: xor_acc,
        fnv_digest: fnv_acc,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_mph_intake_22_paired_controls_mcc_one() {
        let rep = run_intake_self_test().expect("all 22 .mph intake & DataCite controls must pass");
        assert_eq!(rep.passed, 22);
        assert_eq!(rep.total, 22);
        assert_eq!(rep.tp, 17);
        assert_eq!(rep.tn, 5);
        assert_eq!(rep.fp, 0);
        assert_eq!(rep.fn_count, 0);
    }
}
