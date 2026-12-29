// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Fail-loud Zenodo transport state machine, strict single-shot non-idempotent
//! `POST` safeguard, secret-redacting log sanitizer, and deterministic offline
//! mock transport for edge-case diagnostics (`E10`-`E18`).

use std::collections::{BTreeMap, VecDeque};

use crate::bundle::SealedUploadPlan;
use crate::crypto::wire_md5_hex;

pub const TRANSIENT_HTTP_CODES: &[u16] = &[429, 500, 502, 503, 504];

/// Strip literal tokens, `Bearer ...`, `access_token=...`, query strings, and newlines.
pub fn sanitize_zenodo_text(text: &str, secret_token: &str, max_len: usize) -> String {
    let mut s = text.to_string();
    if !secret_token.is_empty() {
        s = s.replace(secret_token, "[REDACTED]");
    }
    // Redact `access_token=<val>`
    s = redact_after_prefix(&s, "access_token=", "[REDACTED]");
    // Redact `Bearer <val>`
    s = redact_bearer(&s);
    // Strip query string `?....` up to whitespace or quote
    let mut no_query = String::with_capacity(s.len());
    let b = s.as_bytes();
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'?' {
            i += 1;
            while i < b.len() && !b[i].is_ascii_whitespace() && !matches!(b[i], b'"' | b'\'' | b')') {
                i += 1;
            }
            continue;
        }
        let ch = s[i..].chars().next().unwrap();
        no_query.push(ch);
        i += ch.len_utf8();
    }
    let mut flat = String::with_capacity(no_query.len());
    let mut prev_ws = false;
    for ch in no_query.chars() {
        if matches!(ch, '\r' | '\n' | '\t') || ch.is_whitespace() {
            if !prev_ws && !flat.is_empty() {
                flat.push(' ');
            }
            prev_ws = true;
        } else {
            flat.push(ch);
            prev_ws = false;
        }
    }
    let flat = flat.trim().to_string();
    if flat.len() > max_len && max_len >= 3 {
        let mut cut = max_len - 3;
        while cut > 0 && !flat.is_char_boundary(cut) {
            cut -= 1;
        }
        format!("{}...", &flat[..cut])
    } else {
        flat
    }
}

fn redact_after_prefix(s: &str, prefix: &str, rep: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let b = s.as_bytes();
    let mut i = 0;
    while i < b.len() {
        if s[i..].starts_with(prefix) {
            out.push_str(prefix);
            out.push_str(rep);
            i += prefix.len();
            while i < b.len()
                && !b[i].is_ascii_whitespace()
                && !matches!(b[i], b'&' | b'"' | b'\'')
            {
                i += 1;
            }
            continue;
        }
        let ch = s[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn redact_bearer(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let b = s.as_bytes();
    let mut i = 0;
    while i < b.len() {
        if s[i..].starts_with("Bearer") && i + 6 < b.len() && b[i + 6].is_ascii_whitespace() {
            out.push_str("Bearer [REDACTED]");
            let mut j = i + 6;
            while j < b.len() && b[j].is_ascii_whitespace() {
                j += 1;
            }
            while j < b.len()
                && (b[j].is_ascii_alphanumeric() || matches!(b[j], b'.' | b'_' | b'-'))
            {
                j += 1;
            }
            i = j;
            continue;
        }
        let ch = s[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HttpMethod {
    Get,
    Post,
    Put,
    Delete,
}

impl HttpMethod {
    pub fn as_str(self) -> &'static str {
        match self {
            HttpMethod::Get => "GET",
            HttpMethod::Post => "POST",
            HttpMethod::Put => "PUT",
            HttpMethod::Delete => "DELETE",
        }
    }

    pub fn is_mutating_post(self) -> bool {
        self == HttpMethod::Post
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TransportPolicy {
    /// Strictly enforced == 1: mutating POSTs NEVER auto-retry (duplicate-draft safeguard).
    pub post_max_attempts: u8,
    /// Opt-in retry strictly for idempotent GET/PUT/DELETE (default false = pure fail-loud).
    pub retry_idempotent: bool,
    pub idempotent_max_attempts: u8,
}

impl TransportPolicy {
    pub fn strict_fail_loud() -> Self {
        Self {
            post_max_attempts: 1,
            retry_idempotent: false,
            idempotent_max_attempts: 1,
        }
    }

    pub fn idempotent_retry_only(max_attempts: u8) -> Result<Self, String> {
        let pol = Self {
            post_max_attempts: 1,
            retry_idempotent: true,
            idempotent_max_attempts: max_attempts,
        };
        pol.validate()?;
        Ok(pol)
    }

    pub fn validate(self) -> Result<(), String> {
        if self.post_max_attempts != 1 {
            return Err(format!(
                "E_POST_RETRY_FORBIDDEN: non-idempotent POST max_attempts must be strictly 1, got {}",
                self.post_max_attempts
            ));
        }
        if self.idempotent_max_attempts == 0 || self.idempotent_max_attempts > 4 {
            return Err(format!(
                "Invalid idempotent_max_attempts: {}",
                self.idempotent_max_attempts
            ));
        }
        Ok(())
    }

    pub fn attempts_for(self, method: HttpMethod) -> Result<u8, String> {
        self.validate()?;
        if method.is_mutating_post() {
            Ok(1)
        } else if self.retry_idempotent {
            Ok(self.idempotent_max_attempts)
        } else {
            Ok(1)
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TransportError {
    Http { code: u16, body: String },
    Network(String),
    Protocol(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HttpResponse {
    pub status: u16,
    pub dep_id: Option<i64>,
    pub prereserved_doi: Option<String>,
    pub bucket_url: Option<String>,
    pub checksum: Option<String>,
}

pub trait ZenodoTransport {
    fn send(
        &mut self,
        method: HttpMethod,
        path: &str,
        body: &[u8],
    ) -> Result<HttpResponse, TransportError>;
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FsmState {
    Init,
    PlanSealed,
    DraftCreated(i64),
    MetadataValidated(i64),
    AssetsUploaded(i64),
    CompleteDraft { dep_id: i64, prereserved_doi: String },
    RolledBack(i64),
    HaltedFailLoud,
}

#[derive(Debug, Clone)]
pub struct ExecutionReport {
    pub final_state: FsmState,
    pub post_calls: usize,
    pub put_meta_calls: usize,
    pub put_file_calls: usize,
    pub delete_calls: usize,
    pub bytes_uploaded: usize,
    pub retry_warnings: Vec<String>,
    pub error: Option<String>,
}

pub struct TransportFsm {
    pub state: FsmState,
    pub policy: TransportPolicy,
    pub post_calls: usize,
    pub put_meta_calls: usize,
    pub put_file_calls: usize,
    pub delete_calls: usize,
    pub bytes_uploaded: usize,
    pub retry_warnings: Vec<String>,
}

impl TransportFsm {
    pub fn new(policy: TransportPolicy) -> Result<Self, String> {
        policy.validate()?;
        Ok(Self {
            state: FsmState::Init,
            policy,
            post_calls: 0,
            put_meta_calls: 0,
            put_file_calls: 0,
            delete_calls: 0,
            bytes_uploaded: 0,
            retry_warnings: Vec::new(),
        })
    }

    pub fn guard_upload_order(&self) -> Result<i64, String> {
        match self.state {
            FsmState::MetadataValidated(id) | FsmState::AssetsUploaded(id) => Ok(id),
            _ => Err(format!(
                "E_UPLOAD_BEFORE_METADATA: attempted file upload in state {:?}",
                self.state
            )),
        }
    }

    fn execute_with_policy<T: ZenodoTransport>(
        &mut self,
        transport: &mut T,
        method: HttpMethod,
        path: &str,
        body: &[u8],
    ) -> Result<HttpResponse, String> {
        let max_attempts = self.policy.attempts_for(method)?;
        for attempt in 1..=max_attempts {
            match method {
                HttpMethod::Post => self.post_calls += 1,
                HttpMethod::Put if path.starts_with("/deposit/depositions/") => {
                    self.put_meta_calls += 1;
                }
                HttpMethod::Put => {
                    self.put_file_calls += 1;
                    self.bytes_uploaded += body.len();
                }
                HttpMethod::Delete => self.delete_calls += 1,
                HttpMethod::Get => {}
            }
            match transport.send(method, path, body) {
                Ok(resp) => return Ok(resp),
                Err(TransportError::Http { code, body: err_b }) => {
                    let retryable = !method.is_mutating_post()
                        && self.policy.retry_idempotent
                        && TRANSIENT_HTTP_CODES.contains(&code);
                    if retryable && attempt < max_attempts {
                        self.retry_warnings.push(format!(
                            "WARN_IDEMPOTENT_RETRY attempt={attempt}/{max_attempts} method={} path={path} http={code}",
                            method.as_str()
                        ));
                        continue;
                    }
                    let tag = if method.is_mutating_post() {
                        "E_POST_SINGLE_SHOT"
                    } else {
                        "E_HTTP_FAIL_LOUD"
                    };
                    return Err(format!(
                        "{tag}: {} {path} failed (HTTP {code}): {}",
                        method.as_str(),
                        sanitize_zenodo_text(&err_b, "", 200)
                    ));
                }
                Err(TransportError::Network(msg)) => {
                    let retryable = !method.is_mutating_post() && self.policy.retry_idempotent;
                    if retryable && attempt < max_attempts {
                        self.retry_warnings.push(format!(
                            "WARN_IDEMPOTENT_RETRY attempt={attempt}/{max_attempts} method={} path={path} net={msg}",
                            method.as_str()
                        ));
                        continue;
                    }
                    let tag = if method.is_mutating_post() {
                        "E_POST_SINGLE_SHOT"
                    } else {
                        "E_NET_FAIL_LOUD"
                    };
                    return Err(format!(
                        "{tag}: {} {path} network error: {}",
                        method.as_str(),
                        sanitize_zenodo_text(&msg, "", 200)
                    ));
                }
                Err(TransportError::Protocol(msg)) => {
                    return Err(format!("E_PROTOCOL: {msg}"));
                }
            }
        }
        Err("E_RETRY_EXHAUSTED".into())
    }

    /// Execute full draft workflow on a sealed plan:
    /// `POST draft (1-shot)` -> `PUT metadata FIRST` -> `PUT files with MD5 verify` -> rollback on error.
    pub fn run_draft<T: ZenodoTransport>(
        &mut self,
        transport: &mut T,
        plan: &SealedUploadPlan,
    ) -> ExecutionReport {
        self.state = FsmState::PlanSealed;
        // Step 1: Strictly single-shot POST /deposit/depositions
        let create_res = self.execute_with_policy(transport, HttpMethod::Post, "/deposit/depositions", b"{}");
        let created = match create_res {
            Ok(r) => r,
            Err(e) => {
                self.state = FsmState::HaltedFailLoud;
                return self.report(Some(e));
            }
        };
        let Some(dep_id) = created.dep_id else {
            self.state = FsmState::HaltedFailLoud;
            return self.report(Some("E_PROTOCOL: POST draft returned no dep_id".into()));
        };
        let bucket_url = created
            .bucket_url
            .unwrap_or_else(|| format!("/files/bucket-{dep_id}"));
        let initial_doi = created
            .prereserved_doi
            .unwrap_or_else(|| format!("10.5281/zenodo.{dep_id}"));
        self.state = FsmState::DraftCreated(dep_id);

        // Step 2: Validate metadata BEFORE uploading a single file byte
        let meta_path = format!("/deposit/depositions/{dep_id}");
        let meta_res = self.execute_with_policy(
            transport,
            HttpMethod::Put,
            &meta_path,
            plan.metadata_json.as_bytes(),
        );
        let meta_resp = match meta_res {
            Ok(r) => r,
            Err(e) => {
                self.rollback_draft(transport, dep_id);
                return self.report(Some(e));
            }
        };
        let final_doi = meta_resp.prereserved_doi.unwrap_or(initial_doi);
        self.state = FsmState::MetadataValidated(dep_id);

        // Step 3: Upload sealed bytes and verify wire MD5 for every file
        for f in &plan.files {
            if let Err(e) = self.guard_upload_order() {
                self.rollback_draft(transport, dep_id);
                return self.report(Some(e));
            }
            let file_path = format!("{bucket_url}/{}", f.filename);
            match self.execute_with_policy(transport, HttpMethod::Put, &file_path, &f.bytes) {
                Ok(resp) => {
                    let expected = format!("md5:{}", f.md5);
                    if let Some(remote_chk) = resp.checksum {
                        if remote_chk != expected {
                            self.rollback_draft(transport, dep_id);
                            return self.report(Some(format!(
                                "E_WIRE_MD5_MISMATCH: {} local {expected} != remote {remote_chk}",
                                f.filename
                            )));
                        }
                    }
                }
                Err(e) => {
                    self.rollback_draft(transport, dep_id);
                    return self.report(Some(e));
                }
            }
        }
        self.state = FsmState::CompleteDraft {
            dep_id,
            prereserved_doi: final_doi,
        };
        self.report(None)
    }

    fn rollback_draft<T: ZenodoTransport>(&mut self, transport: &mut T, dep_id: i64) {
        let del_path = format!("/deposit/depositions/{dep_id}");
        let _ = self.execute_with_policy(transport, HttpMethod::Delete, &del_path, b"");
        self.state = FsmState::RolledBack(dep_id);
    }

    fn report(&self, error: Option<String>) -> ExecutionReport {
        ExecutionReport {
            final_state: self.state.clone(),
            post_calls: self.post_calls,
            put_meta_calls: self.put_meta_calls,
            put_file_calls: self.put_file_calls,
            delete_calls: self.delete_calls,
            bytes_uploaded: self.bytes_uploaded,
            retry_warnings: self.retry_warnings.clone(),
            error,
        }
    }
}

/// Deterministic offline in-memory Zenodo API simulator for edge-case testing (`E13`-`E18`).
pub struct MockZenodoTransport {
    pub next_dep_id: i64,
    pub active_drafts: BTreeMap<i64, Vec<String>>,
    pub created_drafts_total: usize,
    pub fault_queue: VecDeque<(HttpMethod, String, Result<HttpResponse, TransportError>)>,
    pub corrupt_md5_for_file: Option<String>,
}

impl MockZenodoTransport {
    pub fn new(start_dep_id: i64) -> Self {
        Self {
            next_dep_id: start_dep_id,
            active_drafts: BTreeMap::new(),
            created_drafts_total: 0,
            fault_queue: VecDeque::new(),
            corrupt_md5_for_file: None,
        }
    }

    pub fn inject_fault(&mut self, method: HttpMethod, path_prefix: &str, err: TransportError) {
        self.fault_queue
            .push_back((method, path_prefix.to_string(), Err(err)));
    }
}

impl ZenodoTransport for MockZenodoTransport {
    fn send(
        &mut self,
        method: HttpMethod,
        path: &str,
        body: &[u8],
    ) -> Result<HttpResponse, TransportError> {
        if let Some((fm, fp, _)) = self.fault_queue.front() {
            if *fm == method && path.starts_with(fp.as_str()) {
                let (_, _, res) = self.fault_queue.pop_front().unwrap();
                return res;
            }
        }
        match method {
            HttpMethod::Post if path == "/deposit/depositions" => {
                let id = self.next_dep_id;
                self.next_dep_id += 1;
                self.created_drafts_total += 1;
                self.active_drafts.insert(id, Vec::new());
                Ok(HttpResponse {
                    status: 201,
                    dep_id: Some(id),
                    prereserved_doi: Some(format!("10.5281/zenodo.{id}")),
                    bucket_url: Some(format!("/files/bucket-{id}")),
                    checksum: None,
                })
            }
            HttpMethod::Put if path.starts_with("/deposit/depositions/") => {
                let id_str = path.trim_start_matches("/deposit/depositions/");
                let id: i64 = id_str
                    .parse()
                    .map_err(|_| TransportError::Protocol(format!("Bad dep_id in {path}")))?;
                if !self.active_drafts.contains_key(&id) {
                    return Err(TransportError::Http {
                        code: 404,
                        body: "Draft not found".into(),
                    });
                }
                Ok(HttpResponse {
                    status: 200,
                    dep_id: Some(id),
                    prereserved_doi: Some(format!("10.5281/zenodo.{id}")),
                    bucket_url: Some(format!("/files/bucket-{id}")),
                    checksum: None,
                })
            }
            HttpMethod::Put if path.starts_with("/files/bucket-") => {
                let rest = path.trim_start_matches("/files/bucket-");
                let Some(slash) = rest.find('/') else {
                    return Err(TransportError::Protocol("Missing filename in bucket PUT".into()));
                };
                let id: i64 = rest[..slash]
                    .parse()
                    .map_err(|_| TransportError::Protocol("Bad bucket dep_id".into()))?;
                let fname = &rest[slash + 1..];
                let entry = self.active_drafts.get_mut(&id).ok_or_else(|| {
                    TransportError::Http {
                        code: 404,
                        body: "Bucket draft not found".into(),
                    }
                })?;
                if !entry.iter().any(|x| x == fname) {
                    entry.push(fname.to_string());
                }
                let md5 = if self.corrupt_md5_for_file.as_deref() == Some(fname) {
                    "00000000000000000000000000000000".to_string()
                } else {
                    wire_md5_hex(body)
                };
                Ok(HttpResponse {
                    status: 200,
                    dep_id: Some(id),
                    prereserved_doi: None,
                    bucket_url: None,
                    checksum: Some(format!("md5:{md5}")),
                })
            }
            HttpMethod::Delete if path.starts_with("/deposit/depositions/") => {
                let id_str = path.trim_start_matches("/deposit/depositions/");
                let id: i64 = id_str
                    .parse()
                    .map_err(|_| TransportError::Protocol(format!("Bad dep_id in {path}")))?;
                self.active_drafts.remove(&id);
                Ok(HttpResponse {
                    status: 204,
                    dep_id: Some(id),
                    prereserved_doi: None,
                    bucket_url: None,
                    checksum: None,
                })
            }
            _ => Err(TransportError::Protocol(format!(
                "Unsupported mock request {} {path}",
                method.as_str()
            ))),
        }
    }
}
