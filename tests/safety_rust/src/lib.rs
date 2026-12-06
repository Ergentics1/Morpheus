//! Zero-Crate Pure Rust Five-Language Forbid-Unsafe-Code Auditor (`CI-16`, MIT License).
//!
//! Independently audits all five Morpheus languages (`Rust`, `Lean 4.36.0`,
//! `Python 3.12+`, `C++20`, `Swift 6.4`), verifies compiler/CI safety locks,
//! validates `data/safety/MANIFEST.sha256` & byte-exact `SAFETY_LEDGER.md`
//! parity, runs `6/6` adversarial negative traps, and seals every audited file
//! into a keyed `SplitMix64` + `FNV-1a-64` order-invariant seam digest matching
//! `tests/unsafe_audit.py` bit-for-bit.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

const FNV_OFFSET: u64 = 0xCBF2_9CE4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01B3;

const PRUNE_DIRS: &[&str] = &[
    ".git",
    ".lake",
    "target",
    "__pycache__",
    ".build",
    ".swiftpm",
    "release-assets",
    "dist",
    "node_modules",
];

// ---------------------------------------------------------------------------
// Keyed SplitMix64, FNV-1a-64 & FIPS 180-4 SHA-256 (Pure Safe Rust)
// ---------------------------------------------------------------------------

pub fn splitmix64(x: u64) -> u64 {
    let mut z = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

pub fn fnv1a64_bytes(data: &[u8]) -> u64 {
    let mut h = FNV_OFFSET;
    for &b in data {
        h = (h ^ u64::from(b)).wrapping_mul(FNV_PRIME);
    }
    h
}

pub fn fnv1a64_u64_seq(vals: &[u64]) -> u64 {
    let mut h = FNV_OFFSET;
    for &v in vals {
        for shift in (0..64).step_by(8) {
            h = (h ^ ((v >> shift) & 0xFF)).wrapping_mul(FNV_PRIME);
        }
    }
    h
}

pub fn compute_seam_seal(records: &[String], seed: u64) -> (u64, u64, bool) {
    let hashes: Vec<u64> = records.iter().map(|r| fnv1a64_bytes(r.as_bytes())).collect();
    let mut xor_fwd: u64 = 0;
    for &h in &hashes {
        xor_fwd ^= splitmix64(seed ^ h);
    }
    let mut xor_rev: u64 = 0;
    for &h in hashes.iter().rev() {
        xor_rev ^= splitmix64(seed ^ h);
    }
    let fnv = fnv1a64_u64_seq(&hashes);
    (xor_fwd, fnv, xor_fwd == xor_rev)
}

pub fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = data.to_vec();
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }
    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

pub fn sha256_hex(data: &[u8]) -> String {
    let mut s = String::with_capacity(64);
    for b in sha256_bytes(data) {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

fn sha256_file(path: &Path) -> Result<String, String> {
    let bytes = fs::read(path).map_err(|e| format!("read {}: {e}", path.display()))?;
    Ok(sha256_hex(&bytes))
}

// ---------------------------------------------------------------------------
// Minimal RFC 8259 JSON Parser (Pure Safe Rust)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum JsonVal {
    Null,
    Bool(bool),
    Num(i64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

impl JsonVal {
    fn as_obj(&self) -> Result<&BTreeMap<String, JsonVal>, String> {
        match self {
            JsonVal::Obj(m) => Ok(m),
            _ => Err("expected JSON object".into()),
        }
    }
    fn get(&self, key: &str) -> Result<&JsonVal, String> {
        self.as_obj()?
            .get(key)
            .ok_or_else(|| format!("missing JSON key '{key}'"))
    }
    fn as_str(&self) -> Result<&str, String> {
        match self {
            JsonVal::Str(s) => Ok(s.as_str()),
            _ => Err("expected JSON string".into()),
        }
    }
    fn as_i64(&self) -> Result<i64, String> {
        match self {
            JsonVal::Num(n) => Ok(*n),
            _ => Err("expected JSON integer".into()),
        }
    }
    fn as_bool(&self) -> Result<bool, String> {
        match self {
            JsonVal::Bool(b) => Ok(*b),
            _ => Err("expected JSON bool".into()),
        }
    }
    fn as_str_vec(&self) -> Result<Vec<String>, String> {
        match self {
            JsonVal::Arr(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(x.as_str()?.to_string());
                }
                Ok(out)
            }
            _ => Err("expected JSON array of strings".into()),
        }
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(s: &'a str) -> Self {
        Self {
            bytes: s.as_bytes(),
            pos: 0,
        }
    }
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && matches!(self.bytes[self.pos], b' ' | b'\n' | b'\r' | b'\t') {
            self.pos += 1;
        }
    }
    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.bytes.get(self.pos).copied()
    }
    fn parse_val(&mut self) -> Result<JsonVal, String> {
        match self.peek().ok_or("unexpected EOF in JSON")? {
            b'{' => self.parse_obj(),
            b'[' => self.parse_arr(),
            b'"' => Ok(JsonVal::Str(self.parse_str()?)),
            b't' => self.expect_lit(b"true", JsonVal::Bool(true)),
            b'f' => self.expect_lit(b"false", JsonVal::Bool(false)),
            b'n' => self.expect_lit(b"null", JsonVal::Null),
            b'-' | b'0'..=b'9' => self.parse_num(),
            c => Err(format!("unexpected JSON byte '{}' at {}", c as char, self.pos)),
        }
    }
    fn expect_lit(&mut self, lit: &[u8], val: JsonVal) -> Result<JsonVal, String> {
        self.skip_ws();
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(format!("invalid literal at {}", self.pos))
        }
    }
    fn parse_str(&mut self) -> Result<String, String> {
        self.skip_ws();
        if self.bytes.get(self.pos) != Some(&b'"') {
            return Err("expected '\"'".into());
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = *self.bytes.get(self.pos).ok_or("EOF after escape")?;
                self.pos += 1;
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
                        if self.pos + 4 > self.bytes.len() {
                            return Err("short \\u escape".into());
                        }
                        let hex = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
                            .map_err(|_| "utf8 \\u")?;
                        let code = u32::from_str_radix(hex, 16).map_err(|_| "bad \\u hex")?;
                        self.pos += 4;
                        if let Some(ch) = char::from_u32(code) {
                            out.push(ch);
                        }
                    }
                    other => return Err(format!("unknown escape \\{}", other as char)),
                }
            } else {
                let s = std::str::from_utf8(&self.bytes[self.pos..]).map_err(|_| "invalid utf8")?;
                let ch = s.chars().next().ok_or("eof")?;
                out.push(ch);
                self.pos += ch.len_utf8();
            }
        }
        Err("unterminated JSON string".into())
    }
    fn parse_num(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        let start = self.pos;
        if self.bytes.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos]).map_err(|_| "num utf8")?;
        let n = s.parse::<i64>().map_err(|_| format!("invalid int '{s}'"))?;
        Ok(JsonVal::Num(n))
    }
    fn parse_arr(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        self.pos += 1;
        let mut out = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonVal::Arr(out));
        }
        loop {
            out.push(self.parse_val()?);
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Arr(out));
                }
                _ => return Err("expected ',' or ']'".into()),
            }
        }
    }
    fn parse_obj(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        self.pos += 1;
        let mut map = BTreeMap::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonVal::Obj(map));
        }
        loop {
            let k = self.parse_str()?;
            if self.peek() != Some(b':') {
                return Err("expected ':'".into());
            }
            self.pos += 1;
            let v = self.parse_val()?;
            map.insert(k, v);
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Obj(map));
                }
                _ => return Err("expected ',' or '}'".into()),
            }
        }
    }
}

fn parse_json(s: &str) -> Result<JsonVal, String> {
    let mut p = JsonParser::new(s);
    p.parse_val()
}

// ---------------------------------------------------------------------------
// Repo Discovery & Pruned Deterministic File Walk
// ---------------------------------------------------------------------------

pub fn discover_repo_root() -> Result<PathBuf, String> {
    let mut cur = std::env::current_dir().map_err(|e| format!("cwd: {e}"))?;
    for _ in 0..8 {
        if cur.join("data").join("safety").join("unsafe_policy.json").is_file() {
            return Ok(cur);
        }
        if !cur.pop() {
            break;
        }
    }
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    if let Some(root) = manifest_dir.parent().and_then(|p| p.parent()) {
        if root.join("data").join("safety").join("unsafe_policy.json").is_file() {
            return Ok(root.to_path_buf());
        }
    }
    Err("Could not locate Morpheus repo root containing data/safety/unsafe_policy.json".into())
}

fn walk_repo_files(root: &Path) -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    fn visit(root: &Path, dir: &Path, out: &mut Vec<String>) -> Result<(), String> {
        let mut entries: Vec<fs::DirEntry> = fs::read_dir(dir)
            .map_err(|e| format!("read_dir {}: {e}", dir.display()))?
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| format!("dir entry: {e}"))?;
        entries.sort_by_key(|e| e.file_name());
        for entry in entries {
            let name_os = entry.file_name();
            let name = name_os.to_string_lossy();
            let path = entry.path();
            let ft = entry.file_type().map_err(|e| format!("file_type: {e}"))?;
            if ft.is_dir() {
                if PRUNE_DIRS.contains(&name.as_ref()) {
                    continue;
                }
                visit(root, &path, out)?;
            } else if ft.is_file() {
                let rel = path
                    .strip_prefix(root)
                    .map_err(|e| format!("strip_prefix: {e}"))?
                    .to_string_lossy()
                    .replace('\\', "/");
                out.push(rel);
            }
        }
        Ok(())
    }
    visit(root, root, &mut out)?;
    out.sort();
    Ok(out)
}

// ---------------------------------------------------------------------------
// Language-Aware Lexers & Comment/String Strippers (1-to-1 with Python)
// ---------------------------------------------------------------------------

fn is_ident_start(ch: char) -> bool {
    ch.is_alphabetic() || ch == '_'
}

fn is_ident_cont(ch: char) -> bool {
    ch.is_alphanumeric() || ch == '_'
}

fn extract_idents(code: &str) -> Vec<String> {
    let chars: Vec<char> = code.chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        if is_ident_start(chars[i]) {
            let mut j = i + 1;
            while j < chars.len() && is_ident_cont(chars[j]) {
                j += 1;
            }
            out.push(chars[i..j].iter().collect());
            i = j;
        } else {
            i += 1;
        }
    }
    out
}

fn starts_with_chars(chars: &[char], pos: usize, pat: &[char]) -> bool {
    if pos + pat.len() > chars.len() {
        return false;
    }
    &chars[pos..pos + pat.len()] == pat
}

fn strip_rust_comments_and_strings(src: &str) -> String {
    let c: Vec<char> = src.chars().collect();
    let n = c.len();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    while i < n {
        let ch = c[i];
        if ch == '/' && i + 1 < n && c[i + 1] == '/' {
            i += 2;
            while i < n && c[i] != '\n' {
                i += 1;
            }
            continue;
        }
        if ch == '/' && i + 1 < n && c[i + 1] == '*' {
            let mut depth = 1usize;
            i += 2;
            while i < n && depth > 0 {
                if i + 1 < n && c[i] == '/' && c[i + 1] == '*' {
                    depth += 1;
                    i += 2;
                } else if i + 1 < n && c[i] == '*' && c[i + 1] == '/' {
                    depth -= 1;
                    i += 2;
                } else {
                    if c[i] == '\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }
            out.push(' ');
            continue;
        }
        // Raw string r#"..."#, br#"..."#, cr#"..."#
        let prev_ident = i > 0 && is_ident_cont(c[i - 1]);
        let raw_start = if !prev_ident && ch == 'r' {
            Some(i + 1)
        } else if !prev_ident && (ch == 'b' || ch == 'c') && i + 1 < n && c[i + 1] == 'r' {
            Some(i + 2)
        } else {
            None
        };
        if let Some(rs) = raw_start {
            let mut j = rs;
            let mut hashes = 0usize;
            while j < n && c[j] == '#' {
                hashes += 1;
                j += 1;
            }
            if j < n && c[j] == '"' {
                j += 1;
                let mut closing = vec!['"'];
                for _ in 0..hashes {
                    closing.push('#');
                }
                while j < n {
                    if starts_with_chars(&c, j, &closing) {
                        j += closing.len();
                        break;
                    }
                    if c[j] == '\n' {
                        out.push('\n');
                    }
                    j += 1;
                }
                out.push(' ');
                i = j;
                continue;
            }
        }
        if !prev_ident && (ch == 'b' || ch == 'c') && i + 1 < n && c[i + 1] == '"' {
            i += 2;
            while i < n {
                if c[i] == '\\' && i + 1 < n {
                    i += 2;
                } else if c[i] == '"' {
                    i += 1;
                    break;
                } else {
                    if c[i] == '\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }
            out.push(' ');
            continue;
        }
        if ch == '"' {
            i += 1;
            while i < n {
                if c[i] == '\\' && i + 1 < n {
                    i += 2;
                } else if c[i] == '"' {
                    i += 1;
                    break;
                } else {
                    if c[i] == '\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }
            out.push(' ');
            continue;
        }
        if !prev_ident && ch == 'b' && i + 1 < n && c[i + 1] == '\'' {
            i += 2;
            if i < n && c[i] == '\\' {
                i += 2;
                while i < n && c[i] != '\'' && c[i] != '\n' {
                    i += 1;
                }
            } else if i < n {
                i += 1;
            }
            if i < n && c[i] == '\'' {
                i += 1;
            }
            out.push(' ');
            continue;
        }
        if ch == '\'' {
            if i + 1 < n && c[i + 1] == '\\' {
                let mut j = i + 2;
                while j < n && c[j] != '\'' && c[j] != '\n' {
                    j += 1;
                }
                if j < n && c[j] == '\'' {
                    out.push(' ');
                    i = j + 1;
                    continue;
                }
            } else if i + 2 < n && c[i + 2] == '\'' && c[i + 1] != '\n' {
                out.push(' ');
                i += 3;
                continue;
            }
        }
        out.push(ch);
        i += 1;
    }
    out
}

fn strip_lean_comments_and_strings(src: &str) -> String {
    let c: Vec<char> = src.chars().collect();
    let n = c.len();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    while i < n {
        let ch = c[i];
        if ch == '-' && i + 1 < n && c[i + 1] == '-' {
            i += 2;
            while i < n && c[i] != '\n' {
                i += 1;
            }
            continue;
        }
        if ch == '/' && i + 1 < n && c[i + 1] == '-' {
            let mut depth = 1usize;
            i += 2;
            while i < n && depth > 0 {
                if i + 1 < n && c[i] == '/' && c[i + 1] == '-' {
                    depth += 1;
                    i += 2;
                } else if i + 1 < n && c[i] == '-' && c[i + 1] == '/' {
                    depth -= 1;
                    i += 2;
                } else {
                    if c[i] == '\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }
            out.push(' ');
            continue;
        }
        if ch == '"' {
            i += 1;
            while i < n {
                if c[i] == '\\' && i + 1 < n {
                    i += 2;
                } else if c[i] == '"' {
                    i += 1;
                    break;
                } else {
                    if c[i] == '\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }
            out.push(' ');
            continue;
        }
        if ch == '\'' {
            if i + 1 < n && c[i + 1] == '\\' {
                let mut j = i + 2;
                while j < n && c[j] != '\'' && c[j] != '\n' {
                    j += 1;
                }
                if j < n && c[j] == '\'' {
                    out.push(' ');
                    i = j + 1;
                    continue;
                }
            } else if i + 2 < n && c[i + 2] == '\'' && c[i + 1] != '\n' && (i == 0 || !is_ident_cont(c[i - 1])) {
                out.push(' ');
                i += 3;
                continue;
            }
        }
        out.push(ch);
        i += 1;
    }
    out
}

fn strip_cpp_comments_and_strings(src: &str) -> String {
    let c: Vec<char> = src.chars().collect();
    let n = c.len();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    while i < n {
        let ch = c[i];
        if ch == '/' && i + 1 < n && c[i + 1] == '/' {
            i += 2;
            while i < n && c[i] != '\n' {
                i += 1;
            }
            continue;
        }
        if ch == '/' && i + 1 < n && c[i + 1] == '*' {
            i += 2;
            while i < n {
                if i + 1 < n && c[i] == '*' && c[i + 1] == '/' {
                    i += 2;
                    break;
                }
                if c[i] == '\n' {
                    out.push('\n');
                }
                i += 1;
            }
            out.push(' ');
            continue;
        }
        if ch == 'R' && i + 1 < n && c[i + 1] == '"' && (i == 0 || !is_ident_cont(c[i - 1])) {
            let mut j = i + 2;
            let mut delim = Vec::new();
            while j < n && c[j] != '(' && c[j] != '\n' && delim.len() <= 16 {
                delim.push(c[j]);
                j += 1;
            }
            if j < n && c[j] == '(' {
                let mut closing = vec![')'];
                closing.extend_from_slice(&delim);
                closing.push('"');
                j += 1;
                while j < n {
                    if starts_with_chars(&c, j, &closing) {
                        j += closing.len();
                        break;
                    }
                    if c[j] == '\n' {
                        out.push('\n');
                    }
                    j += 1;
                }
                out.push(' ');
                i = j;
                continue;
            }
        }
        if ch == '"' {
            i += 1;
            while i < n {
                if c[i] == '\\' && i + 1 < n {
                    i += 2;
                } else if c[i] == '"' {
                    i += 1;
                    break;
                } else {
                    if c[i] == '\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }
            out.push(' ');
            continue;
        }
        if ch == '\'' {
            if i > 0 && c[i - 1].is_ascii_digit() {
                out.push(ch);
                i += 1;
                continue;
            }
            i += 1;
            while i < n {
                if c[i] == '\\' && i + 1 < n {
                    i += 2;
                } else if c[i] == '\'' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            out.push(' ');
            continue;
        }
        out.push(ch);
        i += 1;
    }
    out
}

fn strip_swift_comments_and_strings(src: &str) -> String {
    let c: Vec<char> = src.chars().collect();
    let n = c.len();
    let mut out = String::with_capacity(src.len());

    fn scan_string(c: &[char], mut pos: usize, hashes: usize, multiline: bool, out: &mut String) -> usize {
        let n = c.len();
        let mut end_delim: Vec<char> = if multiline {
            vec!['"', '"', '"']
        } else {
            vec!['"']
        };
        for _ in 0..hashes {
            end_delim.push('#');
        }
        let mut interp: Vec<char> = vec!['\\'];
        for _ in 0..hashes {
            interp.push('#');
        }
        interp.push('(');

        while pos < n {
            if starts_with_chars(c, pos, &end_delim) {
                return pos + end_delim.len();
            }
            if starts_with_chars(c, pos, &interp) {
                pos += interp.len();
                out.push_str(" ( ");
                let mut pdepth = 1usize;
                while pos < n && pdepth > 0 {
                    let ch = c[pos];
                    if ch == '(' {
                        pdepth += 1;
                        out.push(ch);
                        pos += 1;
                    } else if ch == ')' {
                        pdepth -= 1;
                        out.push(ch);
                        pos += 1;
                    } else if ch == '"' {
                        pos = scan_string(c, pos + 1, 0, false, out);
                        out.push(' ');
                    } else {
                        out.push(ch);
                        pos += 1;
                    }
                }
                out.push(' ');
                continue;
            }
            if hashes == 0 && c[pos] == '\\' && pos + 1 < n {
                pos += 2;
                continue;
            }
            if c[pos] == '\n' {
                out.push('\n');
            }
            pos += 1;
        }
        pos
    }

    let mut i = 0;
    while i < n {
        let ch = c[i];
        if ch == '/' && i + 1 < n && c[i + 1] == '/' {
            i += 2;
            while i < n && c[i] != '\n' {
                i += 1;
            }
            continue;
        }
        if ch == '/' && i + 1 < n && c[i + 1] == '*' {
            let mut depth = 1usize;
            i += 2;
            while i < n && depth > 0 {
                if i + 1 < n && c[i] == '/' && c[i + 1] == '*' {
                    depth += 1;
                    i += 2;
                } else if i + 1 < n && c[i] == '*' && c[i + 1] == '/' {
                    depth -= 1;
                    i += 2;
                } else {
                    if c[i] == '\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }
            out.push(' ');
            continue;
        }
        if ch == '#' {
            let mut j = i;
            while j < n && c[j] == '#' {
                j += 1;
            }
            let hashes = j - i;
            if j < n && c[j] == '"' {
                if starts_with_chars(&c, j, &['"', '"', '"']) {
                    i = scan_string(&c, j + 3, hashes, true, &mut out);
                } else {
                    i = scan_string(&c, j + 1, hashes, false, &mut out);
                }
                out.push(' ');
                continue;
            }
        }
        if ch == '"' {
            if starts_with_chars(&c, i, &['"', '"', '"']) {
                i = scan_string(&c, i + 3, 0, true, &mut out);
            } else {
                i = scan_string(&c, i + 1, 0, false, &mut out);
            }
            out.push(' ');
            continue;
        }
        out.push(ch);
        i += 1;
    }
    out
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum PyTok {
    Ident(String),
    Sym(char),
    Newline,
}

fn lex_python_code(src: &str) -> Vec<PyTok> {
    let c: Vec<char> = src.chars().collect();
    let n = c.len();
    let mut out = Vec::new();
    let mut i = 0;

    fn is_str_prefix(ch: char) -> bool {
        matches!(ch, 'r' | 'R' | 'b' | 'B' | 'f' | 'F' | 'u' | 'U')
    }

    while i < n {
        let ch = c[i];
        if ch == '#' {
            while i < n && c[i] != '\n' {
                i += 1;
            }
            continue;
        }
        if ch == '\n' {
            out.push(PyTok::Newline);
            i += 1;
            continue;
        }
        if ch.is_whitespace() {
            i += 1;
            continue;
        }
        // Check string literal (optional 1-2 char prefix like r, f, b, rf, br)
        let mut str_pos = None;
        let mut is_raw = false;
        if ch == '"' || ch == '\'' {
            str_pos = Some(i);
        } else if is_str_prefix(ch) && (i == 0 || !is_ident_cont(c[i - 1])) {
            if i + 1 < n && (c[i + 1] == '"' || c[i + 1] == '\'') {
                is_raw = ch == 'r' || ch == 'R';
                str_pos = Some(i + 1);
            } else if i + 2 < n && is_str_prefix(c[i + 1]) && (c[i + 2] == '"' || c[i + 2] == '\'') {
                is_raw = matches!(ch, 'r' | 'R') || matches!(c[i + 1], 'r' | 'R');
                str_pos = Some(i + 2);
            }
        }
        if let Some(sp) = str_pos {
            let q = c[sp];
            let triple = sp + 2 < n && c[sp + 1] == q && c[sp + 2] == q;
            let mut j = if triple { sp + 3 } else { sp + 1 };
            while j < n {
                if !is_raw && c[j] == '\\' && j + 1 < n {
                    j += 2;
                    continue;
                }
                if is_raw && c[j] == '\\' && j + 1 < n && c[j + 1] == q {
                    j += 2;
                    continue;
                }
                if triple {
                    if j + 2 < n && c[j] == q && c[j + 1] == q && c[j + 2] == q {
                        j += 3;
                        break;
                    }
                    j += 1;
                } else {
                    if c[j] == q {
                        j += 1;
                        break;
                    }
                    if c[j] == '\n' {
                        break;
                    }
                    j += 1;
                }
            }
            i = j;
            continue;
        }
        if is_ident_start(ch) {
            let mut j = i + 1;
            while j < n && is_ident_cont(c[j]) {
                j += 1;
            }
            out.push(PyTok::Ident(c[i..j].iter().collect()));
            i = j;
            continue;
        }
        if matches!(ch, '(' | ')' | '.' | ',' | '=' | ';' | ':') {
            out.push(PyTok::Sym(ch));
        }
        i += 1;
    }
    out
}

// ---------------------------------------------------------------------------
// Per-Language Audit Scanners
// ---------------------------------------------------------------------------

struct RustPolicy {
    min_crates: usize,
    min_files: usize,
    forbidden_tokens: BTreeSet<String>,
    forbidden_substrings: Vec<String>,
    forbidden_attributes: Vec<String>,
}

struct LeanPolicy {
    min_projects: usize,
    min_files: usize,
    forbidden_tokens: BTreeSet<String>,
    forbidden_attributes: BTreeSet<String>,
}

struct PythonPolicy {
    min_maintained_files: usize,
    forbidden_imports: BTreeSet<String>,
    forbidden_calls: BTreeSet<String>,
    forbidden_attr_calls: BTreeSet<String>,
    forbid_shell_true: bool,
    legacy_prefix: String,
    legacy_rule_ref: String,
    legacy_max_files: usize,
    legacy_max_hits: usize,
}

struct CppPolicy {
    min_files: usize,
    extensions: Vec<String>,
    forbidden_tokens: BTreeSet<String>,
}

struct SwiftPolicy {
    min_files: usize,
    min_pure_files: usize,
    pure_forbidden_tokens: BTreeSet<String>,
    pure_forbidden_prefixes: Vec<String>,
    ffi_allowed_tokens: BTreeSet<String>,
    ffi_allowlist: BTreeMap<String, usize>,
}

struct JavaPolicy {
    min_files: usize,
    extensions: Vec<String>,
    forbidden_tokens: BTreeSet<String>,
    forbidden_substrings: Vec<String>,
}

struct Policy {
    schema_version: String,
    policy_id: String,
    seed_hex: String,
    seed: u64,
    rust_label: String,
    lean_label: String,
    python_label: String,
    cpp_label: String,
    swift_label: String,
    java_label: String,
    rust: RustPolicy,
    lean: LeanPolicy,
    python: PythonPolicy,
    cpp: CppPolicy,
    swift: SwiftPolicy,
    java: JavaPolicy,
    ci_workflow: String,
    ci_cmake: String,
    ci_workflow_snippets: Vec<String>,
    ci_cmake_snippets: Vec<String>,
}

fn load_policy(root: &Path) -> Result<(Policy, String), String> {
    let p = root.join("data").join("safety").join("unsafe_policy.json");
    let raw = fs::read_to_string(&p).map_err(|e| format!("read unsafe_policy.json: {e}"))?;
    let sha = sha256_hex(raw.as_bytes());
    let j = parse_json(&raw)?;
    let langs = j.get("languages")?;
    let jr = langs.get("rust")?;
    let jl = langs.get("lean4")?;
    let jp = langs.get("python")?;
    let jc = langs.get("cpp20")?;
    let js = langs.get("swift6")?;
    let jj = langs.get("java21")?;
    let jleg = jp.get("legacy_baseline")?;
    let jci = j.get("ci_enforcement")?;

    let seed_hex = j.get("seed_hex")?.as_str()?.to_string();
    let seed = u64::from_str_radix(seed_hex.trim_start_matches("0x"), 16)
        .map_err(|_| format!("invalid seed_hex '{seed_hex}'"))?;

    let mut ffi_allow = BTreeMap::new();
    for (k, v) in js.get("ffi_interop_allowlist")?.as_obj()? {
        ffi_allow.insert(k.clone(), v.as_i64()? as usize);
    }

    Ok((
        Policy {
            schema_version: j.get("schema_version")?.as_str()?.to_string(),
            policy_id: j.get("policy_id")?.as_str()?.to_string(),
            seed_hex,
            seed,
            rust_label: jr.get("label")?.as_str()?.to_string(),
            lean_label: jl.get("label")?.as_str()?.to_string(),
            python_label: jp.get("label")?.as_str()?.to_string(),
            cpp_label: jc.get("label")?.as_str()?.to_string(),
            swift_label: js.get("label")?.as_str()?.to_string(),
            java_label: jj.get("label")?.as_str()?.to_string(),
            rust: RustPolicy {
                min_crates: jr.get("min_crates")?.as_i64()? as usize,
                min_files: jr.get("min_files")?.as_i64()? as usize,
                forbidden_tokens: jr.get("forbidden_tokens")?.as_str_vec()?.into_iter().collect(),
                forbidden_substrings: jr.get("forbidden_substrings_in_code")?.as_str_vec()?,
                forbidden_attributes: jr.get("forbidden_attributes")?.as_str_vec()?,
            },
            lean: LeanPolicy {
                min_projects: jl.get("min_projects")?.as_i64()? as usize,
                min_files: jl.get("min_files")?.as_i64()? as usize,
                forbidden_tokens: jl.get("forbidden_tokens")?.as_str_vec()?.into_iter().collect(),
                forbidden_attributes: jl.get("forbidden_attributes")?.as_str_vec()?.into_iter().collect(),
            },
            python: PythonPolicy {
                min_maintained_files: jp.get("min_maintained_files")?.as_i64()? as usize,
                forbidden_imports: jp.get("forbidden_imports")?.as_str_vec()?.into_iter().collect(),
                forbidden_calls: jp.get("forbidden_calls")?.as_str_vec()?.into_iter().collect(),
                forbidden_attr_calls: jp.get("forbidden_attr_calls")?.as_str_vec()?.into_iter().collect(),
                forbid_shell_true: jp.get("forbid_subprocess_shell_true")?.as_bool()?,
                legacy_prefix: jleg.get("prefix")?.as_str()?.to_string(),
                legacy_rule_ref: jleg.get("rule_ref")?.as_str()?.to_string(),
                legacy_max_files: jleg.get("max_files")?.as_i64()? as usize,
                legacy_max_hits: jleg.get("max_legacy_hits")?.as_i64()? as usize,
            },
            cpp: CppPolicy {
                min_files: jc.get("min_files")?.as_i64()? as usize,
                extensions: jc.get("extensions")?.as_str_vec()?,
                forbidden_tokens: jc.get("forbidden_tokens")?.as_str_vec()?.into_iter().collect(),
            },
            swift: SwiftPolicy {
                min_files: js.get("min_files")?.as_i64()? as usize,
                min_pure_files: js.get("min_pure_files")?.as_i64()? as usize,
                pure_forbidden_tokens: js.get("pure_forbidden_tokens")?.as_str_vec()?.into_iter().collect(),
                pure_forbidden_prefixes: js.get("pure_forbidden_prefixes")?.as_str_vec()?,
                ffi_allowed_tokens: js.get("ffi_allowed_tokens")?.as_str_vec()?.into_iter().collect(),
                ffi_allowlist: ffi_allow,
            },
            java: JavaPolicy {
                min_files: jj.get("min_files")?.as_i64()? as usize,
                extensions: jj.get("extensions")?.as_str_vec()?,
                forbidden_tokens: jj.get("forbidden_tokens")?.as_str_vec()?.into_iter().collect(),
                forbidden_substrings: jj.get("forbidden_substrings_in_code")?.as_str_vec()?,
            },
            ci_workflow: jci.get("workflow_file")?.as_str()?.to_string(),
            ci_cmake: jci.get("cmake_file")?.as_str()?.to_string(),
            ci_workflow_snippets: jci.get("required_workflow_snippets")?.as_str_vec()?,
            ci_cmake_snippets: jci.get("required_cmake_snippets")?.as_str_vec()?,
        },
        sha,
    ))
}

fn scan_rust_source(src: &str, pol: &RustPolicy) -> Vec<String> {
    let code = strip_rust_comments_and_strings(src);
    let mut viols = Vec::new();
    for tok in extract_idents(&code) {
        if pol.forbidden_tokens.contains(&tok) {
            viols.push(format!("token:{tok}"));
        }
    }
    let compact: String = code.chars().filter(|c| !c.is_whitespace()).collect();
    for sub in &pol.forbidden_substrings {
        let needle: String = sub.chars().filter(|c| !c.is_whitespace()).collect();
        if compact.contains(&needle) {
            viols.push(format!("path:{sub}"));
        }
    }
    for attr in &pol.forbidden_attributes {
        let pat1 = format!("#[{attr}");
        let pat2 = format!("#![{attr}");
        let has_attr = [pat1, pat2].iter().any(|p| {
            compact.match_indices(p).any(|(idx, _)| {
                let after = &compact[idx + p.len()..];
                after.chars().next().map_or(true, |ch| !is_ident_cont(ch))
            })
        });
        if has_attr {
            viols.push(format!("attr:{attr}"));
        }
    }
    viols
}

fn audit_cargo_manifest(txt: &str) -> Vec<String> {
    let mut errs = Vec::new();
    let mut section = String::new();
    let mut has_lints_rust = false;
    let mut has_unsafe_forbid = false;
    for raw in txt.lines() {
        let line = raw.split('#').next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            section = line[1..line.len() - 1].trim().to_string();
            if section == "lints.rust" {
                has_lints_rust = true;
            }
            continue;
        }
        if matches!(section.as_str(), "dependencies" | "dev-dependencies" | "build-dependencies") {
            errs.push(format!("external_dep:{line}"));
        }
        if section == "lints.rust" {
            let compact: String = line.chars().filter(|c| !c.is_whitespace()).collect();
            if compact == "unsafe_code=\"forbid\"" || compact.starts_with("unsafe_code={level=\"forbid\"") {
                has_unsafe_forbid = true;
            }
        }
    }
    if !(has_lints_rust && has_unsafe_forbid) {
        errs.push("missing:[lints.rust] unsafe_code = \"forbid\"".into());
    }
    errs
}

fn scan_lean_source(src: &str, is_challenge: bool, pol: &LeanPolicy) -> Vec<String> {
    let code = strip_lean_comments_and_strings(src);
    let mut viols = Vec::new();
    for tok in extract_idents(&code) {
        if pol.forbidden_tokens.contains(&tok) || (!is_challenge && tok == "sorry") {
            viols.push(format!("token:{tok}"));
        }
    }
    let bytes = code.as_bytes();
    let mut i = 0;
    while i + 1 < bytes.len() {
        if bytes[i] == b'@' && bytes[i + 1] == b'[' {
            if let Some(rel_end) = code[i + 2..].find(']') {
                let body = &code[i + 2..i + 2 + rel_end];
                let idents: BTreeSet<String> = extract_idents(body).into_iter().collect();
                for attr in &pol.forbidden_attributes {
                    if idents.contains(attr) {
                        viols.push(format!("attr:@[{attr}]"));
                    }
                }
                i += 2 + rel_end + 1;
                continue;
            }
        }
        i += 1;
    }
    viols
}

fn scan_python_source(src: &str, pol: &PythonPolicy) -> Vec<String> {
    let toks = lex_python_code(src);
    let n = toks.len();
    let mut viols = Vec::new();
    let mut i = 0;
    while i < n {
        match &toks[i] {
            PyTok::Ident(w) if w == "import" => {
                // `import a, b.c as d` until newline/semicolon
                let mut j = i + 1;
                let mut expect_mod = true;
                while j < n {
                    match &toks[j] {
                        PyTok::Newline | PyTok::Sym(';') => break,
                        PyTok::Sym(',') => {
                            expect_mod = true;
                        }
                        PyTok::Ident(id) if id == "as" => {
                            expect_mod = false;
                            j += 1; // skip alias
                        }
                        PyTok::Ident(id) if expect_mod => {
                            if pol.forbidden_imports.contains(id) {
                                viols.push(format!("import:{id}"));
                            }
                            expect_mod = false;
                        }
                        _ => {}
                    }
                    j += 1;
                }
                i = j;
                continue;
            }
            PyTok::Ident(w) if w == "from" => {
                // `from mod.sub import ...` (only when followed later on line by `import`)
                if i + 1 < n {
                    if let PyTok::Ident(top) = &toks[i + 1] {
                        let mut j = i + 2;
                        let mut saw_import = false;
                        while j < n {
                            match &toks[j] {
                                PyTok::Newline | PyTok::Sym(';') => break,
                                PyTok::Ident(id) if id == "import" => {
                                    saw_import = true;
                                    break;
                                }
                                _ => {}
                            }
                            j += 1;
                        }
                        if saw_import && pol.forbidden_imports.contains(top) {
                            viols.push(format!("from:{top}"));
                        }
                    }
                }
            }
            PyTok::Ident(w) => {
                // Bare call `eval(...)` (not `.eval(...)` and not `def eval(...)`)
                let prev_is_dot_or_def = i > 0
                    && (matches!(&toks[i - 1], PyTok::Sym('.'))
                        || matches!(&toks[i - 1], PyTok::Ident(p) if p == "def" || p == "class"));
                let next_is_lparen = i + 1 < n && toks[i + 1] == PyTok::Sym('(');
                if !prev_is_dot_or_def && next_is_lparen && pol.forbidden_calls.contains(w) {
                    viols.push(format!("call:{w}"));
                }
                // Dotted call `obj.attr(...)`
                if i + 3 < n && toks[i + 1] == PyTok::Sym('.') && toks[i + 3] == PyTok::Sym('(') {
                    if let PyTok::Ident(attr) = &toks[i + 2] {
                        let dotted = format!("{w}.{attr}");
                        if pol.forbidden_attr_calls.contains(&dotted) {
                            viols.push(format!("attr:{dotted}"));
                        }
                    }
                }
                // Keyword argument `shell=True`
                if pol.forbid_shell_true
                    && w == "shell"
                    && i + 2 < n
                    && toks[i + 1] == PyTok::Sym('=')
                    && matches!(&toks[i + 2], PyTok::Ident(v) if v == "True")
                {
                    let prev_is_dot = i > 0 && toks[i - 1] == PyTok::Sym('.');
                    if !prev_is_dot {
                        viols.push("shell=True".into());
                    }
                }
            }
            _ => {}
        }
        i += 1;
    }
    viols
}

fn scan_cpp_source(src: &str, pol: &CppPolicy) -> Vec<String> {
    let code = strip_cpp_comments_and_strings(src);
    let mut viols = Vec::new();
    for tok in extract_idents(&code) {
        if pol.forbidden_tokens.contains(&tok) {
            viols.push(format!("token:{tok}"));
        }
    }
    viols
}

fn scan_swift_source(src: &str, rel_path: &str, pol: &SwiftPolicy) -> (Vec<String>, usize) {
    let code = strip_swift_comments_and_strings(src);
    let ffi_limit = pol.ffi_allowlist.get(rel_path).copied();
    let mut viols = Vec::new();
    let mut allowed_ffi_count = 0usize;

    for tok in extract_idents(&code) {
        if pol.pure_forbidden_tokens.contains(&tok) {
            viols.push(format!("token:{tok}"));
        } else if pol.pure_forbidden_prefixes.iter().any(|p| tok.starts_with(p)) {
            if ffi_limit.is_some() && pol.ffi_allowed_tokens.contains(&tok) {
                allowed_ffi_count += 1;
            } else {
                viols.push(format!("prefix:{tok}"));
            }
        }
    }

    let chars: Vec<char> = code.chars().collect();
    let n = chars.len();
    for (op_name, op_chars) in [("try!", &['t', 'r', 'y', '!'][..]), ("as!", &['a', 's', '!'][..])] {
        let mut i = 0;
        while i + op_chars.len() <= n {
            if starts_with_chars(&chars, i, op_chars) && (i == 0 || !is_ident_cont(chars[i - 1])) {
                viols.push(format!("op:{op_name}"));
                break;
            }
            i += 1;
        }
    }

    let compact: String = code.chars().filter(|c| !c.is_whitespace()).collect();
    if compact.contains("nonisolated(unsafe)") {
        viols.push("attr:nonisolated(unsafe)".into());
    }
    // `@unchecked Sendable` (must have whitespace between @unchecked and Sendable)
    let mut saw_unchecked = false;
    let mut idx = 0;
    while idx < chars.len() {
        if chars[idx] == '@' {
            let mut j = idx + 1;
            while j < chars.len() && is_ident_cont(chars[j]) {
                j += 1;
            }
            let word: String = chars[idx + 1..j].iter().collect();
            if word == "unchecked" {
                let mut k = j;
                while k < chars.len() && chars[k].is_whitespace() {
                    k += 1;
                }
                if k > j {
                    let mut m = k;
                    while m < chars.len() && is_ident_cont(chars[m]) {
                        m += 1;
                    }
                    let next_w: String = chars[k..m].iter().collect();
                    if next_w == "Sendable" {
                        saw_unchecked = true;
                        break;
                    }
                }
            }
            idx = j;
        } else {
            idx += 1;
        }
    }
    if saw_unchecked {
        viols.push("attr:@unchecked Sendable".into());
    }

    if let Some(lim) = ffi_limit {
        if allowed_ffi_count > lim {
            viols.push(format!("ffi_ceiling:{allowed_ffi_count}>{lim}"));
        }
    }
    (viols, allowed_ffi_count)
}

fn scan_java_source(src: &str, pol: &JavaPolicy) -> Vec<String> {
    let code = strip_cpp_comments_and_strings(src);
    let mut viols = Vec::new();
    for tok in extract_idents(&code) {
        if pol.forbidden_tokens.contains(&tok) {
            viols.push(format!("token:{tok}"));
        }
    }
    let compact: String = code.chars().filter(|c| !c.is_whitespace()).collect();
    for sub in &pol.forbidden_substrings {
        let needle: String = sub.chars().filter(|c| !c.is_whitespace()).collect();
        if compact.contains(&needle) {
            viols.push(format!("path:{sub}"));
        }
    }
    viols
}

// ---------------------------------------------------------------------------
// Aggregate Stats, Ledger Emitter & Full CI-16 Audit Runner
// ---------------------------------------------------------------------------

struct AuditStats {
    r_crates: usize,
    r_files: usize,
    r_roots: usize,
    r_viols: usize,
    l_projects: usize,
    l_files: usize,
    l_challenges: usize,
    l_viols: usize,
    p_maintained: usize,
    p_legacy_files: usize,
    p_legacy_hits: usize,
    p_viols: usize,
    c_files: usize,
    c_viols: usize,
    s_pure: usize,
    s_ffi: usize,
    s_ffi_calls: usize,
    s_ffi_ceiling: usize,
    s_viols: usize,
    j_files: usize,
    j_viols: usize,
}

fn render_safety_ledger_md(pol: &Policy, st: &AuditStats, policy_sha: &str) -> String {
    let mut lines: Vec<String> = vec![
        "# Morpheus Six-Language Forbid-Unsafe-Code Ledger (`CI-16`)".into(),
        "".into(),
        "> **Auto-generated from [`data/safety/unsafe_policy.json`](data/safety/unsafe_policy.json)** by [`tests/unsafe_audit.py`](tests/unsafe_audit.py) and zero-crate Pure Rust [`tests/safety_rust/`](tests/safety_rust/). Do not hand-edit — regenerate via `--write-md` and verify byte-exact parity in `CI-16`.".into(),
        "".into(),
        format!("- **Policy ID:** `{}` (`schema_version {}`)", pol.policy_id, pol.schema_version),
        format!("- **Policy SHA-256:** `{policy_sha}`"),
        format!("- **Keyed SplitMix64 Seam Seed:** `{}`", pol.seed_hex),
        "".into(),
        "## 1. Six-Language Safety Enforcement Matrix".into(),
        "".into(),
        "| Gate | Language | Scope Audited | Compiler / Runtime Hard Lock | Static & Semantic Violations | Status |".into(),
        "| :--- | :--- | :--- | :--- | :---: | :---: |".into(),
        format!(
            "| `S1_RUST` | {} | `{}` zero-crate crates, `{}` `.rs` files (`{}` crate roots) | `[lints.rust] unsafe_code = \"forbid\"` + `#![forbid(unsafe_code)]` + `RUSTFLAGS=\"-F unsafe_code -D warnings\"` | `{}` | **PASS** |",
            pol.rust_label, st.r_crates, st.r_files, st.r_roots, st.r_viols
        ),
        format!(
            "| `S2_LEAN` | {} | `{}` projects, `{}` `.lean` files (`{}` Palomar Challenge) | `lake build` zero `sorryAx`/`Lean.ofReduceBool` + live `Lean.collectAxioms` + `Lean.Meta` anti-vacuity + 3-kernel Palomar Comparator | `{}` | **PASS** |",
            pol.lean_label, st.l_projects, st.l_files, st.l_challenges, st.l_viols
        ),
        format!(
            "| `S3_PYTHON` | {} | `{}` maintained `.py` files (+ `{}` immutable `code/` baseline) | Stdlib-only AST + lexer ban on `eval`/`exec`/`compile`/`__import__`/`ctypes`/`pickle`/`shell=True` | `{}` | **PASS** |",
            pol.python_label, st.p_maintained, st.p_legacy_files, st.p_viols
        ),
        format!(
            "| `S4_CPP` | {} | `{}` `.cpp`/`.hpp` files (`10` freestanding FENV + `ErgenticsCXX`) | `g++` & `clang++` `-Wall -Wextra -Werror -Wcast-qual -Wformat=2 -fno-strict-aliasing` + live `g++` UBSan (`-fsanitize=undefined -fno-sanitize-recover=all`) + `nm -u` zero-heap | `{}` | **PASS** |",
            pol.cpp_label, st.c_files, st.c_viols
        ),
        format!(
            "| `S5_SWIFT` | {} | `{}` Pure Swift files + `{}` isolated Lane-3 C++ ABI files | `swiftc -strict-memory-safety -Werror StrictMemorySafety` (`SE-0458`) + non-expanding FFI ceiling | `{}` | **PASS** |",
            pol.swift_label, st.s_pure, st.s_ffi, st.s_viols
        ),
        format!(
            "| `S6_JAVA` | {} | `{}` Pure Java 21 `.java` file(s) (`tests/correspondence_java/` Apache Maven POM) | `javac --release 21 -Xlint:all -Werror` + zero `sun.misc.Unsafe`/`java.lang.foreign`/`native`/`loadLibrary`/`setAccessible` | `{}` | **PASS** |",
            pol.java_label, st.j_files, st.j_viols
        ),
        "".into(),
        "## 2. Explicit Non-Expanding Legacy & FFI Boundary Locks".into(),
        "".into(),
        "Every exception to zero-unsafe is explicitly bounded, non-expanding, and machine-checked in `CI-16`:".into(),
        "".into(),
        format!(
            "1. **Legacy Upstream Python Baseline (`{}`):** `{}/{}` files, `{}/{}` legacy `exec`/`__import__` hits ({}). Zero new files or unsafe calls may enter.",
            pol.python.legacy_prefix, st.p_legacy_files, pol.python.legacy_max_files, st.p_legacy_hits, pol.python.legacy_max_hits, pol.python.legacy_rule_ref
        ),
        format!(
            "2. **Isolated Lane-3 Swift↔C++20 ABI Boundary (`{}` files, `{}/{}` scoped `withUnsafe[Mutable]BufferPointer` calls):** `unsafeBitCast`, `Unmanaged`, `OpaquePointer`, raw pointers, `try!`, `as!`, `nonisolated(unsafe)`, and `@unchecked Sendable` remain strictly forbidden everywhere.",
            st.s_ffi, st.s_ffi_calls, st.s_ffi_ceiling
        ),
        "".into(),
        "| Isolated Swift↔C++20 ABI File | Scoped Buffer Call Ceiling | Forbidden Tokens (`unsafeBitCast`, `Unmanaged`, `try!`, `as!`, raw pointers) |".into(),
        "| :--- | :---: | :---: |".into(),
    ];
    for (path, ceiling) in &pol.swift.ffi_allowlist {
        lines.push(format!("| `{path}` | `<= {ceiling}` | `0` (strictly forbidden) |"));
    }
    lines.extend([
        "".into(),
        "## 3. Adversarial Negative Controls (`7/7` Verified Live)".into(),
        "".into(),
        "- `T1_RUST`: Injects `#[allow(unsafe_code)]`, `unsafe { std::mem::transmute(...) }`, external crate dependency, and missing `[lints.rust]` (plus clean string-literal negative control).".into(),
        "- `T2_LEAN`: Injects `@[implemented_by]`, `unsafe def`, `partial def`, and `axiom` (plus clean `IO.println` string-literal negative control).".into(),
        "- `T3_PYTHON`: Injects `import ctypes`, `import pickle`, `eval(...)`, `os.system(...)`, and `shell=True` (plus clean `re.compile(...)` negative control).".into(),
        "- `T4_CPP`: Injects `reinterpret_cast`, `std::sprintf`, `malloc`, and `goto` (plus clean C++ string-literal negative control).".into(),
        "- `T5_SWIFT_PURE`: Injects `nonisolated(unsafe)`, `withUnsafeMutableBufferPointer`, `unsafeBitCast`, `fputs(..., stderr)`, `try!`, and `as!` in Pure Swift.".into(),
        "- `T6_SWIFT_FFI_CEILING`: Injects `unsafeBitCast` and a `16`-call `withUnsafeBufferPointer` overflow (`> 15` ceiling) inside Lane-3 `TripleCheck.swift`.".into(),
        "- `T7_JAVA`: Injects `sun.misc.Unsafe`, `native` JNI declaration, and `System.loadLibrary(...)` (plus clean Java string-literal negative control).".into(),
        "".into(),
    ]);
    lines.join("\n")
}

pub struct AuditReport {
    pub ok: bool,
    pub gates: Vec<(String, bool, String)>,
    pub summary: String,
    pub xor_digest: u64,
    pub fnv_digest: u64,
    pub order_invariant: bool,
}

fn run_core_scan(root: &Path, pol: &Policy) -> Result<(Vec<(String, bool, String)>, Vec<String>, AuditStats), String> {
    let all_files = walk_repo_files(root)?;
    let mut records: Vec<String> = Vec::new();

    // S1_RUST
    let cargos: Vec<&String> = all_files.iter().filter(|f| f.ends_with("Cargo.toml")).collect();
    let rs_files: Vec<&String> = all_files.iter().filter(|f| f.ends_with(".rs")).collect();
    let mut crate_roots: BTreeSet<String> = BTreeSet::new();
    let mut r_errs: Vec<String> = Vec::new();

    for cf in &cargos {
        let txt = fs::read_to_string(root.join(cf)).map_err(|e| format!("read {cf}: {e}"))?;
        let cerrs = audit_cargo_manifest(&txt);
        records.push(format!("S1_RUST|{cf}|manifest|{}|0", cerrs.len()));
        for e in cerrs {
            r_errs.push(format!("{cf}: {e}"));
        }
        let cdir = Path::new(cf).parent().unwrap_or(Path::new(""));
        for sub in ["src/lib.rs", "src/main.rs"] {
            let cand_p = cdir.join(sub);
            if root.join(&cand_p).is_file() {
                crate_roots.insert(cand_p.to_string_lossy().replace('\\', "/"));
            }
        }
        let tdir = root.join(cdir).join("tests");
        if tdir.is_dir() {
            let mut entries: Vec<PathBuf> = fs::read_dir(&tdir)
                .map_err(|e| format!("read_dir {}: {e}", tdir.display()))?
                .filter_map(|e| e.ok().map(|x| x.path()))
                .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("rs"))
                .collect();
            entries.sort();
            for tp in entries {
                if let Ok(rel) = tp.strip_prefix(root) {
                    crate_roots.insert(rel.to_string_lossy().replace('\\', "/"));
                }
            }
        }
    }
    for rf in &rs_files {
        let src = fs::read_to_string(root.join(rf)).map_err(|e| format!("read {rf}: {e}"))?;
        let mut viols = scan_rust_source(&src, &pol.rust);
        let is_root = crate_roots.contains(rf.as_str());
        if is_root && !strip_rust_comments_and_strings(&src).contains("#![forbid(unsafe_code)]") {
            viols.push("missing:#![forbid(unsafe_code)]".into());
        }
        let zone = if is_root { "crate_root" } else { "module" };
        records.push(format!("S1_RUST|{rf}|{zone}|{}|0", viols.len()));
        for v in viols {
            r_errs.push(format!("{rf}: {v}"));
        }
    }
    if cargos.len() < pol.rust.min_crates {
        r_errs.push(format!("Expected >= {} Rust crates, found {}", pol.rust.min_crates, cargos.len()));
    }
    if rs_files.len() < pol.rust.min_files {
        r_errs.push(format!("Expected >= {} Rust files, found {}", pol.rust.min_files, rs_files.len()));
    }
    let ok_r = r_errs.is_empty();
    let msg_r = if ok_r {
        format!(
            "{} zero-crate Rust crates ({} .rs files, {} crate roots with #![forbid(unsafe_code)], 0 unsafe)",
            cargos.len(),
            rs_files.len(),
            crate_roots.len()
        )
    } else {
        r_errs.iter().take(5).cloned().collect::<Vec<_>>().join("; ")
    };

    // S2_LEAN
    let lakefiles: Vec<&String> = all_files.iter().filter(|f| f.ends_with("lakefile.toml")).collect();
    let lean_files: Vec<&String> = all_files.iter().filter(|f| f.ends_with(".lean")).collect();
    let mut challenge_files: BTreeSet<String> = BTreeSet::new();
    for lf in &lakefiles {
        let pdir = Path::new(lf).parent().unwrap_or(Path::new(""));
        let cmp_p = root.join(pdir).join("comparator.json");
        if cmp_p.is_file() {
            let ctxt = fs::read_to_string(&cmp_p).map_err(|e| format!("read comparator.json: {e}"))?;
            let cj = parse_json(&ctxt)?;
            if let Ok(cm) = cj.get("challenge_module").and_then(|v| v.as_str()) {
                if !cm.is_empty() {
                    let rel = pdir
                        .join(format!("{}.lean", cm.replace('.', "/")))
                        .to_string_lossy()
                        .replace('\\', "/");
                    challenge_files.insert(rel);
                }
            }
        }
    }
    let mut l_errs: Vec<String> = Vec::new();
    for lf in &lean_files {
        let src = fs::read_to_string(root.join(lf)).map_err(|e| format!("read {lf}: {e}"))?;
        let is_ch = challenge_files.contains(lf.as_str());
        let viols = scan_lean_source(&src, is_ch, &pol.lean);
        let zone = if is_ch { "palomar_challenge" } else { "proof_module" };
        records.push(format!("S2_LEAN|{lf}|{zone}|{}|0", viols.len()));
        for v in viols {
            l_errs.push(format!("{lf}: {v}"));
        }
    }
    if lakefiles.len() < pol.lean.min_projects {
        l_errs.push(format!("Expected >= {} Lean projects, found {}", pol.lean.min_projects, lakefiles.len()));
    }
    if lean_files.len() < pol.lean.min_files {
        l_errs.push(format!("Expected >= {} Lean files, found {}", pol.lean.min_files, lean_files.len()));
    }
    let ok_l = l_errs.is_empty();
    let msg_l = if ok_l {
        format!(
            "{} Lean 4.36.0 projects ({} .lean files, {} Palomar Challenge surfaces, 0 unsafe/partial/extern/axiom)",
            lakefiles.len(),
            lean_files.len(),
            challenge_files.len()
        )
    } else {
        l_errs.iter().take(5).cloned().collect::<Vec<_>>().join("; ")
    };

    // S3_PYTHON
    let py_files: Vec<&String> = all_files.iter().filter(|f| f.ends_with(".py")).collect();
    let mut p_errs: Vec<String> = Vec::new();
    let mut p_maintained = 0usize;
    let mut p_legacy_files = 0usize;
    let mut p_legacy_hits = 0usize;
    for pf in &py_files {
        let src = fs::read_to_string(root.join(pf)).map_err(|e| format!("read {pf}: {e}"))?;
        let viols = scan_python_source(&src, &pol.python);
        if pf.starts_with(&pol.python.legacy_prefix) {
            p_legacy_files += 1;
            p_legacy_hits += viols.len();
            records.push(format!("S3_PYTHON|{pf}|legacy_baseline|0|{}", viols.len()));
        } else {
            p_maintained += 1;
            records.push(format!("S3_PYTHON|{pf}|maintained|{}|0", viols.len()));
            for v in viols {
                p_errs.push(format!("{pf}: {v}"));
            }
        }
    }
    if p_maintained < pol.python.min_maintained_files {
        p_errs.push(format!(
            "Expected >= {} maintained Python files, found {}",
            pol.python.min_maintained_files, p_maintained
        ));
    }
    if p_legacy_files > pol.python.legacy_max_files {
        p_errs.push(format!(
            "Legacy code/ baseline expanded: {} > {}",
            p_legacy_files, pol.python.legacy_max_files
        ));
    }
    if p_legacy_hits > pol.python.legacy_max_hits {
        p_errs.push(format!(
            "Legacy code/ unsafe hit ceiling exceeded: {} > {}",
            p_legacy_hits, pol.python.legacy_max_hits
        ));
    }
    let ok_p = p_errs.is_empty();
    let msg_p = if ok_p {
        format!(
            "{} maintained Python files (0 unsafe calls/imports/shell=True) + {} frozen legacy code/ files ({}/{} ceiling)",
            p_maintained, p_legacy_files, p_legacy_hits, pol.python.legacy_max_hits
        )
    } else {
        p_errs.iter().take(5).cloned().collect::<Vec<_>>().join("; ")
    };

    // S4_CPP
    let cpp_files: Vec<&String> = all_files
        .iter()
        .filter(|f| pol.cpp.extensions.iter().any(|ext| f.ends_with(ext)))
        .collect();
    let mut c_errs: Vec<String> = Vec::new();
    for cf in &cpp_files {
        let src = fs::read_to_string(root.join(cf)).map_err(|e| format!("read {cf}: {e}"))?;
        let viols = scan_cpp_source(&src, &pol.cpp);
        records.push(format!("S4_CPP|{cf}|hardened_cpp20|{}|0", viols.len()));
        for v in viols {
            c_errs.push(format!("{cf}: {v}"));
        }
    }
    if cpp_files.len() < pol.cpp.min_files {
        c_errs.push(format!("Expected >= {} C++20 files, found {}", pol.cpp.min_files, cpp_files.len()));
    }
    let ok_c = c_errs.is_empty();
    let msg_c = if ok_c {
        format!(
            "{} C++20 .cpp/.hpp files (0 forbidden casts/allocs/sprintf/goto/asm/new/delete)",
            cpp_files.len()
        )
    } else {
        c_errs.iter().take(5).cloned().collect::<Vec<_>>().join("; ")
    };

    // S5_SWIFT
    let sw_files: Vec<&String> = all_files.iter().filter(|f| f.ends_with(".swift")).collect();
    let mut s_errs: Vec<String> = Vec::new();
    let mut s_pure = 0usize;
    let mut s_ffi = 0usize;
    let mut s_ffi_calls = 0usize;
    for sf in &sw_files {
        let src = fs::read_to_string(root.join(sf)).map_err(|e| format!("read {sf}: {e}"))?;
        let (viols, allowed_n) = scan_swift_source(&src, sf, &pol.swift);
        let zone = if pol.swift.ffi_allowlist.contains_key(sf.as_str()) {
            s_ffi += 1;
            s_ffi_calls += allowed_n;
            "ffi_boundary"
        } else {
            s_pure += 1;
            "pure_swift"
        };
        records.push(format!("S5_SWIFT|{sf}|{zone}|{}|{allowed_n}", viols.len()));
        for v in viols {
            s_errs.push(format!("{sf}: {v}"));
        }
    }
    for allow_p in pol.swift.ffi_allowlist.keys() {
        if !root.join(allow_p).is_file() {
            s_errs.push(format!("Stale FFI allowlist entry missing on disk: {allow_p}"));
        }
    }
    if sw_files.len() < pol.swift.min_files {
        s_errs.push(format!("Expected >= {} Swift files, found {}", pol.swift.min_files, sw_files.len()));
    }
    if s_pure < pol.swift.min_pure_files {
        s_errs.push(format!("Expected >= {} Pure Swift files, found {}", pol.swift.min_pure_files, s_pure));
    }
    let s_ffi_ceiling: usize = pol.swift.ffi_allowlist.values().sum();
    let ok_s = s_errs.is_empty();
    let msg_s = if ok_s {
        format!(
            "{} Pure Swift files (0 unsafe, SE-0458 strict-memory-safety) + {} isolated Lane-3 C++ ABI files ({}/{} scoped buffer calls)",
            s_pure, s_ffi, s_ffi_calls, s_ffi_ceiling
        )
    } else {
        s_errs.iter().take(5).cloned().collect::<Vec<_>>().join("; ")
    };

    // S6_JAVA
    let java_files: Vec<&String> = all_files
        .iter()
        .filter(|f| pol.java.extensions.iter().any(|ext| f.ends_with(ext)))
        .collect();
    let mut j_errs: Vec<String> = Vec::new();
    for jf in &java_files {
        let src = fs::read_to_string(root.join(jf)).map_err(|e| format!("read {jf}: {e}"))?;
        let viols = scan_java_source(&src, &pol.java);
        records.push(format!("S6_JAVA|{jf}|pure_java21|{}|0", viols.len()));
        for v in viols {
            j_errs.push(format!("{jf}: {v}"));
        }
    }
    if java_files.len() < pol.java.min_files {
        j_errs.push(format!(
            "Expected >= {} Java 21 files, found {}",
            pol.java.min_files,
            java_files.len()
        ));
    }
    let ok_j = j_errs.is_empty();
    let msg_j = if ok_j {
        format!(
            "{} Pure Java 21 files (0 sun.misc.Unsafe/java.lang.foreign/native/loadLibrary/setAccessible)",
            java_files.len()
        )
    } else {
        j_errs.iter().take(5).cloned().collect::<Vec<_>>().join("; ")
    };

    // S7_CI_FLAGS
    let mut ci_errs: Vec<String> = Vec::new();
    let wf_txt = fs::read_to_string(root.join(&pol.ci_workflow))
        .map_err(|e| format!("read {}: {e}", pol.ci_workflow))?;
    let cm_txt = fs::read_to_string(root.join(&pol.ci_cmake))
        .map_err(|e| format!("read {}: {e}", pol.ci_cmake))?;
    for snip in &pol.ci_workflow_snippets {
        let ok = wf_txt.contains(snip.as_str());
        records.push(format!("S7_CI|{}|{snip}|{}", pol.ci_workflow, if ok { 1 } else { 0 }));
        if !ok {
            ci_errs.push(format!("{} missing safety lock: {snip}", pol.ci_workflow));
        }
    }
    for snip in &pol.ci_cmake_snippets {
        let ok = cm_txt.contains(snip.as_str());
        records.push(format!("S7_CI|{}|{snip}|{}", pol.ci_cmake, if ok { 1 } else { 0 }));
        if !ok {
            ci_errs.push(format!("{} missing safety lock: {snip}", pol.ci_cmake));
        }
    }
    let ok_ci = ci_errs.is_empty();
    let total_ci = pol.ci_workflow_snippets.len() + pol.ci_cmake_snippets.len();
    let msg_ci = if ok_ci {
        format!("{total_ci}/{total_ci} compiler/sanitizer/CI safety locks verified in workflow & CMakeLists.txt")
    } else {
        ci_errs.iter().take(5).cloned().collect::<Vec<_>>().join("; ")
    };

    // TRAPS_7 (identical 7/7 adversarial negative controls)
    let t1_ok = {
        let r_bad_src = "#[allow(unsafe_code)]\npub fn bad(x: u64) -> f64 { unsafe { std::mem::transmute(x) } }\n";
        let r_bad_man = "[package]\nname = \"bad\"\n[dependencies]\nserde = \"1.0\"\n";
        let r_clean = "pub fn ok() -> &'static str { \"unsafe std::ptr::null() allow(unsafe_code)\" }\n";
        scan_rust_source(r_bad_src, &pol.rust).len() >= 3
            && audit_cargo_manifest(r_bad_man).len() >= 2
            && scan_rust_source(r_clean, &pol.rust).is_empty()
    };
    let t2_ok = {
        let l_bad = "@[implemented_by foo] unsafe def f : Nat := 0\npartial def g (n : Nat) : Nat := g n\naxiom h : False\n";
        let l_clean = "def msg : String := \"0 sorryAx, 0 Lean.ofReduceBool, 0 unsafe\"\n";
        scan_lean_source(l_bad, false, &pol.lean).len() >= 4
            && scan_lean_source(l_clean, false, &pol.lean).is_empty()
    };
    let t3_ok = {
        let p_bad = "import ctypes, pickle\nimport os, subprocess\neval('1+1')\nos.system('true')\nsubprocess.run(['true'], shell=True)\n";
        let p_clean = "import re\nrx = re.compile(r\"eval|ctypes|shell=True\")\n";
        scan_python_source(p_bad, &pol.python).len() >= 5
            && scan_python_source(p_clean, &pol.python).is_empty()
    };
    let t4_ok = {
        let c_bad = "void f(void* p, char* b) { int* q = reinterpret_cast<int*>(p); std::sprintf(b, \"%p\", q); void* m = malloc(8); goto end; end: (void)m; }\n";
        let c_clean = "const char* s = \"malloc free reinterpret_cast sprintf goto\";\n";
        scan_cpp_source(c_bad, &pol.cpp).len() >= 4
            && scan_cpp_source(c_clean, &pol.cpp).is_empty()
    };
    let t5_ok = {
        let s_bad = "nonisolated(unsafe) var g = 0\nfunc f(_ a: inout [Int]) {\n    a.withUnsafeMutableBufferPointer { $0.initialize(repeating: 0) }\n    let _ = unsafeBitCast(1, to: UInt.self)\n    fputs(\"x\", stderr)\n    let _ = try! g as! Int\n}\n";
        let s_clean = "let msg = \"withUnsafeBufferPointer unsafeBitCast try! as!\"\n";
        let (v_bad, _) = scan_swift_source(s_bad, "swiftpp/Sources/ErgenticsSwift/Trap.swift", &pol.swift);
        let (v_ok, _) = scan_swift_source(s_clean, "swiftpp/Sources/ErgenticsSwift/Trap.swift", &pol.swift);
        v_bad.len() >= 6 && v_ok.is_empty()
    };
    let t6_ok = {
        let target = "swiftpp/Sources/ErgenticsInterop/TripleCheck.swift";
        let mut s_over = String::from("func g(_ a: [Double]) {\n");
        for _ in 0..16 {
            s_over.push_str("    a.withUnsafeBufferPointer { _ in }\n");
        }
        s_over.push_str("}\n");
        let s_bc = "let _ = unsafeBitCast(1, to: UInt.self)\n";
        let (v1, _) = scan_swift_source(&s_over, target, &pol.swift);
        let (v2, _) = scan_swift_source(s_bc, target, &pol.swift);
        v1.iter().any(|v| v.starts_with("ffi_ceiling:")) && v2.iter().any(|v| v == "token:unsafeBitCast")
    };
    let t7_ok = {
        let j_bad = "import sun.misc.Unsafe;\nclass Bad { native void f(); void g() { System.loadLibrary(\"x\"); } }\n";
        let j_clean = "class Ok { String s = \"sun.misc.Unsafe native System.loadLibrary\"; }\n";
        scan_java_source(j_bad, &pol.java).len() >= 3 && scan_java_source(j_clean, &pol.java).is_empty()
    };
    let traps = [
        ("T1_RUST", t1_ok),
        ("T2_LEAN", t2_ok),
        ("T3_PYTHON", t3_ok),
        ("T4_CPP", t4_ok),
        ("T5_SWIFT_PURE", t5_ok),
        ("T6_SWIFT_FFI_CEILING", t6_ok),
        ("T7_JAVA", t7_ok),
    ];
    let mut missed_traps = Vec::new();
    for (tid, ok) in traps {
        records.push(format!("TRAP|{tid}|{}", if ok { 1 } else { 0 }));
        if !ok {
            missed_traps.push(tid);
        }
    }
    let ok_t = missed_traps.is_empty();
    let msg_t = if ok_t {
        "7/7 adversarial negative traps caught (Rust/Lean/Python/C++20/Swift-Pure/Swift-FFI/Java21)".into()
    } else {
        format!("Adversarial safety traps missed: {missed_traps:?}")
    };

    let stats = AuditStats {
        r_crates: cargos.len(),
        r_files: rs_files.len(),
        r_roots: crate_roots.len(),
        r_viols: r_errs.len(),
        l_projects: lakefiles.len(),
        l_files: lean_files.len(),
        l_challenges: challenge_files.len(),
        l_viols: l_errs.len(),
        p_maintained,
        p_legacy_files,
        p_legacy_hits,
        p_viols: p_errs.len(),
        c_files: cpp_files.len(),
        c_viols: c_errs.len(),
        s_pure,
        s_ffi,
        s_ffi_calls,
        s_ffi_ceiling,
        s_viols: s_errs.len(),
        j_files: java_files.len(),
        j_viols: j_errs.len(),
    };

    let gates = vec![
        ("S1_RUST".into(), ok_r, msg_r),
        ("S2_LEAN".into(), ok_l, msg_l),
        ("S3_PYTHON".into(), ok_p, msg_p),
        ("S4_CPP".into(), ok_c, msg_c),
        ("S5_SWIFT".into(), ok_s, msg_s),
        ("S6_JAVA".into(), ok_j, msg_j),
        ("S7_CI_FLAGS".into(), ok_ci, msg_ci),
        ("TRAPS_7".into(), ok_t, msg_t),
    ];

    Ok((gates, records, stats))
}

pub fn emit_safety_ledger_md(root: &Path) -> Result<String, String> {
    let (pol, policy_sha) = load_policy(root)?;
    let (_, _, stats) = run_core_scan(root, &pol)?;
    Ok(render_safety_ledger_md(&pol, &stats, &policy_sha))
}

pub fn run_self_test(root: &Path, check_md_file: bool) -> Result<AuditReport, String> {
    let (pol, policy_sha) = load_policy(root)?;
    let (mut gates, mut records, stats) = run_core_scan(root, &pol)?;

    // S8_LEDGER_PARITY
    let manifest_p = root.join("data").join("safety").join("MANIFEST.sha256");
    let (ok_m, msg_m) = if !manifest_p.is_file() {
        (false, "Missing data/safety/MANIFEST.sha256".into())
    } else {
        let mtxt = fs::read_to_string(&manifest_p).map_err(|e| format!("read MANIFEST: {e}"))?;
        let mut matched = false;
        let mut m_err: Option<String> = None;
        for raw in mtxt.lines() {
            let line = raw.trim();
            if line.is_empty() {
                continue;
            }
            let mut parts = line.split_whitespace();
            let h = parts.next().unwrap_or("");
            let rel = parts.next().unwrap_or("").trim_start_matches('*');
            if h.len() != 64 || !h.chars().all(|c| c.is_ascii_hexdigit()) || rel.is_empty() {
                m_err = Some(format!("Malformed MANIFEST line: {line}"));
                break;
            }
            if rel == "data/safety/unsafe_policy.json" {
                if h != policy_sha {
                    m_err = Some(format!("MANIFEST sha256 mismatch ({} != {})", &h[..12], &policy_sha[..12]));
                    break;
                }
                matched = true;
            } else {
                match sha256_file(&root.join(rel)) {
                    Ok(actual) if actual == h => {}
                    _ => {
                        m_err = Some(format!("MANIFEST mismatch for {rel}"));
                        break;
                    }
                }
            }
        }
        if let Some(e) = m_err {
            (false, e)
        } else if !matched {
            (false, "data/safety/unsafe_policy.json missing from MANIFEST.sha256".into())
        } else {
            let rendered = render_safety_ledger_md(&pol, &stats, &policy_sha);
            if check_md_file {
                let md_p = root.join("SAFETY_LEDGER.md");
                match fs::read_to_string(&md_p) {
                    Ok(disk) if disk == rendered => {
                        let rsha = sha256_hex(rendered.as_bytes());
                        (true, format!("MANIFEST.sha256 OK & SAFETY_LEDGER.md parity exact (sha256={}...)", &rsha[..16]))
                    }
                    Ok(_) => (false, "SAFETY_LEDGER.md out of sync with data/safety/unsafe_policy.json".into()),
                    Err(_) => (false, "Missing SAFETY_LEDGER.md".into()),
                }
            } else {
                let rsha = sha256_hex(rendered.as_bytes());
                (true, format!("MANIFEST.sha256 OK (sha256={}...)", &rsha[..16]))
            }
        }
    };

    // Insert S8_LEDGER_PARITY right before TRAPS_7 to match Python gate ordering
    let traps_entry = gates.pop().expect("TRAPS_7 present");
    gates.push(("S8_LEDGER_PARITY".into(), ok_m, msg_m));
    gates.push(traps_entry);

    records.sort();
    let (xor_d, fnv_d, order_inv) = compute_seam_seal(&records, pol.seed);

    let failed: Vec<String> = gates
        .iter()
        .filter(|(_, ok, _)| !*ok)
        .map(|(gid, _, detail)| format!("{gid}: {detail}"))
        .collect();
    let all_ok = failed.is_empty() && order_inv;
    let summary = if all_ok {
        format!(
            "6-language zero-unsafe verified (Rust={}c/{}f, Lean={}p/{}f, Py={}f, C++20={}f, Swift={}p+{}ffi, Java21={}f; 7/7 traps; {} records; xor=0x{:016x} fnv=0x{:016x})",
            stats.r_crates,
            stats.r_files,
            stats.l_projects,
            stats.l_files,
            stats.p_maintained,
            stats.c_files,
            stats.s_pure,
            stats.s_ffi,
            stats.j_files,
            records.len(),
            xor_d,
            fnv_d
        )
    } else {
        failed.into_iter().take(5).collect::<Vec<_>>().join("; ")
    };

    Ok(AuditReport {
        ok: all_ok,
        gates,
        summary,
        xor_digest: xor_d,
        fnv_digest: fnv_d,
        order_invariant: order_inv,
    })
}
