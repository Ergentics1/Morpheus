//! Order-preserving zero-dependency RFC-8259 UTF-8 JSON parser and serializer.
//!
//! Stores JSON objects as insertion-ordered `Vec<(String, JsonVal)>` so ledger
//! tables rendered from `statement_ledger.json` match Python `dict` order
//! byte-for-byte.

#[derive(Debug, Clone, PartialEq)]
pub enum JsonVal {
    Null,
    Bool(bool),
    Int(i64),
    Float(f64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(Vec<(String, JsonVal)>),
}

impl JsonVal {
    pub fn as_obj(&self) -> Result<&[(String, JsonVal)], String> {
        match self {
            JsonVal::Obj(entries) => Ok(entries.as_slice()),
            _ => Err("expected JSON object".into()),
        }
    }

    pub fn as_obj_mut(&mut self) -> Result<&mut Vec<(String, JsonVal)>, String> {
        match self {
            JsonVal::Obj(entries) => Ok(entries),
            _ => Err("expected JSON object".into()),
        }
    }

    pub fn get(&self, key: &str) -> Option<&JsonVal> {
        match self {
            JsonVal::Obj(entries) => entries.iter().rev().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    pub fn get_mut(&mut self, key: &str) -> Option<&mut JsonVal> {
        match self {
            JsonVal::Obj(entries) => entries
                .iter_mut()
                .rev()
                .find(|(k, _)| k == key)
                .map(|(_, v)| v),
            _ => None,
        }
    }

    pub fn set(&mut self, key: impl Into<String>, val: JsonVal) -> Result<(), String> {
        let key = key.into();
        let entries = self.as_obj_mut()?;
        if let Some((_, existing)) = entries.iter_mut().rev().find(|(k, _)| *k == key) {
            *existing = val;
        } else {
            entries.push((key, val));
        }
        Ok(())
    }

    pub fn contains_key(&self, key: &str) -> bool {
        self.get(key).is_some()
    }

    pub fn as_arr(&self) -> Result<&[JsonVal], String> {
        match self {
            JsonVal::Arr(a) => Ok(a.as_slice()),
            _ => Err("expected JSON array".into()),
        }
    }

    pub fn as_arr_mut(&mut self) -> Result<&mut Vec<JsonVal>, String> {
        match self {
            JsonVal::Arr(a) => Ok(a),
            _ => Err("expected JSON array".into()),
        }
    }

    pub fn as_str(&self) -> Result<&str, String> {
        match self {
            JsonVal::Str(s) => Ok(s.as_str()),
            _ => Err("expected JSON string".into()),
        }
    }

    pub fn as_bool(&self) -> Result<bool, String> {
        match self {
            JsonVal::Bool(b) => Ok(*b),
            _ => Err("expected JSON bool".into()),
        }
    }

    pub fn as_i64(&self) -> Result<i64, String> {
        match self {
            JsonVal::Int(i) => Ok(*i),
            _ => Err("expected JSON integer".into()),
        }
    }

    pub fn to_pretty_json(&self) -> String {
        let mut out = String::new();
        self.write_pretty(&mut out, 0);
        out
    }

    fn write_pretty(&self, out: &mut String, indent: usize) {
        match self {
            JsonVal::Null => out.push_str("null"),
            JsonVal::Bool(true) => out.push_str("true"),
            JsonVal::Bool(false) => out.push_str("false"),
            JsonVal::Int(i) => out.push_str(&i.to_string()),
            JsonVal::Float(f) => out.push_str(&f.to_string()),
            JsonVal::Str(s) => write_escaped_str(out, s),
            JsonVal::Arr(items) => {
                if items.is_empty() {
                    out.push_str("[]");
                    return;
                }
                out.push_str("[\n");
                let child = indent + 2;
                for (i, item) in items.iter().enumerate() {
                    for _ in 0..child {
                        out.push(' ');
                    }
                    item.write_pretty(out, child);
                    if i + 1 < items.len() {
                        out.push(',');
                    }
                    out.push('\n');
                }
                for _ in 0..indent {
                    out.push(' ');
                }
                out.push(']');
            }
            JsonVal::Obj(entries) => {
                if entries.is_empty() {
                    out.push_str("{}");
                    return;
                }
                out.push_str("{\n");
                let child = indent + 2;
                for (i, (k, v)) in entries.iter().enumerate() {
                    for _ in 0..child {
                        out.push(' ');
                    }
                    write_escaped_str(out, k);
                    out.push_str(": ");
                    v.write_pretty(out, child);
                    if i + 1 < entries.len() {
                        out.push(',');
                    }
                    out.push('\n');
                }
                for _ in 0..indent {
                    out.push(' ');
                }
                out.push('}');
            }
        }
    }
    pub fn to_compact_string(&self) -> String {
        let mut out = String::new();
        self.write_compact(&mut out);
        out
    }

    fn write_compact(&self, out: &mut String) {
        match self {
            JsonVal::Null => out.push_str("null"),
            JsonVal::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            JsonVal::Int(n) => out.push_str(&n.to_string()),
            JsonVal::Float(f) => out.push_str(&format!("{}", f)),
            JsonVal::Str(s) => write_escaped_str(out, s),
            JsonVal::Arr(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    item.write_compact(out);
                }
                out.push(']');
            }
            JsonVal::Obj(entries) => {
                out.push('{');
                for (i, (k, v)) in entries.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    write_escaped_str(out, k);
                    out.push(':');
                    v.write_compact(out);
                }
                out.push('}');
            }
        }
    }
}

fn write_escaped_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

const MAX_JSON_DEPTH: usize = 128;

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
}

impl<'a> Parser<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            bytes: src.as_bytes(),
            pos: 0,
            depth: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.bytes.get(self.pos).copied()
    }

    fn parse_val(&mut self) -> Result<JsonVal, String> {
        match self.peek() {
            Some(b'{') => self.parse_obj(),
            Some(b'[') => self.parse_arr(),
            Some(b'"') => self.parse_str().map(JsonVal::Str),
            Some(b't') => {
                self.expect_lit(b"true")?;
                Ok(JsonVal::Bool(true))
            }
            Some(b'f') => {
                self.expect_lit(b"false")?;
                Ok(JsonVal::Bool(false))
            }
            Some(b'n') => {
                self.expect_lit(b"null")?;
                Ok(JsonVal::Null)
            }
            Some(b'-' | b'0'..=b'9') => self.parse_num(),
            other => Err(format!("unexpected JSON token {:?} at byte {}", other, self.pos)),
        }
    }

    fn expect_lit(&mut self, lit: &[u8]) -> Result<(), String> {
        self.skip_ws();
        if self.bytes.get(self.pos..self.pos + lit.len()) == Some(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err(format!("expected literal at byte {}", self.pos))
        }
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        if self.pos + 4 > self.bytes.len() {
            return Err("truncated \\uXXXX escape".into());
        }
        let hex = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
            .map_err(|_| "invalid UTF-8 in \\u escape".to_string())?;
        let val = u16::from_str_radix(hex, 16)
            .map_err(|_| format!("invalid hex escape \\u{}", hex))?;
        self.pos += 4;
        Ok(val)
    }

    fn parse_str(&mut self) -> Result<String, String> {
        self.skip_ws();
        if self.bytes.get(self.pos) != Some(&b'"') {
            return Err(format!("expected '\"' at byte {}", self.pos));
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b < 0x20 {
                return Err(format!("unescaped control byte 0x{:02x} in JSON string", b));
            }
            if b == b'\\' {
                self.pos += 1;
                if self.pos >= self.bytes.len() {
                    return Err("unterminated escape sequence".into());
                }
                let esc = self.bytes[self.pos];
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\x08'),
                    b'f' => out.push('\x0c'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let code = self.parse_hex4()?;
                        if (0xD800..=0xDBFF).contains(&code) {
                            if self.bytes.get(self.pos..self.pos + 2) != Some(b"\\u") {
                                return Err("unpaired UTF-16 high surrogate".into());
                            }
                            self.pos += 2;
                            let low = self.parse_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&low) {
                                return Err("invalid UTF-16 low surrogate".into());
                            }
                            let cp = 0x10000
                                + (((code as u32) - 0xD800) << 10)
                                + ((low as u32) - 0xDC00);
                            let ch = char::from_u32(cp)
                                .ok_or_else(|| "invalid Unicode scalar".to_string())?;
                            out.push(ch);
                        } else {
                            let ch = char::from_u32(code as u32)
                                .ok_or_else(|| "invalid Unicode scalar".to_string())?;
                            out.push(ch);
                        }
                    }
                    other => return Err(format!("unknown JSON escape byte {}", other)),
                }
            } else {
                // Copy full UTF-8 character safely
                let rest = std::str::from_utf8(&self.bytes[self.pos..])
                    .map_err(|_| "invalid UTF-8 inside JSON string".to_string())?;
                let ch = rest.chars().next().ok_or("unexpected EOF in JSON string")?;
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
        // RFC 8259 integer part: '0' OR ('1'..'9' DIGIT*)
        match self.bytes.get(self.pos).copied() {
            Some(b'0') => {
                self.pos += 1;
                if matches!(self.bytes.get(self.pos), Some(b'0'..=b'9')) {
                    return Err("leading zero not allowed in JSON number".into());
                }
            }
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                    self.pos += 1;
                }
            }
            _ => return Err("expected digit in JSON number".into()),
        }
        let mut is_float = false;
        if self.bytes.get(self.pos) == Some(&b'.') {
            is_float = true;
            self.pos += 1;
            let frac_start = self.pos;
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
            if self.pos == frac_start {
                return Err("expected fractional digit after '.' in JSON number".into());
            }
        }
        if matches!(self.bytes.get(self.pos), Some(b'e' | b'E')) {
            is_float = true;
            self.pos += 1;
            if matches!(self.bytes.get(self.pos), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            let exp_start = self.pos;
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
            if self.pos == exp_start {
                return Err("expected exponent digit in JSON number".into());
            }
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| "bad UTF-8 in number".to_string())?;
        if !is_float {
            if let Ok(i) = s.parse::<i64>() {
                return Ok(JsonVal::Int(i));
            }
        }
        let f = s
            .parse::<f64>()
            .map_err(|e| format!("bad JSON number '{}': {}", s, e))?;
        if !f.is_finite() {
            return Err(format!("non-finite JSON number '{}'", s));
        }
        Ok(JsonVal::Float(f))
    }

    fn parse_arr(&mut self) -> Result<JsonVal, String> {
        self.depth += 1;
        if self.depth > MAX_JSON_DEPTH {
            return Err("JSON nesting depth exceeded".into());
        }
        self.skip_ws();
        self.pos += 1; // '['
        let mut out = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(JsonVal::Arr(out));
        }
        loop {
            out.push(self.parse_val()?);
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    self.depth -= 1;
                    return Ok(JsonVal::Arr(out));
                }
                other => return Err(format!("expected ',' or ']' in array, got {:?}", other)),
            }
        }
    }

    fn parse_obj(&mut self) -> Result<JsonVal, String> {
        self.depth += 1;
        if self.depth > MAX_JSON_DEPTH {
            return Err("JSON nesting depth exceeded".into());
        }
        self.skip_ws();
        self.pos += 1; // '{'
        let mut out = Vec::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(JsonVal::Obj(out));
        }
        loop {
            let k = self.parse_str()?;
            if self.peek() != Some(b':') {
                return Err(format!("expected ':' after key '{}'", k));
            }
            self.pos += 1;
            let v = self.parse_val()?;
            out.push((k, v));
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    self.depth -= 1;
                    return Ok(JsonVal::Obj(out));
                }
                other => return Err(format!("expected ',' or '}}' in object, got {:?}", other)),
            }
        }
    }
}

pub fn parse_json(src: &str) -> Result<JsonVal, String> {
    let mut p = Parser::new(src);
    let v = p.parse_val()?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(format!("trailing bytes in JSON at offset {}", p.pos));
    }
    Ok(v)
}

pub fn parse_json_str(quoted: &str) -> Result<String, String> {
    let v = parse_json(quoted)?;
    match v {
        JsonVal::Str(s) => Ok(s),
        _ => Err("expected JSON string literal".into()),
    }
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
    fn rfc8259_strict_edge_cases() {
        assert!(parse_json("01").is_err());
        assert!(parse_json("-00").is_err());
        assert!(parse_json("1.").is_err());
        assert!(parse_json(".5").is_err());
        assert!(parse_json("1e").is_err());
        assert!(parse_json("\"raw\nnewline\"").is_err());
        assert!(parse_json("\"raw\tctrl\"").is_err());
        let deep = format!("{}{}", "[".repeat(200), "]".repeat(200));
        assert!(parse_json(&deep).is_err());
        assert_eq!(parse_json("{\"a\":[1,true,null,\"x\\ny\"]}").unwrap().to_compact_string(), "{\"a\":[1,true,null,\"x\\ny\"]}");
    }

    #[test]
    fn splitmix64_json_mutation_fuzz_no_panic() {
        let mut rng = SplitMix64(0xC0FFEE_2026_1212);
        let seeds = [
            "{\"rev\":\"fc4f59e577feb1a4956671bc04ac18aaaf8cd842\",\"n\":42}",
            "[1, -2, 3.14e-2, true, false, null, \"\\u03b1\\n\\\"\"]",
            "{\"nested\":{\"arr\":[[],{},{\"k\":\"v\"}]}}",
        ];
        let alphabet: &[u8] = b"{}[]:,\"\\0123456789-+.eEtfnula \t\n\x01";
        for i in 0..500usize {
            let mut buf = seeds[i % seeds.len()].as_bytes().to_vec();
            let ops = (rng.next() % 6) as usize + 1;
            for _ in 0..ops {
                match rng.next() % 4 {
                    0 if !buf.is_empty() => {
                        let idx = (rng.next() as usize) % buf.len();
                        buf[idx] = alphabet[(rng.next() as usize) % alphabet.len()];
                    }
                    1 if !buf.is_empty() => {
                        let idx = (rng.next() as usize) % buf.len();
                        buf.remove(idx);
                    }
                    2 => {
                        let idx = (rng.next() as usize) % (buf.len() + 1);
                        buf.insert(idx, alphabet[(rng.next() as usize) % alphabet.len()]);
                    }
                    _ => {
                        let cut = (rng.next() as usize) % (buf.len() + 1);
                        buf.truncate(cut);
                    }
                }
            }
            if let Ok(s) = std::str::from_utf8(&buf) {
                if let Ok(v) = parse_json(s) {
                    let roundtrip = v.to_compact_string();
                    assert!(parse_json(&roundtrip).is_ok(), "roundtrip failed for {}", roundtrip);
                }
            }
        }
    }
}

