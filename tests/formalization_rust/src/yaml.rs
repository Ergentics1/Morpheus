//! Pure-Rust zero-dependency YAML v0.4 parser mirroring `tests/palomar_audit.py`.
//!
//! Supports block mappings, sequences, nested sequence-of-mappings, folded (`>-`, `>`)
//! and literal (`|-`, `|`) block scalars (preserving literal `#` inside block scalars),
//! inline flow lists `[...]`, double/single-quoted strings, ints, bools, and nulls.

use crate::json::{parse_json_str, JsonVal};

fn parse_yaml_scalar(token: &str) -> Result<JsonVal, String> {
    let s = token.trim();
    if s.is_empty() {
        return Ok(JsonVal::Str(String::new()));
    }
    if s.starts_with('[') && s.ends_with(']') {
        let inner = s[1..s.len() - 1].trim();
        if inner.is_empty() {
            return Ok(JsonVal::Arr(Vec::new()));
        }
        let mut items = Vec::new();
        let mut buf = String::new();
        let mut quote: Option<char> = None;
        for ch in inner.chars() {
            if let Some(q) = quote {
                buf.push(ch);
                if ch == q {
                    quote = None;
                }
            } else if ch == '\'' || ch == '"' {
                quote = Some(ch);
                buf.push(ch);
            } else if ch == ',' {
                items.push(parse_yaml_scalar(&buf)?);
                buf.clear();
            } else {
                buf.push(ch);
            }
        }
        if !buf.is_empty() {
            items.push(parse_yaml_scalar(&buf)?);
        }
        return Ok(JsonVal::Arr(items));
    }
    if s.len() >= 2 && s.starts_with('"') && s.ends_with('"') {
        return parse_json_str(s).map(JsonVal::Str);
    }
    if s.len() >= 2 && s.starts_with('\'') && s.ends_with('\'') {
        return Ok(JsonVal::Str(s[1..s.len() - 1].replace("''", "'")));
    }
    if s == "true" || s == "True" {
        return Ok(JsonVal::Bool(true));
    }
    if s == "false" || s == "False" {
        return Ok(JsonVal::Bool(false));
    }
    if s == "null" || s == "~" {
        return Ok(JsonVal::Null);
    }
    if is_signed_int(s) {
        if let Ok(i) = s.parse::<i64>() {
            return Ok(JsonVal::Int(i));
        }
    }
    Ok(JsonVal::Str(s.to_string()))
}

fn is_signed_int(s: &str) -> bool {
    let rest = s.strip_prefix('-').unwrap_or(s);
    !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit())
}

fn strip_yaml_comment(line: &str) -> String {
    let chars: Vec<char> = line.chars().collect();
    let mut quote: Option<char> = None;
    for (i, &ch) in chars.iter().enumerate() {
        if let Some(q) = quote {
            if ch == q && (i == 0 || chars[i - 1] != '\\') {
                quote = None;
            }
        } else if ch == '"' || ch == '\'' {
            quote = Some(ch);
        } else if ch == '#' && (i == 0 || chars[i - 1] == ' ') {
            let prefix: String = chars[..i].iter().collect();
            return prefix.trim_end().to_string();
        }
    }
    line.trim_end().to_string()
}

fn split_once_colon(s: &str) -> Option<(&str, &str)> {
    s.find(':').map(|i| (&s[..i], &s[i + 1..]))
}

pub fn parse_simple_yaml(text: &str) -> Result<JsonVal, String> {
    // Keep (indent, raw_content, comment_stripped) so block scalars preserve literal `#`.
    let mut lines: Vec<(usize, String, String)> = Vec::new();
    for raw in text.lines() {
        let stripped = raw.trim_end();
        if stripped.trim().is_empty() {
            continue;
        }
        let raw_content = stripped.trim_start_matches(' ');
        let indent = stripped.len() - raw_content.len();
        let clean_content = strip_yaml_comment(raw_content);
        lines.push((indent, raw_content.to_string(), clean_content));
    }

    fn skip_comments(lines: &[(usize, String, String)], mut idx: usize) -> usize {
        while idx < lines.len() && lines[idx].2.is_empty() {
            idx += 1;
        }
        idx
    }

    fn parse_folded(
        lines: &[(usize, String, String)],
        mut idx: usize,
        min_indent: usize,
        folded: bool,
    ) -> (JsonVal, usize) {
        let mut parts: Vec<&str> = Vec::new();
        while idx < lines.len() && lines[idx].0 >= min_indent {
            parts.push(lines[idx].1.as_str());
            idx += 1;
        }
        let joined = if folded {
            parts.join(" ")
        } else {
            parts.join("\n")
        };
        (JsonVal::Str(joined), idx)
    }

    fn parse_block(
        lines: &[(usize, String, String)],
        mut idx: usize,
        min_indent: usize,
    ) -> Result<(JsonVal, usize), String> {
        idx = skip_comments(lines, idx);
        if idx >= lines.len() {
            return Ok((JsonVal::Null, idx));
        }
        let indent = lines[idx].0;
        if indent < min_indent {
            return Ok((JsonVal::Null, idx));
        }
        let first = lines[idx].2.as_str();
        if first.starts_with("- ") || first == "-" {
            let mut arr: Vec<JsonVal> = Vec::new();
            loop {
                idx = skip_comments(lines, idx);
                if idx >= lines.len() || lines[idx].0 != indent {
                    break;
                }
                let cur = lines[idx].2.as_str();
                if !(cur.starts_with("- ") || cur == "-") {
                    break;
                }
                let rest = if let Some(r) = cur.strip_prefix("- ") {
                    r.trim()
                } else {
                    ""
                };
                idx += 1;
                if rest.is_empty() {
                    let (val, next_idx) = parse_block(lines, idx, indent + 1)?;
                    idx = next_idx;
                    arr.push(val);
                } else if rest.contains(':')
                    && !rest.starts_with('"')
                    && !rest.starts_with('\'')
                    && !rest.starts_with('[')
                {
                    let (k_raw, v_raw) = split_once_colon(rest)
                        .ok_or_else(|| format!("Expected key: value in YAML list item `{}`", rest))?;
                    let k = k_raw.trim().to_string();
                    let v = v_raw.trim();
                    let mut item = JsonVal::Obj(Vec::new());
                    if matches!(v, ">-" | ">" | "|-" | "|") {
                        let (tv, next_idx) =
                            parse_folded(lines, idx, indent + 3, v.starts_with('>'));
                        idx = next_idx;
                        item.set(k, tv)?;
                    } else if v.is_empty() {
                        let (val, next_idx) = parse_block(lines, idx, indent + 3)?;
                        idx = next_idx;
                        item.set(k, val)?;
                    } else {
                        item.set(k, parse_yaml_scalar(v)?)?;
                    }
                    loop {
                        idx = skip_comments(lines, idx);
                        if idx >= lines.len() || lines[idx].0 <= indent {
                            break;
                        }
                        let sub_ind = lines[idx].0;
                        let sub_line = lines[idx].2.as_str();
                        if sub_line.starts_with("- ") {
                            break;
                        }
                        let (sk_raw, sv_raw) = split_once_colon(sub_line)
                            .ok_or_else(|| format!("Expected key: value at `{}`", sub_line))?;
                        let sk = sk_raw.trim().to_string();
                        let sv = sv_raw.trim();
                        idx += 1;
                        if matches!(sv, ">-" | ">" | "|-" | "|") {
                            let (tv, next_idx) =
                                parse_folded(lines, idx, sub_ind + 1, sv.starts_with('>'));
                            idx = next_idx;
                            item.set(sk, tv)?;
                        } else if sv.is_empty() {
                            let (val, next_idx) = parse_block(lines, idx, sub_ind + 1)?;
                            idx = next_idx;
                            item.set(sk, val)?;
                        } else {
                            item.set(sk, parse_yaml_scalar(sv)?)?;
                        }
                    }
                    arr.push(item);
                } else {
                    arr.push(parse_yaml_scalar(rest)?);
                }
            }
            return Ok((JsonVal::Arr(arr), idx));
        }

        let mut mapping = JsonVal::Obj(Vec::new());
        loop {
            idx = skip_comments(lines, idx);
            if idx >= lines.len() || lines[idx].0 != indent {
                break;
            }
            let cur = lines[idx].2.as_str();
            if cur.starts_with("- ") {
                break;
            }
            let (key_raw, val_raw) = split_once_colon(cur)
                .ok_or_else(|| format!("Expected key: value at `{}`", cur))?;
            let key = key_raw.trim().to_string();
            let val = val_raw.trim();
            idx += 1;
            if matches!(val, ">-" | ">" | "|-" | "|") {
                let (tv, next_idx) = parse_folded(lines, idx, indent + 1, val.starts_with('>'));
                idx = next_idx;
                mapping.set(key, tv)?;
            } else if val.is_empty() {
                let nxt = skip_comments(lines, idx);
                if nxt < lines.len() && lines[nxt].0 > indent {
                    let (bv, next_idx) = parse_block(lines, nxt, indent + 1)?;
                    idx = next_idx;
                    mapping.set(key, bv)?;
                } else {
                    mapping.set(key, JsonVal::Null)?;
                    idx = nxt;
                }
            } else {
                mapping.set(key, parse_yaml_scalar(val)?)?;
            }
        }
        Ok((mapping, idx))
    }

    let (doc, _) = parse_block(&lines, 0, 0)?;
    Ok(doc)
}

/// Recursively locate any unreplaced `TEMPLATE` sentinel strings (`^TEMPLATE(?::|$)`).
pub fn find_template_sentinels(value: &JsonVal, path: &str, out: &mut Vec<String>) {
    match value {
        JsonVal::Obj(entries) => {
            for (k, v) in entries {
                find_template_sentinels(v, &format!("{}.{}", path, k), out);
            }
        }
        JsonVal::Arr(items) => {
            for (i, v) in items.iter().enumerate() {
                find_template_sentinels(v, &format!("{}[{}]", path, i), out);
            }
        }
        JsonVal::Str(s) => {
            let trimmed = s.trim_start();
            if trimmed == "TEMPLATE" || trimmed.starts_with("TEMPLATE:") {
                out.push(path.to_string());
            }
        }
        _ => {}
    }
}
