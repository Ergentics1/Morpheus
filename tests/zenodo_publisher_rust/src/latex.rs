// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Pure zero-crate Rust LaTeX-to-DataCite-UTF-8 abstract compiler and figure extractor,
//! verified bit-exact against `tests/zenodo_paper_publisher.py` across all 19 papers.

pub fn strip_tex_comments(tex: &str) -> String {
    let mut out_lines = Vec::new();
    for line in tex.split('\n') {
        let line = line.strip_suffix('\r').unwrap_or(line);
        let bytes = line.as_bytes();
        let mut cut = bytes.len();
        let mut i = 0;
        while i < bytes.len() {
            if bytes[i] == b'%' && (i == 0 || bytes[i - 1] != b'\\') {
                cut = i;
                break;
            }
            i += 1;
        }
        out_lines.push(&line[..cut]);
    }
    out_lines.join("\n")
}

/// Replace `\cmd[opt]{arg1}...{argN}` keeping `keep_arg` (1-indexed; 0 drops).
pub fn replace_braced_cmd(text: &str, cmd: &str, keep_arg: usize, n_args: usize) -> String {
    let token = format!("\\{cmd}");
    let bytes = text.as_bytes();
    let n = bytes.len();
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    while i < n {
        let Some(rel_idx) = text[i..].find(&token) else {
            out.push_str(&text[i..]);
            break;
        };
        let idx = i + rel_idx;
        let end_cmd = idx + token.len();
        if end_cmd < n && bytes[end_cmd].is_ascii_alphabetic() {
            out.push_str(&text[i..end_cmd]);
            i = end_cmd;
            continue;
        }
        let mut j = end_cmd;
        while j < n && matches!(bytes[j], b' ' | b'\t') {
            j += 1;
        }
        if j < n && bytes[j] == b'[' {
            let mut depth = 1usize;
            j += 1;
            while j < n && depth > 0 {
                if bytes[j] == b'[' {
                    depth += 1;
                } else if bytes[j] == b']' {
                    depth -= 1;
                }
                j += 1;
            }
        }
        let mut args: Vec<&str> = Vec::with_capacity(n_args);
        let mut ok = true;
        for _ in 0..n_args {
            while j < n && matches!(bytes[j], b' ' | b'\t') {
                j += 1;
            }
            if j >= n || bytes[j] != b'{' {
                ok = false;
                break;
            }
            let mut depth = 1usize;
            j += 1;
            let start_arg = j;
            while j < n && depth > 0 {
                if bytes[j] == b'\\' && j + 1 < n {
                    j += 2;
                    continue;
                }
                if bytes[j] == b'{' {
                    depth += 1;
                } else if bytes[j] == b'}' {
                    depth -= 1;
                }
                j += 1;
            }
            if depth != 0 {
                ok = false;
                break;
            }
            args.push(&text[start_arg..j - 1]);
        }
        if !ok {
            out.push_str(&text[i..end_cmd]);
            i = end_cmd;
            continue;
        }
        out.push_str(&text[i..idx]);
        if keep_arg >= 1 && keep_arg <= args.len() {
            out.push_str(args[keep_arg - 1]);
        }
        i = j;
    }
    out
}

fn strip_parenthetical_refs(s: &str) -> String {
    const PREFIXES: &[&str] = &[
        "Theorem",
        "Proposition",
        "Lemma",
        "Corollary",
        "Section",
        "Remark",
    ];
    let bytes = s.as_bytes();
    let n = bytes.len();
    let mut out = String::with_capacity(n);
    let mut i = 0;
    while i < n {
        if bytes[i] == b'(' {
            let mut j = i + 1;
            while j < n && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            let mut matched_kw = false;
            for kw in PREFIXES {
                if s[j..].starts_with(kw) {
                    j += kw.len();
                    matched_kw = true;
                    break;
                }
            }
            if matched_kw {
                let ws_start = j;
                while j < n && (bytes[j] == b'~' || bytes[j].is_ascii_whitespace()) {
                    j += 1;
                }
                if j > ws_start
                    && (s[j..].starts_with("\\ref{") || s[j..].starts_with("\\eqref{"))
                {
                    let brace = s[j..].find('{').unwrap() + j + 1;
                    if let Some(close_rel) = s[brace..].find('}') {
                        let mut k = brace + close_rel + 1;
                        while k < n && bytes[k].is_ascii_whitespace() {
                            k += 1;
                        }
                        if k < n && bytes[k] == b')' {
                            i = k + 1;
                            continue;
                        }
                    }
                }
            }
        }
        let ch = s[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn replace_bare_refs(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < s.len() {
        let rest = &s[i..];
        let matched = if rest.starts_with("\\ref{") {
            Some(5)
        } else if rest.starts_with("\\eqref{") {
            Some(7)
        } else {
            None
        };
        if let Some(off) = matched {
            if let Some(close) = rest[off..].find('}') {
                out.push_str("(see manuscript)");
                i += off + close + 1;
                continue;
            }
        }
        let ch = rest.chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn replace_macro_word(s: &str, macro_name: &str, rep: &str) -> String {
    let pat = format!("\\{macro_name}");
    let bytes = s.as_bytes();
    let n = bytes.len();
    let mut out = String::with_capacity(n);
    let mut i = 0;
    while i < n {
        let Some(rel) = s[i..].find(&pat) else {
            out.push_str(&s[i..]);
            break;
        };
        let idx = i + rel;
        let end = idx + pat.len();
        if end < n && bytes[end].is_ascii_alphabetic() {
            out.push_str(&s[i..end]);
            i = end;
            continue;
        }
        out.push_str(&s[i..idx]);
        out.push_str(rep);
        i = end;
    }
    out
}

fn replace_not_macro(s: &str, macro_name: &str, rep: &str) -> String {
    let bytes = s.as_bytes();
    let n = bytes.len();
    let target = format!("\\{macro_name}");
    let mut out = String::with_capacity(n);
    let mut i = 0;
    while i < n {
        let Some(rel) = s[i..].find("\\not") else {
            out.push_str(&s[i..]);
            break;
        };
        let idx = i + rel;
        let mut j = idx + 4;
        while j < n && bytes[j].is_ascii_whitespace() {
            j += 1;
        }
        if s[j..].starts_with(&target) {
            let end = j + target.len();
            if end == n || !bytes[end].is_ascii_alphabetic() {
                out.push_str(&s[i..idx]);
                out.push_str(rep);
                i = end;
                continue;
            }
        }
        out.push_str(&s[i..idx + 4]);
        i = idx + 4;
    }
    out
}

fn replace_sqrt(s: &str) -> String {
    // 1. \sqrt\s*([0-9]) -> sqrt(\1)
    let mut tmp = String::with_capacity(s.len());
    let bytes = s.as_bytes();
    let n = bytes.len();
    let mut i = 0;
    while i < n {
        if s[i..].starts_with("\\sqrt") {
            let mut j = i + 5;
            while j < n && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            if j < n && bytes[j].is_ascii_digit() {
                tmp.push_str("sqrt(");
                tmp.push(bytes[j] as char);
                tmp.push(')');
                i = j + 1;
                continue;
            }
        }
        let ch = s[i..].chars().next().unwrap();
        tmp.push(ch);
        i += ch.len_utf8();
    }
    // 2. Two passes of \sqrt{non-brace} -> sqrt(\1)
    let mut cur = tmp;
    for _ in 0..2 {
        let mut next = String::with_capacity(cur.len());
        let b = cur.as_bytes();
        let m = b.len();
        let mut k = 0;
        while k < m {
            if cur[k..].starts_with("\\sqrt{") {
                let start = k + 6;
                let mut p = start;
                while p < m && b[p] != b'{' && b[p] != b'}' {
                    p += 1;
                }
                if p < m && b[p] == b'}' && p > start {
                    next.push_str("sqrt(");
                    next.push_str(&cur[start..p]);
                    next.push(')');
                    k = p + 1;
                    continue;
                }
            }
            let ch = cur[k..].chars().next().unwrap();
            next.push(ch);
            k += ch.len_utf8();
        }
        cur = next;
    }
    cur
}

fn replace_two_arg_simple(s: &str, prefixes: &[&str], fmt_a: &str, fmt_mid: &str, fmt_b: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let b = s.as_bytes();
    let n = b.len();
    let mut i = 0;
    while i < n {
        let mut matched_len = None;
        for p in prefixes {
            if s[i..].starts_with(p) {
                matched_len = Some(p.len());
                break;
            }
        }
        if let Some(plen) = matched_len {
            let a_start = i + plen;
            if let Some(a_rel) = s[a_start..].find('}') {
                let a_end = a_start + a_rel;
                if a_end + 1 < n && b[a_end + 1] == b'{' {
                    let b_start = a_end + 2;
                    if let Some(b_rel) = s[b_start..].find('}') {
                        let b_end = b_start + b_rel;
                        if a_end > a_start && b_end > b_start {
                            out.push_str(fmt_a);
                            out.push_str(&s[a_start..a_end]);
                            out.push_str(fmt_mid);
                            out.push_str(&s[b_start..b_end]);
                            out.push_str(fmt_b);
                            i = b_end + 1;
                            continue;
                        }
                    }
                }
            }
        }
        let ch = s[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn replace_frac_two_digits(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let b = s.as_bytes();
    let n = b.len();
    let mut i = 0;
    while i < n {
        let matched = if s[i..].starts_with("\\frac") {
            Some(5)
        } else if s[i..].starts_with("\\tfrac") || s[i..].starts_with("\\dfrac") {
            Some(6)
        } else {
            None
        };
        if let Some(plen) = matched {
            let mut j = i + plen;
            while j < n && b[j].is_ascii_whitespace() {
                j += 1;
            }
            if j + 1 < n && b[j].is_ascii_digit() && b[j + 1].is_ascii_digit() {
                out.push(b[j] as char);
                out.push('/');
                out.push(b[j + 1] as char);
                i = j + 2;
                continue;
            }
        }
        let ch = s[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn replace_tilde_char(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let b = s.as_bytes();
    let n = b.len();
    let mut i = 0;
    while i < n {
        if s[i..].starts_with("\\tilde") {
            let mut j = i + 6;
            while j < n && b[j].is_ascii_whitespace() {
                j += 1;
            }
            if j < n && b[j].is_ascii_alphabetic() {
                out.push(b[j] as char);
                i = j + 1;
                continue;
            }
        }
        let ch = s[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn replace_pmod(s: &str) -> String {
    // 1. \pmod\s*\{([^}]+)\}
    let mut cur = String::with_capacity(s.len());
    let b = s.as_bytes();
    let n = b.len();
    let mut i = 0;
    while i < n {
        if s[i..].starts_with("\\pmod") {
            let mut j = i + 5;
            while j < n && b[j].is_ascii_whitespace() {
                j += 1;
            }
            if j < n && b[j] == b'{' {
                let start = j + 1;
                if let Some(rel) = s[start..].find('}') {
                    if rel > 0 {
                        cur.push_str(" (mod ");
                        cur.push_str(&s[start..start + rel]);
                        cur.push(')');
                        i = start + rel + 1;
                        continue;
                    }
                }
            }
        }
        let ch = s[i..].chars().next().unwrap();
        cur.push(ch);
        i += ch.len_utf8();
    }
    // 2. \pmod\s+([A-Za-z0-9^_()]+)
    let mut out = String::with_capacity(cur.len());
    let b2 = cur.as_bytes();
    let n2 = b2.len();
    let mut k = 0;
    while k < n2 {
        if cur[k..].starts_with("\\pmod") {
            let mut j = k + 5;
            let ws_start = j;
            while j < n2 && b2[j].is_ascii_whitespace() {
                j += 1;
            }
            if j > ws_start {
                let tok_start = j;
                while j < n2
                    && (b2[j].is_ascii_alphanumeric()
                        || matches!(b2[j], b'^' | b'_' | b'(' | b')'))
                {
                    j += 1;
                }
                if j > tok_start {
                    out.push_str(" (mod ");
                    out.push_str(&cur[tok_start..j]);
                    out.push(')');
                    k = j;
                    continue;
                }
            }
        }
        let ch = cur[k..].chars().next().unwrap();
        out.push(ch);
        k += ch.len_utf8();
    }
    out
}

fn replace_backslash_ws(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let b = s.as_bytes();
    let n = b.len();
    let mut i = 0;
    while i < n {
        if b[i] == b'\\' && i + 1 < n && b[i + 1].is_ascii_whitespace() {
            let mut j = i + 1;
            while j < n && b[j].is_ascii_whitespace() {
                j += 1;
            }
            out.push(' ');
            i = j;
            continue;
        }
        let ch = s[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

/// Convert a LaTeX abstract fragment into crisp UTF-8 prose matching `clean_latex_to_plain`.
pub fn clean_latex_to_plain(raw: &str) -> String {
    let mut s = strip_tex_comments(raw);
    s = replace_braced_cmd(&s, "texorpdfstring", 2, 2);
    s = replace_braced_cmd(&s, "cite", 0, 1);
    s = replace_braced_cmd(&s, "label", 0, 1);
    s = strip_parenthetical_refs(&s);
    s = replace_bare_refs(&s);

    for cmd in [
        "textbf",
        "emph",
        "textit",
        "texttt",
        "mathrm",
        "operatorname",
        "mathcal",
        "mathbb",
        "mathfrak",
        "text",
        "textnormal",
        "tilde",
        "widetilde",
        "hat",
        "widehat",
        "bar",
        "overline",
        "vec",
        "mathbf",
    ] {
        s = replace_braced_cmd(&s, cmd, 1, 1);
    }

    for (pat, rep) in [
        ("\\'e", "é"),
        ("\\'E", "É"),
        ("\\'a", "á"),
        ("\\'o", "ó"),
        ("\\'c", "ć"),
        ("\\`e", "è"),
        ("\\\"o", "ö"),
        ("\\\"u", "ü"),
        ("\\\"a", "ä"),
        ("\\H{o}", "ő"),
        ("\\v{C}", "Č"),
        ("\\v{c}", "č"),
        ("\\v{S}", "Š"),
        ("\\v{s}", "š"),
    ] {
        s = s.replace(pat, rep);
    }

    s = s.replace('~', " ").replace("---", " — ").replace("--", "–");

    // Greek & math macros (exact order parity with Python tests/zenodo_paper_publisher.py)
    for (mac, rep) in [
        ("gamma", "γ"),
        ("zeta", "ζ"),
        ("pi", "π"),
        ("lambda", "λ"),
        ("delta", "δ"),
        ("sigma", "σ"),
        ("rho", "ρ"),
        ("beta", "β"),
        ("alpha", "α"),
        ("tau", "τ"),
        ("chi", "χ"),
        ("mu", "μ"),
        ("nu", "ν"),
        ("xi", "ξ"),
        ("kappa", "κ"),
        ("eta", "η"),
        ("theta", "θ"),
        ("phi", "φ"),
        ("varphi", "φ"),
        ("psi", "ψ"),
        ("omega", "ω"),
        ("varepsilon", "ε"),
        ("epsilon", "ε"),
        ("nabla", "∇"),
        ("Delta", "Δ"),
        ("Gamma", "Γ"),
        ("Lambda", "Λ"),
        ("Omega", "Ω"),
        ("Phi", "Φ"),
        ("Psi", "Ψ"),
        ("Theta", "Θ"),
        ("Sigma", "Σ"),
        ("Pi", "Π"),
        ("infty", "∞"),
        ("times", "×"),
        ("cdot", "·"),
        ("pm", "±"),
        ("mp", "∓"),
        ("le", "≤"),
        ("leq", "≤"),
        ("ge", "≥"),
        ("geq", "≥"),
        ("ne", "≠"),
        ("neq", "≠"),
        ("lesssim", "≲"),
        ("gtrsim", "≳"),
        ("approx", "≈"),
        ("sim", "~"),
        ("simeq", "≃"),
        ("asymp", "≍"),
    ] {
        s = replace_macro_word(&s, mac, rep);
    }

    s = replace_not_macro(&s, "cong", "≇");
    s = replace_macro_word(&s, "cong", "≅");
    s = replace_not_macro(&s, "equiv", "≢");
    s = replace_macro_word(&s, "equiv", "≡");

    for (mac, rep) in [
        ("to", "→"),
        ("rightarrow", "→"),
        ("Rightarrow", "⇒"),
        ("leftrightarrow", "↔"),
        ("mapsto", "↦"),
    ] {
        s = replace_macro_word(&s, mac, rep);
    }

    s = replace_not_macro(&s, "subset", "⊄");
    for (mac, rep) in [
        ("subsetneq", "⊊"),
        ("subset", "⊂"),
        ("subseteq", "⊆"),
        ("supsetneq", "⊋"),
        ("supset", "⊃"),
        ("supseteq", "⊇"),
        ("setminus", " ∖ "),
        ("partial", "∂"),
        ("ell", "ℓ"),
    ] {
        s = replace_macro_word(&s, mac, rep);
    }

    s = replace_not_macro(&s, "in", "∉");
    for (mac, rep) in [
        ("in", "∈"),
        ("notin", "∉"),
        ("forall", "∀"),
        ("exists", "∃"),
    ] {
        s = replace_macro_word(&s, mac, rep);
    }

    s = replace_not_macro(&s, "mid", "∤");
    for (mac, rep) in [
        ("mid", "|"),
        ("nmid", "∤"),
        ("parallel", "∥"),
        ("perp", "⊥"),
        ("cap", "∩"),
        ("cup", "∪"),
        ("varnothing", "∅"),
        ("oplus", " ⊕ "),
        ("wedge", "∧"),
        ("vee", "∨"),
        ("langle", "⟨"),
        ("rangle", "⟩"),
        ("lceil", "⌈"),
        ("rceil", "⌉"),
        ("lfloor", "⌊"),
        ("rfloor", "⌋"),
    ] {
        s = replace_macro_word(&s, mac, rep);
    }

    s = replace_not_macro(&s, "twoheadrightarrow", "↛");
    for (mac, rep) in [
        ("twoheadrightarrow", "↠"),
        ("circ", "°"),
        ("dagger", "†"),
        ("rtimes", "⋊"),
        ("ltimes", "⋉"),
        ("wr", " ≀ "),
        ("ldots", "..."),
        ("dots", "..."),
        ("cdots", "···"),
        ("Q", "Q"),
        ("Z", "Z"),
        ("R", "R"),
        ("N", "N"),
        ("C", "C"),
        ("F", "F"),
        ("UTT", "UTT"),
        ("GP", "GP"),
        ("SU", "SU"),
        ("Dic", "Dic"),
        ("AGL", "AGL"),
        ("PSL", "PSL"),
        ("PGL", "PGL"),
        ("SL", "SL"),
        ("Aut", "Aut"),
        ("Ein", "Ein"),
        ("TV", "TV"),
        ("JS", "JS"),
        ("frP", "P"),
        ("frQ", "Q"),
        ("frp", "p"),
        ("frq", "q"),
        ("Ocal", "O"),
        ("calO", "O"),
        ("calC", "C"),
        ("calE", "E"),
        ("calM", "M"),
        ("calS", "S"),
        ("Gal", "Gal"),
        ("Ad", "Ad"),
        ("Cay", "Cay"),
        ("Ram", "Ram"),
        ("dgon", "dgon"),
        ("gon", "gon"),
        ("sn", "sn"),
        ("ker", "ker"),
        ("dim", "dim"),
        ("deg", "deg"),
        ("sgn", "sgn"),
        ("liminf", "lim inf"),
        ("limsup", "lim sup"),
        ("lim", "lim"),
        ("inf", "inf"),
        ("sup", "sup"),
        ("sum", "∑"),
        ("prod", "∏"),
        ("int", "∫"),
    ] {
        s = replace_macro_word(&s, mac, rep);
    }

    s = replace_sqrt(&s);
    s = replace_two_arg_simple(&s, &["\\binom{"], "C(", ",", ")");
    s = replace_two_arg_simple(&s, &["\\frac{", "\\tfrac{", "\\dfrac{"], "(", ")/(", ")");
    s = replace_frac_two_digits(&s);
    s = replace_tilde_char(&s);

    for (mac, rep) in [
        ("ln", "ln"),
        ("log", "log"),
        ("exp", "exp"),
        ("cosh", "cosh"),
        ("sinh", "sinh"),
        ("tanh", "tanh"),
        ("cos", "cos"),
        ("sin", "sin"),
        ("sech", "sech"),
        ("max", "max"),
        ("min", "min"),
        ("det", "det"),
        ("tr", "tr"),
        ("Tr", "Tr"),
        ("iff", " ⇔ "),
        ("gcd", "gcd"),
        ("lcm", "lcm"),
        ("bmod", " mod "),
    ] {
        s = replace_macro_word(&s, mac, rep);
    }

    s = replace_pmod(&s);

    for sp in [
        "\\qquad", "\\quad", "\\left", "\\right", "\\,", "\\;", "\\:", "\\!",
    ] {
        s = s.replace(sp, " ");
    }
    s = s.replace("\\|", "‖");
    s = s.replace("\\{", "\x00LB\x00").replace("\\}", "\x00RB\x00");
    s = s
        .replace("\\_", "_")
        .replace("\\%", "%")
        .replace("\\&", "&")
        .replace("\\#", "#");
    s = replace_backslash_ws(&s);

    s = s.replace('$', "").replace("``", "\"").replace("''", "\"");
    s = s.replace('{', "").replace('}', "");
    s = s.replace("\x00LB\x00", "{").replace("\x00RB\x00", "}");

    // Split into paragraphs separated by blank lines (\n\s*\n)
    let trimmed = s.trim();
    let mut paragraphs = Vec::new();
    let mut cur_para = String::new();
    let mut blank_seen = false;
    for raw_line in trimmed.split('\n') {
        if raw_line.trim().is_empty() {
            if !cur_para.is_empty() {
                blank_seen = true;
            }
        } else {
            if blank_seen {
                let norm = normalize_paragraph(&cur_para);
                if !norm.is_empty() {
                    paragraphs.push(norm);
                }
                cur_para.clear();
                blank_seen = false;
            }
            if !cur_para.is_empty() {
                cur_para.push(' ');
            }
            cur_para.push_str(raw_line);
        }
    }
    if !cur_para.is_empty() {
        let norm = normalize_paragraph(&cur_para);
        if !norm.is_empty() {
            paragraphs.push(norm);
        }
    }
    paragraphs.join("\n\n")
}

fn normalize_paragraph(para: &str) -> String {
    let mut collapsed = String::with_capacity(para.len());
    let mut in_ws = false;
    for ch in para.chars() {
        if ch.is_whitespace() {
            if !in_ws && !collapsed.is_empty() {
                collapsed.push(' ');
            }
            in_ws = true;
        } else {
            collapsed.push(ch);
            in_ws = false;
        }
    }
    let collapsed = collapsed.trim().to_string();

    // re.sub(r"\s+([,.;:)])", r"\1", cleaned)
    let mut step1 = String::with_capacity(collapsed.len());
    let chars: Vec<char> = collapsed.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        if chars[i] == ' ' && i + 1 < chars.len() && matches!(chars[i + 1], ',' | '.' | ';' | ':' | ')') {
            i += 1;
            continue;
        }
        step1.push(chars[i]);
        i += 1;
    }

    // re.sub(r"\(\s+", "(", cleaned)
    let mut step2 = String::with_capacity(step1.len());
    let chars2: Vec<char> = step1.chars().collect();
    let mut j = 0;
    while j < chars2.len() {
        step2.push(chars2[j]);
        if chars2[j] == '(' {
            while j + 1 < chars2.len() && chars2[j + 1] == ' ' {
                j += 1;
            }
        }
        j += 1;
    }
    step2
}

pub fn html_escape(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 16);
    for ch in text.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#x27;"),
            c => out.push(c),
        }
    }
    out
}

fn has_orphaned_subscript(plain: &str) -> Option<String> {
    let b = plain.as_bytes();
    let n = b.len();
    for i in 0..n {
        if b[i] == b'_'
            && (i == 0 || b[i - 1].is_ascii_whitespace() || b[i - 1] == b'(')
            && i + 1 < n
            && b[i + 1].is_ascii_alphanumeric()
        {
            let mut end = i + 1;
            while end < n && b[end].is_ascii_alphanumeric() {
                end += 1;
            }
            return Some(plain[i..end].to_string());
        }
    }
    None
}

pub fn extract_clean_abstract_html(tex: &str, name: &str) -> Result<(String, String), String> {
    let start_tag = "\\begin{abstract}";
    let end_tag = "\\end{abstract}";
    let s_idx = tex
        .find(start_tag)
        .ok_or_else(|| format!("Missing \\begin{{abstract}}...\\end{{abstract}} in {name}"))?;
    let body_start = s_idx + start_tag.len();
    let e_rel = tex[body_start..]
        .find(end_tag)
        .ok_or_else(|| format!("Missing \\end{{abstract}} in {name}"))?;
    let plain = clean_latex_to_plain(&tex[body_start..body_start + e_rel]);
    if plain.len() < 120 {
        return Err(format!(
            "Extracted abstract unexpectedly short ({} chars) in {name}",
            plain.len()
        ));
    }
    if plain.contains('\\') {
        return Err(format!("Leaked raw LaTeX macro in cleaned abstract of {name}"));
    }
    if let Some(orph) = has_orphaned_subscript(&plain) {
        return Err(format!(
            "Orphaned subscript '{orph}' from stripped macro in {name}"
        ));
    }
    let html_desc = plain
        .split("\n\n")
        .map(|p| format!("<p>{}</p>", html_escape(p)))
        .collect::<Vec<_>>()
        .join("\n");
    Ok((plain, html_desc))
}

/// Extract deduplicated `\includegraphics[...]{path}` references from comment-stripped TeX.
pub fn extract_referenced_figures(tex: &str) -> Vec<String> {
    let clean = strip_tex_comments(tex);
    let mut refs = Vec::new();
    let mut i = 0;
    let b = clean.as_bytes();
    while i < b.len() {
        let Some(rel) = clean[i..].find("\\includegraphics") else {
            break;
        };
        let mut j = i + rel + "\\includegraphics".len();
        if j < b.len() && b[j] == b'[' {
            while j < b.len() && b[j] != b']' {
                j += 1;
            }
            if j < b.len() {
                j += 1;
            }
        }
        if j < b.len() && b[j] == b'{' {
            let start = j + 1;
            if let Some(close_rel) = clean[start..].find('}') {
                let mut target = clean[start..start + close_rel].trim().to_string();
                if !target.contains('.') {
                    target.push_str(".pdf");
                }
                if !target.is_empty() && !refs.contains(&target) {
                    refs.push(target);
                }
                i = start + close_rel + 1;
                continue;
            }
        }
        i = j;
    }
    refs
}
