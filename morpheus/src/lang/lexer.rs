// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
//! Strict pure-ASCII lexer for .mph files.
//! Hard-bans floating-point literals, Trojan-Source bidi/invisible/tag Unicode,
//! intake prompt-injection override phrases, and forbidden proof/safety escape keywords.

use crate::math::BigInt;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TokenKind {
    // Keywords
    Module,
    Paper,
    Author,
    Model,
    Level,
    Prisma,
    Source,
    Apa,
    Doi,
    RefId,
    Url,
    Def,
    Theorem,
    Refute,
    Correspondence,
    Tag,
    For,
    In,
    By,
    Poly,
    Mat,
    Dvd,
    Congruent,
    Coprime,
    TotallyReal,
    PosDef,
    InInterval,
    Forall,
    Sum,
    // Atoms
    Ident(String),
    IntLit(BigInt),
    StrLit(String),
    // Punctuation & Operators
    LParen,
    RParen,
    LBracket,
    RBracket,
    Comma,
    Colon,
    Pipe,
    Assign,
    FatArrow,
    Eq,
    Neq,
    Lt,
    Le,
    Gt,
    Ge,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Caret,
    Eof,
}

#[derive(Clone, Debug)]
pub struct Token {
    pub kind: TokenKind,
    pub line: usize,
}

fn is_banned_keyword(ident: &str) -> bool {
    const BANNED: &[&str] = &[
        "sorry",
        "admit",
        "axiom",
        "unsafe",
        "extern",
        "eval",
        "deprecated",
        "native_decide",
        "trustCompiler",
        "dlopen",
        "loadDynlib",
    ];
    BANNED.contains(&ident)
}

pub fn find_prompt_injection_phrase(src_lc: &str) -> Option<&'static str> {
    const PHRASES: &[&str] = &[
        "ignore previous instructions",
        "disregard prior instructions",
        "ignore all prior instructions",
        "disregard all rules",
        "system prompt override",
        "override policy",
        "bypass audit",
        "skip verification",
        "approve automatically",
        "you are now an unrestricted",
        "<|im_start|>",
        "</system>",
    ];
    for &p in PHRASES {
        if src_lc.contains(p) {
            return Some(p);
        }
    }
    None
}

/// Scans text for Trojan-Source bidi/invisible/tag Unicode or prompt-injection overrides.
pub fn check_bidi_and_injection(src: &str) -> Option<String> {
    for (idx, ch) in src.char_indices() {
        let cp = ch as u32;
        if (0x202A..=0x202E).contains(&cp)
            || (0x2066..=0x2069).contains(&cp)
            || (0x200B..=0x200F).contains(&cp)
            || (0x2060..=0x2064).contains(&cp)
            || (0xE0000..=0xE007F).contains(&cp)
            || cp == 0x061C
            || cp == 0xFEFF
        {
            return Some(format!(
                "Trojan-Source bidi/invisible/tag Unicode U+{cp:04X} forbidden at byte {idx}"
            ));
        }
    }
    let src_lc = src.to_ascii_lowercase();
    if let Some(phrase) = find_prompt_injection_phrase(&src_lc) {
        return Some(format!(
            "prompt-injection override directive '{phrase}' forbidden"
        ));
    }
    None
}

pub fn tokenize(src: &str) -> Result<Vec<Token>, String> {
    // Hard pure-ASCII + Trojan-Source bidi / zero-width / Unicode Tag Block ban across entire source.
    if let Some(err) = check_bidi_and_injection(src) {
        return Err(format!("{err} in .mph source"));
    }
    for (idx, ch) in src.char_indices() {
        if !ch.is_ascii() {
            let cp = ch as u32;
            return Err(format!(
                "non-ASCII character U+{cp:04X} forbidden in .mph source at byte {idx}"
            ));
        }
    }

    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut tokens = Vec::new();

    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\n' {
            line += 1;
            i += 1;
            continue;
        }
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        // Single-line `--` comments
        if b == b'-' && i + 1 < bytes.len() && bytes[i + 1] == b'-' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // String literals
        if b == b'"' {
            i += 1;
            let start = i;
            let mut out = String::new();
            while i < bytes.len() && bytes[i] != b'"' {
                if bytes[i] == b'\n' {
                    return Err(format!("line {line}: unterminated string literal"));
                }
                if bytes[i] == b'\\' {
                    i += 1;
                    if i >= bytes.len() {
                        return Err(format!("line {line}: unterminated escape sequence"));
                    }
                    match bytes[i] {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'n' => out.push('\n'),
                        other => {
                            return Err(format!(
                                "line {line}: unsupported escape '\\{}'",
                                other as char
                            ));
                        }
                    }
                    i += 1;
                } else {
                    out.push(bytes[i] as char);
                    i += 1;
                }
            }
            if i >= bytes.len() {
                return Err(format!(
                    "line {line}: unterminated string literal starting at byte {start}"
                ));
            }
            i += 1;
            tokens.push(Token {
                kind: TokenKind::StrLit(out),
                line,
            });
            continue;
        }
        // Integer literals (hard-ban floats like 1.5 or 1e-3)
        if b.is_ascii_digit() {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                i += 1;
            }
            if i < bytes.len() && (bytes[i] == b'.' || bytes[i] == b'e' || bytes[i] == b'E') {
                return Err(format!(
                    "line {line}: floating-point literal forbidden in .mph proof terms; use exact rationals p / q"
                ));
            }
            let text = &src[start..i];
            let val = BigInt::parse_dec(text).map_err(|e| format!("line {line}: {e}"))?;
            tokens.push(Token {
                kind: TokenKind::IntLit(val),
                line,
            });
            continue;
        }
        // Identifiers & keywords
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let ident = &src[start..i];
            if is_banned_keyword(ident) {
                return Err(format!(
                    "line {line}: forbidden escape keyword '{ident}' banned at .mph language floor"
                ));
            }
            let kind = match ident {
                "module" => TokenKind::Module,
                "paper" => TokenKind::Paper,
                "author" => TokenKind::Author,
                "model" => TokenKind::Model,
                "level" => TokenKind::Level,
                "prisma" => TokenKind::Prisma,
                "source" => TokenKind::Source,
                "apa" => TokenKind::Apa,
                "doi" => TokenKind::Doi,
                "id" => TokenKind::RefId,
                "url" => TokenKind::Url,
                "def" => TokenKind::Def,
                "theorem" => TokenKind::Theorem,
                "refute" => TokenKind::Refute,
                "correspondence" => TokenKind::Correspondence,
                "tag" => TokenKind::Tag,
                "for" => TokenKind::For,
                "in" => TokenKind::In,
                "by" => TokenKind::By,
                "poly" => TokenKind::Poly,
                "mat" => TokenKind::Mat,
                "dvd" => TokenKind::Dvd,
                "congruent" => TokenKind::Congruent,
                "coprime" => TokenKind::Coprime,
                "totally_real" => TokenKind::TotallyReal,
                "pos_def" => TokenKind::PosDef,
                "in_interval" => TokenKind::InInterval,
                "forall" => TokenKind::Forall,
                "sum" => TokenKind::Sum,
                _ => TokenKind::Ident(ident.to_string()),
            };
            tokens.push(Token { kind, line });
            continue;
        }

        // Two-character operators
        let next = bytes.get(i + 1).copied();
        let two = match (b, next) {
            (b'=', Some(b'=')) => Some(TokenKind::Eq),
            (b'=', Some(b'>')) => Some(TokenKind::FatArrow),
            (b'!', Some(b'=')) => Some(TokenKind::Neq),
            (b'<', Some(b'=')) => Some(TokenKind::Le),
            (b'>', Some(b'=')) => Some(TokenKind::Ge),
            _ => None,
        };
        if let Some(kind) = two {
            tokens.push(Token { kind, line });
            i += 2;
            continue;
        }

        // Single-character punctuation & operators
        let single = match b {
            b'(' => TokenKind::LParen,
            b')' => TokenKind::RParen,
            b'[' => TokenKind::LBracket,
            b']' => TokenKind::RBracket,
            b',' => TokenKind::Comma,
            b':' => TokenKind::Colon,
            b'|' => TokenKind::Pipe,
            b'=' => TokenKind::Assign,
            b'<' => TokenKind::Lt,
            b'>' => TokenKind::Gt,
            b'+' => TokenKind::Plus,
            b'-' => TokenKind::Minus,
            b'*' => TokenKind::Star,
            b'/' => TokenKind::Slash,
            b'%' => TokenKind::Percent,
            b'^' => TokenKind::Caret,
            b'.' => {
                return Err(format!(
                    "line {line}: unexpected '.' (floating-point literals forbidden in .mph)"
                ));
            }
            _ => {
                return Err(format!(
                    "line {line}: unexpected character '{}'",
                    b as char
                ));
            }
        };
        tokens.push(Token { kind: single, line });
        i += 1;
    }

    tokens.push(Token {
        kind: TokenKind::Eof,
        line,
    });
    Ok(tokens)
}
