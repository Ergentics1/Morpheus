// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0

//! Pure-ASCII named First-Order Logic (FOL) parser lowering readable named
//! `PA` / `ZFC` formulas directly into capture-free de Bruijn `Formula` trees.
//!
//! Grammar:
//!   Formula := 'forall' ident ',' Formula
//!            | 'exists' ident ',' Formula
//!            | Iff
//!   Iff     := Imp ('<->' Imp)?
//!   Imp     := And ('->' Imp)?
//!   And     := Unary ('/\' Unary)*
//!   Unary   := '~' Unary | Atom
//!   Atom    := 'bot' | '(' Formula ')' | Term ('=' | '!=' | 'in') Term
//!   Term    := AddTerm ('+' AddTerm)*
//!   AddTerm := MulTerm ('*' MulTerm)*
//!   MulTerm := '0' | 'empty' | 'S' '(' Term ')' | 'pair' '(' Term ',' Term ')'
//!            | 'union' '(' Term ')' | 'power' '(' Term ')' | ident | '(' Term ')'

use super::{Formula, Term};

#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok {
    Forall,
    Exists,
    Bot,
    In,
    Empty,
    Succ,
    Pair,
    Union,
    Power,
    Zero,
    Ident(String),
    LParen,
    RParen,
    Comma,
    Eq,
    Neq,
    Imp,
    Iff,
    And,
    Not,
    Plus,
    Star,
}

fn lex(input: &str) -> Result<Vec<Tok>, String> {
    if !input.is_ascii() {
        return Err("FOL input must be pure ASCII".to_string());
    }
    let bytes = input.as_bytes();
    let mut i = 0usize;
    let mut out = Vec::new();
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if b == b'(' {
            out.push(Tok::LParen);
            i += 1;
        } else if b == b')' {
            out.push(Tok::RParen);
            i += 1;
        } else if b == b',' {
            out.push(Tok::Comma);
            i += 1;
        } else if b == b'=' {
            out.push(Tok::Eq);
            i += 1;
        } else if b == b'~' {
            out.push(Tok::Not);
            i += 1;
        } else if b == b'+' {
            out.push(Tok::Plus);
            i += 1;
        } else if b == b'*' {
            out.push(Tok::Star);
            i += 1;
        } else if b == b'!' && bytes.get(i + 1) == Some(&b'=') {
            out.push(Tok::Neq);
            i += 2;
        } else if b == b'-' && bytes.get(i + 1) == Some(&b'>') {
            out.push(Tok::Imp);
            i += 2;
        } else if b == b'<'
            && bytes.get(i + 1) == Some(&b'-')
            && bytes.get(i + 2) == Some(&b'>')
        {
            out.push(Tok::Iff);
            i += 3;
        } else if b == b'/' && bytes.get(i + 1) == Some(&b'\\') {
            out.push(Tok::And);
            i += 2;
        } else if b == b'0' {
            out.push(Tok::Zero);
            i += 1;
        } else if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let word = &input[start..i];
            let tok = match word {
                "forall" => Tok::Forall,
                "exists" => Tok::Exists,
                "bot" => Tok::Bot,
                "in" => Tok::In,
                "empty" => Tok::Empty,
                "S" => Tok::Succ,
                "pair" => Tok::Pair,
                "union" => Tok::Union,
                "power" => Tok::Power,
                _ => Tok::Ident(word.to_string()),
            };
            out.push(tok);
        } else {
            return Err(format!("Unexpected character '{}' in FOL formula", b as char));
        }
    }
    Ok(out)
}

struct Parser {
    toks: Vec<Tok>,
    pos: usize,
    binders: Vec<String>,
}

impl Parser {
    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos)
    }

    fn next(&mut self) -> Option<Tok> {
        let t = self.toks.get(self.pos).cloned();
        if t.is_some() {
            self.pos += 1;
        }
        t
    }

    fn expect(&mut self, expected: &Tok) -> Result<(), String> {
        match self.next() {
            Some(ref t) if t == expected => Ok(()),
            other => Err(format!("Expected {expected:?}, got {other:?}")),
        }
    }

    fn lookup_var(&self, name: &str) -> Result<usize, String> {
        for (depth, b) in self.binders.iter().rev().enumerate() {
            if b == name {
                return Ok(depth);
            }
        }
        Err(format!("Unbound variable '{name}' in closed FOL formula"))
    }

    fn parse_formula(&mut self, depth: usize) -> Result<Formula, String> {
        if depth > 64 {
            return Err("FOL formula nesting depth limit exceeded".to_string());
        }
        match self.peek() {
            Some(Tok::Forall) => {
                self.next();
                let name = match self.next() {
                    Some(Tok::Ident(s)) => s,
                    other => return Err(format!("Expected binder name after forall, got {other:?}")),
                };
                self.expect(&Tok::Comma)?;
                self.binders.push(name);
                let body = self.parse_formula(depth + 1);
                self.binders.pop();
                Ok(Formula::forall(body?))
            }
            Some(Tok::Exists) => {
                self.next();
                let name = match self.next() {
                    Some(Tok::Ident(s)) => s,
                    other => return Err(format!("Expected binder name after exists, got {other:?}")),
                };
                self.expect(&Tok::Comma)?;
                self.binders.push(name);
                let body = self.parse_formula(depth + 1);
                self.binders.pop();
                Ok(Formula::exists(body?))
            }
            _ => self.parse_iff(depth + 1),
        }
    }

    fn parse_iff(&mut self, depth: usize) -> Result<Formula, String> {
        let lhs = self.parse_imp(depth + 1)?;
        if self.peek() == Some(&Tok::Iff) {
            self.next();
            let rhs = self.parse_imp(depth + 1)?;
            Ok(Formula::iff(lhs, rhs))
        } else {
            Ok(lhs)
        }
    }

    fn parse_imp(&mut self, depth: usize) -> Result<Formula, String> {
        let lhs = self.parse_and(depth + 1)?;
        if self.peek() == Some(&Tok::Imp) {
            self.next();
            let rhs = self.parse_formula(depth + 1)?;
            Ok(Formula::imp(lhs, rhs))
        } else {
            Ok(lhs)
        }
    }

    fn parse_and(&mut self, depth: usize) -> Result<Formula, String> {
        let mut lhs = self.parse_unary(depth + 1)?;
        while self.peek() == Some(&Tok::And) {
            self.next();
            let rhs = self.parse_unary(depth + 1)?;
            lhs = Formula::and(lhs, rhs);
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self, depth: usize) -> Result<Formula, String> {
        if matches!(self.peek(), Some(Tok::Forall) | Some(Tok::Exists)) {
            return self.parse_formula(depth + 1);
        }
        if self.peek() == Some(&Tok::Not) {
            self.next();
            let inner = self.parse_unary(depth + 1)?;
            return Ok(Formula::not(inner));
        }
        self.parse_atom(depth + 1)
    }

    fn parse_atom(&mut self, depth: usize) -> Result<Formula, String> {
        if depth > 64 {
            return Err("FOL atom nesting depth limit exceeded".to_string());
        }
        if self.peek() == Some(&Tok::Bot) {
            self.next();
            return Ok(Formula::Bot);
        }
        if self.peek() == Some(&Tok::LParen) {
            let saved = self.pos;
            self.next();
            if let Ok(f) = self.parse_formula(depth + 1)
                && self.peek() == Some(&Tok::RParen)
            {
                self.next();
                return Ok(f);
            }
            self.pos = saved;
        }
        let lhs = self.parse_term(depth + 1)?;
        match self.next() {
            Some(Tok::Eq) => Ok(Formula::Eq(lhs, self.parse_term(depth + 1)?)),
            Some(Tok::Neq) => Ok(Formula::not(Formula::Eq(lhs, self.parse_term(depth + 1)?))),
            Some(Tok::In) => Ok(Formula::Mem(lhs, self.parse_term(depth + 1)?)),
            other => Err(format!("Expected '=', '!=', or 'in', got {other:?}")),
        }
    }

    fn parse_term(&mut self, depth: usize) -> Result<Term, String> {
        if depth > 64 {
            return Err("FOL term nesting depth limit exceeded".to_string());
        }
        let mut lhs = self.parse_mul_term(depth + 1)?;
        while self.peek() == Some(&Tok::Plus) {
            self.next();
            let rhs = self.parse_mul_term(depth + 1)?;
            lhs = Term::Add(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_mul_term(&mut self, depth: usize) -> Result<Term, String> {
        let mut lhs = self.parse_prim_term(depth + 1)?;
        while self.peek() == Some(&Tok::Star) {
            self.next();
            let rhs = self.parse_prim_term(depth + 1)?;
            lhs = Term::Mul(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_prim_term(&mut self, depth: usize) -> Result<Term, String> {
        match self.next() {
            Some(Tok::Zero) => Ok(Term::Zero),
            Some(Tok::Empty) => Ok(Term::Empty),
            Some(Tok::Succ) => {
                self.expect(&Tok::LParen)?;
                let a = self.parse_term(depth + 1)?;
                self.expect(&Tok::RParen)?;
                Ok(Term::Succ(Box::new(a)))
            }
            Some(Tok::Union) => {
                self.expect(&Tok::LParen)?;
                let a = self.parse_term(depth + 1)?;
                self.expect(&Tok::RParen)?;
                Ok(Term::Union(Box::new(a)))
            }
            Some(Tok::Power) => {
                self.expect(&Tok::LParen)?;
                let a = self.parse_term(depth + 1)?;
                self.expect(&Tok::RParen)?;
                Ok(Term::Power(Box::new(a)))
            }
            Some(Tok::Pair) => {
                self.expect(&Tok::LParen)?;
                let a = self.parse_term(depth + 1)?;
                self.expect(&Tok::Comma)?;
                let b = self.parse_term(depth + 1)?;
                self.expect(&Tok::RParen)?;
                Ok(Term::Pair(Box::new(a), Box::new(b)))
            }
            Some(Tok::Ident(name)) => Ok(Term::Var(self.lookup_var(&name)?)),
            Some(Tok::LParen) => {
                let t = self.parse_term(depth + 1)?;
                self.expect(&Tok::RParen)?;
                Ok(t)
            }
            other => Err(format!("Unexpected token {other:?} in FOL term")),
        }
    }
}

/// Parse a closed named FOL formula and lower it to de Bruijn indices.
pub fn parse_fol_formula(input: &str) -> Result<Formula, String> {
    let toks = lex(input)?;
    let mut p = Parser {
        toks,
        pos: 0,
        binders: Vec::new(),
    };
    let f = p.parse_formula(0)?;
    if p.pos != p.toks.len() {
        return Err(format!("Trailing tokens at position {}", p.pos));
    }
    Ok(f)
}
