// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
//! Recursive-descent parser for .mph mathematical proof modules.

use super::ast::{
    BinOp, Decl, Domain, Expr, LatticeLevel, Module, PrimarySource, PrismaFlow, PropExpr, RelOp,
    SourceId, Tactic,
};
use super::lexer::{Token, TokenKind, tokenize};

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
}

impl Parser {
    fn new(tokens: Vec<Token>) -> Self {
        Self { tokens, pos: 0 }
    }

    fn peek(&self) -> &Token {
        self.tokens
            .get(self.pos)
            .unwrap_or_else(|| &self.tokens[self.tokens.len() - 1])
    }

    fn line(&self) -> usize {
        self.peek().line
    }

    fn advance(&mut self) -> Token {
        let tok = self.peek().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn expect(&mut self, expected: TokenKind) -> Result<Token, String> {
        let tok = self.peek().clone();
        if tok.kind == expected {
            Ok(self.advance())
        } else {
            Err(format!(
                "line {}: expected {:?}, found {:?}",
                tok.line, expected, tok.kind
            ))
        }
    }

    fn expect_ident(&mut self) -> Result<String, String> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::Ident(s) => {
                self.advance();
                Ok(s)
            }
            other => Err(format!(
                "line {}: expected identifier, found {:?}",
                tok.line, other
            )),
        }
    }

    fn expect_str(&mut self) -> Result<String, String> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::StrLit(s) => {
                self.advance();
                Ok(s)
            }
            other => Err(format!(
                "line {}: expected string literal, found {:?}",
                tok.line, other
            )),
        }
    }

    fn expect_u64_named(&mut self, field: &str) -> Result<u64, String> {
        let line = self.line();
        let got = self.expect_ident()?;
        if got != field {
            return Err(format!(
                "line {line}: expected PRISMA field '{field}', found '{got}'"
            ));
        }
        self.expect(TokenKind::Assign)?;
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::IntLit(n) => {
                self.advance();
                n.to_string()
                    .parse::<u64>()
                    .map_err(|_| format!("line {line}: PRISMA field '{field}' out of u64 range"))
            }
            other => Err(format!(
                "line {line}: expected non-negative integer for PRISMA field '{field}', found {other:?}"
            )),
        }
    }

    fn parse_module(&mut self) -> Result<Module, String> {
        self.expect(TokenKind::Module)?;
        let name = self.expect_ident()?;
        let mut paper = None;
        let mut author: Option<String> = None;
        let mut model = None;
        let mut level = LatticeLevel::L3Kernel;
        let mut prisma: Option<PrismaFlow> = None;
        let mut sources: Vec<PrimarySource> = Vec::new();

        loop {
            match self.peek().kind {
                TokenKind::Paper => {
                    self.advance();
                    paper = Some(self.expect_str()?);
                }
                TokenKind::Author => {
                    let line = self.line();
                    self.advance();
                    if author.is_some() {
                        return Err(format!("line {line}: duplicate 'author' declaration"));
                    }
                    author = Some(self.expect_str()?);
                }
                TokenKind::Model => {
                    self.advance();
                    model = Some(self.expect_str()?);
                }
                TokenKind::Level => {
                    self.advance();
                    let lv_name = self.expect_ident()?;
                    level = LatticeLevel::parse(&lv_name).ok_or_else(|| {
                        format!("line {}: unknown lattice level '{lv_name}'", self.line())
                    })?;
                }
                TokenKind::Prisma => {
                    let line = self.line();
                    self.advance();
                    if prisma.is_some() {
                        return Err(format!("line {line}: duplicate 'prisma' declaration"));
                    }
                    let identified = self.expect_u64_named("identified")?;
                    let screened = self.expect_u64_named("screened")?;
                    let eligible = self.expect_u64_named("eligible")?;
                    let included = self.expect_u64_named("included")?;
                    prisma = Some(PrismaFlow {
                        identified,
                        screened,
                        eligible,
                        included,
                        line,
                    });
                }
                TokenKind::Source => {
                    let line = self.line();
                    self.advance();
                    let key = self.expect_ident()?;
                    self.expect(TokenKind::Apa)?;
                    let apa = self.expect_str()?;
                    let identifier = match self.peek().kind.clone() {
                        TokenKind::Doi => {
                            self.advance();
                            SourceId::Doi(self.expect_str()?)
                        }
                        TokenKind::RefId => {
                            self.advance();
                            SourceId::Id(self.expect_str()?)
                        }
                        TokenKind::Url => {
                            self.advance();
                            SourceId::Url(self.expect_str()?)
                        }
                        other => {
                            return Err(format!(
                                "line {line}: source '{key}' requires persistent identifier ('doi', 'id', or 'url'), found {other:?}"
                            ));
                        }
                    };
                    sources.push(PrimarySource {
                        key,
                        apa,
                        identifier,
                        line,
                    });
                }
                _ => break,
            }
        }

        let mut decls = Vec::new();
        while self.peek().kind != TokenKind::Eof {
            decls.push(self.parse_decl()?);
        }
        Ok(Module {
            name,
            paper,
            author,
            model,
            level,
            prisma,
            sources,
            decls,
        })
    }

    fn parse_decl(&mut self) -> Result<Decl, String> {
        let line = self.line();
        match self.peek().kind.clone() {
            TokenKind::Def => {
                self.advance();
                let name = self.expect_ident()?;
                self.expect(TokenKind::Assign)?;
                let expr = self.parse_expr()?;
                Ok(Decl::Def { name, expr, line })
            }
            TokenKind::Theorem => {
                self.advance();
                let name = self.expect_ident()?;
                self.expect(TokenKind::Colon)?;
                let prop = self.parse_prop()?;
                let tactic = self.parse_by_tactic()?;
                Ok(Decl::Theorem {
                    name,
                    prop,
                    tactic,
                    line,
                })
            }
            TokenKind::Ident(ref kw) if kw == "fol_theorem" => {
                self.advance();
                let name = self.expect_ident()?;
                self.expect(TokenKind::In)?;
                let theory = self.expect_ident()?;
                self.expect(TokenKind::Colon)?;
                let formula_src = self.expect_str()?;
                let tactic = self.parse_by_tactic()?;
                if tactic != Tactic::FolAuto && tactic != Tactic::Auto {
                    return Err(format!(
                        "line {line}: fol_theorem '{name}' requires 'by fol_auto' or 'by auto'"
                    ));
                }
                Ok(Decl::FolTheorem {
                    name,
                    theory,
                    formula_src,
                    line,
                })
            }
            TokenKind::Refute => {
                self.advance();
                let name = self.expect_ident()?;
                let tag = if self.peek().kind == TokenKind::Tag {
                    self.advance();
                    Some(self.expect_str()?)
                } else {
                    None
                };
                self.expect(TokenKind::Colon)?;
                let prop = self.parse_prop()?;
                let tactic = self.parse_by_tactic()?;
                Ok(Decl::Refute {
                    name,
                    tag,
                    prop,
                    tactic,
                    line,
                })
            }
            TokenKind::Correspondence => {
                self.advance();
                let name = self.expect_ident()?;
                let tag = if self.peek().kind == TokenKind::Tag {
                    self.advance();
                    Some(self.expect_str()?)
                } else {
                    None
                };
                let (var_name, witnesses) = if self.peek().kind == TokenKind::For {
                    self.advance();
                    let v = self.expect_ident()?;
                    self.expect(TokenKind::In)?;
                    let ws = self.parse_expr_list()?;
                    (Some(v), ws)
                } else {
                    (None, Vec::new())
                };
                self.expect(TokenKind::Colon)?;
                let diff_expr = if self.peek().kind == TokenKind::Pipe {
                    self.advance();
                    let inner = self.parse_expr()?;
                    self.expect(TokenKind::Pipe)?;
                    inner
                } else {
                    match self.parse_expr()? {
                        Expr::Abs(inner) => *inner,
                        other => other,
                    }
                };
                self.expect(TokenKind::Le)?;
                let bound_expr = self.parse_expr()?;
                let tactic = self.parse_by_tactic()?;
                Ok(Decl::Correspondence {
                    name,
                    tag,
                    var_name,
                    witnesses,
                    diff_expr,
                    bound_expr,
                    tactic,
                    line,
                })
            }
            other => Err(format!(
                "line {line}: expected declaration (def, theorem, refute, correspondence), found {other:?}"
            )),
        }
    }

    fn parse_by_tactic(&mut self) -> Result<Tactic, String> {
        self.expect(TokenKind::By)?;
        let line = self.line();
        let name = self.expect_ident()?;
        Tactic::parse(&name).ok_or_else(|| format!("line {line}: unknown proof tactic '{name}'"))
    }

    fn parse_prop(&mut self) -> Result<PropExpr, String> {
        if self.peek().kind == TokenKind::Forall {
            let line = self.line();
            self.advance();
            if self.peek().kind == TokenKind::LParen {
                let mut binders: Vec<(Vec<String>, Domain)> = Vec::new();
                let mut seen: Vec<String> = Vec::new();
                while self.peek().kind == TokenKind::LParen {
                    self.advance();
                    let mut gvars = Vec::new();
                    while let TokenKind::Ident(_) = self.peek().kind {
                        let v = self.expect_ident()?;
                        if seen.contains(&v) {
                            return Err(format!("line {line}: duplicate quantified variable '{v}'"));
                        }
                        seen.push(v.clone());
                        gvars.push(v);
                    }
                    if gvars.is_empty() {
                        return Err(format!(
                            "line {line}: forall binder group requires at least one variable"
                        ));
                    }
                    self.expect(TokenKind::Colon)?;
                    let dom_name = self.expect_ident()?;
                    let dom = match dom_name.as_str() {
                        "Rat" => Domain::Rat,
                        "Int" => Domain::Int,
                        "Nat" => Domain::Nat,
                        other => {
                            return Err(format!(
                                "line {line}: unknown domain '{other}' (expected Rat, Int, or Nat)"
                            ));
                        }
                    };
                    self.expect(TokenKind::RParen)?;
                    binders.push((gvars, dom));
                }
                self.expect(TokenKind::Comma)?;
                let first = self.parse_atomic_prop()?;
                let (hyps, body) =
                    if matches!(self.peek().kind, TokenKind::Comma | TokenKind::FatArrow) {
                        let mut hyps = vec![first];
                        while self.peek().kind == TokenKind::Comma {
                            self.advance();
                            hyps.push(self.parse_atomic_prop()?);
                        }
                        self.expect(TokenKind::FatArrow)?;
                        let body = self.parse_atomic_prop()?;
                        (hyps, body)
                    } else {
                        (Vec::new(), first)
                    };
                if binders.len() == 1 {
                    let (vars, domain) = binders.into_iter().next().unwrap();
                    return Ok(PropExpr::Forall {
                        vars,
                        domain,
                        hyps,
                        body: Box::new(body),
                    });
                }
                return Ok(PropExpr::MultiForall {
                    binders,
                    hyps,
                    body: Box::new(body),
                });
            }
            let mut vars = Vec::new();
            while let TokenKind::Ident(_) = self.peek().kind {
                let v = self.expect_ident()?;
                if vars.contains(&v) {
                    return Err(format!("line {line}: duplicate quantified variable '{v}'"));
                }
                vars.push(v);
            }
            if vars.is_empty() {
                return Err(format!("line {line}: forall requires at least one variable"));
            }
            let domain = if self.peek().kind == TokenKind::Colon {
                self.advance();
                let dom_name = self.expect_ident()?;
                match dom_name.as_str() {
                    "Rat" => Domain::Rat,
                    "Int" => Domain::Int,
                    "Nat" => Domain::Nat,
                    other => {
                        return Err(format!(
                            "line {line}: unknown domain '{other}' (expected Rat, Int, or Nat)"
                        ));
                    }
                }
            } else {
                Domain::Rat
            };
            self.expect(TokenKind::Comma)?;
            let first = self.parse_atomic_prop()?;
            if matches!(self.peek().kind, TokenKind::Comma | TokenKind::FatArrow) {
                let mut hyps = vec![first];
                while self.peek().kind == TokenKind::Comma {
                    self.advance();
                    hyps.push(self.parse_atomic_prop()?);
                }
                self.expect(TokenKind::FatArrow)?;
                let body = self.parse_atomic_prop()?;
                Ok(PropExpr::Forall {
                    vars,
                    domain,
                    hyps,
                    body: Box::new(body),
                })
            } else {
                Ok(PropExpr::Forall {
                    vars,
                    domain,
                    hyps: Vec::new(),
                    body: Box::new(first),
                })
            }
        } else {
            self.parse_atomic_prop()
        }
    }

    fn parse_atomic_prop(&mut self) -> Result<PropExpr, String> {
        match self.peek().kind {
            TokenKind::Dvd => {
                self.advance();
                self.expect(TokenKind::LParen)?;
                let a = self.parse_expr()?;
                self.expect(TokenKind::Comma)?;
                let b = self.parse_expr()?;
                self.expect(TokenKind::RParen)?;
                Ok(PropExpr::Dvd(a, b))
            }
            TokenKind::Congruent => {
                self.advance();
                self.expect(TokenKind::LParen)?;
                let a = self.parse_expr()?;
                self.expect(TokenKind::Comma)?;
                let b = self.parse_expr()?;
                self.expect(TokenKind::Comma)?;
                let m = self.parse_expr()?;
                self.expect(TokenKind::RParen)?;
                Ok(PropExpr::Congruent(a, b, m))
            }
            TokenKind::Coprime => {
                self.advance();
                self.expect(TokenKind::LParen)?;
                let a = self.parse_expr()?;
                self.expect(TokenKind::Comma)?;
                let b = self.parse_expr()?;
                self.expect(TokenKind::RParen)?;
                Ok(PropExpr::Coprime(a, b))
            }
            TokenKind::TotallyReal => {
                self.advance();
                self.expect(TokenKind::LParen)?;
                let p = self.parse_expr()?;
                self.expect(TokenKind::RParen)?;
                Ok(PropExpr::TotallyReal(p))
            }
            TokenKind::PosDef => {
                self.advance();
                self.expect(TokenKind::LParen)?;
                let m = self.parse_expr()?;
                self.expect(TokenKind::RParen)?;
                Ok(PropExpr::PosDef(m))
            }
            TokenKind::InInterval => {
                self.advance();
                self.expect(TokenKind::LParen)?;
                let x = self.parse_expr()?;
                self.expect(TokenKind::Comma)?;
                let iv = self.parse_expr()?;
                self.expect(TokenKind::RParen)?;
                Ok(PropExpr::InInterval(x, iv))
            }
            _ => {
                let lhs = self.parse_expr()?;
                let line = self.line();
                let op = match self.peek().kind {
                    TokenKind::Eq => RelOp::Eq,
                    TokenKind::Neq => RelOp::Neq,
                    TokenKind::Lt => RelOp::Lt,
                    TokenKind::Le => RelOp::Le,
                    TokenKind::Gt => RelOp::Gt,
                    TokenKind::Ge => RelOp::Ge,
                    ref other => {
                        return Err(format!(
                            "line {line}: expected relation operator (==, !=, <, <=, >, >=), found {other:?}"
                        ));
                    }
                };
                self.advance();
                let rhs = self.parse_expr()?;
                Ok(PropExpr::Rel(op, lhs, rhs))
            }
        }
    }

    fn parse_expr_list(&mut self) -> Result<Vec<Expr>, String> {
        self.expect(TokenKind::LBracket)?;
        let mut items = Vec::new();
        if self.peek().kind != TokenKind::RBracket {
            items.push(self.parse_expr()?);
            while self.peek().kind == TokenKind::Comma {
                self.advance();
                if self.peek().kind == TokenKind::RBracket {
                    break;
                }
                items.push(self.parse_expr()?);
            }
        }
        self.expect(TokenKind::RBracket)?;
        Ok(items)
    }

    fn parse_expr(&mut self) -> Result<Expr, String> {
        self.parse_add()
    }

    fn parse_add(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_mul()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Plus => BinOp::Add,
                TokenKind::Minus => BinOp::Sub,
                _ => break,
            };
            self.advance();
            let rhs = self.parse_mul()?;
            lhs = Expr::Bin(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_unary()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Star => BinOp::Mul,
                TokenKind::Slash => BinOp::Div,
                TokenKind::Percent => BinOp::Mod,
                _ => break,
            };
            self.advance();
            let rhs = self.parse_unary()?;
            lhs = Expr::Bin(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<Expr, String> {
        if self.peek().kind == TokenKind::Minus {
            self.advance();
            let inner = self.parse_unary()?;
            return Ok(Expr::Neg(Box::new(inner)));
        }
        self.parse_pow()
    }

    fn parse_pow(&mut self) -> Result<Expr, String> {
        let base = self.parse_primary()?;
        if self.peek().kind == TokenKind::Caret {
            self.advance();
            let exp = self.parse_unary()?;
            return Ok(Expr::Bin(BinOp::Pow, Box::new(base), Box::new(exp)));
        }
        Ok(base)
    }

    fn parse_primary(&mut self) -> Result<Expr, String> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::IntLit(n) => {
                self.advance();
                Ok(Expr::IntLit(n))
            }
            TokenKind::Sum => {
                self.advance();
                self.expect(TokenKind::LParen)?;
                let var = self.expect_ident()?;
                self.expect(TokenKind::Comma)?;
                let lo = self.parse_expr()?;
                self.expect(TokenKind::Comma)?;
                let hi = self.parse_expr()?;
                self.expect(TokenKind::Comma)?;
                let body = self.parse_expr()?;
                self.expect(TokenKind::RParen)?;
                Ok(Expr::Sum {
                    var,
                    lo: Box::new(lo),
                    hi: Box::new(hi),
                    body: Box::new(body),
                })
            }
            TokenKind::Poly => {
                self.advance();
                let coeffs = self.parse_expr_list()?;
                Ok(Expr::PolyLit(coeffs))
            }
            TokenKind::Mat => {
                self.advance();
                self.expect(TokenKind::LBracket)?;
                let mut rows = Vec::new();
                if self.peek().kind != TokenKind::RBracket {
                    rows.push(self.parse_expr_list()?);
                    while self.peek().kind == TokenKind::Comma {
                        self.advance();
                        if self.peek().kind == TokenKind::RBracket {
                            break;
                        }
                        rows.push(self.parse_expr_list()?);
                    }
                }
                self.expect(TokenKind::RBracket)?;
                Ok(Expr::MatLit(rows))
            }
            TokenKind::Ident(name) => {
                self.advance();
                if self.peek().kind == TokenKind::LParen {
                    self.advance();
                    let mut args = Vec::new();
                    if self.peek().kind != TokenKind::RParen {
                        args.push(self.parse_expr()?);
                        while self.peek().kind == TokenKind::Comma {
                            self.advance();
                            args.push(self.parse_expr()?);
                        }
                    }
                    self.expect(TokenKind::RParen)?;
                    Ok(Expr::Call(name, args))
                } else {
                    Ok(Expr::Var(name))
                }
            }
            TokenKind::LParen => {
                self.advance();
                let inner = self.parse_expr()?;
                self.expect(TokenKind::RParen)?;
                Ok(inner)
            }
            TokenKind::Pipe => {
                self.advance();
                let inner = self.parse_expr()?;
                self.expect(TokenKind::Pipe)?;
                Ok(Expr::Abs(Box::new(inner)))
            }
            other => Err(format!(
                "line {}: expected expression, found {:?}",
                tok.line, other
            )),
        }
    }
}

pub fn parse_module(src: &str) -> Result<Module, String> {
    let tokens = tokenize(src)?;
    let mut parser = Parser::new(tokens);
    parser.parse_module()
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
    fn splitmix64_mph_mutation_fuzz_no_panic() {
        let mut rng = SplitMix64(0x4D50_4820_2026_1212);
        let seeds = [
            "module Demo\nimport Core\nlet x = 2 + 3 * 4\ntheorem t : 1 + 1 == 2 by ring\n",
            "module Poly\nlet p = poly[1, 0, -1]\nlet m = mat[[1, 2], [3, 4]]\nlet s = sum(k, 1, 5, k * k)\n",
        ];
        let alphabet: &[u8] = b"abcdefghijklmnopqrstuvwxyz0123456789+-*/=<>!()[]{},:;| \t\n\"#";
        for i in 0..500usize {
            let mut buf = seeds[i % seeds.len()].as_bytes().to_vec();
            let ops = (rng.next() % 8) as usize + 1;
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
                let _ = parse_module(s);
            }
        }
    }
}

