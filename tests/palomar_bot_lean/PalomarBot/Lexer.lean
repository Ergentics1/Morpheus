-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

/-!
# Morpheus Palomar & TauCeti Pure Lean 4.36.0 Token-Aware Lexer

Total, linear-time (`0 partial`, `0 unsafe`), kernel-reducible Lean 4 lexer
tracking nested `/- ... -/` block comments, `-- ...` line comments, `"..."`
string literals (with `\"` and `\\` escapes), `r#+"..."#+` raw string literals,
and `/-! ... -/` module docstrings. Preserves `\n` across stripped comments and
strings so line numbers remain exact.
-/

@[expose] public section

namespace MorpheusPalomarBot

/-- Pure `List Char` primitives (100% kernel-reducible, zero opaque `ByteArray` slices). -/
def isPrefixChars : List Char → List Char → Bool
  | [], _ => true
  | _, [] => false
  | p :: ps, s :: ss => p == s && isPrefixChars ps ss

def isSuffixChars (sfx xs : List Char) : Bool :=
  isPrefixChars sfx.reverse xs.reverse

def containsChars (needle : List Char) : List Char → Bool
  | [] => needle.isEmpty
  | s :: ss => isPrefixChars needle (s :: ss) || containsChars needle ss

def containsSubstr (haystack needle : String) : Bool :=
  containsChars needle.toList haystack.toList

def startsWithStr (s pfx : String) : Bool :=
  isPrefixChars pfx.toList s.toList

def endsWithStr (s sfx : String) : Bool :=
  isPrefixChars sfx.toList.reverse s.toList.reverse

def isWsChar (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n'

def dropWsLeft : List Char → List Char
  | [] => []
  | c :: cs => if isWsChar c then dropWsLeft cs else c :: cs

def trimChars (cs : List Char) : List Char :=
  (dropWsLeft (dropWsLeft cs).reverse).reverse

def trimLine (s : String) : String :=
  String.ofList (trimChars s.toList)

def splitCharList (sep : Char) (cs : List Char) : List (List Char) :=
  let rec go (rem cur : List Char) (acc : List (List Char)) : List (List Char) :=
    match rem with
    | [] => (cur.reverse :: acc).reverse
    | c :: rest =>
      if c == sep then
        go rest [] (cur.reverse :: acc)
      else
        go rest (c :: cur) acc
  go cs [] []

def splitLines (s : String) : List String :=
  (splitCharList '\n' s.toList).map String.ofList

def takeBeforeChars (pat : List Char) : List Char → List Char
  | [] => []
  | c :: cs => if isPrefixChars pat (c :: cs) then [] else c :: takeBeforeChars pat cs

def isIdentChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') ||
  ('0' ≤ c && c ≤ '9') || c == '_' || c == '\''

def extractIdentChars : List Char → List Char
  | [] => []
  | c :: cs => if isIdentChar c then c :: extractIdentChars cs else []

def containsWordChars (needle : List Char) (hay : List Char) : Bool :=
  let rec go (prevIdent : Bool) : List Char → Bool
    | [] => false
    | c :: cs =>
      let here :=
        if !prevIdent && isPrefixChars needle (c :: cs) then
          match (c :: cs).drop needle.length with
          | [] => true
          | next :: _ => !isIdentChar next
        else
          false
      here || go (isIdentChar c) cs
  go false hay

def containsWord (haystack needle : String) : Bool :=
  containsWordChars needle.toList haystack.toList

/-- Strip single-line `--` comments using pure `List Char` recursion. -/
def stripDashDash : List Char → List Char
  | [] => []
  | '-' :: '-' :: _ => []
  | c :: cs => c :: stripDashDash cs

def stripLineComment (line : String) : String :=
  String.ofList (stripDashDash line.toList)

def isHexLower (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

def is40Hex (s : String) : Bool :=
  let cs := s.toList
  cs.length == 40 && cs.all isHexLower

def isForbiddenUnicode (c : Char) : Bool :=
  let n := c.toNat
  (0x202A ≤ n && n ≤ 0x202E) ||
  (0x2066 ≤ n && n ≤ 0x2069) ||
  (0x200B ≤ n && n ≤ 0x200D) ||
  n == 0xFEFF

/-- Pure 64-bit FNV-1a receipt over `Char.toNat` (kernel-reducible). -/
def fnv1a64 (s : String) : UInt64 :=
  s.toList.foldl
    (fun h c => (h ^^^ UInt64.ofNat (c.toNat % 256)) * 0x00000100000001B3)
    0xCBF29CE484222325

def hexDigit (n : UInt64) : Char :=
  match n.toNat % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

def toHex64 (x : UInt64) : String :=
  let rec go (k : Nat) (acc : List Char) : String :=
    match k with
    | 0 => String.ofList acc
    | k' + 1 =>
      let shift : UInt64 := UInt64.ofNat (4 * (15 - k'))
      let d := hexDigit ((x >>> shift) &&& 0xF)
      go k' (d :: acc)
  go 16 []

/-- Lexer mode for the total, linear-time Lean 4 state machine. -/
inductive LexState where
  | code (prevIdent : Bool)
  | line
  | str
  | rawStr (hashes : Nat)
  | block (depth : Nat)
  deriving Repr, DecidableEq

/-- Count leading `#` delimiters in a raw-string opener `r#+"`. -/
def countLeadingHashes : List Char → Nat × List Char
  | '#' :: rest =>
    let (k, tail) := countLeadingHashes rest
    (k + 1, tail)
  | rem => (0, rem)

/-- Match `k` consecutive `#` delimiters after a raw-string closing `"`. -/
def dropPrefixHashes : Nat → List Char → Option (List Char)
  | 0, rem => some rem
  | k + 1, '#' :: rest => dropPrefixHashes k rest
  | _ + 1, _ => none

/-- Canonical 3-language (Lean 4 / Rust / Python) linear-time state-machine lexer.
    Strips nested block comments, line comments, double-quoted string literals, and
    Lean 4 `r#+"..."#+` raw string literals (emitting `""` and preserving `\n` so
    physical line counts match and `r#"\"#` never desynchronizes string state). -/
def stripLeanCommentsAndStringsChars (cs : List Char) : List Char :=
  let rec go (fuel : Nat) (st : LexState) (rem acc : List Char) : List Char :=
    match fuel with
    | 0 => acc.reverse
    | fuel' + 1 =>
      match st, rem with
      | _, [] => acc.reverse
      | .line, '\n' :: rest => go fuel' (.code false) rest ('\n' :: acc)
      | .line, _ :: rest => go fuel' .line rest acc
      | .block d, '/' :: '-' :: rest => go fuel' (.block (d + 1)) rest acc
      | .block d, '-' :: '/' :: rest =>
        if d ≤ 1 then go fuel' (.code false) rest acc else go fuel' (.block (d - 1)) rest acc
      | .block d, '\n' :: rest => go fuel' (.block d) rest ('\n' :: acc)
      | .block d, _ :: rest => go fuel' (.block d) rest acc
      | .str, '\\' :: '\n' :: rest => go fuel' .str rest ('\n' :: acc)
      | .str, '\\' :: _ :: rest => go fuel' .str rest acc
      | .str, '\\' :: [] => acc.reverse
      | .str, '"' :: rest => go fuel' (.code false) rest ('"' :: acc)
      | .str, '\n' :: rest => go fuel' .str rest ('\n' :: acc)
      | .str, _ :: rest => go fuel' .str rest acc
      | .rawStr k, '"' :: rest =>
        match dropPrefixHashes k rest with
        | some afterClose => go fuel' (.code false) afterClose ('"' :: acc)
        | none => go fuel' (.rawStr k) rest acc
      | .rawStr k, '\n' :: rest => go fuel' (.rawStr k) rest ('\n' :: acc)
      | .rawStr k, _ :: rest => go fuel' (.rawStr k) rest acc
      | .code _, '/' :: '-' :: rest => go fuel' (.block 1) rest acc
      | .code _, '-' :: '-' :: rest => go fuel' .line rest acc
      | .code _, '"' :: rest => go fuel' .str rest ('"' :: acc)
      | .code false, 'r' :: '#' :: rest =>
        let (more, afterHashes) := countLeadingHashes rest
        match afterHashes with
        | '"' :: afterQuote => go fuel' (.rawStr (more + 1)) afterQuote ('"' :: acc)
        | _ => go fuel' (.code true) ('#' :: rest) ('r' :: acc)
      | .code _, c :: rest => go fuel' (.code (isIdentChar c)) rest (c :: acc)
  go (cs.length + 1) (.code false) cs []

def stripLeanCommentsAndStrings (src : String) : String :=
  String.ofList (stripLeanCommentsAndStringsChars src.toList)

/-- Strip comments and string contents while preserving newlines. -/
def stripLeanCommentsChars (cs : List Char) : List Char :=
  stripLeanCommentsAndStringsChars cs

def stripLeanComments (src : String) : String :=
  stripLeanCommentsAndStrings src

/-- Extract all module docstring bodies (respecting nested block comments and ignoring
    delimiters inside line comments and double-quoted string literals). -/
def extractModuleDocstringsChars (cs : List Char) : List Char :=
  let rec go (depth : Nat) (justOpened inModDoc inLine inStr : Bool) (rem acc : List Char) : List Char :=
    match rem with
    | [] => acc.reverse
    | [c] =>
      if depth > 0 && inModDoc then (c :: acc).reverse else acc.reverse
    | c1 :: c2 :: rest =>
      if inLine then
        if c1 == '\n' then go 0 false false false false (c2 :: rest) acc
        else go 0 false false true false (c2 :: rest) acc
      else if justOpened then
        if c1 == '!' then
          go depth false true false false (c2 :: rest) acc
        else if c1 == '-' && c2 == '/' then
          go 0 false false false false rest acc
        else
          go depth false false false false (c2 :: rest) acc
      else if depth > 0 then
        if c1 == '/' && c2 == '-' then
          let acc' := if inModDoc then '-' :: '/' :: acc else acc
          go (depth + 1) false inModDoc false false rest acc'
        else if c1 == '-' && c2 == '/' then
          if depth == 1 then
            let acc' := if inModDoc then '\n' :: acc else acc
            go 0 false false false false rest acc'
          else
            let acc' := if inModDoc then '/' :: '-' :: acc else acc
            go (depth - 1) false inModDoc false false rest acc'
        else
          let acc' := if inModDoc then c1 :: acc else acc
          go depth false inModDoc false false (c2 :: rest) acc'
      else if inStr then
        if c1 == '\\' then go 0 false false false true rest acc
        else if c1 == '"' then go 0 false false false false (c2 :: rest) acc
        else go 0 false false false true (c2 :: rest) acc
      else
        if c1 == '/' && c2 == '-' then go 1 true false false false rest acc
        else if c1 == '-' && c2 == '-' then go 0 false false true false rest acc
        else if c1 == '"' then go 0 false false false true (c2 :: rest) acc
        else go 0 false false false false (c2 :: rest) acc
  go 0 false false false false cs []

def extractModuleDocstrings (src : String) : String :=
  String.ofList (extractModuleDocstringsChars src.toList)

/-- Scan for double-quotes `"` inside `--` line comments (TauCeti conservative lexer guard). -/
def hasNoDoubleQuoteInLineComments (src : String) : Bool :=
  let rec go (depth : Nat) (inLine inStr : Bool) : List Char → Bool
    | [] => true
    | [c] => !(inLine && c == '"')
    | c1 :: c2 :: rest =>
      if inLine then
        if c1 == '\n' then go 0 false false (c2 :: rest)
        else if c1 == '"' then false
        else go 0 true false (c2 :: rest)
      else if depth > 0 then
        if c1 == '/' && c2 == '-' then go (depth + 1) false false rest
        else if c1 == '-' && c2 == '/' then go (depth - 1) false false rest
        else go depth false false (c2 :: rest)
      else if inStr then
        if c1 == '\\' then go 0 false true rest
        else if c1 == '"' then go 0 false false (c2 :: rest)
        else go 0 false true (c2 :: rest)
      else
        if c1 == '/' && c2 == '-' then go 1 false false rest
        else if c1 == '-' && c2 == '-' then go 0 true false rest
        else if c1 == '"' then go 0 false true (c2 :: rest)
        else go 0 false false (c2 :: rest)
  go 0 false false src.toList

/-- Structured audit report returned by `auditPackage` and `auditTauCetiRun`. -/
structure AuditReport where
  pkgName : String
  passed : Bool
  errors : List String
  receipt : UInt64
  deriving Repr, DecidableEq

/-- L01: First non-blank, non-comment line is `module`. -/
def hasModuleHeader (src : String) : Bool :=
  let rec firstCode : List String → Bool
    | [] => false
    | l :: ls =>
      let t := trimLine l
      if t == "" || startsWithStr t "--" then firstCode ls
      else t == "module"
  firstCode (splitLines src)

/-- Kernel-bypass tokens forbidden in Challenge.lean, Solution.lean, and Audit.lean (L25). -/
def kernelBypassTokens : List String :=
  [ "sor" ++ "ryAx"
  , "ad" ++ "mit"
  , "native_" ++ "decide"
  , "un" ++ "safe"
  , "ax" ++ "iom"
  , "par" ++ "tial"
  , "ex" ++ "tern"
  , "implemented_" ++ "by"
  , "cs" ++ "imp"
  , "skip" ++ "KernelTC"
  , "byAs" ++ "Sorry"
  , "lc" ++ "Proof"
  , "lc" ++ "Erased"
  , "lc" ++ "Unreachable"
  , "lc" ++ "Any"
  , "unsafe" ++ "Cast"
  , "unsafe" ++ "IO"
  , "unsafe" ++ "BaseIO"
  , "unsafe" ++ "EIO"
  , "reallyUnsafe" ++ "PtrEq"
  , "ofReduce" ++ "Bool"
  , "ofReduce" ++ "Nat"
  , "trust" ++ "Compiler"
  , "load" ++ "Dynlib"
  , "import" ++ "Modules" ]

/-- Constructed pattern lists (avoids literal forbidden tokens in bot source). -/
def forbiddenKernelTokens : List String :=
  ("sor" ++ "ry") :: kernelBypassTokens

def forbiddenTauCetiTokens : List String :=
  [ "#" ++ "eval"
  , "run_" ++ "cmd"
  , "init" ++ "ialize"
  , "I" ++ "O.Process"
  , "I" ++ "O.FS"
  , "System." ++ "FilePath"
  , "Lean." ++ "Elab"
  , "Lean.Meta." ++ "reduce" ]

/-- L03: Zero forbidden kernel tokens outside Lean comments & strings. -/
def hasNoForbiddenKernelTokens (src : String) : Bool :=
  let code := stripLeanCommentsAndStrings src
  forbiddenKernelTokens.all fun tok => !containsWord code tok

/-- L25: Zero kernel-bypass escapes (even in Challenge.lean where sorry stubs are allowed). -/
def hasNoKernelBypassTokens (src : String) : Bool :=
  let code := stripLeanCommentsAndStrings src
  kernelBypassTokens.all fun tok => !containsWord code tok

/-- L28: Reject Lean 4.36.0 module-encapsulation & compile-time meta import escapes
    (`import all ...`, `public import all ...`, `meta import ...`, `public meta import ...`). -/
def isForbiddenModuleImportLine (line : String) : Bool :=
  let t := trimLine line
  startsWithStr t ("import " ++ "all ") ||
  startsWithStr t ("public import " ++ "all ") ||
  startsWithStr t ("meta " ++ "import ") ||
  startsWithStr t ("public meta " ++ "import ")

def hasNoModuleImportEscapes (src : String) : Bool :=
  let code := stripLeanCommentsAndStrings src
  (splitLines code).all fun l => !isForbiddenModuleImportLine l

/-- L04: Zero TauCeti IO/metaprogramming tokens outside Lean comments & strings. -/
def hasNoTauCetiIoMeta (src : String) : Bool :=
  let code := stripLeanCommentsAndStrings src
  forbiddenTauCetiTokens.all fun tok => !containsSubstr code tok

/-- L09: Zero Unicode bidi overrides or zero-width smuggling characters. -/
def hasNoBidiOrZeroWidth (src : String) : Bool :=
  src.toList.all fun c => !isForbiddenUnicode c

end MorpheusPalomarBot
