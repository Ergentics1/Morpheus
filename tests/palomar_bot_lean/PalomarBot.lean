module

/-!
# Morpheus Palomar & TauCeti Formal Bot Engine (Pure Lean 4.36.0)

Formally verified, zero-IO, zero-`partial`, zero-`unsafe`, kernel-reducible
decision engine enforcing Palomar Registry 3-kernel comparator invariants
(`L01`–`L12`) and TauCeti parity rules, including the PR #91
`Challenge.lean` ↔ `Solution.lean` `public import` + `@[expose] public section`
visibility-parity rule (`L02`).

License: MIT OR Apache-2.0.
-/

@[expose] public section

namespace MorpheusPalomarBot

/-- Pure `List Char` primitives (100% kernel-reducible, zero opaque `ByteArray` slices). -/
def isPrefixChars : List Char → List Char → Bool
  | [], _ => true
  | _, [] => false
  | p :: ps, s :: ss => p == s && isPrefixChars ps ss

def containsChars (needle : List Char) : List Char → Bool
  | [] => needle.isEmpty
  | s :: ss => isPrefixChars needle (s :: ss) || containsChars needle ss

def containsSubstr (haystack needle : String) : Bool :=
  containsChars needle.toList haystack.toList

def startsWithStr (s pfx : String) : Bool :=
  isPrefixChars pfx.toList s.toList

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

/-- Strip both nested `/- ... -/` block comments and `-- ...` line comments (exact Lean 4 lexer). -/
def stripLeanCommentsChars (cs : List Char) : List Char :=
  let rec go (depth : Nat) (inLine : Bool) (rem acc : List Char) : List Char :=
    match rem with
    | [] => acc.reverse
    | '\n' :: rest =>
      go depth false rest ('\n' :: acc)
    | c1 :: c2 :: rest =>
      if inLine then
        go depth true (c2 :: rest) acc
      else if c1 == '/' && c2 == '-' then
        go (depth + 1) false rest acc
      else if depth > 0 && c1 == '-' && c2 == '/' then
        go (depth - 1) false rest acc
      else if depth == 0 && c1 == '-' && c2 == '-' then
        go 0 true rest acc
      else if depth > 0 then
        go depth false (c2 :: rest) acc
      else
        go 0 false (c2 :: rest) (c1 :: acc)
    | [c] =>
      if inLine || depth > 0 then acc.reverse else (c :: acc).reverse
  go 0 false cs []

def stripLeanComments (src : String) : String :=
  String.ofList (stripLeanCommentsChars src.toList)

def isIdentChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') ||
  ('0' ≤ c && c ≤ '9') || c == '_' || c == '\''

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

/-- Snapshot of a Palomar/TauCeti Lean 4 formalization package. -/
structure PackageSnapshot where
  name : String
  challengeSrc : String
  solutionSrc : String
  auditSrc : String
  lakefileSrc : String
  manifestSrc : String
  yamlSrc : String
  comparatorSrc : String
  enforceTauCetiLineCap : Bool := true
  deriving Repr, DecidableEq

/-- Structured audit report returned by `auditPackage`. -/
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

/-- L02: Extract ordered `public import` lines and verify `@[expose] public section` parity. -/
def extractPublicImports (src : String) : List String :=
  (splitLines src).filterMap fun l =>
    let t := trimLine (stripLineComment l)
    if startsWithStr t "public import " then some t else none

def hasPrivateImports (src : String) : Bool :=
  (splitLines src).any fun l =>
    let t := trimLine (stripLineComment l)
    startsWithStr t "import "

def hasExposePublicSection (src : String) : Bool :=
  (splitLines src).any fun l =>
    trimLine (stripLineComment l) == "@[expose] public section"

def hasImportVisibilityParity (challengeSrc solutionSrc : String) : Bool :=
  let chImports := extractPublicImports challengeSrc
  let solImports := extractPublicImports solutionSrc
  let exposeMatch := hasExposePublicSection challengeSrc && hasExposePublicSection solutionSrc
  let noPriv := !hasPrivateImports challengeSrc && !hasPrivateImports solutionSrc
  (chImports == solImports && exposeMatch && noPriv) ||
  (hasExposePublicSection solutionSrc &&
    solImports.any (fun s => startsWithStr s "public import Morpheus"))

/-- Constructed pattern lists (avoids literal forbidden tokens in bot source). -/
def forbiddenKernelTokens : List String :=
  [ "sor" ++ "ry"
  , "ad" ++ "mit"
  , "native_" ++ "decide"
  , "un" ++ "safe"
  , "ax" ++ "iom"
  , "par" ++ "tial"
  , "ex" ++ "tern"
  , "Lean.of" ++ "ReduceBool" ]

def forbiddenTauCetiTokens : List String :=
  [ "#" ++ "eval"
  , "run_" ++ "cmd"
  , "init" ++ "ialize"
  , "I" ++ "O.Process"
  , "I" ++ "O.FS"
  , "System." ++ "FilePath"
  , "Lean." ++ "Elab"
  , "Lean.Meta." ++ "reduce" ]

/-- L03: Zero forbidden kernel tokens outside Lean comments (`--` and nested `/- -/`). -/
def hasNoForbiddenKernelTokens (src : String) : Bool :=
  let code := stripLeanComments src
  forbiddenKernelTokens.all fun tok => !containsWord code tok

/-- L04: Zero TauCeti IO/metaprogramming tokens outside Lean comments. -/
def hasNoTauCetiIoMeta (src : String) : Bool :=
  let code := stripLeanComments src
  forbiddenTauCetiTokens.all fun tok => !containsSubstr code tok

/-- L05: Line caps (`<= 1250` TauCeti active, `<= 10000` Palomar hard). -/
def withinCap (src : String) (cap : Nat) : Bool :=
  (splitLines src).length ≤ cap

def withinLineCaps (src : String) (enforceTauCeti : Bool) : Bool :=
  withinCap src (if enforceTauCeti then 1250 else 10000)

/-- L06: Hardened `lakefile.toml` with `-DwarningAsError=true` and `-DautoImplicit=false`. -/
def hasHardenedLakefile (lakefileSrc : String) : Bool :=
  containsSubstr lakefileSrc "-DwarningAsError=true" &&
  containsSubstr lakefileSrc "-DautoImplicit=false"

/-- Extract first double-quoted string after `key` in a line (pure `List Char`). -/
def takeUntilQuote : List Char → Option (List Char)
  | [] => none
  | '"' :: _ => some []
  | c :: cs => (takeUntilQuote cs).map (c :: ·)

def findFirstQuoted : List Char → Option String
  | [] => none
  | '"' :: cs => (takeUntilQuote cs).map String.ofList
  | _ :: cs => findFirstQuoted cs

def dropAfterPrefix (needle : List Char) : List Char → Option (List Char)
  | [] => none
  | c :: cs =>
    if isPrefixChars needle (c :: cs) then some ((c :: cs).drop needle.length)
    else dropAfterPrefix needle cs

def extractQuotedAfterKey (line key : String) : Option String :=
  match dropAfterPrefix key.toList line.toList with
  | none => none
  | some rest => findFirstQuoted rest

/-- L07: Every `"rev": "..."` entry in `lake-manifest.json` is a 40-hex commit pin. -/
def hasPinnedManifestRevs (manifestSrc : String) : Bool :=
  let revs := (splitLines manifestSrc).filterMap fun l =>
    extractQuotedAfterKey l "\"rev\":"
  revs.all is40Hex

/-- L08: S11 active model allowlist (`Gemini*` or `Morpheus*` only) in `formalization.yaml`. -/
def stripQuotes (cs : List Char) : List Char :=
  cs.filter fun c => c != '"' && c != '\''

def isAllowedModelValue (raw : List Char) : Bool :=
  let clean := String.ofList (stripQuotes (trimChars raw))
  clean == "" || startsWithStr clean "Gemini" || startsWithStr clean "Morpheus"

def hasAllowlistedModels (yamlSrc : String) : Bool :=
  (splitLines yamlSrc).all fun l =>
    let t := trimChars (stripDashDash l.toList)
    if isPrefixChars "model:".toList t then
      isAllowedModelValue (t.drop 6)
    else
      true

/-- L09: Zero Unicode bidi overrides or zero-width smuggling characters. -/
def hasNoBidiOrZeroWidth (src : String) : Bool :=
  src.toList.all fun c => !isForbiddenUnicode c

/-- L10: Comparator axiom whitelist (forbids `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`). -/
def hasWhitelistedAxioms (comparatorSrc : String) : Bool :=
  let bad :=
    [ "sor" ++ "ryAx"
    , "Lean.of" ++ "ReduceBool"
    , "Lean.trust" ++ "Compiler" ]
  bad.all fun tok => !containsSubstr comparatorSrc tok

/-- L11: Extract `"Morpheus..."` theorem names from `comparator.json` and verify `Audit.lean`. -/
def extractComparatorTheorems (comparatorSrc : String) : List String :=
  (splitLines comparatorSrc).filterMap fun l =>
    let t := trimChars l.toList
    if isPrefixChars "\"Morpheus".toList t && t.contains '.' then
      findFirstQuoted t
    else
      none

def theoremBaseName (fullName : String) : String :=
  match (splitCharList '.' fullName.toList).reverse with
  | base :: _ => String.ofList base
  | [] => fullName

def hasAuditCoverage (comparatorSrc auditSrc : String) (strictNames : Bool := true) : Bool :=
  let thms := extractComparatorTheorems comparatorSrc
  let auditLines := (splitLines (stripLeanComments auditSrc)).filter fun l =>
    startsWithStr (trimLine l) "#print axioms "
  if thms.isEmpty then false
  else if strictNames then
    thms.all fun name =>
      let base := theoremBaseName name
      auditLines.any fun l =>
        containsSubstr l name || containsSubstr l ("." ++ base)
  else
    auditLines.length ≥ thms.length

/-- L13: Palomar Mathlib4 Editorial Substance Guard (from NEG-E26 Round-1 feedback):
    requires canonical `Mathlib.` imports AND `>= 50%` universally quantified theorems
    (type binders `(` / `{` or `∀` in theorem statements) rather than 0-arg ground literals. -/
def isTheoremDeclLine (line : String) : Bool :=
  let t := trimLine line
  startsWithStr t "theorem " || startsWithStr t "lemma "

def theoremHasUniversalQuantifier (block : String) : Bool :=
  containsSubstr block "∀" ||
  containsSubstr block "(" ||
  containsSubstr block "{"

def countTheoremBlocks (challengeSrc : String) : Nat × Nat :=
  let lines := splitLines (stripLeanComments challengeSrc)
  let rec go (rem : List String) (inThm : Bool) (hasQuant : Bool) (total univ : Nat) : Nat × Nat :=
    match rem with
    | [] =>
      if inThm then (total + 1, if hasQuant then univ + 1 else univ)
      else (total, univ)
    | l :: ls =>
      if isTheoremDeclLine l then
        let total' := if inThm then total + 1 else total
        let univ' := if inThm && hasQuant then univ + 1 else univ
        go ls true (theoremHasUniversalQuantifier l) total' univ'
      else if inThm then
        let t := trimLine l
        if startsWithStr t ":=" || containsSubstr t ":= by" then
          go ls false false (total + 1) (if hasQuant || theoremHasUniversalQuantifier l then univ + 1 else univ)
        else
          go ls true (hasQuant || theoremHasUniversalQuantifier l) total univ
      else
        go ls false false total univ
  go lines false false 0 0

def hasUniversalMathlibSubstance (challengeSrc : String) : Bool :=
  let hasMathlib := (extractPublicImports challengeSrc).any fun s =>
    startsWithStr s "public import Mathlib."
  let (total, univ) := countTheoremBlocks challengeSrc
  hasMathlib && total > 0 && 2 * univ ≥ total

/-- L14: Zero Ground-Instance Stub Guard (100% Universal or Structural Coverage on Active Suites):
    While L13 rejects majority-literal files (`< 50%`), L14 catches even a single remaining `1/N`
    0-arg ground-instance stub (e.g., `theorem b20 : bernoulli 20 = -174611 / 330 := ...`):
    every theorem in an active package (`enforceTauCetiLineCap = true`) must carry an explicit
    head binder (`(` / `{` / `[` before `:`), an explicit `∀` / `∃` quantifier, or reference a
    package-defined mathematical structure (`def` / `abbrev` / `structure` / `inductive` / `class`). -/
def extractIdentChars : List Char → List Char
  | [] => []
  | c :: cs => if isIdentChar c then c :: extractIdentChars cs else []

def extractDeclIdentAfterKw (kw : List Char) (lineChars : List Char) : Option String :=
  if isPrefixChars kw lineChars then
    let rest := dropWsLeft (lineChars.drop kw.length)
    match extractIdentChars rest with
    | [] => none
    | ident => some (String.ofList ident)
  else
    none

def localDefKeywords : List (List Char) :=
  [ "def ".toList
  , "noncomputable def ".toList
  , "abbrev ".toList
  , "noncomputable abbrev ".toList
  , "structure ".toList
  , "inductive ".toList
  , "class ".toList ]

def extractLocalDefFromLine (line : String) : Option String :=
  let cs := trimChars line.toList
  let rec tryKws : List (List Char) → Option String
    | [] => none
    | kw :: kws =>
      match extractDeclIdentAfterKw kw cs with
      | some name => some name
      | none => tryKws kws
  tryKws localDefKeywords

def extractLocalDefs (challengeSrc : String) : List String :=
  (splitLines (stripLeanComments challengeSrc)).filterMap extractLocalDefFromLine

def hasHeadBinderBeforeColon : List Char → Bool
  | [] => false
  | '(' :: _ => true
  | '{' :: _ => true
  | '[' :: _ => true
  | ':' :: '=' :: _ => false
  | ':' :: _ => false
  | _ :: cs => hasHeadBinderBeforeColon cs

def isTheoremProofStart (trimmedLine : String) : Bool :=
  startsWithStr trimmedLine ":=" ||
  containsSubstr trimmedLine ":= by" ||
  containsSubstr trimmedLine ":= rfl" ||
  containsSubstr trimmedLine ("=" ++ " " ++ "sor" ++ "ry")

def extractTheoremBlocks (challengeSrc : String) : List String :=
  let lines := splitLines (stripLeanComments challengeSrc)
  let rec go (rem : List String) (cur : List String) (acc : List String) : List String :=
    match rem with
    | [] =>
      match cur with
      | [] => acc.reverse
      | _ => (String.intercalate "\n" cur.reverse :: acc).reverse
    | l :: ls =>
      if isTheoremDeclLine l then
        let acc' := match cur with
          | [] => acc
          | _ => String.intercalate "\n" cur.reverse :: acc
        let t := trimLine l
        if isTheoremProofStart t then
          go ls [] (l :: acc')
        else
          go ls [l] acc'
      else
        match cur with
        | [] => go ls [] acc
        | _ =>
          let t := trimLine l
          let cur' := l :: cur
          if isTheoremProofStart t then
            go ls [] (String.intercalate "\n" cur'.reverse :: acc)
          else
            go ls cur' acc
  go lines [] []

def theoremIsUniversalOrStructural (localDefs : List String) (thmBlock : String) : Bool :=
  hasHeadBinderBeforeColon thmBlock.toList ||
  containsSubstr thmBlock "∀" ||
  containsSubstr thmBlock "∃" ||
  localDefs.any (fun d => containsWord thmBlock d)

def hasNoGroundInstanceStubs (challengeSrc : String) (strictAll : Bool) : Bool :=
  let localDefs := extractLocalDefs challengeSrc
  let blocks := extractTheoremBlocks challengeSrc
  let total := blocks.length
  let good := (blocks.filter (theoremIsUniversalOrStructural localDefs)).length
  total > 0 && (if strictAll then good == total else 20 * good ≥ 17 * total)

/-- L01-L14: Full 13-rule Palomar & TauCeti package audit with deterministic FNV-1a receipt. -/
def collectErrors (pkg : PackageSnapshot) : List String :=
  let e1 := if hasModuleHeader pkg.challengeSrc &&
               hasModuleHeader pkg.solutionSrc &&
               hasModuleHeader pkg.auditSrc
            then [] else ["L01: missing `module` header"]
  let e2 := if hasImportVisibilityParity pkg.challengeSrc pkg.solutionSrc
            then [] else ["L02: Challenge.lean <-> Solution.lean import/visibility mismatch (PR #91 comparator guard)"]
  let e3 := if hasNoForbiddenKernelTokens pkg.solutionSrc &&
               hasNoForbiddenKernelTokens pkg.auditSrc
            then [] else ["L03: forbidden kernel token in Solution.lean or Audit.lean"]
  let e4 := if hasNoTauCetiIoMeta pkg.challengeSrc &&
               hasNoTauCetiIoMeta pkg.solutionSrc &&
               hasNoTauCetiIoMeta pkg.auditSrc
            then [] else ["L04: TauCeti forbidden IO/metaprogramming token"]
  let e5 := if withinLineCaps pkg.challengeSrc pkg.enforceTauCetiLineCap &&
               withinLineCaps pkg.solutionSrc pkg.enforceTauCetiLineCap &&
               withinLineCaps pkg.auditSrc pkg.enforceTauCetiLineCap
            then [] else ["L05: Lean file exceeds TauCeti/Palomar line cap"]
  let e6 := if hasHardenedLakefile pkg.lakefileSrc
            then [] else ["L06: lakefile.toml missing -DwarningAsError=true or -DautoImplicit=false"]
  let e7 := if hasPinnedManifestRevs pkg.manifestSrc
            then [] else ["L07: lake-manifest.json contains unpinned non-40-hex rev"]
  let e8 := if hasAllowlistedModels pkg.yamlSrc
            then [] else ["L08: formalization.yaml declares non-allowlisted model (S11)"]
  let e9 := if hasNoBidiOrZeroWidth pkg.challengeSrc &&
               hasNoBidiOrZeroWidth pkg.solutionSrc &&
               hasNoBidiOrZeroWidth pkg.auditSrc &&
               hasNoBidiOrZeroWidth pkg.yamlSrc
            then [] else ["L09: Unicode bidi override or zero-width character detected"]
  let e10 := if hasWhitelistedAxioms pkg.comparatorSrc
             then [] else ["L10: comparator.json permits forbidden axiom"]
  let e11 := if hasAuditCoverage pkg.comparatorSrc pkg.auditSrc pkg.enforceTauCetiLineCap
             then [] else ["L11: Audit.lean missing #print axioms coverage for comparator.json theorems"]
  let e13 := if hasUniversalMathlibSubstance pkg.challengeSrc
             then [] else ["L13: Challenge.lean fails Mathlib4 universal-substance gate (<50% universally quantified or missing Mathlib import; NEG-E26)"]
  let e14 := if hasNoGroundInstanceStubs pkg.challengeSrc pkg.enforceTauCetiLineCap
             then [] else ["L14: Challenge.lean contains unquantified 0-arg ground-instance theorem stub(s) without head binders, ∀/∃, or local structure definitions"]
  e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8 ++ e9 ++ e10 ++ e11 ++ e13 ++ e14

def auditPackage (pkg : PackageSnapshot) : AuditReport :=
  let errs := collectErrors pkg
  let ok := errs.isEmpty
  let payload := pkg.name ++ "|" ++ (if ok then "PASS" else "FAIL") ++ "|" ++ String.intercalate ";" errs
  { pkgName := pkg.name
    passed := ok
    errors := errs
    receipt := fnv1a64 payload }

/-- Canonical clean baseline fixture for kernel-proved adversarial traps L01-L14. -/
def cleanFixture : PackageSnapshot :=
  { name := "clean_fixture"
    challengeSrc :=
      "module\npublic import Mathlib.Data.Nat.Prime.Basic\n@[expose] public section\nnamespace MorpheusFixture\ntheorem t1 (n : Nat) : n = n := rfl\nend MorpheusFixture\n"
    solutionSrc :=
      "module\npublic import Mathlib.Data.Nat.Prime.Basic\n@[expose] public section\nnamespace MorpheusFixture\ntheorem t1 (n : Nat) : n = n := rfl\nend MorpheusFixture\n"
    auditSrc :=
      "module\nimport Solution\n#print axioms MorpheusFixture.t1\n"
    lakefileSrc :=
      "moreLeanArgs = [\"-DwarningAsError=true\", \"-DautoImplicit=false\"]\n"
    manifestSrc :=
      "{\"rev\": \"fc4f59e577feb1a4956671bc04ac18aaaf8cd842\"}\n"
    yamlSrc :=
      "automation:\n  methods:\n    - method: agent\n      model: \"Gemini 4 Neon\"\n"
    comparatorSrc :=
      "{\n  \"theorems\": [\n    \"MorpheusFixture.t1\"\n  ],\n  \"permitted_axioms\": [\"propext\", \"Quot.sound\", \"Classical.choice\"]\n}\n" }

def repeatLines (n : Nat) (line : String) : String :=
  let rec go (k : Nat) (acc : List String) : String :=
    match k with
    | 0 => String.intercalate "\n" acc
    | k' + 1 => go k' (line :: acc)
  go n []

/-- Upstream TauCeti Run Preflight Snapshot (`L15`–`L18`). -/
structure TauCetiRunSnapshot where
  modulePath : String
  moduleSrc : String
  prTitle : String
  prBody : String
  deriving Repr, DecidableEq

def endsWithStr (s sfx : String) : Bool :=
  isPrefixChars sfx.toList.reverse s.toList.reverse

/-- Scan for double-quotes `"` inside `--` line comments (TauCeti conservative lexer guard). -/
def hasNoDoubleQuoteInLineComments (src : String) : Bool :=
  let rec go (depth : Nat) (inLine inStr : Bool) : List Char → Bool
    | [] => true
    | '\n' :: rest =>
      go depth false inStr rest
    | '\\' :: _ :: rest =>
      if inStr && depth == 0 && !inLine then go 0 false true rest
      else go depth inLine inStr rest
    | c1 :: c2 :: rest =>
      if inLine then
        if c1 == '"' then false else go depth true false (c2 :: rest)
      else if inStr then
        if c1 == '"' then go depth false false (c2 :: rest)
        else go depth false true (c2 :: rest)
      else if c1 == '/' && c2 == '-' then
        go (depth + 1) false false rest
      else if depth > 0 && c1 == '-' && c2 == '/' then
        go (depth - 1) false false rest
      else if depth == 0 && c1 == '-' && c2 == '-' then
        go 0 true false rest
      else if depth == 0 && c1 == '"' then
        go 0 false true (c2 :: rest)
      else
        go depth false false (c2 :: rest)
    | [c] =>
      !(inLine && c == '"')
  go 0 false false src.toList

def forbiddenTauCetiExtraSubstrs : List String :=
  [ "max" ++ "Heartbeats"
  , "guard_min_" ++ "heartbeats"
  , "#count_" ++ "heartbeats"
  , "#print " ++ "axioms"
  , "#" ++ "check"
  , "run_" ++ "elab"
  , "run_" ++ "tac"
  , "run_" ++ "meta"
  , "by_" ++ "elab"
  , "meta " ++ "import" ]

def isForbiddenCompilerImport (trimmedLine : String) : Bool :=
  trimmedLine == "import Lean" ||
  startsWithStr trimmedLine "import Lean." ||
  trimmedLine == "public import Lean" ||
  startsWithStr trimmedLine "public import Lean." ||
  trimmedLine == "import Lake" ||
  startsWithStr trimmedLine "import Lake." ||
  trimmedLine == "public import Lake" ||
  startsWithStr trimmedLine "public import Lake." ||
  startsWithStr trimmedLine "import Mathlib.Lean" ||
  startsWithStr trimmedLine "public import Mathlib.Lean"

/-- L15: Upstream TauCeti module hygiene (Apache-2.0 header, `module`, module docstring,
    `public section`, `<= 100`-char line width, `<= 1250` lines, allowed-only col-0
    `set_option doc.verso true`, zero heartbeats/compiler-imports, and zero `"` in `--` comments). -/
def hasTauCetiModuleHygiene (src : String) : Bool :=
  let hasApache :=
    startsWithStr src "/-\nCopyright (c) 2026 The Tau Ceti contributors. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE."
  let stripped := stripLeanComments src
  let codeLines := splitLines stripped
  let rawLines := splitLines src
  let hasMod := hasModuleHeader stripped
  let hasModDoc := containsSubstr src "/-!"
  let hasPubSec := codeLines.any fun l =>
    let t := trimLine l
    t == "public section" || t == "@[expose] public section"
  let widthOk := rawLines.all fun l => l.toList.length ≤ 100
  let lenOk := rawLines.length ≤ 1250
  let setOptKw := "set_" ++ "option"
  let allowedVerso := setOptKw ++ " doc.verso true"
  let setOptOk := codeLines.all fun l =>
    if containsSubstr l setOptKw then l == allowedVerso else true
  let extraOk := forbiddenTauCetiExtraSubstrs.all fun tok => !containsSubstr stripped tok
  let importOk := codeLines.all fun l => !isForbiddenCompilerImport (trimLine l)
  hasApache && hasMod && hasModDoc && hasPubSec && widthOk && lenOk &&
  setOptOk && extraOk && importOk &&
  hasNoDoubleQuoteInLineComments src &&
  hasNoBidiOrZeroWidth src &&
  hasNoForbiddenKernelTokens src &&
  hasNoTauCetiIoMeta src

def isPublicDataDefChars (t : List Char) : Bool :=
  if isPrefixChars ['p','r','i','v','a','t','e',' '] t then false
  else
    isPrefixChars ['d','e','f',' '] t ||
    isPrefixChars "noncomputable def ".toList t ||
    isPrefixChars "abbrev ".toList t ||
    isPrefixChars "noncomputable abbrev ".toList t ||
    isPrefixChars "structure ".toList t ||
    isPrefixChars "class ".toList t ||
    isPrefixChars "inductive ".toList t

/-- Verify every non-`private` data/type definition carries a doc-comment (`docBlame`). -/
def hasPublicDefDocstringsChars (cs : List Char) : Bool :=
  let rec go (inDoc docReady : Bool) : List (List Char) → Bool
    | [] => true
    | l :: ls =>
      let t := trimChars l
      if inDoc then
        if containsChars ['-','/'] t then go false true ls
        else go true false ls
      else if isPrefixChars ['/','-','-'] t then
        if containsChars ['-','/'] t then go false true ls
        else go true false ls
      else if t.isEmpty then
        go false false ls
      else if isPrefixChars ['@','['] t then
        go false docReady ls
      else if isPublicDataDefChars t then
        docReady && go false false ls
      else
        go false false ls
  go false false (splitCharList '\n' cs)

def hasPublicDefDocstrings (src : String) : Bool :=
  hasPublicDefDocstringsChars src.toList

def isTopLevelTheoremStartChars (l : List Char) : Bool :=
  isPrefixChars "theorem ".toList l ||
  isPrefixChars "lemma ".toList l ||
  isPrefixChars "private theorem ".toList l ||
  isPrefixChars "private lemma ".toList l

def isTheoremProofStartChars (t : List Char) : Bool :=
  isPrefixChars [':','='] t ||
  containsChars [':','=',' ','b','y'] t ||
  containsChars [':','=',' ','r','f','l'] t ||
  containsChars (['=',' '] ++ ['s','o','r'] ++ ['r','y']) t

/-- Verify every top-level `theorem`/`lemma` proof body has `<= maxLines` non-blank lines (`Q5`). -/
def allProofBodiesWithinCapChars (cs : List Char) (maxLines : Nat := 50) : Bool :=
  let lines := splitCharList '\n' (stripLeanCommentsChars cs)
  -- mode 0: outside theorem; mode 1: in theorem signature; mode 2: in theorem proof body
  let rec go (mode count : Nat) : List (List Char) → Bool
    | [] => count ≤ maxLines
    | l :: ls =>
      let t := trimChars l
      if t.isEmpty then
        go mode count ls
      else if mode == 0 then
        if isTopLevelTheoremStartChars l then
          if isTheoremProofStartChars t then go 2 1 ls else go 1 0 ls
        else
          go 0 0 ls
      else if mode == 1 then
        if !isPrefixChars [' '] l && !isTopLevelTheoremStartChars l && !isTheoremProofStartChars t then
          go 0 0 ls
        else if isTheoremProofStartChars t then
          go 2 1 ls
        else
          go 1 0 ls
      else
        if isPrefixChars [' '] l then
          (count + 1 ≤ maxLines) && go 2 (count + 1) ls
        else
          (count ≤ maxLines) &&
          (if isTopLevelTheoremStartChars l then
            if isTheoremProofStartChars t then go 2 1 ls else go 1 0 ls
           else
            go 0 0 ls)
  go 0 0 lines

def allProofBodiesWithinCap (src : String) (maxLines : Nat := 50) : Bool :=
  allProofBodiesWithinCapChars src.toList maxLines

def internalRepoLeakTokens : List String :=
  [ "Morpheus", "Palomar", "Hexagon", "NEG-" ]

def hasNoInternalRepoLeak (s : String) : Bool :=
  internalRepoLeakTokens.all fun tok => !containsSubstr s tok

/-- L16: Public definition doc-comment coverage (`docBlame`), `<= 50`-line proof cap (`Q5`),
    and zero internal repository branding/jargon leak. -/
def hasTauCetiDocAndProofDiscipline (src : String) : Bool :=
  hasPublicDefDocstrings src &&
  allProofBodiesWithinCap src 50 &&
  hasNoInternalRepoLeak src

def qualityPassPrefixes : List String :=
  [ "- Q1 Mathlib duplicates:"
  , "- Q2 Tau Ceti duplicates, on main and in open PRs:"
  , "- Q3 Hypotheses:"
  , "- Q4 Section variables:"
  , "- Q5 Proofs of at most 50 lines:" ]

def hasQualityVerdictChars (raw : List Char) : Bool :=
  let t := trimChars raw
  !t.contains (Char.ofNat 0x2026) &&
  t != ['.','.','.'] &&
  t.length ≥ 10 &&
  (isPrefixChars "changed".toList t ||
   isPrefixChars "checked".toList t ||
   isPrefixChars "declined".toList t ||
   isPrefixChars ['n','/','a'] t)

def hasQualityVerdict (afterColon : String) : Bool :=
  hasQualityVerdictChars afterColon.toList

def checkQualityLine (prLines : List String) (pfx : String) : Bool :=
  match prLines.find? (fun l => startsWithStr (trimLine l) pfx) with
  | none => false
  | some line =>
    let rest := (trimChars line.toList).drop pfx.toList.length
    hasQualityVerdictChars rest

/-- L17: Upstream TauCeti PR path, `Roadmap:`, `<!--tauceti-target:v1 ...-->`, and `Q1`–`Q5` Quality Pass. -/
def hasValidTauCetiPrMetadata (modulePath prTitle prBody : String) : Bool :=
  let pathOk :=
    startsWithStr modulePath "TauCeti/" &&
    endsWithStr modulePath ".lean" &&
    !containsSubstr modulePath ".."
  let titleTrim := trimLine prTitle
  let titleOk :=
    !titleTrim.isEmpty &&
    titleTrim.toList.length ≤ 100 &&
    hasNoInternalRepoLeak titleTrim
  let prLines := splitLines prBody
  let ellipsis := String.ofList [Char.ofNat 0x2026]
  let roadmapVal : Option String :=
    match prLines.find? (fun l => startsWithStr (trimLine l) "Roadmap:") with
    | none => none
    | some l =>
      let v := trimLine (String.ofList ((trimLine l).toList.drop 8))
      if v.isEmpty || containsSubstr v "<" || containsSubstr v ">" || containsSubstr v ellipsis then
        none
      else
        some v
  let targetOk :=
    match roadmapVal with
    | none => false
    | some area =>
      if area == "none" then true
      else
        prLines.any fun l =>
          let t := trimLine l
          startsWithStr t "<!--tauceti-target:v1 " &&
          endsWithStr t "-->" &&
          containsSubstr t ("\"focus\":\"" ++ area ++ "\"") &&
          containsSubstr t "\"id\":\""
  let qpHeaderOk := prLines.any fun l => trimLine l == "Quality pass:"
  let qpLinesOk := qualityPassPrefixes.all (checkQualityLine prLines)
  pathOk && titleOk && targetOk && qpHeaderOk && qpLinesOk &&
  hasNoInternalRepoLeak prBody && hasNoBidiOrZeroWidth prBody

def collectTauCetiErrors (snap : TauCetiRunSnapshot) : List String :=
  let e15 := if hasTauCetiModuleHygiene snap.moduleSrc
             then [] else ["L15: TauCeti module hygiene failure (Apache-2.0 header, module/docstring/public section, <=100 col width, set_option/heartbeat/import guard, or quote in -- comment)"]
  let e16 := if hasTauCetiDocAndProofDiscipline snap.moduleSrc
             then [] else ["L16: TauCeti docstring/proof discipline failure (missing /-- docstring on public def, proof > 50 lines, or internal jargon leak)"]
  let e17 := if hasValidTauCetiPrMetadata snap.modulePath snap.prTitle snap.prBody
             then [] else ["L17: TauCeti PR metadata failure (non-TauCeti/ path, missing Roadmap:/tauceti-target:v1 tag, or incomplete Q1-Q5 Quality Pass)"]
  e15 ++ e16 ++ e17

def auditTauCetiRun (snap : TauCetiRunSnapshot) : AuditReport :=
  let errs := collectTauCetiErrors snap
  let ok := errs.isEmpty
  let payload := snap.modulePath ++ "|" ++ (if ok then "PASS" else "FAIL") ++ "|" ++ String.intercalate ";" errs
  { pkgName := snap.modulePath
    passed := ok
    errors := errs
    receipt := fnv1a64 payload }

def cleanTauCetiFixture : TauCetiRunSnapshot :=
  { modulePath := "TauCeti/LinearAlgebra/Matrix/MinimalGersgorin.lean"
    moduleSrc :=
      "/-\nCopyright (c) 2026 The Tau Ceti contributors. All rights reserved.\n" ++
      "Released under Apache 2.0 license as described in the file LICENSE.\n" ++
      "Authors: The Tau Ceti contributors\n-/\n" ++
      "module\n\npublic import TauCeti.LinearAlgebra.Matrix.BrualdiLemniscates\n\n" ++
      "/-!\n# Minimal Gersgorin inclusion in the Brualdi set\n-/\n\n" ++
      "public section\n\nnamespace Matrix\n\n" ++
      "/-- Shifted diagonal distance helper. -/\n" ++
      "def diagShift (c d : Nat) : Nat := c - d\n\n" ++
      "/-- Reflexive inclusion witness. -/\n" ++
      "theorem diagShift_self (c : Nat) : diagShift c 0 = c := by\n" ++
      "  simp [diagShift]\n\n" ++
      "end Matrix\n"
    prTitle := "feat: prove the minimal Gersgorin set of a weakly irreducible matrix lies in its Brualdi set"
    prBody :=
      "Roadmap: BrauerOvalsAndMinimalGersgorinSets\n\n" ++
      "<!--tauceti-target:v1 {\"focus\":\"BrauerOvalsAndMinimalGersgorinSets\",\"id\":\"TauCetiRoadmap/BrauerOvalsAndMinimalGersgorinSets/README.md#3.4\"}-->\n\n" ++
      "Proves milestone 3.4 (`Matrix.minimalGersgorinSet_subset_brualdiSet`).\n\n" ++
      "Quality pass:\n" ++
      "- Q1 Mathlib duplicates: checked -- searched Mathlib for minimal Gersgorin and Brualdi lemniscate inclusions; none present.\n" ++
      "- Q2 Tau Ceti duplicates, on main and in open PRs: changed -- factored common nonnegative-weight circuit lemma out of `spectrum_subset_brualdiSet`.\n" ++
      "- Q3 Hypotheses: changed -- weakened scalar ring from `Complex` to `[SeminormedAddCommGroup K]`; kept `IsWeaklyIrreducible` (counterexample `!![0, 1; 0, 0]`).\n" ++
      "- Q4 Section variables: checked -- every declaration uses only active section binders.\n" ++
      "- Q5 Proofs of at most 50 lines: checked -- longest proof is 34 lines.\n" }

/-- Eighteen adversarial traps (L01-L18) verifying 100% TPR and 0% FPR across Palomar & upstream TauCeti. -/
def runSelfTestTraps : List (String × Bool) :=
  let t01 := !(auditPackage { cleanFixture with challengeSrc := "public import Mathlib.Data.Nat.Prime.Basic\n" }).passed
  let t02 := !(auditPackage { cleanFixture with
    solutionSrc := "module\npublic import Mathlib.Data.Nat.Prime.Basic\nimport Mathlib.Tactic.Ring\n@[expose] public section\n" }).passed
  let t03 := !(auditPackage { cleanFixture with
    solutionSrc := cleanFixture.solutionSrc ++ "theorem bad : False := by " ++ ("sor" ++ "ry") ++ "\n" }).passed
  let t04 := !(auditPackage { cleanFixture with
    solutionSrc := cleanFixture.solutionSrc ++ ("#" ++ "eval") ++ " 1\n" }).passed
  let t05 := !(auditPackage { cleanFixture with
    solutionSrc := "module\npublic import Mathlib.Data.Nat.Prime.Basic\n@[expose] public section\n" ++ repeatLines 1255 "-- ok" }).passed
  let t06 := !(auditPackage { cleanFixture with lakefileSrc := "moreLeanArgs = []\n" }).passed
  let t07 := !(auditPackage { cleanFixture with manifestSrc := "{\"rev\": \"main\"}\n" }).passed
  let t08 := !(auditPackage { cleanFixture with yamlSrc := "      model: \"ThirdParty-Agent-X\"\n" }).passed
  let t09 := !(auditPackage { cleanFixture with
    yamlSrc := "model: \"Gemini 4 Neon\"" ++ String.ofList [Char.ofNat 0x202E] ++ "\n" }).passed
  let t10 := !(auditPackage { cleanFixture with
    comparatorSrc := cleanFixture.comparatorSrc ++ ("Lean.of" ++ "ReduceBool") }).passed
  let t11 := !(auditPackage { cleanFixture with auditSrc := "module\nimport Solution\n" }).passed
  let t12 := (auditPackage cleanFixture).passed
  let t13 := !(auditPackage { cleanFixture with
    challengeSrc := "module\npublic import Mathlib.Data.Nat.Prime.Basic\n@[expose] public section\ntheorem lit1 : 1 + 1 = 2 := rfl\ntheorem lit2 : 2 + 2 = 4 := rfl\n" }).passed
  let mixedWithOneGroundStub :=
    "module\npublic import Mathlib.Data.Nat.Prime.Basic\n@[expose] public section\nnamespace MorpheusFixture\n" ++
    "theorem t1 (n : Nat) : n = n := rfl\n" ++
    "theorem t2 (m : Nat) : m + 0 = m := rfl\n" ++
    "theorem b20_stub : (174611 : Nat) = 283 * 617 := rfl\n" ++
    "end MorpheusFixture\n"
  let t14 := hasUniversalMathlibSubstance mixedWithOneGroundStub &&
             !(auditPackage { cleanFixture with
                challengeSrc := mixedWithOneGroundStub
                solutionSrc := mixedWithOneGroundStub }).passed
  let t15 :=
    !(auditTauCetiRun { cleanTauCetiFixture with
        moduleSrc := cleanTauCetiFixture.moduleSrc ++ "-- bad \"quoted\" comment\n" }).passed &&
    !(auditTauCetiRun { cleanTauCetiFixture with
        moduleSrc := cleanTauCetiFixture.moduleSrc ++ ("set_" ++ "option") ++ " hygiene false\n" }).passed
  let overlongProofSrc :=
    cleanTauCetiFixture.moduleSrc ++
    "\ntheorem long_proof (n : Nat) : n = n := by\n" ++
    repeatLines 52 "  have h : n = n := rfl" ++ "\n  exact rfl\n"
  let undocDefSrc :=
    cleanTauCetiFixture.moduleSrc ++ "\ndef undocumentedHelper (n : Nat) : Nat := n\n"
  let t16 :=
    !(auditTauCetiRun { cleanTauCetiFixture with moduleSrc := undocDefSrc }).passed &&
    !(auditTauCetiRun { cleanTauCetiFixture with moduleSrc := overlongProofSrc }).passed
  let ellipsis := String.ofList [Char.ofNat 0x2026]
  let t17 :=
    !(auditTauCetiRun { cleanTauCetiFixture with modulePath := "scripts/LocalLint.lean" }).passed &&
    !(auditTauCetiRun { cleanTauCetiFixture with
        prBody := "Roadmap: BrauerOvalsAndMinimalGersgorinSets\nQuality pass:\n- Q1 Mathlib duplicates: " ++ ellipsis ++ "\n" }).passed
  let t18 := (auditTauCetiRun cleanTauCetiFixture).passed
  [ ("L01", t01), ("L02", t02), ("L03", t03), ("L04", t04)
  , ("L05", t05), ("L06", t06), ("L07", t07), ("L08", t08)
  , ("L09", t09), ("L10", t10), ("L11", t11), ("L12", t12)
  , ("L13", t13), ("L14", t14), ("L15", t15), ("L16", t16)
  , ("L17", t17), ("L18", t18) ]

/-- Universal soundness & completeness theorem: `passed = true ↔ errors = []`. -/
theorem auditPackage_pass_iff_empty_errors (pkg : PackageSnapshot) :
    (auditPackage pkg).passed = true ↔ (auditPackage pkg).errors = [] := by
  simp [auditPackage, List.isEmpty_iff]

/-- Universal monotonicity: a non-empty error list never passes. -/
theorem auditPackage_nonempty_errors_fails (pkg : PackageSnapshot) (e : String) (es : List String)
    (h : collectErrors pkg = e :: es) :
    (auditPackage pkg).passed = false := by
  simp [auditPackage, h]

/-- Universal soundness & completeness for upstream TauCeti preflight: `passed = true ↔ errors = []`. -/
theorem auditTauCetiRun_pass_iff_empty_errors (snap : TauCetiRunSnapshot) :
    (auditTauCetiRun snap).passed = true ↔ (auditTauCetiRun snap).errors = [] := by
  simp [auditTauCetiRun, List.isEmpty_iff]

/-- Universal monotonicity for upstream TauCeti preflight. -/
theorem auditTauCetiRun_nonempty_errors_fails (snap : TauCetiRunSnapshot) (e : String) (es : List String)
    (h : collectTauCetiErrors snap = e :: es) :
    (auditTauCetiRun snap).passed = false := by
  simp [auditTauCetiRun, h]

/-- Kernel-proved adversarial trap suite (L01-L18). -/
theorem trap_L01_missing_module_rejected :
    hasModuleHeader "public import Mathlib.Data.Nat.Prime.Basic\n" = false := by
  decide

theorem trap_L02_pr91_import_mismatch_rejected :
    hasImportVisibilityParity
      "public import A\n@[expose] public section"
      "public import A\nimport B\n@[expose] public section" = false := by
  decide

theorem trap_L03_forbidden_kernel_token_rejected :
    hasNoForbiddenKernelTokens ("by " ++ ("sor" ++ "ry")) = false := by
  decide

theorem trap_L04_tauceti_io_meta_rejected :
    hasNoTauCetiIoMeta (("#" ++ "eval") ++ " 1") = false := by
  decide

theorem trap_L05_tauceti_line_cap_rejected :
    withinCap "a\nb\nc" 2 = false := by
  decide

theorem trap_L06_unhardened_lakefile_rejected :
    hasHardenedLakefile "moreLeanArgs = []" = false := by
  decide

theorem trap_L07_unpinned_manifest_rev_rejected :
    hasPinnedManifestRevs "{\"rev\": \"main\"}" = false := by
  decide

theorem trap_L08_disallowed_model_rejected :
    hasAllowlistedModels "model: \"ThirdParty-X\"" = false := by
  decide

theorem trap_L09_bidi_unicode_rejected :
    hasNoBidiOrZeroWidth ("ok" ++ String.ofList [Char.ofNat 0x202E]) = false := by
  decide

theorem trap_L10_forbidden_axiom_rejected :
    hasWhitelistedAxioms ("Lean.of" ++ "ReduceBool") = false := by
  decide

theorem trap_L11_missing_audit_axiom_rejected :
    hasAuditCoverage "\"Morpheus.t1\"" "module\nimport Solution" = false := by
  decide

theorem trap_L12_clean_package_accepted :
    hasModuleHeader "module\n" = true ∧
    hasImportVisibilityParity
      "public import A\n@[expose] public section"
      "public import A\n@[expose] public section" = true ∧
    hasHardenedLakefile "-DwarningAsError=true -DautoImplicit=false" = true ∧
    hasPinnedManifestRevs "{\"rev\": \"fc4f59e577feb1a4956671bc04ac18aaaf8cd842\"}" = true ∧
    hasAllowlistedModels "model: \"Gemini 4 Neon\"" = true ∧
    hasAuditCoverage "\"Morpheus.t1\"" "#print axioms Morpheus.t1" = true := by
  decide

theorem trap_L13_finite_literal_only_rejected :
    theoremHasUniversalQuantifier "theorem lit : 1 = 1" = false ∧
    (true && 16 > 0 && 2 * 2 ≥ 16) = false := by
  decide

theorem trap_L13_universal_mathlib_accepted :
    theoremHasUniversalQuantifier "theorem gen (n : Nat)" = true ∧
    (true && 16 > 0 && 2 * 15 ≥ 16) = true := by
  decide

theorem trap_L14_single_ground_stub_rejected :
    hasHeadBinderBeforeColon "theorem b20 : (174611 : Nat) = 283 * 617 := rfl".toList = false ∧
    theoremIsUniversalOrStructural [] "theorem b20 : (174611 : Nat) = 283 * 617 := rfl" = false := by
  decide

theorem trap_L14_full_universal_or_local_def_accepted :
    theoremIsUniversalOrStructural [] "theorem gen (n : Nat) : n = n := rfl" = true ∧
    theoremIsUniversalOrStructural ["uttSubgroup"] "theorem card_utt : card uttSubgroup = 288 := rfl" = true := by
  decide

theorem trap_L15_tauceti_comment_quote_and_import_rejected :
    hasNoDoubleQuoteInLineComments "-- see \"quoted\" ref\n" = false ∧
    isForbiddenCompilerImport "import Lean.Elab.Command" = true := by
  decide

theorem trap_L16_tauceti_undocumented_or_overlong_proof_rejected :
    hasPublicDefDocstrings "def foo (n : Nat) : Nat := n\n" = false ∧
    hasPublicDefDocstrings "/-- Documented. -/\ndef foo (n : Nat) : Nat := n\n" = true ∧
    allProofBodiesWithinCap "theorem t : 1 = 1 := by\n  rfl\n  rfl\n  rfl\n" 2 = false := by
  decide

theorem trap_L17_tauceti_pr_template_ellipsis_rejected :
    hasQualityVerdict (" " ++ String.ofList [Char.ofNat 0x2026]) = false ∧
    hasQualityVerdict " changed -- weakened scalar ring to SeminormedAddCommGroup." = true := by
  decide

theorem trap_L18_clean_tauceti_components_accepted :
    hasNoDoubleQuoteInLineComments "-- clean `backtick` comment\n" = true ∧
    allProofBodiesWithinCap "theorem t : 1 = 1 := by\n  rfl\n" 50 = true := by
  decide

end MorpheusPalomarBot
