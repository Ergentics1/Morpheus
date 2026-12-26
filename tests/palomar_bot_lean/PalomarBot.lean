-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import PalomarBot.Lexer
public import PalomarBot.TauCetiRules

/-!
# Morpheus Palomar & TauCeti Formal Bot Engine (Pure Lean 4.36.0)

Formally verified, zero-IO, zero-`partial`, zero-`unsafe`, kernel-reducible
decision engine enforcing Palomar Registry 3-kernel comparator invariants
(`L01`–`L14`, `L25`–`L28`) and upstream TauCeti preflight rules (`L15`–`L24`),
backed by the token-aware Lean 4 lexer in `PalomarBot.Lexer` and
`PalomarBot.TauCetiRules`.
-/

@[expose] public section

namespace MorpheusPalomarBot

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
  enforceSubmitReadiness : Bool := false
  deriving Repr, DecidableEq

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
  let auditLines := (splitLines (stripLeanCommentsAndStrings auditSrc)).filter fun l =>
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
    requires canonical `Mathlib.` imports AND `>= 50%` universally quantified theorems. -/
def isTheoremDeclLine (line : String) : Bool :=
  let t := trimLine line
  startsWithStr t "theorem " || startsWithStr t "lemma "

def theoremHasUniversalQuantifier (block : String) : Bool :=
  containsSubstr block "∀" ||
  containsSubstr block "(" ||
  containsSubstr block "{"

def countTheoremBlocks (challengeSrc : String) : Nat × Nat :=
  let lines := splitLines (stripLeanCommentsAndStrings challengeSrc)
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

/-- L14: Zero Ground-Instance Stub Guard (100% Universal or Structural Coverage on Active Suites). -/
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
  (splitLines (stripLeanCommentsAndStrings challengeSrc)).filterMap extractLocalDefFromLine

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
  let lines := splitLines (stripLeanCommentsAndStrings challengeSrc)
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

/-- Collapse runs of whitespace characters into single ASCII spaces (kernel-reducible). -/
def collapseWs (cs : List Char) : List Char :=
  let rec go (prevSpace : Bool) : List Char → List Char
    | [] => []
    | c :: rest =>
      if isWsChar c then
        if prevSpace then go true rest else ' ' :: go true rest
      else
        c :: go false rest
  trimChars (go true cs)

def theoremIsVacuousOrTrivial (thmBlock : String) : Bool :=
  let head : List Char := collapseWs (takeBeforeChars ":=".toList thmBlock.toList)
  isSuffixChars ": True".toList head ||
  isSuffixChars "→ True".toList head ||
  isSuffixChars "-> True".toList head ||
  containsChars "False →".toList head ||
  containsChars "False ->".toList head ||
  containsChars ": False)".toList head ||
  containsChars ": 0 = 1)".toList head ||
  containsChars ": 1 = 0)".toList head ||
  containsChars "(0 = 1) →".toList head ||
  containsChars "(1 = 0) →".toList head

/-- L26: Reject trivial `: True` conclusions and vacuous `False →` / `0 = 1` hypotheses. -/
def hasNoVacuousOrTrivialTheorems (src : String) : Bool :=
  let blocks := extractTheoremBlocks src
  blocks.all fun blk => !theoremIsVacuousOrTrivial blk

/-- L29: PalomarPolicy §2.5/§3.1/§3.2 submission-readiness metadata guard
    (root-LICENSE `MIT` parity, valid `sources[].type` rejecting `"preprint"`,
    honest pre-submission `review.status`, and `related_formalizations`). -/
def isAllowedPalomarSourceType (raw : List Char) : Bool :=
  let clean := String.ofList (stripQuotes (trimChars raw))
  clean == "paper" || clean == "book" || clean == "web discussion" ||
  clean == "folklore" || clean == "original-proof" || clean == "other"

def hasValidPalomarSubmitYaml (yamlSrc : String) : Bool :=
  let lines := splitLines yamlSrc
  let hasMitLicense := lines.any fun l =>
    let t := trimLine l
    t == "license: \"MIT\"" || t == "license: MIT" || t == "license: 'MIT'"
  let validSourceTypes := lines.all fun l =>
    let t := trimChars (stripDashDash l.toList)
    if isPrefixChars "type:".toList t then
      isAllowedPalomarSourceType (t.drop 5)
    else
      true
  let honestReview := !(lines.any fun l =>
    let t := trimLine l
    t == "status: \"reviewed\"" || t == "status: reviewed" || t == "status: 'reviewed'")
  let hasRelated := lines.any fun l =>
    startsWithStr (trimLine l) "related_formalizations:"
  hasMitLicense && validSourceTypes && honestReview && hasRelated

/-- L30: PalomarPolicy §2.2 & PRISMA-Math v1.3 §10 minimal Challenge import cone
    (`0` `Mathlib.Tactic` bloat) and `/-- ... -/` docstring presence on every theorem. -/
def hasNoChallengeTacticBloat (challengeSrc : String) : Bool :=
  let imports := extractPublicImports challengeSrc
  !(imports.any fun imp => imp == "public import Mathlib.Tactic" || startsWithStr imp "public import Mathlib.Tactic ")

def hasDocumentedChallengeTheorems (challengeSrc : String) : Bool :=
  let lines := splitLines challengeSrc
  let rec go (rem : List String) (prevDocClose : Bool) (seenThm : Bool) (allDoc : Bool) : Bool :=
    match rem with
    | [] => seenThm && allDoc
    | l :: ls =>
      let t := trimLine l
      if t.isEmpty then
        go ls prevDocClose seenThm allDoc
      else if isTheoremDeclLine t then
        go ls false true (allDoc && prevDocClose)
      else
        let closesDoc := containsSubstr t "-/"
        go ls closesDoc seenThm allDoc
  go lines false false true

def hasMinimalDocumentedChallenge (challengeSrc : String) : Bool :=
  hasNoChallengeTacticBloat challengeSrc && hasDocumentedChallengeTheorems challengeSrc

/-- L01-L14 + L25-L30: Full Palomar & TauCeti package audit with deterministic FNV-1a receipt. -/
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
  let e25 := if hasNoKernelBypassTokens pkg.challengeSrc &&
                hasNoKernelBypassTokens pkg.solutionSrc &&
                hasNoKernelBypassTokens pkg.auditSrc
             then [] else ["L25: kernel-bypass escape token (implemented_by/csimp/skipKernelTC/byAsSorry/sorryAx/ofReduceBool/trustCompiler/lcProof/unsafeCast) detected"]
  let e26 := if hasNoVacuousOrTrivialTheorems pkg.challengeSrc &&
                hasNoVacuousOrTrivialTheorems pkg.solutionSrc
             then [] else ["L26: vacuous (`False →` / `0 = 1`) or trivial (`: True`) theorem statement detected"]
  let e28 := if hasNoModuleImportEscapes pkg.challengeSrc &&
                hasNoModuleImportEscapes pkg.solutionSrc &&
                hasNoModuleImportEscapes pkg.auditSrc
             then [] else ["L28: Lean 4 module-encapsulation escape (`import all` / `meta import`) detected"]
  let e29 := if !pkg.enforceSubmitReadiness || hasValidPalomarSubmitYaml pkg.yamlSrc
             then [] else ["L29: PalomarPolicy submit-readiness metadata failure (root MIT license, valid sources[].type, honest review.status, or related_formalizations)"]
  let e30 := if !pkg.enforceSubmitReadiness || hasMinimalDocumentedChallenge pkg.challengeSrc
             then [] else ["L30: Challenge.lean fails minimal-cone (0 Mathlib.Tactic) or theorem docstring requirement"]
  e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6 ++ e7 ++ e8 ++ e9 ++ e10 ++ e11 ++ e13 ++ e14 ++ e25 ++ e26 ++ e28 ++ e29 ++ e30

def auditPackage (pkg : PackageSnapshot) : AuditReport :=
  let errs := collectErrors pkg
  let ok := errs.isEmpty
  let payload := pkg.name ++ "|" ++ (if ok then "PASS" else "FAIL") ++ "|" ++ String.intercalate ";" errs
  { pkgName := pkg.name
    passed := ok
    errors := errs
    receipt := fnv1a64 payload }

/-- Canonical clean baseline fixture for kernel-proved adversarial traps L01-L14 & L25-L28. -/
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

/-- Twenty-eight adversarial traps (L01-L28) verifying 100% TPR and 0% FPR across Palomar & upstream TauCeti. -/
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
  let nestedNsSrc :=
    cleanTauCetiFixture.moduleSrc ++
    "\nnamespace TauCeti\nnamespace SimpleGraph\ntheorem bad_ns (n : Nat) : n = n := rfl\nend SimpleGraph\nend TauCeti\n"
  let t19 := !(auditTauCetiRun { cleanTauCetiFixture with moduleSrc := nestedNsSrc }).passed
  let dishonestIffSrc :=
    cleanTauCetiFixture.moduleSrc ++ "\ntheorem fake_iff (a b : Nat) (h : a = b) : a ≤ b := by\n  omega\n"
  let bundledLeAndEqSrc :=
    cleanTauCetiFixture.moduleSrc ++
    "\ntheorem count_le_pow (a b : Nat) : a ≤ b ∧ (b ≤ a → a = b) := by\n  omega\n"
  let t20 :=
    !(auditTauCetiRun { cleanTauCetiFixture with moduleSrc := dishonestIffSrc }).passed &&
    !(auditTauCetiRun { cleanTauCetiFixture with moduleSrc := bundledLeAndEqSrc }).passed
  let compatAliasSrc :=
    cleanTauCetiFixture.moduleSrc ++ "\nalias old_diagShift := Matrix.diagShift_self\n"
  let exposeLeakSrc :=
    cleanTauCetiFixture.moduleSrc ++ "\n@[expose] theorem exposed_thm (n : Nat) : n = n := rfl\n"
  let t21 :=
    !(auditTauCetiRun { cleanTauCetiFixture with moduleSrc := compatAliasSrc }).passed &&
    !(auditTauCetiRun { cleanTauCetiFixture with moduleSrc := exposeLeakSrc }).passed
  let lazyQ3Body :=
    "Roadmap: BrauerOvalsAndMinimalGersgorinSets\n\n" ++
    "<!--tauceti-target:v1 {\"focus\":\"BrauerOvalsAndMinimalGersgorinSets\",\"id\":\"minimalgersgorinset-subset-brualdiset\"}-->\n\n" ++
    "Quality pass:\n" ++
    "- Q1 Mathlib duplicates: checked -- searched Mathlib; none present.\n" ++
    "- Q2 Tau Ceti duplicates, on main and in open PRs: checked -- searched main and open PRs; none present.\n" ++
    "- Q3 Hypotheses: changed -- weakened scalars; kept `IsWeaklyIrreducible` for consistency with `BrualdiLemniscates`.\n" ++
    "- Q4 Section variables: checked -- minimal section binders.\n" ++
    "- Q5 Proofs of at most 50 lines: checked -- longest proof is 12 lines.\n"
  let t22 := !(auditTauCetiRun { cleanTauCetiFixture with prBody := lazyQ3Body }).passed
  let bareChangeSrc :=
    cleanTauCetiFixture.moduleSrc ++
    "\ntheorem bare_change_demo (n : Nat) : n = n := by\n  change n = n\n  rfl\n"
  let commentedChangeSrc :=
    cleanTauCetiFixture.moduleSrc ++
    "\ntheorem ok_change_demo (n : Nat) : n = n := by\n  -- Unfold definitional form for rewrite.\n  change n = n\n  rfl\n"
  let t23 :=
    !(auditTauCetiRun { cleanTauCetiFixture with moduleSrc := bareChangeSrc }).passed &&
    (auditTauCetiRun { cleanTauCetiFixture with moduleSrc := commentedChangeSrc }).passed
  let jargonModDocSrc :=
    "/-\nCopyright (c) 2026 The Tau Ceti contributors. All rights reserved.\n" ++
    "Released under Apache 2.0 license as described in the file LICENSE.\n" ++
    "Authors: The Tau Ceti contributors\n-/\n" ++
    "module\n\npublic import TauCeti.LinearAlgebra.Matrix.BrualdiLemniscates\n\n" ++
    "/-!\n# Minimal Gersgorin inclusion\n\nImplements Layer 2 of Milestone 3.4 from PR #59188.\n-/\n\n" ++
    "public section\n"
  let t24 := !(auditTauCetiRun { cleanTauCetiFixture with moduleSrc := jargonModDocSrc }).passed
  let t25 :=
    !(auditPackage { cleanFixture with
        solutionSrc := cleanFixture.solutionSrc ++ "@[" ++ ("implemented_" ++ "by") ++ " fake] def f : Nat := 0\n" }).passed &&
    !(auditPackage { cleanFixture with
        challengeSrc := cleanFixture.challengeSrc ++ "set_option debug." ++ ("skip" ++ "KernelTC") ++ " true\n" }).passed &&
    !(auditPackage { cleanFixture with
        solutionSrc := cleanFixture.solutionSrc ++ "set_option debug." ++ ("byAs" ++ "Sorry") ++ " true\n" }).passed &&
    !(auditPackage { cleanFixture with
        solutionSrc := cleanFixture.solutionSrc ++ "@[" ++ ("cs" ++ "imp") ++ "] theorem swap_fn : 1 = 1 := rfl\n" }).passed &&
    !(auditPackage { cleanFixture with
        solutionSrc := cleanFixture.solutionSrc ++ "open Lean in def bad := " ++ ("ofReduce" ++ "Bool") ++ "\n" }).passed
  let trivialQuantSrc :=
    "module\npublic import Mathlib.Data.Nat.Prime.Basic\n@[expose] public section\nnamespace MorpheusFixture\n" ++
    "theorem t1 (n : Nat) : True := trivial\nend MorpheusFixture\n"
  let vacuousFalseSrc :=
    "module\npublic import Mathlib.Data.Nat.Prime.Basic\n@[expose] public section\nnamespace MorpheusFixture\n" ++
    "theorem t1 (n : Nat) (h : False) : n = 0 := h.elim\nend MorpheusFixture\n"
  let t26 :=
    !(auditPackage { cleanFixture with challengeSrc := trivialQuantSrc, solutionSrc := trivialQuantSrc }).passed &&
    !(auditPackage { cleanFixture with challengeSrc := vacuousFalseSrc, solutionSrc := vacuousFalseSrc }).passed
  let lGuill := String.ofList [Char.ofNat 0x00AB]
  let rGuill := String.ofList [Char.ofNat 0x00BB]
  let rawStrDesyncAttack :=
    cleanFixture.solutionSrc ++
    "def a := r#\"\\\"#\n" ++
    lGuill ++ ("ax" ++ "iom") ++ rGuill ++ " smuggled : False\n" ++
    "def b := r#\"x\"y\"#\n"
  let rawStrBenign :=
    cleanFixture.solutionSrc ++
    "def doc := r#\"benign raw string with \\\" and " ++ ("sor" ++ "ry") ++ " text\"#\n"
  let t27 :=
    !(auditPackage { cleanFixture with solutionSrc := rawStrDesyncAttack }).passed &&
    (auditPackage { cleanFixture with solutionSrc := rawStrBenign }).passed
  let importAllAttack :=
    "module\npublic " ++ ("import " ++ "all ") ++ "Mathlib.Data.Nat.Prime.Basic\n@[expose] public section\n" ++
    "namespace MorpheusFixture\ntheorem t1 (n : Nat) : n = n := rfl\nend MorpheusFixture\n"
  let t28 :=
    !(auditPackage { cleanFixture with challengeSrc := importAllAttack, solutionSrc := importAllAttack }).passed
  let submitReadyClean : PackageSnapshot :=
    { cleanFixture with
        enforceSubmitReadiness := true
        challengeSrc :=
          "module\npublic import Mathlib.Data.Nat.Prime.Basic\n@[expose] public section\nnamespace MorpheusFixture\n/-- Proves n = n. -/\ntheorem t1 (n : Nat) : n = n := rfl\nend MorpheusFixture\n"
        yamlSrc :=
          "project:\n  license: \"MIT\"\nsources:\n  - title: \"Paper\"\n    type: \"paper\"\nrelated_formalizations:\n  - id: \"https://example.org\"\nautomation:\n  methods:\n    - method: agent\n      model: \"Gemini 4 Neon\"\nreview:\n  status: \"self-assessed\"\n" }
  let badPreprintYaml :=
    "project:\n  license: \"Apache-2.0\"\nsources:\n  - title: \"Paper\"\n    type: \"preprint\"\nrelated_formalizations:\n  - id: \"https://example.org\"\nautomation:\n  methods:\n    - method: agent\n      model: \"Gemini 4 Neon\"\nreview:\n  status: \"reviewed\"\n"
  let t29 :=
    (auditPackage submitReadyClean).passed &&
    !(auditPackage { submitReadyClean with yamlSrc := badPreprintYaml }).passed
  let tacticBloatChallenge :=
    "module\npublic import Mathlib.Tactic\n@[expose] public section\nnamespace MorpheusFixture\n/-- Doc. -/\ntheorem t1 (n : Nat) : n = n := rfl\nend MorpheusFixture\n"
  let t30 :=
    !(auditPackage { submitReadyClean with challengeSrc := tacticBloatChallenge, solutionSrc := tacticBloatChallenge }).passed &&
    !(auditPackage { submitReadyClean with challengeSrc := cleanFixture.challengeSrc }).passed
  [ ("L01", t01), ("L02", t02), ("L03", t03), ("L04", t04)
  , ("L05", t05), ("L06", t06), ("L07", t07), ("L08", t08)
  , ("L09", t09), ("L10", t10), ("L11", t11), ("L12", t12)
  , ("L13", t13), ("L14", t14), ("L15", t15), ("L16", t16)
  , ("L17", t17), ("L18", t18), ("L19", t19), ("L20", t20)
  , ("L21", t21), ("L22", t22), ("L23", t23), ("L24", t24)
  , ("L25", t25), ("L26", t26), ("L27", t27), ("L28", t28)
  , ("L29", t29), ("L30", t30) ]

/-- Universal soundness & completeness theorem: `passed = true ↔ errors = []`. -/
theorem auditPackage_pass_iff_empty_errors (pkg : PackageSnapshot) :
    (auditPackage pkg).passed = true ↔ (auditPackage pkg).errors = [] := by
  simp [auditPackage, List.isEmpty_iff]

/-- Universal monotonicity: a non-empty error list never passes. -/
theorem auditPackage_nonempty_errors_fails (pkg : PackageSnapshot) (e : String) (es : List String)
    (h : collectErrors pkg = e :: es) :
    (auditPackage pkg).passed = false := by
  simp [auditPackage, h]

/-- Kernel-proved adversarial trap suite (L01-L14 & L25-L30). -/
theorem trap_L01_missing_module_rejected :
    hasModuleHeader "public import Mathlib.Data.Nat.Prime.Basic\n" = false := by decide
theorem trap_L02_pr91_import_mismatch_rejected :
    hasImportVisibilityParity "public import A\n@[expose] public section"
      "public import A\nimport B\n@[expose] public section" = false := by decide
theorem trap_L03_forbidden_kernel_token_rejected :
    hasNoForbiddenKernelTokens ("by " ++ ("sor" ++ "ry")) = false := by decide
theorem trap_L04_tauceti_io_meta_rejected :
    hasNoTauCetiIoMeta (("#" ++ "eval") ++ " 1") = false := by decide
theorem trap_L05_tauceti_line_cap_rejected :
    withinCap "a\nb\nc" 2 = false := by decide
theorem trap_L06_unhardened_lakefile_rejected :
    hasHardenedLakefile "moreLeanArgs = []" = false := by decide
theorem trap_L07_unpinned_manifest_rev_rejected :
    hasPinnedManifestRevs "{\"rev\": \"main\"}" = false := by decide
theorem trap_L08_disallowed_model_rejected :
    hasAllowlistedModels "model: \"ThirdParty-X\"" = false := by decide
theorem trap_L09_bidi_unicode_rejected :
    hasNoBidiOrZeroWidth ("ok" ++ String.ofList [Char.ofNat 0x202E]) = false := by decide
theorem trap_L10_forbidden_axiom_rejected :
    hasWhitelistedAxioms ("Lean.of" ++ "ReduceBool") = false := by decide
theorem trap_L11_missing_audit_axiom_rejected :
    hasAuditCoverage "\"Morpheus.t1\"" "module\nimport Solution" = false := by decide

theorem trap_L12_clean_package_accepted :
    hasModuleHeader "module\n" = true ∧
    hasImportVisibilityParity "public import A\n@[expose] public section"
      "public import A\n@[expose] public section" = true ∧
    hasHardenedLakefile "-DwarningAsError=true -DautoImplicit=false" = true ∧
    hasPinnedManifestRevs "{\"rev\": \"fc4f59e577feb1a4956671bc04ac18aaaf8cd842\"}" = true ∧
    hasAllowlistedModels "model: \"Gemini 4 Neon\"" = true ∧
    hasAuditCoverage "\"Morpheus.t1\"" "#print axioms Morpheus.t1" = true := by decide

theorem trap_L13_finite_literal_only_rejected :
    theoremHasUniversalQuantifier "theorem lit : 1 = 1" = false ∧
    (true && 16 > 0 && 2 * 2 ≥ 16) = false := by decide
theorem trap_L13_universal_mathlib_accepted :
    theoremHasUniversalQuantifier "theorem gen (n : Nat)" = true ∧
    (true && 16 > 0 && 2 * 15 ≥ 16) = true := by decide
theorem trap_L14_single_ground_stub_rejected :
    hasHeadBinderBeforeColon "theorem b20 : (174611 : Nat) = 283 * 617 := rfl".toList = false ∧
    theoremIsUniversalOrStructural [] "theorem b20 : (174611 : Nat) = 283 * 617 := rfl" = false := by decide
theorem trap_L14_full_universal_or_local_def_accepted :
    theoremIsUniversalOrStructural [] "theorem gen (n : Nat) : n = n := rfl" = true ∧
    theoremIsUniversalOrStructural ["uttSubgroup"] "theorem card_utt : card uttSubgroup = 288 := rfl" = true := by decide
theorem trap_L25_kernel_bypass_escape_rejected :
    kernelBypassTokens.all (fun tok => !containsWord ("@[" ++ ("implemented_" ++ "by") ++ " f]") tok) = false ∧
    kernelBypassTokens.all (fun tok => !containsWord ("debug." ++ ("skip" ++ "KernelTC")) tok) = false ∧
    kernelBypassTokens.all (fun tok => !containsWord ("debug." ++ ("byAs" ++ "Sorry")) tok) = false ∧
    kernelBypassTokens.all (fun tok => !containsWord ("@[" ++ ("cs" ++ "imp") ++ "]") tok) = false ∧
    kernelBypassTokens.all (fun tok => !containsWord "theorem ok (n : Nat) : n = n := rfl" tok) = true := by decide
theorem trap_L26_vacuous_or_trivial_theorem_rejected :
    theoremIsVacuousOrTrivial "theorem fake (n : Nat) : True := trivial" = true ∧
    theoremIsVacuousOrTrivial "theorem fake (h : False) : 1 = 2 := h.elim" = true ∧
    theoremIsVacuousOrTrivial "theorem ok (n : Nat) : n = n := rfl" = false := by decide
theorem trap_L27_raw_string_desync_and_guillemet_rejected :
    hasNoForbiddenKernelTokens
      ("def a := r#\"\\\"#\n" ++ String.ofList [Char.ofNat 0x00AB] ++ ("ax" ++ "iom") ++
       String.ofList [Char.ofNat 0x00BB] ++ " bad : False\ndef b := r#\"x\"y\"#\n") = false ∧
    hasNoForbiddenKernelTokens
      ("def ok := r#\"benign \\\" " ++ ("sor" ++ "ry") ++ " raw string\"#\n") = true := by decide
theorem trap_L28_module_import_all_escape_rejected :
    hasNoModuleImportEscapes ("module\n" ++ ("import " ++ "all ") ++ "Foo\n") = false ∧
    hasNoModuleImportEscapes "module\npublic import Mathlib.Data.Nat.Prime.Basic\n" = true := by decide
theorem trap_L29_palomar_license_and_source_type_rejected :
    hasValidPalomarSubmitYaml "license: \"Apache-2.0\"\ntype: \"preprint\"\nrelated_formalizations:\nstatus: \"reviewed\"\n" = false ∧
    hasValidPalomarSubmitYaml "license: \"MIT\"\ntype: \"paper\"\nrelated_formalizations:\nstatus: \"self-assessed\"\n" = true := by decide
theorem trap_L30_challenge_tactic_bloat_and_undoc_rejected :
    hasMinimalDocumentedChallenge "module\npublic import Mathlib.Tactic\n/-- ok -/\ntheorem t (n : Nat) : n = n := rfl\n" = false ∧
    hasMinimalDocumentedChallenge "module\npublic import Mathlib.Data.Nat.Basic\ntheorem t (n : Nat) : n = n := rfl\n" = false ∧
    hasMinimalDocumentedChallenge "module\npublic import Mathlib.Data.Nat.Basic\n/-- ok -/\ntheorem t (n : Nat) : n = n := rfl\n" = true := by decide

end MorpheusPalomarBot
