-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import PalomarBot.Lexer

/-!
# Morpheus Upstream TauCeti Preflight Rules (`L15`–`L24`)

Enforces upstream TauCeti module hygiene (`L15`), docstrings and proof-length
discipline (`L16`), PR metadata and `Q1`–`Q5` Quality Pass (`L17`), clean
fixture baseline (`L18`), `naming.md` namespace discipline (`L19`), honest
theorem naming (`L20`), `api-design.md` compat/expose ban (`L21`), rigorous
`Q2`/`Q3` Quality Pass (`L22`), `proof-quality.md` bare `change`/`show` ban
(`L23`), and `documentation.md` module docstring process-prose ban (`L24`).
-/

@[expose] public section

namespace MorpheusPalomarBot

/-- Upstream TauCeti Run Preflight Snapshot (`L15`–`L24`). -/
structure TauCetiRunSnapshot where
  modulePath : String
  moduleSrc : String
  prTitle : String
  prBody : String
  deriving Repr, DecidableEq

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
  let stripped := stripLeanCommentsAndStrings src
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

/-- Compute the maximum non-blank proof body line count across all top-level theorems (`Q5`). -/
def maxProofBodyLinesChars (cs : List Char) : Nat :=
  let lines := splitCharList '\n' (stripLeanCommentsAndStringsChars cs)
  -- mode 0: outside theorem; mode 1: in theorem signature; mode 2: in theorem proof body
  let rec go (mode count best : Nat) : List (List Char) → Nat
    | [] => max best count
    | l :: ls =>
      let t := trimChars l
      if t.isEmpty then
        go mode count best ls
      else if mode == 0 then
        if isTopLevelTheoremStartChars l then
          if isTheoremProofStartChars t then go 2 1 (max best 1) ls else go 1 0 best ls
        else
          go 0 0 best ls
      else if mode == 1 then
        if !isPrefixChars [' '] l && !isTopLevelTheoremStartChars l && !isTheoremProofStartChars t then
          go 0 0 best ls
        else if isTheoremProofStartChars t then
          go 2 1 (max best 1) ls
        else
          go 1 0 best ls
      else
        if isPrefixChars [' '] l then
          let count' := count + 1
          go 2 count' (max best count') ls
        else
          let best' := max best count
          if isTopLevelTheoremStartChars l then
            if isTheoremProofStartChars t then go 2 1 (max best' 1) ls else go 1 0 best' ls
          else
            go 0 0 best' ls
  go 0 0 0 lines

def maxProofBodyLines (src : String) : Nat :=
  maxProofBodyLinesChars src.toList

/-- Verify every top-level `theorem`/`lemma` proof body has `<= maxLines` non-blank lines (`Q5`). -/
def allProofBodiesWithinCapChars (cs : List Char) (maxLines : Nat := 50) : Bool :=
  maxProofBodyLinesChars cs ≤ maxLines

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

/-- L19 (`naming.md`): Reject opening a Lean/Mathlib root namespace inside `namespace TauCeti`. -/
def kwNamespace : List Char := ['n','a','m','e','s','p','a','c','e',' ']
def kwNsTauCeti : List Char := ['n','a','m','e','s','p','a','c','e',' ','T','a','u','C','e','t','i']
def kwEndTauCeti : List Char := ['e','n','d',' ','T','a','u','C','e','t','i']

def mathlibRootNamespacesChars : List (List Char) :=
  [ ['S','i','m','p','l','e','G','r','a','p','h']
  , ['M','a','t','r','i','x']
  , ['P','o','l','y','n','o','m','i','a','l']
  , ['M','v','P','o','l','y','n','o','m','i','a','l']
  , ['F','i','n','s','e','t']
  , ['L','i','s','t'], ['S','e','t'], ['N','a','t'], ['I','n','t']
  , ['R','e','a','l'], ['C','o','m','p','l','e','x'], ['E','q','u','i','v']
  , ['S','u','b','m','o','d','u','l','e'], ['L','i','n','e','a','r','M','a','p'] ]

def hasCleanTauCetiNamespacesChars (cs : List Char) : Bool :=
  let rec go (tauDepth : Nat) : List (List Char) → Bool
    | [] => true
    | l :: ls =>
      let t := trimChars l
      if t == kwNsTauCeti then go (tauDepth + 1) ls
      else if t == kwEndTauCeti then go (tauDepth - 1) ls
      else if tauDepth > 0 && isPrefixChars kwNamespace t then
        let ns := dropWsLeft (t.drop 10)
        let bad := mathlibRootNamespacesChars.any fun m => ns == m || isPrefixChars (m ++ ['.']) ns
        !bad && go tauDepth ls
      else go tauDepth ls
  go 0 (splitCharList '\n' (stripLeanCommentsAndStringsChars cs))

def hasCleanTauCetiNamespaces (src : String) : Bool :=
  hasCleanTauCetiNamespacesChars src.toList

def extractGoalAfterDepthZeroColon : Nat → List Char → List Char
  | _, [] => []
  | d, '(' :: cs | d, '{' :: cs | d, '[' :: cs => extractGoalAfterDepthZeroColon (d + 1) cs
  | d, ')' :: cs | d, '}' :: cs | d, ']' :: cs => extractGoalAfterDepthZeroColon (d - 1) cs
  | 0, ':' :: '=' :: _ => []
  | 0, ':' :: cs => cs
  | d, _ :: cs => extractGoalAfterDepthZeroColon d cs

def hasTopLevelAndChars : Nat → List Char → Bool
  | _, [] => false
  | d, '(' :: cs | d, '{' :: cs | d, '[' :: cs => hasTopLevelAndChars (d + 1) cs
  | d, ')' :: cs | d, '}' :: cs | d, ']' :: cs => hasTopLevelAndChars (d - 1) cs
  | 0, '∃' :: _ => false
  | 0, '∧' :: _ => true
  | d, _ :: cs => hasTopLevelAndChars d cs

def kwPrivThm : List Char := ['p','r','i','v','a','t','e',' ','t','h','e','o','r','e','m',' ']
def kwPrivLem : List Char := ['p','r','i','v','a','t','e',' ','l','e','m','m','a',' ']
def kwThm : List Char := ['t','h','e','o','r','e','m',' ']
def kwLem : List Char := ['l','e','m','m','a',' ']

def isTopLevelThmFast (l : List Char) : Bool :=
  isPrefixChars kwThm l || isPrefixChars kwLem l ||
  isPrefixChars kwPrivThm l || isPrefixChars kwPrivLem l

def extractTheoremSigBlocksChars (cs : List Char) : List (List Char) :=
  let lines := splitCharList '\n' (stripLeanCommentsAndStringsChars cs)
  let rec joinSp : List (List Char) → List Char
    | [] => []
    | [x] => x
    | x :: xs => x ++ [' '] ++ joinSp xs
  let rec go (cur acc : List (List Char)) : List (List Char) → List (List Char)
    | [] => if cur.isEmpty then acc.reverse else (joinSp cur.reverse :: acc).reverse
    | l :: ls =>
      let t := trimChars l
      if isTopLevelThmFast l then
        let acc' := if cur.isEmpty then acc else joinSp cur.reverse :: acc
        if isTheoremProofStartChars t then go [] (t :: acc') ls else go [t] acc' ls
      else if cur.isEmpty then go [] acc ls
      else
        let cur' := t :: cur
        if isTheoremProofStartChars t then go [] (joinSp cur'.reverse :: acc) ls else go cur' acc ls
  go [] [] lines

def extractThmNameChars (sig : List Char) : List Char :=
  let afterKw :=
    if isPrefixChars kwPrivThm sig then sig.drop 16
    else if isPrefixChars kwPrivLem sig then sig.drop 14
    else if isPrefixChars kwThm sig then sig.drop 8
    else if isPrefixChars kwLem sig then sig.drop 6
    else []
  extractIdentChars (dropWsLeft afterKw)

def singleTheoremNameHonestChars (sigBlock : List Char) : Bool :=
  let sig := takeBeforeChars [':','='] sigBlock
  let name := extractThmNameChars sig
  if name.isEmpty then true
  else
    let conc := takeBeforeChars ['_','o','f','_'] name
    let goal := extractGoalAfterDepthZeroColon 0 sig
    let isIff := isSuffixChars ['_','i','f','f'] name || containsChars ['_','i','f','f','_'] name
    let iffOk := if isIff then containsChars ['↔'] goal else true
    let isEq := !isIff && (isSuffixChars ['_','e','q'] conc || containsChars ['_','e','q','_'] conc)
    let eqOk := if isEq then containsChars [' ','=',' '] goal else true
    let sSub : List Char := ['_','s','u','b','s','e','t']
    let isIneq := !isIff &&
      (isSuffixChars ['_','l','e'] conc || containsChars ['_','l','e','_'] conc ||
       isSuffixChars ['_','l','t'] conc || containsChars ['_','l','t','_'] conc ||
       isSuffixChars sSub conc || containsChars (sSub ++ ['_']) conc)
    let unbundledOk :=
      if isIneq then !(hasTopLevelAndChars 0 goal && containsChars [' ','=',' '] goal) else true
    iffOk && eqOk && unbundledOk

/-- L20 (`naming.md` & `api-design.md`): Theorem names must match conclusion strength. -/
def hasHonestTheoremNamingChars (cs : List Char) : Bool :=
  (extractTheoremSigBlocksChars cs).all singleTheoremNameHonestChars

def hasHonestTheoremNaming (src : String) : Bool :=
  hasHonestTheoremNamingChars src.toList

/-- L21 (`api-design.md` & `TauCeti/AGENTS.md`): Reject compat shims & `@[expose]` in `TauCeti/`. -/
def kwDeprecatedAttr : List Char := ['@','[','d','e','p','r','e','c','a','t','e','d']
def kwDeprecatedMod : List Char := ['d','e','p','r','e','c','a','t','e','d','_','m','o','d','u','l','e']
def kwExposeAttr : List Char := ['@','[','e','x','p','o','s','e',']']
def kwAlias : List Char := ['a','l','i','a','s',' ']
def kwPubAlias : List Char := ['p','u','b','l','i','c',' ','a','l','i','a','s',' ']

def hasNoTauCetiCompatShimsChars (cs : List Char) : Bool :=
  let stripped := stripLeanCommentsAndStringsChars cs
  !containsChars kwDeprecatedAttr stripped &&
  !containsChars kwDeprecatedMod stripped &&
  !containsChars kwExposeAttr stripped &&
  (splitCharList '\n' stripped).all fun l =>
    let t := trimChars l
    !isPrefixChars kwAlias t && !isPrefixChars kwPubAlias t

def hasNoTauCetiCompatShims (src : String) : Bool :=
  hasNoTauCetiCompatShimsChars src.toList

/-- L22 (`quality-pass.md`): Enforce `Q2` search note & `Q3` kept-hypothesis counterexamples. -/
def kwChecked : List Char := ['c','h','e','c','k','e','d']
def kwChanged : List Char := ['c','h','a','n','g','e','d']

def q2NoteHonestChars (q2 : List Char) : Bool :=
  if isPrefixChars kwChecked q2 || isPrefixChars kwChanged q2 then
    let b := q2.drop 7
    containsChars ['s','e','a','r','c','h','e','d'] b ||
    containsChars ['c','h','e','c','k','e','d',' '] b ||
    containsChars ['o','p','e','n',' ','P','R'] b ||
    containsChars ['f','a','c','t','o','r','e','d'] b ||
    containsChars ['l','o','o','k','e','d'] b ||
    containsChars ['n','o','n','e',' '] b
  else true

def q3NoteHonestChars (q3 : List Char) : Bool :=
  if isPrefixChars kwChecked q3 || isPrefixChars kwChanged q3 then
    let mentionsKept :=
      containsChars ['k','e','p','t',' '] q3 ||
      containsChars ['k','e','e','p',' '] q3 ||
      containsChars ['r','e','t','a','i','n','e','d',' '] q3
    let hasWitness :=
      containsChars ['c','o','u','n','t','e','r','e','x','a','m','p','l','e'] q3 ||
      containsChars ['f','a','l','s','e',' ','f','o','r'] q3 ||
      containsChars ['f','a','l','s','e',' ','o','v','e','r'] q3 ||
      containsChars ['f','a','i','l','s',' ','f','o','r'] q3 ||
      containsChars ['f','a','i','l','s',' ','w','h','e','n'] q3
    let keptOk := if mentionsKept then hasWitness else true
    let checkedOk :=
      if isPrefixChars kwChecked q3 then
        hasWitness ||
        containsChars ['n','e','e','d','e','d',' ','t','o',' ','s','t','a','t','e'] q3 ||
        containsChars ['n','o',' ','e','x','t','r','a'] q3 ||
        containsChars ['n','o','n','e',' ','b','e','y','o','n','d'] q3
      else true
    keptOk && checkedOk
  else true

def findLineAfterPrefix (pfx : String) (prLines : List String) : Option (List Char) :=
  match prLines.find? (fun l => startsWithStr (trimLine l) pfx) with
  | none => none
  | some line => some (trimChars ((trimChars line.toList).drop pfx.toList.length))

def hasRigorousQualityPass (prBody : String) : Bool :=
  let prLines := splitLines prBody
  let q2Ok := match findLineAfterPrefix "- Q2 Tau Ceti duplicates, on main and in open PRs:" prLines with
    | none => false
    | some q2 => q2NoteHonestChars q2
  let q3Ok := match findLineAfterPrefix "- Q3 Hypotheses:" prLines with
    | none => false
    | some q3 => q3NoteHonestChars q3
  q2Ok && q3Ok

/-- L23 (`proof-quality.md`): Reject bare `change` / `show` tactics without an explanatory
    inline `--` comment or immediately preceding comment line (ignores docstrings & strings). -/
def kwChangeTactic : List Char := ['c','h','a','n','g','e',' ']
def kwShowTactic : List Char := ['s','h','o','w',' ']

def dropBulletPrefix (t : List Char) : List Char :=
  match t with
  | '·' :: rest => dropWsLeft rest
  | _ => t

def isChangeOrShowTacticLine (codeLine : List Char) : Bool :=
  let t := dropBulletPrefix (trimChars codeLine)
  isPrefixChars kwChangeTactic t || isPrefixChars kwShowTactic t

def isCommentRawLine (rawLine : List Char) : Bool :=
  let t := trimChars rawLine
  isPrefixChars ['-','-'] t || isSuffixChars ['-','/'] t

def hasNoBareChangeOrShowChars (cs : List Char) : Bool :=
  let rawLines := splitCharList '\n' cs
  let codeLines := splitCharList '\n' (stripLeanCommentsAndStringsChars cs)
  let rec go (prevComment : Bool) : List (List Char) → List (List Char) → Bool
    | r :: rs, c :: cs' =>
      let rt := trimChars r
      if rt.isEmpty then
        go prevComment rs cs'
      else
        let inlineComment := containsChars ['-','-'] r
        let ok :=
          if isChangeOrShowTacticLine c then
            prevComment || inlineComment
          else
            true
        ok && go (isCommentRawLine r) rs cs'
    | _, _ => true
  go false rawLines codeLines

def hasNoBareChangeOrShow (src : String) : Bool :=
  hasNoBareChangeOrShowChars src.toList

/-- L24 (`documentation.md`): Reject roadmap, milestone, layer, or PR-process prose
    inside `/-! ... -/` module docstrings. -/
def forbiddenModuleDocJargonChars : List (List Char) :=
  [ ['R','o','a','d','m','a','p',':']
  , ['M','i','l','e','s','t','o','n','e',' ']
  , ['m','i','l','e','s','t','o','n','e',' ']
  , ['L','a','y','e','r',' ']
  , ['P','R',' ','#']
  , ['i','n',' ','f','l','i','g','h','t']
  , ['p','u','l','l',' ','r','e','q','u','e','s','t'] ]

def hasCleanModuleDocstringChars (cs : List Char) : Bool :=
  let modDoc := extractModuleDocstringsChars cs
  forbiddenModuleDocJargonChars.all fun pat => !containsChars pat modDoc

def hasCleanModuleDocstring (src : String) : Bool :=
  hasCleanModuleDocstringChars src.toList

def collectTauCetiErrors (snap : TauCetiRunSnapshot) : List String :=
  let e15 := if hasTauCetiModuleHygiene snap.moduleSrc
             then [] else ["L15: TauCeti module hygiene failure (Apache-2.0 header, module/docstring/public section, <=100 col width, set_option/heartbeat/import guard, or quote in -- comment)"]
  let e16 := if hasTauCetiDocAndProofDiscipline snap.moduleSrc
             then [] else ["L16: TauCeti docstring/proof discipline failure (missing /-- docstring on public def, proof > 50 lines, or internal jargon leak)"]
  let e17 := if hasValidTauCetiPrMetadata snap.modulePath snap.prTitle snap.prBody
             then [] else ["L17: TauCeti PR metadata failure (non-TauCeti/ path, missing Roadmap:/tauceti-target:v1 tag, or incomplete Q1-Q5 Quality Pass)"]
  let e19 := if hasCleanTauCetiNamespaces snap.moduleSrc
             then [] else ["L19: TauCeti naming.md failure (Mathlib root namespace opened inside `namespace TauCeti` before `end TauCeti`)"]
  let e20 := if hasHonestTheoremNaming snap.moduleSrc
             then [] else ["L20: TauCeti naming.md/api-design.md failure (theorem name overstates `_iff`/`_eq` or hides bundled `∧` equality under directional `_le`/`_lt`/`_subset` name)"]
  let e21 := if hasNoTauCetiCompatShims snap.moduleSrc
             then [] else ["L21: TauCeti api-design.md/AGENTS.md failure (`@[deprecated`, `deprecated_module`, `alias` compatibility shim, or `@[expose]` body exposure)"]
  let e22 := if hasRigorousQualityPass snap.prBody
             then [] else ["L22: TauCeti quality-pass.md failure (`Q2` missing what was searched or `Q3` keeps hypothesis on non-`declined` line without counterexample)"]
  let e23 := if hasNoBareChangeOrShow snap.moduleSrc
             then [] else ["L23: TauCeti proof-quality.md failure (bare `change` or `show` tactic without explanatory comment)"]
  let e24 := if hasCleanModuleDocstring snap.moduleSrc
             then [] else ["L24: TauCeti documentation.md failure (roadmap/milestone/layer/PR-process prose inside `/-! ... -/` module docstring)"]
  e15 ++ e16 ++ e17 ++ e19 ++ e20 ++ e21 ++ e22 ++ e23 ++ e24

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
      "<!--tauceti-target:v1 {\"focus\":\"BrauerOvalsAndMinimalGersgorinSets\",\"id\":\"minimalgersgorinset-subset-brualdiset\"}-->\n\n" ++
      "Proves milestone 3.4 (`Matrix.minimalGersgorinSet_subset_brualdiSet`).\n\n" ++
      "Quality pass:\n" ++
      "- Q1 Mathlib duplicates: checked -- searched Mathlib for minimal Gersgorin and Brualdi lemniscate inclusions; none present.\n" ++
      "- Q2 Tau Ceti duplicates, on main and in open PRs: changed -- factored common nonnegative-weight circuit lemma out of `spectrum_subset_brualdiSet`.\n" ++
      "- Q3 Hypotheses: changed -- weakened scalar ring from `Complex` to `[SeminormedAddCommGroup K]`; kept `IsWeaklyIrreducible` (counterexample `!![0, 1; 0, 0]`).\n" ++
      "- Q4 Section variables: checked -- every declaration uses only active section binders.\n" ++
      "- Q5 Proofs of at most 50 lines: checked -- longest proof is 34 lines.\n" }

/-- Universal soundness & completeness for upstream TauCeti preflight: `passed = true ↔ errors = []`. -/
theorem auditTauCetiRun_pass_iff_empty_errors (snap : TauCetiRunSnapshot) :
    (auditTauCetiRun snap).passed = true ↔ (auditTauCetiRun snap).errors = [] := by
  simp [auditTauCetiRun, List.isEmpty_iff]

/-- Universal monotonicity for upstream TauCeti preflight. -/
theorem auditTauCetiRun_nonempty_errors_fails (snap : TauCetiRunSnapshot) (e : String) (es : List String)
    (h : collectTauCetiErrors snap = e :: es) :
    (auditTauCetiRun snap).passed = false := by
  simp [auditTauCetiRun, h]

theorem trap_L15_tauceti_comment_quote_and_import_rejected :
    hasNoDoubleQuoteInLineComments "-- see \"quoted\" ref\n" = false ∧
    isForbiddenCompilerImport "import Lean.Elab.Command" = true := by decide

theorem trap_L16_tauceti_undocumented_or_overlong_proof_rejected :
    hasPublicDefDocstrings "def foo (n : Nat) : Nat := n\n" = false ∧
    hasPublicDefDocstrings "/-- Documented. -/\ndef foo (n : Nat) : Nat := n\n" = true ∧
    allProofBodiesWithinCap "theorem t : 1 = 1 := by\n  rfl\n  rfl\n  rfl\n" 2 = false := by decide

theorem trap_L17_tauceti_pr_template_ellipsis_rejected :
    hasQualityVerdict (" " ++ String.ofList [Char.ofNat 0x2026]) = false ∧
    hasQualityVerdict " changed -- weakened scalar ring to SeminormedAddCommGroup." = true := by decide

theorem trap_L18_clean_tauceti_components_accepted :
    hasNoDoubleQuoteInLineComments "-- clean `backtick` comment\n" = true ∧
    allProofBodiesWithinCap "theorem t : 1 = 1 := by\n  rfl\n" 50 = true := by decide

theorem trap_L19_tauceti_nested_mathlib_namespace_rejected :
    hasCleanTauCetiNamespacesChars (kwNsTauCeti ++ ['\n'] ++ kwNamespace ++ ['N','a','t']) = false ∧
    hasCleanTauCetiNamespacesChars (kwNsTauCeti ++ ['\n'] ++ kwEndTauCeti ++ ['\n'] ++ kwNamespace ++ ['N','a','t']) = true :=
  ⟨by decide, by decide⟩

theorem trap_L20_tauceti_dishonest_or_bundled_theorem_name_rejected :
    singleTheoremNameHonestChars (kwThm ++ ['f','_','i','f','f',' ',':',' ','P',' ',':','=',' ','x']) = false ∧
    singleTheoremNameHonestChars (kwThm ++ ['f','_','e','q',' ',':',' ','P',' ',':','=',' ','x']) = false ∧
    singleTheoremNameHonestChars (kwThm ++ ['f','_','l','e',' ',':',' ','a',' ','∧',' ','b',' ','=',' ','c',' ',':','=',' ','x']) = false ∧
    singleTheoremNameHonestChars (kwThm ++ ['f','_','i','f','f',' ',':',' ','P',' ','↔',' ','Q',' ',':','=',' ','x']) = true :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem trap_L21_tauceti_compat_alias_or_expose_rejected :
    hasNoTauCetiCompatShimsChars (kwAlias ++ ['x']) = false ∧
    hasNoTauCetiCompatShimsChars kwExposeAttr = false ∧
    hasNoTauCetiCompatShimsChars ['p','u','b','l','i','c'] = true :=
  ⟨by decide, by decide, by decide⟩

theorem trap_L22_tauceti_q3_kept_without_counterexample_rejected :
    q3NoteHonestChars (kwChanged ++ [' ','k','e','p','t',' ','h']) = false ∧
    q3NoteHonestChars (kwChanged ++ [' ','k','e','p','t',' ','h',' ','f','a','l','s','e',' ','f','o','r',' ','0']) = true ∧
    q2NoteHonestChars (kwChecked ++ [' ','o','k']) = false ∧
    q2NoteHonestChars (kwChecked ++ [' ','s','e','a','r','c','h','e','d']) = true :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem trap_L23_tauceti_bare_change_or_show_rejected :
    isChangeOrShowTacticLine (kwChangeTactic ++ ['x']) = true ∧
    isChangeOrShowTacticLine (kwShowTactic ++ ['x']) = true ∧
    hasNoBareChangeOrShowChars (kwChangeTactic ++ ['x']) = false ∧
    hasNoBareChangeOrShowChars (['-','-','\n'] ++ kwChangeTactic ++ ['x']) = true :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem trap_L24_tauceti_module_doc_process_jargon_rejected :
    extractModuleDocstringsChars ['/','-','!','P','R',' ','#','1','-','/'] = ['P','R',' ','#','1','\n'] ∧
    hasCleanModuleDocstringChars ['/','-','!','P','R',' ','#','1','-','/'] = false ∧
    hasCleanModuleDocstringChars ['/','-','!','o','k','-','/'] = true :=
  ⟨by decide, by decide, by decide⟩

end MorpheusPalomarBot
