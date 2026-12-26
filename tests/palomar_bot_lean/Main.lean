-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import PalomarBot

/-!
# Morpheus Palomar & TauCeti Bot CLI (Capability-Sandboxed Pure Lean 4.36.0)

Uses only `IO.getStdin` and `IO.println` — zero filesystem access, zero
subprocess spawning, zero `partial`, zero `unsafe`.
-/

@[expose] public section

open MorpheusPalomarBot

/-- Read framed package sections (`===FILE:<key>===`) from stdin lines. -/
def parseFramedPayload (input : String) : PackageSnapshot :=
  let rec go (lines : List String) (curKey : String) (pkg : PackageSnapshot) : PackageSnapshot :=
    match lines with
    | [] => pkg
    | l :: ls =>
      if l.startsWith "===FILE:" && l.endsWith "===" then
        let key := ((l.drop 8).dropEnd 3).toString
        go ls key pkg
      else if l == "===END===" then
        pkg
      else
        let appendField (old : String) : String :=
          if old.isEmpty then l else old ++ "\n" ++ l
        let pkg' :=
          match curKey with
          | "name" => { pkg with name := trimLine l }
          | "tauceti_cap" => { pkg with enforceTauCetiLineCap := trimLine l != "false" }
          | "submit_ready" => { pkg with enforceSubmitReadiness := trimLine l == "true" }
          | "Challenge.lean" => { pkg with challengeSrc := appendField pkg.challengeSrc }
          | "Solution.lean" => { pkg with solutionSrc := appendField pkg.solutionSrc }
          | "Audit.lean" => { pkg with auditSrc := appendField pkg.auditSrc }
          | "lakefile.toml" => { pkg with lakefileSrc := appendField pkg.lakefileSrc }
          | "lake-manifest.json" => { pkg with manifestSrc := appendField pkg.manifestSrc }
          | "formalization.yaml" => { pkg with yamlSrc := appendField pkg.yamlSrc }
          | "comparator.json" => { pkg with comparatorSrc := appendField pkg.comparatorSrc }
          | _ => pkg
        go ls curKey pkg'
  go (splitLines input) ""
    { name := "stdin_package"
      challengeSrc := ""
      solutionSrc := ""
      auditSrc := ""
      lakefileSrc := ""
      manifestSrc := ""
      yamlSrc := ""
      comparatorSrc := ""
      enforceTauCetiLineCap := true
      enforceSubmitReadiness := false }

def readAllStdin : IO String := do
  let stdin ← IO.getStdin
  -- Bounded structural loop (max 250000 lines, zero `partial`)
  let rec loop (fuel : Nat) (acc : List String) : IO String := do
    match fuel with
    | 0 => pure (String.intercalate "" acc.reverse)
    | fuel' + 1 =>
      let line ← stdin.getLine
      if line.isEmpty then
        pure (String.intercalate "" acc.reverse)
      else
        loop fuel' (line :: acc)
  loop 250000 []

/-- Read framed upstream TauCeti preflight sections (`===FILE:<key>===`) from stdin lines. -/
def parseTauCetiPayload (input : String) : TauCetiRunSnapshot :=
  let rec go (lines : List String) (curKey : String) (snap : TauCetiRunSnapshot) : TauCetiRunSnapshot :=
    match lines with
    | [] => snap
    | l :: ls =>
      if l.startsWith "===FILE:" && l.endsWith "===" then
        let key := ((l.drop 8).dropEnd 3).toString
        go ls key snap
      else if l == "===END===" then
        snap
      else
        let appendField (old : String) : String :=
          if old.isEmpty then l else old ++ "\n" ++ l
        let snap' :=
          match curKey with
          | "module_path" => { snap with modulePath := trimLine l }
          | "module.lean" => { snap with moduleSrc := appendField snap.moduleSrc }
          | "pr_title" => { snap with prTitle := trimLine l }
          | "pr_body" => { snap with prBody := appendField snap.prBody }
          | _ => snap
        go ls curKey snap'
  go (splitLines input) ""
    { modulePath := ""
      moduleSrc := ""
      prTitle := ""
      prBody := "" }

/-- Unescape `\\n`, `\\r`, `\\t`, `\\\\` for single-line batch differential fuzzing. -/
def unescapeBatchLine (s : String) : String :=
  let rec go : List Char → List Char → List Char
    | [], acc => acc.reverse
    | '\\' :: 'n' :: rest, acc => go rest ('\n' :: acc)
    | '\\' :: 'r' :: rest, acc => go rest ('\r' :: acc)
    | '\\' :: 't' :: rest, acc => go rest ('\t' :: acc)
    | '\\' :: '\\' :: rest, acc => go rest ('\\' :: acc)
    | c :: rest, acc => go rest (c :: acc)
  String.ofList (go s.toList [])

/-- Escape `\\`, `\n`, `\r`, `\t` for single-line batch differential fuzzing output. -/
def escapeBatchLine (s : String) : String :=
  let rec go : List Char → List Char → List Char
    | [], acc => acc.reverse
    | '\\' :: rest, acc => go rest ('\\' :: '\\' :: acc)
    | '\n' :: rest, acc => go rest ('n' :: '\\' :: acc)
    | '\r' :: rest, acc => go rest ('r' :: '\\' :: acc)
    | '\t' :: rest, acc => go rest ('t' :: '\\' :: acc)
    | c :: rest, acc => go rest (c :: acc)
  String.ofList (go s.toList [])

def runLexBatch : IO UInt32 := do
  let payload ← readAllStdin
  let rawLines := splitLines payload
  -- Drop trailing empty string produced by trailing newline
  let lines :=
    match rawLines.reverse with
    | "" :: revRest => revRest.reverse
    | _ => rawLines
  for line in lines do
    let decoded := unescapeBatchLine line
    let stripped := stripLeanCommentsAndStrings decoded
    IO.println (escapeBatchLine stripped)
  pure 0

def runSelfTest (emitJson : Bool := false) : IO UInt32 := do
  let results := runSelfTestTraps
  let failed := results.filter fun p => !p.2
  if failed.isEmpty then
    let summary := String.intercalate "," (results.map fun p => p.1 ++ "=OK")
    let receipt := toHex64 (fnv1a64 summary)
    if emitJson then
      IO.println s!"\{\"schema\":\"morpheus.verdict.v1\",\"engine\":\"palomar_bot_lean\",\"language\":\"Pure Lean 4.36.0\",\"status\":\"PASS\",\"traps_passed\":{results.length},\"traps_total\":{results.length},\"digest\":\"fnv=0x{receipt}\"}"
    else
      IO.println s!"[PASS] Morpheus Palomar & TauCeti Bot (Pure Lean 4.36.0): {results.length}/{results.length} traps (L01-L30) OK (fnv=0x{receipt})"
    pure 0
  else
    if emitJson then
      IO.println s!"\{\"schema\":\"morpheus.verdict.v1\",\"engine\":\"palomar_bot_lean\",\"language\":\"Pure Lean 4.36.0\",\"status\":\"FAIL\",\"traps_passed\":{results.length - failed.length},\"traps_total\":{results.length},\"digest\":\"fnv=0x0000000000000000\"}"
    else
      for p in failed do
        IO.println s!"[FAIL] Trap {p.1} failed"
    pure 1

def main (args : List String) : IO UInt32 := do
  if args.contains "--lex-batch" then
    runLexBatch
  else if args.contains "--audit-stdin" then
    let payload ← readAllStdin
    let pkg := parseFramedPayload payload
    let rep := auditPackage pkg
    let hex := toHex64 rep.receipt
    if rep.passed then
      IO.println s!"[PASS] Palomar/TauCeti Lean Bot ({rep.pkgName}): 18/18 rules OK (fnv=0x{hex})"
      pure 0
    else
      IO.println s!"[FAIL] Palomar/TauCeti Lean Bot ({rep.pkgName}): {rep.errors.length} failure(s) (fnv=0x{hex})"
      for err in rep.errors do
        IO.println s!"  - {err}"
      pure 1
  else if args.contains "--audit-tauceti-stdin" then
    let payload ← readAllStdin
    let snap := parseTauCetiPayload payload
    let rep := auditTauCetiRun snap
    let hex := toHex64 rep.receipt
    if rep.passed then
      IO.println s!"[PASS] Upstream TauCeti Preflight ({rep.pkgName}): L15-L24 rules OK (fnv=0x{hex})"
      pure 0
    else
      IO.println s!"[FAIL] Upstream TauCeti Preflight ({rep.pkgName}): {rep.errors.length} failure(s) (fnv=0x{hex})"
      for err in rep.errors do
        IO.println s!"  - {err}"
      pure 1
  else
    runSelfTest (emitJson := args.contains "--json")
