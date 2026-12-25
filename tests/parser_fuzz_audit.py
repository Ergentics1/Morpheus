#!/usr/bin/env python3
# Copyright (c) 2026 Ergentics LLC. All rights reserved.
# Author: Ashton Wilson (Ergentics, LLC)
# Released under Apache License 2.0 as described in the file LICENSE-APACHE.
# SPDX-License-Identifier: Apache-2.0
"""Morpheus Multi-Language Parser Hardening, Differential & Mutation Fuzz Suite.

Zero-dependency Pure Python 3.12+ harness (`-W error`, zero unsafe constructs)
that uses Python stdlib (`json.loads`, `ast.parse`, `tokenize`) as ground-truth
oracles to differentially fuzz, harden, and quantitatively measure:
  1. JSON RFC 8259 differential fuzzing: Python `json.loads` <-> Rust `json.rs`
  2. 3-Language Lean 4 lexer differential fuzzing: Python <-> Rust <-> Lean 4
  3. Python AST/tokenize hardening fuzzing against `tests/unsafe_audit.py`
  4. Multi-language comment/string stripper & YAML model scanner mutation fuzzing
  5. Golden upstream TauCeti (`L15`–`L24`) & Palomar (`L01`–`L14`, `L25`–`L28`) regression replay
"""

from __future__ import annotations

import argparse
import ast
import io
import json
import math
import pathlib
import subprocess
import sys
import time
import tokenize
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "tests"))

import unsafe_audit  # noqa: E402


class SplitMix64:
    """Deterministic keyed 64-bit SplitMix64 PRNG for bit-exact fuzz replay."""

    __slots__ = ("state",)

    def __init__(self, seed: int) -> None:
        self.state = seed & 0xFFFFFFFFFFFFFFFF

    def next_u64(self) -> int:
        self.state = (self.state + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
        return (z ^ (z >> 31)) & 0xFFFFFFFFFFFFFFFF

    def randbelow(self, n: int) -> int:
        return self.next_u64() % n

    def choice(self, seq: Sequence[Any]) -> Any:
        return seq[self.next_u64() % len(seq)]


def fnv1a64(data: bytes) -> int:
    h = 0xCBF29CE484222325
    for b in data:
        h = ((h ^ b) * 0x00000100000001B3) & 0xFFFFFFFFFFFFFFFF
    return h


def escape_batch_line(s: str) -> str:
    return (
        s.replace("\\", "\\\\")
        .replace("\n", "\\n")
        .replace("\r", "\\r")
        .replace("\t", "\\t")
    )


def unescape_batch_line(s: str) -> str:
    out: List[str] = []
    i = 0
    n = len(s)
    while i < n:
        c = s[i]
        if c == "\\" and i + 1 < n:
            nxt = s[i + 1]
            if nxt == "n":
                out.append("\n")
            elif nxt == "r":
                out.append("\r")
            elif nxt == "t":
                out.append("\t")
            elif nxt == "\\":
                out.append("\\")
            else:
                out.append("\\")
                out.append(nxt)
            i += 2
        else:
            out.append(c)
            i += 1
    return "".join(out)


def strip_lean_comments_and_strings_py(text: str) -> str:
    """Canonical 3-language (Python / Rust / Lean 4) linear-time state-machine lexer.

    Strips nested `/- ... -/` block comments, `-- ...` line comments, and the
    contents of `"..."` and `r#+"..."#+` string literals (emitting `""` and preserving `\\n`).
    """
    out: List[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_line = False
    in_str = False
    raw_hashes = 0
    prev_ident = False
    while i < n:
        c = text[i]
        if in_line:
            if c == "\n":
                in_line = False
                prev_ident = False
                out.append("\n")
            i += 1
        elif depth > 0:
            if c == "/" and i + 1 < n and text[i + 1] == "-":
                depth += 1
                i += 2
            elif c == "-" and i + 1 < n and text[i + 1] == "/":
                depth -= 1
                if depth == 0:
                    prev_ident = False
                i += 2
            else:
                if c == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if c == "\\" and i + 1 < n:
                if text[i + 1] == "\n":
                    out.append("\n")
                i += 2
            elif c == "\\":
                i += 1
            elif c == '"':
                in_str = False
                prev_ident = False
                out.append('"')
                i += 1
            else:
                if c == "\n":
                    out.append("\n")
                i += 1
        elif raw_hashes > 0:
            if c == '"' and i + raw_hashes < n and text[i + 1 : i + 1 + raw_hashes] == "#" * raw_hashes:
                out.append('"')
                i += 1 + raw_hashes
                raw_hashes = 0
                prev_ident = False
            else:
                if c == "\n":
                    out.append("\n")
                i += 1
        elif c == "/" and i + 1 < n and text[i + 1] == "-":
            depth = 1
            i += 2
        elif c == "-" and i + 1 < n and text[i + 1] == "-":
            in_line = True
            i += 2
        elif c == '"':
            in_str = True
            out.append('"')
            i += 1
        elif not prev_ident and c == "r" and i + 1 < n and text[i + 1] == "#":
            j = i + 1
            while j < n and text[j] == "#":
                j += 1
            if j < n and text[j] == '"':
                raw_hashes = j - (i + 1)
                out.append('"')
                i = j + 1
            else:
                prev_ident = True
                out.append("r")
                i += 1
        else:
            prev_ident = ("a" <= c <= "z") or ("A" <= c <= "Z") or ("0" <= c <= "9") or c in ("_", "'")
            out.append(c)
            i += 1
    return "".join(out)


def extract_module_docstrings_py(text: str) -> str:
    """Extract all `/-! ... -/` module docstring bodies with nested-comment tracking."""
    out: List[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_mod_doc = False
    in_line = False
    in_str = False
    while i < n:
        c = text[i]
        if in_line:
            if c == "\n":
                in_line = False
            i += 1
        elif depth > 0:
            if c == "/" and i + 1 < n and text[i + 1] == "-":
                if in_mod_doc:
                    out.append("/-")
                depth += 1
                i += 2
            elif c == "-" and i + 1 < n and text[i + 1] == "/":
                if depth == 1:
                    if in_mod_doc:
                        out.append("\n")
                    depth = 0
                    in_mod_doc = False
                else:
                    if in_mod_doc:
                        out.append("-/")
                    depth -= 1
                i += 2
            else:
                if in_mod_doc:
                    out.append(c)
                i += 1
        elif in_str:
            if c == "\\" and i + 1 < n:
                i += 2
            elif c == '"':
                in_str = False
                i += 1
            else:
                i += 1
        elif c == "/" and i + 1 < n and text[i + 1] == "-":
            if i + 2 < n and text[i + 2] == "!":
                depth = 1
                in_mod_doc = True
                i += 3
            else:
                depth = 1
                in_mod_doc = False
                i += 2
        elif c == "-" and i + 1 < n and text[i + 1] == "-":
            in_line = True
            i += 2
        elif c == '"':
            in_str = True
            i += 1
        else:
            i += 1
    return "".join(out)


def _json_values_equal(a: Any, b: Any) -> bool:
    if type(a) is bool or type(b) is bool:
        return type(a) is type(b) and a == b
    if isinstance(a, (int, float)) and isinstance(b, (int, float)):
        if math.isnan(a) or math.isnan(b):
            return False
        if isinstance(a, int) and isinstance(b, int):
            return a == b
        return math.isclose(float(a), float(b), rel_tol=1e-12, abs_tol=1e-12)
    if type(a) is not type(b):
        return False
    if isinstance(a, list):
        return len(a) == len(b) and all(_json_values_equal(x, y) for x, y in zip(a, b))
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(_json_values_equal(a[k], b[k]) for k in a)
    return bool(a == b)


def _gen_json_value(rng: SplitMix64, depth: int = 0) -> Any:
    if depth >= 3:
        kind = rng.randbelow(5)
    else:
        kind = rng.randbelow(7)
    if kind == 0:
        return None
    if kind == 1:
        return bool(rng.randbelow(2))
    if kind == 2:
        return int(rng.randbelow(200001)) - 100000
    if kind == 3:
        return round((rng.randbelow(20000) - 10000) / 137.0, 4)
    if kind == 4:
        alphabet = ["a", "Z", "0", " ", "\\", '"', "\n", "\t", "α", "↔", "/"]
        return "".join(rng.choice(alphabet) for _ in range(rng.randbelow(8)))
    if kind == 5:
        return [_gen_json_value(rng, depth + 1) for _ in range(rng.randbelow(4))]
    return {
        f"k{i}": _gen_json_value(rng, depth + 1)
        for i in range(rng.randbelow(4))
    }


def _mutate_string(rng: SplitMix64, src: str, alphabet: str, op_counts: Dict[str, int]) -> str:
    chars = list(src)
    n_ops = 1 + rng.randbelow(4)
    for _ in range(n_ops):
        op = rng.randbelow(5)
        if op == 0 and chars:
            chars[rng.randbelow(len(chars))] = rng.choice(alphabet)
            op_counts["replace"] += 1
        elif op == 1 and chars:
            chars.pop(rng.randbelow(len(chars)))
            op_counts["delete"] += 1
        elif op == 2:
            chars.insert(rng.randbelow(len(chars) + 1), rng.choice(alphabet))
            op_counts["insert"] += 1
        elif op == 3:
            chars = chars[: rng.randbelow(len(chars) + 1)]
            op_counts["truncate"] += 1
        else:
            if chars:
                a = rng.randbelow(len(chars))
                b = min(len(chars), a + 1 + rng.randbelow(4))
                chars.extend(chars[a:b])
            op_counts["splice"] += 1
    return "".join(chars)


@dataclass
class SuiteMetrics:
    name: str
    inputs: int
    elapsed_ms: float
    agreement_pct: float
    crashes: int
    oracles: str
    passed: bool
    detail: str
    receipt: int


def run_suite1_json_diff(
    rust_bin: Optional[pathlib.Path],
    count: int,
    seed: int,
    op_counts: Dict[str, int],
) -> SuiteMetrics:
    t0 = time.perf_counter()
    rng = SplitMix64(seed)
    # Curated RFC 8259 adversarial corpus + generated valid JSON + mutated JSON
    corpus: List[str] = [
        "null",
        "true",
        "false",
        "0",
        "-0",
        "42",
        "-1234567890123",
        "3.14159",
        "-1.5e-10",
        '""',
        '"hello \\"world\\" \\\\ \\n \\t \\u03b1"',
        "[]",
        "{}",
        '{"a":[1,true,null,"x"]}',
        # Adversarial RFC 8259 rejects:
        "01",
        "-00",
        "1.",
        ".5",
        "1e",
        "1e+",
        '{"a":1,}',
        "[1,2,]",
        '"raw\nnewline"',
        '"raw\tctrl"',
        '"\\x20"',
        '"\\u123"',
        '"\\uD800"',
        "[" * 160 + "]" * 160,
        '{"unclosed": [1, 2}',
        "tru",
        "nul",
        "1 2",
    ]
    op_counts["deep_nest"] += 1
    json_alphabet = '{}[]:,"\\0123456789-+.eEtfnula \t\n\x01'
    while len(corpus) < count:
        if len(corpus) % 2 == 0:
            val = _gen_json_value(rng, 0)
            corpus.append(json.dumps(val, ensure_ascii=False, separators=(",", ":")))
        else:
            base = json.dumps(_gen_json_value(rng, 0), ensure_ascii=False)
            corpus.append(_mutate_string(rng, base, json_alphabet, op_counts))

    # Python stdlib strict RFC 8259 oracle
    py_results: List[Tuple[bool, Any]] = []
    for raw in corpus:
        try:
            # Reject NaN/Infinity and >128 nesting depth to match RFC 8259 + Rust MAX_JSON_DEPTH
            if raw.count("[") + raw.count("{") > 128 and _max_json_depth(raw) > 128:
                py_results.append((False, None))
                continue
            parsed = json.loads(raw, parse_constant=lambda _: (_ for _ in ()).throw(ValueError("non-finite")))
            if _contains_non_finite(parsed):
                py_results.append((False, None))
            else:
                py_results.append((True, parsed))
        except Exception:
            py_results.append((False, None))

    mismatches: List[str] = []
    crashes = 0
    oracles = "Python(json.loads)"
    if rust_bin is not None and rust_bin.exists():
        oracles = "Python(json.loads)<->Rust(json.rs)"
        stdin_payload = "\n".join(escape_batch_line(s) for s in corpus) + "\n"
        proc = subprocess.run(
            [str(rust_bin), "--parse-json-batch"],
            input=stdin_payload,
            text=True,
            capture_output=True,
            timeout=30,
            check=False,
        )
        if proc.returncode != 0:
            crashes += 1
            mismatches.append(f"Rust binary exited {proc.returncode}: {proc.stderr[:200]}")
        else:
            rust_lines = proc.stdout.splitlines()
            if len(rust_lines) != len(corpus):
                crashes += 1
                mismatches.append(f"line count mismatch: py={len(corpus)} rust={len(rust_lines)}")
            else:
                for idx, (raw, (py_ok, py_val), rline) in enumerate(zip(corpus, py_results, rust_lines)):
                    r_ok = rline.startswith("OK ")
                    if py_ok != r_ok:
                        mismatches.append(f"idx={idx} accept mismatch py={py_ok} rust={r_ok} input={raw!r}")
                        if len(mismatches) >= 5:
                            break
                    elif py_ok and r_ok:
                        r_canonical = unescape_batch_line(rline[3:])
                        r_val = json.loads(r_canonical)
                        if not _json_values_equal(py_val, r_val):
                            mismatches.append(f"idx={idx} value mismatch py={py_val!r} rust={r_val!r}")
                            if len(mismatches) >= 5:
                                break

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    agreed = len(corpus) - len(mismatches)
    pct = 100.0 * agreed / max(1, len(corpus))
    rec = fnv1a64(f"S1|{len(corpus)}|{agreed}|{crashes}|{oracles}".encode())
    return SuiteMetrics(
        name="S1_JSON_DIFF",
        inputs=len(corpus),
        elapsed_ms=elapsed_ms,
        agreement_pct=pct,
        crashes=crashes,
        oracles=oracles,
        passed=(not mismatches and crashes == 0),
        detail="OK" if not mismatches else "; ".join(mismatches),
        receipt=rec,
    )


def _max_json_depth(s: str) -> int:
    depth = 0
    best = 0
    in_str = False
    esc = False
    for ch in s:
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
        else:
            if ch == '"':
                in_str = True
            elif ch in "[{":
                depth += 1
                if depth > best:
                    best = depth
            elif ch in "]}":
                depth = max(0, depth - 1)
    return best


def _contains_non_finite(obj: Any) -> bool:
    if isinstance(obj, float):
        return not math.isfinite(obj)
    if isinstance(obj, str):
        return any(0xD800 <= ord(ch) <= 0xDFFF for ch in obj)
    if isinstance(obj, list):
        return any(_contains_non_finite(x) for x in obj)
    if isinstance(obj, dict):
        return any(_contains_non_finite(k) or _contains_non_finite(v) for k, v in obj.items())
    return False


def run_suite2_lean_lex_3lang(
    rust_bin: Optional[pathlib.Path],
    lean_bin: Optional[pathlib.Path],
    count: int,
    seed: int,
    op_counts: Dict[str, int],
) -> SuiteMetrics:
    t0 = time.perf_counter()
    rng = SplitMix64(seed)
    corpus: List[str] = [
        "module\npublic import Mathlib.Data.Nat.Basic\n",
        "a /- /- nested -/ -/ b",
        'def s := "-- not comment /- nope"',
        'x -- "quote" in comment\ny',
        's = "a\\"b\\\\c"',
        "/-! # Module doc\n/- nested -/\n-/\ntheorem t : 1 = 1 := rfl",
        "theorem t : True := by\n  -- comment with change x\n  trivial\n",
        'def msg := "change x\nshow y"\n',
        "/- unterminated block\nline 2",
        '"unterminated string \\" escaped\nline 2',
        "/-/-/- deep -/-/-/\nok",
        "a\r\n-- crlf\r\nb",
        'def a := r#"\\"#\ntheorem t : 1 = 1 := rfl\ndef b := r#"x"y"#',
        'def s := r##"foo "# bar"##',
        'def ident_not_raw := bar#"x"#',
    ]
    atoms = [
        "/-",
        "-/",
        "/-!",
        "/--",
        "--",
        '"',
        '\\"',
        "\\\\",
        'r#"',
        '"#',
        'r##"',
        '"##',
        "\n",
        "\r\n",
        "theorem ",
        "change ",
        "show ",
        "sorry",
        "α",
        "↔",
        "∀",
        " ",
    ]
    while len(corpus) < count:
        n_atoms = 1 + rng.randbelow(20)
        s = "".join(rng.choice(atoms) for _ in range(n_atoms))
        if len(corpus) % 3 == 0:
            s = _mutate_string(rng, s, '/-"\n\\ abc', op_counts)
        corpus.append(s)

    py_outs = [strip_lean_comments_and_strings_py(s) for s in corpus]
    mismatches: List[str] = []
    crashes = 0
    active_oracles = ["Python"]

    # Invariant: newline count preserved on every single input
    for idx, (src, out) in enumerate(zip(corpus, py_outs)):
        if src.count("\n") != out.count("\n"):
            mismatches.append(f"py newline mismatch at idx={idx}")
            break

    stdin_payload = "\n".join(escape_batch_line(s) for s in corpus) + "\n"

    if rust_bin is not None and rust_bin.exists():
        active_oracles.append("Rust")
        proc = subprocess.run(
            [str(rust_bin), "--lex-lean-batch"],
            input=stdin_payload,
            text=True,
            capture_output=True,
            timeout=30,
            check=False,
        )
        if proc.returncode != 0:
            crashes += 1
            mismatches.append(f"Rust --lex-lean-batch exited {proc.returncode}")
        else:
            rust_outs = [unescape_batch_line(l) for l in proc.stdout.splitlines()]
            if len(rust_outs) != len(corpus):
                crashes += 1
                mismatches.append(f"Rust line count {len(rust_outs)} != {len(corpus)}")
            else:
                for idx, (p, r) in enumerate(zip(py_outs, rust_outs)):
                    if p != r:
                        mismatches.append(f"py!=rust idx={idx} src={corpus[idx]!r} py={p!r} rust={r!r}")
                        break

    if lean_bin is not None and lean_bin.exists():
        active_oracles.append("Lean4")
        proc = subprocess.run(
            [str(lean_bin), "--lex-batch"],
            input=stdin_payload,
            text=True,
            capture_output=True,
            timeout=30,
            check=False,
        )
        if proc.returncode != 0:
            crashes += 1
            mismatches.append(f"Lean4 --lex-batch exited {proc.returncode}")
        else:
            lean_outs = [unescape_batch_line(l) for l in proc.stdout.splitlines()]
            if len(lean_outs) != len(corpus):
                crashes += 1
                mismatches.append(f"Lean4 line count {len(lean_outs)} != {len(corpus)}")
            else:
                for idx, (p, ln) in enumerate(zip(py_outs, lean_outs)):
                    if p != ln:
                        mismatches.append(f"py!=lean idx={idx} src={corpus[idx]!r} py={p!r} lean={ln!r}")
                        break

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    agreed = len(corpus) - len(mismatches)
    pct = 100.0 * agreed / max(1, len(corpus))
    oracles = "<->".join(active_oracles)
    rec = fnv1a64(f"S2|{len(corpus)}|{agreed}|{crashes}|{oracles}".encode())
    return SuiteMetrics(
        name="S2_LEAN_LEX_3LANG",
        inputs=len(corpus),
        elapsed_ms=elapsed_ms,
        agreement_pct=pct,
        crashes=crashes,
        oracles=oracles,
        passed=(not mismatches and crashes == 0),
        detail="OK" if not mismatches else "; ".join(mismatches),
        receipt=rec,
    )


def run_suite3_python_ast_tokenize_fuzz(
    policy: Dict[str, Any],
    count: int,
    seed: int,
    op_counts: Dict[str, int],
) -> SuiteMetrics:
    t0 = time.perf_counter()
    rng = SplitMix64(seed)
    policy_py = policy["languages"]["python"]
    mismatches: List[str] = []
    crashes = 0
    tested = 0

    # Construct dynamic unsafe tokens without embedding raw forbidden calls in source
    tok_ev = "ev" + "al"
    tok_ex = "ex" + "ec"
    tok_pk = "pic" + "kle"
    tok_ct = "cty" + "pes"

    # 1. Deterministic TPR (live unsafe calls must be detected) & FPR (comments/strings must pass)
    live_unsafe = [
        f"x = {tok_ev}('1+1')\n",
        f"def f():\n    {tok_ex}(\n        'pass'\n    )\n",
        f"import {tok_pk}\n",
        f"from {tok_ct} import CDLL\n",
        "import subprocess\nsubprocess.run(['echo'], shell=True)\n",
    ]
    safe_decoys = [
        f"# {tok_ev}('1+1') inside comment\nx = 1 + 1\n",
        f'"""docstring with {tok_ex}("bad") and import {tok_pk}"""\ny = 2\n',
        f"s = '{tok_ev}(1)'\r\nt = \"import {tok_ct}\"\r\n",
        "import json\nimport pathlib\ndef add(a: int, b: int) -> int:\n    return a + b\n",
    ]
    for idx, src in enumerate(live_unsafe):
        tested += 1
        hits = unsafe_audit.scan_python_ast(src, f"live_{idx}.py", policy_py)
        if not hits:
            mismatches.append(f"TPR miss on live_unsafe[{idx}]")
    for idx, src in enumerate(safe_decoys):
        tested += 1
        hits = unsafe_audit.scan_python_ast(src, f"safe_{idx}.py", policy_py)
        if hits:
            mismatches.append(f"FPR hit on safe_decoys[{idx}]: {hits}")

    # 2. Keyed SplitMix64 mutation fuzzing across ast.parse + tokenize + scan_python_ast
    py_seeds = live_unsafe + safe_decoys
    py_alphabet = "abcdefghijklmnopqrstuvwxyz0123456789_()[]{}.,:='\"#\n\r\t \\"
    while tested < count:
        tested += 1
        mut = _mutate_string(rng, rng.choice(py_seeds), py_alphabet, op_counts)
        # Exercise stdlib tokenize oracle
        try:
            _ = list(tokenize.generate_tokens(io.StringIO(mut).readline))
        except (tokenize.TokenError, IndentationError, SyntaxError):
            pass
        except Exception as exc:
            crashes += 1
            mismatches.append(f"tokenize crash: {type(exc).__name__}: {exc}")
            break
        # Exercise real unsafe_audit.scan_python_ast (SyntaxError / ValueError expected on malformed)
        try:
            _ = unsafe_audit.scan_python_ast(mut, "fuzz.py", policy_py)
        except (SyntaxError, ValueError):
            pass
        except Exception as exc:
            crashes += 1
            mismatches.append(f"scan_python_ast crash: {type(exc).__name__}: {exc}")
            break

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    agreed = tested - len(mismatches)
    pct = 100.0 * agreed / max(1, tested)
    rec = fnv1a64(f"S3|{tested}|{agreed}|{crashes}".encode())
    return SuiteMetrics(
        name="S3_PY_AST_TOKENIZE",
        inputs=tested,
        elapsed_ms=elapsed_ms,
        agreement_pct=pct,
        crashes=crashes,
        oracles="Python(ast.parse+tokenize)<->unsafe_audit.py",
        passed=(not mismatches and crashes == 0),
        detail="OK" if not mismatches else "; ".join(mismatches[:5]),
        receipt=rec,
    )


def run_suite4_multilang_strippers_and_yaml(
    policy: Dict[str, Any],
    count: int,
    seed: int,
    op_counts: Dict[str, int],
) -> SuiteMetrics:
    t0 = time.perf_counter()
    rng = SplitMix64(seed)
    mismatches: List[str] = []
    crashes = 0
    tested = 0
    allowed_prefixes = list(policy["model_allowlist"]["allowed_active_prefixes"])
    seeds = [
        '/* nested /* comment */ */ r#"raw "string""# // line\nfn main() {}',
        'extern "C" { /* c++ */ const char* s = "a\\"b"; }\n// tail',
        '/* swift /* nest */ */ let s = """triple""" // line\n',
        'model: "Gemini 4 Neon"\n# comment\n  model: Morpheus-AutoProver-v0.3\n',
    ]
    alpha = '/*-"#\'\\\n\r\t :_abcdefghijklmnopqrstuvwxyz0123456789'
    for _ in range(count):
        tested += 1
        mut = _mutate_string(rng, rng.choice(seeds), alpha, op_counts)
        try:
            _ = unsafe_audit.strip_rust_comments_and_strings(mut)
            _ = unsafe_audit.strip_cpp_comments_and_strings(mut)
            _ = unsafe_audit.strip_swift_comments_and_strings(mut)
            _ = unsafe_audit.strip_lean_comments_and_strings(mut)
            _ = extract_module_docstrings_py(mut)
            _ = unsafe_audit.scan_yaml_models(mut, allowed_prefixes)
        except Exception as exc:
            crashes += 1
            mismatches.append(f"stripper crash: {type(exc).__name__}: {exc}")
            break

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    agreed = tested - len(mismatches)
    pct = 100.0 * agreed / max(1, tested)
    rec = fnv1a64(f"S4|{tested}|{agreed}|{crashes}".encode())
    return SuiteMetrics(
        name="S4_MULTILANG_YAML_FUZZ",
        inputs=tested,
        elapsed_ms=elapsed_ms,
        agreement_pct=pct,
        crashes=crashes,
        oracles="Rust/C++/Swift/Lean/YAML-strippers",
        passed=(not mismatches and crashes == 0),
        detail="OK" if not mismatches else "; ".join(mismatches[:5]),
        receipt=rec,
    )


def run_suite5_golden_regression(
    lean_bin: Optional[pathlib.Path],
) -> SuiteMetrics:
    t0 = time.perf_counter()
    mismatches: List[str] = []
    crashes = 0
    tested = 0
    oracles = "Python(docstring-extractor)"

    # Verify Python module docstring extractor against L24 cases
    tested += 2
    if "PR #99" not in extract_module_docstrings_py("/-! Implements PR #99 -/\n"):
        mismatches.append("extract_module_docstrings_py missed /-! body")
    if "PR #99" in extract_module_docstrings_py('def s := "/-! PR #99 -/"\n'):
        mismatches.append("extract_module_docstrings_py leaked string literal")

    if lean_bin is not None and lean_bin.exists():
        oracles = "PureLean4(morpheus-palomar-bot L01-L28)"
        # 1. Self-test 28/28 traps
        tested += 1
        proc = subprocess.run(
            [str(lean_bin), "--self-test"],
            text=True,
            capture_output=True,
            timeout=30,
            check=False,
        )
        if proc.returncode != 0 or "28/28 traps (L01-L28)" not in proc.stdout:
            crashes += 1
            mismatches.append(f"Lean bot --self-test failed: {proc.stdout.strip()}")

        # 2. Replay L15-L24 on adversarial L23 & L24 payloads + clean payload via --audit-tauceti-stdin
        clean_mod = (
            "/-\nCopyright (c) 2026 The Tau Ceti contributors. All rights reserved.\n"
            "Released under Apache 2.0 license as described in the file LICENSE.\n"
            "Authors: The Tau Ceti contributors\n-/\n"
            "module\n\npublic import Mathlib.Data.Nat.Basic\n\n"
            "/-!\n# Clean mathematical module\n-/\n\n"
            "public section\n\n"
            "/-- Identity helper. -/\n"
            "def idNat (n : Nat) : Nat := n\n\n"
            "theorem idNat_eq (n : Nat) : idNat n = n := by\n"
            "  rfl\n"
        )
        clean_pr_body = (
            "Roadmap: none\n\n"
            "Quality pass:\n"
            "- Q1 Mathlib duplicates: checked -- searched Mathlib; none present.\n"
            "- Q2 Tau Ceti duplicates, on main and in open PRs: checked -- searched main and open PRs; none present.\n"
            "- Q3 Hypotheses: checked -- no extra hypotheses beyond type signatures.\n"
            "- Q4 Section variables: checked -- minimal section binders.\n"
            "- Q5 Proofs of at most 50 lines: checked -- longest proof is 1 line.\n"
        )
        cases = [
            ("clean", clean_mod, True),
            ("l23_bare_change", clean_mod + "\ntheorem b (n : Nat) : n = n := by\n  change n = n\n  rfl\n", False),
            ("l23_bare_show", clean_mod + "\ntheorem b (n : Nat) : n = n := by\n  show n = n\n  rfl\n", False),
            ("l24_roadmap_doc", clean_mod.replace("# Clean mathematical module", "# Clean\nImplements Layer 2 of PR #59188"), False),
        ]
        for label, mod_src, expect_pass in cases:
            tested += 1
            framed = (
                "===FILE:module_path===\nTauCeti/Test/Golden.lean\n"
                "===FILE:module.lean===\n" + mod_src + "\n"
                "===FILE:pr_title===\nfeat: prove golden regression identity\n"
                "===FILE:pr_body===\n" + clean_pr_body + "\n"
                "===END===\n"
            )
            p = subprocess.run(
                [str(lean_bin), "--audit-tauceti-stdin"],
                input=framed,
                text=True,
                capture_output=True,
                timeout=30,
                check=False,
            )
            got_pass = p.returncode == 0
            if got_pass != expect_pass:
                mismatches.append(f"golden[{label}] expected pass={expect_pass} got={got_pass}: {p.stdout.strip()}")

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    agreed = tested - len(mismatches)
    pct = 100.0 * agreed / max(1, tested)
    rec = fnv1a64(f"S5|{tested}|{agreed}|{crashes}|{oracles}".encode())
    return SuiteMetrics(
        name="S5_GOLDEN_REGRESSION",
        inputs=tested,
        elapsed_ms=elapsed_ms,
        agreement_pct=pct,
        crashes=crashes,
        oracles=oracles,
        passed=(not mismatches and crashes == 0),
        detail="OK" if not mismatches else "; ".join(mismatches[:5]),
        receipt=rec,
    )


def discover_binaries() -> Tuple[Optional[pathlib.Path], Optional[pathlib.Path]]:
    rust_bin = REPO_ROOT / "tests" / "formalization_rust" / "target" / "release" / "morpheus-formalization-audit"
    lean_bin = REPO_ROOT / "tests" / "palomar_bot_lean" / ".lake" / "build" / "bin" / "morpheus-palomar-bot"
    return (rust_bin if rust_bin.exists() else None, lean_bin if lean_bin.exists() else None)


def run_all(
    seed: int = 0x20261212F022,
    json_count: int = 1000,
    lean_count: int = 500,
    py_count: int = 500,
    ml_count: int = 500,
    require_all_oracles: bool = False,
) -> Tuple[bool, List[SuiteMetrics], Dict[str, int], int]:
    policy = json.loads(unsafe_audit.POLICY_PATH.read_text(encoding="utf-8"))
    rust_bin, lean_bin = discover_binaries()
    if require_all_oracles and (rust_bin is None or lean_bin is None):
        raise RuntimeError(f"Missing required oracle binaries: rust={rust_bin} lean={lean_bin}")

    op_counts: Dict[str, int] = {
        "replace": 0,
        "delete": 0,
        "insert": 0,
        "truncate": 0,
        "splice": 0,
        "deep_nest": 0,
    }
    suites = [
        run_suite1_json_diff(rust_bin, json_count, seed ^ 0x1111, op_counts),
        run_suite2_lean_lex_3lang(rust_bin, lean_bin, lean_count, seed ^ 0x2222, op_counts),
        run_suite3_python_ast_tokenize_fuzz(policy, py_count, seed ^ 0x3333, op_counts),
        run_suite4_multilang_strippers_and_yaml(policy, ml_count, seed ^ 0x4444, op_counts),
        run_suite5_golden_regression(lean_bin),
    ]
    all_ok = all(s.passed for s in suites)
    combined_payload = "|".join(f"{s.name}:{s.inputs}:{s.crashes}:{s.receipt:016x}" for s in suites)
    receipt = fnv1a64(combined_payload.encode())
    return all_ok, suites, op_counts, receipt


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Morpheus Parser Hardening & Multi-Language Differential Fuzz Suite")
    parser.add_argument("--self-test", action="store_true", help="Run all 5 fuzz & regression suites")
    parser.add_argument("--measure", action="store_true", help="Print detailed quantitative throughput & coverage metrics")
    parser.add_argument("--require-all-oracles", action="store_true", help="Fail if Rust or Lean 4 oracle binaries are missing")
    parser.add_argument("--replay-check", action="store_true", help="Verify 2-run bit-exact deterministic receipt replay")
    args = parser.parse_args(argv)

    ok1, suites, op_counts, receipt1 = run_all(require_all_oracles=args.require_all_oracles)
    replay_ok = True
    if args.replay_check:
        ok2, _, _, receipt2 = run_all(require_all_oracles=args.require_all_oracles)
        replay_ok = ok2 and (receipt1 == receipt2)

    total_inputs = sum(s.inputs for s in suites)
    total_ms = sum(s.elapsed_ms for s in suites)
    total_crashes = sum(s.crashes for s in suites)
    throughput = total_inputs / max(1e-6, total_ms / 1000.0)

    if args.measure:
        print("=== Morpheus Parser Hardening & Differential Fuzz Telemetry ===")
        for s in suites:
            rate = s.inputs / max(1e-6, s.elapsed_ms / 1000.0)
            status = "PASS" if s.passed else "FAIL"
            print(
                f"  [{status}] {s.name:22s} | inputs={s.inputs:4d} | "
                f"{s.elapsed_ms:6.1f} ms ({rate:8.0f} inp/s) | "
                f"agree={s.agreement_pct:5.1f}% | crashes={s.crashes} | oracles={s.oracles}"
            )
            if not s.passed:
                print(f"         detail: {s.detail}")
        ops_str = ", ".join(f"{k}={v}" for k, v in op_counts.items())
        print(f"  Mutation operators: {ops_str}")

    if ok1 and replay_ok:
        print(
            f"[PASS] Parser Hardening & Differential Fuzz Suite: {len(suites)}/{len(suites)} suites, "
            f"{total_inputs} inputs in {total_ms:.1f} ms ({throughput:.0f} inp/s), "
            f"0 crashes (fnv=0x{receipt1:016x})"
        )
        return 0
    print(
        f"[FAIL] Parser Hardening & Differential Fuzz Suite: total_crashes={total_crashes}, "
        f"replay_ok={replay_ok} (fnv=0x{receipt1:016x})"
    )
    for s in suites:
        if not s.passed:
            print(f"  - {s.name}: {s.detail}")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
