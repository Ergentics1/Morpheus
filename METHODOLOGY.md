# Methodology & Verification Standard

Core thesis, model separation rules, and SWE-sweep verification protocol for **Morpheus**.

## 1. Core Thesis: The Correspondence Principle

> **Every deeper theory must smoothly contain the older theory inside its proven dimensionless regime, with a quantifiable error bound on the mismatch.**

Every theorem, model refinement, asymptotic limit, or numerical implementation in this repository must specify:

1. The **older / limiting theory** being recovered.
2. The **dimensionless regime** where recovery holds (e.g. $2^{-m/2} \ll 1$, $w/\sqrt{m} = O(1)$, $\varphi \to 0$, $1/N \ll 1$, $1/p^2 \ll 1$).
3. A **quantifiable error bound** on the mismatch, verified across multi-point regimes (with explicit out-of-regime negative controls) rather than at a single nominal point.

> **Automated multi-language & formalization enforcement (`CI-15` + `F7`):** The Core Thesis is enforced end-to-end across **5 independent languages** (`Lean 4.36.0` [`tests/correspondence_lean/`](tests/correspondence_lean/), Pure Python [`tests/correspondence_audit.py`](tests/correspondence_audit.py), zero-crate Pure Rust [`tests/correspondence_rust/`](tests/correspondence_rust/), freestanding zero-heap hardware-`FENV` C++20 `g++`/`clang++` [`tests/correspondence_cpp/correspondence_fenv.cpp`](tests/correspondence_cpp/correspondence_fenv.cpp), and Pure Swift 6.4 [`tests/correspondence_swift/correspondence_verify.swift`](tests/correspondence_swift/correspondence_verify.swift)) via [`data/correspondence/correspondence_ledger.json`](data/correspondence/correspondence_ledger.json) / [`CORRESPONDENCE_LEDGER.md`](CORRESPONDENCE_LEDGER.md) (`CI-15`) AND on every formalized theorem in [`data/formalization/statement_ledger.json`](data/formalization/statement_ledger.json) / [`FORMALIZATION_LEDGER.md`](FORMALIZATION_LEDGER.md) (`F7`).

## 2. Non-Conflation Principle: Code Model vs. Data Model

**Do not conflate data with code — they are two different models.**

| Dimension | Code Model | Data Model |
| :--- | :--- | :--- |
| **Role** | Executable algorithms, mathematical operators, formal proofs, generators, and verifiers | Precomputed tables, empirical measurements, external snapshots (e.g. LMFDB), audit logs, RCT datasets |
| **License** | MIT ([`LICENSE`](LICENSE)) | CC BY 4.0 ([`LICENSE-paper`](LICENSE-paper)) |
| **Style** | Deep, thorough, inspectable open-source implementations with tight, to-the-point comments | Immutable, schema-typed, SHA-256-checksummed artifacts with explicit provenance |
| **Location (new `[X]` work)** | Dedicated language/code modules (`ergentics/`, `swiftpp/`, `lean/`, `rust/` — see [`ARCHITECTURE.md`](ARCHITECTURE.md) & [`ERGENTICS.md`](ERGENTICS.md)) | Dedicated artifact directories (`data/`, `data/calibrations/`, `audits/` — see [`CALIBRATIONS.md`](CALIBRATIONS.md)) |

### Anti-Conflation Rules

1. **No circular verification:** Assertions executed over cached JSON/log files validate a stored data snapshot, *not* the underlying mathematical computation. Independent `[X]` verification must recompute from first principles or machine-checked axioms.
2. **Explicit `Code ↔ Data` boundaries:** Code generates data into dedicated output paths with manifest checksums; data ingested by code must pass runtime schema and invariant guards (`R-Type`) before entering deterministic kernels (`D-Type`).
3. **Legacy baseline isolation:** The imported upstream `code/` directory co-locates Python scripts with precomputed `.json`/`.log` data files (and its 5 audit scripts read several of those cached JSON files). It is preserved as the upstream Grok Bot baseline; all new `[X]` code keeps Code and Data strictly separated.

## 3. SWE-Sweep Verification Matrix (`D` / `R` / `P` & Seams)

Every `[X]` cross-verification (tracked in [`CONTRIBUTIONS.md`](CONTRIBUTIONS.md)) and new implementation runs across four classes targeting distinct failure modes:

### Deterministic (`D-Type`)
- **Blind spot:** Fixed-order floating-point assertions pass nominal inputs while masking catastrophic non-associative cancellation or basis-order dependence.
- **Required checks:**
  - Use exact arithmetic (integers, rationals, cyclotomic/algebraic rings, machine-checked Lean 4 proofs) as the ground-truth oracle.
  - Under floating-point evaluation, sweep adversarial summation orders, vertex/basis permutations, and conditioning regimes, asserting explicit error bounds against exact ground truth.

### Runtime (`R-Type`)
- **Blind spot:** Component-wise bounds (`diag(P) > 0`, `|u_i| <= c`) miss global invariants: an off-diagonal spike can render a symmetric covariance matrix indefinite ($\lambda_{\min}(P) < 0$) despite positive diagonals and crash downstream Cholesky solves; a single `NaN` poisons an entire state vector; per-cell clamps miss aggregate conservation caps.
- **Required checks:**
  - Enforce **global invariants**: positive definiteness ($\lambda_{\min} > 0$, Cholesky factorisation), PSD nullity (e.g. connected graph Laplacian), Hermiticity/symmetry, and exact aggregate conservation laws (e.g. $\sum_w \pi(m, w) = \pi(m)$, probability totals summing to $1$).
  - Inject adversarial runtime faults (`NaN`, `±Inf`, indefinite off-diagonal spikes, out-of-domain inputs) and assert clean rejection before state corruption.

### Probabilistic (`P-Type`)
- **Blind spot:** Point-estimate accuracy checks (mean or variance only) miss distributional calibration failures, such as assuming a naive Gaussian under Rung-1 distributional/observational considerations.
- **Required checks:**
  - Evaluate **full distributional calibration** (total variation distance, KL divergence, KS/$\chi^2$ goodness-of-fit, excess kurtosis, tail coverage, and finite-sample correspondence error decay) rather than single-point tolerances.
  - Pair claims with **RCT / controlled baselines** (randomized null ensembles, permutation controls, treatment vs. control comparisons) so effects and calibration bounds are tested against explicit controls.

### Cross-Type Boundary Seams (`D ↔ R ↔ P`)
- **Blind spot:** The most severe failures occur at type boundaries — an uncalibrated or out-of-distribution probabilistic estimator (`P`) feeding an unguarded deterministic kernel/actuator (`D`), or a deterministic simulation (`D`) calling an unkeyed global PRNG (`P`) and destroying bit-exact post-incident replay.
- **Required checks:**
  - **Bit-exact replay (`D ↔ P`):** Never call unkeyed global PRNG state in deterministic tests or simulations; pass explicit, scoped keyed PRNG streams so outcomes are invariant to execution order.
  - **Guarded handoffs (`P → R → D`):** Validate calibration, finiteness, and global structural invariants (`R`) at every boundary before probabilistic outputs drive deterministic logic (`D`).

## 4. Execution Loop (ADPIE) & Anti-Scaffolding Discipline

All engineering, verification, and paper-update work follows the **ADPIE** cycle:

1. **Assess:** Inspect current code, proofs, data models, baseline artifacts, and [`NEGATIVES.md`](NEGATIVES.md).
2. **Diagnose:** Pinpoint root causes, `D`/`R`/`P`/Seam blind spots, Code-vs-Data conflation, hardcoded shortcuts, or correspondence gaps.
3. **Plan:** Specify the real foundation, dimensionless regimes, error bounds, and pre-registered acceptance/RCT criteria before editing code.
4. **Implement:** Lay out deep, first-principles open-source code with tight comments across the target lanes (including Swift++ Triple-Check).
5. **Evaluate:** Execute full `D` / `R` / `P` / Seam SWE-sweeps, verify 3-way agreement and calibration bounds, update [`CONTRIBUTIONS.md`](CONTRIBUTIONS.md) (`[X]`), [`PROVENANCE.md`](PROVENANCE.md), and [`NEGATIVES.md`](NEGATIVES.md), and publish a versioned GitHub release on every paper update.

### No Lingering Scaffolding or Hardcoded Fixtures

- Build the **real foundation** whenever possible instead of placeholder stubs or hardcoded lookup tables.
- Audit continuously for **superseded scaffolding, hardcoded constants, and temporary fixtures**; never allow temporary fixtures to outlive the step that needed them, and never let hardcoded outputs masquerade as live first-principles computation.

### Six-Language Forbid-Unsafe-Code Standard (`CI-16`)

Every maintained Code Model artifact across all six repository languages obeys machine-enforced zero-unsafe locks verified on every PR by [`tests/unsafe_audit.py`](tests/unsafe_audit.py) and its zero-crate `#![forbid(unsafe_code)]` Pure Rust twin [`tests/safety_rust/`](tests/safety_rust/) against [`data/safety/unsafe_policy.json`](data/safety/unsafe_policy.json) / [`SAFETY_LEDGER.md`](SAFETY_LEDGER.md) (see [`MORPHEUS.md`](MORPHEUS.md) §1 for live counts):

1. **Rust Edition 2024:** `[lints.rust] unsafe_code = "forbid"` in every `Cargo.toml`, `#![forbid(unsafe_code)]` on every crate root, zero external crates, and `RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings"` in CI.
2. **Lean 4.36.0:** Zero `unsafe`, `unsafeCast`, `partial`, `@[implemented_by]`, `@[extern]`, `lcProof`, `lcErased`, `native_decide`, `admit`, `axiom`, `ofReduceBool`, or `trustCompiler` (`sorry` restricted strictly to `comparator.json`-declared Palomar `Challenge` surfaces), enforced statically and via dual-language live Gate `F8` MetaM checks.
3. **Python 3.12+:** Zero `eval`/`exec`/`compile`/`__import__`, `ctypes`/`cffi`/`pickle`/`marshal`/`shelve`/`dill`, `os.system`/`os.popen`/`tempfile.mktemp`/`yaml.load`, or `shell=True` across all maintained scripts (`python3 -W error`; frozen upstream `code/` locked to a non-expanding Rule 5 baseline).
4. **C++20:** Hardened dual-compiler `-Wall -Wextra -Werror -Werror=deprecated -Wcast-qual -Wformat=2 -fno-strict-aliasing`, live `ASan+UBSan` execution, `lattice --audit-elf-freestanding` zero-heap/zero-banned-symbol verification, and static bans on `reinterpret_cast`/`const_cast`/`sprintf`/`malloc`/`new`/`delete`/`goto`/`asm`/`union`.
5. **Swift 6.4:** `SE-0458` `swiftc -warnings-as-errors -strict-memory-safety -Werror StrictMemorySafety` across Pure Swift modules with zero `unsafe`/`Unsafe*`/`withUnsafe*`/`try!`/`as!`/`fputs`/`stderr` (isolating scoped C++ ABI buffer marshaling strictly to the non-expanding Lane-3 interop allowlist).
6. **Java 21:** `javac --release 21 -Xlint:all -Werror` with zero `sun.misc.Unsafe`, `java.lang.foreign`, `native`, `loadLibrary`, `setAccessible`, or `@SuppressWarnings("deprecation")`.

## 5. Baseline Audit Findings & `[X]` SWE-Sweep Targets

Concrete gaps identified in the imported baseline `code/` to address in independent `[X]` verification:

| Class | Baseline Gap Observed | Target `[X]` SWE-Sweep Check |
| :--- | :--- | :--- |
| **Data–Code Conflation** | All 5 upstream audit scripts in `code/` read co-located cached `.json`/`.log` files (`2`, `6`, `4`, `4`, `8` files respectively) | Strict Code/Data separation; first-principles recomputation with zero reliance on cached JSON blobs |
| **Correspondence** | Asymptotics checked at isolated $m$ (`m = 40`, single `u = 0.137`) | Sweep quantified error bounds across $m$ ($2^{-m/2}$ PNT bound, $O(1/m)$ winding CLT bound, $O(\varphi^4)$ flux expansion, 12/31/53-EDO Ramanujan threshold) |
| **D-Type** | Fixed-order `float64`/`np.allclose` and `h = 1e-6` finite-difference Hessian (`code/deep/graphene.py`) | Exact integer/rational/algebraic oracles + Lean 4 proofs + adversarial float summation/permutation sweeps |
| **R-Type** | Component-wise checks on `Cov` (`code/deep/audit.py:49`), no fault-injection tests | Global PD/Cholesky on $G$ and $\frac{m}{2}G^{-1}$, PSD nullity-1 on $3I - A$, Hermiticity of $A_\varphi$, exact aggregate conservation, `NaN`/indefinite fault injection |
| **P-Type + RCT** | Point-only checks (`Var(W)/m` and 3% tolerance at `w = 0`, `code/deep/audit.py:52-54`) | Full distribution calibration (TV, KL, kurtosis, tail bounds across all $w$) + RCT/null controls (random signings vs. voice-parity, non-backtracking null walks, non-fixed 2-adic discs) |
| **Seam (`D ↔ R ↔ P`)** | Shared global `random.seed(1)` reused across multiple checks (`code/open_q/open_audit.py`) | Independent keyed PRNG per check with order-invariance / bit-exact replay assertions and explicit boundary validators |

## 6. Scholarly Presentation Standard (Titles & Abstracts for New Work)

Just as §2 enforces strict separation between the **Code Model** and the **Data Model**, every new manuscript (`Papers #16+`, while leaving archived/published `Papers #01–#15` untouched per Rule 5) enforces strict editorial separation between **Theorem-Level Signal** (title and abstract) and **Execution Telemetry** (Section 1 roadmap, census tables, `CALIBRATIONS.md`, `NEGATIVES.md`, and [`FORMALIZATION_LEDGER.md`](FORMALIZATION_LEDGER.md)):

| Surface | Target Budget | Hard CI-5 Ceiling (Papers #16+) | Keep Here | Move to Body / Tables / Ledger |
| :--- | :--- | :--- | :--- | :--- |
| **Title** | `6–14` words | `<= 16` words & `<= 120` chars | Main mathematical claim or object + optional short mechanism subtitle | Internal IDs (`WP *`, `PC-*`, `NEG-*`), fractional tallies (`50/50`), stacked `via A, B, and C` chains |
| **Abstract** | `140–220` words, `1–2` paragraphs | `<= 250` words & `<= 2` paragraphs | 4 moves: (1) Context, (2) Main Theorem, (3) Core Proof Mechanism, (4) 1-sentence multi-plane & Lean 4/Mathlib4 verification | Slice/leaf census totals, `NEG-M*`/`WP *`/`PC-*`/`RCT-*` IDs, `0x...` hex hashes, `SplitMix64`/`uncert=`/`ovf=`/`g++`/`clang++` telemetry, custom preamble macros |
| **Keywords** | `6–10` tags | `<= 10` tags | Standard mathematical subject terms (`Lean 4`, `Mathlib4`, MSC topics) | Redundant sub-phrases exceeding Hexagon Math's 10-tag cap |

### Four-Move Abstract Template (`140–220` Words)

1. **Problem & Context (1–2 sentences):** Name the classical mathematical object and open question in standard literature notation (no custom `\newcommand` macros inside `\begin{abstract}`).
2. **Main Theorem (1–2 sentences):** State the exact unconditional result plainly in the opening paragraph.
3. **Core Proof Mechanism (2–3 sentences):** Explain the geometric, algebraic, or analytic insight that breaks the obstruction — without dumping raw search telemetry or intermediate tables.
4. **Verification One-Liner (1 sentence):** Summarize independent multi-language recomputation and machine-checked Lean 4 / Mathlib4 formalization (`0 sorry`) in a single clean sentence.

All hard bounds and negative traps for Papers `#16+` are enforced automatically on every PR by Gate `CI-5` in [`tests/content_integrity_audit.py`](tests/content_integrity_audit.py) ([`POLICY.md`](POLICY.md) §5.7).

### Abstract-vs-Body Claims Parity & Zero-Trust TeX/arXiv Security (`PRISMA-Math v1.2`)

To prevent "Dual-Truth" packaging, abstract inflation, and Turing-complete TeX supply-chain risks across arXiv and Hexagon Math submissions ([`PRISMA-M.md`](PRISMA-M.md) §9, `NEG-E50`):

1. **Abstract-vs-Body Quantitative & Scope Parity (`M7`, `I46`):** Every PRISMA funnel count, theorem range, trial total, and formal-proof tier (`V1`/`V2`/`V3` or `Tier A`/`Tier B`) advertised in `\begin{abstract}` must agree verbatim with the body text, tables, and appendix ledgers; pure integer `omega` proxies (`V3`) may never be advertised as domain-graph or analytical theorems (`V1`).
2. **Single-Source PDF Equivalence & AutoTeX `.bbl` Integrity (`CI-3`, `build_hexagon_bundles.py`):** Every published PDF must compile directly from the shipped `.tex` source (never shipping a Typst-compiled PDF alongside an uncompiled or condensed `.tex` file), and every arXiv `.tar.gz` bundle using `\bibliography{...}` must ship a precompiled `<main>.bbl` verified under `pdflatex -no-shell-escape`.
3. **Zero-Trust TeX/BibTeX Execution Hygiene (`S8`, `M8`, `LEGION` `V17`–`V20`):** All `.tex`, `.bib`, and `.bbl` sources are scanned across Rust (`morpheus-safety-rust`, `morpheus-intake-bot`) and Python (`unsafe_audit.py`, `lane_publication.py`, `math_coherence.py`, `build_hexagon_bundles.py`) for shell-escape, Lua execution, host file I/O, `\catcode`/`\csname`/`^^` obfuscation, unsafe `\input`, and recursive macro bombs (`0` findings required).

