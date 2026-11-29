# Resolution of the Triadic 3-Adic Open Frontiers: All-Degree $\mathrm{Dic}_6$ Rigidity, Complete Imprimitive (52/52) Closure, and Solvable Primitive (45/50) Octic Elimination

**Paper #12 (`PC-VI`) · Morpheus `v1.2.0`**  
**Author:** Ergentics (sole author) · **Date:** November 2026  
**MSC 2020:** Primary 11G18, 14G22, 05C50; Secondary 11R29, 11R37, 11R42, 11R52, 20E08  
**Canonical LaTeX & PDF:** [`paper/triadic_open_frontiers.pdf`](paper/triadic_open_frontiers.pdf) · [`paper/triadic_open_frontiers.tex`](paper/triadic_open_frontiers.tex) · [`arxiv/triadic-open-frontiers-arxiv.tar.gz`](arxiv/triadic-open-frontiers-arxiv.tar.gz)

---

## Abstract

We resolve and extend the three open problems left at the frontier of Paper #11 (`PC-V`, Remark 3), uniting Ergentics Monograph V (*Act XXVIII*, `[E]`) with unconditional algebraic, class-field-theoretic, and geometry-of-numbers closures (`[E→G4N; X]`) independently cross-verified across four zero-shared-data compute planes: Pure Python 3.12 stdlib (`8/8 + 8/8` gates), zero-crate Pure Rust (`6/6 + 6/6` suites & unit tests), dual-compiler freestanding zero-heap hardware-`FENV` C++20 (`6/6 + 6/6` gates, `0` heap allocations, byte-identical `g++`/`clang++`), and live kernel-compiled zero-Mathlib Lean 4.36.0 (`24 + 20 = 44` dedicated theorems, `0 sorryAx`, `0 Lean.ofReduceBool`).

1. **Open Problem 2 Solved Globally Across All Degrees $d \in \mathbb{N}$:** Combining subfield exclusion, leading-$3$ Newton polygon classification, the universal $2$-adic norm-product pinch ($\min(v_2(c_0), v_2(\tilde c_0)) \ge d$), the universal $4 \mid P(2)$ divisibility law for $d \ge 3$, and an exact integer AM–GM ceiling ($4 + 16^{1/d} \le 4\cdot 9^{1/d}$, proved false for all $d \ge 7$ by induction in Lean 4), we close degrees $d = 3$ (`318 → 0`, sole twin $F_{1016}$ failing at $v_1 \mid 2$), $d = 4$ (`1,620 → 0`, sole self-twin $F_{13068}$ failing at $\mathfrak{Q}_2 \mid 2$), $d = 5$ (`0`), and $d = 6$ (`0`). Across all totally real number fields of every degree $d \ge 1$, **strictly `14` moduli exist** (`5` rational + `9` real-quadratic), and $\mathbb{Q}(\sqrt{33})$ at conductor $(4)$ is globally unique.
2. **Total Zero-Quartic-Subfield Closure & Complete `52/52` Imprimitive Collapse (`515 → 231 → 140 → 0`):** Pushing Fejér–Riesz sum-of-squares kernels from $f_4$ to $f_8$ lifts the base $c_2 = 1$ floor to `642,493,229` and eliminates `17` forbidden small-prime pairs (including $c_{11} \wedge c_{37}$ at `890,427,256 > 890,007,374`). Uniting Monograph V's `49/52` subfield sieve (`231` norms) and imprimitive zero-tower proof with our unfiltered Hunter–Minkowski closure of all primitive totally real quartics $d_L \le 14{,}916$ (`27 → 13 → 6 → 0`, closing $L_{2777}$ mod $(4, t^3 - t - 1)$), our elimination of $d_K = 17$ (`50/52`) and all $v_2 \ge 10$ / $f(\mathrm{sgn}) \ge 2$ norms (`231 → 140`), and a complete four-bucket local-global class-field closure of all `140` remaining norms on $d_K \in \{8, 12\}$ (`52` ramified-$2$ Eisenstein inert + `54` explicit norm-$\pm 1$ $C_3$/$C_3\times C_3$ unit surjections + `30` exact Minkowski $\mathbb{F}_3$ ranks proving $3 \nmid h(Q)$ + `4` Final-Four Artin-reciprocity kills $\to 0$), we unconditionally eliminate **`52/52` real-quadratic subfields** and **100% (`43/43`) of all imprimitive degree-8 Galois groups**.
3. **Solvable Primitive Closure (`45/50` Transitive Degree-8 Galois Groups Eliminated):** We eliminate both solvable primitive degree-8 groups unconditionally: `8T25 = AGL_1(8)` ($29^6 < 642.49\text{M}$ and $\forall c \ge 43,\; c^6 > 890.01\text{M}$) and `8T36 = A\Gamma L_1(8)` (via the degree-7 $f_4$ floor `6,018,727`, complete Hasse enumeration of all `24` cyclic cubic conductors $f_3 \le 172$, wild $\mathfrak{P}_7^4$ Frobenius splitting at $f_3 = 7$, `5` mod-2 kills, and `22/22` exact maximal-order $\mathbb{F}_7$ Minkowski ranks proving $7 \nmid h(K_3)$). Open Problem 1 now collapses strictly to the **five non-solvable primitive groups** `{\mathrm{PSL}_2(7), \mathrm{PGL}_2(7), \mathrm{AGL}_3(2), A_8, S_8}`.

---

## 1. Master Resolution & Errata Ledger

| Frontier | `PC-V` Baseline | Monograph V (`[E]`) | This Paper (`[E→G4N; X]`) |
|---|---|---|---|
| **Open Prob. 2** ($\mathrm{Dic}_6$, all $d$) | $d = 1, 2$ closed; $d \ge 3$ open | Closed $\forall d \in \mathbb{N}$ (`14` moduli) | Verified + `NEG-M34` sign fix ($\tilde c_0 = P(4) > 0$) |
| **Fejér–Riesz Ladder** | $f_4$ (`642.31M`), $f_5^\star$ | $f_8$ (`642.49M`), $c_{11}\wedge c_{37}$ (`890.43M`) | `17` forbidden pairs + deg-6 (`3.30M`) + deg-7 (`6.02M`) + `NEG-M37` |
| **Imprimitive Towers** $K \subset L \subset F$ | Open over `8` subfields | **`0` towers** (100% closed) | Verified + `NEG-M36` ($M_{L_4} = 11.22497 \to 11.22$) |
| **Primitive Quartics** $L \subset F$ | Open ($d_L \le 14{,}916$) | Open (Remark 4(2)) | **`0` subfields** (`27 → 13 → 6 → 0`, 100% closed) |
| **52-Field Subfield Sieve** | `44/52` (`8` fields, `515` norms) | `49/52` (`3` fields, `231` norms) | **`52/52`** (`231 → 140 → 0`; **`43/43`** imprimitive closed) + `NEG-M35`, `NEG-M39` |
| **Solvable Primitive Octics** | Open (`8T25`, `8T36`) | Open | **Both closed** (**`45/50`** transitive groups closed) + `NEG-M38` |
| **Live Lean 4.36.0 Kernel** | `11` projects (`189` thms) | Suite 6 (`89` thms, external) | **`12`th & `13`th projects** (`24 + 20 = 44` thms; `233` total in Morpheus) |

---

## 2. All-Degree 3-Adic $\mathrm{Dic}_6$ Rigidity (Open Problem 2)

- **Universal Subfield Exclusion & Leading-3 Newton Polygon:** Any single-place $\{\mathfrak{p}_3\}$-arithmetic coordinate $z \in F$ with $N(\mathfrak{p}_3) = 3$ and $v_{\mathfrak{p}_3}(z) = -1$ satisfies $F = \mathbb{Q}(z)$ and has primitive irreducible minimal polynomial $P(z) = 3z^d - c_{d-1} z^{d-1} + \dots + (-1)^d c_0$.
- **Universal Norm-Product Pinch & `4 | P(2)`:** With positive twin constant term $\tilde c_0 = P(4) > 0$ (correcting Monograph V's printed $(-1)^d P(4) > 0$, `NEG-M34`), at least one coordinate satisfies $2^d \mid c_0$, $2^d \mid \tilde c_0$, and $1 \le (c_0/2^d)(\tilde c_0/2^d) \le 8$; for all $d \ge 3$, $2 \mid c_1$ and $4 \mid P(2)$ (Lean 4 `thm01`–`thm03`).
- **Universal AM–GM Ceiling ($d \ge 7$ Impossible):** Setting $x_j = (r_j - 2)^2/4 \in (0, 1)$ gives $4 + 16^{1/d} \le 4\cdot 9^{1/d}$, refuted by pure integer arithmetic for $d = 7, 8, 9$ (`548`, `527`, `511` cutoffs) and by induction $9\cdot 4^d < 5^d$ for all $d \ge 10$ (Lean 4 `thm04`–`thm05`).
- **Exhaustive Sturm Closure ($d = 2 \dots 6$):**
  - $d = 2$: `56` polynomials (`[34, 14, 7, 1]`) $\to$ `9` moduli (`8/144` on $\mathbb{Q}(\sqrt{33})$).
  - $d = 3$: `318` polynomials (`[206, 70, 40, 2, 0]`) $\to$ sole twin pair $3z^3 - 17z^2 + 24z - 8$ & $3z^3 - 19z^2 + 32z - 8$ in $F_{1016}$ ($\operatorname{disc}(P) = 4{,}064 = 4\cdot 1{,}016$, Hensel lift $y = 3z \equiv 3{,}985 \pmod{2^{12}}$, $v_{v_1}(z_1 z_2/4) = -2 < 0$) $\to$ `0` curves.
  - $d = 4$: `1,620` polynomials (`[1054, 354, 191, 20, 1, 0]`) $\to$ sole self-twin $3(z-2)^4 - 9(z-2)^2 + 4$ defining $F_{13068} = \mathbb{Q}(\sqrt{33})(\sqrt{21-6w})$ ($d_F = 13{,}068$, $v_{\mathfrak{Q}_2}(z_1 z_2/4) = -4 < 0$) $\to$ `0` curves.
  - $d = 5, 6$: shifted-variable Sturm search ($9\sum t_j^2 \le 79$) certifies `0` quintic and `0` sextic survivors.
- **Global Rigidity:** Strictly `14` moduli exist across all degrees $d \in \mathbb{N}$ (`5` rational + `9` real-quadratic), with $\mathbb{Q}(\sqrt{33})$ globally unique.

---

## 3. Fejér–Riesz Ladder ($f_0 \dots f_8$) and `50/52` Intermediate Collapse (`515 → 231 → 140`)

| Kernel / Configuration | $b$ | GL-128 $\exp(\mathrm{LB})$ | Min Disc. Floor | Role |
|---|---:|---:|---:|---|
| Deg-8 $f_0$ ($c_2 = 1$) | `3.039900` | `12.59557573` | `633,496,452` | v2.0 baseline |
| Deg-8 $f_4$ ($c_2 = 1$) | `2.783300` | `12.61735190` | `642,311,541` | `PC-V` baseline |
| Deg-8 $f_5$ ($c_2 = 1$) | `2.766657` | `12.61756984` | `642,400,306` | Monotone lift |
| Deg-8 $f_6$ ($c_2 = 1$) | `2.753683` | `12.61769575` | `642,451,590` | Kills $d_K = 24, N = 1{,}936$ |
| Deg-8 $f_7$ ($c_2 = 1$) | `2.744403` | `12.61776252` | `642,478,788` | Monotone lift |
| Deg-8 $f_8$ ($c_2 = 1$) | `2.737742` | `12.61779797` | **`642,493,229`** | `+181,688` over $f_4$ |
| $c_{11} \ge 1 \wedge c_{37} \ge 1$ ($f_8$) | `2.897468` | **`13.14316033`** | **`890,427,256`** | Eliminated (`> 890,007,374`) |
| $c_{16} \ge 1$ ($f_8$) | `2.839040` | `12.87456186` | `754,848,274` | Kills $L_{13676}, N = 4$ |
| $c_{11} \ge 1$ ($f_8$) | `2.864880` | `13.08497302` | `859,374,872` | Kills $L_{2777}, N = 88$ |
| Deg-6 $f_4$ uncond. | `2.160000` | `7.94418085` | `251,360` | Kills $40^3, 60^3$ |
| Deg-6 $f_4$ ($c_2(R) \ge 1$) | `2.370000` | `9.78280455` | `876,558` | Kills $d_K \in \{17, 40, 60\}$ |
| **NEW** Deg-6 $f_8$ ($c_2(R) \ge 2$) | `2.520000` | **`12.20201639`** | **`3,300,576`** | Kills all $v_2 \ge 10$ & $f(\mathrm{sgn}) \ge 2$ |
| **NEW** Deg-7 $f_4$ uncond. | `2.500000` | **`9.27756649`** | **`6,018,727`** | Bounds `8T36` $\sqrt{d_M} \in [2{,}454,\, 29{,}832]$ |

- **Complete Elimination of `d_K = 17` (`8 → 0`, 100% of split-2 subfields dead!):** Splitting type `[(4,1),(1,4)]` forces $\operatorname{Frob}_{\mathfrak{p}_2'}$ to be a $4$-cycle (odd permutation), hence $\delta(\mathfrak{p}_2') \equiv 5 \pmod 8$ unconditionally (refining Monograph V's control `F43` `d_K = 17, N = 9,104` per `NEG-M35`). Universal $\mathbb{Z}_2$ Eisenstein polynomial identities prove $\operatorname{disc}(2B, 2C, 2D, 2E) \equiv 80 \pmod{128}$ for odd $D, E$ ($v_2 = 4 \Rightarrow \operatorname{disc}/16 \equiv 5 \pmod 8$) and $\operatorname{disc}(2B, 2C, 4d', 2E) \equiv 64 \pmod{256}$ for odd $B, E$ ($v_2 = 6 \Rightarrow \operatorname{disc}/64 \in \{1, 5\} \pmod 8$, $G_0 = V_4$). Odd $v_2 = 9$ forces $a = 1$, killing `9728`. The final two `v_2 = 6` norms (`9536 = 64·149`, `10048 = 64·157`) yield unramified-at-$\mathfrak{p}_2$ cubic resolvents with $c_2(R) \ge 1$ and $d_R = 17^3 p \in \{732{,}037,\, 771{,}341\} < 876{,}558$.
- **Ramified-2 Collapse (`231 → 140`):** Over $e = 2$, $v_2 = 6 \Rightarrow f(\mathrm{sgn}) = 0$ and $v_2 = 8 \Rightarrow f(\mathrm{sgn}) \in \{0, 2\}$; every $f(\mathrm{sgn}) \in \{2, 4, 5\}$ splits $R_M \cong M \oplus Q_M$ ($c_2(R) \ge 2 \implies d_R \ge 3{,}300{,}576$), eliminating 100% of $v_2 \ge 10$ and 100% of $f(\mathrm{sgn}) \ge 2$ norms, leaving strictly `140` norms (`120` on $d_K = 8$, `20` on $d_K = 12$, all $f(\mathrm{sgn}) = 0$ and $v_2 \in \{4, 6, 8\}$).

---

## 4. Total Zero-Quartic-Subfield Theorem (Imprimitive & Primitive Closed)

- **Universal Bound:** $4 d_L^2 \le 890{,}007{,}374 \implies d_L \le 14{,}916$, $c_3(L) = 0$, $2$-adic splitting in $\{[(4,1)],\, [(2,1),(1,2)],\, [(1,3),(1,1)]\}$.
- **Imprimitive Towers ($K \subset L \subset F$, Monograph V Thm 5.1):** Strictly $L_1, L_2, L_3, L_4$ survive $2$-Selmer enumeration; $[2,2]$ inertia kills $L_2$ and $L_1(41)$; monogenicity, $h = 1$ (with exact $L_4$ Minkowski bound `11.22497 → 11.22`, `NEG-M36`), odd-index unit signs (`16, 8, 8`), and exact $\mathfrak{P}_2^9$ quadratic-defect conductors `(8, 4, 6, 4)` vs `(2, 2, 4, 2)` eliminate (A)–(D), collapsing (B)–(D) to $d_F = 2^{26}\cdot 49 = 3{,}288{,}334{,}336$.
- **Primitive Quartics ($L \subset F$, `[E→G4N; X]` Closing Remark 4(2)):** Unfiltered Hunter–Minkowski box $(4 T_2 - b^2)^3 \le 477{,}312$ (`1,061` primitive polys $\to$ `534` with squarefree part $\le 14{,}916$) + exact Round-2 maximal order + $\mathcal{O}_L/p\mathcal{O}_L$ idempotent decomposition isolates strictly `27` primitive totally real quartics, `13` with $c_3(L) = 0$, and `6` with allowed $2$-adic splitting (`13676`, `11324`, `10889`, `6809`, `6224`, `2777`; all monogenic and unique). Arithmetic / $c_{16}$ / $v_2$ / $c_5$ close `5/6`, and $L_{2777}$ ($t^4 - 5t^2 - t + 4$, $h^+ = 1$ via `16/16` unit signs) closes via universal non-squareness of all three unique totally positive generators modulo $(4, t^3 - t - 1)$ (Lean 4 `thm22`), forcing wild ramification at $\mathfrak{Q}_2$ ($d_F \ge 43.4\text{B} \gg 890\text{M}$).

---

## 5. Complete `52/52` Imprimitive Closure (`140 → 0`) & Solvable Primitive Elimination (`45/50` Transitive Groups)

- **Theorem 6.1 — Complete `52/52` Real-Quadratic & `43/43` Imprimitive Closure (`140 → 88 → 34 → 4 → 0`):**
  - **Bucket 1 (`52` norms: `6` on $d_K = 12$, `46` on $d_K = 8$):** Ultrametric $V_4$ valuation sums `{6, 10, 12, 14, 15}` exclude $v_\pi = 8$ universally (`Deg8Closure.thm01`), and exhaustive `32,768 × 2` ramified-$2$ Eisenstein enumeration over $\mathbb{Z}_2[\sqrt{2}]$ and $\mathbb{Z}_2[\sqrt{3}]$ proves $v_\pi \in \{4, 8\} \wedge f(\mathrm{sgn}) = 0 \implies G_0 = A_4 \implies Q_{\mathfrak{p}_2} = M(\sqrt{5})$ inert (`Deg8Closure.thm02`–`thm03`).
  - **Bucket 2 (`54` norms: `8` on $d_K = 12$, `46` on $d_K = 8$; wipes `6/6` $v_2 = 8$):** Explicit global norm-$\pm 1$ units $u \not\equiv 1 \pmod{\mathfrak{P}_2}$ surject onto $(\mathcal{O}_Q/\mathfrak{P}_2)^\times \cong C_3$; `N = 189,584` $(3)(1)$ is killed by $f_8$ $c_{17} \ge 2 \wedge c_{41} \ge 1$ (`898.24M > 776.54M`), and `N = 211,600` on $\mathbb{Q}(\sqrt{2}, \sqrt{5})$ is killed across both $\sqrt{2} \equiv 5, 18 \pmod{23}$ by explicit $C_3 \times C_3$ units `u1 = (-24, 17, 17, -12)` and `u2 = (-14, 10, 7, -5)` (`Deg8Closure.thm06`–`thm08`).
  - **Bucket 3 (`30` $v_2 = 6$ norms: `4` on $d_K = 12$, `26` on $d_K = 8$):** Exact invertible $\mathbb{F}_3$ Minkowski relation matrices prove $3 \nmid h(Q)$ (`0` survivors; calibrated against positive control `F52` detecting $3 \mid h(\mathbb{Q}(\sqrt{2}, \sqrt{229}))$ with rank `15/16`), alongside $A_4$ square-$\delta$ kills (`33,856`, `40,000`, `Deg8Closure.thm05`) and true maximal order $\delta_{\mathrm{sf}} = 7 - 2\sqrt{2}$ (`d_Q = 2,624`, `M_Q = 4.8023 < 5 => h = 1`, `NEG-M39`, `Deg8Closure.thm09`) on `N = 212,544`.
  - **Bucket 4 (`4` Final-Four $v_2 = 4$ norms):** Invertible $\mathbb{F}_3$ unit-vs.-Artin-reciprocity matrices force $f_8$-forbidden prime counts on `d_K = 12, N = 35,344` (`c_11 >= 2`), `d_K = 12, N = 39,568` (`c_3 >= 1`), `d_K = 8, N = 163,216` (`c_23 >= 2`), and `d_K = 8, N = 201,616` (`c_7 >= 1 & c_9 >= 1`).
- **Theorem 6.2 — Solvable Primitive Closure (`8T25` & `8T36` $\implies$ `45/50` Transitive Groups Eliminated):**
  - **`8T25 = AGL_1(8)`:** $29^6 = 594{,}823{,}321 < 642{,}493{,}229$ and $\forall c \ge 43,\; c^6 \ge 6{,}321{,}363{,}049 > 890{,}007{,}374$ (`Deg8Closure.thm11`–`thm12`).
  - **`8T36 = A\Gamma L_1(8)`:** Deg-7 $f_4$ floor (`6,018,727`) bounds $\sqrt{d_M} = f_3^2 N(\mathfrak{c}_7) \in [2{,}454,\, 29{,}832]$ ($f_3 \le 172$); complete Hasse enumeration ($4 f_3 = a^2 + 27 b^2, \gcd(a,b) \in \{1, 2\}$, `NEG-M38`, `Deg8Closure.thm18`) yields strictly `24` cyclic cubic conductors, closed by $f_3 = 7$ mod $\mathfrak{P}_7^4$ (`t^6 = 1 + 3\pi + 2\pi^2 + 4\pi^3`, eigenvalues `4, 2, 1`, `Deg8Closure.thm15`–`thm16`), `5` mod-2 kills (`{19, 31, 37, 43, 61}`), and `22/22` exact maximal-order $\mathbb{F}_7$ Minkowski ranks (`7 \nmid h(K_3)`). Plus `17` forbidden $f_8$ prime-norm pairs (`NEG-M37` pair-saturation boundary).

---

## 6. Four-Plane Cross-Verification, Scope Boundary & Provenance

- **Bit-exact cross-language `SplitMix64` seam parity across Python, Rust, `g++`, and `clang++`:**
  - `PC-VI` (`0xF0271E2620260012`): `v4 = 258`, `v6 = 118`, `xor = 0x0000000000000311`, `fnv1a64 = 0xacbb97af335d941d`.
  - `Deg8Closure` (`0xD852450020260013`): `v4 = 245`, `v8_f0 = 30`, `xor = 0x00000003ffffbed6`, `fnv1a64 = 0xdb8c99539baea164`.
- **Remaining Open Scope Boundary (Strictly 5 Groups):** Open Problem 1 now collapses strictly to the **five non-solvable primitive degree-8 Galois groups** `{\mathrm{PSL}_2(7), \mathrm{PGL}_2(7), \mathrm{AGL}_3(2), A_8, S_8}` inside $d_F \in [642{,}493{,}229,\, 890{,}007{,}374]$.
- **Contributions, AI Disclosure & Code/Data Availability:** Sole author **Ergentics**; AI assistance by **Gemini 4 Neon** (`[E→G4N; X]`) transparently credited under [`POLICY.md`](../../POLICY.md) and [`CONTRIBUTIONS.md`](../../CONTRIBUTIONS.md) (no AI assistant listed as an author). All code (MIT), Lean 4.36.0 proofs (`44` dedicated theorems across [`lean/`](lean/) and [`../../reconciliation/deg8_imprimitive_solvable_closure/lean/`](../../reconciliation/deg8_imprimitive_solvable_closure/lean/)), SHA-256-checksummed Data Model JSONs (CC BY 4.0), and permanent negative-control entries (`NEG-M34`–`NEG-M39`) are publicly archived at `https://github.com/Ergentics1/Morpheus`.

