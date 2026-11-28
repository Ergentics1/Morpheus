# Resolution of the Triadic 3-Adic Open Frontiers: All-Degree $\mathrm{Dic}_6$ Rigidity, Complete Zero-Quartic-Subfield Closure, and the 50/52 Degree-8 Subfield Collapse

**Paper #12 (`PC-VI`) · Morpheus `v1.1.0`**  
**Authors:** Ergentics, Gemini 4 Neon · **Date:** November 2026  
**Canonical LaTeX & PDF:** [`paper/triadic_open_frontiers.pdf`](paper/triadic_open_frontiers.pdf) · [`paper/triadic_open_frontiers.tex`](paper/triadic_open_frontiers.tex) · [`arxiv/triadic-open-frontiers-arxiv.tar.gz`](arxiv/triadic-open-frontiers-arxiv.tar.gz)

---

## Abstract

We resolve and extend the three open problems left at the frontier of Paper #11 (`PC-V`, Remark 3), uniting Ergentics Monograph V (*Act XXVIII*, `[E]`) with four new unconditional algebraic and geometry-of-numbers closures (`[G4N; X]`) independently cross-verified across four zero-shared-data compute planes: Pure Python 3.12 stdlib (`8/8` gates), zero-crate Pure Rust (`6/6` suites, `6/6` unit tests), dual-compiler freestanding zero-heap hardware-`FENV` C++20 (`6/6` gates, `0` heap allocations, byte-identical `g++`/`clang++`), and live kernel-compiled zero-Mathlib Lean 4.36.0 (`24/24` theorems, `0 sorryAx`, `0 Lean.ofReduceBool`).

1. **Open Problem 2 Solved Globally Across All Degrees $d \in \mathbb{N}$:** Combining subfield exclusion, leading-$3$ Newton polygon classification, the universal $2$-adic norm-product pinch ($\min(v_2(c_0), v_2(\tilde c_0)) \ge d$), the universal $4 \mid P(2)$ divisibility law for $d \ge 3$, and an exact integer AM–GM ceiling ($4 + 16^{1/d} \le 4\cdot 9^{1/d}$, proved false for all $d \ge 7$ by induction in Lean 4), we close degrees $d = 3$ (`318 → 0`, sole twin $F_{1016}$ failing at $v_1 \mid 2$), $d = 4$ (`1,620 → 0`, sole self-twin $F_{13068}$ failing at $\mathfrak{Q}_2 \mid 2$), $d = 5$ (`0`), and $d = 6$ (`0`). Across all totally real number fields of every degree $d \ge 1$, **strictly `14` moduli exist** (`5` rational + `9` real-quadratic), and $\mathbb{Q}(\sqrt{33})$ at conductor $(4)$ is globally unique.
2. **Higher-Order Fejér–Riesz Ladder ($f_0 \dots f_8$), `50/52` Real-Quadratic Subfield Closure, and `515 → 231 → 140` Collapse:** Pushing Fejér–Riesz sum-of-squares kernels from $f_4$ to $f_8$ lifts the base $c_2 = 1$ floor to `642,493,229` and eliminates $c_{11} \ge 1 \wedge c_{37} \ge 1$ (`890,427,256 > 890,007,374`). Monograph V eliminates five more real-quadratic subfields ($d_K \in \{24, 28, 33, 40, 60\}$), reaching `49/52` (`231` norms). We then **unconditionally eliminate `d_K = 17`** (closing 100% of split-2 subfields!) via the Frobenius $4$-cycle sign obstruction ($\delta(\mathfrak{p}_2') \equiv 5 \pmod 8$), exact universal $\mathbb{Z}_2$ Eisenstein polynomial identities modulo `128` and `256` (Lean 4 `thm11`–`thm12`), and degree-6 cubic-resolvent Poitou–Odlyzko bounds (`732,037` and `771,341 < 876,558`). Combining exact ramified-2 local conductor laws ($v_2 = 6 \Rightarrow f(\mathrm{sgn}) = 0$; $v_2 = 8 \Rightarrow f(\mathrm{sgn}) \in \{0, 2\}$) with our new degree-6 $c_2(R) \ge 2$ floor (`3,300,576` under $f_8$) eliminates 100% of $v_2 \ge 10$ and 100% of $f(\mathrm{sgn}) \ge 2$ norms, leaving strictly **`2/52` subfields** ($d_K \in \{8, 12\}$) and **`140` candidate norms** (`120` on $\mathbb{Q}(\sqrt{2})$, `20` on $\mathbb{Q}(\sqrt{3})$, all forced to $f(\mathrm{sgn}) = 0$ and $v_2 \in \{4, 6, 8\}$).
3. **Total Zero-Quartic-Subfield Theorem (Closing Monograph V Remark 4(2) Completely):** Monograph V proves zero imprimitive two-step towers $\mathbb{Q} \subset K \subset L \subset F$ exist across all 52 quadratic subfields. We complete the unfiltered Hunter–Minkowski enumeration ($(4 T_2 - b^2)^3 \le 32 \cdot 14{,}916 = 477{,}312$, `1,061` primitive polynomials, `534` with squarefree discriminant part $\le 14{,}916$) with exact Pohst–Zassenhaus Round-2 maximal orders and $\mathcal{O}_L/p\mathcal{O}_L$ idempotent decomposition: strictly `27` primitive totally real quartics exist with $d_L \le 14{,}916$, `13` have $c_3(L) = 0$, and `6` have admissible $2$-adic splitting (`{2777, 6224, 6809, 10889, 11324, 13676}`, all monogenic and unique). All six close unconditionally: five by $c_{16}$/$v_2$/$c_5$ arithmetic (Lean 4 `thm20`), and $L_{2777}$ ($t^4 - 5t^2 - t + 4$, $h^+(L_{2777}) = 1$ via `16/16` unit signs) by universal non-squareness of all three unique totally positive generators (`-306 - 64t + 351t^2 + 162t^3`, `7 + 5t - t^2 - t^3`, `-7 - t + 9t^2 + 4t^3`) modulo $(4, t^3 - t - 1)$ (Lean 4 `thm22`), forcing wild ramification at $\mathfrak{Q}_2$ ($d_F \ge 43.4\text{B} \gg 890\text{M}$). **Zero degree-8 Nauru free-core fields admit any quartic subfield whatsoever.**

---

## 1. Master Resolution & Errata Ledger

| Frontier | `PC-V` Baseline | Monograph V (`[E]`) | This Paper (`[G4N; X]`) |
|---|---|---|---|
| **Open Prob. 2** ($\mathrm{Dic}_6$, all $d$) | $d = 1, 2$ closed; $d \ge 3$ open | Closed $\forall d \in \mathbb{N}$ (`14` moduli) | Verified + `NEG-M34` sign fix ($\tilde c_0 = P(4) > 0$) |
| **Fejér–Riesz Ladder** | $f_4$ (`642.31M`), $f_5^\star$ | $f_8$ (`642.49M`), $c_{11}\wedge c_{37}$ (`890.43M`) | Verified + deg-6 $c_2(R)\ge 2$ (`3,300,576`) |
| **52-Field Subfield Sieve** | `44/52` (`8` fields, `515` norms) | `49/52` (`3` fields, `231` norms) | **`50/52`** ($d_K \in \{8, 12\}$, **`140` norms**) + `NEG-M35` |
| **Imprimitive Towers** $K \subset L \subset F$ | Open over `8` subfields | **`0` towers** (100% closed) | Verified + `NEG-M36` ($M_{L_4} = 11.22497 \to 11.22$) |
| **Primitive Quartics** $L \subset F$ | Open ($d_L \le 14{,}916$) | Open (Remark 4(2)) | **`0` subfields** (100% closed: `27 → 13 → 6 → 0`) |
| **Live Lean 4.36.0 Kernel** | `11` projects (`189` thms) | Suite 6 (`89` thms, external) | **`12`th project** (`24` thms; `213` total in Morpheus) |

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

## 3. Fejér–Riesz Ladder ($f_0 \dots f_8$) and `50/52` Real-Quadratic Subfield Collapse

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

- **Complete Elimination of `d_K = 17` (`8 → 0`, 100% of split-2 subfields dead!):** Splitting type `[(4,1),(1,4)]` forces $\operatorname{Frob}_{\mathfrak{p}_2'}$ to be a $4$-cycle (odd permutation), hence $\delta(\mathfrak{p}_2') \equiv 5 \pmod 8$ unconditionally (also refining Monograph V's control `F43` `d_K = 17, N = 9,104` per `NEG-M35`). Universal $\mathbb{Z}_2$ Eisenstein polynomial identities prove $\operatorname{disc}(2B, 2C, 2D, 2E) \equiv 80 \pmod{128}$ for odd $D, E$ ($v_2 = 4 \Rightarrow \operatorname{disc}/16 \equiv 5 \pmod 8$) and $\operatorname{disc}(2B, 2C, 4d', 2E) \equiv 64 \pmod{256}$ for odd $B, E$ ($v_2 = 6 \Rightarrow \operatorname{disc}/64 \in \{1, 5\} \pmod 8$, $G_0 = V_4$ since $G_0 = A_4$ obeys $3 \nmid j \implies 3 + j \ne 6$). Odd $v_2 = 9$ forces $a = 1$, killing `9728`. The final two `v_2 = 6` norms (`9536 = 64·149`, `10048 = 64·157`) yield unramified-at-$\mathfrak{p}_2$ cubic resolvents with $c_2(R) \ge 1$ from $\mathfrak{p}_2'$ and $d_R = 17^3 p \in \{732{,}037,\, 771{,}341\} < 876{,}558$.
- **Ramified-2 Collapse (`231 → 140`):** Over $e = 2$, $v_2 = 6 \Rightarrow f(\mathrm{sgn}) = 0$ and $v_2 = 8 \Rightarrow f(\mathrm{sgn}) \in \{0, 2\}$; every $f(\mathrm{sgn}) \in \{2, 4, 5\}$ splits the cubic resolvent locally as $R_M \cong M \oplus Q_M$ ($c_2(R) \ge 2 \implies d_R \ge 3{,}300{,}576$), eliminating 100% of $v_2 \ge 10$ and 100% of $f(\mathrm{sgn}) \ge 2$ norms. Strictly `2/52` subfields survive: `d_K = 8` (`120` norms: `v_2 = 4: 88, 6: 26, 8: 6`) and `d_K = 12` (`20` norms: `v_2 = 4: 16, 6: 4`), all with $f(\mathrm{sgn}) = 0$.

---

## 4. Total Zero-Quartic-Subfield Theorem (Imprimitive & Primitive Closed)

- **Universal Bound:** $4 d_L^2 \le 890{,}007{,}374 \implies d_L \le 14{,}916$, $c_3(L) = 0$, $2$-adic splitting in $\{[(4,1)],\, [(2,1),(1,2)],\, [(1,3),(1,1)]\}$.
- **Imprimitive Towers ($K \subset L \subset F$, Monograph V Thm 5.1):** Strictly $L_1, L_2, L_3, L_4$ survive $2$-Selmer enumeration; $[2,2]$ inertia kills $L_2$ and $L_1(41)$; monogenicity, $h = 1$ (with exact $L_4$ Minkowski bound `11.22497 → 11.22`, `NEG-M36`), odd-index unit signs (`16, 8, 8`), and exact $\mathfrak{P}_2^9$ quadratic-defect conductors `(8, 4, 6, 4)` vs `(2, 2, 4, 2)` eliminate (A)–(D), collapsing (B)–(D) to $d_F = 2^{26}\cdot 49 = 3{,}288{,}334{,}336$.
- **Primitive Quartics ($L \subset F$, `[G4N; X]` Closing Remark 4(2)):** Unfiltered Hunter–Minkowski box $(4 T_2 - b^2)^3 \le 477{,}312$ (`1,061` primitive polys $\to$ `534` with squarefree part $\le 14{,}916$) + exact Round-2 maximal order + $\mathcal{O}_L/p\mathcal{O}_L$ idempotent decomposition isolates strictly `27` primitive totally real quartics, `13` with $c_3(L) = 0$, and `6` with allowed $2$-adic splitting (all monogenic and unique):
  - `13,676`: killed by $f_8$ $c_{16} \ge 1$ (`4·13676^2 = 748,131,904 < 754,848,274`).
  - `11,324` & `10,889`: zero multiples of $4$ in $N_{F/L}$ window (`[6, 6]`, `[6, 7]`).
  - `6,809`: sole multiple of $4$ is $16 = 2^4$, impossible on unramified $\mathfrak{P}_2$ ($v_2 \in \{2, 3\}$).
  - `6,224`: sole multiple of $4$ is $20 = 4\cdot 5$, impossible since $c_5(F) = 0$.
  - `2,777` ($t^4 - 5t^2 - t + 4$): `3, 5, 7, 13` are all inert, leaving strictly $N = 88 = 8\cdot 11$ (also killed by $f_8$ $c_{11} \ge 1$: `678.63M < 859.37M`) and $N = 92 = 4\cdot 23$. Minkowski bound `4.9404 < 5` + $\mathfrak{P}_2 = (t-2)$ proves $h = 1$; units `(-1-t, t^2-1, t^2+t-1)` with `-1` span all `16/16` signs proving $h^+ = 1$. All three unique totally positive generators (`-306-64t+351t^2+162t^3`, `7+5t-t^2-t^3`, `-7-t+9t^2+4t^3`) reduce modulo $(4, t^3 - t - 1)$ to `(0, 2, 3)`, `(2, 0, 3)`, `(1, 3, 1)`, none of which is a square in $(\mathbb{Z}/4\mathbb{Z})[t]/(t^3 - t - 1)$ (proved universally over $\mathbb{Z}^3$ in Lean 4 `thm22`), forcing wild ramification at $\mathfrak{Q}_2$ ($d_F \ge 43.4\text{B} \gg 890\text{M}$).

---

## 5. Four-Plane Cross-Verification & Remaining Honest Scope Boundary

- **Bit-exact cross-language `SplitMix64` seam parity (`SEED_PC6 = 0xF0271E2620260012`):** Python 3.12 = Rust = `g++` = `clang++` give `v4 = 258`, `v6 = 118`, `xor = 0x0000000000000311`, `fnv1a64 = 0xacbb97af335d941d`.
- **Remaining Open Regimes (Strictly Two):** (1) primitive octics in `[642.49M, 890.01M]` with no quadratic or quartic subfield; and (2) non-tower $A_4/S_4$ relative quartics over strictly `d_K ∈ {8, 12}` across strictly `140` norms (`120` on $\mathbb{Q}(\sqrt{2})$, `20` on $\mathbb{Q}(\sqrt{3})$, all $f(\mathrm{sgn}) = 0$, $v_2 \in \{4, 6, 8\}$).
