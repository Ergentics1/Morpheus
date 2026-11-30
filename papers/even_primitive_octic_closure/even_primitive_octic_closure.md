# Paper #13 (`PC-VII`): Even-Primitive Octic Closure, Fejér-Modulated Zero-Tail Bochner Compression, and a Thirteen-Paper Portfolio Synthesis of the Morpheus Program

**Author:** Ergentics
**Date:** November 2026
**MSC (2020):** Primary 11R42, 11R29; Secondary 11S15, 11R32, 11Y40
**Canonical PDF:** [`paper/even_primitive_octic_closure.pdf`](paper/even_primitive_octic_closure.pdf)
**LaTeX Source:** [`paper/even_primitive_octic_closure.tex`](paper/even_primitive_octic_closure.tex)
**arXiv Bundle (`0/0` neutral, with `.bbl`):** [`arxiv/even-primitive-octic-closure-arxiv.tar.gz`](arxiv/even-primitive-octic-closure-arxiv.tar.gz)
**Prior Milestone Cited:** Paper #01 (*Prime Cadences*, Hexagon Math [`hexagon:2611.01373v1`](https://hexagonmath.org/2611.01373v1)) through Paper #12 (`PC-VI`, [`papers/triadic_open_frontiers/`](../triadic_open_frontiers/))

---

## Executive Summary & Six New Unconditional Zero-GRH Breakthroughs

Starting from the Remark 7 boundary of the Morpheus degree-$8$ totally real Nauru free-core program---where all $43$ imprimitive transitive groups and $4$ of $7$ primitive subgroups of $S_8$ ($\mathrm{AGL}_1(8)$, $\mathrm{A\Gamma L}_1(8)$, $\mathrm{PSL}_2(7)$, $\mathrm{PGL}_2(7)$) are unconditionally eliminated without the Generalized Riemann Hypothesis (GRH), closing **$47/50$ ($94.0\%$) of all transitive degree-$8$ Galois groups** and confining any surviving field to $\{\mathrm{AGL}_3(2), A_8, S_8\}$ inside $d_F \in [883{,}114{,}509;\, 890{,}007{,}374]$---this paper reconciles two Remark 8 research threads (`WP 092` and the Even-Primitive Octic Square Sieve Addendum), upgrades all formalizations to live kernel-compiled Lean `4.36.0`, establishes **six new unconditional Zero-GRH breakthroughs**, and presents a **thirteen-paper portfolio synthesis, meta-analysis, and ADPIE retrospective** with human-readable explainers woven directly into every section.

| Metric / Frontier Target | Remark 7 | Addendum B | `WP 092` | **PC-VII (This Paper)** | Advance / Verification |
|---|---:|---:|---:|---:|---|
| Global Zero-GRH floor ($S_8$ incl.) | `883,114,509` | `883,121,796` | `883,124,194` | **`883,130,516`** | `+16,007` vs. R7; `+6,322` vs. WP 092 |
| Global open width ($d_{\max} - \text{floor}$) | `6,892,865` | `6,885,578` | `6,883,180` | **`6,876,858`** | `97.2216%` collapse from `642,493,229` |
| $A_8$ even-primitive floor | `883,114,509` | `883,127,699` | --- | **`883,133,187`** | `+18,678` vs. R7; `+5,488` vs. Add. B |
| $\mathrm{AGL}_3(2)$ $F_8$ companion floor | `883,114,509` | `883,124,773` | --- | **`883,136,904`** | `+22,395` vs. R7; `+12,131` vs. Add. B |
| $\mathrm{AGL}_3(2)$ squares killed / surv. | `0 / 85` | `72 / 13` | --- | **`72 / 13` (`84.71%`)** | `15/15` Poitou + `4/4` Stage-4 + `NEG-M44` |
| $A_8$ squares killed / surv. | `0 / 85` | `35 / 50` | --- | **`36 / 49` (`42.35%`)** | **NEW `m = 29,735`** (`13 ⊂ 49 ⊂ 85`) |
| `m = 29,740` clearance ($> 29{,}740^2$) | open | `+60,011` | --- | **`+118,549`** | Nearly `2x` stronger (`+206,903` on `{27,243}`) |
| Pure-Poitou triples ($\lambda = 0$) | --- | --- | `50` | **`53` (+`16` pairs)** | `+3` new triples incl. `(11, 41, 103)` |
| Optimal tail guard ($Q_{\max}, \beta$) | `150k, 0.32` | `150k, 0.32` | `150k, 0.18` | **`400k, 0.11`** | `10.28x` cheaper; zero neg. tail to $\infty$ |
| Lean 4 formal oracle | static | static (`36`) | --- | **Live `4.36.0` (`25/25`)** | `0 sorryAx`, `0 ofReduceBool`, $\forall\mathbb{Z}^4$ proofs |

---

## 1. Complete 85-Square Census, Local 2-/3-Adic Laws, and the Pass #10 Mirror (`NEG-M41`)

Whenever $G = \Gal(\tilde{F}/\Q) \subseteq A_8$, $d_F = m^2$ with $m \in [29{,}718;\, 29{,}832]$ ($115$ squares). Because $c_3 = c_9 = 0$ forbids wild ramification at every odd prime $p \ge 3$ ($3\cdot 3 = 9, 5\cdot 2 = 10, 7\cdot 2 = 14 > 8$) and excludes the odd $8$-cycle $[(1,8)]$ from $A_8$, exactly **$85$ Ore-valid squares** satisfy $v_3(m) \in \{0, 2\}$ ($v_2(m)$ histogram $\{0{:}42, 1{:}22, 2{:}10, 3{:}6, 4{:}2, 5{:}2, 7{:}1\}$; $v_3(m)$ histogram $\{0{:}76, 2{:}9\}$).

- **Theorem 1 (`v_2(m) = 1`, `22/22` killed on both $\mathrm{AGL}_3(2)$ and $A_8$):** Both candidate splittings $[(1,6),(2,1)]$ ($d/4 \in \{3, 7\} \pmod 8$) and $[(1,5),(3,1)]$ ($d/4 \equiv 5 \pmod 8$) fail the $\Q_2$ square-discriminant test $u \equiv 1 \pmod 8$.
- **Theorem 2 (Pass #10 `4 || m` Audit — `NEG-M41`):** Across all $(c_3, c_2, c_1, c_0) \in \Z^4$ with $c_1, c_0$ odd, $\disc(x^4 + 2c_3 x^3 + 2c_2 x^2 + 2c_1 x + 2c_0) \equiv 80 \pmod{128}$ (proved universally in Lean `4.36.0` `thm04`), so $d(E_4)/16 \equiv 5 \pmod 8$. However, the unramified companion $K_4^{\mathrm{unr}}$ ($x^4 + x + 1$, $d = 229 \equiv 5 \pmod 8$) cancels it identically via $5 \cdot 5 = 25 \equiv 1 \pmod 8$, debunking the naive Pass #10 local kill heuristic on $A_8$ (`4` of `10` squares survive on $A_8$ after Euler/ZT filtering: `29,756, 29,764, 29,772, 29,788`). On $\mathrm{AGL}_3(2)$, however, inertia $I_2(E_4) \cong A_4$ fixes $5$ points $\neq 2$ (and $c_2(F_7) = 2 \implies d(F_7) \ge 1.724\text{B} > d_{\max}$), killing all `10/10` rigorously.
- **Theorem 3 (Symbolic $\Z_2$ Obstruction at `v_2(m) = 5`):** Proved universally over all $\Z^4$ in Lean `4.36.0` `thm07`, $\disc(x^4 + 4a_1 x^3 + 4b_1 x^2 + 8c_1 x + 2d_1)/1024 \equiv 5 + 2d_1^3 + 4b_1 \in \{3, 7\} \pmod 8$, multiplying by $5 \pmod 8$ to $\{7, 3\} \neq 1 \pmod 8$ and killing $[(1,4),(4,1)]$ on `29,728` and `29,792`.

---

## 2. The $\mathrm{AGL}_3(2)$ Four-Stage Resolvent Waterfall (`72/85` Killed) and `NEG-M44`

Across all $11$ conjugacy classes of $\mathrm{AGL}_3(2) = V_8 \rtimes \mathrm{GL}_3(2)$ ($|G| = 1{,}344$) and all $225$ Sylow-$2$ subgroups ($57$ transitive in $22$ classes), Artin-conductor evaluation proves $d(F_7) \mid d_F$, $d(F_7^*) \mid d_F$, and $d(F_{14}) \mid d_F^2$ for odd $m$:

1. **Stage 1 (`p = 2`, `-43 -> 42`):** Kills all $43$ even squares (all $68$ $p = 2$ triples), forcing $2 \nmid m$ and $\Frob_2 \in \mathrm{C09} \cup \mathrm{C10}$.
2. **Stage 2 (`p = 3`, `-4 -> 38`, `NEG-M40`):** All $672$ tame $p = 3$ pairs split into four exact $168$-pair quarters; the $(3,1)$ quarter refutes `WP 092`'s universal `$c_9 \ge 2$` claim while killing $9 \parallel m$ at $> 869\mathrm{M} \gg 98.89\mathrm{M}$, locking $\Frob_3 \in \mathrm{C07}$.
3. **Stage 3 (Non-Circular $\mathrm{AffPlane}_{14}$ Bootstrap & Euler Ceiling, `-21 -> 17`):** Using strictly non-circular locking ($5 \mid m \to 20.3577 \implies c_{25}(F_{14}) \ge 1$; then $7 \mid m \to 20.0106 \implies c_{49}(F_{14}) \ge 1$), kills $5\mid m$ ($8$), $7\mid m$ ($5$), $11\parallel m$ ($2$, $19.4273$), $13\parallel m$ ($3$, $19.2162$), $31^3$ ($1$), $17^2\cdot 103$ ($1$, $18.9972 > 18.9762$), and $29{,}831$ ($D_{\max}^{\mathrm{AGL}_3} = 889{,}787{,}060.06 < 29{,}831^2$).
4. **Stage 4 (Unbranched Zero-Negative-Tail $F_7 + F$-Euler Complementarity, `-4 -> 13`):** Every prime $p \ge 3$ satisfies $c_p(F) + c_p(F_7) \ge 1$ across all $11$ unramified classes and all $10$ $\mathrm{C01}$ ramified patterns (whereas $F_{14}$ fails complementarity on $\mathrm{C08}$, `NEG-M43`). Outward hardware-`FENV` evaluation kills `29,801` (`+0.6739`), `29,803` (`+0.0260`), `29,807` (`+0.4193`), and `29,819` (`+0.6904`), leaving strictly **$13$ odd squarefree survivors coprime to $30{,}030$** (`6` primes + `7` semiprimes).
5. **Exact Analytic Dual Barrier (`NEG-M44`):** Alternating $\mathrm{C08}/\mathrm{C09}$ Frobenius assignments across $p \ge 59$ simultaneously satisfy the $m = 29{,}797$ Euler budget and keep all explicit-formula lower bounds below $29{,}719^2$, proving that closing the remaining $13$ squares without GRH requires degree-$7/8$ Hunter--Minkowski geometry of numbers.

---

## 3. Fejér-Modulated Zero-Tail Compression, Optimal Tail Calculus, and NEW 36th $A_8$ Closure (`m = 29,735`)

Combining Fejér-modulated atoms $\Phi_N(\omega u)\, H_0(u)$ (halving pole cost while preserving Bochner positivity), Odlyzko's half-cosine $H_{\mathrm{odl}}$, and the exact optimal tail-guard exponent $\beta^*(Q_{\max}) = 1/\ln Q_{\max}$ ($\sech(0.11 u)$ at $Q_{\max} = 400{,}000$, `$10.28\times$` cheaper than $\sech(0.32 u)$ at `150k`, with strictly zero negative tail to $\infty$, contrasting with super-unit Ghost `G13` $\sech(1.25 u)$ decay `NEG-M42`):

- **World-Record Zero-GRH Floors (`50/50` sparse outward-`FENV` certificates):** General $\ge \mathbf{883{,}130{,}516}$ (`(11,59)`), $A_8 \ge \mathbf{883{,}133{,}187}$ (`(11,59)`), $\mathrm{AGL}_3(2) \ge \mathbf{883{,}136{,}904}$ (`(11,71)`), beating Remark 7 on `11/13` branches and `WP 092` on `10/13` branches.
- **Zero-Circularity Pure-Poitou Catalog ($\lambda = 0$):** Exact `16` pairs and `53` triples in $[11, 120]$ (including `(11, 41, 103)`).
- **NEW 36th $A_8$ Closure (`m = 29,735 = 5 \cdot 19 \cdot 313`, $d_F = 884{,}170{,}225$):** `q1 = 11` dies at $\lambda = 0$ via `(11, 25)`; `q1 = 13` kills all `4` `(p=3, p=5)` splittings (`{81,81}/{25,625}` hits **`884,499,109`** = `+328,884`, `4` atoms; other `3` die at $\lambda = 0$); `q1 = 16` is impossible (`v_2 = 0`); `q1 >= 17` exceeds $B_{c17} = \mathbf{884{,}273{,}553}$ (`+103,328`), lifting $A_8$ closure to **`36/85 = 42.35%`** (`49` survivors, strict `13 ⊂ 49 ⊂ 85`).
- **Strengthened `m = 29,740` (`d_F = 884,467,600`):** `{27,243}/{25,625}` reaches **`884,674,503`** (`+206,903`, `3` atoms), and `{81,81}/{25,625}` reaches **`884,586,149`** (`+118,549`, nearly `2x` Addendum B's `+60,011`).

---

## 4. Four-Plane Independent Verification & Thirteen-Paper Portfolio Retrospective

- **Plane 1 (Python 3.12 stdlib):** [`code/even_primitive_octic_verify.py`](code/even_primitive_octic_verify.py) — `9/9` gates (`E1`–`E7`, `R1` `20/20` SWE-sweep, `P1` `1,024`-trial `SplitMix64` RCT), emitting [`data/even_primitive_octic_calibration.json`](data/even_primitive_octic_calibration.json) and [`data/MANIFEST.sha256`](data/MANIFEST.sha256).
- **Plane 2 (Zero-Crate Pure Rust):** [`rust/src/lib.rs`](rust/src/lib.rs) — `7/7` suites, `8/8` release unit tests, `20/20` SWE-sweep, Addendum B FNV `0x4d9d11e73f0943f9`.
- **Plane 3 (Freestanding Zero-Heap Dual-Compiler Hardware-`FENV` C++20):** [`cpp/fenv_oracle.cpp`](cpp/fenv_oracle.cpp) — `7/7` gates, `58/58` sparse certificates across `400,000` primes, `g++` $\equiv$ `clang++` byte-identical, `0` heap symbols in `nm -u`.
- **Plane 4 (Live Lean `4.36.0` Kernel):** [`lean/EvenPrimitiveOctic.lean`](lean/EvenPrimitiveOctic.lean) & [`lean/Main.lean`](lean/Main.lean) — `25/25` theorems (`#print axioms` on all `25`, `0 sorryAx`, `0 Lean.ofReduceBool`).
- **Three-Plane `SplitMix64` Seam Parity (`SEED_PC7 = 0xE8EC71C020260013`):** `xor = 0x0a442c9181a7757d`, `fnv = 0x70c5948db4506d68`.
- **Quarantined `[GRH-Diag]`:** Odlyzko (1976) GRH on $f_0(b=2.60), c_2=1$ gives `944,651,780.80 > 890,007,374`, strictly isolated from all unconditional Zero-GRH theorems.
- **Portfolio Accounting:** Across all `13` Morpheus papers, **`47/50` (`94.0%`)** transitive degree-$8$ groups are unconditionally closed, the open discriminant width has collapsed by **`97.2216%`**, and **`86` negative findings** (`44` `NEG-M`, `12` `NEG-E`, `30` `NEG-W`) are preserved across six root-cause classes in [`NEGATIVES.md`](../../NEGATIVES.md).
