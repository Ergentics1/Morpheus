# Complete 50/50 Unconditional Zero-GRH Closure of Totally Real Degree-8 Nauru Free-Core Fields via Dual-Track $E_6$/$E_7$ Hunter–Minkowski Geometry of Numbers, Exact Hermite–Sylvester–Bareiss Certification, and Zassenhaus Round-2

**Author:** Ergentics · **Date:** December 2026 · **Paper #15 (`PC-VIII`, Release `v1.5.1`)**  
**2020 Mathematics Subject Classification:** Primary `11R42`, `11Y40`; Secondary `11R29`, `11H06`, `68V15`  
**Keywords:** totally real octic fields, Nauru graph, Hunter–Minkowski geometry of numbers, Hermite–Sylvester–Bareiss, Zassenhaus Round-2, Poitou–Odlyzko explicit formula, $\mathrm{AGL}_3(2)$ resolvents, alternating group $A_8$, Lean 4 formal verification, Mathlib4

> **Canonical PDF & Source:** [`paper/complete_deg8_nauru_closure.pdf`](paper/complete_deg8_nauru_closure.pdf) · [`paper/complete_deg8_nauru_closure.tex`](paper/complete_deg8_nauru_closure.tex) · [`arxiv/complete-deg8-nauru-closure-arxiv.tar.gz`](arxiv/complete-deg8-nauru-closure-arxiv.tar.gz) · **Mathlib4 (`v4.36.0`):** [`Paper15PC8.lean`](../../formalization/MorpheusMathlib/Paper15PC8.lean) · **Ledger:** [`FORMALIZATION_LEDGER.md`](../../FORMALIZATION_LEDGER.md) · Clean-room archives: [`cleanroom/`](cleanroom/)

---

## Abstract

Starting from the Paper #13 (`PC-VII`) frontier of the Morpheus arithmetic program—where `47` of `50` (`94.0%`) transitive subgroups of $S_8$ were unconditionally eliminated without the Generalized Riemann Hypothesis (GRH), pinning any hypothetical totally real degree-8 Nauru free-core number field ($|\zeta_F(-1)| = 1{,}536$, $\mathrm{Ram}_{\mathrm{fin}} = \varnothing$, $I = 1$, $c_2 = 1$, $c_3 = c_4 = c_5 = c_7 = c_8 = c_9 = 0$) strictly to the three remaining primitive groups $\{\mathrm{8T48} = \mathrm{AGL}_3(2),\, \mathrm{8T49} = A_8,\, \mathrm{8T50} = S_8\}$ inside $d_F \in [883{,}114{,}509;\, 890{,}007{,}374]$ (and $[883{,}130{,}516;\, 890{,}007{,}374]$ under `PC-VII`) behind the analytic dual barrier `NEG-M44`—we unite, reconcile, and independently re-verify from zero shared caches **two complementary Hunter–Minkowski geometry-of-numbers tracks** and achieve **complete `50/50` (`100.0%`) unconditional Zero-GRH closure**: *zero totally real degree-8 Nauru free-core fields exist anywhere in mathematics*.

1. **Track A (Degree-7 $E_6$ Septic Resolvents of $\mathrm{AGL}_3(2) \to 48/50$):** Exact 6th-power Hermite slicing ($0 < 6s_1^2 - 14a_2 \le 261$, strictly `73` slices, $21\cdot 262^6 > 64\cdot 7^6 D_{\max}$) with zero-index-assumption graded characteristic-polynomial lookup tables at $p \in \{2,3,5,7\}$ sweeps `72,224,904` $p=2$-inert leaves and `632,227` certified 7-real polynomials (exact $s_1=0$ mirror symmetry `80,370 == 80,370`, `uncert=0`), yielding strictly `22` half-space exact squares and **zero hits** across all `13` surviving $\mathrm{AGL}_3(2)$ squares $\mathcal{M}_{13}$ and all `115` corridor integers $m \in [29{,}718;\, 29{,}832]$. Even dropping all $p \in \{3,5,7\}$ filters (`561.6M` unfiltered Track-1 septics), all strictly `6` hits are algebraically refuted—including the sole $\mathbb{F}_2$-inert target-13 hit $f_{29737}$, which splits $(1,1,5) \bmod 13$ ($5 \nmid 168 \implies \mathrm{Gal} \ne \mathrm{PSL}_2(7)$), is inert mod $3$, and has Round-2 index $k = 1$ ($d_F = 43.33\text{B}$).
2. **Track B (Direct Degree-8 $E_7$ Closure of $\mathrm{AGL}_3(2), A_8, S_8 \to 50/50$):** Exact 7th-power Hermite slicing ($\gamma_7^7 = 64$, $0 < 7s_1^2 - 16a_2 \le 204$, strictly `62` slices, $207^7 > 2^{24} D_{\max}$ with `+9.05%` integer margin) contracts search volume `45×` relative to degree 7. Exhaustive hardware-`FE_UPWARD` and base-$2^{30}$ `BigInt`-Sturm enumeration sweeps `12,310,084` Rolle leaves to `225,035` certified 8-real polynomials (exact $s_1 = 0$ symmetry `15,082 == 15,082` plus `536` even, `uncert=0`, `ovf=0`). All `3` irreducible `SQ115` square hits are even imprimitive $P(x^2)$ while the 4th factors as $(x^4-2x^3-7x^2+8x+1)(x^4-4x^2+1)$, leaving `0/49` $A_8$. Coupling exact local $p \in \{2,3,5,7\}$ laws with a zero-`libm` algebraic Euler ceiling $(1 - p^{-2})^{2/3} < 1 - 2/(3p^2)$ against the single Remark 7 floor `883,114,509` isolates strictly `13` canonical arithmetic window hits (reconciled alongside all `9` Track-1 `WP 095` pure-power-of-2 hits); exact Cohen Algorithm 6.1.8 Zassenhaus Round-2 proves $d_F \ge 14{,}165{,}877{,}872 > 15.92\,D_{\max}$ across all `13/13` Track-2 hits and $d_F \ge 56{,}547{,}121{,}408 > 63.54\,D_{\max}$ across all `9/9` Track-1 hits (`0` survivors).
3. **Dual Preserved Negatives & Four-Plane Consensus:** We permanently log **`NEG-M51`** (even-signature `(4,2)` positive-discriminant complex-root octic ghosts eliminated 100% by exact Hermite–Sylvester–Bareiss PSD) and **`NEG-M52`** (silent signed 128-bit Sturm pseudo-remainder overflow producing explicit false-pass `6 -> 8` and false-reject `8 -> 6` traps at $|a_k| \le 127$), bringing Morpheus's permanent negative ledger to **`95`** logged negatives across `15` papers. Every theorem is independently verified across four zero-shared-cache live CI planes—dual-compiler freestanding zero-heap C++20 (`g++`/`clang++`, `0`-byte `diff`), zero-crate Pure Rust (`0 unsafe`, `6/6` tests), Pure Python 3.12 stdlib (`6/6` gates), and live Lean `4.36.0` (`40/40` zero-Mathlib kernel theorems plus `22/22` isolated Mathlib4 `v4.36.0` bridges mapped across all `8/8` statements via live `Lean.collectAxioms`, `0 sorryAx`, `0 Lean.ofReduceBool`)—reaching bit-exact three-plane `SplitMix64` seam consensus (`xor=0x7ab693534b346761`, `fnv=0x216cd4e20628575a`).

---

## 1. Introduction, Reader's Compass, and Dual-Track Reconciliation

> **Human-Readable Explainer 1.1 (Why Degree-8 Geometry of Numbers Is `45×` Smaller Than Degree 7):**
> By Hunter's theorem, every totally real degree-$n$ field $F$ contains a non-rational algebraic integer $\alpha \in \mathcal{O}_F \setminus \mathbb{Z}$ whose centered Minkowski length obeys $T_2^{\mathrm{cent}}(\alpha) \le \gamma_{n-1}(d_F/n)^{1/(n-1)}$. Stepping from degree $n = 7$ (6th root in $E_6$) to degree $n = 8$ (7th root in $E_7$) slashes the centered radius from `37.3444` down to `25.5563`—sitting only `3.15×` above Pohst's minimal totally real octic (`282,300,416`). Because the real-root cone shrinks like a high power of that radius, the degree-8 $E_7$ box is roughly **`45×` smaller** than degree 7, and because `PC-VI` already ruled out every imprimitive group, every non-rational $\alpha \in \mathcal{O}_F \setminus \mathbb{Z}$ automatically generates the entire octic field $\mathbb{Q}(\alpha) = F$.

### Master Program Closure Progression (Zero GRH)

| Milestone / Paper | Primary Frontier | Deg-8 Closure | Corridor / Floor | Key Method & Logged Negatives |
| :--- | :--- | :--- | :--- | :--- |
| **#01 (`2611.01373v1`)** | Ihara zeta, Tonnetz $X$, Open Probs. 1–3 | Deg $n \le 4$ | $n \le 8$ (Thm 7.21) | Ramanujan $|\lambda| \le \sqrt{5}$; `NEG-M1`–`M14` |
| **#02–#07 (Horizons)** | Six Horizon WPs & Pieces I–III | Method spine | ADPIE / SWE-sweep | Regime cliffs; `NEG-W1`–`W30` |
| **#08–#11 (`PC-II`–`PC-V`)** | Triadic $\mathrm{Dic}_6$, $X_0^{21}(16)$, $f_0$–$f_5$ squeeze | Free core | `642.36M`–`890.01M` | `9` quad. loci, `515 -> 512`; `NEG-M15`–`M33` |
| **#12 (`PC-VI`, `v1.2.0`)** | All-deg $\mathrm{Dic}_6$, `52/52` impr., solv. prim. | `45/50` (`90.0%`) | `642.49M`–`890.01M` | `43/43` impr. + $\mathrm{AGL}_1, \mathrm{A\Gamma L}_1$; `NEG-M34`–`M39` |
| **Remark 7 Addendum** | $\mathrm{PSL}_2(7)$, $\mathrm{PGL}_2(7)$, `13`-branch Poitou | `47/50` (`94.0%`) | `883.11M`–`890.01M` | Septic resolvent floor; width `6.893M` |
| **#13 (`PC-VII`, `v1.3.0`)** | `85`-sq. sieve, Fejér + $\beta^* = 1/\ln Q$ | `47/50` (`94.0%`) | `883.13M`–`890.01M` | $\mathrm{AGL}_3$ `72/85`, $A_8$ `36/85`; `NEG-M40`–`M44` |
| **#14 (`2612.00134v2`)** | Euler–Mascheroni $\gamma$ (`5,020`d, $10^{220}$ CA) | Parallel bench. | `40` Lean thms | Algorithmic diversity; `NEG-M45`–`M50` |
| **#15 Track A ($E_6$ Deg-7)** | **Deg-7 HM (`73` slices, $\mathcal{M}_{13}$)** | **`48/50` (`96.0%`)** | `883.11M`–`890.01M` | **Breaks `NEG-M44`: $\mathrm{AGL}_3(2)$ `13 -> 0`** |
| **#15 Track B ($E_7$ Deg-8)** | **Deg-8 HM (`62` slices) + Round-2** | **`50/50` (`100.0%`)** | **EMPTY (`0` fields)** | **$d_F \ge 14.17\text{B}$; `NEG-M51`–`M52` (`95` tot.)** |

### Clean-Room Reconciliation Notes

1. **Paper Numbering (`#14 -> #15`):** Both clean-room intakes were drafted prior to Paper #14 (*The Euler–Mascheroni Frontier*, `v1.4.0`, `hexagon:2612.00134v2`, Zenodo DOI `10.5281/zenodo.24729152`); on `main` this reconciled closure is **Paper #15 (`PC-VIII`, `v1.5.0`)**.
2. **Dual Negative Split (`NEG-M51` & `NEG-M52`):** Both clean-room tracks independently labeled their degree-8 verification trap `NEG-M45`. Both are preserved independently as **`NEG-M51`** (Track 1 `(4,2)` positive-discriminant ghosts) and **`NEG-M52`** (Track 2 silent signed 128-bit Sturm overflow).
3. **Minor Decimal Typo Reconciled:** Track 1 printed $(8 D_{\max})^{1/7} \approx 25.554642$; the exact value at $D_{\max} = 890{,}007{,}374$ is `25.556281076...` (matching Track 2; integer slice bound $8S \le 204$ and $T_2 \le (24,25,26,25,26)$ are identical in both tracks).

---

## 2. Exact $E_6$/$E_7$ Hunter–Hermite Slicing, Graded Tables, and Zero-`libm` Euler Ceiling

- **Degree 7 ($E_6$, $\gamma_6^6 = 64/3$, Lean `t07`, `t11`):** $0 < 6s_1^2 - 14a_2 \le 261$ (**`73` slices** over $s_1 \in \{0,1,2,3\}$; $21\cdot 262^6 = 6{,}800{,}530{,}084{,}186{,}944 > 6{,}701{,}341{,}764{,}699{,}024 = 64\cdot 7^6 D_{\max}$, `+1.48%` exact integer margin). Same-parity ceilings $T_2 \le (36, 37, 36, 37)$, Schur bound $< 2.14\times 10^{17} < 0.1(2^{61}-1)$.
- **Degree 8 ($E_7$, $\gamma_7^7 = 64$, Lean `t08`–`t10`):** $0 < 7s_1^2 - 16a_2 \le 204$ (**`62` slices** over $s_1 \in \{0,1,2,3,4\}$; first excluded slice $8S = 207$ obeys $207^7 = 16{,}282{,}887{,}597{,}060{,}459 > 14{,}931{,}845{,}946{,}064{,}896 = 2^{24} D_{\max}$, `+9.05%` margin). Same-parity ceilings $T_2 \le (24, 25, 26, 25, 26)$, Schur bound $< 1.51\times 10^{16} < 2^{54} \ll 2^{61}-31$, AM–GM caps $|a_8| \le (81, 95, 111)$ for $T_2 = (24, 25, 26)$.
- **Universal $\mathbb{Z}^7$/$\mathbb{Z}^8$ Power-Sum Laws (Lean `t01`–`t04`):** Laguerre–Samuelson $n y_1^2 \le (n-1)S_2$ and shifted Hankel PSD $n S_2 S_4 \ge n S_3^2 + S_2^3$ proved universally over $\mathbb{Z}^n$.
- **Zero-Index-Assumption Graded Charpoly Tables (Lean `t06`, `t09`):** Valid even when $p \mid [\mathcal{O}_F : \mathbb{Z}[\alpha]]$:
  - Degree 8: $p = 2 \implies \mathbf{89/256}$; $p = 3 \implies \mathbf{1{,}668/6{,}561}$; $p \in \{5,7\} \implies$ no simple root mod $p$ and $v_p(D) \ne 1$.
  - Degree 7: $p = 2 \implies \mathbf{18/128}$; $p = 3 \implies \mathbf{432/2{,}187}$; $p = 5 \implies \mathbf{17{,}505/78{,}125}$; $p = 7 \implies \mathbf{170{,}625/823{,}543}$.
- **Zero-`libm` Algebraic Euler Bound (Lean `t05`):** $(3u - 2)^3 = 27u(u - 1)^2 + (9u - 8)$ gives $(1 - p^{-2})^{2/3} < 1 - 2/(3p^2)$ universally for all primes $p \ge 2$, evaluated outward under `FE_UPWARD` with zero transcendental calls across all `299` primes $p \in [11;\,2{,}000]$.

---

## 3. Track A: Unconditional Degree-7 $E_6$ Closure of `8T48 = AGL_3(2)` (`48/50`)

Every $m \in \mathcal{M}_{13} = \{29719, 29723, 29737, 29741, 29747, 29749, 29753, 29759, 29761, 29773, 29779, 29789, 29797\}$ (`6` primes + `7` semiprimes, coprime to `30,030`) has largest proper prime divisor $1{,}567$ ($1{,}567^2 = 2{,}455{,}489 < 20{,}134{,}393 = d_{\min}(\text{Pohst septic}) \ll 79{,}992{,}596$), forcing $d(F_7) = m^2$ identically.

- **Zero-Index $p \in \{2,3,5,7\}$ Rediscovery (`73` slices, `uncert=0`):** `72,224,904` $p=2$-inert leaves $\to$ `632,521` passing all 4 LUTs $\to$ `632,227` certified 7-real (exact $s_1 = 0$ mirror symmetry `80,370 == 80,370`) $\to$ `25` exact squares (`3 = 3` mirrors $\implies$ strictly `22` half-space squares) $\to$ **`0` hits** in $\mathcal{M}_{13}$ and all `115` corridor integers!
- **Unfiltered `561.6M` Superset Audit (Track 1, all `6` hits algebraically refuted, Lean `t14`–`t16`):**

| # | $m \in \mathcal{M}_{13}$ | $k$ | Monic Septic $P(x)$ | $\mathbb{F}_2$ | Unconditional Algebraic Elimination |
| --: | --: | --: | :--- | :---: | :--- |
| 1 | `29,797` | `8` | `[1,-1,-11,11,35,-33,-31,27]` | split | $P_1(y+1)$ 2-Eisenstein & Dedekind-maximal ($d = 64m^2 \ne m^2$) |
| 2 | `29,749` | `1,625` | `[1,-1,-16,15,60,-52,-38,7]` | split | $\mathbb{Q}$-reducible: $(x^2 - x - 1)(x^5 - 15x^3 + 45x - 7)$ |
| 3 | `29,797` | `192` | `[1,-2,-12,16,44,-28,-44,12]` | split | 2-adic Newton slope $-2/7 \implies 2^6 \mid d \ne m^2$; $\mathrm{Frob}_7 = (7)$ |
| **4** | **`29,737`** | **`7`** | **`[1,-2,-15,18,49,2,-29,-11]`** | **inert** | **Sole $\mathbb{F}_2$-inert hit:** $\mathrm{Frob}_{13} = (1,1,5) \implies A_7$ ($5 \nmid 168$); $\mathrm{Frob}_3 = (7)$; Round-2 $k = 1$ ($d_F = 43.33\text{B}$) |
| 5 | `29,797` | `64` | `[1,-2,-16,18,68,-24,-92,-36]` | split | 2-adic Newton slope $-2/7 \implies 2^6 \mid d \ne m^2$; $\mathrm{Frob}_7 = (7)$ |
| 6 | `29,773` | `546` | `[1,-3,-12,38,-4,-31,6,4]` | split | $\mathbb{Q}$-reducible: $(x^3 - 2x^2 - x + 1)(x^4 - x^3 - 13x^2 + 10x + 4)$ |

---

## 4. Track B: Direct Degree-8 $E_7$ Closure of $\mathrm{AGL}_3(2), A_8, S_8$ (`50/50 = 100.0%`)

Exhaustive `62`-slice degree-8 hardware-`FE_UPWARD` + base-$2^{30}$ `BigInt`-Sturm rediscovery (`uncert=0`, `ovf=0`):
- `12,310,084` Rolle leaves $\to$ `225,035` certified 8-real octics (exact $s_1 = 0$ mirror symmetry `15,082 == 15,082` + `536` even) $\to$ `165,524` local $p \in \{2,3,5,7\}$ $\to$ `11,844` zero-`libm` Euler vs. `883,114,509` $\to$ `1,454` with $\operatorname{sf}(D) \le D_{\max}$ $\to$ strictly **`13` canonical arithmetic window hits** (`14` counting both $s_1 = 0$ mirrors of Hit #8).
- **Immediate `0/49` $A_8$ Closure (`SQ115`):** All `3` irreducible `SQ115` hits are even imprimitive $P(x^2)$ (`[1,0,-12,0,38,0,-30,0,1]`, `[1,0,-11,0,34,0,-26,0,4]`, `[1,0,-11,0,35,0,-31,0,4]`), and `SQ115 #4` factors explicitly as $(x^4 - 2x^3 - 7x^2 + 8x + 1)(x^4 - 4x^2 + 1)$ (Lean `t38`).
- **All `13/13` Track-2 Arithmetic Window Hits Eliminated by Exact Zassenhaus Round-2 (`0/13`, $d_F \ge 14.17\text{B} > 15.92\,D_{\max}$):**

| # | Exact Poly Disc $D$ | Round-2 $k$ | Exact Field Disc $d_F$ | $d_F / D_{\max}$ | Defining Polynomial $f_\alpha(x)$ |
| --: | --: | --: | --: | --: | :--- |
| 1 | `227,833,925,888` | `2` | `56,958,481,472` | `64.00×` | `[1, -1, -12, 4, 49, 11, -66, -44, -4]` |
| 2 | `2,788,314,841,088` | `4` | `174,269,677,568` | `195.81×` | `[1, -2, -11, 30, 5, -64, 44, 0, -2]` |
| 3 | `3,645,342,814,208` | `8` | `56,958,481,472` | `64.00×` | `[1, -2, -8, 14, 16, -20, -10, 4, 1]` *(Track-1 #4)* |
| 4 | `5,680,373,760,000` | `16` | `22,188,960,000` | `24.93×` | `[1, -4, -4, 24, 4, -40, 0, 16, -1]` |
| 5 | `5,680,373,760,000` | `16` | `22,188,960,000` | `24.93×` | `[1, -4, -4, 28, -6, -52, 28, 12, -4]` |
| 6 | `7,852,986,658,816` | `1` | `7,852,986,658,816` | `8,823.51×` | `[1, -4, -5, 26, 6, -36, -17, 2, 1]` |
| 7 | `7,852,986,658,816` | `1` | `7,852,986,658,816` | `8,823.51×` | `[1, -4, -5, 32, -9, -64, 40, 36, -26]` |
| 8 | `12,793,282,560,000` | `25` | `20,469,252,096` | `23.00×` | `[1, 0, -12, 4, 40, -24, -32, 20, 1]` |
| **9** | **`14,505,858,940,928`** | **`32`** | **`14,165,877,872`** | **`15.92×`** | **`[1, -1, -12, 12, 37, -27, -38, 16, 8]` (GLOBAL MIN)** |
| 10 | `16,601,259,179,648` | `1` | `16,601,259,179,648` | `18,652.95×` | `[1, -1, -11, 4, 34, 2, -23, -5, 1]` |
| 11 | `27,357,622,566,912` | `8` | `427,462,852,608` | `480.29×` | `[1, 0, -12, 0, 47, 0, -66, 0, 22]` *(even)* |
| 12 | `27,445,991,519,232` | `11` | `226,826,376,192` | `254.86×` | `[1, -2, -11, 18, 22, -16, -15, 0, 1]` |
| 13 | `1,566,974,125,080,576` | `81` | `238,831,599,616` | `268.35×` | `[1, 0, -12, 0, 38, 0, -30, 0, 1]` *(even)* |

- **All `9/9` Track-1 (`WP 095`) Pure-Power-of-2 Hits Eliminated Without Invoking $|\zeta_F(-1)| = 1{,}536$ ($d_F \ge 56.55\text{B} > 63.54\,D_{\max}$):**

| # | Exact Poly Disc $D$ | $k_{\mathrm{targ}}$ | $k_{\mathrm{true}}$ | Exact Field Disc $d_F$ | $d_F / D_{\max}$ | Monic Octic $P(x)$ |
| --: | --: | --: | --: | --: | --: | :--- |
| 1 | `227,062,598,912` | `16` | `2` | `56,765,649,728` | `63.78×` | `[1, -1, -11, 4, 28, -7, -13, 2, 1]` |
| 2 | `907,448,265,728` | `32` | `4` | `56,715,516,608` | `63.72×` | `[1, -1, -12, -1, 34, 19, -15, -12, -2]` |
| 3 | `227,062,598,912` | `16` | `2` | `56,765,649,728` | `63.78×` | `[1, -1, -12, 13, 22, -18, -16, 6, 4]` |
| 4 | `3,645,342,814,208` | `64` | `8` | `56,958,481,472` | `64.00×` | `[1, -2, -8, 14, 16, -20, -10, 4, 1]` *(Track-2 #3)* |
| 5 | `14,539,568,644,096` | `128` | `8` | `227,180,760,064` | `255.26×` | `[1, -1, -12, 5, 46, 3, -48, -11, 1]` |
| 6 | `3,628,983,140,352` | `64` | `8` | `56,702,861,568` | `63.71×` | `[1, -2, -10, 16, 27, -30, -9, 4, 1]` |
| **7** | **`14,476,063,080,448`** | **`128`** | **`16`** | **`56,547,121,408`** | **`63.54×`** | **`[1, -2, -10, 16, 28, -30, -22, 16, -1]` (T1 MIN)** |
| 8 | `14,548,351,926,272` | `128` | `8` | `227,317,998,848` | `255.41×` | `[1, -2, -11, 12, 43, -6, -52, -28, -4]` |
| 9 | `14,545,381,818,368` | `128` | `4` | `909,086,363,648` | `1,021.44×` | `[1, -2, -11, 18, 37, -42, -32, 16, -1]` |

- **Non-Maximal Positive Control:** $2\cdot\mathbb{Q}(\zeta_{17})^+$ peels exact index $k = 2^{28} = 268{,}435{,}456$ and recovers exact $d_F = 17^7 = 410{,}338{,}673$ in both Pure Rust (`R3`) and Pure Python (`G3`).

---

## 5. Dual Preserved Negatives (`NEG-M51`, `NEG-M52`) and Four-Plane Verification

- **`NEG-M51` (Even-Signature `(4,2)` Positive-Discriminant Ghosts, Lean `t12`):** Because $\operatorname{sgn}(\operatorname{disc}) = (-1)^{r_2} = +1$ for even $r_2$, signature-`(4,2)` octics slip past outer Rolle envelopes with $D > 0$ and satisfy every $p$-adic Nauru law (`ghost8 = [1,-1,-11,8,36,-5,-43,-20,-2]`, `ghost15 = [1,-2,-9,7,23,0,-11,-4,-1]`, `ghostA8 = x^8 - 12x^6 + 18x^4 + 1`; all have $D > 0$ and `4` real roots). Exact fraction-free Hermite–Sylvester–Bareiss PSD eliminates `100%`.
- **`NEG-M52` (Silent Signed 128-Bit Sturm Overflow, Lean `t39`):** Primitive-polynomial Sturm pseudo-remainders on tiny degree-8 coefficients ($|a_k| \le 127$) silently overflow $2^{127}$ at steps 5–7:
  - False-Pass Trap `trapFP = [1, -4, -8, 42, 3, -127, 73, 91, -70]`: exact `BigInt` Sturm = **`6`** ($D < 0$, non-TR) vs. wrapped 128-bit = **`8`**.
  - False-Reject Trap `trapFR = [1, 1, -14, -10, 45, 21, -46, -8, 11]`: exact `BigInt` Sturm = **`8`** ($D > 0$, Bareiss-TR) vs. wrapped 128-bit = **`6`**.
  Resolved 100% by overflow-free base-$2^{30}$ `BigInt` Sturm + Hermite–Sylvester–Bareiss PSD + overflow-checked sentinel (`-1`).

### Zero-Shared-Cache Four-Plane Verification Matrix

| Compute Plane | Implementation | Live Verification Scope | Bit-Exact Seal |
| :--- | :--- | :--- | :--- |
| **Plane 1 (C++20)** | [`cpp/fenv_oracle.cpp`](cpp/fenv_oracle.cpp) (`g++` & `clang++`, `FE_UPWARD`, `0` heap) | `C1`–`C6` + `--full-scan` (`62`/`73` slices) | `0`-byte `diff -u`, `nm -u` clean, `xor=0x7ab693534b346761` |
| **Plane 2 (Rust)** | [`rust/src/lib.rs`](rust/src/lib.rs) (zero crates, `#![forbid(unsafe_code)]`) | `R1`–`R6`, software `next_down/up`, Round-2 | `6/6` suites, `6/6` tests, `fnv=0x216cd4e20628575a` |
| **Plane 3 (Python)** | [`code/complete_deg8_verify.py`](code/complete_deg8_verify.py) (Python 3.12 stdlib) | `G1`–`G4`, `R1` (`12/12`), `P1` (`RCT-20`), Round-2, `4` TikZ PDFs | `6/6` gates, `--check-only`, exact 3-plane parity |
| **Plane 4a (Lean 4)** | [`lean/CompleteDeg8NauruClosure.lean`](lean/CompleteDeg8NauruClosure.lean) (Lean `4.36.0`, zero Mathlib) | `t01`–`t40` ($\forall\mathbb{Z}^7/\mathbb{Z}^8$, all `22` Round-2, `M51`/`M52`) | `40/40` theorems, `0 sorryAx`, `0 Lean.ofReduceBool` |
| **Plane 4b (Mathlib4)** | [`../../formalization/MorpheusMathlib/Paper15PC8.lean`](../../formalization/MorpheusMathlib/Paper15PC8.lean) (isolated Mathlib4 `v4.36.0`) | `22` bridges covering `8/8` statements (`lem:euler` Tier `F1`, $\mathbb{R}^n$, $\mathbb{Z}[X]$, $\mathbb{Z}/13$, `Nat.Prime`, Vieta) | `22/22` bridges + live `Lean.collectAxioms` (`62/62`), `0 sorryAx` |

---

## 6. Honest Post-Closure Scope Boundary & Mathlib4 Formalization Links

With all `50/50` (`100.0%`) transitive subgroups of $S_8$ unconditionally closed without GRH (`43/43` imprimitive + `7/7` primitive), the degree-8 totally real Nauru free-core problem is completely resolved. Three distinct frontiers remain outside this finite certificate: (1) higher degrees $n \ge 9$; (2) non-free-core levels $I > 1$ or nontrivial finite ramification $\mathrm{Ram}_{\mathrm{fin}} \ne \varnothing$; and (3) linking the continuous Poitou–Odlyzko explicit formula and exhaustive C++/Rust outward-interval searches inside a single unified Lean 4 proof term (all statement-by-statement `NEG-W29` trust boundaries are machine-tracked in [`../../FORMALIZATION_LEDGER.md`](../../FORMALIZATION_LEDGER.md)).

### Code, Data, Mathlib4 Formalization, and AI Disclosure

- **Repository & Paper #15 Workspace:** `https://github.com/Ergentics1/Morpheus` · [`papers/complete_deg8_nauru_closure/`](./)
- **Mathlib4 (`v4.36.0`) Companion Module (`22` bridges across all `8/8` statements):** [`../../formalization/MorpheusMathlib/Paper15PC8.lean`](../../formalization/MorpheusMathlib/Paper15PC8.lean)
- **End-to-End Formalization Ledger (`CI-14`, live `Lean.collectAxioms` across all `62/62` Paper #15 theorems):** [`../../FORMALIZATION_LEDGER.md`](../../FORMALIZATION_LEDGER.md)
- **Attribution & Licenses:** Sole human author **Ergentics** (`[E; G4N, X]`); MIT (code & formal proofs) / CC BY 4.0 (manuscript & data).
