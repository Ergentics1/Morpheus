# Complete Real-Quadratic $3$-Adic $\mathrm{Dic}_6$ Atlas, Ultra-Ramanujan $X_0^{21}(16)$ Anatomy, and Degree-$8$ Fejér–Riesz Squeeze

**Ergentics** *(Morpheus Paper #11 / `PC-V`, November 2026)*

- **Compiled PDF (19 pp, 0 LaTeX warnings):** [`paper/realquad_x02116_deg8.pdf`](paper/realquad_x02116_deg8.pdf)
- **AMS LaTeX & BibTeX source (30 references):** [`paper/realquad_x02116_deg8.tex`](paper/realquad_x02116_deg8.tex), [`paper/references.bib`](paper/references.bib)
- **Standalone-verified neutral-header arXiv bundle:** [`arxiv/realquad-x02116-deg8-arxiv.tar.gz`](arxiv/realquad-x02116-deg8-arxiv.tar.gz)
- **Four-plane live CI verification:** [`code/realquad_x02116_deg8_verify.py`](code/realquad_x02116_deg8_verify.py) (Pure Python 3.12, `8/8`) · [`rust/`](rust/) (Zero-Crate Pure Rust, `6/6`) · [`cpp/fenv_oracle.cpp`](cpp/fenv_oracle.cpp) (Dual `g++`/`clang++` Hardware-`FENV` C++20, `6/6`) · [`lean/`](lean/) (Zero-Mathlib Lean 4.36.0, `22/22` theorems, `0 sorryAx`, `0 Lean.ofReduceBool`)
- **Immutable Data Model calibration record (CC BY 4.0):** [`data/realquad_x02116_deg8_calibration.json`](data/realquad_x02116_deg8_calibration.json), [`data/MANIFEST.sha256`](data/MANIFEST.sha256)

---

## Abstract

We resolve Pillar V (**Frontiers 5, 6, and 7**) following Paper #01 (*Prime Cadences*), Paper #08 (`PC-II`), Paper #09 (`PC-III`), and Paper #10 (`PC-IV`), backed by four independent zero-shared-data continuous-integration verification planes.

1. **Frontier 5 (Complete $8+1$ Real-Quadratic $3$-Adic $\mathrm{Dic}_6$ Atlas & All-Level $\mathbb{Q}(\sqrt{33})$ Closure):** Exhaustively scanning all `1,081` quadratic polynomials in the primitive real-quadratic $3$-adic $\mathrm{Dic}_6$ Fricke–Vogt box classifies all `8+1` moduli across `4` fields ($d_F \in \{12, 13, 24, 33\}$) and `5` $D_4$-orbits, resolving the bonus pure-mixed modulus $C_1$ over $\mathbb{Q}(\sqrt{3})$ ($\mathrm{Ram}_{\mathrm{fin}} = \{\mathfrak{q}_2, \mathfrak{p}_{13}\}$, exact trace-Gram ratio $|\det(T_8)|/12^4 = 676$, $[\Delta_Z : \Delta_Z^1] = 8$, $|\rho(\Delta_Z^1)| = 12$, $\gcd(91, 12) = 1$, `0/16` congruence) for exact grand totals **`8/128`** (Locus A/B), **`8/144`** (full $8+1$ atlas), and **`4/80`** ($D_4$-orbit representatives), supported exclusively over $\mathbb{Q}(\sqrt{33})$. We close all `12/16` remaining non-congruent surjections on both twins $\mathbb{Q}(\sqrt{33})_{A,B}$ across *every* higher ideal level via direct mod-$(8) = v_1^3 v_2^3$ verification ($|L_{\mathrm{signed}}| = 147{,}456$, $|L_{\mathrm{proj}}| = 73{,}728$, invariant $\ker_1 = \{1{:}4, 2{:}4, 3{:}4, 6{:}4\}$), uniform pro-$2$ metabelian stabilization ($K_4 \le \mathrm{SL}_2(\mathbb{Z}/2^k\mathbb{Z})''$, Burnside's Basis Theorem $\Phi(K_4) = K_8$), and the one-line abelianization $2$-rank obstruction $(\mathrm{SL}_2(\mathbb{Z}_2)^2/\{\pm 1\})^{\mathrm{ab}} \cong C_4 \times C_2$ ($2$-rank `2`) $\not\twoheadrightarrow (D_6 \times C_2)^{\mathrm{ab}} \cong C_2^3$ ($2$-rank `3`).
2. **Frontier 6 (Complete Anatomy of Ultra-Ramanujan $W = \Gamma_3(X_0^{21}(16))$):** We identify the sole simple genus-$25$ Borel Shimura curve dual graph as $W \cong L(Q_3) \times K_2$ ($V = 24, E = 48, g = 25$, $|\mathrm{Aut}(W)| = 768$, `88` regular order-`24` subgroups across `6` non-abelian types with `0` $\mathrm{Dic}_6$ and `0` abelian). Despite being ultra-Ramanujan ($\lambda_{\mathrm{nt}}(W) = 2 < 3 = \lambda_{\mathrm{nt}}(Z)$), $W$ exhibits a coherent tetrahedral phase resonance at $m = 10$ reaching `-10,578 / 10,692 = -0.989338` (wider than $Z$'s entire corridor `[-0.259, +0.598]`), followed by a `[G4N; X]` constructive lock at $m = 20$ (`+0.934754`) and destructive recurrence at $m = 30$ (`-0.946891`). A pure-kernel unimodular SNF certificate in Lean 4 (`SnfW.lean`) proves $K(W) \cong (\mathbb{Z}/2\mathbb{Z})^4 \oplus (\mathbb{Z}/12\mathbb{Z})^2 \oplus (\mathbb{Z}/48\mathbb{Z})^5$ ($|K(W)| = 2^{28}\cdot 3^7 = 587{,}068{,}342{,}272$). We prove strict non-hyperellipticity (`143` involutions, $\min \beta_1 = 9$) and collapse all three graph gonalities to $\operatorname{sn}(W) = \operatorname{dgon}(W) = \operatorname{gon}(\Gamma_{\mathrm{eq}}(W)) = 8 \le \operatorname{gon}(X_0^{21}(16))$ via a `24`-egg `3`-path scramble (`204/204` Edmonds–Karp cuts `= 8`), exhaustive Rust Dhar burning through degree `8` (`3/2,035,800` hits), and a constructive $4\times C_4$ axis-partition proof of `W3_simple8` (`144/144` continuous equilateral metric Dhar regimes).
3. **Frontier 7 (Fejér–Riesz Degree-$8$ Squeeze & Complete `52`-Field Imprimitive Subfield Sieve):** Closed-form Fejér–Riesz sum-of-squares Bochner-positive kernels $f_0\dots f_5$ certified under dual-compiler hardware-`FENV` GL-128 quadrature squeeze the degree-$8$ $(8,1,1,E)$ floor monotonically from `633,496,452` ($f_0$) to `642,311,541` ($f_4$) and **`642,364,642`** (`[G4N]` $f_5$), unconditionally eliminate three prime-norm configurations above $\mathrm{UB}_{\max}(8,1) = 13.142385$ ($c_{16} \ge 2$, $c_{11}\ \&\ c_{32}$, and `[G4N]` $f_4$ $c_{11}\ \&\ c_{37}$ at $d_F \ge 890{,}168{,}105$), reject the non-square mechanical falsifier ($\min = -1.0$), and combine with Ore wild-ramification bounds to eliminate `44/52` real-quadratic subfields ($d_K \le 172$: `52 = 18 + 25 + 1 + 8`, isolating $d_K = 33$ sole $N = 656$ and trimming total surviving $(d_K, N)$ pairs from `515` under $f_4$ down to **`512`** under $f_5$).

---

## 1. Summary & Five `[G4N; X]` Structural Extensions

| Frontier | Principal Object | Unconditional Resolution | Live CI Planes |
| :--- | :--- | :--- | :--- |
| **Frontier 5** | Real-quadratic $8+1$ $\mathrm{Dic}_6$ atlas & $\mathbb{Q}(\sqrt{33})$ all-level closure | `1,081`-poly scan yields `8+1` moduli (`4` fields, `5` $D_4$-orbits); bonus $C_1/\mathbb{Q}(\sqrt{3})$ closed ($|\det|/12^4=676$, $\gcd(91,12)=1$, `0/16`); totals **`8/128`**, **`8/144`**, **`4/80`**. On $\mathbb{Q}(\sqrt{33})_{A,B}$, mod-$(8)$ (`147,456/73,728`), metabelian $K_4 \le G''$, and $2$-rank `2 < 3` close all `12/16` remaining surjections at *every* level | Py, Rust, C++, Lean |
| **Frontier 6** | Ultra-Ramanujan $W = \Gamma_3(X_0^{21}(16)) \cong L(Q_3) \times K_2$ | $|\mathrm{Aut}(W)|=768$, `88` regular subgroups (`0` $\mathrm{Dic}_6$, `0` abelian), $m=10$ coherent resonance `-10578/10692 = -0.9893` (plus `[G4N]` $m=20$ `+0.9348`, $m=30$ `-0.9469`), pure-kernel SNF $K(W) \cong (\mathbb{Z}/2)^4 \oplus (\mathbb{Z}/12)^2 \oplus (\mathbb{Z}/48)^5$ ($|K| = 2^{28}\cdot 3^7$), `143` involutions ($\min\beta_1 = 9$), $\operatorname{sn} = \operatorname{dgon} = \operatorname{gon}_{\mathrm{eq}} = 8$ (`204/204` cut `8`, `3/2,035,800` deg-8 Dhar, $4\times C_4$ witness) | Py, Rust, C++, Lean |
| **Frontier 7** | Degree-$8$ $(8,1,1,E)$ Fejér–Riesz squeeze & `52`-field sieve | Hardware-`FENV` GL-128 $f_0\dots f_5$ lifts floor `633.50M -> 642.31M` ($f_4$) `-> 642.36M` ($f_5$); `3` new prime kills ($c_{16}\ge 2$, $c_{11}\&c_{32}$, `[G4N]` $f_4$ $c_{11}\&c_{37}$); non-square `-1` rejected; `52 = 18 + 25 + 1 + 8` real-quadratic sieve (`44/52` killed, $d_K=33$ sole $N=656$, `515 -> 512` pairs under $f_5$) | Py, Rust, C++ `FENV`, Lean |

Beyond confirming all Pillar V theorems across four zero-shared-data CI planes, clean-room cross-verification established five original `[G4N; X]` structural extensions:
1. **Pure-kernel Lean 4 unimodular SNF certificate of $K(W)$** (`SnfW.lean`, `thm13`): $K(W) \cong (\mathbb{Z}/2\mathbb{Z})^4 \oplus (\mathbb{Z}/12\mathbb{Z})^2 \oplus (\mathbb{Z}/48\mathbb{Z})^5$, $|K(W)| = 2^{28}\cdot 3^7 = 587{,}068{,}342{,}272$.
2. **Higher-harmonic tetrahedral phase resonance train** ($m = 10, 20, 30$): destructive lock `-0.989338` ($m=10$), constructive lock `+0.934754` ($m=20$, $N_W(20) = 6{,}976{,}105{,}056$), and destructive recurrence `-0.946891` ($m=30$, $N_W(30) = 411{,}781{,}666{,}477{,}440$).
3. **Constructive $4\times C_4$ axis-partition proof of `W3_simple8`** directly on `wAdj` (Lean `thm10`), explaining the $\le 2$-step continuous equilateral metric Dhar certificate across all `144/144` edge regimes.
4. **New $f_4$ prime-norm kill $c_{11}\ge 1\ \&\ c_{37}\ge 1$** (`13.142682 > 13.142385`, `FENV` gap $\ge +0.000296$, $d_F \ge 890{,}168{,}105$) and **$f_5$ base floor lift to `642,364,642`** trimming the shared minimal discriminant $d_F = 642{,}318{,}336$ off $d_K \in \{8, 12, 24\}$ (`515 -> 512` surviving $(d_K, N)$ pairs).
5. **Live kernel-compiled zero-Mathlib Lean 4.36.0 formalization (`22/22` theorems, `0 sorryAx`, `0 Lean.ofReduceBool`)**, closing the air-gapped static-audit boundary noted in `v3.0` Remark 3(3).

---

## 2. Frontier 5: Complete $8+1$ Real-Quadratic $\mathrm{Dic}_6$ Atlas & All-Level $\mathbb{Q}(\sqrt{33})$ Closure

### 2.1 Complete $8+1$ Atlas Across `5` $D_4$-Orbits and Bonus $C_1$ (Theorem 2.1)

Scanning all `1,081` primitive polynomials $3z^2 - Az + B$ in the arithmetic Fricke–Vogt box isolates `56` polynomials where $3$ is not inert, spanning strictly `4` fields $d_F \in \{12, 13, 24, 33\}$ and `5` $D_4$-orbits:

| Orbit | Moduli | Field $F$ ($d_F$) | Locus | $\mathrm{Ram}_{\mathrm{fin}}$ | Obstruction / Level | Congruence |
| :---: | :--- | :--- | :--- | :--- | :--- | :---: |
| $O_1$ | $A_1, A_2$ | $\mathbb{Q}(\sqrt{13})$ (`13`) | Diagonal A | $\{(2), \mathfrak{p}_3'\}$ | Riehm $C_5$ ($\gcd(4,5)=1$) | `0/32` |
| $O_2$ | $A_3, B_3$ | $\mathbb{Q}(\sqrt{6})$ (`24`) | A & B | $\varnothing$ | $3 \mid |\ker_1|$, pro-$2$ tail | `0/32` |
| $O_3$ | $A_4, B_4$ | $\mathbb{Q}(\sqrt{3})$ (`12`) | A & B | $\varnothing$ | Eichler $\to K_{4,4}$, $2$-group | `0/32` |
| **$O_4$** | **$B_1, B_2$** | **$\mathbb{Q}(\sqrt{33})$ (`33`)** | **Conjugate B** | **$\varnothing$** | **Level $(4)$ index `48`; `12/16` closed all levels** | **`8/32`** |
| $O_5$ | $C_1$ | $\mathbb{Q}(\sqrt{3})$ (`12`) | Pure-mixed | $\{\mathfrak{q}_2, \mathfrak{p}_{13}\}$ | $|\det(T_8)|/12^4 = 676$, $\gcd(91, 12) = 1$ | `0/16` |

- **Bonus Pure-Mixed Modulus $C_1$:** $3z_1^2 - 18z_1 + 26 = 0$, $3z_2^2 - 12z_2 + 8 = 0$ over $\mathbb{Q}(\sqrt{3})$. Its Zassenhaus/HNF maximal order $\mathcal{O}_{C_1}^{\max}$ is ring-closed across `64/64` products with $|\det(T_8)|/12^4 = 676 = 26^2$, conjugation denominators `[1, 1, 3, 3]`, $[\Delta_Z : \Delta_Z^1] = 8$, and $|\rho(\Delta_Z^1)| = 12$. Direct left-multiplication reductions at `(2)` (`96/96`), `(4)` (`6,144/3,072`), ramified $\mathfrak{p}_{13}$ (`2,366/1,183`), and split $\mathfrak{p}_{13}'$ (`2,184/1,092`) all retain $\ker_1 = \{12{:}16\}$, and $\gcd(91, 12) = 1$ closes $C_1$ unconditionally (`0/16`).
- **Grand Totals:** **`8/128`** (Locus A/B), **`8/144`** (full $8+1$ atlas), **`4/80`** ($D_4$-orbit representatives).

### 2.2 All-Level Metabelian Stabilization & $2$-Rank Obstruction on $\mathbb{Q}(\sqrt{33})_{A,B}$ (Theorem 2.2)

1. **Direct Mod-$(8)$ Verification on Both Twins $B_1$ & $B_2$:** Packed right-multiplication BFS across all four ideals $(4) = v_1^2 v_2^2$ (`2,304 / 1,152`), $v_1^3 v_2^2$ and $v_1^2 v_2^3$ (`18,432 / 9,216`), and $(8) = v_1^3 v_2^3$ (`147,456 / 73,728`) confirms strictly invariant $\ker_1 = \{1{:}4, 2{:}4, 3{:}4, 6{:}4\}$ on *both* twins.
2. **Uniform Pro-$2$ Metabelian Stabilization:** Both $\mathrm{Aut}(Z)$ (`96 -> 6 -> 1`) and $\rho(\Delta_Z^1)$ (`24 -> 3 -> 1`) are metabelian. In $\mathrm{SL}_2(\mathbb{Z}/2^k\mathbb{Z})$, the derived chains have orders `(48, 12, 4)`, `(384, 96, 32)`, and `(3072, 768, 256)` for $k=2,3,4$, with $K_4 \le G''$ (`8/8` mod `8`, `64/64` mod `16`). Since $K_4 \le \mathrm{SL}_2(\mathbb{Z}_2)$ is uniform pro-$2$ with Frattini subgroup $\Phi(K_4) = K_8$, Burnside's Basis Theorem forces $K_4 \le \overline{\mathrm{SL}_2(\mathbb{Z}_2)''}$, so every metabelian $2$-adic quotient factors through level $(4)$.
3. **One-Line Abelianization $2$-Rank Obstruction:** The `16` surjections split `8 + 8` into $\rho(\Delta_Z^1) \cong C_4 \times S_3$ (abelianization $C_4 \times C_2$, $2$-rank `2`: `4` with $\ker_1 = 1$, `4` with $\ker_1 = 3$) and $\rho(\Delta_Z^1) \cong D_6 \times C_2$ (abelianization $C_2^3$, $2$-rank `3`: `8` with $\ker_1 \in \{2, 6\}$). Because $(\mathrm{SL}_2(\mathbb{Z}_2)^2/\{\pm 1\})^{\mathrm{ab}} \cong C_4 \times C_2$ has only `4` elements of order dividing `2` ($2$-rank `2`), no surjection onto $C_2^3$ ($2$-rank `3`) exists (proved universally in Lean 4 `thm04` and exhaustively over `64/64` homomorphisms in Rust `R2`), blocking all `8/16`; the remaining `4/16` ($\ker_1 = 3$) are blocked by $3$-part saturation and perfection of odd-prime $\mathrm{SL}_2(\mathcal{O}_{\mathfrak{q}})$.

---

## 3. Frontier 6: Complete Anatomy of Ultra-Ramanujan $W = \Gamma_3(X_0^{21}(16))$

### 3.1 Graph Identity, Symmetry, and `88` Regular Subgroups (Theorem 3.1)

- **Identity:** $B(3)$ of $X_0^{21}(16)$ is isomorphic to $L(Q_3)$ (the cuboctahedron graph), so $W \cong L(Q_3) \times K_2$ (`V = 24, E = 48, g = 25`, girth `4`, diameter `4`, antipodal distance profile `(1, 4, 10, 8, 1)`, antipodal quotient $K_{6,6} - 3C_4$ with `24` double edges).
- **Symmetry:** $|\mathrm{Aut}(W)| = 768 = 8 \cdot |\mathrm{Aut}(Z)|$ ($|\mathrm{Aut}^+(W)| = 384$, $|Z| = 2$; vertex-, edge-, and arc-transitive).
- **Regular Subgroups:** Strictly **`88`** regular order-`24` subgroups across `6` non-abelian types (`S_4: 16`, `D_6 x C_2: 16`, `C_4 x S_3: 16`, `C_3 x D_4: 16`, `(C_6 x C_2) : C_2: 16`, `A_4 x C_2: 8`), with **`0` $\mathrm{Dic}_6$** and **`0` abelian**.

### 3.2 Spectrum, Coherent Phase Resonance Train ($m = 10, 20, 30$), and Sandpile Group $K(W)$ (Theorem 3.2)

- **Spectrum & Moments:** $\det(xI - A_W) = (x^2 - 16)(x^2 - 4)^8 x^6$, minimal annihilator $A_W(A_W^2 - 16I)(A_W^2 - 4I) = 0$, moments `(96, 768, 9216)` proved directly on `wAdj` in Lean 4 (`thm07`), ultra-Ramanujan $\lambda_{\mathrm{nt}}(W) = 2 < 3 = \lambda_{\mathrm{nt}}(Z) < 2\sqrt{3}$.
- **Coherent Tetrahedral Phase Resonance Train:** Exact `96×96` Hashimoto = Ihara–Bass traces give $\pi_W(4..16) = (24, 320, 1824, 10752, 90016, 684864, 5372880)$. Because `32` degenerate nontrivial Hashimoto eigenvalues share the tetrahedral angle $\theta = \arccos(1/\sqrt{3})$ ($T_{10}(1/\sqrt{3}) = -241/243$) and lock coherently with all `12` orthogonal eigenvalues ($\lambda = 0$, $\cos(5\pi) = -1$):
  - **`m = 10` (destructive peak):** $\delta_W(10) = -10{,}578 / 10{,}692 = -0.9893378227$ (`FENV` `[-0.9893378226711561, -0.9893378226711560]`), far wider than $Z$'s entire corridor `[-0.259, +0.598]`!
  - **`m = 20` (`[G4N; X]` constructive lock):** $N_W(20) = 6{,}976{,}105{,}056$, $\delta_W(20) = +0.9347544951$.
  - **`m = 30` (`[G4N; X]` destructive recurrence):** $N_W(30) = 411{,}781{,}666{,}477{,}440$, $\delta_W(30) = -0.9468907758$.
- **Exact Raynaud Component / Sandpile Group (`[G4N; X]`):** Pure-kernel Lean 4 unimodular `23×23` SNF certificate (`SnfW.lean`, `thm13`) proves:
  $$K(W) = \operatorname{Pic}^0(W) \cong (\mathbb{Z}/2\mathbb{Z})^4 \oplus (\mathbb{Z}/12\mathbb{Z})^2 \oplus (\mathbb{Z}/48\mathbb{Z})^5, \qquad |K(W)| = \kappa(W) = 2^{28}\cdot 3^7 = 587{,}068{,}342{,}272.$$

### 3.3 Non-Hyperellipticity and Unconditional Equilateral Metric Gonality `8` (Theorem 3.3)

- **Strict Non-Hyperellipticity:** `143` involutions in $\mathrm{Aut}(W)$ with Baker–Norine metric quotient Betti numbers `{9:15, 11:66, 13:50, 15:6, 17:6}`, so $\min \beta_1 = 9 > 0$.
- **Exhaustive Discrete Dhar (Rust `R4`, `< 2.5s`):** `0/2,600` (deg `4`), `0/17,550` (deg `5`), `0/98,280` (deg `6`), `0/475,020` (deg `7`), and strictly **`3/2,035,800`** at degree `8`.
- **Constructive $4\times C_4$ Axis-Partition Proof (`[G4N; X]`):** Each of the `3` axis-parallel edge lifts `W3_simple8` (`|Stab| = 256`) is an $8$-vertex independent set deleting to `4` vertex-disjoint $4$-cycles (Lean `thm10`), passing `24/24` discrete vertices in $\le 1$ step and `144/144` continuous equilateral metric Dhar regimes in $\le 2$ steps.
- **Optimal `24`-Egg `3`-Path Scramble $\mathcal{S}_W$:** Translating a `3`-path by regular $S_4$ makes every vertex hit `3` eggs ($3\cdot 7 = 21 < 24 \implies h \ge 8$, Lean `thm11`), while integer Edmonds–Karp across all `204/204` vertex-disjoint pairs yields uniform cut `{8:204}`, collapsing $\operatorname{sn}(W) = \operatorname{dgon}(W) = \operatorname{gon}(\Gamma_{\mathrm{eq}}(W)) = 8 \le \operatorname{gon}(\Gamma(W)) \le \operatorname{gon}(X_0^{21}(16))$.

---

## 4. Frontier 7: Fejér–Riesz Degree-$8$ Squeeze & Complete `52`-Field Subfield Sieve

### 4.1 Hardware-`FENV` Fejér–Riesz Ladder ($f_0\dots f_5$) & Three Prime-Norm Kills (Theorem 4.1)

| Kernel / Prime-Norm Configuration | $b$ | $\exp(\mathrm{LB})$ | Min $d_F$ Floor | Verdict vs. `13.142385` |
| :--- | :---: | :---: | :---: | :--- |
| Base $c_2=1$: $f_0$ ($K=0$) | `3.039865` | `12.5955757277` | `633,496,452` | Baseline peak |
| Base $c_2=1$: $f_1$ | `2.905828` | `12.6123755829` | `640,287,703` | `+6.79M` |
| Base $c_2=1$: $f_2$ | `2.842771` | `12.6158264023` | `641,690,537` | `+8.19M` |
| Base $c_2=1$: $f_3$ | `2.806700` | `12.6169091392` | `642,131,248` | `+8.63M` |
| Base $c_2=1$: $f_4$ | `2.783316` | `12.6173518962` | `642,311,541` | `+8.86M` over `b=3.05` |
| **Base $c_2=1$: $f_5^\star$ (`[G4N]`)** | **`2.783438`** | **`12.6174822787`** | **`642,364,642`** | **`+53,101` over $f_4$; trims `642,318,336`** |
| **NEW $f_3$ kill: $c_{16} \ge 2$** | `2.998000` | `13.1661611495` | `902,970,020` | **ELIMINATED (`+0.023776`)** |
| **NEW $f_3$ kill: $c_{11}\ge 1\ \&\ c_{32}\ge 1$** | `2.980000` | `13.1651393671` | `902,409,560` | **ELIMINATED (`+0.022754`)** |
| **NEW $f_4^\star$ kill (`[G4N]`): $c_{11}\ge 1\ \&\ c_{37}\ge 1$** | `2.946631` | `13.1426821155` | `890,168,105` | **ELIMINATED (`+0.000297`)** |
| Honest survivors: $c_{16}\ge 1$, $c_{13}\ge 1$, $c_{11}\ge 1$, $c_{13}\&c_{23}$, $c_{16}\&c_{17}$ | `2.885–2.970` | `12.8741–13.1384` | `754.6M–887.8M` | Survive below `13.142385` |

Universal Bochner nonnegativity $f_K(t) \ge 0$ is formally proved in Lean 4 (`thm14`), and the non-square mechanical falsifier $f_{\mathrm{non\text{-}sq}}(0) = -1.0 < 0$ (`FENV` `[-1, -1]`) is deterministically rejected across all four planes.

### 4.2 Complete `52`-Field Imprimitive Octic Real-Quadratic Subfield Sieve (Theorem 4.2)

For any imprimitive totally real octic $F \supset K$ inside $d_F \in [642{,}364{,}642;\; 890{,}007{,}374]$, $d_K \le 890{,}007{,}374^{1/4} < 172.8$ spans strictly `52` fundamental real-quadratic discriminants (constructively enumerated in Lean 4 `thm19`), partitioning as **`52 = 18 (2-inert) + 25 (Ore wild-2 / window) + 1 (d_K = 44 forced c_11) + 8 survivors`**:

| $d_K$ | $2$-Splitting | $2$-Adic Type | Valid $N$ ($f_4$) | Valid $N$ ($f_5^\star$) | $f_5^\star$ $N$ Range | Representative / Sole $d_F$ |
| :---: | :--- | :--- | :---: | :---: | :--- | :--- |
| `17` | split-2 | `[(1,4),(4,1)]` | `14` | `14` | `9,104..10,576` | `760,375,184..883,318,096` ($c_{16}\ge 1$) |
| **`33`** | split-2 | `[(1,4),(4,1)]` | **`1` (sole)** | **`1` (sole)** | `N = 656` | **`777,964,176`** ($N=704$ killed by $c_{11}\&c_{16}$) |
| `8` | ram-2 | `[(8,1)]` | `407` | **`406`** | `157,072..217,232` | `643,366,912..889,782,272` (`642.32M` trimmed) |
| `12` | ram-2 | `[(8,1)]` | `83` | **`82`** | `31,424..42,832` | `651,608,064..888,164,352` (`642.32M` trimmed) |
| `24` | ram-2 | `[(8,1)]` | `6` | **`5`** | `2,000..2,672` | `663,552,000..886,505,472` (`642.32M` trimmed) |
| `28` | ram-2 | `[(8,1)]` | `2` | `2` | `{1,216, 1,328}` | `{747,421,696, 816,263,168}` |
| `40` | ram-2 | `[(8,1)]` | `1` (sole) | `1` (sole) | `N = 256` | `655,360,000` |
| `60` | ram-2 | `[(8,1)]` | `1` (sole) | `1` (sole) | `N = 64` | `829,440,000` |
| **Total** | `2` split, `6` ram | — | **`515`** | **`512`** | — | `44/52` eliminated (`18 + 25 + 1`) |

---

## 5. Verification, Precision Remarks, & Scope Boundaries

- **Cross-Language `SplitMix64` Seam Parity (`SEED = 0xf0271e2620260011`):** `RCT-10` (`200` keyed random `12×12` `4`-regular bipartite graphs: `0` simple, `tr4_sum = 86,874`) and `RCT-11` (`1,000` keyed degree-`7` divisors on $W$: `0/1,000` rank-$\ge 1$ hits, `burnt_sum = 23,994`, `200/200` non-square rejections) match bit-for-bit across Python, Rust, `g++`, and `clang++` at `xor = 0x000004f08846351e` and `fnv = 0x14c3b1428523005a`.
- **Norm-$1$ Quotient Index $I$ Precision (Remark 5.1):** The rigid degree-$8$ free core `[642,364,642; 890,007,374]` with $|\zeta_F(-1)| = 1,536$ and $\mathrm{Ram}_{\mathrm{fin}} = \varnothing$ assumes $I = 1$ (no non-square-norm Atkin–Lehner involutions entering the tree stabilizer); $I \ge 2$ scales the Eichler–Tamagawa mass proportionally.
- **Open Scope Boundaries (Remark 5.2):** (1) Global existence inside the squeezed degree-$8$ core (`[642,364,642; 890,007,374]`, strictly primitive octics and the `512` surviving $(d_K, N)$ imprimitive pairs over `8/52` subfields); (2) cubic/quartic $3$-adic $\mathrm{Dic}_6$ Shimura loci and non-equilateral / algebraic curve gonalities $\operatorname{gon}(X_0^{21}(16)) \ge 8$.
