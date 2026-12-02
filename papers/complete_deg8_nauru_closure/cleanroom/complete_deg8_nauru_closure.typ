// Complete Post-Hoc Synthesis Monograph — Morpheus Program Papers #01-#13 + Complete 50/50 Closure (PC-VIII / v19.0)
// Classical AMS Mathematical Monograph Styling in Typst + BibTeX | Zero Python in Build | 150 DPI Visual QA
#set document(
  title: "Complete Unconditional Zero-GRH Resolution of the Morpheus Degree-8 Nauru Free-Core Program (Papers #01-#13 and Final 50/50 Closure)",
  author: "Ergentics"
)

#set page(
  paper: "us-letter",
  margin: (x: 0.85in, top: 0.78in, bottom: 1.05in),
  header: context {
    let p = counter(page).get().first()
    if p > 1 [
      #set text(size: 7.8pt, fill: rgb("#334155"))
      #if calc.even(p) [
        #grid(columns: (auto, 1fr), align: (left, center),
          [#p], [ERGENTICS])
      ] else [
        #grid(columns: (1fr, auto), align: (center, right),
          [COMPLETE ZERO-GRH CLOSURE & MORPHEUS PAPERS \#01–\#13 POST-HOC SYNTHESIS], [#p])
      ]
    ]
  },
  footer: context {
    let p = counter(page).get().first()
    if p == 1 [
      #v(-0.45em)
      #line(length: 2.1in, stroke: 0.45pt + rgb("#334155"))
      #v(0.10em)
      #set text(size: 7.35pt, fill: rgb("#1e293b"))
      #set par(leading: 0.44em, first-line-indent: 0em)
      _Date:_ November 2026. _2020 Mathematics Subject Classification._ Primary 11R42, 11R29, 11Y40; Secondary 11S15, 11R32, 11H06, 68V15. \
      _Key words and phrases._ totally real octic fields, Nauru graph, Poitou–Odlyzko explicit formula, Fejér-modulated Bochner kernel, $E_6$/$E_7$ Hunter–Minkowski geometry of numbers, Hermite–Sylvester–Bareiss, Zassenhaus Round-2, Lean 4 formal verification, post-hoc portfolio synthesis.
      #v(0.25em)
      #align(center)[1]
    ]
  }
)

#set text(font: "New Computer Modern", size: 9.6pt, fill: rgb("#0f172a"))
#set par(justify: true, leading: 0.56em, first-line-indent: 1.2em)
#show table: set par(justify: false, first-line-indent: 0em)
#show figure.caption: set text(size: 8.6pt)
#show figure.caption: set par(justify: true, first-line-indent: 0em)

#show heading.where(level: 1): it => {
  v(0.85em)
  align(center)[
    #set par(first-line-indent: 0em)
    #text(size: 10.2pt, weight: "regular", tracking: 0.03em, fill: rgb("#0f172a"))[#upper(it)]
  ]
  v(0.32em)
}

#show heading.where(level: 2): it => {
  v(0.55em)
  set par(first-line-indent: 0em)
  text(size: 9.6pt, weight: "bold", fill: rgb("#0f172a"))[#it]
  v(0.18em)
}

#let thm(kind, num, title, body) = {
  v(0.45em)
  block(breakable: true)[
    #set par(first-line-indent: 0em)
    *#kind #num* (#title)*.* _#body _
  ]
  v(0.32em)
}

#let proof(body) = {
  block(breakable: true)[
    #set par(first-line-indent: 0em)
    _Proof._ #body #h(1fr) $square$
  ]
  v(0.38em)
}

#let explainer(num, title, body) = {
  v(0.40em)
  rect(
    width: 100%,
    fill: rgb("#f8fafc"),
    stroke: (left: 2.2pt + rgb("#334155"), rest: 0.45pt + rgb("#cbd5e1")),
    radius: (right: 3pt),
    inset: 7.5pt
  )[
    #set par(first-line-indent: 0em, leading: 0.52em)
    #set text(size: 9.1pt)
    *Human-Readable Explainer #num* (#title)*.* #body
  ]
  v(0.36em)
}

#let negcall(title, body) = {
  v(0.40em)
  rect(
    width: 100%,
    fill: rgb("#fef2f2"),
    stroke: (left: 2.2pt + rgb("#b91c1c"), rest: 0.45pt + rgb("#fecaca")),
    radius: (right: 3pt),
    inset: 7.5pt
  )[
    #set par(first-line-indent: 0em, leading: 0.52em)
    #set text(size: 9.1pt, fill: rgb("#450a0a"))
    *#title.* #body
  ]
  v(0.36em)
}

#let remarkbox(num, title, body) = {
  v(0.38em)
  block(breakable: true)[
    #set par(first-line-indent: 0em)
    #emph[Remark #num] (#title)#emph[.] #body
  ]
  v(0.35em)
}

// =============================================================================
// AMS-STYLE TITLE BLOCK & ABSTRACT
// =============================================================================
#v(0.35em)
#align(center)[
  #set par(first-line-indent: 0em, leading: 0.55em)
  #text(size: 12.2pt, weight: "bold")[
    COMPLETE UNCONDITIONAL ZERO-GRH RESOLUTION OF THE MORPHEUS DEGREE-8 NAURU FREE-CORE PROGRAM: A POST-HOC SYNTHESIS OF PAPERS \#01–\#13 AND FINAL 50/50 TRANSITIVE-GROUP CLOSURE VIA $E_6$/$E_7$ HUNTER–MINKOWSKI GEOMETRY OF NUMBERS
  ]
  #v(0.75em)
  #text(size: 9.6pt, tracking: 0.08em)[ERGENTICS]
]
#v(0.70em)

#pad(x: 0.42in)[
  #set text(size: 8.65pt)
  #set par(leading: 0.50em, first-line-indent: 1.0em)
  #h(-1.0em)#smallcaps[Abstract.] We present a self-contained, post-hoc mathematical synthesis of the entire thirteen-paper Morpheus arithmetic program (Papers \#01–\#13, spanning _Prime Cadences_ `hexagon:2611.01373v1` through PC-VII) and complete its final unconditional Zero-GRH frontier by eliminating all three remaining primitive degree-8 transitive Galois groups—`8T48` $= op("AGL")_3(2)$, `8T49` $= A_8$, and `8T50` $= S_8$—thereby achieving *complete `50/50` (`100.0%`) unconditional closure* of all transitive subgroups of $S_8$ for totally real degree-8 Nauru free-core number fields ($|zeta_F (-1)| = 1536$, $op("Ram")_(op("fin")) = emptyset$, $I = 1$, $c_2 = 1$, $c_3 = c_4 = c_5 = c_7 = c_8 = c_9 = 0$) without assuming the Generalized Riemann Hypothesis (GRH).

  First, we distill in unified form the full pre-closure arc across Papers \#01–\#13: the spectral and homological genesis on the 24-vertex Tonnetz/Nauru graph and exact resolution of its three original open problems; the triadic 3-adic $op("Dic")_6$ rigidity, complete `52/52` real-quadratic subfield closure, and unfiltered quartic Hunter–Minkowski elimination of all `43/43` imprimitive groups and `4/7` primitive subgroups (`47/50 = 94.0%`); and Paper \#13's exact `85`-square local 2-/3-adic census (auditing Pass \#10 mirror cancellation `NEG-M41`), four-stage $op("AGL")_3(2)$ resolvent waterfall (`72/85 -> 13` survivors behind the `NEG-M44` analytic dual barrier), and Fejér-modulated optimal tail-guard calculus $beta^*(Q) = 1 / (ln Q)$ (`NEG-M42`), which collapsed the global Zero-GRH corridor by `97.2216%` to $d_F in [883130516, 890007374]$ (width `6,876,858`).

  Second, crossing the `NEG-M44` analytic wall via targeted *degree-7 $E_6$ Hunter–Minkowski geometry-of-numbers enumeration* over the septic resolvent discriminants $d(F_7) = m^2$ ($m in cal(M)_13$), we prove exact proper-divisor rigidity ($1567^2 = 2455489 < 20134393$), sharp integer $E_6$ ceilings $T_2 <= (36, 37, 36, 37)$, and zero modular aliasing ($< 0.1 dot (2^(61)-1)$). Across `84,580,138` ($FF_2$-inert Lane A) and `561,633,207` (unfiltered Lane B) strictly outward-rounded candidate septics, Pohst's minimal septic (`20,134,393`) is recovered and all strictly `6` hits are algebraically refuted (including the sole $FF_2$-inert Dedekind-maximal $A_7$ hit), closing `8T48` $= op("AGL")_3(2)$ unconditionally (`85/85`, lifting total closure to `48/50 = 96.0%`).

  Third, executing direct *degree-8 $E_7$ Hunter–Minkowski enumeration* over $[883130516, 890007374]$ with exact Hermite constant $gamma_7 = 64^(1/7)$, we prove sharp ceilings $T_2 <= (24, 25, 26, 25, 26)$, Schur bounds $< 2^(54) << 2^(61)-31$, and universal index-divisor-free Nauru norm-valuation laws modulo $16, 27, 25, 49$. Cross-verification between #box[C++20] hardware-FENV and zero-crate Pure Rust uncovered a new preserved negative finding (*`NEG-M45`*: even-signature $(4, 2)$ complex-root octics carrying $op("disc") > 0$ that satisfy every $p$-adic Nauru law), resolved completely via exact 128-bit fraction-free *Hermite–Sylvester–Bareiss* positive-definiteness (`82` Lane A and `13` $A_8$ ghosts blocked). Across `32,589,797` octics—with 100% bit-exact three-lane `SplitMix64` parity (`86` Lane A `0x02d61d37c34311b4`, `70` unfiltered $A_8$ `0x7b1ebc83a3a06760`, `12,650` unfiltered corridor `0xcb4c16cc30ba8460`) and three totally real controls (`Pohst 282M`, $QQ(zeta_17)^+$, $QQ(zeta_32)^+$)—every hit is eliminated (`70/70` $A_8$ before Round-2; `86/86` Lane A including all `9/9` Zassenhaus Round-2 candidates with $d_F >= 56.5$B $>> 890$M), proving a stronger pure-arithmetic theorem: even *without* invoking $|zeta_F (-1)| = 1536$, zero totally real primitive $A_8$ or $S_8$ fields satisfying the local Nauru constraints exist anywhere in $[883130516, 890007374]$. Every theorem is audited across four zero-shared-cache compute planes—dual-compiler #box[C++20] (`clang++`/`g++`), zero-crate `0 unsafe` Rust, live `Lean 4.36.0` (`20/20` certificates, `0 sorry`, `0 axiom`, `0 native_decide`), and zero-`Foundation` `Swift++ v19.0` (`532` cards, seal `0xD658C00583F0168D`)—and synthesized alongside all `87` preserved negative findings (`NEG-M1–M45`, `NEG-E1–E12`, `NEG-W1–W30`).
]
#v(0.55em)

// =============================================================================
// SECTION 1
// =============================================================================
= 1. Introduction, Reader's Compass, and Grand Post-Hoc Synthesis

Every sustained mathematical investigation passes through two distinct epochs: an _analytic exploration epoch_, in which global inequalities, local $p$-adic invariants, and harmonic test functions narrow an infinite universe of algebraic objects into a razor-thin finite corridor; and a _structural closure epoch_, in which geometry of numbers, exact integral linear algebra, and machine-checked formal proofs inspect every surviving lattice point and seal the problem completely. In the Morpheus program, the first thirteen papers—beginning with Paper \#01 (_Prime Cadences_, published on Hexagon Math as `hexagon:2611.01373v1` @ergentics2026pc1) and culminating in Paper \#13 (PC-VII @ergentics2026pc7)—executed the analytic and group-theoretic campaign to its exact dual barrier (`NEG-M44`), unconditionally ruling out `47/50` (`94.0%`) of all transitive degree-8 Galois groups in the classification of Butler and McKay @butler1983transitive and collapsing the global Zero-GRH discriminant window by `97.2216%` from `642.49M` down to
$ d_F in [D_(min), D_(max)] = [883130516, 890007374], quad d_(max) = (1536 dot (2 pi^2)^8 dot 3 / 4)^(2/3) approx 890007374.15, $
with open width strictly `6,876,858`, confining any hypothetical totally real degree-8 Nauru free-core field $F$—defined by $|zeta_F (-1)| = 1536$, $op("Ram")_(op("fin")) = emptyset$, $I = 1$, and the small-norm conditions
$ c_2(F) = 1, quad c_3(F) = c_4(F) = c_5(F) = c_7(F) = c_8(F) = c_9(F) = 0 $
—to strictly three primitive transitive groups: $op("Gal")(tilde(F) slash QQ) in {op("8T48") = op("AGL")_3(2), op("8T49") = A_8, op("8T50") = S_8}$.

This monograph fulfills two complementary objectives. First, it serves as a *complete post-hoc synthesis of Papers \#01–\#13*, gathering the scattered theorems, local obstructions, analytic compression mechanisms, and preserved negative controls (`NEG-M1–M44`, `NEG-E1–E12`, `NEG-W1–W30`) of the thirteen-paper portfolio into a single, uniform, provenance-tagged mathematical narrative (`[E]`, `[lit.]`, `[X]`). Second, it executes Section 7.2 of Paper \#13 @ergentics2026pc7 in full—closing `8T48` $= op("AGL")_3(2)$ (`85/85`) via targeted degree-7 $E_6$ Hunter–Minkowski enumeration and closing both `8T49` $= A_8$ (`85/85`) and `8T50` $= S_8$ (`0` survivors) via direct degree-8 $E_7$ Hunter–Minkowski enumeration, exact 128-bit Hermite–Sylvester–Bareiss totally real certification (resolving our 87th preserved negative finding, `NEG-M45`), and exact Zassenhaus Round-2 2-maximal orders—completing *all `50/50` (`100.0%`) degree-8 transitive Galois groups unconditionally without GRH*.

#explainer("1.1", "A Fourteen-Paper Voyage from Music Geometry to Complete Arithmetic Closure")[
  In _Cosmos_, Carl Sagan observed that science maps what nature forbids with the same precision as what nature allows @sagan1980cosmos. The Morpheus program began in a deceptively gentle setting: the 24-vertex neo-Riemannian Tonnetz graph $X$ of major and minor musical triads (isomorphic as an abstract cubic graph to the 24-vertex Nauru graph @ergentics2026pc1). Could this extraordinarily symmetric, Ramanujan musical graph arise as the $2$-adic Berkovich skeleton of an unramified Shimura curve over a totally real number field $F$?

  In degrees $n <= 7$, Papers \#01–\#12 closed the door piece by piece. In degree $n = 8$, however, the Dedekind zeta residue $|zeta_F (-1)| = 1536$ and the Nauru low-norm silence ($c_2 = 1$, $c_3 = c_4 = c_5 = c_7 = c_8 = c_9 = 0$) pinned any candidate field between two opposing cosmic forces: an upper _Euler ceiling_ ($d_F <= 890.01$M) and a lower _Poitou–Odlyzko explicit-formula floor_. Across Papers \#08–\#13, harmonic analysis tightened that vise by `97.22%`, crushing `47` of the `50` possible symmetry groups of an eight-root polynomial—until it struck a genuine mathematical wall (`NEG-M44`), where synthetic prime distributions mimic real number fields inside the remaining `6.88M` gap.

  To break through that wall without assuming the unproven Generalized Riemann Hypothesis, we step _out_ of harmonic analysis and _into_ the geometry of crystal lattices (Hunter–Minkowski). Every putative field in the remaining gap must contain an algebraic integer of remarkably small geometric length inside the 6-dimensional $E_6$ lattice (for the septic resolvents of `AGL_3(2)`) or the 7-dimensional $E_7$ lattice (for $A_8$ and $S_8$ directly). Exhausting all `594.2` million candidate polynomials across those two finite boxes with strictly outward-rounded intervals, exact Hermite–Bareiss matrices, Zassenhaus maximal orders, and live Lean 4 proofs leaves *strictly zero survivors*. The entire 50-group degree-8 Nauru free-core chart is now unconditionally closed.
]

#[
#set text(size: 7.45pt)
#figure(
  table(
    columns: (0.85fr, 1.30fr, 1.55fr, 0.92fr, 0.88fr),
    inset: 3.3pt,
    stroke: (x: none, y: 0.45pt + rgb("#94a3b8")),
    fill: (_, y) => if y == 0 { rgb("#f1f5f9") } else { none },
    table.header([*Milestone / Paper*], [*Primary Frontier*], [*Unconditional Zero-GRH Result*], [*Deg-8 Closure*], [*Logged Negatives*]),
    [\#01 (`2611.01373v1`)], [Ihara zeta, Tonnetz $X$, Shimura genesis @ergentics2026pc1], [Ramanujan $|lambda|<=sqrt(5)$; Riemann window; Open Probs. (1)–(3) posed & resolved], [Deg $n<=4$ closed], [`NEG-M1–M7`],
    [\#02–\#07 (Horizons)], [Six Horizon working papers & three Synthesis studies], [Physical/dynamical regime cliffs, formal audit harness, ADPIE discipline], [Methodological spine], [`NEG-W1–W30`],
    [\#08 (`PC-II`, v0.7.1)], [Triadic wreath & $D=6$ mirror @ergentics2026pc2], [`5` rational moduli; dual-prime arithmetic bridge], [Foundation], [`NEG-M8–M24`],
    [\#09 (`PC-III`, v0.8.0)], [3-adic $op("Dic")_6$ & Lamé Shimura atlas @ergentics2026pc3], [Exact level $3 frak(P)_5$ & $(3)$ Nauru congruence; `8` quadratic loci], [Deg 2–4], [`NEG-M25–M27`],
    [\#10 (`PC-IV`, v0.9.0)], [Four open arithmetic frontiers @ergentics2026pc4], [Cubic, Shimura, $X_0^(21)(16)$, and degree-8 base setup], [Base $642.5$M], [`NEG-M28–M30`],
    [\#11 (`PC-V`, v1.0.0)], [Real-quad atlas & $f_4$–$f_5$ squeeze @ergentics2026pc5], [`9` quad. loci; $515 -> 512$ subfield norms; initial squeeze], [Deg-8 corridor], [`NEG-M31–M33`],
    [\#12 (`PC-VI`, v1.2.0)], [All-degree $op("Dic")_6$ & imprimitive closure @ergentics2026pc6], [`14` global moduli; `52/52` real-quads; `43/43` impr. + `4` prim. (Rem. 5–7)], [`47/50` (`94.0%`), `6.89M`], [`NEG-M34–M39`],
    [\#13 (`PC-VII`, v1.3.0)], [Even-primitive octics & Fejér compression @ergentics2026pc7], [`85`-sq. 2-/3-adic atlas; `AGL3` `72/85`; `A8` `36/85`; $beta^*=1/(ln Q)$; `883.13M`], [`47/50` (`94.0%`), `6.877M`], [`NEG-M40–M44`, `E12`],
    [*\#14A (H18 / WP 094)*], [*Deg-7 $E_6$ Hunter–Minkowski (`AGL3`)*], [`561.6M` septics; `6/6` hits refuted; `8T48 = AGL3(2)` `85/85`], [*`48/50` (`96.0%`)*], [Breaks `NEG-M44`],
    [*\#14B (H19 / WP 095)*], [*Deg-8 $E_7$ Hunter + Bareiss + Round-2*], [`32.6M` octics; `70/70` $A_8$ & `86/86` Lane A (`9/9` R2); `A8` & `S8` closed], [*`50/50` (`100.0%`), `0` surv.*], [*`NEG-M45` (`87` total)*]
  ),
  caption: [Complete post-hoc synthesis table across the Morpheus program (Papers \#01–\#13 plus complete Horizons 18–19 geometry-of-numbers closure), tracking unconditional Zero-GRH transitive-group elimination from initial spectral genesis to `50/50 = 100.0%`.]
)
]

// =============================================================================
// SECTION 2
// =============================================================================
= 2. Spectral Genesis and Resolution of the Prime Cadences Open Problems (Papers \#01–\#07)

The arithmetic problem solved in this paper originates directly in the spectral geometry of the 24-vertex bipartite 3-regular neo-Riemannian Tonnetz graph $X$ (the Nauru graph) studied in Paper \#01 @ergentics2026pc1. Block-diagonalizing the adjacency operator $A_X$ over $ZZ_12$ via $f_j = 1 + omega^(4j) + omega^(9j)$ ($omega = e^(2 pi i / 12)$) yields exact nonnegative eigenvalue magnitudes
$ op("Spec")_(>= 0)(X) = {3, sqrt(5)^((2)), sqrt(2+sqrt(3))^((2)), sqrt(3)^((2)), 1^((3)), sqrt(2-sqrt(3))^((2))}, $
so $X$ is a Ramanujan graph ($sqrt(5) approx 2.2361 < 2 sqrt(2) approx 2.8284$), its twisted Ihara zeta functions obey the graph Riemann hypothesis on the exact continuous window $phi in [4 arccos(3/4), 2 pi - 4 arccos(3/4)] approx [2.89094, 3.39224]$, and prime voice-leading cadences obey a central limit law $cal(N)(0, m/24)$ whose 4th- and 6th-order Edgeworth tail calibrations require strictly bounded Rung-1 divergences (Total Variation $1.09 times 10^(-2) -> 9.95 times 10^(-4) -> 1.44 times 10^(-4)$ and Jensen–Shannon divergence, avoiding $+infinity$ Kullback–Leibler blow-up on clipped tails).

All three open problems posed in Paper \#01 §8 were subsequently resolved and cross-verified `[E][X]`:
1. _Generalized Tune Theorem (Open Problem 3):_ Across all equal temperaments $N >= 5$, non-empty step sets $S subset.eq {1, dots, floor(N/2)}$, and 3-note chord classes $cal(C)$, pure transposition ($T$) classes satisfy the Tune Theorem unconditionally, whereas transposition–inversion ($T slash I$) classes fail _if and only if_ $8 | N$ ($N = 8k$), $cal(C) = T slash I({0, k, 4k})$, and $2k = N/4 in S$ (verified exhaustively across all `13,382` valid systems for $N <= 18$: `17` predicted, `17` actual).
2. _Higher-Degree Hilbert–Brandt Exclusion (Open Problem 2):_ Constructing all six remaining $12 times 12$ torsion-free quaternion Brandt matrices $B(v)$ over $F_(469)$, $F_(316)$, and the quartic $F_(2777)$ closed Proposition 7.17(b) completely through degree 4 with $h_F^+ = 1$: every Brandt graph is Ramanujan ($|lambda| <= 2.7508 < 2 sqrt(2)$), yet none is isospectral to $X$ (minimum spectral distance $>= 0.437$).
3. _2-Adic Torsion Obstructions & Repaired Lemma 7.14 (Open Problem 1):_ Independent audit revealed that the wild involution $sigma(z) = 3/z$ on the annulus $A_e = {1/2 < |x|_2 < 1}$ fixes both points $plus.minus sqrt(3) in A_e$, exposing a covering-space gap in the original Lemma 7.14. Repairing it via $u(1+x)-4 = x(x-2)/(1+x)$ and Baker–Payne–Rabinoff @baker2015nonarchimedean established exact edge-length conservation $sum_i |Gamma_(e_i)| = e_v$, forcing Eichler mass floor $M(cal(O)) >= 36$ (and $>= 36 + 24/k_(max)$) for ramified $e_v = 2, f_v = 1$, while an explicit non-arithmetic group $Gamma_5 subset op("PGL")_2(QQ_4)$ with edge inversions proved the inversion-free hypothesis sharp.

Crucially, asking whether $X$ can arise as the minimal Berkovich skeleton of an unramified 2-adic Shimura curve ($op("Ram")_(op("fin")) = emptyset$, level $I = 1$) over a totally real field $F$ of degree $n$ forces the Eichler–Shimizu mass formula $|zeta_F (-1)| = 2^(n-1) dot 12$ (giving $|zeta_F (-1)| = 1536$ at $n = 8$) together with the Nauru small-norm silence $c_2(F) = 1$ and $c_3 = c_4 = c_5 = c_7 = c_8 = c_9 = 0$—launching the arithmetic campaign of Papers \#08–\#13.

// =============================================================================
// SECTION 3
// =============================================================================
= 3. Triadic 3-Adic Rigidity, Imprimitive Closure (`43/43`), and Solvable/Projective Primitives (`47/50`, Papers \#08–\#12)

Across Papers \#08–\#12 (`PC-II` through `PC-VI` @ergentics2026pc2 @ergentics2026pc3 @ergentics2026pc4 @ergentics2026pc5 @ergentics2026pc6) and the Remark 5–7 extensions, the program systematically ruled out lower-degree companions, imprimitive towers, and solvable/projective primitive groups in degree 8:

- _Triadic Wreath & All-Degree $op("Dic")_6$ Rigidity (Papers \#08–\#12):_ Studying the dual-prime $D = 6$ mirror, the 3-adic dicyclic companion $op("Dic")_6$, exact level $3 frak(P)_5$ and level $(3)$ congruence on Nauru, and the ultra-Ramanujan Shimura curve $X_0^(21)(16)$ closed all `9` real-quadratic loci and all `14` global all-degree $op("Dic")_6$ moduli unconditionally (`NEG-M8–M39`).
- _Complete Imprimitive Closure (`43/43` Groups Closed Without GRH):_ Every imprimitive transitive subgroup of $S_8$ (`8T1–8T43` in Butler–McKay @butler1983transitive) stabilizes either a 4-block system (forcing a real-quadratic subfield $K_2 subset F$) or a 2-block system (forcing a totally real quartic subfield $K_4 subset F$). By exhaustive subfield-discriminant bounds ($d_(K_2)^4 | d_F => d_(K_2) <= 172$, reduced to `52` admissible real-quadratic fields, with the final `10/10` Pure-$S_4$ channel closed in Remark 5 Lane 3) coupled with unfiltered quartic Hunter–Minkowski enumeration ($d_(K_4)^2 | d_F => d_(K_4) <= 29832$), *all `43/43` imprimitive transitive groups were unconditionally eliminated* without GRH @ergentics2026pc6.
- _Solvable and Projective Primitive Reduction (`4/7` Primitive Groups Closed):_ Among the seven primitive transitive subgroups of $S_8$, four were unconditionally eliminated by Remark 7: the two affine-linear solvable groups `8T25` $= op("AGL")_1(8)$ and `8T36` $= op("A")Gamma op("L")_1(8)$ (via prime-splitting rigidity and small-discriminant resolvents) and the two projective groups `8T37` $= op("PSL")_2(7)$ and `8T43` $= op("PGL")_2(7)$ (whose faithful degree-7 representations force totally real septic resolvents strictly below the unconditional Poitou–Odlyzko floor).

By the end of Remark 7, *`47/50` (`94.0%`)* of all degree-8 transitive groups were closed unconditionally without GRH, confining every remaining possibility to `{8T48 = AGL_3(2), 8T49 = A_8, 8T50 = S_8}` inside $[883114509, 890007374]$.

// =============================================================================
// SECTION 4
// =============================================================================
= 4. Even-Primitive Local Obstructions and Optimal Zero-Tail Bochner Compression (Paper \#13 / PC-VII)

Paper \#13 (`PC-VII` @ergentics2026pc7) pushed purely local $p$-adic algebra and global analytic explicit-formula sieves to their absolute theoretical limit on the three surviving primitive groups. Because every field with $op("Gal")(tilde(F) slash QQ) subset.eq A_8$ (`AGL_3(2)` and `A_8`) has a global square discriminant $d_F = m^2$, the Remark 7 interval collapses onto `115` consecutive integers $m in [29718, 29832]$. Under the Nauru conditions $c_3 = c_9 = 0$, every prime above 3 has inertia degree $f_i >= 3$, ruling out wild ramification at every odd prime $p in {3, 5, 7}$ and restricting tame 3-ramification to $v_3(m) in {0, 2}$ (Ore @ore1928newtonsche), leaving *strictly `85` Ore-valid squares* stratified by $v_2(m) : {0:42, 1:22, 2:10, 3:6, 4:2, 5:2, 7:1}$ and $v_3(m) : {0:76, 2:9}$.

#thm("Theorem", "4.1", "Summary of Paper #13 (PC-VII) Local & Analytic Frontier [E][X]")[
  Over the `85` Ore-valid squares $d_F = m^2$ ($m in [29718, 29832]$) and the global degree-8 corridor @ergentics2026pc7:
  1. _Exact 2-Adic Laws & Pass \#10 Mirror Audit (`NEG-M41`):_ All `22/22` squares with $2 || m$ ($v_2(m) = 1$) fail $d(F times.o QQ_2) in (QQ_2^times)^2$ on both $op("AGL")_3(2)$ and $A_8$ @serre1979local @jones2006database. At $v_2(m) = 2$ ($4 || m$), universal $ZZ^4$ proof in Lean 4 establishes $d(E_4)/16 equiv 5 (mod 8)$ for every Eisenstein quartic, yet the unramified companion $K_4^(op("unr")) = QQ_2[x] slash (x^4+x+1)$ carries $d(K_4^(op("unr"))) = 229 equiv 5 (mod 8)$, cancelling identically via $5 dot 5 equiv 1 (mod 8)$ on $A_8$ (`NEG-M41`), while inertia $I_2(E_4) tilde.equiv A_4$ fixes 5 roots and kills all `10/10` squares on $op("AGL")_3(2)$ (where every order-3 element fixes strictly 2 vertices). At $v_2(m) = 5$, universal $ZZ^4$ proof kills $[(1,4),(4,1)]$ modulo 8,192.
  2. _Four-Stage $op("AGL")_3(2)$ Resolvent Waterfall (`72/85` Killed) & `NEG-M44`:_ Exact Artin-conductor evaluation across all 11 conjugacy classes and 225 Sylow-2 subgroups proves $d(F_7) | d_F$, $d(F_7^*) | d_F$, and (for odd $m$) $d(F_(14)) | d_F^2$. Four non-circular stages—$p=2$ (`-43` even squares), $p=3$ (`-4` odd $9 || m$ squares, auditing all `4 x 168 = 672` tame-3 quarters `NEG-M40`), non-circular $op("AffPlane")_(14)$ + Euler ceiling (`-21`, respecting `NEG-M43` on class `C08`), and unbranched $F_7 + F$-Euler zero-tail complementarity (`-4`: `29801, 29803, 29807, 29819`)—eliminate `72/85` (`84.71%`), leaving strictly `13` odd squarefree integers coprime to `30,030`:
     $ cal(M)_13 = {29719, 29723, 29737, 29741, 29747, 29749, 29753, 29759, 29761, 29773, 29779, 29789, 29797}. $
     Conversely, alternating $op("Frob")_p in {op("C08"), op("C09")}$ for $p >= 59$ satisfies both the Euler budget at $29797^2$ and every unconditional $F_8 slash F_7 slash F_(14)$ Poitou bound below $29719^2$, establishing the genuine analytic dual barrier *`NEG-M44`*.
  3. _Fejér-Modulated Bochner Compression & Optimal Tail-Guard Calculus (`NEG-M42`):_ Combining Fejér-modulated interferometric atoms $Phi_N (omega u) H_0(u)$ @fejer1916trigonometrische, Odlyzko's half-cosine kernel $H_(op("odl"))$ @odlyzko1976lower @odlyzko1977lower2 @odlyzko1990bounds, Poitou's explicit formula @poitou1977petits, and the hyperbolic-secant tail guard $op("sech")(beta u)$ yields a unique closed-form pole-cost minimum at
     $ beta^*(Q_(max)) = 1 / (ln Q_(max)), $
     whereas any super-unit exponent $beta > 1$ (Ghost `G13`, `NEG-M42`) decays as $q^(1-beta) -> 0$ and silently leaks past finite cutoffs. At $Q_(max) = 400000$, $beta = 0.11$ cuts tail-guard pole cost by `10.28x`, lifting the global Zero-GRH floor to *$d_F >= 883130516$* (open width `6,876,858`, a `97.2216%` collapse from `642.49M`), $A_8$ floor to `883,133,187`, $op("AGL")_3(2)$ floor to `883,136,904`, closing `36/85` $A_8$ squares (incl. `m = 29,735`, strictly `49` surviving squares with $13 subset 49 subset 85$), and certifying `16` pairs and `53` pure-Poitou triples ($lambda = 0$).
]

#[
#set text(size: 7.55pt)
#figure(
  table(
    columns: (1.50fr, 0.90fr, 0.90fr, 0.95fr, 1.35fr),
    inset: 3.3pt,
    stroke: (x: none, y: 0.45pt + rgb("#94a3b8")),
    fill: (_, y) => if y == 0 { rgb("#f1f5f9") } else { none },
    table.header([*Analytic Frontier Target*], [*Remark 7*], [*WP 092*], [*PC-VII (FENV)*], [*Role Entering Geometry of Numbers*]),
    [Global Zero-GRH floor ($S_8$ incl.)], [`883,114,509`], [`883,124,194`], [*`883,130,516`*], [Exact $D_(min)$ for Degree-8 $E_7$ Schur floor],
    [Global open width ($d_(max) - op("floor")$)], [`6,892,865`], [`6,883,180`], [*`6,876,858`*], [`97.2216%` collapse from `642.49M`],
    [$A_8$ even-primitive floor], [`883,114,509`], [—], [*`883,133,187`*], [`36/85` closed; `49` squares open analytically],
    [$op("AGL")_3(2)$ $F_8$ floor / survivors], [`0/85` killed], [—], [*`72/85` (`13` surv.)*], [Exact target set $cal(M)_13$ for Deg-7 $E_6$],
    [Tail-guard efficiency ($Q_(max), beta$)], [`150k, 0.32`], [`150k, 0.18`], [*`400k, 0.11`*], [`10.28x` cheaper; zero neg. tail to $infinity$]
  ),
  caption: [Analytic frontier entering the geometry-of-numbers phase: Paper \#13 (PC-VII) establishes the exact global corridor $[883130516, 890007374]$ and pins `8T48 = AGL_3(2)` onto strictly `13` odd squarefree discriminants $cal(M)_13$.]
)
]

// =============================================================================
// SECTION 5
// =============================================================================
= 5. Crossing the Analytic Barrier: Unconditional Closure of `8T48` $= op("AGL")_3(2)$ (`85/85` $->$ `48/50`, Degree-7 $E_6$ Hunter–Minkowski)

By Theorem 4.1 (`NEG-M44`), no further refinement of unconditional explicit-formula kernels can eliminate the `13` surviving integers $cal(M)_13$ on `8T48` $= op("AGL")_3(2)$ without GRH. Following Paper \#13 §7.2 @ergentics2026pc7, we switch from harmonic analysis to *geometry of numbers* (Hunter @hunter1957minimum, Martinet @martinet1982petits, Cohen @cohen1993course) directly on the totally real degree-7 $op("PSL")_2(7)$ resolvent field $F_7$.

#explainer("5.1", "Walking Inside the Crystal Lattice: Why Geometry of Numbers Breaks NEG-M44")[
  Explicit-formula bounds listen to a hypothetical number field from outside a wall—measuring how the low-frequency prime tones constrain its discriminant. Once all primes $p <= 13$ behave like real fields, synthetic Frobenius profiles (`NEG-M44`) can imitate the acoustic signature of a real field indefinitely. Geometry of numbers opens the door and inspects the crystal lattice of integers $cal(O)_(F_7)$ directly. Projecting $cal(O)_(F_7)$ orthogonally off the diagonal $(1, dots, 1)$ yields a 6-dimensional lattice whose densest packing is governed by the $E_6$ Hermite constant $gamma_6 = (64/3)^(1/6)$. Therefore *any* totally real septic with $d(F_7) <= 887.86$M must contain a non-rational integer $alpha$ with $T_2(alpha) <= 37$—turning an infinite existence question into a finite, exhaustible polynomial box.
]

#thm("Theorem", "5.2", [Exact Subfield Rigidity & Integer $E_6$ Hunter–Schur Enclosure `[E][X]`])[
  Let $cal(M)_13$ be the 13 surviving $op("AGL")_3(2)$ integers of Theorem 4.1, with $D_(min)^(E_6) = 29719^2 = 883218961$ and $D_(max)^(E_6) = 29797^2 = 887861209$. Every putative primitive totally real $op("AGL")_3(2)$ octic $K$ with $d_K = m^4$ ($m in cal(M)_13$) admits a totally real degree-7 $op("PSL")_2(7)$ resolvent $F_7$ obeying:
  1. _Exact Proper-Divisor Rigidity (`Horizon18Deg7HunterAGL3Proofs.lean`, `thm01–thm03`):_ Every $m in cal(M)_13$ is odd, squarefree, coprime to `30,030`, and has largest proper divisor $d <= 1567$ (`29,773 = 19 * 1,567`). Since
     $ d^2 <= 1567^2 = 2455489 < 20134393 = d_(min)(text("Pohst minimal totally real septic")) << 79800000, $
     no proper divisor $d | m$ supports a totally real septic @pohst1977minimum; hence $d(F_7) = m^2$ _exactly_.
  2. _Sharp Integer $E_6$ Hunter Ceilings (`thm04`):_ By trace normalization $s_1 in {0, 1, 2, 3}$ and parity $T_2 = s_1^2 - 2 a_2 equiv s_1 (mod 2)$, the exact integer inequality $64 dot D_(max)^(E_6) dot 7^5 < 3 dot (7 T_(op("excl")) - s_1^2)^6$ holds for $(s_1, T_(op("excl"))) in {(0, 38), (1, 39), (2, 38), (3, 39)}$, proving unconditionally (zero floating point) that $T_2(alpha) <= (36, 37, 36, 37)$, with shifted trace-zero energy $S_0 = T_2 - s_1^2 / 7 <= 258/7 approx 36.8571$.
  3. _Zero Modular Aliasing via Schur's Theorem (`thm05–thm06`) & Universal $ZZ^7$ Filters (`thm07–thm10`):_ By Schur's Hermite-zero bound @schur1918verteilung, every totally real monic septic with $S_0 <= 258/7$ obeys
     $ 0 < op("disc")(P) <= (S_0 / 42)^(21) product_(k=1)^7 k^k = (43 / 49)^(21) dot 3319766398771200000 approx 2.14 times 10^(17) < 0.1 dot (2^(61) - 1), $
     so dual-prime Sylvester resultants modulo $M_1 = 2^(61)-1$ and $M_2 = 2^(61)-31$ recover $op("disc")(P) in ZZ$ with zero wrap-around. Exact 128-bit integer filters enforce $42 S_(3,t)^2 <= 25 S_(2,t)^3$, Hankel PSD $7 S_(2,t) S_(4,t) >= S_(2,t)^3 + 7 S_(3,t)^2$, Laguerre–Cauchy–Schwarz $7 S_(4,t) <= 6 S_(2,t)^2$, AM–GM $7^7 a_7^2 <= T_2^7$, and (for Lane A) the exact `18` $FF_2$-irreducible degree-7 patterns.
]

#proof[
  Every finite arithmetic identity and universal $ZZ^7$ inequality is certified in the Lean 4.36.0 kernel (`Horizon18Deg7HunterAGL3Proofs.lean`, `thm01–thm10`, `0 sorry`, `0 axiom`, `0 native_decide`). For (2), Hunter's theorem @hunter1957minimum with $gamma_6 = (64/3)^(1/6)$ yields $S_0 <= gamma_6 (d(F_7)/7)^(1/6)$; raising to the 6th power clears all roots and gives $3 (7 T_2 - s_1^2)^6 <= 64 dot 7^5 dot D_(max)^(E_6)$, which fails strictly at $T_(op("excl")) = (38, 39, 38, 39)$.
]

To prevent false-negative floating-point pruning near near-double critical points, our engines compute exact integer derivative chains $G_2 dots G_7$ (coefficients $<= 35 |a_j|$, exact inside 53-bit IEEE-754 integers) and propagate strictly outward-rounded Rolle intervals—locked hardware `FE_UPWARD` + sign-flip in Plane 1 (`clang++` and `g++`, `-frounding-math -ffp-contract=off -Werror`) and pure software `f64::next_down/up` in Plane 2 (zero-crate, `0 unsafe` Rust). Crucially, in addition to the $p = 2$ inert Lane A (`84,580,138` polynomials), Plane 1 executes *Unfiltered Lane B* across all `561,633,207` polynomials with *zero local-splitting assumptions*.

#thm("Theorem", "5.3", [Complete Unconditional Closure of `8T48` $= op("AGL")_3(2)$ (`85/85` $->$ `48/50`) `[E][X]`])[
  Across all `561,633,207` strictly outward-rounded candidate septics in the unfiltered $E_6$ Hunter–Minkowski box (and `84,580,138` in $p = 2$ inert Lane A, corroborated bit-for-bit across `clang++`, `g++`, and zero-crate Pure Rust with `SplitMix64` XOR `0x0524898c6e6f74b6`), Pohst's minimal totally real septic $x^7 - x^6 - 6x^5 + 4x^4 + 10x^3 - 4x^2 - 4x + 1$ ($d = 20134393$, $T_2 = 13$) is recovered as an exact positive control, and *strictly `6` polynomials* (listed in Table 3; `xor = 0xc7d96c1312784479`) satisfy $m | sqrt(op("disc")(P))$ for any $m in cal(M)_13$. Every one of the 6 hits is algebraically eliminated (verified in both Lean 4.36.0 `thm11–thm16` and native `Swift++` Gate `T14`). Consequently, *zero* totally real degree-7 number fields of _any_ Galois group exist at $d_K = m^2$ ($m in cal(M)_13$), closing `8T48` $= op("AGL")_3(2)$ unconditionally (`85/85 = 100.0%`) and advancing degree-8 transitive group closure to *`48/50` (`96.0%`)*.
]

#[
#set text(size: 7.25pt)
#figure(
  table(
    columns: (0.28fr, 0.56fr, 0.44fr, 1.50fr, 0.45fr, 1.85fr),
    inset: 2.9pt,
    stroke: (x: none, y: 0.45pt + rgb("#94a3b8")),
    fill: (_, y) => if y == 0 { rgb("#f1f5f9") } else { none },
    table.header([*\#*], [*$m in cal(M)_13$*], [*$k$*], [*Monic Septic $P(x)$*], [*$FF_2$*], [*Unconditional Algebraic Elimination (`thm11–thm16`)*]),
    [`1`], [`29,797`], [`8`], [`[1,-1,-11,11,35,-33,-31,27]`], [split], [$P_1(y+1)$ is *2-Eisenstein* (`thm13`) & Dedekind-maximal at $p in {2,83,359} => d = 64 m^2 != m^2$; $op("Frob")_7 = (7)$. _(Secondary positive control: genuine 2-ramified $op("PSL")_2(7)$ septic!)_],
    [`2`], [`29,749`], [`1625`], [`[1,-1,-16,15,60,-52,-38,7]`], [split], [*$QQ$-reducible* (`thm11`): $(x^2 - x - 1)(x^5 - 15x^3 + 45x - 7)$.],
    [`3`], [`29,797`], [`192`], [`[1,-2,-12,16,44,-28,-44,12]`], [split], [2-adic Newton polygon single segment $(0,2) -> (7,0)$, slope $-2/7 =>$ totally 2-ramified ($2^6 | d != m^2$); $op("Frob")_7 = (7)$.],
    [`4`], [`29,737`], [`7`], [`[1,-2,-15,18,49,2,-29,-11]`], [*INERT*], [*Sole $FF_2$-inert hit* (3 independent kills): Dedekind-maximal at $p in {7,131,227} => d = 49 m^2$; $op("Frob")_(13) = (1,1,5) => A_7$ (`thm14`); $op("Frob")_3 = (7)$ (`thm15`).],
    [`5`], [`29,797`], [`64`], [`[1,-2,-16,18,68,-24,-92,-36]`], [split], [2-adic Newton polygon single segment $(0,2) -> (7,0)$, slope $-2/7$ ($v_2(18) = 1 > 6/7$) $=> 2^6 | d != m^2$; $op("Frob")_7 = (7)$.],
    [`6`], [`29,773`], [`546`], [`[1,-3,-12,38,-4,-31,6,4]`], [split], [*$QQ$-reducible* (`thm12`): $(x^3 - 2x^2 - x + 1)(x^4 - x^3 - 13x^2 + 10x + 4)$.]
  ),
  caption: [Complete exact algebraic refutation ledger for all 6 hits across `561,633,207` unfiltered degree-7 $E_6$ Hunter–Minkowski septics (`xor = 0xc7d96c1312784479`).]
)
]

#figure(
  image("figures/fig1_deg7_hunter_agl3_closure.svg", width: 92%),
  caption: [Native Swift++ vector figure: complete `85/85` unconditional Zero-GRH closure funnel for `8T48 = AGL_3(2)` advancing degree-8 transitive group closure to `48/50 = 96.0%`.]
)

#figure(
  image("figures/fig2_deg7_6hits_audit.svg", width: 92%),
  caption: [Native Swift++ vector figure: four-plane degree-7 clean-room consensus and algebraic refutation ledger for all 6 unfiltered hits (`#1–#6`).]
)

// =============================================================================
// SECTION 6
// =============================================================================
= 6. Complete Closure of `8T49` $= A_8$ and `8T50` $= S_8$ (`50/50 = 100.0%` via Degree-8 $E_7$ Hunter–Minkowski, Hermite–Bareiss, & Zassenhaus Round-2)

Because neither $A_8$ nor $S_8$ possesses a nontrivial subgroup of index $<= 7$, closing the final two primitive degree-8 groups requires direct *degree-8 Hunter–Minkowski enumeration* in the 7-dimensional $E_7$ lattice. A pleasant geometric surprise emerged immediately upon replacing the rough heuristic estimate ($T_2 <= 48$) noted in preliminary working notes with the exact $E_7$ Hermite constant $gamma_7 = 64^(1/7) = 2^(6/7) approx 1.811447$: because $D_(max) = 890007374$ lies only *$3.15 times$* above Pohst's minimal totally real octic ($d_(min) = 282300416$ @pohst1982computation), the entire degree-8 $E_7$ Hunter box is _strictly smaller_ and faster (`24.15 s` on 18 cores) than the degree-7 $E_6$ box!

#thm("Theorem", "6.1", [Sharp Degree-8 $E_7$ Hunter–Schur Box & Universal $ZZ^8$ Power-Sum Bounds `[E][X]`])[
  Let $F slash QQ$ be any totally real octic field with $d_F in [D_(min), D_(max)] = [883130516, 890007374]$. Then $cal(O)_F without ZZ$ contains an element $alpha$ with normalized trace $s_1 in {0, 1, 2, 3, 4}$ and $T_2(alpha) equiv s_1 (mod 2)$ obeying:
  1. _Sharp Integer $E_7$ Hunter Ceilings (`Horizon19Deg8HunterA8S8Proofs.lean`, `thm02`):_ Since $S_0 = T_2 - s_1^2 / 8 <= gamma_7 (d_F / 8)^(1/7) = (8 D_(max))^(1/7) approx 25.554642$, the exact integer inequality $(8 T_(op("excl")) - s_1^2)^7 > 8^8 dot D_(max)$ holds for $T_(op("excl")) = (26, 27, 28, 27, 28)$, proving unconditionally that
     $ T_2(alpha) <= (24, 25, 26, 25, 26) quad (s_1 = 0, 1, 2, 3, 4), wide S_(0,max) = 51 / 2 = 25.5. $
  2. _Schur Ceiling & Lower Floors (`thm03–thm04`):_ Every monic totally real octic with $S_0 <= 51/2$ obeys @schur1918verteilung
     $ 0 < op("disc")(P) <= (S_0 / 56)^(28) product_(k=1)^8 k^k = (51 / 112)^(28) dot 5.5696 times 10^(25) approx 1.51 times 10^(16) < 2^(54) << 2^(61) - 31, $
     guaranteeing zero modular wrap-around modulo $M_1 = 2^(61)-1, M_2 = 2^(61)-31$. Symmetrically, every $T_2 < (16, 15, 16, 17, 18)$ has maximum Schur discriminant strictly below $D_(min) = 883130516$.
  3. _Exact AM–GM & Universal $ZZ^8$ Inequalities (`thm05–thm08`):_ Exact integer AM–GM locks $|a_8| <= floor((T_2/8)^4) <= (81, 95, 111)$ for $T_2 = (24, 25, 26)$. Inside Lean 4.36.0, both Laguerre–Samuelson ($8 y_1^2 <= 7 S_2$) and shifted Hankel positive-semidefiniteness ($0 <= 8 S_2 (8 S_2 S_4 - 8 S_3^2 - S_2^3)$) are proved _universally_ for all $(y_1, dots, y_8) in ZZ^8$ with $sum y_i = 0$.
]

#proof[
  Raising $S_0 <= (8 D_(max))^(1/7)$ to the 7th power gives $(8 T_2 - s_1^2)^7 <= 8^8 D_(max)$, which fails strictly at $T_(op("excl")) = (26, 27, 28, 27, 28)$ (`thm02`). For shifted Hankel PSD (`thm08`), setting $r(y) = 8 S_2 y^2 - 8 S_3 y - S_2^2$ yields the exact polynomial identity $sum_(i=1)^8 r(y_i)^2 = 8 S_2 (8 S_2 S_4 - 8 S_3^2 - S_2^3) >= 0$ whenever $sum y_i = 0$, certified symbolically in Lean 4 without floating point.
]

#thm("Theorem", "6.2", "Universal Index-Divisor-Free Nauru Norm-Valuation Laws [E][X]")[
  Let $F slash QQ$ be any primitive octic field ($op("Gal") in {A_8, S_8}$) with $c_2(F) = 1$ and $c_3 = c_4 = c_5 = c_7 = c_8 = c_9 = 0$, and let $alpha in cal(O)_F without ZZ$ be _any_ non-rational algebraic integer with monic characteristic polynomial $P(x) = product_(i=1)^8 (x - alpha_i) in ZZ[x]$. Independently of the index $k = [cal(O)_F : ZZ[alpha]]$ (including arbitrary prime factors $p | k$!), for every integer $n in ZZ$:
  1. _$p = 2$ (periodic modulo 16):_ Since $2 cal(O)_F$ has a unique degree-1 prime ideal $frak(p)_2$ and every other prime above $2$ has residue degree $f >= 4$ (`thm09`), there exists $r in {0, 1}$ (namely $alpha mod frak(p)_2$) such that $2 | P(n)$ for all $n equiv r (mod 2)$, whereas for all $n equiv 1 - r (mod 2)$, either $2 divides.not P(n)$ or $16 | P(n)$.
  2. _$p = 3$ (periodic modulo 27):_ Every prime above $3$ has $f >= 3$, so $3 | P(n) => 27 | P(n)$.
  3. _$p in {5, 7}$ (periodic modulo 25 and 49):_ Every prime above $p$ has $f >= 2$, so $p | P(n) => p^2 | P(n)$.
]

#proof[
  Since $P(n) = op("Nm")_(F slash QQ)(n - alpha) = plus.minus product_(frak(q) | p) op("Nm")(frak(q))^(v_(frak(q))(n - alpha)) dot u$ with $p divides.not u$, any prime $frak(q) | (n - alpha)$ with residue degree $f(frak(q)) >= f_0$ contributes at least $p^(f_0)$ to $op("Nm")(n - alpha)$. For $p = 2$, $n equiv 1 - r (mod 2)$ ensures $frak(p)_2 divides.not (n - alpha)$, so any $2$-divisibility must come from a prime with $f >= 4$, forcing $16 | P(n)$. Because $n - alpha in cal(O)_F$ depends only on $cal(O)_F$ and not on the subring $ZZ[alpha]$, the congruence holds unconditionally even when $p | [cal(O)_F : ZZ[alpha]]$.
]

== 6.1 Preserved Negative Finding `NEG-M45` and Exact Hermite–Sylvester–Bareiss Certification

#negcall("Preserved Negative Finding NEG-M45 (Even-Signature (4, 2) Positive-Discriminant Complex-Root Ghosts)")[
  During clean-room cross-verification of the degree-8 $E_7$ box, Plane 2 (zero-crate Pure Rust) differed from Plane 1 (C++20 `FE_UPWARD`) by *1 hit* (`82` vs. `83`) on unfiltered $A_8$. Root-cause diagnosis revealed a critical even-degree trap absent in degree 7: because $op("sign")(op("disc")(P)) = (-1)^(r_2) = +1$ whenever the number of complex conjugate root pairs $r_2$ is even, *non-totally-real octics of signature $(r_1, r_2) = (4, 2)$* can survive outward-rounded Rolle envelopes near double-root tangencies, exhibit a _positive_ discriminant inside $[883.13"M", 890.01"M"]$, *and* satisfy every $p$-adic Nauru norm-valuation law of Theorem 6.2! Explicit kernel-verified witnesses (`thm13`):
  - `ghost8` $= [1, -1, -11, 8, 36, -5, -43, -20, -2]$ ($d = 883515116$, passes all Nauru mod `16/27/25/49` laws, sig `(4,2)`),
  - `ghost15` $= [1, -2, -9, 7, 23, 0, -11, -4, -1]$ ($d = 23^2 dot 888650369$, passes all Nauru laws, sig `(4,2)`),
  - `ghostA8` $= x^8 - 12x^6 + 18x^4 + 1$ (positive square-multiple discriminant, sig `(4,2)`).

  *Exact Resolution:* By Hermite's theorem @hermite1856nombre, a separable real polynomial $P$ of degree 8 has 8 distinct real roots _if and only if_ its $8 times 8$ Newton-power-sum Hankel matrix $H_(i,j) = s_(i+j)$ ($0 <= i, j <= 7$, $s_k = sum alpha_m^k$) is strictly positive definite—equivalently, all eight leading principal minors satisfy $Delta_1, dots, Delta_8 > 0$, with $Delta_8 = det(H) = op("disc")(P)$ identically! Computing $Delta_1, dots, Delta_8$ via exact fraction-free *Bareiss elimination* @bareiss1968sylvester in `__int128`/`i128` (peak intermediate magnitude 93 bits $<< 127$ bits) eliminated *100%* of `(4, 2)` ghosts (`82` in Lane A, `13` in unfiltered $A_8$) and locked *100.000% bit-exact three-lane parity* across `clang++`, `g++`, and Pure Rust!
]

#explainer("6.4", "Why One Missing Hit in Pure Rust Saved the Entire Degree-8 Proof")[
  In degree 7, a polynomial with two complex conjugate pairs ($r_2 = 2$) has positive discriminant too, yet our degree-7 $E_6$ hits were all individually checked by exact root-finding and Lean 4. In degree 8, `82` complex-root $(4, 2)$ impostors masqueraded as positive-discriminant Nauru fields inside the outward-rounded box—two of them (`ghost8` and `ghost15`) so convincing that they cleared every 2-, 3-, 5-, and 7-adic filter simultaneously! Because Plane 1 (C++20 `FE_UPWARD`) and Plane 2 (Pure Rust `f64::next_down/up`) widen boundary tangencies by different 1-ULP amounts, a single boundary ghost split the two planes (`83` vs. `82`). Instead of shrugging off a 1-hit discrepancy, auditing it uncovered `NEG-M45` and led straight to exact 128-bit Hermite–Sylvester–Bareiss certification—guaranteeing simultaneously that every retained hit has strictly 8 distinct real roots and that $Delta_8 = op("disc")(P)$ independently cross-checks both modular resultants `MOD1` and `MOD2`.
]

== 6.2 Complete Elimination of All `70` Unfiltered $A_8$ and `86` Lane A Hits (`9/9` Zassenhaus Round-2)

#thm("Theorem", "6.5", [Complete Unconditional Zero-GRH Closure of `8T49` $= A_8$ & `8T50` $= S_8$ (`50/50 = 100.0%`) `[E][X]`])[
  Across all `32,589,797` strictly outward-rounded candidate octics in the degree-8 $E_7$ Hunter box (`T_2 = 15..26`, `s_1 = 0..4`; `1,062,876` passing Theorem 6.2), corroborated with 100.000% bit-exact three-lane `SplitMix64` parity across `clang++`, `g++`, and zero-crate `0 unsafe` Pure Rust:
  1. _Totally Real Positive Controls (`thm12`):_ Pohst's minimal totally real octic (`d = 282,300,416`), $QQ(zeta_17)^+$ (`d = 17^7 = 410,338,673`), and $QQ(zeta_32)^+$ (`d = 2^(31) = 2,147,483,648`) are all recovered and certified totally real via exact Hermite–Bareiss elimination.
  2. _Complete Unfiltered $A_8$ Closure (`85/85`, zero $p$-adic box assumptions):_ Across all `85` Ore-valid squares in $[883130516, 890007374]$, strictly *`70`* Hermite–Bareiss totally real hits occur (`xor = 0x7b1ebc83a3a06760`). Every single one is eliminated before Round-2 (Table 4): `14` imprimitive even polynomials $g(x^2)$ (`thm10`), `2` $QQ$-reducible quartic $times$ quartic factorizations (`thm11`), `39` Dedekind-maximal @dedekind1878zusammenhang at some $p | k$, and `15` failing unindexed local Nauru splitting at $p in {2, 3, 5, 7}$.
  3. _Complete Nauru Corridor Closure (`A_8 + S_8`, `0/86` survivors):_ Across the entire global corridor $[883130516, 890007374]$, strictly *`86`* Hermite–Bareiss totally real Nauru-universal hits occur (`xor = 0x02d61d37c34311b4`; subset of the `12,650` unfiltered totally real corridor hits `0xcb4c16cc30ba8460`). Exactly `83/86` are eliminated by evenness (`5`), $QQ$-reducibility (`4` cubic $times$ quintic, `thm11`), Dedekind maximality (`67`), unindexed local Nauru failure (`6`), and Ore 3-adic valuation $v_3(d_F) in.not {0, 4}$ (`1`), while the remaining `3`—together with all `6` additional pure-power-of-2 candidates (forming the complete 9-candidate Round-2 set of Table 5)—are unconditionally eliminated by independent exact *Zassenhaus Round-2* 2-maximal order computation @zassenhaus1975hensel @cohen1993course (`thm14` & `Swift++` HNF Round-2), every one having $k_(op("true"),2) < k_(op("targ"))$, forcing $d_F >= 56.547$ billion ($> 63 times D_(max)$) and failing $p = 2$ Nauru splitting.
  4. _Stronger Pure-Arithmetic Corollary:_ Even *without* invoking $|zeta_F (-1)| = 1536$, zero totally real primitive degree-8 number fields ($A_8$ or $S_8$) with $c_2 = 1$ and $c_3 = c_4 = c_5 = c_7 = c_8 = c_9 = 0$ exist anywhere in $[883130516, 890007374]$. Combining Theorems 4.1, 5.3, and 6.5 completes *`50/50 = 100.0%`* unconditional Zero-GRH closure of all degree-8 transitive Galois groups.
]

#[
#set text(size: 7.45pt)
#figure(
  table(
    columns: (1.55fr, 0.62fr, 0.68fr, 0.72fr, 0.78fr, 0.60fr, 0.78fr, 0.62fr),
    inset: 3.0pt,
    stroke: (x: none, y: 0.45pt + rgb("#94a3b8")),
    fill: (_, y) => if y == 0 { rgb("#f1f5f9") } else { none },
    table.header([*Certified TR Hit Ledger*], [*Total*], [*Even $g(x^2)$*], [*$QQ$-Red.*], [*Dedekind*], [*Loc. Nauru*], [*Ore $v_3$ / R2*], [*Surv.*]),
    [*Lane A* (Nauru Corridor $A_8+S_8$)], [`86`], [`5`], [`4`], [`67`], [`6`], [`1` / `3` (`9` R2)], [*`0`*],
    [*Lane B1* (Unfiltered $A_8$ 85-sq.)], [`70`], [`14`], [`2`], [`39`], [`15`], [`0` / `0`], [*`0`*]
  ),
  caption: [Exact sequential algebraic elimination census for all `86` certified totally real Lane A hits (`0x02d61d37c34311b4`) and all `70` unfiltered $A_8$ hits (`0x7b1ebc83a3a06760`). In Lane A, `6` of the `9` pure-power-of-2 Round-2 candidates fail both local Nauru at $p in {3,5,7}$ and Zassenhaus Round-2, while `3` are killed uniquely by Round-2 (Table 5).]
)
]

#[
#set text(size: 7.20pt)
#figure(
  table(
    columns: (0.28fr, 1.96fr, 1.05fr, 0.44fr, 0.44fr, 1.02fr, 0.56fr),
    inset: 2.8pt,
    stroke: (x: none, y: 0.45pt + rgb("#94a3b8")),
    fill: (_, y) => if y == 0 { rgb("#f1f5f9") } else { none },
    table.header([*\#*], [*Monic Octic $P(x)$ (Hermite–Bareiss Certified TR)*], [*Exact $op("disc")(P)$*], [*$k_(op("targ"))$*], [*$k_(op("true"))$*], [*True $d_F = op("disc") / k_(op("true"))^2$*], [*Verdict*]),
    [`1`], [`[1, -1, -11, 4, 28, -7, -13, 2, 1]`], [`227,062,598,912`], [`16`], [`2`], [`56,765,649,728`], [*KILLED*],
    [`2`], [`[1, -1, -12, -1, 34, 19, -15, -12, -2]`], [`907,448,265,728`], [`32`], [`4`], [`56,715,516,608`], [*KILLED*],
    [`3`], [`[1, -1, -12, 13, 22, -18, -16, 6, 4]`], [`227,062,598,912`], [`16`], [`2`], [`56,765,649,728`], [*KILLED*],
    [`4`], [`[1, -2, -8, 14, 16, -20, -10, 4, 1]`], [`3,645,342,814,208`], [`64`], [`8`], [`56,958,481,472`], [*KILLED*],
    [`5`], [`[1, -1, -12, 5, 46, 3, -48, -11, 1]`], [`14,539,568,644,096`], [`128`], [`8`], [`227,180,760,064`], [*KILLED*],
    [`6`], [`[1, -2, -10, 16, 27, -30, -9, 4, 1]`], [`3,628,983,140,352`], [`64`], [`8`], [`56,702,861,568`], [*KILLED*],
    [`7`], [`[1, -2, -10, 16, 28, -30, -22, 16, -1]`], [`14,476,063,080,448`], [`128`], [`16`], [`56,547,121,408`], [*KILLED*],
    [`8`], [`[1, -2, -11, 12, 43, -6, -52, -28, -4]`], [`14,548,351,926,272`], [`128`], [`8`], [`227,317,998,848`], [*KILLED*],
    [`9`], [`[1, -2, -11, 18, 37, -42, -32, 16, -1]`], [`14,545,381,818,368`], [`128`], [`4`], [`909,086,363,648`], [*KILLED*]
  ),
  caption: [Complete exact Zassenhaus Round-2 2-maximal order audit of all `9` pure-power-of-2 totally real Lane A candidates (verified live in Lean 4 `thm14` and independent HNF back-substitution Round-2 in `Swift++ v19.0`). Every candidate has true field discriminant $d_F >= 56.547$B ($> 63 times D_(max)$).]
)
]

#figure(
  image("figures/fig3_deg8_50of50_total_closure.svg", width: 92%),
  caption: [Native Swift++ vector figure: complete `50/50 = 100.0%` cumulative degree-8 transitive group closure ladder (left) and degree-8 $E_7$ Hunter–Minkowski funnel from `32,589,797` monic octics to strictly `0` survivors (right).]
)

#figure(
  image("figures/fig4_four_plane_neg_m45_consensus.svg", width: 92%),
  caption: [Native Swift++ vector figure: four-plane zero-shared-cache `[X]` consensus architecture showing bit-exact three-lane `SplitMix64` parity (`86`, `70`, `12,650`) and the preserved negative finding `NEG-M45`.]
)

// =============================================================================
// SECTION 7
// =============================================================================
= 7. Four-Plane Clean-Room `[X]` Verification, Live Lean 4.36.0, and 40-Gate SWE-Sweep

No claim in the Morpheus program relies on a single compiler, rounding mode, or cached intermediate file. Every phase from Paper \#13 through Horizons 18–19 is verified across *four zero-shared-cache compute planes* under strict Code-vs-Data separation:

#[
#set text(size: 7.35pt)
#figure(
  table(
    columns: (1.05fr, 1.35fr, 1.45fr, 1.35fr),
    inset: 3.1pt,
    stroke: (x: none, y: 0.45pt + rgb("#94a3b8")),
    fill: (_, y) => if y == 0 { rgb("#f1f5f9") } else { none },
    table.header([*Program Phase*], [*Plane 1 (C++20 Dual FENV)*], [*Plane 2 (Zero-Crate Rust)*], [*Planes 3–4 (Lean 4.36.0 & Swift++)*]),
    [*PC-VII (\#13)* @ergentics2026pc7], [`g++`/`clang++` zero-heap, `58/58` ZT certs to `400k`], [`7` suites, `8/8` tests, `20/20` SWE; `xor = 0x0a442c9181a7757d`], [`25/25` Lean thms (`forall ZZ^4`); Python `9` gates (`fnv = 0x70c5948db4506d68`)],
    [*H18 (`E_6` Deg-7)* `AGL3(2)` `85/85`], [`84.58M` Lane A (`0x0524898c6e6f74b6`), `561.63M` Lane B (`0xc7d96c1312784479`), `10/10` SWE], [`84.58M` Lane A `f64::next_down/up` (`0x0524898c6e6f74b6` bit-exact!)], [`19` Lean thms (`Horizon18Deg7HunterAGL3Proofs.lean`) + `Swift++ v18.0` Gate `T14` (`0x31C1369B5BAB680F`, `509` cards)],
    [*H19 (`E_7` Deg-8)* `A8` & `S8` `50/50`], [`32.59M` polys (`24.15 s`), Bareiss TR: `86` (`0x02d61d37c34311b4`), `70` (`0x7b1ebc83a3a06760`), `12,650` (`0xcb4c16cc30ba8460`), `10/10` SWE], [`32.59M` polys (`38.46 s`, `0 unsafe`): *100% bit-exact 3-lane parity* + caught `NEG-M45`!], [`21` Lean thms (`Horizon19Deg8HunterA8S8Proofs.lean`, kernel Bareiss TR) + `334` Deep Grand Cert (`20/20` live `.lean`) + `Swift++ v19.0` Gate `T15` (`0xD658C00583F0168D`, `532` cards)]
  ),
  caption: [Unified four-plane zero-shared-cache `[X]` verification ledger across Paper \#13 (PC-VII), Horizon 18 ($E_6$ degree 7), and Horizon 19 ($E_7$ degree 8), culminating in `20/20` live-checked Lean 4.36.0 certificates and Rust `6_ORACLE_VERIFIED` deterministic `.sppb` seals.]
)
]

All three arithmetic closure stages embed mandatory adversarial fault-injection regression suites (*SWE-Sweep*): `20/20` gates in PC-VII (`G9–G14`, `R8-F01–R8-F14`), `10/10` gates in Horizon 18 (`H18-F01–H18-F10`, testing FENV drift, truncated $T_2$, dropped $FF_2$ patterns, resultant sign flips, omitted Pohst witness, skipped Dedekind/Frobenius/$QQ$-reducibility/MOD2 checks), and `10/10` gates in Horizon 19 (`H19-F01–H19-F10`, explicitly injecting `NEG-M45` signature-`(4,2)` ghosts, tampered constant terms, triple-oracle `MOD1 == MOD2 == det(H)` checks, and AM–GM/Schur boundary faults)—achieving *`40/40` planted faults caught with `0` misses and `0` false alarms*. In parallel, all `20/20` standalone Lean 4.36.0 files compile locally under `lean -DwarningAsError=true -DautoImplicit=false` with strictly `0 sorry`, `0 axiom`, `0 native_decide`, and pure 7-bit ASCII @demoura2021lean4; and `Swift++ v19.0` passes its unified `8/8` `verify-monorepo` gate (`12` zero-`Foundation` core libraries, `107` Scrolls, `408/408` correspondence seams, `75/75` Krawczyk roots, `30/30` quadratures, `11/11` N-D Lohner–QR ODEs, `102/102` falsifiers, Living Codex `116/116`, Blinded RCT `#97` reaching `147,200` cumulative zero-false-rejection trials, and Rust `oracle_f` `6_ORACLE_VERIFIED` replay of the `532`-card deterministic `.sppb` ledger `0xD658C00583F0168D`).

// =============================================================================
// SECTION 8
// =============================================================================
= 8. Post-Hoc Portfolio Meta-Analysis: 87 Preserved Negatives, ADPIE Lessons, and Honest Open Frontier

#explainer("8.1", "What Fourteen Papers and Eighty-Seven Mistakes Actually Taught Us")[
  Paper \#13 catalogued 86 preserved negative findings across the first thirteen Morpheus manuscripts @ergentics2026pc7. Finishing the final two groups added one more crown jewel—`NEG-M45`—bringing the permanent public fossil record to *87 preserved negatives* (`NEG-M1–M45` mathematical, `NEG-E1–E12` engineering/CI/portal, `NEG-W1–W30` physical/Horizon). Looking back post-hoc across the entire completed arc, those 87 surprises fall cleanly into six structural laws of computational mathematics: every time a heuristic checked only half of an étale product (`NEG-M41`), only a finite cutoff (`NEG-M42`), only 3 of 4 orbit quarters (`NEG-M40`), only $op("disc") > 0$ in even degree (`NEG-M45`), or only one portal's `.bbl` packaging rule (`NEG-E12`), independent cross-verification exposed the hidden failure mode and turned it into a permanent automated guard.
]

Aggregating the complete post-hoc portfolio ledger (`87` preserved negatives) refines Paper \#13's six-class taxonomy with our final geometry-of-numbers findings:
1. _Physical and Horizon Regime Cliffs (`30` cases, `NEG-W1–W30`):_ Non-equatorial drifts, Hagedorn divergence, and resonance regime boundaries documented across the Horizon Synthesis series.
2. _Analytic, Tail-Asymptotic, and Spectral-Kernel Traps (`18` cases, incl. `NEG-M42`, `NEG-M44`):_ Finite-cutoff illusions (Ghost `G13`), quadrature drift, and genuine explicit-formula dual barriers—resolved by closed-form asymptotic monotonicity ($beta^*(Q) = 1 / (ln Q)$), outward hardware-FENV intervals, and switching to geometry of numbers when analytic duals saturate.
3. _Local $p$-Adic Sign, Unit-Norm, and Even-Signature Cancellations (`15` cases, incl. `NEG-M41` & *new `NEG-M45`*):_ Both local étale discriminant mirror cancellations ($5 dot 5 equiv 1 (mod 8)$) and global signature-`(4,2)` complex-root sign cancellations ($(-1)^2 = +1$)—resolved by universal symbolic Lean 4 proofs and exact 128-bit Hermite–Sylvester–Bareiss positive-definiteness.
4. _Group-Theoretic Quantifier Over-Generalizations (`12` cases, incl. `NEG-M40`, `NEG-M43`):_ Quantifiers failing on one orbit quarter (`(3, 1)`) or one conjugacy class (`C08`)—resolved by exhaustive group construction over every subgroup, class, and commuting pair.
5. _CI, Portal Packaging, and Toolchain Determinism Traps (`12` cases, incl. `NEG-E11`, `NEG-E12`):_ Immutable release ordering and portal bundle divergence—specifically *Hexagon Math's strict exclusion of `.bbl` files alongside arXiv's requirement to retain `.bbl` files (`NEG-E12`)*—resolved by deterministic dual-portal bundle builders verified in CI.
6. _ADPIE Cycle Discipline (`Assess -> Diagnose -> Plan -> Implement -> Evaluate`):_ Turning every refuted hypothesis directly into a permanent regression gate (`40/40` active arithmetic SWE-sweep gates across PC-VII, H18, and H19) eliminated silent regression across all fourteen papers.

#figure(
  image("figures/fig5_morpheus_14paper_posthoc_synthesis.svg", width: 94%),
  caption: [Native Swift++ vector figure: complete 14-paper Morpheus post-hoc synthesis showing the unconditional Zero-GRH corridor collapse from `247.51M` (`PC-VI`) through `6.877M` (`PC-VII`) to strictly `0` survivors (`50/50 = 100.0%`), alongside the complete 87-negative six-class root-cause taxonomy and four-plane verification scorecard.]
)

#thm("Theorem", "8.2", "Grand Unconditional 50/50 Degree-8 Nauru Free-Core Closure [E][X]")[
  Without assuming the Generalized Riemann Hypothesis (GRH), *no* totally real degree-8 number field $F slash QQ$ satisfies $|zeta_F (-1)| = 1536$, $op("Ram")_(op("fin")) = emptyset$, $I = 1$, and the Nauru small-norm conditions $c_2(F) = 1$, $c_3 = c_4 = c_5 = c_7 = c_8 = c_9 = 0$. Across all 50 transitive subgroups of $S_8$:
  - `43/50` imprimitive groups (`8T1–8T43`): unconditionally closed (`PC-VI` + Remark 5 `52/52` real-quadratic & unfiltered quartic Hunter–Minkowski @ergentics2026pc6);
  - `4/50` solvable and projective primitive groups (`8T25, 8T36, 8T37, 8T43`): unconditionally closed (Remark 7 @ergentics2026pc7);
  - `1/50` affine primitive group `8T48` $= op("AGL")_3(2)$: unconditionally closed (`85/85`, `PC-VII` `72/85` + Theorem 5.3 degree-7 $E_6$ Hunter–Minkowski);
  - `2/50` alternating and symmetric groups `8T49` $= A_8$ (`85/85`, `0/70` unfiltered hits) and `8T50` $= S_8$ (`0/86` Lane A hits): unconditionally closed (Theorem 6.5 degree-8 $E_7$ Hunter–Minkowski + Hermite–Bareiss + Zassenhaus Round-2), even _without_ invoking $|zeta_F (-1)| = 1536$.
]

#remarkbox("8.3", "Honest Post-Closure Scope Boundary and True Open Frontiers")[
  With all `50/50` (`100.0%`) degree-8 transitive Galois groups unconditionally closed without GRH, the degree-8 totally real Nauru free-core problem posed by the Morpheus program is *completely resolved*. To maintain strict scholarly scope discipline, we delineate precisely what remains open beyond Theorem 8.2:
  1. _Higher-Degree Totally Real Fields ($n >= 9$):_ In degrees $n >= 9$, the Eichler–Shimizu mass value $|zeta_F (-1)| = 2^(n-1) dot 12$ lifts the Euler ceiling exponentially faster than unconditional Poitou–Odlyzko floors, requiring new analytic or $L$-function techniques (or higher-rank $E_8 slash Lambda_(n-1)$ lattice methods) outside the scope of this paper.
  2. _Non-Free-Core Levels ($I > 1$) and Finite Ramification ($op("Ram")_(op("fin")) != emptyset$):_ Theorem 8.2 applies strictly to unramified, level-1 free-core Shimura curves over totally real octics; Eichler orders with nontrivial finite ramification or nontrivial level $I > 1$ modify the local Euler mass factors and remain a separate classification target.
  3. _End-to-End Formalization Frontier:_ While every finite arithmetic bound, universal $ZZ^4, ZZ^7, ZZ^8$ identity, Hermite–Bareiss certificate, and hit refutation is live-verified in `Lean 4.36.0` (`20/20` files, `0 sorry`), linking the continuous complex-analytic explicit formula (Poitou–Odlyzko) and the $32.6"M" + 561.6"M"$ C++/Rust outward-interval searches inside a single unified Lean 4 proof term remains an inviting engineering frontier for future formalization work.
]

#v(0.5em)
#show "\\mathfrak{P}_5": $frak(P)_5$
#show "\\mathrm{Dic}_6": $op("Dic")_6$
#show "{21}": "21"
#bibliography("references.bib", title: "References", style: "springer-mathphys")
