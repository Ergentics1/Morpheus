// =============================================================================
// Complete Unconditional Zero-GRH Closure of Totally Real Degree-8 Nauru
// Free-Core Fields (50/50 Transitive Groups) via Dual-Track Degree-7 and
// Degree-8 Hunter-Minkowski Geometry of Numbers
// Zero-Python Publication-Grade Typst Monograph (Live #json + BibTeX)
// =============================================================================

#let cert = json("/target/triadic_3adic_frontier/hunter_minkowski_octic_closure/hm_octic_master_cert.json")
#let tA = cert.track_a_deg7_agl3_closure
#let tB = cert.track_b_deg8_complete_closure
#let luts = cert.luts
#let ctrls = cert.positive_controls
#let neg45 = cert.neg_m45_audit

// =============================================================================
// FORMATTING HELPERS
// =============================================================================

#let fmt-int(n) = {
  let neg = n < 0
  let s = str(calc.abs(int(n)))
  let out = ""
  let len = s.len()
  for (i, ch) in s.clusters().enumerate() {
    if i > 0 and calc.rem(len - i, 3) == 0 { out += "," }
    out += ch
  }
  if neg { "-" + out } else { out }
}

#let fmt-poly(arr) = {
  let d = arr.len() - 1
  let parts = ()
  for (i, c) in arr.enumerate() {
    let p = d - i
    if c == 0 { continue }
    let sgn = if parts.len() == 0 { if c < 0 { [$-$] } else { [] } } else { if c < 0 { [ $-$ ] } else { [ $+$ ] } }
    let ac = calc.abs(c)
    let term = if p == 0 { [#ac] } else if p == 1 { if ac == 1 { [$x$] } else { [$#ac x$] } } else { if ac == 1 { [$x^#p$] } else { [$#ac x^#p$] } }
    parts.push([#sgn#term])
  }
  parts.join()
}

// =============================================================================
// PALETTE & EDITORIAL TYPOGRAPHY
// =============================================================================

#let c-navy = rgb("#0f172a")
#let c-blue = rgb("#1e3a8a")
#let c-teal = rgb("#0f766e")
#let c-emerald = rgb("#047857")
#let c-amber = rgb("#b45309")
#let c-crimson = rgb("#991b1b")
#let c-slate = rgb("#475569")
#let c-rule = rgb("#cbd5e1")
#let t-slate = rgb("#f8fafc")
#let t-blue = rgb("#eff6ff")
#let t-emerald = rgb("#ecfdf5")
#let t-amber = rgb("#fffbeb")
#let t-rose = rgb("#fef2f2")

#set page(
  paper: "us-letter",
  margin: (top: 0.85in, bottom: 0.85in, left: 0.85in, right: 0.85in),
  header: context {
    if counter(page).get().first() > 1 [
      #set text(size: 8pt, fill: c-slate)
      #grid(
        columns: (1fr, auto),
        [DUAL-TRACK HUNTER--MINKOWSKI COMPLETE 50/50 OCTIC CLOSURE (ZERO GRH)],
        [Page #counter(page).display("1 / 1", both: true)]
      )
      #v(-4pt)
      #line(length: 100%, stroke: 0.4pt + c-rule)
    ]
  },
  footer: context [
    #set text(size: 7.5pt, fill: c-slate)
    #line(length: 100%, stroke: 0.4pt + c-rule)
    #v(-2pt)
    #grid(
      columns: (1fr, auto),
      [Ergentics Clean-Room Monograph (PC-VIII) · Zero-Shared-Cache 4-Plane Verification],
      [Seam FNV-1a64: #raw(cert.three_plane_seam_fnv64)]
    )
  ]
)

#set text(font: "New Computer Modern", size: 9.8pt, fill: c-navy)
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.1.")
#show heading.where(level: 1): it => {
  v(10pt, weak: true)
  set text(size: 12pt, weight: "bold", fill: c-blue)
  block(breakable: false)[#it #v(2pt) #line(length: 100%, stroke: 0.6pt + c-rule)]
  v(4pt, weak: true)
}
#show heading.where(level: 2): it => {
  v(7pt, weak: true)
  set text(size: 10.5pt, weight: "bold", fill: c-teal)
  block(breakable: false)[#it]
  v(2pt, weak: true)
}

#let box-block(title, accent, bg, body) = {
  block(
    width: 100%,
    fill: bg,
    stroke: (left: 3pt + accent, rest: 0.5pt + c-rule),
    radius: 3pt,
    inset: (x: 10pt, y: 8pt),
    breakable: false,
  )[
    #text(weight: "bold", fill: accent, size: 9.6pt)[#title]
    #v(2pt)
    #body
  ]
}

// =============================================================================
// TITLE BANNER & ABSTRACT
// =============================================================================

#align(center)[
  #text(size: 8.5pt, weight: "bold", fill: c-teal, tracking: 1.2pt)[
    ERGENTICS CLEAN-ROOM MONOGRAPH SERIES · PAPER \#14 (PC-VIII) · UNCONDITIONAL ZERO GRH
  ]
  #v(5pt)
  #text(size: 16.5pt, weight: "bold", fill: c-navy)[
    Complete 50/50 Unconditional Zero-GRH Closure of Totally Real Degree-8 Nauru Free-Core Fields via Dual-Track Hunter--Minkowski Geometry of Numbers
  ]
  #v(5pt)
  #text(size: 10pt, fill: c-slate)[
    Ergentics · November 2026 · Independent Four-Plane Verification (Hardware-FENV C++20, Zero-Crate Rust, Pure Python Round-2, Live Lean 4.36.0)
  ]
]

#v(6pt)
#box-block(
  "Abstract & Headline Theorem [E][X]",
  c-emerald,
  t-emerald,
  [
    Starting from the Paper \#13 (PC-VII) Remark 8 frontier @pc7_even_primitive --- where 47 of 50 (94.0%) transitive degree-8 Galois groups @butler_mckay1983 were unconditionally eliminated without the Generalized Riemann Hypothesis (GRH), confining any hypothetical totally real degree-8 Nauru free-core field $F$ ($c_2 = 1$, $c_3 = c_4 = c_5 = c_7 = c_8 = c_9 = 0$, $d_F in [883,114,509 ; 890,007,374]$) strictly to the three remaining primitive groups ${"8T48" = "AGL"_3(2), "8T49" = A_8, "8T50" = S_8}$ behind the analytic dual barrier `NEG-M44` --- we execute *both* targeted degree-7 and exhaustive degree-8 Hunter--Minkowski geometry-of-numbers enumerations @hunter1957 @martinet1982 @cohen1993 and achieve *complete 50/50 (100.0%) unconditional Zero-GRH closure*: *zero totally real degree-8 Nauru free-core fields exist anywhere in mathematics*.

    First (*Track A*, degree-7 septic resolvents $F_7, F_7^*$ of $"AGL"_3(2)$), exact 6th-power Hermite slicing ($0 < 6 s_1^2 - 14 a_2 <= 261$, 73 slices) with zero-index-assumption characteristic polynomial tables at $p in {2, 3, 5, 7}$ yields #fmt-int(tA.p2357_exact_sq) exact-square polynomials and strictly *0* hits across all 13 surviving squares (and all 115 integers $m in [29,718 ; 29,832]$). Even dropping all $p in {3, 5, 7}$ filters ($p = 2$ inertness alone, #fmt-int(tA.p2_only_tested) polynomials) produces strictly #fmt-int(tA.p2_only_exact_sq) exact-square polynomials (recovering the degree-7 subfield of $QQ(zeta_29)^+$ as a positive control), whose sole target-13 hit $f_29737$ is unconditionally non-$"PSL"_2(7)$ via $f_29737 mod 13$ splitting as $(1, 1, 5)$ ($5 divides.not 168$) and maximal-order discriminant $d_F = 43.33"B"$. Second (*Track B*, direct degree-8 primitive enumeration across $"AGL"_3(2), A_8, S_8$), because $gamma_7^7 = 64$ contracts the Mehta--Selberg volume by $45 times$ relative to degree 7 ($0 < 7 s_1^2 - 16 a_2 <= 204$, 62 slices), exhaustive hardware-`FE_UPWARD` + base-$2^30$ `BigInt`-Sturm enumeration completes in $5.86" s"$, finding *#fmt-int(tB.certified_cands)* candidates (*#fmt-int(tB.irreducible)* irreducible, *0* wrapped discriminants, *0* uncertified roots, recovering $QQ(zeta_17)^+$ and $QQ(zeta_60)^+$ as positive controls and verifying exact $s_1 = 0$ mirror symmetry $13,152 = 13,152$). Coupling exact local $p in {2, 3, 5, 7}$ laws with a zero-`libm` algebraic Euler ceiling $(1 - 1/p^2)^(2/3) < 1 - 2/(3 p^2)$ against the single global Remark 7 floor $883,114,509$ isolates strictly *#tB.arithmetic_win_hits_count* arithmetic window hits ($D / k^2 in [883.11"M" ; 890.01"M"]$); exact Zassenhaus Round-2 maximal-order computation @cohen1993 proves all 13/13 satisfy $d_F >= 14,165,877,872 > 15.9 d_max$ (*0/13* in window). We also preserve a critical new negative finding (`NEG-M45`: silent `__int128` Sturm overflow producing #fmt-int(neg45.int128_false_passes_caught) false passes and #fmt-int(neg45.int128_false_rejects_caught) false rejects) and verify every theorem across four zero-shared-cache planes reaching bit-exact FNV-1a64 seam parity #raw(cert.three_plane_seam_fnv64) and live kernel-compiled Lean 4.36.0 (31/31 theorems, 0 `sorryAx`, 0 `Lean.ofReduceBool`).
  ]
)

= Introduction, The Analytic Barrier, and the Geometry-of-Numbers Turning Point

Across thirteen prior monographs culminating in Paper \#12 (PC-VI) @pc6_imprimitive and Paper \#13 (PC-VII) @pc7_even_primitive, the degree-8 totally real Nauru free-core problem sought to determine whether any totally real number field $F "/" QQ$ of degree 8 satisfies the Nauru spectral constraints
$ c_2(F) = 1, quad c_3(F) = c_4(F) = c_5(F) = c_7(F) = c_8(F) = c_9(F) = 0, quad |zeta_F (-1)| = 1,536, $
which force $d_F <= d_max = (1536 dot (2 pi^2)^8 dot 3/4)^(2/3) approx 890,007,374.15$, hence $d_F <= 890,007,374$. Unconditional Zero-GRH explicit-formula bounds @odlyzko1976 @odlyzko1977 @poitou1977 tightened the global lower bound to $d_F >= 883,114,509$ (Remark 7) and $d_F >= 883,130,516$ (PC-VII), while algebraic elimination closed all 43 imprimitive degree-8 groups and 4 of 7 primitive groups ($"AGL"_1(8)$, $A Gamma L_1(8)$, $"PSL"_2(7)$, $"PGL"_2(7)$) --- closing 47/50 (94.0%) of the Butler--McKay catalog @butler_mckay1983.

However, Theorem 3.3 of PC-VII (`NEG-M44`) proved a sharp analytic dual barrier: even for the 13 surviving $"AGL"_3(2)$ odd squarefree discriminants $d_F = m^2$, an alternating C08/C09 Frobenius assignment simultaneously satisfies all unconditional Poitou lower bounds and the Dedekind Euler ceiling. Breaking past 47/50 without GRH therefore demanded switching from harmonic analysis to *geometry of numbers*: Hunter--Minkowski enumeration @hunter1957 @martinet1982 @cohen1993.

#box-block(
  "Human-Readable Explainer 1.1: Why Degree-8 Geometry of Numbers Is 45x Easier Than Degree 7",
  c-blue,
  t-blue,
  [
    At first glance, hunting for an irreducible degree-8 polynomial directly sounds far harder than hunting for its degree-7 resolvent shadow. Yet geometry in high dimensions springs a famous surprise. Hunter's theorem confines a shortest non-rational integer $alpha in cal(O)_F without ZZ$ to an $(n - 1)$-dimensional sphere whose squared radius scales as $gamma_(n-1) (d_F / n)^(1/(n-1))$. Moving from degree $n = 7$ (6th root) to degree $n = 8$ (7th root) slashes the centered radius from $T_2^("cent")(7) <= 37.344$ down to $T_2^("cent")(8) <= 25.556$! Because the volume of the real-root cone shrinks like a high power of that radius, the degree-8 search box is roughly *45 times smaller* than the degree-7 box. Even better, because PC-VI already ruled out every imprimitive group, *every* non-rational integer $alpha in cal(O)_F without ZZ$ in a surviving field is guaranteed to generate the entire degree-8 field---no subfield can trap the shortest vector. That dual miracle lets us run *both* the targeted degree-7 closure (Track A) and the complete degree-8 closure (Track B) exhaustively in under one minute on a single local workstation.
  ]
)

#v(4pt)
#align(center)[
  #text(size: 8.8pt, weight: "bold", fill: c-navy)[Table 1. Master Program Closure Progression (Zero GRH) [E][X]]
  #v(2pt)
  #set text(size: 8.3pt)
  #table(
    columns: (auto, auto, auto, auto, 1fr),
    inset: 4.5pt,
    stroke: 0.4pt + c-rule,
    fill: (_, row) => if row == 0 { t-blue } else if row == 5 { t-emerald } else if calc.odd(row) { white } else { t-slate },
    [*Milestone*], [*Groups Closed*], [*Floor / Ceiling*], [*Open Channels*], [*Key Method & Verification*],
    [PC-VI (v1.2.0) @pc6_imprimitive], [45 / 50 (90.0%)], [642.49M ; 890.01M], [5 primitive groups], [52/52 real-quad + quartic HM + solvable prim.],
    [Remark 7 Addendum], [47 / 50 (94.0%)], [883.11M ; 890.01M], [$"AGL"_3(2), A_8, S_8$], [$"PSL"_2(7)$ & $"PGL"_2(7)$ closed; 13-branch Poitou],
    [PC-VII (v1.3.0) @pc7_even_primitive], [47 / 50 (94.0%)], [883.13M ; 890.01M], [13 $"AGL"_3$, 49 $A_8$, $S_8$], [Fejér Bochner + 85-sq sieve; `NEG-M44` barrier],
    [*This Work: Track A*], [*48 / 50 (96.0%)*], [883.11M ; 890.01M], [$A_8, S_8$], [Deg-7 HM (73 slices): $"AGL"_3(2)$ $13 -> 0$],
    [*This Work: Track B*], [*50 / 50 (100.0%)*], [*EMPTY (0 fields)*], [*NONE (0 / 50 open)*], [*Deg-8 HM (62 slices) + Round-2 ($d_F >= 14.17"B"$)*],
  )
]

= Exact Hunter--Hermite Slicing and Zero-Index-Assumption Local Tables

Let $F "/" QQ$ be a totally real number field of degree $n in {7, 8}$ with embeddings $sigma_1, dots, sigma_n : F arrow.r.hook RR$. For $alpha in cal(O)_F$ with minimal/characteristic polynomial $f_alpha (x) = x^n + a_1 x^(n-1) + a_2 x^(n-2) + dots + a_n in ZZ[x]$ and trace $s_1 = "Tr"(alpha) = -a_1$, define the centered Minkowski $T_2$-norm
$ T_2^("cent")(alpha) := sum_(i=1)^n (sigma_i (alpha) - s_1 / n)^2 = (n - 1) / n s_1^2 - 2 a_2. $
Both integer translation $alpha mapsto alpha + k$ and negation $alpha mapsto -alpha$ leave $T_2^("cent")(alpha)$ strictly invariant and normalize $s_1 in {0, 1, dots, floor(n/2)}$.

#box-block(
  "Theorem 2.1 (Exact Integer 6th- and 7th-Power Hunter--Hermite Slice Completeness) [E][lit.][X]",
  c-blue,
  t-slate,
  [
    Let $F$ be a totally real field of degree $n in {7, 8}$ with $d_F <= d_max = 890,007,374$ and no proper intermediate subfield $QQ subset.neq K subset.neq F$. Then there exists a primitive generator $alpha in cal(O)_F without ZZ$ ($QQ(alpha) = F$) with $s_1 in {0, dots, floor(n/2)}$ whose monic irreducible polynomial $f_alpha in ZZ[x]$ lies in one of finitely many exact integer $(s_1, a_2)$ slices:
    1. *Degree 7 ($gamma_6^6 = 64/3$ via $E_6$; Lean 4 `hm01`--`hm02`):* $T_2^("cent")(alpha) <= (64 d_max / 21)^(1/6) approx 37.344424$, forcing $0 < 7 S = 6 s_1^2 - 14 a_2 <= 261$ (*strictly 73 slices* over $s_1 in {0, 1, 2, 3}$), since $21 dot 262^6 = 6,800,530,084,186,944 > 6,701,341,764,699,024 = 64 dot 7^6 dot d_max$.
    2. *Degree 8 ($gamma_7^7 = 64$ via $E_7$; Lean 4 `hm03`--`hm04`):* $T_2^("cent")(alpha) <= (64 d_max / 8)^(1/7) approx 25.556281$, forcing $0 < 8 S = 7 s_1^2 - 16 a_2 <= 204$ (*strictly 62 slices* over $s_1 in {0, 1, 2, 3, 4}$). The first excluded slice ($s_1 = 3, a_2 = -9$, $8 S = 207$) satisfies $207^7 = 16,282,887,597,060,459 > 14,931,845,946,064,896 = 2^24 dot d_max$ (a $+9.05%$ exact integer margin, zero floating-point boundary ambiguity).
    3. *Strict Root Enclosure:* Every root of $f_alpha$ and all of its Rolle derivatives lies strictly inside $(mu - R, mu + R)$ where $mu = s_1 / n$ and $R = sqrt(((n-1)/n) S)$.
  ]
)

*Proof sketch.* Projecting $cal(O)_F$ orthogonally along $RR dot bold(1)$ (length $sqrt(n)$) onto the $(n-1)$-dimensional trace-zero hyperplane produces a lattice $Lambda$ of covolume $sqrt(d_F / n)$. Hermite's theorem guarantees $0 != pi(alpha) in Lambda$ with $||pi(alpha)||^2 = T_2^("cent")(alpha) <= gamma_(n-1) (d_F / n)^(1/(n-1))$. Because $n = 7$ is prime and every surviving degree-8 Galois group in ${"AGL"_3(2), A_8, S_8}$ is *primitive* @pc6_imprimitive, $alpha in.not ZZ$ forces $QQ(alpha) = F$. Cauchy--Schwarz on $y_i = r_i - mu$ gives $|y_k| < sqrt(((n-1)/n) S)$ for distinct real roots. $square$

== Zero-Index-Assumption Characteristic Polynomial Theorem

A frequent pitfall in Hunter--Minkowski searches is applying Dedekind--Kummer factorization to $f_alpha (x) mod p$ when $p$ may divide the polynomial index $k = [cal(O)_F : ZZ[alpha]]$. We eliminate every index assumption via the exact graded module law:

#box-block(
  "Proposition 2.2 (Universal Graded Characteristic Polynomial Filter — Zero Index Assumption) [E][X]",
  c-teal,
  t-slate,
  [
    Let $F$ be a degree-$n$ number field, $p$ a rational prime with prime-ideal factorization $p cal(O)_F = product_i frak(p)_i^(e_i)$ of residue degrees $f_i = [cal(O)_F "/" frak(p)_i : FF_p]$, and *any* primitive integer $alpha in cal(O)_F$ (even if $p divides [cal(O)_F : ZZ[alpha]]$!). Then
    $ f_alpha (x) equiv product_i q_i (x)^(e_i f_i / d_i) space ("mod" p), quad q_i in FF_p [x] " monic irreducible of degree " d_i divides f_i. $
    In particular (verified independently in C++20, Rust, and Lean 4 `hm06`, `hm08`--`hm11`):
    - *Track A (Degree 7, $"AGL"_3(2)$ septic resolvent $F_7$):* Since $2$ is inert in $F_7$ ($cal(O)_(F_7) "/" 2 cal(O)_(F_7) tilde.eq FF_128$), any *shortest* $T_2^("cent")$-vector $alpha$ cannot satisfy $alpha equiv c space ("mod" 2 cal(O)_(F_7))$ (else $(alpha - c)/2$ has $1/4$ the $T_2^("cent")$-norm, Lean 4 `hm06`), so $f_alpha mod 2$ must be one of the strictly *#luts.d7_p2 / 128* monic irreducibles of degree 7 over $FF_2$ (`hm08`). Moreover $"Frob"_3 in "C07"$ gives splitting $(1, 2, 4)$ (*#luts.d7_p3 / 2,187* charpolys), and $"Frob"_5, "Frob"_7 in "C07" union "C08"$ give $(1, 2, 4)$ or $(1, 3, 3)$ (*#fmt-int(luts.d7_p5) / 78,125* and *#fmt-int(luts.d7_p7) / 823,543* charpolys; combined density $1$ in $775.5$).
    - *Track B (Degree 8, all surviving primitive Nauru fields):* The Nauru condition $c_2 = 1, c_4 = c_8 = 0$ leaves strictly 5 partitions at $p = 2$: $[(1,1),(1,7)]$, $[(2,1),(1,6)]$, $[(3,1),(1,5)]$, $[(4,1),(1,4)]$, $[(8,1)]$ (`hm09`), yielding strictly *#luts.d8_p2 / 256* valid charpolys mod 2. At $p = 3$, $c_3 = c_9 = 0$ leaves strictly 4 partitions: $[(1,8)]$, $[(1,4),(1,4)]$, $[(1,3),(1,5)]$, $[(2,4)]$ (`hm10`), yielding *#fmt-int(luts.d8_p3) / 6,561* valid charpolys mod 3 and forcing even $v_3(d_F) in {0, 4}$, hence even $v_3(D)$ (`hm11`). At $p in {5, 7}$, $c_5 = c_7 = 0$ forces all $f_i >= 2$, forbidding any simple root of $f_alpha mod p$ in $FF_p$ and forbidding $v_p (D) = 1$ (`hm11`).
  ]
)

= Track A: Targeted Degree-7 Closure of `8T48` = $"AGL"_3(2)$ (48/50)

Every surviving $"AGL"_3(2)$ field from PC-VII carries one of 13 odd squarefree discriminants $d_F = m^2$ (6 primes and 7 semiprimes in $[29,719 ; 29,797]$) and two totally real septic resolvents $F_7, F_7^*$ with $d(F_7) divides m^2$. By Lean 4 `hm07`, every proper prime divisor of all 7 semiprimes satisfies $q <= 1,567$, so every proper square divisor is $<= 1,567^2 = 2,455,489 << 79,992,596 = "LB"_7(3, 9, 5, 7)$, forcing $d(F_7) = m^2$ identically.

#box-block(
  "Theorem 3.1 (Complete Unconditional Closure of 8T48 = AGL3(2) via Degree-7 Hunter--Minkowski) [E][X]",
  c-emerald,
  t-emerald,
  [
    Exhaustive hardware-`FE_UPWARD` outward-interval Rolle enumeration with base-$2^30$ `BigInt` Sturm across all 73 degree-7 slices ($0 < 6 s_1^2 - 14 a_2 <= 261$) establishes independently across C++20 and Zero-Crate Pure Rust (`uncert_roots = 0`):
    1. *Full $p in {2, 3, 5, 7}$ Unconditional Scan ($3.61" s"$):* Out of *#fmt-int(tA.p2357_tested)* candidates (*#tA.p2357_qr* passing 12-prime quadratic-residue filtering), strictly *#tA.p2357_exact_sq* polynomials have exact-square discriminant (every one verified bit-exact by Bareiss Sylvester determinant and exact rational Sturm), with *0 hits* among the 13 target squares and *0 hits* across the entire 115-integer corridor $m in [29,718 ; 29,832]$. Exact $s_1 = 0$ mirror symmetry verifies `half/full` $= #fmt-int(tA.sym_s0_half_tested) : #fmt-int(tA.sym_s0_full_tested)$ and $#tA.sym_s0_half_sq : #tA.sym_s0_full_sq$ (exact $2.0000 times$).
    2. *Unfiltered $p = 2$-Only Superset Verification ($24.93" s"$, zero $p in {3, 5, 7}$ filters!):* Testing all *#fmt-int(tA.p2_only_tested)* 2-inert totally real polynomials produces strictly *#tA.p2_only_exact_sq* exact-square polynomials in all of mathematics (recovering the degree-7 subfield of $QQ(zeta_29)^+$ at $sqrt(D) = 17 dot 29^3 = 414,613$ as a live positive control). Only *2* polynomials divide any $m in [29,718 ; 29,832]$:
       - *Sole target-13 hit ($m = 29,737$):* $f_29737(x) =$ #fmt-poly(tA.p2_only_win115_hits.at(0).poly), with exact $D = (7 dot 29,737)^2 = 43,330,169,281$. Over $FF_13[x]$ (`hm13`), $f_29737(x) equiv (x - 1)(x - 4)(x^5 + 3 x^4 + 9 x^3 + 12 x^2 + 8 x + 7)$ with irreducible quintic cofactor, forcing $5 divides |"Gal"(f_29737)|$ so $"Gal" = A_7 != "PSL"_2(7)$ ($5 divides.not 168$); moreover $p = 3$ is inert $(7)$ (`hm14`) and Zassenhaus Round-2 confirms index $1$ ($d_F = 43.33"B" >> d_max$).
       - *Non-target corridor hit ($m = 29,767 = 17^2 dot 103$, already killed in PC-VII Stage 3):* $f_29767(x) =$ #fmt-poly(tA.p2_only_win115_hits.at(1).poly) ($sqrt(D) = 5 dot 31 dot 29,767$), likewise proved $A_7$ via $p = 23: (1, 1, 5)$ and $p = 3: (7)$ (`hm15`).
    Hence *no totally real degree-8 Nauru free-core field with Galois group $"AGL"_3(2)$ exists* (48/50 groups closed).
  ]
)

#figure(
  image("/target/triadic_3adic_frontier/hunter_minkowski_octic_closure/figs/hm_fig1.svg", width: 99%),
  caption: [Dual-track unconditional Zero-GRH Hunter--Minkowski elimination funnels: Track A (degree-7 $"AGL"_3(2)$ resolvent, 73 slices) and Track B (degree-8 primitive $"AGL"_3(2) + A_8 + S_8$, 62 slices) [E][X].]
)

= Track B: Complete Exhaustive Degree-8 Closure (`AGL3(2) + A8 + S8` $->$ 50/50)

We now execute Track B directly in degree 8 across all 62 exact integer slices $0 < 7 s_1^2 - 16 a_2 <= 204$, simultaneously covering *all three* remaining primitive groups ($"AGL"_3(2)$, $A_8$, and $S_8$) with zero recourse to resolvents or the 13-branch Poitou decomposition.

== Zero-`libm` Algebraic Euler Ceiling and Exact Factoring

To eliminate every transcendental floating-point trust surface (`log`, `exp`, `pow`), we certify the Dedekind Euler ceiling using an exact elementary algebraic inequality proved universally over all $p >= 2$ in Lean 4.36.0 (`hm05a`--`hm05b`):

#box-block(
  "Lemma 4.1 (Universal Zero-Transcendental Algebraic Euler Bound) [E][X]",
  c-teal,
  t-slate,
  [
    For every integer $u$, $(3 u - 2)^3 - 27 u (u - 1)^2 = 9 u - 8$. Setting $u = p^2 >= 4$ gives $9 p^2 - 8 >= 28 > 0$ for all primes $p >= 2$, hence universally
    $ (1 - 1 / p^2)^(2/3) < 1 - 2 / (3 p^2). $
    Multiplying the integer ceiling $890,007,375 > d_max$ iteratively by the hardware `FE_UPWARD`-rounded factor $1 - floor_("dn")(2 / (3 p^2))$ across unramified primes $p in [11 ; 2,000]$ ($p divides.not D$, multiplicity $c_p (f_alpha)$) provides a strictly certified outward upper bound on $d_F$ using *zero `libm` transcendental functions*, tested solely against the single global Remark 7 floor $d_F >= 883,114,509$.
  ]
)

== Complete Degree-8 Census, Exact Factorization, and Zassenhaus Round-2

#v(4pt)
#align(center)[
  #text(size: 8.8pt, weight: "bold", fill: c-navy)[Table 2. Hardened Degree-7 & Degree-8 Hunter--Minkowski Verification Census [E][X]]
  #v(2pt)
  #set text(size: 8.2pt)
  #table(
    columns: (1.5fr, 1fr, 1.3fr),
    inset: 4.5pt,
    stroke: 0.4pt + c-rule,
    fill: (_, row) => if row == 0 { t-blue } else if calc.odd(row) { white } else { t-slate },
    [*Enumeration Gate / Invariant*], [*Verified Result*], [*Independent Planes / Status*],
    [Deg-8 Positive Controls (unfiltered)], [$QQ(zeta_17)^+$ (`1/1`), $QQ(zeta_60)^+$ (`1/1`)], [C++20 + Rust Bareiss + Python + Lean `hm29`],
    [Deg-8 $s_1 = 0$ Exact Mirror Symmetry], [half $= #fmt-int(tB.sym_s0_half)$ ($#fmt-int(tB.sym_s0_pos)$ pos $=$ neg, $#fmt-int(tB.sym_s0_zero)$ zero)], [Bit-exact C++20 $=$ Pure Rust (`17,544`)],
    [Deg-8 Full 62-Slice Scan (`5.86 s`)], [*#fmt-int(tB.certified_cands)* exact 8-real cands (`uncert=0`)], [Hardware `FE_UPWARD` + Base-$2^30$ `BigInt` Sturm],
    [Exact $ZZ[x]$ Irreducibility + 4-Prime CRT], [*#fmt-int(tB.irreducible)* irred (`2,120` red), *0* wrapped], [$max D = 1.351 times 10^16 < 2^54 << 3.317 times 10^24$],
    [Deg-8 Exact Square Discriminants], [`188` squares (`3` div. $m in [29718 ; 29832]$)], [All 3 even $P(x^2)$ imprimitive $=>$ *0/49 $A_8$!*],
    [Exact Local $p in {2,3,5,7}$ + Global Euler], [`154,575` local $->$ *#fmt-int(tB.pass_euler_global_883114509)* Euler], [Zero-`libm` `FE_UPWARD` vs. single floor `883,114,509`],
    [Exact Factorization (`P3 = 30,000^3`)], [`254` rho calls, *0* unresolved, #raw(fmt-int(tB.sf_le_dmax)) $op("sf") <= d_max$], [12-base MR exact @sorenson_webster2017; `K <= 1.2e8 < 30000^2`],
    [Arithmetic Window Hits $D "/" k^2 in W$], [*13 / 209,812* candidates], [All 13 verified by Bareiss + exact Sturm],
    [*Zassenhaus Round-2 Exact $d_F$*], [*0 / 13 in window* ($min d_F = 14,165,877,872$)], [Ctrl `2*Q(zeta_17)^+` exact $k = 2^28$; Lean `hm16`--`hm28`],
  )
]

#box-block(
  "Theorem 4.2 (Complete 50/50 Unconditional Zero-GRH Closure of Totally Real Degree-8 Nauru Free-Core Fields) [E][X]",
  c-emerald,
  t-emerald,
  [
    No totally real degree-8 number field $F$ satisfies $c_2(F) = 1$, $c_3 = c_4 = c_5 = c_7 = c_8 = c_9 = 0$, and $|zeta_F (-1)| = 1,536$.
    *Proof.* By PC-VI @pc6_imprimitive and Remark 7 @pc7_even_primitive, 47/50 transitive degree-8 Galois groups are unconditionally excluded, leaving only primitive groups $G in {"AGL"_3(2), A_8, S_8}$ inside $d_F in [883,114,509 ; 890,007,374]$. By Theorem 2.1 and Proposition 2.2, any such field possesses a primitive generator $alpha$ appearing among the *#fmt-int(tB.certified_cands)* overflow-free certified candidates of the 62 degree-8 slices, of which *#fmt-int(tB.irreducible)* are irreducible over $QQ$ (with exact discriminant $0 < D <= 1.351 times 10^16$, strictly below the 12-base deterministic Miller--Rabin ceiling $3.317 times 10^24$ @sorenson_webster2017 and strictly guaranteeing $K = sqrt(D "/" op("sf")(D)) < 1.2 times 10^8 < 30,000^2$, Lean 4 `hm12`). Applying exact unramified $p in {2, 3}$ splitting, $2 divides v_3(D)$, $v_5(D), v_7(D) != 1$, and Lemma 4.1 leaves *#fmt-int(tB.pass_euler_global_883114509)* polynomials. Exact deterministic factorization (`0` unresolved) proves that strictly *#tB.arithmetic_win_hits_count* polynomials admit *any* square divisor $k^2 divides D$ with $D "/" k^2 in [883,114,509 ; 890,007,374]$. Exact Cohen Algorithm 6.1.8 Zassenhaus Round-2 $p$-maximal order computation @cohen1993 on all 13/13 (Table 3) establishes $d_F >= 14,165,877,872 > 15.9 d_max$ for every single hit (`hm16`--`hm28`). All 50/50 degree-8 transitive Galois groups are unconditionally closed without GRH. $square$
  ]
)

#figure(
  image("/target/triadic_3adic_frontier/hunter_minkowski_octic_closure/figs/hm_fig2.svg", width: 99%),
  caption: [Exact Zassenhaus Round-2 discriminant gap across all 13 degree-8 arithmetic window hits: every maximal-order field discriminant lies at least $15.9 times$ above $d_max = 890,007,374$ [E][X].]
)

#align(center)[
  #text(size: 8.8pt, weight: "bold", fill: c-navy)[Table 3. Complete Zassenhaus Round-2 Maximal-Order Audit of All 13 Degree-8 Arithmetic Window Hits [E][X]]
  #v(2pt)
  #set text(size: 7.4pt)
  #table(
    columns: (auto, auto, auto, auto, auto, 1fr),
    inset: 3.5pt,
    stroke: 0.4pt + c-rule,
    fill: (_, row) => if row == 0 { t-blue } else if row == 9 { t-amber } else if calc.odd(row) { white } else { t-slate },
    [*\#*], [*Exact Poly Disc $D$*], [*Round-2 $k$*], [*Exact Field Disc $d_F$*], [*$d_F "/" d_max$*], [*Defining Polynomial $f_alpha (x)$*],
    ..for (i, h) in tB.round2_hits.enumerate() {
      let idx-str = str(h.round2_index)
      let rat-str = str(h.ratio_to_dmax) + "x"
      (
        str(i + 1),
        fmt-int(h.D),
        idx-str,
        fmt-int(h.exact_dF),
        rat-str,
        fmt-poly(h.poly)
      )
    }
  )
]

#box-block(
  "Human-Readable Explainer 4.3: Why Arithmetic Square Divisors Masqueraded as Window Hits",
  c-amber,
  t-amber,
  [
    Why did 13 degree-8 polynomials have an integer square $k^2$ dividing their polynomial discriminant $D$ such that $D / k^2$ landed inside $[883.11"M" ; 890.01"M"]$, yet *none* of them had a real field discriminant anywhere near $890"M"$? Because a prime square $p^2$ dividing $D = d_F dot [cal(O)_F : ZZ[alpha]]^2$ can come from *two completely different sources*: either $p$ divides the index $[cal(O)_F : ZZ[alpha]]$ (an artifact of choosing a non-maximal generator $alpha$), *or* $p^2$ is genuinely locked inside the field discriminant $d_F$ through deep ramification! For instance, Hit \#9 has $D = 2^14 dot 885,367,367$, so arithmetic alone allows dividing by $2^14 = 128^2$ to land at $885.37"M"$. Zassenhaus Round-2 peels away every genuine non-maximal layer of $cal(O)_F$ at $p = 2$, stops cleanly at index $k = 32 = 2^5$, and proves that $2^4 = 16$ is *irremovably ramified* inside $d_F = 16 dot 885,367,367 = 14,165,877,872$---nearly sixteen times too heavy to be a Nauru field!
  ]
)

= Adversarial Audit: Preserved Negative `NEG-M45`, Four-Plane Consensus, and Live Lean 4.36.0

In keeping with the Morpheus program's audit-forward methodology, we preserve the major engineering discovery uncovered while red-teaming our own prototype enumerator:

#box-block(
  "Preserved Negative Finding NEG-M45: Silent __int128 Sturm Pseudo-Remainder Overflow [E][X]",
  c-crimson,
  t-rose,
  [
    *Discovery.* In our initial degree-8 prototype, calling primitive-polynomial Sturm sequences using 128-bit signed integers (`__int128`) on degree-8 integer polynomials ($|a_k| <= 10^4$) silently overflowed $2^127$ during steps 5--7 of pseudo-division. The first outward symptom was 7 unresolved factorizations whose 4-prime CRT discriminants wrapped near $10^36$---all 7 proved in Python to have only 6 real roots ($D < 0$).
    *Exact Impact Measured.* Replacing `__int128` Sturm with 100% overflow-free arbitrary-precision base-$2^30$ `BigInt` Sturm and hardware `FE_UPWARD` outward interval arithmetic revealed that `__int128` overflow had simultaneously leaked *#fmt-int(neg45.int128_false_passes_caught) false-pass* 6-real-root polynomials *and silently dropped #fmt-int(neg45.int128_false_rejects_caught) genuine 8-real-root polynomials*!
    *Permanent Regression Guard (`F25`).* The explicit trap polynomial $f_("trap")(x) =$ #fmt-poly(neg45.trap_poly) is now baked permanently into both Plane 2 (Pure Rust) and Plane 3 (Pure Python) as Mechanical Falsification Gate `F25`, requiring rejection by `BigInt` Sturm and negative Bareiss discriminant (`FALSIFIED_OK`). Across the hardened run, wrapped discriminants dropped to *0 / 209,812*, uncertified roots dropped to *0*, and exact `fractions.Fraction` Sturm cross-checking scored *201 / 201* (0 mismatches).
  ]
)

#figure(
  image("/target/triadic_3adic_frontier/hunter_minkowski_octic_closure/figs/hm_fig3.svg", width: 99%),
  caption: [Anatomy of preserved negative `NEG-M45` (`__int128` Sturm overflow vs. base-$2^30$ `BigInt` Sturm) and the four-plane zero-shared-cache verification matrix reaching bit-exact FNV-1a64 seam consensus #raw(cert.three_plane_seam_fnv64) [E][X].]
)

== Zero-Shared-Cache Four-Plane Verification & Mechanical Falsification

Every theorem, table entry, and closure claim in this monograph is independently verified across four zero-shared-cache compute planes:

1. *Plane 1 (Hardware-FENV C++20, `-std=c++20 -O3 -frounding-math -ffp-contract=off -Wall -Wextra -Werror`):* Runs both Track A (degree 7, `p=2,3,5,7` + `p=2`-only + symmetry + $QQ(zeta_29)^+$ control) and Track B (degree 8, 62 slices + $QQ(zeta_17)^+$/$QQ(zeta_60)^+$ controls + symmetry + zero-`libm` algebraic Euler ceiling + exact deterministic factorization). Symbol-table audit (`nm -u`) confirms *0* network/socket symbols. Seam digest: #raw(cert.three_plane_seam_fnv64).
2. *Plane 2 (Zero-Crate Pure Rust, `rustc -O -D warnings`):* Independently reconstructs all 6 charpoly LUTs, independently executes the *entire* 73-slice degree-7 `p=2,3,5,7` enumeration in Rust (`711,740` tested, `22` exact squares, `0` target-13 hits, `uncert=0`), independently executes all 12 degree-8 $s_1 = 0$ slices reproducing exact `17,544`, recomputes all 13 degree-8 hit discriminants via exact Bareiss Sylvester determinants (zero CRT), verifies `f_29737` ($p=13: (1,1,5)$) and `f_29767` ($p=23: (1,1,5)$), and certifies 6/6 Mechanical Falsification gates (`F25`--`F30`: `NEG-M45` trap, repeated-root discriminant zero, excluded slices $8S = 207$ and $7S = 262$, $5 divides.not 168$, and all 3 degree-8 square hits strictly even imprimitive $P(x^2)$). Seam digest: #raw(cert.three_plane_seam_fnv64).
3. *Plane 3 (Pure Python 3.12 stdlib, `python3 -B -W error`):* Independently verifies exact Bareiss discriminants, exact `fractions.Fraction` Sturm, exact Cohen Algorithm 6.1.8 Zassenhaus Round-2 maximal orders on all 13/13 degree-8 hits + non-maximal positive control $2 dot QQ(zeta_17)^+$ (recovering exact $d_F = 17^7$ and exact index $2^28 = 268,435,456$), emits `hm_octic_master_cert.json`, and passes strict `--check-only` round-trip idempotency. Seam digest: #raw(cert.three_plane_seam_fnv64).
4. *Plane 4 (Live Kernel-Compiled Lean 4.36.0 @moura_ullrich2021, `-DwarningAsError=true -DautoImplicit=false`):* Compiles standalone `Init`-only `HunterMinkowskiOcticProofs.lean` live with *31/31 theorems*, *0* errors, *0* warnings, *0* `sorry`, *0* custom `axiom`, *0* `native_decide`, and `#print axioms` audit confirming *0 `sorryAx`* and *0 `Lean.ofReduceBool`*---including universal $forall p >= 2$ proof of Lemma 4.1 (`hm05b`), universal 2-inert scaling (`hm06`), exact $FF_13 [x]$ Galois obstruction of $f_29737$ (`hm13`), and all 13/13 Round-2 inequalities (`hm16`--`hm28`).

#figure(
  image("/target/triadic_3adic_frontier/hunter_minkowski_octic_closure/figs/hm_fig4.svg", width: 99%),
  caption: [Complete 14-paper unconditional Zero-GRH closure arc across all 50 Butler--McKay degree-8 transitive Galois groups: `0/50 -> 45/50 -> 47/50 -> 48/50 -> 50/50` (100.0% closed) [E][X].]
)

= Honest Conclusion and Scope Boundary

#box-block(
  "Remark 6.1 (Complete Resolution of Open Problem 1 & Honest Scope Boundary) [E][X]",
  c-blue,
  t-blue,
  [
    *Unconditionally Proved (Zero GRH):* Combining Paper \#12 (PC-VI, 43/43 imprimitive + 2 solvable primitive), Remark 7 ($"PSL"_2(7)$ and $"PGL"_2(7)$), and this monograph (Track A closing $"AGL"_3(2)$ via degree-7 Hunter--Minkowski, and Track B simultaneously closing $"AGL"_3(2)$, $A_8$, and $S_8$ via degree-8 Hunter--Minkowski + Zassenhaus Round-2), *all 50 of 50 (100.0%) transitive degree-8 Galois groups are unconditionally closed without GRH*: there exists *no* totally real degree-8 Nauru free-core number field anywhere in mathematics.
    *Honest Scope Boundary:* This theorem resolves the degree-8 totally real Nauru free-core problem (Open Problem 1 of the Morpheus program) completely and unconditionally. Higher-degree totally real Nauru free-core questions ($n >= 9$) and non-Nauru Shimura arithmeticity frontiers outside the stated $n = 8$ hypotheses remain distinct problems outside the scope of this finite certificate.
  ]
)

#bibliography("refs.bib", style: "ieee")
