// Deterministic Typst companion for Paper #16: Music in Numbers (Edition 2, v1.8.3)
// Zero SVG, zero unsafe eval/plugin/read-outside-tree directives.
#set document(
  title: "Music in Numbers: The Complete Mathematical and Scientific Biography of Srinivasa Ramanujan (1887--1920), Edition 2",
  author: "Ergentics",
  date: datetime(year: 2026, month: 12, day: 8),
)
#set page(paper: "a4", margin: 2.3cm, numbering: "1")
#set text(size: 10.5pt)

= Music in Numbers: The Complete Mathematical and Scientific Biography of Srinivasa Ramanujan (1887--1920), Edition 2

*Author:* Ergentics #h(1em) *Date:* 2026-12-08 #h(1em) *Preprint:* `hexagon:2612.00736v1` / `doi:10.5281/zenodo.24958640`

== Abstract

We present Edition 2 of _Music in Numbers: The Complete Mathematical and Scientific Biography of Srinivasa Ramanujan (1887--1920)_, tracing all thirty-seven published memoirs alongside the Kumbakonam notebooks, the 1913 Cambridge correspondence, and the 1920 deathbed letter and Lost Notebook across thirty-nine historical-mathematical capsules. Five instructive historical overgeneralizations are analyzed alongside their modern resolutions, and five classical unsolved problems touching his oeuvre---the Riemann Hypothesis, irrationality of Catalan's constant $G$, Lehmer's non-vanishing conjecture for $tau(n)$, arithmetic independence of Euler's constant $gamma$, and mock-modular black-hole microstate counting---are surveyed through contemporary literature up to 2026.

To pair historical scholarship with constructive rigor, we establish sixteen universally quantified theorems in Lean 4 (`v4.36.0`) with Mathlib4: quaternion norm multiplicativity, exact 5-adic descent for Dickson's quaternary form $(1, 2, 5, 5)$ and universal omission of $15$, Legendre's infinite three-square obstruction, Taxicab(2) leastness of $1729$, the Pascal--Bernoulli recurrence with odd-index vanishing and composite $B_20 / 20$ numerator refutation, complex Ramanujan-sum discrete orthogonality, Lubotzky--Phillips--Sarnak quaternion homomorphisms into $"GL"_2(ZZ / p ZZ)$, and Ramanujan's prime-exponent monotonicity law for highly composite numbers, complemented by independent numerical verification across Python, Rust, and C++20.

== Five Historical Errata & Five Open Frontiers (through 2026)

- *ERR-RAM-01 (`P00`):* Littlewood (1914) proved $pi(x) - "li"(x)$ changes sign infinitely often due to complex $zeta(s)$ zeros; RH remains `[OPEN]` (Robin 1984; Griffin--Ono--Rolen--Zagier 2019; Platt--Trudgian 2021).
- *ERR-RAM-02 (`P01`):* Universal Pascal--Bernoulli recurrence and $B_20 = -174611 / 330$ with $174611 = 283 dot 617$ refute primality of reduced $B_(2k) / (2k)$ numerators (`bernoulli_recurrence_odd_vanishing_and_p01_refutation`).
- *ERR-RAM-03 (`P20`):* Exact 5-adic descent proves $a^2 + 2b^2 + 5c^2 + 5d^2 != 15$ for all $(a, b, c, d) in ZZ^4$ (`quadform_1_2_5_5_mult5_iff`, `dickson_1_2_5_5_omits_15`).
- *ERR-RAM-04 (`P28`):* Chowla (1934) found $p(243) = 133978259344888 equiv 245 (mod 343)$, confirming Watson's $7^(floor((b+2)/2))$ law.
- *ERR-RAM-05 (`P36`):* Lehmer (1938) proved divergence of the unamended $"cosh"$ Circle-Method tail; Rademacher (1937) gave the exact convergent $"sinh"$ series.
- *Open Frontiers:* RH (`P00`/`P14`/`P15`), Catalan's $G notin QQ$ (`P07`, Rivoal--Zudilin 2003; Raayoni et al. 2021), Lehmer's $tau(n) != 0$ (`P18`, Derickx--van Hoeij--Zeng 2013; Balakrishnan--Craig--Ono 2022; Angdinata et al. 2026), Euler's $gamma notin QQ$ (`P19`, Lagarias 2013), and non-supersymmetric mock-modular black-hole horizons (`P38`, Dabholkar--Murthy--Zagier 2012; Bringmann--Folsom--Ono--Rolen 2017).

== Verification Summary

#table(
  columns: 4,
  [*Plane*], [*Artifact*], [*Scope Verified*], [*Receipt*],
  [Python 3.12], [`code/verify_ramanujan_music_in_numbers.py`], [Exact $tau(n)$, $p(n)$, HCNs, $c_q(n)$], [`0xe79e971501152376`],
  [Rust Ed. 2024], [`rust/src/main.rs`], [Zero-crate integer & modular suites], [`0x7bc4ce873268a76f`],
  [C++20 Interval], [`cpp/fenv_oracle.cpp`], [Outward-rounded $1/pi$ & $U_128$], [`0xe79e971501152376`],
  [Mathlib4 v4.36.0], [`formalization/Solution.lean`], [16/16 universal theorems, 0 `sorryAx`], [3-kernel `comparator`],
  [Constructive LCF], [`proofs/ramanujan_music_in_numbers.mph`], [16 rational & integer certificates], [`0x91f2b3d97bcab402`],
)
