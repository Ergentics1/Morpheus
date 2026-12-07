// Deterministic Typst companion for Paper #16: Music in Numbers
// Zero SVG, zero unsafe eval/plugin/read-outside-tree directives.
#set document(
  title: "Music in Numbers: Self-Contained Multi-Plane Verification and Formalization of Ramanujan's Core Identities and Five Quarantined Errata",
  author: "Ergentics",
  date: datetime(year: 2026, month: 12, day: 7),
)
#set page(paper: "a4", margin: 2.4cm, numbering: "1")
#set text(size: 10.5pt)

= Music in Numbers: Self-Contained Multi-Plane Verification and Formalization of Ramanujan's Core Identities and Five Quarantined Errata

*Author:* Ergentics #h(1em) *Date:* 2026-12-07 #h(1em) *Paper ID:* Morpheus Paper \#16

== Abstract

We present a self-contained, five-plane machine-checked verification and formalization of Srinivasa Ramanujan's core arithmetic identities alongside five classical historical errata (`ERR-RAM-01`--`ERR-RAM-05`). Independently of any external biographical prose or cached tables, we verify Ramanujan's highly composite number staircase up to $720720$, the discriminant congruence $tau(n) equiv sigma_11(n) (mod 691)$ and Deligne bound $|tau(p)| <= 2 p^(11/2)$, exact Parseval energy conservation for Ramanujan sums $c_d(n)$ on periodic lattices $L in {12, 24}$, MacMahon's benchmark $p(200) = 3972999029388$, Ramanujan's partition congruences modulo $5, 7, 11$, and outward hardware floating-point brackets on the $9801$ series for $1/pi$. All results are cross-checked across Python 3.12, zero-crate Rust Edition 2024, freestanding zero-heap C++20, zero-Mathlib Lean 4.36.0 (15 theorems, zero `sorryAx`, zero `Lean.ofReduceBool`), and the native Morpheus `.mph` LCF kernel (16 certificates), locked by a bit-exact `SplitMix64` seam (`xor=0xe79e971501152376`, `fnv=0x7bc4ce873268a76f`).

== Five Quarantined Historical Errata

- *ERR-RAM-01:* Littlewood (1914) proved $pi(x) - "li"(x)$ changes sign infinitely often, obstructing Ramanujan's 1913 zero-free prime-counting approximation.
- *ERR-RAM-02:* The numerator of $B_20$ is $174611 = 283 dot 617$ (composite, both factors proved prime in Lean 4.36.0).
- *ERR-RAM-03:* Dickson (1927) proved $a^2 + 2b^2 + 5c^2 + 5d^2 != 15$ for all $a, b, c, d in ZZ$, while representing $1..14$.
- *ERR-RAM-04:* Chowla (1934) showed $p(243) = 133978259344888 equiv 245 (mod 343)$ with $49 | p(243)$, motivating Watson's corrected $7^(floor((beta+2)/2))$ law.
- *ERR-RAM-05:* Frye (1988) $95800^4 + 217519^4 + 414560^4 = 422481^4$ and Lander--Parkin (1966) $27^5 + 84^5 + 110^5 + 133^5 = 144^5$ refute Euler's sum-of-powers conjecture.

== Five-Plane Verification Summary

#table(
  columns: 4,
  [*Plane*], [*Artifact*], [*Gates / Theorems*], [*Digest*],
  [Python 3.12], [`verify_ramanujan_music_in_numbers.py`], [9/9 (`D1-D7+R1+P1`)], [`xor=0xe79e971501152376`],
  [Rust Ed. 2024], [`rust/src/main.rs`], [7/7 suites, 0 crates], [`fnv=0x7bc4ce873268a76f`],
  [C++20 FENV], [`cpp/fenv_oracle.cpp`], [6/6, `g++`=`clang++`], [`xor=0xe79e971501152376`],
  [Lean 4.36.0], [`formalization/Solution.lean`], [15 theorems, 0 `sorryAx`], [0 `Lean.ofReduceBool`],
  [Morpheus `.mph`], [`proofs/ramanujan_music_in_numbers.mph`], [16 `L3_Kernel` certs], [`xor=0x91f2b3d97bcab402`],
)
