// Deterministic Typst companion for Paper #17: Analytical, Spectral, and Foundational Structure of the Incompressible Navier--Stokes Equations (v1.9.4)
// Zero SVG, zero unsafe eval/plugin/read-outside-tree directives.
#set document(
  title: "Analytical, Spectral, and Foundational Structure of the Incompressible Navier--Stokes Equations",
  author: "Ergentics",
  date: datetime(year: 2026, month: 12, day: 14),
)
#set page(paper: "a4", margin: 2.3cm, numbering: "1")
#set text(size: 10.5pt)

= Analytical, Spectral, and Foundational Structure of the Incompressible Navier--Stokes Equations

*Author:* Ergentics #h(1em) *Date:* 2026-12-14 #h(1em) *Release:* `v1.9.4` (Paper #17, `hexagon:2612.01910v1`)

== Abstract

We synthesize the analytical, spectral, geometric, harmonic-analytic, and foundational architecture of the incompressible Navier--Stokes equations from 1822 through 2026. Enforcing a strict Certificate-Regime Firewall between linear Schur semigroup stability, supercritical Galerkin enclosures, and the open arbitrary-data regularity frontier, we establish exact discrete Arakawa energy--enstrophy conservation for continuous-time ODE and Crank--Nicolson evolution, Lei--Lin critical Wiener-algebra global mild existence and uniqueness in $chi^(-1)(TT^3)$, operator-level Marcinkiewicz $L^(3/2)(mu)$ real interpolation ($theta = 1/3$, $2.1 C_1 + 4.2 C_2$), first-principles curved Navier-slip Weingarten geometry on $C^2$ level sets, sharp 3D strain ($sqrt(2/3)$), Constantin--Fefferman $(1/2) sin phi$ depletion, $3 times 3$ Okubo--Weiss trace, and complete $3 times 3$ pressure-Hessian kernel $K_(i j)$ ceilings (harmonicity, divergence-freeness, sharp gradient $9/2$, parametric finite-chord Hoermander constants $21$ off-diagonal and $28$ diagonal at $alpha = 1/2$, Frobenius Hessian $(3/2) sqrt(218)$, and radial operator $18$), calibrated along a ten-rung Reverse Mathematics ladder with choice-free Aczel ZF foundations.

All core results are independently verified across compiled and formal planes with zero Python in the verification core: seventeen universally quantified choice-free theorems in pure Lean 4.36.0 (zero Mathlib, strictly `propext`/`Quot.sound`, zero `Classical.choice`, zero `sorryAx`), twelve universally quantified Mathlib4 v4.36.0 PDE, Calderon--Zygmund, geometric, and interpolation theorems (zero `sorryAx`, 3-kernel `lake comparator`, hardened Gate F8 MetaM purity), zero-crate Rust Edition 2024 (including a live $32^3$ Leray-projected Rogallo IF-RK4 Taylor--Green DNS reproducing $Z(4.20) = 0.635960$), dual-compiler freestanding C++20 (`g++` and `clang++` with `<cfenv>` outward intervals and ELF64 PIE/NX/Full-RELRO hardening), strict-memory-safety Swift 6.4, and arbitrary-precision Java 21 (`StrictMath` and `BigInteger`).

== Independent Formal & Multi-Language Verification Summary

#table(
  columns: 4,
  [*Plane*], [*Artifact*], [*Scope Verified*], [*Receipt*],
  [Pure Lean 4.36.0], [`lean/NavierStokesStructure.lean`], [17/17 universal theorems, 0 Mathlib, `propext`/`Quot.sound` only, 0 `Classical.choice`], [17 `#print axioms`],
  [Mathlib4 v4.36.0], [`formalization/Solution.lean`], [12/12 PDE/CZ/geometry/interpolation theorems, 0 `sorryAx`, Gate F8 clean], [3-kernel comparator],
  [Rust Ed. 2024], [`rust/src/main.rs`], [`forbid(unsafe_code)`, 12/12 falsifiers, live $32^3$ DNS], [`0x24a24a459bf67418`],
  [Freestanding C++20], [`cpp/fenv_oracle.cpp`], [`g++` = `clang++` = ASan+UBSan, `<cfenv>`, PIE/NX/RELRO hardened], [`0xf74857c2c4ac71cb`],
  [Pure Swift 6.4], [`swift/navier_stokes_verify.swift`], [`-strict-memory-safety -Werror`, 16-anchor correspondence], [`0x24a24a459bf67418`],
  [Pure Java 21], [`java/.../NavierStokesVerify.java`], [`StrictMath` + `BigInteger`, 16-anchor correspondence], [`0xf74857c2c4ac71cb`],
)

== Cleanroom Intake Errata Repaired (`NEG-NS1`--`NEG-NS11`)

- Sharp $K_(12)$ finite-chord ceiling repaired from Round-1 sample underestimate $4.626140$ to the proved global uniform constant $C_H = 21$ (attained at $r_0 = (1,1,0)/sqrt(2), h = r_0 / 2$).
- Exact $|\nabla K_(12)|^2$ denominator corrected from $r^8$ to $r^(12)$ (consistent with $9/2 dot r^(-4)$ scaling).
- Curved Navier-slip Weingarten identity repaired to restore $(omega times n)_tau$ in $2 (S u dot n)_tau = (omega times n)_tau - 2 cal(W) u_tau$.
- Marcinkiewicz layer-cake exponents and sharp linear majorant $2.1 C_1 + 4.2 C_2$ proved constructively in Lean 4 (refuting $2 C_1 + 4 C_2$ at $C_1 = C_2 = 1$).
- Bibliography corrected (`guillodsverak2023` Issue 2 -> Issue 3) and expanded to 64 pure-ASCII references through 2026.
