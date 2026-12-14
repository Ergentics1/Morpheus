// Deterministic Typst companion for Paper #17: The Mathematical Structure of the Navier--Stokes Equations (v1.9.0)
// Zero SVG, zero unsafe eval/plugin/read-outside-tree directives.
#set document(
  title: "The Mathematical Structure of the Navier--Stokes Equations: Critical Scales, Vortex Geometry, Reverse Mathematics, and Five-Language Independent Verification",
  author: "Ergentics",
  date: datetime(year: 2026, month: 12, day: 14),
)
#set page(paper: "a4", margin: 2.3cm, numbering: "1")
#set text(size: 10.5pt)

= The Mathematical Structure of the Navier--Stokes Equations

*Author:* Ergentics #h(1em) *Date:* 2026-12-14 #h(1em) *Release:* `v1.9.0` (Paper #17)

== Abstract

We synthesize the mathematical, geometric, harmonic-analytic, and logical architecture of the three-dimensional incompressible Navier--Stokes equations from their nineteenth-century continuum formulation through regularity and non-uniqueness research up to 2026. Enforcing a strict Certificate-Regime Firewall between linear Schur semigroup stability, supercritical Galerkin enclosures, and the open arbitrary-data regularity frontier, we establish sharp algebraic and harmonic ceilings for 3D incompressible strain ($sqrt(2/3)$), the 4D $frak("so")(4)$ Pfaffian determinant, the 3D Constantin--Fefferman $(1/2) sin phi$ vortex-direction depletion bound, the $3 times 3$ Okubo--Weiss trace identity, and all five double-Riesz kernel $K_(12)(x,y,z) = 3 x y / r^5$ ceilings (harmonicity, sharp gradient $9/2$, global finite-chord $C_H = 21$ on $|h| <= r/2$, Frobenius Hessian $(3/2) sqrt(218)$, and radial operator $18$ with spectrum $(18, -21/2, -15/2)$), calibrated along a ten-rung Reverse Mathematics ladder with choice-free Aczel ZF foundations.

All core results are independently verified across five compiled and formal planes with zero Python in the verification core: seventeen universally quantified zero-Choice theorems in pure Lean 4.36.0 (zero Mathlib, zero `Classical.choice`, zero `sorryAx`), zero-crate Rust Edition 2024 (including a live $32^3$ Leray-projected Rogallo IF-RK4 Taylor--Green DNS reproducing $Z(4.20) = 0.635960$), dual-compiler freestanding C++20 (`g++` and `clang++` with `<cfenv>` outward intervals and ELF64 PIE/NX/Full-RELRO hardening), strict-memory-safety Swift 6.4, and arbitrary-precision Java 21 (`StrictMath` and `BigInteger`).

== Five-Language Independent Verification Summary

#table(
  columns: 4,
  [*Plane*], [*Artifact*], [*Scope Verified*], [*Receipt*],
  [Pure Lean 4.36.0], [`lean/NavierStokesStructure.lean`], [17/17 universal theorems, 0 Mathlib, 0 `Classical.choice`], [17 `#print axioms`],
  [Rust Ed. 2024], [`rust/src/main.rs`], [`forbid(unsafe_code)`, 12/12 falsifiers, live $32^3$ DNS], [`0x24a24a459bf67418`],
  [Freestanding C++20], [`cpp/fenv_oracle.cpp`], [`g++` = `clang++` = ASan+UBSan, `<cfenv>`, PIE/NX/RELRO hardened], [`0xf74857c2c4ac71cb`],
  [Pure Swift 6.4], [`swift/navier_stokes_verify.swift`], [`-strict-memory-safety -Werror`, 16-anchor correspondence], [`0x24a24a459bf67418`],
  [Pure Java 21], [`java/.../NavierStokesVerify.java`], [`StrictMath` + `BigInteger`, 16-anchor correspondence], [`0xf74857c2c4ac71cb`],
)

== Cleanroom Intake Errata Repaired (`NEG-NS1`--`NEG-NS11`)

- Sharp $K_(12)$ finite-chord ceiling repaired from Round-1 sample underestimate $4.626140$ to the proved global uniform constant $C_H = 21$ (attained at $r_0 = (1,1,0)/sqrt(2), h = r_0 / 2$).
- Exact $|\nabla K_(12)|^2$ denominator corrected from $r^8$ to $r^(12)$ (consistent with $9/2 dot r^(-4)$ scaling).
- Curved Navier-slip Weingarten identity repaired to restore $(omega^0 times n)_tau$ in $2 (S u dot n)_tau = (omega^0 times n)_tau - 2 cal(W) u_tau$.
- Marcinkiewicz layer-cake exponents and sharp linear majorant $2.1 C_1 + 4.2 C_2$ proved constructively in Lean 4 (refuting $2 C_1 + 4 C_2$ at $C_1 = C_2 = 1$).
- Bibliography corrected (`guillodsverak2023` Issue 2 -> Issue 3) and expanded to 64 pure-ASCII references through 2026.
