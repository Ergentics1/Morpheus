// SPDX-License-Identifier: CC-BY-4.0
// Deterministic Typst companion for Horizon Synthesis Piece II (HS-II)
#set document(
  title: "Triaxial Small-Body Proximity Operations, Extended-Body CRTBP Invariant Manifolds, and Bennu Touch-and-Go Guidance",
  author: "Ergentics",
)
#set page(paper: "us-letter", margin: (x: 2.15cm, y: 2.05cm))
#set text(font: "New Computer Modern", size: 10.5pt)
#set heading(numbering: "1.1")

#align(center)[
  #text(size: 14pt, weight: "bold")[Triaxial Small-Body Proximity Operations, Extended-Body CRTBP Invariant Manifolds, and Bennu Touch-and-Go Guidance]
  #v(0.5em)
  Ergentics #h(1.5em) December 2026
]

#v(0.8em)
*Abstract.* We establish six analytical, numerical, and formally verified results spanning triaxial small-body proximity dynamics, extended-body circular restricted three-body problem (CRTBP) invariant manifolds, and fluidized regolith Touch-and-Go (TAG) guidance. Retaining equatorial oblateness $-J_2/2$ alongside $+3C_{22}$ halves asteroid (101955) Bennu's net equatorial coupling to $+0.00865$ ($R_{\mathrm{eq}} = 997.0\text{ m}$). Theorem G2 proves a closed-form barycentric tether inertia law ($I_{\mathrm{cm}}/I_0 = 1 - \frac{4}{3}d + \frac{7}{12}d^2$) showing that retracting healthy arms by $10\%$ after a winch jam increases jammed-arm tension by $+28.1\%$, whereas extending by $10\%$ reduces it by $-21.0\%$. Extended-body $L_4$ analysis separates active isotropic stabilization ($\mu_R(0.02) = 0.0515459$, $+33.81\%$) from passive $11:1$ quadrupole anisotropy. Theorem G3 resolves Laplace-coupled 3D $L_2$ multipoles, closing the Didymos--Dimorphos Halo frequency gap via a transverse $y$-aligned triad at $L_y^* = 40.44\text{ m}$ ($107.0\text{ m}$ altitude). A 42-ODE Earth--Moon $L_2$ Halo monodromy analysis ($\lambda_u = 746.72$) confirms $\tau = 0$ lunar impact ($993.8\text{ km}$), identifies a non-impacting $W^u$ capture branch at $\tau = 0.750$ ($+327.2\text{ km}$ altitude), and demonstrates $8{,}814\times$ Floquet station-keeping suppression ($2.95\text{ m/s}$). Fluidized Bennu TAG modeling ($500$--$700\text{ kg/m}^3$) yields $18.81\text{ m}$ Coriolis drift and $18.24\text{ cm}$ nominal sinkage ($200/200$ safe keyed Monte Carlo trials).

= Core Verified Results

1. *Bennu Equatorial Triaxial Potential:* $3 C_{22} - J_2/2 = +0.00865 = 173/20000$; $\Delta a(600\text{ m}) = 7.9130 \times 10^{-7}\text{ m/s}^2$ ($7.858\times$ SRP); exact SRP crossover $R_{\mathrm{eq}} = 997.02\text{ m}$.
2. *Theorem G2 (Post-Jam FDIR Tension Inversion):* Retracting ($d = +0.10$) yields $T_3/T_0 = 1.2808$ ($+28.1\%$ overload); extending ($d = -0.10$) yields $T_3/T_0 = 0.7899$ ($-21.0\%$ relief).
3. *Extended-Body $L_4$ & Yoshida-4 Figure-8:* $\mu_R(0.02) = 0.051545865$ ($+33.81\%$), Gascheau $\lambda = 12^{-1/4} = 0.537285$, passive $11:1$ anisotropy, Figure-8 2-period closure $3.99 \times 10^{-8}$.
4. *Theorem G3 (Coupled 3D $L_2$ Multipoles):* Earth--Moon $y$-aligned gap sensitivity $-2.3748\,\epsilon^2$; Didymos--Dimorphos $L_y^* = 40.44\text{ m}$ at $107.0\text{ m}$ clearance (vs. $52.5\text{ m}$ for $50\text{ m}$ $x$-boom).
5. *42-ODE Earth--Moon $L_2$ Halo & Floquet SK:* $\lambda_u = 746.7213$, symplectic residual $\le 6.77 \times 10^{-10}$, $\tau = 0$ impact ($993.8\text{ km}$), safe $\tau = 0.750$ capture ($r_p = 2{,}064.6\text{ km}$, $+327.2\text{ km}$ alt.), $8{,}814\times$ SK suppression ($2.95\text{ m/s}$).
6. *Bennu Fluidized TAG & Keyed MC200:* Full $1/r^2$ + $15.71\%$ centrifugal drift $18.81\text{ m}$; sinkage $18.24\text{ cm}$ at $600\text{ kg/m}^3$; $200/200$ safe (`0xaa33ca849e87e22b`).

= Four-Plane Zero-Waiver Verification

- *Rust Ed. 2024* (`rust/src/lib.rs`): 6/6 gates PASS, `#![forbid(unsafe_code)]`, cross-plane seam `xor=0xc1c0b7e080be0239`, `fnv=0x521cd92803274b72`.
- *Freestanding C++20* (`cpp/fenv_oracle.cpp`): 5/5 hardware-`<cfenv>` outward enclosures, `g++` = `clang++` = `ASan+UBSan`, 0 banned ELF64 symbols, 0-bit seam lock.
- *Pure Lean 4.36.0* (`lean/HS2SmallBodyCRTBP.lean`): 12/12 zero-Mathlib theorems (`0 sorryAx`, `0 Lean.ofReduceBool`, literal axioms `[]`, `[propext]`, `[propext, Classical.choice, Quot.sound]`).
- *Python 3.12* (`code/piece2_sim.py`): 6/6 differential oracle matching Rust/C++20 (`MC200` `0xaa33ca849e87e22b`).

= Open Research Frontiers (2026) & Provenance

Five open frontiers extend Sections 2--5 through 2026: (1) post-DART full two-body tumbling at Didymos--Dimorphos (ESA Hera late-2026 arrival), (2) elastic winch-jam transients, (3) ephemeris / HR4BP shifts of the safe $\tau = 0.750$ lunar-capture corridor, (4) granular DEM boulder-scale regolith contact, and (5) validated Taylor-model ODE formalization in Lean 4 / Mathlib4.

*Provenance:* Sole human author: Ergentics. Assisted by Gemini 4 Neon (`[G4N]`) under the open-source Morpheus verification workflow, reconciling `WP 032` and `WP 033` across 38 verified references (1843--2026). Code: `MIT OR Apache-2.0`; manuscript: `CC BY 4.0`.
