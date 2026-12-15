# Triaxial Small-Body Proximity Operations, Extended-Body CRTBP Invariant Manifolds, and Bennu Touch-and-Go Guidance

**Author:** Ergentics
**Date:** December 2026
**MSC 2020:** Primary 70F07, 70F15; Secondary 37N05, 70K20, 70Q05
**Keywords:** triaxial asteroid dynamics, tether fault detection and isolation, circular restricted three-body problem, Halo orbits, Floquet station-keeping, OSIRIS-REx Touch-and-Go

---

## Abstract

We establish six analytical, numerical, and formally verified results spanning triaxial small-body proximity dynamics, extended-body circular restricted three-body problem (CRTBP) invariant manifolds, and fluidized regolith Touch-and-Go (TAG) guidance. First, retaining equatorial oblateness $-J_2/2$ alongside $+3C_{22}$ halves asteroid (101955) Bennu's net second-degree equatorial coupling to $+0.00865$, yielding $\Delta a = 7.913 \times 10^{-7}\text{ m/s}^2$ ($7.86\times$ solar radiation pressure) at $R = 600\text{ m}$ and exact SRP crossover at $R_{\mathrm{eq}} = 997.0\text{ m}$. Second, we prove a closed-form barycentric tether inertia law showing that retracting healthy arms by $10\%$ after a winch jam spins the spacecraft up and increases jammed-arm tension by $+28.1\%$, whereas extending healthy arms by $10\%$ reduces jammed-arm tension by $-21.0\%$. Third, we separate active isotropic $L_4$ stabilization ($\mu_R(0.02) = 0.0515459$, $+33.81\%$, requiring $\epsilon \ge 0.04195$) from passive $11:1$ quadrupole anisotropy and verify a 4th-order symplectic Figure-8 benchmark. Fourth, Laplace tracelessness at collinear $L_2$ couples planar and vertical modes; a transverse $y$-aligned triad at Didymos–Dimorphos $L_2$ closes the planar–vertical frequency gap at $L_y^* = 40.44\text{ m}$ with $107.0\text{ m}$ surface clearance. Fifth, a 42-ODE Earth–Moon $L_2$ Halo monodromy analysis ($\lambda_u = 746.72$) shows that $\tau = 0$ unstable-manifold departure impacts the Moon ($r_p = 993.8\text{ km}$), identifies a non-impacting lunar-capture branch at $\tau = 0.750$ ($+327.2\text{ km}$ altitude), and achieves $8{,}814\times$ Floquet station-keeping suppression ($2.95\text{ m/s}$). Sixth, Bennu TAG modeling under fluidized regolith ($500$–$700\text{ kg/m}^3$) with $1/r^2$ gravity and $15.7\%$ centrifugal relief gives $18.81\text{ m}$ Coriolis drift and $18.24\text{ cm}$ nominal sinkage ($200/200$ safe Monte Carlo trials).

---

## 1. Corrected Bennu Triaxial Potential and Theorem G2 Winch FDIR

- **Equatorial Potential:** Retaining $-J_2/2 = -0.00875$ alongside $+3C_{22} = +0.0174$ halves Bennu's net second-degree equatorial coupling to $+0.00865 = 173/20000$ (`bennu_equatorial_net_coupling`). At $R = 600\text{ m}$ ($L = 100\text{ m}$ collinear triad), $\Delta a = 7.9130\times 10^{-7}\text{ m/s}^2$ ($7.858\times$ 1 AU SRP), with exact SRP crossover at $R_{\mathrm{eq}} = 997.02\text{ m}$.
- **Theorem G2 (Post-Jam FDIR Tension Inversion):** Under conserved angular momentum about the shifting system barycenter ($c_x = \frac{1}{4} d L_0$),
  $$\frac{I_{\mathrm{cm}}(d)}{I_0} = 1 - \frac{4}{3}d + \frac{7}{12}d^2, \qquad \frac{T_3(d)}{T_0} = \left(1 - \frac{d}{4}\right)\!\left(\frac{I_0}{I_{\mathrm{cm}}(d)}\right)^2, \qquad \frac{T_{1,2}(d)}{T_0} = \left(1 - \frac{7d}{8}\right)\!\left(\frac{I_0}{I_{\mathrm{cm}}(d)}\right)^2.$$
  Retracting healthy arms ($d = +0.10$) spins the triad up and **overloads jammed Arm 3 by $+28.1\%$** ($T_3/T_0 = 1.2808$), whereas **extending** healthy arms ($d = -0.10$) provides **$-21.0\%$ relief** ($T_3/T_0 = 0.7899$). Formally certified in Lean 4.36.0 (`theorem_g2_barycentric_inertia`, `theorem_g2_inertia_strict_positivity`, `theorem_g2_jammed_tension_sign_inversion`, `theorem_g2_exact_ten_percent_certificates`).

## 2. Extended-Body CRTBP: $L_4$ Scale Audit, Figure-8, and Theorem G3

- **$L_4$ Routh Criticality & Passive vs. Active Curvature:** $\mu_R(0) = 0.0385209$, $\mu_R(0.02) = 0.051545865$ ($+33.81\%$), Gascheau Lyapunov exponent $\lambda = 12^{-1/4} = 0.537285$. Passive quadrupole curvature has $11:1$ anisotropy ($\delta U_{yy}/\delta U_{xx} = 11.0$), so isotropic $k_s = 0.02$ requires active modulation ($\epsilon_{\min} \ge 0.04195$). 4th-order symplectic Yoshida Figure-8 achieves 2-period closure $3.99\times 10^{-8}$, $\max|\Delta E| = 4.01\times 10^{-11}$, kick amplification $54.01\times$.
- **Theorem G3 (Coupled 3D $L_2$ Multipole Gap Closure):** Laplace tracelessness ($\nabla^2 \delta U = 0$, `theorem_g3_laplace_tracelessness`) forbids decoupled vertical stiffness. At Earth–Moon $L_2$, only $y$-aligned ($-2.3748\,\epsilon^2$) and $xy$-equilateral ($-1.1473\,\epsilon^2$) triads shrink the Halo gap. At Didymos–Dimorphos $L_2$ ($\mu = 0.0091$), a $y$-aligned triad closes the gap at $L_y^* = 40.44\text{ m}$ with $107.0\text{ m}$ surface clearance (vs. $52.5\text{ m}$ for a $50\text{ m}$ $x$-boom).

## 3. Open 42-ODE Earth–Moon $L_2$ Halo, Safe $W^u$ Branch, and Floquet Control

- Periodic northern $L_2$ Halo orbit closure $1.63\times 10^{-8}$, symplectic monodromy residual $\le 6.77\times 10^{-10}$, $\lambda_u = 746.7213$, $\nu_1 = 373.3613$, $\nu_2 = 0.840930$, winding $32.76^\circ/\text{orbit}$.
- $\tau = 0$ unstable-manifold departure impacts the Moon ($r_p = 993.8\text{ km} < 1{,}737.4\text{ km}$); phase-scanning uncovers a safe elevated lunar-capture branch at $\tau = 0.750$ ($r_p = 2{,}064.6\text{ km}$, $+327.2\text{ km}$ altitude in $18.10\text{ days}$).
- Floquet station-keeping holds 6-orbit peak position error to $169.9\text{ km}$ for $\Delta v = 2.95\text{ m/s}$ vs. $1.498\times 10^6\text{ km}$ 3-orbit free drift ($8{,}814\times$ suppression).

## 4. Bennu Touch-and-Go Fluidized Regolith Guidance & Keyed Monte Carlo

- Full $1/r^2$ gravity plus $15.71\%$ equatorial centrifugal relief increases Coriolis drift from $15.99\text{ m}$ to $18.81\text{ m}$ ($+17.6\%$).
- Fluidized OSIRIS-REx regolith ($\rho = 500$–$700\text{ kg/m}^3$, $A_h = 28.274\text{ m}^2$, $C_D = 1.60$) yields $18.24\text{ cm}$ nominal sinkage at $600\text{ kg/m}^3$ ($16.53$–$20.42\text{ cm}$ across the band) vs. $11.58\text{ cm}$ at bulk $1{,}190\text{ kg/m}^3$.
- Keyed 200-trial `SplitMix64` MC (`seed = 0x484f52495a5f5032`): `200/200` safe, median `18.21 cm`, p95 `21.86 cm`, p95 lateral error `0.905 m`, bit-exact cross-language digest `0xaa33ca849e87e22b`.

## 5. Four-Plane Zero-Waiver Verification Summary

| Plane | Artifact | Scope Verified | Receipt / Literal Axioms |
|---|---|---|---|
| Rust Ed. 2024 | [`rust/src/lib.rs`](rust/src/lib.rs) | `6/6` gates (`D1`–`D4`, `R1`, `P1`) | `#![forbid(unsafe_code)]`, `xor=0xc1c0b7e080be0239`, `fnv=0x521cd92803274b72` |
| C++20 `FENV` | [`cpp/fenv_oracle.cpp`](cpp/fenv_oracle.cpp) | `5/5` outward intervals + MC | `g++` = `clang++` = `ASan+UBSan`, `0` banned ELF64 symbols, 0-bit seam |
| Lean 4.36.0 | [`lean/HS2SmallBodyCRTBP.lean`](lean/HS2SmallBodyCRTBP.lean) | `12/12` zero-Mathlib theorems | Literal `#print axioms`: `[]` / `[propext]` / `[propext, Classical.choice, Quot.sound]`, `0 sorryAx` |
| Python 3.12 | [`code/piece2_sim.py`](code/piece2_sim.py) | `6/6` differential oracle | `MC200` `0xaa33ca849e87e22b`, `data/MANIFEST.sha256` |

## 6. Five Open Research Frontiers (2026)

1. **Post-DART full two-body tumbling:** How Dimorphos's excited non-principal-axis spin shifts the $L_2$ transverse gap-closing span $L_y^*$ (ESA Hera late-2026 arrival).
2. **Elastic winch-jam transients:** How longitudinal tether elasticity and slack-snap waves modify the rigid-arm Theorem G2 $+28.1\%$ overload bound.
3. **Ephemeris & ER3BP $W^u$ corridors:** How solar gravity (HR4BP) shifts the safe $\tau = 0.750$ lunar-capture corridor and Floquet $\Delta v$ floor.
4. **Granular DEM regolith contact:** How boulder-scale contacts and inter-body transport rays modify continuum quadratic drag.
5. **Analytic ODE formalization:** Whether validated Taylor-model enclosures of the 42-ODE Halo monodromy matrix can be certified directly in Lean 4 / Mathlib4.

## Appendix A. Provenance, Attribution, and Reproducibility Statement

**Sole human author:** Ergentics. Research synthesis, multi-plane computational and formal verification, and manuscript preparation were assisted by Gemini 4 Neon (`[G4N]`) under the open-source Morpheus verification workflow. Reconciles and supersedes clean-room working papers `WP 032` and `WP 033` across four independent zero-waiver planes (`38` verified references spanning `1843–2026`). Code is released under `MIT OR Apache-2.0`; the manuscript and calibration records are released under `CC BY 4.0`.
