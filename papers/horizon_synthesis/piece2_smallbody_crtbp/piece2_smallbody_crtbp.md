# Triaxial Small-Body Gravity, Extended-Body CRTBP Equilibria, Cislunar Halo Manifolds, and Bennu Touch-and-Go Guidance

**Author:** Ashton Wilson (Ergentics, LLC)  
**Copyright:** © 2026 Ergentics, LLC. All rights reserved.  
**Date:** December 2026 (`v1.13.5` · [`hexagon:2612.02569`](https://hexagonmath.org/2612.02569) · [`10.5281/zenodo.25262946`](https://doi.org/10.5281/zenodo.25262946))  
**MSC 2020:** Primary 70F07, 70F15; Secondary 37N05, 70K20, 70Q05  
**Keywords:** triaxial asteroid dynamics, multi-tether barycentric recovery, circular restricted three-body problem, Halo orbits, Floquet station-keeping, OSIRIS-REx Touch-and-Go

---

## Abstract

We establish six closed-form and numerical results across triaxial small-body gravity, extended-body circular restricted three-body problem (CRTBP) equilibria, point-mass cislunar Halo manifolds, and Touch-and-Go (TAG) granular braking. First, on the equator ($P_2(0)=-1/2$, $P_{22}(0)=3$), oblateness $+J_2/2$ reinforces ellipticity $+3C_{22}$; Kaula-unnormalizing Bennu's radar-shape harmonics at $R_0=245.887\text{ m}$ ($J_2=0.039156$, $C_{22}=0.003756$) gives $c_{\mathrm{eq}}=+0.030846$, $100\text{ m}$ triad tidal contrast $\Delta a=8.345\times 10^{-7}\text{ m/s}^2$ at $600\text{ m}$ ($8.29\times$ solar radiation pressure), and crossover $R_{\mathrm{eq}}=1{,}001.7\text{ m}$ ($997.0\text{ m}$ monopole). Second, conserved angular momentum about a shifting four-body barycenter shows $10\%$ healthy-tether retraction after a winch jam overloads the jammed tether by $+28.1\%$, whereas $10\%$ extension gives $-21.0\%$ relief. Third, isotropic $L_4$ stiffness $k_s$ cancels $4k_s^2$ in $\Delta=1+16k_s-27\mu(1-\mu)$ ($\mu_R(0.02)=0.0515459$, $+33.81\%$), whereas every axis-aligned passive planar quadrupole destabilizes along $y$ ($\delta U_{yy}^{(2)}>0$), giving an $11:1$ diagonal ratio under equal moments ($J_{xx}=J_{yy}=J_0$). Fourth, solving $F_x=0$ at Didymos–Dimorphos $L_2$ closes the frequency gap for a transverse $y$-triad at $L_y^*=39.07\text{ m}$ ($103.8\text{ m}$ clearance). Fifth, point-mass 42-ODE Earth–Moon $L_2$ Halo monodromy ($\lambda_u=746.72$) contrasts $\tau=0$ lunar impact ($1{,}051.0\text{ km}$) with a non-impacting $\tau/T=0.750$ lunar flyby ($+330.1\text{ km}$ altitude, $C_J<C_{L_2}$, $\Delta v_{L_2}=11.43\text{ m/s}$ to close the $L_2$ portal) and $8{,}814\times$ Floquet suppression ($2.95\text{ m/s}$). Sixth, specializing the Poncelet–Clark–Behringer law $z_{\mathrm{stop}}\ln(1+2\chi)/(2\chi)$ to fluidized Bennu regolith ($\rho=600\text{ kg/m}^3$) yields $11.51\text{ cm}$ ($200/200$ safe trials) and $18.81\text{ m}$ Coriolis drift.

---

## 1. Triaxial Small-Body Gravity and Post-Jam Barycentric Tether Recovery

- **Equatorial Oblateness–Ellipticity Reinforcement & Kaula Conversion (Theorem 2.1, Worked Example 2.2):** Unnormalizing Scheeres et al.'s (2016, *Icarus* 276, Table 3, $R_0 = 245.887\text{ m}$) Kaula $4\pi$-normalized degree-2 harmonics ($\bar{C}_{20} = -0.017511$, $\bar{C}_{22} = +0.005819$) gives $J_2 = \sqrt{5}(0.017511) = 0.039156$ and $C_{22} = \sqrt{5/12}(0.005819) = 0.003756$, so $3C_{22} + J_2/2 = +0.011268 + 0.019578 = +0.030846$ (oblateness exceeds ellipticity by $+73.7\%$; post-arrival Scheeres et al. 2020, Table 1 yields $J_2(290\text{ m}) = 0.043069$, $J_2(245.887\text{ m}) = 0.059909$). Paired with $\mu_B = 4.892\text{ m}^3/\text{s}^2$ (Scheeres et al. 2019), at $R = 600\text{ m}$ ($L = 100\text{ m}$), $\beta_{\mathrm{eq}} = 0.015542$, $\Delta a_{\mathrm{mono}} = 7.9130\times 10^{-7}\text{ m/s}^2$ ($7.858\times$ SRP, $R_{\mathrm{eq,mono}} = 997.02\text{ m}$), and **$\Delta a_{\mathrm{full}} = 8.3448\times 10^{-7}\text{ m/s}^2$ ($8.287\times$ SRP, $R_{\mathrm{eq,full}} = 1{,}001.66\text{ m}$)**.
- **Post-Jam Four-Body Barycentric Tension Inversion (Theorem 2.3):** Under conserved angular momentum about the shifting four-body barycenter ($c_x = \frac{1}{4} d L_0$),
  $$\frac{I_{\mathrm{cm}}(d)}{I_0} = 1 - \frac{4}{3}d + \frac{7}{12}d^2, \qquad \frac{T_3(d)}{T_0} = \left(1 - \frac{d}{4}\right)\!\left(\frac{I_0}{I_{\mathrm{cm}}(d)}\right)^2, \qquad \frac{T_{1,2}(d)}{T_0} = \left(1 - \frac{7d}{8}\right)\!\left(\frac{I_0}{I_{\mathrm{cm}}(d)}\right)^2,$$
  with global sum-of-squares positivity $3(12 - 16d + 7d^2) = (6 - 4d)^2 + 5d^2 > 0$. Retracting ($d = +0.10$) **overloads jammed Arm 3 by $+28.1\%$** ($T_3/T_0 = 1.2808$), whereas **extending** ($d = -0.10$) provides **$-21.0\%$ relief** ($T_3/T_0 = 0.7899$).

## 2. Extended-Body CRTBP: $L_4$ Anisotropy and Collinear $L_2$ Equilibria

- **$L_4$ Exact Discriminant Cancellation & Axis-Aligned Passive Quadrupole (Theorems 3.1 & 3.2):** $\lambda^4 + (1+2k_s)\lambda^2 + [\frac{27}{4}\mu(1-\mu) - 3k_s + k_s^2] = 0$ cancels $4k_s^2$ identically in $\Delta(\mu, k_s) = 1 + 16k_s - 27\mu(1-\mu)$, giving $\mu_R(0) = 0.0385209$, $\mu_R(0.02) = 0.051545865$ ($+33.81\%$, active floor $\epsilon_{\min} \ge 0.04195$), and Gascheau $\lambda = 12^{-1/4} = 0.537285$. For every nontrivial axis-aligned planar quadrupole ($J_{xx}, J_{yy} \ge 0$, $J_{xy} = J_{zz} = 0$), $\delta U_{yy}^{(2)} = (123 J_{xx} + 9 J_{yy})/32 > 0$ (destabilizing), equalizing diagonals ($J_{yy}/J_{xx} = 39/19$) still yields destabilizing $+\frac{84}{19} J_{xx} > 0$, and equal in-plane moments ($J_{xx} = J_{yy} = J_0$) yield diagonal entries $(\frac{3}{8}, \frac{33}{8}, -\frac{9}{2})J_0$ ($11:1$ diagonal ratio) with off-diagonal $\delta U_{xy}^{(2)} = \frac{15\sqrt{3}}{8}(1 - 2\mu)J_0$. Fourth-order symplectic Yoshida Figure-8 achieves 2-period closure $3.99\times 10^{-8}$, $\max|\Delta E| = 4.01\times 10^{-11}$, kick amplification $54.01\times$.
- **Extended-Body Collinear $L_2$ Equilibrium & Harmonic Gap Closure (Theorem 3.4):** Enforcing radial equilibrium $F_x(x_{L_2}^0 + \Delta x_{L_2}; \epsilon) = 0$ preserves 3D Laplace tracelessness ($\Delta(\omega_{xy}^2 - \omega_z^2)/\epsilon^2 = -215.7252$ along $y$ at Earth–Moon $L_2$). At Didymos–Dimorphos $L_2$ ($\mu = 0.0091$), solving $F_x = 0$ and $\omega_{xy}^2 = \omega_z^2$ simultaneously gives **$L_y^* = 39.07\text{ m}$** ($d_{\mathrm{COM}} = 177.50\text{ m}$) with **$103.75\text{ m}$ tip-to-surface clearance** (vs. $62.13\text{ m}$ for a $50\text{ m}$ radial boom).

## 3. Point-Mass 42-ODE Earth–Moon $L_2$ Halo, $W^u$ Lunar Flyby, and Minimum-Norm Floquet Control

- Variational Hamiltonian symplecticity $A(H)^\top\Omega + \Omega A(H) = 0$ ($\forall H^\top = H$, Theorem 4.1); periodic northern $L_2$ Halo orbit closure $1.63\times 10^{-8}$, symplectic residual $\le 6.77\times 10^{-10}$, $\lambda_u = 746.7213$, $\nu_1 = 373.3613$, $\nu_2 = 0.840930$, winding $32.76^\circ/\text{orbit}$.
- Converged $W^u$ scan ($\Delta t = 5\times 10^{-4}\text{ TU}$, $\max|\Delta C_J| = 1.38\times 10^{-5}$): $\tau/T = 0$ impacts the Moon ($r_p = 1{,}051.0\text{ km} < 1{,}737.4\text{ km}$, $17.38\text{ d}$), whereas $\tau/T = 0.750$ achieves a **non-impacting close lunar flyby** at $r_p = 2{,}067.5\text{ km}$ ($+330.1\text{ km}$ altitude, $18.10\text{ d}$, Hill-sphere transit $[8.33, 20.17]\text{ d}$, $C_J = 3.12579 < C_{L_2} = 3.17216 < C_{L_1} = 3.18834$, osculating $e = 0.9283$). Retrograde perilune capture requires $\Delta v_{L_2} = 11.43\text{ m/s}$ ($L_2$ portal closure), $\Delta v_{L_1} = 15.43\text{ m/s}$ (both portals), or $\Delta v_{\mathrm{circ}} = 598.5\text{ m/s}$ (circularization).
- Pythagorean-optimal single-burn Floquet station-keeping holds 6-orbit peak position error to $169.9\text{ km}$ for $\Delta v = 2.95\text{ m/s}$ vs. $1.498\times 10^6\text{ km}$ 3-orbit free drift ($8{,}814\times$ suppression).

## 4. Bennu Touch-and-Go Fluidized Regolith Braking and Coriolis Descent

- Full $1/r^2$ gravity plus $15.71\%$ centrifugal relief increases eastward Coriolis drift from $15.99\text{ m}$ to $18.81\text{ m}$ ($+17.6\%$, Theorem 5.3).
- Specializing the Poncelet (1829) / Katsuragi & Durian (2007) / Clark & Behringer (2013, Eq. 11) stopping-depth law $z_{\mathrm{sink}}(\rho_{\mathrm{reg}}) = z_{\mathrm{stop}}\frac{\ln(1 + 2\chi)}{2\chi}$ (Proposition 5.1) gives **$11.51\text{ cm}$** at nominal fluidized $\rho = 600\text{ kg/m}^3$ ($10.34$–$13.05\text{ cm}$ across $500$–$700\text{ kg/m}^3$) vs. **$7.04\text{ cm}$** at bulk $1{,}190\text{ kg/m}^3$ ($1.05\times 10^{-12}\text{ m}$ RK4 agreement).
- 200-trial Monte Carlo dispersion: `200/200` safe touchdowns, median **$11.48\text{ cm}$**, 95th percentile **$13.63\text{ cm}$**, p95 lateral error $0.905\text{ m}$.

## 5. Self-Contained Closed-Form Formalization & Multi-Plane Verification (`v1.13.5`)

| Plane | Artifact | Scope Verified | Receipt / Literal Axioms |
|---|---|---|---|
| Pure Lean 4.36.0 | [`lean/HS2SmallBodyCRTBP/{CoreMechanics,ExtendedBodyTAG}.lean`](lean/HS2SmallBodyCRTBP/CoreMechanics.lean) | `12/12` self-contained closed-form theorems (`QVal`, Kaula integer bounds, `Vec2Sqrt3`, `PhaseIdx6`, `PolyZ`) | Literal `#print axioms`: `[propext, Quot.sound]` on all `12/12` theorems; `0 Classical.choice`, `0 sorryAx` |
| Rust Ed. 2024 | [`rust/src/lib.rs`](rust/src/lib.rs), [`rust/tests/verify_hs2.rs`](rust/tests/verify_hs2.rs) | `6/6` gates (`D1`–`D4`, `R1`, `P1`) + governing-equation differential tests | `#![forbid(unsafe_code)]`, `xor=0xc1c0b7e080be5a6d`, `fnv=0x5549ea51ea688ae2` |
| C++20 `FENV` | [`cpp/fenv_oracle.cpp`](cpp/fenv_oracle.cpp) | `5/5` outward hardware-`<cfenv>` intervals (incl. irrational Kaula `iv_sqrt_pos`) + `MC200` | `g++` = `clang++` = `ASan+UBSan`, `0` banned ELF64 symbols, 0-bit seam lock |
| Python 3.12 | [`code/piece2_sim.py`](code/piece2_sim.py) | `6/6` differential reference + converged `W^u` flyby + RK4 braking ODE (`1.05e-12 m`) | `MC200` `0xaa33ca849e87e22b`, `data/MANIFEST.sha256` |

## 6. Five Open Problems

1. **Post-DART full two-body tumbling:** How Dimorphos's excited non-principal-axis spin modulates the extended-body $L_2$ equilibrium span $L_y^* = 39.07\text{ m}$ (ESA Hera arrival).
2. **Elastic winch-jam wave transients:** How longitudinal tether elasticity and slack-snap waves modify the rigid-arm $+28.1\%$ barycentric overload bound.
3. **Bicircular four-body $W^u$ corridors:** How solar tidal forcing (HR4BP) shifts the non-impacting $\tau/T = 0.750$ lunar flyby corridor, perilune capture $\Delta v_{L_2}$, and Floquet budget.
4. **Discrete-element regolith contact:** How boulder-scale contacts and inter-body transport rays modify Poncelet–Clark–Behringer drag during multi-pad touchdown.
5. **Validated 42-ODE Halo enclosures:** Constructive real-analytic Taylor-model enclosures of the 42-ODE Halo monodromy matrix $M$.

## Acknowledgments

Ashton Wilson (Ergentics, LLC) is the sole author of this work. © 2026 Ergentics, LLC. All rights reserved. Formalization, literature verification, and manuscript preparation were assisted by Gemini 4 Neon, with all mathematical derivations, theorem statements, and numerical evaluations independently verified against their governing equations.
