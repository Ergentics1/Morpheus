# Triaxial Small-Body Proximity Operations, Extended-Body CRTBP Invariant Manifolds, and Bennu Touch-and-Go Guidance

**Author:** Ergentics  
**Date:** December 2026 (`v1.12.0` · [`hexagon:2612.02569`](https://hexagonmath.org/2612.02569) · [`10.5281/zenodo.25262946`](https://doi.org/10.5281/zenodo.25262946))  
**MSC 2020:** Primary 70F07, 70F15; Secondary 37N05, 70K20, 70Q05  
**Keywords:** triaxial asteroid dynamics, multi-tether barycentric recovery, circular restricted three-body problem, Halo orbits, Floquet station-keeping, OSIRIS-REx Touch-and-Go

---

## Abstract

We derive six closed-form and numerical results spanning triaxial small-body dynamics, extended-body circular restricted three-body problem (CRTBP) equilibria and invariant manifolds, and fluidized regolith Touch-and-Go (TAG) braking. First, on the equator ($P_2(0) = -1/2$, $P_{22}(0) = 3$), oblateness $+J_2/2$ reinforces ellipticity $+3C_{22}$ along the longest semi-axis, raising (101955) Bennu's second-degree equatorial coefficient by $+50.3\%$ to $3C_{22} + J_2/2 = +0.02615$; for a $100\text{ m}$ collinear triad at $R = 600\text{ m}$, triaxial tidal contrast reaches $\Delta a = 8.279 \times 10^{-7}\text{ m/s}^2$ ($8.22\times$ solar radiation pressure) with crossover at $R_{\mathrm{eq}} = 1{,}001.0\text{ m}$ ($997.0\text{ m}$ monopole). Second, conserved angular momentum about a shifting four-body barycenter shows that $10\%$ healthy-tether retraction after a winch jam overloads the jammed tether by $+28.1\%$, whereas $10\%$ extension relieves tension by $-21.0\%$. Third, isotropic $L_4$ stiffness $k_s$ cancels $4k_s^2$ identically in $\Delta = 1 + 16k_s - 27\mu(1-\mu)$ ($\mu_R(0.02) = 0.0515459$, $+33.81\%$), whereas passive rigid quadrupoles exhibit $11:1$ planar anisotropy. Fourth, solving the extended-body $L_2$ equilibrium $F_x = 0$ at Didymos–Dimorphos closes the frequency gap for a transverse $y$-triad at $L_y^* = 39.07\text{ m}$ with $103.8\text{ m}$ surface clearance. Fifth, 42-ODE Earth–Moon $L_2$ Halo monodromy ($\lambda_u = 746.72$) contrasts $\tau = 0$ lunar impact ($r_p = 993.8\text{ km}$) with safe $\tau/T = 0.750$ capture ($+327.2\text{ km}$) and $8{,}814\times$ Floquet station-keeping suppression ($2.95\text{ m/s}$). Sixth, integrating $dq/dz = -2a_{\mathrm{eff}} - 2kq$ ($q = v^2$) gives stopping depth $z_{\mathrm{stop}}\ln(1+2\chi)/(2\chi) = 11.51\text{ cm}$ at $\rho = 600\text{ kg/m}^3$ ($200/200$ safe trials) and $18.81\text{ m}$ Coriolis drift.

---

## 1. Triaxial Small-Body Gravity and Post-Jam Barycentric Tether Recovery

- **Equatorial Oblateness–Ellipticity Reinforcement (Theorem 2.1):** Evaluating $P_2(0) = -1/2$ and $P_{22}(0) = 3$ on the equator ($\phi = \lambda = 0$) gives $-J_2 P_2(0) + C_{22} P_{22}(0) = +J_2/2 + 3C_{22} = +0.00875 + 0.01740 = +0.02615 = 523/20000$ ($+50.3\%$ above $+3C_{22}$ alone). For a $100\text{ m}$ collinear triad at $R = 600\text{ m}$, $\beta_{\mathrm{eq}} = 0.013187$, monopole contrast is $\Delta a_{\mathrm{mono}} = 7.9130\times 10^{-7}\text{ m/s}^2$ ($7.858\times$ SRP, $R_{\mathrm{eq,mono}} = 997.02\text{ m}$), and full triaxial contrast is **$\Delta a_{\mathrm{full}} = 8.2794\times 10^{-7}\text{ m/s}^2$ ($8.222\times$ SRP, $R_{\mathrm{eq,full}} = 1{,}000.97\text{ m}$)**.
- **Post-Jam Four-Body Barycentric Tension Inversion (Theorem 2.3):** Under conserved angular momentum about the shifting four-body barycenter ($c_x = \frac{1}{4} d L_0$),
  $$\frac{I_{\mathrm{cm}}(d)}{I_0} = 1 - \frac{4}{3}d + \frac{7}{12}d^2, \qquad \frac{T_3(d)}{T_0} = \left(1 - \frac{d}{4}\right)\!\left(\frac{I_0}{I_{\mathrm{cm}}(d)}\right)^2, \qquad \frac{T_{1,2}(d)}{T_0} = \left(1 - \frac{7d}{8}\right)\!\left(\frac{I_0}{I_{\mathrm{cm}}(d)}\right)^2,$$
  with global sum-of-squares positivity $3(12 - 16d + 7d^2) = (6 - 4d)^2 + 5d^2 > 0$. Retracting healthy arms ($d = +0.10$) spins the triad up and **overloads jammed Arm 3 by $+28.1\%$** ($T_3/T_0 = 1.2808$), whereas **extending** healthy arms ($d = -0.10$) provides **$-21.0\%$ relief** ($T_3/T_0 = 0.7899$).

## 2. Extended-Body CRTBP: $L_4$ Anisotropy and Collinear $L_2$ Equilibria

- **$L_4$ Exact Discriminant Cancellation & Passive $11:1$ Anisotropy (Theorems 3.1 & 3.2):** $\lambda^4 + (1+2k_s)\lambda^2 + [\frac{27}{4}\mu(1-\mu) - 3k_s + k_s^2] = 0$ cancels $4k_s^2$ identically in $\Delta(\mu, k_s) = 1 + 16k_s - 27\mu(1-\mu)$, giving $\mu_R(0) = 0.0385209$, $\mu_R(0.02) = 0.051545865$ ($+33.81\%$, active modulation floor $\epsilon_{\min} \ge 0.04195$), and Gascheau exponent $\lambda = 12^{-1/4} = 0.537285$. Passive planar quadrupole curvature has $\mu$-independent $11:1$ anisotropy $(\frac{3}{8}, \frac{33}{8}, -\frac{9}{2})J_0$. Fourth-order symplectic Yoshida Figure-8 achieves 2-period closure $3.99\times 10^{-8}$, $\max|\Delta E| = 4.01\times 10^{-11}$, kick amplification $54.01\times$.
- **Extended-Body Collinear $L_2$ Equilibrium & Harmonic Gap Closure (Theorem 3.4):** Enforcing radial equilibrium $F_x(x_{L_2}^0 + \Delta x_{L_2}; \epsilon) = 0$ shifts $\Delta x_{L_2} = -\delta F_x/(1 + 2 c_2)$ while preserving 3D Laplace tracelessness $\Delta U_{xx}^{\mathrm{tot}} + \Delta U_{yy}^{\mathrm{tot}} + \Delta U_{zz}^{\mathrm{tot}} = 0$ (Earth–Moon $L_2$ sensitivities $\Delta(\omega_{xy}^2 - \omega_z^2)/\epsilon^2$: $+3.2609$ along $x$, **$-215.7252$ along $y$**, $+212.4642$ along $z$, $-106.2321$ planar equilateral). At Didymos–Dimorphos $L_2$ ($\mu = 0.0091$), solving $F_x = 0$ and $\omega_{xy}^2 = \omega_z^2$ simultaneously closes the frequency gap for a transverse $y$-triad at **$L_y^* = 39.07\text{ m}$** ($d_{\mathrm{COM}} = 177.50\text{ m}$) with **$103.75\text{ m}$ tip-to-surface clearance** (vs. $62.13\text{ m}$ for a $50\text{ m}$ radial boom at $d_{\mathrm{COM}} = 190.13\text{ m}$).

## 3. 42-ODE Earth–Moon $L_2$ Halo, Safe $W^u$ Capture, and Minimum-Norm Floquet Control

- Variational Hamiltonian symplecticity $A(H)^\top\Omega + \Omega A(H) = 0$ ($\forall H^\top = H$, Theorem 4.1); periodic northern $L_2$ Halo orbit closure $1.63\times 10^{-8}$, symplectic residual $\le 6.77\times 10^{-10}$, $\lambda_u = 746.7213$, $\nu_1 = 373.3613$, $\nu_2 = 0.840930$, winding $32.76^\circ/\text{orbit}$.
- $\tau/T = 0$ unstable-manifold departure impacts the Moon ($r_p = 993.8\text{ km} < 1{,}737.4\text{ km}$); phase-scanning uncovers a safe elevated lunar-capture branch at $\tau/T = 0.750$ ($r_p = 2{,}064.6\text{ km}$, $+327.2\text{ km}$ altitude in $18.10\text{ days}$).
- Pythagorean-optimal single-burn Floquet station-keeping holds 6-orbit peak position error to $169.9\text{ km}$ for $\Delta v = 2.95\text{ m/s}$ vs. $1.498\times 10^6\text{ km}$ 3-orbit free drift ($8{,}814\times$ suppression).

## 4. Bennu Touch-and-Go Fluidized Regolith Braking and Coriolis Descent

- Full $1/r^2$ gravity plus $15.71\%$ centrifugal relief increases eastward Coriolis drift from $15.99\text{ m}$ to $18.81\text{ m}$ ($+17.6\%$, Theorem 5.2).
- Kinetic-energy substitution $q = v^2 \implies dq/dz = -2 a_{\mathrm{eff}} - 2 k q$ (Theorem 5.1) yields $z_{\mathrm{sink}}(\rho_{\mathrm{reg}}) = z_{\mathrm{stop}}\frac{\ln(1 + 2\chi)}{2\chi}$: **$11.51\text{ cm}$** at nominal fluidized $\rho = 600\text{ kg/m}^3$ ($10.34$–$13.05\text{ cm}$ across $500$–$700\text{ kg/m}^3$) vs. **$7.04\text{ cm}$** at bulk $1{,}190\text{ kg/m}^3$ (matching 2,000-step RK4 ODE integration to $1.05\times 10^{-12}\text{ m}$).
- 200-trial Monte Carlo dispersion: `200/200` safe touchdowns, median **$11.48\text{ cm}$**, 95th percentile **$13.63\text{ cm}$**, p95 lateral error $0.905\text{ m}$.

## 5. Self-Contained Closed-Form Formalization & Multi-Plane Verification (`v1.12.0`)

| Plane | Artifact | Scope Verified | Receipt / Literal Axioms |
|---|---|---|---|
| Pure Lean 4.36.0 | [`lean/HS2SmallBodyCRTBP/{CoreMechanics,ExtendedBodyTAG}.lean`](lean/HS2SmallBodyCRTBP/CoreMechanics.lean) | `12/12` self-contained closed-form theorems (`QVal`, `Vec2Sqrt3`, `PhaseIdx6`, `PolyZ`) | Literal `#print axioms`: `[propext]` (Thm 6) & `[propext, Quot.sound]` (Thms 1–5, 7–12); `0 Classical.choice`, `0 sorryAx` |
| Rust Ed. 2024 | [`rust/src/lib.rs`](rust/src/lib.rs), [`rust/tests/verify_hs2.rs`](rust/tests/verify_hs2.rs) | `6/6` gates (`D1`–`D4`, `R1`, `P1`) + governing-equation differential tests | `#![forbid(unsafe_code)]`, `xor=0xc1c0b7e080be4472`, `fnv=0x23ea58cbd7b8d013` |
| C++20 `FENV` | [`cpp/fenv_oracle.cpp`](cpp/fenv_oracle.cpp) | `5/5` outward hardware-`<cfenv>` intervals + `MC200` | `g++` = `clang++` = `ASan+UBSan`, `0` banned ELF64 symbols, 0-bit seam lock |
| Python 3.12 | [`code/piece2_sim.py`](code/piece2_sim.py) | `6/6` differential reference + RK4 braking ODE check (`1.05e-12 m`) | `MC200` `0xaa33ca849e87e22b`, `data/MANIFEST.sha256` |

## 6. Five Open Problems (2026)

1. **Post-DART full two-body tumbling:** How Dimorphos's excited non-principal-axis spin modulates the extended-body $L_2$ equilibrium span $L_y^* = 39.07\text{ m}$ (ESA Hera arrival).
2. **Elastic winch-jam wave transients:** How longitudinal tether elasticity and slack-snap waves modify the rigid-arm $+28.1\%$ barycentric overload bound.
3. **Bicircular four-body $W^u$ corridors:** How solar tidal forcing (HR4BP) shifts the safe $\tau/T = 0.750$ lunar-capture corridor and Floquet $\Delta v$ floor.
4. **Discrete-element regolith contact:** How boulder-scale contacts and inter-body transport rays modify continuum quadratic drag during multi-pad touchdown.
5. **Validated 42-ODE Halo enclosures:** Constructive real-analytic Taylor-model enclosures of the 42-ODE Halo monodromy matrix $M$.

## Acknowledgments

Ergentics is the sole author of this work. Formalization, literature verification, and manuscript preparation were assisted by Gemini 4 Neon, with all mathematical derivations, theorem statements, and numerical evaluations independently verified against their governing equations.
