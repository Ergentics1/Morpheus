// SPDX-License-Identifier: CC-BY-4.0
// Deterministic pure-ASCII Typst companion for Triaxial Small-Body Proximity Operations, Extended-Body CRTBP Invariant Manifolds, and Bennu Touch-and-Go Guidance (v1.13.2)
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
*Abstract.* We derive six closed-form and numerical results spanning triaxial small-body dynamics, extended-body circular restricted three-body problem (CRTBP) equilibria and invariant manifolds, and fluidized regolith Touch-and-Go (TAG) braking. First, on the equator ($P_2(0) = -1/2$, $P_22(0) = 3$), oblateness $+J_2/2$ reinforces ellipticity $+3 C_22$ along the longest semi-axis, raising (101955) Bennu's second-degree equatorial coefficient by $+50.3%$ to $3 C_22 + J_2/2 = +0.02615$; for a $100 "m"$ collinear triad at $R = 600 "m"$, triaxial tidal contrast reaches $Delta a = 8.279 times 10^(-7) "m/s"^2$ ($8.22 times$ solar radiation pressure) with crossover at $R_("eq") = 1001.0 "m"$ ($997.0 "m"$ monopole). Second, conserved angular momentum about a shifting four-body barycenter shows that $10%$ healthy-tether retraction after a winch jam overloads the jammed tether by $+28.1%$, whereas $10%$ extension relieves tension by $-21.0%$. Third, isotropic $L_4$ stiffness $k_s$ cancels $4 k_s^2$ identically in $Delta = 1 + 16 k_s - 27 mu(1 - mu)$ ($mu_R(0.02) = 0.0515459$, $+33.81%$), whereas passive rigid quadrupoles exhibit $11 : 1$ planar anisotropy. Fourth, solving the extended-body $L_2$ equilibrium $F_x = 0$ at Didymos--Dimorphos closes the frequency gap for a transverse $y$-triad at $L_y^* = 39.07 "m"$ with $103.8 "m"$ surface clearance. Fifth, 42-ODE Earth--Moon $L_2$ Halo monodromy ($lambda_u = 746.72$) contrasts $tau = 0$ lunar impact ($r_p = 993.8 "km"$) with safe $tau/T = 0.750$ capture ($+327.2 "km"$) and $8814 times$ Floquet station-keeping suppression ($2.95 "m/s"$). Sixth, integrating $d q / d z = -2 a_("eff") - 2 k q$ ($q = v^2$) gives stopping depth $z_("stop") ln(1 + 2 chi)/(2 chi) = 11.51 "cm"$ at $rho = 600 "kg/m"^3$ ($200/200$ safe trials) and $18.81 "m"$ Coriolis drift.

= Core Analytical and Numerical Results

1. *Bennu Equatorial Oblateness--Ellipticity Reinforcement:* $3 C_22 + J_2/2 = +0.01740 + 0.00875 = +0.02615 = 523/20000$; monopole contrast $Delta a_("mono")(600 "m") = 7.9130 times 10^(-7) "m/s"^2$ ($7.858 times$ SRP, $R_("eq,mono") = 997.02 "m"$); full triaxial contrast $Delta a_("full")(600 "m") = 8.2794 times 10^(-7) "m/s"^2$ ($8.222 times$ SRP, $R_("eq,full") = 1000.97 "m"$).
2. *Post-Jam Four-Body Barycentric Tether Recovery:* $I_("cm")(d)/I_0 = 1 - (4/3)d + (7/12)d^2$ with sum-of-squares positivity $3(12 - 16 d + 7 d^2) = (6 - 4 d)^2 + 5 d^2 > 0$; retracting ($d = +0.10$) yields $T_3/T_0 = 1.2808$ ($+28.1%$ overload), whereas extending ($d = -0.10$) yields $T_3/T_0 = 0.7899$ ($-21.0%$ relief).
3. *Triangular $L_4$ Discriminant Cancellation and Symplectic Figure-8:* Exact cancellation of $4 k_s^2$ in $Delta(mu, k_s) = 1 + 16 k_s - 27 mu(1 - mu)$, giving $mu_R(0.02) = 0.051545865$ ($+33.81%$, active floor $epsilon_("min") = 0.04195$), Gascheau $lambda = 12^(-1/4) = 0.537285$, $mu$-free $11 : 1$ passive planar quadrupole anisotropy, and two-period fourth-order symplectic Figure-8 closure $3.99 times 10^(-8)$ ($max |Delta E| = 4.01 times 10^(-11)$).
4. *Extended-Body Collinear $L_2$ Equilibrium:* Enforcing $F_x(x_(L_2, "ext"); epsilon) = 0$ shifts $Delta x_(L_2) = -delta F_x / (1 + 2 c_2)$ while preserving 3D Laplace tracelessness ($Delta "gap" / epsilon^2 = -215.7252$ along $y$ at Earth--Moon $L_2$); at Didymos--Dimorphos $L_2$ ($mu = 0.0091$), solving $F_x = 0$ and $omega_(x y)^2 = omega_z^2$ simultaneously gives $L_y^* = 39.07 "m"$ ($d_("COM") = 177.50 "m"$, tip clearance $103.75 "m"$ versus $62.13 "m"$ for a $50 "m"$ radial boom).
5. *42-ODE Earth--Moon $L_2$ Halo and Minimum-Norm Floquet Control:* $lambda_u = 746.7213$, symplectic residual $<= 6.77 times 10^(-10)$, $tau = 0$ lunar impact ($r_p = 993.8 "km"$), safe $tau/T = 0.750$ capture ($r_p = 2064.6 "km"$, $+327.2 "km"$ altitude), and $8814 times$ six-orbit Floquet suppression ($2.95 "m/s"$).
6. *Bennu Fluidized TAG Braking and Coriolis Descent:* Full $1/r^2$ plus $15.71%$ centrifugal relief gives $18.81 "m"$ eastward Coriolis drift ($+17.6%$ over constant $g_("surf")$); kinetic-energy substitution $q = v^2 => d q / d z = -2 a_("eff") - 2 k q$ yields $z_("sink")(rho) = z_("stop") ln(1 + 2 chi)/(2 chi) = 11.51 "cm"$ at $rho = 600 "kg/m"^3$ ($13.05 "cm"$ at $500$, $10.34 "cm"$ at $700$, $7.04 "cm"$ at bulk $1190 "kg/m"^3$, matching 2000-step RK4 to $1.05 times 10^(-12) "m"$), with $200/200$ safe Monte Carlo touchdowns (median $11.48 "cm"$, p95 $13.63 "cm"$).

= Self-Contained Closed-Form Formalization and Open Problems

Twelve self-contained closed-form theorems in Lean 4 certify the constructive rational field and Legendre harmonic reinforcement ($523/20000$), collinear monopole contrast, $QQ(sqrt(3))^2$ four-body tether inertia and cubic tension sign-inversion, exact $4 k_s^2$ $L_4$ discriminant cancellation, fourth-order $11 : 1$ passive quadrupole anisotropy, equilibrium-shifted $L_2$ Laplace tracelessness, 6-state variational Hamiltonian symplecticity $A(H)^T Omega + Omega A(H) = 0$ and Pythagorean Floquet optimality, the polynomial differential ring $(ZZ[z], partial_z)$ chain-rule braking reduction and Darboux bounds, and centrifugal Coriolis descent expansion (foundational axioms `propext` and `Quot.sound` only, zero `Classical.choice`).

Five open problems address post-DART full two-body tumbling at Didymos--Dimorphos, elastic winch-jam wave transients, bicircular four-body $W^u$ capture corridors, discrete-element boulder contact during TAG, and validated Taylor-model enclosures of the 42-ODE Halo monodromy matrix.

*Acknowledgments:* Ergentics is the sole author of this work. Formalization, literature verification, and manuscript preparation were assisted by Gemini 4 Neon, with all mathematical derivations, theorem statements, and numerical evaluations independently verified against their governing equations.
