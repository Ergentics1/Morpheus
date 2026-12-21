# Horizon Synthesis: Three Canonical, Reconciled Working Pieces & Cross-Series Meta-Analysis

**Author:** Ergentics (`[E]`)  
**Cross-Verification & Synthesis:** Gemini 4 Neon (`[G4N]`), Grok Bot (`[GB]`), Cross-Checked (`[X]`)  
**Status:** Active maintained working editions synthesizing frozen clean-room Horizon parts `WP 030`–`WP 035` + `[G4N]` Cycle 1 + `[GB]` Round 1 + `[G4N]` Round-1 `[X]` reconciliation.

---

## 1. Six-to-Three Canonical Architecture

The six frozen clean-room Horizon working papers (`WP 030`–`WP 035`, preserved immutably under `papers/wp03*/cleanroom/` alongside their annotated Round-1 editions) are consolidated into **three standalone, publication-grade AMS `LaTeX` monographs**, each paired with a zero-dependency open Python~3.12 simulator, SHA-256-manifested calibration JSON, three vector PDF figures, a standalone-verified neutral `0/0` arXiv source tarball, and a 1-to-1 GitHub Flavored Markdown mirror:

| Piece | Synthesized Parts | Canonical Monograph | Open Verifier & Live Gates | arXiv Source Bundle | GFM Mirror |
|---|---|---|---|---|---|
| **Piece I** (`v1.7.8` · [`hexagon:2612.00613v1`](https://hexagonmath.org/2612.00613v1) · [`10.5281/zenodo.24955001`](https://doi.org/10.5281/zenodo.24955001)) | `WP 030` + `WP 031` | [`piece1_propulsion_hardware.pdf`](piece1_propulsion_hardware/paper/piece1_propulsion_hardware.pdf) ([`.tex`](piece1_propulsion_hardware/paper/piece1_propulsion_hardware.tex)) | 4-Plane + Mathlib4: [`piece1_sim.py`](piece1_propulsion_hardware/code/piece1_sim.py) (`8/8`), [`rust/`](piece1_propulsion_hardware/rust/) (`9/9` + `8/8`), [`cpp/fenv_oracle.cpp`](piece1_propulsion_hardware/cpp/fenv_oracle.cpp) (`7/7`), [`formalization/`](piece1_propulsion_hardware/formalization/) (`30/30` Mathlib4 `<= 1,250L` / 3-kernel Palomar: `4/7` complete, `3/7` partial) | [`piece1-...-arxiv.tar.gz`](piece1_propulsion_hardware/arxiv/piece1-propulsion-hardware-arxiv.tar.gz) | [`piece1_propulsion_hardware.md`](piece1_propulsion_hardware/piece1_propulsion_hardware.md) |
| **Piece II** (`v1.13.2` · [`hexagon:2612.02569`](https://hexagonmath.org/2612.02569) · [`10.5281/zenodo.25262946`](https://doi.org/10.5281/zenodo.25262946)) | `WP 032` + `WP 033` | [`piece2_smallbody_crtbp.pdf`](piece2_smallbody_crtbp/paper/piece2_smallbody_crtbp.pdf) ([`.tex`](piece2_smallbody_crtbp/paper/piece2_smallbody_crtbp.tex)) | 4-Plane Closed-Form: [`lean/`](piece2_smallbody_crtbp/lean/) (`12/12` closed-form, `0` Choice), [`rust/`](piece2_smallbody_crtbp/rust/) (`6/6` + governing ODE/diff tests), [`cpp/fenv_oracle.cpp`](piece2_smallbody_crtbp/cpp/fenv_oracle.cpp) (`5/5`), [`piece2_sim.py`](piece2_smallbody_crtbp/code/piece2_sim.py) (`6/6`) | [`piece2-...-arxiv.tar.gz`](piece2_smallbody_crtbp/arxiv/piece2-smallbody-crtbp-arxiv.tar.gz) | [`piece2_smallbody_crtbp.md`](piece2_smallbody_crtbp/piece2_smallbody_crtbp.md) |
| **Piece III** (`v1.13.3` · [`hexagon:2612.04789`](https://hexagonmath.org/2612.04789)) | `WP 034` + `WP 035` | [`piece3_nullcone_tuft_hagedorn.pdf`](piece3_nullcone_tuft_hagedorn/paper/piece3_nullcone_tuft_hagedorn.pdf) ([`.tex`](piece3_nullcone_tuft_hagedorn/paper/piece3_nullcone_tuft_hagedorn.tex)) | 5-Plane Closed-Form: [`lean/`](piece3_nullcone_tuft_hagedorn/lean/) (`12/12` closed-form, `0` Choice), [`rust/`](piece3_nullcone_tuft_hagedorn/rust/) (`5/5` + `qd212` + 36-step CF + quadrature/coframe + `v2` referee tests), [`cpp/fenv_oracle.cpp`](piece3_nullcone_tuft_hagedorn/cpp/fenv_oracle.cpp) (`5/5`), [`.mph`](../../morpheus/proofs/horizon_hs3_nullcone_hagedorn.mph) (`24/24`), [`piece3_sim.py`](piece3_nullcone_tuft_hagedorn/code/piece3_sim.py) (`5/5`) | [`piece3-...-arxiv.tar.gz`](piece3_nullcone_tuft_hagedorn/arxiv/piece3-nullcone-tuft-hagedorn-arxiv.tar.gz) | [`piece3_nullcone_tuft_hagedorn.md`](piece3_nullcone_tuft_hagedorn/piece3_nullcone_tuft_hagedorn.md) |
| **Paper #18 Meta-Analysis** (`v1.13.2` · [`hexagon:2612.04851`](https://hexagonmath.org/2612.04851)) | `HS-I` + `HS-II` + `HS-III` (`18` systems, `24` cataloged discrepancies, `60` primary refs) | [`horizon_dynamics_meta_analysis.pdf`](../horizon_dynamics_meta_analysis/paper/horizon_dynamics_meta_analysis.pdf) ([`.tex`](../horizon_dynamics_meta_analysis/paper/horizon_dynamics_meta_analysis.tex)) | 3-Plane Zero-Python Closed-Form: [`lean/`](../horizon_dynamics_meta_analysis/lean/) (`12/12` closed-form, `0` Choice), [`rust/`](../horizon_dynamics_meta_analysis/rust/) (`18/18` systems + `Dd106` + DL/ANOVA), [`cpp/fenv_oracle.cpp`](../horizon_dynamics_meta_analysis/cpp/fenv_oracle.cpp) (`5/5` `<cfenv>` intervals, `0`-bit seam) | [`horizon-dynamics-meta-analysis-arxiv.tar.gz`](../horizon_dynamics_meta_analysis/arxiv/horizon-dynamics-meta-analysis-arxiv.tar.gz) | [`horizon_dynamics_meta_analysis.md`](../horizon_dynamics_meta_analysis/horizon_dynamics_meta_analysis.md) |

---

## 2. Unified Cross-Series Scientific Conventions

Every cross-paper inconsistency surfaced during Round-1 reconciliation is locked to a single canonical convention across all three maintained pieces:

| Domain | Unified Canonical Convention | Resolves |
|---|---|---|
| **Hopf Holonomy Basis** | Chiral equilateral-pole Jacobi basis $w_\pm = (z_1 \pm i z_2)/\sqrt{2}$; exact physical rotation `-90.0000°`, strictly collision-free $\min d_{ij} = \sqrt{2-\sqrt{3}}\,L \approx 0.517638\,L$ | `NEG-W2`, `NEG-W4`, `NEG-W25` |
| **Earth Radius & Safe Perigee** | WGS84 equatorial $R_\oplus = 6{,}378.137\text{ km}$, safe LEO perigee $r_p = 6{,}978.137\text{ km}$, `K9` optimal $e^* = 0.281702$ (`199.89 m/s/yr` at $L=20\text{ km}$) | `NEG-W1`, `NEG-W16`, `NEG-W27` |
| **Triad Polar Inertia $I_0$** | Canonical collinear $I_0 = \frac23 M L^2$ ($r_{\mathrm{eq}} = \sqrt{2/3}\,L = 16.330\text{ km}$, $P_{\mathrm{orb}} = 41.19\text{ W}$, $P_{\mathrm{heat}}^{\mathrm{elec}} = 312.2\text{ W}$ at $q=0.50$), with $I_0 = M L^2$ sensitivity (`61.78 W` / `468.3 W`) tabulated transparently alongside; Theorem G4 floor strictly $(I_0, \mu, r_p, \pi)$-invariant at **`9.85×`** ($e=0.25$) and **`> 9.3215×`** (`> 9.32×`) universally across all orbits (`Corollary 6.2`, $e^*_{G4} \approx 0.181083$) | `NEG-W15`, `NEG-W18`, `NEG-W27` |
| **Piece I Flight Baseline** | Spin-tensioned Hopf triad with **coupled mechanical differential / spring-drum hub** (`1.5%` friction loss → `13.92 W` waste heat, `740/33 ≈ 22.4×` reduction; `45.43 kg` hardware vs. `100.52 kg` wet 5-yr Hall) | `NEG-W15`, `NEG-W18` |
| **Sen (2013) Entropy Split** | `106/45` = fixed-$s_b$ trace $\operatorname{Tr}(C^\dagger C)$ (`WP 034`, `77/90` singlet); `167/90` = measure-weighted microcanonical density after $(4\pi s_b)^{-1/2}$ giving Hagedorn pole $\alpha = 257/90$ (`WP 035`); direct fixed-mass Sen requires $\alpha = 151/45$ | `NEG-W23`, `NEG-W30` |
| **Bibliographic & Proof Hygiene** | Chandrasekaran `arXiv:2611.34924v1` dated **25 Nov 2026**; Landis NASA NTRS `19910012850` retained; Piece I upgraded to **30 `Tier F1` Mathlib4 `v4.36.0` + 3-kernel Palomar** real/complex/calculus/matrix/integral/ODE proofs (`piece1_propulsion_hardware/formalization/`: `4/7` complete, `3/7` partial, incl. `OrbitalWorkBridge.lean`, `TrajectoryErrorBound.lean`, `PerturbedOrbitGain.lean`) and finalized for **Hexagon Math** preprint submission at `v1.7.6` (`NEG-E23` parameterized round-trip loss scope Remark 6.3); zero-Mathlib WP 030–035 Lean files labeled honestly as integer/rational-bracket algebraic certificates; non-public Nielsen manuscript & `Swift++` *Epsilon* ledgers (`INT-030`–`INT-035`) isolated in Appendices | `NEG-W6`, `NEG-W24`, `NEG-W28`, `NEG-W29`, `NEG-W31`, `NEG-W32`, `NEG-E19`, `NEG-E20`, `NEG-E21`, `NEG-E22`, `NEG-E23` |

---

## 3. Meta-Analysis of Novel Theorems (`Theorem G1`–`G6`) & Open Discoveries

| Theorem / Finding | Piece | Core Mathematical & Physical Result | Live Numerical Verification |
|---|---|---|---|
| **Theorem G1** `[G4N]` | Piece I | Exact iso-inertial Hopf kinetic-energy wall $K_{\mathrm{int}} = \frac12 I_0(\dot q^2/[4(1-q^2)] + \dot\theta^2 q^2/(1-q^2))$ (at constant latitude $\dot\beta=0, \dot\theta=\Omega \neq 0$, zero spin forces $\dot\chi=-2\Omega/\cos\beta \neq 0$ with $K_{\mathrm{int}}/(\frac12 I_0 \Omega^2) = q^2/(1-q^2)$ & universal lower bound for $|\dot\theta|\ge|\Omega|$, while $\dot\beta=\dot\chi=0 \implies \dot\theta=0$), $r_{\max}(q) = L\sqrt{\frac23(1+q)}$ | `0.3333` ($q=0.50$), `2.6036` ($q=0.85$), `9.2564` ($q=0.95$, $r_{\max}=1.1402\,L$); err `9.38e-11` · Mathlib4 `Tier F1` |
| **Theorem G2** `[G4N]` | Piece II | Exact 3-arm+hub barycentric post-jam FDIR inertia $I_{\mathrm{cm}}(d)/I_0 = 1 - \frac43 d + \frac7{12}d^2$ reverses tension sign | Retract $10\%$: jammed `+28.1%` overload; **extend $10\%$**: jammed **`-21.0%`** relief; poly err `2.22e-16` |
| **Theorem G3** `[G4N, X]` | Piece II | Equilibrium-shifted 3D $L_2$ multipole tensor ($F_x = 0$, $\nabla^2\delta U = 0$); transverse $y$-triad closes the Halo gap | EM $L_2$ $\Delta\text{gap} = -215.7252\,\epsilon^2$; Didymos $L_y^* = 39.07\text{ m}$ at **`103.8 m`** clearance (vs. `62.1 m` $x$-boom) |
| **Theorem G4 & Cor. 6.2** `[G4N, X]` | Piece I | Universal $(I_0, \mu, r_p, \pi)$-invariant electrical heat wall under parameterized round-trip loss $P_{\mathrm{heat}} = f P_{\mathrm{circ}}$ (derived from 3-arm centrifugal & orbital tidal work integrals in `OrbitalWorkBridge.lean`; scope Remark 6.3 / `NEG-E23`): `9.85×` at $e=0.25$, all-orbit cubic minimum **`> 9.3215×`** at $e^*_{G4} \approx 0.181083$; coupled mechanical hub bypass `740/33` | `9.85×` ($e=0.25$), `9.321583×` (all-orbit min), `15.16×` ($q=0.50$), `45.59×` ($q=0.80$), `118.90×` ($q=0.90$); mechanical hub **`13.92 W`** · Mathlib4 `Tier F1` |
| **Theorem G5** `[G4N, X]` | Piece III | Kronecker density yields strictly nested strong exhaustions converging to *every* finite real target $L \in \mathbb{R}$ | $M=60$: `err(0)=0.0`, `err(+1)=3.50e-7`, `err(+42)=7.03e-8`, `err(1/sqrt(2), +1)=1.29e-5` |
| **Theorem G6** `[G4N, X]` | Piece III | Hagedorn nuclearity ($\beta_c = \beta_H > 0$) breaks canonical equivalence: $E/\langle E \rangle \to \mathrm{Gamma}(\alpha,\alpha)$ with $1/\sqrt{\alpha+2}$ bridge to `WP 034` $\mathrm{Beta}(\alpha,1)$ | $\alpha=257/90$: `59.18%` dispersion, `42.13%` tail vs. `26.86%` truncated (bridge `0.4538`); `1,600`-trial RCT `59.95%` / `41.69%` |
| **Open Discovery: Safe $W^u$** `[G4N]` | Piece II | Phase-scanning the open 42-ODE EM $L_2$ Halo orbit replaces `tau=0` lunar impact (`993.8 km`) with a non-impacting capture branch | `tau = 0.750` → **`r_p = 2,064.6 km` (`+327.2 km` lunar altitude)** in `18.10 d`; Floquet SK **`8,814×`** suppression (`2.95 m/s`) |
| **Open Discovery: 3D $J_2$ Control** `[G4N]` | Piece I | Subtracting an identical $L=0$ point-mass control with coupled $\dot S_z = \tau_z$ separates genuine shape signal from `96%+` $J_2$ precession | `max |Δ(L_z + S_z)| = 2.77e-13`; subtracted $\Delta i_{\mathrm{shape}} = -21.10\text{ mdeg}$, $\Delta p_{\mathrm{shape}} = -0.002815$ |

---

## 4. Complete 38-Item Audit Resolution Matrix (`NEG-W1`–`NEG-W33` & `NEG-E19`–`NEG-E23`)

Every single confirmed item from `NEGATIVES.md` is resolved in place across the three synthesized monographs:

| ID | Source WP | Synthesized Piece | Resolution Implemented in Canonical Synthesis |
|---|---|---|---|
| `NEG-W1` | `WP 030` | Piece I (§4) | Replaced subsurface $r_p = 5{,}250\text{ km}$ with WGS84 safe perigee $r_p = 6{,}978.137\text{ km}$ (`199.89 m/s/yr`) |
| `NEG-W2` | `WP 030` | Piece I (§3) | Replaced colliding $(z_1,z_2)$ loop with collision-free equilateral-pole $w_\pm$ chart ($\min d_{ij} = 0.5176\,L$) |
| `NEG-W3` | `WP 030` | Piece I (§3, Thm G1) | Replaced constant-energy assumption with exact wall $K_{\mathrm{int}}^{\mathrm{peak}}/(\frac12 I_0\Omega^2) = q^2/(1-q^2)$ |
| `NEG-W4` | `WP 030` | Piece I (§2) | Separated mass-quadrupole $Q_{ij}$ and inertia $I_{ij} = I_0\delta_{ij}-Q_{ij}$ sign explicitly (`0.0` trace residual) |
| `NEG-W5` | `WP 030` | Piece I (§4) | Corrected Regime A safe-perigee tidal tension to `0.1173 N`; separated osculating vs. total-energy elements |
| `NEG-W6` | `WP 030` | Piece I (§4, App. A) | Corrected Bennu $(L/R)^2 = 7.84\times 10^6$, tension `3.13e-5 N`, `F35` `84.79%`; **NTRS `19910012850` retained** |
| `NEG-W7` / `W33` | `WP 032` | Piece II (§2.1) | Evaluated $-J_2 P_2(0) = +J_2/2 = +0.00875$ reinforcing $+3C_{22} = +0.0174 \implies +0.02615$ (`8.22×` full triaxial SRP contrast at $R=600\text{ m}$, $R_{\mathrm{eq,full}}=1{,}000.97\text{ m}$) |
| `NEG-W8` | `WP 032` | Piece II (§2.2, Thm 2.3) | Reversed post-jam tether law: extend healthy arms (`-21.0%` jammed relief) instead of retracting (`+28.1%` overload) |
| `NEG-W9` | `WP 032` | Piece II (§3.1) | Distinguished passive `11:1` anisotropic $L_4$ curvature from active isotropic stabilization ($\epsilon \ge 0.04195$) |
| `NEG-W10` | `WP 032` | Piece II (§3.1) | Proved exact $4k_s^2$ cancellation in $\Delta = 1+16k_s-27\mu(1-\mu)$, $\mu_R(0.02) = 0.0515459$ (`+33.81%`), Gascheau $\lambda = 0.537285$ |
| `NEG-W11` | `WP 033` | Piece II (§4, Prop. 4.2) | Flagged `tau=0` (`993.8 km`) as lunar impact; discovered elevated safe $W^u$ branch (`tau=0.750`, `+327.2 km` alt) |
| `NEG-W12` / `W33` | `WP 033` | Piece II (§3.2, Thm 3.4) | Enforced true extended-body $L_2$ equilibrium $F_x = 0$ + Laplace tracelessness; Didymos $y$-span $L_y^* = 39.07\text{ m}$ (`103.8 m` clearance) |
| `NEG-W13` / `W33` | `WP 033` | Piece II (§5, Thm 5.1) | Integrated $dq/dz = -2a_{\mathrm{eff}} - 2kq$ ($q = v^2$) for fluidized `500–700 kg/m^3`: $z_{\mathrm{stop}}\ln(1+2\chi)/(2\chi) = 11.51\text{ cm}$ at `600 kg/m^3` ($A_h = 28.27\text{ m}^2, C_D = 1.60$) |
| `NEG-W14` | `WP 033` | Piece II (§5) | Evaluated true flight regime ($\eta=1.617, \chi=10.88$) with full $1/r^2$ + `15.71%` centrifugal relief (`18.81 m` drift) |
| `NEG-W15` | `WP 031` | Piece I (§6, Thm G4) | Replaced electric-winch heat claim with $(I_0, \mu, r_p, \pi)$-invariant `9.85×` wall (`> 9.3215×` all-orbit Cor. 6.2) and mechanical-hub baseline (`13.92 W`) |
| `NEG-W16` | `WP 031` | Piece I (§4, Prop. 4.1) | Corrected printed safe-perigee $\Delta v_{\mathrm{yr}}$ formula and `K9` headline (`199.89 m/s/yr`) |
| `NEG-W17` | `WP 031` | Piece I (§5) | Disclosed `98.3×` $J_2$ amplification; added subtracted $L=0$ control & coupled $J_z = L_z + S_z$ (`-21.10 mdeg` shape signal) |
| `NEG-W18` | `WP 031` | Piece I (§5–6) | Corrected Rodrigues axis to $(+1,+1,-1)/\sqrt{3}$, exact $T_{\mathrm{pk}}$ (`44.70 N` / `54.74 N`), and 5-yr Hall wet (`100.52 kg`) / dry (`105.12 kg`) |
| `NEG-W19` | `WP 034` | Piece III (§2) | Proved authentic 106-bit DD fails (`96.17%` at $10^{33}$, `100%` at $10^{40}$); exact algebraic cancellation gives `0.0` `f64` error at $10^{77}$ |
| `NEG-W20` | `WP 034` | Piece III (§3, Thm G5) | Upgraded Counterexample 2 to universal Kronecker convergence to every finite real $L \in \mathbb{R}$ via strictly nested exhaustions |
| `NEG-W21` | `WP 034` | Piece III (§2) | Stated explicit domains: `C156` $R \ge e^{13/7} = 6.4054$, $\beta^*(C=1) = 2.67525$, $C_{\arg\min} = 5/\pi^4 = 0.05133$ |
| `NEG-W22` | `WP 035` | Piece III (§5) | Corrected spectral-zeta magnitude ratios to `29.18×` on $S^3$ (rem `-0.0304485`) and `21.94×` on $S^5$ (rem `+0.0801130`) |
| `NEG-W23` | `WP 035` | Piece III (§4, §6, Thm G6) | Reconciled $\alpha=257/90 \leftrightarrow 167/90$, tightened R3(1) boundary ($Z(\beta_H)=1$ witness), added Theorem G6 & `WP 034` bridge |
| `NEG-W24` | `WP 035` | Piece III (§5, App. A) | Added $10^{1/4}$ Lemma 8 factor, `+428.2σ` 4-loop QED $a_e$ closure, `4+4` Beltrami split, fixed Ref `[12]` path, marked Nielsen non-public |
| `NEG-W25` | `WP 030` | Piece I (§3) | Fixed `+90°` physical sign error via equilateral-pole $w_\pm$ basis (`-90.0000°` physical) |
| `NEG-W26` | `WP 030` | Piece I (§2) | Named summation orders (`5.75e-8` factored / `3.46e-7` mean-sub) and exact wipeout cliff (`48.0%` at $10^{-8}$, `100%` at $5\times 10^{-9}$) |
| `NEG-W27` | `WP 030/031` | Piece I (§4, §6) | Unified WGS84 $R_\oplus = 6{,}378.137\text{ km}$, canonical $I_0 = \frac23 ML^2$ (+ $ML^2$ sensitivity), and $I_0$-invariant `9.85×` G4 floor |
| `NEG-W28` | `WP 034/035` | Piece III (§1, Bib) | Corrected `arXiv:2611.34924v1` submission date to **25 November 2026** |
| `NEG-W29` | All WPs | Pieces I–III (App. A) | Relabeled zero-Mathlib Lean 4.36.0 proofs as integer/rational certificates; upgraded Piece I to 30 `Tier F1` Mathlib4 real/complex/calculus/matrix/integral/ODE proofs (`v1.7.0`–`v1.7.6`) |
| `NEG-W30` | `WP 034/035` | Piece III (§4) | Explicitly separated `106/45` fixed-$s_b$ trace (`WP 034`) from `167/90` measure-weighted density / $\alpha = 257/90$ (`WP 035`) |
| `NEG-W31` | `HS-I v0.4.0` | Piece I (§2, Eq. 2.1) | Repaired Lean-discovered denominator-exponent erratum ($(1+s_a)^{3/2}(1+\alpha_a) \to (1+s_a)(1+\alpha_a)$) universally over $\mathbb{R}^3$ across Lean 4 + Mathlib4, C++20 `FENV`, Rust, and Python |
| `NEG-W32` | `HS-I v1.7.0` | Piece I (§2, §3, §5, §6) | Pre-Palomar audit repaired Eq. (2.2) 3D MacCullagh positive sign ($+3\mu/(2MR^5)$ proved via `HasDerivAt` Theorem #23), Section 5.1 forward $\mathrm{SO}(3)$ 3-cycle & universal $+2\pi/3$ Rodrigues formula, Corollary 6.2 proof derivative factor $H'(e)/H(e)$, and Eq. (3.1) Jacobi alignment |
| `NEG-E19` | `HS-I v1.7.1` | Piece I (§3, §5, §7, App. A) | Palomar Round-1 editorial closure (`v1.7.2`): explicit `3/6` complete / `3/6` partial scoping, general dynamical zero-spin Hopf kinetic wall (`theorem_g1_zero_spin_rotational_wall`), dynamical König/Noether + Grönwall out-of-plane uniqueness (`dynamical_noether_and_plane_lock`), and constructive `C¹` `intervalIntegral` horizontal lift + FTC holonomy (`25/25` 3-kernel ACCEPTED) |
| `NEG-E20` | `HS-I v1.7.2` | Piece I (§2, §3, App. A) | Palomar Round-2 editorial closure (`v1.7.3`): exact constant-latitude / fixed-quadrupole-amplitude kinematics (complex quadrupole $\chi$-invariance $\sum m\rho_a^2 = I_0 q e^{2i\theta}$, zero-spin fixed-shape rigidity $\dot\beta=\dot\chi=0 \implies \dot\theta=0$, and forced longitude circulation $\dot\chi = -2\Omega/\cos\beta \neq 0$) in Theorem 3.3, plus explicit local neighborhood derivative link on `(-δ, δ)` and literal second-order Peano Taylor expansion `=o[nhds 0] t²` in Proposition 2.1 (`25/25` 3-kernel ACCEPTED) |
| `NEG-E21` | `HS-I v1.7.3` | Piece I (§3, §4, §6, §7, App. A) | Palomar Round-3 editorial closure (`v1.7.4`): end-to-end dynamical orbital-work & power-ratio bridge (`OrbitalWorkBridge.lean`, `3` new `Tier F1` theorems `#26`–`#28`) linking perturbed Newtonian central EOM & 3D MacCullagh quadrupole directly to secular orbital change, Eq. (4.1), Eq. (4.2) `K9`, `P_orb`, `P_circ`, and Corollary 6.2 (`> 9.3215×`) via exact `intervalIntegral`, plus explicit classical three-body gauge-geometry positioning citing Iwai (1987), Montgomery (1993, 1996, 2015), Littlejohn & Reinsch (1997), Wisdom (2003), and Landis (1990, 1992) (`28/28` 3-kernel ACCEPTED) |
| `NEG-E22` | `HS-I v1.7.4` | Piece I (§4, Thm 4.2, §7, App. A) | Palomar Round-4 editorial closure (`v1.7.5`): `TrajectoryErrorBound.lean` (`#29`) + `PerturbedOrbitGain.lean` (`#30`) + manuscript **Theorem 4.2** (`thm:perturbed_orbit_gain`) proving exact finite-size octupole remainder `3500 μ ρ_max³ / ‖R‖⁵` & central/MacCullagh Lipschitz bounds, Picard–Lindelöf actual three-body solution existence, unconditional bootstrap Grönwall trajectory error `1000 E_gron δ_p²` with zero stay-in-tube hypothesis, `O(δ_p³)` gain error `C_E, C_h`, and certified strict positive actual orbital gain `ΔE_act ≥ (1/2) ΔE_pred > 0`, `E_act(T_orb) < 0`, `a_act(T_orb) > a`, and `Δh_act ≥ (1/2) Δh_tan > 0` for all `0 < L ≤ L_sm, L_tan` (`30/30` 3-kernel ACCEPTED; `4/7` complete, `3/7` partial) |
| `NEG-E23` | `HS-I v1.7.5` | Piece I (§6 Rem. 6.3, §7, App. A) | Palomar Round-5 feedback logged & Hexagon Math preprint finalized (`v1.7.6`): Palomar Round-5 endorsed Theorem 4.2 (*"plausible audience in celestial mechanics"*) while noting Section 6's Theorem G4 / Corollary 6.2 assume a parameterized round-trip loss model $P_{\mathrm{heat}} = f P_{\mathrm{circ}}$ ($f_{\mathrm{elec}} = 37/110$) rather than deriving dissipation from explicit actuator equations. Scoped explicitly in Abstract & **Remark 6.3 (`rem:G4_scope`)**, added clickable Code/Data/Mathlib4/AI disclosure section matching Papers #08 & #15, and deferred actuator-model Palomar re-submission to a post-Hexagon follow-up (`30/30` 3-kernel Lean proofs unchanged) |

---

## 5. One-Command Full Reproduction Across All Three Pieces

```bash
python3 papers/horizon_synthesis/piece1_propulsion_hardware/code/piece1_sim.py --check-only
RUSTFLAGS="-F unsafe_code -D warnings" cargo test --release --manifest-path papers/horizon_synthesis/piece1_propulsion_hardware/rust/Cargo.toml
g++ -O2 -std=c++20 -frounding-math -ffp-contract=off -Wall -Wextra -Werror -Wcast-qual -Wformat=2 -fno-strict-aliasing -fsanitize=undefined -fno-sanitize-recover=all papers/horizon_synthesis/piece1_propulsion_hardware/cpp/fenv_oracle.cpp -o /tmp/hs1_fenv -lm && /tmp/hs1_fenv
python3 tests/palomar_audit.py --self-test --run-comparator --package papers/horizon_synthesis/piece1_propulsion_hardware/formalization
python3 papers/horizon_synthesis/piece2_smallbody_crtbp/code/piece2_sim.py
python3 papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/code/piece3_sim.py
sha256sum -c papers/horizon_synthesis/piece*/data/MANIFEST.sha256
```

All `19/19` open deterministic, runtime, differential, and keyed stochastic Python gates (`8 + 6 + 5`) pass from standard Python 3.12 with zero third-party packages, and Piece I (`v1.7.7`) is additionally cross-verified across zero-crate `#![forbid(unsafe_code)]` Rust (`9/9` + `8/8`), freestanding zero-heap hardware-`FENV` C++20 `ASan+UBSan` (`7/7`), isolated Mathlib4 `v4.36.0` + 3-kernel Palomar (`30/30` theorems across `14/14 <= 1,250L` files — `4/7` complete, `3/7` partial — `0 sorryAx`), and Apache-2.0 Proof OS strict workspace attestation (`lattice/`).
