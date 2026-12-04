# Shape-Controlled Gravitational Propulsion: Hopf Holonomy, $J_2$ Symmetry Breaking, and Mechanical-Hub Sizing

**Author:** Ergentics  
**Series:** Horizon Synthesis — Piece I (`v1.7.1`, synthesizing frozen clean-room `WP 030` + `WP 031`)  
**Canonical LaTeX / PDF:** [`paper/piece1_propulsion_hardware.tex`](paper/piece1_propulsion_hardware.tex) · [`paper/piece1_propulsion_hardware.pdf`](paper/piece1_propulsion_hardware.pdf) · [`arxiv/piece1-propulsion-hardware-arxiv.tar.gz`](arxiv/piece1-propulsion-hardware-arxiv.tar.gz)  
**Four-Plane Zero-Unsafe & Formalization Suite:** [`cpp/fenv_oracle.cpp`](cpp/fenv_oracle.cpp) (`6/6` hardware-`FENV` UBSan) · [`rust/`](rust/) (`8/8` `#![forbid(unsafe_code)]` tests) · [`code/piece1_sim.py`](code/piece1_sim.py) (`7/7` D/R/P gates) · [`formalization/`](formalization/) (`23/23` Mathlib4 `v4.36.0` + 3-kernel Palomar theorems) · [`data/piece1_calibration.json`](data/piece1_calibration.json) · [`data/MANIFEST.sha256`](data/MANIFEST.sha256)

---

## Abstract

We establish a unified geometric, dynamical, and hardware theory of propellantless shape-controlled gravitational propulsion for an iso-inertial three-mass spacecraft triad. We derive an algebraically exact, cancellation-free finite-size tidal acceleration formula with a uniform $O(\epsilon^4)$ MacCullagh correspondence bound, and formulate planar zero-angular-momentum reorientation in the unitary equilateral-pole Hopf basis $w_\pm = (z_1 \pm i z_2)/\sqrt{2}$, yielding an exact physical rotation $\Delta\theta_{\mathrm{phys}} = -90^\circ$ while bounding all pairwise separations strictly above $\sqrt{2-\sqrt{3}}\,L \approx 0.5176\,L$. Along any meridian pumping stroke of quadrupole amplitude $q \in (0,1)$, the internal kinetic energy obeys the exact wall $q^2/(1-q^2)$, diverging as $q \to 1^-$ with boom-span cap $q \le 1/2$.

At fixed safe perigee $r_p = 6{,}978.137\text{ km}$, the annual velocity rate maximizes uniquely at $e^* = 0.281702$ ($199.89\text{ m/s/yr}$ at $L = 20\text{ km}$), while three-dimensional oblate $J_2$ symmetry breaking is isolated by subtracting an identical point-mass control with axial angular momentum $J_z = L_z + S_z$ conserved to $10^{-12}$. For spin-tensioned tethers, all dimensional parameters and $\pi$ cancel identically from the electrical regeneration heat-to-orbital-power ratio, proving a universal all-orbit lower bound exceeding $9.32\times$ ($9.85\times$ at $e = 0.25$); a coupled mechanical spring-drum hub cuts waste heat by $740/33 \approx 22.4\times$ to $13.9\text{ W}$ at $45.4\text{ kg}$ hardware mass. All analytic theorems are machine-checked in Lean 4 and Mathlib4 with zero sorry and cross-verified across C++20, Rust, and Python.

---

## 1. Introduction and Attribution Convention

Propellantless orbital modification by cyclic redistribution of a spacecraft's mass distribution in a non-uniform gravitational field (*gravitational swinging*) builds on Martinez-Sanchez & Gavit (1987), Landis (1990/1991, NASA NTRS `19910012850`; 1992), Beletsky & Levin (1993), Wisdom (2003), Guéron–Maia–Matsas (2006), and the gauge-theoretic shape-space framework of Guichardet (1984), Iwai (1987), Shapere & Wilczek (1989), and Montgomery (1993).

Attribution tags match Morpheus house convention: `[lit.]` classical literature, `[E]` original author derivations and internal `Swift++` (*Epsilon*) provenance, `[G4N]` independent proofs, repairs, Mathlib4 formalization, and open simulations by Gemini 4 Neon, `[GB]` Round-1 verification checks by Grok Bot, and `[X]` cross-checked syntheses.

---

## 2. Exact Finite-Size Acceleration and Cancellation-Free Evaluation

**Proposition 2.1 (Cancellation-free finite-size tidal acceleration)** `[E→G4N]`: For three equal masses $m = M/3$ at $\mathbf{r}_a = \mathbf{R} + \boldsymbol{\rho}_a$ ($\sum_a \boldsymbol{\rho}_a = \mathbf{0}$), setting $s_a = 2(\boldsymbol{\rho}_a\cdot\hat{\mathbf{R}})/R + \|\boldsymbol{\rho}_a\|^2/R^2 > -1$ and $\alpha_a = (1+s_a)^{-1/2}$ gives the algebraically exact, cancellation-free differential acceleration
$$\Delta \mathbf{a} = -\frac{\mu}{3 R^3} \sum_{a=1}^{3} \left[-\frac{s_a(1 + \alpha_a + \alpha_a^2)}{(1+s_a)(1+\alpha_a)}\mathbf{R} + (1+s_a)^{-3/2}\boldsymbol{\rho}_a\right],$$
obtained from $\alpha_a^3 - 1 = (\alpha_a - 1)(1 + \alpha_a + \alpha_a^2)$ and $\alpha_a - 1 = -s_a/[(1+s_a)(1+\alpha_a)]$. Expanding to second order in $\epsilon$ recovers the exact MacCullagh quadrupole term in mass-quadrupole form $Q_{ij} = \sum_a m_a \rho_{a,i}\rho_{a,j}$:
$$\Delta\mathbf{a}_{\mathrm{quad}} = +\frac{3\mu}{2 M R^5}\Bigl[\bigl(\operatorname{tr}\mathbf{Q} - 5\hat{\mathbf{R}}^{\top}\mathbf{Q}\hat{\mathbf{R}}\bigr)\mathbf{R} + 2 R\,\mathbf{Q}\hat{\mathbf{R}}\Bigr].$$
For the collinear radial dumbbell with $|\epsilon| < 1$, $\Delta(\epsilon) = 2\epsilon^2(3-\epsilon^2)/(1-\epsilon^2)^2$ obeys the exact MacCullagh correspondence bound
$$0 \le \Delta(\epsilon) - 6\epsilon^2 = \frac{2\epsilon^4(5 - 3\epsilon^2)}{(1 - \epsilon^2)^2} \le 16\epsilon^4 \qquad (|\epsilon| \le \tfrac{1}{2}).$$

**Remark 2.2 (`NEG-W4`, `NEG-W26`, `NEG-W31`, `NEG-W32`)** `[GB, G4N, X]`:
- **`NEG-W31` (Lean-discovered Eq. (2.1) erratum):** Formalizing Proposition 2.1 in Mathlib4 (`MorpheusHS1.TidalCancellation`) caught that `v0.4.0` printed $(1+s_a)^{3/2}(1+\alpha_a)$ and $(1+s_a)^{1/2}(1+\alpha_a)$ instead of the exact shared denominator $(1+s_a)(1+\alpha_a)$ (witnessed at $s_a = 3, \alpha_a = 1/2$: $\alpha_a^3 - 1 = -7/8$ vs. $-7/16$).
- **`NEG-W32` (Pre-Palomar Eq. (2.2) MacCullagh sign, $\mathrm{SO}(3)$ 3-cycle, & Corollary 6.2 proof repairs):** Extending Proposition 2.1 to a full 3D second-order `HasDerivAt` proof caught a residual negative prefactor $-\frac{3\mu}{2MR^5}$ in `v0.4.0`/`v1.7.0` Eq. (2.2) (from the inertia-tensor form $\mathbf{I}$ rather than mass-quadrupole $\mathbf{Q}$, repaired to $+\frac{3\mu}{2MR^5}$), along with the Section 5 $R_{\mathrm{tot}}$ 3-cycle orientation $(1,0,0)\mapsto(0,0,-1)\mapsto(0,1,0)\mapsto(1,0,0)$ and a spurious $(1+e^2)$ factor in Corollary 6.2's proof line for $H'(e)/H(e)$. All are repaired in `v1.7.1` and machine-checked in Lean 4 + Mathlib4.
- At LEO ($R = 7{,}000\text{ km}$, $L = 100\text{ m}$), exact $\Delta a = -3.3202868966\times 10^{-9}\text{ m/s}^2$; factored summation has relative error $5.75\times 10^{-8}$ vs. $3.46\times 10^{-7}$ for mean-subtracted summation.
- Unit-sphere IEEE-754 `f64` naive relative errors: `8.26e-8` ($\epsilon=10^{-5}$), `1.49e-5` ($\epsilon=10^{-6}$), `8.20e-3` ($\epsilon=10^{-7}$), `48.03%` ($\epsilon=10^{-8}$), `100.0%` ($\epsilon=5\times 10^{-9}$).
- The planar mass-quadrupole $Q_{ij}$ and inertia tensor $I_{ij} = I_0\delta_{ij} - Q_{ij}$ satisfy $Q_{xx}+Q_{yy} = I_{xx}+I_{yy} = I_0$ identically (`0.0` residual) with opposite traceless sign $(I_{xx}-I_{yy}) + 2iI_{xy} = -[(Q_{xx}-Q_{yy}) + 2iQ_{xy}]$.

---

## 3. Equilateral-Pole Hopf Holonomy and Theorem G1

**Proposition 3.1 (Collision-free equilateral-pole Hopf chart)** `[G4N, X]`: In complex Jacobi coordinates $z_1 = (\rho_0 - \rho_1)/\sqrt{2}$, $z_2 = (\rho_0 + \rho_1 - 2\rho_2)/\sqrt{6}$ with fixed polar moment $I_0 = \frac23 M L^2$, the unitary chiral basis
$$w_+ = \frac{z_1 + i z_2}{\sqrt{2}}, \qquad w_- = \frac{z_1 - i z_2}{\sqrt{2}}, \qquad |w_+|^2 + |w_-|^2 = 2L^2$$
places the two equilateral triangles at the north/south poles of $S^2$ and collinear collisions on the equator ($\beta = \pi/2$ at $\chi \in \{\pi, \pi/3, -\pi/3\}$). Around the latitude circle $\vartheta = \pi/3$ ($q = \sqrt{3}/2$, $\Omega_{\mathrm{solid}} = \pi$), the zero-angular-momentum connection produces exact physical rotation $\Delta\theta_{\mathrm{phys}} = -\frac12 \Omega_{\mathrm{solid}} = -90.0000^\circ$ with strictly positive minimum separation
$$\min_{t,\, i\neq j} d_{ij}(t) = \sqrt{2-\sqrt{3}}\,L \approx 0.517638\,L.$$
This resolves both the pairwise collisions (`NEG-W2`) and the $+90^\circ$ physical sign mismatch (`NEG-W25`) of the unrotated $(z_1, z_2)$ chart in `WP 030` (machine-checked in `MorpheusHS1.HopfHolonomy`).

**Theorem 3.3 (Theorem G1: Iso-inertial Hopf kinetic-energy wall, `NEG-W3`)** `[G4N]`: Along a meridian quadrupole stroke $q = \sin\vartheta \in (0,1)$,
$$\frac{K_{\mathrm{int}}^{\mathrm{peak}}(q)}{\tfrac12 I_0 \Omega^2} = \frac{q^2}{1 - q^2}, \qquad r_{\max}(q) = L\sqrt{\frac23(1+q)}.$$
On the correspondence regime $q \in [0, 1/2]$, $0 \le q^2/(1-q^2) - q^2 \le \frac{4}{3} q^4$ and $r_{\max}(q) \le L \iff q \le 1/2$. As $q \to 1^-$, $q^2/(1-q^2) \to +\infty$, attaining `1/3` ($q=0.50$), `1` ($q=1/\sqrt{2}$), `289/111 ≈ 2.6036` ($q=0.85$), and `361/39 ≈ 9.2564` ($q=0.95$, $r_{\max} = 1.1402\,L$; machine-checked in `MorpheusHS1.KineticWallG1`, verified numerically to `9.38e-11`). *(Figure 1: `paper/figures/fig1_hopf_holonomy_g1.pdf`.)*

---

## 4. Safe-Perigee Optimal Eccentricity and Open 4-Body Verification (`R1`)

**Proposition 4.1 (`K9`, `K8`, `F35`, Bennu scaling)** `[E→G4N]`:
- Under WGS84 $R_\oplus = 6{,}378.137\text{ km}$ (`NEG-W27`), safe LEO perigee is $r_p = 6{,}978.137\text{ km}$ (`NEG-W1`).
- Optimal safe-perigee eccentricity (`K9`, unique global maximizer proved in `MorpheusHS1.SafePerigeeK9AndSO3`): $e^*_{\mathrm{opt}} = 0.281701557908774$ (`K8` 50% retention root: $e^*_{50} = 0.11501333$).
- Headline safe-perigee rate at $L = 20\text{ km}$ (`I_0 = (2/3)ML^2`, `NEG-W16`): **`199.89 m/s/yr`** (`198.58` at $e=0.25$, `186.68` at $e=0.40$; `4.997 mm/s/yr` at $L=100\text{ m}$).
- Safe-perigee tidal tensions ($M = 1{,}000\text{ kg}$): `0.1173 N` at $L=100\text{ m}$ (`NEG-W5`) and `23.46 N` at $L=20\text{ km}$.
- Bennu ($R=2.5\text{ km}, L=100\text{ m}$, `NEG-W6`): $(L/R)^2 = 7.84\times 10^6\times$ LEO scaling, $a_{\mathrm{quad}} = 2.505\times 10^{-9}\text{ m/s}^2$ (`5.49%` of 1 AU SRP `4.56e-8 m/s^2`), $\Delta v/\mathrm{yr} = 11.69\text{ mm/s/yr}$, tension `3.13e-5 N`. At $\epsilon = 0.0275$ (`F35`), the $O(\epsilon^2)$ quadrupole retains `84.79%`.

### Table 1: Open Planar 4-Body RK4 Benchmark (`R1`, `piece1_sim.py` & `rust/`) `[G4N]`

Run parameters: $\mu=1, M=3, L=0.04, a_0=1, q_{\max}=0.85, k_{\mathrm{sw}}=8$, 5 orbits at 2,000 steps/orbit, radial-reflection-symmetric switching ($\chi = \pi$ inbound, $\chi = 0$ outbound).

| Run | $\Delta E_{\mathrm{osc}}$ | $\Delta E_{\mathrm{tot}}$ | $a_{\mathrm{osc}} / a_{\mathrm{tot}}$ | $\max|\Delta J_{\mathrm{tot}}|$ | Outcome |
|---|---:|---:|---:|---:|---|
| Hopf triad ($e_0=0.20$) | `+0.027083` | `+0.023907` | `1.01839 / 1.01501` | `8.21e-13` | `96.6%` of ideal `0.028038` ($e_{\mathrm{osc}}=0.23944$, $e_{\mathrm{tot}}=0.23280$) |
| Circular null ($e_0=0$) | `+1.15e-5` | `+5.42e-6` | `1.00090 / 1.00031` | `4.02e-13` | `>4,400×` suppressed |
| Unassisted 2-mass Landis | tumble | tumble | $\max|\Delta\theta|=16{,}215.0^\circ$ | — | final spin $\omega_f = 2.199$ |

---

## 5. Three-Dimensional Oblate $J_2$ Symmetry Breaking and Control Subtraction (`R2`)

- **Rodrigues axis (`NEG-W18`, `NEG-W32`) & Noether plane-lock:** The $2\pi/3$ right-handed rotation $R_{\mathrm{tot}} = R_x(+90^\circ) R_z(-90^\circ) \in \mathrm{SO}(3)$ executes the exact 3-cycle $(1,0,0) \mapsto (0,0,-1) \mapsto (0,1,0) \mapsto (1,0,0)$ about true invariant axis $\hat{\mathbf{n}} = (+1, +1, -1)/\sqrt{3}$ (`MorpheusHS1.SafePerigeeK9AndSO3`).
- **Subtracted $L=0$ control (`NEG-W17`):** At simulation oblateness $J_2 R^2 = 0.05$ (`98.3×` real Earth's `5.088e-4` at $r = 9{,}304\text{ km}$), $i_0 = 45^\circ$, 5 orbits (verified identically across Python, Rust, and C++20):
  - Spherical $J_2 = 0$: $|\Delta J_z| = 2.84\times 10^{-13}$, $|\Delta J_\perp| = 2.83\times 10^{-13}$, $i_{\mathrm{end}} = 45.0000^\circ$.
  - Oblate $L = 0$ control: $i_{\mathrm{end}} = 44.3968^\circ$, $p_{\mathrm{end}} = 1.05283$, $|\Delta J_z| = 2.50\times 10^{-13}$.
  - Oblate $L = 0.04$ triad: $i_{\mathrm{end}} = 44.3757^\circ$, $p_{\mathrm{end}} = 1.05002$, $S_z = +0.002150$, coupled Noether $\max|\Delta(L_z + S_z)| = 2.77\times 10^{-13}$.
  - **Subtracted finite-size signal:** $\Delta i_{\mathrm{shape}} = -21.10\text{ mdeg}$, $\Delta p_{\mathrm{shape}} = -0.002815$. *(Figure 2: `paper/figures/fig2_safe_perigee_j2_control.pdf`.)*

---

## 6. Theorem G4: Universal Electrical Heat Wall and Mechanical-Hub Baseline (`D4`)

**Theorem 6.1 (Theorem G4, `NEG-W15`, `NEG-W27`)** `[G4N, X]`: For an iso-inertial spin-tensioned triad ($\omega_{\mathrm{spin}} = 2\Omega_{\max}$, $e = 1/4$, independent electric winches with $f_{\mathrm{elec}} = \eta_{\mathrm{act}}^{-1} - \eta_{\mathrm{reg}} = 37/110$), $I_0$ cancels identically with exact algebraic irrational floor
$$\frac{P_{\mathrm{heat}}^{\mathrm{elec}}(q)}{P_{\mathrm{orb}}(q)} = \frac{37{,}000\sqrt{15}}{14{,}553}\,(1 - q^2)^{-3/2} \approx 9.8468\,(1 - q^2)^{-3/2} = \begin{cases} 9.85\times & (q \to 0^+), \\ 296{,}000\sqrt{5}/43{,}659 \approx 15.16\times & (q = 0.50), \\ 45.59\times & (q = 0.80), \\ 118.90\times & (q = 0.90). \end{cases}$$
A coupled mechanical differential / spring-drum hub ($f_{\mathrm{mech}} = 1.5\%$) transfers centrifugal work elastically across the three arms, reducing waste heat by the exact factor **`740/33 ≈ 22.4242×`** (from `312.2 W` to **`13.92 W`** at $q = 0.50$, i.e., `0.338 × P_orb`).

**Corollary 6.2 (Universal dimensional cancellation and all-orbit cubic global minimum)** `[G4N]`: For ANY positive $(I_0, \mu, r_p, k, f)$ and ANY $(e, q) \in (0, 1)^2$ with $\omega_{\mathrm{spin}} = k\Omega_{\max}$, ALL dimensional parameters $(I_0, \mu, r_p)$ and $\pi$ cancel identically:
$$\frac{P_{\mathrm{heat}}(e, q)}{P_{\mathrm{orb}}(e, q)} = \frac{2 k^3 f}{3}\, h_{G4}(e)\, (1 - q^2)^{-3/2}, \qquad h_{G4}(e) = \frac{(1 + e)^{9/2}}{(3e + e^3)(1 - e)^{3/2}}.$$
Over all $e \in (0, 1)$, $h_{G4}(e)$ attains a unique global minimum at the unique real root $e^*_{G4} = 0.1810828736\ldots$ of the strictly increasing cubic $q_{G4}(e) = 2e^3 - 3e^2 + 6e - 1 = 0$, proving a universal all-orbit electrical waste-heat floor **`9.3216× > 9.3215× > 9.32×`** around any central body at any altitude, eccentricity, or polar inertia (machine-checked in `MorpheusHS1.MechanicalHubG4` and C++20 `FENV`).

### Table 2: Reconciled Hardware Sizing ($q = 0.50$, $L = 20\text{ km}$, $M = 1{,}000\text{ kg}$, $e = 0.25$) `[G4N, X]`

| Metric | Canonical $I_0 = \frac23 M L^2$ | Sensitivity $I_0 = M L^2$ | Notes / Resolution |
|---|---:|---:|---|
| Equilateral circumradius $r_{\mathrm{eq}}$ [km] | `16.330` | `20.000` | Consistent collinear $I_0$ (`NEG-W27`) |
| Full orbital power $P_{\mathrm{orb}}(1)$ [W] | `41.19` | `61.78` | Safe-perigee $e = 0.25$ |
| Circulating winch power $P_{\mathrm{circ}}$ [W] | `928.2` | `1,392.3` | $\omega_{\mathrm{spin}} = 2\Omega_{\max}$ |
| Uncoupled electrical heat $P_{\mathrm{heat}}^{\mathrm{elec}}$ [W] | `312.2` | `468.3` | `15.16×` (universal) |
| **Mechanical spring-drum hub heat** [W] | **`13.92`** | `20.88` | `740/33 ≈ 22.4×` cut (`1.5%` friction loss) |
| Exact peak inertial tension $T_{\mathrm{pk}}$ [N] | `44.70` | `54.74` | `WP 031` printed `62.56 N` (`NEG-W18`) |
| Tapered Zylon tether mass [kg] | `3.93` | `4.81` | Working strain `0.430%` |
| **Flight baseline hardware mass** [kg] | **`45.43`** | `46.31` | vs. 5-yr Hall `100.52 kg` wet / `105.12 kg` dry |

*(Figure 3: `paper/figures/fig3_g4_mechanical_hub_sizing.pdf`.)*

---

## 7. Four-Plane Zero-Unsafe Verification, Mathlib4 Formalization, and Provenance

- **Plane 1 (Freestanding Hardware-`FENV` C++20 UBSan, [`cpp/fenv_oracle.cpp`](cpp/fenv_oracle.cpp)):** `6/6` gates PASS, `0`-byte `g++`/`clang++`/`UBSan` `diff -u`, `0` heap allocs (`nm -u`).
- **Plane 2 (Zero-Crate Pure Rust, [`rust/`](rust/)):** `#![forbid(unsafe_code)]`, `8/8` integration tests & `7/7` CLI gates PASS under `RUSTFLAGS="-F unsafe_code -D warnings"`.
- **Plane 3 (Zero-Dependency Python, [`code/piece1_sim.py`](code/piece1_sim.py)):** `7/7` gates PASS, `1,600/1,600` keyed `SplitMix64` RCT (`seed = 0x484f52495a5f5031`) with bit-exact 3-plane consensus `final_digest = 0x1156b7558c78243a`, order-invariant `seam_xor = 0x9d460e1367514351`, and `seam_fnv1a64 = 0x47b7cea848629049`.
- **Plane 4 (Lean 4.36.0 + Mathlib4 `v4.36.0` & 3-Kernel Palomar Comparator, [`formalization/`](formalization/)):** `23/23` theorems audited via `#print axioms` (`[propext, Classical.choice, Quot.sound]`, `0 sorry`, `0 native_decide`) and accepted across `Lean 4.36.0 + nanoda_bin + con-ron` inside `bwrap`.
- **Epsilon (`Swift++`) Provenance (`[E, X]`):** Internal `Swift++` Library of Alexandria Epochs XXXVI–XXXVII ledgers (`INT-030`, `INT-031`) and zero-Mathlib Lean 4.36.0 integer/rational-bracket certificates (`NEG-W29`) are preserved transparently as author provenance while the open four-plane suite serves as the canonical reproducible verification record. NASA NTRS `19910012850` for Landis (1990/1991) is retained per Round-1 verification.
