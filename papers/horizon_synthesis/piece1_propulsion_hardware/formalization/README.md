# Morpheus Horizon Synthesis Piece I (`HS-I`) — Mathlib4 `v4.36.0` & Palomar 3-Kernel Formalization

Self-contained Lean `4.36.0` + Mathlib4 (`v4.36.0`) formalization backing Morpheus Horizon Synthesis Piece I (*Shape-Controlled Gravitational Propulsion: Hopf Holonomy, $J_2$ Symmetry Breaking, and Mechanical-Hub Sizing*, GitHub Release `v1.7.3`):

- **Completely proved in Lean (`3/6` canonical AMS statements):** Proposition 2.1 (`prop:cancelfree`), Theorem 3.3 (`thm:G1`), and Corollary 6.2 (`cor:G4_universal`).
- **Analytic / dynamical core proved in Lean (`3/6` partial statements, with classical literature & numerical compute tables explicitly separated):** Proposition 3.1 (`prop:hopf` — classical Stokes' theorem on $S^2$ for arbitrary non-latitude smooth closed loops cited externally), Proposition 4.1 (`prop:K9`) + Section 5 (dimensional WGS84 mission tables & 5-orbit planar/3D $J_2$ RK4 runs `R1`/`R2` verified in Python, Rust, and C++20), and Theorem 6.1 (`thm:G4` — dimensional Watt, Zylon tether mass, and 5-year Hall thruster budgets verified in Python, Rust, and C++20).

## Modules & Verified Theorems (`25/25`, `0 sorry`, `0 native_decide`, `0 custom axioms`)

| Module | Theorems | Coverage |
|---|---|---|
| [`MorpheusHS1/TidalCancellation.lean`](MorpheusHS1/TidalCancellation.lean) | `6` | Exact 3D cancellation-free tidal acceleration (repaired Eq. 2.1, `NEG-W31`), exact 3D MacCullagh quadrupole second-order Taylor expansion (repaired Eq. 2.2, `NEG-W32`, `NEG-E20`) with local derivative link `HasDerivAt (da i) (da' i t) t` on `(-δ, δ)`, literal Peano remainder `(da i t - t² Δa_quad_i) =o[nhds 0] t²`, and `Tendsto` limit `→ 0`, 1D radial dumbbell & smooth MacCullagh $O(\epsilon^4)$ correspondence bound ($\le 16\epsilon^4$ on $|\epsilon| \le 1/2$), planar quadrupole-inertia duality (`NEG-W4`) |
| [`MorpheusHS1/HopfHolonomy.lean`](MorpheusHS1/HopfHolonomy.lean) | `7` | Unitary chiral basis $w_\pm = (z_1 \pm i z_2)/\sqrt{2}$ + exact `rhoToJacobi` round-trip, Hopf sphere $\pi(w_+, w_-) \in S^2$, equilateral poles / collinear equator / exact $120^\circ$ equatorial collisions, chiral angular-momentum invariance, explicit `intervalIntegral` $C^1$ horizontal lift construction + uniqueness + FTC phase holonomy + direct $-\pi(1-\cos\vartheta_0)$ / $-\pi/2$ evaluation on the constructed latitude lift (`NEG-E19`), `g4nChart` gauge bridge, sharp collision-free lower bound $\sqrt{2-\sqrt{3}}\,L$, and `NEG-W2`/`NEG-W25` counterexample |
| [`MorpheusHS1/KineticWallG1.lean`](MorpheusHS1/KineticWallG1.lean) | `4` | Dynamical Theorem G1 general zero-angular-momentum Hopf kinetic-energy law $K_{\mathrm{int}} = \tfrac{1}{2} I_0 (\dot{q}^2/[4(1-q^2)] + \dot{\theta}^2 q^2/(1-q^2))$ with exact $\chi$-independent complex quadrupole $\sum m\rho_a^2 = I_0 q e^{2i\theta}$, zero-spin fixed-shape rigidity ($\dot{\beta}=\dot{\chi}=0 \implies \dot{\theta}=0$), forced constant-latitude longitude circulation ($\dot{\beta}=0, \dot{\theta}=\Omega \neq 0 \implies \dot{\chi} = -2\Omega/\cos\beta \neq 0$ and $K_{\mathrm{int}}/(\tfrac{1}{2} I_0 \Omega^2) = q^2/(1-q^2)$), and universal lower bound $\ge q^2/(1-q^2)$ for $|\dot{\theta}| \ge |\Omega|$ (`NEG-E19`, `NEG-E20`), pure meridian `HasDerivAt` ODE (conditional on $|\dot{q}| = 2|\Omega q|$), Correspondence Kernel `K4` bound $\le \tfrac{4}{3} q^4$ on $[0, 1/2]$ and `Filter.Tendsto ... atTop` blowup as $q \to 1^-$, sharp arm-radius envelope $L\sqrt{\tfrac{2}{3}(1+q)}$ with $r_{\max}(0.95) \in (1.1401, 1.1402)\,L$, and boom-span cap $q \le 1/2$ |
| [`MorpheusHS1/SafePerigeeK9AndSO3.lean`](MorpheusHS1/SafePerigeeK9AndSO3.lean) | `5` | Safe-perigee `K9` derivative & unique global maximizer $e^*_{\mathrm{opt}} \in (0, 1)$ bracketed to 16 digits, unique `K8` root $e^*_{50}$, `F35` / `NEG-W1` / Bennu bounds, `SO(3)` $R_x(+90^\circ) R_z(-90^\circ)$ factorization, exact 3-cycle (`NEG-W32`), universal $+2\pi/3$ Rodrigues formula about $(+1,+1,-1)/\sqrt{3}$ (`NEG-W18`), plus full dynamical König decomposition, Newton-EOM Noether conservation $\mathbf{J}(t) = \mathbf{J}(0)$, zero-spin orbital plane-lock ($\mathbf{R}(t)\cdot\mathbf{J}(0)=\mathbf{V}(t)\cdot\mathbf{J}(0)=0$), and global Grönwall 3-mass zero-momentum plane-lock (`r_a(t)_2 = v_a(t)_2 = acc_a(t)_2 = 0` for all $t \in \mathbb{R}$, `NEG-E19`) |
| [`MorpheusHS1/MechanicalHubG4.lean`](MorpheusHS1/MechanicalHubG4.lean) | `3` | Universal Theorem G4 cancellation of ALL dimensional parameters $(I_0, \mu, r_p)$ and $\pi$, exact algebraic irrationals $37{,}000\sqrt{15}/14{,}553$ & $296{,}000\sqrt{5}/43{,}659$ plus certified $q=0.80$ ($45.59\times$) & $q=0.90$ ($118.90\times$) brackets, exact $740/33$ mechanical-hub bypass, and Corollary 6.2 unique all-orbit cubic minimizer $e^*_{G4} \approx 0.181083$ proving $> 9.3215\times$ (`> 9.32×`) across all $(e, q) \in (0, 1)^2$ |
| [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) / [`Audit.lean`](Audit.lean) | `25` | Standalone Mathlib4-only Palomar challenge surface (`670` lines), zero-`sorry` solution, `#print axioms` audit, and 3-kernel `comparator.json` (`Lean 4.36.0 + nanoda_bin + con-ron`) |

## Build & 3-Kernel Verification

```bash
# Build all modules, Audit.lean, and Solution.lean with -DwarningAsError=true -DautoImplicit=false
lake build

# Run full Palomar policy audit + live sandboxed 3-kernel comparator from repository root
python3 tests/palomar_audit.py --self-test --run-comparator \
  --package papers/horizon_synthesis/piece1_propulsion_hardware/formalization
```
