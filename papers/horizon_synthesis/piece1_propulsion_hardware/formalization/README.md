# Morpheus Horizon Synthesis Piece I (`HS-I`) — Mathlib4 `v4.36.0` & Palomar 3-Kernel Formalization

Self-contained Lean `4.36.0` + Mathlib4 (`v4.36.0`) formalization backing all `6/6` canonical AMS LaTeX statements plus Section 5 `SO(3)`/Noether plane-lock of Morpheus Horizon Synthesis Piece I (*Shape-Controlled Gravitational Propulsion: Hopf Holonomy, $J_2$ Symmetry Breaking, and Mechanical-Hub Sizing*, GitHub Release `v1.7.1`).

## Modules & Verified Theorems (`23/23`, `0 sorry`, `0 native_decide`, `0 custom axioms`)

| Module | Theorems | Coverage |
|---|---|---|
| [`MorpheusHS1/TidalCancellation.lean`](MorpheusHS1/TidalCancellation.lean) | `6` | Exact 3D cancellation-free tidal acceleration (repaired Eq. 2.1, `NEG-W31`), exact 3D MacCullagh quadrupole second-order Taylor expansion via `HasDerivAt` (repaired Eq. 2.2, `NEG-W32`), 1D radial dumbbell & smooth MacCullagh $O(\epsilon^4)$ correspondence bound ($\le 16\epsilon^4$ on $|\epsilon| \le 1/2$), planar quadrupole-inertia duality (`NEG-W4`) |
| [`MorpheusHS1/HopfHolonomy.lean`](MorpheusHS1/HopfHolonomy.lean) | `7` | Unitary chiral basis $w_\pm = (z_1 \pm i z_2)/\sqrt{2}$ + exact `rhoToJacobi` round-trip, Hopf sphere $\pi(w_+, w_-) \in S^2$, equilateral poles / collinear equator / exact $120^\circ$ equatorial collisions, chiral angular-momentum invariance, `HasDerivAt` horizontal lift for arbitrary time-varying $(\vartheta(t), \varphi(t))$ + `g4nChart` gauge bridge + `intervalIntegral` $-\pi/2$ holonomy, sharp collision-free lower bound $\sqrt{2-\sqrt{3}}\,L$, and `NEG-W2`/`NEG-W25` counterexample |
| [`MorpheusHS1/KineticWallG1.lean`](MorpheusHS1/KineticWallG1.lean) | `3` | Theorem G1 `HasDerivAt` meridian ODE linked to Jacobi & barycentric velocity norms, exact $q^2/(1-q^2)$ wall with Correspondence Kernel `K4` bound $\le \tfrac{4}{3} q^4$ on $[0, 1/2]$ and `Filter.Tendsto ... atTop` blowup as $q \to 1^-$, sharp arm-radius envelope $L\sqrt{\tfrac{2}{3}(1+q)}$ with $r_{\max}(0.95) \in (1.1401, 1.1402)\,L$, and boom-span cap $q \le 1/2$ |
| [`MorpheusHS1/SafePerigeeK9AndSO3.lean`](MorpheusHS1/SafePerigeeK9AndSO3.lean) | `4` | Safe-perigee `K9` derivative & unique global maximizer $e^*_{\mathrm{opt}} \in (0, 1)$ bracketed to 16 digits, unique `K8` root $e^*_{50}$, `F35` / `NEG-W1` / Bennu bounds, `SO(3)` $R_x(+90^\circ) R_z(-90^\circ)$ factorization, exact 3-cycle (`NEG-W32`), universal $+2\pi/3$ Rodrigues formula about $(+1,+1,-1)/\sqrt{3}$ (`NEG-W18`), central-force Noether torque cancellation, and 3-mass zero-momentum plane-lock |
| [`MorpheusHS1/MechanicalHubG4.lean`](MorpheusHS1/MechanicalHubG4.lean) | `3` | Universal Theorem G4 cancellation of ALL dimensional parameters $(I_0, \mu, r_p)$ and $\pi$, exact algebraic irrationals $37{,}000\sqrt{15}/14{,}553$ & $296{,}000\sqrt{5}/43{,}659$ plus certified $q=0.80$ ($45.59\times$) & $q=0.90$ ($118.90\times$) brackets, exact $740/33$ mechanical-hub bypass, and Corollary 6.2 unique all-orbit cubic minimizer $e^*_{G4} \approx 0.181083$ proving $> 9.3215\times$ (`> 9.32×`) across all $(e, q) \in (0, 1)^2$ |
| [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) / [`Audit.lean`](Audit.lean) | `23` | Standalone Mathlib4-only Palomar challenge surface (`491` lines), zero-`sorry` solution, `#print axioms` audit, and 3-kernel `comparator.json` (`Lean 4.36.0 + nanoda_bin + con-ron`) |

## Build & 3-Kernel Verification

```bash
# Build all modules, Audit.lean, and Solution.lean with -DwarningAsError=true -DautoImplicit=false
lake build

# Run full Palomar policy audit + live sandboxed 3-kernel comparator from repository root
python3 tests/palomar_audit.py --self-test --run-comparator \
  --package papers/horizon_synthesis/piece1_propulsion_hardware/formalization
```
