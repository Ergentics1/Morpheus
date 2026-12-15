<!--
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-->

# Morpheus Paper #17 (Incompressible Navier–Stokes Structure) — Mathlib4 `v4.36.0` & Palomar 3-Kernel Formalization

Self-contained Lean `4.36.0` + Mathlib4 (`v4.36.0`) formalization (released under **Apache License 2.0** by **Ergentics LLC**) backing Morpheus Paper #17 (*Analytical, Spectral, and Foundational Structure of the Incompressible Navier–Stokes Equations*, GitHub Release [`v1.9.4`](https://github.com/Ergentics1/Morpheus/releases/tag/v1.9.4), Hexagon Math [`hexagon:2612.01910v2`](https://hexagonmath.org/2612.01910v2)):

- **12/12 (`100%`) research-grade universally quantified theorems** over canonical Mathlib4 `v4.36.0` types (`Measure`, `SFinite`, `Measure.count`, `lintegral`, `eLpNorm`, `lp`, `BoundedContinuousFunction`, `EuclideanSpace`, `ContractingWith`, `ContDiffAt`, `HasFDerivAt`, `fderiv`, `HasDerivAt`, `deriv`, `intervalIntegral`, `Matrix`, `crossProduct`, `ZMod`) — zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms.
- **Modular library architecture:** All Lean files strictly under the `1,250`-line TauCeti/Palomar cap, compiled with `-DwarningAsError=true -DautoImplicit=false`, paired with standalone Mathlib4-only `Challenge.lean`, zero-`sorry` `Solution.lean`, 12-theorem `#print axioms` `Audit.lean`, `formalization.yaml` (`v0.4`), and 3-kernel `comparator.json` (`Lean 4.36.0 + nanoda_bin + con-ron` inside credential-stripped `bwrap`).

## Modules & Verified Theorems (`12/12`, `0 sorry`, `0 native_decide`, `0 custom axioms`)

| Module | Theorems | Coverage & Extensions Beyond Classical Literature |
|---|---|---|
| [`MorpheusNS17/DoubleRieszK12.lean`](MorpheusNS17/DoubleRieszK12.lean) | `2` | Real multivariable `deriv`/`HasDerivAt` gradient & sharp `9/2` ceiling (`NEG-NS2`) and exact `3 × 3` real Hessian of `K₁₂` (symmetry, zero trace, Frobenius `(3/2)√218`, Euler radial `18`, & explicit `Matrix.mulVec` eigenvectors) |
| [`MorpheusNS17/PressureHessianKernel.lean`](MorpheusNS17/PressureHessianKernel.lean) | `2` | Complete `3 × 3` symmetric traceless pressure-Hessian Calderón–Zygmund kernel `K_{ij}` (divergence-freeness `∑_j ∂_j K_{ij} = 0`, harmonicity `Δ K_{ij} = 0`, `O(3)` sphere cancellation) & exact sharp parametric global 3D finite-chord Hörmander theorem for every `α ∈ (0, 1)` on `K_{0,1}` (`21` at `α = 1/2`) and `K_{0,0}` (`28` at `α = 1/2`) with exact attainment (`NEG-NS1`) |
| [`MorpheusNS17/ArakawaEvolution.lean`](MorpheusNS17/ArakawaEvolution.lean) & [`MorpheusNS17/ArakawaWellPosed.lean`](MorpheusNS17/ArakawaWellPosed.lean) | `2` | Extends Arakawa (1966, *J. Comput. Phys.* **1**, Eqs. 38–47): global-in-time existence & uniqueness on all of `ℝ` of the coupled `C¹` 2D Euler–Arakawa ODE (`-Δ_h ψ = ω`, `∑ ψ = 0`, `dω/dt = -J_A(ψ, ω)`) from arbitrary zero-mean `ω₀`, all-time `E, Z, ∑ ω, ℓ∞` conservation, universal `θ`-method energy/enstrophy defect trichotomy for every `θ ∈ ℝ`, unconditional implicit-midpoint (`θ = 1/2`) conservation, and an explicit **Poisson-coupled** (`-Δ_h ψ₀ = ω₀`, `-Δ_h ψ₁ = ω₁`) Forward Euler (`θ = 0`) witness strictly increasing both `E` and `Z` on `(ZMod 3)²` |
| [`MorpheusNS17/CurvedNavierSlip.lean`](MorpheusNS17/CurvedNavierSlip.lean) & [`MorpheusNS17/CurvedSlipConsequences.lean`](MorpheusNS17/CurvedSlipConsequences.lean) | `2` | Extends Iftimie–Sueur (2011, Sec. 2) & Acevedo Tapia–Amrouche–Conca–Ghosh (2019): first-principles Schwarz derivation of curved Navier-slip `P_n(2 S n) = -2 W(u) + ω × n` on arbitrary `C²` level sets `{φ = 0}`, bulk `C²` divergence-free identities `div((u·∇)u) = tr((Du)²)`, `2‖S‖_F² = ‖Du‖_F² + div((u·∇)u) = ‖ω‖² + 2 div((u·∇)u)`, exact normal convective flux `⟨(u·∇)u, n₀⟩ = -⟨W u, u⟩`, real principal curvatures `κ₁ ≤ κ₂`, critical friction thresholds `α ≥ κ₂` & `α ≥ 2 κ₂`, plus `S²` solid-body swirl (`NEG-NS3`) and triaxial-ellipsoid (`α = 0`) / positive-friction `S²` (`α > 0`) Korn rigidity |
| [`MorpheusNS17/MarcinkiewiczInterp.lean`](MorpheusNS17/MarcinkiewiczInterp.lean), [`MorpheusNS17/MarcinkiewiczSharp.lean`](MorpheusNS17/MarcinkiewiczSharp.lean) & [`MorpheusNS17/CalderonLowerBound.lean`](MorpheusNS17/CalderonLowerBound.lean) | `1` | Extends Marcinkiewicz (1939) / Zygmund (1956, Thm. 1) / Calderón (1966): two-sided operator-level `L^{3/2}(μ)` real interpolation directly on Mathlib4 `lintegral` and `eLpNorm` over any `[SFinite μ]` — hard-truncation 1-parameter optimum `243^(1/3)` at `θ = 1/3`, Calderón–Peetre continuous soft-truncation improvement `6 = 216^(1/3) < 243^(1/3)` proving exact `2 C₁ + 4 C₂` universally, and a constructive linear discrete Calderón matrix operator `calderonOp C₁ C₂ N` on `(Fin N, Measure.count)` attaining `> ((729/16)^(1/3) - ε) C₁^(1/3) C₂^(2/3)` for every `ε > 0` |
| [`MorpheusNS17/LeiLinSpace.lean`](MorpheusNS17/LeiLinSpace.lean), [`LeiLinModeSpace.lean`](MorpheusNS17/LeiLinModeSpace.lean), [`LeiLinNavierStokes.lean`](MorpheusNS17/LeiLinNavierStokes.lean), [`LeiLinBernoulli.lean`](MorpheusNS17/LeiLinBernoulli.lean), [`LeiLinPeriodic.lean`](MorpheusNS17/LeiLinPeriodic.lean) & [`LeiLinGevrey.lean`](MorpheusNS17/LeiLinGevrey.lean) | `3` | Extends Lei & Lin (2011, *CPAM* **64**, Thm. 1.1 on `ℝ³`) & Bae (2014) to the 3-torus `𝕋³`: discrete Fourier Wiener bilinear estimate, PDE-derived dissipation trap at `‖u(0)‖_{𝒳⁻¹} < ν` paired with **periodic-only** sharp Bernoulli exponential decay at full linear Stokes rate `e^{-ν t}`, Banach-space global mild existence in the modewise Chemin–Lerner space `E_T = ℓ¹_k (L∞_t 𝒳⁻¹_k ∩ L¹_t 𝒳¹_k)` for `‖u₀‖_{𝒳⁻¹} < ν / 8`, **unconditional** global mild uniqueness across the entire space `E_T` (removing any `< ν / 2` cap via high/low frequency tail splitting), and **periodic-only** instantaneous Gevrey-1 real-analytic smoothing with linear-in-time analyticity radius `r(t) = α ν t` and uniform `e^{-α ν t}` decay for every `α ∈ [0, 1)` with `‖u₀‖_{𝒳⁻¹} < (1 - α) ν / 8` |
| [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) / [`Audit.lean`](Audit.lean) | `12` | Standalone Mathlib4-only Palomar challenge surface, zero-`sorry` solution, 12-theorem `#print axioms` audit, and 3-kernel `comparator.json` (`Lean 4.36.0 + nanoda_bin + con-ron`) |

## Build & 3-Kernel Verification

```bash
# Build all modules, Audit.lean, Solution.lean, and Challenge.lean
lake build && lake build Challenge

# Run full Palomar policy audit + live sandboxed 3-kernel comparator from repository root
python3 -W error tests/palomar_audit.py --self-test --run-comparator \
  --package papers/navier_stokes_structure/formalization
```
