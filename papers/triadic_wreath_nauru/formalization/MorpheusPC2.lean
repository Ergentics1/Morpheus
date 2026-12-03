module

public import MorpheusPC2.SpectralSNF
public import MorpheusPC2.TriadicWreath
public import MorpheusPC2.NauruSpectral
public import MorpheusPC2.FrickeVogtQuaternion
public import MorpheusPC2.CongruenceTwinDuality
public import MorpheusPC2.HurwitzDic6

/-!
# Morpheus Paper #08 (`PC-II`) — Umbrella Mathlib4 (`v4.36.0`) Library

Aggregates all six Tier F1 Mathlib4 pillars for Morpheus Paper #08
(*Uniform Triadic Wreath Products, the Nauru Graph, and Dual-Prime $D = 6$ Arithmeticity*):
- `MorpheusPC2.SpectralSNF`: reusable unimodular Smith Normal Form cokernel & scaled rational similarity library.
- `MorpheusPC2.TriadicWreath`: Theorems 2.1, 2.2, and 3.1 (`UTT ≅ ℤ₁₂ ≀ ℤ₂`, CFS duality, 24 simply transitive subgroups).
- `MorpheusPC2.NauruSpectral`: Theorems 4.1, 4.2, and 4.3 (`nauruGraph`, exact `24 × 24` `charpoly`, `5/5` `𝔽₂`-elliptic Bass–Ihara splitting, literal Raynaud cokernel `K(Y)`, `eisensteinNauruIso`).
- `MorpheusPC2.FrickeVogtQuaternion`: Proposition 5.1, Theorems 5.2–5.3, and Corollary 5.4 (Lamé amalgam, universal Fricke–Vogt law on `QuaternionAlgebra`, rational arithmetic uniqueness `x ∈ {1/2, 3/2, 5/2}`, `SU(2)` Wilson holonomy).
- `MorpheusPC2.CongruenceTwinDuality`: Theorems 6.1 and 6.2 (universal twin duality, universal `|SL₂(F)| = q(q² - 1)`, `B₅` ramified-prime ideal `𝔓₅`, Truncated Tetrahedron `G₁₂` exact `charpoly` & minimal polynomial).
- `MorpheusPC2.HurwitzDic6`: Proposition 7.1 and Theorems 7.2–7.3 (`Dic₆`, exact `24 × 24` `charpoly` & `3`-adic Bass–Ihara factorization, literal Raynaud cokernel `K(Z)`, Hurwitz `B₂ = Quaternion ℚ`, universal all-lengths `T₄` freeness).

License: MIT.
-/
