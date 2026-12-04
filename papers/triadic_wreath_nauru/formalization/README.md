# Morpheus Paper #08 (`PC-II`) — Mathlib4 (`v4.36.0`) & Palomar Formalization

Self-contained **Lean 4.36.0 + Mathlib4 (`v4.36.0`)** formalization and **Palomar Registry** 3-kernel comparator package backing Morpheus Paper #08 (*Uniform Triadic Wreath Products, the Nauru Graph, and Dual-Prime $D = 6$ Arithmeticity*, [`hexagon:2612.00371`](https://hexagonmath.org/2612.00371), GitHub Release `v1.6.0`).

- **Palomar Registry Entry:** [**`PALOMAR-2026-12-04-000029`**](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000029&version=1) (`version=1`, verified commit `09ddfe3ee7b237c75e49f8a9cbe8901ac324bc85`, `48/48` 3-kernel `lake comparator` ACCEPTED)
- **Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (manifest byte-identical to [`formalization/lake-manifest.json`](../../../formalization/lake-manifest.json))
- **Trust Standard:** `0 sorry`, `0 sorryAx`, `0 Lean.ofReduceBool`, `0` custom axioms (`[propext, Quot.sound, Classical.choice]` only), `-DwarningAsError=true -DautoImplicit=false`, repo-wide `module` headers.
- **Palomar Surface:** `48` standalone theorems in [`Challenge.lean`](Challenge.lean) (Mathlib4/core imports only, canonical Mathlib4 types only) discharged by [`Solution.lean`](Solution.lean) and verified inside a `bwrap` sandbox across **3 independent kernels** (`Lean 4.36.0`, `nanoda_bin`, `con-ron`).

## Architecture (`6` Pillars · `73` `#print axioms`-Audited Theorems)

| Module | Paper #08 Coverage | Core Tier F1 / Mathlib4 Results |
| :--- | :--- | :--- |
| [`MorpheusPC2/SpectralSNF.lean`](MorpheusPC2/SpectralSNF.lean) | Shared Engine | Universal unimodular SNF cokernel isomorphism `((Fin n → ℤ) ⧸ im(L)) ≃+ Π_i ZMod (d i)` & `Nat.card`, scaled-similarity invariance of `Matrix.charpoly` & Bass–Ihara determinants, textbook Baker–Norine chip-firing / positive divisor rank / divisorial gonality (`HasPositiveDivisorRank`, `HasDivisorialGonalityAtMost`) directly on `SimpleGraph` |
| [`MorpheusPC2/TriadicWreath.lean`](MorpheusPC2/TriadicWreath.lean) | Thms 2.1, 2.2, 3.1 | `|UTT| = 288`, explicit surjective parity character `ε : uttSubgroup →* Multiplicative (ZMod 2)` with `⟨T, PLR⟩ = ε.ker` (`144`, `Q ∉`, `orderOf Q = 24`), `I_0 ∉ UTT` normalizer vs. `I_maj` non-normalizer, CFS commutation & exponent `12`, `IsEmpty (UTT ≃* ⟨T/I, PLR⟩)`, complete `∃!` classification of all `24` simply transitive subgroups |
| [`MorpheusPC2/NauruSpectral.lean`](MorpheusPC2/NauruSpectral.lean) | Thms 4.1, 4.2, 4.3 | `nauruGraph : SimpleGraph (Fin 24)` (`3`-regular, bipartite, girth `6`), exact `24×24` `charpoly` & Eq. (4.1) Bass–Ihara Weil splitting, complete `WeierstrassCurve (ZMod 2)` smooth elliptic classification (`IsElliptic`, exact `toAffine.Point` counts `1..5`, complete `VariableChange` exhaustion into `5` pairwise non-isomorphic classes, `1 ≤ #E(𝔽₂) ≤ 5`), real gap `2 < √5 < 2√2` & `+30.90%`, literal `AddEquiv` `K(Y)` (`Nat.card = 162,000,000`), textbook Baker–Norine `HasDivisorialGonalityAtMost nauruGraph 6` (`nauru_divisorial_gonality_le_six`), `SimpleGraph.Iso` `{6,3}_{(2,2)} ≃g Y` |
| [`MorpheusPC2/FrickeVogtQuaternion.lean`](MorpheusPC2/FrickeVogtQuaternion.lean) | Prop 5.1, Thms 5.2, 5.3, Cor 5.4 | `padicValInt 2 (q^2 - p^2) ≠ 1`, universal `2×2` Lamé family over any `CommRing`, universal Fricke–Vogt laws on `QuaternionAlgebra K (-3) 0 D_b`, definite window `0 < x < 3`, 3-part rational arithmetic classification on `ℚ` (unconditional `τ(γ_6) ∈ ℤ[1/2] → x.den = 2^k`, derived `2 ∣ x.den ∧ ¬(4 ∣ x.den)` from the `2`-adic Lamé family, bidirectional `↔` `x ∈ {1/2, 3/2, 5/2}`), `B_3`/`B_5` witnesses, `SU(2)` membership (`Matrix.specialUnitaryGroup (Fin 2) ℂ`) & exact Wilson actions `{5/16, 7/16, 19/32, 4/9}` |
| [`MorpheusPC2/CongruenceTwinDuality.lean`](MorpheusPC2/CongruenceTwinDuality.lean) | Thms 6.1, 6.2 | Universal twin duality `τ((jt)a) + τ(ta) = 3` on `QuaternionAlgebra`, universal `|SL₂(F)| = q(q² - 1)` & universal Steinberg generation `SL₂(ZMod p) = ⟨E₁₂, E₂₁⟩`, explicit localized order `𝒪_5(5/2)[1/2] := Subring.closure (range b5Basis52 ∪ {1/2})` with pointwise `ratToZMod 3` `RingHom` surjecting onto `SL₂(ZMod 3)`, genuine rank-4 `B_5` `Subring`s `O52`/`O12 ⊂ ℍ[ℚ, -3, -5]` proved literally maximal among `IsIntegral ℤ` subrings with actual `star`-Gram `det = 25`, genuine two-sided ramified ideal `𝔓_5 = b·𝒪_5 = 𝒪_5·b` with `𝔓_5² ⊆ 5·𝒪_5`, normalizers, and mod-5 counts `25`/`150` derived directly from `qNrd`, plus `G_12 = Y / ⟨g_2⟩` exact `12×12` `charpoly` & minimal polynomial |
| [`MorpheusPC2/HurwitzDic6.lean`](MorpheusPC2/HurwitzDic6.lean) | Prop 7.1, Thms 7.2, 7.3 | `Dic₆` (`|Dic₆| = 24`, unique involution `x^6`), `4`-regular bipartite `dic6Graph` (`K_{4,4}` quotient), exact `24×24` `charpoly` with `(X^2 - 3)^4` & `3`-adic Bass–Ihara with `(1 + 3X^2 + 9X^4)^4`, literal `AddEquiv` `K(Z)` (`Nat.card = 429,923,020,800`), textbook Baker–Norine `HasDivisorialGonalityAtMost dic6Graph 8`, Hurwitz `B_2` amalgam & corrected `w_4 = 5 + 6i - 2j + 4k`, genuine `RingHom` `hurwitzMod3Hom` proving **universal all-lengths `T_4` projective non-scalarity & projective word injectivity** on `Quaternion ℤ`, and explicit localized Hurwitz maximal order `𝒪_2[1/3] := Subring.closure {i, j, k, (1+i+j+k)/2, 1/3}` with pointwise `ratToZMod 5` `RingHom` surjecting onto `SL₂(ZMod 5)` |

## Reproduce Locally

```bash
# 1. Fetch Mathlib4 v4.36.0 oleans (or hardlink from top-level formalization/.lake/packages)
(cd papers/triadic_wreath_nauru/formalization && lake exe cache get && lake build)

# 2. Run live Lean.collectAxioms statement-ledger audit (Python or zero-crate Pure Rust)
python3 tests/formalization_audit.py --self-test --live-lean
cargo run --release --manifest-path tests/formalization_rust/Cargo.toml -- --self-test --live-lean

# 3. Run static Palomar audit (7/7 traps incl. NEG-E17 P7) + live sandboxed 3-kernel comparator
python3 tests/palomar_audit.py --self-test --run-comparator --package papers/triadic_wreath_nauru/formalization
cargo run --release --manifest-path tests/formalization_rust/Cargo.toml -- --run-comparator --package papers/triadic_wreath_nauru/formalization
```
