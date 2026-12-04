module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic

/-!
# Morpheus Paper #08 (`PC-II`) — Pillar 1: Triadic Wreath Products, Crans–Fiore–Satyendra Duality & Simply Transitive UTT Census

Establishes Tier F1 Mathlib4 proofs of Theorems 2.1 (`thm:parity`, `NEG-M16`),
2.2 (`thm:nonfusion`, `NEG-M15`, `NEG-M19`), and 3.1 (`thm:census`) of Morpheus Paper #08:
- Hook's `UTT ≅ ℤ_12 ≀ ℤ_2` as a canonical `Group` and `Fintype` (`|UTT| = 288`) with faithful
  permutation representation `uttToPerm : UTT →* Equiv.Perm (Fin 24)`.
- Surjective parity homomorphism `parityHom : UTT →* Multiplicative (ZMod 2)` with
  `Subgroup.closure {genT1, genP, genL, genR} = parityHom.ker` (`|⟨T, PLR⟩| = 144`),
  excluding Hook's order-24 Hamiltonian cycle `Q`.
- Crans–Fiore–Satyendra mutual commutation of `T/I` and `PLR`, `|⟨T/I, PLR⟩| = 288`,
  structural non-isomorphism `IsEmpty (UTT ≃* subTIPLR)` (via universal exponent 12 vs. `orderOf Q = 24`),
  normalizer membership `permI0 ∈ uttToPerm.range.normalizer` vs. `permI0 ∉ uttToPerm.range`,
  and order-1,152 bifurcation `permImaj ∉ uttToPerm.range.normalizer`.
- Complete classification of all 24 simply transitive subgroups of `UTT`: a subgroup `H ≤ UTT`
  acts simply transitively on `Fin 24` iff `H = simplyTransSubgroup u b` for a unique pair
  `(u, b) ∈ (ZMod 12) × (ZMod 12)` with `IsUnit u ∧ (u - 1) * b = 0`, and there are exactly 24
  such pairs.

License: MIT.
-/

@[expose] public section

namespace MorpheusPC2.TriadicWreath

/-- An element `⟨rev, tp, tm⟩` of Hook's Uniform Triadic Transformation wreath product
    `UTT = ℤ_12 ≀ ℤ_2`. -/
@[ext]
structure UTT where
  rev : Bool
  tp  : ZMod 12
  tm  : ZMod 12
  deriving DecidableEq, Repr

/-- Composition `g * h` in Hook's UTT wreath product (`g ∘ h` on triads). -/
def uttMul (g h : UTT) : UTT :=
  if h.rev then
    ⟨!g.rev, h.tp + g.tm, h.tm + g.tp⟩
  else
    ⟨g.rev, h.tp + g.tp, h.tm + g.tm⟩

/-- Identity transformation `⟨false, 0, 0⟩`. -/
def uttOne : UTT := ⟨false, 0, 0⟩

/-- Inverse transformation in `UTT`. -/
def uttInv (g : UTT) : UTT :=
  if g.rev then
    ⟨true, -g.tm, -g.tp⟩
  else
    ⟨false, -g.tp, -g.tm⟩

instance : Mul UTT := ⟨uttMul⟩
instance : One UTT := ⟨uttOne⟩
instance : Inv UTT := ⟨uttInv⟩

@[simp] private lemma utt_mul_def (g h : UTT) : g * h = uttMul g h := rfl
@[simp] private lemma utt_one_def : (1 : UTT) = uttOne := rfl
@[simp] private lemma utt_inv_def (g : UTT) : g⁻¹ = uttInv g := rfl

instance : Group UTT where
  mul_assoc a b c := by
    cases a with | mk ra pa ma =>
    cases b with | mk rb pb mb =>
    cases c with | mk rc pc mc =>
    cases ra <;> cases rb <;> cases rc <;> ext <;> simp [uttMul] <;> ring
  one_mul a := by
    cases a with | mk ra pa ma =>
    cases ra <;> ext <;> simp [uttMul, uttOne]
  mul_one a := by
    cases a with | mk ra pa ma =>
    cases ra <;> ext <;> simp [uttMul, uttOne]
  inv_mul_cancel a := by
    cases a with | mk ra pa ma =>
    cases ra <;> ext <;> simp [uttMul, uttInv, uttOne]

/-- Canonical equivalence `UTT ≃ Bool × ZMod 12 × ZMod 12`. -/
def uttEquiv : UTT ≃ Bool × ZMod 12 × ZMod 12 where
  toFun g := (g.rev, g.tp, g.tm)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv g := by cases g; rfl
  right_inv x := by rcases x with ⟨r, p, m⟩; rfl

instance : Fintype UTT := Fintype.ofEquiv _ uttEquiv.symm

/-- `|UTT| = 288`. -/
theorem card_UTT : Fintype.card UTT = 288 := by
  rw [Fintype.card_congr uttEquiv]
  simp [Fintype.card_prod, ZMod.card]

/-! ### Canonical Generators -/

def genT1 : UTT := ⟨false, 1, 1⟩
def genT3 : UTT := ⟨false, 3, 3⟩
def genT6 : UTT := ⟨false, 6, 6⟩
def genT9 : UTT := ⟨false, 9, 9⟩
def genP  : UTT := ⟨true, 0, 0⟩
def genL  : UTT := ⟨true, 4, 8⟩
def genR  : UTT := ⟨true, 9, 3⟩
def genQ  : UTT := ⟨true, 1, 0⟩
def genLR : UTT := genL * genR
def genS_nauru : UTT := ⟨true, 6, 6⟩
def genG_nauru : UTT := ⟨false, 1, 5⟩

/-! ### Action of `UTT` on the 24 Major/Minor Triads (`Fin 24`) -/

/-- Triad encoding `Fin 24 ≃ Bool × ZMod 12`: `0..11 = (false, r)` (major), `12..23 = (true, r)` (minor). -/
def triadEquiv : Fin 24 ≃ Bool × ZMod 12 where
  toFun v :=
    if v.val < 12 then (false, (v.val : ZMod 12))
    else (true, ((v.val - 12 : ℕ) : ZMod 12))
  invFun x :=
    if x.1 then ⟨12 + x.2.val, by have := x.2.val_lt; omega⟩
    else ⟨x.2.val, by have := x.2.val_lt; omega⟩
  left_inv v := by
    ext
    by_cases h : v.val < 12
    · simp only [h, ↓reduceIte, Bool.false_eq_true]
      exact ZMod.val_natCast_of_lt h
    · simp only [h, ↓reduceIte]
      have hlt : v.val - 12 < 12 := by omega
      have h12 : ((v.val - 12 : ℕ) : ZMod 12).val = v.val - 12 := ZMod.val_natCast_of_lt hlt
      rw [h12]
      omega
  right_inv x := by
    rcases x with ⟨m, r⟩
    cases m
    · simp only [Bool.false_eq_true, ↓reduceIte, r.val_lt, ZMod.natCast_zmod_val]
    · simp only [↓reduceIte]
      have hge : ¬(12 + r.val < 12) := by omega
      simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left, ZMod.natCast_zmod_val]

/-- Action of `g : UTT` on `Bool × ZMod 12`. -/
def uttActPair (g : UTT) (x : Bool × ZMod 12) : Bool × ZMod 12 :=
  if x.1 then
    (xor x.1 g.rev, x.2 + g.tm)
  else
    (xor x.1 g.rev, x.2 + g.tp)

private lemma uttActPair_one (x : Bool × ZMod 12) : uttActPair 1 x = x := by
  rcases x with ⟨m, r⟩
  cases m <;> simp [uttActPair, uttOne]

private lemma uttActPair_mul (g h : UTT) (x : Bool × ZMod 12) :
    uttActPair (g * h) x = uttActPair g (uttActPair h x) := by
  cases g with | mk rg pg mg =>
  cases h with | mk rh ph mh =>
  rcases x with ⟨m, r⟩
  cases rg <;> cases rh <;> cases m <;>
    simp [uttActPair, uttMul] <;> ring

/-- Permutation of `Bool × ZMod 12` induced by `g : UTT`. -/
def uttActEquiv (g : UTT) : Equiv.Perm (Bool × ZMod 12) where
  toFun := uttActPair g
  invFun := uttActPair g⁻¹
  left_inv x := by rw [← uttActPair_mul, inv_mul_cancel, uttActPair_one]
  right_inv x := by rw [← uttActPair_mul, mul_inv_cancel, uttActPair_one]

/-- Faithful permutation representation `uttToPerm : UTT →* Equiv.Perm (Fin 24)`. -/
def uttToPerm : UTT →* Equiv.Perm (Fin 24) where
  toFun g := (triadEquiv.trans (uttActEquiv g)).trans triadEquiv.symm
  map_one' := by
    ext v
    change (triadEquiv.symm (uttActPair 1 (triadEquiv v))).val = v.val
    rw [uttActPair_one, Equiv.symm_apply_apply]
  map_mul' g h := by
    ext v
    change (triadEquiv.symm (uttActPair (g * h) (triadEquiv v))).val =
      (triadEquiv.symm (uttActPair g (triadEquiv (triadEquiv.symm (uttActPair h (triadEquiv v)))))).val
    rw [Equiv.apply_symm_apply, uttActPair_mul]

/-- The action of `UTT` on the 24 triads is faithful (`uttToPerm` is injective). -/
theorem uttToPerm_injective : Function.Injective uttToPerm := by
  intro g h hgh
  have h0 : uttActPair g (false, 0) = uttActPair h (false, 0) := by
    have := congrArg (fun σ : Equiv.Perm (Fin 24) => triadEquiv (σ (triadEquiv.symm (false, 0)))) hgh
    simpa [uttToPerm, uttActEquiv] using this
  have h1 : uttActPair g (true, 0) = uttActPair h (true, 0) := by
    have := congrArg (fun σ : Equiv.Perm (Fin 24) => triadEquiv (σ (triadEquiv.symm (true, 0)))) hgh
    simpa [uttToPerm, uttActEquiv] using this
  cases g with | mk rg pg mg =>
  cases h with | mk rh ph mh =>
  simp [uttActPair] at h0 h1
  ext
  · exact h0.1
  · exact h0.2
  · exact h1.2

/-! ### Pillar 1A: Theorem 2.1 (`thm:parity`, `NEG-M16`) — Even-Parity Obstruction -/

/-- Exact parity homomorphism `ε : UTT →* Multiplicative (ZMod 2)` sending
    `⟨σ, t⁺, t⁻⟩ ↦ (t⁺ + t⁻) mod 2`. -/
def parityHom : UTT →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 12) (ZMod 2) (g.tp + g.tm))
  map_one' := by
    simp [uttOne]
  map_mul' g h := by
    cases g with | mk rg pg mg =>
    cases h with | mk rh ph mh =>
    cases rg <;> cases rh <;>
    · simp only [utt_mul_def, uttMul, Bool.false_eq_true, ↓reduceIte, ← ofAdd_add, ← map_add]
      congr 2
      ring

/-- Canonical parity readout on `Equiv.Perm (Fin 24)` evaluating `((g 0).val + (g 12).val) mod 2`. -/
def uttParityVal (g : Equiv.Perm (Fin 24)) : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd ((((g ⟨0, by decide⟩).val + (g ⟨12, by decide⟩).val : ℕ) : ZMod 2))

lemma uttParityVal_uttToPerm (g : UTT) : uttParityVal (uttToPerm g) = parityHom g := by
  cases g with | mk rg tp tm =>
  unfold uttParityVal parityHom
  apply congrArg Multiplicative.ofAdd
  have h0 : triadEquiv ⟨0, by decide⟩ = (false, 0) := by decide
  have h12 : triadEquiv ⟨12, by decide⟩ = (true, 0) := by decide
  have hcast : ZMod.castHom (by decide : 2 ∣ 12) (ZMod 2) (tp + tm) =
      ((tp.val + tm.val : ℕ) : ZMod 2) := by
    revert tp tm; decide
  rw [hcast]
  cases rg
  · change (((triadEquiv.symm (uttActPair ⟨false, tp, tm⟩ (triadEquiv ⟨0, by decide⟩))).val +
        (triadEquiv.symm (uttActPair ⟨false, tp, tm⟩ (triadEquiv ⟨12, by decide⟩))).val : ℕ) : ZMod 2) = _
    rw [h0, h12]
    simp only [uttActPair, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, zero_add, triadEquiv,
      Equiv.coe_fn_symm_mk]
    push_cast
    have h12z : (12 : ZMod 2) = 0 := by decide
    rw [h12z]; ring
  · change (((triadEquiv.symm (uttActPair ⟨true, tp, tm⟩ (triadEquiv ⟨0, by decide⟩))).val +
        (triadEquiv.symm (uttActPair ⟨true, tp, tm⟩ (triadEquiv ⟨12, by decide⟩))).val : ℕ) : ZMod 2) = _
    rw [h0, h12]
    simp only [uttActPair, Bool.false_eq_true, ↓reduceIte, Bool.xor_true, Bool.not_false,
      Bool.not_true, zero_add, triadEquiv, Equiv.coe_fn_symm_mk]
    push_cast
    have h12z : (12 : ZMod 2) = 0 := by decide
    rw [h12z]; ring

/-- `parityHom` is surjective onto `Multiplicative (ZMod 2)`. -/
theorem parityHom_surjective : Function.Surjective parityHom := by
  intro y
  have hy : y = Multiplicative.ofAdd (0 : ZMod 2) ∨ y = Multiplicative.ofAdd (1 : ZMod 2) := by
    have h01 : Multiplicative.toAdd y = 0 ∨ Multiplicative.toAdd y = 1 := by
      generalize Multiplicative.toAdd y = z
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases h01 with h | h
    · left; rw [← h, ofAdd_toAdd]
    · right; rw [← h, ofAdd_toAdd]
  rcases hy with rfl | rfl
  · exact ⟨1, parityHom.map_one⟩
  · exact ⟨genQ, by decide⟩

/-- The parity kernel `ker(ε)` has exact cardinality `144`. -/
theorem card_ker_parityHom : Fintype.card parityHom.ker = 144 := by
  have h1 : Nat.card UTT = Nat.card (UTT ⧸ parityHom.ker) * Nat.card parityHom.ker := by
    simpa [mul_comm] using Subgroup.card_eq_card_quotient_mul_card_subgroup parityHom.ker
  have hq : Nat.card (UTT ⧸ parityHom.ker) = Nat.card (Multiplicative (ZMod 2)) :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective parityHom parityHom_surjective).toEquiv
  rw [hq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_UTT] at h1
  have h2 : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  rw [h2] at h1
  omega

/-- Subgroup `⟨T, PLR⟩ ≤ UTT`. -/
def subTPLR : Subgroup UTT := Subgroup.closure {genT1, genP, genL, genR}

private lemma zmod12_pow_T1 (n : ℕ) : genT1 ^ n = ⟨false, (n : ZMod 12), (n : ZMod 12)⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih]
    ext <;> simp [HMul.hMul, Mul.mul, uttMul, genT1] <;> ring

private def genAlt : UTT := genLR ^ 5

private lemma genAlt_eq : genAlt = ⟨false, 1, 11⟩ := by decide

private lemma zmod12_pow_Alt (n : ℕ) : genAlt ^ n = ⟨false, (n : ZMod 12), -(n : ZMod 12)⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih, genAlt_eq]
    ext
    · rfl
    · simp [HMul.hMul, Mul.mul, uttMul]; ring
    · simp only [utt_mul_def, uttMul, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      have h11 : (11 : ZMod 12) = -1 := by decide
      rw [h11]; ring

/-- Theorem 2.1 (`thm:parity`, `NEG-M16`): `⟨T, PLR⟩ = ker(ε) ≤ UTT` of exact order `144`,
    and Hook's order-24 Hamiltonian cycle `Q = ⟨-, 1, 0⟩` does NOT belong to `⟨T, PLR⟩`. -/
theorem T_PLR_eq_ker_parityHom : subTPLR = parityHom.ker := by
  apply le_antisymm
  · rw [subTPLR, Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> change parityHom _ = 1 <;> decide
  · intro g hg
    have hT1 : genT1 ∈ subTPLR := Subgroup.subset_closure (by simp)
    have hP  : genP ∈ subTPLR  := Subgroup.subset_closure (by simp)
    have hL  : genL ∈ subTPLR  := Subgroup.subset_closure (by simp)
    have hR  : genR ∈ subTPLR  := Subgroup.subset_closure (by simp)
    have hAlt : genAlt ∈ subTPLR := Subgroup.pow_mem _ (Subgroup.mul_mem _ hL hR) 5
    have hsum : ∃ c k : ℕ, (c : ZMod 12) + (k : ZMod 12) = g.tp ∧
                           (c : ZMod 12) - (k : ZMod 12) = g.tm := by
      have hmod2 : (g.tp.val + g.tm.val) % 2 = 0 := by
        have hker : ZMod.castHom (by decide : 2 ∣ 12) (ZMod 2) (g.tp + g.tm) = 0 := hg
        have hcast : ((g.tp.val + g.tm.val : ℕ) : ZMod 2) = 0 := by
          simpa [map_add, ZMod.castHom_apply] using hker
        rw [ZMod.natCast_eq_zero_iff] at hcast
        omega
      let m := (g.tp.val + g.tm.val) / 2
      let k := (g.tp.val + 12 - m) % 12
      refine ⟨m, k, ?_, ?_⟩
      · have hm2 : 2 * m = g.tp.val + g.tm.val := by omega
        have hmle : m ≤ 12 := by have := g.tp.val_lt; have := g.tm.val_lt; omega
        have h1 : (m : ZMod 12) + (k : ZMod 12) = (g.tp.val : ZMod 12) := by
          have hk : (k : ZMod 12) = ((g.tp.val + 12 - m : ℕ) : ZMod 12) := by
            simp only [k, ZMod.natCast_mod]
          rw [hk, ← Nat.cast_add]
          have heq : m + (g.tp.val + 12 - m) = g.tp.val + 12 := by omega
          rw [heq, Nat.cast_add, show ((12 : ℕ) : ZMod 12) = 0 by decide, add_zero]
        simpa [ZMod.natCast_zmod_val] using h1
      · have hm2 : 2 * m = g.tp.val + g.tm.val := by omega
        have hmle : m ≤ 12 := by have := g.tp.val_lt; have := g.tm.val_lt; omega
        have h2 : (m : ZMod 12) - (k : ZMod 12) = (g.tm.val : ZMod 12) := by
          have hk : (k : ZMod 12) = ((g.tp.val + 12 - m : ℕ) : ZMod 12) := by
            simp only [k, ZMod.natCast_mod]
          rw [hk]
          have hsub : ((g.tp.val + 12 - m : ℕ) : ZMod 12) = (g.tp.val : ZMod 12) + 12 - (m : ZMod 12) := by
            have hle : m ≤ g.tp.val + 12 := by omega
            rw [Nat.cast_sub hle, Nat.cast_add]; rfl
          rw [hsub]
          have h12z : (12 : ZMod 12) = 0 := by decide
          rw [h12z, add_zero]
          have h2m : (2 : ZMod 12) * (m : ZMod 12) = (g.tp.val : ZMod 12) + (g.tm.val : ZMod 12) := by
            have hcast := congrArg (fun n : ℕ => (n : ZMod 12)) hm2
            simpa [Nat.cast_mul, Nat.cast_add] using hcast
          linear_combination h2m
        simpa [ZMod.natCast_zmod_val] using h2
    rcases hsum with ⟨c, k, hck1, hck2⟩
    have hprod : genT1 ^ c * genAlt ^ k = ⟨false, g.tp, g.tm⟩ := by
      rw [zmod12_pow_T1, zmod12_pow_Alt]
      ext
      · rfl
      · simp [HMul.hMul, Mul.mul, uttMul, ← hck1]; ring
      · simp [HMul.hMul, Mul.mul, uttMul, ← hck2]; ring
    have heven_mem : (⟨false, g.tp, g.tm⟩ : UTT) ∈ subTPLR := by
      rw [← hprod]
      exact Subgroup.mul_mem _ (Subgroup.pow_mem _ hT1 c) (Subgroup.pow_mem _ hAlt k)
    cases hg_rev : g.rev
    · have : g = ⟨false, g.tp, g.tm⟩ := by cases g; simp_all
      rw [this]; exact heven_mem
    · have hfact : genP * (⟨false, g.tp, g.tm⟩ : UTT) = g := by
        cases g with | mk rv tp tm =>
        simp only at hg_rev
        subst hg_rev
        ext <;> simp [HMul.hMul, Mul.mul, uttMul, genP]
      rw [← hfact]
      exact Subgroup.mul_mem _ hP heven_mem

theorem card_subTPLR : Nat.card subTPLR = 144 := by
  rw [T_PLR_eq_ker_parityHom, Nat.card_eq_fintype_card]
  exact card_ker_parityHom

theorem genQ_not_mem_subTPLR : genQ ∉ subTPLR := by
  rw [T_PLR_eq_ker_parityHom]
  decide

theorem orderOf_genQ : orderOf genQ = 24 := by
  rw [orderOf_eq_iff (by decide : 0 < 24)]
  refine ⟨by decide, fun m hm hlt => ?_⟩
  interval_cases m <;> decide

/-! ### Pillar 1B: Theorem 2.2 (`thm:nonfusion`, `NEG-M15`, `NEG-M19`) — CFS Duality & Non-Fusion -/

/-- Lewin's pitch-class inversion `I_0 : (r, ±) ↦ (5 - r, ∓)` on `Bool × ZMod 12`. -/
def invI0Pair (x : Bool × ZMod 12) : Bool × ZMod 12 := (!x.1, 5 - x.2)

/-- Involution equivalence `invI0Pair` on `Bool × ZMod 12`. -/
def invI0Equiv : Equiv.Perm (Bool × ZMod 12) where
  toFun := invI0Pair
  invFun := invI0Pair
  left_inv := fun ⟨m, r⟩ => by cases m <;> simp [invI0Pair]
  right_inv := fun ⟨m, r⟩ => by cases m <;> simp [invI0Pair]

/-- Lewin's inversion `I_0` as an element of `Equiv.Perm (Fin 24)`. -/
def permI0 : Equiv.Perm (Fin 24) :=
  (triadEquiv.trans invI0Equiv).trans triadEquiv.symm

/-- Hook's mode-local major inversion `I_maj : (r, +) ↦ (-r, +), (r, -) ↦ (r, -)`. -/
def invImajPair (x : Bool × ZMod 12) : Bool × ZMod 12 :=
  if x.1 then x else (false, -x.2)

/-- Involution equivalence `invImajPair` on `Bool × ZMod 12`. -/
def invImajEquiv : Equiv.Perm (Bool × ZMod 12) where
  toFun := invImajPair
  invFun := invImajPair
  left_inv := fun ⟨m, r⟩ => by cases m <;> simp [invImajPair]
  right_inv := fun ⟨m, r⟩ => by cases m <;> simp [invImajPair]

/-- `I_maj` as an element of `Equiv.Perm (Fin 24)`. -/
def permImaj : Equiv.Perm (Fin 24) :=
  (triadEquiv.trans invImajEquiv).trans triadEquiv.symm

/-- Exact conjugate of `g : UTT` by `I_0`: `⟨σ, -t⁻, -t⁺⟩`. -/
def uttConjI0 (g : UTT) : UTT := ⟨g.rev, -g.tm, -g.tp⟩

theorem permI0_inv : permI0⁻¹ = permI0 := by
  ext v; simp [permI0, invI0Equiv, Equiv.Perm.inv_def]

private lemma uttToPerm_apply (g : UTT) (v : Fin 24) :
    uttToPerm g v = triadEquiv.symm (uttActPair g (triadEquiv v)) := rfl

private lemma permI0_apply (v : Fin 24) :
    permI0 v = triadEquiv.symm (invI0Pair (triadEquiv v)) := rfl

/-- Exact conjugation formula (2.4): `I_0 g I_0⁻¹ = ⟨σ, -t⁻, -t⁺⟩` for all `g : UTT`. -/
theorem permI0_conj_utt (g : UTT) :
    permI0 * uttToPerm g * permI0⁻¹ = uttToPerm (uttConjI0 g) := by
  rw [permI0_inv]
  ext v
  simp only [Equiv.Perm.mul_apply, permI0_apply, uttToPerm_apply, Equiv.apply_symm_apply]
  congr 1
  cases g with | mk rg pg mg =>
  rcases h : triadEquiv v with ⟨m, r⟩
  cases rg <;> cases m <;> simp [invI0Pair, uttActPair, uttConjI0] <;> ring

private lemma permI0_mul_self : permI0 * permI0 = 1 := by
  have h : permI0⁻¹ * permI0 = 1 := inv_mul_cancel permI0
  rwa [permI0_inv] at h

private lemma permI0_conj_T1 (m : ℕ) :
    permI0 * uttToPerm genT1 ^ m * permI0 = uttToPerm genT1 ^ ((12 - m % 12) % 12) := by
  have h1 : permI0 * uttToPerm genT1 ^ m * permI0⁻¹ = uttToPerm (uttConjI0 (genT1 ^ m)) := by
    rw [← map_pow, permI0_conj_utt]
  rw [permI0_inv] at h1
  rw [h1, ← map_pow, zmod12_pow_T1, zmod12_pow_T1]
  congr 1; ext
  · rfl
  · simp only [uttConjI0]
    have hm : (m % 12 : ℕ) ≤ 12 := Nat.le_of_lt (Nat.mod_lt m (by decide))
    rw [ZMod.natCast_mod, Nat.cast_sub hm, ZMod.natCast_mod, show ((12 : ℕ) : ZMod 12) = 0 by decide, zero_sub]
  · simp only [uttConjI0]
    have hm : (m % 12 : ℕ) ≤ 12 := Nat.le_of_lt (Nat.mod_lt m (by decide))
    rw [ZMod.natCast_mod, Nat.cast_sub hm, ZMod.natCast_mod, show ((12 : ℕ) : ZMod 12) = 0 by decide, zero_sub]

/-- Lewin's `I_0` lies outside `UTT` yet normalizes `UTT` inside `Equiv.Perm (Fin 24)`. -/
theorem permI0_not_mem_uttRange : permI0 ∉ uttToPerm.range := by
  rintro ⟨g, hg⟩
  have h0 : uttActPair g (false, 0) = invI0Pair (false, 0) := by
    have := congrArg (fun σ : Equiv.Perm (Fin 24) => triadEquiv (σ (triadEquiv.symm (false, 0)))) hg
    simpa [uttToPerm, uttActEquiv, permI0, invI0Equiv] using this
  have h1 : uttActPair g (false, 1) = invI0Pair (false, 1) := by
    have := congrArg (fun σ : Equiv.Perm (Fin 24) => triadEquiv (σ (triadEquiv.symm (false, 1)))) hg
    simpa [uttToPerm, uttActEquiv, permI0, invI0Equiv] using this
  cases g with | mk rg pg mg =>
  simp [uttActPair, invI0Pair] at h0 h1
  have h2 : (5 : ZMod 12) = 3 := by
    calc (5 : ZMod 12) = pg := h0.2.symm
    _ = 3 := by linear_combination h1.2
  exact absurd h2 (by decide)

theorem permI0_mem_normalizer_uttRange :
    permI0 ∈ Subgroup.normalizer (uttToPerm.range : Set (Equiv.Perm (Fin 24))) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨uttConjI0 g, (permI0_conj_utt g).symm⟩
  · intro hh
    rcases hh with ⟨g, hg⟩
    refine ⟨uttConjI0 g, ?_⟩
    have hconj := permI0_conj_utt (uttConjI0 g)
    have hinv : uttConjI0 (uttConjI0 g) = g := by cases g; simp [uttConjI0]
    rw [hinv] at hconj
    have h1 : permI0 * uttToPerm (uttConjI0 g) * permI0⁻¹ = permI0 * h * permI0⁻¹ := by
      rw [hconj, hg]
    exact mul_left_cancel (mul_right_cancel h1)

/-- Theorem 2.2(b) (`NEG-M19` core): Hook's `I_maj ∈ QUTT` does NOT normalize `UTT`. -/
theorem permImaj_not_mem_normalizer_uttRange :
    permImaj ∉ Subgroup.normalizer (uttToPerm.range : Set (Equiv.Perm (Fin 24))) := by
  rw [Subgroup.mem_normalizer_iff]
  intro hnorm
  have hP : uttToPerm genP ∈ (uttToPerm.range : Set (Equiv.Perm (Fin 24))) := ⟨genP, rfl⟩
  rcases (hnorm (uttToPerm genP)).mp hP with ⟨g, hg⟩
  have h0 : uttActPair g (false, 0) = (true, 0) := by
    have := congrArg (fun σ : Equiv.Perm (Fin 24) => triadEquiv (σ (triadEquiv.symm (false, 0)))) hg
    simpa [uttToPerm, uttActEquiv, permImaj, invImajEquiv, invImajPair, uttActPair, genP,
      Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using this
  have h1 : uttActPair g (false, 1) = (true, -1) := by
    have := congrArg (fun σ : Equiv.Perm (Fin 24) => triadEquiv (σ (triadEquiv.symm (false, 1)))) hg
    simpa [uttToPerm, uttActEquiv, permImaj, invImajEquiv, invImajPair, uttActPair, genP,
      Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using this
  cases g with | mk rg pg mg =>
  simp [uttActPair] at h0 h1
  have hbad : (0 : ZMod 12) = -2 := by
    calc (0 : ZMod 12) = pg := h0.2.symm
    _ = -2 := by linear_combination h1.2
  exact absurd hbad (by decide)

/-- Lewin's `T/I = ⟨T_1, I_0⟩ ≤ Equiv.Perm (Fin 24)`. -/
def subTI : Subgroup (Equiv.Perm (Fin 24)) :=
  Subgroup.closure {uttToPerm genT1, permI0}

/-- Neo-Riemannian `PLR = ⟨P, L, R⟩ ≤ Equiv.Perm (Fin 24)`. -/
def subPLR : Subgroup (Equiv.Perm (Fin 24)) :=
  Subgroup.closure {uttToPerm genP, uttToPerm genL, uttToPerm genR}

/-- Crans–Fiore–Satyendra join `⟨T/I, PLR⟩ = subTI ⊔ subPLR ≤ Equiv.Perm (Fin 24)`. -/
def subTIPLR : Subgroup (Equiv.Perm (Fin 24)) := subTI ⊔ subPLR

private lemma cfs_gen_comm :
    Commute (uttToPerm genT1) (uttToPerm genP) ∧
    Commute (uttToPerm genT1) (uttToPerm genL) ∧
    Commute (uttToPerm genT1) (uttToPerm genR) ∧
    Commute permI0 (uttToPerm genP) ∧
    Commute permI0 (uttToPerm genL) ∧
    Commute permI0 (uttToPerm genR) := by
  have h12 : (12 : ZMod 12) = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change _ * _ = _ * _; ext v
    simp only [Equiv.Perm.mul_apply, uttToPerm_apply, Equiv.apply_symm_apply]; congr 1
    rcases h : triadEquiv v with ⟨m, r⟩; cases m <;> simp [uttActPair, genT1, genP]
  · change _ * _ = _ * _; ext v
    simp only [Equiv.Perm.mul_apply, uttToPerm_apply, Equiv.apply_symm_apply]; congr 1
    rcases h : triadEquiv v with ⟨m, r⟩; cases m <;> simp [uttActPair, genT1, genL] <;> ring
  · change _ * _ = _ * _; ext v
    simp only [Equiv.Perm.mul_apply, uttToPerm_apply, Equiv.apply_symm_apply]; congr 1
    rcases h : triadEquiv v with ⟨m, r⟩; cases m <;> simp [uttActPair, genT1, genR] <;> ring
  · change _ * _ = _ * _; ext v
    simp only [Equiv.Perm.mul_apply, permI0_apply, uttToPerm_apply, Equiv.apply_symm_apply]; congr 1
    rcases h : triadEquiv v with ⟨m, r⟩; cases m <;> simp [invI0Pair, uttActPair, genP]
  · change _ * _ = _ * _; ext v
    simp only [Equiv.Perm.mul_apply, permI0_apply, uttToPerm_apply, Equiv.apply_symm_apply]; congr 1
    rcases h : triadEquiv v with ⟨m, r⟩
    cases m <;> simp [invI0Pair, uttActPair, genL] <;> linear_combination -h12
  · change _ * _ = _ * _; ext v
    simp only [Equiv.Perm.mul_apply, permI0_apply, uttToPerm_apply, Equiv.apply_symm_apply]; congr 1
    rcases h : triadEquiv v with ⟨m, r⟩
    cases m <;> simp [invI0Pair, uttActPair, genR] <;> linear_combination -h12

/-- Crans–Fiore–Satyendra duality: `T/I` and `PLR` commute elementwise in `Equiv.Perm (Fin 24)`. -/
theorem cfs_commute (x : Equiv.Perm (Fin 24)) (hx : x ∈ subTI)
    (y : Equiv.Perm (Fin 24)) (hy : y ∈ subPLR) : x * y = y * x := by
  have h1 : ∀ a ∈ ({uttToPerm genT1, permI0} : Set (Equiv.Perm (Fin 24))),
      ∀ b ∈ ({uttToPerm genP, uttToPerm genL, uttToPerm genR} : Set (Equiv.Perm (Fin 24))),
      Commute a b := by
    intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact cfs_gen_comm.1
    · exact cfs_gen_comm.2.1
    · exact cfs_gen_comm.2.2.1
    · exact cfs_gen_comm.2.2.2.1
    · exact cfs_gen_comm.2.2.2.2.1
    · exact cfs_gen_comm.2.2.2.2.2
  have h2 : ∀ a ∈ ({uttToPerm genT1, permI0} : Set (Equiv.Perm (Fin 24))), Commute a y := by
    intro a ha
    have hyc : y ∈ Subgroup.centralizer ({a} : Set (Equiv.Perm (Fin 24))) := by
      have hle : subPLR ≤ Subgroup.centralizer ({a} : Set (Equiv.Perm (Fin 24))) := by
        rw [subPLR, Subgroup.closure_le]
        intro b hb
        change b ∈ Subgroup.centralizer ({a} : Set (Equiv.Perm (Fin 24)))
        rw [Subgroup.mem_centralizer_iff]
        intro c hc
        rw [Set.mem_singleton_iff] at hc
        rw [hc]
        exact h1 a ha b hb
      exact hle hy
    rw [Subgroup.mem_centralizer_iff] at hyc
    exact hyc a rfl
  have hxc : x ∈ Subgroup.centralizer ({y} : Set (Equiv.Perm (Fin 24))) := by
    have hle : subTI ≤ Subgroup.centralizer ({y} : Set (Equiv.Perm (Fin 24))) := by
      rw [subTI, Subgroup.closure_le]
      intro a ha
      change a ∈ Subgroup.centralizer ({y} : Set (Equiv.Perm (Fin 24)))
      rw [Subgroup.mem_centralizer_iff]
      intro c hc
      rw [Set.mem_singleton_iff] at hc
      rw [hc]
      exact (h2 a ha).symm
    exact hle hx
  rw [Subgroup.mem_centralizer_iff] at hxc
  exact (hxc y rfl).symm

/-- Explicit characterization of `T/I`: every element is `T_1^k` or `T_1^k * I_0`. -/
private lemma mem_subTI_iff (x : Equiv.Perm (Fin 24)) :
    x ∈ subTI ↔ ∃ k : Fin 12, x = uttToPerm genT1 ^ k.val ∨ x = uttToPerm genT1 ^ k.val * permI0 := by
  constructor
  · intro hx
    let S : Subgroup (Equiv.Perm (Fin 24)) :=
      { carrier := {z | ∃ k : Fin 12, z = uttToPerm genT1 ^ k.val ∨ z = uttToPerm genT1 ^ k.val * permI0}
        one_mem' := ⟨⟨0, by decide⟩, Or.inl (by simp)⟩
        mul_mem' := by
          rintro a b ⟨k1, ha⟩ ⟨k2, hb⟩
          have hT12 : uttToPerm genT1 ^ 12 = 1 := by
            rw [← map_pow]; have : genT1 ^ 12 = 1 := by decide
            rw [this, map_one]
          have hIconj : ∀ m : ℕ, permI0 * uttToPerm genT1 ^ m = uttToPerm genT1 ^ ((12 - m % 12) % 12) * permI0 := by
            intro m
            calc permI0 * uttToPerm genT1 ^ m
                = (permI0 * uttToPerm genT1 ^ m * permI0) * permI0 := by rw [mul_assoc, permI0_mul_self, mul_one]
              _ = uttToPerm genT1 ^ ((12 - m % 12) % 12) * permI0 := by rw [permI0_conj_T1]
          have hpowMod : ∀ n : ℕ, uttToPerm genT1 ^ n = uttToPerm genT1 ^ (n % 12) := by
            intro n
            have hdiv := Nat.div_add_mod n 12
            conv_lhs => rw [← hdiv, pow_add, pow_mul, hT12, one_pow, one_mul]
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · refine ⟨⟨(k1.val + k2.val) % 12, Nat.mod_lt _ (by decide)⟩, Or.inl ?_⟩
            rw [← pow_add, hpowMod]
          · refine ⟨⟨(k1.val + k2.val) % 12, Nat.mod_lt _ (by decide)⟩, Or.inr ?_⟩
            rw [← mul_assoc, ← pow_add, hpowMod]
          · refine ⟨⟨(k1.val + (12 - k2.val % 12) % 12) % 12, Nat.mod_lt _ (by decide)⟩, Or.inr ?_⟩
            rw [mul_assoc, hIconj, ← mul_assoc, ← pow_add, hpowMod]
          · refine ⟨⟨(k1.val + (12 - k2.val % 12) % 12) % 12, Nat.mod_lt _ (by decide)⟩, Or.inl ?_⟩
            rw [mul_assoc, ← mul_assoc permI0, hIconj, mul_assoc, permI0_mul_self, mul_one, ← pow_add, hpowMod]
        inv_mem' := by
          rintro a ⟨k, ha⟩
          have hT12 : uttToPerm genT1 ^ 12 = 1 := by
            rw [← map_pow]; have : genT1 ^ 12 = 1 := by decide
            rw [this, map_one]
          rcases ha with rfl | rfl
          · refine ⟨⟨(12 - k.val) % 12, Nat.mod_lt _ (by decide)⟩, Or.inl ?_⟩
            apply inv_eq_of_mul_eq_one_right
            rw [← pow_add]
            have : k.val + (12 - k.val) % 12 = 12 ∨ k.val + (12 - k.val) % 12 = 0 := by omega
            rcases this with h | h <;> rw [h]
            · exact hT12
            · simp
          · refine ⟨k, Or.inr ?_⟩
            apply inv_eq_of_mul_eq_one_right
            calc uttToPerm genT1 ^ k.val * permI0 * (uttToPerm genT1 ^ k.val * permI0)
                = uttToPerm genT1 ^ k.val * (permI0 * uttToPerm genT1 ^ k.val * permI0) := by group
              _ = uttToPerm genT1 ^ (k.val + (12 - k.val % 12) % 12) := by rw [permI0_conj_T1, ← pow_add]
              _ = 1 := by
                have hk : k.val % 12 = k.val := Nat.mod_eq_of_lt k.isLt
                rw [hk]
                have : k.val + (12 - k.val) % 12 = 12 ∨ k.val + (12 - k.val) % 12 = 0 := by omega
                rcases this with h | h <;> rw [h]
                · exact hT12
                · simp }
    have hle : subTI ≤ S := by
      rw [subTI, Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · exact ⟨⟨1, by decide⟩, Or.inl (by simp)⟩
      · exact ⟨⟨0, by decide⟩, Or.inr (by simp)⟩
    exact hle hx
  · rintro ⟨k, rfl | rfl⟩
    · exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _
    · exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
        (Subgroup.subset_closure (by simp))

/-- Every element of `T/I` has order dividing `12`. -/
theorem subTI_pow_twelve (x : Equiv.Perm (Fin 24)) (hx : x ∈ subTI) : x ^ 12 = 1 := by
  rcases (mem_subTI_iff x).mp hx with ⟨k, rfl | rfl⟩
  · rw [← pow_mul, mul_comm, pow_mul, ← map_pow]
    have : genT1 ^ 12 = 1 := by decide
    rw [this, map_one, one_pow]
  · have hsq : (uttToPerm genT1 ^ k.val * permI0) ^ 2 = 1 := by
      rw [sq]
      have hT12 : uttToPerm genT1 ^ 12 = 1 := by
        rw [← map_pow]; have : genT1 ^ 12 = 1 := by decide
        rw [this, map_one]
      calc uttToPerm genT1 ^ k.val * permI0 * (uttToPerm genT1 ^ k.val * permI0)
          = uttToPerm genT1 ^ k.val * (permI0 * uttToPerm genT1 ^ k.val * permI0) := by group
        _ = uttToPerm genT1 ^ (k.val + (12 - k.val % 12) % 12) := by rw [permI0_conj_T1, ← pow_add]
        _ = 1 := by
          have hk : k.val % 12 = k.val := Nat.mod_eq_of_lt k.isLt
          rw [hk]
          have : k.val + (12 - k.val) % 12 = 12 ∨ k.val + (12 - k.val) % 12 = 0 := by omega
          rcases this with h | h <;> rw [h]
          · exact hT12
          · simp
    calc (uttToPerm genT1 ^ k.val * permI0) ^ 12
        = ((uttToPerm genT1 ^ k.val * permI0) ^ 2) ^ 6 := by rw [← pow_mul]
      _ = 1 := by rw [hsq, one_pow]

/-- Explicit characterization of `PLR` inside `UTT`: `{⟨false, r, -r⟩, ⟨true, r, -r⟩}`. -/
private def plrUTT : Subgroup UTT where
  carrier := {g | g.tp + g.tm = 0}
  one_mem' := by simp [uttOne]
  mul_mem' := by
    intro a b ha hb
    cases a with | mk ra pa ma =>
    cases b with | mk rb pb mb =>
    change pa + ma = 0 at ha
    change pb + mb = 0 at hb
    change _ + _ = 0
    cases ra <;> cases rb <;> simp [uttMul] <;> linear_combination ha + hb
  inv_mem' := by
    intro a ha
    cases a with | mk ra pa ma =>
    change pa + ma = 0 at ha
    change _ + _ = 0
    cases ra <;> simp [uttInv] <;> linear_combination -ha

private lemma subPLR_le_map_plrUTT : subPLR ≤ plrUTT.map uttToPerm := by
  rw [subPLR, Subgroup.closure_le]
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl
  · exact ⟨genP, by change genP.tp + genP.tm = 0; decide, rfl⟩
  · exact ⟨genL, by change genL.tp + genL.tm = 0; decide, rfl⟩
  · exact ⟨genR, by change genR.tp + genR.tm = 0; decide, rfl⟩

/-- Every element of `PLR` has order dividing `12`. -/
theorem subPLR_pow_twelve (y : Equiv.Perm (Fin 24)) (hy : y ∈ subPLR) : y ^ 12 = 1 := by
  rcases subPLR_le_map_plrUTT hy with ⟨g, hg, rfl⟩
  rw [← map_pow]
  have h12 : g ^ 12 = 1 := by
    have hsum : g.tp + g.tm = 0 := hg
    cases g with | mk rg pg mg =>
    simp only at hsum
    cases rg
    · have hpow : ∀ n : ℕ, (⟨false, pg, mg⟩ : UTT) ^ n = ⟨false, (n : ZMod 12) * pg, (n : ZMod 12) * mg⟩ := by
        intro n; induction n with
        | zero => ext <;> simp [uttOne]
        | succ k ih =>
          rw [pow_succ, ih]; ext <;> simp [uttMul] <;> ring
      rw [hpow 12]
      ext
      · rfl
      · simp [uttOne, show (12 : ZMod 12) = 0 by decide]
      · simp [uttOne, show (12 : ZMod 12) = 0 by decide]
    · have hsq : (⟨true, pg, mg⟩ : UTT) ^ 2 = 1 := by
        rw [sq]; ext
        · rfl
        · simp [uttMul, uttOne]; exact hsum
        · simp [uttMul, uttOne]; rw [add_comm]; exact hsum
      calc (⟨true, pg, mg⟩ : UTT) ^ 12 = ((⟨true, pg, mg⟩ : UTT) ^ 2) ^ 6 := by rw [← pow_mul]
        _ = 1 := by rw [hsq, one_pow]
  rw [h12, map_one]

/-- Every element of `⟨T/I, PLR⟩` has order dividing `12`. -/
theorem subTIPLR_pow_twelve (g : Equiv.Perm (Fin 24)) (hg : g ∈ subTIPLR) : g ^ 12 = 1 := by
  let P : Subgroup (Equiv.Perm (Fin 24)) :=
    { carrier := {z | ∃ x ∈ subTI, ∃ y ∈ subPLR, z = x * y}
      one_mem' := ⟨1, subTI.one_mem, 1, subPLR.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨x1, hx1, y1, hy1, rfl⟩ ⟨x2, hx2, y2, hy2, rfl⟩
        refine ⟨x1 * x2, subTI.mul_mem hx1 hx2, y1 * y2, subPLR.mul_mem hy1 hy2, ?_⟩
        have hc := cfs_commute x2 hx2 y1 hy1
        calc x1 * y1 * (x2 * y2) = x1 * (y1 * x2) * y2 := by group
          _ = x1 * (x2 * y1) * y2 := by rw [← hc]
          _ = x1 * x2 * (y1 * y2) := by group
      inv_mem' := by
        rintro _ ⟨x, hx, y, hy, rfl⟩
        refine ⟨x⁻¹, subTI.inv_mem hx, y⁻¹, subPLR.inv_mem hy, ?_⟩
        rw [mul_inv_rev]
        exact (cfs_commute x⁻¹ (subTI.inv_mem hx) y⁻¹ (subPLR.inv_mem hy)).symm }
  have hle : subTIPLR ≤ P := sup_le
    (fun x hx => ⟨x, hx, 1, subPLR.one_mem, by simp⟩)
    (fun y hy => ⟨1, subTI.one_mem, y, hy, by simp⟩)
  rcases hle hg with ⟨x, hx, y, hy, rfl⟩
  have hcomm : Commute x y := cfs_commute x hx y hy
  rw [hcomm.mul_pow, subTI_pow_twelve x hx, subPLR_pow_twelve y hy, mul_one]

/-- Theorem 2.2 (`thm:nonfusion`, `NEG-M15` structural non-isomorphism):
    `UTT` and `⟨T/I, PLR⟩` are NOT isomorphic as groups (`IsEmpty (UTT ≃* subTIPLR)`),
    because `Q ∈ UTT` has order `24` (`Q^12 ≠ 1`) while every element of `⟨T/I, PLR⟩` satisfies `g^12 = 1`. -/
theorem not_mulEquiv_UTT_subTIPLR : IsEmpty (UTT ≃* subTIPLR) := by
  refine ⟨fun e => ?_⟩
  have h12 : (e genQ) ^ 12 = 1 := by
    apply Subtype.ext
    simpa using subTIPLR_pow_twelve (e genQ).val (e genQ).property
  have hQ12 : genQ ^ 12 = 1 := by
    apply e.injective
    rw [map_pow, map_one, h12]
  exact absurd hQ12 (by decide)

/-! ### Pillar 1C: Theorem 3.1 (`thm:census`) — Complete 24-Subgroup Simply Transitive UTT Census -/

/-- The parametric subset `H(u, b) = {⟨false, r, u*r⟩} ∪ {⟨true, r, b + u*r⟩}` of `UTT`. -/
def simplyTransSet (u b : ZMod 12) : Set UTT :=
  {g | (!g.rev ∧ g.tm = u * g.tp) ∨ (g.rev ∧ g.tm = b + u * g.tp)}

private lemma zmod12_unit_sq (u : ZMod 12) (hu : IsUnit u) : u * u = 1 := by
  have hcop : Nat.Coprime u.val 12 := (ZMod.isUnit_iff_coprime u.val 12).mp (by simpa using hu)
  revert hcop
  fin_cases u <;> decide

/-- Universal closure criterion: for any unit `u ∈ (ZMod 12)ˣ` and `b : ZMod 12`,
    `simplyTransSet u b` is closed under multiplication iff `(u - 1) * b = 0`. -/
theorem simplyTransSet_mul_closed_iff (u b : ZMod 12) (hu : IsUnit u) :
    (∀ g ∈ simplyTransSet u b, ∀ h ∈ simplyTransSet u b, g * h ∈ simplyTransSet u b) ↔
    (u - 1) * b = 0 := by
  have hu2 : u * u = 1 := zmod12_unit_sq u hu
  constructor
  · intro hmul
    let g0 : UTT := ⟨true, 0, b⟩
    have hg0 : g0 ∈ simplyTransSet u b := Or.inr ⟨rfl, by simp [g0]⟩
    have hsq := hmul g0 hg0 g0 hg0
    rcases hsq with ⟨_, hm⟩ | ⟨hrev, _⟩
    · simp only [utt_mul_def, uttMul, g0, ↓reduceIte, zero_add, add_zero] at hm
      linear_combination -hm
    · simp [utt_mul_def, uttMul, g0] at hrev
  · intro hcond g hg h hh
    cases g with | mk rg pg mg =>
    cases h with | mk rh ph mh =>
    rcases hg with ⟨hrg, hmg⟩ | ⟨hrg, hmg⟩ <;> rcases hh with ⟨hrh, hmh⟩ | ⟨hrh, hmh⟩
    · simp only [Bool.not_eq_true'] at hrg hrh; subst hrg; subst hrh
      left; refine ⟨rfl, ?_⟩
      simp only [utt_mul_def, uttMul, Bool.false_eq_true, ↓reduceIte]
      linear_combination hmg + hmh
    · simp only [Bool.not_eq_true'] at hrg; subst hrg; subst hrh
      right; refine ⟨rfl, ?_⟩
      simp only [utt_mul_def, uttMul, ↓reduceIte]
      linear_combination hmh - u * hmg - pg * hu2
    · simp only [Bool.not_eq_true'] at hrh; subst hrg; subst hrh
      right; refine ⟨rfl, ?_⟩
      simp only [utt_mul_def, uttMul, Bool.false_eq_true, ↓reduceIte]
      linear_combination hmg + hmh
    · subst hrg; subst hrh
      left; refine ⟨rfl, ?_⟩
      simp only [utt_mul_def, uttMul, ↓reduceIte]
      linear_combination hmh - u * hmg - hcond - pg * hu2

/-- Subgroup `H(u, b) ≤ UTT` whenever `IsUnit u` and `(u - 1) * b = 0`. -/
def simplyTransSubgroup (u b : ZMod 12) (hu : IsUnit u) (hcond : (u - 1) * b = 0) :
    Subgroup UTT where
  carrier := simplyTransSet u b
  one_mem' := Or.inl ⟨rfl, by simp [uttOne]⟩
  mul_mem' := fun {a b'} ha hb => (simplyTransSet_mul_closed_iff u b hu).mpr hcond a ha b' hb
  inv_mem' := by
    have hu2 : u * u = 1 := zmod12_unit_sq u hu
    rintro ⟨rg, pg, mg⟩ hg
    rcases hg with ⟨hrg, hmg⟩ | ⟨hrg, hmg⟩
    · simp only [Bool.not_eq_true'] at hrg; subst hrg
      left; refine ⟨rfl, ?_⟩
      simp only [utt_inv_def, uttInv, Bool.false_eq_true, ↓reduceIte]
      linear_combination -hmg
    · subst hrg
      right; refine ⟨rfl, ?_⟩
      simp only [utt_inv_def, uttInv, ↓reduceIte]
      linear_combination u * hmg + hcond + pg * hu2

/-- Predicate that a subgroup `H ≤ UTT` acts simply transitively on `Fin 24`. -/
def IsSimplyTransitive (H : Subgroup UTT) : Prop :=
  ∀ x y : Fin 24, ∃! g : H, uttToPerm g.1 x = y

/-- Every `simplyTransSubgroup u b` acts simply transitively on all `24` triads. -/
theorem simplyTransSubgroup_isSimplyTransitive (u b : ZMod 12)
    (hu : IsUnit u) (hcond : (u - 1) * b = 0) :
    IsSimplyTransitive (simplyTransSubgroup u b hu hcond) := by
  have hu2 : u * u = 1 := zmod12_unit_sq u hu
  intro x y
  rcases hxe : triadEquiv x with ⟨mx, rx⟩
  rcases hye : triadEquiv y with ⟨my, ry⟩
  let rev := xor mx my
  let tp : ZMod 12 :=
    if !mx then ry - rx
    else if !rev then u * (ry - rx)
    else u * (ry - rx - b)
  let tm : ZMod 12 := if rev then b + u * tp else u * tp
  let g0 : UTT := ⟨rev, tp, tm⟩
  have hg0 : g0 ∈ simplyTransSubgroup u b hu hcond := by
    cases hrev : rev
    · exact Or.inl ⟨by simp [g0, hrev], by simp [g0, tm, hrev]⟩
    · exact Or.inr ⟨by simp [g0, hrev], by simp [g0, tm, hrev]⟩
  refine ⟨⟨g0, hg0⟩, ?_, ?_⟩
  · apply triadEquiv.injective
    simp only [uttToPerm_apply, Equiv.apply_symm_apply, hxe, hye]
    cases mx <;> cases my <;> simp only [uttActPair, g0, rev, tp, tm, Bool.xor_false, Bool.xor_true,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · exact Prod.ext rfl (by ring)
    · exact Prod.ext rfl (by ring)
    · exact Prod.ext rfl (by linear_combination (ry - rx - b) * hu2)
    · exact Prod.ext rfl (by linear_combination (ry - rx) * hu2)
  · rintro ⟨g, hg⟩ hgx
    apply Subtype.ext
    have hpair : uttActPair g (mx, rx) = (my, ry) := by
      have := congrArg triadEquiv hgx
      simpa [uttToPerm_apply, hxe, hye] using this
    cases g with | mk rg pg mg =>
    have hrg : rg = rev := by
      have := congrArg Prod.fst hpair
      cases mx <;> cases my <;> cases rg <;> simp [uttActPair, rev] at this ⊢
    subst hrg
    have htm_eq : mg = if rev then b + u * pg else u * pg := by
      rcases hg with ⟨hr, hm⟩ | ⟨hr, hm⟩
      · simp only [Bool.not_eq_true'] at hr
        simp only [hr, Bool.false_eq_true, ↓reduceIte]
        exact hm
      · change rev = true at hr
        simp only [hr, ↓reduceIte]
        exact hm
    have hpg : pg = tp := by
      have hsnd := congrArg Prod.snd hpair
      cases mx <;> cases my <;> simp [uttActPair, rev, tp, htm_eq] at hsnd ⊢
      · linear_combination hsnd
      · linear_combination hsnd
      · linear_combination u * hsnd - pg * hu2
      · linear_combination u * hsnd - pg * hu2
    change (⟨rev, pg, mg⟩ : UTT) = g0
    ext
    · rfl
    · exact hpg
    · exact htm_eq.trans (by rw [hpg])

/-- Complete classification converse: EVERY simply transitive subgroup `H ≤ UTT` equals
    `simplyTransSubgroup u b` for a unique pair `(u, b)` with `IsUnit u ∧ (u - 1) * b = 0`. -/
theorem existsUnique_simplyTransSubgroup (H : Subgroup UTT) (hST : IsSimplyTransitive H) :
    ∃! p : {q : ZMod 12 × ZMod 12 // IsUnit q.1 ∧ (q.1 - 1) * q.2 = 0},
      H = simplyTransSubgroup p.1.1 p.1.2 p.2.1 p.2.2 := by
  let v0 := triadEquiv.symm (false, 0)
  let v1 := triadEquiv.symm (false, 1)
  let w0 := triadEquiv.symm (true, 0)
  rcases hST v0 v1 with ⟨⟨h1, hh1⟩, hh1_act, hh1_uniq⟩
  rcases hST v0 w0 with ⟨⟨g0, hg0⟩, hg0_act, hg0_uniq⟩
  have hh1_pair : uttActPair h1 (false, 0) = (false, 1) := by
    have := congrArg triadEquiv hh1_act
    simpa [uttToPerm, uttActEquiv, v0, v1] using this
  have hg0_pair : uttActPair g0 (false, 0) = (true, 0) := by
    have := congrArg triadEquiv hg0_act
    simpa [uttToPerm, uttActEquiv, v0, w0] using this
  have hh1_rev : h1.rev = false := by
    have := congrArg Prod.fst hh1_pair; simpa [uttActPair] using this
  have hh1_tp : h1.tp = 1 := by
    have := congrArg Prod.snd hh1_pair; simpa [uttActPair] using this
  have hg0_rev : g0.rev = true := by
    have := congrArg Prod.fst hg0_pair; simpa [uttActPair] using this
  have hg0_tp : g0.tp = 0 := by
    have := congrArg Prod.snd hg0_pair; simpa [uttActPair] using this
  let u : ZMod 12 := h1.tm
  let b : ZMod 12 := g0.tm
  have hh1_eq : h1 = ⟨false, 1, u⟩ := by cases h1; simp_all [u]
  have hg0_eq : g0 = ⟨true, 0, b⟩ := by cases g0; simp_all [b]
  have hpow : ∀ n : ℕ, h1 ^ n = ⟨false, (n : ZMod 12), u * (n : ZMod 12)⟩ := by
    intro n; induction n with
    | zero => ext <;> simp [uttOne]
    | succ k ih =>
      rw [pow_succ, ih, hh1_eq]; ext <;> simp [uttMul] <;> ring
  have hmem_plus : ∀ r : ZMod 12, (⟨false, r, u * r⟩ : UTT) ∈ H := by
    intro r
    have h := Subgroup.pow_mem H hh1 r.val
    rw [hpow r.val, ZMod.natCast_zmod_val] at h
    exact h
  have hmem_minus : ∀ r : ZMod 12, (⟨true, r, b + u * r⟩ : UTT) ∈ H := by
    intro r
    have h := Subgroup.mul_mem H hg0 (hmem_plus r)
    have hmul : g0 * (⟨false, r, u * r⟩ : UTT) = ⟨true, r, b + u * r⟩ := by
      rw [hg0_eq]
      ext
      · rfl
      · simp [uttMul]
      · simp [uttMul]; ring
    rw [hmul] at h
    exact h
  have hsub : ∀ g ∈ H, g ∈ simplyTransSet u b := by
    intro g hg
    cases hrev : g.rev
    · left; refine ⟨by simp [hrev], ?_⟩
      let g' : UTT := ⟨false, g.tp, u * g.tp⟩
      have hg' : g' ∈ H := hmem_plus g.tp
      have heq : uttToPerm g' v0 = uttToPerm g v0 := by
        apply triadEquiv.injective
        simp [uttToPerm, uttActEquiv, v0, uttActPair, g', hrev]
      have huniq := (hST v0 (uttToPerm g v0)).choose_spec.2
      have hgg : (⟨g', hg'⟩ : H) = ⟨g, hg⟩ := by
        rw [huniq ⟨g', hg'⟩ heq, huniq ⟨g, hg⟩ rfl]
      exact (congrArg (fun z : H => z.1.tm) hgg).symm
    · right; refine ⟨by simp [hrev], ?_⟩
      let g' : UTT := ⟨true, g.tp, b + u * g.tp⟩
      have hg' : g' ∈ H := hmem_minus g.tp
      have heq : uttToPerm g' v0 = uttToPerm g v0 := by
        apply triadEquiv.injective
        simp [uttToPerm, uttActEquiv, v0, uttActPair, g', hrev]
      have huniq := (hST v0 (uttToPerm g v0)).choose_spec.2
      have hgg : (⟨g', hg'⟩ : H) = ⟨g, hg⟩ := by
        rw [huniq ⟨g', hg'⟩ heq, huniq ⟨g, hg⟩ rfl]
      exact (congrArg (fun z : H => z.1.tm) hgg).symm
  have hu : IsUnit u := by
    rcases hST w0 (triadEquiv.symm (true, 1)) with ⟨⟨k, hk⟩, hk_act, _⟩
    have hk_pair : uttActPair k (true, 0) = (true, 1) := by
      have := congrArg triadEquiv hk_act
      simpa [uttToPerm, uttActEquiv, w0] using this
    have hk_rev : k.rev = false := by
      have := congrArg Prod.fst hk_pair; simpa [uttActPair] using this
    have hk_tm : k.tm = 1 := by
      have := congrArg Prod.snd hk_pair; simpa [uttActPair] using this
    rcases hsub k hk with ⟨_, hm⟩ | ⟨hr, _⟩
    · rw [hk_tm] at hm
      exact IsUnit.of_mul_eq_one k.tp hm.symm
    · simp [hk_rev] at hr
  have hcond : (u - 1) * b = 0 := by
    have hsq : g0 * g0 ∈ H := Subgroup.mul_mem H hg0 hg0
    rcases hsub (g0 * g0) hsq with ⟨_, hm⟩ | ⟨hr, _⟩
    · simp only [utt_mul_def, uttMul, hg0_eq, ↓reduceIte, zero_add, add_zero] at hm
      linear_combination -hm
    · simp [utt_mul_def, uttMul, hg0_eq] at hr
  have hHeq : H = simplyTransSubgroup u b hu hcond := by
    ext g
    constructor
    · exact hsub g
    · rintro (⟨hr, hm⟩ | ⟨hr, hm⟩)
      · cases g with | mk rg pg mg =>
        simp only [Bool.not_eq_true'] at hr hm; subst hr; subst hm
        exact hmem_plus pg
      · cases g with | mk rg pg mg =>
        simp only at hr hm; subst hr; subst hm
        exact hmem_minus pg
  refine ⟨⟨(u, b), hu, hcond⟩, hHeq, ?_⟩
  rintro ⟨⟨u', b'⟩, hu', hcond'⟩ hHeq'
  apply Subtype.ext
  have heq_sub : simplyTransSubgroup u' b' hu' hcond' = simplyTransSubgroup u b hu hcond :=
    hHeq'.symm.trans hHeq
  have hu_eq : u' = u := by
    have hmem : (⟨false, 1, u'⟩ : UTT) ∈ simplyTransSubgroup u b hu hcond := by
      rw [← heq_sub]
      exact Or.inl ⟨rfl, by simp⟩
    rcases hmem with ⟨_, hm⟩ | ⟨hr, _⟩
    · simpa using hm
    · simp at hr
  have hb_eq : b' = b := by
    have hmem : (⟨true, 0, b'⟩ : UTT) ∈ simplyTransSubgroup u b hu hcond := by
      rw [← heq_sub]
      exact Or.inr ⟨rfl, by simp⟩
    rcases hmem with ⟨hr, _⟩ | ⟨_, hm⟩
    · simp at hr
    · simpa using hm
  exact Prod.ext hu_eq hb_eq

/-- Exact count of valid simply transitive `UTT` parameter pairs: `24` (`12 + 4 + 6 + 2`). -/
theorem card_simplyTrans_params :
    Fintype.card {q : ZMod 12 × ZMod 12 // IsUnit q.1 ∧ (q.1 - 1) * q.2 = 0} = 24 := by
  decide

/-- The Nauru generator set `S_Nauru = {⟨-,6,6⟩, ⟨+,1,5⟩, ⟨+,11,7⟩}` lies inside `⟨T, PLR⟩`
    and inside the split `M_5` subgroup `simplyTransSubgroup 5 0` (`S_3 × ℤ_4`, `|H| = 24`). -/
theorem nauru_generators_decomp_and_M5 :
    genS_nauru = genT6 * genP ∧
    genG_nauru = genT3 * (genLR * genLR) ∧
    genS_nauru ∈ simplyTransSubgroup 5 0 (by decide) (by decide) ∧
    genG_nauru ∈ simplyTransSubgroup 5 0 (by decide) (by decide) ∧
    genS_nauru ∈ subTPLR ∧
    genG_nauru ∈ subTPLR := by
  refine ⟨by decide, by decide, Or.inr ⟨rfl, by decide⟩, Or.inl ⟨rfl, by decide⟩, ?_, ?_⟩
  · rw [T_PLR_eq_ker_parityHom]; change parityHom _ = 1; decide
  · rw [T_PLR_eq_ker_parityHom]; change parityHom _ = 1; decide

end MorpheusPC2.TriadicWreath
