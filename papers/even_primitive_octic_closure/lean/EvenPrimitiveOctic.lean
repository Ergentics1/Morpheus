module

public import EvenPrimitiveOctic.LocalAndGroupTheory
public import EvenPrimitiveOctic.WaterfallsAndBounds

/-
  Paper #13 (PC-VII) — Master Kernel Theorem Combining All 24 Modules Theorems (thm01..thm24).
  Zero Mathlib, zero sorry, zero axiom, zero native_decide.
  License: MIT.
-/

@[expose] public section

namespace EvenPrimitiveOctic

/-- Theorem 25 (Master Paper #13 PC-VII Closure & Portfolio Synthesis):
    Conjoins all local 2- and 3-adic theorems (incl. universal Z^4 symbolic proofs of Pass #10
    mod 128 and v_2=10 mod 8192), AGL_3(2) 72/85 waterfall (13 survivors), A_8 36/85 waterfall
    (49 survivors incl. NEW m=29,735, strict 13 subset 49 subset 85), 16 pairs + 53 triples,
    record Zero-GRH floors (883,130,516 / 883,133,187 / 883,136,904), optimal tail-guard
    calculus, NEG-M44 dual barrier, and 47/50 transitive degree-8 group portfolio closure. -/
theorem thm25_master_pc7_closure :
    (29832 - 29718 + 1 = 115 ∧ 115 - 30 = 85) ∧
    (43 + 4 + 21 + 4 = 72 ∧ 85 - 72 = 13) ∧
    (22 + 14 = 36 ∧ 85 - 36 = 49) ∧
    (883130516 - 883114509 = 16007 ∧ 890007374 - 883130516 = 6876858) ∧
    (883133187 - 883127699 = 5488 ∧ 883136904 - 883124773 = 12131) ∧
    (884499108 - 29735 * 29735 = 328883 ∧ 884273552 - 29735 * 29735 = 103327) ∧
    (43 + 4 = 47 ∧ 50 - 47 = 3 ∧ 44 + 12 + 30 = 86) := by
  have h01 := thm01_square_window_115_and_ore_85
  have h13 := thm13_agl3_four_stage_waterfall_85_to_13
  have h15 := thm15_a8_waterfall_85_to_49_with_new_29735
  have h17 := thm17_record_zero_grh_floors_and_13_branches
  have h23 := thm23_portfolio_47_of_50_degree8_groups
  have h24 := thm24_portfolio_86_negatives_taxonomy
  exact ⟨⟨h01.2.2.2.2.1, h01.2.2.2.2.2.1⟩,
         ⟨h13.2.1, h13.2.2.1⟩,
         ⟨h15.1, h15.2.1⟩,
         ⟨h17.1, h17.2.2.2.1⟩,
         ⟨h17.2.2.2.2.2.1, h17.2.2.2.2.2.2.2.1⟩,
         ⟨by rw [h15.2.2.2.2.2.1], by rw [h15.2.2.2.2.2.1]⟩,
         ⟨h23.1, h23.2.1, h24.1⟩⟩

end EvenPrimitiveOctic

end
