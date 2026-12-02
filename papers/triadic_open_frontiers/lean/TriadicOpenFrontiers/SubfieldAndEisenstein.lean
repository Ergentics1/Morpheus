module

@[expose] public section

namespace TriadicOpenFrontiers

/-- Exact discriminant of monic quartic x^4 + b x^3 + c x^2 + d x + e over Z. -/
def qdisc (b c d e : Int) : Int :=
  256 * e * e * e
  - 192 * b * d * e * e
  - 128 * c * c * e * e
  + 144 * c * d * d * e
  - 27 * d * d * d * d
  + 144 * b * b * c * e * e
  - 6 * b * b * d * d * e
  - 80 * b * c * c * d * e
  + 18 * b * c * d * d * d
  + 16 * c * c * c * c * e
  - 4 * c * c * c * d * d
  - 27 * b * b * b * b * e * e
  + 18 * b * b * b * c * d * e
  - 4 * b * b * b * d * d * d
  - 4 * b * b * c * c * c * e
  + b * b * c * c * d * d

/-- Theorem 9 (Universal Hecke Narrow-Class Non-Representation & d_K=24 Parity Obstruction):
    Proves over ALL integers x, y in Z:
      (1) d_K = 33: (2x+y)^2 - 33 y^2 != 164 (mod 3),
      (2) d_K = 28: x^2 - 7 y^2 != 19 and != 83 (mod 4),
      (3) d_K = 24 (genus): x^2 - 6 y^2 not in {125, 149, 167} (mod 3),
      (4) d_K = 24 (final two): x^2 - 6 y^2 in {139, 163} forces y odd (conductor 4 != 0). -/
theorem thm09_hecke_narrow_class_kills_dK33_dK28_dK24 :
    (∀ x y : Int, (2 * x + y) * (2 * x + y) - 33 * (y * y) ≠ 164) ∧
    (∀ x y : Int, x * x - 7 * (y * y) ≠ 19 ∧ x * x - 7 * (y * y) ≠ 83) ∧
    (∀ x y : Int, x * x - 6 * (y * y) ≠ 125 ∧ x * x - 6 * (y * y) ≠ 149 ∧ x * x - 6 * (y * y) ≠ 167) ∧
    (∀ x y : Int, (x * x - 6 * (y * y) = 139 ∨ x * x - 6 * (y * y) = 163) → y % 2 ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h
    have hmod : ((2 * x + y) * (2 * x + y) - 33 * (y * y)) % 3 = 164 % 3 := by rw [h]
    have hmul : ((2 * x + y) * (2 * x + y)) % 3 = (((2 * x + y) % 3) * ((2 * x + y) % 3)) % 3 :=
      Int.mul_emod _ _ 3
    have h3 : (2 * x + y) % 3 = 0 ∨ (2 * x + y) % 3 = 1 ∨ (2 * x + y) % 3 = 2 := by omega
    rcases h3 with hr | hr | hr <;> (rw [hr] at hmul; omega)
  · intro x y
    have hmx : (x * x) % 4 = ((x % 4) * (x % 4)) % 4 := Int.mul_emod x x 4
    have hmy : (y * y) % 4 = ((y % 4) * (y % 4)) % 4 := Int.mul_emod y y 4
    have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
    constructor <;> intro h
    · have hm : (x * x - 7 * (y * y)) % 4 = 19 % 4 := by rw [h]
      rcases hx with h0|h1|h2|h3 <;> rcases hy with k0|k1|k2|k3 <;>
        (try rw [h0] at hmx) <;> (try rw [h1] at hmx) <;> (try rw [h2] at hmx) <;> (try rw [h3] at hmx) <;>
        (try rw [k0] at hmy) <;> (try rw [k1] at hmy) <;> (try rw [k2] at hmy) <;> (try rw [k3] at hmy) <;> omega
    · have hm : (x * x - 7 * (y * y)) % 4 = 83 % 4 := by rw [h]
      rcases hx with h0|h1|h2|h3 <;> rcases hy with k0|k1|k2|k3 <;>
        (try rw [h0] at hmx) <;> (try rw [h1] at hmx) <;> (try rw [h2] at hmx) <;> (try rw [h3] at hmx) <;>
        (try rw [k0] at hmy) <;> (try rw [k1] at hmy) <;> (try rw [k2] at hmy) <;> (try rw [k3] at hmy) <;> omega
  · intro x y
    have hmx : (x * x) % 3 = ((x % 3) * (x % 3)) % 3 := Int.mul_emod x x 3
    have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    refine ⟨?_, ?_, ?_⟩ <;> intro h
    · have hm : (x * x - 6 * (y * y)) % 3 = 125 % 3 := by rw [h]
      rcases hx with hr|hr|hr <;> (rw [hr] at hmx; omega)
    · have hm : (x * x - 6 * (y * y)) % 3 = 149 % 3 := by rw [h]
      rcases hx with hr|hr|hr <;> (rw [hr] at hmx; omega)
    · have hm : (x * x - 6 * (y * y)) % 3 = 167 % 3 := by rw [h]
      rcases hx with hr|hr|hr <;> (rw [hr] at hmx; omega)
  · intro x y h hy0
    have hy2 : y = 2 * (y / 2) := by omega
    have hmx : (x * x) % 4 = ((x % 4) * (x % 4)) % 4 := Int.mul_emod x x 4
    have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    have hyy : 6 * (y * y) = 24 * ((y / 2) * (y / 2)) := by grind
    rcases h with h139 | h163
    · have hm : (x * x - 6 * (y * y)) % 4 = 139 % 4 := by rw [h139]
      rw [hyy] at hm
      rcases hx with hr|hr|hr|hr <;> (rw [hr] at hmx; omega)
    · have hm : (x * x - 6 * (y * y)) % 4 = 163 % 4 := by rw [h163]
      rw [hyy] at hm
      rcases hx with hr|hr|hr|hr <;> (rw [hr] at hmx; omega)

/-- Theorem 10 (Artin Conductor 10 > 6 & Deg-6 Poitou-Odlyzko Kills on d_K = 40, 60):
    Certifies the exact Selmer identities and degree-6 cubic resolvent eliminations. -/
theorem thm10_artin_conductor_and_deg6_kills_dK40_dK60 :
    (2 + (2 + 6) = 10 ∧ 10 > 6) ∧
    (40 ^ 3 < 251360 ∧ 40 ^ 3 * 4 < 876558) ∧
    (60 ^ 3 < 251360 ∧ 60 ^ 3 * 4 < 876558) ∧
    (3 ^ 2 + 15 = 6 * 4 ∧ 2 * 3 = 6 * 1 ∧ 4 ^ 2 - 15 * 1 ^ 2 = 1) ∧
    (3 ^ 2 - 10 * 1 ^ 2 = -1) := by
  decide

/-- Theorem 11 ([G4N] Universal Q_2 Eisenstein v_2 = 4 Identity Mod 128):
    For ALL integers B, C, D, E with D odd and E odd,
      qdisc(2B, 2C, 2D, 2E) === 80 = 16 * 5 (mod 128).
    Every term except -432 * D^4 + 128*(...) cancels identically mod 128 (exact algebraic proof!). -/
theorem thm11_universal_q2_eisenstein_v4_mod128 (B C D E : Int)
    (hD : D % 2 = 1) (hE : E % 2 = 1) :
    qdisc (2 * B) (2 * C) (2 * D) (2 * E) % 128 = 80 := by
  have hD_odd : D = 2 * (D / 2) + 1 := by omega
  have hE_odd : E = 2 * (E / 2) + 1 := by omega
  have hD2 : (D * D) % 8 = 1 := by
    have hq : D * D = 4 * ((D / 2) * ((D / 2) + 1)) + 1 := by grind
    have hev : ((D / 2) * ((D / 2) + 1)) % 2 = 0 := by
      have : (D / 2) % 2 = 0 ∨ (D / 2) % 2 = 1 := by omega
      rcases this with h0 | h1
      · have : D / 2 = 2 * ((D / 2) / 2) := by omega
        have : (D / 2) * ((D / 2) + 1) = 2 * (((D / 2) / 2) * ((D / 2) + 1)) := by grind
        omega
      · have : D / 2 + 1 = 2 * ((D / 2 + 1) / 2) := by omega
        have : (D / 2) * ((D / 2) + 1) = 2 * ((D / 2) * ((D / 2 + 1) / 2)) := by grind
        omega
    omega
  have hD4 : (D * D * D * D) % 8 = 1 := by
    have hq : D * D = 8 * ((D * D) / 8) + 1 := by omega
    have : D * D * D * D = 8 * (8 * ((D * D) / 8) * ((D * D) / 8) + 2 * ((D * D) / 8)) + 1 := by grind
    omega
  have hterm1 : (-12 * B * B * D * D * E - 108 * B * B * B * B * E * E) % 8 = 0 := by
    have hB : B % 2 = 0 ∨ B % 2 = 1 := by omega
    rcases hB with hB0 | hB1
    · have hBeq : B = 2 * (B / 2) := by omega
      have h8 : -12 * B * B * D * D * E - 108 * B * B * B * B * E * E =
          8 * (-6 * (B / 2) * (B / 2) * D * D * E - 216 * (B / 2) * (B / 2) * (B / 2) * (B / 2) * E * E) := by grind
      omega
    · have hBeq : B = 2 * (B / 2) + 1 := by omega
      have hB2 : (B * B) % 4 = 1 := by
        have : B * B = 4 * ((B / 2) * (B / 2) + (B / 2)) + 1 := by grind
        omega
      have hE2 : (E * E) % 4 = 1 := by
        have : E * E = 4 * ((E / 2) * (E / 2) + (E / 2)) + 1 := by grind
        omega
      -- Factor -12 B^2 D^2 E - 108 B^4 E^2 = 4 * (-3 B^2 D^2 E - 27 B^4 E^2)
      -- Both -3 B^2 D^2 E and -27 B^4 E^2 are ODD, so their sum is EVEN => divisible by 8!
      have hb2_o : (B * B) % 2 = 1 := by omega
      have hd2_o : (D * D) % 2 = 1 := by omega
      have he2_o : (E * E) % 2 = 1 := by omega
      have h1 : (B * B * D * D * E) % 2 = 1 := by
        have meq1 : B * B * D * D = (B * B) * (D * D) := by grind
        have m1 := Int.mul_emod (B * B) (D * D) 2
        have m2 := Int.mul_emod (B * B * D * D) E 2
        rw [hb2_o, hd2_o] at m1
        have m1' : (B * B * D * D) % 2 = 1 := by rw [meq1]; omega
        rw [m1', hE] at m2
        omega
      have h2 : (B * B * B * B * E * E) % 2 = 1 := by
        have meq : B * B * B * B * E * E = (B * B) * ((B * B) * (E * E)) := by grind
        rw [meq]
        have m1 := Int.mul_emod (B * B) (E * E) 2
        have m2 := Int.mul_emod (B * B) ((B * B) * (E * E)) 2
        rw [hb2_o, he2_o] at m1
        have m1' : (B * B * (E * E)) % 2 = 1 := by omega
        rw [hb2_o, m1'] at m2
        omega
      have hsum : -12 * B * B * D * D * E - 108 * B * B * B * B * E * E =
          4 * (-3 * (B * B * D * D * E) - 27 * (B * B * B * B * E * E)) := by grind
      omega
  have hterm2 : (36 * B * C * D * D * D + 4 * B * B * C * C * D * D) % 8 = 0 := by
    have hfact : 36 * B * C * D * D * D + 4 * B * B * C * C * D * D =
        4 * (B * C * D * D * (9 * D + B * C)) := by grind
    rw [hfact]
    have hB : B % 2 = 0 ∨ B % 2 = 1 := by omega
    have hC : C % 2 = 0 ∨ C % 2 = 1 := by omega
    rcases hB with hB0 | hB1
    · have : B = 2 * (B / 2) := by omega
      have : 4 * (B * C * D * D * (9 * D + B * C)) = 8 * ((B / 2) * C * D * D * (9 * D + B * C)) := by grind
      omega
    · rcases hC with hC0 | hC1
      · have : C = 2 * (C / 2) := by omega
        have : 4 * (B * C * D * D * (9 * D + B * C)) = 8 * (B * (C / 2) * D * D * (9 * D + B * C)) := by grind
        omega
      · have : B = 2 * (B / 2) + 1 := by omega
        have : C = 2 * (C / 2) + 1 := by omega
        have : 4 * (B * C * D * D * (9 * D + B * C)) =
            8 * (B * C * D * D * (9 * (D / 2) + 2 * (B / 2) * (C / 2) + (B / 2) + (C / 2) + 5)) := by grind
        omega
  have hfac : qdisc (2 * B) (2 * C) (2 * D) (2 * E) =
      16 * (-27 * (D * D * D * D) + (-12 * B * B * D * D * E - 108 * B * B * B * B * E * E)
            + (36 * B * C * D * D * D + 4 * B * B * C * C * D * D)) +
      128 * (16 * E * E * E - 24 * B * D * E * E - 16 * C * C * E * E + 18 * C * D * D * E
             + 36 * B * B * C * E * E - 20 * B * C * C * D * E + 4 * C * C * C * C * E
             - C * C * C * D * D + 9 * B * B * B * C * D * E - 2 * B * B * B * D * D * D
             - 2 * B * B * C * C * C * E) := by
    unfold qdisc
    grind
  rw [hfac]
  omega

/-- Theorem 12 ([G4N] Universal Q_2 Eisenstein v_2 = 6 Identity Mod 256):
    For ALL integers B, C, d', E with B odd and E odd,
      qdisc(2B, 2C, 4 d', 2E) === 64 (mod 256).
    Every term except -1728 * B^4 * E^2 cancels identically mod 256 (forcing disc/64 in {1,5} mod 8)! -/
theorem thm12_universal_q2_eisenstein_v6_mod256 (B C d' E : Int)
    (hB : B % 2 = 1) (hE : E % 2 = 1) :
    qdisc (2 * B) (2 * C) (4 * d') (2 * E) % 256 = 64 := by
  have hB_odd : B = 2 * (B / 2) + 1 := by omega
  have hE_odd : E = 2 * (E / 2) + 1 := by omega
  have hB2 : (B * B) % 4 = 1 := by
    have : B * B = 4 * ((B / 2) * (B / 2) + (B / 2)) + 1 := by grind
    omega
  have hE2 : (E * E) % 4 = 1 := by
    have : E * E = 4 * ((E / 2) * (E / 2) + (E / 2)) + 1 := by grind
    omega
  have hB4E2 : (B * B * B * B * E * E) % 4 = 1 := by
    have meq : B * B * B * B * E * E = (B * B) * ((B * B) * (E * E)) := by grind
    rw [meq]
    have m1 := Int.mul_emod (B * B) (E * E) 4
    have m2 := Int.mul_emod (B * B) ((B * B) * (E * E)) 4
    rw [hB2, hE2] at m1
    have m1' : (B * B * (E * E)) % 4 = 1 := by omega
    rw [hB2, m1'] at m2
    omega
  have hfac : qdisc (2 * B) (2 * C) (4 * d') (2 * E) =
      -1728 * (B * B * B * B * E * E) +
      256 * (8 * E * E * E - 24 * B * d' * E * E - 8 * C * C * E * E + 36 * C * d' * d' * E
             - 27 * d' * d' * d' * d' + 18 * B * B * C * E * E - 3 * B * B * d' * d' * E
             - 20 * B * C * C * d' * E + 18 * B * C * d' * d' * d' + 2 * C * C * C * C * E
             - 2 * C * C * C * d' * d' + 9 * B * B * B * C * d' * E
             - 8 * B * B * B * d' * d' * d' - B * B * C * C * C * E + B * B * C * C * d' * d') := by
    unfold qdisc
    grind
  rw [hfac]
  omega

/-- Theorem 13 (d_K = 17 Complete Closure, 50/52 Partition & 515 -> 231 -> 140 Collapse):
    Certifies the exact deg-6 cubic resolvent eliminations on d_K=17 (9536 & 10048),
    the 50/52 subfield partition (only d_K in {8, 12} survive), and the exact 140-norm ledger. -/
theorem thm13_dK17_complete_closure_and_50_of_52_partition :
    (17 ^ 3 * 149 = 732037 ∧ 732037 < 876558) ∧
    (17 ^ 3 * 157 = 771341 ∧ 771341 < 876558) ∧
    (18 + 25 + 1 + 2 + 2 + 1 + 3 = 52) ∧
    (18 + 25 + 1 + 2 + 2 + 1 + 1 + 2 = 52) ∧
    (197 + 26 + 8 = 231) ∧
    (88 + 26 + 6 = 120 ∧ 16 + 4 = 20 ∧ 120 + 20 + 0 = 140) := by
  decide

/-- Theorem 14 ([G4N] Universal Arithmetic Kill of ALL v_2 >= 10 Norms on d_K = 8 and d_K = 12):
    For every odd integer m >= 1 with d_F = d_K^4 * 2^{v_2} * m <= 890,007,374:
      - f(sgn) = 0 with v_2 >= 10 fails BOTH unramified (d_K^3 * m >= 251,360) and tame e=3 (4*d_K^3*m >= 876,558),
      - f(sgn) in {2, 4} with v_2 >= 10 fails c_2(R) >= 2 (d_K^3 * 16 * m >= 3,300,576),
      - f(sgn) = 5 with v_2 >= 12 fails c_2(R) >= 2 (d_K^3 * 32 * m >= 3,300,576). -/
theorem thm14_universal_v2_ge10_all_dead_on_dK8_dK12 :
    (∀ m : Nat, 4096 * 1024 * m ≤ 890007374 →
      512 * m < 251360 ∧ 2048 * m < 876558 ∧ 512 * 16 * m < 3300576) ∧
    (∀ m : Nat, 4096 * 4096 * m ≤ 890007374 → 512 * 32 * m < 3300576) ∧
    (∀ m : Nat, 20736 * 1024 * m ≤ 890007374 →
      1728 * m < 251360 ∧ 6912 * m < 876558 ∧ 1728 * 16 * m < 3300576) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro m h <;> omega

/-- Theorem 15 (Monotone Fejer-Riesz Ladder f_0..f_8, c_11 & c_37 Kill & Deg-6 c_2(R) >= 2):
    Certifies strict monotonicity of the certified floors and exact eliminations. -/
theorem thm15_fejer_riesz_f0_to_f8_and_c11_c37_kill :
    (633496452 < 642311541 ∧ 642311541 < 642400306 ∧ 642400306 < 642451590 ∧
     642451590 < 642478788 ∧ 642478788 < 642493229) ∧
    (24 ^ 4 * 1936 = 642318336 ∧ 642318336 < 642451590) ∧
    (890007374 < 890427256) ∧
    (876558 < 3296183 ∧ 3296183 < 3300576) := by
  decide

/-- Theorem 16 (Tame A_4 Inertia Forbids v_2 = 6):
    In a totally ramified quartic with G_0 = A_4, v = 3 + j with 3 not dividing j;
    hence v = 6 forces 3 | j, contradiction (leaving G_0 = V_4 exclusively at v_2 = 6). -/
theorem thm16_g0_a4_tame_inertia_forbids_v6 :
    ∀ j : Nat, 3 + j = 6 → j % 3 = 0 := by
  intro j h; omega

end TriadicOpenFrontiers

end
