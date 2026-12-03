module

public import MorpheusMathlib.HermiteSylvester

/-!
# Paper #15 (`PC-VIII`): Exact Mathlib4 Hermite–Sylvester Total-Reality Certificates

Applies our universal **Hermite's Real-Root Theorem (1856)**
(`MorpheusMathlib.HermiteSylvester.totallyReal_and_det_of_checkCongruenceList`,
`not_totallyReal_and_det_of_checkCongruenceList`) via pure-kernel `O(n^3)` fraction-free
integer congruences `U * H(f) * Uᵀ = diag(d)` (zero `sorry`, zero `native_decide`, zero
floating-point arithmetic) to certify natively over Mathlib4's canonical
`(f.map (Int.castRingHom ℝ)).Splits ∧ (f.map (Int.castRingHom ℝ)).Separable` and
`(polyHermiteMatrix f n).det`:

- All `3/3` **`NEG-M51`** signature-`(4,2)` ghosts (`ghost8`, `ghost15`, `ghostA8`):
  strictly positive polynomial discriminant `det(H(f)) > 0`, YET **provably NOT totally real**!
- Both **`NEG-M52`** `__int128` Sturm overflow dual traps (`negM52TrapFP` NOT totally real,
  `negM52TrapFR` CERTIFIED totally real).
- All `5/5` classical positive controls (`Pohst7`, `ℚ(ζ_17)^+`, `ℚ(ζ_32)^+`, `ℚ(ζ_60)^+`,
  `ℚ(ζ_29)^+_7`) and the sole `𝔽_2`-inert target-13 septic `f_29737`.
- All `9/9` Track-1 (`WP 095`) and all `13/13` Track-2 Round-2 surviving octics (`22/22` octics).
-/

@[expose] public section

namespace MorpheusMathlib.Paper15HermiteCerts

open Matrix Polynomial MorpheusMathlib.HermiteSylvester

/-- NEG-M51 signature-(4,2) ghost #1: disc = +883,515,116 > 0 yet NOT totally real -/
noncomputable def ghost8Poly : Polynomial ℤ :=
  X ^ 8 - X ^ 7 - C 11 * X ^ 6 + C 8 * X ^ 5 + C 36 * X ^ 4 - C 5 * X ^ 3 - C 43 * X ^ 2 - C 20 * X - C 2
private def ghost8Asc : List ℤ := [-2, -20, -43, -5, 36, 8, -11, -1]
private def ghost8S : List ℤ := [8, 1, 23, 10, 111, 26, 602, -62, 3431, -1556, 20158, -15806, 121182, -131351, 742128, -1000795]
private def ghost8U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 8, 0, 0, 0, 0, 0, 0],
    [-173, -19, 61, 0, 0, 0, 0, 0],
    [-24245, -39557, 6759, 7806, 0, 0, 0, 0],
    [728919, -318328, -1464591, 134731, 241669, 0, 0, 0],
    [24543209, 143556220, 34587023, -95858639, -4348177, 11762716, 0, 0],
    [390029709, 2168540571, 1571190044, -1029468796, -840667125, 126603313, 97825421, 0],
    [333867163, 2656339022, 5030354283, 1902945978, -2336564775, -1475663034, 281230572, 187576775]
  ]
private def ghost8UH : List (List ℤ) := [
    [8, 1, 23, 10, 111, 26, 602, -62],
    [0, 183, 57, 878, 97, 4790, -1098, 27510],
    [0, 0, 2602, -2253, 17025, -19718, 106323, -149379],
    [0, 0, 0, 241669, -134731, 1919644, -1098963, 12619467],
    [0, 0, 0, 0, 11762716, 4348177, 95456119, 37614534],
    [0, 0, 0, 0, 0, -97825421, 126603313, -959404914],
    [0, 0, 0, 0, 0, 0, 375153550, -562461144],
    [0, 0, 0, 0, 0, 0, 0, -441757558]
  ]
private def ghost8D : List ℤ := [8, 1464, 158722, 1886468214, 2842683813004, -1150692644803436, 36699553968394550, -82863458061515450]
private lemma ghost8Poly_eq : ghost8Poly = polyOfAscList 8 ghost8Asc := by
  simp [ghost8Poly, ghost8Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem ghost8_not_totallyReal_and_disc :
    ¬ ((ghost8Poly.map (Int.castRingHom ℝ)).Splits ∧
       (ghost8Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix ghost8Poly 8).det = 883515116 := by
  rw [ghost8Poly_eq]
  exact not_totallyReal_and_det_of_checkCongruenceList 8 ghost8Asc ghost8S ghost8U ghost8UH ghost8D 198704506083242216024150620864324800 883515116 5
    (by decide) (by decide) (by decide)

/-- NEG-M51 signature-(4,2) ghost #2: disc = +23^2 * 888,650,369 > 0 yet NOT totally real -/
noncomputable def ghost15Poly : Polynomial ℤ :=
  X ^ 8 - C 2 * X ^ 7 - C 9 * X ^ 6 + C 7 * X ^ 5 + C 23 * X ^ 4 - C 11 * X ^ 2 - C 4 * X - C 1
private def ghost15Asc : List ℤ := [-1, -4, -11, 0, 23, 7, -9, -2]
private def ghost15S : List ℤ := [8, 2, 22, 41, 174, 517, 1873, 6288, 22070, 76271, 266177, 926103, 3229137, 11252906, 39233048, 136771471]
private def ghost15U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 4, 0, 0, 0, 0, 0, 0],
    [-201, -142, 86, 0, 0, 0, 0, 0],
    [23411, -33878, -23026, 9440, 0, 0, 0, 0],
    [1370101, 6988437, -2592245, -2789610, 841757, 0, 0, 0],
    [-74925021, -98337813, 380853189, -33945070, -132603605, 32653928, 0, 0],
    [-420674722, -3923167959, -1380093478, 8414714641, -810798152, -2593629282, 629234227, 0],
    [-73801671794, -265390313897, 105554361496, 330774049427, 92578836386, -119148049358, -40401507775, 16921137098]
  ]
private def ghost15UH : List (List ℤ) := [
    [8, 2, 22, 41, 174, 517, 1873, 6288],
    [0, 86, 142, 655, 1894, 6975, 23279, 81992],
    [0, 0, 4720, 11513, 52690, 170885, 628651, 2161478],
    [0, 0, 0, 841757, 2789610, 12203305, 42638359, 156015742],
    [0, 0, 0, 0, 32653928, 132603605, 588652558, 2160543284],
    [0, 0, 0, 0, 0, 629234227, 2593629282, 10623314692],
    [0, 0, 0, 0, 0, 0, -16921137098, -40401507775],
    [0, 0, 0, 0, 0, 0, 0, -470096045201]
  ]
private def ghost15D : List ℤ := [8, 344, 405920, 7946186080, 27486672471496, 20546969143593656, -10647358621821053246, -7954559630073725966698]
private lemma ghost15Poly_eq : ghost15Poly = polyOfAscList 8 ghost15Asc := by
  simp [ghost15Poly, ghost15Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem ghost15_not_totallyReal_and_disc :
    ¬ ((ghost15Poly.map (Int.castRingHom ℝ)).Splits ∧
       (ghost15Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix ghost15Poly 8).det = 470096045201 := by
  rw [ghost15Poly_eq]
  exact not_totallyReal_and_det_of_checkCongruenceList 8 ghost15Asc ghost15S ghost15U ghost15UH ghost15D 950373868542712762127982359835203317760 470096045201 6
    (by decide) (by decide) (by decide)

/-- NEG-M51 signature-(4,2) ghost #3 (even octic): disc = +931,427,428,335,616 > 0 yet NOT totally real -/
noncomputable def ghostA8Poly : Polynomial ℤ :=
  X ^ 8 - C 12 * X ^ 6 + C 18 * X ^ 4 + C 1
private def ghostA8Asc : List ℤ := [1, 0, 0, 0, 18, 0, -12, 0]
private def ghostA8S : List ℤ := [8, 0, 24, 0, 216, 0, 2160, 0, 22024, 0, 225384, 0, 2307960, 0, 23636448, 0]
private def ghostA8U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0],
    [-3, 0, 1, 0, 0, 0, 0, 0],
    [0, -9, 0, 1, 0, 0, 0, 0],
    [9, 0, -21, 0, 2, 0, 0, 0],
    [0, 477, 0, -323, 0, 27, 0, 0],
    [-726, 0, 14255, 0, -8667, 0, 711, 0],
    [0, 14255, 0, 4401, 0, -8001, 0, 726]
  ]
private def ghostA8UH : List (List ℤ) := [
    [8, 0, 24, 0, 216, 0, 2160, 0],
    [0, 24, 0, 216, 0, 2160, 0, 22024],
    [0, 0, 144, 0, 1512, 0, 15544, 0],
    [0, 0, 0, 216, 0, 2584, 0, 27168],
    [0, 0, 0, 0, 632, 0, 7704, 0],
    [0, 0, 0, 0, 0, 1936, 0, 21336],
    [0, 0, 0, 0, 0, 0, -59608, 0],
    [0, 0, 0, 0, 0, 0, 0, -59608]
  ]
private def ghostA8D : List ℤ := [8, 24, 144, 216, 1264, 52272, -42381288, -43275408]
private lemma ghostA8Poly_eq : ghostA8Poly = polyOfAscList 8 ghostA8Asc := by
  simp [ghostA8Poly, ghostA8Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem ghostA8_not_totallyReal_and_disc :
    ¬ ((ghostA8Poly.map (Int.castRingHom ℝ)).Splits ∧
       (ghostA8Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix ghostA8Poly 8).det = 931427428335616 := by
  rw [ghostA8Poly_eq]
  exact not_totallyReal_and_det_of_checkCongruenceList 8 ghostA8Asc ghostA8S ghostA8U ghostA8UH ghostA8D 27874044 931427428335616 6
    (by decide) (by decide) (by decide)

/-- NEG-M52 __int128 Sturm false-positive trap: NOT totally real (disc < 0) -/
noncomputable def negM52TrapFPPoly : Polynomial ℤ :=
  X ^ 8 - C 4 * X ^ 7 - C 8 * X ^ 6 + C 42 * X ^ 5 + C 3 * X ^ 4 - C 127 * X ^ 3 + C 73 * X ^ 2 + C 91 * X - C 70
private def negM52TrapFPAsc : List ℤ := [-70, 91, 73, -127, 3, 42, -8, -4]
private def negM52TrapFPS : List ℤ := [8, 4, 32, 34, 212, 399, 1838, 4673, 18180, 53521, 192087, 606324, 2097398, 6840370, 23272239, 77062974]
private def negM52TrapFPU : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 2, 0, 0, 0, 0, 0, 0],
    [-37, -6, 10, 0, 0, 0, 0, 0],
    [2335, -1941, -730, 366, 0, 0, 0, 0],
    [2371511, 1920827, -2225826, -534834, 296016, 0, 0, 0],
    [-10183618089, 3279229672, 9772964614, -3119689904, -1561745864, 483149720, 0, 0],
    [-5350569356737, -2921163728835, 6036509304860, 1963991871230, -1665365680225, -264116591322, 137641584623, 0],
    [-168672323160383, -1511501139472245, -324216861837060, 1539313603902370, 275348833675825, -379844869408798, -37928985424223, 27462290938120]
  ]
private def negM52TrapFPUH : List (List ℤ) := [
    [8, 4, 32, 34, 212, 399, 1838, 4673],
    [0, 60, 36, 390, 586, 3277, 7508, 31687],
    [0, 0, 732, 1460, 8142, 20939, 85756, 253229],
    [0, 0, 0, 49336, 89139, 606697, 1538723, 6857587],
    [0, 0, 0, 0, 60393715, 195218233, 1105319987, 3621219043],
    [0, 0, 0, 0, 0, 137641584623, 264116591322, 2268569807933],
    [0, 0, 0, 0, 0, 0, 27462290938120, 37928985424223],
    [0, 0, 0, 0, 0, 0, 0, -12133916763248063]
  ]
private def negM52TrapFPD : List ℤ := [8, 120, 7320, 18056976, 17877505939440, 66501493070958755560, 3779953242100690036528760, -333225152371249641982542861560]
private lemma negM52TrapFPPoly_eq : negM52TrapFPPoly = polyOfAscList 8 negM52TrapFPAsc := by
  simp [negM52TrapFPPoly, negM52TrapFPAsc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem negM52TrapFP_not_totallyReal_and_disc :
    ¬ ((negM52TrapFPPoly.map (Int.castRingHom ℝ)).Splits ∧
       (negM52TrapFPPoly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix negM52TrapFPPoly 8).det = -12133916763248063 := by
  rw [negM52TrapFPPoly_eq]
  exact not_totallyReal_and_det_of_checkCongruenceList 8 negM52TrapFPAsc negM52TrapFPS negM52TrapFPU negM52TrapFPUH negM52TrapFPD 3957258555575131002071506161679752920064000 (-12133916763248063) 7
    (by decide) (by decide) (by decide)

/-- NEG-M52 __int128 Sturm false-rejection trap: CERTIFIED totally real (8 distinct real roots) -/
noncomputable def negM52TrapFRPoly : Polynomial ℤ :=
  X ^ 8 + X ^ 7 - C 14 * X ^ 6 - C 10 * X ^ 5 + C 45 * X ^ 4 + C 21 * X ^ 3 - C 46 * X ^ 2 - C 8 * X + C 11
private def negM52TrapFRAsc : List ℤ := [11, -8, -46, 21, 45, -10, -14, 1]
private def negM52TrapFRS : List ℤ := [8, -1, 29, -13, 229, -181, 2249, -2507, 23389, -33016, 248099, -417198, 2660053, -5120623, 28749365, -61577773]
private def negM52TrapFRU : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [1, 8, 0, 0, 0, 0, 0, 0],
    [-276, 25, 77, 0, 0, 0, 0, 0],
    [-3980, -26911, 1734, 3489, 0, 0, 0, 0],
    [8493352, -2287596, -7837471, 443843, 711014, 0, 0, 0],
    [-191024524, 9470915427, -1191617573, -5972147816, 254709232, 499504500, 0, 0],
    [-3327918190412, 280386396393, 9080357568119, -606866010748, -4036828732974, 133365785676, 313142326084, 0],
    [-510363006436772, -2054870036893425, 1643128681581515, 4030672475091974, -901902890503278, -1639764340928112, 103010944515388, 125710870990392]
  ]
private def negM52TrapFRUH : List (List ℤ) := [
    [8, -1, 29, -13, 229, -181, 2249, -2507],
    [0, 231, -75, 1819, -1219, 17811, -17807, 184605],
    [0, 0, 9304, -4624, 105444, -86858, 1117554, -1265575],
    [0, 0, 0, 1422028, -887686, 17454624, -16121441, 188924148],
    [0, 0, 0, 0, 249752250, -127354616, 3273884499, -2552088087],
    [0, 0, 0, 0, 0, 156571163042, -66682892838, 2096945758719],
    [0, 0, 0, 0, 0, 0, 31427717747598, -25752736128847],
    [0, 0, 0, 0, 0, 0, 0, 13929177795947729]
  ]
private def negM52TrapFRD : List ℤ := [8, 1848, 716408, 4961455692, 177577346281500, 78208000509712689000, 9841348638994246923746232, 1751049072908617742798493219768]
private lemma negM52TrapFRPoly_eq : negM52TrapFRPoly = polyOfAscList 8 negM52TrapFRAsc := by
  simp [negM52TrapFRPoly, negM52TrapFRAsc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem negM52TrapFR_totallyReal_and_disc :
    ((negM52TrapFRPoly.map (Int.castRingHom ℝ)).Splits ∧
     (negM52TrapFRPoly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix negM52TrapFRPoly 8).det = 13929177795947729 := by
  rw [negM52TrapFRPoly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 negM52TrapFRAsc negM52TrapFRS negM52TrapFRU negM52TrapFRUH negM52TrapFRD 30047880788100290281723574959681475753799936000 13929177795947729
    (by decide) (by decide)

/-- Positive control: Pohst minimal totally real septic (disc = 20,134,393) -/
noncomputable def pohst7Poly : Polynomial ℤ :=
  X ^ 7 - X ^ 6 - C 6 * X ^ 5 + C 4 * X ^ 4 + C 10 * X ^ 3 - C 4 * X ^ 2 - C 4 * X + C 1
private def pohst7Asc : List ℤ := [1, -4, -4, 10, 4, -6, -1]
private def pohst7S : List ℤ := [7, 1, 13, 7, 41, 41, 157, 218, 665, 1114, 2983, 5578, 13829, 27600]
private def pohst7U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0],
    [-1, 7, 0, 0, 0, 0, 0],
    [-9, -2, 5, 0, 0, 0, 0],
    [301, -928, -270, 333, 0, 0, 0],
    [9941, 7642, -20140, -4497, 5270, 0, 0],
    [-22601, 63584, 52333, -68760, -17660, 15114, 0],
    [-5111875, -4817515, 24667738, 9837534, -18115750, -3121184, 3323386]
  ]
private def pohst7UH : List (List ℤ) := [
    [7, 1, 13, 7, 41, 41, 157],
    [0, 90, 36, 280, 246, 1058, 1369],
    [0, 0, 74, 60, 334, 407, 1476],
    [0, 0, 0, 5270, 4497, 29230, 36365],
    [0, 0, 0, 0, 83127, 97130, 544345],
    [0, 0, 0, 0, 0, 151063, 141872],
    [0, 0, 0, 0, 0, 0, 20134393]
  ]
private def pohst7D : List ℤ := [7, 630, 370, 1754910, 438079290, 2283166182, 66914359814698]
private lemma pohst7Poly_eq : pohst7Poly = polyOfAscList 7 pohst7Asc := by
  simp [pohst7Poly, pohst7Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_seven]
  ring
theorem pohst7_totallyReal_and_disc :
    ((pohst7Poly.map (Int.castRingHom ℝ)).Splits ∧
     (pohst7Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix pohst7Poly 7).det = 20134393 := by
  rw [pohst7Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 7 pohst7Asc pohst7S pohst7U pohst7UH pohst7D 3085198396629287400 20134393
    (by decide) (by decide)

/-- Positive control: Q(zeta_17)^+ totally real octic (disc = 17^7 = 410,338,673) -/
noncomputable def q17Poly : Polynomial ℤ :=
  X ^ 8 + X ^ 7 - C 7 * X ^ 6 - C 6 * X ^ 5 + C 15 * X ^ 4 + C 10 * X ^ 3 - C 10 * X ^ 2 - C 4 * X + C 1
private def q17Asc : List ℤ := [1, -4, -10, 10, 15, -6, -7, 1]
private def q17S : List ℤ := [8, -1, 15, -4, 43, -16, 138, -64, 467, -256, 1630, -1024, 5806, -4096, 20980, -16384]
private def q17U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [1, 8, 0, 0, 0, 0, 0, 0],
    [-13, 1, 7, 0, 0, 0, 0, 0],
    [-1, -17, 1, 6, 0, 0, 0, 0],
    [9, -2, -19, 1, 5, 0, 0, 0],
    [1, 18, -3, -19, 1, 4, 0, 0],
    [-5, 3, 24, -4, -17, 1, 3, 0],
    [-1, -11, 6, 24, -5, -13, 1, 2]
  ]
private def q17UH : List (List ℤ) := [
    [8, -1, 15, -4, 43, -16, 138, -64],
    [0, 119, -17, 340, -85, 1088, -374, 3672],
    [0, 0, 102, -17, 391, -102, 1411, -493],
    [0, 0, 0, 85, -17, 408, -119, 1649],
    [0, 0, 0, 0, 68, -17, 391, -136],
    [0, 0, 0, 0, 0, 51, -17, 340],
    [0, 0, 0, 0, 0, 0, 34, -17],
    [0, 0, 0, 0, 0, 0, 0, 17]
  ]
private def q17D : List ℤ := [8, 952, 714, 510, 340, 204, 102, 34]
private lemma q17Poly_eq : q17Poly = polyOfAscList 8 q17Asc := by
  simp [q17Poly, q17Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem q17_totallyReal_and_disc :
    ((q17Poly.map (Int.castRingHom ℝ)).Splits ∧
     (q17Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix q17Poly 8).det = 410338673 := by
  rw [q17Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 q17Asc q17S q17U q17UH q17D 40320 410338673
    (by decide) (by decide)

/-- Positive control: Q(zeta_32)^+ totally real octic (disc = 2^31 = 2,147,483,648) -/
noncomputable def q32Poly : Polynomial ℤ :=
  X ^ 8 - C 8 * X ^ 6 + C 20 * X ^ 4 - C 16 * X ^ 2 + C 2
private def q32Asc : List ℤ := [2, 0, -16, 0, 20, 0, -8, 0]
private def q32S : List ℤ := [8, 0, 16, 0, 48, 0, 160, 0, 560, 0, 2016, 0, 7392, 0, 27456, 0]
private def q32U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0],
    [-2, 0, 1, 0, 0, 0, 0, 0],
    [0, -3, 0, 1, 0, 0, 0, 0],
    [2, 0, -4, 0, 1, 0, 0, 0],
    [0, 5, 0, -5, 0, 1, 0, 0],
    [-2, 0, 9, 0, -6, 0, 1, 0],
    [0, -7, 0, 14, 0, -7, 0, 1]
  ]
private def q32UH : List (List ℤ) := [
    [8, 0, 16, 0, 48, 0, 160, 0],
    [0, 16, 0, 48, 0, 160, 0, 560],
    [0, 0, 16, 0, 64, 0, 240, 0],
    [0, 0, 0, 16, 0, 80, 0, 336],
    [0, 0, 0, 0, 16, 0, 96, 0],
    [0, 0, 0, 0, 0, 16, 0, 112],
    [0, 0, 0, 0, 0, 0, 16, 0],
    [0, 0, 0, 0, 0, 0, 0, 16]
  ]
private def q32D : List ℤ := [8, 16, 16, 16, 16, 16, 16, 16]
private lemma q32Poly_eq : q32Poly = polyOfAscList 8 q32Asc := by
  simp [q32Poly, q32Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem q32_totallyReal_and_disc :
    ((q32Poly.map (Int.castRingHom ℝ)).Splits ∧
     (q32Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix q32Poly 8).det = 2147483648 := by
  rw [q32Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 q32Asc q32S q32U q32UH q32D 1 2147483648
    (by decide) (by decide)

/-- Positive control: Q(zeta_60)^+ totally real octic (disc = 324,000,000) -/
noncomputable def q60Poly : Polynomial ℤ :=
  X ^ 8 - C 7 * X ^ 6 + C 14 * X ^ 4 - C 8 * X ^ 2 + C 1
private def q60Asc : List ℤ := [1, 0, -8, 0, 14, 0, -7, 0]
private def q60S : List ℤ := [8, 0, 14, 0, 42, 0, 146, 0, 538, 0, 2044, 0, 7902, 0, 30856, 0]
private def q60U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0],
    [-7, 0, 4, 0, 0, 0, 0, 0],
    [0, -3, 0, 1, 0, 0, 0, 0],
    [14, 0, -29, 0, 7, 0, 0, 0],
    [0, 32, 0, -35, 0, 7, 0, 0],
    [-10, 0, 39, 0, -25, 0, 4, 0],
    [0, -41, 0, 115, 0, -66, 0, 10]
  ]
private def q60UH : List (List ℤ) := [
    [8, 0, 14, 0, 42, 0, 146, 0],
    [0, 14, 0, 42, 0, 146, 0, 538],
    [0, 0, 70, 0, 290, 0, 1130, 0],
    [0, 0, 0, 20, 0, 100, 0, 430],
    [0, 0, 0, 0, 120, 0, 750, 0],
    [0, 0, 0, 0, 0, 150, 0, 990],
    [0, 0, 0, 0, 0, 0, 30, 0],
    [0, 0, 0, 0, 0, 0, 0, 30]
  ]
private def q60D : List ℤ := [8, 14, 280, 20, 840, 1050, 120, 300]
private lemma q60Poly_eq : q60Poly = polyOfAscList 8 q60Asc := by
  simp [q60Poly, q60Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem q60_totallyReal_and_disc :
    ((q60Poly.map (Int.castRingHom ℝ)).Splits ∧
     (q60Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix q60Poly 8).det = 324000000 := by
  rw [q60Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 q60Asc q60S q60U q60UH q60D 7840 324000000
    (by decide) (by decide)

/-- Positive control: Q(zeta_29)^+ degree-7 subfield (disc = 414,613^2) -/
noncomputable def q29Deg7Poly : Polynomial ℤ :=
  X ^ 7 + X ^ 6 - C 12 * X ^ 5 - C 7 * X ^ 4 + C 28 * X ^ 3 + C 14 * X ^ 2 - C 9 * X + C 1
private def q29Deg7Asc : List ℤ := [1, -9, 14, 28, -7, -12, 1]
private def q29Deg7S : List ℤ := [7, -1, 25, -16, 197, -256, 1876, -3487, 19141, -43612, 201740, -522226, 2167832, -6102461]
private def q29Deg7U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0],
    [1, 7, 0, 0, 0, 0, 0],
    [-7, 1, 2, 0, 0, 0, 0],
    [-7, -22, 3, 3, 0, 0, 0],
    [581, -209, -733, 70, 77, 0, 0],
    [-2029, 15421, 2537, -9050, 107, 780, 0],
    [-23039, 88392, 120777, -42921, -54600, 5532, 4646]
  ]
private def q29Deg7UH : List (List ℤ) := [
    [7, -1, 25, -16, 197, -256, 1876],
    [0, 174, -87, 1363, -1595, 12876, -22533],
    [0, 0, 203, -203, 2117, -3306, 21663],
    [0, 0, 0, 638, -580, 7482, -9831],
    [0, 0, 0, 0, 22620, -3103, 269526],
    [0, 0, 0, 0, 0, 67367, -80214],
    [0, 0, 0, 0, 0, 0, 8381]
  ]
private def q29Deg7D : List ℤ := [7, 1218, 406, 1914, 1741740, 52546260, 38938126]
private lemma q29Deg7Poly_eq : q29Deg7Poly = polyOfAscList 7 q29Deg7Asc := by
  simp [q29Deg7Poly, q29Deg7Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_seven]
  ring
theorem q29Deg7_totallyReal_and_disc :
    ((q29Deg7Poly.map (Int.castRingHom ℝ)).Splits ∧
     (q29Deg7Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix q29Deg7Poly 7).det = 171903939769 := by
  rw [q29Deg7Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 7 q29Deg7Asc q29Deg7S q29Deg7U q29Deg7UH q29Deg7D 11719627920 171903939769
    (by decide) (by decide)

/-- Paper #15 Track A sole F_2-inert target-13 septic f_29737 (disc = (7*29737)^2) -/
noncomputable def f29737Poly : Polynomial ℤ :=
  X ^ 7 - C 2 * X ^ 6 - C 15 * X ^ 5 + C 18 * X ^ 4 + C 49 * X ^ 3 + C 2 * X ^ 2 - C 29 * X - C 11
private def f29737Asc : List ℤ := [-11, -29, 2, 49, 18, -15, -2]
private def f29737S : List ℤ := [7, 2, 34, 44, 366, 672, 4546, 10495, 60070, 163727, 826594, 2528000, 11682630, 38618166]
private def f29737U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0],
    [-2, 7, 0, 0, 0, 0, 0],
    [-178, -40, 39, 0, 0, 0, 0],
    [-6070, -96733, -5604, 9693, 0, 0, 0],
    [64821202, 74154959, -55836536, -9026055, 4627132, 0, 0],
    [-115724832614, 23036930314, 202937265475, -62192873828, -20110326304, 5894343478, 0],
    [-75057294, -87879831, 142310050, 125814812, -61350184, -12506112, 4660150]
  ]
private def f29737UH : List (List ℤ) := [
    [7, 2, 34, 44, 366, 672, 4546],
    [0, 234, 240, 2474, 3972, 30478, 64373],
    [0, 0, 6462, 3736, 85266, 107849, 1113742],
    [0, 0, 0, 4627132, 9026055, 79617272, 207566476],
    [0, 0, 0, 0, 2947171739, 10055163152, 65783402900],
    [0, 0, 0, 0, 0, 485026081925, 1301629883904],
    [0, 0, 0, 0, 0, 0, 208159]
  ]
private def f29737D : List ℤ := [7, 1638, 252018, 44850790476, 13636952663022548, 2858910322654517435150, 970052163850]
private lemma f29737Poly_eq : f29737Poly = polyOfAscList 7 f29737Asc := by
  simp [f29737Poly, f29737Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_seven]
  ring
theorem f29737_totallyReal_and_disc :
    ((f29737Poly.map (Int.castRingHom ℝ)).Splits ∧
     (f29737Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix f29737Poly 7).det = 43330169281 := by
  rw [f29737Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 7 f29737Asc f29737S f29737U f29737UH f29737D 336331918281669394164391911600 43330169281
    (by decide) (by decide)

/-- Paper #15 Track-1 (WP 095) Round-2 octic Hit #1 (disc = 227062598912, k_true = 2) -/
noncomputable def track1Hit1Poly : Polynomial ℤ :=
  X ^ 8 - X ^ 7 - C 11 * X ^ 6 + C 4 * X ^ 5 + C 28 * X ^ 4 - C 7 * X ^ 3 - C 13 * X ^ 2 + C 2 * X + C 1
private def track1Hit1Asc : List ℤ := [1, 2, -13, -7, 28, 4, -11, -1]
private def track1Hit1S : List ℤ := [8, 1, 23, 22, 159, 316, 1418, 3802, 14127, 42781, 147478, 468799, 1568634, 5082806, 16807296, 54873697]
private def track1Hit1U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 8, 0, 0, 0, 0, 0, 0],
    [-169, -51, 61, 0, 0, 0, 0, 0],
    [35233, -77423, -22347, 14070, 0, 0, 0, 0],
    [2717295, 9163382, -7892573, -2942473, 1354477, 0, 0, 0],
    [-4502769, 3811235, 18514949, -9378752, -4632142, 1738007, 0, 0],
    [-41687502, -86423363, 206549990, 212156683, -164021551, -52942467, 23844198, 0],
    [85061341, -3083261076, -1074592155, 9260734627, 1197204625, -4013652270, -399478220, 386060212]
  ]
private def track1Hit1UH : List (List ℤ) := [
    [8, 1, 23, 22, 159, 316, 1418, 3802],
    [0, 183, 153, 1250, 2369, 11028, 28998, 109214],
    [0, 0, 4690, 7449, 43511, 106200, 428203, 1246626],
    [0, 0, 0, 1354477, 2942473, 15151410, 41830749, 159189598],
    [0, 0, 0, 0, 83424336, 222342816, 1067545496, 3157517620],
    [0, 0, 0, 0, 0, 31792264, 70589956, 403569800],
    [0, 0, 0, 0, 0, 0, 386060212, 399478220],
    [0, 0, 0, 0, 0, 0, 0, 3547853108]
  ]
private def track1Hit1D : List ℤ := [8, 1464, 286090, 19057491390, 112996344352272, 55255177377848, 9205296134849976, 1369684923019338896]
private lemma track1Hit1Poly_eq : track1Hit1Poly = polyOfAscList 8 track1Hit1Asc := by
  simp [track1Hit1Poly, track1Hit1Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem track1Hit1_totallyReal_and_disc :
    ((track1Hit1Poly.map (Int.castRingHom ℝ)).Splits ∧
     (track1Hit1Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix track1Hit1Poly 8).det = 227062598912 := by
  rw [track1Hit1Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 track1Hit1Asc track1Hit1S track1Hit1U track1Hit1UH track1Hit1D 148790375520831245566059571266042240 227062598912
    (by decide) (by decide)

/-- Paper #15 Track-1 (WP 095) Round-2 octic Hit #2 (disc = 907448265728, k_true = 4) -/
noncomputable def track1Hit2Poly : Polynomial ℤ :=
  X ^ 8 - X ^ 7 - C 12 * X ^ 6 - X ^ 5 + C 34 * X ^ 4 + C 19 * X ^ 3 - C 15 * X ^ 2 - C 12 * X - C 2
private def track1Hit2Asc : List ℤ := [-2, -12, -15, 19, 34, -1, -12, -1]
private def track1Hit2S : List ℤ := [8, 1, 25, 40, 205, 581, 2302, 7743, 28621, 101092, 366585, 1312565, 4734358, 17015727, 61282785, 220488860]
private def track1Hit2U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 8, 0, 0, 0, 0, 0, 0],
    [-585, -295, 199, 0, 0, 0, 0, 0],
    [17955, -34240, -15872, 7185, 0, 0, 0, 0],
    [2136416, 4265472, -2718191, -1441723, 508619, 0, 0, 0],
    [-42470392, 65306176, 155434097, -68005389, -41794823, 13213010, 0, 0],
    [-2232159638, -2762627452, 6425367190, 3741578472, -2887833895, -839166257, 343129509, 0],
    [-21391411686, -67498867100, 25584857830, 127700429736, 13450844561, -44942260777, -5465997059, 3929710336]
  ]
private def track1Hit2UH : List (List ℤ) := [
    [8, 1, 25, 40, 205, 581, 2302, 7743],
    [0, 199, 295, 1600, 4443, 17835, 59642, 221225],
    [0, 0, 14370, 31744, 166778, 521882, 2064724, 7144458],
    [0, 0, 0, 1017238, 2883446, 14356364, 48285598, 188423526],
    [0, 0, 0, 0, 52852040, 167179292, 853669316, 2918450408],
    [0, 0, 0, 0, 0, 1372518036, 3356665028, 20365771984],
    [0, 0, 0, 0, 0, 0, 15718841344, 21863988236],
    [0, 0, 0, 0, 0, 0, 0, 3544719788]
  ]
private def track1Hit2D : List ℤ := [8, 1592, 2859630, 7308855030, 26881551732760, 18135094534848360, 5393598312415620096, 13929721989127328768]
private lemma track1Hit2Poly_eq : track1Hit2Poly = polyOfAscList 8 track1Hit2Asc := by
  simp [track1Hit2Poly, track1Hit2Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem track1Hit2_totallyReal_and_disc :
    ((track1Hit2Poly.map (Int.castRingHom ℝ)).Splits ∧
     (track1Hit2Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix track1Hit2Poly 8).det = 907448265728 := by
  rw [track1Hit2Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 track1Hit2Asc track1Hit2S track1Hit2U track1Hit2UH track1Hit2D 103653217406547544016247159466973491200 907448265728
    (by decide) (by decide)

/-- Paper #15 Track-1 (WP 095) Round-2 octic Hit #3 (disc = 227062598912, k_true = 2) -/
noncomputable def track1Hit3Poly : Polynomial ℤ :=
  X ^ 8 - X ^ 7 - C 12 * X ^ 6 + C 13 * X ^ 5 + C 22 * X ^ 4 - C 18 * X ^ 3 - C 16 * X ^ 2 + C 6 * X + C 4
private def track1Hit3Asc : List ℤ := [4, 6, -16, -18, 22, 13, -12, -1]
private def track1Hit3S : List ℤ := [8, 1, 25, -2, 197, -84, 1870, -1231, 18293, -15581, 180350, -186207, 1785578, -2151980, 17740083, -24307467]
private def track1Hit3U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 8, 0, 0, 0, 0, 0, 0],
    [-627, 41, 199, 0, 0, 0, 0, 0],
    [5833, -184397, 7385, 23446, 0, 0, 0, 0],
    [53146096, 27710901, -72502240, -1586373, 6885805, 0, 0, 0],
    [-369890528, 954503577, 966785210, -1274921817, -74530313, 119433114, 0, 0],
    [-5666264404, -5384046431, 17732451168, 8387416986, -13450177871, -611419603, 1188504551, 0],
    [6508217404, -2751127903, -26695471206, 14909074806, 24542363157, -16066749149, -1999293579, 1460506222]
  ]
private def track1Hit3UH : List (List ℤ) := [
    [8, 1, 25, -2, 197, -84, 1870, -1231],
    [0, 199, -41, 1578, -869, 15044, -11718, 147575],
    [0, 0, 23446, -7385, 245167, -115631, 2417346, -1578769],
    [0, 0, 0, 6885805, 1586373, 74494381, 7682096, 733065671],
    [0, 0, 0, 0, 477732456, 298121252, 5559813532, 2862607072],
    [0, 0, 0, 0, 0, 4754018204, 2445678412, 55645943752],
    [0, 0, 0, 0, 0, 0, 5842024888, 7997174316],
    [0, 0, 0, 0, 0, 0, 0, 3547853108]
  ]
private def track1Hit3D : List ℤ := [8, 1592, 4665754, 161444584030, 3289572534187080, 567787198116407256, 6943273166443265288, 5181661538976037976]
private lemma track1Hit3Poly_eq : track1Hit3Poly = polyOfAscList 8 track1Hit3Asc := by
  simp [track1Hit3Poly, track1Hit3Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem track1Hit3_totallyReal_and_disc :
    ((track1Hit3Poly.map (Int.castRingHom ℝ)).Splits ∧
     (track1Hit3Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix track1Hit3Poly 8).det = 227062598912 := by
  rw [track1Hit3Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 track1Hit3Asc track1Hit3S track1Hit3U track1Hit3UH track1Hit3D 53283845477087791675777454467709364598080 227062598912
    (by decide) (by decide)

/-- Paper #15 Track-1 (WP 095) Round-2 octic Hit #4 (disc = 3645342814208, k_true = 8) -/
noncomputable def track1Hit4Poly : Polynomial ℤ :=
  X ^ 8 - C 2 * X ^ 7 - C 8 * X ^ 6 + C 14 * X ^ 5 + C 16 * X ^ 4 - C 20 * X ^ 3 - C 10 * X ^ 2 + C 4 * X + C 1
private def track1Hit4Asc : List ℤ := [1, 4, -10, -20, 16, 14, -8, -2]
private def track1Hit4S : List ℤ := [8, 2, 20, 14, 96, 92, 536, 632, 3192, 4442, 19720, 31418, 124872, 221860, 805020, 1559444]
private def track1Hit4U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 4, 0, 0, 0, 0, 0, 0],
    [-31, -6, 13, 0, 0, 0, 0, 0],
    [205, -3742, -279, 816, 0, 0, 0, 0],
    [104112, 79612, -167882, -20792, 27673, 0, 0, 0],
    [-648000, 3795388, 2220262, -3019616, -450719, 420996, 0, 0],
    [-175563207, -560468638, 721953467, 591852920, -447174913, -95959344, 58875903, 0],
    [1311709921, -2320141836, -9749045001, 6137092190, 7314084439, -3725708418, -1064532809, 497485550]
  ]
private def track1Hit4UH : List (List ℤ) := [
    [8, 2, 20, 14, 96, 92, 536, 632],
    [0, 78, 36, 370, 272, 2052, 1992, 12136],
    [0, 0, 544, 186, 3440, 2148, 21088, 19002],
    [0, 0, 0, 55346, 41584, 441492, 479040, 3037298],
    [0, 0, 0, 0, 2525976, 2704314, 23592968, 33600518],
    [0, 0, 0, 0, 0, 39250602, 63972896, 430841750],
    [0, 0, 0, 0, 0, 0, 3979884400, 8516262472],
    [0, 0, 0, 0, 0, 0, 0, 7119810184]
  ]
private def track1Hit4D : List ℤ := [8, 312, 7072, 45162336, 69901333848, 16524346439592, 234319287885613200, 3542002685282841200]
private lemma track1Hit4Poly_eq : track1Hit4Poly = polyOfAscList 8 track1Hit4Asc := by
  simp [track1Hit4Poly, track1Hit4Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem track1Hit4_totallyReal_and_disc :
    ((track1Hit4Poly.map (Int.castRingHom ℝ)).Splits ∧
     (track1Hit4Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix track1Hit4Poly 8).det = 3645342814208 := by
  rw [track1Hit4Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 track1Hit4Asc track1Hit4S track1Hit4U track1Hit4UH track1Hit4D 14479240000253797371185704742400 3645342814208
    (by decide) (by decide)

/-- Paper #15 Track-1 (WP 095) Round-2 octic Hit #5 (disc = 14539568644096, k_true = 8) -/
noncomputable def track1Hit5Poly : Polynomial ℤ :=
  X ^ 8 - X ^ 7 - C 12 * X ^ 6 + C 5 * X ^ 5 + C 46 * X ^ 4 + C 3 * X ^ 3 - C 48 * X ^ 2 - C 11 * X + C 1
private def track1Hit5Asc : List ℤ := [1, -11, -48, 3, 46, 5, -12, -1]
private def track1Hit5S : List ℤ := [8, 1, 25, 22, 133, 211, 832, 1737, 5685, 13594, 40825, 104699, 302032, 804233, 2277545, 6192862]
private def track1Hit5U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 8, 0, 0, 0, 0, 0, 0],
    [-603, -151, 199, 0, 0, 0, 0, 0],
    [309, -1190, -288, 269, 0, 0, 0, 0],
    [38913, 57326, -72264, -22055, 14460, 0, 0, 0],
    [-1464849, 7974044, 4427383, -5246397, -1177404, 782349, 0, 0],
    [-58460944, -341399555, 228017498, 256367385, -111262331, -40743906, 15460843, 0],
    [-169407207, -3191551528, -2595958736, 4148266855, 2059834155, -1397647534, -320896074, 153203873]
  ]
private def track1Hit5UH : List (List ℤ) := [
    [8, 1, 25, 22, 133, 211, 832, 1737],
    [0, 199, 151, 1042, 1555, 6445, 13064, 43743],
    [0, 0, 8070, 8640, 53508, 92798, 367332, 799360],
    [0, 0, 0, 11568, 17644, 104128, 209564, 838436],
    [0, 0, 0, 0, 1043132, 1569872, 11643868, 24685540],
    [0, 0, 0, 0, 0, 123686744, 325951248, 1811096176],
    [0, 0, 0, 0, 0, 0, 1225630984, 2567168592],
    [0, 0, 0, 0, 0, 0, 0, 7099398752]
  ]
private def track1Hit5D : List ℤ := [8, 1592, 1605930, 3111792, 15083688720, 96766200481656, 18949288219559512, 1087655384777766496]
private lemma track1Hit5Poly_eq : track1Hit5Poly = polyOfAscList 8 track1Hit5Asc := by
  simp [track1Hit5Poly, track1Hit5Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem track1Hit5_totallyReal_and_disc :
    ((track1Hit5Poly.map (Int.castRingHom ℝ)).Splits ∧
     (track1Hit5Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix track1Hit5Poly 8).det = 14539568644096 := by
  rw [track1Hit5Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 track1Hit5Asc track1Hit5S track1Hit5U track1Hit5UH track1Hit5D 11475380179482661137387235862880 14539568644096
    (by decide) (by decide)

/-- Paper #15 Track-1 (WP 095) Round-2 octic Hit #6 (disc = 3628983140352, k_true = 8) -/
noncomputable def track1Hit6Poly : Polynomial ℤ :=
  X ^ 8 - C 2 * X ^ 7 - C 10 * X ^ 6 + C 16 * X ^ 5 + C 27 * X ^ 4 - C 30 * X ^ 3 - C 9 * X ^ 2 + C 4 * X + C 1
private def track1Hit6Asc : List ℤ := [1, 4, -9, -30, 27, 16, -10, -2]
private def track1Hit6S : List ℤ := [8, 2, 24, 20, 140, 192, 930, 1710, 6668, 14654, 50434, 123598, 395798, 1036492, 3183540, 8678610]
private def track1Hit6U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 4, 0, 0, 0, 0, 0, 0],
    [-134, -28, 47, 0, 0, 0, 0, 0],
    [982, -3666, -606, 701, 0, 0, 0, 0],
    [74674, 253604, -233615, -68738, 41978, 0, 0, 0],
    [-1840859, 6978660, 5823582, -4993087, -1251351, 708617, 0, 0],
    [-8438606, -33092555, 42995788, 21645352, -16617069, -2978877, 1685185, 0],
    [143664954, 29541095, -1447375342, 894485532, 749710921, -381656957, -91980215, 40642750]
  ]
private def track1Hit6UH : List (List ℤ) := [
    [8, 2, 24, 20, 140, 192, 930, 1710],
    [0, 94, 56, 540, 628, 3528, 5910, 24962],
    [0, 0, 2804, 2424, 19574, 28602, 140896, 272894],
    [0, 0, 0, 41978, 68738, 417172, 876046, 3708242],
    [0, 0, 0, 0, 4251702, 7508106, 55196640, 116994354],
    [0, 0, 0, 0, 0, 202222200, 357465240, 2707967328],
    [0, 0, 0, 0, 0, 0, 195085200, 441505032],
    [0, 0, 0, 0, 0, 0, 0, 65628312]
  ]
private def track1Hit6D : List ℤ := [8, 376, 131788, 29426578, 178477946556, 143298088697400, 328754652762000, 2667315077538000]
private lemma track1Hit6Poly_eq : track1Hit6Poly = polyOfAscList 8 track1Hit6Asc := by
  simp [track1Hit6Poly, track1Hit6Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem track1Hit6_totallyReal_and_disc :
    ((track1Hit6Poly.map (Int.castRingHom ℝ)).Splits ∧
     (track1Hit6Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix track1Hit6Poly 8).det = 3628983140352 := by
  rw [track1Hit6Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 track1Hit6Asc track1Hit6S track1Hit6U track1Hit6UH track1Hit6D 268497253788129615080892970000 3628983140352
    (by decide) (by decide)

/-- Paper #15 Track-1 (WP 095) Round-2 octic Hit #7 (disc = 14476063080448, k_true = 16) -/
noncomputable def track1Hit7Poly : Polynomial ℤ :=
  X ^ 8 - C 2 * X ^ 7 - C 10 * X ^ 6 + C 16 * X ^ 5 + C 28 * X ^ 4 - C 30 * X ^ 3 - C 22 * X ^ 2 + C 16 * X - C 1
private def track1Hit7Asc : List ℤ := [-1, 16, -22, -30, 28, 16, -10, -2]
private def track1Hit7S : List ℤ := [8, 2, 24, 20, 136, 182, 924, 1584, 6792, 13682, 52224, 117812, 413848, 1011142, 3348964, 8649680]
private def track1Hit7U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 4, 0, 0, 0, 0, 0, 0],
    [-134, -28, 47, 0, 0, 0, 0, 0],
    [1498, -6676, -1033, 1308, 0, 0, 0, 0],
    [401977, 148156, -506202, -53038, 71305, 0, 0, 0],
    [-12895481, 23150188, 17812026, -14622946, -2949113, 1774248, 0, 0],
    [117884868, -701126824, 226020843, 599132380, -221807834, -84479354, 30944951, 0],
    [121338636, 488706968, -3024765915, 743628040, 2424745306, -818594846, -335779999, 116952852]
  ]
private def track1Hit7UH : List (List ℤ) := [
    [8, 2, 24, 20, 136, 182, 924, 1584],
    [0, 94, 56, 524, 592, 3514, 5412, 25584],
    [0, 0, 2616, 2066, 20108, 24188, 151056, 240622],
    [0, 0, 0, 142610, 106076, 1351676, 1689288, 11204926],
    [0, 0, 0, 0, 14193984, 23592904, 166148272, 347879504],
    [0, 0, 0, 0, 0, 247559608, 675834832, 3673128368],
    [0, 0, 0, 0, 0, 0, 935622816, 2686239992],
    [0, 0, 0, 0, 0, 0, 0, 1767097544]
  ]
private def track1Hit7D : List ℤ := [8, 376, 122952, 186533880, 1012102029120, 439232139374784, 28952802195602016, 206667097532995488]
private lemma track1Hit7Poly_eq : track1Hit7Poly = polyOfAscList 8 track1Hit7Asc := by
  simp [track1Hit7Poly, track1Hit7Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem track1Hit7_totallyReal_and_disc :
    ((track1Hit7Poly.map (Int.castRingHom ℝ)).Splits ∧
     (track1Hit7Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix track1Hit7Poly 8).det = 14476063080448 := by
  rw [track1Hit7Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 track1Hit7Asc track1Hit7S track1Hit7U track1Hit7UH track1Hit7D 112590181204539036769831306821120 14476063080448
    (by decide) (by decide)

/-- Paper #15 Track-1 (WP 095) Round-2 octic Hit #8 (disc = 14548351926272, k_true = 8) -/
noncomputable def track1Hit8Poly : Polynomial ℤ :=
  X ^ 8 - C 2 * X ^ 7 - C 11 * X ^ 6 + C 12 * X ^ 5 + C 43 * X ^ 4 - C 6 * X ^ 3 - C 52 * X ^ 2 - C 28 * X - C 4
private def track1Hit8Asc : List ℤ := [-4, -28, -52, -6, 43, 12, -11, -2]
private def track1Hit8S : List ℤ := [8, 2, 26, 38, 166, 382, 1340, 3712, 12110, 36254, 115646, 357854, 1135348, 3565148, 11308638, 35755018]
private def track1Hit8U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 4, 0, 0, 0, 0, 0, 0],
    [-50, -21, 17, 0, 0, 0, 0, 0],
    [698, -2306, -831, 543, 0, 0, 0, 0],
    [299450, 456199, -271093, -137052, 53906, 0, 0, 0],
    [-7915629, 14436748, 28160136, -11774345, -7003874, 2388367, 0, 0],
    [-719762482, -1539504458, 778553317, 1130597988, -346507997, -185108086, 55122101, 0],
    [-19790405422, -84085223756, -46027833767, 71774869455, 34837434613, -20273742589, -5228033995, 2091296715]
  ]
private def track1Hit8UH : List (List ℤ) := [
    [8, 2, 26, 38, 166, 382, 1340, 3712],
    [0, 102, 126, 626, 1362, 4978, 13508, 44728],
    [0, 0, 724, 1108, 6458, 15864, 60918, 176408],
    [0, 0, 0, 53906, 137052, 667654, 1997960, 7334020],
    [0, 0, 0, 0, 4776734, 14007748, 77067526, 248884800],
    [0, 0, 0, 0, 0, 551221010, 1851080860, 9971242426],
    [0, 0, 0, 0, 0, 0, 6692149488, 16729708784],
    [0, 0, 0, 0, 0, 0, 0, 14207374928]
  ]
private def track1Hit8D : List ℤ := [8, 408, 12308, 29270958, 257494623004, 1316518069990670, 368885339984634288, 29711836515699761520]
private lemma track1Hit8Poly_eq : track1Hit8Poly = polyOfAscList 8 track1Hit8Asc := by
  simp [track1Hit8Poly, track1Hit8Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem track1Hit8_totallyReal_and_disc :
    ((track1Hit8Poly.map (Int.castRingHom ℝ)).Splits ∧
     (track1Hit8Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix track1Hit8Poly 8).det = 14548351926272 := by
  rw [track1Hit8Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 track1Hit8Asc track1Hit8S track1Hit8U track1Hit8UH track1Hit8D 548009805004814707417502858371320 14548351926272
    (by decide) (by decide)

/-- Paper #15 Track-1 (WP 095) Round-2 octic Hit #9 (disc = 14545381818368, k_true = 4) -/
noncomputable def track1Hit9Poly : Polynomial ℤ :=
  X ^ 8 - C 2 * X ^ 7 - C 11 * X ^ 6 + C 18 * X ^ 5 + C 37 * X ^ 4 - C 42 * X ^ 3 - C 32 * X ^ 2 + C 16 * X - C 1
private def track1Hit9Asc : List ℤ := [-1, 16, -32, -42, 37, 18, -11, -2]
private def track1Hit9S : List ℤ := [8, 2, 26, 20, 142, 172, 860, 1360, 5478, 10262, 35956, 75242, 240628, 542024, 1631628, 3862510]
private def track1Hit9U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 4, 0, 0, 0, 0, 0, 0],
    [-53, -9, 17, 0, 0, 0, 0, 0],
    [1255, -6433, -879, 1284, 0, 0, 0, 0],
    [13163, 13318, -26893, -4431, 4619, 0, 0, 0],
    [-571365, 5258260, 1784287, -3903857, -472843, 540022, 0, 0],
    [-23552960, 29170365, 127212703, -10156293, -65047432, -898942, 7461665, 0],
    [2072600501, -9205147919, -8494785587, 10094038219, 3953554310, -2958429644, -458084197, 266331433]
  ]
private def track1Hit9UH : List (List ℤ) := [
    [8, 2, 26, 20, 142, 172, 860, 1360],
    [0, 102, 54, 548, 546, 3268, 4580, 20552],
    [0, 0, 856, 586, 5546, 6264, 35306, 53072],
    [0, 0, 0, 64666, 62034, 521792, 691666, 3614032],
    [0, 0, 0, 0, 308584, 270196, 2722648, 3103480],
    [0, 0, 0, 0, 0, 29846660, 3595768, 337723592],
    [0, 0, 0, 0, 0, 0, 1065325732, 1832336788],
    [0, 0, 0, 0, 0, 0, 0, 14204474432]
  ]
private def track1Hit9D : List ℤ := [8, 408, 14552, 83031144, 1425349496, 16117853026520, 7949103728063780, 3783098030486421056]
private lemma track1Hit9Poly_eq : track1Hit9Poly = polyOfAscList 8 track1Hit9Asc := by
  simp [track1Hit9Poly, track1Hit9Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem track1Hit9_totallyReal_and_disc :
    ((track1Hit9Poly.map (Int.castRingHom ℝ)).Splits ∧
     (track1Hit9Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix track1Hit9Poly 8).det = 14545381818368 := by
  rw [track1Hit9Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 track1Hit9Asc track1Hit9S track1Hit9U track1Hit9UH track1Hit9D 432804257660499373942377561120 14545381818368
    (by decide) (by decide)

/-- Paper #15 Track-2 Round-2 octic Hit #01 (disc = 227833925888, k_true = 2) -/
noncomputable def track2Hit01Poly : Polynomial ℤ :=
  X ^ 8 - X ^ 7 - C 12 * X ^ 6 + C 4 * X ^ 5 + C 49 * X ^ 4 + C 11 * X ^ 3 - C 66 * X ^ 2 - C 44 * X - C 4
private def track2Hit01Asc : List ℤ := [-4, -44, -66, 11, 49, 4, -12, -1]
private def track2Hit01S : List ℤ := [8, 1, 25, 25, 125, 221, 781, 1807, 5621, 14731, 43705, 121045, 353045, 1001625, 2904017, 8326175]
private def track2Hit01U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 8, 0, 0, 0, 0, 0, 0],
    [-600, -175, 199, 0, 0, 0, 0, 0],
    [1900, -5175, -1776, 1375, 0, 0, 0, 0],
    [207708, 295311, -187592, -95697, 41002, 0, 0, 0],
    [5395488, 31172889, 11536627, -16287174, -3650240, 2265642, 0, 0],
    [-188924302, -383888823, 592773571, 424445606, -293028838, -87601707, 41553631, 0],
    [-2134294718, -20707664863, -18473345421, 18095901950, 12019358458, -6090009139, -1863175921, 744787336]
  ]
private def track2Hit01UH : List (List ℤ) := [
    [8, 1, 25, 25, 125, 221, 781, 1807],
    [0, 199, 175, 975, 1643, 6027, 13675, 43161],
    [0, 0, 5500, 7104, 41744, 90318, 333754, 863594],
    [0, 0, 0, 82004, 191394, 897868, 2404904, 8276744],
    [0, 0, 0, 0, 2265642, 3650240, 23672196, 52503440],
    [0, 0, 0, 0, 0, 83107262, 175203414, 1117847642],
    [0, 0, 0, 0, 0, 0, 2979149344, 7452703684],
    [0, 0, 0, 0, 0, 0, 0, 3559905092]
  ]
private def track2Hit01D : List ℤ := [8, 1592, 1094500, 112755500, 92895853284, 188291303292204, 123794472534468064, 2651372229883514912]
private lemma track2Hit01Poly_eq : track2Hit01Poly = polyOfAscList 8 track2Hit01Asc := by
  simp [track2Hit01Poly, track2Hit01Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem track2Hit01_totallyReal_and_disc :
    ((track2Hit01Poly.map (Int.castRingHom ℝ)).Splits ∧
     (track2Hit01Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix track2Hit01Poly 8).det = 227833925888 := by
  rw [track2Hit01Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 track2Hit01Asc track2Hit01S track2Hit01U track2Hit01UH track2Hit01D 6293371255678348787987736510816000 227833925888
    (by decide) (by decide)

/-- Paper #15 Track-2 Round-2 octic Hit #02 (disc = 2788314841088, k_true = 4) -/
noncomputable def track2Hit02Poly : Polynomial ℤ :=
  X ^ 8 - C 2 * X ^ 7 - C 11 * X ^ 6 + C 30 * X ^ 5 + C 5 * X ^ 4 - C 64 * X ^ 3 + C 44 * X ^ 2 - C 2
private def track2Hit02Asc : List ℤ := [-2, 0, 44, -64, 5, 30, -11, -2]
private def track2Hit02S : List ℤ := [8, 2, 26, -16, 174, -298, 1532, -3778, 15214, -43756, 158846, -490026, 1695012, -5407530, 18269886, -59259436]
private def track2Hit02U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 4, 0, 0, 0, 0, 0, 0],
    [-59, 15, 17, 0, 0, 0, 0, 0],
    [-305, -2599, 567, 444, 0, 0, 0, 0],
    [227127, -97049, -249347, 43678, 31948, 0, 0, 0],
    [-2352365, 33018006, -4691779, -18498691, 1932386, 1870621, 0, 0],
    [-49861030, -732062018, 912835512, 287843998, -447939833, -252063, 39556925, 0],
    [227606, 238750, -4808724, 3445186, 2111885, -1735447, -100871, 146174]
  ]
private def track2Hit02UH : List (List ℤ) := [
    [8, 2, 26, -16, 174, -298, 1532, -3778],
    [0, 102, -90, 712, -1366, 6426, -16644, 64634],
    [0, 0, 1184, -1512, 11308, -23664, 111580, -292740],
    [0, 0, 0, 63896, -87356, 722112, -1449564, 7329076],
    [0, 0, 0, 0, 7482484, -7729544, 84681868, -141437020],
    [0, 0, 0, 0, 0, 158227700, 1008252, 1879250008],
    [0, 0, 0, 0, 0, 0, 1849978144, 1276623376],
    [0, 0, 0, 0, 0, 0, 0, 215152]
  ]
private def track2Hit02D : List ℤ := [8, 408, 20128, 28369824, 239050398832, 295984058401700, 73179446693847200, 31449628448]
private lemma track2Hit02Poly_eq : track2Hit02Poly = polyOfAscList 8 track2Hit02Asc := by
  simp [track2Hit02Poly, track2Hit02Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem track2Hit02_totallyReal_and_disc :
    ((track2Hit02Poly.map (Int.castRingHom ℝ)).Splits ∧
     (track2Hit02Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix track2Hit02Poly 8).det = 2788314841088 := by
  rw [track2Hit02Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 track2Hit02Asc track2Hit02S track2Hit02U track2Hit02UH track2Hit02D 10433115599921456347787683200 2788314841088
    (by decide) (by decide)

/-- Paper #15 Track-2 Round-2 octic Hit #03 (disc = 3645342814208, k_true = 8) -/
noncomputable def track2Hit03Poly : Polynomial ℤ :=
  X ^ 8 - C 2 * X ^ 7 - C 8 * X ^ 6 + C 14 * X ^ 5 + C 16 * X ^ 4 - C 20 * X ^ 3 - C 10 * X ^ 2 + C 4 * X + C 1
private def track2Hit03Asc : List ℤ := [1, 4, -10, -20, 16, 14, -8, -2]
private def track2Hit03S : List ℤ := [8, 2, 20, 14, 96, 92, 536, 632, 3192, 4442, 19720, 31418, 124872, 221860, 805020, 1559444]
private def track2Hit03U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 4, 0, 0, 0, 0, 0, 0],
    [-31, -6, 13, 0, 0, 0, 0, 0],
    [205, -3742, -279, 816, 0, 0, 0, 0],
    [104112, 79612, -167882, -20792, 27673, 0, 0, 0],
    [-648000, 3795388, 2220262, -3019616, -450719, 420996, 0, 0],
    [-175563207, -560468638, 721953467, 591852920, -447174913, -95959344, 58875903, 0],
    [1311709921, -2320141836, -9749045001, 6137092190, 7314084439, -3725708418, -1064532809, 497485550]
  ]
private def track2Hit03UH : List (List ℤ) := [
    [8, 2, 20, 14, 96, 92, 536, 632],
    [0, 78, 36, 370, 272, 2052, 1992, 12136],
    [0, 0, 544, 186, 3440, 2148, 21088, 19002],
    [0, 0, 0, 55346, 41584, 441492, 479040, 3037298],
    [0, 0, 0, 0, 2525976, 2704314, 23592968, 33600518],
    [0, 0, 0, 0, 0, 39250602, 63972896, 430841750],
    [0, 0, 0, 0, 0, 0, 3979884400, 8516262472],
    [0, 0, 0, 0, 0, 0, 0, 7119810184]
  ]
private def track2Hit03D : List ℤ := [8, 312, 7072, 45162336, 69901333848, 16524346439592, 234319287885613200, 3542002685282841200]
private lemma track2Hit03Poly_eq : track2Hit03Poly = polyOfAscList 8 track2Hit03Asc := by
  simp [track2Hit03Poly, track2Hit03Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem track2Hit03_totallyReal_and_disc :
    ((track2Hit03Poly.map (Int.castRingHom ℝ)).Splits ∧
     (track2Hit03Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix track2Hit03Poly 8).det = 3645342814208 := by
  rw [track2Hit03Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 track2Hit03Asc track2Hit03S track2Hit03U track2Hit03UH track2Hit03D 14479240000253797371185704742400 3645342814208
    (by decide) (by decide)

/-- Paper #15 Track-2 Round-2 octic Hit #04 (disc = 5680373760000, k_true = 16) -/
noncomputable def track2Hit04Poly : Polynomial ℤ :=
  X ^ 8 - C 4 * X ^ 7 - C 4 * X ^ 6 + C 24 * X ^ 5 + C 4 * X ^ 4 - C 40 * X ^ 3 + C 16 * X - C 1
private def track2Hit04Asc : List ℤ := [-1, 16, 0, -40, 4, 24, -4, -4]
private def track2Hit04S : List ℤ := [8, 4, 24, 40, 144, 344, 1056, 2832, 8264, 23044, 66184, 187224, 535440, 1524072, 4357440, 12444560]
private def track2Hit04U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 2, 0, 0, 0, 0, 0, 0],
    [-26, -14, 11, 0, 0, 0, 0, 0],
    [106, -166, -91, 50, 0, 0, 0, 0],
    [2, 4, -4, -2, 1, 0, 0, 0],
    [-1518, 1660, 3658, -1874, -1145, 458, 0, 0],
    [1634, -43026, 2945, 48796, -8636, -11128, 3038, 0],
    [62518, -27362, -317645, 48642, 238288, -42216, -44254, 11380]
  ]
private def track2Hit04UH : List (List ℤ) := [
    [8, 4, 24, 40, 144, 344, 1056, 2832],
    [0, 44, 56, 248, 544, 1768, 4608, 13696],
    [0, 0, 400, 728, 3056, 7424, 23800, 64156],
    [0, 0, 0, 1832, 3664, 16656, 42000, 140564],
    [0, 0, 0, 0, 40, 100, 480, 1400],
    [0, 0, 0, 0, 0, 30380, 111280, 545440],
    [0, 0, 0, 0, 0, 0, 341400, 1327620],
    [0, 0, 0, 0, 0, 0, 0, 924540]
  ]
private def track2Hit04D : List ℤ := [8, 88, 4400, 91600, 40, 13914040, 1037173200, 10521265200]
private lemma track2Hit04Poly_eq : track2Hit04Poly = polyOfAscList 8 track2Hit04Asc := by
  simp [track2Hit04Poly, track2Hit04Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem track2Hit04_totallyReal_and_disc :
    ((track2Hit04Poly.map (Int.castRingHom ℝ)).Splits ∧
     (track2Hit04Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix track2Hit04Poly 8).det = 5680373760000 := by
  rw [track2Hit04Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 track2Hit04Asc track2Hit04S track2Hit04U track2Hit04UH track2Hit04D 17417595272000 5680373760000
    (by decide) (by decide)

/-- Paper #15 Track-2 Round-2 octic Hit #05 (disc = 5680373760000, k_true = 16) -/
noncomputable def track2Hit05Poly : Polynomial ℤ :=
  X ^ 8 - C 4 * X ^ 7 - C 4 * X ^ 6 + C 28 * X ^ 5 - C 6 * X ^ 4 - C 52 * X ^ 3 + C 28 * X ^ 2 + C 12 * X - C 4
private def track2Hit05Asc : List ℤ := [-4, 12, 28, -52, -6, 28, -4, -4]
private def track2Hit05S : List ℤ := [8, 4, 24, 28, 120, 204, 696, 1460, 4400, 10360, 29344, 73528, 202272, 524112, 1423600, 3757248]
private def track2Hit05U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 2, 0, 0, 0, 0, 0, 0],
    [-29, -8, 11, 0, 0, 0, 0, 0],
    [101, -198, -59, 50, 0, 0, 0, 0],
    [1, 6, -4, -2, 1, 0, 0, 0],
    [-1239, 1064, 4254, -1874, -1145, 458, 0, 0],
    [-6377, -37296, 31807, 36268, -18706, -7100, 3038, 0],
    [70649, 39482, -411019, 92854, 238302, -68760, -35406, 11380]
  ]
private def track2Hit05UH : List (List ℤ) := [
    [8, 4, 24, 28, 120, 204, 696, 1460],
    [0, 44, 32, 212, 288, 1188, 2224, 7340],
    [0, 0, 400, 472, 2544, 4576, 16536, 36420],
    [0, 0, 0, 1832, 3664, 16656, 39616, 132220],
    [0, 0, 0, 0, 40, 100, 480, 1260],
    [0, 0, 0, 0, 0, 30380, 71000, 404460],
    [0, 0, 0, 0, 0, 0, 341400, 1062180],
    [0, 0, 0, 0, 0, 0, 0, 924540]
  ]
private def track2Hit05D : List ℤ := [8, 88, 4400, 91600, 40, 13914040, 1037173200, 10521265200]
private lemma track2Hit05Poly_eq : track2Hit05Poly = polyOfAscList 8 track2Hit05Asc := by
  simp [track2Hit05Poly, track2Hit05Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem track2Hit05_totallyReal_and_disc :
    ((track2Hit05Poly.map (Int.castRingHom ℝ)).Splits ∧
     (track2Hit05Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix track2Hit05Poly 8).det = 5680373760000 := by
  rw [track2Hit05Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 track2Hit05Asc track2Hit05S track2Hit05U track2Hit05UH track2Hit05D 17417595272000 5680373760000
    (by decide) (by decide)

/-- Paper #15 Track-2 Round-2 octic Hit #06 (disc = 7852986658816, k_true = 1) -/
noncomputable def track2Hit06Poly : Polynomial ℤ :=
  X ^ 8 - C 4 * X ^ 7 - C 5 * X ^ 6 + C 26 * X ^ 5 + C 6 * X ^ 4 - C 36 * X ^ 3 - C 17 * X ^ 2 + C 2 * X + C 1
private def track2Hit06Asc : List ℤ := [1, 2, -17, -36, 6, 26, -5, -4]
private def track2Hit06S : List ℤ := [8, 4, 26, 46, 186, 454, 1640, 4708, 16194, 50374, 169606, 547342, 1826784, 5991132, 19927626, 65810806]
private def track2Hit06U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 2, 0, 0, 0, 0, 0, 0],
    [-41, -22, 16, 0, 0, 0, 0, 0],
    [1772, -6496, -1929, 1347, 0, 0, 0, 0],
    [550383, 1157366, -592211, -279262, 103285, 0, 0, 0],
    [-2035578, 10426917, 15674842, -7682275, -3361208, 1201763, 0, 0],
    [-5868744, -236503604, -55149079, 305362480, -50552059, -55756446, 14083095, 0],
    [59352338, -108428849, -792993538, -125330925, 663376696, -77679435, -108345832, 24619268]
  ]
private def track2Hit06UH : List (List ℤ) := [
    [8, 4, 26, 46, 186, 454, 1640, 4708],
    [0, 48, 66, 326, 722, 2826, 7776, 27680],
    [0, 0, 898, 1286, 8626, 20634, 88288, 256688],
    [0, 0, 0, 206570, 558524, 2882634, 8938464, 34434188],
    [0, 0, 0, 0, 14421156, 40334496, 211454036, 669258952],
    [0, 0, 0, 0, 0, 75109840, 297367712, 1545660988],
    [0, 0, 0, 0, 0, 0, 1157105596, 5092254104],
    [0, 0, 0, 0, 0, 0, 0, 163168772]
  ]
private def track2Hit06D : List ℤ := [8, 96, 14368, 278249790, 1489489097460, 90264226647920, 16295628033499620, 4017095727098896]
private lemma track2Hit06Poly_eq : track2Hit06Poly = polyOfAscList 8 track2Hit06Asc := by
  simp [track2Hit06Poly, track2Hit06Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem track2Hit06_totallyReal_and_disc :
    ((track2Hit06Poly.map (Int.castRingHom ℝ)).Splits ∧
     (track2Hit06Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix track2Hit06Poly 8).det = 7852986658816 := by
  rw [track2Hit06Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 track2Hit06Asc track2Hit06S track2Hit06U track2Hit06UH track2Hit06D 1855012761051981176839962787200 7852986658816
    (by decide) (by decide)

/-- Paper #15 Track-2 Round-2 octic Hit #07 (disc = 7852986658816, k_true = 1) -/
noncomputable def track2Hit07Poly : Polynomial ℤ :=
  X ^ 8 - C 4 * X ^ 7 - C 5 * X ^ 6 + C 32 * X ^ 5 - C 9 * X ^ 4 - C 64 * X ^ 3 + C 40 * X ^ 2 + C 36 * X - C 26
private def track2Hit07Asc : List ℤ := [-26, 36, 40, -64, -9, 32, -5, -4]
private def track2Hit07S : List ℤ := [8, 4, 26, 28, 150, 264, 1160, 2664, 10174, 26920, 94306, 269240, 897108, 2668800, 8643990, 26297448]
private def track2Hit07U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 2, 0, 0, 0, 0, 0, 0],
    [-47, -10, 16, 0, 0, 0, 0, 0],
    [5306, -6313, -2112, 1347, 0, 0, 0, 0],
    [939561, 451702, -810287, -133878, 103285, 0, 0, 0],
    [-14224461, 11293759, 15521601, -9109477, -2647607, 1201763, 0, 0],
    [-84384357, -172793782, 211307972, 172748316, -118087864, -28742124, 14083095, 0],
    [465430277, -283039207, -926296661, 446139249, 488533579, -210749799, -63989044, 24619268]
  ]
private def track2Hit07UH : List (List ℤ) := [
    [8, 4, 26, 28, 150, 264, 1160, 2664],
    [0, 48, 30, 272, 378, 2056, 4168, 17684],
    [0, 0, 898, 1408, 8870, 18616, 81624, 203772],
    [0, 0, 0, 206570, 267756, 2155714, 4110880, 20081864],
    [0, 0, 0, 0, 14421156, 31771284, 185764400, 468635344],
    [0, 0, 0, 0, 0, 75109840, 153291328, 1041393644],
    [0, 0, 0, 0, 0, 0, 1157105596, 3007485068],
    [0, 0, 0, 0, 0, 0, 0, 163168772]
  ]
private def track2Hit07D : List ℤ := [8, 96, 14368, 278249790, 1489489097460, 90264226647920, 16295628033499620, 4017095727098896]
private lemma track2Hit07Poly_eq : track2Hit07Poly = polyOfAscList 8 track2Hit07Asc := by
  simp [track2Hit07Poly, track2Hit07Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem track2Hit07_totallyReal_and_disc :
    ((track2Hit07Poly.map (Int.castRingHom ℝ)).Splits ∧
     (track2Hit07Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix track2Hit07Poly 8).det = 7852986658816 := by
  rw [track2Hit07Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 track2Hit07Asc track2Hit07S track2Hit07U track2Hit07UH track2Hit07D 1855012761051981176839962787200 7852986658816
    (by decide) (by decide)

/-- Paper #15 Track-2 Round-2 octic Hit #08 (disc = 12793282560000, k_true = 25) -/
noncomputable def track2Hit08Poly : Polynomial ℤ :=
  X ^ 8 - C 12 * X ^ 6 + C 4 * X ^ 5 + C 40 * X ^ 4 - C 24 * X ^ 3 - C 32 * X ^ 2 + C 20 * X + C 1
private def track2Hit08Asc : List ℤ := [1, 20, -32, -24, 40, 4, -12, 0]
private def track2Hit08S : List ℤ := [8, 0, 24, -12, 128, -120, 816, -1036, 5624, -8688, 40424, -72116, 298400, -593944, 2243664, -4855572]
private def track2Hit08U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0],
    [-6, 1, 2, 0, 0, 0, 0, 0],
    [9, -154, 12, 30, 0, 0, 0, 0],
    [1133, -238, -1266, 90, 175, 0, 0, 0],
    [11007, 54170, -22078, -32586, 3933, 3772, 0, 0],
    [-206363, 388530, 666646, -358438, -310201, 51328, 33352, 0],
    [-686767, -17542074, 13798246, 30244250, -11687805, -11744428, 1641048, 1172896]
  ]
private def track2Hit08UH : List (List ℤ) := [
    [8, 0, 24, -12, 128, -120, 816, -1036],
    [0, 24, -12, 128, -120, 816, -1036, 5624],
    [0, 0, 100, -40, 744, -536, 5316, -5536],
    [0, 0, 0, 3220, -1656, 29544, -26264, 233044],
    [0, 0, 0, 0, 31488, -32832, 343392, -495432],
    [0, 0, 0, 0, 0, 800448, -1231872, 9738600],
    [0, 0, 0, 0, 0, 0, 3518688, -4923144],
    [0, 0, 0, 0, 0, 0, 0, 3615000]
  ]
private def track2Hit08D : List ℤ := [8, 24, 200, 96600, 5510400, 3019289856, 117355282176, 4240019040000]
private lemma track2Hit08Poly_eq : track2Hit08Poly = polyOfAscList 8 track2Hit08Asc := by
  simp [track2Hit08Poly, track2Hit08Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem track2Hit08_totallyReal_and_disc :
    ((track2Hit08Poly.map (Int.castRingHom ℝ)).Splits ∧
     (track2Hit08Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix track2Hit08Poly 8).det = 12793282560000 := by
  rw [track2Hit08Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 track2Hit08Asc track2Hit08S track2Hit08U track2Hit08UH track2Hit08D 1549324435287552000 12793282560000
    (by decide) (by decide)

/-- Paper #15 Track-2 Round-2 octic Hit #09 (disc = 14505858940928, k_true = 32) -/
noncomputable def track2Hit09Poly : Polynomial ℤ :=
  X ^ 8 - X ^ 7 - C 12 * X ^ 6 + C 12 * X ^ 5 + C 37 * X ^ 4 - C 27 * X ^ 3 - C 38 * X ^ 2 + C 16 * X + C 8
private def track2Hit09Asc : List ℤ := [8, 16, -38, -27, 37, 12, -12, -1]
private def track2Hit09S : List ℤ := [8, 1, 25, 1, 141, -49, 961, -755, 7045, -8297, 53565, -80783, 416685, -741961, 3293833, -6596659]
private def track2Hit09U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 8, 0, 0, 0, 0, 0, 0],
    [-624, 17, 199, 0, 0, 0, 0, 0],
    [-8872, -34987, 3989, 6238, 0, 0, 0, 0],
    [3042114, -310381, -3386673, 206425, 428609, 0, 0, 0],
    [-4204126, 16804327, 4852365, -12124801, -192341, 1331338, 0, 0],
    [-527865946, -1676354961, 2002490282, 1369317445, -1139151861, -127956270, 113234405, 0],
    [4377718834, 4379715029, -25050900766, 6131975527, 16381930941, -6694239206, -1572401833, 723248668]
  ]
private def track2Hit09UH : List (List ℤ) := [
    [8, 1, 25, 1, 141, -49, 961, -755],
    [0, 199, -17, 1127, -533, 7737, -7001, 57115],
    [0, 0, 12476, -7978, 102422, -103332, 789456, -1060218],
    [0, 0, 0, 857218, -412850, 7747236, -5764988, 61256682],
    [0, 0, 0, 0, 53253520, 7693640, 544430784, 48629944],
    [0, 0, 0, 0, 0, 181175048, 204730032, 2122018408],
    [0, 0, 0, 0, 0, 0, 5785989344, 12579214664],
    [0, 0, 0, 0, 0, 0, 0, 7082938936]
  ]
private def track2Hit09D : List ℤ := [8, 1592, 2482724, 5347325884, 22824937953680, 241205226054224, 655173060704180320, 5122726150987337248]
private lemma track2Hit09Poly_eq : track2Hit09Poly = polyOfAscList 8 track2Hit09Asc := by
  simp [track2Hit09Poly, track2Hit09Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem track2Hit09_totallyReal_and_disc :
    ((track2Hit09Poly.map (Int.castRingHom ℝ)).Splits ∧
     (track2Hit09Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix track2Hit09Poly 8).det = 14505858940928 := by
  rw [track2Hit09Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 track2Hit09Asc track2Hit09S track2Hit09U track2Hit09UH track2Hit09D 464092011630207438162959090969617280 14505858940928
    (by decide) (by decide)

/-- Paper #15 Track-2 Round-2 octic Hit #10 (disc = 16601259179648, k_true = 1) -/
noncomputable def track2Hit10Poly : Polynomial ℤ :=
  X ^ 8 - X ^ 7 - C 11 * X ^ 6 + C 4 * X ^ 5 + C 34 * X ^ 4 + C 2 * X ^ 3 - C 23 * X ^ 2 - C 5 * X + C 1
private def track2Hit10Asc : List ℤ := [1, -5, -23, 2, 34, 4, -11, -1]
private def track2Hit10S : List ℤ := [8, 1, 23, 22, 135, 241, 992, 2367, 8207, 22432, 72223, 209881, 654720, 1954577, 6016131, 18171802]
private def track2Hit10U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 8, 0, 0, 0, 0, 0, 0],
    [-169, -51, 61, 0, 0, 0, 0, 0],
    [7220, -22837, -6147, 4839, 0, 0, 0, 0],
    [600343, 1317438, -1028915, -413536, 197353, 0, 0, 0],
    [-31546887, 46053252, 102509204, -49048752, -24635949, 9350771, 0, 0],
    [-1886115778, -3656564607, 6243007643, 4938866540, -3186501010, -1005995784, 442665193, 0],
    [-2619647, -229966296, -105130949, 408384967, 109226143, -143333115, -20129578, 14132133]
  ]
private def track2Hit10UH : List (List ℤ) := [
    [8, 1, 23, 22, 135, 241, 992, 2367],
    [0, 183, 153, 1058, 1793, 7695, 17944, 63289],
    [0, 0, 3226, 4098, 25406, 53066, 212262, 549772],
    [0, 0, 0, 394706, 827072, 4249440, 11207080, 41264074],
    [0, 0, 0, 0, 18701542, 49271898, 246596764, 706438732],
    [0, 0, 0, 0, 0, 885330386, 2011991568, 11845183118],
    [0, 0, 0, 0, 0, 0, 42594248862, 60670548092],
    [0, 0, 0, 0, 0, 0, 0, 344253052]
  ]
private def track2Hit10D : List ℤ := [8, 1464, 196786, 1909982334, 3690805418326, 8278521698827606, 18854991393187260366, 4865029916519916]
private lemma track2Hit10Poly_eq : track2Hit10Poly = polyOfAscList 8 track2Hit10Asc := by
  simp [track2Hit10Poly, track2Hit10Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem track2Hit10_totallyReal_and_disc :
    ((track2Hit10Poly.map (Int.castRingHom ℝ)).Splits ∧
     (track2Hit10Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix track2Hit10Poly 8).det = 16601259179648 := by
  rw [track2Hit10Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 track2Hit10Asc track2Hit10S track2Hit10U track2Hit10UH track2Hit10D 27261496251684578607989455546283304 16601259179648
    (by decide) (by decide)

/-- Paper #15 Track-2 Round-2 octic Hit #11 (disc = 27357622566912, k_true = 8) -/
noncomputable def track2Hit11Poly : Polynomial ℤ :=
  X ^ 8 - C 12 * X ^ 6 + C 47 * X ^ 4 - C 66 * X ^ 2 + C 22
private def track2Hit11Asc : List ℤ := [22, 0, -66, 0, 47, 0, -12, 0]
private def track2Hit11S : List ℤ := [8, 0, 24, 0, 100, 0, 468, 0, 2324, 0, 11964, 0, 63028, 0, 337116, 0]
private def track2Hit11U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0],
    [-3, 0, 1, 0, 0, 0, 0, 0],
    [0, -25, 0, 6, 0, 0, 0, 0],
    [11, 0, -12, 0, 2, 0, 0, 0],
    [0, 76, 0, -51, 0, 7, 0, 0],
    [-66, 0, 148, 0, -63, 0, 7, 0],
    [0, -50, 0, 78, 0, -29, 0, 3]
  ]
private def track2Hit11UH : List (List ℤ) := [
    [8, 0, 24, 0, 100, 0, 468, 0],
    [0, 24, 0, 100, 0, 468, 0, 2324],
    [0, 0, 28, 0, 168, 0, 920, 0],
    [0, 0, 0, 308, 0, 2244, 0, 13684],
    [0, 0, 0, 0, 132, 0, 1188, 0],
    [0, 0, 0, 0, 0, 792, 0, 7656],
    [0, 0, 0, 0, 0, 0, 528, 0],
    [0, 0, 0, 0, 0, 0, 0, 528]
  ]
private def track2Hit11D : List ℤ := [8, 24, 28, 1848, 264, 5544, 3696, 1584]
private lemma track2Hit11Poly_eq : track2Hit11Poly = polyOfAscList 8 track2Hit11Asc := by
  simp [track2Hit11Poly, track2Hit11Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem track2Hit11_totallyReal_and_disc :
    ((track2Hit11Poly.map (Int.castRingHom ℝ)).Splits ∧
     (track2Hit11Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix track2Hit11Poly 8).det = 27357622566912 := by
  rw [track2Hit11Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 track2Hit11Asc track2Hit11S track2Hit11U track2Hit11UH track2Hit11D 1764 27357622566912
    (by decide) (by decide)

/-- Paper #15 Track-2 Round-2 octic Hit #12 (disc = 27445991519232, k_true = 11) -/
noncomputable def track2Hit12Poly : Polynomial ℤ :=
  X ^ 8 - C 2 * X ^ 7 - C 11 * X ^ 6 + C 18 * X ^ 5 + C 22 * X ^ 4 - C 16 * X ^ 3 - C 15 * X ^ 2 + C 1
private def track2Hit12Asc : List ℤ := [1, 0, -15, -16, 22, 18, -11, -2]
private def track2Hit12S : List ℤ := [8, 2, 26, 20, 202, 192, 1796, 2074, 16706, 23204, 159406, 259316, 1546816, 2864526, 15189466, 31237560]
private def track2Hit12U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 4, 0, 0, 0, 0, 0, 0],
    [-53, -9, 17, 0, 0, 0, 0, 0],
    [205, -21433, -579, 2814, 0, 0, 0, 0],
    [1891840, 2615601, -2903772, -361313, 308705, 0, 0, 0],
    [-78037744, 83483015, 229935456, -120671095, -27587565, 12839188, 0, 0],
    [-993458265, -5913621966, 2926565588, 8867239260, -3772393680, -1003518910, 401469139, 0],
    [4268103383, -11116736050, -44138036388, 24081338188, 48222680640, -21045031646, -5284118965, 2142716044]
  ]
private def track2Hit12UH : List (List ℤ) := [
    [8, 2, 26, 20, 202, 192, 1796, 2074],
    [0, 102, 54, 788, 566, 6992, 6500, 64750],
    [0, 0, 1876, 386, 18098, 8918, 170148, 134192],
    [0, 0, 0, 617410, 722626, 7355530, 11539420, 77498840],
    [0, 0, 0, 0, 77035128, 165525390, 1137608460, 2697466680],
    [0, 0, 0, 0, 0, 2408814834, 6021113460, 38507138856],
    [0, 0, 0, 0, 0, 0, 25712592528, 63409427580],
    [0, 0, 0, 0, 0, 0, 0, 3970774236]
  ]
private def track2Hit12D : List ℤ := [8, 408, 31892, 1737391740, 23781129189240, 30927226510914792, 10322812383673993392, 8508241662579042384]
private lemma track2Hit12Poly_eq : track2Hit12Poly = polyOfAscList 8 track2Hit12Asc := by
  simp [track2Hit12Poly, track2Hit12Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem track2Hit12_totallyReal_and_disc :
    ((track2Hit12Poly.map (Int.castRingHom ℝ)).Splits ∧
     (track2Hit12Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix track2Hit12Poly 8).det = 27445991519232 := by
  rw [track2Hit12Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 track2Hit12Asc track2Hit12S track2Hit12U track2Hit12UH track2Hit12D 652425633165802050381461978641361280 27445991519232
    (by decide) (by decide)

/-- Paper #15 Track-2 Round-2 octic Hit #13 (disc = 1566974125080576, k_true = 81) -/
noncomputable def track2Hit13Poly : Polynomial ℤ :=
  X ^ 8 - C 12 * X ^ 6 + C 38 * X ^ 4 - C 30 * X ^ 2 + C 1
private def track2Hit13Asc : List ℤ := [1, 0, -30, 0, 38, 0, -12, 0]
private def track2Hit13S : List ℤ := [8, 0, 24, 0, 136, 0, 900, 0, 6344, 0, 45984, 0, 337600, 0, 2493228, 0]
private def track2Hit13U : List (List ℤ) := [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0],
    [-3, 0, 1, 0, 0, 0, 0, 0],
    [0, -17, 0, 3, 0, 0, 0, 0],
    [97, 0, -123, 0, 16, 0, 0, 0],
    [0, 3299, 0, -1866, 0, 194, 0, 0],
    [-1447, 0, 5610, 0, -2374, 0, 222, 0],
    [0, -37800, 0, 52612, 0, -17142, 0, 1447]
  ]
private def track2Hit13UH : List (List ℤ) := [
    [8, 0, 24, 0, 136, 0, 900, 0],
    [0, 24, 0, 136, 0, 900, 0, 6344],
    [0, 0, 64, 0, 492, 0, 3644, 0],
    [0, 0, 0, 388, 0, 3732, 0, 30104],
    [0, 0, 0, 0, 3996, 0, 42732, 0],
    [0, 0, 0, 0, 0, 52092, 0, 617112],
    [0, 0, 0, 0, 0, 0, 68724, 0],
    [0, 0, 0, 0, 0, 0, 0, 68724]
  ]
private def track2Hit13D : List ℤ := [8, 24, 64, 1164, 63936, 10105848, 15256728, 99443628]
private lemma track2Hit13Poly_eq : track2Hit13Poly = polyOfAscList 8 track2Hit13Asc := by
  simp [track2Hit13Poly, track2Hit13Asc, polyOfAscList, polyOfCoeffs, Fin.sum_univ_eight]
  ring
theorem track2Hit13_totallyReal_and_disc :
    ((track2Hit13Poly.map (Int.castRingHom ℝ)).Splits ∧
     (track2Hit13Poly.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix track2Hit13Poly 8).det = 1566974125080576 := by
  rw [track2Hit13Poly_eq]
  exact totallyReal_and_det_of_checkCongruenceList 8 track2Hit13Asc track2Hit13S track2Hit13U track2Hit13UH track2Hit13D 2991331008 1566974125080576
    (by decide) (by decide)

end MorpheusMathlib.Paper15HermiteCerts

end
