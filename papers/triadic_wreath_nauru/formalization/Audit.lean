module

public import MorpheusPC2

/-!
# Morpheus Paper #08 (`PC-II`) — Kernel Axiom Audit (`Audit.lean`)

Runs `#print axioms` on every exported theorem across all six `MorpheusPC2` Mathlib4
modules (`SpectralSNF`, `TriadicWreath`, `NauruSpectral`, `FrickeVogtQuaternion`,
`CongruenceTwinDuality`, `HurwitzDic6`) so `lake build` and CI confirm zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero custom axioms.

License: MIT.
-/

-- Pillar 0: Universal Spectral Similarity & Unimodular SNF Cokernel Framework
#print axioms MorpheusPC2.SpectralSNF.cokernel_equiv_pi_zmod_of_unimodular
#print axioms MorpheusPC2.SpectralSNF.natCard_cokernel_of_unimodular
#print axioms MorpheusPC2.SpectralSNF.charpoly_eq_of_scaled_similarity
#print axioms MorpheusPC2.SpectralSNF.ihara_det_eq_of_scaled_similarity
#print axioms MorpheusPC2.SpectralSNF.ihara_det_diagonal
#print axioms MorpheusPC2.SpectralSNF.ofListMat_mkListMat
#print axioms MorpheusPC2.SpectralSNF.ofListMat_mul_eq_of_listMulT

-- Pillar 1: Triadic Wreath Product UTT, Parity Obstruction, CFS Non-Fusion & 24-Subgroup Census
#print axioms MorpheusPC2.TriadicWreath.card_UTT
#print axioms MorpheusPC2.TriadicWreath.uttToPerm_injective
#print axioms MorpheusPC2.TriadicWreath.uttParityVal_uttToPerm
#print axioms MorpheusPC2.TriadicWreath.parityHom_surjective
#print axioms MorpheusPC2.TriadicWreath.card_ker_parityHom
#print axioms MorpheusPC2.TriadicWreath.T_PLR_eq_ker_parityHom
#print axioms MorpheusPC2.TriadicWreath.card_subTPLR
#print axioms MorpheusPC2.TriadicWreath.genQ_not_mem_subTPLR
#print axioms MorpheusPC2.TriadicWreath.orderOf_genQ
#print axioms MorpheusPC2.TriadicWreath.permI0_inv
#print axioms MorpheusPC2.TriadicWreath.permI0_conj_utt
#print axioms MorpheusPC2.TriadicWreath.permI0_not_mem_uttRange
#print axioms MorpheusPC2.TriadicWreath.permI0_mem_normalizer_uttRange
#print axioms MorpheusPC2.TriadicWreath.permImaj_not_mem_normalizer_uttRange
#print axioms MorpheusPC2.TriadicWreath.cfs_commute
#print axioms MorpheusPC2.TriadicWreath.subTI_pow_twelve
#print axioms MorpheusPC2.TriadicWreath.subPLR_pow_twelve
#print axioms MorpheusPC2.TriadicWreath.subTIPLR_pow_twelve
#print axioms MorpheusPC2.TriadicWreath.not_mulEquiv_UTT_subTIPLR
#print axioms MorpheusPC2.TriadicWreath.simplyTransSet_mul_closed_iff
#print axioms MorpheusPC2.TriadicWreath.simplyTransSubgroup_isSimplyTransitive
#print axioms MorpheusPC2.TriadicWreath.existsUnique_simplyTransSubgroup
#print axioms MorpheusPC2.TriadicWreath.card_simplyTrans_params
#print axioms MorpheusPC2.TriadicWreath.nauru_generators_decomp_and_M5

-- Pillar 2: Nauru Graph GP(12,5), Exact Spectrum, 5/5 F2-Elliptic Weil, Raynaud K(Y) & Eisenstein Iso
#print axioms MorpheusPC2.NauruSpectral.nauruGraph_combinatorial_invariants
#print axioms MorpheusPC2.NauruSpectral.nauruGraph_charpoly
#print axioms MorpheusPC2.NauruSpectral.nauruGraph_ihara_weil_splitting
#print axioms MorpheusPC2.NauruSpectral.f2_elliptic_five_isogeny_classes
#print axioms MorpheusPC2.NauruSpectral.nauru_three_free_involutions
#print axioms MorpheusPC2.NauruSpectral.nauru_real_ramanujan_gap_and_corridor
#print axioms MorpheusPC2.NauruSpectral.nauru_raynaud_cokernel_iso_and_card
#print axioms MorpheusPC2.NauruSpectral.nauru_divisorial_gonality_le_six
#print axioms MorpheusPC2.NauruSpectral.eisenstein_ideal_norm_and_F31

-- Pillar 3: Lame Amalgam, Universal Fricke-Vogt Law, Rational Classification & Compact SU(2) Wilson Action
#print axioms MorpheusPC2.FrickeVogtQuaternion.split_involution_obstruction_padicVal
#print axioms MorpheusPC2.FrickeVogtQuaternion.lame_family_universal_identities
#print axioms MorpheusPC2.FrickeVogtQuaternion.qNrd_mul
#print axioms MorpheusPC2.FrickeVogtQuaternion.fricke_vogt_traceless_anticomm
#print axioms MorpheusPC2.FrickeVogtQuaternion.fricke_vogt_universal_law
#print axioms MorpheusPC2.FrickeVogtQuaternion.definite_window_of_fricke_vogt
#print axioms MorpheusPC2.FrickeVogtQuaternion.rational_arithmetic_classification
#print axioms MorpheusPC2.FrickeVogtQuaternion.b3_and_b5_rational_arithmetic_witnesses
#print axioms MorpheusPC2.FrickeVogtQuaternion.quatToMat2C_mem_specialUnitaryGroup
#print axioms MorpheusPC2.FrickeVogtQuaternion.su2_wilson_action_bounds

-- Pillar 4: Universal Twin Duality, Finite-Field |SL2(F)| & Mod-3 Surjection, B5 Orders/Ideal & G12 Spectrum
#print axioms MorpheusPC2.CongruenceTwinDuality.universal_twin_duality
#print axioms MorpheusPC2.CongruenceTwinDuality.card_SL2_fin_field
#print axioms MorpheusPC2.CongruenceTwinDuality.card_SL2_zmod_prime_bounds
#print axioms MorpheusPC2.CongruenceTwinDuality.sl2_eq_closure_elementary
#print axioms MorpheusPC2.CongruenceTwinDuality.ratToZMod_add
#print axioms MorpheusPC2.CongruenceTwinDuality.ratToZMod_mul
#print axioms MorpheusPC2.CongruenceTwinDuality.not_dvd_den_of_mul
#print axioms MorpheusPC2.CongruenceTwinDuality.ratToZMod_eq_of_mul
#print axioms MorpheusPC2.CongruenceTwinDuality.ratToZMod_eq_val_of_mul
#print axioms MorpheusPC2.CongruenceTwinDuality.sl2_zmod_prime_bounds_and_mod3_surjection
#print axioms MorpheusPC2.CongruenceTwinDuality.b5_ramified_ideal_and_congruence_indices
#print axioms MorpheusPC2.CongruenceTwinDuality.nauru_bipartite_double_of_G12
#print axioms MorpheusPC2.CongruenceTwinDuality.truncTetGraph_charpoly_and_minpoly

-- Pillar 5: Dic6 Companion Z, 3-Adic Bass-Ihara, Raynaud K(Z), Hurwitz B2, T4 Projective Freeness & Mod-5 Surjection
#print axioms MorpheusPC2.HurwitzDic6.dic6_group_presentation_and_unique_involution
#print axioms MorpheusPC2.HurwitzDic6.dic6Graph_regular_bipartite_K44
#print axioms MorpheusPC2.HurwitzDic6.dic6Graph_charpoly
#print axioms MorpheusPC2.HurwitzDic6.dic6Graph_ihara_3adic
#print axioms MorpheusPC2.HurwitzDic6.dic6_ramanujan_and_canonical_schottky_obstruction
#print axioms MorpheusPC2.HurwitzDic6.dic6_raynaud_cokernel_iso_and_card
#print axioms MorpheusPC2.HurwitzDic6.dic6_gonality_witness_and_six_ring
#print axioms MorpheusPC2.HurwitzDic6.hurwitz_amalgam_corrected_w4_and_F33
#print axioms MorpheusPC2.HurwitzDic6.hurwitz_T4_all_lengths_freeness
#print axioms MorpheusPC2.HurwitzDic6.hurwitz_hensel_tower_and_mod5_surjection
