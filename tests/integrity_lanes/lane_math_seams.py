# Copyright (c) 2026 Ergentics LLC. All rights reserved.
# Author: Ashton Wilson (Ergentics, LLC)
# Released under Apache License 2.0 as described in the file LICENSE-APACHE.
# SPDX-License-Identifier: Apache-2.0
"""Lane 4 (math_seams): Governance ledgers, cross-paper mathematical seam & first-principles pillar coherence, workflow/release sync, and Correspondence Principle."""

from __future__ import annotations

import json
import math
import pathlib
import re
import sys
from typing import Callable, Dict, List, Set, Tuple

from .common import (
    CANONICAL_PAPERS,
    ROOT,
    find_files_pruned,
    iter_lean_files,
    strip_lean_comments,
)
from .math_coherence import verify_math_pillar_coherence

def gate_ci8_governance_ledgers() -> Tuple[bool, str]:
    """CI-8: Verify NEGATIVES.md ID uniqueness, CHANGELOG.md ordering, and CITATION.cff fields."""
    errors: List[str] = []

    # NEGATIVES.md unique table IDs
    neg_text = (ROOT / "NEGATIVES.md").read_text(encoding="utf-8")
    ids = re.findall(r"^\|\s*\*\*(NEG-[MEW]\d+)\*\*\s*\|", neg_text, flags=re.M)
    seen: Set[str] = set()
    for nid in ids:
        if nid in seen:
            errors.append(f"Duplicate NEGATIVE ID: {nid}")
        seen.add(nid)
    if len(ids) < 60:
        errors.append(f"Unexpectedly few NEGATIVE IDs parsed: {len(ids)}")

    # CHANGELOG.md structure
    ch_text = (ROOT / "CHANGELOG.md").read_text(encoding="utf-8")
    if "## [Unreleased]" not in ch_text:
        errors.append("CHANGELOG.md missing ## [Unreleased]")
    vers = re.findall(r"^## \[(\d+\.\d+\.\d+)\] - (\d{4}-\d{2}-\d{2})$", ch_text, flags=re.M)
    if len(vers) != len({v for v, _ in vers}):
        errors.append("Duplicate release version in CHANGELOG.md")
    semver_tuples = [tuple(int(x) for x in v.split(".")) for v, _ in vers]
    if semver_tuples != sorted(semver_tuples, reverse=True):
        errors.append(f"CHANGELOG.md versions not strictly descending: {[v for v, _ in vers]}")

    # CITATION.cff required keys (umbrella software repository metadata, NEG-E13)
    cff = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
    for key in ("cff-version:", "type:", "title:", "version:", "date-released:", "doi:"):
        if not re.search(rf"^{re.escape(key)}", cff, flags=re.M):
            errors.append(f"CITATION.cff missing {key}")
    if not re.search(r"^type:\s*software\b", cff, flags=re.M):
        errors.append("CITATION.cff must use 'type: software' for the Morpheus monorepo umbrella (NEG-E13)")

    if errors:
        return False, "; ".join(errors[:5])
    return True, f"NEGATIVES.md ({len(ids)} unique IDs), CHANGELOG.md ({len(vers)} ordered releases), CITATION.cff OK"


def gate_ci11_cross_paper_seam_parity() -> Tuple[bool, str]:
    """CI-11: Verify cross-paper mathematical invariants across Data Model JSONs and Lean axiom audits."""
    errors: List[str] = []
    checks = 0

    def load_json(rel: str) -> dict:
        p = ROOT / rel
        if not p.is_file():
            errors.append(f"Missing calibration JSON: {rel}")
            return {}
        return json.loads(p.read_text(encoding="utf-8"))

    p1 = load_json("data/calibrations/theorem_d_pincer_swiftpp.json")
    p2 = load_json("papers/triadic_wreath_nauru/data/triadic_nauru_calibration.json")
    p3 = load_json("papers/triadic_3adic_frontier/data/triadic_3adic_calibration.json")
    p4 = load_json("papers/arithmetic_frontiers_closure/data/arithmetic_frontiers_calibration.json")
    p5 = load_json("papers/realquad_x02116_deg8/data/realquad_x02116_deg8_calibration.json")
    p6 = load_json("papers/triadic_open_frontiers/data/triadic_open_frontiers_calibration.json")
    p7 = load_json("papers/even_primitive_octic_closure/data/even_primitive_octic_calibration.json")
    p14 = load_json("papers/euler_mascheroni_frontier/data/euler_mascheroni_calibration.json")
    p15 = load_json("papers/complete_deg8_nauru_closure/data/complete_deg8_calibration.json")
    d8 = load_json("reconciliation/deg8_imprimitive_solvable_closure/data/deg8_closure_calibration.json")
    w30 = load_json("papers/wp030_shape_propulsion/data/wp030_g4n_cycle1_calibration.json")
    w33 = load_json("papers/wp033_halo_tag_guidance/data/wp033_g4n_cycle1_calibration.json")
    w35 = load_json("papers/wp035_tuft_hagedorn_repair/data/wp035_g4n_cycle1_calibration.json")
    hs1 = load_json("papers/horizon_synthesis/piece1_propulsion_hardware/data/piece1_calibration.json")
    hs2 = load_json("papers/horizon_synthesis/piece2_smallbody_crtbp/data/piece2_calibration.json")
    hs3 = load_json("papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/data/piece3_calibration.json")
    p18 = load_json("papers/horizon_dynamics_meta_analysis/data/horizon_dynamics_meta_analysis_calibration.json")
    p19 = load_json("papers/cycle_domination_nikoghosyan/data/cycle_domination_calibration.json")
    p20 = load_json("papers/discrete_time_flatness/data/discrete_time_flatness_calibration.json")
    p21 = load_json("papers/spectral_graph_interlacing_tauceti/data/spectral_graph_interlacing_calibration.json")
    p22 = load_json("papers/yang_mills_correspondence/data/yang_mills_correspondence_calibration.json")
    if errors:
        return False, "; ".join(errors[:5])

    # 1. Paper #01 <-> PC-III Poitou-Odlyzko (6, 16, 1, 2) margin & FENV bracket
    p1_margin = p1["three_pincer_results"]["deg6_u16_h1_margin"]
    w616 = p3["F8_poitou_odlyzko_audit"]["witness_6_16_1_2"]
    p3_gap = w616["gap"]
    p3_diff = w616["exp_LB_GL128"] - w616["UB_6_16"]
    if not (
        math.isclose(p1_margin, p3_gap, rel_tol=0.0, abs_tol=1e-12)
        and math.isclose(p3_diff, p3_gap, rel_tol=0.0, abs_tol=1e-12)
        and 0.013629809157 <= p1_margin <= 0.013629809162
    ):
        errors.append(f"Paper#01<->PC-III Poitou (6,16,1,2) mismatch: {p1_margin} vs {p3_gap}")
    checks += 1

    # 2. PC-II <-> PC-III shared arithmetic graph & Shimura invariants
    if p2["D3_nauru_weil"]["prime_cadences_even"] != p3["F1_rational_nauru_and_errata"]["nauru_pi_6_to_24"]:
        errors.append("PC-II<->PC-III Nauru pi_Y(6..24) cadence mismatch")
    checks += 1

    if not (p2["D5_lame_fricke_vogt"]["aut_order"] == p3["F1_rational_nauru_and_errata"]["aut_Y_order"] == 144):
        errors.append("PC-II<->PC-III |Aut(Y)| != 144")
    checks += 1

    p2_tplr = p2["D1_non_fusion"]["T_PLR"]
    p3_tplr = p3["F1_rational_nauru_and_errata"]["tplr_group"]
    if (p2_tplr["order"], p2_tplr["commutator_order"], p2_tplr["abelianization_order"]) != (
        p3_tplr["order"],
        p3_tplr["commutator_order"],
        p3_tplr["abelianization_order"],
    ) or p3_tplr["order"] != 144:
        errors.append("PC-II<->PC-III <T,P,L,R> invariant mismatch")
    checks += 1

    f2 = p3["F2_nauru_metric_gonality"]
    if not (p2["D4_tropical"]["gonality"] == f2["star_scramble_h"] == f2["star_scramble_e"] == 6):
        errors.append("PC-II<->PC-III Nauru gonality != 6")
    checks += 1

    d9 = p2["D9_dic6_3adic"]
    f5 = p3["F5_dic6_cayley_spectrum_gonality"]
    if not (
        d9["divisorial_gonality"] == f5["scramble_S4"]["hitting_number"] == f5["scramble_S4"]["egg_cut_number"] == 8
        and d9["aut_order"] == f5["aut_Z_order"] == 96
        and d9["connected_4reg_cayley"] == f5["connected_cayley_count"] == 18
        and d9["strict_ramanujan_4reg_cayley"] == f5["ramanujan_class_size"] == 12
        and d9["weak_ramanujan_4reg_cayley"] == f5["ramanujan_class_size"] + f5["boundary_class_size"] == 18
        and d9["involutions"] == f5["involution_count"] == 43
    ):
        errors.append("PC-II<->PC-III Dic_6 Cayley/gonality/involution mismatch")
    checks += 1

    d12 = p2["D12_3adic_shimura_manin"]
    f7 = p3["F7_genus25_borel_census"]
    p2_curves = {(c["D"], c["N"], c["e2"], c["e3"]) for c in d12["all_19_results"]}
    p3_curves = {(c["D"], c["N"], c["e2"], c["e3"]) for c in f7["curves"]}
    if not (
        d12["total_genus25_pairs"] == f7["total_curves"] == 19
        and d12["torsion_free_pairs"] == f7["torsion_free_count"] == 9
        and d12["survivors"] == f7["pc2_thm73_manin_T3_survivors"] == 0
        and p2_curves == p3_curves
    ):
        errors.append("PC-II<->PC-III genus-25 Borel census mismatch")
    checks += 1

    # 3. PC-III schema 1.1.0 R1/P1 cross-language SplitMix64 digest seam
    p3_r1 = p3.get("R1_runtime_guards_and_fault_injection", {})
    p3_p1 = p3.get("P1_keyed_prng_rct_and_seam_replay", {})
    if not (
        p3.get("schema_version") == "1.1.0"
        and p3_r1.get("pass") is True
        and p3_r1.get("faults_injected") == 6
        and p3_r1.get("faults_rejected") == 6
        and p3_r1.get("laplacian_rank_Y") == 23
        and p3_r1.get("laplacian_rank_Z") == 23
        and p3_p1.get("pass") is True
        and p3_p1.get("order_invariant_replay") is True
        and p3_p1.get("xor_order_invariant_digest") == "0x8aee1bed32dffe97"
        and p3_p1.get("rct_splitmix64_digest") == "0x76597d8f13155b2c"
    ):
        errors.append("PC-III schema 1.1.0 R1/P1 cross-language SplitMix64 seam contract failed")
    checks += 1

    # 4. PC-IV <-> Paper #01 / PC-II / PC-III arithmetic closure & SplitMix64 seams
    p4_a1 = p4.get("A1_cubic_lame_noncongruence", {})
    p4_a2 = p4.get("A2_q33_level4_full_congruence", {})
    p4_a3 = p4.get("A3_real_quadratic_dic6_atlas", {})
    p4_a4 = p4.get("A4_genus25_brandt_b3_atlas", {})
    p4_a5 = p4.get("A5_degree8_poitou_odlyzko_closure", {})
    p4_r1 = p4.get("R1_runtime_guards_and_fault_injection", {})
    p4_p1 = p4.get("P1_keyed_prng_rct_and_seam_replay", {})
    p3_tf_dn = {(c["D"], c["N"]) for c in f7["curves"] if c["e2"] == 0 and c["e3"] == 0}
    p4_tf_dn = {(c["D"], c["N"]) for c in p4_a4.get("curves", [])}
    p3_d8 = p3["F8_poitou_odlyzko_audit"]["degree_8_gap"]
    if not (
        p4_a1.get("congruence_count") == 0
        and p4_a1.get("total_realizations") == 8
        and p4_a2.get("Q33_A", {}).get("congruence_realizations") == 4
        and p4_a2.get("Q33_B_twin", {}).get("congruence_realizations") == 4
        and p4_a3.get("congruence_realizations_total") == 8
        and p4_a3.get("total_realizations") == 128
    ):
        errors.append("PC-IV Frontiers 1-2 congruence atlas seam mismatch")
    checks += 1

    if not (
        p4_a4.get("total_torsion_free_curves") == 9
        and p4_a4.get("simple_curves") == 1
        and p4_a4.get("curves_realizing_Z") == 0
        and p4_tf_dn == p3_tf_dn
    ):
        errors.append("PC-IV<->PC-III 9/9 torsion-free genus-25 Borel Brandt curve set mismatch")
    checks += 1

    if not (
        math.isclose(p4_a5.get("UB_max_8_1", 0.0), p3_d8["UB_max_8_1"], rel_tol=0.0, abs_tol=1e-10)
        and math.isclose(p4_a5.get("baseline_c2_1_peak_exp_LB", 0.0), p3_d8["continuous_opt_exp_LB"], rel_tol=0.0, abs_tol=1e-10)
        and math.isclose(p4_a5.get("anti_facade_f_bad_pm1", 0.0), p3["F8_poitou_odlyzko_audit"]["anti_facade_f_bad_pm1"], rel_tol=0.0, abs_tol=1e-12)
    ):
        errors.append("PC-IV<->PC-III degree-8 (8,1,1,E) Poitou-Odlyzko seam mismatch")
    checks += 1

    if not (
        p4_r1.get("pass") is True
        and p4_r1.get("faults_rejected") == 6
        and p4_p1.get("pass") is True
        and p4_p1.get("order_invariant_replay") is True
        and p4_p1.get("xor_order_invariant_digest") == "0x37b4f6b8da592957"
        and p4_p1.get("rct_splitmix64_digest") == "0xb7fbf6c71c86c218"
    ):
        errors.append("PC-IV R1/P1 cross-language SplitMix64 seam contract failed")
    checks += 1

    # 5. PC-V <-> PC-IV Pillar V closure, X_0^21(16) anatomy, degree-8 Fejer-Riesz & SplitMix64 seams
    p5_a1 = p5.get("A1_realquad_atlas_and_c1", {})
    p5_a2 = p5.get("A2_q33_metabelian_all_level_closure", {})
    p5_a3 = p5.get("A3_w_anatomy_subgroups_snf_resonance", {})
    p5_a4 = p5.get("A4_w_involutions_dhar_and_scramble", {})
    p5_a5 = p5.get("A5_fejer_riesz_ladder_and_kills", {})
    p5_a6 = p5.get("A6_52field_subfield_sieve", {})
    p5_r1 = p5.get("R1_runtime_guards_and_fault_injection", {})
    p5_p1 = p5.get("P1_keyed_prng_rct_and_seam_replay", {})

    p4_q33_lvl4 = p4_a2.get("Q33_A", {}).get("ideal_ladder", [{}])[-1]
    p5_q33_lvl4 = p5_a2.get("direct_levels_B1", {}).get("4_v1sq_v2sq", {})
    p5_q33_lvl8_b1 = p5_a2.get("direct_levels_B1", {}).get("8_v1cu_v2cu", {})
    p5_q33_lvl8_b2 = p5_a2.get("direct_level_8_B2_twin", {})
    expected_ker1 = {"1": 4, "2": 4, "3": 4, "6": 4}
    if not (
        p5_a1.get("total_moduli_atlas_8_plus_1") == 9
        and p5_a1.get("congruence_totals", {}).get("atlas_8_locus_AB") == "8/128"
        and p5_a1.get("congruence_totals", {}).get("atlas_9_incl_C1") == "8/144"
        and p4_q33_lvl4.get("L_signed") == p5_q33_lvl4.get("L_signed") == 2304
        and p4_q33_lvl4.get("L_proj") == p5_q33_lvl4.get("L_proj") == 1152
        and p4_q33_lvl4.get("ker_1_dist") == p5_q33_lvl4.get("ker_1_dist") == expected_ker1
        and p5_q33_lvl8_b1.get("L_signed") == p5_q33_lvl8_b2.get("L_signed") == 147456
        and p5_q33_lvl8_b1.get("L_proj") == p5_q33_lvl8_b2.get("L_proj") == 73728
        and p5_q33_lvl8_b1.get("ker_1_dist") == p5_q33_lvl8_b2.get("ker_1_dist") == expected_ker1
    ):
        errors.append("PC-V<->PC-IV Frontier 5 atlas & Q(sqrt(33)) all-level closure seam mismatch")
    checks += 1

    x21_matches = [c for c in p4_a4.get("curves", []) if c.get("D") == 21 and c.get("N") == 16]
    x21 = x21_matches[0] if x21_matches else {}
    if not (
        x21.get("is_simple") is True
        and p5_a3.get("spectral_moments") == [2 * x21.get("tr_B2", -1), 2 * x21.get("tr_B4", -1), 9216]
        and math.isclose(p5_a3.get("lambda_nt", 0.0), x21.get("lambda_nt", -1.0), rel_tol=0.0, abs_tol=1e-12)
        and p5_a3.get("aut_order") == 768
        and p5_a3.get("regular_order24_total") == 88
        and p5_a3.get("dic6_regular_count") == 0
        and p5_a3.get("jacobian_order_kappa_W") == 587068342272
        and p5_a4.get("involutions_count") == 143
        and p5_a4.get("min_quotient_beta1") == 9
        and p5_a4.get("scramble_h") == 8
        and p5_a4.get("W3_axis_witnesses_count") == 3
    ):
        errors.append("PC-V<->PC-IV Frontier 6 X_0^21(16) W-graph anatomy & gonality seam mismatch")
    checks += 1

    p5_ladder = p5_a5.get("ladder", [])
    p5_kills = p5_a5.get("new_prime_kills", [])
    if not (
        len(p5_ladder) == 6
        and len(p5_kills) == 3
        and math.isclose(p5_a5.get("ub_max_deg8", 0.0), p4_a5.get("UB_max_8_1", -1.0), rel_tol=0.0, abs_tol=1e-10)
        and p5_a5.get("d_max_deg8") == int(p4_a5.get("surviving_free_core_dF_max_exact", 0)) == 890007374
        and math.isclose(p5_ladder[0].get("exp_lb", 0.0), p4_a5.get("baseline_c2_1_peak_exp_LB", -1.0), rel_tol=0.0, abs_tol=1e-10)
        and p5_ladder[0].get("min_dF_floor") == math.ceil(p4_a5.get("surviving_free_core_dF_min_exact", 0)) == 633496452
        and p5_ladder[4].get("min_dF_floor") == 642311541
        and p5_ladder[5].get("min_dF_floor") == 642364642
        and p5_kills[2].get("min_dF_floor") == 890168105 > p5_a5.get("d_max_deg8", 0)
    ):
        errors.append("PC-V<->PC-IV Frontier 7 degree-8 Fejer-Riesz ladder & prime-kill seam mismatch")
    checks += 1

    if not (
        p5_a6.get("total_fundamental_dK_le_172") == 52
        and p5_a6.get("partition") == {"two_inert": 18, "ore_and_window": 25, "forced_c11_dK44": 1, "survivors": 8}
        and p5_a6.get("total_valid_pairs_f4") == 515
        and p5_a6.get("total_valid_pairs_f5_g4n") == 512
        and p5_a6.get("f5_eliminated_shared_dF") == 642318336
        and p5_a6.get("survivors", {}).get("33", {}).get("N_min_f5") == 656
    ):
        errors.append("PC-V Frontier 7 52-field subfield sieve & f_5 trim seam mismatch")
    checks += 1

    if not (
        p5_r1.get("pass") is True
        and p5_r1.get("snf_unimodular_verified") is True
        and p5_r1.get("adversarial_faults_rejected") == "6/6"
        and p5_p1.get("pass") is True
        and p5_p1.get("xor_order_invariant_digest") == "0x000004f08846351e"
        and p5_p1.get("rct_splitmix64_digest") == "0x14c3b1428523005a"
    ):
        errors.append("PC-V R1/P1 cross-language SplitMix64 seam contract failed")
    checks += 1

    # 6. PC-VI <-> PC-V open frontiers resolution (all-degree Dic6, f_0..f_8, 50/52 -> 140, 0 quartics, SplitMix64)
    p6_g = p6.get("gates", {})
    p6_a1 = p6_g.get("A1_all_degree_dic6_rigidity", {})
    p6_a2 = p6_g.get("A2_fejer_riesz_ladder", {})
    p6_a3 = p6_g.get("A3_52field_sieve", {})
    p6_a4 = p6_g.get("A4_imprimitive_zero_tower", {})
    p6_a5 = p6_g.get("A5_primitive_quartic_closure", {})
    p6_r1 = p6_g.get("R1_runtime_guards", {})
    p6_p1 = p6_g.get("P1_keyed_rcts_and_seams", {})

    if not (
        p6_a1.get("d2_count") == 56
        and p6_a1.get("d3_count") == 318
        and p6_a1.get("d3_valid_curves") == 0
        and p6_a1.get("d4_count") == 1620
        and p6_a1.get("d4_valid_curves") == 0
        and p6_a1.get("d5_survivors") == 0
        and p6_a1.get("d6_survivors") == 0
        and p6_a1.get("rational_moduli") == 5
        and p6_a1.get("real_quadratic_moduli") == p5_a1.get("total_moduli_atlas_8_plus_1") == 9
        and p6_a1.get("global_total_moduli") == 14
    ):
        errors.append("PC-VI<->PC-V all-degree Dic_6 rigidity seam mismatch")
    checks += 1

    p6_lad = p6_a2.get("ladder", {})
    if not (
        p6_a2.get("D_max_deg8") == p5_a5.get("d_max_deg8") == 890007374
        and p6_lad.get("f_0", {}).get("min_dF") == p5_ladder[0].get("min_dF_floor") == 633496452
        and p6_lad.get("f_4", {}).get("min_dF") == p5_ladder[4].get("min_dF_floor") == 642311541
        and p6_lad.get("f_8", {}).get("min_dF") == 642493229
        and p6_a2.get("c11_c37_f8_opt_min_dF") == 890427256 > 890007374
        and p6_a2.get("deg6_f4_uncond_min_dR") == 251360
        and p6_a2.get("deg6_f4_c2_1_min_dR") == 876558
        and p6_a2.get("deg6_f8_c2_2_min_dR") == 3300576
    ):
        errors.append("PC-VI<->PC-V Fejer-Riesz f_0..f_8 & deg-6 resolvent seam mismatch")
    checks += 1

    if not (
        p6_a3.get("v3_total_norms") == p5_a6.get("total_valid_pairs_f4") == 515
        and p6_a3.get("v4_total_norms") == 231
        and p6_a3.get("v5_total_norms") == 140
        and p6_a3.get("dK17_v5_final") == 0
        and p6_a3.get("ramified_2_survivors", {}).get("8", {}).get("v5_count") == 120
        and p6_a3.get("ramified_2_survivors", {}).get("12", {}).get("v5_count") == 20
        and p6_a3.get("ramified_2_survivors", {}).get("8", {}).get("v5_all_f_sgn_zero") is True
        and p6_a3.get("ramified_2_survivors", {}).get("12", {}).get("v5_all_f_sgn_zero") is True
    ):
        errors.append("PC-VI<->PC-V 50/52 real-quadratic subfield collapse (515->231->140) seam mismatch")
    checks += 1

    if not (
        p6_a4.get("imprimitive_towers_surviving") == 0
        and p6_a4.get("final_4_conductors_actual") == {"A": 8, "B": 4, "C": 6, "D": 4}
        and p6_a4.get("triple_compositum_dF") == 3288334336
        and p6_a5.get("hunter_prim_all") == 1061
        and p6_a5.get("hunter_sf_le_14916") == 534
        and p6_a5.get("distinct_prim_quartics_dL_le_14916") == 27
        and p6_a5.get("distinct_with_c3_zero") == 13
        and p6_a5.get("distinct_with_allowed_t2") == [2777, 6224, 6809, 10889, 11324, 13676]
        and p6_a5.get("primitive_quartic_towers_surviving") == 0
        and p6_a5.get("total_quartic_subfields_surviving") == 0
    ):
        errors.append("PC-VI total zero-quartic-subfield closure seam mismatch")
    checks += 1

    if not (
        p6_r1.get("pass") is True
        and p6_r1.get("guards_passed") == 6
        and p6_p1.get("pass") is True
        and p6_p1.get("rct12_v4_hits") == 258
        and p6_p1.get("rct12_v6_hits") == 118
        and p6_p1.get("rct12_violations") == 0
        and p6_p1.get("rct13_q2_forbidden_hits") == 0
        and p6_p1.get("seam_xor_hex") == "0x0000000000000311"
        and p6_p1.get("seam_fnv1a64_hex") == "0xacbb97af335d941d"
    ):
        errors.append("PC-VI R1/P1 cross-language SplitMix64 seam contract failed")
    checks += 1

    # 6b. Deg8Closure <-> PC-VI 52/52 imprimitive & 8T25/8T36 solvable primitive closure seams
    d8_g = d8.get("gates", {})
    d8_b1 = d8_g.get("B1_local_eisenstein_split_inert", {})
    d8_b2 = d8_g.get("B2_fejer_riesz_deg7_and_pairs", {})
    d8_b3 = d8_g.get("B3_52of52_bucket1_and_bucket2", {})
    d8_b4 = d8_g.get("B4_52of52_bucket3_and_bucket4", {})
    d8_b5 = d8_g.get("B5_solvable_prim_8T25_8T36", {})
    d8_r1 = d8_g.get("R1_runtime_guards", {})
    d8_p1 = d8_g.get("P1_keyed_rcts_and_seams", {})

    if not (
        d8.get("all_gates_passed") is True
        and d8_b1.get("cases_per_ring") == 32768
        and d8_b1.get("rings", {}).get("Z2_sqrt2", {}).get("4") == {"f0_INERT": 16384}
        and d8_b1.get("rings", {}).get("Z2_sqrt2", {}).get("8") == {"f0_INERT": 2048, "f2": 2048}
        and d8_b1.get("rings", {}).get("Z2_sqrt3", {}).get("4") == {"f0_INERT": 16384}
        and d8_b1.get("rings", {}).get("Z2_sqrt3", {}).get("8") == {"f0_INERT": 2048, "f2": 2048}
        and d8_b1.get("v8_excluded_from_v4") is True
    ):
        errors.append("Deg8Closure local ramified-2 Eisenstein split/inert seam mismatch")
    checks += 1

    if not (
        d8_b2.get("deg7_f4_min_dM") == 6018727
        and d8_b2.get("deg8_f8_base_min_dF") == p6_a2.get("ladder", {}).get("f_8", {}).get("min_dF") == 642493229
        and d8_b2.get("deg6_f4_uncond_min_dR") == p6_a2.get("deg6_f4_uncond_min_dR") == 251360
        and d8_b2.get("deg6_f4_c2_1_min_dR") == p6_a2.get("deg6_f4_c2_1_min_dR") == 876558
        and d8_b2.get("forbidden_deg8_pair_count") == 17
    ):
        errors.append("Deg8Closure<->PC-VI Fejer-Riesz deg-6/7/8 floor seam mismatch")
    checks += 1

    if not (
        d8_b3.get("pc6_input_norms") == p6_a3.get("v5_total_norms") == 140
        and d8_b3.get("bucket1_split_inert_killed", {}).get("total") == 52
        and d8_b3.get("bucket2_unit_surjection_killed", {}).get("total") == 54
        and d8_b3.get("v2_eq_8_remaining") == 0
        and d8_b4.get("bucket3_v6_killed") == 30
        and d8_b4.get("bucket4_final4_killed") == 4
        and d8_b4.get("total_norms_eliminated") == 140
        and d8_b4.get("total_norms_surviving") == 0
        and d8_b4.get("real_quadratic_subfields_closed") == 52
        and d8_b4.get("imprimitive_degree8_fields_surviving") == 0
    ):
        errors.append("Deg8Closure<->PC-VI 52/52 real-quadratic closure (140->88->34->0) seam mismatch")
    checks += 1

    if not (
        d8_b5.get("8T25_AGL1_8", {}).get("closed") is True
        and d8_b5.get("8T36_AGammaL1_8", {}).get("closed") is True
        and d8_b5.get("8T36_AGammaL1_8", {}).get("unramified_7_nmid_h_killed") == 22
        and d8_b5.get("total_transitive_groups_eliminated") == 45
        and d8_b5.get("remaining_nonsolvable_primitive_groups") == ["PSL_2(7)", "PGL_2(7)", "AGL_3(2)", "A_8", "S_8"]
    ):
        errors.append("Deg8Closure 8T25/8T36 solvable primitive 45/50 closure seam mismatch")
    checks += 1

    if not (
        d8_r1.get("pass") is True
        and d8_r1.get("guards_passed") == 6
        and d8_r1.get("F52_h3_positive_control_Q_sqrt2_sqrt229", {}).get("f3_cokernel_dim") == 1
        and d8_p1.get("pass") is True
        and d8_p1.get("rct14_v4_hits") == 245
        and d8_p1.get("rct14_v8_f0_hits") == 30
        and d8_p1.get("rct14_violations") == 0
        and d8_p1.get("seam_xor_hex") == "0x00000003ffffbed6"
        and d8_p1.get("seam_fnv1a64_hex") == "0xdb8c99539baea164"
    ):
        errors.append("Deg8Closure R1/P1 positive-control & SplitMix64 seam contract failed")
    checks += 1

    # 6c. PC-VII <-> Deg8Closure / PC-VI even-primitive octic closure, record floors & SplitMix64 seams
    p7_g = p7.get("gates", {})
    p7_e1 = p7_g.get("E1_local_census_and_pass10", {})
    p7_e2 = p7_g.get("E2_agl3_structure", {})
    p7_e3 = p7_g.get("E3_agl3_waterfall", {})
    p7_e4 = p7_g.get("E4_a8_waterfall", {})
    p7_e5 = p7_g.get("E5_pairs_triples_and_record_floors", {})
    p7_e6 = p7_g.get("E6_g13_grh_and_addendum_b", {})
    p7_e7 = p7_g.get("E7_portfolio_meta", {})
    p7_r1 = p7_g.get("R1_adversarial_swe_sweep_20", {})
    p7_p1 = p7_g.get("P1_keyed_rcts_and_seams", {})

    if not (
        p7.get("all_gates_passed") is True
        and p7_e1.get("total_squares") == 115
        and p7_e1.get("ore_valid_squares") == 85
        and p7_e1.get("thm1_v2m1_killed") == 22
        and p7_e1.get("pass10_k4_unr_disc") == 229
        and p7_e1.get("pass10_local_cancellation_mod8") == 1
        and p7_e1.get("ore_x8_2x_2_odd_part") == 7565065
    ):
        errors.append("PC-VII local 85-square census & Pass #10 NEG-M41 seam mismatch")
    checks += 1

    if not (
        p7_e2.get("agl3_order") == 1344
        and p7_e2.get("affine_planes_v4") == 14
        and p7_e2.get("tame3_pairs") == 672
        and p7_e2.get("c01_ramified_patterns") == 10
        and p7_e2.get("complementarity_all_hold") is True
        and p7_e3.get("killed") == 72
        and p7_e3.get("survivors_count") == 13
        and p7_e3.get("poitou_15_passed") == 15
        and p7_e3.get("neg_m44_dual_barrier_verified") is True
    ):
        errors.append("PC-VII AGL_3(2) structure, 72/85 waterfall, & NEG-M44 barrier seam mismatch")
    checks += 1

    if not (
        p7_e4.get("total_killed") == 36
        and p7_e4.get("survivors_count") == 49
        and p7_e4.get("new_36th_kill_m") == 29735
        and p7_e4.get("strict_nesting_13_subset_49_subset_85") is True
        and p7_e5.get("record_floor_general") == 883130516
        and p7_e5.get("record_floor_a8") == 883133187
        and p7_e5.get("record_floor_agl3") == 883136904
        and p7_e5.get("pure_poitou_pairs") == 16
        and p7_e5.get("pure_poitou_triples") == 53
        and p7_e5.get("triple_11_41_103_killed") is True
    ):
        errors.append("PC-VII A_8 36/85 closure (m=29735) & world-record Zero-GRH floor seam mismatch")
    checks += 1

    if not (
        p7_e6.get("addendum_b_consensus_fnv") == "0x4d9d11e73f0943f9"
        and p7_e6.get("quarantined_grh_above_dmax") is True
        and p7_e7.get("canonical_papers_total") == 13
        and p7_e7.get("degree8_groups_closed") == 47
        and p7_e7.get("total_logged_negatives") == 86
        and p7_e7.get("paper01_hexagon_id") == "hexagon:2611.01373v1"
        and p7_r1.get("guards_passed") == 20
        and p7_r1.get("misses") == 0
    ):
        errors.append("PC-VII portfolio synthesis, Addendum B FNV, & 20/20 SWE-sweep seam mismatch")
    checks += 1

    if not (
        p7_p1.get("pass") is True
        and p7_p1.get("order_invariant_replay") is True
        and p7_p1.get("violations") == 0
        and p7_p1.get("seam_xor_hex") == "0x0a442c9181a7757d"
        and p7_p1.get("seam_fnv1a64_hex") == "0x70c5948db4506d68"
    ):
        errors.append("PC-VII P1 cross-language SplitMix64 seam contract failed")
    checks += 1

    # 6d. Paper #14 (Euler-Mascheroni Frontier) 5000d Bessel, Theorem EM2b, outward CF, 120 CA, & SplitMix64 seams
    p14_g = p14.get("gates", {})
    p14_g1 = p14_g.get("G1_5000d_bessel_and_companions", {})
    p14_g2 = p14_g.get("G2_diophantine_obstructions_and_sondow", {})
    p14_g3 = p14_g.get("G3_cf_frontier_and_gauss_kuzmin", {})
    p14_g4 = p14_g.get("G4_robin_ca_mertens_stieltjes", {})
    p14_r1 = p14_g.get("R1_falsification_and_runtime_guards", {})
    p14_p1 = p14_g.get("P1_keyed_rcts_and_seams", {})

    if not (
        p14.get("all_gates_passed") is True
        and p14_g1.get("certified_digits") == 5000
        and p14_g1.get("n2950_terms") == 12766
        and p14_g1.get("n2980_terms") == 12854
        and p14_g1.get("n2950_vs_n2980_exact_5000d_match") is True
        and p14_g1.get("gamma_5000d_sha256") == "9cf1449cf587ee3bfeb585b42f14303f94efc970175261176138da1b066c8cbb"
    ):
        errors.append("Paper #14 G1 5000d Bessel algorithmic-diversity seam mismatch")
    checks += 1

    if not (
        p14_g2.get("aptekarev_steps") == 150
        and p14_g2.get("aptekarev_exact_divs") == 149
        and p14_g2.get("aptekarev_p5") == 10062642
        and p14_g2.get("aptekarev_q5") == 17254920
        and p14_g2.get("aptekarev_q150_fnv1a64") == "0x355f74ac4fc90539"
        and p14_g2.get("gompertz_q150_fnv1a64") == "0x7c14f80c851b7ca8"
        and p14_g2.get("theorem_em2b_all_positive_and_palindromic") is True
        and len(p14_g2.get("sondow_n1_to_16", [])) == 16
    ):
        errors.append("Paper #14 G2 150-step Aptekarev/Gompertz & Sondow Theorem EM2b seam mismatch")
    checks += 1

    if not (
        p14_g3.get("gamma", {}).get("terms") == 4924
        and p14_g3.get("gamma", {}).get("outward_floor_exp") == 2507
        and p14_g3.get("e_gamma", {}).get("outward_floor_exp") == 2509
        and p14_g3.get("e_neg_gamma", {}).get("outward_floor_exp") == 2509
        and p14_g3.get("delta", {}).get("outward_floor_exp") == 2508
        and p14_g3.get("ein1", {}).get("outward_floor_exp") == 2509
        and p14_g3.get("k19_p") == 367504267
        and p14_g3.get("k19_q") == 636684500
    ):
        errors.append("Paper #14 G3 outward CF frontier (>10^2507..10^2509) seam mismatch")
    checks += 1

    if not (
        p14_g4.get("robin_exceptions_le_5040_count") == 26
        and p14_g4.get("robin_post_5040_champion_n") == 10080
        and p14_g4.get("robin_post_5040_champion_sigma") == 39312
        and p14_g4.get("ca_count") == 120
        and p14_g4.get("ca_n120_digits") == 221
        and p14_g4.get("ca_n120_log10", 0.0) > 220.0
        and len(p14_g4.get("stieltjes_50d", {})) == 7
        and p14_r1.get("pass") is True
        and p14_r1.get("guards_passed") == 12
        and p14_r1.get("misses") == 0
    ):
        errors.append("Paper #14 G4 Robin/120-CA/Stieltjes & R1 12/12 guard seam mismatch")
    checks += 1

    if not (
        p14_p1.get("pass") is True
        and p14_p1.get("order_invariant_replay") is True
        and p14_p1.get("seed_hex") == "0xe01e296020260014"
        and p14_p1.get("rct18_trials") == 512
        and p14_p1.get("rct18_violations") == 0
        and p14_p1.get("rct19_replicates") == 256
        and p14_p1.get("seam_xor_hex") == "0x772de0f7f4fc8dfd"
        and p14_p1.get("seam_fnv1a64_hex") == "0xf82890ca5e4adff2"
    ):
        errors.append("Paper #14 P1 cross-language SplitMix64 seam contract failed")
    checks += 1

    # 6e. Paper #15 (PC-VIII: Complete 50/50 Degree-8 Closure) <-> PC-VII / Deg8Closure / PC-VI seams
    p15_g = p15.get("gates", {})
    p15_g1 = p15_g.get("G1_e6_e7_ceilings_luts_and_m13_rigidity", {})
    p15_g2 = p15_g.get("G2_track1_deg7_and_wp095_round2", {})
    p15_g3 = p15_g.get("G3_track2_deg8_round2_and_controls", {})
    p15_g4 = p15_g.get("G4_preserved_negatives_m51_m52_and_portfolio", {})
    p15_r1 = p15_g.get("R1_mechanical_falsifiers_12", {})
    p15_p1 = p15_g.get("P1_keyed_rcts_and_seams", {})

    if not (
        p15.get("all_gates_passed") is True
        and p15_g1.get("deg7_slices") == 73
        and p15_g1.get("deg8_slices") == 62
        and p15_g1.get("lut_counts") == {
            "d8_p2": 89,
            "d8_p3": 1668,
            "d7_p2": 18,
            "d7_p3": 432,
            "d7_p5": 17505,
            "d7_p7": 170625,
        }
        and p15_g1.get("m13_primes_count", 0) + p15_g1.get("m13_semiprimes_count", 0) == p7_e3.get("survivors_count") == 13
        and p15_g1.get("euler_primes_verified") == 303
    ):
        errors.append("Paper #15 (PC-VIII) <-> PC-VII G1 E6/E7 ceilings, LUTs & M_13 seam mismatch")
    checks += 1

    if not (
        p15_g2.get("deg7_hits_verified") == 6
        and p15_g2.get("f29737_exact_dF") == 43330169281
        and p15_g2.get("f29737_round2_index") == 1
        and p15_g2.get("wp095_hits_verified") == 9
        and p15_g2.get("wp095_min_dF") == 56547121408
    ):
        errors.append("Paper #15 (PC-VIII) G2 Track-1 deg-7 & WP 095 Round-2 seam mismatch")
    checks += 1

    if not (
        p15_g3.get("ctrl_2q17_index") == 268435456
        and p15_g3.get("ctrl_2q17_dF") == 410338673
        and p15_g3.get("live_d8_s0_sweep", {}).get("tr") == 0
        and p15_g3.get("live_d8_s0_sweep", {}).get("uncert") == 0
        and len(p15_g3.get("track2_hits", [])) == 13
        and p15_g3.get("track2_min_dF") == 14165877872
        and p15_g3.get("sq115_even_imprimitive") == 3
        and p15_g3.get("sq115_reducible_factored") == 1
    ):
        errors.append("Paper #15 (PC-VIII) G3 Track-2 deg-8 Round-2 & 2*Q(z17)+ control seam mismatch")
    checks += 1

    if not (
        p15_g4.get("neg_m51_ghosts_blocked") == 3
        and p15_g4.get("neg_m52_fp", {}).get("exact") == 6
        and p15_g4.get("neg_m52_fp", {}).get("wrapped_i128") == 8
        and p15_g4.get("neg_m52_fp", {}).get("checked_i128") == -1
        and p15_g4.get("neg_m52_fr", {}).get("exact") == 8
        and p15_g4.get("neg_m52_fr", {}).get("wrapped_i128") == 6
        and p15_g4.get("neg_m52_fr", {}).get("checked_i128") == -1
        and p15_g4.get("degree8_groups_closed") == 50
        and p15_g4.get("degree8_groups_total") == 50
        and p15_g4.get("canonical_papers_total") == 15
        and p15_g4.get("canonical_ams_latex_papers") == 12
        and len(CANONICAL_PAPERS) == 19
        and p15_g4.get("total_logged_negatives") == 95
        and p15_r1.get("pass") is True
        and p15_r1.get("guards_passed") == 12
        and p15_r1.get("misses") == 0
    ):
        errors.append("Paper #15 (PC-VIII) G4 NEG-M51/M52, 50/50 closure & R1 12/12 guard seam mismatch")
    checks += 1

    if not (
        p15_p1.get("pass") is True
        and p15_p1.get("order_invariant_replay") is True
        and p15_p1.get("seed_hex") == "0x8750c10520260015"
        and p15_p1.get("rct20_trials") == 512
        and p15_p1.get("rct20_violations") == 0
        and p15_p1.get("anchor_count") == 18
        and p15_p1.get("seam_xor_hex") == "0x7ab693534b346761"
        and p15_p1.get("seam_fnv1a64_hex") == "0x216cd4e20628575a"
    ):
        errors.append("Paper #15 (PC-VIII) P1 cross-language SplitMix64 seam contract failed")
    checks += 1

    # 7. WP 030-035 <-> Horizon Synthesis headline invariant seams
    wp_hs_pairs = [
        (
            "Thm G1 (WP030<->HS1)",
            w30["checks"]["D3_equilateral_hopf_and_T_shape_divergence"]["t_ratio_q0p95"],
            hs1["results"]["D2"]["g1_ke_q95"],
        ),
        (
            "Thm G3 point-mass L2 ref (WP033<->HS2)",
            w33["checks"]["D1_k11_c149_and_theorem_g3"]["didymos_y_exact_resonance_L_m"],
            hs2["results"]["D4"]["didymos_L_y_star_point_mass_l2_ref_m"],
        ),
        (
            "NEG-W22 (WP035<->HS3)",
            w35["results"]["D1_trackA_spectral_zeta_eq65_and_neg_w22"]["metrics"]["neg_w22_s3_true_ratio"],
            hs3["results"]["D4"]["S3_true_ratio"],
        ),
        (
            "Thm G6 (WP035<->HS3)",
            w35["results"]["D4_theorem_g6_hagedorn_equivalence_breaking"]["metrics"]["hagedorn_regimes"][
                "chandrasekaran_clock"
            ]["canonical_gamma_rms_disp"],
            hs3["results"]["D5_P1"]["theorem_g6_exact"]["chandrasekaran_257_90"]["gamma_sigma_over_mean"],
        ),
    ]
    for label, a_val, b_val in wp_hs_pairs:
        if not math.isclose(a_val, b_val, rel_tol=0.0, abs_tol=1e-12):
            errors.append(f"{label} mismatch: {a_val} vs {b_val}")
        checks += 1

    # 7b. Horizon Synthesis Piece I (v1.7.7) NEG-W31..NEG-E23, Corollary 6.2, Gate D5 differential controls & 3-plane SplitMix64 seam contract
    hs1_d1 = hs1.get("results", {}).get("D1", {})
    hs1_d4 = hs1.get("results", {}).get("D4", {})
    hs1_d5 = hs1.get("results", {}).get("D5", {})
    hs1_p1 = hs1.get("results", {}).get("P1", {})
    if not (
        hs1.get("schema_version") == "1.2.0"
        and hs1_d1.get("neg_w31_3d_repaired_max_err", 1.0) < 1e-14
        and 0.0 < hs1_d1.get("neg_w32_3d_maccullagh_relerr", 1.0) < 1e-3
        and hs1_d1.get("maccullagh_correspondence_max_c4", 17.0) <= 16.0
        and 0.181082 <= hs1_d4.get("corollary_6_2_e_g4_min", 0.0) <= 0.181084
        and hs1_d4.get("corollary_6_2_universal_all_orbit_floor", 0.0) > 9.3215
        and hs1_d5.get("forest_ruth_kepler_q0", {}).get("status") == "AGREES"
        and hs1_d5.get("forest_ruth_kepler_q0", {}).get("max_dE", 1.0) < 1e-9
        and hs1_d5.get("fp32_1024_triads_cancellation", {}).get("factored_status") == "FIXED"
        and hs1_d5.get("fp32_1024_triads_cancellation", {}).get("naive_wipeout_count", 0) >= 300
        and hs1_d5.get("fp32_1024_triads_cancellation", {}).get("max_factored_f32_relerr", 1.0) < 1e-5
        and hs1_d5.get("forest_ruth_vs_rk4_r1_splitting", {}).get("status") == "DISAGREES_AND_CLASSIFIED"
        and hs1_d5.get("forest_ruth_vs_rk4_r1_splitting", {}).get("degradation_factor", 0.0) > 1000.0
        and 3.7 <= hs1_d5.get("theorem_4_2_empirical_scaling", {}).get("max_dR_scaling_ratio_L1_over_L2", 0.0) <= 4.3
        and hs1_p1.get("final_digest") == "0x1156b7558c78243a"
        and hs1_p1.get("order_invariant_replay") is True
        and hs1_p1.get("seam_xor_hex") == "0x9d460e1367514351"
        and hs1_p1.get("seam_fnv1a64_hex") == "0x47b7cea848629049"
    ):
        errors.append("HS-I (v1.7.7) NEG-W31..E23 / Corollary 6.2 / Gate D5 / 3-plane SplitMix64 seam contract failed")
    checks += 1

    # 7c. Horizon Synthesis Piece II (v1.13.4) NEG-W33/NEG-E34 Kaula Bennu, L2 eq, converged Wu flyby & TAG RK4 ODE seam
    hs2_d1 = hs2.get("results", {}).get("D1", {})
    hs2_d4 = hs2.get("results", {}).get("D4", {})
    hs2_r1 = hs2.get("results", {}).get("R1", {})
    hs2_p1 = hs2.get("results", {}).get("P1", {})
    if not (
        hs2.get("schema_version") == "1.3.0"
        and math.isclose(hs2_d1.get("net_equatorial_coeff", 0.0), 0.030846338222789888, rel_tol=0.0, abs_tol=1e-12)
        and 1001.65 <= hs2_d1.get("srp_crossover_radius_full_m", 0.0) <= 1001.68
        and 39.068 <= hs2_d4.get("didymos_L_y_star_m", 0.0) <= 39.071
        and 103.74 <= hs2_d4.get("didymos_y_star_altitude_m", 0.0) <= 103.76
        and hs2_d4.get("max_eq_force_res", 1.0) < 1e-13
        and hs2_r1.get("elevated_safe_wu_max_dcj", 1.0) < 2e-5
        and 330.10 <= hs2_r1.get("elevated_safe_wu_alt_km", 0.0) <= 330.15
        and 11.40 <= hs2_r1.get("elevated_safe_wu_dv_l2_mps", 0.0) <= 11.46
        and hs2_r1.get("elevated_safe_wu_cj", 9.0) < hs2_r1.get("c_l2", 0.0) < hs2_r1.get("c_l1", 0.0)
        and 11.513 <= hs2_p1.get("sink_600_cm", 0.0) <= 11.516
        and 7.035 <= hs2_p1.get("sink_1190_cm", 0.0) <= 7.038
        and hs2_p1.get("rk4_ode_err_m", 1.0) < 1e-11
        and hs2_p1.get("mc200_safe_count") == 200
        and hs2_p1.get("mc200_digest") == "0xaa33ca849e87e22b"
    ):
        errors.append("HS-II (v1.13.4) NEG-W33/NEG-E34 Kaula Bennu / extended-body L2 / converged Wu flyby / TAG RK4 seam failed")
    checks += 1

    # 7d. Horizon Synthesis Piece III (v1.11.1) dilog residual, S3 remainder, Sen/Hagedorn alpha & RCT seam
    hs3_d1 = hs3.get("results", {}).get("D1", {})
    hs3_d3 = hs3.get("results", {}).get("D3", {})
    hs3_d4 = hs3.get("results", {}).get("D4", {})
    hs3_rct = hs3.get("results", {}).get("D5_P1", {}).get("rct_1600_alpha_257_90", {})
    if not (
        hs3.get("schema_version") == "1.0.0"
        and hs3_d1.get("k12_re_dilog_residual", 1.0) < 1e-14
        and hs3_d3.get("wp034_fixed_sb_mixed") == "106/45"
        and hs3_d3.get("wp035_alpha") == "257/90"
        and math.isclose(
            hs3_d4.get("S3_dropped_ratio_printed", 0.0) - hs3_d4.get("S3_true_ratio", 0.0),
            1.0,
            rel_tol=0.0,
            abs_tol=1e-12,
        )
        and hs3_d4.get("beltrami_k4_chirality_split") == [4, 4]
        and hs3_rct.get("trials") == 1600
        and hs3_rct.get("digest") == "0x79a0e86265d534e9"
    ):
        errors.append("HS-III (v1.11.1) dilog / S3 remainder / alpha=257/90 / Beltrami / RCT seam failed")
    checks += 1

    # 7e. Paper #18 cross-domain meta-analysis cohort, Five-Pillar frontiers, Cochran Q / Pairwise REML / PM & HS-II TAG seam
    p18_lean = p18.get("lean4_verification", {})
    p18_ml = p18.get("mathlib4_palomar_3kernel", {})
    p18_fp = p18.get("five_pillar_frontiers", {})
    p18_mc = p18.get("meta_analysis_cohort", {})
    p18_seam = p18.get("cross_plane_seam", {})
    p18_seam5 = p18.get("cross_plane_seam_five_pillars", {})
    p18_depths = p18_mc.get("bennu_tag_depths_cm_500_600_700_1190", [])
    if not (
        p18_lean.get("theorems_proved") == 23
        and p18_lean.get("audited_entrypoint_theorems") == 30
        and p18_lean.get("classical_choice") == 0
        and p18_lean.get("sorry_ax") == 0
        and p18_ml.get("theorems_proved") == 17
        and p18_ml.get("sorry_ax") == 0
        and p18_mc.get("k_studies") == 18
        and p18_mc.get("total_weight_W") == 267
        and p18_mc.get("q_pairwise_shifted_2p30_exact_rational_err") == 0.0
        and 1.0e-8 < p18_mc.get("q_pairwise_shifted_2p30_f64_rel_err", 0.0) < 2.0e-8
        and 3.07 < p18_mc.get("tau_sq_pairwise_reml", 0.0) < 3.08
        and 3.07 < p18_mc.get("tau_sq_paule_mandel", 0.0) < 3.08
        and p18_mc.get("reml_frobenius_fisher_info", 0.0) > 0.85
        and p18_mc.get("retrospective_discrepancies_cataloged") == 24
        and len(p18_depths) == 4
        and math.isclose(p18_depths[1], round(hs2_p1.get("sink_600_cm", 0.0), 4), rel_tol=0.0, abs_tol=1e-4)
        and p18_seam.get("trials") == 1600
        and p18_seam.get("xor_digest") == "0xa72ccd32947d1178"
        and p18_seam.get("fnv1a64_digest") == "0x604d725ffe0a046d"
        and 3.28612 < p18_fp.get("p1_true_classical_bryuno_phi", 0.0) < 3.28614
        and 0.13784 < p18_fp.get("p2_s3_coexact_sobolev_c", 0.0) < 0.13785
        and p18_fp.get("p5_bimodal_bnb_suboptimal_basin_pruned") is True
        and -17.576 < p18_fp.get("p5_bimodal_bnb_global_lb", 0.0) < -17.574
        and -17.571 < p18_fp.get("p5_bimodal_bnb_global_ub", 0.0) < -17.570
        and p18_fp.get("mph_l4_sealed_theorems") == 30
        and p18_seam5.get("trials") == 1024
        and p18_seam5.get("violations") == 0
        and p18_seam5.get("xor_digest") == "0x6dfa2f6b8f0f3b84"
        and p18_seam5.get("fnv1a64_digest") == "0x6a97314617b79dd1"
    ):
        errors.append("Paper #18 meta-analysis / Five-Pillar / Cochran Q / Pairwise REML / HS-II TAG / SplitMix64 seam failed")
    checks += 1

    # 7f. Paper #19 (v1.14.0 -> Ed.9 E13 / 170 Lean4 + 22 .mph) Cycle Domination, Kelmans Potential, 6-plane formal + numerical seams
    p19_fp = p19.get("formal_planes", {})
    p19_l1 = p19_fp.get("pure_lean4_zero_mathlib", {})
    p19_l2 = p19_fp.get("mathlib4_palomar_3kernel", {})
    p19_l3 = p19_fp.get("mathlib4_upstream_libraries", {})
    p19_mph = p19_fp.get("morpheus_l4_sealed_mph", {})
    p19_bank = p19.get("rct_correspondence_bank", {})
    p19_w = p19.get("sharpness_witnesses", {})
    p19_ed4 = p19.get("edition4_hypotheses_h1_h10", {})
    p19_ed5 = p19.get("edition5_repairs_e7_e10", {})
    p19_ed6 = p19.get("edition6_bridges_e11", {})
    p19_ed8 = p19.get("edition8_realizability_e12", {})
    p19_ed9 = p19.get("edition9_closures_e13", {})
    p19_ed10 = p19.get("edition10_closures_e14", {})
    p19_bc = p19_ed4.get("bondy_cascade_k4_to_k10", {})
    p19_km = p19_ed4.get("kelmans_multistep_witnesses", {})
    if not (
        p19.get("seam_p19") == "0x9281c8cc5c5ce989"
        and p19.get("seam_p19_ed4") == "0x852284b9599ac351"
        and p19.get("seam_p19_ed5") == "0x2060bab0d7700dd0"
        and p19.get("seam_p19_ed6") == "0xa0e884a60b002e25"
        and p19.get("seam_p19_ed8") == "0xda641bc9a43230e5"
        and p19.get("seam_p19_ed9") == "0x2b4b1fcb2628d730"
        and p19.get("seam_p19_ed10") == "0x96856b81006fb82b"
        and p19.get("upstream_merge_commit") == "1109232f8451"
        and p19_l1.get("theorems") == 82
        and p19_l1.get("classical_choice_count") == 0
        and p19_l1.get("sorry_count") == 0
        and p19_l2.get("theorems") == 22
        and p19_l2.get("sorry_count") == 0
        and p19_l3.get("total_lean4_theorems") == 174
        and p19_mph.get("module") == "CycleDominationP19"
        and p19_mph.get("theorems") == 24
        and p19_mph.get("seam_xor") == "0xf4d16586d07deb9f"
        and p19_mph.get("seam_fnv") == "0x3a692cc1160736b3"
        and p19_bank.get("random_graphs") == 128
        and p19_bank.get("thm1_instances") == 150
        and p19_bank.get("thm2_instances") == 102
        and p19_bank.get("woodall_lining_instances") == 3134
        and p19_bank.get("kelmans_shifts") == 121
        and p19_bank.get("ed6_traps") == "2/2"
        and p19_bank.get("ed8_traps") == "3/3"
        and p19_bank.get("ed9_traps") == "3/3"
        and p19_bank.get("ed10_traps") == "2/2"
        and p19_bank.get("total_traps") == "30/30"
        and p19_bank.get("violations") == 0
        and p19_bc.get("k4", {}).get("after_h6") == 0
        and p19_bc.get("k5", {}).get("after_h6") == 150
        and p19_bc.get("k6", {}).get("n_box") == 2037
        and p19_bc.get("k6", {}).get("after_h6") == 360
        and p19_ed4.get("v2_charging_trials") == 2000
        and p19_ed5.get("telescoping_cases") == 441
        and p19_ed5.get("mask_cyclic_checks") == 58800
        and p19_ed5.get("tag_cyclic_checks") == 9837
        and p19_ed5.get("old_2s_plus_2_refuted") == 6137
        and p19_ed5.get("huliu_bank_checked") == 6
        and p19_ed5.get("huliu_sharp_checked") == 4
        and p19_ed5.get("dp_checks") == 19
        and p19_ed5.get("k3_v2_checked") == 19588
        and p19_ed6.get("c6_nonadj_kelmans", {}).get("tau_before") == 24
        and p19_ed6.get("c6_nonadj_kelmans", {}).get("tau_after") == 32
        and p19_ed6.get("c6_nonadj_kelmans", {}).get("ed5_old_g6_path") == 4
        and p19_ed6.get("ud3_k3_cut_refutation", {}).get("cut_yz") == 4
        and p19_ed6.get("ud3_k3_cut_refutation", {}).get("k3_cut_checked_k2_to_k12") == 126533
        and p19_ed6.get("ud4_master_g_census", {}).get("r0_positive") == 369
        and p19_ed6.get("ud4_master_g_census", {}).get("h3_diff_cells_r2") == 1944
        and p19_ed6.get("ud4_master_g_census", {}).get("h8_diff_cells_r2") == 1932
        and p19_ed6.get("v1_simplegraph_bridges_added") == 3
        and p19_ed8.get("path4_no_c4_count") == 3
        and p19_ed8.get("ed8_dp_checks") == 28
        and p19_ed8.get("bondy_d6_onesided_order") == 29
        and p19_ed8.get("h54_residual_k4_r2") == 1
        and p19_ed8.get("k5_vee_6p4_residual_p4_r2") == 0
        and p19_ed8.get("fin5_cut_case_a") == 1080
        and p19_ed8.get("fin5_cut_case_b") == 480
        and p19_ed8.get("fin5_iff_checked") == 4760
        and p19_ed8.get("c5_cut_witness_deg_u_after") == 1
        and p19_ed8.get("v1_simplegraph_bridges_added") == 2
        and p19_ed9.get("grid_total") == 2184
        and p19_ed9.get("grid_sg_nonneg") == 736
        and p19_ed9.get("grid_twobr_nonneg") == 736
        and p19_ed9.get("grid_sg_pos") == 718
        and p19_ed9.get("grid_twobr_pos") == 687
        and p19_ed9.get("grid_h3_pos") == 537
        and p19_ed9.get("grid_h3_r2_diff") == 2106
        and p19_ed9.get("grid_h8_r2_diff") == 2093
        and p19_ed9.get("g2conn_n45") == 248
        and p19_ed9.get("lift_tuples_n45") == 14400
        and p19_ed9.get("adj_path_lens") == 32232
        and p19_ed9.get("adj_eq_fails") == 1824
        and p19_ed9.get("nonadj_eq_fails") == 360
        and p19_ed9.get("path5_no_c5_count") == 6
        and p19_ed9.get("op3_checks") == 14
        and p19_ed9.get("paw_join_sharp_surplus") == 10
        and p19_ed9.get("f5_join_g4_lower_bound") == 7
        and p19_ed9.get("partial_theorems_remaining") == 0
        and p19_ed9.get("v1_simplegraph_bridges_added") == 3
        and p19_ed10.get("jung_closed") == 12
        and p19_ed10.get("jung_min_barriers") == [[7, 5], [8, 3], [10, 2], [14, 1]]
        and p19_ed10.get("jung_min_barrier_count") == 4
        and p19_ed10.get("tag_total") == 9837
        and p19_ed10.get("tag_fail_2s2") == 6137
        and p19_ed10.get("tag_fail_indicator") == 5899
        and p19_ed10.get("tag_fail_both_pos") == 5128
        and p19_ed10.get("tag_lucas_diff") == 238
        and p19_ed10.get("lem53_chord_no_c5") == 6
        and p19_ed10.get("lem53_sat_total") == 16
        and p19_ed10.get("lem53_sat_no_c5") == 3
        and p19_ed10.get("lem53_sat_masks") == [8, 10, 24]
        and p19_ed10.get("k_kplus1_checked") == 3
        and p19_ed10.get("c5_nonadj_orig_mask") == 18
        and p19_ed10.get("ed10_traps") == "2/2"
        and p19_km.get("G12_dbl", {}).get("c_seq") == [12, 7, 6]
        and p19_km.get("G16_tri", {}).get("c_seq") == [16, 11, 8, 6]
        and p19_w.get("twoK4", {}).get("n") == 7
        and p19_w.get("twoK4", {}).get("kappa") == 1
        and p19_w.get("kelmans_fin6", {}).get("delta_tau") == 4
    ):
        errors.append("Paper #19 cycle-domination / Kelmans / Ed.10 SEAM_P19..ED10 seam failed")
    checks += 1

    # 7g. Paper #20 (v1.15.0 -> Ed.4 Equilibrium-Local Backward-Flatness, 26 Paired Controls, & 56 Lean 4 Proofs) Triple Seams
    p20_fp = p20.get("formal_planes", {})
    p20_pc = p20.get("paired_controls", {})
    if not (
        p20.get("seam_p20") == "0x66b6f489d9ee080c"
        and p20.get("seam_p20_ed3") == "0x27daf2d4ec446bc2"
        and p20.get("seam_p20_ed4") == "0x118b7cbc294aa827"
        and p20.get("seed") == "0x5032305f464c4154"
        and p20.get("seed_ed3") == "0x5032305f45443200"
        and p20.get("seed_ed4") == "0x5032305f45443400"
        and p20.get("seed_cross") == "0x5032305f43524f53"
        and p20.get("lti_bank") == 128
        and p20.get("brunovsky_flat") == 64
        and p20.get("random_flat") == 60
        and p20.get("random_nonflat") == 4
        and p20.get("max_kbar") == 6
        and p20.get("nonlinear_witnesses") == 6
        and p20.get("e1_total") == 512
        and p20.get("e1_ceil_hits") == 385
        and p20.get("e1_inv_total") == 163
        and p20.get("e1_inv_sym_ok") == 163
        and p20.get("e2_trials") == 100000
        and p20.get("e2b_eq_trials") == 25000
        and p20.get("e2b_fam_trials") == 25000
        and p20.get("e2b_eq_div_trials") == 1000
        and p20.get("e2b_eq_max_res", 1.0) < 1e-13
        and p20.get("e2b_fam_max_res", 1.0) < 1e-13
        and p20.get("e2b_tan_max_res", 1.0) < 1e-13
        and p20.get("e2b_eq_div_max", 1.0) < 1e-13
        and math.isclose(p20.get("e3_t_star", 0.0), 0.253724958, rel_tol=0.0, abs_tol=1e-8)
        and math.isclose(p20.get("e3_r_max", 0.0), 0.437308625, rel_tol=0.0, abs_tol=1e-8)
        and math.isclose(p20.get("e3_rho_traj", 0.0), 0.112372436, rel_tol=0.0, abs_tol=1e-8)
        and p20.get("e3_surv") == [10000, 10000, 10000, 10000, 10000, 9946, 7738, 2968, 1212, 242]
        and len(p20.get("e3_surv_ci95", [])) == 10
        and p20.get("e3_cross_surv") == 10000
        and p20.get("e3_cross_steps_neg") == 16068
        and p20.get("e3_cross_exact_m1") == 8
        and p20.get("e4a_trials") == 50000
        and p20.get("e4b_trials") == 50000
        and p20.get("e5_shear_fails") == 5
        and p20.get("e5_ortho_fails") == 0
        and p20_pc.get("total_pairs") == 26
        and p20_pc.get("tp") == 26
        and p20_pc.get("tn") == 26
        and p20_pc.get("fp") == 0
        and p20_pc.get("fn") == 0
        and math.isclose(p20_pc.get("mcc", 0.0), 1.0, rel_tol=0.0, abs_tol=1e-6)
        and p20.get("violations") == 0
        and p20_fp.get("pure_lean4_zero_mathlib", {}).get("theorems") == 42
        and p20_fp.get("pure_lean4_zero_mathlib", {}).get("classical_choice_count") == 0
        and p20_fp.get("mathlib4_palomar_3kernel", {}).get("theorems") == 14
        and p20_fp.get("mathlib4_palomar_3kernel", {}).get("proved_count") == 14
        and p20_fp.get("mathlib4_palomar_3kernel", {}).get("partial_count") == 0
        and p20_fp.get("morpheus_l4_sealed_mph", {}).get("module") == "DiscreteTimeFlatnessP20"
        and p20_fp.get("morpheus_l4_sealed_mph", {}).get("theorems") == 18
        and p20_fp.get("morpheus_l4_sealed_mph", {}).get("seam_xor") == "0xb4d08650e3390b74"
        and p20_fp.get("morpheus_l4_sealed_mph", {}).get("seam_fnv") == "0x59b5817f6cadda75"
    ):
        errors.append("Paper #20 Ed.4 discrete-time flatness / E2b equilibrium / 26-pair CM / SEAM_P20..ED4 seam failed")
    checks += 1

    # 7h. Paper #21 (v1.16.0 -> Ed.2 + OP1-OP3 + Ed.3) Spectral Graph Localization, Interlacing, Tree Walks & SEAM_P21/OP/ED3
    p21_op = p21.get("open_problems", {})
    p21_op1 = p21_op.get("op1_k4_lift_census", {})
    p21_op2 = p21_op.get("op2_extremal_plateau", {})
    p21_op3 = p21_op.get("op3_l2p_r3_lifts", {})
    p21_ed3 = p21.get("edition3", {})
    p21_ed3_04 = p21_ed3.get("err_sgi_04", {})
    p21_ed3_05 = p21_ed3.get("err_sgi_05", {})
    p21_ed3_06 = p21_ed3.get("err_sgi_06", {})
    p21_ed3_07 = p21_ed3.get("err_sgi_07", {})
    p21_ed3_pc = p21_ed3.get("paired_controls", {})
    if not (
        p21.get("seam_xor_hex") == "0x15790d9c3efe1583"
        and p21.get("seam_fnv_hex") == "0x770fb8728c02d9a0"
        and p21.get("seed_hex") == "0x5032315f53504543"
        and p21.get("bank_a_matrices") == 64
        and p21.get("bank_a_strict_bk") == 48
        and p21.get("bank_a_strict_kg") == 64
        and p21.get("bank_a_violations") == 0
        and p21.get("bank_b_rank_one_mixtures") == 32
        and p21.get("bank_c_regular_graphs") == 32
        and p21.get("traps_caught") == 8
        and p21.get("tree_walks_d3_0_to_6") == [1, 0, 3, 0, 15, 0, 87]
        and p21.get("k4_walks_0_to_6") == [1, 0, 3, 6, 21, 60, 183]
        and p21.get("petersen_walks_0_to_6") == [1, 0, 3, 0, 15, 12, 99]
        and p21.get("mobius_kantor_walks_0_to_6") == [1, 0, 3, 0, 15, 0, 105]
        and p21_op.get("seam_op_xor_hex") == "0xdb33d28cce47bb7f"
        and p21_op.get("seam_op_fnv_hex") == "0xa13369a55e1b990a"
        and p21_op1.get("r2", {}).get("ramanujan_nonbip") == 6
        and p21_op1.get("r3", {}).get("ramanujan_nonbip") == 158
        and p21_op1.get("r4", {}).get("ramanujan_nonbip") == 11808
        and p21_op2.get("tr4") == [240, 270, 300]
        and p21_op.get("op3_resolvent_ward_checks") == 20
        and p21_op3.get("mid_hits") == 114
        and p21_op3.get("edge_hits") == 0
        and p21_ed3.get("seam_ed3_xor_hex") == "0xb120bc6a8d95e69a"
        and p21_ed3.get("seam_ed3_fnv_hex") == "0xdedf28f47bef012e"
        and p21_ed3_04.get("retired_disc") == 0
        and p21_ed3_04.get("symmetric_disc") == -4
        and p21_ed3_05.get("g8_tr3") == 6
        and p21_ed3_05.get("g8_zero_verts") == 5
        and p21_ed3_06.get("mred_cycles") == 0
        and p21_ed3_07.get("b7_decades") == 6
        and p21_ed3_07.get("b7_grid_6dec_fails") == 6065
        and p21_ed3_07.get("b7_grid_15dec_fails") == 2423
        and p21_ed3_pc.get("tp") == 4
        and p21_ed3_pc.get("tn") == 4
        and p21_ed3_pc.get("fp") == 0
        and p21_ed3_pc.get("fn") == 0
    ):
        errors.append("Paper #21 spectral localization / interlacing / tree-walk / OP1-OP3 / Ed3 SEAM_P21 + SEAM_P21_OP + SEAM_P21_ED3 seam failed")
    checks += 1

    # 7i. Paper #22 (v1.28.0 -> Ed. 2) Yang-Mills Correspondence, RG-6 Dimensional Scaling, 39/39 Paired Controls, 18/18 Hybrid & SEAM_P22_ED2
    p22_s1 = p22.get("s1_arithmetic", {})
    p22_s2 = p22.get("s2_spectral", {})
    p22_s3 = p22.get("s3_geometry_harmonic_benchmarks", {})
    p22_s4 = p22.get("s4_dimensional_anomaly", {})
    p22_s5 = p22.get("s5_lattice_mc", {})
    p22_pc = p22.get("paired_controls", {})
    p22_hb = p22.get("hybrid_bound_test", {})
    p22_ed2 = p22.get("edition2", {})
    p22_s7 = p22_ed2.get("s7_invariants", {})
    p22_s8 = p22_ed2.get("s8_paired_controls_combined", {})
    p22_s9 = p22_ed2.get("s9_hybrid_extended", {})
    if not (
        p22.get("seam_p22_xor_hex") == "0xcb2225386afd9e86"
        and p22.get("seam_p22_fnv_hex") == "0xf4a4ab687248f663"
        and p22.get("seam_p22_hybrid_xor_hex") == "0x0d30e6061bc9107a"
        and p22.get("seam_p22_hybrid_fnv_hex") == "0x7801cd60cf6c88e0"
        and p22.get("seam_p22_ed2_xor_hex") == "0x8d5be954390b1cfa"
        and p22.get("seam_p22_ed2_fnv_hex") == "0xcb2c8cf45e3f2fcb"
        and p22.get("seed_p22_hex") == "0x5032325f594d3232"
        and p22.get("seed_hybrid_hex") == "0x5032325f48594231"
        and p22.get("seed_ed2_hex") == "0x5032325f45443232"
        and p22_s1.get("binary_icosahedral_design_ok") == 11
        and math.isclose(p22_s1.get("binary_icosahedral_j6_exact", 0.0), 1.0, rel_tol=0.0, abs_tol=1e-12)
        and p22_s1.get("su3_weyl_triality_ok") == 121
        and math.isclose(p22_s2.get("ks_inv_beta_exact_minus_21_64", 0.0), -0.328125, rel_tol=0.0, abs_tol=1e-12)
        and p22_s2.get("ks_2x2_raw_beta_d2_at_2_30", 0.0) > 0.03
        and p22_s2.get("ks_2x2_rescaled_affine_d2_at_2_30", 0.0) < -0.001
        and len(p22_s3.get("ltw04_kstring_etas", [])) == 6
        and p22_s4.get("rg6_dims_verified") == 11
        and p22_s4.get("su3_quartic_trace_identity_ok") == 100
        and p22_s4.get("su4_quartic_counterexample_broken") is True
        and p22_s5.get("su2_4d_w11", 0.0) > p22_s5.get("su2_4d_w12", 1.0) > p22_s5.get("su2_4d_w22", 1.0) > 0.0
        and p22_s5.get("hysteresis_5d_gap", 1.0) < p22_s5.get("hysteresis_6d_gap", 0.0)
        and p22_s5.get("dmcg_3d_chi_center", 1.0) < p22_s5.get("dmcg_3d_chi_novort", 1.0) < p22_s5.get("dmcg_3d_chi_full", 0.0)
        and p22_pc.get("total_pairs") == 24
        and p22_pc.get("tp") == 24
        and p22_pc.get("tn") == 24
        and p22_pc.get("fp") == 0
        and p22_pc.get("fn") == 0
        and math.isclose(p22_pc.get("mcc", 0.0), 1.0, rel_tol=0.0, abs_tol=1e-6)
        and p22_hb.get("n_trials") == 2000
        and p22_hb.get("d_only_score") == 4
        and p22_hb.get("s_only_score") == 0
        and p22_hb.get("hybrid_score") == 8
        and p22_s7.get("mk_4d_28mode_nstars") == [8, 9, 9, 11]
        and p22_s7.get("tg_32_cell_centered", {}).get("pos") == 2112
        and p22_s7.get("tg_32_cell_centered", {}).get("neg") == 30656
        and p22_s7.get("ns_tg_8_rk4_t3", {}).get("cz_err", 1.0) < 1e-12
        and p22_s8.get("total_pairs") == 39
        and p22_s8.get("tp") == 39
        and p22_s8.get("tn") == 39
        and p22_s8.get("fp") == 0
        and p22_s8.get("fn") == 0
        and math.isclose(p22_s8.get("mcc", 0.0), 1.0, rel_tol=0.0, abs_tol=1e-6)
        and p22_s9.get("combined_d_only") == 9
        and p22_s9.get("combined_s_only") == 9
        and p22_s9.get("combined_hybrid") == 18
    ):
        errors.append("Paper #22 Yang-Mills correspondence / RG-6 / 39-pair CM / 18/18 Hybrid SEAM_P22 + SEAM_P22_HYBRID + SEAM_P22_ED2 seam failed")
    checks += 1

    # 8. Lean 4.36.0 #print axioms coverage guard across all Lean projects (core + Mathlib4 companions)
    lakefiles = find_files_pruned(ROOT, "lakefile.toml")
    ax_total = 0
    for lf in lakefiles:
        proj = lf.parent
        c = 0
        for lean_file in iter_lean_files(proj):
            code = strip_lean_comments(lean_file.read_text(encoding="utf-8"))
            c += len(re.findall(r"^\s*#print\s+axioms\b", code, flags=re.M))
        if c < 7:
            errors.append(f"Lean project {proj.relative_to(ROOT)} has only {c} #print axioms audits")
        ax_total += c
    if ax_total < 700:
        errors.append(f"Expected >= 700 total #print axioms audits across 28 Lean projects, found {ax_total}")
    checks += 1

    ok_mc, msg_mc = verify_math_pillar_coherence()
    if not ok_mc:
        errors.append(f"math_coherence: {msg_mc}")
    else:
        checks += 5
    if errors:
        return False, "; ".join(errors[:5])
    return True, f"{checks} cross-paper seams + {msg_mc} verified (Paper#01<->PC-II..PC-VIII<->Deg8Closure, Paper#14, WP030-035<->HS-I..III<->P18, {ax_total} Lean #print axioms)"


def check_workflow_bottleneck_guards(wf_name: str, wf_text: str) -> List[str]:
    """By-construction CI bottleneck guards across all GitHub Actions workflows.

    Blocks two measured regression classes:
      1. Serial `needs: [mathlib-formalization]` downstream jobs that re-restore Mathlib4
         caches instead of running Gate F8 inline inside each warm shard;
      2. Steps named `Restore ...` using read+write `actions/cache@` instead of read-only
         `actions/cache/restore@` (which triggers redundant Post Restore uploads).
    """
    errs: List[str] = []
    lines = wf_text.splitlines()

    # Guard B1: scan per-job blocks under `jobs:`
    in_jobs = False
    cur_job: str | None = None
    cur_job_lines: List[str] = []

    def _flush_job(job_id: str | None, jlines: List[str]) -> None:
        if not job_id:
            return
        body = "\n".join(jlines)
        has_mathlib_needs = bool(
            re.search(
                r"^\s+needs:\s*(?:\[[^\]]*\bmathlib-formalization\b[^\]]*\]|mathlib-formalization\b)",
                body,
                flags=re.M,
            )
            or re.search(
                r"^\s+needs:\s*\n(?:\s+-\s+[^\n]+\n)*\s+-\s+mathlib-formalization\b",
                body,
                flags=re.M,
            )
        )
        restores_mathlib = any(
            tok in body
            for tok in ("mathlib4-build-", "formalization/.lake/packages", "formalization/.lake/build")
        )
        if has_mathlib_needs and restores_mathlib:
            errs.append(
                f"{wf_name}: serial job '{job_id}' has needs:[mathlib-formalization] and re-restores Mathlib4 "
                f"(run Gate F8 inline inside each mathlib-formalization shard instead)"
            )

    for line in lines:
        if re.match(r"^jobs:\s*$", line):
            in_jobs = True
            continue
        if in_jobs and re.match(r"^[A-Za-z0-9_-]+:", line):
            _flush_job(cur_job, cur_job_lines)
            in_jobs = False
            cur_job = None
            cur_job_lines = []
            continue
        if in_jobs:
            m_job = re.match(r"^  ([A-Za-z0-9_-]+):\s*$", line)
            if m_job:
                _flush_job(cur_job, cur_job_lines)
                cur_job = m_job.group(1)
                cur_job_lines = []
            elif cur_job is not None:
                cur_job_lines.append(line)
    _flush_job(cur_job, cur_job_lines)

    # Guard B2: scan step blocks (`- name: Restore ...` must NOT use read+write `actions/cache@`)
    cur_step_name: str | None = None
    cur_step_line = 0
    for lineno, line in enumerate(lines, 1):
        m_step = re.match(r"^\s*-\s+name:\s*(.+?)\s*$", line)
        if m_step:
            cur_step_name = m_step.group(1).strip().strip('"').strip("'")
            cur_step_line = lineno
            continue
        if re.match(r"^\s*-\s+uses:\s*", line):
            cur_step_name = None
        m_uses = re.match(r"^\s*uses:\s*([^\s#]+)", line)
        if m_uses and cur_step_name and cur_step_name.lower().startswith("restore "):
            ref = m_uses.group(1)
            if ref.startswith("actions/cache@"):
                errs.append(
                    f"{wf_name}:{cur_step_line}: step '{cur_step_name}' uses read+write 'actions/cache@' "
                    f"instead of read-only 'actions/cache/restore@'"
                )
    return errs


def _self_test_ci13_bottleneck_guards() -> Tuple[bool, str]:
    """Synthetic positive/negative self-test for CI-13 workflow bottleneck guards."""
    bad_serial = """
permissions:
  contents: read
jobs:
  mathlib-formalization:
    runs-on: ubuntu-latest
    steps: []
  mathlib-live-axioms:
    needs: [mathlib-formalization]
    runs-on: ubuntu-latest
    steps:
      - name: Cache Mathlib4
        uses: actions/cache@55cc8345863c7cc4c66a329aec7e433d2d1c52a9 # v6.1.0
        with:
          path: formalization/.lake/packages
          key: mathlib4-v4.36.0
"""
    errs_b1 = check_workflow_bottleneck_guards("trap_serial.yml", bad_serial)
    if not any("needs:[mathlib-formalization]" in e for e in errs_b1):
        return False, f"CI-13 B1 trap missed serial Mathlib4 tail job: {errs_b1}"

    bad_restore = """
permissions:
  contents: read
jobs:
  demo:
    runs-on: ubuntu-latest
    steps:
      - name: Restore Paper 15 Mathlib4 .lake/build cache
        uses: actions/cache@55cc8345863c7cc4c66a329aec7e433d2d1c52a9 # v6.1.0
        with:
          path: formalization/.lake/build
          key: mathlib4-build-v4.36.0-paper15-pc8
"""
    errs_b2 = check_workflow_bottleneck_guards("trap_restore.yml", bad_restore)
    if not any("actions/cache/restore@" in e for e in errs_b2):
        return False, f"CI-13 B2 trap missed read+write Restore cache step: {errs_b2}"

    good_restore = bad_restore.replace("actions/cache@", "actions/cache/restore@")
    errs_ok = check_workflow_bottleneck_guards("clean_restore.yml", good_restore)
    if errs_ok:
        return False, f"CI-13 B2 false positive on read-only actions/cache/restore@: {errs_ok}"

    return True, "CI-13 bottleneck guards (2/2 traps + 1 clean control) OK"


def gate_ci13_workflow_release_sync() -> Tuple[bool, str]:
    """CI-13: Verify GitHub Actions SHA pinning, least-privilege permissions, Lean/Mathlib4/Rust CI coverage, bottleneck guards, release-assets.yml & zenodo-paper-dois.yml parity."""
    errors: List[str] = []
    wf_dir = ROOT / ".github" / "workflows"
    workflows = sorted(wf_dir.glob("*.yml"))
    if len(workflows) < 4:
        return False, f"Expected >= 4 workflows in .github/workflows, found {len(workflows)}"

    sha_uses_rx = re.compile(r"^\s*-?\s*uses:\s*([^\s#]+)(.*)$")
    pin_rx = re.compile(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*@[0-9a-f]{40}$")
    dep_action_rx = re.compile(r"#\s*v([1-4])(?:\.|$|\s)")
    uses_checked = 0
    for wf in workflows:
        text = wf.read_text(encoding="utf-8")
        if not re.search(r"^permissions:", text, flags=re.M):
            errors.append(f"{wf.name}: missing top-level permissions declaration")
        errors.extend(check_workflow_bottleneck_guards(wf.name, text))
        for lineno, line in enumerate(text.splitlines(), 1):
            m = sha_uses_rx.match(line)
            if m:
                uses_checked += 1
                ref, comment = m.group(1), m.group(2)
                if not pin_rx.match(ref):
                    errors.append(f"{wf.name}:{lineno}: unpinned GitHub Action '{ref}' (must pin 40-hex commit SHA)")
                if ref.startswith(("actions/checkout@", "actions/cache@", "actions/cache/restore@", "actions/upload-artifact@")) and dep_action_rx.search(comment):
                    errors.append(f"{wf.name}:{lineno}: deprecated GitHub Action major version '{ref} {comment.strip()}' (treated as CVE)")

    # 1. release-assets.yml parity against CANONICAL_PAPERS (both Bash and Python arrays!)
    rel_text = (wf_dir / "release-assets.yml").read_text(encoding="utf-8")
    for label, tex_rel, _bib_rel, tar_rel in CANONICAL_PAPERS:
        pdf_rel = tex_rel[:-4] + ".pdf"
        if rel_text.count(f'"{pdf_rel}"') < 2:
            errors.append(f"release-assets.yml missing PDF '{pdf_rel}' in Bash/Python arrays ({label})")
        if rel_text.count(f'"{tar_rel}"') < 2:
            errors.append(f"release-assets.yml missing tarball '{tar_rel}' in Bash/Python arrays ({label})")

    # 1b. Hexagon ZIP builder & checksum wiring in release-assets.yml and continuous-testing.yml (NEG-E12)
    if "python3 -W error tests/build_hexagon_bundles.py --out-dir release-assets --verify" not in rel_text:
        errors.append("release-assets.yml missing Hexagon ZIP builder invocation (with -W error)")
    if "sha256sum *.pdf *.tar.gz *.zip > SHA256SUMS.txt" not in rel_text:
        errors.append("release-assets.yml missing *.zip in SHA256SUMS.txt command")
    if rel_text.count("release-assets/*.zip") < 2:
        errors.append("release-assets.yml missing release-assets/*.zip upload in draft/create modes")

    # 1c. Per-paper Zenodo Preprint DOI workflow parity against data/zenodo/paper_dois.json (NEG-E13)
    zen_wf = wf_dir / "zenodo-paper-dois.yml"
    zen_reg = ROOT / "data" / "zenodo" / "paper_dois.json"
    if not zen_wf.is_file():
        errors.append("Missing .github/workflows/zenodo-paper-dois.yml")
    elif not zen_reg.is_file():
        errors.append("Missing data/zenodo/paper_dois.json")
    else:
        zen_text = zen_wf.read_text(encoding="utf-8")
        if "python3 -W error tests/zenodo_paper_publisher.py --self-test" not in zen_text:
            errors.append("zenodo-paper-dois.yml missing zenodo_paper_publisher.py --self-test (with -W error)")
        reg_obj = json.loads(zen_reg.read_text(encoding="utf-8"))
        reg_papers = reg_obj.get("papers", [])
        if len(reg_papers) != len(CANONICAL_PAPERS):
            errors.append(f"data/zenodo/paper_dois.json has {len(reg_papers)} papers != {len(CANONICAL_PAPERS)} CANONICAL_PAPERS")
        for entry in reg_papers:
            slug = entry.get("slug", "")
            if not re.search(rf"^\s*-\s+{re.escape(slug)}\s*$", zen_text, flags=re.M):
                errors.append(f"zenodo-paper-dois.yml missing workflow_dispatch option '{slug}'")

    # 2. Core Lean & verifiers in continuous-testing.yml + path-filtered Mathlib4 3-kernel/Gate F8 in mathlib-formalization.yml
    ct_text = (wf_dir / "continuous-testing.yml").read_text(encoding="utf-8")
    mf_wf = wf_dir / "mathlib-formalization.yml"
    if not mf_wf.is_file():
        errors.append("Missing dedicated .github/workflows/mathlib-formalization.yml")
        mf_text = ""
    else:
        mf_text = mf_wf.read_text(encoding="utf-8")

    if "python3 -W error tests/build_hexagon_bundles.py --self-test" not in ct_text:
        errors.append("continuous-testing.yml missing Hexagon ZIP --self-test (with -W error)")
    if "python3 -W error tests/zenodo_paper_publisher.py --self-test" not in ct_text:
        errors.append("continuous-testing.yml missing Zenodo per-paper publisher --self-test (with -W error)")
    if "python3 -W error tests/formalization_audit.py --self-test" not in ct_text:
        errors.append("continuous-testing.yml missing formalization_audit.py --self-test (with -W error)")
    if "python3 -W error tests/formalization_audit.py --self-test --live-lean --core-only" not in ct_text:
        errors.append("continuous-testing.yml missing core-only live formalization_audit.py --live-lean --core-only check")
    if "morpheus-formalization-audit --self-test --live-lean --core-only" not in ct_text:
        errors.append("continuous-testing.yml missing core-only live Rust morpheus-formalization-audit --live-lean --core-only check")
    if "python3 -W error tests/palomar_audit.py --self-test" not in ct_text:
        errors.append("continuous-testing.yml missing palomar_audit.py --self-test (with -W error)")
    if "mathlib-formalization:" in ct_text or "mathlib-live-axioms:" in ct_text:
        errors.append("continuous-testing.yml must not duplicate decoupled mathlib-formalization / mathlib-live-axioms jobs")
    if "python3 -W error tests/correspondence_audit.py --self-test" not in ct_text:
        errors.append("continuous-testing.yml missing correspondence_audit.py --self-test (with -W error)")
    if "tests/correspondence_cpp/correspondence_fenv.cpp" not in ct_text:
        errors.append("continuous-testing.yml missing freestanding C++20 correspondence_fenv.cpp check")
    if "javac --release 21 -Xlint:all -Werror" not in ct_text or "CorrespondenceVerify.java" not in ct_text:
        errors.append("continuous-testing.yml missing Pure Java 21 / Apache Maven CorrespondenceVerify.java check")
    if "python3 -W error tests/unsafe_audit.py --self-test" not in ct_text:
        errors.append("continuous-testing.yml missing unsafe_audit.py --self-test (with -W error)")
    if "python3 -W error tests/cache_hygiene.py --self-test" not in ct_text:
        errors.append("continuous-testing.yml missing cache_hygiene.py --self-test (with -W error)")
    if "tests/safety_cpp/safety_oracle.cpp" not in ct_text:
        errors.append("continuous-testing.yml missing freestanding C++20 safety_oracle.cpp check")
    if "lattice/Cargo.toml" not in ct_text:
        errors.append("continuous-testing.yml missing Apache-2.0 lattice/Cargo.toml check")
    if "morpheus/Cargo.toml" not in ct_text or "--check-dir morpheus/proofs" not in ct_text:
        errors.append("continuous-testing.yml missing Apache-2.0 morpheus/Cargo.toml & --check-dir morpheus/proofs check")
    if 'RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings"' not in ct_text:
        errors.append('continuous-testing.yml missing raised RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" lock')
    if "-fsanitize=address,undefined -fno-sanitize-recover=all" not in ct_text:
        errors.append("continuous-testing.yml missing C++20 ASan+UBSan (-fsanitize=address,undefined -fno-sanitize-recover=all) lock")
    if "--audit-elf" not in ct_text:
        errors.append("continuous-testing.yml missing lattice --audit-elf ELF64 PIE/NX/Full-RELRO lock")

    cc_wf = wf_dir / "cache-cleanup.yml"
    if not cc_wf.is_file():
        errors.append("Missing dedicated .github/workflows/cache-cleanup.yml")
    else:
        cc_text = cc_wf.read_text(encoding="utf-8")
        if "python3 -W error tests/cache_hygiene.py" not in cc_text:
            errors.append("cache-cleanup.yml missing python3 -W error tests/cache_hygiene.py invocation")
        if "types: [closed]" not in cc_text:
            errors.append("cache-cleanup.yml missing pull_request types: [closed] trigger")
        if "workflow_run:" not in cc_text or "schedule:" not in cc_text:
            errors.append("cache-cleanup.yml missing workflow_run or schedule cleanup trigger")
        if "--max-gib 8.0" not in cc_text or "default: \"8.0\"" not in cc_text:
            errors.append("cache-cleanup.yml missing 8.0 GiB loud budget ceiling guard")
        if "actions: write" not in cc_text:
            errors.append("cache-cleanup.yml missing scoped actions: write permission for cache deletion")

    if mf_text:
        if "python3 -W error tests/palomar_audit.py" not in mf_text or "--plan-ci-matrix" not in mf_text:
            errors.append("mathlib-formalization.yml missing palomar_audit.py --plan-ci-matrix planner step")
        if 'python3 -W error tests/palomar_audit.py --self-test --run-comparator --package "${{ matrix.pkg }}"' not in mf_text:
            errors.append("mathlib-formalization.yml missing per-shard palomar_audit.py --run-comparator check")
        if 'python3 -W error tests/formalization_audit.py --self-test --live-lean --package "${{ matrix.pkg }}"' not in mf_text:
            errors.append("mathlib-formalization.yml missing inline Python Gate F8 (--live-lean --package)")
        if 'cargo run --release --manifest-path tests/formalization_rust/Cargo.toml -- --self-test --live-lean --package "${{ matrix.pkg }}"' not in mf_text:
            errors.append("mathlib-formalization.yml missing inline Pure Rust Gate F8 (--live-lean --package)")
        if 'RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings"' not in mf_text:
            errors.append("mathlib-formalization.yml missing raised RUSTFLAGS lock")
        if "schedule:" not in mf_text:
            errors.append("mathlib-formalization.yml missing weekly schedule full-sweep trigger")
        for shared_glob in (
            '"data/formalization/statement_ledger.json"',
            '"tests/palomar_audit.py"',
            '"tests/formalization_audit.py"',
            '"tests/formalization_rust/**"',
            '".github/workflows/mathlib-formalization.yml"',
        ):
            if mf_text.count(shared_glob) < 2:
                errors.append(f"mathlib-formalization.yml missing {shared_glob} in both push.paths and pull_request.paths")

    sys.path.insert(0, str(ROOT / "tests"))
    try:
        import palomar_audit as _palomar_audit  # type: ignore[import-not-found]
        ci_pkg_map = {pkg: slug for slug, pkg in _palomar_audit.MATHLIB_CI_PACKAGES}
    finally:
        if sys.path and sys.path[0] == str(ROOT / "tests"):
            sys.path.pop(0)

    lakefiles = find_files_pruned(ROOT, "lakefile.toml")
    for lf in lakefiles:
        proj_rel = lf.parent.relative_to(ROOT).as_posix()
        if proj_rel == "formalization" or (lf.parent / "comparator.json").is_file():
            if proj_rel not in ci_pkg_map:
                errors.append(f"tests/palomar_audit.py MATHLIB_CI_PACKAGES missing '{proj_rel}'")
            if mf_text:
                if mf_text.count(f'"{proj_rel}/**"') < 2:
                    errors.append(
                        f"mathlib-formalization.yml missing '{proj_rel}/**' in both push.paths and pull_request.paths"
                    )
                slug = ci_pkg_map.get(proj_rel, "")
                if slug and not re.search(rf"^\s*-\s+{re.escape(slug)}\s*$", mf_text, flags=re.M):
                    errors.append(f"mathlib-formalization.yml missing workflow_dispatch option '{slug}'")
        elif f'"{proj_rel}:' not in ct_text:
            errors.append(f"continuous-testing.yml missing Lean project '{proj_rel}'")

    # 3. Every Rust Cargo.toml crate is matched by the manifest glob in continuous-testing.yml
    cargos = [p.relative_to(ROOT).as_posix() for p in find_files_pruned(ROOT, "Cargo.toml")]
    m_glob = re.search(r"for manifest in ([^;]+);", ct_text)
    if not m_glob:
        errors.append("continuous-testing.yml missing Rust manifest glob loop")
    else:
        globs = m_glob.group(1).split()
        matched: Set[str] = set()
        for g in globs:
            for p in ROOT.glob(g):
                if p.is_file():
                    matched.add(p.relative_to(ROOT).as_posix())
        for c in cargos:
            if c not in matched:
                errors.append(f"continuous-testing.yml Rust glob misses crate '{c}'")

    if errors:
        return False, "; ".join(errors[:5])
    return (
        True,
        f"{len(workflows)} workflows ({uses_checked} SHA-pinned actions, 0 bottleneck regressions), "
        f"{len(CANONICAL_PAPERS)}/{len(CANONICAL_PAPERS)} release-asset & Zenodo DOI triplets (PDF+arXiv+Hexagon), "
        f"{len(lakefiles)} Lean projects & {len(cargos)} Rust crates synchronized",
    )


def gate_ci15_correspondence_principle() -> Tuple[bool, str]:
    """CI-15: End-to-end Core Thesis correspondence engine (K1-K8, CP1-CP6, Lean 4 symbols, & bit-exact seam)."""
    sys.path.insert(0, str(ROOT / "tests"))
    try:
        import correspondence_audit  # type: ignore[import-not-found]
    finally:
        if sys.path and sys.path[0] == str(ROOT / "tests"):
            sys.path.pop(0)
    return correspondence_audit.run_self_test(check_md_file=True)


LANE_NAME = "math_seams"
LANE_GATES: List[Tuple[str, str, Callable[[], Tuple[bool, str]]]] = [
    ("CI-8", "Governance ledgers consistency", gate_ci8_governance_ledgers),
    ("CI-11", "Cross-paper mathematical seam & pillar coherence", gate_ci11_cross_paper_seam_parity),
    ("CI-13", "Workflow & release-asset synchronization", gate_ci13_workflow_release_sync),
    ("CI-15", "End-to-end Correspondence Principle & error bounds", gate_ci15_correspondence_principle),
]
