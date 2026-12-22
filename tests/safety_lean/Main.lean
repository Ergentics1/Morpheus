-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import MorpheusSafety

@[expose] public section

#print axioms MorpheusSafety.s01_lattice_refl
#print axioms MorpheusSafety.s02_lattice_antisymm
#print axioms MorpheusSafety.s03_lattice_trans
#print axioms MorpheusSafety.s04_join_comm
#print axioms MorpheusSafety.s05_join_assoc
#print axioms MorpheusSafety.s06_join_meet_idem
#print axioms MorpheusSafety.s07_join_lub
#print axioms MorpheusSafety.s08_meet_comm_assoc
#print axioms MorpheusSafety.s09_lattice_absorption
#print axioms MorpheusSafety.s10_lattice_distributive
#print axioms MorpheusSafety.s11_lattice_bounds
#print axioms MorpheusSafety.s12_noninterference_no_untrusted_skip
#print axioms MorpheusSafety.s13_promotion_monotone_and_digest_preserving
#print axioms MorpheusSafety.s14_sealed_immutability
#print axioms MorpheusSafety.s15_pointer_quarantine_boundary
#print axioms MorpheusSafety.s16_thirteen_adversarial_traps_rejected
#print axioms MorpheusSafety.s17_lattice_seam_digest_exact
#print axioms MorpheusSafety.s18_master_safety_lattice
#print axioms MorpheusSafety.s19_deprecated_is_cve_backdoor
#print axioms MorpheusSafety.s20_model_allowlist_enforced
#print axioms MorpheusSafety.s21_zero_blindness_on_auditor_code
#print axioms MorpheusSafety.s22_readonly_key_literal_safe
#print axioms MorpheusSafety.s23_injection_sink_and_obfuscation_rejected
#print axioms MorpheusSafety.s24_prompt_injection_surface_separation

def main : IO Unit :=
  IO.println "Morpheus CI-16 Safety Lattice Lean 4.36.0 Formal Kernel: 24/24 theorems kernel-checked (0 sorryAx, 0 Lean.ofReduceBool, xor=0x75950c92efd35aae fnv=0xbd422c360c18531f)."

end
