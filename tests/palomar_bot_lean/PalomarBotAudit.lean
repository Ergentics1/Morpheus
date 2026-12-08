module

import PalomarBot

/-!
# Axiom Audit for Morpheus Palomar & TauCeti Bot (Pure Lean 4.36.0)

Verifies all 14 theorems in `MorpheusPalomarBot` depend on zero `sorryAx`
and zero `Lean.ofReduceBool`.
-/

#print axioms MorpheusPalomarBot.auditPackage_pass_iff_empty_errors
#print axioms MorpheusPalomarBot.auditPackage_nonempty_errors_fails
#print axioms MorpheusPalomarBot.trap_L01_missing_module_rejected
#print axioms MorpheusPalomarBot.trap_L02_pr91_import_mismatch_rejected
#print axioms MorpheusPalomarBot.trap_L03_forbidden_kernel_token_rejected
#print axioms MorpheusPalomarBot.trap_L04_tauceti_io_meta_rejected
#print axioms MorpheusPalomarBot.trap_L05_tauceti_line_cap_rejected
#print axioms MorpheusPalomarBot.trap_L06_unhardened_lakefile_rejected
#print axioms MorpheusPalomarBot.trap_L07_unpinned_manifest_rev_rejected
#print axioms MorpheusPalomarBot.trap_L08_disallowed_model_rejected
#print axioms MorpheusPalomarBot.trap_L09_bidi_unicode_rejected
#print axioms MorpheusPalomarBot.trap_L10_forbidden_axiom_rejected
#print axioms MorpheusPalomarBot.trap_L11_missing_audit_axiom_rejected
#print axioms MorpheusPalomarBot.trap_L12_clean_package_accepted
#print axioms MorpheusPalomarBot.trap_L13_finite_literal_only_rejected
#print axioms MorpheusPalomarBot.trap_L13_universal_mathlib_accepted
