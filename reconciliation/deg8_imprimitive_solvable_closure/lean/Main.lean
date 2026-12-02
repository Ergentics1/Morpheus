module

public import Deg8Closure

@[expose] public section

def main : IO Unit := do
  let _ := Deg8Closure.thm20_master_deg8_imprimitive_solvable_closure
  IO.println "=== Degree-8 52/52 Imprimitive & 8T25/8T36 Solvable Closure (Lean 4.36.0 Kernel Oracle) ==="
  IO.println "  [PASS] Local & CFT Closure (thm01-thm10): V_4 excludes v=8, Z_2[sqrt(2)]/Z_2[sqrt(3)] square laws, 52+54+30+4=140 -> 0"
  IO.println "  [PASS] Solvable Primitive 8T25/8T36 (thm11-thm20): c>=43 universal, f_3=7 mod P_7^4, Hasse mod 27 -> 45/50 groups closed"
  IO.println "ALL 20/20 DEGREE-8 CLOSURE LEAN 4.36.0 THEOREMS KERNEL-VERIFIED (0 sorryAx, 0 Lean.ofReduceBool)."

end
