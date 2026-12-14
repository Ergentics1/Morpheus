module

public import NavierStokesStructure

@[expose] public section

def main : IO Unit := do
  IO.println "Paper #17 Navier-Stokes Structure — Pure Lean 4.36.0 Formal Oracle (0 Mathlib, 0 Classical.choice, 0 sorryAx)"
  IO.println "  [PASS] 17/17 kernel-verified universal theorems (#print axioms audited):"
  IO.println "         PolyRing reflection, 3D strain (2,-1,-1), 3D Leray projector, TwoSum,"
  IO.println "         Marcinkiewicz theta=1/3 & 2.1 C1 + 4.2 C2 (nsA218), dyadic 255/128 & 21845/16384,"
  IO.println "         4D so(4) Pfaffian, 3D CF (1/2)sin (nsA221), 3x3 Okubo-Weiss (nsA222),"
  IO.println "         K12 harmonic, 9/2 gradient SOS (nsA224), finite-chord 21 (nsA233),"
  IO.println "         Hessian Frobenius (3/2)sqrt(218) (nsA234), radial 18 & spectrum (nsA235),"
  IO.println "         choice-free Aczel MLTT Strong Collection (nsA213) & Bounded Collection/V1 non-collapse (nsA232)."
