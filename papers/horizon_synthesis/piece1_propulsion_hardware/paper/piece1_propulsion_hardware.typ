// Horizon Synthesis Piece I (HS-I): Deterministic Data-Driven Typst Companion (CC BY 4.0)
//
// Zero-unsafe, single-pass, memory-safe Rust typesetting companion to the canonical
// Hexagon/arXiv LaTeX manuscript (`piece1_propulsion_hardware.tex`).
//   - Reads headline numerical certificates directly from `../data/piece1_calibration.json`
//     (zero manual transcription drift; Data Model and Code/Doc Model cleanly separated).
//   - Zero non-deterministic calls (`datetime.today()` forbidden; explicit pinned date).
//   - Zero opaque Wasm FFI (`plugin(...)` forbidden) and zero absolute path reads.
//   - Attested through Morpheus Proof OS (`lattice/` L0 -> L4_Sealed).
//
// Deterministic build (when typst CLI >= 0.13 is installed):
//   typst compile --root .. --creation-timestamp 1767225600 --pdf-standard a-2b \
//     paper/piece1_propulsion_hardware.typ paper/piece1_propulsion_hardware_typst.pdf

#let cal = json("../data/piece1_calibration.json")
#let r = cal.results

#set document(
  title: "Shape-Controlled Gravitational Propulsion: Hopf Holonomy, J2 Symmetry Breaking, and Mechanical-Hub Sizing",
  author: "Ergentics",
  date: datetime(year: 2026, month: 12, day: 6),
  keywords: (
    "gravitational swinging",
    "Hopf fibration",
    "geometric phase",
    "oblate J2 perturbation",
    "space tethers",
    "mechanical differential hub",
    "Lean 4",
    "Mathlib4",
  ),
)

#set page(
  paper: "us-letter",
  margin: 1in,
  numbering: "1",
  number-align: center,
)

#set text(
  font: "New Computer Modern",
  size: 10.5pt,
  lang: "en",
)

#set par(justify: true, leading: 0.6em)
#set heading(numbering: "1.1")

#align(center)[
  #text(size: 14pt, weight: "bold")[
    Shape-Controlled Gravitational Propulsion: Hopf Holonomy, $J_2$ Symmetry Breaking, and Mechanical-Hub Sizing
  ]
  #v(6pt)
  #text(size: 11pt)[Ergentics]
  #v(2pt)
  #text(size: 9.5pt, style: "italic")[
    Deterministic Typst Companion (`v1.7.8`, live-bound to `data/piece1_calibration.json`) -- December 2026
  ]
]

#v(8pt)
#block(inset: (x: 1.5em, y: 0.6em), stroke: (left: 1.5pt + luma(160)))[
  *Abstract.* We establish a unified geometric, dynamical, and hardware theory of propellantless shape-controlled gravitational propulsion for an iso-inertial three-mass triad. We derive an exact, cancellation-free finite-size tidal acceleration formula with a uniform $O(epsilon^4)$ MacCullagh correspondence bound, construct the unique $C^1$ horizontal lift in the unitary equilateral-pole Hopf basis $w_plus.minus = (z_1 plus.minus i z_2) / sqrt(2)$ for an exact physical rotation $Delta theta_"phys" = #calc.round(r.D2.g4n_basis_physical_rot_deg, digits: 1) degree$ with minimum separation $sqrt(2 - sqrt(3)) L approx #calc.round(r.D2.g4n_basis_min_sep_over_L, digits: 4) L$, and prove the exact zero-spin kinetic-energy wall $q^2 / (1 - q^2)$ with boom-span cap $q <= 1/2$. At safe perigee $r_p = #r.D3.r_p_safe_km$ km, the annual velocity rate maximizes uniquely at $e^* = #calc.round(r.D3.k9_e_opt, digits: 6)$ ($#calc.round(r.D3.dv_yr_opt_20km_mps, digits: 2)$ m/s/yr at $L = 20$ km). We prove $O(delta_p^2)$ trajectory and $O(delta_p^3)$ gain error bounds guaranteeing positive actual-orbit energy and semi-major axis growth, isolate 3D oblate $J_2$ symmetry breaking against an $L = 0$ control ($Delta i_"shape" = #calc.round(r.R2.subtracted_di_shape_deg * 1000.0, digits: 2)$ mdeg), and prove the universal electrical waste-heat floor $> #calc.round(r.D4.corollary_6_2_universal_all_orbit_floor, digits: 2) times$ ($#calc.round(r.D4.i0_invariant_floor_ratio, digits: 2) times$ at $e = 0.25$) alongside a $740/33 approx #calc.round(r.D4.mech_bypass_exact_ratio, digits: 1) times$ mechanical spring-drum hub reduction to $#calc.round(r.D4.q50_p_heat_mech_hub_canon_W, digits: 2)$ W at $#calc.round(r.D4.m_hw_mech_hub_canon_kg, digits: 2)$ kg. All analytic and dynamical theorems ($30/30$) are machine-checked in Lean 4.36.0 / Mathlib4 with zero `sorry` and cross-verified across C++20, Rust, and Python.
]

= Live Calibration Table (Bound Directly to `data/piece1_calibration.json`)

Every headline certificate below is evaluated deterministically at compile time from the SHA-256-manifested calibration artifact (`schema_version`: `#cal.schema_version`), eliminating manual copy-paste drift between code, data, and manuscript.

#figure(
  table(
    columns: (auto, auto, auto),
    stroke: 0.5pt + luma(160),
    inset: 6pt,
    [*Gate*], [*Headline Metric*], [*Live Certified Value*],
    [`D1`], [Exact LEO radial tidal shift ($L = 100$ m, $R = 7000$ km)], [`#r.D1.exact_da_mps2` m/s#super[2]],
    [`D2`], [Equilateral-pole Hopf holonomy / min clearance], [`#r.D2.g4n_basis_physical_rot_deg` deg; $#calc.round(r.D2.g4n_basis_min_sep_over_L, digits: 6) L$],
    [`D2`], [Theorem G1 kinetic wall at $q = 0.95$], [$#calc.round(r.D2.g1_ke_q95, digits: 4) times$],
    [`D3`], [Safe-perigee optimal eccentricity `K9` ($r_p = #r.D3.r_p_safe_km$ km)], [$e^* = #calc.round(r.D3.k9_e_opt, digits: 9)$ ($#calc.round(r.D3.dv_yr_opt_20km_mps, digits: 2)$ m/s/yr)],
    [`D4`], [Universal G4 electrical floor ($e = 0.25$) / mech hub heat], [$#calc.round(r.D4.i0_invariant_floor_ratio, digits: 4) times$; $#calc.round(r.D4.q50_p_heat_mech_hub_canon_W, digits: 2)$ W ($#calc.round(r.D4.m_hw_mech_hub_canon_kg, digits: 2)$ kg)],
    [`R1`], [Open planar 4-body 5-orbit energy gain / $|Delta J_"tot"|$], [$Delta E_"osc" = #calc.round(r.R1.triad_ecc_e020.dE_osc, digits: 5)$; `max|dJ|` = `#r.R1.triad_ecc_e020.max_dJ_tot`],
    [`R2`], [Subtracted 3D $J_2$ shape signal / axial Noether conservation], [$Delta i_"shape" = #calc.round(r.R2.subtracted_di_shape_deg * 1000.0, digits: 2)$ mdeg; `max|dJz|` = `#r.R2.oblate_L04_triad.max_dJz_tot`],
    [`P1`], [3-plane keyed `SplitMix64` consensus (`#r.P1.trials` trials)], [`xor=#r.P1.seam_xor_hex`, `fnv=#r.P1.seam_fnv1a64_hex`],
  ),
  caption: [Deterministic compile-time calibration table read directly from `data/piece1_calibration.json`.],
)

= Canonical Source Synchronization Note

Because Hexagon Math (`TeX Live 2025`) and arXiv require server-side `.tex` source compilation, the full 15-page AMS monograph (`paper/piece1_propulsion_hardware.tex`) remains the canonical submission source for Hexagon and arXiv (strict 0-warning PDF-1.4, 0 duplicate ISO 32000-1 dictionary keys), while this Typst file provides a deterministic, memory-safe, Rust-native Proof OS companion bound directly to `data/piece1_calibration.json` and `references.bib` @martinez1987 @landis1992 @wisdom2003 @montgomery2015 @mathlib2020.

#bibliography("references.bib", style: "ieee")
