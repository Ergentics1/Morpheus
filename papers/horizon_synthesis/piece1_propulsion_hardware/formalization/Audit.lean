module

public import MorpheusHS1

/-!
# Morpheus Horizon Synthesis Piece I (`HS-I`) — Kernel Axiom Audit (`Audit.lean`)

Runs `#print axioms` on every exported theorem across all eight `MorpheusHS1` Mathlib4
modules (`TidalCancellation`, `HopfHolonomy`, `KineticWallG1`, `SafePerigeeK9AndSO3`,
`MechanicalHubG4`, `OrbitalWorkBridge`, `TrajectoryErrorBound`, `PerturbedOrbitGain`) so
`lake build` and CI confirm zero `sorryAx`, zero `Lean.ofReduceBool`, and zero custom axioms.

License: MIT.
-/

-- Pillar 1: Exact 3D Cancellation-Free Tidal Acceleration (Eq. 2.1, NEG-W31), 3D MacCullagh Eq. (2.2, NEG-W32) & NEG-W4
#print axioms MorpheusHS1.TidalCancellation.alpha_cube_sub_one_cancellation
#print axioms MorpheusHS1.TidalCancellation.normSq3_add_factor
#print axioms MorpheusHS1.TidalCancellation.tidal_acceleration_exact_cancellation_free
#print axioms MorpheusHS1.TidalCancellation.radial_dumbbell_cancellation_free_and_correspondence
#print axioms MorpheusHS1.TidalCancellation.planar_quadrupole_inertia_duality
#print axioms MorpheusHS1.TidalCancellation.maccullagh_quadrupole_second_order_expansion

-- Pillar 2: Equilateral-Pole Hopf Fibration, Horizontal Lift, -90 deg Holonomy & Collision-Free Bound
#print axioms MorpheusHS1.HopfHolonomy.chiral_hopf_unitary_and_sphere
#print axioms MorpheusHS1.HopfHolonomy.hopf_poles_equilateral_and_equator_collinear
#print axioms MorpheusHS1.HopfHolonomy.angular_momentum_chiral_invariant
#print axioms MorpheusHS1.HopfHolonomy.hopf_horizontal_lift_and_holonomy
#print axioms MorpheusHS1.HopfHolonomy.g4nChart_pairwise_sq_separations
#print axioms MorpheusHS1.HopfHolonomy.hopf_equilateral_pole_collision_free_minsep
#print axioms MorpheusHS1.HopfHolonomy.wp030_chart_binary_collision_and_sign_reversal

-- Pillar 3: Theorem G1 Meridian & Dynamical Zero-Spin Rotational Wall, Correspondence K4, q -> 1- Blowup & Boom-Span Cap
#print axioms MorpheusHS1.KineticWallG1.theorem_g1_meridian_kinetic_energy_ode
#print axioms MorpheusHS1.KineticWallG1.theorem_g1_peak_ratio_correspondence_and_divergence
#print axioms MorpheusHS1.KineticWallG1.theorem_g1_arm_radius_envelope_and_span_cap
#print axioms MorpheusHS1.KineticWallG1.theorem_g1_zero_spin_rotational_wall

-- Pillar 4: Safe-Perigee K9/K8 Unique Extrema, 3D SO(3) Rodrigues & Dynamical Noether/Grönwall Plane-Lock
#print axioms MorpheusHS1.SafePerigeeK9AndSO3.k9_objective_deriv_and_strict_anti_quartic
#print axioms MorpheusHS1.SafePerigeeK9AndSO3.k9_unique_global_maximizer_and_bracket
#print axioms MorpheusHS1.SafePerigeeK9AndSO3.k8_retention_scale_unique_root_and_f35_bounds
#print axioms MorpheusHS1.SafePerigeeK9AndSO3.so3_rodrigues_axis_and_noether_plane_lock
#print axioms MorpheusHS1.SafePerigeeK9AndSO3.dynamical_noether_and_plane_lock

-- Pillar 5: Theorem G4 Universal Dimensional Cancellation, Exact Algebraic Floor & All-Orbit Cubic Min
#print axioms MorpheusHS1.MechanicalHubG4.theorem_g4_universal_dimensional_cancellation
#print axioms MorpheusHS1.MechanicalHubG4.theorem_g4_exact_floor_and_mechanical_bypass
#print axioms MorpheusHS1.MechanicalHubG4.theorem_g4_universal_all_orbit_minimum

-- Pillar 6: End-to-End Dynamical Orbital-Work Bridge & Power-Model Derivation (NEG-E21)
#print axioms MorpheusHS1.OrbitalWorkBridge.orbital_work_energy_and_angmom_rates
#print axioms MorpheusHS1.OrbitalWorkBridge.maccullagh_planar_components_and_stroke_orbital_change
#print axioms MorpheusHS1.OrbitalWorkBridge.dynamical_power_ratio_from_work_integrals

-- Pillar 7: Perturbed 3-Body Trajectory Error Bound & Guaranteed Actual-Orbit Gain (Theorem 4.2, NEG-E22)
#print axioms MorpheusHS1.TrajectoryErrorBound.exact_tidal_and_octupole_remainder_bounds
#print axioms MorpheusHS1.PerturbedOrbitGain.actual_perturbed_orbit_trajectory_and_gain_bound
