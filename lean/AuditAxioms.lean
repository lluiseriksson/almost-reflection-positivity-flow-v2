import ReflectionPositivityAlgebra
import TimeCrossingBreakdown
import DiscreteHeatKernelLocalization
import SpectralGapAndGhostObstructions
import VersionOneDefectAudit

/-!
# Module 6: Complete Axiom Audit of All 85 Audited Theorems in `AlmostRPFlow`

Every single headline theorem across all five modules is audited via `#print axioms`:
- Module 1 (`ReflectionPositivityAlgebra`): 29 theorems
- Module 2 (`TimeCrossingBreakdown`): 16 theorems
- Module 3 (`DiscreteHeatKernelLocalization`): 18 theorems
- Module 4 (`SpectralGapAndGhostObstructions`): 10 theorems
- Module 5 (`VersionOneDefectAudit`): 12 theorems
Total: 85 audited declarations.
All declarations depend exclusively on Lean's standard logical kernel axioms
`[propext, Classical.choice, Quot.sound]`, with ZERO `sorryAx`,
ZERO `Lean.ofReduceBool`, and ZERO `Lean.trustCompiler`.
-/

-- Module 1: ReflectionPositivityAlgebra (29 theorems)
#print axioms AlmostRPFlow.cauchy_schwarz_N
#print axioms AlmostRPFlow.schur_test_l2
#print axioms AlmostRPFlow.schur_bilinear_sq_bound
#print axioms AlmostRPFlow.linkReflect_invol
#print axioms AlmostRPFlow.siteReflect_invol
#print axioms AlmostRPFlow.siteReflect_fixed_iff
#print axioms AlmostRPFlow.linkReflect_no_fixed
#print axioms AlmostRPFlow.linkReflect_swaps_halfspace
#print axioms AlmostRPFlow.thetaAct_invol
#print axioms AlmostRPFlow.sumN_thetaAct
#print axioms AlmostRPFlow.sqNormN_thetaAct
#print axioms AlmostRPFlow.osForm_symm
#print axioms AlmostRPFlow.osForm_thetaAct_self
#print axioms AlmostRPFlow.osForm_halfspace_block_eq
#print axioms AlmostRPFlow.osForm_rp_iff_cross_block_psd
#print axioms AlmostRPFlow.osForm_factorized_transfer_rp
#print axioms AlmostRPFlow.expKernel_osForm_eq
#print axioms AlmostRPFlow.expKernel_strict_rp
#print axioms AlmostRPFlow.ultralocalKernel_strict_rp
#print axioms AlmostRPFlow.os_cauchy_schwarz
#print axioms AlmostRPFlow.os_null_space_ideal
#print axioms AlmostRPFlow.expKernel_timeShift_contraction
#print axioms AlmostRPFlow.osForm_halfspace_splitting
#print axioms AlmostRPFlow.osForm_halfspace_lower_bound
#print axioms AlmostRPFlow.spatialSmear_commutes_theta
#print axioms AlmostRPFlow.spatialSmear_preserves_halfspace
#print axioms AlmostRPFlow.spatialSmear_preserves_strict_rp
#print axioms AlmostRPFlow.spatialSmearIter_preserves_strict_rp
#print axioms AlmostRPFlow.cylinder_tensor_kernel_rp

-- Module 2: TimeCrossingBreakdown (16 theorems)
#print axioms AlmostRPFlow.heatMatNeumann_symm
#print axioms AlmostRPFlow.heatMatNeumann_theta_inv
#print axioms AlmostRPFlow.heatStepNeumann_commutes_theta
#print axioms AlmostRPFlow.heatMatNeumann_row_sum
#print axioms AlmostRPFlow.heatMatNeumann_col_sum
#print axioms AlmostRPFlow.heatStepNeumann_l2_contraction
#print axioms AlmostRPFlow.heatIterNeumann_l2_contraction
#print axioms AlmostRPFlow.heatStepNeumann_preserves_sum
#print axioms AlmostRPFlow.expKernel_single_spillover_identity
#print axioms AlmostRPFlow.single_spillover_negative_criterion
#print axioms AlmostRPFlow.universal_time_crossing_rp_breakdown_expKernel
#print axioms AlmostRPFlow.witness_expKernel_M2_concrete
#print axioms AlmostRPFlow.universal_time_crossing_rp_breakdown_ultralocal
#print axioms AlmostRPFlow.witness_ultralocal_M2_integer
#print axioms AlmostRPFlow.witness_periodic_wrap_single_step_breakdown
#print axioms AlmostRPFlow.witness_multistep_R2_transition

-- Module 3: DiscreteHeatKernelLocalization (18 theorems)
#print axioms AlmostRPFlow.heatStepNeumann_buffer_shift
#print axioms AlmostRPFlow.heatIterNeumann_finite_speed_strict_rp
#print axioms AlmostRPFlow.heatStepPeriodic_two_sided_shift
#print axioms AlmostRPFlow.heatIterPeriodic_two_sided_strict_rp
#print axioms AlmostRPFlow.heatPowMatNeumann_vec
#print axioms AlmostRPFlow.heatPowMatNeumann_symm
#print axioms AlmostRPFlow.almost_rp_from_leakage_norm
#print axioms AlmostRPFlow.mgfFactor_ge_one
#print axioms AlmostRPFlow.heatStepNeumann_coshTilt_le
#print axioms AlmostRPFlow.heatIterNeumann_coshTilt_le
#print axioms AlmostRPFlow.heatPowMatNeumann_cross_plane_chernoff
#print axioms AlmostRPFlow.heatPowMatNeumann_row_cross_plane_chernoff
#print axioms AlmostRPFlow.heatIterNeumann_leakage_l2_chernoff
#print axioms AlmostRPFlow.quantitative_almost_rp_chernoff
#print axioms AlmostRPFlow.quantitative_almost_rp_ballistic_lam2
#print axioms AlmostRPFlow.bernoulli_ge
#print axioms AlmostRPFlow.powK_one_add_le_two
#print axioms AlmostRPFlow.quantitative_almost_rp_gaussian_dyadic

-- Module 4: SpectralGapAndGhostObstructions (10 theorems)
#print axioms AlmostRPFlow.almost_rp_coercivity_survival
#print axioms AlmostRPFlow.almost_rp_strict_pos_of_gap
#print axioms AlmostRPFlow.almost_rp_rayleigh_upper_distortion
#print axioms AlmostRPFlow.almost_rp_rayleigh_lower_distortion
#print axioms AlmostRPFlow.spectral_gap_survival_threshold
#print axioms AlmostRPFlow.gaussian_almost_rp_floor_bridge
#print axioms AlmostRPFlow.ghost_mode_parametric_obstruction
#print axioms AlmostRPFlow.gap_closing_tachyonic_obstruction
#print axioms AlmostRPFlow.os_cauchy_schwarz_failure_under_ghost
#print axioms AlmostRPFlow.concrete_three_regime_rational_witness

-- Module 5: VersionOneDefectAudit (12 theorems)
#print axioms AlmostRPFlow.defectB_gauge_mode_refutes_heat_domination
#print axioms AlmostRPFlow.defectC_correlated_twospin_refutes_lemmaA1
#print axioms AlmostRPFlow.defectC_repaired_product_twospin_variance_bound
#print axioms AlmostRPFlow.defectD_commuting_invariance_forces_isometry
#print axioms AlmostRPFlow.defectD_pythagorean_rotation_counterexample
#print axioms AlmostRPFlow.defectD_repaired_reflection_intertwining_symmetry
#print axioms AlmostRPFlow.defectE_periodic_torus_wrap_refutes_lemma33
#print axioms AlmostRPFlow.defectE_repaired_two_sided_periodic_distance
#print axioms AlmostRPFlow.defectF_endpoint_jacobian_refutes_lemma35
#print axioms AlmostRPFlow.defectF_repaired_path_lipschitz_bound
#print axioms AlmostRPFlow.defectG_finite_graph_stationary_floor
#print axioms AlmostRPFlow.defectG_heatPowMatNeumann_stationary_floor
