/-
Copyright (c) 2026 UMT-2 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-2 Contributors
-/
module

public import UMT2.Basic
public import UMT2.Ch01_ModelAndLP
public import UMT2.Ch02_DependencyDAGv2
public import UMT2.Ch03_HypergraphAndNonAdditivity
public import UMT2.Ch04_ArithmeticHierarchyAndS
public import UMT2.Ch05_BinaryLiftAndTwoPrices
public import UMT2.Ch06_MetricAndBandwidth
public import UMT2.Ch07_CutpointSeparationBelowL

/-!
# UMT-2 Formalization Root Module

Imports `UMT2.Basic` and all seven chapter modules (`Ch01`..`Ch07`),
auditing flagship theorems across every module via `#print axioms`.
-/

-- UMT2.Basic
#print axioms UMT2.rowNormalize_bounds_and_zero
#print axioms UMT2.g_le_gHat
#print axioms UMT2.gHat_le_one
#print axioms UMT2.klDiv_nonneg
#print axioms UMT2.binEntropy_bounds
#print axioms UMT2.fracCover_ge_one
#print axioms UMT2.exists_exact_J_cover
#print axioms UMT2.K_J_le_K_C
#print axioms UMT2.K_C_le_K_L
#print axioms UMT2.V_b_pos
#print axioms UMT2.V_b_le_one
#print axioms UMT2.testValue_bounds
#print axioms UMT2.diagonal_halting_undecidable

-- UMT2.Ch01_ModelAndLP
#print axioms UMT2.rowNormalize_scale_invariant
#print axioms UMT2.K_submultiplicative
#print axioms UMT2.rate_ordering_and_fekete
#print axioms UMT2.fekete_rate_tendsto
#print axioms UMT2.R_J_convex_and_nonincreasing
#print axioms UMT2.weighted_J_minimax
#print axioms UMT2.upperVector_duality
#print axioms UMT2.zero_rate_iff_one_letter_LP
#print axioms UMT2.budget_zero_fractional_cover
#print axioms UMT2.method_of_types_achievability
#print axioms UMT2.operational_bridge_R_C_eq_R_L_eq_R_1
#print axioms UMT2.concave_g_implies_additivity

-- UMT2.Ch02_DependencyDAGv2
#print axioms UMT2.Ch02.acyclic_of_rank_lt
#print axioms UMT2.Ch02.umt2_rank_lt
#print axioms UMT2.Ch02.isJFamily_implies_isSFree_and_isQEFree
#print axioms UMT2.Ch02.umt2_dag_acyclic
#print axioms UMT2.Ch02.s_excluded_from_J
#print axioms UMT2.Ch02.qe_excluded_from_J
#print axioms UMT2.Ch02.s_isolation_theorems
#print axioms UMT2.Ch02.chen_dgk_zuck_qe_isolation
#print axioms UMT2.Ch02.key_dag_paths

-- UMT2.Ch03_HypergraphAndNonAdditivity
#print axioms UMT2.fractional_cover_minimax_duality
#print axioms UMT2.causal_exponential_converse
#print axioms UMT2.R_J_le_R_b_div
#print axioms UMT2.conflict_graph_tensor_ineq
#print axioms UMT2.theorem_G_full
#print axioms UMT2.theorem_G_exact_formula
#print axioms UMT2.single_action_zero_rate
#print axioms UMT2.single_question_additive
#print axioms UMT2.witness_A_L2_separation
#print axioms UMT2.witness_3x4x2_minimal_action
#print axioms UMT2.witness_3x2x3_minimal_question

-- UMT2.Ch04_ArithmeticHierarchyAndS
#print axioms UMT2.R_J_lt_in_Sigma01
#print axioms UMT2.R_J_fixed_lt_in_Sigma01
#print axioms UMT2.R_J_ge_in_Pi01
#print axioms UMT2.R_J_le_eq_in_Pi02
#print axioms UMT2.strict_advantage_in_Sigma01
#print axioms UMT2.attaining_block_in_Sigma02
#print axioms UMT2.recognition_in_Sigma03
#print axioms UMT2.bounded_alphabet_nonuniform_decidability
#print axioms UMT2.permTest_completeness
#print axioms UMT2.permTest_soundness
#print axioms UMT2.strict_cut_Sigma01_hard_cond
#print axioms UMT2.strict_cut_Sigma01_hard_mathlib_cond
#print axioms UMT2.complement_cut_Pi01_hard_mathlib_cond
#print axioms UMT2.approx_degree_0prime_mathlib_cond
#print axioms UMT2.weak_and_equality_upper_and_halting_cond
#print axioms UMT2.strict_advantage_upper_and_forbidSize1_cond
#print axioms UMT2.fixed_dim_replication_and_finite_prefix_cond
#print axioms UMT2.recognition_Sigma03_upper_and_liouville_bridge

-- UMT2.Ch05_BinaryLiftAndTwoPrices
#print axioms UMT2.sharp_balanced_size_test
#print axioms UMT2.bipartite_hall_coupling
#print axioms UMT2.binaryLift_V_b_eq_on_interval
#print axioms UMT2.binary_lift_pullback_moment_ineq
#print axioms UMT2.two_action_binary_always_additive
#print axioms UMT2.witness_100x30x3_gap
#print axioms UMT2.witness_50x18x2_two_prices
#print axioms UMT2.restricted_minimality_50x18x2
#print axioms UMT2.critical_scale_half_error_threshold

-- UMT2.Ch06_MetricAndBandwidth
#print axioms UMT2.one_price_hamming_rate_formula
#print axioms UMT2.one_price_metric_lower_bound
#print axioms UMT2.metric_extension_V_b_eq
#print axioms UMT2.metric_extension_moment_transfer
#print axioms UMT2.sparse_cyclic_bounded_band_12
#print axioms UMT2.sparse_cyclic_unbounded_band_12
#print axioms UMT2.metr_prescribed_band_bounded_21_2
#print axioms UMT2.metr_prescribed_band_unbounded_21_2
#print axioms UMT2.witness_54x54_metric

-- UMT2.Ch07_CutpointSeparationBelowL
#print axioms UMT2.one_price_lower_bound_below_L
#print axioms UMT2.uniform_cloning_slope_divergence
#print axioms UMT2.fixed_cutpoint_decidable_below_L
#print axioms UMT2.d_zero_input_cutpoint_decidable
#print axioms UMT2.two_scale_metric_is_InMetricClassLH
#print axioms UMT2.step2_exact_quadratic_identity_21_5
#print axioms UMT2.step4_yes_achievability_21_7
#print axioms UMT2.step5_phi_positivity_and_ceiling_slack
#print axioms UMT2.input_cut_lt_Sigma01_complete_below_L
#print axioms UMT2.input_cut_ge_Pi01_complete_below_L
#print axioms UMT2.input_cut_const_error_0prime_hard_below_L
#print axioms UMT2.boundary_H_eq_2L_forces_neg_cM
#print axioms UMT2.witness_check_cutpoint_separation
