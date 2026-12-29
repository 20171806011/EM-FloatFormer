/-
Copyright (c) 2026 UMT-3 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-3 Contributors
-/
module

public import UMT3.Basic
public import UMT3.Ch01_Joint_Decoder_Edge
public import UMT3.Ch02_Quantization_Clearance
public import UMT3.Ch03_Gauge_Blind_Orbit
public import UMT3.Ch04_Mixing_Delay_Nyquist
public import UMT3.Ch05_Streaming_GDN_Precision
public import UMT3.Ch06_Blind_Gaps_RMS_Integer
public import UMT3.Ch07_Hardware_Identifiability
public import UMT3.Ch08_Cert_Signature_Continuum
public import UMT3.Ch09_Compatibility_OnePort
public import UMT3.Ch10_DeviceGroup_Peeling

/-!
# UMT-3 Continuous Gauge Limits — Complete Root & Axiom Audit (`UMT3.lean`)

Imports `UMT3.Basic` and all 10 chapter modules (`UMT3.Ch01`–`UMT3.Ch10`) covering all
64 mathematical claims (`60 PROVED` + `3 IMPOSSIBLE` [`G4`, `I1`, `FINITE`] + `1 PARTIAL` [`W6`]),
and audits every exported major theorem via `#print axioms` to confirm exclusive reliance
on Lean's standard kernel axioms `{propext, Classical.choice, Quot.sound}` (or empty).
-/

-- Basic Foundations
#print axioms UMT3.dotProd_le_vecNorm_mul
#print axioms UMT3.frobSqNorm_matMul_le
#print axioms UMT3.vecSqNorm_matVec_orthogonal
#print axioms UMT3.cDotProd_cMatVec_unitary
#print axioms UMT3.normSq_phaseFactor
#print axioms UMT3.phaseFactor_mul
#print axioms UMT3.cSqNorm_ramp_invariance
#print axioms UMT3.gaussScaleKL_nonneg
#print axioms UMT3.adcLeadingSlope_pos
#print axioms UMT3.det2C_mul
#print axioms UMT3.ClosedInterval.mem_inter_iff

-- Chapter 1: Joint Decoder & Edge (`G1`, `J`, `J0`, `W`, `W4`–`W9`)
#print axioms UMT3.Ch01.g1_action_composition
#print axioms UMT3.Ch01.g1_five_to_four_redundancy
#print axioms UMT3.Ch01.g1_marked_chart_invariance
#print axioms UMT3.Ch01.g1_weyl_finite_dim_obstruction
#print axioms UMT3.Ch01.g1_equivariant_finite_quantizer_obstruction
#print axioms UMT3.Ch01.g1_gain_noise_and_prior_obstruction
#print axioms UMT3.Ch01.j_converse_product_bound
#print axioms UMT3.Ch01.j_one_read_gaussian_endpoint
#print axioms UMT3.Ch01.j0_correlated_pair_reduction_and_bounds
#print axioms UMT3.Ch01.w1_entropy_degradation_and_kl_bound
#print axioms UMT3.Ch01.w2_adaptive_chip_kl_bound
#print axioms UMT3.Ch01.w3_enhanced_observation_algebra
#print axioms UMT3.Ch01.w_adaptive_converse_and_matching_order
#print axioms UMT3.Ch01.w4_spherical_linear_risk_identity
#print axioms UMT3.Ch01.w4_tuple_repair_and_block_depth
#print axioms UMT3.Ch01.w5_bridge_covariance_splitting
#print axioms UMT3.Ch01.w5_fixed_depth_strongest_chip_limit
#print axioms UMT3.Ch01.w6_shifted_legendre_eval_bound
#print axioms UMT3.Ch01.w6_gamma_change_of_measure_identity
#print axioms UMT3.Ch01.w6_critical_power_exponent_partial
#print axioms UMT3.Ch01.w7_padded_survival_prob_lower_bound
#print axioms UMT3.Ch01.w7_oscillator_one_read_gain_lower
#print axioms UMT3.Ch01.w7_bounded_depth_edge_order
#print axioms UMT3.Ch01.w8_diagonalized_bivariate_log_density
#print axioms UMT3.Ch01.w8_planted_list_statistic_gain
#print axioms UMT3.Ch01.w8_list_construction_depth_bound
#print axioms UMT3.Ch01.w9_ou_central_energy_curvature
#print axioms UMT3.Ch01.w9_reverse_smoothing_and_packet_law

-- Chapter 2: Quantization & Clearance (`Q`, `Q2`–`Q5`)
#print axioms UMT3.Ch02.q_leading_adc_slope_decomposition
#print axioms UMT3.Ch02.q_w4_adc_first_order_expansion
#print axioms UMT3.Ch02.q_feasibility_dichotomy
#print axioms UMT3.Ch02.q2_limit_delta_eps_k
#print axioms UMT3.Ch02.q2_limit_delta_k_eps
#print axioms UMT3.Ch02.q2_limit_k_delta_eps
#print axioms UMT3.Ch02.q2_limit_k_eps_delta
#print axioms UMT3.Ch02.q2_limit_eps_delta_k
#print axioms UMT3.Ch02.q2_limit_eps_k_delta
#print axioms UMT3.Ch02.q2_all_six_iterated_limits
#print axioms UMT3.Ch02.q3_simultaneous_slack_interior_and_endpoint
#print axioms UMT3.Ch02.q4_convex_slope_and_total_correlation
#print axioms UMT3.Ch02.q4_exponential_clocks_rank_bound
#print axioms UMT3.Ch02.q4_uniform_recentered_clearance_law
#print axioms UMT3.Ch02.q4_six_recentered_limits
#print axioms UMT3.Ch02.q4_canonical_witness
#print axioms UMT3.Ch02.q5_unitary_error_preservation_and_kl_bound
#print axioms UMT3.Ch02.q5_unitary_raw_adc_leading_slope

-- Chapter 3: Gauge, Blind Anchors & Orbit
-- (`G2`, `G2s`, `G3`, `G4` [IMPOSSIBLE], `G5`, `O`, `O3`, `G6`)
#print axioms UMT3.Ch03.g2_gauge_compose_action
#print axioms UMT3.Ch03.g2_gauge_nonabelian
#print axioms UMT3.Ch03.g2_dyadic_phase_lift_bound
#print axioms UMT3.Ch03.g2_time_mark_and_noise_restoration
#print axioms UMT3.Ch03.g2_calibration_budget_preserves_w_order
#print axioms UMT3.Ch03.g2s_interleaved_stream_identities
#print axioms UMT3.Ch03.g2s_cube_root_disambiguation
#print axioms UMT3.Ch03.g2s_raw_adc_leading_coefficient
#print axioms UMT3.Ch03.g3_alias_contrast_identity
#print axioms UMT3.Ch03.g3_unresolved_branch_exact_risk_one
#print axioms UMT3.Ch03.g3_contrast_tax_sharp_order
#print axioms UMT3.Ch03.g4_phasor_chord_mse_nonlogarithmic
#print axioms UMT3.Ch03.g4_impossible_vanishing_snr_counterexample
#print axioms UMT3.Ch03.g4_impossible_burst_beyond_aperture_counterexample
#print axioms UMT3.Ch03.g5_crt_moduli_coprime
#print axioms UMT3.Ch03.g5_affine_phase_extrapolation
#print axioms UMT3.Ch03.g5_blind_depth_sandwich
#print axioms UMT3.Ch03.g5_exact_masking_threshold
#print axioms UMT3.Ch03.g5_raw_adc_and_six_limits
#print axioms UMT3.Ch03.o_orbit_distance_formula_and_upper_bound
#print axioms UMT3.Ch03.o_validation_covariance_split
#print axioms UMT3.Ch03.o_spectral_moment_sandwiches
#print axioms UMT3.Ch03.o_preserves_w_order_and_adc_slope
#print axioms UMT3.Ch03.o3_exposure_count_and_markov_bound
#print axioms UMT3.Ch03.o3_collision_coupling_variance_bound
#print axioms UMT3.Ch03.o3_closed_frontier_equivalence
#print axioms UMT3.Ch03.g6_low_gain_minimax_endpoint_and_strict_gap
#print axioms UMT3.Ch03.g6_high_gain_overflow_entropy_bound
#print axioms UMT3.Ch03.g6_high_gain_raw_adc_strict_gap

-- Chapter 4: Mixing, Fractional Delay & Nyquist (`G7`–`G12`)
#print axioms UMT3.Ch04.g7_coupling_scale_extremum
#print axioms UMT3.Ch04.g7_adaptive_set_energy_bound
#print axioms UMT3.Ch04.g7_unread_column_energy_lower_bound
#print axioms UMT3.Ch04.g7_fixed_depth_unitary_mixing_limit
#print axioms UMT3.Ch04.g8_shapiro_complementary_norm_identity
#print axioms UMT3.Ch04.g8_alias_packet_unread_energy
#print axioms UMT3.Ch04.g8_four_nuisance_mixed_read_order
#print axioms UMT3.Ch04.g8_alpha_half_exponent_jump
#print axioms UMT3.Ch04.g9_short_lane_two_mode_decomposition
#print axioms UMT3.Ch04.g9_raw_adc_margin_achievability_and_impossibility
#print axioms UMT3.Ch04.g9_adc_coefficient_blind_to_exponent_jump
#print axioms UMT3.Ch04.g10_periodic_nyquist_unitary
#print axioms UMT3.Ch04.g10_periodic_nyquist_tail_and_lipschitz
#print axioms UMT3.Ch04.g10_sinc_ratio_inversion
#print axioms UMT3.Ch04.g10_halo_omitted_energy_bound
#print axioms UMT3.Ch04.g10_three_conventions_local_inverse_order
#print axioms UMT3.Ch04.g11_binom_coeff_bound_and_laguerre_moment
#print axioms UMT3.Ch04.g11_adaptive_threshold_recursion_log_bound
#print axioms UMT3.Ch04.g11_collision_variance_and_three_regime_converse
#print axioms UMT3.Ch04.g12_three_address_complex_extraction
#print axioms UMT3.Ch04.g12_cross_zero_binning_unbiased
#print axioms UMT3.Ch04.g12_list_contraction_acceleration
#print axioms UMT3.Ch04.g12_regime_crossover_bounds
#print axioms UMT3.Ch04.g12_matching_acquisition_order

-- Chapter 5: Streaming GDN & Precision (`S1`–`S5`)
#print axioms UMT3.Ch05.s1_diskProj_nonexpansive
#print axioms UMT3.Ch05.s1_leaky_delta_rhs_identity
#print axioms UMT3.Ch05.s1_projector_spectral_action
#print axioms UMT3.Ch05.s1_cell_hold_semigroup
#print axioms UMT3.Ch05.s1_eight_layer_work_and_state
#print axioms UMT3.Ch05.s2_unit_ball_invariance
#print axioms UMT3.Ch05.s2_complex_flux_identity
#print axioms UMT3.Ch05.s2_complex_flux_telescoping
#print axioms UMT3.Ch05.s2_single_step_lipschitz
#print axioms UMT3.Ch05.s2_layer_contraction_decay
#print axioms UMT3.Ch05.s2_exact_matched_gauge_covariance
#print axioms UMT3.Ch05.s3_phasor_chord_bound
#print axioms UMT3.Ch05.s3_spectral_modulus_bound
#print axioms UMT3.Ch05.s3_scale_ratio_exp_bound
#print axioms UMT3.Ch05.s3_grid_mismatch_recursion
#print axioms UMT3.Ch05.s3_two_clock_triangle_bound
#print axioms UMT3.Ch05.s3_fractional_aliasing_obstruction
#print axioms UMT3.Ch05.s4_direct_bf16_slow_pole_rounds_to_one
#print axioms UMT3.Ch05.s4_transported_residual_invariant
#print axioms UMT3.Ch05.s4_transported_bf16_bound_lt
#print axioms UMT3.Ch05.s4_machin_phase_reduction_and_precision
#print axioms UMT3.Ch05.s4_binary32_work_budget
#print axioms UMT3.Ch05.s5_inactive_exact_preservation
#print axioms UMT3.Ch05.s5_orthogonal_injection_annihilates
#print axioms UMT3.Ch05.s5_signed_zero_addition_breaks_bytes

-- Chapter 6: Blind Triplets, GapCode, RMS & Integer Recurrence (`S6`–`S9`)
#print axioms UMT3.Ch06.s6_blind_feature_unit_bounds
#print axioms UMT3.Ch06.s6_triplet_gauge_invariance
#print axioms UMT3.Ch06.s6_lag_one_completeness
#print axioms UMT3.Ch06.s6_zero_gap_counterexample
#print axioms UMT3.Ch06.s6_perturbation_stability
#print axioms UMT3.Ch06.s6_no_unbounded_continuous_scale_invariant
#print axioms UMT3.Ch06.s7_gcd_bezout_coefficients
#print axioms UMT3.Ch06.s7_gapcode_invariance
#print axioms UMT3.Ch06.s7_gapcode_completeness
#print axioms UMT3.Ch06.s7_amortized_linear_work
#print axioms UMT3.Ch06.s7_attenuated_forward_stability
#print axioms UMT3.Ch06.s7_sparse_polynomial_degree_lower_bound
#print axioms UMT3.Ch06.s8_spectral_rms_clock_bound
#print axioms UMT3.Ch06.s8_gaussian_normalized_bound_kernel
#print axioms UMT3.Ch06.s8_rank1_fade_logarithmic_lower_bound
#print axioms UMT3.Ch06.s9_invariant_radius_five_thirteenths
#print axioms UMT3.Ch06.s9_integer_cis_and_decay_bounds
#print axioms UMT3.Ch06.s9_drift_bound_bf16_i32_lt_00509
#print axioms UMT3.Ch06.s9_drift_bound_bf16x4_lt_00527
#print axioms UMT3.Ch06.s9_naive_bf16_floor_gt_0275

-- Chapter 7: Hardware & Two-View Identifiability (`H1`–`H3`, `I1` [IMPOSSIBLE], `I2`–`I5`)
#print axioms UMT3.Ch07.h1_augmented_iq_transfer
#print axioms UMT3.Ch07.h1_cyclic_second_and_fourth_laws
#print axioms UMT3.Ch07.h1_nonzero_cycle_stationary_noise_cancellation
#print axioms UMT3.Ch07.h2_caf_loop_similarity_and_charpoly
#print axioms UMT3.Ch07.h2_fourth_ratio_trace_invariance
#print axioms UMT3.Ch07.h3_iq_two_sided_conditioning
#print axioms UMT3.Ch07.h3_inverse_and_product_perturbation_bound
#print axioms UMT3.Ch07.h3_two_sided_null_and_gauge_ambiguity
#print axioms UMT3.Ch07.i1_single_mixture_gaussian_nonseparability_impossible
#print axioms UMT3.Ch07.i1_nongaussian_distinct_cycles_nonseparability_impossible
#print axioms UMT3.Ch07.i2_even_odd_normal_form_and_adjugate
#print axioms UMT3.Ch07.i2_component_criterion_iff
#print axioms UMT3.Ch07.i3_basin_contraction_and_quadratic_newton
#print axioms UMT3.Ch07.i3_projector_and_separation_bound
#print axioms UMT3.Ch07.i3_empirical_cumulant_error_bridge
#print axioms UMT3.Ch07.i4_traceless_square_and_closed_projectors
#print axioms UMT3.Ch07.i4_perturbation_bound_and_unitary_converse
#print axioms UMT3.Ch07.i4_dft_offgrid_nonzero_detection
#print axioms UMT3.Ch07.i5_lifted_equation_and_real_isometry
#print axioms UMT3.Ch07.i5_cycle_holonomy_linear_solve_iff
#print axioms UMT3.Ch07.i5_row_selection_conditioning_gap

-- Chapter 8: Certificates, Signature & Continuum
-- (`I6`, `I6e`, `H4`, `I7`, `H5`, `I8`, `FINITE` [IMPOSSIBLE])
#print axioms UMT3.Ch08.i6_intertwiner_kernel_decomposition
#print axioms UMT3.Ch08.i6_operator_perturbation_and_posteriori_bound
#print axioms UMT3.Ch08.i6e_traceless_basis_metric_and_opnorm_formula
#print axioms UMT3.Ch08.i6e_dyadic_sqrt_enclosure_and_schur_identity
#print axioms UMT3.Ch08.h4_signature_invariance_and_completeness
#print axioms UMT3.Ch08.h4_log_and_phasor_stability_bounds
#print axioms UMT3.Ch08.i7_oblique_projector_lipschitz_and_gap_counterexample
#print axioms UMT3.Ch08.i7_angular_speed_parity_and_sharp_pi_div_4_threshold
#print axioms UMT3.Ch08.h5_two_scale_taper_identity_and_bias_bound
#print axioms UMT3.Ch08.h5_centered_cumulant_plugin_error_bounds
#print axioms UMT3.Ch08.h5_linear_filter_lag_tail_bound
#print axioms UMT3.Ch08.i8_sl2_shear_factorization_and_lagrange_filter
#print axioms UMT3.Ch08.i8_noncircular_crop_error_bound
#print axioms UMT3.Ch08.finite_gaussian_ae_decision_impossible
#print axioms UMT3.Ch08.finite_gaussian_binary_overlap_pos

-- Chapter 9: Compatibility, Design & One-Port (`I9`, `I10`, `H6`, `I11`–`I13`)
#print axioms UMT3.Ch09.i9_intertwine_q_conj
#print axioms UMT3.Ch09.i9_normalized_iff_proj_pair
#print axioms UMT3.Ch09.i9_bipartite_normalization
#print axioms UMT3.Ch09.i9_real_normalization
#print axioms UMT3.Ch09.i9_rank_one_line_characterization
#print axioms UMT3.Ch09.i9_three_way_kernel_decision
#print axioms UMT3.Ch09.i9_odd_cycle_skew_obstruction
#print axioms UMT3.Ch09.i9_jordan_nilpotent_obstruction
#print axioms UMT3.Ch09.i10_disconnected_always_ambiguous
#print axioms UMT3.Ch09.i10_tree_design_always_ambiguous
#print axioms UMT3.Ch09.i10_perturbation_breaks_ambiguity
#print axioms UMT3.Ch09.i10_perturbation_residual_bound
#print axioms UMT3.Ch09.i10_measured_incompatibility_certificate
#print axioms UMT3.Ch09.i10_odd_cycle_radius_certificate
#print axioms UMT3.Ch09.h6_iq_imbalance_inverse
#print axioms UMT3.Ch09.h6_one_port_characterization
#print axioms UMT3.Ch09.h6_global_exchange_negates_t
#print axioms UMT3.Ch09.i11_odd_cycle_interval_and_fiber
#print axioms UMT3.Ch09.i11_bipartite_quadratic_fiber
#print axioms UMT3.Ch09.i11_rank1_anchor_equation
#print axioms UMT3.Ch09.i11_global_fiber_count
#print axioms UMT3.Ch09.i11_caf_tree_identifiable
#print axioms UMT3.Ch09.i12_quantitative_stability_bounds
#print axioms UMT3.Ch09.i12_double_root_holder_obstruction
#print axioms UMT3.Ch09.i13_onePortMat_properties
#print axioms UMT3.Ch09.i13_frozen_row_tangent_and_rank
#print axioms UMT3.Ch09.i13_parameter_derivative_bounds
#print axioms UMT3.Ch09.i13_frozen_contraction_and_newton
#print axioms UMT3.Ch09.i13_escaping_regular_solution_counterexample

-- Chapter 10: Device Group, Metric & Peeling (`H7`, `H8`, `I14`–`I16`)
#print axioms UMT3.Ch10.h7_conjugation_shear_eq65
#print axioms UMT3.Ch10.h7_common_pivot_exists
#print axioms UMT3.Ch10.h7_gl2_word_bound_31
#print axioms UMT3.Ch10.h7_single_stage_word_bound_62
#print axioms UMT3.Ch10.h7_panel_row_space_complete_invariant
#print axioms UMT3.Ch10.h7_directed_single_stage_test
#print axioms UMT3.Ch10.h8_whitened_transform_and_lift
#print axioms UMT3.Ch10.h8_whitened_distance_metric
#print axioms UMT3.Ch10.h8_power_error_budget
#print axioms UMT3.Ch10.h8_grid_discretization_bound
#print axioms UMT3.Ch10.h8_cauchy_limit_nonrealizable_witness
#print axioms UMT3.Ch10.i14_nonneg_quadratic_zero_set_linear
#print axioms UMT3.Ch10.i14_active_slot_perturbation_bound
#print axioms UMT3.Ch10.i14_positive_margin_obstruction
#print axioms UMT3.Ch10.i14_closure_path_approximation
#print axioms UMT3.Ch10.i14_same_sign_obstruction_witness
#print axioms UMT3.Ch10.i15_layer_decay_kernel
#print axioms UMT3.Ch10.i15_recursive_gain_law
#print axioms UMT3.Ch10.i15_sharp_half_integer_family
#print axioms UMT3.Ch10.i15_sharp_integer_family
#print axioms UMT3.Ch10.i16_signed_slice_rank1_equiv
#print axioms UMT3.Ch10.i16_gram_kernel_eq
#print axioms UMT3.Ch10.i16_normalizable_hereditary
#print axioms UMT3.Ch10.i16_binary_search_exponent_formula
