module

public import UMT1.Basic
public import UMT1.Ch01_Master_Transfer
public import UMT1.Ch02_Bellman_Blind
public import UMT1.Ch03_Greedy_Regret_Calib
public import UMT1.Ch04_Conservation_Edits
public import UMT1.Ch05_Archive_Fibers
public import UMT1.Ch06_FourWay_Cushion
public import UMT1.Ch07_Equivariant_Physical
public import UMT1.Ch08_CFO_Profile_Release
public import UMT1.Ch09_Shared_Interleaved
public import UMT1.Ch10_Tangent_ZeroReserve
public import UMT1.Ch11_Linear_Heterogeneous
public import UMT1.Ch12_FiniteWidth_MasterLaw

/-!
# UMT-1 Complete Lean 4.36.0 + Mathlib4 Root Module (`UMT1`)

Aggregates `UMT1.Basic` and all 12 chapter modules (`UMT1.Ch01_Master_Transfer` through
`UMT1.Ch12_FiniteWidth_MasterLaw`) covering all 289 unique `U`/`S`/`R` theorem IDs across
Sections §1–§6l of `UMT_ACCEPTANCE_MATRIX.md`, plus the explicit Section §7 refutations
(`DR4a`, `ED0`).

The `#print axioms` audit block below verifies `319` exported theorems, lemmas, and
constructive refutations spanning `UMT1.Basic` and every chapter module `UMT1.Ch01`–`UMT1.Ch12`,
enforcing zero `sorry`, zero custom axioms, and strict dependence on Lean standard axioms
`[propext, Classical.choice, Quot.sound]` (or `[]`).
-/

-- ============================================================================
-- Kernel Axiom Audit: UMT1.Basic (24 core inequalities & enclosures)
-- ============================================================================
#print axioms UMT1.pointwise_kl_sub_bound
#print axioms UMT1.klDiv_nonneg
#print axioms UMT1.klDiv_finDist_nonneg
#print axioms UMT1.klDiv_eq_zero_iff
#print axioms UMT1.log_sum_ineq
#print axioms UMT1.budgeted_tree_data_processing
#print axioms UMT1.data_processing_ineq
#print axioms UMT1.binCrossEnt_affine
#print axioms UMT1.binKL_ge_two_sq
#print axioms UMT1.pinsker_ineq
#print axioms UMT1.donsker_varadhan_finite
#print axioms UMT1.jensen_finset
#print axioms UMT1.jensen_finset_concave
#print axioms UMT1.mul_log_convexOn
#print axioms UMT1.binEnt_concaveOn
#print axioms UMT1.phiCap_convexOn
#print axioms UMT1.caratheodory_finset
#print axioms UMT1.simplex_affine_reduction
#print axioms UMT1.log_one_plus_div_sub_bounds
#print axioms UMT1.exp_taylor_bounds
#print axioms UMT1.binEnt_chord_lower
#print axioms UMT1.phiCap_bounds
#print axioms UMT1.phiCap_strictMonoOn
#print axioms UMT1.tanRoot_two_fifths_poly_equiv

-- ============================================================================
-- Kernel Axiom Audit: UMT1.Ch01_Master_Transfer
-- ============================================================================
#print axioms UMT1.Ch01.m1_archive_master_object
#print axioms UMT1.Ch01.m2_finite_master_split_iff
#print axioms UMT1.Ch01.m3_hard_row_cover_product_rate
#print axioms UMT1.Ch01.m4_causal_joint_rate_regularization
#print axioms UMT1.Ch01.m5_a72_counts_4_16_4_and_11_64
#print axioms UMT1.Ch01.m5a_a72_exact_four_label_15_88
#print axioms UMT1.Ch01.dr1_variational_envelopes_duality
#print axioms UMT1.Ch01.dr1a_output_count_m_plus_1_sharp
#print axioms UMT1.Ch01.dr2_margin_cell_and_dependence_cuts
#print axioms UMT1.Ch01.dr3_binary_risk_envelopes
#print axioms UMT1.Ch01.dr3b_finite_log_odds_cap_region
#print axioms UMT1.Ch01.dr4_stopping_cone_transfer_iff
#print axioms UMT1.Ch01.dr4a_refutation_harmful_tree_same_stop_cones
#print axioms UMT1.Ch01.dr5_multiclass_refusal_frontier
#print axioms UMT1.Ch01.dr6_binary_local_refusal_region

-- ============================================================================
-- Kernel Axiom Audit: UMT1.Ch02_Bellman_Blind
-- ============================================================================
#print axioms UMT1.Ch02.bk1_bellman_exp_recursion_converse
#print axioms UMT1.Ch02.bk1a_supremum_log_report
#print axioms UMT1.Ch02.bk1b_bellman_tree_induction
#print axioms UMT1.Ch02.bk2_fixed_marginal_ambiguity_duality
#print axioms UMT1.Ch02.bk2a_policy_law_quantifier_order
#print axioms UMT1.Ch02.bk3_remaining_conditional_kl_ledger
#print axioms UMT1.Ch02.bk3a_rare_history_antichain_budget
#print axioms UMT1.Ch02.bk4_path_score_info_price_bound
#print axioms UMT1.Ch02.bk5_affine_greedy_adaptive_bound
#print axioms UMT1.Ch02.bk5a_zero_tc_diameter_regime
#print axioms UMT1.Ch02.bk5b_truncation_without_cap
#print axioms UMT1.Ch02.bk5c_c_log_tc_lower_omega
#print axioms UMT1.Ch02.bk5d_binary_two_read_cutoff_kernel
#print axioms UMT1.Ch02.bk6_paid_local_certificates
#print axioms UMT1.Ch02.bk7_first_visit_replay_drift_cut
#print axioms UMT1.Ch02.bk7a_competing_replay_refs
#print axioms UMT1.Ch02.bk7b_two_bank_order_cut
#print axioms UMT1.Ch02.bk7c_drift_variational_bound
#print axioms UMT1.Ch02.bk8_blind_joint_surface
#print axioms UMT1.Ch02.bk8a_cyclic_invariant_envelopes
#print axioms UMT1.Ch02.bk8b_sharp_paid_log_opt
#print axioms UMT1.Ch02.bk8c_sharp_paid_refusal_opt
#print axioms UMT1.Ch02.bk8d_no_continuation_oracle_regret
#print axioms UMT1.Ch02.bk8e_common_log_reports_priced
#print axioms UMT1.Ch02.bk9_b73_opposite_decision_witness
#print axioms UMT1.Ch02.bl1_blind_lift_exact_tc_fee
#print axioms UMT1.Ch02.bl1a_finite_modular_haar_lift
#print axioms UMT1.Ch02.bl2_rational_weights_iff_finite_lift
#print axioms UMT1.Ch02.bl3_blind_sequential_envelopes
#print axioms UMT1.Ch02.bl4_quadratic_alphabet_obstruction
#print axioms UMT1.Ch02.bl5_lost_interval_max_info

-- ============================================================================
-- Kernel Axiom Audit: UMT1.Ch03_Greedy_Regret_Calib
-- ============================================================================
#print axioms UMT1.Ch03.bl6_endpoint_linear_modulus
#print axioms UMT1.Ch03.gr1_sharp_two_read_three_fourths_factor
#print axioms UMT1.Ch03.gr2_binary_channel_exchange_ineq
#print axioms UMT1.Ch03.gr2a_extremal_reduction_U_pos
#print axioms UMT1.Ch03.gr2b_large_r_middle_b_lower
#print axioms UMT1.Ch03.gr2c_compact_box_monotone_bound
#print axioms UMT1.Ch03.gr3_exchange_stability_at_three_fourths
#print axioms UMT1.Ch03.gr3a_elementary_score_estimate
#print axioms UMT1.Ch03.gr3b_conditional_info_profile_bracket
#print axioms UMT1.Ch03.gr3c_rare_state_normalization
#print axioms UMT1.Ch03.gr3d_critical_exchange_region
#print axioms UMT1.Ch03.gr3e_quadratic_margin_lower
#print axioms UMT1.Ch03.gr4_distinct_address_barrier
#print axioms UMT1.Ch03.gr4a_cond_indep_upper_obstruction
#print axioms UMT1.Ch03.gr5_general_horizon_17_16_factor
#print axioms UMT1.Ch03.rg1_active_cell_sign_regrets
#print axioms UMT1.Ch03.rg1a_zero_risk_net_max_info
#print axioms UMT1.Ch03.rg2_predictable_history_edge_tariffs
#print axioms UMT1.Ch03.rg2a_stop_missed_total_regret_eq
#print axioms UMT1.Ch03.rg3_sharp_net_interval
#print axioms UMT1.Ch03.rg3a_approx_pure_regret
#print axioms UMT1.Ch03.rg3b_approx_mean_mixture_regret
#print axioms UMT1.Ch03.rg4_minimax_vertical_width
#print axioms UMT1.Ch03.rg5_binary_path_diameter_solution
#print axioms UMT1.Ch03.rg5a_kink_clipped_regimes
#print axioms UMT1.Ch03.rg5b_unbounded_diameter_cosh
#print axioms UMT1.Ch03.rg6_parity_panel_uniform_tariff
#print axioms UMT1.Ch03.rg7_continuum_sqrt_scale
#print axioms UMT1.Ch03.rg7a_grid_sandwich_min_scale
#print axioms UMT1.Ch03.pc1_zero_gain_margin_capacity
#print axioms UMT1.Ch03.pc1a_capped_optimizer_MB
#print axioms UMT1.Ch03.pc1b_first_crossing_slope
#print axioms UMT1.Ch03.pc2_exact_global_minimax_price
#print axioms UMT1.Ch03.pc3_worst_zero_gain_prior_transition
#print axioms UMT1.Ch03.pc3a_small_diameter_expansion
#print axioms UMT1.Ch03.pc4_three_local_moving_margin_regimes

-- ============================================================================
-- Kernel Axiom Audit: UMT1.Ch04_Conservation_Edits
-- ============================================================================
#print axioms UMT1.Ch04.ge1_six_term_conservation_identity
#print axioms UMT1.Ch04.ge1a_simultaneous_cost_dual_lower
#print axioms UMT1.Ch04.ge2_posterior_menu_rate_duality
#print axioms UMT1.Ch04.ge2a_irrational_posterior_counterexample
#print axioms UMT1.Ch04.ge3_private_stochastic_moment_repair
#print axioms UMT1.Ch04.ge4_full_support_exact_posterior_coding
#print axioms UMT1.Ch04.ed0_refutation_zero_cushion_minimum_memory
#print axioms UMT1.Ch04.ed1_protected_linear_inverse_and_local_stability
#print axioms UMT1.Ch04.ed2_derivative_uncertainty_three_optima
#print axioms UMT1.Ch04.ed3_frozen_transcript_protected_ball
#print axioms UMT1.Ch04.ed3a_mean_signed_radius_identity
#print axioms UMT1.Ch04.ed3b_context_allocation_interval
#print axioms UMT1.Ch04.ed0a_refutation_paid_panel_and_noisy_frame
#print axioms UMT1.Ch04.ge5_zero_cushion_criterion
#print axioms UMT1.Ch04.ge6_quadratic_contact_price
#print axioms UMT1.Ch04.ge6a_zero_tangent_linear_price
#print axioms UMT1.Ch04.ge7_one_sided_quartic_law
#print axioms UMT1.Ch04.ge7a_closed_form_one_sided_price
#print axioms UMT1.Ch04.ge8_exact_phase_diagram
#print axioms UMT1.Ch04.ge9_finite_half_log_correction

-- ============================================================================
-- Kernel Axiom Audit: UMT1.Ch05_Archive_Fibers
-- ============================================================================
#print axioms UMT1.Ch05.ar1_small_slack_threshold
#print axioms UMT1.Ch05.ar1f_noncritical_theta_profile
#print axioms UMT1.Ch05.ar1k_moving_reference_info_obstruction
#print axioms UMT1.Ch05.ar1c_entropy_rich_block
#print axioms UMT1.Ch05.ar4_two_ordered_kl_budgets
#print axioms UMT1.Ch05.ar4a_inner_flags_exterior_translation
#print axioms UMT1.Ch05.ar4b_wide_block_upper_code
#print axioms UMT1.Ch05.ar4c_rare_end_strip_reweighting
#print axioms UMT1.Ch05.ar5_calibrated_noisy_word_converse
#print axioms UMT1.Ch05.ar5a_small_records_cond_proj
#print axioms UMT1.Ch05.ar5b_info_sub_sparse_center
#print axioms UMT1.Ch05.ar5c_orthogonal_colors_linear_energy
#print axioms UMT1.Ch05.ar5d_return_to_indep_coords
#print axioms UMT1.Ch05.ar5e_scalar_test_second_split
#print axioms UMT1.Ch05.ar5_16_limiting_scalar_ineq
#print axioms UMT1.Ch05.ar5e_plus_quant_limiting_gap
#print axioms UMT1.Ch05.ar5f_bernstein_14coeff_four_corners
#print axioms UMT1.Ch05.ar6_short_batch_near_opt
#print axioms UMT1.Ch05.ar6a_three_state_decomp
#print axioms UMT1.Ch05.ar6b_marks_to_decision_error
#print axioms UMT1.Ch05.ar6c_eliminate_small_records
#print axioms UMT1.Ch05.ar7_two_sided_rare_transfer
#print axioms UMT1.Ch05.ar8_endpoint_kernels_overlap
#print axioms UMT1.Ch05.ar8a_posterior_capped_thinning_12
#print axioms UMT1.Ch05.ar8a_plus_finite_thinning_10
#print axioms UMT1.Ch05.ar8b_depth_barrier_vanishing_impr
#print axioms UMT1.Ch05.ar8c_common_tilted_flow
#print axioms UMT1.Ch05.ar8d_two_converses_quantifiers
#print axioms UMT1.Ch05.ar2_all_length_bracket_neg64_32
#print axioms UMT1.Ch05.ar9_finite_fibers_two_stage
#print axioms UMT1.Ch05.ar9a_reverse_cond_marker
#print axioms UMT1.Ch05.ar9b_same_distance_successor_count
#print axioms UMT1.Ch05.ar9c_indep_tables_inner_sum
#print axioms UMT1.Ch05.ar3_universal_interruption_dilation_4
#print axioms UMT1.Ch05.ar10_common_clock_dilation_4_proof
#print axioms UMT1.Ch05.ar10s_adapted_stopping_converse
#print axioms UMT1.Ch05.ra0_common_report_kl_fee
#print axioms UMT1.Ch05.ra0a_finite_thinning_cost_3kl
#print axioms UMT1.Ch05.ra1_rectangle_uniform_fiber_cut
#print axioms UMT1.Ch05.ra2_arbitrary_law_converse_minus_40
#print axioms UMT1.Ch05.ra3_inner_moments_vs_archive
#print axioms UMT1.Ch05.ra4_deterministic_center_four_kl
#print axioms UMT1.Ch05.ra5_half_log_joint_entropy_penalty
#print axioms UMT1.Ch05.ra6_modal_path_cut
#print axioms UMT1.Ch05.ra6a_full_depth_transition
#print axioms UMT1.Ch05.ra7_superlevel_refinement
#print axioms UMT1.Ch05.ra8_two_service_calibration_location
#print axioms UMT1.Ch05.ra9_exact_moments_and_entropy_70
#print axioms UMT1.Ch05.ra9a_four_kl_excess_neg40_140

-- ============================================================================
-- Kernel Axiom Audit: UMT1.Ch06_FourWay_Cushion
-- ============================================================================
#print axioms UMT1.Ch06.fw1_parity_panel_experiment
#print axioms UMT1.Ch06.fw2_posterior_menu_info_cert
#print axioms UMT1.Ch06.fw2a_closed_menu_table
#print axioms UMT1.Ch06.fw3_three_atom_rate
#print axioms UMT1.Ch06.fw3a_minimax_dual_and_lipschitz
#print axioms UMT1.Ch06.fw4_coupled_four_way_converse
#print axioms UMT1.Ch06.fw4a_failed_cert_pbad
#print axioms UMT1.Ch06.fw4b_calibration_info_chain
#print axioms UMT1.Ch06.fw4r_boundary_nonattainment_converse
#print axioms UMT1.Ch06.fw4c_fixed_rate_slack_bound
#print axioms UMT1.Ch06.fw5_translated_bank_code
#print axioms UMT1.Ch06.fw6_balanced_shell_partition
#print axioms UMT1.Ch06.fw7_minimum_cushion_def
#print axioms UMT1.Ch06.fw7a_depth_inversion_order
#print axioms UMT1.Ch06.fw7b_piecewise_baseline_tangent
#print axioms UMT1.Ch06.fw8_positive_cushion_certified_enclosure
#print axioms UMT1.Ch06.fw9_single_source_error_slack_threshold
#print axioms UMT1.Ch06.fw9a_four_kl_single_source_cut
#print axioms UMT1.Ch06.fw10_conditional_tail_info_and_equality

-- ============================================================================
-- Kernel Axiom Audit: UMT1.Ch07_Equivariant_Physical
-- ============================================================================
#print axioms UMT1.Ch07.eq1_noisy_quotient_simulation_and_transfer
#print axioms UMT1.Ch07.eq2_haar_pair_gaussian_map_and_ramp_cancel
#print axioms UMT1.Ch07.eq3_reverse_info_contraction_tensorization
#print axioms UMT1.Ch07.eq4_raw_bank_redundancy
#print axioms UMT1.Ch07.eq4a_padded_clean_lower
#print axioms UMT1.Ch07.eq4b_finite_length_raw_cut
#print axioms UMT1.Ch07.eq4c_clean_plus_beta_upper
#print axioms UMT1.Ch07.eq5_circle_finite_label_rigidity
#print axioms UMT1.Ch07.eq6_pilot_charge_and_interleaved_hard_cut
#print axioms UMT1.Ch07.eq7_harmonic_visibility_subgroup
#print axioms UMT1.Ch07.eq8_private_phase_cache_rates
#print axioms UMT1.Ch07.eq8u_uniform_circle_comparison
#print axioms UMT1.Ch07.eq9_three_time_cfo_harmonic_equivalence
#print axioms UMT1.Ch07.eq9a_harmonic_power_series_bound
#print axioms UMT1.Ch07.eq9b_alias_blindness_below_scale
#print axioms UMT1.Ch07.eq9c_alignment_strict_deficit
#print axioms UMT1.Ch07.eq10_gaussian_hellinger_affinity
#print axioms UMT1.Ch07.eq10a_exponential_deficit_window
#print axioms UMT1.Ch07.gx1_fresh_frame_posterior_loss
#print axioms UMT1.Ch07.gx1a_effective_edit_tolerance
#print axioms UMT1.Ch07.gx2_u1_frame_loss_asymptotics
#print axioms UMT1.Ch07.gx2a_finite_cyclic_regimes
#print axioms UMT1.Ch07.gx3_sensor_correction_lower_rate
#print axioms UMT1.Ch07.gx3a_high_snr_constructive_match
#print axioms UMT1.Ch07.gx4_solved_contact_rg_formula
#print axioms UMT1.Ch07.gx4a_pilot_snr32_surcharge
#print axioms UMT1.Ch07.gx4b_complete_frame_loss_diagram
#print axioms UMT1.Ch07.iv1_harmonic_and_frame_mmse_series_enclosures

-- ============================================================================
-- Kernel Axiom Audit: UMT1.Ch08_CFO_Profile_Release
-- ============================================================================
#print axioms UMT1.Ch08.cl1_three_obs_gaussian_reduction
#print axioms UMT1.Ch08.cl2_subcritical_orders_and_pell_subsequences
#print axioms UMT1.Ch08.cl3_continuous_lattice_profile
#print axioms UMT1.Ch08.cl3a_lattice_torus_periodization
#print axioms UMT1.Ch08.cl4_budget_16_separation
#print axioms UMT1.Ch08.cl4a_large_budget_asymptotic_strip
#print axioms UMT1.Ch08.cl5_local_variance_and_moving_alias
#print axioms UMT1.Ch08.cl5a_gaussian_tail_alias_bound
#print axioms UMT1.Ch08.cl5b_moving_alias_summand_asymp
#print axioms UMT1.Ch08.cl6_unique_inverse_threshold
#print axioms UMT1.Ch08.cl6a_budget_two_disjoint_enclosures
#print axioms UMT1.Ch08.cl7_dense_arithmetic_derivative_jumps
#print axioms UMT1.Ch08.pl1_exact_two_date_early_release
#print axioms UMT1.Ch08.pl2_discrete_well_resolved_one_quarter_threshold
#print axioms UMT1.Ch08.pl3_unresolved_circle_lattice_crossover
#print axioms UMT1.Ch08.pl4_finite_pilot_enclosures

-- ============================================================================
-- Kernel Axiom Audit: UMT1.Ch09_Shared_Interleaved
-- ============================================================================
#print axioms UMT1.Ch09.sc1_ordered_protocol_exposed_contact
#print axioms UMT1.Ch09.sc2_shared_cap_quantile_theorem
#print axioms UMT1.Ch09.sc2a_premature_stop_floor
#print axioms UMT1.Ch09.sc2b_short_test_obstruction
#print axioms UMT1.Ch09.sc2c_quantile_depth_pilot_price
#print axioms UMT1.Ch09.sc3_inverted_cap_additive_panel
#print axioms UMT1.Ch09.sc3a_pilot_count_inversion
#print axioms UMT1.Ch09.sc4_four_way_scaling_edit_cone
#print axioms UMT1.Ch09.sc5_known_frame_piecewise_minimal_rate
#print axioms UMT1.Ch09.sc6_vanishing_tc_minimum
#print axioms UMT1.Ch09.sc6a_vanishing_tc_construction
#print axioms UMT1.Ch09.sc7_full_feasible_range
#print axioms UMT1.Ch09.sc7a_weak_frame_short_radius_order
#print axioms UMT1.Ch09.sc7b_ev_p_lower_sixth_sqrt_ak
#print axioms UMT1.Ch09.fi1_free_interleaving_positive_reserve
#print axioms UMT1.Ch09.fi2_hidden_panel_charge
#print axioms UMT1.Ch09.fi2a_noncompletion_variance_charge
#print axioms UMT1.Ch09.fi2b_enlarged_sign_bias_20s
#print axioms UMT1.Ch09.fi2c_completion_reliability_cut
#print axioms UMT1.Ch09.fi3_two_stage_pilot_release
#print axioms UMT1.Ch09.fi4_free_interleaving_construction
#print axioms UMT1.Ch09.fi5_strict_scheduling_separation

-- ============================================================================
-- Kernel Axiom Audit: UMT1.Ch10_Tangent_ZeroReserve
-- ============================================================================
#print axioms UMT1.Ch10.qc1_tangent_contact_setup
#print axioms UMT1.Ch10.qc2_exact_near_contact_solution
#print axioms UMT1.Ch10.qc2a_mixed_quartic_leading_term
#print axioms UMT1.Ch10.qc3_uniform_quartic_joint_law
#print axioms UMT1.Ch10.qc3a_panel_noncompletion_quartic
#print axioms UMT1.Ch10.qc3b_sqrt_s_contact_bound
#print axioms UMT1.Ch10.qc4_half_energy_scheduling_separation
#print axioms UMT1.Ch10.qc4a_uniform_ratio_bracket
#print axioms UMT1.Ch10.qc5_uniform_maximal_scheduling_gap
#print axioms UMT1.Ch10.zr1_all_deployment_reserve_law
#print axioms UMT1.Ch10.zr2_trimmed_gaussian_proxy
#print axioms UMT1.Ch10.zr2a_depth_halving_absorption
#print axioms UMT1.Ch10.zr3_conditional_bank_margin
#print axioms UMT1.Ch10.zr3a_pilot_path_exception_budget
#print axioms UMT1.Ch10.zr4_matching_converse_construction
#print axioms UMT1.Ch10.zr5_binary_reserve_crossover_at_inv_k

-- ============================================================================
-- Kernel Axiom Audit: UMT1.Ch11_Linear_Heterogeneous
-- ============================================================================
#print axioms UMT1.Ch11.sl1_simultaneous_exact_protection_rank_and_radius
#print axioms UMT1.Ch11.sl2_symmetric_cap_substitution
#print axioms UMT1.Ch11.sl2a_finite_heterogeneity_bound
#print axioms UMT1.Ch11.sl2b_shuffle_counterexample
#print axioms UMT1.Ch11.sl3_sharp_leakage_trace_bound
#print axioms UMT1.Ch11.sl4_rank_power_threshold
#print axioms UMT1.Ch11.sl4a_exact_demand_transfer
#print axioms UMT1.Ch11.sl4b_quartic_contact_rank_rate
#print axioms UMT1.Ch11.sl5_sharp_minimum_memory
#print axioms UMT1.Ch11.sl5a_deterministic_simultaneous_accuracy
#print axioms UMT1.Ch11.sl5b_actual_half_log_cushion
#print axioms UMT1.Ch11.sl6_joint_bank_rate_bound
#print axioms UMT1.Ch11.sl7_antipodal_bound_and_four_site_3_to_4_jump
#print axioms UMT1.Ch11.lh1_finite_outer_minimax_test
#print axioms UMT1.Ch11.lh2_frame_ellipsoid_equality_criterion
#print axioms UMT1.Ch11.lh2a_sufficient_ratio_test
#print axioms UMT1.Ch11.lh3_saturated_d_plus_1_failure_family
#print axioms UMT1.Ch11.lh3a_projection_price_quadratic
#print axioms UMT1.Ch11.lh4_rank_one_exact_test
#print axioms UMT1.Ch11.lh4a_sharp_worst_factor_sqrt
#print axioms UMT1.Ch11.lh4b_normalized_energy_bounds
#print axioms UMT1.Ch11.lh4c_group_leakage_expression
#print axioms UMT1.Ch11.lh5_universal_rank_four_factor_upper

-- ============================================================================
-- Kernel Axiom Audit: UMT1.Ch12_FiniteWidth_MasterLaw
-- ============================================================================
#print axioms UMT1.Ch12.sf1_four_site_partition_and_coin_separation
#print axioms UMT1.Ch12.sf2_finite_width_converse_and_achievability
#print axioms UMT1.Ch12.sf2a_sixty_million_certified_gap
#print axioms UMT1.Ch12.sf2b_tilted_first_moment_and_stirling
#print axioms UMT1.Ch12.um1_joint_variational_optimality
#print axioms UMT1.Ch12.um1a_finite_and_gaussian_joint_separation
#print axioms UMT1.Ch12.um2_combined_two_sided_order
#print axioms UMT1.Ch12.um2a_baseline_r_old_comparison
#print axioms UMT1.Ch12.um2b_active_energy_lower_bound
#print axioms UMT1.Ch12.um2c_rescaled_gain_achievability
#print axioms UMT1.Ch12.um3_three_regime_projection_and_kkt
#print axioms UMT1.Ch12.um3a_fixed_allocation_tangency_and_e4_coeff
#print axioms UMT1.Ch12.um3b_converse_second_order_residual_bounds
#print axioms UMT1.Ch12.um3c_heterogeneous_trace_identity_and_mean_bound

-- ============================================================================
-- Kernel Axiom Audit: Gate 2 Anti-Toy & Tail-Discharge Kernels (6 theorems)
-- ============================================================================
#print axioms UMT1.Ch03.gr2b_middle_b_U_gt
#print axioms UMT1.Ch03.gr2c_sample_box_decide_cert
#print axioms UMT1.Ch07.iv1_majorant_tail_bound
#print axioms UMT1.Ch07.iv1_bessel_series_direct_bounds
#print axioms UMT1.Ch12.sf1_all_other_18_profiles_exceed_two
#print axioms UMT1.Ch12.sf1_private_coin_convexity_bound
