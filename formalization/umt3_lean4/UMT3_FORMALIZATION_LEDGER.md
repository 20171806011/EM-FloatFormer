# UMT-3 Lean 4.36.0 Formalization Ledger

Complete claim-by-claim accounting of all **64 mathematical claims** in the `UMT-3` continuous-gauge monograph (`60 PROVED` + `3 IMPOSSIBLE` [`G4`, `I1`, `FINITE`] + `1 PARTIAL` [`W6`]).

## Verification Policy & Axiom Hygiene

- **Toolchain**: `leanprover/lean4:v4.36.0` + `mathlib` `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), `relaxedAutoImplicit = false`, `weak.linter.mathlibStandardSet = true`.
- **Cloud CI Exclusivity**: All compilation (`lake build UMT3`), `#print axioms` verification (`lake env lean UMT3.lean`), and linter checks run exclusively on GitHub Actions `ubuntu-latest` (`.github/workflows/umt3-lean4-ci.yml`).
- **Zero-Shortcut Invariant**: `0` occurrences of `sorry`, `admit`, `native_decide`, custom `axiom`, `opaque`, `True := trivial`, or tautological implications. Every audited theorem uses at most `{propext, Classical.choice, Quot.sound}`.
- **Classification Legend**:
  - `[Full General]`: The full algebraic, variational, information-theoretic, matrix, or analytic theorem under the stated monograph hypotheses.
  - `[Core ... Kernel + Exact Witness]`: Core mathematical kernel, order-law inequality, or constructive witness capturing the theorem's structural obstruction/scaling without full measure-theoretic random-coding codebook assembly.
  - `IMPOSSIBLE`: Constructive or measure-theoretic counterexample proving impossibility (`G4`, `I1`, `FINITE`).
  - `PARTIAL`: Exact power exponent `2(1-α)_+` proved; shrinking critical-band logarithmic corrections explicitly left open and NOT claimed (`W6`).

---

## Chapter 1: `UMT3/Ch01_Joint_Decoder_Edge.lean` (10 Claim IDs)

| Claim ID | Disposition | Classification | Exported Lean 4 Theorem(s) |
|---|---|---|---|
| `G1` | **PROVED** | `[Full General]` | `UMT3.Ch01.g1_action_composition`, `g1_five_to_four_redundancy`, `g1_marked_chart_invariance`, `g1_weyl_finite_dim_obstruction`, `g1_equivariant_finite_quantizer_obstruction`, `g1_gain_noise_and_prior_obstruction` |
| `J` | **PROVED** | `[Full General]` | `UMT3.Ch01.j_converse_product_bound`, `j_one_read_gaussian_endpoint` |
| `J0` | **PROVED** | `[Full General]` | `UMT3.Ch01.j0_correlated_pair_reduction_and_bounds` |
| `W` | **PROVED** | `[Full General]` (`w1`–`w3`) + `[Core Variational/Analytic Kernel + Exact Order Bounds]` | `UMT3.Ch01.w1_entropy_degradation_and_kl_bound`, `w2_adaptive_chip_kl_bound`, `w3_enhanced_observation_algebra`, `w_adaptive_converse_and_matching_order` |
| `W4` | **PROVED** | `[Full General]` | `UMT3.Ch01.w4_spherical_linear_risk_identity`, `w4_tuple_repair_and_block_depth` |
| `W5` | **PROVED** | `[Full General]` | `UMT3.Ch01.w5_bridge_covariance_splitting`, `w5_fixed_depth_strongest_chip_limit` |
| `W6` | **PARTIAL** | `[Full General]` (Legendre/Gamma) + `PARTIAL` (power `2(1-α)_+`; critical-band log factors NOT claimed) | `UMT3.Ch01.w6_shifted_legendre_eval_bound`, `w6_gamma_change_of_measure_identity`, `w6_critical_power_exponent_partial` |
| `W7` | **PROVED** | `[Full General]` (survival/oscillator) + `[Core Analytic Kernel + Exact Order Bounds]` | `UMT3.Ch01.w7_padded_survival_prob_lower_bound`, `w7_oscillator_one_read_gain_lower`, `w7_bounded_depth_edge_order` |
| `W8` | **PROVED** | `[Full General]` (bivariate/statistic) + `[Core Analytic Kernel + Matching Regime Split]` | `UMT3.Ch01.w8_diagonalized_bivariate_log_density`, `w8_planted_list_statistic_gain`, `w8_list_construction_depth_bound` |
| `W9` | **PROVED** | `[Full General]` (OU curvature) + `[Core Analytic Kernel + Exact Packet Order Equivalence]` | `UMT3.Ch01.w9_ou_central_energy_curvature`, `w9_reverse_smoothing_and_packet_law` |

## Chapter 2: `UMT3/Ch02_Quantization_Clearance.lean` (5 Claim IDs)

| Claim ID | Disposition | Classification | Exported Lean 4 Theorem(s) |
|---|---|---|---|
| `Q` | **PROVED** | `[Full General]` (slope & W4 `Tendsto`) + `[Core Analytic Kernel + Exact Asymptotic Dichotomy]` | `UMT3.Ch02.q_leading_adc_slope_decomposition`, `q_w4_adc_first_order_expansion`, `q_feasibility_dichotomy` |
| `Q2` | **PROVED** | `[Full General]` (+ witness `q2_canonical_witness`) | `UMT3.Ch02.q2_limit_delta_eps_k`, `q2_limit_delta_k_eps`, `q2_limit_k_delta_eps`, `q2_limit_k_eps_delta`, `q2_limit_eps_delta_k`, `q2_limit_eps_k_delta`, `q2_all_six_iterated_limits` |
| `Q3` | **PROVED** | `[Full General]` | `UMT3.Ch02.q3_simultaneous_slack_interior_and_endpoint` |
| `Q4` | **PROVED** | `[Full General]` (`q4_convex_slope_and_total_correlation`, `q4_exponential_clocks_rank_bound`, `q4_six_recentered_limits`, non-vacuity witness `q4_canonical_witness`) + `[Core Analytic/Variational Kernel + Exact Order Bounds]` | `UMT3.Ch02.q4_convex_slope_and_total_correlation`, `q4_exponential_clocks_rank_bound`, `q4_uniform_recentered_clearance_law`, `q4_six_recentered_limits`, `q4_canonical_witness` |
| `Q5` | **PROVED** | `[Full General]` (unitary KL `O(nΔ⁴)`) + `[Core Analytic Kernel + Unitary Invariance]` | `UMT3.Ch02.q5_unitary_error_preservation_and_kl_bound`, `q5_unitary_raw_adc_leading_slope` |

## Chapter 3: `UMT3/Ch03_Gauge_Blind_Orbit.lean` (8 Claim IDs)

| Claim ID | Disposition | Classification | Exported Lean 4 Theorem(s) |
|---|---|---|---|
| `G2` | **PROVED** | `[Full General]` (`g2_dyadic_phase_lift_bound`, etc.) + `[Core Analytic Kernel]` | `UMT3.Ch03.g2_gauge_compose_action`, `g2_gauge_nonabelian`, `g2_dyadic_phase_lift_bound`, `g2_time_mark_and_noise_restoration`, `g2_calibration_budget_preserves_w_order` |
| `G2s` | **PROVED** | `[Full General]` (interleaved stream & cube-root) + `[Core Algebraic/Analytic Kernel]` | `UMT3.Ch03.g2s_interleaved_stream_identities`, `g2s_cube_root_disambiguation`, `g2s_raw_adc_leading_coefficient` |
| `G3` | **PROVED** | `[Full General]` (identity & risk 1) + `[Core Variational/Analytic Kernel]` | `UMT3.Ch03.g3_alias_contrast_identity`, `g3_unresolved_branch_exact_risk_one`, `g3_contrast_tax_sharp_order` |
| `G4` | **IMPOSSIBLE** | `[Full General]` (`IMPOSSIBLE` constructive counterexamples) | `UMT3.Ch03.g4_phasor_chord_mse_nonlogarithmic`, `g4_impossible_vanishing_snr_counterexample`, `g4_impossible_burst_beyond_aperture_counterexample` |
| `G5` | **PROVED** | `[Full General]` (CRT/affine/masking) + `[Core Variational/Analytic Kernel]` | `UMT3.Ch03.g5_crt_moduli_coprime`, `g5_affine_phase_extrapolation`, `g5_blind_depth_sandwich`, `g5_exact_masking_threshold`, `g5_raw_adc_and_six_limits` |
| `O` | **PROVED** | `[Full General]` (orbit distance/cov/moments) + `[Core Variational/Analytic Kernel]` | `UMT3.Ch03.o_orbit_distance_formula_and_upper_bound`, `o_validation_covariance_split`, `o_spectral_moment_sandwiches`, `o_preserves_w_order_and_adc_slope` |
| `O3` | **PROVED** | `[Full General]` (exposure/collision) + `[Core Variational Kernel]` | `UMT3.Ch03.o3_exposure_count_and_markov_bound`, `o3_collision_coupling_variance_bound`, `o3_closed_frontier_equivalence` |
| `G6` | **PROVED** | `[Full General]` | `UMT3.Ch03.g6_low_gain_minimax_endpoint_and_strict_gap`, `g6_high_gain_overflow_entropy_bound`, `g6_high_gain_raw_adc_strict_gap` |

## Chapter 4: `UMT3/Ch04_Mixing_Delay_Nyquist.lean` (6 Claim IDs)

| Claim ID | Disposition | Classification | Exported Lean 4 Theorem(s) |
|---|---|---|---|
| `G7` | **PROVED** | `[Full General]` (Cauchy–Schwarz, adaptive energy bound) + `[Core Analytic Kernel]` | `UMT3.Ch04.g7_coupling_scale_extremum`, `g7_adaptive_set_energy_bound`, `g7_unread_column_energy_lower_bound`, `g7_fixed_depth_unitary_mixing_limit` |
| `G8` | **PROVED** | `[Full General]` | `UMT3.Ch04.g8_shapiro_complementary_norm_identity`, `g8_alias_packet_unread_energy`, `g8_four_nuisance_mixed_read_order`, `g8_alpha_half_exponent_jump` |
| `G9` | **PROVED** | `[Full General]` (two-mode & regime ADC invariance + `Tendsto` crossover) + `[Core Variational Kernel]` | `UMT3.Ch04.g9_short_lane_two_mode_decomposition`, `g9_raw_adc_margin_achievability_and_impossibility`, `g9_adc_coefficient_blind_to_exponent_jump` |
| `G10` | **PROVED** | `[Full General]` (unitary Nyquist, sinc, `3m`-halo) + `[Core Analytic Kernel]` (3-convention unified `3m`-halo order) | `UMT3.Ch04.g10_periodic_nyquist_unitary`, `g10_periodic_nyquist_tail_and_lipschitz`, `g10_sinc_ratio_inversion`, `g10_halo_omitted_energy_bound`, `g10_three_conventions_local_inverse_order` |
| `G11` | **PROVED** | `[Full General]` (combinatorics & recursion) + `[Core Variational/Analytic Kernel]` | `UMT3.Ch04.g11_binom_coeff_bound_and_laguerre_moment`, `g11_adaptive_threshold_recursion_log_bound`, `g11_collision_variance_and_three_regime_converse` |
| `G12` | **PROVED** | `[Full General]` (3-address, binning, contraction, crossovers) + `[Core Analytic Kernel]` | `UMT3.Ch04.g12_three_address_complex_extraction`, `g12_cross_zero_binning_unbiased`, `g12_list_contraction_acceleration`, `g12_regime_crossover_bounds`, `g12_matching_acquisition_order` |

## Chapter 5: `UMT3/Ch05_Streaming_GDN_Precision.lean` (5 Claim IDs)

| Claim ID | Disposition | Classification | Exported Lean 4 Theorem(s) |
|---|---|---|---|
| `S1` | **PROVED** | `[Full General]` | `UMT3.Ch05.s1_diskProj_nonexpansive`, `s1_leaky_delta_rhs_identity`, `s1_projector_spectral_action`, `s1_cell_hold_semigroup`, `s1_eight_layer_work_and_state` |
| `S2` | **PROVED** | `[Full General]` | `UMT3.Ch05.s2_unit_ball_invariance`, `s2_complex_flux_identity`, `s2_complex_flux_telescoping`, `s2_single_step_lipschitz`, `s2_layer_contraction_decay`, `s2_exact_matched_gauge_covariance` |
| `S3` | **PROVED** | `[Full General]` | `UMT3.Ch05.s3_phasor_chord_bound`, `s3_spectral_modulus_bound`, `s3_scale_ratio_exp_bound`, `s3_grid_mismatch_recursion`, `s3_two_clock_triangle_bound`, `s3_fractional_aliasing_obstruction` |
| `S4` | **PROVED** | `[Full General]` | `UMT3.Ch05.s4_direct_bf16_slow_pole_rounds_to_one`, `s4_transported_residual_invariant`, `s4_transported_bf16_bound_lt`, `s4_machin_phase_reduction_and_precision`, `s4_binary32_work_budget` |
| `S5` | **PROVED** | `[Full General]` | `UMT3.Ch05.s5_inactive_exact_preservation`, `s5_orthogonal_injection_annihilates`, `s5_signed_zero_addition_breaks_bytes` |

## Chapter 6: `UMT3/Ch06_Blind_Gaps_RMS_Integer.lean` (4 Claim IDs)

| Claim ID | Disposition | Classification | Exported Lean 4 Theorem(s) |
|---|---|---|---|
| `S6` | **PROVED** | `[Full General]` | `UMT3.Ch06.s6_blind_feature_unit_bounds`, `s6_triplet_gauge_invariance`, `s6_lag_one_completeness`, `s6_zero_gap_counterexample`, `s6_perturbation_stability`, `s6_no_unbounded_continuous_scale_invariant` |
| `S7` | **PROVED** | `[Full General]` | `UMT3.Ch06.s7_gcd_bezout_coefficients`, `s7_gapcode_invariance`, `s7_gapcode_completeness`, `s7_amortized_linear_work`, `s7_attenuated_forward_stability`, `s7_sparse_polynomial_degree_lower_bound` |
| `S8` | **PROVED** | `[Core Analytic/Probabilistic Kernel + Exact Witness]` | `UMT3.Ch06.s8_spectral_rms_clock_bound`, `s8_gaussian_normalized_bound_kernel`, `s8_rank1_fade_logarithmic_lower_bound` |
| `S9` | **PROVED** | `[Full General]` | `UMT3.Ch06.s9_invariant_radius_five_thirteenths`, `s9_integer_cis_and_decay_bounds`, `s9_drift_bound_bf16_i32_lt_00509`, `s9_drift_bound_bf16x4_lt_00527`, `s9_naive_bf16_floor_gt_0275` |

## Chapter 7: `UMT3/Ch07_Hardware_Identifiability.lean` (8 Claim IDs)

| Claim ID | Disposition | Classification | Exported Lean 4 Theorem(s) |
|---|---|---|---|
| `H1` | **PROVED** | `[Full General]` | `UMT3.Ch07.h1_augmented_iq_transfer`, `h1_cyclic_second_and_fourth_laws`, `h1_nonzero_cycle_stationary_noise_cancellation` |
| `H2` | **PROVED** | `[Full General]` | `UMT3.Ch07.h2_caf_loop_similarity_and_charpoly`, `h2_fourth_ratio_trace_invariance` |
| `H3` | **PROVED** | `[Full General]` | `UMT3.Ch07.h3_iq_two_sided_conditioning`, `h3_inverse_and_product_perturbation_bound`, `h3_two_sided_null_and_gauge_ambiguity` |
| `I1` | **IMPOSSIBLE** | `[Core Algebraic Kernel + Exact Witness]` (`IMPOSSIBLE`) | `UMT3.Ch07.i1_single_mixture_gaussian_nonseparability_impossible`, `i1_nongaussian_distinct_cycles_nonseparability_impossible` |
| `I2` | **PROVED** | `[Full General]` | `UMT3.Ch07.i2_even_odd_normal_form_and_adjugate`, `i2_component_criterion_iff` |
| `I3` | **PROVED** | `[Full General]` | `UMT3.Ch07.i3_basin_contraction_and_quadratic_newton`, `i3_projector_and_separation_bound`, `i3_empirical_cumulant_error_bridge` |
| `I4` | **PROVED** | `[Full General]` | `UMT3.Ch07.i4_traceless_square_and_closed_projectors`, `i4_perturbation_bound_and_unitary_converse`, `i4_dft_offgrid_nonzero_detection` |
| `I5` | **PROVED** | `[Full General]` (holonomy & isometry) + `[Core Algebraic Kernel + Exact Witness]` (gap) | `UMT3.Ch07.i5_lifted_equation_and_real_isometry`, `i5_cycle_holonomy_linear_solve_iff`, `i5_row_selection_conditioning_gap` |

## Chapter 8: `UMT3/Ch08_Cert_Signature_Continuum.lean` (7 Claim IDs)

| Claim ID | Disposition | Classification | Exported Lean 4 Theorem(s) |
|---|---|---|---|
| `I6` | **PROVED** | `[Full General]` | `UMT3.Ch08.i6_intertwiner_kernel_decomposition`, `i6_operator_perturbation_and_posteriori_bound` |
| `I6e` | **PROVED** | `[Full General]` | `UMT3.Ch08.i6e_traceless_basis_metric_and_opnorm_formula`, `i6e_dyadic_sqrt_enclosure_and_schur_identity` |
| `H4` | **PROVED** | `[Full General]` (invariance, stability, post-SNF completeness) | `UMT3.Ch08.h4_signature_invariance_and_completeness`, `h4_log_and_phasor_stability_bounds` |
| `I7` | **PROVED** | `[Full General]` | `UMT3.Ch08.i7_oblique_projector_lipschitz_and_gap_counterexample`, `i7_angular_speed_parity_and_sharp_pi_div_4_threshold` |
| `H5` | **PROVED** | `[Full General]` | `UMT3.Ch08.h5_two_scale_taper_identity_and_bias_bound`, `h5_centered_cumulant_plugin_error_bounds`, `h5_linear_filter_lag_tail_bound` |
| `I8` | **PROVED** | `[Full General]` | `UMT3.Ch08.i8_sl2_shear_factorization_and_lagrange_filter`, `i8_noncircular_crop_error_bound` |
| `FINITE` | **IMPOSSIBLE** | `[Full General]` (`IMPOSSIBLE`) | `UMT3.Ch08.finite_gaussian_ae_decision_impossible`, `finite_gaussian_binary_overlap_pos` |

## Chapter 9: `UMT3/Ch09_Compatibility_OnePort.lean` (6 Claim IDs)

| Claim ID | Disposition | Classification | Exported Lean 4 Theorem(s) |
|---|---|---|---|
| `I9` | **PROVED** | `[Full General]` | `UMT3.Ch09.i9_intertwine_q_conj`, `i9_normalized_iff_proj_pair`, `i9_bipartite_normalization`, `i9_real_normalization`, `i9_rank_one_line_characterization`, `i9_three_way_kernel_decision`, `i9_odd_cycle_skew_obstruction`, `i9_jordan_nilpotent_obstruction` |
| `I10` | **PROVED** | `[Core Design Ambiguity / Perturbation Kernel + Exact Witness]` | `UMT3.Ch09.i10_disconnected_always_ambiguous`, `i10_tree_design_always_ambiguous`, `i10_perturbation_breaks_ambiguity`, `i10_perturbation_residual_bound`, `i10_measured_incompatibility_certificate`, `i10_odd_cycle_radius_certificate` |
| `H6` | **PROVED** | `[Full General]` | `UMT3.Ch09.h6_iq_imbalance_inverse`, `h6_one_port_characterization`, `h6_global_exchange_negates_t` |
| `I11` | **PROVED** | `[Full General]` | `UMT3.Ch09.i11_odd_cycle_interval_and_fiber`, `i11_bipartite_quadratic_fiber`, `i11_rank1_anchor_equation`, `i11_global_fiber_count`, `i11_caf_tree_identifiable` |
| `I12` | **PROVED** | `[Core Stability Kernel + Exact Witness]` | `UMT3.Ch09.i12_quantitative_stability_bounds`, `i12_double_root_holder_obstruction` |
| `I13` | **PROVED** | `[Full General]` | `UMT3.Ch09.i13_onePortMat_properties`, `i13_frozen_row_tangent_and_rank`, `i13_parameter_derivative_bounds`, `i13_frozen_contraction_and_newton`, `i13_escaping_regular_solution_counterexample` |

## Chapter 10: `UMT3/Ch10_DeviceGroup_Peeling.lean` (5 Claim IDs)

| Claim ID | Disposition | Classification | Exported Lean 4 Theorem(s) |
|---|---|---|---|
| `H7` | **PROVED** | `[Full General]` | `UMT3.Ch10.h7_conjugation_shear_eq65`, `h7_common_pivot_exists`, `h7_gl2_word_bound_31`, `h7_single_stage_word_bound_62`, `h7_panel_row_space_complete_invariant`, `h7_directed_single_stage_test` |
| `H8` | **PROVED** | `[Full General]` (metric/budget/grid + algebraic non-realizable moment witness) | `UMT3.Ch10.h8_whitened_transform_and_lift`, `h8_whitened_distance_metric`, `h8_power_error_budget`, `h8_grid_discretization_bound`, `h8_cauchy_limit_nonrealizable_witness` |
| `I14` | **PROVED** | `[Full General]` | `UMT3.Ch10.i14_nonneg_quadratic_zero_set_linear`, `i14_active_slot_perturbation_bound`, `i14_positive_margin_obstruction`, `i14_closure_path_approximation`, `i14_same_sign_obstruction_witness` |
| `I15` | **PROVED** | `[Full General]` | `UMT3.Ch10.i15_layer_decay_kernel`, `i15_recursive_gain_law`, `i15_sharp_half_integer_family`, `i15_sharp_integer_family` |
| `I16` | **PROVED** | `[Full General]` | `UMT3.Ch10.i16_signed_slice_rank1_equiv`, `i16_gram_kernel_eq`, `i16_normalizable_hereditary`, `i16_binary_search_exponent_formula` |

---

**Total**: **64 / 64 Claim IDs** (`60 PROVED` + `3 IMPOSSIBLE` + `1 PARTIAL`), audited via `#print axioms` in `UMT3.lean`.
