/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import EMFFUnified.MasterObject
public import EMFFUnified.TheoremUContFiniteAndMetric
public import EMFFUnified.PeelingConservation
public import EMFFUnified.AxiomSlotTheoryB
public import EMFFUnified.BridgeB08TieMargin
public import EMFFUnified.LowRankLoRAGap
public import EMFFUnified.TransferXT2
public import EMFFUnified.PillarBridges

/-!
# EM-FloatFormer Grand Unified Theory — Cloud-CI Lean 4.36.0 Root Module (`EMFFUnified.lean`)

Aggregates all eight unified kernel modules (`113` exported theorems, `17` consumed structures):
1. `EMFFUnified.MasterObject` (`23` theorems, GUT-17/GUT-01) — Minimal core
   `StatisticalExperiment`, `ExpMorphism`, five strictly typed extension structures
   (`SymModule`, `ArcModule`, `AcqModule`, `IntModule`, `CalModule`), finite **Theorem U**,
   `THM-U-CONT` metric-net and subcover kernels, necessity counterexamples (`CE-U1`, `CE-U4`),
   and strict minimax quantifier-order separation.
2. `EMFFUnified.TheoremUContFiniteAndMetric` (`18` theorems, GUT-01 extension) — `ExpMorphism`
   category laws, exact metric covering-number sharpness (`M*_arc(r, 0) = ⌈1/(2r)⌉`),
   right-continuity of antitone `ℕ`-valued step functions, and all five necessity
   counterexamples `CE-U1`..`CE-U5`.
3. `EMFFUnified.PeelingConservation` (`22` theorems, GUT-12 extension) — Adaptive
   conditional-TC peeling conservation, supermartingale decay, `1 : 1/2 : 3/8` circle
   discretization constants, shifted Bernoulli-2 `L^1 = 1/16` Peano kernel, `M-023` quartic
   Voronoi bracket, `M-026` Markov-on-`TV^2` & `W_2^2` high-prob guards, and co-channel MIMO
   capacity–defect conservation.
4. `EMFFUnified.AxiomSlotTheoryB` (`7` theorems, GUT-17/GUT-06) — Minimal 3-atomic-axiom
   pluggable `structure AxiomSlotTheoryB` (`abbrev AxiomSlot_TheoryB`, ZERO custom `axiom`s!),
   concrete non-empty `Theory B-1780` witness (`theoryB1780_verified_fragment`),
   `B08TieMarginGuard`, `residualHistoryTC_guards`, and zero-axiom Derived Theorems `D1`–`D3`.
5. `EMFFUnified.BridgeB08TieMargin` (`10` theorems, GUT-06 extension) — Bridge B-08 abstract
   and cyclic `C_M` Haar tie-margin invariance, boundary sharpness, sharp posterior TV kernel,
   and exact rational Witness 1 (`161/800` bits collapse & `3/4` family).
6. `EMFFUnified.LowRankLoRAGap` (`13` theorems, GUT-09 extension) — Barvinok–Pataki arithmetic
   rank threshold, `2 × 2` symmetric-part inertia & pure-inequality impossibility, convex-hull
   separation, 3-level Theorem 1C breakdown (`0 < √2 - 1 < 1`), `θ₀`-anchored escape,
   `M-035b` Frobenius-ball ejection, and Depth-3 ReLU-mask interlocking barrier.
7. `EMFFUnified.TransferXT2` (`13` theorems, GUT-17/GUT-10) — Five-Law coupled
   **Theorem XT-2** (`NoncompactGaugeBudget`, `M-023` cosine sign guard, `XT2Budget`,
   `etaEff`, exact closed-form `radialConjugate`, `betaRisk`, `betaRankRisk`, monotonicity,
   Law IV slot transfer, exact IFF & rank-`r` spectral cutoffs, strict 5/5 Removal Tests,
   and acyclic `COR-XT2-CAL`).
8. `EMFFUnified.PillarBridges` (`7` theorems, GUT-17) — Cloud-CI provenance registry (`886`
   audited declarations across the 5 existing green branches) and cross-pillar adapter theorems.

**Epistemic Notice**: This root module is a cloud-CI-ready Lean 4.36.0 blueprint
(`lean4_blueprint_decl`); it is NOT tagged `KERNEL_VERIFIED_*` until compiled and audited
exclusively on GitHub Actions `ubuntu-latest` (`ci_workflow_emff_unified.yml`).
-/

@[expose] public section

/-! ## Full Kernel Axiom Audit Footer (`#print axioms` — 113 Exported Theorems) -/

-- EMFFUnified.MasterObject (23 audited theorems)
#print axioms EMFFUnified.MasterObject.finDist_prob_le_one
#print axioms EMFFUnified.MasterObject.finDist_expect_nonneg
#print axioms EMFFUnified.MasterObject.feasibleSet_mono
#print axioms EMFFUnified.MasterObject.experiment_kernel_loss_nonneg
#print axioms EMFFUnified.MasterObject.expMorphism_feasibleSet_pullback
#print axioms EMFFUnified.MasterObject.sym_invariant_quotient_factor
#print axioms EMFFUnified.MasterObject.sym_covariant_orbit_loss_invariance
#print axioms EMFFUnified.MasterObject.arc_nats_nonneg_and_log_card_le
#print axioms EMFFUnified.MasterObject.acq_depth_cost_bound
#print axioms EMFFUnified.MasterObject.int_translated_cone_breaks_homogeneity
#print axioms EMFFUnified.MasterObject.cal_hierarchical_union_bound
#print axioms EMFFUnified.MasterObject.theorem_u_finite_iff
#print axioms EMFFUnified.MasterObject.exists_feasible_archive_card_le_fintype
#print axioms EMFFUnified.MasterObject.theorem_u_min_archive_card
#print axioms EMFFUnified.MasterObject.minArchiveCard_mono_depth
#print axioms EMFFUnified.MasterObject.minArchiveCard_mono_tol
#print axioms EMFFUnified.MasterObject.theorem_u_cont_net_extension
#print axioms EMFFUnified.MasterObject.theorem_u_cont_finite_subcover_decoder
#print axioms EMFFUnified.MasterObject.ce_u1_a_lsc_failure
#print axioms EMFFUnified.MasterObject.ce_u4_theta_usc_failure
#print axioms EMFFUnified.MasterObject.minimax_sup_inf_le_inf_sup
#print axioms EMFFUnified.MasterObject.minimax_finset_sup_inf_le_inf_sup
#print axioms EMFFUnified.MasterObject.minimax_quantifier_order_strict_separation

-- EMFFUnified.TheoremUCont (18 audited theorems)
#print axioms EMFFUnified.TheoremUCont.expMorphism_id_comp
#print axioms EMFFUnified.TheoremUCont.expMorphism_comp_id
#print axioms EMFFUnified.TheoremUCont.expMorphism_comp_assoc
#print axioms EMFFUnified.TheoremUCont.expMorphism_support_risk_pullback
#print axioms EMFFUnified.TheoremUCont.metric_archive_iff_ext_ball_cover
#print axioms EMFFUnified.TheoremUCont.theorem_u_cont_metric_covering_sharpness
#print axioms EMFFUnified.TheoremUCont.extCoveringNumber_antitone
#print axioms EMFFUnified.TheoremUCont.unitInterval_exact_cover_achievable
#print axioms EMFFUnified.TheoremUCont.unitInterval_exact_cover_converse
#print axioms EMFFUnified.TheoremUCont.unitInterval_exists_finite_cover
#print axioms EMFFUnified.TheoremUCont.antitone_nat_eventually_const_right
#print axioms EMFFUnified.TheoremUCont.minCard_right_continuous_of_closed_limit
#print axioms EMFFUnified.TheoremUCont.unitInterval_right_continuity_and_left_jump_at_quarter
#print axioms EMFFUnified.TheoremUCont.ce_u1_a_lsc_failure_compact
#print axioms EMFFUnified.TheoremUCont.ce_u2_action_noncompact_failure
#print axioms EMFFUnified.TheoremUCont.ce_u3_theta_noncompact_failure
#print axioms EMFFUnified.TheoremUCont.ce_u4_compact_unit_interval_usc_failure
#print axioms EMFFUnified.TheoremUCont.ce_u5_compact_theta_noncompact_query_split

-- EMFFUnified.PeelingConservation (22 audited theorems)
#print axioms EMFFUnified.PeelingConservation.peeling_telescope_deterministic
#print axioms EMFFUnified.PeelingConservation.peeling_supermartingale_antitone
#print axioms EMFFUnified.PeelingConservation.peeling_sum_le_initial
#print axioms EMFFUnified.PeelingConservation.adaptive_peeling_conservation
#print axioms EMFFUnified.PeelingConservation.adaptive_peeling_supermartingale_bound
#print axioms EMFFUnified.PeelingConservation.adaptive_joint_rest_accounting
#print axioms EMFFUnified.PeelingConservation.adaptive_non_synergy_joint_bound
#print axioms EMFFUnified.PeelingConservation.general_measurement_signed_increment
#print axioms EMFFUnified.PeelingConservation.nonlocal_parity_breaks_supermartingale
#print axioms EMFFUnified.PeelingConservation.circle_discretization_ratios
#print axioms EMFFUnified.PeelingConservation.shiftedBernoulli2_factor
#print axioms EMFFUnified.PeelingConservation.shiftedBernoulli2_sign_regions
#print axioms EMFFUnified.PeelingConservation.shiftedBernoulli2_l1_eq_one_sixteenth
#print axioms EMFFUnified.PeelingConservation.median_shift_strictly_improves_peano_constant
#print axioms EMFFUnified.PeelingConservation.peano_from_shifted_l1_constant
#print axioms EMFFUnified.PeelingConservation.voronoi_m023_quartic_bracket
#print axioms EMFFUnified.PeelingConservation.finDist_markov_nonneg
#print axioms EMFFUnified.PeelingConservation.m026_markov_tv_sq_high_prob_guard
#print axioms EMFFUnified.PeelingConservation.strong_log_concave_w2_high_prob_guard
#print axioms EMFFUnified.PeelingConservation.cochannel_two_emitter_xi_properties
#print axioms EMFFUnified.PeelingConservation.cochannel_mimo_capacity_defect_conservation
#print axioms EMFFUnified.PeelingConservation.cochannel_correlated_phase_boundary

-- EMFFUnified.TheoryB (7 audited theorems)
#print axioms EMFFUnified.TheoryB.b08_tie_margin_blocks_haar_flip
#print axioms EMFFUnified.TheoryB.residualHistoryTC_guards
#print axioms EMFFUnified.TheoryB.theoryB1780_fragment_nonvacuous
#print axioms EMFFUnified.TheoryB.theoryB_d1_pole_divergence
#print axioms EMFFUnified.TheoryB.theoryB_d2_simple_pole_to_sqrt_upper
#print axioms EMFFUnified.TheoryB.theoryB_d3_xt2_deficit_transfer
#print axioms EMFFUnified.TheoryB.theoryB_d3_deficit_mono

-- EMFFUnified.BridgeB08 (10 audited theorems)
#print axioms EMFFUnified.BridgeB08.b08_abstract_step_argmax_invariant
#print axioms EMFFUnified.BridgeB08.b08_multistep_greedy_path_invariant
#print axioms EMFFUnified.BridgeB08.b08_cm_haar_step_argmax_invariant
#print axioms EMFFUnified.BridgeB08.b08_cm_haar_multistep_preservation
#print axioms EMFFUnified.BridgeB08.b08_cm_common_phase_tightening
#print axioms EMFFUnified.BridgeB08.b08_exact_boundary_flip_sharpness
#print axioms EMFFUnified.BridgeB08.b08_posterior_tv_binary_sharp
#print axioms EMFFUnified.BridgeB08.b08_witness1_exact_rational_collapse
#print axioms EMFFUnified.BridgeB08.b08_witness1_nats_positive_drop
#print axioms EMFFUnified.BridgeB08.b08_bec_limit_ratio_three_quarters

-- EMFFUnified.LowRankLoRA (13 audited theorems)
#print axioms EMFFUnified.LowRankLoRA.barvinokPatakiRank_spec
#print axioms EMFFUnified.LowRankLoRA.barvinokPatakiRank_eq_of_bounds
#print axioms EMFFUnified.LowRankLoRA.barvinokPatakiRank_tri_transition
#print axioms EMFFUnified.LowRankLoRA.rankOneMat2_symDet_nonpos
#print axioms EMFFUnified.LowRankLoRA.pure_ineq_integer_witness_infeasible_rank1
#print axioms EMFFUnified.LowRankLoRA.r_support_hull_strict_separation_witness
#print axioms EMFFUnified.LowRankLoRA.low_rank_three_level_separation_witness
#print axioms EMFFUnified.LowRankLoRA.cold_start_skew_identity_rank1_impossible
#print axioms EMFFUnified.LowRankLoRA.theta0_anchored_pythagorean_escape
#print axioms EMFFUnified.LowRankLoRA.theta0_anchored_phase_boundary_iff
#print axioms EMFFUnified.LowRankLoRA.unanchored_shrinkage_lower_bound
#print axioms EMFFUnified.LowRankLoRA.depth3_relu_mask_interlocking_rank1_impossible
#print axioms EMFFUnified.LowRankLoRA.m035b_bp_frobenius_ball_ejection

-- EMFFUnified.TransferXT2 (13 audited theorems)
#print axioms EMFFUnified.TransferXT2.epsHaar_nonneg_and_mono
#print axioms EMFFUnified.TransferXT2.law1_m023_cosine_strictly_below_geodesic
#print axioms EMFFUnified.TransferXT2.radialConjugate_ge_eval
#print axioms EMFFUnified.TransferXT2.radialConjugate_mono
#print axioms EMFFUnified.TransferXT2.radialConjugate_pos_of_pos
#print axioms EMFFUnified.TransferXT2.radialConjugate_strictMono
#print axioms EMFFUnified.TransferXT2.xt2_etaEff_mono
#print axioms EMFFUnified.TransferXT2.xt2_law4_slot_upper_bounds
#print axioms EMFFUnified.TransferXT2.xt2_beta_mono
#print axioms EMFFUnified.TransferXT2.xt2_exact_iff_cutoff
#print axioms EMFFUnified.TransferXT2.xt2_rank_r_zero_edit_cutoff
#print axioms EMFFUnified.TransferXT2.xt2_five_law_removal_tests
#print axioms EMFFUnified.TransferXT2.cor_xt2_cal_acyclic_safety

-- EMFFUnified.PillarBridges (7 audited theorems)
#print axioms EMFFUnified.PillarBridges.five_green_pillars_audit_summary
#print axioms EMFFUnified.PillarBridges.bridge_law1_umt3_haar_dyadic_quarter
#print axioms EMFFUnified.PillarBridges.bridge_law2_umt2_cover_hierarchy_to_nats
#print axioms EMFFUnified.PillarBridges.bridge_law3_r304_4kl_slack_adapter
#print axioms EMFFUnified.PillarBridges.bridge_law4_umt1_zero_info_abstention
#print axioms EMFFUnified.PillarBridges.bridge_law5_m01v2_lora_schur_identity
#print axioms EMFFUnified.PillarBridges.bridge_xt2_specializes_to_xt1
