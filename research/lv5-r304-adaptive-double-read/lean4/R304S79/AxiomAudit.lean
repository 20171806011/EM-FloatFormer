import R304S79.Structure
import R304S79.Entropy
import R304S79.Bounds
import R304S79.MainTheorem

/-!
# R304 S79 — Axiom Audit (`#print axioms` over the Frozen Exported Symbol Registry)

Verifies that every theorem in the `R304S79` registry compiles cleanly and depends only
on standard Lean 4 / Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms.
-/

-- §4.5 Structure types, definitions, and predicates
#check R304S79.Structure.TwoBankGraph
#check R304S79.Structure.ReadTree
#check R304S79.Structure.evalTree
#check R304S79.Structure.essDep
#check R304S79.Structure.IsSCC
#check R304S79.Structure.IsPADecomp
#check R304S79.Structure.ValidRewrite
#check R304S79.Structure.ExtremalRewriteBound
#check R304S79.Structure.CrossingEnclosure
#check R304S79.Structure.StructuralCert
#check R304S79.Structure.Z_part
#check R304S79.Structure.W_weight
#check R304S79.Structure.Omega_part
#check R304S79.Structure.gibbsLaw

-- §4.5 Structure theorems
#print axioms R304S79.Structure.no_incoming_scc_factorization
#print axioms R304S79.Structure.extremal_is_scc
#print axioms R304S79.Structure.pa_forward_determines_backward
#print axioms R304S79.Structure.pa_backward_determines_forward
#print axioms R304S79.Structure.Omega_part_eq_one_of_isPADecomp
#print axioms R304S79.Structure.reducible_eq_one_decomposition
#print axioms R304S79.Structure.rewrite_expectation_le_zero
#print axioms R304S79.Structure.extremal_no_unary_const
#print axioms R304S79.Structure.sum_GA_nonneg
#print axioms R304S79.Structure.sum_GB_nonneg

-- §4.5 Entropy definitions and theorems
#check R304S79.Entropy.rankP
#check R304S79.Entropy.rankE
#check R304S79.Entropy.binomP
#check R304S79.Entropy.binomE
#check R304S79.Entropy.yUnionWeight

#print axioms R304S79.Entropy.gibbs_variational_identity
#print axioms R304S79.Entropy.adaptive_order_entropy_le_logloss
#print axioms R304S79.Entropy.reporting_channel_loss_identity
#print axioms R304S79.Entropy.y_root_union_bound
#print axioms R304S79.Entropy.x_root_extra_hint_prob
#print axioms R304S79.Entropy.thinning_layer_regularity

-- §4.5 Bounds theorems
#print axioms R304S79.Bounds.unilateral_edge_charge_bound
#print axioms R304S79.Bounds.reciprocal_pair_sum_zero
#print axioms R304S79.Bounds.delayed_host_sum_zero
#print axioms R304S79.Bounds.two_site_cond_expectation
#print axioms R304S79.Bounds.bilinear_grid_nonneg
#print axioms R304S79.Bounds.tail_pos_step
#print axioms R304S79.Bounds.tail_neg_step

-- §4.5 MainTheorem types and theorems
#check R304S79.MainTheorem.CertificateBridge
#check R304S79.MainTheorem.CodingScheme

#print axioms R304S79.MainTheorem.extremal_scc_impossible
#print axioms R304S79.MainTheorem.omega_le_one
#print axioms R304S79.MainTheorem.scc_eq_one_is_PA
#print axioms R304S79.MainTheorem.omega_eq_one_iff_PA
#print axioms R304S79.MainTheorem.one_shot_converse_and_kl_decomposition
