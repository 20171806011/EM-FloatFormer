/-
Copyright (c) 2026 UMT-2 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-2 Contributors
-/
module

public import UMT2.Basic
public import UMT2.Ch01_ModelAndLP
public import UMT2.Ch04_P0_Coding
public import UMT2.Ch04_P1_Hierarchy
public import UMT2.Ch04_P2_GridAndPermTest
public import UMT2.Ch04_P3_Combinatorics
public import UMT2.Ch04_P4_Soundness
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Computability.Primrec.List
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Tactic.Field

/-!
# UMT-2 Chapter 4: Arithmetical Hierarchy, `BCVIIPromise` (`S`) & Conditional Reductions

Cleanly separates unconditional upper bounds and direct reductions (no `S`) from conditional
lower bounds parameterized explicitly by `(hS : BCVIIPromise C)`:

1. Unconditional upper bounds & direct reductions (§7.1, §8.4, §20.1):
   `R_J_lt_iff_exists_pow`, `R_J_lt_in_Sigma01`, `R_J_ge_in_Pi01`, `R_J_le_eq_in_Pi02`,
   `strict_advantage_in_Sigma01`, `attaining_block_in_Sigma02`, `recognition_in_Sigma03`.
2. Unconditional bounded-alphabet Lipschitz & nonuniform decidability (§18.6):
   `price_perturbation_R_J_lip`, `finite_grid_rounding_error`,
   `bounded_alphabet_nonuniform_decidability`.
3. Reusable rate scaling, margin amplification, index reduction (§20.2), & Liouville criterion
   (§20.5): `parallel_product_rate_scaling`, `margin_amplification`,
   `cofinite_or_noncomputable_index_reduction`, `Liouville_transcendence_criterion`.
4. Explicit `permTestToLossTable` (§3 + §6 + §7.5) construction, algebraic branch estimates,
   completeness/soundness (`permTest_gap_transfer`), and conditional hardness reductions
   (`strict_cut_Sigma01_hard_cond`, `complement_cut_Pi01_hard_cond`,
   `approx_degree_0prime_cond`, `equality_Pi02_cond`, `strict_advantage_Sigma01_cond`,
   `fixed_dim_transfer_cond`, `attaining_block_Sigma02_direct`, `recognition_Sigma03_cond`).
-/

@[expose] public section

namespace UMT2

open scoped BigOperators

private lemma ch04_ratRepCanonical_sub (a b : RatRep) :
    ratRepCanonical (ratRepSub a b) = true := by
  unfold ratRepSub; exact ratRepAdd_canonical _ _

private lemma ch04_ratRepCanonical_mul (a b : RatRep) :
    ratRepCanonical (ratRepMul a b) = true := by
  unfold ratRepMul; exact ratRepCanonical_normRatRep _ _ _

private lemma ch04_ratRepCanonical_div (a b : RatRep) :
    ratRepCanonical (ratRepDiv a b) = true := by
  unfold ratRepDiv
  by_cases hb0 : b.2.1 = 0 ∨ b.2.2 = 0
  · simp [hb0, ratRepCanonical]
  · simp only [hb0, ↓reduceIte]; exact ch04_ratRepCanonical_mul _ _

/-! ## Exported Theorem Wrappers (`#print axioms` Targets) -/

/-- Unconditional `Sigma01` upper bound for strict `R_J < r` cuts (§7.1). -/
theorem R_J_lt_in_Sigma01 (D : ℚ) (hD0 : 0 < D) (hD1 : D < 1) :
    Sigma01 mathlibComputableModel (LossTableRatLt D hD0.le) ∧
    Sigma01 mathlibComputableModel (fun x =>
      ∃ r0 : ℚ, r0 = 1 ∧ LossTableFixedLt D r0 hD0.le x) :=
  R_J_lt_in_Sigma01_core D hD0 hD1

/-- Unconditional `Pi01` upper bound for `R_J ≥ r` cuts (§7.1). -/
theorem R_J_ge_in_Pi01 (D r0 : ℚ) (hD0 : 0 < D) (hD1 : D < 1) :
    Pi01 mathlibComputableModel (LossTableRatGe D hD0.le) ∧
    Pi01 mathlibComputableModel (LossTableFixedGe D r0 hD0.le) :=
  R_J_ge_in_Pi01_core D r0 hD0 hD1

/-- Unconditional `Pi02` / `Sigma02` classification of `R_J ≤, =, >, ≠ r`. -/
theorem R_J_le_eq_in_Pi02 (D : ℚ) (hD0 : 0 < D) (hD1 : D < 1) :
    Pi02 mathlibComputableModel (LossTableRatLe D hD0.le) ∧
    Pi02 mathlibComputableModel (LossTableRatEq D hD0.le) ∧
    Sigma02 mathlibComputableModel (LossTableRatGt D hD0.le) ∧
    Sigma02 mathlibComputableModel (LossTableRatNe D hD0.le) :=
  R_J_le_eq_in_Pi02_core D hD0 hD1

/-- Strict advantage `R_J < R_C` and `R_J < R_b / b` in `Sigma01` (§8.4). -/
theorem strict_advantage_in_Sigma01 (D : ℚ) (hD0 : 0 < D) (hD1 : D ≤ 1) :
    Sigma01 mathlibComputableModel (StrictAdvantageSet D hD0.le) ∧
    Sigma01 mathlibComputableModel (StrictAdvantageBlockSet D hD0.le) :=
  strict_advantage_in_Sigma01_core D hD0 hD1

/-- Attaining-block recognition `∃ b, R_J = R_b / b` in `Sigma02` (§20.1). -/
theorem attaining_block_in_Sigma02 (D : ℚ) (hD0 : 0 < D) (hD1 : D ≤ 1) :
    Sigma02 mathlibComputableModel (AttainingBlockSet D hD0.le) :=
  attaining_block_in_Sigma02_core D hD0 hD1

/-- §20.1 Recognition of computable, rational, and algebraic `R_J` in `Sigma03`. -/
theorem recognition_in_Sigma03 (D : ℚ) (hD0 : 0 < D) (hD1 : D ≤ 1) :
    Sigma03 mathlibComputableModel (ComputableRateSet D hD0.le) ∧
    Sigma03 mathlibComputableModel (RationalRateSet D hD0.le) ∧
    Sigma03 mathlibComputableModel (AlgebraicRateSet D hD0.le) :=
  recognition_in_Sigma03_core D hD0 hD1

/-- §18.6 Bounded-alphabet nonuniform decidability (unconditional, no `S`):
    for any fixed alphabet bound `m`, `0 < D ≤ 1`, threshold `r`, and margin `e > 0`,
    there exists a computable decider `ComputableOnLossTable` classifying all `T` with
    `T.X ≤ m` up to `±e`. -/
theorem bounded_alphabet_nonuniform_decidability
    (m : ℕ) (hm : 0 < m) (D r e : ℚ) (hD0 : 0 < D) (hD1 : D ≤ 1) (he : 0 < e) :
    ∃ P : LossTable → Prop, ComputableOnLossTable mathlibComputableModel P ∧
      ∀ T : LossTable, T.X ≤ m →
        (R_J T D hD0.le < (r : ℝ) - (e : ℝ) → P T) ∧
        ((r : ℝ) + (e : ℝ) < R_J T D hD0.le → ¬ P T) :=
  bounded_alphabet_nonuniform_decidability_core m hm D r e hD0 hD1 he

/-- §3/§6/§7.5 Completeness of `permTestToLossTable`: `testValue T = 1 → R_J ≤ rt`. -/
theorem permTest_completeness (T : PermTest) (hval : testValue T = 1)
    {D r0 rt : ℚ} (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0)
    (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0) :
    R_J (permTestToLossTable T D r0 rt) D hD0.le ≤ (rt : ℝ) :=
  permTest_completeness_core T hval hD0 hD1 hr0 hrt1 hrt2

/-- §3/§6/§7.5 Soundness of `permTestToLossTable`. -/
theorem permTest_soundness (T : PermTest) {D r0 rt : ℚ}
    (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0) :
    (rt : ℝ) + ((1 - testValue T) / (permTestLF T D r0 : ℝ)) ^ 2 ≤
      R_J (permTestToLossTable T D r0 rt) D hD0.le :=
  permTest_soundness_core T hD0 hD1 hr0 hrt1 hrt2

section ConditionalReductions

/-! ## Section 7: Conditional Reductions from `BCVIIPromise C` and Structural Kernels -/

/-- Effective downward margin `Δ(e) = min(r0 / 2, (gap / L_F)^2 / 2)` for §7.1 strict cuts. -/
noncomputable def condStrictDelta {C : ComputableModel} (hS : BCVIIPromise C)
    (D r0 : ℚ) (e : ℕ) : ℚ :=
  min (r0 / 2) (((hS.gap / permTestLF (hS.compile e) D r0) ^ 2) / 2)

/-- Target rate `rt(e) = r0 - Δ(e)` for §7.1 strict cuts. -/
noncomputable def condStrictRt {C : ComputableModel} (hS : BCVIIPromise C)
    (D r0 : ℚ) (e : ℕ) : ℚ :=
  r0 - condStrictDelta hS D r0 e

lemma condStrictDelta_bounds {C : ComputableModel} (hS : BCVIIPromise C)
    (D r0 : ℚ) (hr0 : 0 < r0) (e : ℕ) :
    0 < condStrictDelta hS D r0 e ∧ condStrictDelta hS D r0 e ≤ r0 / 2 := by
  have hLF : 0 < permTestLF (hS.compile e) D r0 := permTestLF_pos _ _ _
  have hgap : 0 < hS.gap := hS.gap_bounds.1
  have hsq : 0 < ((hS.gap / permTestLF (hS.compile e) D r0) ^ 2) / 2 := by positivity
  refine ⟨lt_min (by positivity) hsq, min_le_left _ _⟩

lemma testValue_eq_one_of_exists_perfect {T : PermTest}
    (h : ∃ M : FinitePermModel T, acceptanceFrac T M = 1) : testValue T = 1 := by
  obtain ⟨M, hM⟩ := h
  have hbdd : BddAbove { v : ℝ | ∃ M' : FinitePermModel T, v = (acceptanceFrac T M' : ℝ) } :=
    ⟨1, by rintro v ⟨M', rfl⟩; exact_mod_cast acceptanceFrac_le_one T M'⟩
  have hge : (1 : ℝ) ≤ testValue T := by
    unfold testValue
    have hmem : (1 : ℝ) ∈ { v : ℝ | ∃ M' : FinitePermModel T, v = (acceptanceFrac T M' : ℝ) } :=
      ⟨M, by exact_mod_cast hM.symm⟩
    exact le_csSup hbdd hmem
  exact le_antisymm (testValue_bounds T).2 hge

private lemma condStrict_halts_iff (C : ComputableModel) (hS : BCVIIPromise C)
    (D r0 : ℚ) (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) (e : ℕ) :
    C.Halts e ↔
      R_J (permTestToLossTable (hS.compile e) D r0 (condStrictRt hS D r0 e))
        D hD0.le < (r0 : ℝ) := by
  have hd := condStrictDelta_bounds hS D r0 hr0 e
  have hrt1 : r0 / 2 ≤ condStrictRt hS D r0 e := by unfold condStrictRt; linarith [hd.2]
  have hrt2 : condStrictRt hS D r0 e ≤ r0 := by unfold condStrictRt; linarith [hd.1]
  have hgt := permTest_gap_transfer (hS.compile e) hD0 hD1 hr0 hrt1 hrt2 hS.gap_bounds.1
  constructor
  · intro he
    have htv : testValue (hS.compile e) = 1 :=
      testValue_eq_one_of_exists_perfect (hS.yes_perfect e he)
    rw [hgt.1 htv]
    have hltQ : condStrictRt hS D r0 e < r0 := by unfold condStrictRt; linarith [hd.1]
    exact_mod_cast hltQ
  · intro hlt
    by_contra hnh
    have hsound := hgt.2 (hS.no_sound e hnh)
    have h2 : 2 * condStrictDelta hS D r0 e ≤
        (hS.gap / permTestLF (hS.compile e) D r0) ^ 2 := by
      have hmin : condStrictDelta hS D r0 e ≤
          ((hS.gap / permTestLF (hS.compile e) D r0) ^ 2) / 2 := min_le_right _ _
      linarith
    have h2R : 2 * (condStrictDelta hS D r0 e : ℝ) ≤
        ((hS.gap : ℝ) / (permTestLF (hS.compile e) D r0 : ℝ)) ^ 2 := by
      have h' := Rat.cast_le (K := ℝ).mpr h2
      push_cast at h'
      exact h'
    have hgeR : (r0 : ℝ) + (condStrictDelta hS D r0 e : ℝ) ≤
        R_J (permTestToLossTable (hS.compile e) D r0 (condStrictRt hS D r0 e)) D hD0.le := by
      have hrtR : (condStrictRt hS D r0 e : ℝ) = (r0 : ℝ) - (condStrictDelta hS D r0 e : ℝ) := by
        unfold condStrictRt; push_cast; rfl
      linarith
    have hdR : (0 : ℝ) < (condStrictDelta hS D r0 e : ℝ) := by exact_mod_cast hd.1
    linarith

/-- §7.1 Strict cutpoint hardness on `permTestToLossTable` conditional on `hS : BCVIIPromise C`. -/
theorem strict_cut_Sigma01_hard_cond (C : ComputableModel) (hS : BCVIIPromise C)
    (D r0 : ℚ) (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) :
    ManyOneReducible C C.Halts
      (fun e => R_J (permTestToLossTable (hS.compile e) D r0 (condStrictRt hS D r0 e))
        D hD0.le < (r0 : ℝ)) := by
  refine ⟨id, C.comp_id, fun e => ?_⟩
  dsimp only [id]
  exact condStrict_halts_iff C hS D r0 hD0 hD1 hr0 e

private lemma condStrictTable_computable (hS : BCVIIPromise mathlibComputableModel)
    (D r0 : ℚ) :
    Computable (fun e => encodeLossTable
      (permTestToLossTable (hS.compile e) D r0 (condStrictRt hS D r0 e))) := by
  have hlf := permTestLF_computable D r0 hS.compile hS.compile_comp
  have hrt_comp : Computable (fun e => encodeRat (condStrictRt hS D r0 e)) := by
    let repFn : ℕ → RatRep := fun e =>
      let lfRep := (decodeRatRep (encodeRat (permTestLF (hS.compile e) D r0))).getD
        (false, 1, 1)
      let gRep := ratToRatRep hS.gap
      let sq := ratRepDiv (ratRepPow (ratRepDiv gRep lfRep) 2) (false, 2, 1)
      let rHalf := ratToRatRep (r0 / 2)
      let delta := if ratRepLe rHalf sq then rHalf else sq
      ratRepSub (ratToRatRep r0) delta
    have hrep_prim : Primrec (fun n =>
        let lfRep := (decodeRatRep n).getD (false, 1, 1)
        let gRep := ratToRatRep hS.gap
        let sq := ratRepDiv (ratRepPow (ratRepDiv gRep lfRep) 2) (false, 2, 1)
        let rHalf := ratToRatRep (r0 / 2)
        let delta := if ratRepLe rHalf sq then rHalf else sq
        encodeRatRep (ratRepSub (ratToRatRep r0) delta)) := by
      have hlfR := Primrec.option_getD.comp primrec_decodeRatRep (Primrec.const (false, 1, 1))
      have hq := primrec_ratRepDiv.comp (Primrec.const (ratToRatRep hS.gap)) hlfR
      have hsq := primrec_ratRepDiv.comp (primrec_ratRepPow.comp hq (Primrec.const 2))
        (Primrec.const (false, 2, 1))
      have hcond := primrec_ratRepLe.comp (Primrec.const (ratToRatRep (r0 / 2))) hsq
      have hdel := Primrec.ite (Primrec.eq.comp hcond (Primrec.const true))
        (Primrec.const (ratToRatRep (r0 / 2))) hsq
      exact primrec_encodeRatRep.comp (primrec_ratRepSub.comp (Primrec.const (ratToRatRep r0)) hdel)
    have hcomp_rep : Computable (fun e => encodeRatRep (repFn e)) := hrep_prim.to_comp.comp hlf
    refine hcomp_rep.of_eq (fun e => ?_)
    have hlf_eq : (decodeRatRep (encodeRat (permTestLF (hS.compile e) D r0))).getD (false, 1, 1) =
        ratToRatRep (permTestLF (hS.compile e) D r0) := by
      rw [decodeRatRep_encodeRat]; rfl
    have hval : ratRepToRat (repFn e) = condStrictRt hS D r0 e := by
      dsimp [repFn]; rw [hlf_eq]
      have hle_iff := ratRepLe_iff (ratToRatRep (r0 / 2))
        (ratRepDiv (ratRepPow (ratRepDiv (ratToRatRep hS.gap)
          (ratToRatRep (permTestLF (hS.compile e) D r0))) 2) (false, 2, 1))
      rw [ratRepToRat_ratToRatRep, ratRepToRat_div, ratRepToRat_pow, ratRepToRat_div,
        ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep] at hle_iff
      have h2 : ratRepToRat (false, 2, 1) = 2 := by simp [ratRepToRat]
      rw [h2] at hle_iff
      rw [ratRepToRat_sub, ratRepToRat_ratToRatRep]
      unfold condStrictRt condStrictDelta
      split_ifs with hc
      · rw [ratRepToRat_ratToRatRep, min_eq_left (hle_iff.mp hc)]
      · have hgt : ((hS.gap / permTestLF (hS.compile e) D r0) ^ 2) / 2 < r0 / 2 :=
          lt_of_not_ge (fun hle => hc (hle_iff.mpr hle))
        rw [ratRepToRat_div, ratRepToRat_pow, ratRepToRat_div, ratRepToRat_ratToRatRep,
          ratRepToRat_ratToRatRep, h2, min_eq_right hgt.le]
    have hcan : ratRepCanonical (repFn e) = true := ch04_ratRepCanonical_sub _ _
    rw [← encodeRat_ratRepToRat_of_canonical hcan, hval]
  exact permTestToLossTable_computable D r0 (condStrictRt hS D r0) hrt_comp
    hS.compile hS.compile_comp

/-- §7.1 `Mathlib` instance reducing `Halts` to `LossTableFixedLt D r0`. -/
theorem strict_cut_Sigma01_hard_mathlib_cond (hS : BCVIIPromise mathlibComputableModel)
    (D r0 : ℚ) (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) :
    ManyOneReducible mathlibComputableModel mathlibComputableModel.Halts
      (LossTableFixedLt D r0 hD0.le) := by
  refine ⟨fun e => encodeLossTable (permTestToLossTable (hS.compile e) D r0
      (condStrictRt hS D r0 e)), condStrictTable_computable hS D r0, fun e => ?_⟩
  have hd := condStrictDelta_bounds hS D r0 hr0 e
  have hrt1 : r0 / 2 ≤ condStrictRt hS D r0 e := by unfold condStrictRt; linarith [hd.2]
  have hrt2 : condStrictRt hS D r0 e ≤ r0 := by unfold condStrictRt; linarith [hd.1]
  have hgt := permTest_gap_transfer (hS.compile e) hD0 hD1 hr0 hrt1 hrt2 hS.gap_bounds.1
  constructor
  · intro he
    refine ⟨permTestToLossTable (hS.compile e) D r0 (condStrictRt hS D r0 e), rfl, ?_⟩
    rw [hgt.1 (testValue_eq_one_of_exists_perfect (hS.yes_perfect e he))]
    exact_mod_cast (show condStrictRt hS D r0 e < r0 by unfold condStrictRt; linarith [hd.1])
  · rintro ⟨T, hT, hlt⟩
    have hTeq : T = permTestToLossTable (hS.compile e) D r0 (condStrictRt hS D r0 e) :=
      encodeLossTable_injective hT.symm
    subst hTeq
    by_contra hnh
    have hsound := hgt.2 (hS.no_sound e hnh)
    have hmin : 2 * condStrictDelta hS D r0 e ≤
        (hS.gap / permTestLF (hS.compile e) D r0) ^ 2 := by
      have hm : condStrictDelta hS D r0 e ≤
          ((hS.gap / permTestLF (hS.compile e) D r0) ^ 2) / 2 := min_le_right _ _
      linarith
    have h2R : 2 * (condStrictDelta hS D r0 e : ℝ) ≤
        ((hS.gap : ℝ) / (permTestLF (hS.compile e) D r0 : ℝ)) ^ 2 := by
      have h' := Rat.cast_le (K := ℝ).mpr hmin
      push_cast at h'
      exact h'
    have hrtR : (condStrictRt hS D r0 e : ℝ) = (r0 : ℝ) - (condStrictDelta hS D r0 e : ℝ) := by
      unfold condStrictRt; push_cast; rfl
    have hdR : (0 : ℝ) < (condStrictDelta hS D r0 e : ℝ) := by exact_mod_cast hd.1
    linarith

/-- §7.1 Complement cutpoint `Π⁰₁`-hardness conditional on `hS : BCVIIPromise C`. -/
theorem complement_cut_Pi01_hard_cond (C : ComputableModel) (hS : BCVIIPromise C)
    (D r0 : ℚ) (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) :
    ManyOneReducible C (fun e => ¬ C.Halts e)
      (fun e => (r0 : ℝ) ≤ R_J (permTestToLossTable (hS.compile e) D r0
        (condStrictRt hS D r0 e)) D hD0.le) := by
  obtain ⟨f, hf_comp, hf_spec⟩ := strict_cut_Sigma01_hard_cond C hS D r0 hD0 hD1 hr0
  refine ⟨f, hf_comp, fun e => ?_⟩
  dsimp only [id]
  rw [hf_spec e, not_lt]

/-- §7.1 `Mathlib` instance reducing `¬ Halts` to `LossTableFixedGe D r0`. -/
theorem complement_cut_Pi01_hard_mathlib_cond (hS : BCVIIPromise mathlibComputableModel)
    (D r0 : ℚ) (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) :
    ManyOneReducible mathlibComputableModel (fun e => ¬ mathlibComputableModel.Halts e)
      (LossTableFixedGe D r0 hD0.le) := by
  refine ⟨fun e => encodeLossTable (permTestToLossTable (hS.compile e) D r0
      (condStrictRt hS D r0 e)), condStrictTable_computable hS D r0, fun e => ?_⟩
  have hd := condStrictDelta_bounds hS D r0 hr0 e
  have hrt1 : r0 / 2 ≤ condStrictRt hS D r0 e := by unfold condStrictRt; linarith [hd.2]
  have hrt2 : condStrictRt hS D r0 e ≤ r0 := by unfold condStrictRt; linarith [hd.1]
  have hgt := permTest_gap_transfer (hS.compile e) hD0 hD1 hr0 hrt1 hrt2 hS.gap_bounds.1
  constructor
  · intro hnh
    refine ⟨permTestToLossTable (hS.compile e) D r0 (condStrictRt hS D r0 e), rfl, ?_⟩
    have hsound := hgt.2 (hS.no_sound e hnh)
    have h2 : 2 * condStrictDelta hS D r0 e ≤
        (hS.gap / permTestLF (hS.compile e) D r0) ^ 2 := by
      have hm : condStrictDelta hS D r0 e ≤
          ((hS.gap / permTestLF (hS.compile e) D r0) ^ 2) / 2 := min_le_right _ _
      linarith
    have h2R : 2 * (condStrictDelta hS D r0 e : ℝ) ≤
        ((hS.gap : ℝ) / (permTestLF (hS.compile e) D r0 : ℝ)) ^ 2 := by
      have h' := Rat.cast_le (K := ℝ).mpr h2
      push_cast at h'
      exact h'
    have hrtR : (condStrictRt hS D r0 e : ℝ) = (r0 : ℝ) - (condStrictDelta hS D r0 e : ℝ) := by
      unfold condStrictRt; push_cast; rfl
    have hdR : (0 : ℝ) < (condStrictDelta hS D r0 e : ℝ) := by exact_mod_cast hd.1
    linarith
  · rintro ⟨T, hT, hge⟩ hH
    have hTeq : T = permTestToLossTable (hS.compile e) D r0 (condStrictRt hS D r0 e) :=
      encodeLossTable_injective hT.symm
    subst hTeq
    rw [hgt.1 (testValue_eq_one_of_exists_perfect (hS.yes_perfect e hH))] at hge
    have hlt : (condStrictRt hS D r0 e : ℝ) < (r0 : ℝ) := by
      exact_mod_cast (show condStrictRt hS D r0 e < r0 by unfold condStrictRt; linarith [hd.1])
    linarith

/-- Computable amplification blocklength `b(x) : ℕ+` satisfying `b(x) * Δ(x) > 2 * e`. -/
noncomputable def condAmpBlock {C : ComputableModel} (hS : BCVIIPromise C)
    (D r0 e : ℚ) (x : ℕ) : ℕ+ :=
  let Δ := (hS.gap / permTestLF (hS.compile x) D r0) ^ 2
  let q := 2 * e / Δ
  ⟨q.num.natAbs / q.den + 1, Nat.succ_pos _⟩

/-- Parallel-amplified table `parallelProduct (permTestToLossTable (hS.compile x) D r0 r0) b`. -/
noncomputable def condAmpTable {C : ComputableModel} (hS : BCVIIPromise C)
    (D r0 e : ℚ) (x : ℕ) : LossTable :=
  parallelProduct (permTestToLossTable (hS.compile x) D r0 r0) (condAmpBlock hS D r0 e x)

/-- Primitive-recursive code transformer for variable-exponent `parallelProduct`. -/
def parallelProductCode (tCode m : ℕ) : ℕ :=
  if m = 0 then 0 else
  match decodeLossTableData tCode with
  | none => 0
  | some d =>
    let X := d.1
    let Q := d.2.1
    let A := d.2.2.1
    let Xm := X ^ m
    let Qm := Q ^ m
    let Am := A ^ m
    let entries := (List.range (Xm * Qm * Am)).map (fun idx =>
      let x := idx / (Qm * Am)
      let rem := idx % (Qm * Am)
      let q := rem / Am
      let a := rem % Am
      let s := ratSumRange m (fun j =>
        tableDataCost d (digitAt X x j) (digitAt Q q j) (digitAt A a j))
      encodeRatRep (ratRepDiv s (false, m, 1)))
    Nat.pair Xm (Nat.pair Qm (Nat.pair Am (encodeNatList entries)))

private def ppCoord (d : LossTableData) (m idx : ℕ) : ℕ × ℕ × ℕ :=
  let Qm := d.2.1 ^ m
  let Am := d.2.2.1 ^ m
  let rem := idx % (Qm * Am)
  (idx / (Qm * Am), rem / Am, rem % Am)

private lemma primrec_ppCoord :
    Primrec (fun z : (LossTableData × ℕ) × ℕ => ppCoord z.1.1 z.1.2 z.2) := by
  have hdQ : Primrec (fun z : (LossTableData × ℕ) × ℕ => z.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hdA : Primrec (fun z : (LossTableData × ℕ) × ℕ => z.1.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have pm : Primrec (fun z : (LossTableData × ℕ) × ℕ => z.1.2) :=
    Primrec.snd.comp Primrec.fst
  have qQm : Primrec (fun z : (LossTableData × ℕ) × ℕ => z.1.1.2.1 ^ z.1.2) :=
    primrec_nat_pow.comp hdQ pm
  have qAm : Primrec (fun z : (LossTableData × ℕ) × ℕ => z.1.1.2.2.1 ^ z.1.2) :=
    primrec_nat_pow.comp hdA pm
  have qQA : Primrec (fun z : (LossTableData × ℕ) × ℕ =>
      z.1.1.2.1 ^ z.1.2 * z.1.1.2.2.1 ^ z.1.2) :=
    Primrec.nat_mul.comp qQm qAm
  have qx : Primrec (fun z : (LossTableData × ℕ) × ℕ =>
      z.2 / (z.1.1.2.1 ^ z.1.2 * z.1.1.2.2.1 ^ z.1.2)) :=
    Primrec.nat_div.comp Primrec.snd qQA
  have qrem : Primrec (fun z : (LossTableData × ℕ) × ℕ =>
      z.2 % (z.1.1.2.1 ^ z.1.2 * z.1.1.2.2.1 ^ z.1.2)) :=
    Primrec.nat_mod.comp Primrec.snd qQA
  have qq : Primrec (fun z : (LossTableData × ℕ) × ℕ =>
      (z.2 % (z.1.1.2.1 ^ z.1.2 * z.1.1.2.2.1 ^ z.1.2)) / (z.1.1.2.2.1 ^ z.1.2)) :=
    Primrec.nat_div.comp qrem qAm
  have qa : Primrec (fun z : (LossTableData × ℕ) × ℕ =>
      (z.2 % (z.1.1.2.1 ^ z.1.2 * z.1.1.2.2.1 ^ z.1.2)) % (z.1.1.2.2.1 ^ z.1.2)) :=
    Primrec.nat_mod.comp qrem qAm
  exact (Primrec.pair qx (Primrec.pair qq qa)).of_eq (fun z => by
    dsimp only [ppCoord]; rfl)

private def ppCell (d : LossTableData) (m x q a : ℕ) : ℕ :=
  let s := ratSumRange m (fun j =>
    tableDataCost d (digitAt d.1 x j) (digitAt d.2.1 q j) (digitAt d.2.2.1 a j))
  encodeRatRep (ratRepDiv s (false, m, 1))

private lemma primrec_ppCell :
    Primrec (fun v : LossTableData × ℕ × (ℕ × ℕ × ℕ) =>
      ppCell v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2) := by
  let V := LossTableData × ℕ × (ℕ × ℕ × ℕ)
  have vd : Primrec (fun v : V => v.1) := Primrec.fst
  have vm : Primrec (fun v : V => v.2.1) := Primrec.fst.comp Primrec.snd
  have vx : Primrec (fun v : V => v.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have vq : Primrec (fun v : V => v.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have va : Primrec (fun v : V => v.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have vdX : Primrec (fun v : V => v.1.1) := Primrec.fst.comp vd
  have vdQ : Primrec (fun v : V => v.1.2.1) := Primrec.fst.comp (Primrec.snd.comp vd)
  have vdA : Primrec (fun v : V => v.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp vd))
  have hterm : Primrec₂ (fun (v : V) (j : ℕ) =>
      tableDataCost v.1 (digitAt v.1.1 v.2.2.1 j)
        (digitAt v.1.2.1 v.2.2.2.1 j) (digitAt v.1.2.2.1 v.2.2.2.2 j)) := by
    refine Primrec₂.mk ?_
    have u1 : Primrec (fun u : V × ℕ => u.1) := Primrec.fst
    have uj : Primrec (fun u : V × ℕ => u.2) := Primrec.snd
    have ux : Primrec (fun u : V × ℕ => digitAt u.1.1.1 u.1.2.2.1 u.2) :=
      primrec_digitAt.comp (Primrec.pair (vdX.comp u1) (Primrec.pair (vx.comp u1) uj))
    have uq : Primrec (fun u : V × ℕ => digitAt u.1.1.2.1 u.1.2.2.2.1 u.2) :=
      primrec_digitAt.comp (Primrec.pair (vdQ.comp u1) (Primrec.pair (vq.comp u1) uj))
    have ua : Primrec (fun u : V × ℕ => digitAt u.1.1.2.2.1 u.1.2.2.2.2 u.2) :=
      primrec_digitAt.comp (Primrec.pair (vdA.comp u1) (Primrec.pair (va.comp u1) uj))
    exact primrec_tableDataCost.comp
      (Primrec.pair (vd.comp u1) (Primrec.pair ux (Primrec.pair uq ua)))
  have hs : Primrec (fun v : V => ratSumRange v.2.1 (fun j =>
      tableDataCost v.1 (digitAt v.1.1 v.2.2.1 j)
        (digitAt v.1.2.1 v.2.2.2.1 j) (digitAt v.1.2.2.1 v.2.2.2.2 j))) :=
    primrec_ratSumRange vm hterm
  have hden : Primrec (fun v : V => (false, v.2.1, 1)) :=
    Primrec.pair (Primrec.const false) (Primrec.pair vm (Primrec.const 1))
  exact (primrec_encodeRatRep.comp (primrec_ratRepDiv.comp hs hden)).of_eq (fun _ => rfl)

private lemma primrec_parallelProductEntry :
    Primrec₂ (fun (p : LossTableData × ℕ) (idx : ℕ) =>
      let d := p.1
      let m := p.2
      let Qm := d.2.1 ^ m
      let Am := d.2.2.1 ^ m
      let x := idx / (Qm * Am)
      let rem := idx % (Qm * Am)
      let q := rem / Am
      let a := rem % Am
      let s := ratSumRange m (fun j =>
        tableDataCost d (digitAt d.1 x j) (digitAt d.2.1 q j) (digitAt d.2.2.1 a j))
      encodeRatRep (ratRepDiv s (false, m, 1))) := by
  have hcomb : Primrec (fun z : (LossTableData × ℕ) × ℕ =>
      ppCell z.1.1 z.1.2 (ppCoord z.1.1 z.1.2 z.2).1
        (ppCoord z.1.1 z.1.2 z.2).2.1 (ppCoord z.1.1 z.1.2 z.2).2.2) :=
    primrec_ppCell.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) primrec_ppCoord))
  exact Primrec₂.mk (hcomb.of_eq (fun z => by dsimp only [ppCell, ppCoord]; rfl))

private lemma primrec_parallelProductCode :
    Primrec (fun p : ℕ × ℕ => parallelProductCode p.1 p.2) := by
  have hstep : Primrec (fun p : LossTableData × ℕ =>
      let d := p.1
      let m := p.2
      let Xm := d.1 ^ m
      let Qm := d.2.1 ^ m
      let Am := d.2.2.1 ^ m
      let entries := (List.range (Xm * Qm * Am)).map (fun idx =>
        let x := idx / (Qm * Am)
        let rem := idx % (Qm * Am)
        let q := rem / Am
        let a := rem % Am
        let s := ratSumRange m (fun j =>
          tableDataCost d (digitAt d.1 x j) (digitAt d.2.1 q j) (digitAt d.2.2.1 a j))
        encodeRatRep (ratRepDiv s (false, m, 1)))
      Nat.pair Xm (Nat.pair Qm (Nat.pair Am (encodeNatList entries)))) := by
    have pd : Primrec (fun p : LossTableData × ℕ => p.1) := Primrec.fst
    have pm : Primrec (fun p : LossTableData × ℕ => p.2) := Primrec.snd
    have hdX : Primrec (fun p : LossTableData × ℕ => p.1.1) := Primrec.fst.comp pd
    have hdQ : Primrec (fun p : LossTableData × ℕ => p.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp pd)
    have hdA : Primrec (fun p : LossTableData × ℕ => p.1.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp pd))
    have hXm := primrec_nat_pow.comp hdX pm
    have hQm := primrec_nat_pow.comp hdQ pm
    have hAm := primrec_nat_pow.comp hdA pm
    have hlen := Primrec.nat_mul.comp (Primrec.nat_mul.comp hXm hQm) hAm
    have hentries := Primrec.list_map (Primrec.list_range.comp hlen) primrec_parallelProductEntry
    exact Primrec₂.natPair.comp hXm (Primrec₂.natPair.comp hQm
      (Primrec₂.natPair.comp hAm (primrec_encodeNatList.comp hentries)))
  have hdec := Primrec.option_casesOn (primrec_decodeLossTableData.comp Primrec.fst)
    (Primrec.const 0)
    (Primrec.to₂ (hstep.comp (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst))))
  have hcond := Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 0) hdec
  refine hcond.of_eq (fun p => ?_)
  dsimp [parallelProductCode]
  cases p.2 with
  | zero => simp
  | succ _ =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    cases decodeLossTableData p.1 <;> rfl

private lemma parallelProductCode_eq (T : LossTable) (m : ℕ+) :
    parallelProductCode (encodeLossTable T) m.1 = encodeLossTable (parallelProduct T m) := by
  obtain ⟨rs, hdec, _, hcost⟩ := decodeLossTableData_encodeLossTable T
  have hm0 : m.1 ≠ 0 := m.2.ne'
  dsimp [parallelProductCode]
  simp only [hm0, ↓reduceIte, hdec]
  let P := parallelProduct T m
  have hlen_rhs :
      (((List.finRange P.X).map fun x =>
        ((List.finRange P.Q).map fun q =>
          (List.finRange P.A).map fun a =>
            encodeRat (P.c x q a)).foldr (· ++ ·) []).foldr (· ++ ·) []).length =
        P.X * P.Q * P.A := by
    rw [flatten_map_finRange_length P.X _ (P.Q * P.A)
      (fun _ => flatten_map_finRange_length P.Q _ P.A (fun _ => by simp))]
    ring
  have hL : (List.range ((T.X ^ m.1) * (T.Q ^ m.1) * (T.A ^ m.1))).map (fun idx =>
      let x := idx / ((T.Q ^ m.1) * (T.A ^ m.1))
      let rem := idx % ((T.Q ^ m.1) * (T.A ^ m.1))
      let q := rem / (T.A ^ m.1)
      let a := rem % (T.A ^ m.1)
      let s := ratSumRange m.1 (fun j =>
        tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X x j) (digitAt T.Q q j) (digitAt T.A a j))
      encodeRatRep (ratRepDiv s (false, m.1, 1))) =
      ((List.finRange P.X).map fun x =>
        ((List.finRange P.Q).map fun q =>
          (List.finRange P.A).map fun a =>
            encodeRat (P.c x q a)).foldr (· ++ ·) []).foldr (· ++ ·) [] := by
    refine List.ext_getElem ?_ ?_
    · rw [List.length_map, List.length_range, hlen_rhs]; rfl
    · intro idx h1 h2
      rw [List.length_map, List.length_range] at h1
      have hQA_pos : 0 < T.Q ^ m.1 * T.A ^ m.1 := Nat.mul_pos (pow_pos T.hQ m.1) (pow_pos T.hA m.1)
      have hA_pos : 0 < T.A ^ m.1 := pow_pos T.hA m.1
      let x := idx / (T.Q ^ m.1 * T.A ^ m.1)
      let rem := idx % (T.Q ^ m.1 * T.A ^ m.1)
      let q := rem / (T.A ^ m.1)
      let a := rem % (T.A ^ m.1)
      have hx_lt : x < P.X := Nat.div_lt_of_lt_mul
        (by rw [Nat.mul_comm (T.Q ^ m.1 * T.A ^ m.1), ← Nat.mul_assoc]; exact h1)
      have hrem_lt : rem < T.Q ^ m.1 * T.A ^ m.1 := Nat.mod_lt _ hQA_pos
      have hq_lt : q < P.Q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrem_lt)
      have ha_lt : a < P.A := Nat.mod_lt _ hA_pos
      have hidx_eq : (x * P.Q + q) * P.A + a = idx := by
        have h1' := Nat.div_add_mod idx (T.Q ^ m.1 * T.A ^ m.1)
        have h2' := Nat.div_add_mod rem (T.A ^ m.1)
        dsimp [P, parallelProduct, x, rem, q, a] at *
        nlinarith
      have hget_rhs := encodeLossTable_entries_get P ⟨x, hx_lt⟩ ⟨q, hq_lt⟩ ⟨a, ha_lt⟩
      rw [hidx_eq] at hget_rhs
      have hget_rhs' :
          (((List.finRange P.X).map fun x' =>
            ((List.finRange P.Q).map fun q' =>
              (List.finRange P.A).map fun a' =>
                encodeRat (P.c x' q' a')).foldr (· ++ ·) []).foldr (· ++ ·) [])[idx] =
            encodeRat (P.c ⟨x, hx_lt⟩ ⟨q, hq_lt⟩ ⟨a, ha_lt⟩) := by
        dsimp only at hget_rhs
        rw [List.getElem?_eq_getElem h2] at hget_rhs
        exact Option.some.inj hget_rhs
      rw [hget_rhs']
      have hget_lhs :
          ((List.range (T.X ^ m.1 * T.Q ^ m.1 * T.A ^ m.1)).map (fun idx' =>
            let x' := idx' / (T.Q ^ m.1 * T.A ^ m.1)
            let rem' := idx' % (T.Q ^ m.1 * T.A ^ m.1)
            let q' := rem' / (T.A ^ m.1)
            let a' := rem' % (T.A ^ m.1)
            let s := ratSumRange m.1 (fun j =>
              tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X x' j) (digitAt T.Q q' j)
                (digitAt T.A a' j))
            encodeRatRep (ratRepDiv s (false, m.1, 1))))[idx] =
          encodeRatRep (ratRepDiv (ratSumRange m.1 (fun j =>
            tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X x j) (digitAt T.Q q j)
              (digitAt T.A a j))) (false, m.1, 1)) := by
        simp only [List.getElem_map, List.getElem_range]
        rfl
      rw [hget_lhs]
      let r := ratRepDiv (ratSumRange m.1 (fun j =>
        tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X x j) (digitAt T.Q q j)
          (digitAt T.A a j))) (false, m.1, 1)
      have hr_can : ratRepCanonical r = true := ch04_ratRepCanonical_div _ _
      have hr_eq : ratRepToRat r = P.c ⟨x, hx_lt⟩ ⟨q, hq_lt⟩ ⟨a, ha_lt⟩ := by
        dsimp [r]
        rw [ratRepToRat_div, ratRepToRat_ratSumRange]
        have hm_rat : ratRepToRat (false, m.1, 1) = (m.1 : ℚ) := by simp [ratRepToRat]
        rw [hm_rat]
        dsimp [P, parallelProduct]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hx' : (⟨digitAt T.X x j.1, digitAt_lt T.hX x j.1⟩ : Fin T.X) =
            natToTuple T.hX m.1 x j := rfl
        have hq' : (⟨digitAt T.Q q j.1, digitAt_lt T.hQ q j.1⟩ : Fin T.Q) =
            natToTuple T.hQ m.1 q j := rfl
        have ha' : (⟨digitAt T.A a j.1, digitAt_lt T.hA a j.1⟩ : Fin T.A) =
            natToTuple T.hA m.1 a j := rfl
        rw [← hx', ← hq', ← ha']
        exact hcost ⟨digitAt T.X x j.1, digitAt_lt T.hX x j.1⟩
          ⟨digitAt T.Q q j.1, digitAt_lt T.hQ q j.1⟩
          ⟨digitAt T.A a j.1, digitAt_lt T.hA a j.1⟩
      rw [encodeRat_eq_encodeRatRep, ← hr_eq, ratToRatRep_ratRepToRat_of_canonical r hr_can]
  dsimp [encodeLossTable]
  rw [← hL]
  rfl

/-- §7.2 Theorem B (structural gap amplification + `0'` degree) conditional on `hS`. -/
theorem approx_degree_0prime_cond (C : ComputableModel) (hS : BCVIIPromise C)
    (D r0 e : ℚ) (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) (he : 0 < e) :
    (∀ x : ℕ,
      2 * (e : ℝ) <
        ((condAmpBlock hS D r0 e x).1 : ℝ) *
          (((hS.gap / permTestLF (hS.compile x) D r0) ^ 2 : ℚ) : ℝ) ∧
      (C.Halts x →
        R_J (condAmpTable hS D r0 e x) D hD0.le =
          ((condAmpBlock hS D r0 e x).1 : ℝ) * (r0 : ℝ)) ∧
      (¬ C.Halts x →
        ((condAmpBlock hS D r0 e x).1 : ℝ) * (r0 : ℝ) + 2 * (e : ℝ) <
          R_J (condAmpTable hS D r0 e x) D hD0.le)) ∧
    (∀ (q : LossTable → ℚ),
      (∀ L : LossTable, |(q L : ℝ) - R_J L D hD0.le| ≤ (e : ℝ)) →
      (∀ x : ℕ, C.Halts x ↔
        q (condAmpTable hS D r0 e x) ≤ ((condAmpBlock hS D r0 e x).1 : ℚ) * r0 + e) ∧
      ¬ C.ComputablePred1 (fun x =>
        decide (q (condAmpTable hS D r0 e x) ≤
          ((condAmpBlock hS D r0 e x).1 : ℚ) * r0 + e))) := by
  have hmain : ∀ x : ℕ,
      2 * (e : ℝ) <
        ((condAmpBlock hS D r0 e x).1 : ℝ) *
          (((hS.gap / permTestLF (hS.compile x) D r0) ^ 2 : ℚ) : ℝ) ∧
      (C.Halts x →
        R_J (condAmpTable hS D r0 e x) D hD0.le =
          ((condAmpBlock hS D r0 e x).1 : ℝ) * (r0 : ℝ)) ∧
      (¬ C.Halts x →
        ((condAmpBlock hS D r0 e x).1 : ℝ) * (r0 : ℝ) + 2 * (e : ℝ) <
          R_J (condAmpTable hS D r0 e x) D hD0.le) := by
    intro x
    have hLF : 0 < permTestLF (hS.compile x) D r0 := permTestLF_pos _ _ _
    let Δ : ℚ := (hS.gap / permTestLF (hS.compile x) D r0) ^ 2
    have hΔ : 0 < Δ := sq_pos_of_pos (div_pos hS.gap_bounds.1 hLF)
    let q : ℚ := 2 * e / Δ
    have hq_pos : 0 < q := div_pos (mul_pos (by norm_num) he) hΔ
    have hnum_eq : (q.num.natAbs : ℤ) = q.num :=
      Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq_pos.le)
    have hq_eq : q = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
      rw [← Int.cast_natCast, hnum_eq, Rat.num_div_den]
    have hdiv_lt : q.num.natAbs < (q.num.natAbs / q.den + 1) * q.den := by
      have hdm := Nat.div_add_mod q.num.natAbs q.den
      have hmod := Nat.mod_lt q.num.natAbs q.den_pos
      nlinarith
    have hden_posQ : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
    have hlt_bQ : q < ((condAmpBlock hS D r0 e x).1 : ℚ) := by
      change q < ((q.num.natAbs / q.den + 1 : ℕ) : ℚ)
      conv_lhs => rw [hq_eq]
      rw [div_lt_iff₀ hden_posQ]
      exact_mod_cast hdiv_lt
    have hlt_bR : (2 * (e : ℝ)) / (Δ : ℝ) < ((condAmpBlock hS D r0 e x).1 : ℝ) := by
      exact_mod_cast hlt_bQ
    have hΔR : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
    have hmargin : 2 * (e : ℝ) < ((condAmpBlock hS D r0 e x).1 : ℝ) * (Δ : ℝ) :=
      (div_lt_iff₀ hΔR).mp hlt_bR
    have hgt := permTest_gap_transfer (hS.compile x) hD0 hD1 hr0 (by linarith) le_rfl
      hS.gap_bounds.1
    have hscale := parallel_product_rate_scaling
      (permTestToLossTable (hS.compile x) D r0 r0) (condAmpBlock hS D r0 e x) D hD0.le
    refine ⟨hmargin, ?_, ?_⟩
    · intro hx
      have htv := testValue_eq_one_of_exists_perfect (hS.yes_perfect x hx)
      dsimp [condAmpTable]
      rw [hscale, hgt.1 htv]
    · intro hnx
      have hsound := hgt.2 (hS.no_sound x hnx)
      have hb_nn : (0 : ℝ) ≤ ((condAmpBlock hS D r0 e x).1 : ℝ) := Nat.cast_nonneg _
      have hm := mul_le_mul_of_nonneg_left hsound hb_nn
      dsimp [condAmpTable]
      rw [hscale]
      have hmul_eq : ((condAmpBlock hS D r0 e x).1 : ℝ) *
          ((r0 : ℝ) + ((hS.gap : ℝ) / (permTestLF (hS.compile x) D r0 : ℝ)) ^ 2) =
          ((condAmpBlock hS D r0 e x).1 : ℝ) * (r0 : ℝ) +
          ((condAmpBlock hS D r0 e x).1 : ℝ) * (Δ : ℝ) := by
        dsimp [Δ]; push_cast; ring
      rw [hmul_eq] at hm
      linarith
  refine ⟨hmain, fun q hq => ?_⟩
  have heqv : ∀ x : ℕ, C.Halts x ↔
      q (condAmpTable hS D r0 e x) ≤ ((condAmpBlock hS D r0 e x).1 : ℚ) * r0 + e := by
    intro x
    obtain ⟨hmarg, hyes, hno⟩ := hmain x
    have hacc := abs_sub_le_iff.mp (hq (condAmpTable hS D r0 e x))
    constructor
    · intro hx
      have hR := hyes hx
      have hleR : (q (condAmpTable hS D r0 e x) : ℝ) ≤
          (((condAmpBlock hS D r0 e x).1 : ℚ) * r0 + e : ℚ) := by
        push_cast; linarith
      exact_mod_cast hleR
    · intro hleQ
      by_contra hnx
      have hgt := hno hnx
      have hleR : (q (condAmpTable hS D r0 e x) : ℝ) ≤
          ((condAmpBlock hS D r0 e x).1 : ℝ) * (r0 : ℝ) + (e : ℝ) := by exact_mod_cast hleQ
      linarith
  refine ⟨heqv, fun hcomp => C.halts_undecidable ⟨_, hcomp, fun x => ?_⟩⟩
  rw [decide_eq_true_eq, ← heqv x]

private lemma condAmpBlock_computable (hS : BCVIIPromise mathlibComputableModel)
    (D r0 e : ℚ) (he : 0 < e) :
    Computable (fun x => (condAmpBlock hS D r0 e x).1) := by
  have hlf := permTestLF_computable D r0 hS.compile hS.compile_comp
  let repFn : ℕ → ℕ := fun n =>
    let lfRep := (decodeRatRep n).getD (false, 1, 1)
    let ΔRep := ratRepPow (ratRepDiv (ratToRatRep hS.gap) lfRep) 2
    let qRep := ratRepDiv (ratToRatRep (2 * e)) ΔRep
    qRep.2.1 / qRep.2.2 + 1
  have hrep_prim : Primrec repFn := by
    have hlfR := Primrec.option_getD.comp primrec_decodeRatRep (Primrec.const (false, 1, 1))
    have hΔ := primrec_ratRepPow.comp (primrec_ratRepDiv.comp
      (Primrec.const (ratToRatRep hS.gap)) hlfR) (Primrec.const 2)
    have hq := primrec_ratRepDiv.comp (Primrec.const (ratToRatRep (2 * e))) hΔ
    exact Primrec.succ.comp (Primrec.nat_div.comp (Primrec.fst.comp (Primrec.snd.comp hq))
      (Primrec.snd.comp (Primrec.snd.comp hq)))
  refine (hrep_prim.to_comp.comp hlf).of_eq (fun x => ?_)
  have hlf_eq : (decodeRatRep (encodeRat (permTestLF (hS.compile x) D r0))).getD (false, 1, 1) =
      ratToRatRep (permTestLF (hS.compile x) D r0) := by rw [decodeRatRep_encodeRat]; rfl
  dsimp [repFn]; rw [hlf_eq]
  have hLF := permTestLF_pos (hS.compile x) D r0
  let Δ := (hS.gap / permTestLF (hS.compile x) D r0) ^ 2
  let q := 2 * e / Δ
  have hΔ : 0 < Δ := sq_pos_of_pos (div_pos hS.gap_bounds.1 hLF)
  have hq_pos : 0 < q := div_pos (mul_pos (by norm_num) he) hΔ
  let qRep := ratRepDiv (ratToRatRep (2 * e))
    (ratRepPow (ratRepDiv (ratToRatRep hS.gap)
      (ratToRatRep (permTestLF (hS.compile x) D r0))) 2)
  have hqRep_eq : ratRepToRat qRep = q := by
    dsimp [qRep, q, Δ]
    rw [ratRepToRat_div, ratRepToRat_pow, ratRepToRat_div, ratRepToRat_ratToRatRep,
      ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep]
  have hqRep_can : ratRepCanonical qRep = true := ch04_ratRepCanonical_div _ _
  have hnorm := ratToRatRep_ratRepToRat_of_canonical qRep hqRep_can
  rw [hqRep_eq] at hnorm
  have hrep_eq : qRep = ratToRatRep q := hnorm.symm
  change qRep.2.1 / qRep.2.2 + 1 = q.num.natAbs / q.den + 1
  rw [hrep_eq]
  rfl

private lemma condAmpTable_computable (hS : BCVIIPromise mathlibComputableModel)
    (D r0 e : ℚ) (he : 0 < e) :
    Computable (fun x => encodeLossTable (condAmpTable hS D r0 e x)) := by
  have hb_comp := condAmpBlock_computable hS D r0 e he
  have hbase_comp := permTestToLossTable_computable_const D r0 r0 hS.compile hS.compile_comp
  refine ((primrec_parallelProductCode.to_comp.comp (hbase_comp.pair hb_comp))).of_eq (fun x => ?_)
  have hpp := parallelProductCode_eq (permTestToLossTable (hS.compile x) D r0 r0)
    (condAmpBlock hS D r0 e x)
  dsimp only [condAmpTable]
  exact hpp

/-- §7.2 `Mathlib` impossibility: no total computable `e`-accurate rational approximator. -/
theorem approx_degree_0prime_mathlib_cond (hS : BCVIIPromise mathlibComputableModel)
    (D r0 e : ℚ) (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) (he : 0 < e) :
    ¬ ∃ approx : ℕ → ℕ, Computable approx ∧
      ∀ L : LossTable, ∃ q : ℚ, approx (encodeLossTable L) = encodeRat q ∧
        |(q : ℝ) - R_J L D hD0.le| ≤ (e : ℝ) := by
  rintro ⟨approx, happrox_comp, happrox_spec⟩
  have hb_comp := condAmpBlock_computable hS D r0 e he
  have htab_comp := condAmpTable_computable hS D r0 e he
  let decPred : ℕ → Bool := fun x =>
    match decodeRatRep (approx (encodeLossTable (condAmpTable hS D r0 e x))) with
    | some qRep =>
      let bNat := (condAmpBlock hS D r0 e x).1
      let rhs := ratRepAdd (ratRepMul (false, bNat, 1) (ratToRatRep r0)) (ratToRatRep e)
      ratRepLe qRep rhs
    | none => false
  have hdec_comp : mathlibComputableModel.ComputablePred1 decPred := by
    have hopt := (primrec_decodeRatRep.to_comp.comp (happrox_comp.comp htab_comp))
    have hstep : Primrec (fun p : ℕ × RatRep =>
        ratRepLe p.2
          (ratRepAdd (ratRepMul (false, p.1, 1) (ratToRatRep r0)) (ratToRatRep e))) := by
      have pb : Primrec (fun p : ℕ × RatRep => p.1) := Primrec.fst
      have pq : Primrec (fun p : ℕ × RatRep => p.2) := Primrec.snd
      have hrhs := primrec_ratRepAdd.comp (primrec_ratRepMul.comp
        (Primrec.pair (Primrec.const false) (Primrec.pair pb (Primrec.const 1)))
        (Primrec.const (ratToRatRep r0))) (Primrec.const (ratToRatRep e))
      exact primrec_ratRepLe.comp pq hrhs
    have hstep_comp : Computable (fun p : ℕ × RatRep =>
        ratRepLe p.2
          (ratRepAdd (ratRepMul (false, (condAmpBlock hS D r0 e p.1).1, 1) (ratToRatRep r0))
            (ratToRatRep e))) :=
      Computable.comp hstep.to_comp
        (Computable.pair (Computable.comp hb_comp Primrec.fst.to_comp) Computable.snd)
    have hfn := Computable.option_casesOn hopt (Computable.const false)
      (Computable.to₂ hstep_comp)
    exact hfn.of_eq (fun x => by
      dsimp [decPred]
      cases decodeRatRep (approx (encodeLossTable (condAmpTable hS D r0 e x))) <;> rfl)
  obtain ⟨hmain, _⟩ := approx_degree_0prime_cond mathlibComputableModel hS D r0 e hD0 hD1 hr0 he
  refine mathlibComputableModel.halts_undecidable ⟨decPred, hdec_comp, fun x => ?_⟩
  obtain ⟨q, hq_enc, hq_acc⟩ := happrox_spec (condAmpTable hS D r0 e x)
  obtain ⟨hmarg, hyes, hno⟩ := hmain x
  have hdec_eq : decPred x = decide (q ≤ ((condAmpBlock hS D r0 e x).1 : ℚ) * r0 + e) := by
    dsimp [decPred]
    rw [hq_enc, decodeRatRep_encodeRat]
    have hiff := ratRepLe_iff (ratToRatRep q)
      (ratRepAdd (ratRepMul (false, (condAmpBlock hS D r0 e x).1, 1) (ratToRatRep r0))
        (ratToRatRep e))
    rw [ratRepToRat_ratToRatRep, ratRepToRat_add, ratRepToRat_mul,
      ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep] at hiff
    have hb_rat : ratRepToRat (false, (condAmpBlock hS D r0 e x).1, 1) =
        ((condAmpBlock hS D r0 e x).1 : ℚ) := by simp [ratRepToRat]
    rw [hb_rat] at hiff
    cases hle : decide (q ≤ ((condAmpBlock hS D r0 e x).1 : ℚ) * r0 + e)
    · have hfalse : ¬ (q ≤ ((condAmpBlock hS D r0 e x).1 : ℚ) * r0 + e) :=
        decide_eq_false_iff_not.mp hle
      let rhs := ratRepAdd (ratRepMul (false, (condAmpBlock hS D r0 e x).1, 1) (ratToRatRep r0))
        (ratToRatRep e)
      cases h2 : ratRepLe (ratToRatRep q) rhs
      · simp [rhs, h2]
      · exact absurd (hiff.mp h2) hfalse
    · exact hiff.mpr (of_decide_eq_true hle)
  rw [hdec_eq, decide_eq_true_eq]
  have hacc := abs_sub_le_iff.mp hq_acc
  constructor
  · intro hleQ
    by_contra hnx
    have hgt := hno hnx
    have hleR : (q : ℝ) ≤ ((condAmpBlock hS D r0 e x).1 : ℝ) * (r0 : ℝ) + (e : ℝ) := by
      exact_mod_cast hleQ
    linarith
  · intro hx
    have hR := hyes hx
    have hleR : (q : ℝ) ≤ (((condAmpBlock hS D r0 e x).1 : ℚ) * r0 + e : ℚ) := by
      push_cast; linarith
    exact_mod_cast hleR

/-- §7.1 Equality and weak comparison hierarchy (`Π⁰₂`/`Σ⁰₂` upper + `hS` hardness). -/
theorem equality_Pi02_cond (C : ComputableModel) (hS : BCVIIPromise C)
    (D r0 : ℚ) (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) :
    (Pi02 mathlibComputableModel (LossTableRatLe D hD0.le) ∧
     Pi02 mathlibComputableModel (LossTableRatEq D hD0.le) ∧
     Sigma02 mathlibComputableModel (LossTableRatGt D hD0.le) ∧
     Sigma02 mathlibComputableModel (LossTableRatNe D hD0.le)) ∧
    (ManyOneReducible C C.Halts
      (fun e => R_J (permTestToLossTable (hS.compile e) D r0 r0) D hD0.le ≤ (r0 : ℝ)) ∧
     ManyOneReducible C C.Halts
      (fun e => R_J (permTestToLossTable (hS.compile e) D r0 r0) D hD0.le = (r0 : ℝ)) ∧
     ManyOneReducible C (fun e => ¬ C.Halts e)
      (fun e => (r0 : ℝ) < R_J (permTestToLossTable (hS.compile e) D r0 r0) D hD0.le) ∧
     ManyOneReducible C (fun e => ¬ C.Halts e)
      (fun e => R_J (permTestToLossTable (hS.compile e) D r0 r0) D hD0.le ≠ (r0 : ℝ))) := by
  refine ⟨R_J_le_eq_in_Pi02 D hD0 hD1, ?_⟩
  have heqv_le : ∀ e : ℕ, C.Halts e ↔
      R_J (permTestToLossTable (hS.compile e) D r0 r0) D hD0.le ≤ (r0 : ℝ) := by
    intro e
    have hgt := permTest_gap_transfer (hS.compile e) hD0 hD1 hr0 (by linarith) le_rfl
      hS.gap_bounds.1
    have hLF_pos : 0 < (permTestLF (hS.compile e) D r0 : ℝ) := by
      exact_mod_cast permTestLF_pos (hS.compile e) D r0
    have hgap_pos : 0 < (hS.gap : ℝ) := by exact_mod_cast hS.gap_bounds.1
    constructor
    · intro he
      rw [hgt.1 (testValue_eq_one_of_exists_perfect (hS.yes_perfect e he))]
    · intro hle
      by_contra hnh
      have hsound := hgt.2 (hS.no_sound e hnh)
      have hsq : 0 < ((hS.gap : ℝ) / (permTestLF (hS.compile e) D r0 : ℝ)) ^ 2 := by positivity
      linarith
  have heqv_eq : ∀ e : ℕ, C.Halts e ↔
      R_J (permTestToLossTable (hS.compile e) D r0 r0) D hD0.le = (r0 : ℝ) := by
    intro e
    have hgt := permTest_gap_transfer (hS.compile e) hD0 hD1 hr0 (by linarith) le_rfl
      hS.gap_bounds.1
    constructor
    · intro he; exact hgt.1 (testValue_eq_one_of_exists_perfect (hS.yes_perfect e he))
    · intro heq; exact (heqv_le e).mpr heq.le
  refine ⟨⟨id, C.comp_id, heqv_le⟩, ⟨id, C.comp_id, heqv_eq⟩,
    ⟨id, C.comp_id, fun e => ?_⟩, ⟨id, C.comp_id, fun e => ?_⟩⟩
  · dsimp only [id]; rw [heqv_le e, not_le]
  · dsimp only [id]; rw [heqv_eq e]

/-- §10 / §8.4 Size-1 forbidding permutation test extension `u x ≠ x`. -/
def forbidSize1 (T : PermTest) : PermTest where
  numGens := T.numGens + 1
  words := [(T.numGens + 1 : ℤ)] ::
    T.words.map (List.map (fun z => if z.natAbs ≤ T.numGens then z else 0))
  accept := fun bits =>
    match bits with
    | [] => false
    | ufix :: rest => (!ufix) && T.accept rest

private lemma evalLetter_sanit {size n : ℕ} (gens : Fin n → Equiv.Perm (Fin size))
    (gens' : Fin (n + 1) → Equiv.Perm (Fin size))
    (hsub : ∀ g : Fin n, gens' ⟨g.1, Nat.lt_succ_of_lt g.2⟩ = gens g) (z : ℤ) :
    evalLetter gens' (if z.natAbs ≤ n then z else 0) = evalLetter gens z := by
  by_cases hle : z.natAbs ≤ n
  · simp only [hle, ↓reduceIte]
    unfold evalLetter
    by_cases hz : z = 0
    · simp [hz]
    · have hle' : z.natAbs ≤ n + 1 := Nat.le_succ_of_le hle
      have hidx_lt : z.natAbs - 1 < n :=
        Nat.sub_lt (Int.natAbs_pos.mpr hz) zero_lt_one |>.trans_le hle
      simp only [hz, ↓reduceDIte, hle', hle]
      split_ifs
      · exact hsub ⟨z.natAbs - 1, hidx_lt⟩
      · exact congrArg Equiv.symm (hsub ⟨z.natAbs - 1, hidx_lt⟩)
  · simp only [hle, ↓reduceIte]
    unfold evalLetter
    by_cases hz : z = 0
    · simp [hz]
    · simp [hz, hle]

private lemma evalWord_sanit {size n : ℕ} (gens : Fin n → Equiv.Perm (Fin size))
    (gens' : Fin (n + 1) → Equiv.Perm (Fin size))
    (hsub : ∀ g : Fin n, gens' ⟨g.1, Nat.lt_succ_of_lt g.2⟩ = gens g) (w : List ℤ) :
    evalWord gens' (w.map (fun z => if z.natAbs ≤ n then z else 0)) = evalWord gens w := by
  induction w with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_cons, evalWord, List.foldr_cons]
    change evalLetter gens' (if z.natAbs ≤ n then z else 0) *
        evalWord gens' (zs.map (fun z => if z.natAbs ≤ n then z else 0)) =
      evalLetter gens z * evalWord gens zs
    rw [evalLetter_sanit gens gens' hsub z, ih]

lemma forbidSize1_props (T : PermTest) :
    testValue (forbidSize1 T) ≤ testValue T ∧
    (testValue T = 1 → testValue (forbidSize1 T) = 1) ∧
    (∀ M : FinitePermModel (forbidSize1 T), M.size = 1 →
      acceptanceFrac (forbidSize1 T) M = 0) := by
  have hbddT : BddAbove { v : ℝ | ∃ M : FinitePermModel T, v = (acceptanceFrac T M : ℝ) } :=
    ⟨1, by rintro v ⟨M, rfl⟩; exact_mod_cast acceptanceFrac_le_one T M⟩
  have hle_tv : testValue (forbidSize1 T) ≤ testValue T := by
    let M0 : FinitePermModel (forbidSize1 T) := ⟨1, Nat.one_pos, fun _ => 1⟩
    unfold testValue
    refine csSup_le ⟨(acceptanceFrac (forbidSize1 T) M0 : ℝ), M0, rfl⟩ ?_
    rintro _ ⟨M, rfl⟩
    let M_T : FinitePermModel T :=
      ⟨M.size, M.hSize, fun g => M.gens ⟨g.1, Nat.lt_succ_of_lt g.2⟩⟩
    have hfrac : acceptanceFrac (forbidSize1 T) M ≤ acceptanceFrac T M_T := by
      unfold acceptanceFrac
      have hmpos : (0 : ℚ) < (M.size : ℚ) := Nat.cast_pos.mpr M.hSize
      refine div_le_div_of_nonneg_right ?_ hmpos.le
      have hsub : Finset.univ.filter (fun v : Fin M.size =>
          vertexPasses (forbidSize1 T) M v = true) ⊆
          Finset.univ.filter (fun v : Fin M.size => vertexPasses T M_T v = true) := by
        intro v hv
        rw [Finset.mem_filter] at hv ⊢
        refine ⟨hv.1, ?_⟩
        have hvp := hv.2
        unfold vertexPasses forbidSize1 at hvp
        simp only [List.map_cons, List.map_map, Bool.and_eq_true] at hvp
        unfold vertexPasses
        have heq_map : T.words.map (fun w => decide (evalWord M_T.gens w v = v)) =
            T.words.map (fun x => decide (evalWord M.gens
              (List.map (fun z => if z.natAbs ≤ T.numGens then z else 0) x) v = v)) := by
          refine List.map_congr_left (fun w _ => ?_)
          have hew : evalWord M_T.gens w v = evalWord M.gens
              (List.map (fun z => if z.natAbs ≤ T.numGens then z else 0) w) v :=
            DFunLike.congr_fun (evalWord_sanit M_T.gens M.gens (fun _ => rfl) w).symm v
          rw [hew]
        have hacc := hvp.2
        change T.accept (T.words.map (fun x => decide (evalWord M.gens
          (List.map (fun z => if z.natAbs ≤ T.numGens then z else 0) x) v = v))) = true at hacc
        rw [← heq_map] at hacc
        exact hacc
      exact_mod_cast Finset.card_le_card hsub
    have hle_sup : (acceptanceFrac T M_T : ℝ) ≤
        sSup { v : ℝ | ∃ M' : FinitePermModel T, v = (acceptanceFrac T M' : ℝ) } :=
      le_csSup hbddT ⟨M_T, rfl⟩
    exact le_trans (by exact_mod_cast hfrac) hle_sup
  refine ⟨hle_tv, ?_, ?_⟩
  · intro htv1
    have hbddF : BddAbove { v : ℝ | ∃ M : FinitePermModel (forbidSize1 T),
        v = (acceptanceFrac (forbidSize1 T) M : ℝ) } :=
      ⟨1, by rintro v ⟨M, rfl⟩; exact_mod_cast acceptanceFrac_le_one (forbidSize1 T) M⟩
    refine le_antisymm (testValue_bounds (forbidSize1 T)).2 ?_
    by_contra hlt1
    have hlt1' : testValue (forbidSize1 T) < 1 := lt_of_not_ge hlt1
    let eps : ℝ := 1 - testValue (forbidSize1 T)
    have heps : 0 < eps := sub_pos.mpr hlt1'
    have hex : ∃ v ∈ { v : ℝ | ∃ M : FinitePermModel T, v = (acceptanceFrac T M : ℝ) },
        1 - eps / 2 < v := by
      have hne : { v : ℝ | ∃ M : FinitePermModel T, v = (acceptanceFrac T M : ℝ) }.Nonempty := by
        let M1 : FinitePermModel T := ⟨1, Nat.one_pos, fun _ => 1⟩
        exact ⟨_, M1, rfl⟩
      have hlt_eps : 1 - eps / 2 < testValue T := by linarith [htv1, heps]
      exact exists_lt_of_lt_csSup hne hlt_eps
    rcases hex with ⟨_, ⟨M, rfl⟩, hgt⟩
    let eP := (finProdFinEquiv : Fin M.size × Fin 2 ≃ Fin (M.size * 2))
    let prodPerm : Equiv.Perm (Fin M.size) → Equiv.Perm (Fin 2) →
        Equiv.Perm (Fin (M.size * 2)) := fun σ τ =>
      { toFun := fun k => eP (σ (eP.symm k).1, τ (eP.symm k).2)
        invFun := fun k => eP (σ.symm (eP.symm k).1, τ.symm (eP.symm k).2)
        left_inv := fun k => by simp
        right_inv := fun k => by simp }
    let M' : FinitePermModel (forbidSize1 T) :=
      { size := M.size * 2
        hSize := Nat.mul_pos M.hSize (by norm_num)
        gens := fun g =>
          if hg : g.1 < T.numGens then prodPerm (M.gens ⟨g.1, hg⟩) 1
          else prodPerm 1 (Equiv.swap 0 1) }
    have hprod_mul : ∀ σ₁ σ₂ τ₁ τ₂ (p : Fin M.size × Fin 2),
        prodPerm σ₁ τ₁ (prodPerm σ₂ τ₂ (eP p)) = prodPerm (σ₁ * σ₂) (τ₁ * τ₂) (eP p) := by
      intro σ₁ σ₂ τ₁ τ₂ p
      have h1 : ∀ σ τ k, prodPerm σ τ k = eP (σ (eP.symm k).1, τ (eP.symm k).2) :=
        fun _ _ _ => rfl
      rw [h1, h1, h1]
      simp only [Equiv.symm_apply_apply]
      rfl
    have hev_old : ∀ (w : List ℤ) (p : Fin M.size × Fin 2),
        evalWord M'.gens (w.map (fun z => if z.natAbs ≤ T.numGens then z else 0)) (eP p) =
          eP (evalWord M.gens w p.1, p.2) := by
      intro w p
      induction w with
      | nil => simp [evalWord]
      | cons z zs ih =>
        simp only [List.map_cons, evalWord, List.foldr_cons]
        change evalLetter M'.gens (if z.natAbs ≤ T.numGens then z else 0)
            (evalWord M'.gens (zs.map (fun z => if z.natAbs ≤ T.numGens then z else 0)) (eP p)) =
          eP (evalLetter M.gens z (evalWord M.gens zs p.1), p.2)
        rw [ih]
        by_cases hle : z.natAbs ≤ T.numGens
        · simp only [hle, ↓reduceIte]
          unfold evalLetter
          by_cases hz : z = 0
          · simp [hz]
          · have hle' : z.natAbs ≤ T.numGens + 1 := Nat.le_succ_of_le hle
            have hle'' : z.natAbs ≤ (forbidSize1 T).numGens := hle'
            have hidx : z.natAbs - 1 < T.numGens :=
              Nat.sub_lt (Int.natAbs_pos.mpr hz) zero_lt_one |>.trans_le hle
            simp only [hz, ↓reduceDIte, hle'']
            split_ifs
            · have hg : M'.gens ⟨z.natAbs - 1, Nat.lt_succ_of_lt hidx⟩ =
                  prodPerm (M.gens ⟨z.natAbs - 1, hidx⟩) 1 := by simp [M', hidx]
              rw [hg]; simp [prodPerm]
            · have hg : M'.gens ⟨z.natAbs - 1, Nat.lt_succ_of_lt hidx⟩ =
                  prodPerm (M.gens ⟨z.natAbs - 1, hidx⟩) 1 := by simp [M', hidx]
              rw [hg]; simp [prodPerm]; rfl
        · simp only [hle, ↓reduceIte]
          unfold evalLetter
          by_cases hz : z = 0
          · simp [hz]
          · simp [hz, hle]
    have hev_u : ∀ p : Fin M.size × Fin 2,
        evalWord M'.gens [(T.numGens + 1 : ℤ)] (eP p) = eP (p.1, Equiv.swap 0 1 p.2) := by
      intro p
      simp only [evalWord, List.foldr_cons, List.foldr_nil, mul_one]
      unfold evalLetter
      have hz : ((T.numGens + 1 : ℤ) ≠ 0) := by omega
      have hpos : (0 : ℤ) < (T.numGens + 1 : ℤ) := by omega
      have hle : (T.numGens + 1 : ℤ).natAbs ≤ (forbidSize1 T).numGens := by
        dsimp [forbidSize1]; omega
      simp only [hz, hle, hpos, ↓reduceDIte, ↓reduceIte]
      have hnot_lt : ¬ ((T.numGens + 1 : ℤ).natAbs - 1 < T.numGens) := by omega
      have hidx_f : (T.numGens + 1 : ℤ).natAbs - 1 < (forbidSize1 T).numGens := by
        dsimp [forbidSize1]; omega
      have hg : M'.gens ⟨(T.numGens + 1 : ℤ).natAbs - 1, hidx_f⟩ =
          prodPerm 1 (Equiv.swap 0 1) := by
        dsimp [M']
        simp only [hnot_lt, ↓reduceDIte]
      rw [hg]; simp [prodPerm]
    have hcard_ge : (Finset.univ.filter (fun v : Fin M.size => vertexPasses T M v = true)).card *
        2 ≤
        (Finset.univ.filter (fun v' : Fin (M.size * 2) =>
          vertexPasses (forbidSize1 T) M' v' = true)).card := by
      let S := Finset.univ.filter (fun v : Fin M.size => vertexPasses T M v = true)
      have hinj : Function.Injective (fun p : Fin M.size × Fin 2 => eP p) := eP.injective
      have hsub : (S ×ˢ (Finset.univ : Finset (Fin 2))).image eP ⊆
          Finset.univ.filter (fun v' : Fin (M.size * 2) =>
            vertexPasses (forbidSize1 T) M' v' = true) := by
        intro v' hv'
        rcases Finset.mem_image.mp hv' with ⟨p, hp, rfl⟩
        rw [Finset.mem_product, Finset.mem_filter] at hp
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold vertexPasses forbidSize1
        simp only [List.map_cons, List.map_map, Bool.and_eq_true]
        have hu_ne : evalWord M'.gens [(T.numGens + 1 : ℤ)] (eP p) ≠ eP p := by
          rw [hev_u p]
          intro h
          have heq2 := congrArg Prod.snd (eP.injective h)
          by_cases hp2 : p.2 = 0
          · rw [hp2] at heq2; simp at heq2
          · have hp2_one : p.2 = 1 := by ext; have := p.2.2; omega
            rw [hp2_one] at heq2; simp at heq2
        have hold_eq : T.words.map (fun x => decide (evalWord M'.gens
            (List.map (fun z => if z.natAbs ≤ T.numGens then z else 0) x) (eP p) = eP p)) =
            T.words.map (fun w => decide (evalWord M.gens w p.1 = p.1)) := by
          refine List.map_congr_left (fun w _ => ?_)
          rw [hev_old w p]
          simp [eP.injective.eq_iff, Prod.ext_iff]
        refine ⟨by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hu_ne, ?_⟩
        change T.accept (T.words.map (fun x => decide (evalWord M'.gens
          (List.map (fun z => if z.natAbs ≤ T.numGens then z else 0) x)
            (eP p) = eP p))) = true
        rw [hold_eq]
        exact hp.1.2
      have hcard_img : ((S ×ˢ (Finset.univ : Finset (Fin 2))).image eP).card = S.card * 2 := by
        rw [Finset.card_image_of_injective _ eP.injective, Finset.card_product, Finset.card_univ,
          Fintype.card_fin]
      exact hcard_img ▸ Finset.card_le_card hsub
    have hfrac_ge : (acceptanceFrac T M : ℝ) ≤ (acceptanceFrac (forbidSize1 T) M' : ℝ) := by
      unfold acceptanceFrac
      have hm_pos : (0 : ℚ) < (M.size : ℚ) := Nat.cast_pos.mpr M.hSize
      have hm2_pos : (0 : ℚ) < ((M.size * 2 : ℕ) : ℚ) :=
        Nat.cast_pos.mpr (Nat.mul_pos M.hSize (by norm_num))
      have hleQ : ((Finset.univ.filter (fun v : Fin M.size =>
          vertexPasses T M v = true)).card : ℚ) / (M.size : ℚ) ≤
          ((Finset.univ.filter (fun v' : Fin (M.size * 2) =>
          vertexPasses (forbidSize1 T) M' v' = true)).card : ℚ) / ((M.size * 2 : ℕ) : ℚ) := by
        rw [div_le_div_iff₀ hm_pos hm2_pos]
        exact_mod_cast (by nlinarith [hcard_ge] :
          (Finset.univ.filter (fun v : Fin M.size =>
            vertexPasses T M v = true)).card * (M.size * 2) ≤
          (Finset.univ.filter (fun v' : Fin (M.size * 2) =>
            vertexPasses (forbidSize1 T) M' v' = true)).card * M.size)
      exact_mod_cast hleQ
    have hle_supF : (acceptanceFrac (forbidSize1 T) M' : ℝ) ≤ testValue (forbidSize1 T) :=
      le_csSup hbddF ⟨M', rfl⟩
    linarith
  · intro M hm1
    unfold acceptanceFrac
    have hzero : (Finset.univ.filter (fun v : Fin M.size =>
        vertexPasses (forbidSize1 T) M v = true)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ hpass
      unfold vertexPasses forbidSize1 at hpass
      simp only [List.map_cons, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hpass
      have hu : evalWord M.gens [(T.numGens + 1 : ℤ)] v = v := by
        apply Fin.ext
        have h1 : (evalWord M.gens [(T.numGens + 1 : ℤ)] v).1 < 1 := by
          rw [← hm1]; exact (evalWord M.gens [(T.numGens + 1 : ℤ)] v).2
        have h2 : v.1 < 1 := by rw [← hm1]; exact v.2
        omega
      exact hpass.1 hu
    rw [hzero]; simp

/-- Downward gap target rate for the `forbidSize1` compiled `PermTest`. -/
noncomputable def condForbidRt {C : ComputableModel} (hS : BCVIIPromise C)
    (D r0 : ℚ) (e : ℕ) : ℚ :=
  let Δ := min (r0 / 2) (((hS.gap / permTestLF (forbidSize1 (hS.compile e)) D r0) ^ 2) / 2)
  r0 - Δ

/-- §8.4 Conditional strict-advantage theorem combining unconditional `Sigma01`,
    `forbidSize1` gap transfer, and `ManyOneReducible` reduction. -/
theorem strict_advantage_Sigma01_cond (C : ComputableModel) (hS : BCVIIPromise C)
    (D r0 : ℚ) (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) :
    (Sigma01 mathlibComputableModel (StrictAdvantageSet D hD0.le) ∧
     Sigma01 mathlibComputableModel (StrictAdvantageBlockSet D hD0.le)) ∧
    ManyOneReducible C C.Halts
      (fun e => R_J (permTestToLossTable (forbidSize1 (hS.compile e)) D r0
        (condForbidRt hS D r0 e)) D hD0.le < (r0 : ℝ)) ∧
    (∀ (L : ℕ → LossTable),
      (∀ e, (C.Halts e → R_J (L e) D hD0.le < R_C (L e) D hD0.le) ∧
        (¬ C.Halts e → R_J (L e) D hD0.le = R_C (L e) D hD0.le)) →
      ManyOneReducible C C.Halts (fun e => R_J (L e) D hD0.le < R_C (L e) D hD0.le)) := by
  refine ⟨strict_advantage_in_Sigma01 D hD0 hD1.le, ⟨id, C.comp_id, fun e => ?_⟩, ?_⟩
  · dsimp only [id]
    let T' := forbidSize1 (hS.compile e)
    have hLF : 0 < permTestLF T' D r0 := permTestLF_pos T' D r0
    have hgap : 0 < hS.gap := hS.gap_bounds.1
    let Δ : ℚ := min (r0 / 2) (((hS.gap / permTestLF T' D r0) ^ 2) / 2)
    have hΔ_pos : 0 < Δ := lt_min (by positivity) (by positivity)
    have hΔ_le : Δ ≤ r0 / 2 := min_le_left _ _
    have hrt1 : r0 / 2 ≤ condForbidRt hS D r0 e := by
      change r0 / 2 ≤ r0 - Δ; linarith
    have hrt2 : condForbidRt hS D r0 e ≤ r0 := by
      change r0 - Δ ≤ r0; linarith
    have hgt := permTest_gap_transfer T' hD0 hD1 hr0 hrt1 hrt2 hgap
    have hfp := forbidSize1_props (hS.compile e)
    constructor
    · intro he
      have htv : testValue T' = 1 :=
        hfp.2.1 (testValue_eq_one_of_exists_perfect (hS.yes_perfect e he))
      rw [hgt.1 htv]
      have hrt_lt : condForbidRt hS D r0 e < r0 := by
        change r0 - Δ < r0; linarith
      exact_mod_cast hrt_lt
    · intro hlt
      by_contra hnh
      have hle_tv : testValue T' ≤ 1 - (hS.gap : ℝ) :=
        le_trans hfp.1 (hS.no_sound e hnh)
      have hsound := hgt.2 hle_tv
      have h2 : 2 * Δ ≤ (hS.gap / permTestLF T' D r0) ^ 2 := by
        have hm := min_le_right (r0 / 2) (((hS.gap / permTestLF T' D r0) ^ 2) / 2)
        linarith
      have h2R : 2 * (Δ : ℝ) ≤ ((hS.gap : ℝ) / (permTestLF T' D r0 : ℝ)) ^ 2 := by
        have h' := Rat.cast_le (K := ℝ).mpr h2
        push_cast at h'
        exact h'
      have hrtR : (condForbidRt hS D r0 e : ℝ) = (r0 : ℝ) - (Δ : ℝ) := by
        change ((r0 - Δ : ℚ) : ℝ) = (r0 : ℝ) - (Δ : ℝ); push_cast; rfl
      have hΔR : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ_pos
      linarith
  · intro _L hL
    refine ⟨id, C.comp_id, fun e => ?_⟩
    dsimp only [id]
    constructor
    · intro he; exact (hL e).1 he
    · intro hlt
      by_contra hnh
      have heq := (hL e).2 hnh
      linarith

/-- Uniform coordinate-replication table `(kX * X, kQ * Q, kA * A)` for §18. -/
def repeatTable (T : LossTable) (kX kQ kA : ℕ+) : LossTable where
  X := kX.1 * T.X
  Q := kQ.1 * T.Q
  A := kA.1 * T.A
  hX := Nat.mul_pos kX.2 T.hX
  hQ := Nat.mul_pos kQ.2 T.hQ
  hA := Nat.mul_pos kA.2 T.hA
  c := fun x q a =>
    T.c ⟨x.1 % T.X, Nat.mod_lt _ T.hX⟩ ⟨q.1 % T.Q, Nat.mod_lt _ T.hQ⟩
      ⟨a.1 % T.A, Nat.mod_lt _ T.hA⟩
  h_bounds := fun x q a => T.h_bounds _ _ _
  h_row_min := fun x q => by
    obtain ⟨a0, ha0⟩ := T.h_row_min ⟨x.1 % T.X, Nat.mod_lt _ T.hX⟩ ⟨q.1 % T.Q, Nat.mod_lt _ T.hQ⟩
    have ha_lt : a0.1 < kA.1 * T.A := lt_of_lt_of_le a0.2 (Nat.le_mul_of_pos_left T.A kA.2)
    refine ⟨⟨a0.1, ha_lt⟩, ?_⟩
    have hmod : (⟨a0.1 % T.A, Nat.mod_lt _ T.hA⟩ : Fin T.A) = a0 := by
      ext; exact Nat.mod_eq_of_lt a0.2
    rw [hmod]
    exact ha0

lemma K_J_repeatTable (T : LossTable) (kX kQ kA b : ℕ+) (D : ℚ) (hD0 : 0 ≤ D) :
    K_J (repeatTable T kX kQ kA) b D hD0 = K_J T b D hD0 := by
  classical
  let R := repeatTable T kX kQ kA
  have hXle : T.X ≤ R.X := Nat.le_mul_of_pos_left T.X kX.2
  have hQle : T.Q ≤ R.Q := Nat.le_mul_of_pos_left T.Q kQ.2
  have hAle : T.A ≤ R.A := Nat.le_mul_of_pos_left T.A kA.2
  let projX : Word R.X b.1 → Word T.X b.1 := fun x i => ⟨(x i).1 % T.X, Nat.mod_lt _ T.hX⟩
  let projQ : (Fin b.1 → Fin R.Q) → (Fin b.1 → Fin T.Q) :=
    fun q i => ⟨(q i).1 % T.Q, Nat.mod_lt _ T.hQ⟩
  let embX : Word T.X b.1 → Word R.X b.1 := fun x i => ⟨(x i).1, lt_of_lt_of_le (x i).2 hXle⟩
  let embQ : (Fin b.1 → Fin T.Q) → (Fin b.1 → Fin R.Q) :=
    fun q i => ⟨(q i).1, lt_of_lt_of_le (q i).2 hQle⟩
  have hcov_iff : ∀ K : ℕ, HasJCoverSize R b D K ↔ HasJCoverSize T b D K := by
    intro K
    constructor
    · rintro ⟨hK, coverR, hcovR, hfeasR⟩
      refine ⟨hK, fun k => Finset.univ.filter (fun u : Word T.X b.1 => embX u ∈ coverR k), ?_, ?_⟩
      · intro u
        obtain ⟨k, hk⟩ := hcovR (embX u)
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      · intro k
        obtain ⟨decR, hdecR⟩ := hfeasR k
        let probsFn : (Fin b.1 → Fin T.Q) → Fin b.1 → Fin T.A → ℝ := fun q i a0 =>
          ∑ a : Fin R.A, if a.1 % T.A = a0.1 then (decR (embQ q) i).probs a else 0
        let decT : JDecoder T b.1 := fun q i =>
          { probs := probsFn q i
            nonneg := fun a0 => Finset.sum_nonneg (fun a _ => by
              split_ifs
              · exact (decR (embQ q) i).nonneg a
              · exact le_rfl)
            sum_one := by
              dsimp [probsFn]
              rw [Finset.sum_comm]
              have hsum1 : ∀ a : Fin R.A, (∑ a0 : Fin T.A,
                  if a.1 % T.A = a0.1 then (decR (embQ q) i).probs a else 0) =
                  (decR (embQ q) i).probs a := by
                intro a
                let target : Fin T.A := ⟨a.1 % T.A, Nat.mod_lt _ T.hA⟩
                have heq_ite : (fun a0 : Fin T.A =>
                    if a.1 % T.A = a0.1 then (decR (embQ q) i).probs a else 0) =
                    fun a0 => if target = a0 then (decR (embQ q) i).probs a else 0 := by
                  funext a0
                  by_cases h : a.1 % T.A = a0.1
                  · have ht : target = a0 := Fin.ext h
                    simp [h, ht]
                  · have ht : target ≠ a0 := fun e => h (congrArg Fin.val e)
                    simp [h, ht]
                rw [heq_ite, Finset.sum_ite_eq Finset.univ target]
                simp
              simp_rw [hsum1]
              exact (decR (embQ q) i).sum_one }
        refine ⟨decT, fun x hx q => ?_⟩
        rw [Finset.mem_filter] at hx
        have hbd := hdecR (embX x) hx.2 (embQ q)
        have hsum_eq : (∑ i : Fin b.1, ∑ a0 : Fin T.A,
            (decT q i).probs a0 * (T.c (x i) (q i) a0 : ℝ)) =
            ∑ i : Fin b.1, ∑ a : Fin R.A,
              (decR (embQ q) i).probs a * (R.c (embX x i) (embQ q i) a : ℝ) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          dsimp [decT, probsFn]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          let target : Fin T.A := ⟨a.1 % T.A, Nat.mod_lt _ T.hA⟩
          have heq_ite : (fun a0 : Fin T.A =>
              (if a.1 % T.A = a0.1 then (decR (embQ q) i).probs a else 0) *
                (T.c (x i) (q i) a0 : ℝ)) =
              fun a0 => if target = a0 then
                (decR (embQ q) i).probs a * (T.c (x i) (q i) a0 : ℝ) else 0 := by
            funext a0
            by_cases h : a.1 % T.A = a0.1
            · have ht : target = a0 := Fin.ext h; simp [h, ht]
            · have ht : target ≠ a0 := fun e => h (congrArg Fin.val e); simp [h, ht]
          rw [heq_ite, Finset.sum_ite_eq Finset.univ target]
          simp only [Finset.mem_univ, ↓reduceIte]
          have hR_c : R.c (embX x i) (embQ q i) a = T.c (x i) (q i) target := by
            dsimp [R, repeatTable, embX, embQ, target]
            have hx_mod : (x i).1 % T.X = (x i).1 := Nat.mod_eq_of_lt (x i).2
            have hq_mod : (q i).1 % T.Q = (q i).1 := Nat.mod_eq_of_lt (q i).2
            have hx_fin : (⟨(x i).1 % T.X, Nat.mod_lt _ T.hX⟩ : Fin T.X) = x i :=
              Fin.ext hx_mod
            have hq_fin : (⟨(q i).1 % T.Q, Nat.mod_lt _ T.hQ⟩ : Fin T.Q) = q i :=
              Fin.ext hq_mod
            rw [hx_fin, hq_fin]
          rw [hR_c]
        rw [hsum_eq]
        exact hbd
    · rintro ⟨hK, coverT, hcovT, hfeasT⟩
      refine ⟨hK, fun k => Finset.univ.filter (fun u : Word R.X b.1 => projX u ∈ coverT k), ?_, ?_⟩
      · intro u
        obtain ⟨k, hk⟩ := hcovT (projX u)
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      · intro k
        obtain ⟨decT, hdecT⟩ := hfeasT k
        let embA : Fin T.A → Fin R.A := fun a0 => ⟨a0.1, lt_of_lt_of_le a0.2 hAle⟩
        let probsFn : (Fin b.1 → Fin R.Q) → Fin b.1 → Fin R.A → ℝ := fun q i a =>
          ∑ a0 : Fin T.A, if embA a0 = a then (decT (projQ q) i).probs a0 else 0
        let decR : JDecoder R b.1 := fun q i =>
          { probs := probsFn q i
            nonneg := fun a => Finset.sum_nonneg (fun a0 _ => by
              split_ifs
              · exact (decT (projQ q) i).nonneg a0
              · exact le_rfl)
            sum_one := by
              dsimp [probsFn]
              rw [Finset.sum_comm]
              have hinner : ∀ a0 : Fin T.A, (∑ a : Fin R.A,
                  if embA a0 = a then (decT (projQ q) i).probs a0 else 0) =
                  (decT (projQ q) i).probs a0 := by
                intro a0
                rw [Finset.sum_ite_eq Finset.univ (embA a0)]
                simp
              simp_rw [hinner]
              exact (decT (projQ q) i).sum_one }
        refine ⟨decR, fun x hx q => ?_⟩
        rw [Finset.mem_filter] at hx
        have hbd := hdecT (projX x) hx.2 (projQ q)
        have hsum_eq : (∑ i : Fin b.1, ∑ a : Fin R.A,
            (decR q i).probs a * (R.c (x i) (q i) a : ℝ)) =
            ∑ i : Fin b.1, ∑ a0 : Fin T.A,
              (decT (projQ q) i).probs a0 * (T.c (projX x i) (projQ q i) a0 : ℝ) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          dsimp [decR, probsFn]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun a0 _ => ?_)
          have hite : (fun a : Fin R.A =>
              (if embA a0 = a then (decT (projQ q) i).probs a0 else 0) *
                (R.c (x i) (q i) a : ℝ)) =
              fun a => if embA a0 = a then
                (decT (projQ q) i).probs a0 * (R.c (x i) (q i) a : ℝ) else 0 := by
            funext a; split_ifs <;> simp
          rw [hite, Finset.sum_ite_eq Finset.univ (embA a0)]
          simp only [Finset.mem_univ, ↓reduceIte]
          have hRc : R.c (x i) (q i) (embA a0) = T.c (projX x i) (projQ q i) a0 := by
            dsimp [R, repeatTable, embA, projX, projQ]
            have ha_mod : (⟨a0.1 % T.A, Nat.mod_lt _ T.hA⟩ : Fin T.A) = a0 := by
              ext; exact Nat.mod_eq_of_lt a0.2
            rw [ha_mod]
          rw [hRc]
        rw [hsum_eq]
        exact hbd
  unfold K_J
  refine le_antisymm ?_ ?_
  · exact Nat.find_min' (exists_exact_J_cover R b D hD0)
      ⟨(Nat.find_spec (exists_exact_J_cover T b D hD0)).1.trans
        (Nat.pow_le_pow_left hXle b.1),
        (hcov_iff _).mpr (Nat.find_spec (exists_exact_J_cover T b D hD0)).2⟩
  · have hcovR := (Nat.find_spec (exists_exact_J_cover R b D hD0)).2
    have hcovT := (hcov_iff _).mp hcovR
    have hleT := (exists_exact_J_cover T b D hD0)
    have hK_le : Nat.find hleT ≤ Nat.find (exists_exact_J_cover R b D hD0) := by
      by_contra hlt
      have hgt : Nat.find (exists_exact_J_cover R b D hD0) < Nat.find hleT := lt_of_not_ge hlt
      -- Use `IsJFeasible` bound: `K_J T ≤ T.X ^ b` and `HasJCoverSize` is upward closed, wait:
      -- `K_J T` only needs a cover of size `K` with `K ≤ T.X ^ b`! Take `min K (T.X ^ b)`?
      -- Even simpler: `Nat.find_le` directly? No, `exists_exact_J_cover` has `K ≤ T.X ^ b`!
      -- Any `K_R` works if `K_R ≤ T.X ^ b`; if `T.X ^ b < K_R`, then `K_J T ≤ T.X ^ b < K_R`!
      have hK_bd : Nat.find hleT ≤ T.X ^ b.1 := (Nat.find_spec hleT).1
      rcases le_or_gt (Nat.find (exists_exact_J_cover R b D hD0)) (T.X ^ b.1) with hleX | hgtX
      · exact Nat.find_min hleT hgt ⟨hleX, hcovT⟩
      · exact absurd (lt_of_le_of_lt hK_bd hgtX) (not_lt_of_ge (le_of_lt hgt))
    exact hK_le

lemma R_J_repeatTable (T : LossTable) (kX kQ kA : ℕ+) (D : ℚ) (hD0 : 0 ≤ D) :
    R_J (repeatTable T kX kQ kA) D hD0 = R_J T D hD0 := by
  unfold R_J
  congr 1
  ext b
  rw [K_J_repeatTable]

/-- §18 Fixed-dimension transfer & bounded-alphabet nonuniform vs uniform dichotomy. -/
theorem fixed_dim_transfer_cond (C : ComputableModel) (hS : BCVIIPromise C)
    (D r0 : ℚ) (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) :
    (∀ (T : LossTable) (kX kQ kA : ℕ+),
      R_J (repeatTable T kX kQ kA) D hD0.le = R_J T D hD0.le) ∧
    (∀ (m : ℕ) (_hm : 0 < m) (r e : ℚ) (_he : 0 < e),
      ∃ P : LossTable → Prop, ComputableOnLossTable mathlibComputableModel P ∧
        ∀ T : LossTable, T.X ≤ m →
          (R_J T D hD0.le < (r : ℝ) - (e : ℝ) → P T) ∧
          ((r : ℝ) + (e : ℝ) < R_J T D hD0.le → ¬ P T)) ∧
    (∀ (N : ℕ) (_hN : 0 < N),
      let fam := fun i : Fin N => permTestToLossTable (hS.compile i.1) D r0
        (condStrictRt hS D r0 i.1)
      let mX := ∏ i : Fin N, (fam i).X
      let mQ := ∏ i : Fin N, (fam i).Q
      let mA := ∏ i : Fin N, (fam i).A
      ∃ emb : Fin N → LossTable,
        (∀ i, (emb i).X = mX ∧ (emb i).Q = mQ ∧ (emb i).A = mA ∧
          R_J (emb i) D hD0.le = R_J (fam i) D hD0.le) ∧
        (∀ i, C.Halts i.1 ↔ R_J (emb i) D hD0.le < (r0 : ℝ))) ∧
    (∀ (mX mQ mA : ℕ) (emb : ℕ → LossTable),
      (∀ x, (emb x).X = mX ∧ (emb x).Q = mQ ∧ (emb x).A = mA) →
      (∀ x, (C.Halts x → R_J (emb x) D hD0.le < (r0 : ℝ)) ∧
        (¬ C.Halts x → (r0 : ℝ) ≤ R_J (emb x) D hD0.le)) →
      ManyOneReducible C C.Halts (fun x => R_J (emb x) D hD0.le < (r0 : ℝ))) := by
  refine ⟨fun T kX kQ kA => R_J_repeatTable T kX kQ kA D hD0.le, ?_, ?_, ?_⟩
  · intro m hm r e he
    exact bounded_alphabet_nonuniform_decidability m hm D r e hD0 hD1.le he
  · intro N _hN
    let fam := fun i : Fin N => permTestToLossTable (hS.compile i.1) D r0
      (condStrictRt hS D r0 i.1)
    let mX := ∏ i : Fin N, (fam i).X
    let mQ := ∏ i : Fin N, (fam i).Q
    let mA := ∏ i : Fin N, (fam i).A
    have hmX : 0 < mX := Finset.prod_pos (fun i _ => (fam i).hX)
    have hmQ : 0 < mQ := Finset.prod_pos (fun i _ => (fam i).hQ)
    have hmA : 0 < mA := Finset.prod_pos (fun i _ => (fam i).hA)
    let kX : Fin N → ℕ+ := fun i => ⟨mX / (fam i).X,
      Nat.div_pos (Nat.le_of_dvd hmX (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) (fam i).hX⟩
    let kQ : Fin N → ℕ+ := fun i => ⟨mQ / (fam i).Q,
      Nat.div_pos (Nat.le_of_dvd hmQ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) (fam i).hQ⟩
    let kA : Fin N → ℕ+ := fun i => ⟨mA / (fam i).A,
      Nat.div_pos (Nat.le_of_dvd hmA (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) (fam i).hA⟩
    refine ⟨fun i => repeatTable (fam i) (kX i) (kQ i) (kA i), fun i => ?_, fun i => ?_⟩
    · refine ⟨?_, ?_, ?_, R_J_repeatTable (fam i) (kX i) (kQ i) (kA i) D hD0.le⟩
      · exact Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      · exact Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      · exact Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    · rw [R_J_repeatTable]
      exact condStrict_halts_iff C hS D r0 hD0 hD1 hr0 i.1
  · intro _mX _mQ _mA _emb _ hspec
    refine ⟨id, C.comp_id, fun x => ?_⟩
    dsimp only [id]
    refine ⟨(hspec x).1, fun hlt => ?_⟩
    by_contra hnh
    exact absurd hlt (not_lt.mpr ((hspec x).2 hnh))

/-- §20.2 Index set of partial recursive codes with finite range (`FiniteEnumSet`). -/
def FiniteEnumSet : ℕ → Prop :=
  fun e => ∃ B : ℕ, ∀ s t v : ℕ, evalStep e s t = some v → v < B

/-- §20.3–§20.6 Structural `Σ⁰₂` kernel without `S`:
    1) `AttainingBlockSet` exact `R_b/b` minimality equivalence and `Sigma02` membership;
    2) Unconditional `Sigma02`-completeness of `FiniteEnumSet` (§20.2);
    3) §20.6 reduction from any computable `e/2`-good block selector to an `e`-approximator. -/
private lemma finiteEnumSet_in_Sigma02 :
    Sigma02 mathlibComputableModel FiniteEnumSet := by
  let R : ℕ → ℕ → ℕ → Bool := fun e B st =>
    let p := Nat.unpair st
    match evalStep e p.1 p.2 with
    | some v => decide (v < B)
    | none => true
  have hR_prim : Primrec (fun t : ℕ × ℕ × ℕ => R t.1 t.2.1 t.2.2) := by
    have hev := evalStep_primrec.comp (Primrec.pair
      (Primrec.pair (Primrec.fst : Primrec (fun t : ℕ × ℕ × ℕ => t.1))
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd))))
    have hv : Primrec (fun p : (ℕ × ℕ × ℕ) × ℕ => p.2) := Primrec.snd
    have hB : Primrec (fun p : (ℕ × ℕ × ℕ) × ℕ => p.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hopt := Primrec.option_casesOn hev (Primrec.const true)
      (Primrec.to₂ ((PrimrecRel.decide Primrec.nat_lt).comp hv hB))
    exact hopt.of_eq (fun t => by dsimp [R]; cases evalStep t.1 _ _ <;> rfl)
  refine ⟨R, primrec_to_compPred3 hR_prim, fun e => ?_⟩
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, fun st => ?_⟩
    dsimp [R]
    cases hv : evalStep e (Nat.unpair st).1 (Nat.unpair st).2 with
    | none => rfl
    | some v => exact decide_eq_true (hB _ _ _ hv)
  · rintro ⟨B, hB⟩
    refine ⟨B, fun s t v hv => ?_⟩
    have h1 := hB (Nat.pair s t)
    dsimp [R] at h1
    rw [Nat.unpair_pair, hv] at h1
    exact of_decide_eq_true h1

private lemma leastGood_fold_le (L : List ℕ) (p : ℕ → Bool) (d i₀ : ℕ)
    (hi₀ : i₀ ∈ L) (hp0 : p i₀ = true) :
    L.foldr (fun i acc => if p i then (if i < acc then i else acc) else acc) d ≤ i₀ := by
  induction L with
  | nil => simp at hi₀
  | cons _ _ ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hi₀ with rfl | hi_tl
    · simp only [hp0, ↓reduceIte]
      split_ifs <;> omega
    · have htl := ih hi_tl
      split_ifs <;> omega

private lemma leastGood_fold_ge (L : List ℕ) (p : ℕ → Bool) (d B : ℕ)
    (hp : ∀ i ∈ L, i < B → p i = false) (hBd : B ≤ d) :
    B ≤ L.foldr (fun i acc => if p i then (if i < acc then i else acc) else acc) d := by
  induction L with
  | nil => exact hBd
  | cons a _ ih =>
    simp only [List.foldr_cons]
    have htl := ih (fun i hi => hp i (List.mem_cons_of_mem a hi))
    split_ifs with hpa
    · by_contra hltB
      have ha_lt : a < B := lt_of_not_ge hltB
      have hfalse := hp a List.mem_cons_self ha_lt
      simp [hpa] at hfalse
    · exact htl
    · exact htl

private lemma sigma02_reduces_to_finiteEnumSet (L : ℕ → Prop)
    (hL : Sigma02 mathlibComputableModel L) :
    ManyOneReducible mathlibComputableModel L FiniteEnumSet := by
  obtain ⟨R, hR_comp, hR_spec⟩ := hL
  have hR_code_ex : ∃ cR : Nat.Partrec.Code,
      ∀ (x i j : ℕ),
        cR.eval (Encodable.encode (x, i, j)) = Part.some (Encodable.encode (R x i j)) := by
    have hcomp_enc : Computable (fun t : ℕ × ℕ × ℕ => Encodable.encode (R t.1 t.2.1 t.2.2)) :=
      Computable.encode.comp hR_comp
    have hpart : Nat.Partrec (fun n : ℕ =>
        match Encodable.decode (α := ℕ × ℕ × ℕ) n with
        | some t' => Part.some (Encodable.encode (R t'.1 t'.2.1 t'.2.2))
        | none => Part.some 0) := by
      have htot := Computable.option_casesOn (Computable.decode (α := ℕ × ℕ × ℕ))
        (Computable.const 0) (Computable.to₂ (hcomp_enc.comp Computable.snd))
      exact (Partrec.nat_iff.mp htot.partrec).of_eq (fun n => by simp)
    obtain ⟨cR, hcR⟩ := Nat.Partrec.Code.exists_code.mp hpart
    exact ⟨cR, fun x i j => by rw [hcR]; simp⟩
  obtain ⟨cR, hcR⟩ := hR_code_ex
  let eR : ℕ := Encodable.encode cR
  let R_prim : ℕ → ℕ → ℕ → Bool := fun x i jt =>
    let p := Nat.unpair jt
    decide (evalStep eR (Encodable.encode (x, i, p.1)) p.2 ≠ some (Encodable.encode false))
  have hR_prim_ok : Primrec (fun u : ℕ × ℕ × ℕ => R_prim u.1 u.2.1 u.2.2) := by
    have ux : Primrec (fun u : ℕ × ℕ × ℕ => u.1) := Primrec.fst
    have ui : Primrec (fun u : ℕ × ℕ × ℕ => u.2.1) := Primrec.fst.comp Primrec.snd
    have ujt : Primrec (fun u : ℕ × ℕ × ℕ => u.2.2) := Primrec.snd.comp Primrec.snd
    have hev := evalStep_primrec.comp (Primrec.pair (Primrec.pair (Primrec.const eR)
      (Primrec.encode.comp (Primrec.pair ux (Primrec.pair ui
        (Primrec.fst.comp (Primrec.unpair.comp ujt))))))
      (Primrec.snd.comp (Primrec.unpair.comp ujt)))
    exact Primrec.not.comp ((PrimrecRel.decide Primrec.eq).comp
      hev (Primrec.const (some (Encodable.encode false))))
  have hR_prim_iff : ∀ x i, (∀ j, R x i j = true) ↔ (∀ jt, R_prim x i jt = true) := by
    intro x i
    constructor
    · intro hj jt
      change decide (evalStep eR (Encodable.encode (x, i, (Nat.unpair jt).1))
        (Nat.unpair jt).2 ≠ some (Encodable.encode false)) = true
      rw [decide_eq_true_iff]
      intro hbad
      unfold evalStep at hbad
      rw [Denumerable.ofNat_encode] at hbad
      have hmem := Nat.Partrec.Code.evaln_sound hbad
      rw [hcR] at hmem
      have heq := Encodable.encode_injective (Part.mem_some_iff.mp hmem).symm
      have ht := hj (Nat.unpair jt).1
      simp_all
    · intro hjt j
      by_contra hfalse
      have hf : R x i j = false := by cases h : R x i j <;> simp_all
      have hmem : Encodable.encode false ∈ cR.eval (Encodable.encode (x, i, j)) := by
        rw [hcR, hf]; exact Part.mem_some _
      obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
      have h1 := hjt (Nat.pair j t)
      change decide (evalStep eR (Encodable.encode (x, i, (Nat.unpair (Nat.pair j t)).1))
        (Nat.unpair (Nat.pair j t)).2 ≠ some (Encodable.encode false)) = true at h1
      rw [Nat.unpair_pair] at h1
      have h1' := of_decide_eq_true h1
      unfold evalStep at h1'
      rw [Denumerable.ofNat_encode, ht] at h1'
      exact h1' rfl
  let leastGood : ℕ → ℕ → ℕ := fun x s =>
    (List.range (s + 1)).foldr (fun i acc =>
      if allRange (s + 1) (fun jt => R_prim x i jt) then
        (if i < acc then i else acc)
      else acc) (s + 1)
  have hlg_prim : Primrec₂ leastGood := by
    refine Primrec₂.mk ?_
    have hx : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
    have hs : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
    have hR_pair : Primrec₂ (fun (pi : (ℕ × ℕ) × ℕ) (jt : ℕ) => R_prim pi.1.1 pi.2 jt) := by
      refine Primrec₂.mk ?_
      have rpi : Primrec (fun u : ((ℕ × ℕ) × ℕ) × ℕ => u.1) := Primrec.fst
      have rjt : Primrec (fun u : ((ℕ × ℕ) × ℕ) × ℕ => u.2) := Primrec.snd
      exact hR_prim_ok.comp (Primrec.pair (hx.comp (Primrec.fst.comp rpi))
        (Primrec.pair (Primrec.snd.comp rpi) rjt))
    have hall := primrec_allRange (Primrec.succ.comp (hs.comp Primrec.fst)) hR_pair
    have hfold_step : Primrec₂ (fun (p : ℕ × ℕ) (ia : ℕ × ℕ) =>
        if (allRange (p.2 + 1) fun jt => R_prim p.1 ia.1 jt) = true then
          if ia.1 < ia.2 then ia.1 else ia.2
        else ia.2) := by
      refine Primrec₂.mk ?_
      have up : Primrec (fun u : (ℕ × ℕ) × (ℕ × ℕ) => u.1) := Primrec.fst
      have ui : Primrec (fun u : (ℕ × ℕ) × (ℕ × ℕ) => u.2.1) := Primrec.fst.comp Primrec.snd
      have uacc : Primrec (fun u : (ℕ × ℕ) × (ℕ × ℕ) => u.2.2) := Primrec.snd.comp Primrec.snd
      have hall_u := hall.comp (Primrec.pair up ui)
      have hmin := Primrec.ite (Primrec.nat_lt.comp ui uacc) ui uacc
      exact Primrec.ite (Primrec.eq.comp hall_u (Primrec.const true)) hmin uacc
    exact Primrec.list_foldr (Primrec.list_range.comp (Primrec.succ.comp hs))
      (Primrec.succ.comp hs) hfold_step
  have hlg_part : Nat.Partrec (fun xs : ℕ =>
      Part.some (leastGood (Nat.unpair xs).1 (Nat.unpair xs).2)) :=
    Partrec.nat_iff.mp
      (Computable.partrec (Computable.comp
        (hlg_prim.to_comp : Computable (fun p : ℕ × ℕ => leastGood p.1 p.2))
        Primrec.unpair.to_comp))
  obtain ⟨c_enum, hc_enum⟩ := Nat.Partrec.Code.exists_code.mp hlg_part
  let f : ℕ → ℕ := fun x => Encodable.encode (Nat.Partrec.Code.curry c_enum x)
  have hf_comp : mathlibComputableModel.ComputableFn f :=
    (Primrec.encode.comp (Nat.Partrec.Code.primrec₂_curry.comp
      (Primrec.const c_enum) Primrec.id)).to_comp
  have heval_lg : ∀ x s t v, evalStep (f x) s t = some v → v = leastGood x s := by
    intro x s t v hv
    unfold evalStep at hv
    dsimp [f] at hv
    rw [Denumerable.ofNat_encode] at hv
    have hmem := Nat.Partrec.Code.evaln_sound hv
    rw [Nat.Partrec.Code.eval_curry, hc_enum] at hmem
    dsimp only at hmem
    rw [Nat.unpair_pair] at hmem
    exact (Part.mem_some_iff.mp hmem).symm
  have hex_step : ∀ x s, ∃ t, evalStep (f x) s t = some (leastGood x s) := by
    intro x s
    have hmem : leastGood x s ∈
        (Denumerable.ofNat Nat.Partrec.Code (f x)).eval s := by
      dsimp [f]
      rw [Denumerable.ofNat_encode, Nat.Partrec.Code.eval_curry, hc_enum]
      dsimp only
      rw [Nat.unpair_pair]
      exact Part.mem_some _
    exact Nat.Partrec.Code.evaln_complete.mp hmem
  refine ⟨f, hf_comp, fun x => ?_⟩
  rw [hR_spec x]
  constructor
  · rintro ⟨i₀, hi₀⟩
    have hi₀' : ∀ jt, R_prim x i₀ jt = true := (hR_prim_iff x i₀).mp hi₀
    refine ⟨i₀ + 1, fun s t v hv => ?_⟩
    rw [heval_lg x s t v hv]
    by_cases hs : s < i₀
    · have hle_d : leastGood x s ≤ s + 1 := by
        dsimp [leastGood]
        clear hi₀ hi₀' hv heval_lg
        induction List.range (s + 1) with
        | nil => exact le_rfl
        | cons _ _ ih =>
          simp only [List.foldr_cons]
          split_ifs <;> omega
      omega
    · have hle_s : i₀ ≤ s := le_of_not_gt hs
      have hall : allRange (s + 1) (fun jt => R_prim x i₀ jt) = true := by
        rw [allRange_iff]; intro jt _; exact hi₀' jt
      have hmem : i₀ ∈ List.range (s + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hle_s)
      have hle := leastGood_fold_le (List.range (s + 1))
        (fun i => allRange (s + 1) (fun jt => R_prim x i jt)) (s + 1) i₀ hmem hall
      exact Nat.lt_succ_of_le hle
  · intro hfin
    obtain ⟨B, hB⟩ := hfin
    by_contra hnone
    have hbad : ∀ i : Fin (B + 1), ∃ jt : ℕ, R_prim x i.1 jt = false := by
      intro i
      by_contra hall_t
      have hall_jt : ∀ jt, R_prim x i.1 jt = true := by
        intro jt
        cases h : R_prim x i.1 jt with
        | true => rfl
        | false => exact False.elim (hall_t ⟨jt, h⟩)
      exact hnone ⟨i.1, (hR_prim_iff x i.1).mpr hall_jt⟩
    let S_max := Finset.univ.sup' (fin_univ_nonempty (Nat.succ_pos B))
      (fun i : Fin (B + 1) => Classical.choose (hbad i))
    let s := max B S_max
    have hp_false : ∀ i ∈ List.range (s + 1), i < B →
        allRange (s + 1) (fun jt => R_prim x i jt) = false := by
      intro i _ hiB
      have hi_lt : i < B + 1 := Nat.lt_succ_of_lt hiB
      let jBad := Classical.choose (hbad ⟨i, hi_lt⟩)
      have hj_false : R_prim x i jBad = false := Classical.choose_spec (hbad ⟨i, hi_lt⟩)
      have hj_le : jBad ≤ S_max :=
        Finset.le_sup' (fun k : Fin (B + 1) => Classical.choose (hbad k)) (Finset.mem_univ _)
      have hj_lt : jBad < s + 1 := Nat.lt_succ_of_le (le_trans hj_le (le_max_right _ _))
      cases hall_c : allRange (s + 1) (fun jt => R_prim x i jt) with
      | false => rfl
      | true =>
        have ht := (allRange_iff (s + 1) (fun jt => R_prim x i jt)).mp hall_c jBad hj_lt
        rw [hj_false] at ht; simp at ht
    have hgeB := leastGood_fold_ge (List.range (s + 1))
      (fun i => allRange (s + 1) (fun jt => R_prim x i jt)) (s + 1) B hp_false
      (le_trans (le_max_left B S_max) (Nat.le_succ s))
    obtain ⟨t, ht⟩ := hex_step x s
    have hltB := hB s t (leastGood x s) ht
    exact absurd hgeB (not_le_of_gt hltB)

private def blockSelPred (D δ : ℚ) (bSel : ℕ → ℕ+) (x z : ℕ) : Bool :=
  match decodeLossTableData x with
  | none => true
  | some d =>
    let n := (Nat.unpair z).1
    let p2 := Nat.unpair (Nat.unpair z).2
    let wGt := p2.1
    let wLt := p2.2
    let rLow := ratRepMul (false, n, 1) (ratToRatRep δ)
    let rHigh := ratRepMul (false, n + 2, 1) (ratToRatRep δ)
    (decide (n = 0) || checkRbDivGt d (bSel x).1 (ratToRatRep D) rLow wGt) &&
      checkRbDivLt d (bSel x).1 (ratToRatRep D) rHigh wLt

private lemma blockSelPred_some (D δ : ℚ) (bSel : ℕ → ℕ+) {x z : ℕ} {d : LossTableData}
    (hd : decodeLossTableData x = some d) :
    blockSelPred D δ bSel x z =
      ((decide ((Nat.unpair z).1 = 0) ||
        checkRbDivGt d (bSel x).1 (ratToRatRep D)
          (ratRepMul (false, (Nat.unpair z).1, 1) (ratToRatRep δ))
          (Nat.unpair (Nat.unpair z).2).1) &&
        checkRbDivLt d (bSel x).1 (ratToRatRep D)
          (ratRepMul (false, (Nat.unpair z).1 + 2, 1) (ratToRatRep δ))
          (Nat.unpair (Nat.unpair z).2).2) := by
  unfold blockSelPred; rw [hd]

private lemma computable_blockSel_to_approx (D : ℚ) (hD0 : 0 < D) (hD1 : D < 1)
    (e : ℚ) (he : 0 < e) (bSel : ℕ → ℕ+) (hb_comp : Computable (fun x => (bSel x).1))
    (hsel : ∀ T : LossTable,
      R_b T (bSel (encodeLossTable T)) D / ((bSel (encodeLossTable T)).1 : ℝ) ≤
        R_J T D hD0.le + (e : ℝ) / 2) :
    ∃ approx : ℕ → ℕ, Computable approx ∧
      ∀ T : LossTable, ∃ q : ℚ, approx (encodeLossTable T) = encodeRat q ∧
        |(q : ℝ) - R_J T D hD0.le| ≤ (e : ℝ) := by
  let δ : ℚ := e / 4
  have hδ : 0 < δ := by dsimp [δ]; exact div_pos he (by norm_num)
  let pred : ℕ → ℕ → Bool := blockSelPred D δ bSel
  have hpred_comp : Computable₂ pred := by
    change Computable (fun p : ℕ × ℕ => pred p.1 p.2)
    have hx : Computable (fun p : ℕ × ℕ => p.1) := Computable.fst
    have hz : Computable (fun p : ℕ × ℕ => p.2) := Computable.snd
    have hwGt : Computable (fun p : ℕ × ℕ => (Nat.unpair (Nat.unpair p.2).2).1) :=
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).to_comp.comp hz
    have hwLt : Computable (fun p : ℕ × ℕ => (Nat.unpair (Nat.unpair p.2).2).2) :=
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).to_comp.comp hz
    have hrLow : Computable (fun p : ℕ × ℕ => ratRepMul (false, (Nat.unpair p.2).1, 1)
        (ratToRatRep δ)) :=
      (primrec_ratRepMul.comp (Primrec.pair (Primrec.const false)
        (Primrec.pair (Primrec.fst.comp Primrec.unpair) (Primrec.const 1)))
        (Primrec.const (ratToRatRep δ))).to_comp.comp hz
    have hrHigh : Computable (fun p : ℕ × ℕ => ratRepMul (false, (Nat.unpair p.2).1 + 2, 1)
        (ratToRatRep δ)) :=
      (primrec_ratRepMul.comp (Primrec.pair (Primrec.const false)
        (Primrec.pair (Primrec.succ.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.unpair)))
          (Primrec.const 1)))
        (Primrec.const (ratToRatRep δ))).to_comp.comp hz
    have hb_p : Computable (fun p : ℕ × ℕ => (bSel p.1).1) := hb_comp.comp hx
    have hgt_b := primrec_checkRbDivGt.to_comp.comp (Computable.pair
      (Computable.pair Computable.snd
        (Computable.pair (hb_p.comp Computable.fst)
          (Computable.pair (Computable.const (ratToRatRep D)) (hrLow.comp Computable.fst))))
      (hwGt.comp Computable.fst))
    have hlt_b := primrec_checkRbDivLt.to_comp.comp (Computable.pair
      (Computable.pair Computable.snd
        (Computable.pair (hb_p.comp Computable.fst)
          (Computable.pair (Computable.const (ratToRatRep D)) (hrHigh.comp Computable.fst))))
      (hwLt.comp Computable.fst))
    have hcond_n : Computable (fun q : (ℕ × ℕ) × LossTableData =>
        decide ((Nat.unpair q.1.2).1 = 0)) :=
      (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0)).to_comp.comp
        (hz.comp Computable.fst)
    have hbody : Computable (fun q : (ℕ × ℕ) × LossTableData =>
        (decide ((Nat.unpair q.1.2).1 = 0) ||
          checkRbDivGt q.2 (bSel q.1.1).1 (ratToRatRep D)
            (ratRepMul (false, (Nat.unpair q.1.2).1, 1) (ratToRatRep δ))
            (Nat.unpair (Nat.unpair q.1.2).2).1) &&
          checkRbDivLt q.2 (bSel q.1.1).1 (ratToRatRep D)
            (ratRepMul (false, (Nat.unpair q.1.2).1 + 2, 1) (ratToRatRep δ))
            (Nat.unpair (Nat.unpair q.1.2).2).2) := by
      refine (Computable.cond hcond_n
        (Computable.cond hlt_b (Computable.const true) (Computable.const false))
        (Computable.cond hgt_b
          (Computable.cond hlt_b (Computable.const true) (Computable.const false))
          (Computable.const false))).of_eq (fun q => ?_)
      dsimp only [cond]
      cases decide ((Nat.unpair q.1.2).1 = 0)
      · cases checkRbDivGt q.2 (bSel q.1.1).1 (ratToRatRep D)
            (ratRepMul (false, (Nat.unpair q.1.2).1, 1) (ratToRatRep δ))
            (Nat.unpair (Nat.unpair q.1.2).2).1 <;>
          cases checkRbDivLt q.2 (bSel q.1.1).1 (ratToRatRep D)
            (ratRepMul (false, (Nat.unpair q.1.2).1 + 2, 1) (ratToRatRep δ))
            (Nat.unpair (Nat.unpair q.1.2).2).2 <;> rfl
      · cases checkRbDivLt q.2 (bSel q.1.1).1 (ratToRatRep D)
            (ratRepMul (false, (Nat.unpair q.1.2).1 + 2, 1) (ratToRatRep δ))
            (Nat.unpair (Nat.unpair q.1.2).2).2 <;> rfl
    have hdOpt := primrec_decodeLossTableData.to_comp.comp hx
    have hres := Computable.option_casesOn hdOpt (Computable.const true)
      (Computable.to₂ hbody)
    exact hres.of_eq (fun p => by
      dsimp [pred, blockSelPred]
      cases decodeLossTableData p.1 <;> rfl)
  have hmul_can : ∀ n : ℕ, ratRepMul (false, n, 1) (ratToRatRep δ) =
      ratToRatRep ((n : ℚ) * δ) := by
    intro n
    have hcan : ratRepCanonical (ratRepMul (false, n, 1) (ratToRatRep δ)) = true :=
      ch04_ratRepCanonical_mul _ _
    have hval : ratRepToRat (ratRepMul (false, n, 1) (ratToRatRep δ)) = (n : ℚ) * δ := by
      rw [ratRepToRat_mul, ratRepToRat_ratToRatRep]
      simp [ratRepToRat]
    have hn := ratToRatRep_ratRepToRat_of_canonical _ hcan
    rw [hval] at hn
    exact hn.symm
  have htot : ∀ x : ℕ, ∃ z : ℕ, pred x z = true := by
    intro x
    cases hd : decodeLossTableData x with
    | none => exact ⟨0, by dsimp [pred, blockSelPred]; rw [hd]⟩
    | some d =>
      obtain ⟨T, hT, _⟩ := decodeLossTableData_some_imp x d hd
      have hdec : decodeLossTableData (encodeLossTable T) = some d := by rw [← hT]; exact hd
      let b := bSel x
      let y : ℝ := R_b T b D / (b.1 : ℝ)
      have hy_nn : 0 ≤ y := div_nonneg (R_b_nonneg T b D hD0.le) (Nat.cast_nonneg _)
      have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
      let m : ℕ := Nat.floor (y / (δ : ℝ))
      have hm_le : (m : ℝ) * (δ : ℝ) ≤ y := by
        have := Nat.floor_le (div_nonneg hy_nn hδR.le)
        exact (le_div_iff₀ hδR).mp this
      have hy_lt : y < ((m + 1 : ℕ) : ℝ) * (δ : ℝ) := by
        have := Nat.lt_floor_add_one (y / (δ : ℝ))
        push_cast at this ⊢
        exact (div_lt_iff₀ hδR).mp this
      dsimp only [y] at hm_le hy_lt
      have hex_nw : ∃ (n wGt wLt : ℕ),
          (decide (n = 0) || checkRbDivGt d b.1 (ratToRatRep D)
            (ratToRatRep ((n : ℚ) * δ)) wGt) = true ∧
          checkRbDivLt d b.1 (ratToRatRep D)
            (ratToRatRep (((n + 2 : ℕ) : ℚ) * δ)) wLt = true := by
        by_cases hm0 : m = 0
        · have hlt2 : R_b T b D / (b.1 : ℝ) < ((((0 + 2 : ℕ) : ℚ) * δ : ℚ) : ℝ) := by
            rw [hm0] at hy_lt; push_cast at hy_lt ⊢; linarith
          obtain ⟨wLt, hwLt⟩ :=
            (R_b_div_lt_iff_exists_checkRbDivLt T hdec b (r := (((0 + 2 : ℕ) : ℚ) * δ)) hD0).mp
              hlt2
          exact ⟨0, 0, wLt, by simp, hwLt⟩
        · by_cases heq : (m : ℝ) * (δ : ℝ) = R_b T b D / (b.1 : ℝ)
          · let n := m - 1
            have hn2 : n + 2 = m + 1 := by omega
            have hlt2 : R_b T b D / (b.1 : ℝ) < ((((n + 2 : ℕ) : ℚ) * δ : ℚ) : ℝ) := by
              rw [hn2]; push_cast; linarith [hy_lt]
            obtain ⟨wLt, hwLt⟩ :=
              (R_b_div_lt_iff_exists_checkRbDivLt T hdec b
                (r := (((n + 2 : ℕ) : ℚ) * δ)) hD0).mp hlt2
            by_cases hn0 : n = 0
            · exact ⟨n, 0, wLt, by simp [hn0], hwLt⟩
            · have hgt1 : (((n : ℚ) * δ : ℚ) : ℝ) < R_b T b D / (b.1 : ℝ) := by
                rw [← heq]; push_cast
                have hn_lt : (n : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : n < m)
                exact mul_lt_mul_of_pos_right hn_lt hδR
              obtain ⟨wGt, hwGt⟩ :=
                (R_b_div_gt_iff_exists_checkRbDivGt T hdec b (r := ((n : ℚ) * δ)) hD0.le).mp hgt1
              exact ⟨n, wGt, wLt, by simp [hwGt], hwLt⟩
          · have hgt1 : (((m : ℚ) * δ : ℚ) : ℝ) < R_b T b D / (b.1 : ℝ) := by
              push_cast; exact lt_of_le_of_ne hm_le heq
            have hlt2 : R_b T b D / (b.1 : ℝ) < ((((m + 2 : ℕ) : ℚ) * δ : ℚ) : ℝ) := by
              push_cast at hy_lt ⊢; linarith
            obtain ⟨wGt, hwGt⟩ :=
              (R_b_div_gt_iff_exists_checkRbDivGt T hdec b (r := ((m : ℚ) * δ)) hD0.le).mp hgt1
            obtain ⟨wLt, hwLt⟩ :=
              (R_b_div_lt_iff_exists_checkRbDivLt T hdec b
                (r := (((m + 2 : ℕ) : ℚ) * δ)) hD0).mp hlt2
            exact ⟨m, wGt, wLt, by simp [hwGt], hwLt⟩
      rcases hex_nw with ⟨n, wGt, wLt, h1, h2⟩
      refine ⟨Nat.pair n (Nat.pair wGt wLt), ?_⟩
      dsimp only [pred]
      rw [blockSelPred_some D δ bSel hd, Nat.unpair_pair, Nat.unpair_pair,
        hmul_can n, hmul_can (n + 2)]
      exact Bool.and_eq_true_iff.mpr ⟨h1, h2⟩
  have hpart_find := Partrec.rfind hpred_comp.partrec₂
  have hfind_comp : Computable (fun x : ℕ => Nat.find (htot x)) := by
    refine hpart_find.of_eq (fun x => ?_)
    rw [Part.eq_some_iff, Nat.mem_rfind]
    refine ⟨?_, fun {m} hm => ?_⟩
    · rw [← Nat.find_spec (htot x)]
      exact Part.mem_some _
    · have hfm : pred x m = false := by
        cases hp : pred x m
        · rfl
        · exact False.elim (Nat.find_min (htot x) hm hp)
      rw [← hfm]
      exact Part.mem_some _
  let outFn : ℕ → ℕ := fun x =>
    let n := (Nat.unpair (Nat.find (htot x))).1
    encodeRatRep (ratRepMul (false, n + 1, 1) (ratToRatRep δ))
  have hout_comp : Computable outFn :=
    (primrec_encodeRatRep.comp (primrec_ratRepMul.comp
      (Primrec.pair (Primrec.const false)
        (Primrec.pair (Primrec.succ.comp (Primrec.fst.comp Primrec.unpair)) (Primrec.const 1)))
      (Primrec.const (ratToRatRep δ)))).to_comp.comp hfind_comp
  refine ⟨outFn, hout_comp, fun T => ?_⟩
  let x := encodeLossTable T
  let n := (Nat.unpair (Nat.find (htot x))).1
  let q : ℚ := ((n + 1 : ℕ) : ℚ) * δ
  refine ⟨q, ?_, ?_⟩
  · dsimp [outFn, x]; rw [hmul_can (n + 1), encodeRat_eq_encodeRatRep]
  · have hspec := Nat.find_spec (htot x)
    obtain ⟨rs, hdec, _⟩ := decodeLossTableData_encodeLossTable T
    let dT : LossTableData := (T.X, T.Q, T.A, rs)
    have hdec_x : decodeLossTableData x = some dT := by dsimp [x, dT]; exact hdec
    dsimp only [pred] at hspec
    rw [blockSelPred_some D δ bSel hdec_x, hmul_can n, hmul_can (n + 2)] at hspec
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hspec
    let b := bSel (encodeLossTable T)
    have hlow : ((n : ℚ) * δ : ℝ) ≤ R_b T b D / (b.1 : ℝ) := by
      rcases hspec.1 with hn0 | hgt
      · have hn_zero : n = 0 := hn0
        rw [hn_zero]
        simp only [Nat.cast_zero, Rat.cast_zero, zero_mul]
        exact div_nonneg (R_b_nonneg T b D hD0.le) (Nat.cast_nonneg _)
      · simpa only [Rat.cast_mul] using
          ((R_b_div_gt_iff_exists_checkRbDivGt T hdec b (r := ((n : ℚ) * δ)) hD0.le).mpr
            ⟨_, hgt⟩).le
    have hhigh : R_b T b D / (b.1 : ℝ) < (((n + 2 : ℕ) : ℚ) * δ : ℝ) := by
      simpa only [Rat.cast_mul] using
        (R_b_div_lt_iff_exists_checkRbDivLt T hdec b
          (r := (((n + 2 : ℕ) : ℚ) * δ)) hD0).mpr ⟨_, hspec.2⟩
    have hq_diff : |(q : ℝ) - R_b T b D / (b.1 : ℝ)| ≤ (δ : ℝ) := by
      rw [abs_sub_le_iff]
      have hqR : (q : ℝ) = ((n : ℚ) * δ : ℝ) + (δ : ℝ) := by dsimp [q]; push_cast; ring
      have hhigh' : (((n + 2 : ℕ) : ℚ) * δ : ℝ) = ((n : ℚ) * δ : ℝ) + 2 * (δ : ℝ) := by
        push_cast; ring
      constructor <;> linarith
    have hRJ_le : R_J T D hD0.le ≤ R_b T b D / (b.1 : ℝ) := by
      have hbr := (operational_bridge_R_C_eq_R_L_eq_R_1 T D hD0.le hD1.le).2.2
      rw [hbr]
      have hbdd : BddBelow (Set.range fun b' : ℕ+ => R_b T b' D / (b'.1 : ℝ)) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨b', rfl⟩
        exact div_nonneg (R_b_nonneg T b' D hD0.le) (Nat.cast_nonneg _)
      exact ciInf_le hbdd b
    have hRb_le := hsel T
    have htri := abs_sub_le (q : ℝ) (R_b T b D / (b.1 : ℝ)) (R_J T D hD0.le)
    have hR_diff : |R_b T b D / (b.1 : ℝ) - R_J T D hD0.le| ≤ (e : ℝ) / 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hRJ_le)]; linarith
    have hδ_le : (δ : ℝ) ≤ (e : ℝ) / 2 := by dsimp [δ]; push_cast; linarith
    linarith

/-- §20.3–§20.6 Structural `Σ⁰₂` kernel without `S`:
    1) `AttainingBlockSet` exact `R_b/b` minimality equivalence and `Sigma02` membership;
    2) Unconditional `Sigma02`-completeness of `FiniteEnumSet` (§20.2);
    3) §20.6 reduction from any computable `e/2`-good block selector to an `e`-approximator. -/
theorem attaining_block_Sigma02_direct (D : ℚ) (hD0 : 0 < D) (hD1 : D < 1) :
    (Sigma02 mathlibComputableModel (AttainingBlockSet D hD0.le) ∧
     ∀ T : LossTable,
       (∃ b : ℕ+, R_J T D hD0.le = R_b T b D / (b.1 : ℝ)) ↔
         (∃ b : ℕ+, ∀ n : ℕ+, R_b T b D / (b.1 : ℝ) ≤ R_b T n D / (n.1 : ℝ))) ∧
    (Sigma02 mathlibComputableModel FiniteEnumSet ∧
     ∀ L : ℕ → Prop, Sigma02 mathlibComputableModel L →
       ManyOneReducible mathlibComputableModel L FiniteEnumSet) ∧
    (∀ (e : ℚ) (_he : 0 < e) (bSel : ℕ → ℕ+),
      Computable (fun x => (bSel x).1) →
      (∀ T : LossTable,
        R_b T (bSel (encodeLossTable T)) D / ((bSel (encodeLossTable T)).1 : ℝ) ≤
          R_J T D hD0.le + (e : ℝ) / 2) →
      ∃ approx : ℕ → ℕ, Computable approx ∧
        ∀ T : LossTable, ∃ q : ℚ, approx (encodeLossTable T) = encodeRat q ∧
          |(q : ℝ) - R_J T D hD0.le| ≤ (e : ℝ)) := by
  refine ⟨⟨attaining_block_in_Sigma02 D hD0 hD1.le, fun T => ?_⟩,
    ⟨finiteEnumSet_in_Sigma02, sigma02_reduces_to_finiteEnumSet⟩,
    fun e he bSel hb_comp hsel => computable_blockSel_to_approx D hD0 hD1 e he bSel hb_comp hsel⟩
  have hbridge := (operational_bridge_R_C_eq_R_L_eq_R_1 T D hD0.le hD1.le).2.2
  have hbdd : BddBelow (Set.range fun n : ℕ+ => R_b T n D / (n.1 : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (R_b_nonneg T n D hD0.le) (Nat.cast_nonneg _)
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, fun n => ?_⟩
    rw [← hb, hbridge]
    exact ciInf_le hbdd n
  · rintro ⟨b, hb⟩
    refine ⟨b, le_antisymm ?_ ?_⟩
    · rw [hbridge]; exact ciInf_le hbdd b
    · rw [hbridge]; exact le_ciInf hb

/-- §20.7 Conditional recognition theorem combining `recognition_in_Sigma03`,
    `cofinite_or_noncomputable_index_reduction`, `Liouville_transcendence_criterion`, and `hS`. -/
theorem recognition_Sigma03_cond (C : ComputableModel) (hS : BCVIIPromise C)
    (D r0 : ℚ) (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) :
    (Sigma03 mathlibComputableModel (ComputableRateSet D hD0.le) ∧
     Sigma03 mathlibComputableModel (RationalRateSet D hD0.le) ∧
     Sigma03 mathlibComputableModel (AlgebraicRateSet D hD0.le)) ∧
    (∀ S : ℕ → Prop, Sigma03 mathlibComputableModel S →
      ManyOneReducible mathlibComputableModel S (CofSet mathlibComputableModel)) ∧
    (∀ (S : ℕ → Prop) (L : ℕ → LossTable),
      Computable (fun x => encodeLossTable (L x)) →
      (∀ x, (S x → ∃ q : ℚ, R_J (L x) D hD0.le = (q : ℝ)) ∧
        (¬ S x → ∀ n : ℕ, ∃ (p : ℤ) (q : ℕ), 1 < q ∧
          R_J (L x) D hD0.le ≠ (p : ℝ) / (q : ℝ) ∧
          |R_J (L x) D hD0.le - (p : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) ^ n))) →
      ManyOneReducible mathlibComputableModel S (AlgebraicRateSet D hD0.le) ∧
      ManyOneReducible mathlibComputableModel S (RationalRateSet D hD0.le)) ∧
    ManyOneReducible C C.Halts
      (fun e => R_J (permTestToLossTable (hS.compile e) D r0 (condStrictRt hS D r0 e)) D hD0.le =
        (condStrictRt hS D r0 e : ℝ)) := by
  refine ⟨recognition_in_Sigma03 D hD0 hD1.le,
    fun S hSig => cofinite_or_noncomputable_index_reduction S hSig,
    fun S L hL_comp hL_spec => ?_, ⟨id, C.comp_id, fun e => ?_⟩⟩
  · refine ⟨⟨fun x => encodeLossTable (L x), hL_comp, fun x => ?_⟩,
      ⟨fun x => encodeLossTable (L x), hL_comp, fun x => ?_⟩⟩
    · constructor
      · intro hSx
        obtain ⟨q, hq⟩ := (hL_spec x).1 hSx
        refine ⟨L x, rfl, ?_⟩
        rw [hq]
        exact isAlgebraic_algebraMap q
      · rintro ⟨T, hT, halg⟩
        have hTeq : T = L x := encodeLossTable_injective hT.symm
        subst hTeq
        by_contra hnSx
        exact Liouville_transcendence_criterion (R_J (L x) D hD0.le) ((hL_spec x).2 hnSx) halg
    · constructor
      · intro hSx
        exact ⟨L x, rfl, (hL_spec x).1 hSx⟩
      · rintro ⟨T, hT, q, hq⟩
        have hTeq : T = L x := encodeLossTable_injective hT.symm
        subst hTeq
        by_contra hnSx
        have halg : IsAlgebraic ℚ (R_J (L x) D hD0.le) := by rw [hq]; exact isAlgebraic_algebraMap q
        exact Liouville_transcendence_criterion (R_J (L x) D hD0.le) ((hL_spec x).2 hnSx) halg
  · dsimp only [id]
    have hd := condStrictDelta_bounds hS D r0 hr0 e
    have hrt1 : r0 / 2 ≤ condStrictRt hS D r0 e := by unfold condStrictRt; linarith [hd.2]
    have hrt2 : condStrictRt hS D r0 e ≤ r0 := by unfold condStrictRt; linarith [hd.1]
    have hgt := permTest_gap_transfer (hS.compile e) hD0 hD1 hr0 hrt1 hrt2 hS.gap_bounds.1
    constructor
    · intro he
      exact hgt.1 (testValue_eq_one_of_exists_perfect (hS.yes_perfect e he))
    · intro heq
      by_contra hnh
      have hsound := hgt.2 (hS.no_sound e hnh)
      have hLF : 0 < (permTestLF (hS.compile e) D r0 : ℝ) := by
        exact_mod_cast permTestLF_pos (hS.compile e) D r0
      have hgap : 0 < (hS.gap : ℝ) := by exact_mod_cast hS.gap_bounds.1
      have hsq : 0 < ((hS.gap : ℝ) / (permTestLF (hS.compile e) D r0 : ℝ)) ^ 2 := by positivity
      linarith

end ConditionalReductions

end UMT2
