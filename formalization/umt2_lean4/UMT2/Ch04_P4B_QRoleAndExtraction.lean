/-
Copyright (c) 2026 UMT-2 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-2 Contributors
-/
module

public import UMT2.Basic
public import UMT2.Ch01_ModelAndLP
public import UMT2.Ch04_P0_Coding
public import UMT2.Ch04_P2_GridAndPermTest
public import UMT2.Ch04_P3_Combinatorics
public import UMT2.Ch04_P4A_OneRoleCoupling
public import UMT2.Ch04_P4B1_QRoleMaskVar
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
# UMT-2 Chapter 4 Part 4B: Q-Role Lift & Forced-Center Extraction
-/

@[expose] public section

namespace UMT2

open scoped BigOperators

section QRoleAndExtraction

private lemma qRole_ite_true_eq {α : Sort*} {c : Prop} [Decidable c] (a b : α) (h : c) :
    (if c then a else b) = a := by
  simp [h]

private lemma qRole_ite_false_eq {α : Sort*} {c : Prop} [Decidable c] (a b : α) (h : ¬c) :
    (if c then a else b) = b := by
  simp [h]

private lemma qRole_dite_true_eq {α : Sort*} {c : Prop} [Decidable c]
    (t : c → α) (e : ¬c → α) (h : c) :
    (if hc : c then t hc else e hc) = t h := by
  simp [h]

private lemma qRole_dite_false_eq {α : Sort*} {c : Prop} [Decidable c]
    (t : c → α) (e : ¬c → α) (h : ¬c) :
    (if hc : c then t hc else e hc) = e h := by
  simp [h]

private lemma qRole_fintype_sum_inst_congr {α : Type*} (inst1 inst2 : Fintype α) (f : α → ℝ) :
    @Finset.sum α ℝ _ (@Finset.univ α inst1) f =
      @Finset.sum α ℝ _ (@Finset.univ α inst2) f :=
  Finset.sum_congr (Finset.ext fun _ => ⟨fun _ => @Finset.mem_univ _ inst2 _,
    fun _ => @Finset.mem_univ _ inst1 _⟩) (fun _ _ => rfl)

private lemma qRole_isProbDist_fintype_congr {α : Type*} (inst1 inst2 : Fintype α)
    {p : α → ℝ} (hp : @IsProbDist α inst1 p) : @IsProbDist α inst2 p :=
  ⟨hp.1, (qRole_fintype_sum_inst_congr inst2 inst1 p).trans hp.2⟩

private lemma qRole_1role_edits_bound (P : CompilerParams) (b : ℕ+)
    (pRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (pFib pIdealFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (hpFib_prob : ∀ R, IsProbDist (pFib R))
    (γRaw : (Fin b.1 → Fin 4 → Fin P.q) × (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (uRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (γFib : (Fin b.1 → Fin 4 → Fin P.q) →
      ((∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
       (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ))
    (pSeedRaw : ((Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (γ_1role : Word P.M0 b.1 ×
      (((Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Fin 4 → Fin P.q) × Word P.M0 b.1) → ℝ)
    {u : ℝ} (hu0 : 0 < u)
    (hraw_def_le : (b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw ≤ (b.1 : ℝ) * u ^ 2)
    (hraw_cpl : IsProbDist γRaw ∧ margLeft γRaw = pRaw ∧ margRight γRaw = uRaw ∧
      ∑ RR' : (Fin b.1 → Fin 4 → Fin P.q) × (Fin b.1 → Fin 4 → Fin P.q),
        γRaw RR' * ∑ i : Fin b.1, (if RR'.1 i ≠ RR'.2 i then (1 : ℝ) else 0) ≤
        Real.sqrt (2 * (b.1 : ℝ) * ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw)))
    (_hfib_prob : ∀ R, IsProbDist (γFib R))
    (hfib_left : ∀ R, margLeft (γFib R) = pFib R)
    (_hfib_right : ∀ R, margRight (γFib R) = pIdealFib R)
    (hfib_bd : (∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
      ∑ yy' : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
        (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k),
        γFib R yy' * ∑ k : Fin (b.1 * (P.lSig + 1)),
          (if yy'.1 k ≠ yy'.2 k then (1 : ℝ) else 0)) ≤
      (b.1 : ℝ) * ((P.lSig : ℝ) + 6) * u)
    (hseed_marg : ∀ R_id R_tr : Fin b.1 → Fin 4 → Fin P.q,
      (∑ f : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Fin 4 → Fin P.q,
        if f R_id = R_tr then pSeedRaw f else 0) = condRightDist γRaw R_id R_tr)
    (hγ1_prob : IsProbDist γ_1role)
    (hγ1_eq : ∀ x_tr f y_id, γ_1role (x_tr, (f, y_id)) =
      if (rawFiberEquiv P b.1 x_tr).1 = f (rawFiberEquiv P b.1 y_id).1 then
        uRaw (rawFiberEquiv P b.1 y_id).1 * pSeedRaw f *
          γFib (f (rawFiberEquiv P b.1 y_id).1)
            ((rawFiberEquiv P b.1 x_tr).2, (rawFiberEquiv P b.1 y_id).2)
      else 0) :
    ∑ xy : Word P.M0 b.1 ×
        (((Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Fin 4 → Fin P.q) × Word P.M0 b.1),
      γ_1role xy * ∑ i : Fin b.1, (if xy.1 i ≠ xy.2.2 i then (1 : ℝ) else 0) ≤
      (b.1 : ℝ) * ((P.lSig : ℝ) + 8) * u := by
  let eRF := rawFiberEquiv P b.1
  let SeedRaw := (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Fin 4 → Fin P.q
  let Ω1 := SeedRaw × Word P.M0 b.1
  have hcondRaw := condRightDist_props hraw_cpl.1
  have hpt_word : ∀ (x_tr y_id : Word P.M0 b.1) (i : Fin b.1),
      (if x_tr i ≠ y_id i then (1 : ℝ) else 0) ≤
      (if (eRF x_tr).1 i ≠ (eRF y_id).1 i then (1 : ℝ) else 0) +
      ∑ s : Fin (P.lSig + 1), (if (eRF x_tr).2 (prodStepEquiv P b.1 (i, s)) ≠
        (eRF y_id).2 (prodStepEquiv P b.1 (i, s)) then (1 : ℝ) else 0) := by
    intro x_tr y_id i
    by_cases hxy : x_tr i = y_id i
    · simp only [hxy, ne_eq, not_true_eq_false, ↓reduceIte]
      exact add_nonneg (by split_ifs <;> norm_num)
        (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
    · simp only [hxy, ne_eq, not_false_eq_true, ↓reduceIte]
      by_contra hlt
      have hlt' : (if (eRF x_tr).1 i ≠ (eRF y_id).1 i then (1 : ℝ) else 0) +
          ∑ s : Fin (P.lSig + 1), (if (eRF x_tr).2 (prodStepEquiv P b.1 (i, s)) ≠
            (eRF y_id).2 (prodStepEquiv P b.1 (i, s)) then (1 : ℝ) else 0) < 1 :=
        lt_of_not_ge hlt
      have hnn_sum : 0 ≤ ∑ s : Fin (P.lSig + 1),
          (if (eRF x_tr).2 (prodStepEquiv P b.1 (i, s)) ≠
            (eRF y_id).2 (prodStepEquiv P b.1 (i, s)) then (1 : ℝ) else 0) :=
        Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      have hR_eq : (eRF x_tr).1 i = (eRF y_id).1 i := by
        by_contra hne
        have h1 : (if (eRF x_tr).1 i ≠ (eRF y_id).1 i then (1 : ℝ) else 0) = 1 := by simp [hne]
        linarith
      have hS_eq : ∀ s : Fin (P.lSig + 1),
          (eRF x_tr).2 (prodStepEquiv P b.1 (i, s)) =
          (eRF y_id).2 (prodStepEquiv P b.1 (i, s)) := fun s => by
        by_contra hne
        have h1 : (1 : ℝ) ≤ ∑ s' : Fin (P.lSig + 1),
            (if (eRF x_tr).2 (prodStepEquiv P b.1 (i, s')) ≠
              (eRF y_id).2 (prodStepEquiv P b.1 (i, s')) then (1 : ℝ) else 0) :=
          le_trans (by simp [hne]) (Finset.single_le_sum
            (f := fun s' : Fin (P.lSig + 1) =>
              if (eRF x_tr).2 (prodStepEquiv P b.1 (i, s')) ≠
                (eRF y_id).2 (prodStepEquiv P b.1 (i, s')) then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ s))
        linarith [show 0 ≤ if (eRF x_tr).1 i ≠ (eRF y_id).1 i then (1 : ℝ) else 0 from by
          split_ifs <;> norm_num]
      have hx1 : x_tr = eRF.symm ((eRF x_tr).1, (eRF x_tr).2) := (eRF.symm_apply_apply x_tr).symm
      have hy1 : y_id = eRF.symm ((eRF y_id).1, (eRF y_id).2) := (eRF.symm_apply_apply y_id).symm
      have hm_raw : mainRaw P (x_tr i).1 = mainRaw P (y_id i).1 := by
        rw [hx1, hy1, rawFiberEquiv_symm_mainRaw, rawFiberEquiv_symm_mainRaw]; exact hR_eq
      have hm_sig : ∀ ℓ : Fin P.lSig, mainSig P (x_tr i).1 ℓ =
          mainSig P (y_id i).1 ℓ := fun ℓ => by
        have hs_lt : (prodStepEquiv P b.1 (i, ℓ.castSucc)).1 % (P.lSig + 1) < P.lSig := by
          dsimp [prodStepEquiv]
          rw [add_comm, mul_comm, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (Nat.lt_succ_of_lt ℓ.2)]
          exact ℓ.2
        rw [hx1, hy1, rawFiberEquiv_symm_mainSig P b.1 _ _ i ℓ hs_lt,
          rawFiberEquiv_symm_mainSig P b.1 _ _ i ℓ hs_lt, hS_eq ℓ.castSucc]
      have hm_tag : mainTag P (x_tr i).1 = mainTag P (y_id i).1 := by
        have hns : ¬ (prodStepEquiv P b.1 (i, Fin.last P.lSig)).1 % (P.lSig + 1) < P.lSig := by
          dsimp [prodStepEquiv]
          rw [add_comm, mul_comm, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
          simp
        rw [hx1, hy1, rawFiberEquiv_symm_mainTag P b.1 _ _ i hns,
          rawFiberEquiv_symm_mainTag P b.1 _ _ i hns, hS_eq (Fin.last P.lSig)]
      have heq_m : x_tr i = y_id i := by
        rw [← mainIdxEncode_eta P (x_tr i), ← mainIdxEncode_eta P (y_id i), hm_raw,
          funext hm_sig, hm_tag]
      exact hxy heq_m
  have hsum1 : (∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
      ∑ i : Fin b.1, (if xy.1 i ≠ xy.2.2 i then (1 : ℝ) else 0)) ≤
      (∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
        ∑ i : Fin b.1, (if (eRF xy.1).1 i ≠ (eRF xy.2.2).1 i then (1 : ℝ) else 0)) +
      (∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
        ∑ k : Fin (b.1 * (P.lSig + 1)),
          (if (eRF xy.1).2 k ≠ (eRF xy.2.2).2 k then (1 : ℝ) else 0)) := by
    have hrew_k : ∀ x_tr y_id : Word P.M0 b.1,
        (∑ i : Fin b.1, ∑ s : Fin (P.lSig + 1), (if (eRF x_tr).2 (prodStepEquiv P b.1 (i, s)) ≠
          (eRF y_id).2 (prodStepEquiv P b.1 (i, s)) then (1 : ℝ) else 0)) =
        ∑ k : Fin (b.1 * (P.lSig + 1)),
            (if (eRF x_tr).2 k ≠ (eRF y_id).2 k then (1 : ℝ) else 0) :=
      fun x_tr y_id => by rw [← Equiv.sum_comp (prodStepEquiv P b.1), Fintype.sum_prod_type]
    calc
      _ ≤ ∑ xy, γ_1role xy * ((∑ i, (if (eRF xy.1).1 i ≠ (eRF xy.2.2).1 i then (1 : ℝ) else 0)) +
            ∑ k, (if (eRF xy.1).2 k ≠ (eRF xy.2.2).2 k then (1 : ℝ) else 0)) := by
          refine Finset.sum_le_sum (fun xy _ => mul_le_mul_of_nonneg_left ?_ (hγ1_prob.1 xy))
          rw [← hrew_k, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum (fun i _ => hpt_word xy.1 xy.2.2 i)
      _ = _ := by simp_rw [mul_add, Finset.sum_add_distrib]; rfl
  have hraw_part : (∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
      ∑ i : Fin b.1, (if (eRF xy.1).1 i ≠ (eRF xy.2.2).1 i then (1 : ℝ) else 0)) ≤
      2 * (b.1 : ℝ) * u := by
    have heq_raw : (∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
        ∑ i : Fin b.1, (if (eRF xy.1).1 i ≠ (eRF xy.2.2).1 i then (1 : ℝ) else 0)) =
        ∑ RR' : (Fin b.1 → Fin 4 → Fin P.q) × (Fin b.1 → Fin 4 → Fin P.q),
          γRaw RR' * ∑ i : Fin b.1, (if RR'.1 i ≠ RR'.2 i then (1 : ℝ) else 0) := by
      rw [Fintype.sum_prod_type, ← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      have hinner_R : ∀ R_tr y_fib_tr, (∑ f : SeedRaw, ∑ y_id : Word P.M0 b.1,
          γ_1role (eRF.symm (R_tr, y_fib_tr), (f, y_id)) *
            ∑ i : Fin b.1, (if (eRF (eRF.symm (R_tr, y_fib_tr))).1 i ≠ (eRF y_id).1 i
              then (1 : ℝ) else 0)) =
          ∑ R_id : Fin b.1 → Fin 4 → Fin P.q,
            uRaw R_id * condRightDist γRaw R_id R_tr * pFib R_tr y_fib_tr *
              ∑ i : Fin b.1, (if R_tr i ≠ R_id i then (1 : ℝ) else 0) := by
        intro R_tr y_fib_tr
        rw [Finset.sum_comm, ← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun R_id _ => ?_)
        rw [Finset.sum_comm]
        have hf_step : ∀ f : SeedRaw, (∑ y_fib_id,
            γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) *
              ∑ i : Fin b.1, (if (eRF (eRF.symm (R_tr, y_fib_tr))).1 i ≠
                (eRF (eRF.symm (R_id, y_fib_id))).1 i then (1 : ℝ) else 0)) =
            (if f R_id = R_tr then pSeedRaw f else 0) *
              (uRaw R_id * pFib R_tr y_fib_tr *
                ∑ i : Fin b.1, (if R_tr i ≠ R_id i then (1 : ℝ) else 0)) := by
          intro f
          have he1 : (eRF (eRF.symm (R_tr, y_fib_tr))).1 = R_tr :=
            congrArg Prod.fst (eRF.apply_symm_apply _)
          have he2 : ∀ y_fib_id, (eRF (eRF.symm (R_id, y_fib_id))).1 = R_id := fun _ =>
            congrArg Prod.fst (eRF.apply_symm_apply _)
          simp_rw [he1, he2]
          by_cases hf : f R_id = R_tr
          · simp only [hf, ↓reduceIte]
            have hm_f : ∑ y_fib_id, uRaw R_id * pSeedRaw f * γFib R_tr (y_fib_tr, y_fib_id) =
                uRaw R_id * pSeedRaw f * pFib R_tr y_fib_tr := by
              rw [← Finset.mul_sum]; congr 1
              exact congrFun (hfib_left R_tr) y_fib_tr
            have hpt_f : ∀ y_fib_id, γ_1role (eRF.symm (R_tr, y_fib_tr),
                (f, eRF.symm (R_id, y_fib_id))) =
                uRaw R_id * pSeedRaw f * γFib R_tr (y_fib_tr, y_fib_id) := fun y_fib_id => by
              rw [hγ1_eq]; dsimp only [eRF]
              simp only [Equiv.apply_symm_apply, hf, ↓reduceIte]
            simp_rw [hpt_f, ← Finset.sum_mul, hm_f]; ring
          · have hne : R_tr ≠ f R_id := Ne.symm hf
            simp only [hf, ↓reduceIte, zero_mul]
            exact Finset.sum_eq_zero (fun y_fib_id _ => by
              rw [hγ1_eq]; dsimp only [eRF]
              simp only [Equiv.apply_symm_apply, hne, ↓reduceIte, zero_mul])
        rw [Finset.sum_congr rfl (fun f _ => hf_step f), ← Finset.sum_mul, hseed_marg R_id R_tr]
        ring
      have hsum_Ω1 : ∀ g : Ω1 → ℝ, (∑ y : Ω1, g y) =
          ∑ f : SeedRaw, ∑ y_id : Word P.M0 b.1, g (f, y_id) := fun g =>
        Fintype.sum_prod_type g
      have houter_R : ∀ R_tr y_fib_tr, (∑ y : Ω1,
          γ_1role (eRF.symm (R_tr, y_fib_tr), y) *
            ∑ i : Fin b.1, (if (eRF (eRF.symm (R_tr, y_fib_tr))).1 i ≠ (eRF y.2).1 i
              then (1 : ℝ) else 0)) =
          ∑ R_id : Fin b.1 → Fin 4 → Fin P.q,
            uRaw R_id * condRightDist γRaw R_id R_tr * pFib R_tr y_fib_tr *
              ∑ i : Fin b.1, (if R_tr i ≠ R_id i then (1 : ℝ) else 0) :=
        fun R_tr y_fib_tr =>
          (hsum_Ω1 (fun y => γ_1role (eRF.symm (R_tr, y_fib_tr), y) *
            ∑ i : Fin b.1, (if (eRF (eRF.symm (R_tr, y_fib_tr))).1 i ≠ (eRF y.2).1 i
              then (1 : ℝ) else 0))).trans (hinner_R R_tr y_fib_tr)
      rw [Finset.sum_congr rfl (fun R_tr _ =>
        Finset.sum_congr rfl (fun y_fib_tr _ => houter_R R_tr y_fib_tr))]
      rw [Finset.sum_comm]
      have hsum_yfib : ∀ R_tr R_id, (∑ y_fib_tr,
          uRaw R_id * condRightDist γRaw R_id R_tr * pFib R_tr y_fib_tr *
            ∑ i : Fin b.1, (if R_tr i ≠ R_id i then (1 : ℝ) else 0)) =
          γRaw (R_tr, R_id) * ∑ i : Fin b.1, (if R_tr i ≠ R_id i then (1 : ℝ) else 0) := by
        intro R_tr R_id
        have hmul : (∑ y_fib_tr, uRaw R_id * condRightDist γRaw R_id R_tr * pFib R_tr y_fib_tr *
            ∑ i : Fin b.1, (if R_tr i ≠ R_id i then (1 : ℝ) else 0)) =
            (∑ y_fib_tr, pFib R_tr y_fib_tr) * (uRaw R_id * condRightDist γRaw R_id R_tr *
              ∑ i : Fin b.1, (if R_tr i ≠ R_id i then (1 : ℝ) else 0)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring)
        rw [hmul, (hpFib_prob R_tr).2, one_mul]
        by_cases hu0 : margRight γRaw R_id = 0
        · have h0 : γRaw (R_tr, R_id) = 0 := by
            have hsum : ∑ R', γRaw (R', R_id) = margRight γRaw R_id := rfl
            rw [hu0] at hsum
            exact le_antisymm (le_trans (Finset.single_le_sum
              (f := fun R' : Fin b.1 → Fin 4 → Fin P.q => γRaw (R', R_id))
              (fun R' _ => hraw_cpl.1.1 (R', R_id))
              (Finset.mem_univ R_tr)) hsum.le) (hraw_cpl.1.1 _)
          have huR : uRaw R_id = 0 := by
            rw [hraw_cpl.2.2.1] at hu0; exact hu0
          rw [huR, h0]; ring
        · have hu_eq : uRaw R_id = margRight γRaw R_id := by rw [hraw_cpl.2.2.1]
          rw [hu_eq]
          dsimp [condRightDist]; simp only [hu0, ↓reduceIte]
          rw [mul_div_cancel₀ _ hu0]
      have hswap_R : (∑ R_tr, ∑ y_fib_tr, ∑ R_id,
          uRaw R_id * condRightDist γRaw R_id R_tr * pFib R_tr y_fib_tr *
            ∑ i : Fin b.1, (if R_tr i ≠ R_id i then (1 : ℝ) else 0)) =
          ∑ R_tr, ∑ R_id, γRaw (R_tr, R_id) *
            ∑ i : Fin b.1, (if R_tr i ≠ R_id i then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl (fun R_tr _ => ?_)
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun R_id _ => hsum_yfib R_tr R_id)
      rw [Finset.sum_comm]; exact hswap_R
    have hsq : 2 * (b.1 : ℝ) * ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw) ≤
        (2 * (b.1 : ℝ) * u) ^ 2 := by
      have h1 : 2 * (b.1 : ℝ) * ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw) ≤
          2 * (b.1 : ℝ) * ((b.1 : ℝ) * u ^ 2) :=
        mul_le_mul_of_nonneg_left hraw_def_le (by positivity)
      have h2 : 0 ≤ 2 * ((b.1 : ℝ) ^ 2 * u ^ 2) := by positivity
      have h3 : (2 * (b.1 : ℝ) * u) ^ 2 - 2 * (b.1 : ℝ) * ((b.1 : ℝ) * u ^ 2) =
          2 * ((b.1 : ℝ) ^ 2 * u ^ 2) := by ring
      linarith
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity)] at hrt
    exact le_trans heq_raw.le (le_trans hraw_cpl.2.2.2 hrt)
  have hfib_part : (∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
      ∑ k : Fin (b.1 * (P.lSig + 1)),
        (if (eRF xy.1).2 k ≠ (eRF xy.2.2).2 k then (1 : ℝ) else 0)) ≤
      (b.1 : ℝ) * ((P.lSig : ℝ) + 6) * u := by
    have heq_fib : (∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
        ∑ k : Fin (b.1 * (P.lSig + 1)),
          (if (eRF xy.1).2 k ≠ (eRF xy.2.2).2 k then (1 : ℝ) else 0)) =
        ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
          ∑ yy', γFib R yy' * ∑ k : Fin (b.1 * (P.lSig + 1)),
            (if yy'.1 k ≠ yy'.2 k then (1 : ℝ) else 0) := by
      rw [Fintype.sum_prod_type, ← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
      have hsum_Ω1 : ∀ g : Ω1 → ℝ, (∑ y : Ω1, g y) =
          ∑ f : SeedRaw, ∑ y_id : Word P.M0 b.1, g (f, y_id) := fun g =>
        Fintype.sum_prod_type g
      have hstep : ∀ R_tr y_fib_tr, (∑ f : SeedRaw, ∑ y_id : Word P.M0 b.1,
          γ_1role (eRF.symm (R_tr, y_fib_tr), (f, y_id)) * ∑ k,
            (if (eRF (eRF.symm (R_tr, y_fib_tr))).2 k ≠ (eRF y_id).2 k then (1 : ℝ) else 0)) =
          ∑ y_fib_id, γFib R_tr (y_fib_tr, y_fib_id) *
            (∑ R_id, uRaw R_id * condRightDist γRaw R_id R_tr) *
            ∑ k, (if y_fib_tr k ≠ y_fib_id k then (1 : ℝ) else 0) := by
        intro R_tr y_fib_tr
        rw [Finset.sum_comm, ← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y_fib_id _ => ?_)
        simp_rw [eRF.apply_symm_apply]
        have hR_step : ∀ R_id, (∑ f : SeedRaw,
            γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) *
              ∑ k, (if y_fib_tr k ≠ y_fib_id k then (1 : ℝ) else 0)) =
            (uRaw R_id * condRightDist γRaw R_id R_tr) *
              (γFib R_tr (y_fib_tr, y_fib_id) *
                ∑ k, (if y_fib_tr k ≠ y_fib_id k then (1 : ℝ) else 0)) := by
          intro R_id
          have hf_pt : ∀ f : SeedRaw,
              γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) *
                ∑ k, (if y_fib_tr k ≠ y_fib_id k then (1 : ℝ) else 0) =
              (if f R_id = R_tr then pSeedRaw f else 0) * (uRaw R_id *
                γFib R_tr (y_fib_tr, y_fib_id) *
                ∑ k, (if y_fib_tr k ≠ y_fib_id k then (1 : ℝ) else 0)) := by
            intro f; by_cases hf : f R_id = R_tr
            · simp only [hf, ↓reduceIte]
              rw [hγ1_eq]; dsimp only [eRF]
              simp only [Equiv.apply_symm_apply, hf, ↓reduceIte]
              ring
            · have hne : R_tr ≠ f R_id := Ne.symm hf
              simp only [hf, ↓reduceIte]
              rw [hγ1_eq]; dsimp only [eRF]
              simp only [Equiv.apply_symm_apply, hne, ↓reduceIte, zero_mul]
          rw [Finset.sum_congr rfl (fun f _ => hf_pt f), ← Finset.sum_mul, hseed_marg R_id R_tr]
          ring
        rw [Finset.sum_congr rfl (fun R_id _ => hR_step R_id), ← Finset.sum_mul]; ring
      have hu_eq_mr : uRaw = margRight γRaw := hraw_cpl.2.2.1.symm
      have hp_eq : ∀ R_tr, (∑ R_id, uRaw R_id * condRightDist γRaw R_id R_tr) = pRaw R_tr :=
        fun R_tr => by rw [hu_eq_mr, hcondRaw.2 R_tr, hraw_cpl.2.1]
      have hstep' : ∀ R_tr y_fib_tr, (∑ f : SeedRaw, ∑ y_id : Word P.M0 b.1,
          γ_1role (eRF.symm (R_tr, y_fib_tr), (f, y_id)) * ∑ k,
            (if (eRF (eRF.symm (R_tr, y_fib_tr))).2 k ≠ (eRF y_id).2 k then (1 : ℝ) else 0)) =
          ∑ y_fib_id, γFib R_tr (y_fib_tr, y_fib_id) * pRaw R_tr *
            ∑ k, (if y_fib_tr k ≠ y_fib_id k then (1 : ℝ) else 0) := by
        intro R_tr y_fib_tr
        rw [hstep R_tr y_fib_tr]
        exact Finset.sum_congr rfl (fun y_fib_id _ => by rw [hp_eq R_tr])
      have hstep'' : ∀ R_tr y_fib_tr, (∑ y : Ω1,
          γ_1role (eRF.symm (R_tr, y_fib_tr), y) * ∑ k,
            (if (eRF (eRF.symm (R_tr, y_fib_tr))).2 k ≠ (eRF y.2).2 k then (1 : ℝ) else 0)) =
          ∑ y_fib_id, γFib R_tr (y_fib_tr, y_fib_id) * pRaw R_tr *
            ∑ k, (if y_fib_tr k ≠ y_fib_id k then (1 : ℝ) else 0) :=
        fun R_tr y_fib_tr =>
          (hsum_Ω1 (fun y => γ_1role (eRF.symm (R_tr, y_fib_tr), y) *
            ∑ k, (if (eRF (eRF.symm (R_tr, y_fib_tr))).2 k ≠ (eRF y.2).2 k
              then (1 : ℝ) else 0))).trans (hstep' R_tr y_fib_tr)
      rw [Finset.sum_congr rfl (fun R_tr _ =>
        Finset.sum_congr rfl (fun y_fib_tr _ => hstep'' R_tr y_fib_tr))]
      refine Finset.sum_congr rfl (fun R_tr _ => ?_)
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y_fib_tr _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y_fib_id _ => by ring)
    rw [heq_fib]; exact hfib_bd
  calc
    ∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
        ∑ i : Fin b.1, (if xy.1 i ≠ xy.2.2 i then (1 : ℝ) else 0)
      ≤ (∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
          ∑ i : Fin b.1, (if (eRF xy.1).1 i ≠ (eRF xy.2.2).1 i then (1 : ℝ) else 0)) +
        (∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
          ∑ k : Fin (b.1 * (P.lSig + 1)),
            (if (eRF xy.1).2 k ≠ (eRF xy.2.2).2 k then (1 : ℝ) else 0)) := hsum1
    _ ≤ 2 * (b.1 : ℝ) * u + (b.1 : ℝ) * ((P.lSig : ℝ) + 6) * u :=
        add_le_add hraw_part hfib_part
    _ = (b.1 : ℝ) * ((P.lSig : ℝ) + 8) * u := by ring

private abbrev QRoleKappaJ (P : CompilerParams) (b : ℕ+) (n_len : ℕ) : Type :=
  (Fin P.q → Fin n_len → Fin 4 → Fin P.q) ×
    (Fin P.q → (QRoleSeedRaw P b × (Fin b.1 → Fin 4 → Fin P.q))) × (Fin b.1 → QRolePosChoice P)

private noncomputable def qRoleSplice (P : CompilerParams) (b : ℕ+) (n_len : ℕ)
    (A_set : Finset (Fin b.1)) (eA : Fin n_len ≃ A_set)
    (R_live : Fin n_len → Fin 4 → Fin P.q) (R_pad : Fin b.1 → Fin 4 → Fin P.q) :
    Fin b.1 → Fin 4 → Fin P.q := fun i =>
  if hi : i ∈ A_set then R_live (eA.symm ⟨i, hi⟩) else R_pad i

private noncomputable def qRoleForcedModel (T : PermTest) (P : CompilerParams) (b : ℕ+)
    (hq : 0 < P.q) [Fintype (QRoleSeedRaw P b)]
    (pFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (pSeedRaw : QRoleSeedRaw P b → ℝ) (hpSeedRaw : IsProbDist pSeedRaw)
    (uRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ) (huRaw_prob : IsProbDist uRaw)
    (A_set : Finset (Fin b.1)) (n_len : ℕ) (eA : Fin n_len ≃ A_set) :
    ForcedCenterModel T P n_len :=
  { Seed := QRoleSeedRaw P b × (Fin b.1 → Fin 4 → Fin P.q)
    fintypeSeed := @instFintypeProd (QRoleSeedRaw P b) (Fin b.1 → Fin 4 → Fin P.q)
      inferInstance inferInstance
    nonemptySeed := (⟨(id, fun _ _ => ⟨0, hq⟩)⟩ :
      Nonempty (QRoleSeedRaw P b × (Fin b.1 → Fin 4 → Fin P.q)))
    pSeed := fun s => pSeedRaw s.1 * uRaw s.2
    hpSeed := ⟨fun s => mul_nonneg (hpSeedRaw.1 s.1) (huRaw_prob.1 s.2), by
      rw [Fintype.sum_prod_type]; dsimp only
      rw [Finset.sum_congr rfl (fun _ _ => by rw [← Finset.mul_sum, huRaw_prob.2, mul_one])]
      exact hpSeedRaw.2⟩
    C := fun R_live s j ℓ =>
      let R_tr := s.1 (qRoleSplice P b n_len A_set eA R_live s.2)
      stepDetCenter P b.1 (S_mask R_tr) (pFib R_tr)
        (prodStepEquiv P b.1 ((eA j).1, ℓ.castSucc)) }

private def qRoleEtaDef (P : CompilerParams) : ProbeNoiseSpace P :=
  ⟨fun _ => none,
    ⟨fun r => ⟨r.1, lt_of_lt_of_le r.2 (compilerParams_q_le_T_tag P)⟩,
     fun _ _ h => Fin.ext (Fin.mk.inj h)⟩⟩

private def qRoleFreeDef (P : CompilerParams) (hq : 0 < P.q) :
    Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag :=
  fun _ => (fun _ => ⟨0, hq⟩, ⟨0, P.T_tag_pos⟩)

private noncomputable def qRolePosProbJ (P : CompilerParams) (b : ℕ+) (hq : 0 < P.q)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (fibPosMarg : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 →
      ((Fin P.lSig → Fin P.q) × Fin P.T_tag) → ℝ)
    (A_set : Finset (Fin b.1)) (n_len : ℕ) (eA : Fin n_len ≃ A_set)
    (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ)
    (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q)
    (sq : Fin P.q → (QRoleSeedRaw P b × (Fin b.1 → Fin 4 → Fin P.q)))
    (i : Fin b.1) (pc : QRolePosChoice P) : ℝ :=
  open Classical in
  let R_tr : Fin P.q → Fin b.1 → Fin 4 → Fin P.q :=
    fun r => (sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)
  if (i ∈ A_set ∧ ∀ r, S_mask (R_tr r) i = true) ∧ J Rq ≠ 0 then
    probeNoiseProb P pc.1 * (if pc.2 = qRoleFreeDef P hq then (1 : ℝ) else 0)
  else
    (if pc.1 = qRoleEtaDef P then (1 : ℝ) else 0) * ∏ r : Fin P.q, fibPosMarg (R_tr r) i (pc.2 r)

private noncomputable def qRolePJ (P : CompilerParams) (b : ℕ+) (hq : 0 < P.q)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (pSeedRaw : QRoleSeedRaw P b → ℝ) (uRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (fibPosMarg : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 →
      ((Fin P.lSig → Fin P.q) × Fin P.T_tag) → ℝ)
    (A_set : Finset (Fin b.1)) (n_len : ℕ) (eA : Fin n_len ≃ A_set)
    (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ)
    (α : QRoleKappaJ P b n_len) : ℝ :=
  J α.1 * (∏ r : Fin P.q, pSeedRaw (α.2.1 r).1 * uRaw (α.2.1 r).2) *
    ∏ i : Fin b.1, qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J α.1 α.2.1 i (α.2.2 i)

private noncomputable def qRoleProjJ (P : CompilerParams) (b : ℕ+)
    (pFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (A_set : Finset (Fin b.1)) (n_len : ℕ) (eA : Fin n_len ≃ A_set)
    (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ)
    (α : QRoleKappaJ P b n_len) (r : Fin P.q) : QRoleSeedRaw P b × Word P.M0 b.1 :=
  open Classical in
  let R_id := qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2
  let y_id : Word P.M0 b.1 := fun i =>
    if hcond : (i ∈ A_set ∧ ∀ r', S_mask ((α.2.1 r').1
        (qRoleSplice P b n_len A_set eA (α.1 r') (α.2.1 r').2)) i = true) ∧ J α.1 ≠ 0 then
      probeNoiseTuple P (fun r' => α.1 r' (eA.symm ⟨i, hcond.1.1⟩))
        (fun ℓ r' =>
          let R_tr := (α.2.1 r').1 (qRoleSplice P b n_len A_set eA (α.1 r') (α.2.1 r').2)
          stepDetCenter P b.1 (S_mask R_tr) (pFib R_tr)
            (prodStepEquiv P b.1 ((eA (eA.symm ⟨i, hcond.1.1⟩)).1, ℓ.castSucc)))
        (α.2.2 i).1 r
    else
      mainIdxEncode P (R_id i) ((α.2.2 i).2 r).1 ((α.2.2 i).2 r).2
  ((α.2.1 r).1, y_id)

private lemma qRole_forced_hγ1_marg (P : CompilerParams) (b : ℕ+)
    [Fintype (QRoleSeedRaw P b)]
    (px : Word P.M0 b.1 → ℝ) (hpx_prob : IsProbDist px)
    (pRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (hpRaw_eq : ∀ R, pRaw R = margLeft (fun Ry => px ((rawFiberEquiv P b.1).symm Ry)) R)
    (pFib pIdealFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (hfib_eq : ∀ R, pFib R = fun y =>
      if pRaw R = 0 then (if y = stepAlphaInhab P b.1 then 1 else 0)
      else condProb (fun Ry => px ((rawFiberEquiv P b.1).symm Ry)) R y)
    (γRaw : (Fin b.1 → Fin 4 → Fin P.q) × (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (uRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ) (huRaw_prob : IsProbDist uRaw)
    (hraw_cpl : IsProbDist γRaw ∧ margLeft γRaw = pRaw ∧ ∀ R', margRight γRaw R' = uRaw R')
    (γFib : (Fin b.1 → Fin 4 → Fin P.q) →
      ((∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
       (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ))
    (hfib_cpl : ∀ R, IsProbDist (pIdealFib R) ∧ IsProbDist (γFib R) ∧
      margLeft (γFib R) = pFib R ∧ margRight (γFib R) = pIdealFib R)
    (pSeedRaw : QRoleSeedRaw P b → ℝ) (hpSeedRaw : IsProbDist pSeedRaw)
    (hpSeed_eq : ∀ f, pSeedRaw f = ∏ R', condRightDist γRaw R' (f R'))
    (hcondRaw : (∀ b0, IsProbDist (condRightDist γRaw b0)) ∧
      (∀ a, ∑ b0 : Fin b.1 → Fin 4 → Fin P.q,
        margRight γRaw b0 * condRightDist γRaw b0 a = margLeft γRaw a))
    (γ_1role : Word P.M0 b.1 × (QRoleSeedRaw P b × Word P.M0 b.1) → ℝ)
    (hγ1_eq : ∀ x_tr f y_id, γ_1role (x_tr, (f, y_id)) =
      if (rawFiberEquiv P b.1 x_tr).1 = f (rawFiberEquiv P b.1 y_id).1 then
        uRaw (rawFiberEquiv P b.1 y_id).1 * pSeedRaw f *
          γFib (f (rawFiberEquiv P b.1 y_id).1)
            ((rawFiberEquiv P b.1 x_tr).2, (rawFiberEquiv P b.1 y_id).2)
      else 0) :
    IsProbDist γ_1role ∧ margLeft γ_1role = px ∧
      (∀ f y_id, margRight γ_1role (f, y_id) =
        uRaw (rawFiberEquiv P b.1 y_id).1 * pSeedRaw f *
          pIdealFib (f (rawFiberEquiv P b.1 y_id).1) (rawFiberEquiv P b.1 y_id).2) := by
  classical
  let eRF := rawFiberEquiv P b.1
  let Ω1 := QRoleSeedRaw P b × Word P.M0 b.1
  have hγ1_prob : IsProbDist γ_1role := by
    refine ⟨fun ⟨x_tr, f, y_id⟩ => ?_, ?_⟩
    · rw [hγ1_eq]; split_ifs
      · exact mul_nonneg (mul_nonneg (huRaw_prob.1 (eRF y_id).1) (hpSeedRaw.1 f))
          ((hfib_cpl (f (eRF y_id).1)).2.1.1 ((eRF x_tr).2, (eRF y_id).2))
      · exact le_rfl
    · rw [Fintype.sum_prod_type]
      have hswap : (∑ x : Word P.M0 b.1, ∑ fy : Ω1, γ_1role (x, fy)) =
          ∑ f : QRoleSeedRaw P b, pSeedRaw f * ∑ R_id : Fin b.1 → Fin 4 → Fin P.q, uRaw R_id *
            ∑ y_fib_id, ∑ y_fib_tr, γFib (f R_id) (y_fib_tr, y_fib_id) := by
        rw [Finset.sum_comm]
        have h1 : (∑ fy : Ω1, ∑ x : Word P.M0 b.1, γ_1role (x, fy)) =
            ∑ f : QRoleSeedRaw P b, ∑ R_id, ∑ y_fib_id, ∑ R_tr, ∑ y_fib_tr,
              γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun f _ => ?_)
          rw [← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun R_id _ => Finset.sum_congr rfl (fun y_fib_id _ => ?_))
          rw [← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
        rw [h1]
        refine Finset.sum_congr rfl (fun f _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun R_id _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y_fib_id _ => ?_)
        have hstep_y : (∑ R_tr, ∑ y_fib_tr,
            γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id)))) =
            uRaw R_id * pSeedRaw f * ∑ y_fib_tr, γFib (f R_id) (y_fib_tr, y_fib_id) := by
          rw [Finset.sum_comm]
          have hr_single : ∀ y_fib_tr, (∑ R_tr, γ_1role (eRF.symm (R_tr, y_fib_tr),
              (f, eRF.symm (R_id, y_fib_id)))) =
              uRaw R_id * pSeedRaw f * γFib (f R_id) (y_fib_tr, y_fib_id) := fun y_fib_tr => by
            rw [Finset.sum_eq_single (f R_id)]
            · rw [hγ1_eq, eRF.apply_symm_apply, eRF.apply_symm_apply]; dsimp only
              rw [qRole_ite_true_eq _ _ rfl]
            · intro R_tr _ hne
              rw [hγ1_eq, eRF.apply_symm_apply, eRF.apply_symm_apply]; dsimp only
              rw [qRole_ite_false_eq _ _ hne]
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          simp_rw [hr_single, ← Finset.mul_sum]
        rw [hstep_y]; ring
      rw [hswap]
      have hmid : ∑ f : QRoleSeedRaw P b, pSeedRaw f * ∑ R_id : Fin b.1 → Fin 4 → Fin P.q,
          uRaw R_id * ∑ y_fib_id, ∑ y_fib_tr, γFib (f R_id) (y_fib_tr, y_fib_id) =
          ∑ f : QRoleSeedRaw P b, pSeedRaw f *
            ∑ R_id : Fin b.1 → Fin 4 → Fin P.q, uRaw R_id * 1 := by
        refine Finset.sum_congr rfl (fun f _ => congrArg (pSeedRaw f * ·)
          (Finset.sum_congr rfl (fun R_id _ => congrArg (uRaw R_id * ·) ?_)))
        rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact (hfib_cpl (f R_id)).2.1.2
      simp_rw [hmid, mul_one, huRaw_prob.2, mul_one, hpSeedRaw.2]
  refine ⟨hγ1_prob, ?_, ?_⟩
  · ext x_tr
    unfold margLeft
    have hsum_fy : (∑ fy : Ω1, γ_1role (x_tr, fy)) =
        ∑ f : QRoleSeedRaw P b, pSeedRaw f * ∑ R_id : Fin b.1 → Fin 4 → Fin P.q, uRaw R_id *
          (if (eRF x_tr).1 = f R_id then pFib (f R_id) (eRF x_tr).2 else 0) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun f _ => ?_)
      rw [← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun R_id _ => ?_)
      have hm_fib : ∑ y_fib_id, γ_1role (x_tr, (f, eRF.symm (R_id, y_fib_id))) =
          uRaw R_id * pSeedRaw f *
            (if (eRF x_tr).1 = f R_id then pFib (f R_id) (eRF x_tr).2 else 0) := by
        have hm_pt : ∀ y_fib_id, γ_1role (x_tr, (f, eRF.symm (R_id, y_fib_id))) =
            uRaw R_id * pSeedRaw f * (if (eRF x_tr).1 = f R_id then
              γFib (f R_id) ((eRF x_tr).2, y_fib_id) else 0) := fun y_fib_id => by
          rw [hγ1_eq, eRF.apply_symm_apply]; dsimp only
          by_cases hR : (eRF x_tr).1 = f R_id
          · rw [qRole_ite_true_eq _ _ hR, qRole_ite_true_eq _ _ hR]
          · rw [qRole_ite_false_eq _ _ hR, qRole_ite_false_eq _ _ hR, mul_zero]
        rw [Finset.sum_congr rfl (fun y_fib_id _ => hm_pt y_fib_id), ← Finset.mul_sum]
        by_cases hR : (eRF x_tr).1 = f R_id
        · rw [Finset.sum_congr rfl (fun _ _ => qRole_ite_true_eq _ _ hR),
            qRole_ite_true_eq _ _ hR]
          congr 1; exact congrFun (hfib_cpl (f R_id)).2.2.1 (eRF x_tr).2
        · rw [Finset.sum_congr rfl (fun _ _ => qRole_ite_false_eq _ _ hR),
            qRole_ite_false_eq _ _ hR, Finset.sum_const_zero, mul_zero]
      rw [hm_fib]; ring
    rw [hsum_fy, Finset.sum_congr rfl (fun f _ => Finset.mul_sum _ _ _), Finset.sum_comm]
    have hpt_R : ∀ R_id : Fin b.1 → Fin 4 → Fin P.q,
        (∑ f : QRoleSeedRaw P b, pSeedRaw f * (uRaw R_id *
          if (eRF x_tr).1 = f R_id then pFib (f R_id) (eRF x_tr).2 else 0)) =
        uRaw R_id * pFib (eRF x_tr).1 (eRF x_tr).2 * condRightDist γRaw R_id (eRF x_tr).1 := by
      intro R_id
      have hfactor : ∀ f : QRoleSeedRaw P b, pSeedRaw f * (uRaw R_id *
          if (eRF x_tr).1 = f R_id then pFib (f R_id) (eRF x_tr).2 else 0) =
          (uRaw R_id * pFib (eRF x_tr).1 (eRF x_tr).2) *
            (if f R_id = (eRF x_tr).1 then pSeedRaw f else 0) := fun f => by
        by_cases hf : f R_id = (eRF x_tr).1
        · simp only [hf, ↓reduceIte]; ring
        · simp [hf, Ne.symm hf]
      rw [Finset.sum_congr rfl (fun f _ => hfactor f), ← Finset.mul_sum]
      congr 1
      simp_rw [hpSeed_eq]
      exact (qRole_fintype_sum_inst_congr _ Pi.instFintype _).trans
        (prod_pi_eval_marginal (fun _ => Fin b.1 → Fin 4 → Fin P.q)
          (fun R' => condRightDist γRaw R') (fun R' => hcondRaw.1 R') R_id (eRF x_tr).1)
    rw [Finset.sum_congr rfl (fun R_id _ => hpt_R R_id)]
    have hmul_sum : (∑ R_id : Fin b.1 → Fin 4 → Fin P.q,
        uRaw R_id * pFib (eRF x_tr).1 (eRF x_tr).2 * condRightDist γRaw R_id (eRF x_tr).1) =
        pFib (eRF x_tr).1 (eRF x_tr).2 *
          ∑ R_id, uRaw R_id * condRightDist γRaw R_id (eRF x_tr).1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun R_id _ => by ring)
    have hu_eq_mr : uRaw = margRight γRaw := by ext R_id; exact (hraw_cpl.2.2 R_id).symm
    rw [hmul_sum, hu_eq_mr, hcondRaw.2 (eRF x_tr).1, hraw_cpl.2.1]
    by_cases hR0 : pRaw (eRF x_tr).1 = 0
    · have h0 : px x_tr = 0 := by
        have hsum : ∑ y', px (eRF.symm ((eRF x_tr).1, y')) = pRaw (eRF x_tr).1 := by
          rw [hpRaw_eq]; rfl
        rw [hR0] at hsum
        have hle : px (eRF.symm ((eRF x_tr).1, (eRF x_tr).2)) ≤ 0 :=
          le_trans (Finset.single_le_sum
            (f := fun y' => px (eRF.symm ((eRF x_tr).1, y')))
            (fun y' _ => hpx_prob.1 _) (Finset.mem_univ (eRF x_tr).2)) hsum.le
        simpa using le_antisymm hle (hpx_prob.1 _)
      rw [hR0, mul_zero, h0]
    · rw [hfib_eq (eRF x_tr).1]; dsimp only; simp only [hR0, ↓reduceIte, condProb]
      have heq_p : px (eRF.symm ((eRF x_tr).1, (eRF x_tr).2)) = px x_tr := by simp
      have hm_eq : margLeft (fun Ry => px (eRF.symm Ry)) (eRF x_tr).1 = pRaw (eRF x_tr).1 :=
        (hpRaw_eq (eRF x_tr).1).symm
      rw [heq_p, hm_eq]; simp only [hR0, ↓reduceIte]
      exact div_mul_cancel₀ _ hR0
  · intro f y_id; unfold margRight
    rw [← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (f (eRF y_id).1)]
    · have hpt : ∀ y_fib_tr, γ_1role (eRF.symm (f (eRF y_id).1, y_fib_tr), (f, y_id)) =
          uRaw (eRF y_id).1 * pSeedRaw f * γFib (f (eRF y_id).1) (y_fib_tr, (eRF y_id).2) :=
        fun y_fib_tr => by
          rw [hγ1_eq, eRF.apply_symm_apply]; dsimp only
          rw [qRole_ite_true_eq _ _ rfl]
      simp_rw [hpt, ← Finset.mul_sum]; congr 1
      exact congrFun (hfib_cpl (f (eRF y_id).1)).2.2.2 (eRF y_id).2
    · intro R_tr _ hne
      refine Finset.sum_eq_zero (fun y_fib_tr _ => by
        rw [hγ1_eq, eRF.apply_symm_apply]; dsimp only
        rw [qRole_ite_false_eq _ _ hne])
    · intro hk; exact (hk (Finset.mem_univ _)).elim

private lemma qRole_forced_hγ1_mask (P : CompilerParams) (b : ℕ+) (hb_pos : (0 : ℝ) < (b.1 : ℝ))
    [Fintype (QRoleSeedRaw P b)]
    {s u : ℝ} (hsu1 : s ≤ u) (pbuf : Word P.M0 b.1 → Fin b.1 → Fin P.N_buf → ℝ)
    (pRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (pFib pIdealFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (htheta_diff_le : (∑ R, pRaw R * ∑ i, ∑ y, pFib R y *
      |permTestTheta P (pbuf ((rawFiberEquiv P b.1).symm (R, y)) i) -
        (if S_mask R i then (1 : ℝ) else 0)|) ≤ 4 * ((b.1 : ℝ) * s))
    (γRaw : (Fin b.1 → Fin 4 → Fin P.q) × (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (uRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (hraw_cpl : IsProbDist γRaw ∧ margLeft γRaw = pRaw ∧ ∀ R', margRight γRaw R' = uRaw R')
    (γFib : (Fin b.1 → Fin 4 → Fin P.q) →
      ((∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
       (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ))
    (hfib_cpl : ∀ R, IsProbDist (pIdealFib R) ∧ IsProbDist (γFib R) ∧
      margLeft (γFib R) = pFib R ∧ margRight (γFib R) = pIdealFib R)
    (pSeedRaw : QRoleSeedRaw P b → ℝ)
    (hpSeed_eq : ∀ f, pSeedRaw f = ∏ R', condRightDist γRaw R' (f R'))
    (hcondRaw : (∀ b0, IsProbDist (condRightDist γRaw b0)) ∧
      (∀ a, ∑ b0 : Fin b.1 → Fin 4 → Fin P.q,
        margRight γRaw b0 * condRightDist γRaw b0 a = margLeft γRaw a))
    (γ_1role : Word P.M0 b.1 × (QRoleSeedRaw P b × Word P.M0 b.1) → ℝ)
    (hγ1_eq : ∀ x_tr f y_id, γ_1role (x_tr, (f, y_id)) =
      if (rawFiberEquiv P b.1 x_tr).1 = f (rawFiberEquiv P b.1 y_id).1 then
        uRaw (rawFiberEquiv P b.1 y_id).1 * pSeedRaw f *
          γFib (f (rawFiberEquiv P b.1 y_id).1)
            ((rawFiberEquiv P b.1 x_tr).2, (rawFiberEquiv P b.1 y_id).2)
      else 0) :
    ∑ xy : Word P.M0 b.1 × (QRoleSeedRaw P b × Word P.M0 b.1), γ_1role xy *
      ∑ i : Fin b.1, |permTestTheta P (pbuf xy.1 i) -
        (if S_mask (xy.2.1 (rawFiberEquiv P b.1 xy.2.2).1) i then (1 : ℝ) else 0)| ≤
      4 * ((b.1 : ℝ) * u) := by
  classical
  let eRF := rawFiberEquiv P b.1
  let Ω1 := QRoleSeedRaw P b × Word P.M0 b.1
  have heq_m : (∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
      ∑ i : Fin b.1, |permTestTheta P (pbuf xy.1 i) -
        (if S_mask (xy.2.1 (eRF xy.2.2).1) i then (1 : ℝ) else 0)|) =
      ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * ∑ i : Fin b.1,
        ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
          pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
            (if S_mask R i then (1 : ℝ) else 0)| := by
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
    have hsum_Ω1 : ∀ g : Ω1 → ℝ, (∑ y : Ω1, g y) =
        ∑ f : QRoleSeedRaw P b, ∑ y_id : Word P.M0 b.1, g (f, y_id) := fun g =>
      Fintype.sum_prod_type g
    refine Finset.sum_congr rfl (fun R_tr _ => ?_)
    have hrow : ∀ y_fib_tr, (∑ f : QRoleSeedRaw P b, ∑ y_id : Word P.M0 b.1,
        γ_1role (eRF.symm (R_tr, y_fib_tr), (f, y_id)) * ∑ i : Fin b.1,
          |permTestTheta P (pbuf (eRF.symm (R_tr, y_fib_tr)) i) -
            (if S_mask (f (eRF y_id).1) i then (1 : ℝ) else 0)|) =
        pRaw R_tr * pFib R_tr y_fib_tr * ∑ i : Fin b.1,
          |permTestTheta P (pbuf (eRF.symm (R_tr, y_fib_tr)) i) -
            (if S_mask R_tr i then (1 : ℝ) else 0)| := by
      intro y_fib_tr
      rw [Finset.sum_congr rfl (fun f _ => by
        rw [← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type])]
      simp_rw [eRF.apply_symm_apply]
      have hpt : ∀ f : QRoleSeedRaw P b, (∑ R_id, ∑ y_fib_id,
          γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) * ∑ i : Fin b.1,
            |permTestTheta P (pbuf (eRF.symm (R_tr, y_fib_tr)) i) -
              (if S_mask (f R_id) i then (1 : ℝ) else 0)|) =
          ∑ R_id, (if f R_id = R_tr then pSeedRaw f else 0) * uRaw R_id * pFib R_tr y_fib_tr *
            ∑ i : Fin b.1, |permTestTheta P (pbuf (eRF.symm (R_tr, y_fib_tr)) i) -
              (if S_mask R_tr i then (1 : ℝ) else 0)| := by
        intro f; refine Finset.sum_congr rfl (fun R_id _ => ?_)
        by_cases hf : f R_id = R_tr
        · simp only [hf, ↓reduceIte]
          have hγ_pt : ∀ y_fib_id, γ_1role (eRF.symm (R_tr, y_fib_tr),
              (f, eRF.symm (R_id, y_fib_id))) =
              uRaw R_id * pSeedRaw f * γFib R_tr (y_fib_tr, y_fib_id) := fun y_fib_id => by
            rw [hγ1_eq, eRF.apply_symm_apply, eRF.apply_symm_apply]; dsimp only
            rw [qRole_ite_true_eq _ _ hf.symm, hf]
          simp_rw [hγ_pt]
          have hm1 : ∑ y_fib_id, uRaw R_id * pSeedRaw f * γFib R_tr (y_fib_tr, y_fib_id) =
              uRaw R_id * pSeedRaw f * pFib R_tr y_fib_tr := by
            rw [← Finset.mul_sum]; congr 1; exact congrFun (hfib_cpl R_tr).2.2.1 y_fib_tr
          rw [← Finset.sum_mul, hm1]; ring
        · have hne : R_tr ≠ f R_id := Ne.symm hf
          simp only [hf, ↓reduceIte, zero_mul]
          exact Finset.sum_eq_zero (fun _ _ => by
            rw [hγ1_eq, eRF.apply_symm_apply, eRF.apply_symm_apply]; dsimp only
            rw [qRole_ite_false_eq _ _ hne, zero_mul])
      rw [Finset.sum_congr rfl (fun f _ => hpt f), Finset.sum_comm]
      have hu_eq_mr : uRaw = margRight γRaw := by ext R_id; exact (hraw_cpl.2.2 R_id).symm
      have hp_sum : ∑ R_id, (∑ f : QRoleSeedRaw P b,
          if f R_id = R_tr then pSeedRaw f else 0) * uRaw R_id = pRaw R_tr := by
        have h1 : ∀ R_id, (∑ f : QRoleSeedRaw P b, if f R_id = R_tr then pSeedRaw f else 0) =
            condRightDist γRaw R_id R_tr := fun R_id => by
          simp_rw [hpSeed_eq]
          exact (qRole_fintype_sum_inst_congr _ Pi.instFintype _).trans
            (prod_pi_eval_marginal (fun _ => Fin b.1 → Fin 4 → Fin P.q)
              (fun R' => condRightDist γRaw R') (fun R' => hcondRaw.1 R') R_id R_tr)
        simp_rw [h1, mul_comm _ (uRaw _), hu_eq_mr]
        rw [hcondRaw.2 R_tr, hraw_cpl.2.1]
      rw [Finset.sum_congr rfl (fun R_id _ => by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul])]
      rw [← Finset.sum_mul, ← Finset.sum_mul, hp_sum]
    rw [Finset.sum_congr rfl (fun y_fib_tr _ => (hsum_Ω1 _).trans (hrow y_fib_tr))]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    congr 1; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [heq_m]
  have hbu : 4 * ((b.1 : ℝ) * s) ≤ 4 * ((b.1 : ℝ) * u) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsu1 hb_pos.le) (by norm_num)
  exact le_trans htheta_diff_le hbu

private lemma qRole_forced_hpIdeal_pos_eq (P : CompilerParams) (b : ℕ+) (hqR : (0 : ℝ) < (P.q : ℝ))
    (pFib pIdealFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (hpIdeal_eq : ∀ R y, pIdealFib R y =
      ∏ k : Fin (b.1 * (P.lSig + 1)), idealFibStepMarg P b.1 (S_mask R) (pFib R) k (y k))
    (fibPosMarg : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 →
      ((Fin P.lSig → Fin P.q) × Fin P.T_tag) → ℝ)
    (hfibPos_eq : ∀ R_tr i st, fibPosMarg R_tr i st =
      (∏ ℓ : Fin P.lSig, if S_mask R_tr i then
          gibbsSigCenterProb P ℓ (stepDetCenter P b.1 (S_mask R_tr) (pFib R_tr)
            (prodStepEquiv P b.1 (i, ℓ.castSucc))) (st.1 ℓ)
        else 1 / (P.q : ℝ)) * (1 / (P.T_tag : ℝ))) :
    (∀ R_tr i, IsProbDist (fibPosMarg R_tr i)) ∧
      (∀ (R_tr : Fin b.1 → Fin 4 → Fin P.q) (y_id : Word P.M0 b.1),
        pIdealFib R_tr (rawFiberEquiv P b.1 y_id).2 = ∏ i : Fin b.1,
          fibPosMarg R_tr i (fun ℓ => mainSig P (y_id i).1 ℓ, mainTag P (y_id i).1)) := by
  let eRF := rawFiberEquiv P b.1
  constructor
  · intro R_tr i
    have hp1 : IsProbDist (fun sig : Fin P.lSig → Fin P.q => ∏ ℓ : Fin P.lSig,
        if S_mask R_tr i then gibbsSigCenterProb P ℓ (stepDetCenter P b.1 (S_mask R_tr)
          (pFib R_tr) (prodStepEquiv P b.1 (i, ℓ.castSucc))) (sig ℓ) else 1 / (P.q : ℝ)) := by
      refine prod_pi_isProbDist (fun _ => Fin P.q)
        (fun ℓ a => if S_mask R_tr i then gibbsSigCenterProb P ℓ (stepDetCenter P b.1 (S_mask R_tr)
          (pFib R_tr) (prodStepEquiv P b.1 (i, ℓ.castSucc))) a else 1 / (P.q : ℝ)) (fun ℓ => ?_)
      by_cases hm : S_mask R_tr i
      · simp only [hm, ↓reduceIte]
        exact (gibbsSigCenterProb_prop P ℓ _ (p' := fun _ => 1 / (P.q : ℝ))
          ⟨fun _ => by positivity, by simp [hqR.ne']⟩).1
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun _ => by positivity, by simp [hqR.ne']⟩
    refine ⟨fun st => ?_, ?_⟩
    · rw [hfibPos_eq]; exact mul_nonneg (hp1.1 st.1) (by positivity)
    · simp_rw [hfibPos_eq]; rw [Fintype.sum_prod_type]; dsimp only
      have htag : (∑ _t : Fin P.T_tag, (1 / (P.T_tag : ℝ))) = 1 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_one_div_cancel (Nat.cast_pos.mpr P.T_tag_pos).ne']
      rw [Finset.sum_congr rfl (fun sig _ => by rw [← Finset.mul_sum, htag, mul_one])]
      exact hp1.2
  · intro R_tr y_id
    rw [hpIdeal_eq, ← Equiv.prod_comp (prodStepEquiv P b.1), Fintype.prod_prod_type]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Fin.prod_univ_castSucc, hfibPos_eq]
    have htag_eq : idealFibStepMarg P b.1 (S_mask R_tr) (pFib R_tr)
        (prodStepEquiv P b.1 (i, Fin.last P.lSig))
        ((eRF y_id).2 (prodStepEquiv P b.1 (i, Fin.last P.lSig))) = 1 / (P.T_tag : ℝ) := by
      have hk_div : (prodStepEquiv P b.1 (i, Fin.last P.lSig)).1 / (P.lSig + 1) = i.1 := by
        dsimp [prodStepEquiv]; rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 <
            P.lSig + 1),
          Nat.div_eq_of_lt (Nat.lt_succ_self P.lSig), zero_add]
      have hk_mod : (prodStepEquiv P b.1 (i, Fin.last P.lSig)).1 % (P.lSig + 1) = P.lSig := by
        dsimp [prodStepEquiv]; rw [add_comm, mul_comm, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (Nat.lt_succ_self P.lSig)]
      dsimp [idealFibStepMarg]
      have hi' : (⟨(prodStepEquiv P b.1 (i, Fin.last P.lSig)).1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq
            (prodStepEquiv P b.1 (i, Fin.last P.lSig)).2 (Nat.mul_comm _ _))⟩ :
          Fin b.1) = i := by ext; exact hk_div
      have hns : ¬ (prodStepEquiv P b.1 (i, Fin.last P.lSig)).1 % (P.lSig + 1) < P.lSig := by
        rw [hk_mod]; simp
      rw [hi']
      by_cases hm : S_mask R_tr i
      · simp only [hm, ↓reduceIte, hns, ↓reduceDIte]
      · have hcard : Fintype.card (stepAlpha P b.1 (prodStepEquiv P b.1 (i, Fin.last P.lSig))) =
            P.T_tag :=
          (Fintype.card_congr (stepAlphaEquivTag P b.1 hns)).trans (Fintype.card_fin P.T_tag)
        simp only [hm, Bool.false_eq_true, ↓reduceIte, hcard]
    have hsig_eq : ∀ ℓ : Fin P.lSig, idealFibStepMarg P b.1 (S_mask R_tr) (pFib R_tr)
        (prodStepEquiv P b.1 (i, ℓ.castSucc))
        ((eRF y_id).2 (prodStepEquiv P b.1 (i, ℓ.castSucc))) =
        if S_mask R_tr i then gibbsSigCenterProb P ℓ (stepDetCenter P b.1 (S_mask R_tr) (pFib R_tr)
          (prodStepEquiv P b.1 (i, ℓ.castSucc))) (mainSig P (y_id i).1 ℓ) else 1 / (P.q : ℝ) := by
      intro ℓ
      have hk_div : (prodStepEquiv P b.1 (i, ℓ.castSucc)).1 / (P.lSig + 1) = i.1 := by
        dsimp [prodStepEquiv]; rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 <
            P.lSig + 1),
          Nat.div_eq_of_lt (Nat.lt_succ_of_lt ℓ.2), zero_add]
      have hk_mod : (prodStepEquiv P b.1 (i, ℓ.castSucc)).1 % (P.lSig + 1) = ℓ.1 := by
        dsimp [prodStepEquiv]; rw [add_comm, mul_comm, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (Nat.lt_succ_of_lt ℓ.2)]
      have hi' : (⟨(prodStepEquiv P b.1 (i, ℓ.castSucc)).1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq
            (prodStepEquiv P b.1 (i, ℓ.castSucc)).2 (Nat.mul_comm _ _))⟩ :
          Fin b.1) = i := by ext; exact hk_div
      have hs_lt : (prodStepEquiv P b.1 (i, ℓ.castSucc)).1 % (P.lSig + 1) < P.lSig := by
        rw [hk_mod]; exact ℓ.2
      have hmsig : stepAlphaEquivSig P b.1 hs_lt ((eRF y_id).2 (prodStepEquiv P b.1 (i,
          ℓ.castSucc))) = mainSig P (y_id i).1 ℓ := by
        have hy := (eRF.symm_apply_apply y_id).symm
        have h1 := rawFiberEquiv_symm_mainSig P b.1 (eRF y_id).1 (eRF y_id).2 i ℓ hs_lt
        rw [← hy] at h1; exact h1.symm
      dsimp [idealFibStepMarg]
      rw [hi']
      by_cases hm : S_mask R_tr i
      · simp only [hm, ↓reduceIte, hs_lt, ↓reduceDIte, hmsig]
        have hℓ_eq : (⟨(prodStepEquiv P b.1 (i, ℓ.castSucc)).1 % (P.lSig + 1),
            hs_lt⟩ : Fin P.lSig) = ℓ := by ext; exact hk_mod
        rw [hℓ_eq]
      · have hcard : Fintype.card (stepAlpha P b.1 (prodStepEquiv P b.1 (i, ℓ.castSucc))) = P.q :=
          (Fintype.card_congr (stepAlphaEquivSig P b.1 hs_lt)).trans (Fintype.card_fin P.q)
        simp only [hm, Bool.false_eq_true, ↓reduceIte, hcard]
    rw [Finset.prod_congr rfl (fun ℓ _ => hsig_eq ℓ), htag_eq]

private lemma qRole_forced_hc_le_A (P : CompilerParams) (b : ℕ+)
    (hb_pos : (0 : ℝ) < (b.1 : ℝ)) (hD1_pos : (0 : ℝ) < (permTestD1 P : ℝ))
    {r0 rt : ℚ} (hrt1 : r0 / 2 ≤ rt)
    (c : ℝ) (hc_def : c = (r0 : ℝ) / (8 * (permTestD1 P : ℝ))) (hc_pos : 0 < c)
    {u : ℝ} (hu_u0 : u ≤ (r0 : ℝ) / (4 * (5 + 4 * (permTestD1 P : ℝ))) ∧
      u ≤ (r0 : ℝ) / (16 * (permTestD1 P : ℝ) * (permTestE0 P : ℝ)))
    (pRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (heq63_2 : (b.1 : ℝ) * ((rt : ℝ) - (5 + 4 * (permTestD1 P : ℝ)) * u) / (permTestD1 P : ℝ) ≤
      ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0))
    (p_mask : Fin b.1 → ℝ) (hp_mask_eq : ∀ i, p_mask i =
      ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * (if S_mask R i then (1 : ℝ) else 0))
    (hp_mask_bnd : ∀ i, 0 ≤ p_mask i ∧ p_mask i ≤ 1)
    (hp_mask_var : ∑ i : Fin b.1, p_mask i * (1 - p_mask i) ≤ (b.1 : ℝ) * (permTestE0 P : ℝ) * u) :
    let A_set : Finset (Fin b.1) := Finset.univ.filter (fun i => 1 / 2 ≤ p_mask i)
    (∑ i ∈ A_set, (1 - p_mask i) ≤ 2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u)) ∧
    (∑ i ∈ Finset.univ \ A_set, p_mask i ≤ 2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u)) ∧
    c * (b.1 : ℝ) ≤ (A_set.card : ℝ) ∧ 0 < A_set.card := by
  classical
  intro A_set
  have hA_err : ∑ i ∈ A_set, (1 - p_mask i) ≤ 2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u) := by
    have hpt : ∀ i ∈ A_set, 1 - p_mask i ≤ 2 * (p_mask i * (1 - p_mask i)) := fun i hi => by
      have hp_ge : 1 / 2 ≤ p_mask i := (Finset.mem_filter.mp hi).2
      have h1 : 0 ≤ 1 - p_mask i := by linarith only [(hp_mask_bnd i).2]
      have h2 : 1 ≤ 2 * p_mask i := by linarith only [hp_ge]
      calc
        1 - p_mask i = 1 * (1 - p_mask i) := (one_mul _).symm
        _ ≤ (2 * p_mask i) * (1 - p_mask i) := mul_le_mul_of_nonneg_right h2 h1
        _ = 2 * (p_mask i * (1 - p_mask i)) := by ring
    have hsub : ∑ i ∈ A_set, p_mask i * (1 - p_mask i) ≤
        ∑ i : Fin b.1, p_mask i * (1 - p_mask i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => mul_nonneg (hp_mask_bnd i).1 (by linarith only [(hp_mask_bnd i).2]))
    calc
      ∑ i ∈ A_set, (1 - p_mask i) ≤ ∑ i ∈ A_set, 2 * (p_mask i * (1 - p_mask i)) :=
        Finset.sum_le_sum hpt
      _ = 2 * ∑ i ∈ A_set, p_mask i * (1 - p_mask i) := by rw [Finset.mul_sum]
      _ ≤ 2 * ∑ i : Fin b.1, p_mask i * (1 - p_mask i) :=
        mul_le_mul_of_nonneg_left hsub (by norm_num)
      _ ≤ 2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u) :=
        mul_le_mul_of_nonneg_left hp_mask_var (by norm_num)
  have hAc_err : ∑ i ∈ Finset.univ \ A_set, p_mask i ≤
      2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u) := by
    have hpt : ∀ i ∈ Finset.univ \ A_set, p_mask i ≤ 2 * (p_mask i * (1 - p_mask i)) :=
      fun i hi => by
      have hi' : ¬ 1 / 2 ≤ p_mask i := fun h =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hp_lt : p_mask i < 1 / 2 := lt_of_not_ge hi'
      have h1 : 1 ≤ 2 * (1 - p_mask i) := by linarith only [hp_lt]
      calc
        p_mask i = p_mask i * 1 := (mul_one _).symm
        _ ≤ p_mask i * (2 * (1 - p_mask i)) := mul_le_mul_of_nonneg_left h1 (hp_mask_bnd i).1
        _ = 2 * (p_mask i * (1 - p_mask i)) := by ring
    have hsub : ∑ i ∈ Finset.univ \ A_set, p_mask i * (1 - p_mask i) ≤
        ∑ i : Fin b.1, p_mask i * (1 - p_mask i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => mul_nonneg (hp_mask_bnd i).1 (by linarith only [(hp_mask_bnd i).2]))
    calc
      ∑ i ∈ Finset.univ \ A_set, p_mask i ≤
          ∑ i ∈ Finset.univ \ A_set, 2 * (p_mask i * (1 - p_mask i)) :=
        Finset.sum_le_sum hpt
      _ = 2 * ∑ i ∈ Finset.univ \ A_set, p_mask i * (1 - p_mask i) := by rw [Finset.mul_sum]
      _ ≤ 2 * ∑ i : Fin b.1, p_mask i * (1 - p_mask i) :=
        mul_le_mul_of_nonneg_left hsub (by norm_num)
      _ ≤ 2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u) :=
        mul_le_mul_of_nonneg_left hp_mask_var (by norm_num)
  have hS_tot_ge : 2 * c * (b.1 : ℝ) ≤ ∑ i : Fin b.1, p_mask i := by
    have hsum_eq : ∑ i : Fin b.1, p_mask i =
        ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * ∑ i : Fin b.1,
          (if S_mask R i then (1 : ℝ) else 0) := by
      simp_rw [hp_mask_eq]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun R _ => (Finset.mul_sum _ _ _).symm)
    have hrt_ge : (r0 : ℝ) / 2 ≤ (rt : ℝ) := by exact_mod_cast hrt1
    have hu_le1 : (5 + 4 * (permTestD1 P : ℝ)) * u ≤ (r0 : ℝ) / 4 := by
      have hpos : 0 < 5 + 4 * (permTestD1 P : ℝ) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hu_u0.1 hpos.le
      have hrew : (5 + 4 * (permTestD1 P : ℝ)) *
          ((r0 : ℝ) / (4 * (5 + 4 * (permTestD1 P : ℝ)))) = (r0 : ℝ) / 4 := by
        field [hpos.ne']
      linarith only [h1, hrew]
    have hc_eq : (b.1 : ℝ) * ((r0 : ℝ) / 4) / (permTestD1 P : ℝ) = 2 * c * (b.1 : ℝ) := by
      rw [hc_def]; ring
    have hnum_ge : (r0 : ℝ) / 4 ≤ (rt : ℝ) - (5 + 4 * (permTestD1 P : ℝ)) * u := by
      linarith only [hrt_ge, hu_le1]
    have hdiv_ge := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_ge hb_pos.le)
      hD1_pos.le
    rw [hsum_eq]; linarith only [heq63_2, hdiv_ge, hc_eq]
  have hE0_u_le : 2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u) ≤ c * (b.1 : ℝ) := by
    have hE0_pos : 0 < (permTestE0 P : ℝ) := by
      exact_mod_cast (show 0 < permTestE0 P from by unfold permTestE0; omega)
    have h1 := mul_le_mul_of_nonneg_left hu_u0.2 (by positivity :
      0 ≤ 2 * (b.1 : ℝ) * (permTestE0 P : ℝ))
    have hrew : 2 * (b.1 : ℝ) * (permTestE0 P : ℝ) *
        ((r0 : ℝ) / (16 * (permTestD1 P : ℝ) * (permTestE0 P : ℝ))) = c * (b.1 : ℝ) := by
      rw [hc_def]; field [hD1_pos.ne', hE0_pos.ne']
    linarith only [h1, hrew]
  have hc_le_A : c * (b.1 : ℝ) ≤ (A_set.card : ℝ) := by
    have hsplit : ∑ i : Fin b.1, p_mask i =
        (∑ i ∈ A_set, p_mask i) + ∑ i ∈ Finset.univ \ A_set, p_mask i := by
      rw [← Finset.sum_sdiff (Finset.subset_univ A_set)]; ring
    have hA_le : ∑ i ∈ A_set, p_mask i ≤ (A_set.card : ℝ) := by
      calc
        ∑ i ∈ A_set, p_mask i ≤ ∑ _i ∈ A_set, (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => (hp_mask_bnd i).2)
        _ = (A_set.card : ℝ) := by simp
    linarith only [hS_tot_ge, hsplit, hA_le, hAc_err, hE0_u_le]
  have hA_pos : 0 < A_set.card := by
    have hposR : (0 : ℝ) < (A_set.card : ℝ) := lt_of_lt_of_le (mul_pos hc_pos hb_pos) hc_le_A
    exact_mod_cast hposR
  exact ⟨hA_err, hAc_err, hc_le_A, hA_pos⟩

private lemma qRole_forced_eRF_projJ_fst (P : CompilerParams) (b : ℕ+)
    (pFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (A_set : Finset (Fin b.1)) (n_len : ℕ) (eA : Fin n_len ≃ A_set)
    (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ)
    (α : QRoleKappaJ P b n_len) (r : Fin P.q) :
    (rawFiberEquiv P b.1 (qRoleProjJ P b pFib S_mask A_set n_len eA J α r).2).1 =
      qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2 := by
  classical
  let eRF := rawFiberEquiv P b.1
  funext i' s'
  have h3 := rawFiberEquiv_symm_mainRaw P b.1
    (eRF (qRoleProjJ P b pFib S_mask A_set n_len eA J α r).2).1
    (eRF (qRoleProjJ P b pFib S_mask A_set n_len eA J α r).2).2 i'
  rw [Prod.mk.eta, eRF.symm_apply_apply] at h3
  rw [← congrFun h3 s']
  dsimp [qRoleProjJ]; split_ifs with hcond
  · dsimp [probeNoiseTuple]; rw [mainRaw_mainIdxEncode]
    dsimp [qRoleSplice]; simp only [hcond.1.1, ↓reduceDIte]
  · exact mainRaw_mainIdxEncode P _ _ _ s'

private lemma qRole_forced_pos_coord_eq_pos (P : CompilerParams) (b : ℕ+) (hq : 0 < P.q)
    (pFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (fibPosMarg : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 →
      ((Fin P.lSig → Fin P.q) × Fin P.T_tag) → ℝ)
    (hfibPos_eq : ∀ R_tr i st, fibPosMarg R_tr i st =
      (∏ ℓ : Fin P.lSig, if S_mask R_tr i then
          gibbsSigCenterProb P ℓ (stepDetCenter P b.1 (S_mask R_tr) (pFib R_tr)
            (prodStepEquiv P b.1 (i, ℓ.castSucc))) (st.1 ℓ)
        else 1 / (P.q : ℝ)) * (1 / (P.T_tag : ℝ)))
    (A_set : Finset (Fin b.1)) (n_len : ℕ) (eA : Fin n_len ≃ A_set)
    (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ)
    (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q)
    (sq : Fin P.q → (QRoleSeedRaw P b × (Fin b.1 → Fin 4 → Fin P.q)))
    (r : Fin P.q) (f0 : QRoleSeedRaw P b) (y_id0 : Word P.M0 b.1) (i : Fin b.1)
    (hRid : qRoleSplice P b n_len A_set eA (Rq r) (sq r).2 = (rawFiberEquiv P b.1 y_id0).1)
    (hRf0 : (sq r).1 = f0)
    (hraw_y : mainRaw P (y_id0 i).1 = (rawFiberEquiv P b.1 y_id0).1 i)
    (hcond : (i ∈ A_set ∧ ∀ r', S_mask ((sq r').1
      (qRoleSplice P b n_len A_set eA (Rq r') (sq r').2)) i = true) ∧ J Rq ≠ 0) :
    (∑ pc : QRolePosChoice P,
      (if (if hcond' : (i ∈ A_set ∧ ∀ r', S_mask ((sq r').1
            (qRoleSplice P b n_len A_set eA (Rq r') (sq r').2)) i = true) ∧ J Rq ≠ 0 then
          probeNoiseTuple P (fun r' => Rq r' (eA.symm ⟨i, hcond'.1.1⟩))
            (fun ℓ r' =>
              let R_tr := (sq r').1 (qRoleSplice P b n_len A_set eA (Rq r') (sq r').2)
              stepDetCenter P b.1 (S_mask R_tr) (pFib R_tr)
                (prodStepEquiv P b.1 ((eA (eA.symm ⟨i, hcond'.1.1⟩)).1, ℓ.castSucc))) pc.1 r
        else mainIdxEncode P ((rawFiberEquiv P b.1 y_id0).1 i) (pc.2 r).1 (pc.2 r).2) = y_id0 i
      then qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J Rq sq i pc else 0)) =
    fibPosMarg (f0 (rawFiberEquiv P b.1 y_id0).1) i
      (fun ℓ => mainSig P (y_id0 i).1 ℓ, mainTag P (y_id0 i).1) := by
  classical
  let eRF := rawFiberEquiv P b.1
  let R_id0 := (eRF y_id0).1
  have hR_tr_f0 : (sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2) = f0 R_id0 := by
    rw [hRid, hRf0]
  have hR_raw_eq : Rq r (eA.symm ⟨i, hcond.1.1⟩) = R_id0 i := by
    have := congrFun hRid i
    dsimp [qRoleSplice] at this; simp only [hcond.1.1, ↓reduceDIte] at this; exact this
  let C_col : Fin P.lSig → Fin P.q → Fin P.q := fun ℓ r' =>
    let R_tr := (sq r').1 (qRoleSplice P b n_len A_set eA (Rq r') (sq r').2)
    stepDetCenter P b.1 (S_mask R_tr) (pFib R_tr)
      (prodStepEquiv P b.1 ((eA (eA.symm ⟨i, hcond.1.1⟩)).1, ℓ.castSucc))
  have hC_eq : (fun ℓ => C_col ℓ r) =
      fun ℓ => stepDetCenter P b.1 (S_mask (f0 R_id0)) (pFib (f0 R_id0))
        (prodStepEquiv P b.1 (i, ℓ.castSucc)) := by
    funext ℓ; dsimp [C_col]; rw [hR_tr_f0]; simp only [Equiv.apply_symm_apply]
  have hp_sum := (probeNoiseProb_props P (fun r' => Rq r' (eA.symm ⟨i, hcond.1.1⟩))
    C_col).2.2 r (mainSig P (y_id0 i).1) (mainTag P (y_id0 i).1)
  have hsm : S_mask (f0 R_id0) i = true := by rw [← hR_tr_f0]; exact hcond.1.2 r
  have hsimp_pc : ∀ pc : QRolePosChoice P,
      (if (if hcond' : (i ∈ A_set ∧ ∀ r', S_mask ((sq r').1
            (qRoleSplice P b n_len A_set eA (Rq r') (sq r').2)) i = true) ∧ J Rq ≠ 0 then
          probeNoiseTuple P (fun r' => Rq r' (eA.symm ⟨i, hcond'.1.1⟩))
            (fun ℓ r' =>
              let R_tr := (sq r').1 (qRoleSplice P b n_len A_set eA (Rq r') (sq r').2)
              stepDetCenter P b.1 (S_mask R_tr) (pFib R_tr)
                (prodStepEquiv P b.1 ((eA (eA.symm ⟨i, hcond'.1.1⟩)).1, ℓ.castSucc))) pc.1 r
        else mainIdxEncode P ((eRF y_id0).1 i) (pc.2 r).1 (pc.2 r).2) = y_id0 i
      then qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J Rq sq i pc else 0) =
      (if probeNoiseTuple P (fun r' => Rq r' (eA.symm ⟨i, hcond.1.1⟩)) C_col pc.1 r = y_id0 i
      then qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J Rq sq i pc else 0) :=
    fun pc => by rw [qRole_dite_true_eq _ _ hcond]
  let instPC : Fintype (ProbeNoiseSpace P ×
      (Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag)) := inferInstance
  have hprod_pc : (∑ pc : QRolePosChoice P,
      if probeNoiseTuple P (fun r' => Rq r' (eA.symm ⟨i, hcond.1.1⟩)) C_col pc.1 r = y_id0 i
      then qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J Rq sq i pc else 0) =
      ∑ η : ProbeNoiseSpace P, ∑ f : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag,
        if probeNoiseTuple P (fun r' => Rq r' (eA.symm ⟨i, hcond.1.1⟩)) C_col η r = y_id0 i
        then qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J Rq sq i (η, f) else 0 :=
    (qRole_fintype_sum_inst_congr _ instPC _).trans (Fintype.sum_prod_type _)
  have hsplit_pc : (∑ pc : QRolePosChoice P,
      (if (if hcond' : (i ∈ A_set ∧ ∀ r', S_mask ((sq r').1
            (qRoleSplice P b n_len A_set eA (Rq r') (sq r').2)) i = true) ∧ J Rq ≠ 0 then
          probeNoiseTuple P (fun r' => Rq r' (eA.symm ⟨i, hcond'.1.1⟩))
            (fun ℓ r' =>
              let R_tr := (sq r').1 (qRoleSplice P b n_len A_set eA (Rq r') (sq r').2)
              stepDetCenter P b.1 (S_mask R_tr) (pFib R_tr)
                (prodStepEquiv P b.1 ((eA (eA.symm ⟨i, hcond'.1.1⟩)).1, ℓ.castSucc))) pc.1 r
        else mainIdxEncode P ((eRF y_id0).1 i) (pc.2 r).1 (pc.2 r).2) = y_id0 i
      then qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J Rq sq i pc else 0)) =
      ∑ η : ProbeNoiseSpace P,
        if (fun ℓ => applyDisjointErr (C_col ℓ) (η.1 ℓ) r) =
          mainSig P (y_id0 i).1 ∧ η.2 r = mainTag P (y_id0 i).1
        then probeNoiseProb P η else 0 := by
    rw [Finset.sum_congr rfl (fun pc _ => hsimp_pc pc), hprod_pc]
    refine Finset.sum_congr rfl (fun η _ => ?_)
    have hposJ : ∀ f, qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J Rq sq i (η, f) =
        probeNoiseProb P η * (if f = qRoleFreeDef P hq then (1 : ℝ) else 0) := fun f => by
      dsimp [qRolePosProbJ]; rw [qRole_ite_true_eq _ _ hcond]
    have hpt_f : ∀ f : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag,
        (if probeNoiseTuple P (fun r' => Rq r' (eA.symm ⟨i, hcond.1.1⟩)) C_col η r = y_id0 i
          then qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J Rq sq i (η, f) else 0) =
        (if f = qRoleFreeDef P hq then 1 else 0) *
          (if probeNoiseTuple P (fun r' => Rq r' (eA.symm ⟨i, hcond.1.1⟩)) C_col η r = y_id0 i
            then probeNoiseProb P η else 0) := fun f => by
      rw [hposJ f]; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun f _ => hpt_f f), ← Finset.sum_mul, Finset.sum_ite_eq']
    rw [qRole_ite_true_eq _ _ (Finset.mem_univ _), one_mul]
    have hm_iff : probeNoiseTuple P (fun r' => Rq r' (eA.symm ⟨i, hcond.1.1⟩)) C_col η r =
        y_id0 i ↔ (fun ℓ => applyDisjointErr (C_col ℓ) (η.1 ℓ) r) = mainSig P (y_id0 i).1 ∧
          η.2 r = mainTag P (y_id0 i).1 := by
      dsimp [probeNoiseTuple]; constructor <;> intro h
      · constructor
        · funext ℓ
          have h1 := congrArg (fun m => mainSig P m.1 ℓ) h
          rw [mainSig_mainIdxEncode] at h1; exact h1
        · have h1 := congrArg (fun m => mainTag P m.1) h
          rw [mainTag_mainIdxEncode] at h1; exact h1
      · rw [hR_raw_eq, ← mainIdxEncode_eta P (y_id0 i), hraw_y, h.1, h.2]
    simp only [hm_iff]
  rw [hsplit_pc, hp_sum, hfibPos_eq]
  dsimp only [R_id0, eRF] at hsm hC_eq
  congr 1
  refine Finset.prod_congr rfl (fun ℓ _ => ?_)
  rw [qRole_ite_true_eq _ _ hsm, congrFun hC_eq ℓ]

private lemma qRole_forced_pos_coord_eq_neg (P : CompilerParams) (b : ℕ+) (hq : 0 < P.q)
    (pFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (fibPosMarg : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 →
      ((Fin P.lSig → Fin P.q) × Fin P.T_tag) → ℝ)
    (hfibPos_prob : ∀ R_tr i, IsProbDist (fibPosMarg R_tr i))
    (A_set : Finset (Fin b.1)) (n_len : ℕ) (eA : Fin n_len ≃ A_set)
    (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ)
    (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q)
    (sq : Fin P.q → (QRoleSeedRaw P b × (Fin b.1 → Fin 4 → Fin P.q)))
    (r : Fin P.q) (f0 : QRoleSeedRaw P b) (y_id0 : Word P.M0 b.1) (i : Fin b.1)
    (hRid : qRoleSplice P b n_len A_set eA (Rq r) (sq r).2 = (rawFiberEquiv P b.1 y_id0).1)
    (hRf0 : (sq r).1 = f0)
    (hraw_y : mainRaw P (y_id0 i).1 = (rawFiberEquiv P b.1 y_id0).1 i)
    (hcond : ¬ ((i ∈ A_set ∧ ∀ r', S_mask ((sq r').1
      (qRoleSplice P b n_len A_set eA (Rq r') (sq r').2)) i = true) ∧ J Rq ≠ 0)) :
    (∑ pc : QRolePosChoice P,
      (if (if hcond' : (i ∈ A_set ∧ ∀ r', S_mask ((sq r').1
            (qRoleSplice P b n_len A_set eA (Rq r') (sq r').2)) i = true) ∧ J Rq ≠ 0 then
          probeNoiseTuple P (fun r' => Rq r' (eA.symm ⟨i, hcond'.1.1⟩))
            (fun ℓ r' =>
              let R_tr := (sq r').1 (qRoleSplice P b n_len A_set eA (Rq r') (sq r').2)
              stepDetCenter P b.1 (S_mask R_tr) (pFib R_tr)
                (prodStepEquiv P b.1 ((eA (eA.symm ⟨i, hcond'.1.1⟩)).1, ℓ.castSucc))) pc.1 r
        else mainIdxEncode P ((rawFiberEquiv P b.1 y_id0).1 i) (pc.2 r).1 (pc.2 r).2) = y_id0 i
      then qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J Rq sq i pc else 0)) =
    fibPosMarg (f0 (rawFiberEquiv P b.1 y_id0).1) i
      (fun ℓ => mainSig P (y_id0 i).1 ℓ, mainTag P (y_id0 i).1) := by
  classical
  let eRF := rawFiberEquiv P b.1
  let R_id0 := (eRF y_id0).1
  have hsimp_pc : ∀ pc : QRolePosChoice P,
      (if (if hcond' : (i ∈ A_set ∧ ∀ r', S_mask ((sq r').1
            (qRoleSplice P b n_len A_set eA (Rq r') (sq r').2)) i = true) ∧ J Rq ≠ 0 then
          probeNoiseTuple P (fun r' => Rq r' (eA.symm ⟨i, hcond'.1.1⟩))
            (fun ℓ r' =>
              let R_tr := (sq r').1 (qRoleSplice P b n_len A_set eA (Rq r') (sq r').2)
              stepDetCenter P b.1 (S_mask R_tr) (pFib R_tr)
                (prodStepEquiv P b.1 ((eA (eA.symm ⟨i, hcond'.1.1⟩)).1, ℓ.castSucc))) pc.1 r
        else mainIdxEncode P (R_id0 i) (pc.2 r).1 (pc.2 r).2) = y_id0 i
      then qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J Rq sq i pc else 0) =
      (if mainIdxEncode P (R_id0 i) (pc.2 r).1 (pc.2 r).2 = y_id0 i
      then qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J Rq sq i pc else 0) :=
    fun pc => by rw [qRole_dite_false_eq _ _ hcond]
  let instPC : Fintype (ProbeNoiseSpace P ×
      (Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag)) := inferInstance
  have hprod_pc : (∑ pc : QRolePosChoice P,
      if mainIdxEncode P (R_id0 i) (pc.2 r).1 (pc.2 r).2 = y_id0 i
      then qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J Rq sq i pc else 0) =
      ∑ η : ProbeNoiseSpace P, ∑ f : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag,
        if mainIdxEncode P (R_id0 i) (f r).1 (f r).2 = y_id0 i
        then qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J Rq sq i (η, f) else 0 :=
    (qRole_fintype_sum_inst_congr _ instPC _).trans (Fintype.sum_prod_type _)
  have hη : ∀ η : ProbeNoiseSpace P,
      (∑ f : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag,
        if mainIdxEncode P (R_id0 i) (f r).1 (f r).2 = y_id0 i
        then qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J Rq sq i (η, f)
        else 0) =
      (if η = qRoleEtaDef P then (1 : ℝ) else 0) *
        ∑ f : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag,
          if f r = (mainSig P (y_id0 i).1, mainTag P (y_id0 i).1) then
            ∏ r' : Fin P.q, fibPosMarg ((sq r').1
              (qRoleSplice P b n_len A_set eA (Rq r') (sq r').2)) i (f r') else 0 := by
    intro η
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    dsimp [qRolePosProbJ]
    rw [qRole_ite_false_eq _ _ hcond]
    have hm_iff : mainIdxEncode P (R_id0 i) (f r).1 (f r).2 = y_id0 i ↔
        f r = (mainSig P (y_id0 i).1, mainTag P (y_id0 i).1) := by
      constructor <;> intro h
      · refine Prod.ext (funext fun ℓ => ?_) ?_
        · exact (mainSig_mainIdxEncode P _ _ _ ℓ).symm.trans
            (congrArg (fun m => mainSig P m.1 ℓ) h)
        · exact (mainTag_mainIdxEncode P _ _ _).symm.trans
            (congrArg (fun m => mainTag P m.1) h)
      · rw [← mainIdxEncode_eta P (y_id0 i), hraw_y, h]
    by_cases hc : mainIdxEncode P (R_id0 i) (f r).1 (f r).2 = y_id0 i
    · rw [qRole_ite_true_eq _ _ hc, qRole_ite_true_eq _ _ (hm_iff.mp hc)]
    · rw [qRole_ite_false_eq _ _ hc, qRole_ite_false_eq _ _ (mt hm_iff.mpr hc), mul_zero]
  have hm_f : (∑ f : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag,
      if f r = (mainSig P (y_id0 i).1, mainTag P (y_id0 i).1) then
        ∏ r' : Fin P.q, fibPosMarg ((sq r').1
          (qRoleSplice P b n_len A_set eA (Rq r') (sq r').2)) i (f r') else 0) =
      fibPosMarg ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i
        (mainSig P (y_id0 i).1, mainTag P (y_id0 i).1) :=
    (qRole_fintype_sum_inst_congr _ Pi.instFintype _).trans
      (prod_pi_eval_marginal
        (fun _ => (Fin P.lSig → Fin P.q) × Fin P.T_tag)
        (fun r' => fibPosMarg ((sq r').1
          (qRoleSplice P b n_len A_set eA (Rq r') (sq r').2)) i)
        (fun r' => hfibPos_prob _ i) r (mainSig P (y_id0 i).1, mainTag P (y_id0 i).1))
  rw [Finset.sum_congr rfl (fun pc _ => hsimp_pc pc), hprod_pc]
  rw [Finset.sum_congr rfl (fun η _ => hη η), ← Finset.sum_mul, Finset.sum_ite_eq']
  rw [qRole_ite_true_eq _ _ (Finset.mem_univ _), one_mul, hm_f, hRid, hRf0]

private lemma qRole_forced_pos_coord_eq (P : CompilerParams) (b : ℕ+) (hq : 0 < P.q)
    (pFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (fibPosMarg : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 →
      ((Fin P.lSig → Fin P.q) × Fin P.T_tag) → ℝ)
    (hfibPos_prob : ∀ R_tr i, IsProbDist (fibPosMarg R_tr i))
    (hfibPos_eq : ∀ R_tr i st, fibPosMarg R_tr i st =
      (∏ ℓ : Fin P.lSig, if S_mask R_tr i then
          gibbsSigCenterProb P ℓ (stepDetCenter P b.1 (S_mask R_tr) (pFib R_tr)
            (prodStepEquiv P b.1 (i, ℓ.castSucc))) (st.1 ℓ)
        else 1 / (P.q : ℝ)) * (1 / (P.T_tag : ℝ)))
    (A_set : Finset (Fin b.1)) (n_len : ℕ) (eA : Fin n_len ≃ A_set)
    (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ)
    (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q)
    (sq : Fin P.q → (QRoleSeedRaw P b × (Fin b.1 → Fin 4 → Fin P.q)))
    (r : Fin P.q) (f0 : QRoleSeedRaw P b) (y_id0 : Word P.M0 b.1) (i : Fin b.1)
    (hRid : qRoleSplice P b n_len A_set eA (Rq r) (sq r).2 = (rawFiberEquiv P b.1 y_id0).1)
    (hRf0 : (sq r).1 = f0) :
    (∑ pc : QRolePosChoice P,
      (if (if hcond : (i ∈ A_set ∧ ∀ r', S_mask ((sq r').1
            (qRoleSplice P b n_len A_set eA (Rq r') (sq r').2)) i = true) ∧ J Rq ≠ 0 then
          probeNoiseTuple P (fun r' => Rq r' (eA.symm ⟨i, hcond.1.1⟩))
            (fun ℓ r' =>
              let R_tr := (sq r').1 (qRoleSplice P b n_len A_set eA (Rq r') (sq r').2)
              stepDetCenter P b.1 (S_mask R_tr) (pFib R_tr)
                (prodStepEquiv P b.1 ((eA (eA.symm ⟨i, hcond.1.1⟩)).1, ℓ.castSucc))) pc.1 r
        else mainIdxEncode P ((rawFiberEquiv P b.1 y_id0).1 i) (pc.2 r).1 (pc.2 r).2) = y_id0 i
      then qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J Rq sq i pc else 0)) =
    fibPosMarg (f0 (rawFiberEquiv P b.1 y_id0).1) i
      (fun ℓ => mainSig P (y_id0 i).1 ℓ, mainTag P (y_id0 i).1) := by
  classical
  let eRF := rawFiberEquiv P b.1
  let R_id0 := (eRF y_id0).1
  have hraw_y : mainRaw P (y_id0 i).1 = R_id0 i := by
    have hy0 := (eRF.symm_apply_apply y_id0).symm
    have h3 := rawFiberEquiv_symm_mainRaw P b.1 R_id0 (eRF y_id0).2 i
    rw [← hy0] at h3; exact h3.symm
  by_cases hcond : (i ∈ A_set ∧ ∀ r', S_mask ((sq r').1
      (qRoleSplice P b n_len A_set eA (Rq r') (sq r').2)) i = true) ∧ J Rq ≠ 0
  · exact qRole_forced_pos_coord_eq_pos P b hq pFib S_mask fibPosMarg hfibPos_eq
      A_set n_len eA J Rq sq r f0 y_id0 i hRid hRf0 hraw_y hcond
  · exact qRole_forced_pos_coord_eq_neg P b hq pFib S_mask fibPosMarg hfibPos_prob
      A_set n_len eA J Rq sq r f0 y_id0 i hRid hRf0 hraw_y hcond

private lemma qRole_forced_hmarg_J_sum_sq (P : CompilerParams) (b : ℕ+)
    (hqR : (0 : ℝ) < (P.q : ℝ)) [Fintype (QRoleSeedRaw P b)]
    (pSeedRaw : QRoleSeedRaw P b → ℝ) (hpSeedRaw : IsProbDist pSeedRaw)
    (uRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (huRaw_eq : ∀ R, uRaw R = 1 / ((P.q ^ (b.1 * 4) : ℕ) : ℝ))
    (huRaw_prob : IsProbDist uRaw)
    (A_set : Finset (Fin b.1)) (n_len : ℕ) (eA : Fin n_len ≃ A_set)
    (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ)
    (r : Fin P.q) (R_id0 : Fin b.1 → Fin 4 → Fin P.q) (f0 : QRoleSeedRaw P b)
    (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q) :
    (∑ sq : Fin P.q → (QRoleSeedRaw P b × (Fin b.1 → Fin 4 → Fin P.q)),
      J Rq * ((∏ r', pSeedRaw (sq r').1 * uRaw (sq r').2) *
        (if qRoleSplice P b n_len A_set eA (Rq r) (sq r).2 = R_id0 ∧
            (sq r).1 = f0 then (1 : ℝ) else 0))) =
    J Rq * (if ∀ j : Fin n_len, Rq r j = R_id0 (eA j).1 then
      pSeedRaw f0 * (1 / ((P.q ^ (4 * (b.1 - n_len)) : ℕ) : ℝ)) else 0) := by
  classical
  let MSeed := QRoleSeedRaw P b × (Fin b.1 → Fin 4 → Fin P.q)
  let pMSeed : MSeed → ℝ := fun s => pSeedRaw s.1 * uRaw s.2
  have hpMSeed : IsProbDist pMSeed := ⟨fun s => mul_nonneg (hpSeedRaw.1 s.1) (huRaw_prob.1 s.2), by
    rw [Fintype.sum_prod_type]
    dsimp only [pMSeed]
    rw [Finset.sum_congr rfl (fun _ _ => by rw [← Finset.mul_sum, huRaw_prob.2, mul_one])]
    exact hpSeedRaw.2⟩
  rw [← Finset.mul_sum]
  congr 1
  have hite_rfl : ∀ (x y : ℝ), (if r = r then x else y) = x :=
    fun _ _ => qRole_ite_true_eq _ _ rfl
  have hite_ne : ∀ (r' : Fin P.q), r' ≠ r → ∀ (x y : ℝ), (if r' = r then x else y) = y :=
    fun _ hr' _ _ => qRole_ite_false_eq _ _ hr'
  have hprod_sq : ∀ sq : Fin P.q → MSeed,
      (∏ r', pMSeed (sq r')) *
        (if qRoleSplice P b n_len A_set eA (Rq r) (sq r).2 = R_id0 ∧ (sq r).1 = f0
          then (1 : ℝ) else 0) =
      ∏ r' : Fin P.q, if r' = r then
        pMSeed (sq r') * (if qRoleSplice P b n_len A_set eA (Rq r) (sq r').2 = R_id0 ∧
            (sq r').1 = f0 then (1 : ℝ) else 0) else pMSeed (sq r') := fun sq => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    have hrest : ∏ r' ∈ Finset.univ.erase r,
        (if r' = r then
          pMSeed (sq r') * (if qRoleSplice P b n_len A_set eA (Rq r) (sq r').2 = R_id0 ∧
              (sq r').1 = f0 then (1 : ℝ) else 0)
        else pMSeed (sq r')) =
        ∏ r' ∈ Finset.univ.erase r, pMSeed (sq r') :=
      Finset.prod_congr rfl (fun r' hr' => hite_ne r' (Finset.mem_erase.mp hr').1 _ _)
    refine Eq.trans ?_ (Finset.mul_prod_erase Finset.univ (fun r' => if r' = r then
      pMSeed (sq r') * (if qRoleSplice P b n_len A_set eA (Rq r) (sq r').2 = R_id0 ∧
        (sq r').1 = f0 then (1 : ℝ) else 0) else pMSeed (sq r')) (Finset.mem_univ r))
    refine Eq.trans ?_ (congrArg₂ (· * ·) (hite_rfl _ _).symm hrest.symm)
    ring
  rw [Finset.sum_congr rfl (fun sq _ => hprod_sq sq), ← Fintype.prod_sum
    (fun (r' : Fin P.q) (s : MSeed) => if r' = r then
      pMSeed s * (if qRoleSplice P b n_len A_set eA (Rq r) s.2 = R_id0 ∧ s.1 = f0
        then (1 : ℝ) else 0) else pMSeed s)]
  have hfac_r' : ∀ r' : Fin P.q, r' ≠ r → (∑ s : MSeed,
      (if r' = r then
        pMSeed s * (if qRoleSplice P b n_len A_set eA (Rq r) s.2 = R_id0 ∧ s.1 = f0
          then (1 : ℝ) else 0)
      else pMSeed s)) = 1 := fun r' hr' => by
    rw [Finset.sum_congr rfl (fun s _ => hite_ne r' hr' _ _)]; exact hpMSeed.2
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
  have hrest1 : ∏ r' ∈ Finset.univ.erase r, (∑ s : MSeed,
      (if r' = r then
        pMSeed s * (if qRoleSplice P b n_len A_set eA (Rq r) s.2 = R_id0 ∧ s.1 = f0
          then (1 : ℝ) else 0)
      else pMSeed s)) = 1 :=
    Finset.prod_eq_one (fun r' hr' => hfac_r' r' (Finset.mem_erase.mp hr').1)
  refine (congrArg₂ (· * ·) (Finset.sum_congr rfl (fun s _ => hite_rfl _ _)) hrest1).trans ?_
  rw [mul_one]
  rw [show (∑ s : MSeed, pMSeed s *
      (if qRoleSplice P b n_len A_set eA (Rq r) s.2 = R_id0 ∧ s.1 = f0 then (1 : ℝ) else 0)) =
      ∑ f : QRoleSeedRaw P b, ∑ R_pad : Fin b.1 → Fin 4 → Fin P.q,
        pMSeed (f, R_pad) *
          (if qRoleSplice P b n_len A_set eA (Rq r) R_pad = R_id0 ∧ f = f0
            then (1 : ℝ) else 0) from Fintype.sum_prod_type _]
  have hseed_eq : ∀ f R_pad, pMSeed (f, R_pad) *
      (if qRoleSplice P b n_len A_set eA (Rq r) R_pad = R_id0 ∧ f = f0 then (1 : ℝ) else 0) =
      (if f = f0 then pSeedRaw f else 0) *
        (if qRoleSplice P b n_len A_set eA (Rq r) R_pad = R_id0 then uRaw R_pad else 0) :=
    fun f R_pad => by
      dsimp [pMSeed]
      by_cases h1 : qRoleSplice P b n_len A_set eA (Rq r) R_pad = R_id0
      · by_cases h2 : f = f0
        · rw [qRole_ite_true_eq _ _ ⟨h1, h2⟩, qRole_ite_true_eq _ _ h2,
            qRole_ite_true_eq _ _ h1]; ring
        · have hne : ¬ (qRoleSplice P b n_len A_set eA (Rq r) R_pad = R_id0 ∧ f = f0) :=
            fun h => h2 h.2
          rw [qRole_ite_false_eq _ _ hne, qRole_ite_false_eq _ _ h2, mul_zero, zero_mul]
      · have hne : ¬ (qRoleSplice P b n_len A_set eA (Rq r) R_pad = R_id0 ∧ f = f0) :=
          fun h => h1 h.1
        rw [qRole_ite_false_eq _ _ hne, qRole_ite_false_eq _ _ h1, mul_zero, mul_zero]
  simp_rw [hseed_eq, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_ite_eq' Finset.univ f0 pSeedRaw,
    qRole_ite_true_eq _ _ (Finset.mem_univ f0)]
  by_cases hlive : ∀ j : Fin n_len, Rq r j = R_id0 (eA j).1
  · rw [qRole_ite_true_eq _ _ hlive]
    congr 1
    have hspl_iff : ∀ R_pad : Fin b.1 → Fin 4 → Fin P.q,
        qRoleSplice P b n_len A_set eA (Rq r) R_pad = R_id0 ↔
        ∀ i : Fin b.1, i ∉ A_set → R_pad i = R_id0 i := fun R_pad => by
      constructor <;> intro h
      · intro i hi
        have := congrFun h i
        dsimp [qRoleSplice] at this; simp only [hi, ↓reduceDIte] at this; exact this
      · funext i; dsimp [qRoleSplice]; by_cases hi : i ∈ A_set
        · simp only [hi, ↓reduceDIte]; exact hlive (eA.symm ⟨i, hi⟩) |> fun hj => by
            have he : (eA (eA.symm ⟨i, hi⟩)).1 = i := congrArg Subtype.val (eA.apply_symm_apply _)
            rw [hj, he]
        · simp only [hi, ↓reduceDIte]; exact h i hi
    have hu_prod : ∀ R_pad : Fin b.1 → Fin 4 → Fin P.q,
        (if qRoleSplice P b n_len A_set eA (Rq r) R_pad = R_id0 then uRaw R_pad else 0) =
        ∏ i : Fin b.1, if i ∈ A_set then 1 / ((P.q ^ 4 : ℕ) : ℝ)
          else (if R_pad i = R_id0 i then 1 / ((P.q ^ 4 : ℕ) : ℝ) else 0) := fun R_pad => by
      have hu_p : uRaw R_pad = ∏ _i : Fin b.1, 1 / ((P.q ^ 4 : ℕ) : ℝ) := by
        rw [huRaw_eq R_pad, Finset.prod_const, Finset.card_fin, one_div_pow, ← Nat.cast_pow,
          ← pow_mul, mul_comm 4 b.1]
      by_cases hp : ∀ i : Fin b.1, i ∉ A_set → R_pad i = R_id0 i
      · have hp' : qRoleSplice P b n_len A_set eA (Rq r) R_pad = R_id0 := (hspl_iff R_pad).mpr hp
        simp only [hp', ↓reduceIte, hu_p]
        refine Finset.prod_congr rfl (fun i _ => by
          by_cases hi : i ∈ A_set
          · simp [hi]
          · simp [hi, hp i hi])
      · have hp' : qRoleSplice P b n_len A_set eA (Rq r) R_pad ≠ R_id0 :=
          fun h => hp ((hspl_iff R_pad).mp h)
        simp only [hp', ↓reduceIte]
        have hex : ∃ i0, i0 ∉ A_set ∧ R_pad i0 ≠ R_id0 i0 := by
          by_contra hall; apply hp; intro i hi; by_contra hne; exact hall ⟨i, hi, hne⟩
        obtain ⟨i0, hi0, hne⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0, hne])).symm
    have hps_spl := (Fintype.prod_sum (fun (i : Fin b.1) (x : Fin 4 → Fin P.q) =>
      if i ∈ A_set then 1 / ((P.q ^ 4 : ℕ) : ℝ)
      else (if x = R_id0 i then 1 / ((P.q ^ 4 : ℕ) : ℝ) else 0))).symm
    rw [Finset.sum_congr rfl (fun R_pad _ => hu_prod R_pad), hps_spl]
    have hfac_i : ∀ i : Fin b.1, (∑ x : Fin 4 → Fin P.q,
        if i ∈ A_set then 1 / ((P.q ^ 4 : ℕ) : ℝ)
        else (if x = R_id0 i then 1 / ((P.q ^ 4 : ℕ) : ℝ) else 0)) =
        if i ∈ A_set then (1 : ℝ) else 1 / ((P.q ^ 4 : ℕ) : ℝ) := fun i => by
      have hq4_ne : ((P.q ^ 4 : ℕ) : ℝ) ≠ 0 := by
        have hq0 : 0 < P.q := Nat.cast_pos.mp hqR; positivity
      by_cases hi : i ∈ A_set
      · simp only [hi, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul, mul_one_div, div_self hq4_ne]
      · simp [hi]
    simp_rw [hfac_i]
    rw [← Finset.prod_sdiff (Finset.subset_univ A_set)]
    have h1 : ∏ i ∈ A_set, (if i ∈ A_set then (1 : ℝ) else 1 / ((P.q ^ 4 : ℕ) : ℝ)) = 1 :=
      Finset.prod_eq_one (fun i hi => by simp [hi])
    have h2 : ∏ i ∈ Finset.univ \ A_set,
        (if i ∈ A_set then (1 : ℝ) else 1 / ((P.q ^ 4 : ℕ) : ℝ)) =
        1 / ((P.q ^ (4 * (b.1 - n_len)) : ℕ) : ℝ) := by
      have hpt : ∀ i ∈ Finset.univ \ A_set,
          (if i ∈ A_set then (1 : ℝ) else 1 / ((P.q ^ 4 : ℕ) : ℝ)) =
          1 / ((P.q ^ 4 : ℕ) : ℝ) := fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
      have hA_card : A_set.card = n_len := (Fintype.card_coe A_set).symm.trans
        ((Fintype.card_congr eA.symm).trans (Fintype.card_fin n_len))
      rw [Finset.prod_congr rfl hpt, Finset.prod_const,
        Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_fin, one_div_pow, hA_card]
      congr 2; exact_mod_cast (pow_mul P.q 4 (b.1 - n_len)).symm
    rw [h2, h1, mul_one]
  · simp only [hlive, ↓reduceIte]
    have hex : ∃ j0, Rq r j0 ≠ R_id0 (eA j0).1 := by
      by_contra hall; apply hlive; intro j; by_contra hne; exact hall ⟨j, hne⟩
    obtain ⟨j0, hj0⟩ := hex
    have hzero : (∑ R_pad : Fin b.1 → Fin 4 → Fin P.q,
        if qRoleSplice P b n_len A_set eA (Rq r) R_pad = R_id0 then uRaw R_pad else 0) = 0 := by
      refine Finset.sum_eq_zero (fun R_pad _ => ?_)
      have hne_s : qRoleSplice P b n_len A_set eA (Rq r) R_pad ≠ R_id0 := fun h => hj0 (by
        have := congrFun h (eA j0).1
        dsimp [qRoleSplice] at this
        simp only [(eA j0).2, Equiv.symm_apply_apply] at this
        exact this)
      simp [hne_s]
    rw [hzero, mul_zero]

private lemma qRole_forced_hmarg_J (P : CompilerParams) (b : ℕ+)
    (hq : 0 < P.q) (hqR : (0 : ℝ) < (P.q : ℝ))
    [Fintype (QRoleSeedRaw P b)]
    [DecidableEq (QRoleSeedRaw P b × Word P.M0 b.1)]
    (pFib pIdealFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (pSeedRaw : QRoleSeedRaw P b → ℝ) (hpSeedRaw : IsProbDist pSeedRaw)
    (uRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (huRaw_eq : ∀ R, uRaw R = 1 / ((P.q ^ (b.1 * 4) : ℕ) : ℝ)) (huRaw_prob : IsProbDist uRaw)
    (γ_1role : Word P.M0 b.1 × (QRoleSeedRaw P b × Word P.M0 b.1) → ℝ)
    (hγ1_right : ∀ f y_id, margRight γ_1role (f, y_id) =
      uRaw (rawFiberEquiv P b.1 y_id).1 * pSeedRaw f *
        pIdealFib (f (rawFiberEquiv P b.1 y_id).1) (rawFiberEquiv P b.1 y_id).2)
    (fibPosMarg : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 →
      ((Fin P.lSig → Fin P.q) × Fin P.T_tag) → ℝ)
    (hfibPos_prob : ∀ R_tr i, IsProbDist (fibPosMarg R_tr i))
    (hfibPos_eq : ∀ R_tr i st, fibPosMarg R_tr i st =
      (∏ ℓ : Fin P.lSig, if S_mask R_tr i then
          gibbsSigCenterProb P ℓ (stepDetCenter P b.1 (S_mask R_tr) (pFib R_tr)
            (prodStepEquiv P b.1 (i, ℓ.castSucc))) (st.1 ℓ)
        else 1 / (P.q : ℝ)) * (1 / (P.T_tag : ℝ)))
    (hpIdeal_pos_eq : ∀ (R_tr : Fin b.1 → Fin 4 → Fin P.q) (y_id : Word P.M0 b.1),
      pIdealFib R_tr (rawFiberEquiv P b.1 y_id).2 = ∏ i : Fin b.1,
        fibPosMarg R_tr i (fun ℓ => mainSig P (y_id i).1 ℓ, mainTag P (y_id i).1))
    (A_set : Finset (Fin b.1)) (n_len : ℕ) (eA : Fin n_len ≃ A_set)
    (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ)
    (hJ : IsValidProbeRawJoint P n_len J) :
    ∀ (r : Fin P.q) (y : QRoleSeedRaw P b × Word P.M0 b.1),
      (∑ α : QRoleKappaJ P b n_len,
        if qRoleProjJ P b pFib S_mask A_set n_len eA J α r = y then
          qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J α else 0) =
      margRight γ_1role y := by
  classical
  intro r y
  let eRF := rawFiberEquiv P b.1
  let R_id0 := (eRF y.2).1
  let y_id0 : Fin b.1 → Fin P.M0 := y.2
  let f0 := y.1
  rw [hγ1_right y.1 y.2]
  have hsplit_all : (∑ α : QRoleKappaJ P b n_len,
      if qRoleProjJ P b pFib S_mask A_set n_len eA J α r = y then
        qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J α else 0) =
      (∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q,
        ∑ sq : Fin P.q → (QRoleSeedRaw P b × (Fin b.1 → Fin 4 → Fin P.q)),
          if qRoleSplice P b n_len A_set eA (Rq r) (sq r).2 = R_id0 ∧ (sq r).1 = f0 then
            J Rq * (∏ r', pSeedRaw (sq r').1 * uRaw (sq r').2) *
              pIdealFib (f0 R_id0) (eRF y_id0).2
          else 0) := by
    have hpi_sum_pv : ∀ (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q)
        (sq : Fin P.q → (QRoleSeedRaw P b × (Fin b.1 → Fin 4 → Fin P.q))),
        qRoleSplice P b n_len A_set eA (Rq r) (sq r).2 = R_id0 → (sq r).1 = f0 →
        (∑ pv : Fin b.1 → QRolePosChoice P,
          (if (fun i => (qRoleProjJ P b pFib S_mask A_set n_len eA J ⟨Rq, sq, pv⟩ r).2 i) =
              y_id0 then
            ∏ i : Fin b.1, qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J Rq sq i (pv i)
          else 0)) = pIdealFib (f0 R_id0) (eRF y_id0).2 := by
      intro Rq sq hRid hRf0
      let single_y : Fin b.1 → QRolePosChoice P → Fin P.M0 := fun i pc =>
        if hcond : (i ∈ A_set ∧ ∀ r', S_mask ((sq r').1
            (qRoleSplice P b n_len A_set eA (Rq r') (sq r').2)) i = true) ∧ J Rq ≠ 0 then
          probeNoiseTuple P (fun r' => Rq r' (eA.symm ⟨i, hcond.1.1⟩))
            (fun ℓ r' =>
              let R_tr := (sq r').1 (qRoleSplice P b n_len A_set eA (Rq r') (sq r').2)
              stepDetCenter P b.1 (S_mask R_tr) (pFib R_tr)
                (prodStepEquiv P b.1 ((eA (eA.symm ⟨i, hcond.1.1⟩)).1, ℓ.castSucc))) pc.1 r
        else mainIdxEncode P (R_id0 i) (pc.2 r).1 (pc.2 r).2
      have hsingle_eq : ∀ pv : Fin b.1 → QRolePosChoice P,
          (fun i => (qRoleProjJ P b pFib S_mask A_set n_len eA J ⟨Rq, sq, pv⟩ r).2 i) =
          (fun i => single_y i (pv i)) := fun pv => by
        funext i; dsimp [qRoleProjJ, single_y]; rw [hRid]
      have hite_single : ∀ pv : Fin b.1 → QRolePosChoice P,
          (if (fun i => (qRoleProjJ P b pFib S_mask A_set n_len eA J ⟨Rq, sq, pv⟩ r).2 i) =
              y_id0 then
            ∏ i : Fin b.1, qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J Rq sq i (pv i)
          else 0) =
          (if (fun i => single_y i (pv i)) = y_id0 then
            ∏ i : Fin b.1, qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J Rq sq i (pv i)
          else 0) := fun pv => by rw [hsingle_eq pv]
      rw [Finset.sum_congr rfl (fun pv _ => hite_single pv)]
      rw [qRole_pi_ite_eq_prod single_y
        (qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J Rq sq)
        y_id0, hpIdeal_pos_eq (f0 R_id0) y_id0]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      exact qRole_forced_pos_coord_eq P b hq pFib S_mask fibPosMarg hfibPos_prob hfibPos_eq
        A_set n_len eA J Rq sq r f0 y_id0 i hRid hRf0
    have hiff : ∀ (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q)
        (sq : Fin P.q → (QRoleSeedRaw P b × (Fin b.1 → Fin 4 → Fin P.q)))
        (pv : Fin b.1 → QRolePosChoice P),
        qRoleProjJ P b pFib S_mask A_set n_len eA J ⟨Rq, sq, pv⟩ r = y ↔
        qRoleSplice P b n_len A_set eA (Rq r) (sq r).2 = R_id0 ∧ (sq r).1 = f0 ∧
          (fun i => (qRoleProjJ P b pFib S_mask A_set n_len eA J ⟨Rq, sq, pv⟩ r).2 i) =
            y_id0 := by
      intro Rq sq pv; constructor <;> intro h
      · have hR : qRoleSplice P b n_len A_set eA (Rq r) (sq r).2 = R_id0 := by
          funext i s
          have hm1 : (qRoleProjJ P b pFib S_mask A_set n_len eA J ⟨Rq, sq, pv⟩ r).2 i =
              y_id0 i := congrFun (congrArg Prod.snd h) i
          have hm2 : mainRaw P
              ((qRoleProjJ P b pFib S_mask A_set n_len eA J ⟨Rq, sq, pv⟩ r).2 i).1 s =
              qRoleSplice P b n_len A_set eA (Rq r) (sq r).2 i s := by
            dsimp [qRoleProjJ]; split_ifs with hcond
            · dsimp [probeNoiseTuple]; rw [mainRaw_mainIdxEncode]
              dsimp [qRoleSplice]; simp only [hcond.1.1, ↓reduceDIte]
            · exact mainRaw_mainIdxEncode P _ _ _ s
          have hm3 : mainRaw P (y_id0 i).1 s = R_id0 i s := by
            have hy0 := (eRF.symm_apply_apply y_id0).symm
            have h3 := rawFiberEquiv_symm_mainRaw P b.1 R_id0 (eRF y_id0).2 i
            rw [← hy0] at h3; exact congrFun h3.symm s
          rw [← hm2, hm1, hm3]
        have hf : (sq r).1 = f0 := congrArg Prod.fst h
        exact ⟨hR, hf, funext (fun i => congrFun (congrArg Prod.snd h) i)⟩
      · refine Prod.ext h.2.1 h.2.2
    rw [show (∑ α : QRoleKappaJ P b n_len,
          if qRoleProjJ P b pFib S_mask A_set n_len eA J α r = y then
            qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J α else 0) =
        ∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q,
          ∑ sqpv : (Fin P.q → (QRoleSeedRaw P b × (Fin b.1 → Fin 4 → Fin P.q))) ×
              (Fin b.1 → QRolePosChoice P),
            if qRoleProjJ P b pFib S_mask A_set n_len eA J ⟨Rq, sqpv⟩ r = y then
              qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J ⟨Rq, sqpv⟩
            else 0 from (Finset.sum_congr
              (congrArg (@Finset.univ (QRoleKappaJ P b n_len)) (Subsingleton.elim _ _))
              (fun _ _ => rfl)).trans (Fintype.sum_prod_type _)]
    simp_rw [Fintype.sum_prod_type]
    have hite_rw : ∀ Rq sq pv,
        (if qRoleProjJ P b pFib S_mask A_set n_len eA J ⟨Rq, sq, pv⟩ r = y then
          qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J ⟨Rq, sq, pv⟩ else 0) =
        if qRoleSplice P b n_len A_set eA (Rq r) (sq r).2 = R_id0 ∧ (sq r).1 = f0 ∧
            (fun i => (qRoleProjJ P b pFib S_mask A_set n_len eA J ⟨Rq, sq, pv⟩ r).2 i) =
              y_id0 then
          qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J ⟨Rq, sq, pv⟩
        else 0 := fun Rq sq pv => by
      by_cases h : qRoleProjJ P b pFib S_mask A_set n_len eA J ⟨Rq, sq, pv⟩ r = y
      · have h' := (hiff Rq sq pv).mp h
        rw [qRole_ite_true_eq _ _ h, qRole_ite_true_eq _ _ h']
      · have h' : ¬ (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2 = R_id0 ∧ (sq r).1 = f0 ∧
            (fun i => (qRoleProjJ P b pFib S_mask A_set n_len eA J ⟨Rq, sq, pv⟩ r).2 i) =
              y_id0) := fun h2 => h ((hiff Rq sq pv).mpr h2)
        rw [qRole_ite_false_eq _ _ h, qRole_ite_false_eq _ _ h']
    refine Finset.sum_congr rfl (fun Rq _ => Finset.sum_congr rfl (fun sq _ => ?_))
    rw [Finset.sum_congr rfl (fun pv _ => hite_rw Rq sq pv)]
    by_cases hrf : qRoleSplice P b n_len A_set eA (Rq r) (sq r).2 = R_id0 ∧ (sq r).1 = f0
    · rw [qRole_ite_true_eq _ _ hrf]
      have hrew_pv : (∑ pv : Fin b.1 → QRolePosChoice P,
          if qRoleSplice P b n_len A_set eA (Rq r) (sq r).2 = R_id0 ∧ (sq r).1 = f0 ∧
              (fun i => (qRoleProjJ P b pFib S_mask A_set n_len eA J ⟨Rq, sq, pv⟩ r).2 i) =
                y_id0 then
            qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J ⟨Rq, sq, pv⟩ else 0) =
          J Rq * (∏ r', pSeedRaw (sq r').1 * uRaw (sq r').2) *
            ∑ pv : Fin b.1 → QRolePosChoice P,
              if (fun i => (qRoleProjJ P b pFib S_mask A_set n_len eA J ⟨Rq, sq, pv⟩ r).2 i) =
                  y_id0 then
                ∏ i : Fin b.1, qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J Rq sq i
                  (pv i) else 0 := by
        dsimp [qRolePJ]; simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun pv _ => by
          by_cases hc :
              (fun i => (qRoleProjJ P b pFib S_mask A_set n_len eA J ⟨Rq, sq, pv⟩ r).2 i) = y_id0
          · rw [qRole_ite_true_eq _ _ ⟨hrf.1, hrf.2, hc⟩, qRole_ite_true_eq _ _ hc]
          · have hne : ¬ (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2 = R_id0 ∧
                (sq r).1 = f0 ∧
                (fun i => (qRoleProjJ P b pFib S_mask A_set n_len eA J ⟨Rq, sq, pv⟩ r).2 i) =
                  y_id0) := fun h => hc h.2.2
            rw [qRole_ite_false_eq _ _ hne, qRole_ite_false_eq _ _ hc, mul_zero])
      rw [hrew_pv, hpi_sum_pv Rq sq hrf.1 hrf.2]
    · rw [qRole_ite_false_eq _ _ hrf]
      exact Finset.sum_eq_zero (fun pv _ => by
        have hne : ¬ (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2 = R_id0 ∧ (sq r).1 = f0 ∧
            (fun i => (qRoleProjJ P b pFib S_mask A_set n_len eA J ⟨Rq, sq, pv⟩ r).2 i) =
              y_id0) := fun h => hrf ⟨h.1, h.2.1⟩
        rw [qRole_ite_false_eq _ _ hne])
  rw [hsplit_all]
  have hfactor : ∀ (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q)
      (sq : Fin P.q → (QRoleSeedRaw P b × (Fin b.1 → Fin 4 → Fin P.q))),
      (if qRoleSplice P b n_len A_set eA (Rq r) (sq r).2 = R_id0 ∧ (sq r).1 = f0 then
        J Rq * (∏ r', pSeedRaw (sq r').1 * uRaw (sq r').2) * pIdealFib (f0 R_id0) (eRF y_id0).2
      else 0) =
      J Rq * ((∏ r', pSeedRaw (sq r').1 * uRaw (sq r').2) *
        (if qRoleSplice P b n_len A_set eA (Rq r) (sq r).2 = R_id0 ∧ (sq r).1 = f0
          then 1 else 0)) * pIdealFib (f0 R_id0) (eRF y_id0).2 := fun Rq sq => by
    split_ifs <;> ring
  simp_rw [hfactor, ← Finset.sum_mul]
  congr 1
  have hsum_sq := fun Rq => qRole_forced_hmarg_J_sum_sq P b hqR pSeedRaw hpSeedRaw uRaw huRaw_eq
    huRaw_prob A_set n_len eA J r R_id0 f0 Rq
  simp_rw [hsum_sq]
  have hsplit_Rq : (∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q,
      J Rq * (if ∀ j : Fin n_len, Rq r j = R_id0 (eA j).1 then
        pSeedRaw f0 * (1 / ((P.q ^ (4 * (b.1 - n_len)) : ℕ) : ℝ)) else 0)) =
      (∑ Rq, if Rq r = (fun j => R_id0 (eA j).1) then J Rq else 0) *
        (pSeedRaw f0 * (1 / ((P.q ^ (4 * (b.1 - n_len)) : ℕ) : ℝ))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun Rq _ => by
      by_cases h : Rq r = (fun j => R_id0 (eA j).1)
      · rw [qRole_ite_true_eq _ _ (fun j => congrFun h j), qRole_ite_true_eq _ _ h]
      · rw [qRole_ite_false_eq _ _ (fun h2 => h (funext h2)),
          qRole_ite_false_eq _ _ h, mul_zero, zero_mul])
  rw [hsplit_Rq, hJ.2.1 r (fun j => R_id0 (eA j).1)]
  have hu_fac : (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) *
      (pSeedRaw f0 * (1 / ((P.q ^ (4 * (b.1 - n_len)) : ℕ) : ℝ))) =
      uRaw R_id0 * pSeedRaw f0 := by
    rw [huRaw_eq R_id0]
    have hA_le : n_len ≤ b.1 := (Fintype.card_fin n_len).symm.trans_le
      ((Fintype.card_le_of_injective (fun j : Fin n_len => (eA j).1)
        (Subtype.val_injective.comp eA.injective)).trans_eq (Fintype.card_fin b.1))
    have hpow_eq : P.q ^ (n_len * 4) * P.q ^ (4 * (b.1 - n_len)) = P.q ^ (b.1 * 4) := by
      rw [← pow_add]; congr 1; omega
    rw [mul_left_comm, one_div_mul_one_div, ← Nat.cast_mul, hpow_eq, mul_comm]
  rw [hu_fac]

private lemma qRole_forced_hprobe_J_ge (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hq : 0 < P.q) (hqR : (0 : ℝ) < (P.q : ℝ))
    (b : ℕ+) (hRa_nn : 0 ≤ permTestRa P)
    [Fintype (QRoleSeedRaw P b)]
    (pFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (pSeedRaw : QRoleSeedRaw P b → ℝ) (hpSeedRaw : IsProbDist pSeedRaw)
    (uRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ) (huRaw_prob : IsProbDist uRaw)
    (γ_1role : Word P.M0 b.1 × (QRoleSeedRaw P b × Word P.M0 b.1) → ℝ)
    (hγ1_prob : IsProbDist γ_1role)
    (A_set : Finset (Fin b.1)) (n_len : ℕ) (eA : Fin n_len ≃ A_set)
    (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ)
    (hJ : IsValidProbeRawJoint P n_len J) :
    ∀ α : QRoleKappaJ P b n_len, J α.1 ≠ 0 → ∀ i : Fin b.1,
      let R_tr : Fin P.q → Fin b.1 → Fin 4 → Fin P.q :=
        fun r => (α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)
      let Sbar_i := (1 / (P.q : ℝ)) * ∑ r : Fin P.q, (if S_mask (R_tr r) i then (1 : ℝ) else 0)
      let proj := qRoleProjJ P b pFib S_mask A_set n_len eA J α
      (if i ∈ A_set then
        (if ∀ r, S_mask (R_tr r) i = true then
          (if J α.1 ≠ 0 then
            (probeHeightQ T P (fun r => (proj r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
          else 0)
        else 0) -
        2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
          condRightDist γ_1role (proj r) x * (if x i ≠ (proj r).2 i then (1 : ℝ) else 0)
      else -(2 * (P.B : ℝ)) * (if Sbar_i = 1 then (1 : ℝ) else 0)) ≤
      Sbar_i * (mainG T P (fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          ∑ x : Word P.M0 b.1, condRightDist γ_1role (proj r) x *
            (if x i = m then (1 : ℝ) else 0)) - permTestCmain P + permTestRa P) +
        permTestH0 P * min Sbar_i (1 - Sbar_i) := by
  classical
  intro α hJnz i R_tr Sbar_i proj
  let M := qRoleForcedModel T P b hq pFib S_mask pSeedRaw hpSeedRaw uRaw huRaw_prob A_set n_len eA
  have hcond_p := condRightDist_props hγ1_prob
  let p_α_i : Fin P.M0 → ℝ := fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
    ∑ x : Word P.M0 b.1, condRightDist γ_1role (proj r) x * (if x i = m then (1 : ℝ) else 0)
  have hp_α_i := qRole_pos_cond_marg_isProbDist P b hqR
    (fun r => condRightDist γ_1role (proj r)) (fun r => hcond_p.1 _) i
  have hg_bnd := mainG_bounds T P hm hn hr hp_α_i
  have hCm := permTestCmain_bounds P
  have hg_sub_le : -(2 * (P.B : ℝ)) ≤ mainG T P p_α_i - permTestCmain P + permTestRa P := by
    linarith only [hg_bnd.1, hCm.2.1, hRa_nn]
  have hH0_gt : 2 * (P.B : ℝ) + 1 ≤ permTestH0 P / (P.q : ℝ) := permTestH0_div_q_lower P
  have hS_bnd : 0 ≤ Sbar_i ∧ Sbar_i ≤ 1 := by
    have hnn : 0 ≤ ∑ r : Fin P.q, (if S_mask (R_tr r) i then (1 : ℝ) else 0) :=
      Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    have hle : ∑ r : Fin P.q, (if S_mask (R_tr r) i then (1 : ℝ) else 0) ≤ (P.q : ℝ) := by
      calc
        _ ≤ ∑ _r : Fin P.q, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
        _ = (P.q : ℝ) := by simp
    dsimp [Sbar_i]
    exact ⟨mul_nonneg (by positivity) hnn,
      le_trans (mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_one hqR.le))
        (by rw [one_div_mul_cancel hqR.ne'])⟩
  have hH0_nn : 0 ≤ permTestH0 P := by unfold permTestH0; positivity
  have hmin_nn : 0 ≤ permTestH0 P * min Sbar_i (1 - Sbar_i) :=
    mul_nonneg hH0_nn (le_min hS_bnd.1 (by linarith only [hS_bnd.2]))
  have herr_nn : 0 ≤ 2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
      condRightDist γ_1role (proj r) x * (if x i ≠ (proj r).2 i then (1 : ℝ) else 0) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun x _ =>
      mul_nonneg ((hcond_p.1 _).1 x) (by split_ifs <;> norm_num))))
  by_cases hi : i ∈ A_set
  · simp only [hi, ↓reduceIte]
    by_cases hall_act : ∀ r, S_mask (R_tr r) i = true
    · have hS1 : Sbar_i = 1 := by
        dsimp [Sbar_i]; simp only [hall_act, ↓reduceIte, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, mul_one]; exact one_div_mul_cancel hqR.ne'
      rw [hS1, sub_self, min_eq_right zero_le_one, mul_zero, add_zero, one_mul]
      have h_ite : (if ∀ r, S_mask (R_tr r) i = true then
          (if J α.1 ≠ 0 then
            (probeHeightQ T P (fun r => (proj r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
          else 0) else 0) =
          (if J α.1 ≠ 0 then
            (probeHeightQ T P (fun r => (proj r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
          else 0) := by
        simp only [eq_true hall_act, ↓reduceIte]
      rw [h_ite, qRole_ite_true_eq _ _ hJnz]
      let j : Fin n_len := eA.symm ⟨i, hi⟩
      let xs : Fin P.q → Fin P.M0 := fun r => (proj r).2 i
      have hxs_eq : xs = probeNoiseTuple P (fun r' => α.1 r' j)
          (fun ℓ r' => M.C (α.1 r') (α.2.1 r') j ℓ) (α.2.2 i).1 := by
        funext r; dsimp [xs, proj, qRoleProjJ]
        split_ifs with hcond
        · rfl
        · exact absurd ⟨⟨hi, hall_act⟩, hJnz⟩ hcond
      have hpr := probeHeightQ_disjoint_err_lower T P hm hn hr (fun r' => α.1 r' j)
        (fun ℓ r' => M.C (α.1 r') (α.2.1 r') j ℓ)
        (fun s => hJ.2.2 α.1 hJnz j s)
      have hval := hpr.1 (α.2.2 i).1
      rw [← hxs_eq] at hval
      have hmain_ge := qRole_probe_main_ge T P hm hn hr hq hqR b i xs hval
        (fun r => condRightDist γ_1role (proj r)) (fun r => hcond_p.1 _)
        (fun r => (proj r).2) (fun _ => rfl)
      have hCm_eq : permTestCmain P - permTestRa P = (P.B : ℝ) + permTestDs P := by
        unfold permTestRa permTestCmain; ring
      linarith only [hmain_ge, hCm_eq]
    · simp only [hall_act, ↓reduceIte]
      by_cases hnone : ∀ r, S_mask (R_tr r) i = false
      · have hS0 : Sbar_i = 0 := by
          dsimp [Sbar_i]
          have h0 : ∑ r : Fin P.q, (if S_mask (R_tr r) i then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero (fun r _ => by simp [hnone r])
          rw [h0, mul_zero]
        rw [hS0, zero_sub, zero_mul, zero_add]
        exact le_trans (neg_nonpos.mpr herr_nn)
          (mul_nonneg hH0_nn (le_min le_rfl (by norm_num)))
      · have hex_t : ∃ r, S_mask (R_tr r) i = true := by
          by_contra hall; apply hnone; intro r; by_cases ht : S_mask (R_tr r) i = true
          · exact (hall ⟨r, ht⟩).elim
          · exact Bool.eq_false_iff.mpr ht
        have hex_f : ∃ r, S_mask (R_tr r) i = false := by
          by_contra hall; apply hall_act; intro r; by_contra hf
          exact hall ⟨r, Bool.eq_false_iff.mpr hf⟩
        obtain ⟨rt', hrt'⟩ := hex_t; obtain ⟨rf', hrf'⟩ := hex_f
        have hmix_1 : 1 / (P.q : ℝ) ≤ Sbar_i ∧ Sbar_i ≤ 1 - 1 / (P.q : ℝ) := by
          have hge1 : (1 : ℝ) ≤ ∑ r : Fin P.q, if S_mask (R_tr r) i then (1 : ℝ) else 0 :=
            le_trans (le_of_eq (by simp [hrt']))
              (Finset.single_le_sum
                (f := fun r : Fin P.q => if S_mask (R_tr r) i then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ rt'))
          have hle_qm1 : (∑ r : Fin P.q, if S_mask (R_tr r) i then (1 : ℝ) else 0) ≤
              (P.q : ℝ) - 1 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rf')]
            have hf0 : (if S_mask (R_tr rf') i then (1 : ℝ) else 0) = 0 := by simp [hrf']
            have hrest : ∑ r ∈ Finset.univ.erase rf',
                (if S_mask (R_tr r) i then (1 : ℝ) else 0) ≤ (P.q : ℝ) - 1 := by
              calc
                _ ≤ ∑ _r ∈ Finset.univ.erase rf', (1 : ℝ) :=
                  Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
                _ = ((P.q - 1 : ℕ) : ℝ) := by
                  simp [Finset.card_erase_of_mem (Finset.mem_univ rf')]
                _ = (P.q : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ P.q)]; push_cast; ring
            linarith only [hf0, hrest]
          dsimp [Sbar_i]; constructor
          · exact le_trans (by rw [mul_one])
              (mul_le_mul_of_nonneg_left hge1 (div_nonneg zero_le_one hqR.le))
          · have hqinv : (1 / (P.q : ℝ)) * ((P.q : ℝ) - 1) = 1 - 1 / (P.q : ℝ) := by
              field [hqR.ne']
            linarith only [hqinv,
              mul_le_mul_of_nonneg_left hle_qm1 (by positivity : 0 ≤ 1 / (P.q : ℝ))]
        have hmin_ge : 1 / (P.q : ℝ) ≤ min Sbar_i (1 - Sbar_i) :=
          le_min hmix_1.1 (by linarith only [hmix_1.2])
        have hprod_ge : 2 * (P.B : ℝ) + 1 ≤ permTestH0 P * min Sbar_i (1 - Sbar_i) :=
          le_trans hH0_gt ((by ring : permTestH0 P * (1 / (P.q : ℝ)) = permTestH0 P / (P.q : ℝ)) ▸
            mul_le_mul_of_nonneg_left hmin_ge hH0_nn)
        have hterm1 : -(2 * (P.B : ℝ)) ≤ Sbar_i * (mainG T P p_α_i - permTestCmain P +
            permTestRa P) := by
          have hle2B : -(2 * (P.B : ℝ)) ≤ Sbar_i * (-(2 * (P.B : ℝ))) := by
            have h := mul_le_mul_of_nonneg_right hS_bnd.2 (by positivity : 0 ≤ 2 * (P.B : ℝ))
            linarith only [h]
          exact le_trans hle2B (mul_le_mul_of_nonneg_left hg_sub_le hS_bnd.1)
        linarith only [hterm1, hprod_ge, herr_nn]
  · simp only [hi, ↓reduceIte]
    by_cases hS1 : Sbar_i = 1
    · simp only [hS1, ↓reduceIte, mul_one, one_mul, sub_self]
      rw [min_eq_right zero_le_one, mul_zero, add_zero]
      exact hg_sub_le
    · simp only [hS1, ↓reduceIte, mul_zero]
      have hterm1 : -(2 * (P.B : ℝ)) * Sbar_i ≤
          Sbar_i * (mainG T P p_α_i - permTestCmain P + permTestRa P) :=
        le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left hg_sub_le hS_bnd.1)
      by_cases hS0 : Sbar_i = 0
      · simp [hS0]
      · have hge1 : 1 / (P.q : ℝ) ≤ Sbar_i := by
          by_contra hlt
          have h0 : ∀ r : Fin P.q, S_mask (R_tr r) i = false := fun r => by
            by_contra ht
            have h1 : S_mask (R_tr r) i = true := Bool.eq_true_of_ne_false ht
            have hs1 : (1 : ℝ) ≤ ∑ r', if S_mask (R_tr r') i then (1 : ℝ) else 0 :=
              le_trans (le_of_eq (by simp [h1]))
                (Finset.single_le_sum
                  (f := fun r' : Fin P.q => if S_mask (R_tr r') i then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ r))
            have hle' : 1 / (P.q : ℝ) ≤ Sbar_i := by
              dsimp [Sbar_i]
              exact le_trans (by rw [mul_one])
                (mul_le_mul_of_nonneg_left hs1 (div_nonneg zero_le_one hqR.le))
            exact hlt hle'
          have : Sbar_i = 0 := by
            dsimp [Sbar_i]
            rw [Finset.sum_eq_zero (fun r _ => by simp [h0 r]), mul_zero]
          exact hS0 this
        have hle1 : Sbar_i ≤ 1 - 1 / (P.q : ℝ) := by
          by_contra hgt
          have h1 : ∀ r : Fin P.q, S_mask (R_tr r) i = true := fun r => by
            by_contra hf
            have h0 : S_mask (R_tr r) i = false := Bool.eq_false_iff.mpr hf
            have hle_qm1 : (∑ r', if S_mask (R_tr r') i then (1 : ℝ) else 0) ≤ (P.q : ℝ) - 1 := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
              have hf0 : (if S_mask (R_tr r) i then (1 : ℝ) else 0) = 0 := by simp [h0]
              have hrest : ∑ r' ∈ Finset.univ.erase r,
                  (if S_mask (R_tr r') i then (1 : ℝ) else 0) ≤ (P.q : ℝ) - 1 := by
                calc
                  _ ≤ ∑ _r' ∈ Finset.univ.erase r, (1 : ℝ) :=
                    Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
                  _ = ((P.q - 1 : ℕ) : ℝ) := by
                    simp [Finset.card_erase_of_mem (Finset.mem_univ r)]
                  _ = (P.q : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ P.q)]; push_cast; ring
              linarith only [hf0, hrest]
            have hqinv : (1 / (P.q : ℝ)) * ((P.q : ℝ) - 1) = 1 - 1 / (P.q : ℝ) := by
              field [hqR.ne']
            have hle' : Sbar_i ≤ 1 - 1 / (P.q : ℝ) := by
              dsimp [Sbar_i]
              linarith only [hqinv,
                mul_le_mul_of_nonneg_left hle_qm1 (by positivity : 0 ≤ 1 / (P.q : ℝ))]
            exact hgt hle'
          have : Sbar_i = 1 := by
            dsimp [Sbar_i]; simp only [h1, ↓reduceIte, Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul, mul_one]; exact one_div_mul_cancel hqR.ne'
          exact hS1 this
        have hmin_ge : 1 / (P.q : ℝ) ≤ min Sbar_i (1 - Sbar_i) :=
          le_min hge1 (by linarith only [hle1])
        have hprod_ge : 2 * (P.B : ℝ) + 1 ≤ permTestH0 P * min Sbar_i (1 - Sbar_i) :=
          le_trans hH0_gt ((by ring : permTestH0 P * (1 / (P.q : ℝ)) = permTestH0 P / (P.q : ℝ)) ▸
            mul_le_mul_of_nonneg_left hmin_ge hH0_nn)
        have hneg : -(2 * (P.B : ℝ)) ≤ -(2 * (P.B : ℝ)) * Sbar_i := by
          have h := mul_le_mul_of_nonneg_right hS_bnd.2 (by positivity : 0 ≤ 2 * (P.B : ℝ))
          linarith only [h]
        linarith only [hterm1, hneg, hprod_ge]

private lemma qRole_forced_mask_J_r (P : CompilerParams) (b : ℕ+) (hq : 0 < P.q)
    [Fintype (QRoleSeedRaw P b)]
    [DecidableEq (QRoleSeedRaw P b × Word P.M0 b.1)]
    {u : ℝ} (pRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (pFib pIdealFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (γRaw : (Fin b.1 → Fin 4 → Fin P.q) × (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (hraw_cpl : IsProbDist γRaw ∧ margLeft γRaw = pRaw ∧
      (∀ R' : Fin b.1 → Fin 4 → Fin P.q, margRight γRaw R' = 1 / ((P.q ^ (b.1 * 4) : ℕ) : ℝ)) ∧
      ∑ RR' : (Fin b.1 → Fin 4 → Fin P.q) × (Fin b.1 → Fin 4 → Fin P.q),
        γRaw RR' * ∑ i : Fin b.1, (if RR'.1 i ≠ RR'.2 i then (1 : ℝ) else 0) ≤
        Real.sqrt (2 * (b.1 : ℝ) * ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw)))
    (γFib : (Fin b.1 → Fin 4 → Fin P.q) →
      ((∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
       (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ))
    (hfib_cpl : (∀ R, IsProbDist (pIdealFib R) ∧ IsProbDist (γFib R) ∧
      margLeft (γFib R) = pFib R ∧ margRight (γFib R) = pIdealFib R) ∧
      (∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
        ∑ yy' : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
          (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k),
          γFib R yy' * ∑ k : Fin (b.1 * (P.lSig + 1)),
            (if yy'.1 k ≠ yy'.2 k then (1 : ℝ) else 0)) ≤ (b.1 : ℝ) * ((P.lSig : ℝ) + 6) * u ∧
      ((b.1 : ℝ) * 4 * (P.kPow : ℝ) +
        ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * shannonEntropy (pFib R)) ≤
        (b.1 : ℝ) * log2 (P.M0 : ℝ) -
          permTestRa P * ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
              ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) +
          (b.1 : ℝ) * (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) * u)
    (pSeedRaw : QRoleSeedRaw P b → ℝ)
    (hpSeed_eq : ∀ f, pSeedRaw f = ∏ R', condRightDist γRaw R' (f R'))
    (hcondRaw : (∀ b0, IsProbDist (condRightDist γRaw b0)) ∧
      (∀ a, ∑ b0 : Fin b.1 → Fin 4 → Fin P.q,
        margRight γRaw b0 * condRightDist γRaw b0 a = margLeft γRaw a))
    (uRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (huRaw_eq : ∀ R, uRaw R = 1 / ((P.q ^ (b.1 * 4) : ℕ) : ℝ))
    (γ_1role : Word P.M0 b.1 × (QRoleSeedRaw P b × Word P.M0 b.1) → ℝ)
    (hγ1_eq : ∀ x_tr f y_id, γ_1role (x_tr, (f, y_id)) =
      if (rawFiberEquiv P b.1 x_tr).1 = f (rawFiberEquiv P b.1 y_id).1 then
        uRaw (rawFiberEquiv P b.1 y_id).1 * pSeedRaw f *
          γFib (f (rawFiberEquiv P b.1 y_id).1)
            ((rawFiberEquiv P b.1 x_tr).2, (rawFiberEquiv P b.1 y_id).2)
      else 0)
    (fibPosMarg : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 →
      ((Fin P.lSig → Fin P.q) × Fin P.T_tag) → ℝ)
    (p_mask : Fin b.1 → ℝ) (hp_mask_eq : ∀ i, p_mask i =
      ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * (if S_mask R i then (1 : ℝ) else 0))
    (A_set : Finset (Fin b.1)) (n_len : ℕ) (eA : Fin n_len ≃ A_set)
    (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ)
    (hmarg_J : ∀ (r : Fin P.q) (y : QRoleSeedRaw P b × Word P.M0 b.1),
      (∑ α : QRoleKappaJ P b n_len,
        if qRoleProjJ P b pFib S_mask A_set n_len eA J α r = y then
          qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J α else 0) =
      margRight γ_1role y) :
    ∀ (i : Fin b.1) (r : Fin P.q),
      (∑ α : QRoleKappaJ P b n_len,
        qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J α *
          (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
            then (1 : ℝ) else 0)) = p_mask i := by
  intro i r
  let eRF := rawFiberEquiv P b.1
  let Ω1 := QRoleSeedRaw P b × Word P.M0 b.1
  let pJ := qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J
  let projJ := qRoleProjJ P b pFib S_mask A_set n_len eA J
  have hm : (∑ α : QRoleKappaJ P b n_len, pJ α *
      (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
        then (1 : ℝ) else 0)) =
      ∑ y : Ω1, margRight γ_1role y * (if S_mask (y.1 (eRF y.2).1) i then (1 : ℝ) else 0) := by
    have hrew : ∀ α : QRoleKappaJ P b n_len,
        S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i =
        S_mask ((projJ α r).1 (eRF (projJ α r).2).1) i := fun α => by
      rw [qRole_forced_eRF_projJ_fst P b pFib S_mask A_set n_len eA J α r]; rfl
    have hpt : ∀ α : QRoleKappaJ P b n_len, pJ α *
        (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
          then (1 : ℝ) else 0) =
        ∑ y : Ω1, (if projJ α r = y then pJ α else 0) *
          (if S_mask (y.1 (eRF y.2).1) i then (1 : ℝ) else 0) := fun α => by
      rw [Finset.sum_eq_single (projJ α r)]
      · simp [hrew α]
      · intro y _ hy; simp [hy.symm]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    rw [Finset.sum_congr rfl (fun α _ => hpt α), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => by rw [← Finset.sum_mul, hmarg_J r y])
  rw [hm]
  have hswap : (∑ y : Ω1, margRight γ_1role y *
      (if S_mask (y.1 (eRF y.2).1) i then (1 : ℝ) else 0)) =
      ∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
        (if S_mask (xy.2.1 (eRF xy.2.2).1) i then (1 : ℝ) else 0) := by
    unfold margRight
    rw [Finset.sum_congr rfl (fun y _ => Finset.sum_mul _ _ _), Finset.sum_comm]
    exact (Fintype.sum_prod_type (fun xy : Word P.M0 b.1 × Ω1 =>
      γ_1role xy * (if S_mask (xy.2.1 (eRF xy.2.2).1) i then (1 : ℝ) else 0))).symm
  rw [hswap, Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm]
  have hu_eq_mr : uRaw = margRight γRaw := by
    ext R_id; rw [huRaw_eq R_id]; exact (hraw_cpl.2.2.1 R_id).symm
  rw [← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
  have hstep1 : ∀ R_id, (∑ y_fib_id, ∑ f : QRoleSeedRaw P b, ∑ R_tr, ∑ y_fib_tr,
      γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) *
        (if S_mask (f (eRF (eRF.symm (R_id, y_fib_id))).1) i then (1 : ℝ) else 0)) =
      ∑ R_tr, γRaw (R_tr, R_id) * (if S_mask R_tr i then (1 : ℝ) else 0) := by
    intro R_id
    have h1 : ∀ y_fib_id, (eRF (eRF.symm (R_id, y_fib_id))).1 = R_id := fun _ =>
      congrArg Prod.fst (eRF.apply_symm_apply _)
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hf_step : ∀ f : QRoleSeedRaw P b, (∑ y_fib_id, ∑ R_tr, ∑ y_fib_tr,
        γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) *
          (if S_mask (f R_id) i then (1 : ℝ) else 0)) =
        pSeedRaw f * uRaw R_id * (if S_mask (f R_id) i then (1 : ℝ) else 0) := by
      intro f; rw [Finset.sum_comm]
      have hR_s : ∑ R_tr, ∑ y_fib_id, ∑ y_fib_tr,
          γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) =
          uRaw R_id * pSeedRaw f := by
        rw [Finset.sum_eq_single (f R_id)]
        · have hpt : ∀ y_fib_id, ∑ y_fib_tr,
              γ_1role (eRF.symm (f R_id, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) =
              uRaw R_id * pSeedRaw f * pIdealFib (f R_id) y_fib_id := fun y_fib_id => by
            have h2 : ∀ y_fib_tr, γ_1role (eRF.symm (f R_id, y_fib_tr),
                (f, eRF.symm (R_id, y_fib_id))) =
                uRaw R_id * pSeedRaw f * γFib (f R_id) (y_fib_tr, y_fib_id) :=
              fun y_fib_tr => by
                rw [hγ1_eq, eRF.apply_symm_apply, eRF.apply_symm_apply]; dsimp only
                rw [qRole_ite_true_eq _ _ rfl]
            rw [Finset.sum_congr rfl (fun y_fib_tr _ => h2 y_fib_tr), ← Finset.mul_sum]
            congr 1; exact congrFun (hfib_cpl.1 (f R_id)).2.2.2 y_fib_id
          rw [Finset.sum_congr rfl (fun y_fib_id _ => hpt y_fib_id), ← Finset.mul_sum,
            (hfib_cpl.1 (f R_id)).1.2, mul_one]
        · intro R_tr _ hne; refine Finset.sum_eq_zero (fun _ _ =>
            Finset.sum_eq_zero (fun _ _ => by
              rw [hγ1_eq, eRF.apply_symm_apply, eRF.apply_symm_apply]; dsimp only
              rw [qRole_ite_false_eq _ _ hne]))
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      simp_rw [← Finset.sum_mul]; rw [hR_s]; ring
    rw [Finset.sum_congr rfl (fun f _ => hf_step f)]
    have hgrp : (∑ f : QRoleSeedRaw P b, pSeedRaw f * uRaw R_id *
        (if S_mask (f R_id) i then (1 : ℝ) else 0)) =
        ∑ R_tr, (∑ f : QRoleSeedRaw P b, if f R_id = R_tr then pSeedRaw f else 0) * uRaw R_id *
          (if S_mask R_tr i then (1 : ℝ) else 0) := by
      have hpt : ∀ f : QRoleSeedRaw P b,
          pSeedRaw f * uRaw R_id * (if S_mask (f R_id) i then (1 : ℝ) else 0) =
          ∑ R_tr, (if f R_id = R_tr then pSeedRaw f else 0) * uRaw R_id *
            (if S_mask R_tr i then (1 : ℝ) else 0) := fun f => by
        rw [Finset.sum_eq_single (f R_id)]
        · simp
        · intro R_tr _ hne; simp [hne.symm]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      rw [Finset.sum_congr rfl (fun f _ => hpt f), Finset.sum_comm]
      refine Finset.sum_congr rfl (fun R_tr _ => by simp_rw [← Finset.sum_mul])
    rw [hgrp]; refine Finset.sum_congr rfl (fun R_tr _ => ?_)
    have hm_R : (∑ f : QRoleSeedRaw P b, if f R_id = R_tr then pSeedRaw f else 0) =
        condRightDist γRaw R_id R_tr := by
      simp_rw [hpSeed_eq]
      exact (qRole_fintype_sum_inst_congr _ Pi.instFintype _).trans
        (prod_pi_eval_marginal (fun _ => Fin b.1 → Fin 4 → Fin P.q)
          (fun R' => condRightDist γRaw R') (fun R' => hcondRaw.1 R') R_id R_tr)
    rw [hm_R, mul_comm _ (uRaw _), hu_eq_mr]
    by_cases hu0 : margRight γRaw R_id = 0
    · have h0 : γRaw (R_tr, R_id) = 0 := by
        have hs : ∑ R', γRaw (R', R_id) = margRight γRaw R_id := rfl
        rw [hu0] at hs
        exact le_antisymm (le_trans (Finset.single_le_sum
          (f := fun R' : Fin b.1 → Fin 4 → Fin P.q => γRaw (R', R_id))
          (fun R' _ => hraw_cpl.1.1 (R', R_id)) (Finset.mem_univ R_tr)) hs.le) (hraw_cpl.1.1 _)
      rw [hu0, zero_mul, h0, zero_mul]
    · simp only [condRightDist, hu0, ↓reduceIte]; rw [mul_div_cancel₀ _ hu0]
  simp_rw [hstep1]; rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun R_tr _ => by
    rw [← Finset.sum_mul,
      show (∑ i, γRaw (R_tr, i)) = pRaw R_tr from congrFun hraw_cpl.2.1 R_tr])]
  exact (hp_mask_eq i).symm

private lemma qRole_forced_hSbar_J_sum (P : CompilerParams) (b : ℕ+)
    (hq : 0 < P.q) (hqR : (0 : ℝ) < (P.q : ℝ))
    [Fintype (QRoleSeedRaw P b)]
    (pRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (_pFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (pSeedRaw : QRoleSeedRaw P b → ℝ) (uRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (fibPosMarg : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 →
      ((Fin P.lSig → Fin P.q) × Fin P.T_tag) → ℝ)
    (p_mask : Fin b.1 → ℝ) (hp_mask_eq : ∀ i, p_mask i =
      ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * (if S_mask R i then (1 : ℝ) else 0))
    (A_set : Finset (Fin b.1)) (n_len : ℕ) (eA : Fin n_len ≃ A_set)
    (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ)
    (hmask_J_r : ∀ (i : Fin b.1) (r : Fin P.q),
      (∑ α : QRoleKappaJ P b n_len,
        qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J α *
          (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
            then (1 : ℝ) else 0)) = p_mask i) :
    (∑ α : QRoleKappaJ P b n_len,
      qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J α *
        ∑ i : Fin b.1, (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
            then (1 : ℝ) else 0)) =
    ∑ R : Fin b.1 → Fin 4 → Fin P.q,
      pRaw R * ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) := by
  let pJ := qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J
  have h1 : (∑ α : QRoleKappaJ P b n_len, pJ α * ∑ i : Fin b.1,
      (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
        (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
          then (1 : ℝ) else 0)) =
      ∑ i : Fin b.1, (1 / (P.q : ℝ)) * ∑ r : Fin P.q, ∑ α : QRoleKappaJ P b n_len,
        pJ α * (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
          then (1 : ℝ) else 0) := by
    have hα : ∀ α : QRoleKappaJ P b n_len,
        pJ α * ∑ i : Fin b.1, (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
            then (1 : ℝ) else 0) =
        ∑ i : Fin b.1, (1 / (P.q : ℝ)) * ∑ r : Fin P.q, pJ α *
          (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
            then (1 : ℝ) else 0) := fun α => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_left_comm (pJ α), Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun α _ => hα α), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum]; congr 1; exact Finset.sum_comm
  rw [h1]
  have hpt_i : ∀ i : Fin b.1, ((1 / (P.q : ℝ)) * ∑ r : Fin P.q, ∑ α : QRoleKappaJ P b n_len,
      pJ α * (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
        then (1 : ℝ) else 0)) = p_mask i := fun i => by
    rw [Finset.sum_congr rfl (fun r _ => hmask_J_r i r), Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hqR.ne', one_mul]
  rw [Finset.sum_congr rfl (fun i _ => hpt_i i)]
  rw [Finset.sum_congr rfl (fun i _ => hp_mask_eq i), Finset.sum_comm]
  exact Finset.sum_congr rfl (fun R _ => (Finset.mul_sum _ _ _).symm)

private lemma qRole_forced_herr_J_sum (P : CompilerParams) (b : ℕ+) (hq : 0 < P.q)
    [Fintype (QRoleSeedRaw P b)]
    [DecidableEq (QRoleSeedRaw P b × Word P.M0 b.1)]
    {u : ℝ} (pFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (pSeedRaw : QRoleSeedRaw P b → ℝ) (uRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (γ_1role : Word P.M0 b.1 × (QRoleSeedRaw P b × Word P.M0 b.1) → ℝ)
    (hγ1_prob : IsProbDist γ_1role)
    (hγ1_edits : ∑ xy : Word P.M0 b.1 × (QRoleSeedRaw P b × Word P.M0 b.1),
      γ_1role xy * ∑ i : Fin b.1, (if xy.1 i ≠ xy.2.2 i then (1 : ℝ) else 0) ≤
      (b.1 : ℝ) * ((P.lSig : ℝ) + 8) * u)
    (fibPosMarg : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 →
      ((Fin P.lSig → Fin P.q) × Fin P.T_tag) → ℝ)
    (A_set : Finset (Fin b.1)) (n_len : ℕ) (eA : Fin n_len ≃ A_set)
    (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ)
    (hpJ : IsProbDist (qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J))
    (hmarg_J : ∀ (r : Fin P.q) (y : QRoleSeedRaw P b × Word P.M0 b.1),
      (∑ α : QRoleKappaJ P b n_len,
        if qRoleProjJ P b pFib S_mask A_set n_len eA J α r = y then
          qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J α else 0) =
      margRight γ_1role y) :
    (∑ α : QRoleKappaJ P b n_len,
      qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J α * ∑ i : Fin b.1,
        if i ∈ A_set then 2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
          condRightDist γ_1role (qRoleProjJ P b pFib S_mask A_set n_len eA J α r) x *
            (if x i ≠ (qRoleProjJ P b pFib S_mask A_set n_len eA J α r).2 i then (1 : ℝ) else 0)
        else 0) ≤ 2 * (P.B : ℝ) * (P.q : ℝ) * ((b.1 : ℝ) * ((P.lSig : ℝ) + 8) * u) := by
  let Ω1 := QRoleSeedRaw P b × Word P.M0 b.1
  let pJ := qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J
  let projJ := qRoleProjJ P b pFib S_mask A_set n_len eA J
  have hle1 : (∑ α : QRoleKappaJ P b n_len, pJ α * ∑ i : Fin b.1,
      if i ∈ A_set then 2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
        condRightDist γ_1role (projJ α r) x * (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0)
      else 0) ≤
      ∑ α : QRoleKappaJ P b n_len, pJ α * ∑ i : Fin b.1, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
        ∑ x : Word P.M0 b.1, condRightDist γ_1role (projJ α r) x *
          (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0) :=
    Finset.sum_le_sum (fun α _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun r _ => Finset.sum_nonneg
          (fun x _ => mul_nonneg (((condRightDist_props hγ1_prob).1 _).1 x)
            (by split_ifs <;> norm_num)))))) (hpJ.1 α))
  have heq : (∑ α : QRoleKappaJ P b n_len, pJ α * ∑ i : Fin b.1, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
      ∑ x : Word P.M0 b.1, condRightDist γ_1role (projJ α r) x *
        (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0)) =
      2 * (P.B : ℝ) * (P.q : ℝ) * ∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
        ∑ i : Fin b.1, (if xy.1 i ≠ xy.2.2 i then (1 : ℝ) else 0) := by
    have hs1 : (∑ α : QRoleKappaJ P b n_len, pJ α * ∑ i : Fin b.1, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
        ∑ x : Word P.M0 b.1, condRightDist γ_1role (projJ α r) x *
          (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0)) =
        2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ α : QRoleKappaJ P b n_len, pJ α * ∑ i : Fin b.1,
          ∑ x : Word P.M0 b.1, condRightDist γ_1role (projJ α r) x *
            (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0) := by
      have hα : ∀ α : QRoleKappaJ P b n_len, (pJ α * ∑ i : Fin b.1, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
          ∑ x : Word P.M0 b.1, condRightDist γ_1role (projJ α r) x *
            (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0)) =
          2 * (P.B : ℝ) * ∑ r : Fin P.q, pJ α * ∑ i : Fin b.1, ∑ x : Word P.M0 b.1,
            condRightDist γ_1role (projJ α r) x *
              (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0) := by
        intro α
        have h1' : (∑ i : Fin b.1, 2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
            condRightDist γ_1role (projJ α r) x *
              (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0)) =
            2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ i : Fin b.1, ∑ x : Word P.M0 b.1,
              condRightDist γ_1role (projJ α r) x *
                (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
        rw [h1', ← Finset.mul_sum]; ring
      rw [Finset.sum_congr rfl (fun α _ => hα α), ← Finset.mul_sum]
      congr 1; exact Finset.sum_comm
    have hrole : ∀ r : Fin P.q, (∑ α : QRoleKappaJ P b n_len, pJ α * ∑ i : Fin b.1,
        ∑ x : Word P.M0 b.1, condRightDist γ_1role (projJ α r) x *
          (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0)) =
        ∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
          ∑ i : Fin b.1, (if xy.1 i ≠ xy.2.2 i then (1 : ℝ) else 0) := by
      intro r
      have hm : (∑ α : QRoleKappaJ P b n_len, pJ α * ∑ i : Fin b.1, ∑ x,
          condRightDist γ_1role (projJ α r) x * (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0)) =
          ∑ y : Ω1, margRight γ_1role y * ∑ x, condRightDist γ_1role y x *
            ∑ i, (if x i ≠ y.2 i then (1 : ℝ) else 0) := by
        have hpt : ∀ α, pJ α * ∑ i, ∑ x, condRightDist γ_1role (projJ α r) x *
            (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0) =
            ∑ y : Ω1, (if projJ α r = y then pJ α else 0) * ∑ x, condRightDist γ_1role y x *
              ∑ i, (if x i ≠ y.2 i then (1 : ℝ) else 0) := fun α => by
          rw [Finset.sum_eq_single (projJ α r)]
          · simp only [↓reduceIte]; congr 1
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
          · intro y _ hy; simp [hy.symm]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        rw [Finset.sum_congr rfl (fun α _ => hpt α), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => by rw [← Finset.sum_mul, hmarg_J r y])
      rw [hm]
      conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hy : margRight γ_1role y = 0
      · have h0 : γ_1role (x, y) = 0 := by
          have hs : ∑ x', γ_1role (x', y) = margRight γ_1role y := rfl
          rw [hy] at hs
          exact le_antisymm (le_trans (Finset.single_le_sum
            (f := fun x' : Word P.M0 b.1 => γ_1role (x', y))
            (fun x' _ => hγ1_prob.1 (x', y)) (Finset.mem_univ x)) hs.le) (hγ1_prob.1 (x, y))
        rw [hy, zero_mul, h0, zero_mul]
      · simp only [condRightDist, hy, ↓reduceIte]; rw [← mul_assoc, mul_div_cancel₀ _ hy]
    rw [hs1]; simp_rw [hrole, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  exact le_trans hle1 (heq ▸ mul_le_mul_of_nonneg_left hγ1_edits (by positivity))

private lemma qRole_forced_hAc_bound (P : CompilerParams) (b : ℕ+)
    (hq : 0 < P.q) (hqR : (0 : ℝ) < (P.q : ℝ))
    [Fintype (QRoleSeedRaw P b)]
    {u : ℝ} (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (pSeedRaw : QRoleSeedRaw P b → ℝ) (uRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (fibPosMarg : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 →
      ((Fin P.lSig → Fin P.q) × Fin P.T_tag) → ℝ)
    (p_mask : Fin b.1 → ℝ) (A_set : Finset (Fin b.1)) (n_len : ℕ) (eA : Fin n_len ≃ A_set)
    (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ)
    (hpJ : IsProbDist (qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J))
    (hAc_err : ∑ i ∈ Finset.univ \ A_set, p_mask i ≤ 2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u))
    (hmask_J_r : ∀ (i : Fin b.1) (r : Fin P.q),
      (∑ α : QRoleKappaJ P b n_len,
        qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J α *
          (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
            then (1 : ℝ) else 0)) = p_mask i) :
    (∑ α : QRoleKappaJ P b n_len,
      qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J α * ∑ i : Fin b.1,
        if i ∈ A_set then (0 : ℝ) else
          2 * (P.B : ℝ) * (if (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
              then (1 : ℝ) else 0) = 1 then (1 : ℝ) else 0)) ≤
      2 * (P.B : ℝ) * (2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u)) := by
  let pJ := qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J
  have h1 : ∀ α : QRoleKappaJ P b n_len, ∀ i : Fin b.1, (if i ∈ A_set then (0 : ℝ) else
      2 * (P.B : ℝ) * (if (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
        (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
          then (1 : ℝ) else 0) = 1 then (1 : ℝ) else 0)) ≤
      if i ∈ A_set then 0 else 2 * (P.B : ℝ) * ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
        (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
          then (1 : ℝ) else 0)) := by
    intro α i; by_cases hi : i ∈ A_set
    · simp only [hi, ↓reduceIte, le_rfl]
    · simp only [hi, ↓reduceIte]
      by_cases hs : (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
            then (1 : ℝ) else 0) = 1
      · exact le_of_eq (by rw [hs, qRole_ite_true_eq _ _ rfl])
      · rw [qRole_ite_false_eq _ _ hs, mul_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))
  have hsum_le : (∑ α : QRoleKappaJ P b n_len, pJ α * ∑ i : Fin b.1,
      if i ∈ A_set then (0 : ℝ) else
        2 * (P.B : ℝ) * (if (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
            then (1 : ℝ) else 0) = 1 then (1 : ℝ) else 0)) ≤
      2 * (P.B : ℝ) * ∑ i ∈ Finset.univ \ A_set, ∑ α : QRoleKappaJ P b n_len, pJ α *
        ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
            then (1 : ℝ) else 0)) := by
    have hstep1 := Finset.sum_le_sum (s := (Finset.univ : Finset (QRoleKappaJ P b n_len)))
      (fun α _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin b.1))) (fun i _ => h1 α i))
        (hpJ.1 α))
    have hrhs_rew : (∑ α : QRoleKappaJ P b n_len, pJ α * ∑ i : Fin b.1,
        if i ∈ A_set then (0 : ℝ) else 2 * (P.B : ℝ) * ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
            then (1 : ℝ) else 0))) =
        2 * (P.B : ℝ) * ∑ i ∈ Finset.univ \ A_set, ∑ α : QRoleKappaJ P b n_len, pJ α *
          ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
              then (1 : ℝ) else 0)) := by
      have hfilter : ∀ α : QRoleKappaJ P b n_len, (∑ i : Fin b.1, if i ∈ A_set then (0 : ℝ) else
          2 * (P.B : ℝ) * ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
              then (1 : ℝ) else 0))) =
          ∑ i ∈ Finset.univ \ A_set, 2 * (P.B : ℝ) * ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
              then (1 : ℝ) else 0)) := by
        intro α; rw [← Finset.sum_sdiff (Finset.subset_univ A_set)]
        have h0 : ∑ i ∈ A_set, (if i ∈ A_set then (0 : ℝ) else
            2 * (P.B : ℝ) * ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
                then (1 : ℝ) else 0))) = 0 :=
          Finset.sum_eq_zero (fun i hi => by simp [hi])
        have hs : ∑ i ∈ Finset.univ \ A_set, (if i ∈ A_set then (0 : ℝ) else
            2 * (P.B : ℝ) * ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
                then (1 : ℝ) else 0))) =
            ∑ i ∈ Finset.univ \ A_set, 2 * (P.B : ℝ) * ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
                then (1 : ℝ) else 0)) :=
          Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_sdiff.mp hi).2])
        rw [hs, h0, add_zero]
      have h1' : ∀ α : QRoleKappaJ P b n_len, pJ α * ∑ i ∈ Finset.univ \ A_set,
          2 * (P.B : ℝ) * ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
              then (1 : ℝ) else 0)) =
          2 * (P.B : ℝ) * ∑ i ∈ Finset.univ \ A_set, pJ α * ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
              then (1 : ℝ) else 0)) := fun α => by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [Finset.sum_congr rfl (fun α _ => by rw [hfilter α, h1' α]), ← Finset.mul_sum]
      congr 1; exact Finset.sum_comm
    exact le_trans hstep1 (le_of_eq hrhs_rew)
  have hmask_i : ∀ i : Fin b.1, (∑ α : QRoleKappaJ P b n_len, pJ α * ((1 / (P.q : ℝ)) * ∑ r,
      (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
        then (1 : ℝ) else 0))) = p_mask i := fun i => by
    have hswap : (∑ α : QRoleKappaJ P b n_len, pJ α * ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
        (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
          then (1 : ℝ) else 0))) =
        (1 / (P.q : ℝ)) * ∑ r : Fin P.q, ∑ α : QRoleKappaJ P b n_len, pJ α *
          (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
            then (1 : ℝ) else 0) := by
      have hα : ∀ α : QRoleKappaJ P b n_len,
          pJ α * ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
              then (1 : ℝ) else 0)) =
          (1 / (P.q : ℝ)) * ∑ r : Fin P.q, pJ α *
            (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
              then (1 : ℝ) else 0) := fun α => by rw [mul_left_comm (pJ α), Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun α _ => hα α), ← Finset.mul_sum]
      congr 1; exact Finset.sum_comm
    rw [hswap, Finset.sum_congr rfl (fun _ _ => hmask_J_r i _), Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hqR.ne', one_mul]
  calc
    _ ≤ 2 * (P.B : ℝ) * ∑ i ∈ Finset.univ \ A_set, p_mask i := by
      refine le_trans hsum_le (mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity))
      exact Finset.sum_congr rfl (fun i _ => hmask_i i)
    _ ≤ 2 * (P.B : ℝ) * (2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u)) :=
      mul_le_mul_of_nonneg_left hAc_err (by positivity)

private lemma qRole_forced_hprobe_J_upper (T : PermTest) (P : CompilerParams) (b : ℕ+)
    (hb_pos : (0 : ℝ) < (b.1 : ℝ)) (hq : 0 < P.q)
    [Fintype (QRoleSeedRaw P b)]
    {s u : ℝ} (hu0 : 0 < u) (hsu1 : s ≤ u)
    (px : Word P.M0 b.1 → ℝ) (pbuf : Word P.M0 b.1 → Fin b.1 → Fin P.N_buf → ℝ)
    (pRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (pFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (hraw_nn : 0 ≤ (b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw)
    (hH_px : shannonEntropy px =
      shannonEntropy pRaw + ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * shannonEntropy (pFib R))
    (hfib_h : ((b.1 : ℝ) * 4 * (P.kPow : ℝ) +
        ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * shannonEntropy (pFib R)) ≤
      (b.1 : ℝ) * log2 (P.M0 : ℝ) -
        permTestRa P * ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
            ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) +
        (b.1 : ℝ) * (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) * u)
    (pSeedRaw : QRoleSeedRaw P b → ℝ) (uRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (γ_1role : Word P.M0 b.1 × (QRoleSeedRaw P b × Word P.M0 b.1) → ℝ)
    (hγ1_mask : ∑ xy : Word P.M0 b.1 × (QRoleSeedRaw P b × Word P.M0 b.1),
      γ_1role xy * ∑ i : Fin b.1, |permTestTheta P (pbuf xy.1 i) -
        (if S_mask (xy.2.1 (rawFiberEquiv P b.1 xy.2.2).1) i then (1 : ℝ) else 0)| ≤
      4 * ((b.1 : ℝ) * u))
    (fibPosMarg : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 →
      ((Fin P.lSig → Fin P.q) × Fin P.T_tag) → ℝ)
    (A_set : Finset (Fin b.1)) (n_len : ℕ) (eA : Fin n_len ≃ A_set)
    (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ)
    (hpJ : IsProbDist (qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J))
    (hq61_J : (∑ α : QRoleKappaJ P b n_len,
      qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J α * ∑ i : Fin b.1,
        (((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((qRoleProjJ P b pFib S_mask A_set n_len eA J α r).1
                (rawFiberEquiv P b.1
                  (qRoleProjJ P b pFib S_mask A_set n_len eA J α r).2).1) i
              then (1 : ℝ) else 0)) *
          (mainG T P (fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            ∑ x : Word P.M0 b.1, condRightDist γ_1role
              (qRoleProjJ P b pFib S_mask A_set n_len eA J α r) x *
              (if x i = m then (1 : ℝ) else 0)) - permTestCmain P) +
         permTestH0 P * min ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((qRoleProjJ P b pFib S_mask A_set n_len eA J α r).1
                (rawFiberEquiv P b.1
                  (qRoleProjJ P b pFib S_mask A_set n_len eA J α r).2).1) i
              then (1 : ℝ) else 0))
          (1 - (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((qRoleProjJ P b pFib S_mask A_set n_len eA J α r).1
                (rawFiberEquiv P b.1
                  (qRoleProjJ P b pFib S_mask A_set n_len eA J α r).2).1) i
              then (1 : ℝ) else 0)))) ≤
      (shannonEntropy px - (b.1 : ℝ) * log2 (P.M0 : ℝ) + (b.1 : ℝ) * s) +
      (2 * (P.B : ℝ) + permTestH0 P) *
        ∑ xy : Word P.M0 b.1 × (QRoleSeedRaw P b × Word P.M0 b.1),
          γ_1role xy * ∑ i : Fin b.1, |permTestTheta P (pbuf xy.1 i) -
            (if S_mask (xy.2.1 (rawFiberEquiv P b.1 xy.2.2).1) i then (1 : ℝ) else 0)|)
    (hprobe_J_ge : ∀ α : QRoleKappaJ P b n_len, J α.1 ≠ 0 → ∀ i : Fin b.1,
      let R_tr : Fin P.q → Fin b.1 → Fin 4 → Fin P.q :=
        fun r => (α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)
      let Sbar_i := (1 / (P.q : ℝ)) * ∑ r : Fin P.q, (if S_mask (R_tr r) i then (1 : ℝ) else 0)
      let proj := qRoleProjJ P b pFib S_mask A_set n_len eA J α
      (if i ∈ A_set then
        (if ∀ r, S_mask (R_tr r) i = true then
          (if J α.1 ≠ 0 then
            (probeHeightQ T P (fun r => (proj r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
          else 0)
        else 0) -
        2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
          condRightDist γ_1role (proj r) x * (if x i ≠ (proj r).2 i then (1 : ℝ) else 0)
      else -(2 * (P.B : ℝ)) * (if Sbar_i = 1 then (1 : ℝ) else 0)) ≤
      Sbar_i * (mainG T P (fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          ∑ x : Word P.M0 b.1, condRightDist γ_1role (proj r) x *
            (if x i = m then (1 : ℝ) else 0)) - permTestCmain P + permTestRa P) +
        permTestH0 P * min Sbar_i (1 - Sbar_i))
    (hSbar_J_sum : (∑ α : QRoleKappaJ P b n_len,
        qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J α * ∑ i : Fin b.1,
          (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
              then (1 : ℝ) else 0)) =
      ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0))
    (herr_J_sum : (∑ α : QRoleKappaJ P b n_len,
        qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J α * ∑ i : Fin b.1,
          if i ∈ A_set then 2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
            condRightDist γ_1role (qRoleProjJ P b pFib S_mask A_set n_len eA J α r) x *
              (if x i ≠ (qRoleProjJ P b pFib S_mask A_set n_len eA J α r).2 i
                then (1 : ℝ) else 0)
          else 0) ≤ 2 * (P.B : ℝ) * (P.q : ℝ) * ((b.1 : ℝ) * ((P.lSig : ℝ) + 8) * u))
    (hAc_bound : (∑ α : QRoleKappaJ P b n_len,
        qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J α * ∑ i : Fin b.1,
          if i ∈ A_set then (0 : ℝ) else
            2 * (P.B : ℝ) * (if (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
                then (1 : ℝ) else 0) = 1 then (1 : ℝ) else 0)) ≤
      2 * (P.B : ℝ) * (2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u))) :
    (∑ α : QRoleKappaJ P b n_len,
      qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J α * ∑ i : Fin b.1,
        if i ∈ A_set then
          (if ∀ r, S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i =
              true then
            (if J α.1 ≠ 0 then
              (probeHeightQ T P (fun r =>
                (qRoleProjJ P b pFib S_mask A_set n_len eA J α r).2 i) : ℝ) -
                ((P.B : ℝ) + permTestDs P)
            else 0)
          else 0)
        else 0) ≤ (b.1 : ℝ) * (permTestE0 P : ℝ) * u +
          2 * (P.B : ℝ) * (2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u)) := by
  let eRF := rawFiberEquiv P b.1
  let Ω1 := QRoleSeedRaw P b × Word P.M0 b.1
  let pJ := qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J
  let projJ := qRoleProjJ P b pFib S_mask A_set n_len eA J
  have hJ_sum_le : (∑ α : QRoleKappaJ P b n_len, pJ α * ∑ i : Fin b.1,
      (if i ∈ A_set then
        (if ∀ r, S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i =
            true then
          (if J α.1 ≠ 0 then
            (probeHeightQ T P (fun r => (projJ α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
          else 0)
        else 0) -
        2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
          condRightDist γ_1role (projJ α r) x * (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0)
      else -(2 * (P.B : ℝ)) * (if (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
        (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
          then (1 : ℝ) else 0) = 1 then (1 : ℝ) else 0))) ≤
      ∑ α : QRoleKappaJ P b n_len, pJ α * ∑ i : Fin b.1,
        (((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
              then (1 : ℝ) else 0)) *
          (mainG T P (fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            ∑ x : Word P.M0 b.1, condRightDist γ_1role (projJ α r) x *
              (if x i = m then (1 : ℝ) else 0)) - permTestCmain P + permTestRa P) +
         permTestH0 P * min ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
              then (1 : ℝ) else 0))
          (1 - (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
              then (1 : ℝ) else 0))) := by
    refine Finset.sum_le_sum (fun α _ => ?_)
    by_cases hJnz : J α.1 = 0
    · have hp0 : pJ α = 0 := by dsimp [pJ, qRolePJ]; rw [hJnz, zero_mul, zero_mul]
      rw [hp0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun i _ => hprobe_J_ge α hJnz i)) (hpJ.1 α)
  have hE0_le : 1 + (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) +
      4 * (2 * (P.B : ℝ) + permTestH0 P) + 2 * (P.B : ℝ) * (P.q : ℝ) * ((P.lSig : ℝ) + 8) ≤
      (permTestE0 P : ℝ) := permTestE0_lower P
  have hSbar_rew' : ∀ α : QRoleKappaJ P b n_len, ∀ i : Fin b.1,
      (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
        (if S_mask ((projJ α r).1 (eRF (projJ α r).2).1) i then (1 : ℝ) else 0) =
      (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
        (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
          then (1 : ℝ) else 0) := fun α i => by
    congr 1; refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [qRole_forced_eRF_projJ_fst P b pFib S_mask A_set n_len eA J α r]; rfl
  have hRHS_split : (∑ α : QRoleKappaJ P b n_len, pJ α * ∑ i : Fin b.1,
      (((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
            then (1 : ℝ) else 0)) *
        (mainG T P (fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          ∑ x : Word P.M0 b.1, condRightDist γ_1role (projJ α r) x *
            (if x i = m then (1 : ℝ) else 0)) - permTestCmain P + permTestRa P) +
       permTestH0 P * min ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
            then (1 : ℝ) else 0))
        (1 - (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
            then (1 : ℝ) else 0)))) =
      (∑ α : QRoleKappaJ P b n_len, pJ α * ∑ i : Fin b.1,
        (((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((projJ α r).1 (eRF (projJ α r).2).1) i then (1 : ℝ) else 0)) *
          (mainG T P (fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            ∑ x : Word P.M0 b.1, condRightDist γ_1role (projJ α r) x *
              (if x i = m then (1 : ℝ) else 0)) - permTestCmain P) +
         permTestH0 P * min ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((projJ α r).1 (eRF (projJ α r).2).1) i then (1 : ℝ) else 0))
          (1 - (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((projJ α r).1 (eRF (projJ α r).2).1) i then (1 : ℝ) else 0)))) +
      permTestRa P * ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * ∑ i : Fin b.1,
        (if S_mask R i then (1 : ℝ) else 0) := by
    rw [← hSbar_J_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [mul_left_comm (permTestRa P), ← mul_add]; congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hSbar_rew' α i]; ring
  have hLHS_decomp : (∑ α : QRoleKappaJ P b n_len, pJ α * ∑ i : Fin b.1,
      if i ∈ A_set then
        (if ∀ r, S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i =
            true then
          (if J α.1 ≠ 0 then
            (probeHeightQ T P (fun r => (projJ α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
          else 0) else 0) -
        2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
          condRightDist γ_1role (projJ α r) x * (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0)
      else -(2 * (P.B : ℝ)) * (if (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
        (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
          then (1 : ℝ) else 0) = 1 then (1 : ℝ) else 0)) =
      (∑ α : QRoleKappaJ P b n_len, pJ α * ∑ i : Fin b.1, if i ∈ A_set then
        (if ∀ r, S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i =
            true then
          (if J α.1 ≠ 0 then
            (probeHeightQ T P (fun r => (projJ α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
          else 0) else 0) else 0) -
      (∑ α : QRoleKappaJ P b n_len, pJ α * ∑ i : Fin b.1, if i ∈ A_set then
        2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
          condRightDist γ_1role (projJ α r) x * (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0)
        else 0) -
      (∑ α : QRoleKappaJ P b n_len, pJ α * ∑ i : Fin b.1, if i ∈ A_set then (0 : ℝ) else
        2 * (P.B : ℝ) * (if (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
            then (1 : ℝ) else 0) = 1 then (1 : ℝ) else 0)) := by
    have hpt : ∀ α : QRoleKappaJ P b n_len, ∀ i : Fin b.1, (if i ∈ A_set then
        (if ∀ r, S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i =
            true then
          (if J α.1 ≠ 0 then
            (probeHeightQ T P (fun r => (projJ α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
          else 0) else 0) -
        2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
          condRightDist γ_1role (projJ α r) x * (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0)
        else -(2 * (P.B : ℝ)) * (if (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
            then (1 : ℝ) else 0) = 1 then (1 : ℝ) else 0)) =
        (if i ∈ A_set then
          (if ∀ r, S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i =
              true then
            (if J α.1 ≠ 0 then
              (probeHeightQ T P (fun r => (projJ α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
            else 0) else 0) else 0) -
        (if i ∈ A_set then
          2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
            condRightDist γ_1role (projJ α r) x * (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0)
          else 0) -
        (if i ∈ A_set then (0 : ℝ) else
          2 * (P.B : ℝ) * (if (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
              then (1 : ℝ) else 0) = 1 then (1 : ℝ) else 0)) := fun α i => by
      by_cases hi : i ∈ A_set
      · simp only [hi, ↓reduceIte]; ring
      · simp only [hi, ↓reduceIte]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
  have hH0_nn : 0 ≤ permTestH0 P := by unfold permTestH0; positivity
  have h2BH0 : (2 * (P.B : ℝ) + permTestH0 P) *
      (∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy * ∑ i : Fin b.1,
        |permTestTheta P (pbuf xy.1 i) - (if S_mask (xy.2.1 (eRF xy.2.2).1) i then 1 else 0)|) ≤
      (2 * (P.B : ℝ) + permTestH0 P) * (4 * ((b.1 : ℝ) * u)) :=
    mul_le_mul_of_nonneg_left hγ1_mask (add_nonneg (by positivity) hH0_nn)
  have hE0_mul : (b.1 : ℝ) * (1 + (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) +
      4 * (2 * (P.B : ℝ) + permTestH0 P) +
      2 * (P.B : ℝ) * (P.q : ℝ) * ((P.lSig : ℝ) + 8)) * u ≤
      (b.1 : ℝ) * (permTestE0 P : ℝ) * u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE0_le hb_pos.le) hu0.le
  have hsu_mul : (b.1 : ℝ) * s ≤ (b.1 : ℝ) * u := mul_le_mul_of_nonneg_left hsu1 hb_pos.le
  have hE0_expand : (b.1 : ℝ) * u + (b.1 : ℝ) * (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) * u +
      (2 * (P.B : ℝ) + permTestH0 P) * (4 * ((b.1 : ℝ) * u)) +
      2 * (P.B : ℝ) * (P.q : ℝ) * ((b.1 : ℝ) * ((P.lSig : ℝ) + 8) * u) =
      (b.1 : ℝ) * (1 + (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) +
        4 * (2 * (P.B : ℝ) + permTestH0 P) +
        2 * (P.B : ℝ) * (P.q : ℝ) * ((P.lSig : ℝ) + 8)) * u := by ring
  dsimp only [eRF, Ω1, pJ, projJ] at hJ_sum_le hRHS_split hLHS_decomp h2BH0
  linarith only [hJ_sum_le, hLHS_decomp, hRHS_split, hq61_J, hH_px, hraw_nn, hfib_h, h2BH0,
    herr_J_sum, hAc_bound, hE0_mul, hsu_mul, hE0_expand]

private lemma qRole_forced_hfail_A (P : CompilerParams) (b : ℕ+)
    (hq : 0 < P.q) (hqR : (0 : ℝ) < (P.q : ℝ))
    [Fintype (QRoleSeedRaw P b)]
    {u : ℝ} (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (pSeedRaw : QRoleSeedRaw P b → ℝ) (hpSeedRaw : IsProbDist pSeedRaw)
    (uRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ) (huRaw_prob : IsProbDist uRaw)
    (fibPosMarg : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 →
      ((Fin P.lSig → Fin P.q) × Fin P.T_tag) → ℝ)
    (p_mask : Fin b.1 → ℝ) (A_set : Finset (Fin b.1)) (n_len : ℕ) (eA : Fin n_len ≃ A_set)
    (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ)
    (hJ : IsValidProbeRawJoint P n_len J)
    (hposProbJ : ∀ Rq sq i,
      IsProbDist (qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J Rq sq i))
    (hA_err : ∑ i ∈ A_set, (1 - p_mask i) ≤ 2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u))
    (hmask_J_r : ∀ (i : Fin b.1) (r : Fin P.q),
      (∑ α : QRoleKappaJ P b n_len,
        qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J α *
          (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
            then (1 : ℝ) else 0)) = p_mask i) :
    (∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q, J Rq *
      ∑ sq : Fin P.q → (QRoleSeedRaw P b × (Fin b.1 → Fin 4 → Fin P.q)),
        (∏ r : Fin P.q, pSeedRaw (sq r).1 * uRaw (sq r).2) *
          ∑ i ∈ A_set, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
            (if S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = false
              then (1 : ℝ) else 0)) ≤
      4 * (P.B : ℝ) * (P.q : ℝ) * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u) := by
  classical
  let MSeed := QRoleSeedRaw P b × (Fin b.1 → Fin 4 → Fin P.q)
  let pMSeed : MSeed → ℝ := fun s => pSeedRaw s.1 * uRaw s.2
  have hpMSeed : IsProbDist pMSeed := ⟨fun s => mul_nonneg (hpSeedRaw.1 s.1) (huRaw_prob.1 s.2), by
    rw [Fintype.sum_prod_type]
    dsimp only [pMSeed]
    rw [Finset.sum_congr rfl (fun _ _ => by rw [← Finset.mul_sum, huRaw_prob.2, mul_one])]
    exact hpSeedRaw.2⟩
  let pJ := qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J
  have hswap1 : (∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q, J Rq *
      ∑ sq : Fin P.q → MSeed, (∏ r : Fin P.q, pMSeed (sq r)) *
        ∑ i ∈ A_set, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
          (if S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = false
            then (1 : ℝ) else 0)) =
      2 * (P.B : ℝ) * ∑ i ∈ A_set, ∑ r : Fin P.q,
        ∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q, J Rq *
          ∑ sq : Fin P.q → MSeed, (∏ r', pMSeed (sq r')) *
            (if S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = false
              then (1 : ℝ) else 0) := by
    have hinner : ∀ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q,
        (J Rq * ∑ sq : Fin P.q → MSeed, (∏ r : Fin P.q, pMSeed (sq r)) *
          ∑ i ∈ A_set, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
            (if S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = false
              then (1 : ℝ) else 0)) =
        2 * (P.B : ℝ) * ∑ i ∈ A_set, ∑ r : Fin P.q, J Rq * ∑ sq : Fin P.q → MSeed,
          (∏ r', pMSeed (sq r')) *
            (if S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = false
              then (1 : ℝ) else 0) := by
      intro Rq
      have h1 : ∀ sq : Fin P.q → MSeed,
          ((∏ r : Fin P.q, pMSeed (sq r)) *
            ∑ i ∈ A_set, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
              (if S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = false
                then (1 : ℝ) else 0)) =
          2 * (P.B : ℝ) * ∑ i ∈ A_set, ∑ r : Fin P.q, (∏ r', pMSeed (sq r')) *
            (if S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = false
              then (1 : ℝ) else 0) := fun sq => by
        have hi_pull : (∑ i ∈ A_set, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
            (if S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = false
              then (1 : ℝ) else 0)) =
            2 * (P.B : ℝ) * ∑ i ∈ A_set, ∑ r : Fin P.q,
              (if S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = false
                then (1 : ℝ) else 0) := by
          rw [← Finset.mul_sum]
        rw [hi_pull, mul_left_comm]; congr 1; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
      rw [Finset.sum_congr rfl (fun sq _ => h1 sq), ← Finset.mul_sum, mul_left_comm (J Rq)]
      congr 1
      rw [Finset.sum_comm (s := Finset.univ) (t := A_set), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun Rq _ => hinner Rq), ← Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  have hrole_i : ∀ (i : Fin b.1) (r : Fin P.q),
      (∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q, J Rq *
        ∑ sq : Fin P.q → MSeed, (∏ r', pMSeed (sq r')) *
          (if S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = false
            then (1 : ℝ) else 0)) = 1 - p_mask i := fun i r => by
    have h1 : ∀ (Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q) (sq : Fin P.q → MSeed),
        (if S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = false
          then (1 : ℝ) else 0) =
        1 - (if S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i
          then (1 : ℝ) else 0) := fun Rq sq => by
      cases h : S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i <;> simp
    have hsub_in : ∀ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q,
        (J Rq * ∑ sq : Fin P.q → MSeed, (∏ r', pMSeed (sq r')) *
          (if S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = false
            then (1 : ℝ) else 0)) =
        J Rq * 1 - J Rq * ∑ sq : Fin P.q → MSeed, (∏ r', pMSeed (sq r')) *
          (if S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i
            then (1 : ℝ) else 0) := fun Rq => by
      rw [Finset.sum_congr rfl (fun sq _ => by rw [h1 Rq sq, mul_sub, mul_one])]
      rw [Finset.sum_sub_distrib,
        (prod_pi_isProbDist (fun _ => MSeed) (fun _ => pMSeed) (fun _ => hpMSeed)).2, mul_sub]
    rw [Finset.sum_congr rfl (fun Rq _ => hsub_in Rq), Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (fun Rq _ => mul_one (J Rq)), hJ.1.2]
    congr 1
    have hsum_eq1 : (∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q, J Rq *
        ∑ sq : Fin P.q → MSeed, (∏ r', pMSeed (sq r')) *
          (if S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i
            then (1 : ℝ) else 0)) =
        ∑ α : QRoleKappaJ P b n_len, pJ α *
          (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
            then (1 : ℝ) else 0) := by
      symm
      let instKJ : Fintype ((Fin P.q → Fin n_len → Fin 4 → Fin P.q) ×
          ((Fin P.q → MSeed) × (Fin b.1 → QRolePosChoice P))) := inferInstance
      rw [show (∑ α : QRoleKappaJ P b n_len, pJ α *
          (if S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i
            then (1 : ℝ) else 0)) =
          ∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q,
            ∑ sqpv : (Fin P.q → MSeed) × (Fin b.1 → QRolePosChoice P),
              pJ ⟨Rq, sqpv⟩ * (if S_mask ((sqpv.1 r).1
                (qRoleSplice P b n_len A_set eA (Rq r) (sqpv.1 r).2)) i then (1 : ℝ) else 0)
          from (qRole_fintype_sum_inst_congr _ instKJ _).trans (Fintype.sum_prod_type _)]
      refine Finset.sum_congr rfl (fun Rq _ => ?_)
      rw [Fintype.sum_prod_type, Finset.mul_sum]; dsimp only
      refine Finset.sum_congr rfl (fun sq _ => ?_)
      have hpi : ∑ pv : Fin b.1 → QRolePosChoice P, pJ ⟨Rq, sq, pv⟩ =
          J Rq * ∏ r', pMSeed (sq r') := by
        dsimp [pJ, qRolePJ, pMSeed]; rw [← Finset.mul_sum]
        rw [(prod_pi_isProbDist _ (qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J Rq sq)
          (hposProbJ Rq sq)).2, mul_one]
      rw [show (∑ pv : Fin b.1 → QRolePosChoice P, pJ ⟨Rq, sq, pv⟩ *
          (if S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i
            then (1 : ℝ) else 0)) =
          (∑ pv : Fin b.1 → QRolePosChoice P, pJ ⟨Rq, sq, pv⟩) *
            (if S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i
              then (1 : ℝ) else 0) from (Finset.sum_mul _ _ _).symm, hpi]; ring
    rw [hsum_eq1, hmask_J_r i r]
  rw [hswap1]
  rw [Finset.sum_congr rfl (fun i _ => by
    rw [Finset.sum_congr rfl (fun r _ => hrole_i i r), Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul])]
  rw [← Finset.mul_sum, mul_comm (P.q : ℝ)]
  have hmul : 2 * (P.B : ℝ) * ((∑ i ∈ A_set, (1 - p_mask i)) * (P.q : ℝ)) ≤
      2 * (P.B : ℝ) * (2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u) * (P.q : ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA_err hqR.le) (by positivity)
  have hrew : 2 * (P.B : ℝ) * (2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u) * (P.q : ℝ)) =
      4 * (P.B : ℝ) * (P.q : ℝ) * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u) := by ring
  linarith only [hmul, hrew]

private lemma qRole_forced_heq44_le (T : PermTest) (P : CompilerParams) (b : ℕ+)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hq : 0 < P.q)
    (hDs_nn : 0 ≤ permTestDs P)
    [Fintype (QRoleSeedRaw P b)]
    (pFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (pSeedRaw : QRoleSeedRaw P b → ℝ) (hpSeedRaw : IsProbDist pSeedRaw)
    (uRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ) (huRaw_prob : IsProbDist uRaw)
    (fibPosMarg : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 →
      ((Fin P.lSig → Fin P.q) × Fin P.T_tag) → ℝ)
    (A_set : Finset (Fin b.1)) (n_len : ℕ) (eA : Fin n_len ≃ A_set)
    (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ)
    (hJ : IsValidProbeRawJoint P n_len J)
    (hposProbJ : ∀ Rq sq i,
      IsProbDist (qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J Rq sq i)) :
    let M := qRoleForcedModel T P b hq pFib S_mask pSeedRaw hpSeedRaw uRaw huRaw_prob A_set n_len eA
    probeEq44LHS T P n_len M J ≤
      (∑ α : QRoleKappaJ P b n_len,
        qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J α * ∑ i : Fin b.1,
          if i ∈ A_set then
            (if ∀ r, S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i =
                true then
              (if J α.1 ≠ 0 then
                (probeHeightQ T P (fun r =>
                  (qRoleProjJ P b pFib S_mask A_set n_len eA J α r).2 i) : ℝ) -
                  ((P.B : ℝ) + permTestDs P)
              else 0) else 0) else 0) +
      (∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q, J Rq *
        ∑ sq : Fin P.q → M.Seed, (∏ r : Fin P.q, M.pSeed (sq r)) *
          ∑ i ∈ A_set, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
            (if S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = false
              then (1 : ℝ) else 0)) := by
  classical
  intro M
  let pJ := qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J
  let projJ := qRoleProjJ P b pFib S_mask A_set n_len eA J
  let posProbJ := qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J
  have hpt_j : ∀ Rq (hJnz : J Rq ≠ 0) sq (i : Fin b.1) (hi : i ∈ A_set),
      (∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
        ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r (eA.symm ⟨i, hi⟩))
          (fun ℓ r => M.C (Rq r) (sq r) (eA.symm ⟨i, hi⟩) ℓ) η) : ℝ) -
          ((P.B : ℝ) + permTestDs P))) ≤
      (∑ pv : Fin b.1 → QRolePosChoice P, (∏ k : Fin b.1, posProbJ Rq sq k (pv k)) *
        if ∀ r, S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = true then
          (probeHeightQ T P (fun r => (projJ ⟨Rq, sq, pv⟩ r).2 i) : ℝ) -
            ((P.B : ℝ) + permTestDs P)
        else 0) +
      2 * (P.B : ℝ) * ∑ r : Fin P.q,
        (if S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = false
          then (1 : ℝ) else 0) := by
    intro Rq hJnz sq i hi
    by_cases hall : ∀ r, S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = true
    · have h0 : ∑ r : Fin P.q,
          (if S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = false
            then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero (fun r _ => by simp [hall r])
      rw [h0, mul_zero, add_zero]
      let gVal : ProbeNoiseSpace P → ℝ := fun η =>
        (probeHeightQ T P (probeNoiseTuple P (fun r => Rq r (eA.symm ⟨i, hi⟩))
          (fun ℓ r => M.C (Rq r) (sq r) (eA.symm ⟨i, hi⟩) ℓ) η) : ℝ) -
          ((P.B : ℝ) + permTestDs P)
      have hxs : ∀ pv : Fin b.1 → QRolePosChoice P,
          (fun r => (projJ ⟨Rq, sq, pv⟩ r).2 i) =
          probeNoiseTuple P (fun r => Rq r (eA.symm ⟨i, hi⟩))
            (fun ℓ r => M.C (Rq r) (sq r) (eA.symm ⟨i, hi⟩) ℓ) (pv i).1 := fun pv => by
        funext r; dsimp [projJ, qRoleProjJ]; split_ifs with hcond
        · rfl
        · exact absurd ⟨⟨hi, hall⟩, hJnz⟩ hcond
      simp only [eq_true hall, ↓reduceIte]
      have hpt_pv : ∀ pv : Fin b.1 → QRolePosChoice P,
          (∏ k : Fin b.1, posProbJ Rq sq k (pv k)) *
            ((probeHeightQ T P (fun r => (projJ ⟨Rq, sq, pv⟩ r).2 i) : ℝ) -
              ((P.B : ℝ) + permTestDs P)) =
          (∏ k : Fin b.1, posProbJ Rq sq k (pv k)) * gVal (pv i).1 := fun pv => by
        rw [hxs pv]
      rw [Finset.sum_congr rfl (fun pv _ => hpt_pv pv)]
      rw [qRole_pi_eval_expectation (posProbJ Rq sq) (hposProbJ Rq sq) i (fun pc => gVal pc.1)]
      have hact_eq : ∀ η, posProbJ Rq sq i (η, qRoleFreeDef P hq) = probeNoiseProb P η :=
        fun η => by
        dsimp [posProbJ, qRolePosProbJ]
        rw [qRole_ite_true_eq _ _ ⟨⟨hi, hall⟩, hJnz⟩, qRole_ite_true_eq _ _ rfl, mul_one]
      have hact_ne : ∀ η fr, fr ≠ qRoleFreeDef P hq → posProbJ Rq sq i (η, fr) = 0 :=
        fun η fr hne => by
        dsimp [posProbJ, qRolePosProbJ]
        rw [qRole_ite_true_eq _ _ ⟨⟨hi, hall⟩, hJnz⟩, qRole_ite_false_eq _ _ hne, mul_zero]
      exact le_of_eq (qRole_posChoice_sum_freeDef P (qRoleFreeDef P hq)
        (posProbJ Rq sq i) hact_eq hact_ne gVal).symm
    · have hex : ∃ r0, S_mask ((sq r0).1
          (qRoleSplice P b n_len A_set eA (Rq r0) (sq r0).2)) i = false := by
        by_contra hno; apply hall; intro r; by_contra hf
        exact hno ⟨r, Bool.eq_false_iff.mpr hf⟩
      obtain ⟨r0, hr0_f⟩ := hex
      have hge2B : 2 * (P.B : ℝ) ≤ 2 * (P.B : ℝ) * ∑ r : Fin P.q,
          (if S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = false
            then (1 : ℝ) else 0) := by
        have h1 : (1 : ℝ) ≤ ∑ r : Fin P.q,
            if S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = false
              then (1 : ℝ) else 0 :=
          le_trans (le_of_eq (by simp [hr0_f]))
            (Finset.single_le_sum
              (f := fun r : Fin P.q =>
                if S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = false
                  then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ r0))
        exact le_trans (by rw [mul_one]) (mul_le_mul_of_nonneg_left h1 (by positivity))
      have hprob_le : (∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
          ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r (eA.symm ⟨i, hi⟩))
            (fun ℓ r => M.C (Rq r) (sq r) (eA.symm ⟨i, hi⟩) ℓ) η) : ℝ) -
            ((P.B : ℝ) + permTestDs P))) ≤ 2 * (P.B : ℝ) := by
        have hp_prob := (probeNoiseProb_props P (fun r => Rq r (eA.symm ⟨i, hi⟩))
          (fun ℓ r => M.C (Rq r) (sq r) (eA.symm ⟨i, hi⟩) ℓ)).1
        calc
          _ ≤ ∑ η : ProbeNoiseSpace P, probeNoiseProb P η * (2 * (P.B : ℝ)) := by
            refine Finset.sum_le_sum (fun η _ => mul_le_mul_of_nonneg_left ?_ (hp_prob.1 η))
            have hpb := probeHeightQ_bounds T P hm hn hr
              (probeNoiseTuple P (fun r => Rq r (eA.symm ⟨i, hi⟩))
                (fun ℓ r => M.C (Rq r) (sq r) (eA.symm ⟨i, hi⟩) ℓ) η)
            have h2B := Rat.cast_lt (K := ℝ).mpr hpb.2
            push_cast at h2B
            have hB_nn : (0 : ℝ) ≤ (P.B : ℝ) := Nat.cast_nonneg _
            linarith only [h2B, hB_nn, hDs_nn]
          _ = 2 * (P.B : ℝ) := by rw [← Finset.sum_mul, hp_prob.2, one_mul]
      have h0_pv : (∑ pv : Fin b.1 → QRolePosChoice P, (∏ k : Fin b.1, posProbJ Rq sq k (pv k)) *
          if ∀ r, S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = true then
            (probeHeightQ T P (fun r => (projJ ⟨Rq, sq, pv⟩ r).2 i) : ℝ) -
              ((P.B : ℝ) + permTestDs P)
          else 0) = 0 :=
        Finset.sum_eq_zero (fun _ _ => by
          rw [qRole_ite_false_eq _ _ hall, mul_zero])
      rw [h0_pv, zero_add]
      exact le_trans hprob_le hge2B
  have hrhs_rew : (∑ α : QRoleKappaJ P b n_len, pJ α * ∑ i : Fin b.1, if i ∈ A_set then
      (if ∀ r, S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i =
          true then
        (if J α.1 ≠ 0 then
          (probeHeightQ T P (fun r => (projJ α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
        else 0) else 0) else 0) =
      ∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q, J Rq *
        ∑ sq : Fin P.q → M.Seed, (∏ r : Fin P.q, M.pSeed (sq r)) *
          ∑ i ∈ A_set, ∑ pv : Fin b.1 → QRolePosChoice P, (∏ k, posProbJ Rq sq k (pv k)) *
            if ∀ r, S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i =
                true then
              (if J Rq ≠ 0 then
                (probeHeightQ T P (fun r => (projJ ⟨Rq, sq, pv⟩ r).2 i) : ℝ) -
                  ((P.B : ℝ) + permTestDs P)
              else 0) else 0 := by
    let instKJ : Fintype ((Fin P.q → Fin n_len → Fin 4 → Fin P.q) ×
        ((Fin P.q → M.Seed) × (Fin b.1 → QRolePosChoice P))) := inferInstance
    rw [show (∑ α : QRoleKappaJ P b n_len, pJ α * ∑ i : Fin b.1, if i ∈ A_set then
        (if ∀ r, S_mask ((α.2.1 r).1 (qRoleSplice P b n_len A_set eA (α.1 r) (α.2.1 r).2)) i =
            true then
          (if J α.1 ≠ 0 then
            (probeHeightQ T P (fun r => (projJ α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
          else 0) else 0) else 0) =
        ∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q,
          ∑ sqpv : (Fin P.q → M.Seed) × (Fin b.1 → QRolePosChoice P),
            pJ ⟨Rq, sqpv⟩ * ∑ i : Fin b.1, if i ∈ A_set then
              (if ∀ r, S_mask ((sqpv.1 r).1
                  (qRoleSplice P b n_len A_set eA (Rq r) (sqpv.1 r).2)) i = true then
                (if J Rq ≠ 0 then
                  (probeHeightQ T P (fun r => (projJ ⟨Rq, sqpv⟩ r).2 i) : ℝ) -
                    ((P.B : ℝ) + permTestDs P)
                else 0) else 0) else 0 from
          (qRole_fintype_sum_inst_congr _ instKJ _).trans (Fintype.sum_prod_type _)]
    refine Finset.sum_congr rfl (fun Rq _ => ?_)
    rw [Fintype.sum_prod_type, Finset.mul_sum]; dsimp only
    refine Finset.sum_congr rfl (fun sq _ => ?_)
    have hpull : ∀ pv : Fin b.1 → QRolePosChoice P,
        pJ ⟨Rq, sq, pv⟩ * ∑ i : Fin b.1, (if i ∈ A_set then
          (if ∀ r, S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = true then
            (if J Rq ≠ 0 then
              (probeHeightQ T P (fun r => (projJ ⟨Rq, sq, pv⟩ r).2 i) : ℝ) -
                ((P.B : ℝ) + permTestDs P)
            else 0) else 0) else 0) =
        J Rq * ((∏ r : Fin P.q, M.pSeed (sq r)) * ((∏ k, posProbJ Rq sq k (pv k)) *
          ∑ i : Fin b.1, (if i ∈ A_set then
            (if ∀ r, S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i =
                true then
              (if J Rq ≠ 0 then
                (probeHeightQ T P (fun r => (projJ ⟨Rq, sq, pv⟩ r).2 i) : ℝ) -
                  ((P.B : ℝ) + permTestDs P)
              else 0) else 0) else 0))) := fun pv => by
      dsimp [pJ, qRolePJ, M, qRoleForcedModel]; ring
    refine (Finset.sum_congr rfl (fun pv _ => hpull pv)).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    have h0 : ∀ pv : Fin b.1 → QRolePosChoice P,
        (∑ i : Fin b.1, if i ∈ A_set then
          (if ∀ r, S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = true then
            (if J Rq ≠ 0 then
              (probeHeightQ T P (fun r => (projJ ⟨Rq, sq, pv⟩ r).2 i) : ℝ) -
                ((P.B : ℝ) + permTestDs P)
            else 0) else 0)
        else (0 : ℝ)) =
        ∑ i ∈ A_set, if ∀ r, S_mask ((sq r).1
            (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = true then
          (if J Rq ≠ 0 then
            (probeHeightQ T P (fun r => (projJ ⟨Rq, sq, pv⟩ r).2 i) : ℝ) -
              ((P.B : ℝ) + permTestDs P)
          else 0) else 0 := fun pv => by
      rw [← Finset.sum_sdiff (Finset.subset_univ A_set)]
      have hs1 : ∑ i ∈ Finset.univ \ A_set, (if i ∈ A_set then
          (if ∀ r, S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)) i = true then
            (if J Rq ≠ 0 then
              (probeHeightQ T P (fun r => (projJ ⟨Rq, sq, pv⟩ r).2 i) : ℝ) -
                ((P.B : ℝ) + permTestDs P)
            else 0) else 0)
          else (0 : ℝ)) = 0 :=
        Finset.sum_eq_zero (fun i hi => by simp [(Finset.mem_sdiff.mp hi).2])
      rw [hs1, zero_add]; exact Finset.sum_congr rfl (fun i hi => by simp [hi])
    rw [Finset.sum_congr rfl (fun pv _ => by rw [h0 pv, Finset.mul_sum])]; exact Finset.sum_comm
  unfold probeEq44LHS; rw [hrhs_rew, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun Rq _ => ?_)
  by_cases hJnz : J Rq = 0
  · simp only [hJnz, zero_mul, add_zero, le_rfl]
  · rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (hJ.1.1 Rq)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun sq _ => ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg (fun r _ => M.hpSeed.1 _))
    rw [← Finset.sum_add_distrib, ← Finset.sum_coe_sort A_set, ← Equiv.sum_comp eA]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have he : eA.symm ⟨(eA j).1, (eA j).2⟩ = j := eA.symm_apply_apply j
    have h1 := hpt_j Rq hJnz sq (eA j).1 (eA j).2
    rw [he] at h1
    refine le_trans h1 (add_le_add (Finset.sum_le_sum (s := Finset.univ) (fun pv _ =>
      mul_le_mul_of_nonneg_left (le_of_eq (by
        by_cases h : ∀ r, S_mask ((sq r).1 (qRoleSplice P b n_len A_set eA (Rq r)
            (sq r).2)) (eA j).1 = true
        · rw [qRole_ite_true_eq _ _ h, qRole_ite_true_eq _ _ h, qRole_ite_true_eq _ _ hJnz]
        · rw [qRole_ite_false_eq _ _ h, qRole_ite_false_eq _ _ h]))
        (Finset.prod_nonneg (fun k _ => (hposProbJ Rq sq k).1 _)))) le_rfl)

lemma permTest_extract_forced_model (T : PermTest) {D r0 rt : ℚ}
    (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0)
    (b : ℕ+) {μ l : Word (permTestToLossTable T D r0 rt).X b.1 → ℝ}
    (hμ : IsProbDist μ) (hl : IsUpperVector (permTestToLossTable T D r0 rt) b l)
    (hcost : ∑ u : Word (permTestToLossTable T D r0 rt).X b.1, μ u * l u ≤ (b.1 : ℝ) * (D : ℝ))
    {s : ℝ} (hs_eq : (b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s =
      (b.1 : ℝ) * log2 ((permTestToLossTable T D r0 rt).X : ℝ) - shannonEntropy μ)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hsu : s ≤ u ^ 2)
    (hu_u0 : u ≤ (r0 : ℝ) / (4 * (5 + 4 * (permTestD1 (compilerParamsOf T D r0 rt) : ℝ))) ∧
      u ≤ (r0 : ℝ) / (16 * (permTestD1 (compilerParamsOf T D r0 rt) : ℝ) *
        (permTestE0 (compilerParamsOf T D r0 rt) : ℝ))) :
    let P := compilerParamsOf T D r0 rt
    let c : ℝ := (r0 : ℝ) / (8 * (permTestD1 P : ℝ))
    ∃ (n_len : ℕ) (_ : 0 < n_len) (_ : c * (b.1 : ℝ) ≤ (n_len : ℝ))
      (M : ForcedCenterModel T P n_len),
      ∀ (J : (Fin P.q → Fin n_len → Fin 4 → Fin P.q) → ℝ),
        IsValidProbeRawJoint P n_len J →
        probeEq44LHS T P n_len M J ≤ (n_len : ℝ) * ((permTestE2 P : ℝ) / c) * u := by
  classical
  intro P c
  have hm : P.mWords = T.words.length := rfl
  have hn : P.nOps = totalOps T := rfl
  have hr : P.numRels = (opRelList T).length := rfl
  have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hq32 := P.q_ge_32
  have hqR : (0 : ℝ) < (P.q : ℝ) := Nat.cast_pos.mpr hq
  have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
  have hD1_bnd := compilerParams_D1_bounds P
  have hD1_pos : (0 : ℝ) < (permTestD1 P : ℝ) := by exact_mod_cast hD1_bnd.1
  have hc_pos : 0 < c := div_pos (by exact_mod_cast hr0) (by positivity)
  have hsu1 : s ≤ u := le_trans hsu (by nlinarith)
  let eMB := permTestMainEquivBuf P b.1
  let px : Word P.M0 b.1 → ℝ := margLeft (fun xy => μ (eMB.symm xy))
  let pbuf : Word P.M0 b.1 → Fin b.1 → Fin P.N_buf → ℝ := fun x i y =>
    ∑ v : Word P.N_buf b.1, if v i = y then condProb (fun xy => μ (eMB.symm xy)) x v else 0
  let eRF := rawFiberEquiv P b.1
  let pRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ := margLeft (fun Ry => px (eRF.symm Ry))
  let pFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ := fun R y =>
    if pRaw R = 0 then (if y = stepAlphaInhab P b.1 then 1 else 0)
    else condProb (fun Ry => px (eRF.symm Ry)) R y
  let S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool := fun R i =>
    decide (1 / 2 ≤ ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
      pFib R y * permTestTheta P (pbuf (eRF.symm (R, y)) i))
  have hjoint : IsProbDist (fun xy : Word P.M0 b.1 × Word P.N_buf b.1 => μ (eMB.symm xy)) :=
    ⟨fun _ => hμ.1 _, (Fintype.sum_equiv eMB.symm _ _ (fun _ => rfl)).trans hμ.2⟩
  have hpx_prob : IsProbDist px := margLeft_isProbDist hjoint
  have hpx_rf : IsProbDist (fun Ry => px (eRF.symm Ry)) :=
    ⟨fun _ => hpx_prob.1 _, (Fintype.sum_equiv eRF.symm _ _ (fun _ => rfl)).trans hpx_prob.2⟩
  have hpRaw_prob : IsProbDist pRaw := margLeft_isProbDist hpx_rf
  have hpFib_prob : ∀ R, IsProbDist (pFib R) := fun R => by
    by_cases hR : pRaw R = 0
    · simp only [pFib, hR, ↓reduceIte]; exact isProbDist_dirac_step _
    · simp only [pFib, hR, ↓reduceIte]; exact condProb_isProbDist hpx_rf hR
  let K_bound : ℝ := (2 : ℝ) ^ ((b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s)
  have hK_pos : 0 < K_bound := Real.rpow_pos_of_pos (by norm_num) _
  have hlogK : log2 K_bound = (b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s := by
    unfold log2 K_bound; rw [Real.log_rpow (by norm_num)]; field [log_two_pos.ne']
  have heq62 := permTest_eq_6_2 T hD0 hD1 hr0 hrt1 hrt2 b (ι := Unit) (fun _ => (1 : ℝ))
    ⟨fun _ => zero_le_one, by simp⟩ (fun _ => μ) (fun _ => hμ) (fun _ => l) (fun _ => hl)
    (D_lim := (D : ℝ)) (K_bound := K_bound) hK_pos
    (by rw [Finset.univ_unique, Finset.sum_singleton, one_mul]; exact hcost)
    (by rw [Finset.univ_unique, Finset.sum_singleton, one_mul, hlogK]; exact hs_eq.symm.le)
  dsimp only at heq62
  have hs_tot_eq : log2 K_bound - (b.1 : ℝ) * (rt : ℝ) +
      (b.1 : ℝ) * (P.denom : ℝ) * ((D : ℝ) - (D : ℝ)) = (b.1 : ℝ) * s := by rw [hlogK]; ring
  rw [hs_tot_eq] at heq62
  have heq62_m := heq62.2.2.2.2
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul] at heq62_m
  let gammaCorr : ℝ := ∑ x : Word P.M0 b.1, px x *
    ((∑ i : Fin b.1, shannonEntropy (pbuf x i)) -
      shannonEntropy (condProb (fun xy => μ (eMB.symm xy)) x))
  let gammaBuf : ℝ := ∑ x : Word P.M0 b.1, px x * ∑ i : Fin b.1, permTestJp P (pbuf x i)
  have hgc_nn : 0 ≤ gammaCorr := (heq62.2.1 Unit.unit).1
  have hgb_nn : 0 ≤ gammaBuf := (heq62.2.1 Unit.unit).2
  have hraw_nn : 0 ≤ (b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw :=
    heq62.2.2.1 Unit.unit
  have hslack_nn : 0 ≤ ∑ R, pRaw R * expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
      (permTestStepSlack P b.1 (S_mask R)) :=
    Finset.sum_nonneg (fun R _ => mul_nonneg (hpRaw_prob.1 R) (heq62.2.2.2.1 Unit.unit R))
  have heq62_m' : (gammaCorr + gammaBuf) +
      ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw) +
      ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
        (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
          (permTestStepSlack P b.1 (S_mask R)) +
         (1 / 4 : ℝ) * ∑ i : Fin b.1, ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
           pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
             (if S_mask R i then (1 : ℝ) else 0)|) ≤ (b.1 : ℝ) * s := heq62_m
  have hsplit_main : ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
      (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
        (permTestStepSlack P b.1 (S_mask R)) +
      (1 / 4 : ℝ) * ∑ i : Fin b.1, ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
        pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
          (if S_mask R i then (1 : ℝ) else 0)|) =
      (∑ R, pRaw R * expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
        (permTestStepSlack P b.1 (S_mask R))) +
      (1 / 4 : ℝ) * ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * ∑ i : Fin b.1,
        ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
          pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
            (if S_mask R i then (1 : ℝ) else 0)| := by
    have hpt_add : ∀ R : Fin b.1 → Fin 4 → Fin P.q,
        pRaw R * (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
          (permTestStepSlack P b.1 (S_mask R)) +
        (1 / 4 : ℝ) * ∑ i : Fin b.1, ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
          pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
            (if S_mask R i then (1 : ℝ) else 0)|) =
        pRaw R * expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
          (permTestStepSlack P b.1 (S_mask R)) +
        (1 / 4 : ℝ) * (pRaw R * ∑ i : Fin b.1,
          ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
            pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
              (if S_mask R i then (1 : ℝ) else 0)|) := fun R => by ring
    rw [Finset.sum_congr rfl (fun R _ => hpt_add R), Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdiff_nn : 0 ≤ ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * ∑ i : Fin b.1,
      ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
        pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
          (if S_mask R i then (1 : ℝ) else 0)| :=
    Finset.sum_nonneg (fun R _ => mul_nonneg (hpRaw_prob.1 R) (Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun y _ => mul_nonneg ((hpFib_prob R).1 y) (abs_nonneg _)))))
  have hraw_def_le : (b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw ≤ (b.1 : ℝ) * u ^ 2 := by
    have h1 : (b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw ≤ (b.1 : ℝ) * s := by
      have hsum_nn : 0 ≤ ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
          (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
            (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
            (permTestStepSlack P b.1 (S_mask R)) +
           (1 / 4 : ℝ) * ∑ i : Fin b.1, ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
             pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
               (if S_mask R i then (1 : ℝ) else 0)|) := by
        rw [hsplit_main]; linarith only [hslack_nn, hdiff_nn]
      linarith only [heq62_m', hgc_nn, hgb_nn, hsum_nn]
    exact le_trans h1 (mul_le_mul_of_nonneg_left hsu hb_pos.le)
  have hslack_le : (∑ R, pRaw R * expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
      (permTestStepSlack P b.1 (S_mask R))) ≤ (b.1 : ℝ) * u ^ 2 := by
    have h1 : (∑ R, pRaw R * expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
        (permTestStepSlack P b.1 (S_mask R))) ≤ (b.1 : ℝ) * s := by
      linarith only [heq62_m', hgc_nn, hgb_nn, hraw_nn, hsplit_main, hdiff_nn]
    exact le_trans h1 (mul_le_mul_of_nonneg_left hsu hb_pos.le)
  have htheta_diff_le : (∑ R, pRaw R * ∑ i, ∑ y, pFib R y *
      |permTestTheta P (pbuf (eRF.symm (R, y)) i) - (if S_mask R i then (1 : ℝ) else 0)|) ≤
      4 * ((b.1 : ℝ) * s) := by
    linarith only [heq62_m', hgc_nn, hgb_nn, hraw_nn, hslack_nn, hsplit_main]
  have heq63 := eq63_active_mass_bound T hD0 hD1 hr0 hrt1 hrt2 b hμ hl hcost hs_eq hu0 hu1 hsu
  have hraw_cpl := oneRole_raw_coupling_bound P b pRaw hpRaw_prob
  have hfib_cpl := oneRole_fib_coupling_and_H_bound P b pRaw hpRaw_prob pFib hpFib_prob S_mask
    hu0 hu1 hslack_le
  dsimp only at hraw_cpl hfib_cpl
  let γRaw : (Fin b.1 → Fin 4 → Fin P.q) × (Fin b.1 → Fin 4 → Fin P.q) → ℝ :=
    fun RR' => buildStepCoupling (b.1 * 4) (fun _ => Fin P.q) (fun _ => ⟨0, hq⟩)
      (fun v => pRaw ((rawSlotFlatEquiv P.q b.1).symm v))
      (fun _ => 1 / ((P.q ^ (b.1 * 4) : ℕ) : ℝ))
      (maxStepOp (fun _ : Fin (b.1 * 4) => Fin P.q))
      (rawSlotFlatEquiv P.q b.1 RR'.1, rawSlotFlatEquiv P.q b.1 RR'.2)
  let pIdealFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ := fun R y =>
    ∏ k : Fin (b.1 * (P.lSig + 1)), idealFibStepMarg P b.1 (S_mask R) (pFib R) k (y k)
  let γFib : (Fin b.1 → Fin 4 → Fin P.q) →
      ((∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
       (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ) := fun R =>
    buildStepCoupling (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib R) (pIdealFib R) (maxStepOp (stepAlpha P b.1))
  let SeedRaw := QRoleSeedRaw P b
  let : Fintype SeedRaw := fintypeQRoleSeedRaw P b
  let : Fintype (QRolePosChoice P) := fintypeQRolePosChoice P
  let pSeedRaw : SeedRaw → ℝ := fun f =>
    ∏ R_id : Fin b.1 → Fin 4 → Fin P.q, condRightDist γRaw R_id (f R_id)
  have hcondRaw := condRightDist_props hraw_cpl.1
  have hpSeedRaw : IsProbDist pSeedRaw :=
    prod_pi_isProbDist (fun _ => Fin b.1 → Fin 4 → Fin P.q) (fun R_id => condRightDist γRaw R_id)
      (fun R_id => hcondRaw.1 R_id)
  let uRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ := fun _ => 1 / ((P.q ^ (b.1 * 4) : ℕ) : ℝ)
  have huRaw_prob : IsProbDist uRaw := ⟨fun _ => by positivity, by
    dsimp [uRaw]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← pow_mul, mul_comm 4 b.1, mul_one_div, div_self (by positivity)]⟩
  let Ω1 := SeedRaw × Word P.M0 b.1
  let γ_1role : Word P.M0 b.1 × Ω1 → ℝ := fun (x_tr, (f, y_id)) =>
    let R_tr := (eRF x_tr).1; let y_fib_tr := (eRF x_tr).2
    let R_id := (eRF y_id).1; let y_fib_id := (eRF y_id).2
    if R_tr = f R_id then uRaw R_id * pSeedRaw f * γFib (f R_id) (y_fib_tr, y_fib_id)
    else 0
  have hγ1_m := qRole_forced_hγ1_marg P b px hpx_prob pRaw (fun _ => rfl) pFib pIdealFib
    (fun _ => rfl) γRaw uRaw huRaw_prob ⟨hraw_cpl.1, hraw_cpl.2.1, hraw_cpl.2.2.1⟩ γFib
    hfib_cpl.1 pSeedRaw hpSeedRaw (fun _ => rfl) hcondRaw γ_1role (fun _ _ _ => rfl)
  have hγ1_prob : IsProbDist γ_1role := hγ1_m.1
  have hγ1_left : margLeft γ_1role = px := hγ1_m.2.1
  have hγ1_right : ∀ f y_id, margRight γ_1role (f, y_id) =
      uRaw (eRF y_id).1 * pSeedRaw f * pIdealFib (f (eRF y_id).1) (eRF y_id).2 := hγ1_m.2.2
  have hγ1_edits : ∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
      ∑ i : Fin b.1, (if xy.1 i ≠ xy.2.2 i then (1 : ℝ) else 0) ≤
      (b.1 : ℝ) * ((P.lSig : ℝ) + 8) * u := by
    have hγ1_prob' : IsProbDist γ_1role := qRole_isProbDist_fintype_congr _ _ hγ1_prob
    have hbd := qRole_1role_edits_bound P b pRaw pFib pIdealFib hpFib_prob γRaw uRaw γFib
      pSeedRaw γ_1role hu0 hraw_def_le
      ⟨hraw_cpl.1, hraw_cpl.2.1, funext hraw_cpl.2.2.1, hraw_cpl.2.2.2⟩
      (fun R => (hfib_cpl.1 R).2.1) (fun R => (hfib_cpl.1 R).2.2.1)
      (fun R => (hfib_cpl.1 R).2.2.2) hfib_cpl.2.1
      (fun R_id R_tr => (qRole_fintype_sum_inst_congr _ Pi.instFintype _).trans
        (prod_pi_eval_marginal (fun _ => Fin b.1 → Fin 4 → Fin P.q)
          (fun R' => condRightDist γRaw R') (fun R' => hcondRaw.1 R') R_id R_tr))
      hγ1_prob' (fun _ _ _ => ite_congr rfl (fun _ => rfl) (fun _ => rfl))
    exact le_of_eq_of_le (qRole_fintype_sum_inst_congr _ _ _) hbd
  have hγ1_mask := qRole_forced_hγ1_mask P b hb_pos hsu1 pbuf pRaw pFib pIdealFib S_mask
    htheta_diff_le γRaw uRaw ⟨hraw_cpl.1, hraw_cpl.2.1, hraw_cpl.2.2.1⟩ γFib hfib_cpl.1 pSeedRaw
    (fun _ => rfl) hcondRaw γ_1role (fun _ _ _ => rfl)
  let fibPosMarg : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 →
      ((Fin P.lSig → Fin P.q) × Fin P.T_tag) → ℝ := fun R_tr i st =>
    (∏ ℓ : Fin P.lSig, if S_mask R_tr i then
        gibbsSigCenterProb P ℓ (stepDetCenter P b.1 (S_mask R_tr) (pFib R_tr)
          (prodStepEquiv P b.1 (i, ℓ.castSucc))) (st.1 ℓ)
      else 1 / (P.q : ℝ)) * (1 / (P.T_tag : ℝ))
  have hfib_p := qRole_forced_hpIdeal_pos_eq P b hqR pFib pIdealFib S_mask (fun _ _ => rfl)
    fibPosMarg (fun _ _ _ => rfl)
  have hfibPos_prob := hfib_p.1
  have hpIdeal_pos_eq := hfib_p.2
  let p_mask : Fin b.1 → ℝ := fun i =>
    ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * (if S_mask R i then (1 : ℝ) else 0)
  have hp_mask_bnd : ∀ i, 0 ≤ p_mask i ∧ p_mask i ≤ 1 := fun i => by
    refine ⟨Finset.sum_nonneg (fun R _ => mul_nonneg (hpRaw_prob.1 R) (by split_ifs <;> norm_num)),
      ?_⟩
    calc
      p_mask i ≤ ∑ R, pRaw R * 1 := Finset.sum_le_sum (fun R _ =>
        mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hpRaw_prob.1 R))
      _ = 1 := by rw [Finset.sum_congr rfl (fun _ _ => mul_one _), hpRaw_prob.2]
  have hH_px : shannonEntropy px =
      shannonEntropy pRaw + ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * shannonEntropy (pFib R) := by
    have h1 : shannonEntropy (fun Ry => px (eRF.symm Ry)) = shannonEntropy px :=
      shannonEntropy_equiv_invariant eRF.symm px
    rw [← h1, entropy_chain_rule hpx_rf]
    congr 1; refine Finset.sum_congr rfl (fun R _ => ?_)
    have hpR : margLeft (fun Ry => px (eRF.symm Ry)) R = pRaw R := rfl
    rw [hpR]
    by_cases hR : pRaw R = 0
    · simp only [hR, zero_mul]
    · dsimp only [pFib]; simp only [hR, ↓reduceIte]
  have hp_mask_var : ∑ i : Fin b.1, p_mask i * (1 - p_mask i) ≤
      (b.1 : ℝ) * (permTestE0 P : ℝ) * u :=
    permTest_extract_mask_var T hD0 hD1 hr0 hrt1 hrt2 b hμ hl hcost s u hu0 hsu1 hs_eq
      pRaw hpRaw_prob pFib S_mask hraw_nn hH_px γRaw hraw_cpl pIdealFib γFib hfib_cpl
      pSeedRaw hcondRaw hpSeedRaw uRaw (fun _ => rfl) γ_1role hγ1_prob hγ1_left hγ1_right
      hγ1_edits (fun _ _ _ => rfl) hγ1_mask fibPosMarg hfibPos_prob (fun _ _ _ => rfl)
      hpIdeal_pos_eq p_mask (fun _ => rfl) (fun _ => rfl)
  let A_set : Finset (Fin b.1) := Finset.univ.filter (fun i => 1 / 2 ≤ p_mask i)
  have hA_info := qRole_forced_hc_le_A P b hb_pos hD1_pos hrt1 c rfl hc_pos hu_u0 pRaw S_mask
    heq63.2 p_mask (fun _ => rfl) hp_mask_bnd hp_mask_var
  have hA_err := hA_info.1
  have hAc_err := hA_info.2.1
  have hc_le_A := hA_info.2.2.1
  have hA_pos := hA_info.2.2.2
  let n_len : ℕ := A_set.card
  let eA : Fin n_len ≃ A_set := (Fintype.equivFinOfCardEq (Fintype.card_coe A_set)).symm
  let M := qRoleForcedModel T P b hq pFib S_mask pSeedRaw hpSeedRaw uRaw huRaw_prob A_set n_len eA
  refine ⟨n_len, hA_pos, hc_le_A, M, fun J hJ => ?_⟩
  let κ_J := QRoleKappaJ P b n_len
  let : Nonempty κ_J := ⟨⟨fun _ _ _ => ⟨0, hq⟩,
    fun _ => (id, fun _ _ => ⟨0, hq⟩), fun _ => (qRoleEtaDef P, qRoleFreeDef P hq)⟩⟩
  let posProbJ := qRolePosProbJ P b hq S_mask fibPosMarg A_set n_len eA J
  have hposProbJ : ∀ Rq sq i, IsProbDist (posProbJ Rq sq i) := fun Rq sq i => by
    let R_tr : Fin P.q → Fin b.1 → Fin 4 → Fin P.q :=
      fun r => (sq r).1 (qRoleSplice P b n_len A_set eA (Rq r) (sq r).2)
    have hp1 : IsProbDist (probeNoiseProb P) :=
      (probeNoiseProb_props P (fun _ _ => ⟨0, hq⟩) (fun _ _ => ⟨0, hq⟩)).1
    refine ⟨fun pc => ?_, ?_⟩
    · dsimp [posProbJ, qRolePosProbJ]
      by_cases hc : (i ∈ A_set ∧ ∀ r, S_mask (R_tr r) i = true) ∧ J Rq ≠ 0
      · rw [qRole_ite_true_eq _ _ hc]
        exact mul_nonneg (hp1.1 pc.1) (by split_ifs <;> norm_num)
      · rw [qRole_ite_false_eq _ _ hc]
        exact mul_nonneg (by split_ifs <;> norm_num)
          (Finset.prod_nonneg (fun r _ => (hfibPos_prob _ i).1 _))
    · dsimp [posProbJ, qRolePosProbJ]
      let instPC : Fintype (ProbeNoiseSpace P ×
          (Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag)) := inferInstance
      have hprod_pc : (∑ pc : QRolePosChoice P,
          if (i ∈ A_set ∧ ∀ r, S_mask (R_tr r) i = true) ∧ J Rq ≠ 0
          then probeNoiseProb P pc.1 * (if pc.2 = qRoleFreeDef P hq then 1 else 0)
          else (if pc.1 = qRoleEtaDef P then 1 else 0) *
            ∏ r : Fin P.q, fibPosMarg (R_tr r) i (pc.2 r)) =
          ∑ η : ProbeNoiseSpace P, ∑ f : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag,
            if (i ∈ A_set ∧ ∀ r, S_mask (R_tr r) i = true) ∧ J Rq ≠ 0
            then probeNoiseProb P η * (if f = qRoleFreeDef P hq then 1 else 0)
            else (if η = qRoleEtaDef P then 1 else 0) *
              ∏ r : Fin P.q, fibPosMarg (R_tr r) i (f r) :=
        (qRole_fintype_sum_inst_congr _ instPC _).trans (Fintype.sum_prod_type _)
      rw [hprod_pc]
      by_cases hc : (i ∈ A_set ∧ ∀ r, S_mask (R_tr r) i = true) ∧ J Rq ≠ 0
      · have hrew : ∀ η : ProbeNoiseSpace P,
            (∑ f : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag,
              if (i ∈ A_set ∧ ∀ r, S_mask (R_tr r) i = true) ∧ J Rq ≠ 0
              then probeNoiseProb P η * (if f = qRoleFreeDef P hq then 1 else 0)
              else (if η = qRoleEtaDef P then 1 else 0) *
                ∏ r : Fin P.q, fibPosMarg (R_tr r) i (f r)) =
            probeNoiseProb P η := fun η => by
          rw [Finset.sum_congr rfl (fun f _ => qRole_ite_true_eq _ _ hc)]
          rw [← Finset.mul_sum, Finset.sum_ite_eq']
          rw [qRole_ite_true_eq _ _ (Finset.mem_univ _), mul_one]
        rw [Finset.sum_congr rfl (fun η _ => hrew η)]
        exact hp1.2
      · have hprod : ∑ f : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag,
            ∏ r : Fin P.q, fibPosMarg (R_tr r) i (f r) = 1 :=
          (prod_pi_isProbDist (fun _ => (Fin P.lSig → Fin P.q) × Fin P.T_tag)
            (fun r => fibPosMarg (R_tr r) i) (fun r => hfibPos_prob _ i)).2
        have hrew : ∀ η : ProbeNoiseSpace P,
            (∑ f : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag,
              if (i ∈ A_set ∧ ∀ r, S_mask (R_tr r) i = true) ∧ J Rq ≠ 0
              then probeNoiseProb P η * (if f = qRoleFreeDef P hq then 1 else 0)
              else (if η = qRoleEtaDef P then 1 else 0) *
                ∏ r : Fin P.q, fibPosMarg (R_tr r) i (f r)) =
            (if η = qRoleEtaDef P then 1 else 0) := fun η => by
          rw [Finset.sum_congr rfl (fun f _ => qRole_ite_false_eq _ _ hc)]
          rw [← Finset.mul_sum, hprod, mul_one]
        rw [Finset.sum_congr rfl (fun η _ => hrew η), Finset.sum_ite_eq']
        exact qRole_ite_true_eq _ _ (Finset.mem_univ _)
  let pJ := qRolePJ P b hq S_mask pSeedRaw uRaw fibPosMarg A_set n_len eA J
  have hpJ : IsProbDist pJ := by
    refine ⟨fun ⟨Rq, sq, pv⟩ => mul_nonneg (mul_nonneg (hJ.1.1 Rq)
        (Finset.prod_nonneg (fun r _ => mul_nonneg (hpSeedRaw.1 (sq r).1) (huRaw_prob.1 (sq r).2))))
        (Finset.prod_nonneg (fun i _ => (hposProbJ Rq sq i).1 _)), ?_⟩
    let instKJ : Fintype ((Fin P.q → Fin n_len → Fin 4 → Fin P.q) ×
        ((Fin P.q → M.Seed) × (Fin b.1 → QRolePosChoice P))) := inferInstance
    rw [show (∑ α : κ_J, pJ α) =
        ∑ Rq : Fin P.q → Fin n_len → Fin 4 → Fin P.q,
          ∑ x : (Fin P.q → M.Seed) × (Fin b.1 → QRolePosChoice P), pJ ⟨Rq, x.1, x.2⟩ from
      (qRole_fintype_sum_inst_congr _ instKJ _).trans (Fintype.sum_prod_type _)]
    have h1 : ∀ Rq, (∑ x : (Fin P.q → M.Seed) × (Fin b.1 → QRolePosChoice P),
        pJ ⟨Rq, x.1, x.2⟩) = J Rq := fun Rq => by
      rw [Fintype.sum_prod_type]; dsimp only
      have h2 : ∀ sq, (∑ pv : Fin b.1 → QRolePosChoice P, pJ ⟨Rq, sq, pv⟩) =
          J Rq * ∏ r : Fin P.q, M.pSeed (sq r) := fun sq => by
        dsimp [pJ, qRolePJ, M, qRoleForcedModel]; rw [← Finset.mul_sum]
        rw [(prod_pi_isProbDist _ (posProbJ Rq sq) (hposProbJ Rq sq)).2, mul_one]
      refine (Finset.sum_congr rfl (fun sq _ =>
        (qRole_fintype_sum_inst_congr _ _ _).trans (h2 sq))).trans ?_
      refine (Finset.mul_sum Finset.univ (fun sq : Fin P.q → M.Seed =>
        ∏ r : Fin P.q, M.pSeed (sq r)) (J Rq)).symm.trans ?_
      exact (congrArg (J Rq * ·) ((qRole_fintype_sum_inst_congr _ Pi.instFintype _).trans
        (prod_pi_isProbDist _ (fun _ => M.pSeed) (fun _ => M.hpSeed)).2)).trans (mul_one _)
    rw [Finset.sum_congr rfl (fun Rq _ => h1 Rq), hJ.1.2]
  let projJ := qRoleProjJ P b pFib S_mask A_set n_len eA J
  have hmarg_J := qRole_forced_hmarg_J P b hq hqR pFib pIdealFib S_mask pSeedRaw hpSeedRaw
    uRaw (fun _ => rfl) huRaw_prob γ_1role hγ1_right fibPosMarg hfibPos_prob (fun _ _ _ => rfl)
    hpIdeal_pos_eq A_set n_len eA J hJ
  have hq61_J := qRole_lift_eq61_ensemble T hD0 hD1 hr0 hrt1 hrt2 b hμ hl hcost hs_eq
    (fun fy => fy.2) (fun fy => S_mask (fy.1 (eRF fy.2).1)) γ_1role hγ1_prob hγ1_left
    pJ hpJ projJ hmarg_J
  dsimp only at hq61_J
  have hprobe_J_ge := qRole_forced_hprobe_J_ge T P hm hn hr hq hqR b hD1_bnd.2.2.2.2.2.2.1 pFib
    S_mask pSeedRaw hpSeedRaw uRaw huRaw_prob γ_1role hγ1_prob A_set n_len eA J hJ
  have hmask_J_r := qRole_forced_mask_J_r P b hq pRaw pFib pIdealFib S_mask γRaw hraw_cpl
    γFib hfib_cpl pSeedRaw (fun _ => rfl) hcondRaw uRaw (fun _ => rfl) γ_1role (fun _ _ _ => rfl)
    fibPosMarg p_mask (fun _ => rfl) A_set n_len eA J hmarg_J
  have hSbar_J_sum := qRole_forced_hSbar_J_sum P b hq hqR pRaw pFib S_mask pSeedRaw uRaw
    fibPosMarg p_mask (fun _ => rfl) A_set n_len eA J hmask_J_r
  have herr_J_sum := qRole_forced_herr_J_sum P b hq pFib S_mask pSeedRaw uRaw γ_1role hγ1_prob
    hγ1_edits fibPosMarg A_set n_len eA J hpJ hmarg_J
  have hAc_bound := qRole_forced_hAc_bound P b hq hqR S_mask pSeedRaw uRaw fibPosMarg p_mask
    A_set n_len eA J hpJ hAc_err hmask_J_r
  have hprobe_J_upper := qRole_forced_hprobe_J_upper T P b hb_pos hq hu0 hsu1 px pbuf pRaw pFib
    S_mask hraw_nn hH_px hfib_cpl.2.2 pSeedRaw uRaw γ_1role hγ1_mask fibPosMarg A_set n_len eA J
    hpJ hq61_J hprobe_J_ge hSbar_J_sum herr_J_sum hAc_bound
  have hfail_A := qRole_forced_hfail_A P b hq hqR S_mask pSeedRaw hpSeedRaw uRaw huRaw_prob
    fibPosMarg p_mask A_set n_len eA J hJ hposProbJ hA_err hmask_J_r
  have heq44_le := qRole_forced_heq44_le T P b hm hn hr hq hD1_bnd.2.2.2.2.1 pFib S_mask pSeedRaw
    hpSeedRaw uRaw huRaw_prob fibPosMarg A_set n_len eA J hJ hposProbJ
  have hE2_eq : (permTestE2 P : ℝ) = (permTestE0 P : ℝ) * (1 + 8 * (P.B : ℝ) +
      4 * (P.B : ℝ) * (P.q : ℝ)) := by
    unfold permTestE2; push_cast; ring
  have hb_le : (b.1 : ℝ) ≤ (n_len : ℝ) / c := (le_div_iff₀ hc_pos).mpr (by linarith only [hc_le_A])
  have hE2_nn : 0 ≤ (permTestE2 P : ℝ) := Nat.cast_nonneg _
  have hE2_mul : (permTestE2 P : ℝ) * (b.1 : ℝ) * u ≤ (n_len : ℝ) * ((permTestE2 P : ℝ) / c) *
      u := by
    have h1 := mul_le_mul_of_nonneg_left hb_le hE2_nn
    have h2 := mul_le_mul_of_nonneg_right h1 hu0.le
    have hrew1 : (permTestE2 P : ℝ) * ((n_len : ℝ) / c) * u = (n_len : ℝ) * ((permTestE2 P : ℝ) /
        c) * u := by ring
    linarith only [h2, hrew1]
  have hB_nn : (0 : ℝ) ≤ (P.B : ℝ) := Nat.cast_nonneg _
  have hE0_nn : (0 : ℝ) ≤ (permTestE0 P : ℝ) := Nat.cast_nonneg _
  have h4_le_8 : 2 * (P.B : ℝ) * (2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u)) ≤
      8 * (P.B : ℝ) * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u) := by
    linarith only [mul_nonneg hB_nn (mul_nonneg (mul_nonneg hb_pos.le hE0_nn) hu0.le)]
  have hfin : probeEq44LHS T P n_len M J ≤ (permTestE2 P : ℝ) * (b.1 : ℝ) * u := by
    dsimp only [M, qRoleForcedModel] at heq44_le
    have hcomb : probeEq44LHS T P n_len M J ≤
        ((b.1 : ℝ) * (permTestE0 P : ℝ) * u +
          2 * (P.B : ℝ) * (2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u))) +
        4 * (P.B : ℝ) * (P.q : ℝ) * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u) :=
      le_trans heq44_le (add_le_add hprobe_J_upper hfail_A)
    rw [hE2_eq]
    have hrew : (permTestE0 P : ℝ) * (1 + 8 * (P.B : ℝ) +
        4 * (P.B : ℝ) * (P.q : ℝ)) * (b.1 : ℝ) * u =
        ((b.1 : ℝ) * (permTestE0 P : ℝ) * u +
          8 * (P.B : ℝ) * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u)) +
        4 * (P.B : ℝ) * (P.q : ℝ) * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u) := by ring
    linarith only [hcomb, h4_le_8, hrew]
  exact le_trans hfin hE2_mul

end QRoleAndExtraction

end UMT2
