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
# UMT-2 Chapter 4 Part 3A: Finite Information Inequalities & One-Coord Domination
-/

@[expose] public section

namespace UMT2

open scoped BigOperators

section InfoAndDomination

/-! ### Finite Probability Toolkit & Pinsker's Inequality (`2 * TV^2 ≤ D_KL`) -/

/-- Total variation distance `‖p - q‖_TV = (1/2) ∑ |p x - q x|`. -/
noncomputable def tvDist {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |p x - q x|

lemma tvDist_nonneg {α : Type*} [Fintype α] (p q : α → ℝ) : 0 ≤ tvDist p q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

lemma tvDist_symm {α : Type*} [Fintype α] (p q : α → ℝ) : tvDist p q = tvDist q p := by
  unfold tvDist
  congr 1
  refine Finset.sum_congr rfl (fun x _ => abs_sub_comm _ _)

lemma tvDist_triangle {α : Type*} [Fintype α] (p q r : α → ℝ) :
    tvDist p r ≤ tvDist p q + tvDist q r := by
  unfold tvDist
  have hle : ∑ x : α, |p x - r x| ≤ ∑ x : α, (|p x - q x| + |q x - r x|) :=
    Finset.sum_le_sum (fun x _ => abs_sub_le (p x) (q x) (r x))
  rw [Finset.sum_add_distrib] at hle
  linarith

lemma tvDist_pos_sum_eq {α : Type*} [Fintype α] [DecidableEq α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    let S := Finset.univ.filter (fun x : α => q x ≤ p x)
    tvDist p q = ∑ x ∈ S, (p x - q x) ∧ tvDist p q = ∑ x ∈ Sᶜ, (q x - p x) := by
  classical
  intro S
  have hzero : ∑ x : α, (p x - q x) = 0 := by
    rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self]
  have hsplit : (∑ x ∈ S, (p x - q x)) + (∑ x ∈ Sᶜ, (p x - q x)) = 0 := by
    rw [Finset.sum_add_sum_compl, hzero]
  have heq : ∑ x ∈ S, (p x - q x) = ∑ x ∈ Sᶜ, (q x - p x) := by
    have hc : ∑ x ∈ Sᶜ, (q x - p x) = - ∑ x ∈ Sᶜ, (p x - q x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun x _ => by ring)
    linarith
  have habs_split : ∑ x : α, |p x - q x| =
      (∑ x ∈ S, |p x - q x|) + ∑ x ∈ Sᶜ, |p x - q x| :=
    (Finset.sum_add_sum_compl S (fun x => |p x - q x|)).symm
  have hS : ∑ x ∈ S, |p x - q x| = ∑ x ∈ S, (p x - q x) := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hx' : q x ≤ p x := (Finset.mem_filter.mp hx).2
    exact abs_of_nonneg (sub_nonneg.mpr hx')
  have hSc : ∑ x ∈ Sᶜ, |p x - q x| = ∑ x ∈ Sᶜ, (q x - p x) := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hx' : ¬ q x ≤ p x := by
      intro hle
      exact (Finset.mem_compl.mp hx) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hle⟩)
    rw [abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hx')))
  have htv : tvDist p q = ∑ x ∈ S, (p x - q x) := by
    unfold tvDist
    rw [habs_split, hS, hSc, ← heq]
    ring
  exact ⟨htv, htv.trans heq⟩

private lemma kl_subset_jensen {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hac : ∀ x, p x ≠ 0 → 0 < q x)
    (T : Finset α) :
    let a := ∑ x ∈ T, p x
    let b := ∑ x ∈ T, q x
    (if a = 0 then (0 : ℝ) else a * Real.log (a / b)) ≤
      ∑ x ∈ T, (if p x = 0 then 0 else p x * Real.log (p x / q x)) := by
  intro a b
  have ha_nn : 0 ≤ a := Finset.sum_nonneg (fun x _ => hp.1 x)
  have hb_nn : 0 ≤ b := Finset.sum_nonneg (fun x _ => hq.1 x)
  by_cases ha0 : a = 0
  · simp only [ha0, ↓reduceIte]
    refine Finset.sum_nonneg (fun x hx => ?_)
    have hpx0 : p x = 0 := by
      by_contra hne
      have hpos : 0 < p x := lt_of_le_of_ne (hp.1 x) (Ne.symm hne)
      have hle : p x ≤ ∑ y ∈ T, p y :=
        Finset.single_le_sum (fun y _ => hp.1 y) hx
      linarith
    simp [hpx0]
  · simp only [ha0, ↓reduceIte]
    have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
    have hex_pos : ∃ x ∈ T, 0 < p x := by
      by_contra hnone
      have h0 : ∀ x ∈ T, p x = 0 := fun x hx =>
        le_antisymm (le_of_not_gt (fun hgt => hnone ⟨x, hx, hgt⟩)) (hp.1 x)
      exact ha0 (Finset.sum_eq_zero h0)
    obtain ⟨x0, hx0T, hx0_pos⟩ := hex_pos
    have hqx0_pos : 0 < q x0 := hac x0 hx0_pos.ne'
    have hb_pos : 0 < b := lt_of_lt_of_le hqx0_pos
      (Finset.single_le_sum (fun y _ => hq.1 y) hx0T)
    let w : α → ℝ := fun x => q x / b
    let z : α → ℝ := fun x => if q x = 0 then 0 else p x / q x
    have hw_nn : ∀ x ∈ T, 0 ≤ w x := fun x _ => div_nonneg (hq.1 x) hb_pos.le
    have hw_sum : ∑ x ∈ T, w x = 1 := by
      dsimp [w]
      rw [← finset_sum_div]
      exact div_self hb_pos.ne'
    have hz_mem : ∀ x ∈ T, z x ∈ Set.Ici (0 : ℝ) := by
      intro x _
      dsimp [z]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (hp.1 x) (hq.1 x)
    have hj := Real.convexOn_mul_log.map_sum_le hw_nn hw_sum hz_mem
    have hwz_sum : ∑ x ∈ T, w x • z x = a / b := by
      calc
        ∑ x ∈ T, w x • z x
            = ∑ x ∈ T, p x / b := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              dsimp [w, z, smul_eq_mul]
              by_cases hqx : q x = 0
              · have hpx0 : p x = 0 := by
                  by_contra hne
                  exact (hac x hne).ne' hqx
                simp [hqx, hpx0]
              · simp [hqx]
        _ = a / b := by rw [← finset_sum_div]
    rw [hwz_sum] at hj
    have hrhs_eq : ∑ x ∈ T, w x • (z x * Real.log (z x)) =
        (∑ x ∈ T, if p x = 0 then 0 else p x * Real.log (p x / q x)) / b := by
      rw [finset_sum_div]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      dsimp [w, z, smul_eq_mul]
      by_cases hqx : q x = 0
      · have hpx0 : p x = 0 := by
          by_contra hne
          exact (hac x hne).ne' hqx
        simp [hqx, hpx0]
      · by_cases hpx : p x = 0
        · simp [hqx, hpx]
        · simp only [hqx, ↓reduceIte, hpx]
          field_simp [hqx, hb_pos.ne']
    rw [hrhs_eq, le_div_iff₀ hb_pos] at hj
    calc
      a * Real.log (a / b) = ((a / b) * Real.log (a / b)) * b := by
          field_simp [hb_pos.ne']
      _ ≤ _ := hj

private lemma binary_pinsker_one (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1) :
    2 * (1 - b) ^ 2 ≤ -Real.log b := by
  let f : ℝ → ℝ := fun t => -Real.log t - 2 * (1 - t) ^ 2
  have hcont : ContinuousOn f (Set.Ioc 0 1) := by
    refine ContinuousOn.sub ?_ ?_
    · exact ContinuousOn.neg (Real.continuousOn_log.mono (fun x hx => hx.1.ne'))
    · exact (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousOn
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ioc 0 1)) := by
    rw [interior_Ioc]
    intro t ht
    have ht_pos : 0 < t := ht.1
    have hd1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
    have hd2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (2 * (1 - t) * (-1)) t := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
        ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_deriv (by ring)
      exact (hsub.fun_pow 2).congr_deriv (by ring)
    exact (hd1.fun_neg.fun_sub (hd2.const_mul 2)).differentiableAt.differentiableWithinAt
  have hnonpos : ∀ t ∈ interior (Set.Ioc 0 1), deriv f t ≤ 0 := by
    rw [interior_Ioc]
    intro t ht
    have ht_pos : 0 < t := ht.1
    have hd1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
    have hd2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (2 * (1 - t) * (-1)) t := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
        ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_deriv (by ring)
      exact (hsub.fun_pow 2).congr_deriv (by ring)
    have hdf : HasDerivAt f (-t⁻¹ - 2 * (2 * (1 - t) * (-1))) t :=
      hd1.fun_neg.fun_sub (hd2.const_mul 2)
    rw [hdf.deriv]
    have hEq : -t⁻¹ - 2 * (2 * (1 - t) * (-1)) = -((1 - 2 * t) ^ 2) / t := by
      field [ht_pos.ne']
    rw [hEq]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ht_pos.le
  have hant := antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) hcont hdiff hnonpos
  have hfa : f 1 ≤ f b := hant ⟨hb0, hb1⟩ ⟨zero_lt_one, le_rfl⟩ hb1
  dsimp [f] at hfa
  simp only [Real.log_one, neg_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero] at hfa
  linarith

private lemma binary_pinsker_interior (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hba : b ≤ a) :
    2 * (a - b) ^ 2 ≤ a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) := by
  let f : ℝ → ℝ := fun t =>
    a * (Real.log a - Real.log t) + (1 - a) * (Real.log (1 - a) - Real.log (1 - t)) -
      2 * (a - t) ^ 2
  have hcont : ContinuousOn f (Set.Ioc 0 a) := by
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_
    · refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub continuousOn_const ?_)
      exact Real.continuousOn_log.mono (fun t ht => ht.1.ne')
    · refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub continuousOn_const ?_)
      refine Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn ?_
      intro t ht
      exact ne_of_gt (by linarith [ht.2, ha1] : 0 < 1 - t)
    · exact (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousOn
  have hdiff_pt : ∀ t ∈ Set.Ioo 0 a,
      HasDerivAt f (-(a * t⁻¹) + (1 - a) * (1 - t)⁻¹ + 4 * (a - t)) t := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have h1mt_pos : 0 < 1 - t := by linarith [ht.2, ha1]
    have hd1 : HasDerivAt (fun x => Real.log a - Real.log x) (-t⁻¹) t :=
      ((Real.hasDerivAt_log ht_pos.ne').const_sub (Real.log a)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x => Real.log (1 - a) - Real.log (1 - x)) ((1 - t)⁻¹) t := by
      have hsub : HasDerivAt (fun x => 1 - x) (-1) t :=
        ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_deriv (by ring)
      have hlog : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - t)) t :=
        hsub.log h1mt_pos.ne'
      have hneg := hlog.const_sub (Real.log (1 - a))
      refine hneg.congr_deriv ?_
      field [h1mt_pos.ne']
    have hd3 : HasDerivAt (fun x => 2 * (a - x) ^ 2) (-4 * (a - t)) t := by
      have hsub : HasDerivAt (fun x => a - x) (-1) t :=
        ((hasDerivAt_id t).const_sub a).congr_deriv (by ring)
      exact ((hsub.fun_pow 2).const_mul 2).congr_deriv (by ring)
    exact (((hd1.const_mul a).fun_add (hd2.const_mul (1 - a))).fun_sub hd3).congr_deriv (by ring)
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ioc 0 a)) := by
    rw [interior_Ioc]
    exact fun t ht => (hdiff_pt t ht).differentiableAt.differentiableWithinAt
  have hnonpos : ∀ t ∈ interior (Set.Ioc 0 a), deriv f t ≤ 0 := by
    rw [interior_Ioc]
    intro t ht
    rw [(hdiff_pt t ht).deriv]
    have ht_pos : 0 < t := ht.1
    have h1mt_pos : 0 < 1 - t := by linarith [ht.2, ha1]
    have hEq : -(a * t⁻¹) + (1 - a) * (1 - t)⁻¹ + 4 * (a - t) =
        -((a - t) * (1 - 2 * t) ^ 2) / (t * (1 - t)) := by
      field_simp [ht_pos.ne', h1mt_pos.ne']
      ring
    rw [hEq]
    refine div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ?_) (mul_pos ht_pos h1mt_pos).le
    exact mul_nonneg (sub_nonneg.mpr ht.2.le) (sq_nonneg _)
  have hant := antitoneOn_of_deriv_nonpos (convex_Ioc 0 a) hcont hdiff hnonpos
  have hfa : f a ≤ f b := hant ⟨hb0, hba⟩ ⟨ha0, le_rfl⟩ hba
  have hfa0 : f a = 0 := by dsimp [f]; ring
  have h1mb : 0 < 1 - b := by linarith
  have hfb_eq : f b = a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) -
      2 * (a - b) ^ 2 := by
    dsimp [f]
    rw [Real.log_div ha0.ne' hb0.ne', Real.log_div (by linarith : 1 - a ≠ 0) h1mb.ne']
  linarith

/-- Pinsker's inequality (in bits): `2 * TV(p, q)² ≤ D_KL(p ‖ q)`. -/
theorem klDiv_ge_two_sq_tv {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hac : ∀ x, p x ≠ 0 → 0 < q x) :
    2 * (tvDist p q) ^ 2 ≤ klDiv p q := by
  classical
  let S := Finset.univ.filter (fun x : α => q x ≤ p x)
  have htv := tvDist_pos_sum_eq hp hq
  change tvDist p q = ∑ x ∈ S, (p x - q x) ∧ tvDist p q = ∑ x ∈ Sᶜ, (q x - p x) at htv
  let a := ∑ x ∈ S, p x
  let b := ∑ x ∈ S, q x
  have h1ma : ∑ x ∈ Sᶜ, p x = 1 - a := by
    have hsum := Finset.sum_add_sum_compl S p
    rw [hp.2] at hsum
    linarith
  have h1mb : ∑ x ∈ Sᶜ, q x = 1 - b := by
    have hsum := Finset.sum_add_sum_compl S q
    rw [hq.2] at hsum
    linarith
  have ha0 : 0 ≤ a := Finset.sum_nonneg (fun x _ => hp.1 x)
  have ha1 : a ≤ 1 := by
    have := Finset.sum_nonneg (fun x _ => hp.1 x) (s := Sᶜ)
    linarith
  have hb0 : 0 ≤ b := Finset.sum_nonneg (fun x _ => hq.1 x)
  have hb1 : b ≤ 1 := by
    have := Finset.sum_nonneg (fun x _ => hq.1 x) (s := Sᶜ)
    linarith
  have hba : b ≤ a := by
    have hle : ∑ x ∈ S, q x ≤ ∑ x ∈ S, p x :=
      Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
    exact hle
  have htv_eq : tvDist p q = a - b := by
    rw [htv.1, Finset.sum_sub_distrib]
  have hj1 := kl_subset_jensen hp hq hac S
  have hj2 := kl_subset_jensen hp hq hac Sᶜ
  have hnat_sum : ∑ x : α, (if p x = 0 then 0 else p x * Real.log (p x / q x)) ≥
      (if a = 0 then (0 : ℝ) else a * Real.log (a / b)) +
      (if 1 - a = 0 then (0 : ℝ) else (1 - a) * Real.log ((1 - a) / (1 - b))) := by
    rw [← Finset.sum_add_sum_compl S (fun x => if p x = 0 then 0 else p x * Real.log (p x / q x))]
    dsimp at hj1 hj2
    rw [h1ma, h1mb] at hj2
    linarith
  have hbin : 2 * (a - b) ^ 2 ≤
      (if a = 0 then (0 : ℝ) else a * Real.log (a / b)) +
      (if 1 - a = 0 then (0 : ℝ) else (1 - a) * Real.log ((1 - a) / (1 - b))) := by
    by_cases ha_eq0 : a = 0
    · have hb_eq0 : b = 0 := le_antisymm (ha_eq0 ▸ hba) hb0
      simp [ha_eq0, hb_eq0]
    · by_cases ha_eq1 : a = 1
      · by_cases hb_eq0 : b = 0
        · exfalso
          have hqb : ∑ x ∈ S, q x = 0 := hb_eq0
          have hq0 : ∀ x ∈ S, q x = 0 := fun x hx =>
            le_antisymm (le_of_not_gt (fun hgt => by
              have hle : q x ≤ ∑ y ∈ S, q y := Finset.single_le_sum (fun y _ => hq.1 y) hx
              linarith)) (hq.1 x)
          have hp0 : ∀ x ∈ S, p x = 0 := fun x hx => by
            by_contra hne
            exact (hac x hne).ne' (hq0 x hx)
          have ha_zero : a = 0 := Finset.sum_eq_zero hp0
          exact ha_eq0 ha_zero
        · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb_eq0)
          simp only [ha_eq1, one_ne_zero, ↓reduceIte, sub_self, one_div, Real.log_inv, one_mul,
            add_zero]
          exact binary_pinsker_one b hb_pos hb1
      · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq0)
        have ha_lt1 : a < 1 := lt_of_le_of_ne ha1 ha_eq1
        by_cases hb_eq0 : b = 0
        · exfalso
          have hq0 : ∀ x ∈ S, q x = 0 := fun x hx =>
            le_antisymm (le_of_not_gt (fun hgt => by
              have hle : q x ≤ ∑ y ∈ S, q y := Finset.single_le_sum (fun y _ => hq.1 y) hx
              linarith)) (hq.1 x)
          have hp0 : ∀ x ∈ S, p x = 0 := fun x hx => by
            by_contra hne
            exact (hac x hne).ne' (hq0 x hx)
          exact ha_eq0 (Finset.sum_eq_zero hp0)
        · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb_eq0)
          have h1ma_ne : 1 - a ≠ 0 := by linarith
          simp only [ha_eq0, ↓reduceIte, h1ma_ne]
          exact binary_pinsker_interior a b ha_pos ha_lt1 hb_pos hba
  have hkl_eq : klDiv p q =
      (∑ x : α, if p x = 0 then 0 else p x * Real.log (p x / q x)) / Real.log 2 := by
    unfold klDiv log2
    rw [finset_sum_div]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs <;> simp [mul_div_assoc]
  have hnat_le : 2 * (tvDist p q) ^ 2 ≤
      ∑ x : α, (if p x = 0 then 0 else p x * Real.log (p x / q x)) := by
    rw [htv_eq]
    exact le_trans hbin hnat_sum
  have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hdiv_le : 2 * (tvDist p q) ^ 2 ≤
      (∑ x : α, (if p x = 0 then 0 else p x * Real.log (p x / q x))) / Real.log 2 := by
    calc
      2 * (tvDist p q) ^ 2
          ≤ (2 * (tvDist p q) ^ 2) / Real.log 2 := by
            refine le_div_self (by positivity) log_two_pos hlog2_lt1.le
      _ ≤ _ := div_le_div_of_nonneg_right hnat_le log_two_pos.le
  rwa [← hkl_eq] at hdiv_le

/-- Gibbs identity `H(p) - E_p c = log₂ Z - D_KL(p ‖ N)` for `N(x) = 2^(-c(x)) / Z`. -/
lemma klDiv_gibbs_eq {α : Type*} [Fintype α] [Nonempty α] (c : α → ℝ) {p : α → ℝ}
    (hp : IsProbDist p) :
    let Z : ℝ := ∑ x : α, (2 : ℝ) ^ (-c x)
    let N : α → ℝ := fun x => (2 : ℝ) ^ (-c x) / Z
    shannonEntropy p - ∑ x : α, p x * c x = log2 Z - klDiv p N := by
  intro Z N
  have hZ_pos : 0 < Z := by
    obtain ⟨x0⟩ := (inferInstance : Nonempty α)
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_two _)
      (Finset.single_le_sum (fun x _ => (Real.rpow_pos_of_pos zero_lt_two _).le)
        (Finset.mem_univ x0))
  unfold shannonEntropy klDiv
  have hsum : ∑ x : α, (if p x = 0 then 0 else p x * log2 (p x / N x)) =
      (∑ x : α, if p x = 0 then 0 else p x * log2 (p x)) +
      (∑ x : α, p x * c x) + log2 Z := by
    have hpt : ∀ x : α, (if p x = 0 then (0 : ℝ) else p x * log2 (p x / N x)) =
        (if p x = 0 then 0 else p x * log2 (p x)) + p x * c x + p x * log2 Z := by
      intro x
      by_cases hpx : p x = 0
      · simp [hpx]
      · simp only [hpx, ↓reduceIte]
        have hNx : N x = (2 : ℝ) ^ (-c x) / Z := rfl
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-c x) := Real.rpow_pos_of_pos zero_lt_two _
        have hlog : log2 (p x / N x) = log2 (p x) + c x + log2 Z := by
          unfold log2
          rw [hNx, div_div_eq_mul_div, Real.log_div (mul_pos (lt_of_le_of_ne (hp.1 x)
            (Ne.symm hpx)) hZ_pos).ne' h2pos.ne', Real.log_mul hpx hZ_pos.ne',
            Real.log_rpow zero_lt_two]
          have h2ne : Real.log 2 ≠ 0 := log_two_pos.ne'
          field_simp [h2ne]
          ring
        rw [hlog]
        ring
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hp.2, one_mul]
  rw [hsum]
  ring

/-- Maximal coupling: `∃ γ` with marginals `p, q` and `Pr[X ≠ Y] = TV(p, q)`. -/
lemma maximal_coupling {α : Type*} [Fintype α] [DecidableEq α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    ∃ γ : α × α → ℝ, IsProbDist γ ∧
      (∀ x, ∑ y : α, γ (x, y) = p x) ∧
      (∀ y, ∑ x : α, γ (x, y) = q y) ∧
      (∑ xy : α × α, (if xy.1 ≠ xy.2 then γ xy else 0)) = tvDist p q := by
  let d : ℝ := ∑ x : α, max (p x - q x) 0
  have hd_eq : d = tvDist p q := by
    let S := Finset.univ.filter (fun x : α => q x ≤ p x)
    have htv := (tvDist_pos_sum_eq hp hq).1
    change tvDist p q = ∑ x ∈ S, (p x - q x) at htv
    rw [htv]
    dsimp [d]
    rw [← Finset.sum_add_sum_compl S (fun x => max (p x - q x) 0)]
    have hS : ∑ x ∈ S, max (p x - q x) 0 = ∑ x ∈ S, (p x - q x) :=
      Finset.sum_congr rfl (fun x hx => max_eq_left (sub_nonneg.mpr (Finset.mem_filter.mp hx).2))
    have hSc : ∑ x ∈ Sᶜ, max (p x - q x) 0 = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      have hx' : ¬ q x ≤ p x := fun h =>
        (Finset.mem_compl.mp hx) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
      exact max_eq_right (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hx')))
    rw [hS, hSc, add_zero]
  have hd_q : ∑ y : α, max (q y - p y) 0 = d := by
    have htv2 : ∑ y : α, max (q y - p y) 0 = tvDist q p := by
      let S := Finset.univ.filter (fun y : α => p y ≤ q y)
      have htv := (tvDist_pos_sum_eq hq hp).1
      change tvDist q p = ∑ y ∈ S, (q y - p y) at htv
      rw [htv, ← Finset.sum_add_sum_compl S (fun y => max (q y - p y) 0)]
      have hS : ∑ y ∈ S, max (q y - p y) 0 = ∑ y ∈ S, (q y - p y) :=
        Finset.sum_congr rfl (fun y hy => max_eq_left (sub_nonneg.mpr (Finset.mem_filter.mp hy).2))
      have hSc : ∑ y ∈ Sᶜ, max (q y - p y) 0 = 0 := by
        refine Finset.sum_eq_zero (fun y hy => ?_)
        have hy' : ¬ p y ≤ q y := fun h =>
          (Finset.mem_compl.mp hy) (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
        exact max_eq_right (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hy')))
      rw [hS, hSc, add_zero]
    rw [htv2, tvDist_symm, hd_eq]
  by_cases hd0 : d = 0
  · have hpq : ∀ x, p x = q x := by
      intro x
      have h1 : max (p x - q x) 0 ≤ d :=
        Finset.single_le_sum (f := fun y => max (p y - q y) 0)
          (fun _ _ => le_max_right _ _) (Finset.mem_univ x)
      have h2 : max (q x - p x) 0 ≤ d := by
        rw [← hd_q]
        exact Finset.single_le_sum (f := fun y => max (q y - p y) 0)
          (fun _ _ => le_max_right _ _) (Finset.mem_univ x)
      have hle1 : p x - q x ≤ 0 := by linarith [le_max_left (p x - q x) 0]
      have hle2 : q x - p x ≤ 0 := by linarith [le_max_left (q x - p x) 0]
      linarith
    refine ⟨fun xy => if xy.1 = xy.2 then p xy.1 else 0, ⟨fun xy => by
        dsimp only; split_ifs <;> [exact hp.1 _; exact le_rfl], by
      rw [Fintype.sum_prod_type]
      simp [hp.2]⟩, fun x => by simp, fun y => by simp [hpq y], ?_⟩
    rw [← hd_eq, hd0]
    refine Finset.sum_eq_zero (fun xy _ => by
      dsimp only
      by_cases h : xy.1 = xy.2 <;> simp [h])
  · have hd_pos : 0 < d := lt_of_le_of_ne (hd_eq ▸ tvDist_nonneg p q) (Ne.symm hd0)
    let γ : α × α → ℝ := fun xy =>
      (if xy.1 = xy.2 then min (p xy.1) (q xy.1) else 0) +
        (max (p xy.1 - q xy.1) 0 * max (q xy.2 - p xy.2) 0) / d
    have hdisj : ∀ x : α, max (p x - q x) 0 * max (q x - p x) 0 = 0 := by
      intro x
      by_cases h : q x ≤ p x
      · simp [max_eq_right (sub_nonpos.mpr h)]
      · simp [max_eq_right (sub_nonpos.mpr (le_of_lt (lt_of_not_ge h)))]
    have hm1 : ∀ x, ∑ y : α, γ (x, y) = p x := by
      intro x
      dsimp [γ]
      rw [Finset.sum_add_distrib]
      have hdiag : ∑ y : α, (if x = y then min (p x) (q x) else 0) = min (p x) (q x) := by
        simp
      have hoff : ∑ y : α, (max (p x - q x) 0 * max (q y - p y) 0) / d = max (p x - q x) 0 := by
        rw [← finset_sum_div, ← Finset.mul_sum, hd_q, mul_div_cancel_right₀ _ hd0]
      rw [hdiag, hoff]
      by_cases h : p x ≤ q x
      · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
      · have hlt : q x ≤ p x := le_of_not_ge h
        rw [min_eq_right hlt, max_eq_left (sub_nonneg.mpr hlt)]
        ring
    have hm2 : ∀ y, ∑ x : α, γ (x, y) = q y := by
      intro y
      dsimp [γ]
      rw [Finset.sum_add_distrib]
      have hdiag : ∑ x : α, (if x = y then min (p x) (q x) else 0) = min (p y) (q y) := by
        simp
      have hoff : ∑ x : α, (max (p x - q x) 0 * max (q y - p y) 0) / d = max (q y - p y) 0 := by
        have hd_sum : ∑ x : α, max (p x - q x) 0 = d := rfl
        rw [← finset_sum_div, ← Finset.sum_mul, hd_sum, mul_comm d, mul_div_assoc,
          div_self hd0, mul_one]
      rw [hdiag, hoff]
      by_cases h : q y ≤ p y
      · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
      · have hlt : p y ≤ q y := le_of_not_ge h
        rw [min_eq_left hlt, max_eq_left (sub_nonneg.mpr hlt)]
        ring
    have hγ_nn : ∀ xy : α × α, 0 ≤ γ xy := by
      intro xy
      dsimp [γ]
      have h1 : 0 ≤ if xy.1 = xy.2 then min (p xy.1) (q xy.1) else 0 := by
        split_ifs
        · exact le_min (hp.1 _) (hq.1 _)
        · exact le_rfl
      have h2 : 0 ≤ (max (p xy.1 - q xy.1) 0 * max (q xy.2 - p xy.2) 0) / d :=
        div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) hd_pos.le
      exact add_nonneg h1 h2
    have hγ_sum : ∑ xy : α × α, γ xy = 1 := by
      rw [Fintype.sum_prod_type]
      calc
        ∑ x : α, ∑ y : α, γ (x, y) = ∑ x : α, p x := Finset.sum_congr rfl (fun x _ => hm1 x)
        _ = 1 := hp.2
    refine ⟨γ, ⟨hγ_nn, hγ_sum⟩, hm1, hm2, ?_⟩
    have hdiag_sum : ∑ x : α, γ (x, x) = ∑ x : α, min (p x) (q x) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      dsimp [γ]
      simp [hdisj x]
    have hne_sum : ∑ xy : α × α, (if xy.1 ≠ xy.2 then γ xy else 0) =
        1 - ∑ x : α, γ (x, x) := by
      have hsplit : ∑ xy : α × α, ((if xy.1 ≠ xy.2 then γ xy else 0) +
          (if xy.1 = xy.2 then γ xy else 0)) = ∑ xy : α × α, γ xy :=
        Finset.sum_congr rfl (fun xy _ => by by_cases h : xy.1 = xy.2 <;> simp [h])
      rw [Finset.sum_add_distrib, hγ_sum] at hsplit
      have hd_eq2 : ∑ xy : α × α, (if xy.1 = xy.2 then γ xy else 0) = ∑ x : α, γ (x, x) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun x _ => by simp)
      linarith
    have hmin_sum : ∑ x : α, min (p x) (q x) = 1 - d := by
      have hpt : ∀ x : α, min (p x) (q x) = p x - max (p x - q x) 0 := by
        intro x
        by_cases h : p x ≤ q x
        · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
        · have hlt : q x ≤ p x := le_of_not_ge h
          rw [min_eq_right hlt, max_eq_left (sub_nonneg.mpr hlt)]
          ring
      rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib, hp.2]
    rw [hne_sum, hdiag_sum, hmin_sum, hd_eq]
    ring

/-- Off-diagonal coupling when `∀ x, p x + q x ≤ 1`. -/
lemma off_diagonal_coupling {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsum : ∀ x, p x + q x ≤ 1) :
    ∃ γ : α × α → ℝ, IsProbDist γ ∧
      (∀ x, ∑ y : α, γ (x, y) = p x) ∧
      (∀ y, ∑ x : α, γ (x, y) = q y) ∧
      (∀ x, γ (x, x) = 0) := by
  classical
  let C : Set (α × α → ℝ) := { γ |
    (∀ xy, 0 ≤ γ xy ∧ γ xy ≤ 1) ∧
    (∀ x, ∑ y : α, γ (x, y) = p x) ∧
    (∀ y, ∑ x : α, γ (x, y) = q y) }
  have hC_ne : C.Nonempty := by
    refine ⟨fun xy => p xy.1 * q xy.2, ?_, ?_, ?_⟩
    · intro xy
      refine ⟨mul_nonneg (hp.1 _) (hq.1 _), ?_⟩
      calc
        p xy.1 * q xy.2 ≤ 1 * q xy.2 :=
          mul_le_mul_of_nonneg_right (isProbDist_le_one hp _) (hq.1 _)
        _ = q xy.2 := one_mul _
        _ ≤ 1 := isProbDist_le_one hq _
    · intro x
      dsimp only
      rw [← Finset.mul_sum, hq.2, mul_one]
    · intro y
      dsimp only
      rw [← Finset.sum_mul, hp.2, one_mul]
  have hC_compact : IsCompact C := by
    have hbox_eq : { γ : α × α → ℝ | ∀ xy, γ xy ∈ Set.Icc (0 : ℝ) 1 } =
        Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
      ext γ
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    have hbox : IsCompact { γ : α × α → ℝ | ∀ xy, γ xy ∈ Set.Icc (0 : ℝ) 1 } := by
      rw [hbox_eq]
      exact isCompact_univ_pi (fun _ => isCompact_Icc)
    have hclosed : IsClosed C := by
      have heq : C = { γ : α × α → ℝ | ∀ xy, γ xy ∈ Set.Icc (0 : ℝ) 1 } ∩
          (⋂ x : α, { γ | ∑ y : α, γ (x, y) = p x }) ∩
          (⋂ y : α, { γ | ∑ x : α, γ (x, y) = q y }) := by
        ext γ
        simp only [C, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_Icc]
        tauto
      rw [heq]
      refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
      · rw [hbox_eq]
        exact isClosed_set_pi (fun _ _ => isClosed_Icc)
      · exact isClosed_iInter (fun x => isClosed_eq
          (continuous_finsetSum _ (fun y _ => continuous_apply (x, y))) continuous_const)
      · exact isClosed_iInter (fun y => isClosed_eq
          (continuous_finsetSum _ (fun x _ => continuous_apply (x, y))) continuous_const)
    exact hbox.of_isClosed_subset hclosed (fun γ hγ xy => hγ.1 xy)
  let obj : (α × α → ℝ) → ℝ := fun γ => ∑ x : α, γ (x, x)
  have hcont : ContinuousOn obj C :=
    (continuous_finsetSum _ (fun x _ => continuous_apply (x, x))).continuousOn
  obtain ⟨γ, hγ_mem, hγ_min⟩ := hC_compact.exists_isMinOn hC_ne hcont
  have hdiag0 : ∀ j : α, γ (j, j) = 0 := by
    intro j
    by_contra hj_ne
    have hj_pos : 0 < γ (j, j) := lt_of_le_of_ne (hγ_mem.1 (j, j)).1 (Ne.symm hj_ne)
    have hrow : ∑ y ∈ Finset.univ.erase j, γ (j, y) = p j - γ (j, j) := by
      have h := Finset.add_sum_erase Finset.univ (fun y => γ (j, y)) (Finset.mem_univ j)
      linarith [hγ_mem.2.1 j]
    have hcol : ∑ x ∈ Finset.univ.erase j, γ (x, j) = q j - γ (j, j) := by
      have h := Finset.add_sum_erase Finset.univ (fun x => γ (x, j)) (Finset.mem_univ j)
      linarith [hγ_mem.2.2 j]
    have htot : ∑ x : α, ∑ y : α, γ (x, y) = 1 := by
      rw [Finset.sum_congr rfl (fun x _ => hγ_mem.2.1 x), hp.2]
    have hoff_sum : ∑ x ∈ Finset.univ.erase j, ∑ y ∈ Finset.univ.erase j, γ (x, y) =
        1 - p j - q j + γ (j, j) := by
      have hsplit_x := Finset.add_sum_erase Finset.univ
        (fun x => ∑ y : α, γ (x, y)) (Finset.mem_univ j)
      have hsplit_y : ∀ x, ∑ y : α, γ (x, y) =
          γ (x, j) + ∑ y ∈ Finset.univ.erase j, γ (x, y) := fun x =>
        (Finset.add_sum_erase Finset.univ (fun y => γ (x, y)) (Finset.mem_univ j)).symm
      have hsplit_sub : ∑ x ∈ Finset.univ.erase j, ∑ y : α, γ (x, y) =
          (∑ x ∈ Finset.univ.erase j, γ (x, j)) +
          ∑ x ∈ Finset.univ.erase j, ∑ y ∈ Finset.univ.erase j, γ (x, y) := by
        rw [Finset.sum_congr rfl (fun x _ => hsplit_y x), Finset.sum_add_distrib]
      linarith [hγ_mem.2.1 j]
    have hoff_pos : 0 < ∑ x ∈ Finset.univ.erase j, ∑ y ∈ Finset.univ.erase j, γ (x, y) := by
      linarith [hsum j]
    have hex_off : ∃ i ∈ Finset.univ.erase j, ∃ k ∈ Finset.univ.erase j, 0 < γ (i, k) := by
      by_contra hnone
      have h0 : ∑ x ∈ Finset.univ.erase j, ∑ y ∈ Finset.univ.erase j, γ (x, y) = 0 := by
        refine Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun k hk => ?_))
        by_contra hne
        exact hnone ⟨i, hi, k, hk, lt_of_le_of_ne (hγ_mem.1 (i, k)).1 (Ne.symm hne)⟩
      linarith
    obtain ⟨i, hi, k, hk, hik_pos⟩ := hex_off
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    let δ : ℝ := min (γ (j, j)) (γ (i, k))
    have hδ_pos : 0 < δ := lt_min hj_pos hik_pos
    let γ' : α × α → ℝ := fun xy =>
      γ xy + (if xy = (j, k) then δ else 0) + (if xy = (i, j) then δ else 0) -
        (if xy = (j, j) then δ else 0) - (if xy = (i, k) then δ else 0)
    have hjk_ne_jj : (j, k) ≠ (j, j) := fun h => hkj (congrArg Prod.snd h)
    have hij_ne_jj : (i, j) ≠ (j, j) := fun h => hij (congrArg Prod.fst h)
    have hjk_ne_ik : (j, k) ≠ (i, k) := fun h => hij (congrArg Prod.fst h).symm
    have hij_ne_ik : (i, j) ≠ (i, k) := fun h => hkj (congrArg Prod.snd h).symm
    have hjj_ne_ik : (j, j) ≠ (i, k) := fun h => hij (congrArg Prod.fst h).symm
    have hγ'_nn : ∀ xy, 0 ≤ γ' xy ∧ γ' xy ≤ 1 := by
      intro xy
      dsimp [γ']
      have hsub1 : (if xy = (j, j) then δ else 0) + (if xy = (i, k) then δ else 0) ≤ γ xy := by
        by_cases h1 : xy = (j, j)
        · subst h1; simp only [↓reduceIte, hjj_ne_ik, add_zero]; exact min_le_left _ _
        · by_cases h2 : xy = (i, k)
          · subst h2; simp only [↓reduceIte, hjj_ne_ik.symm, zero_add]; exact min_le_right _ _
          · simp [h1, h2, (hγ_mem.1 xy).1]
      have hadd1 : γ xy + (if xy = (j, k) then δ else 0) + (if xy = (i, j) then δ else 0) -
          (if xy = (j, j) then δ else 0) - (if xy = (i, k) then δ else 0) ≤ 1 := by
        by_cases h1 : xy = (j, k)
        · subst h1
          have h12 : (j, k) ≠ (i, j) := fun h => hij (congrArg Prod.fst h).symm
          simp only [↓reduceIte, h12, hjk_ne_jj, hjk_ne_ik, sub_zero]
          have hle_row : γ (j, k) + γ (j, j) ≤ p j := by
            have := Finset.add_sum_erase Finset.univ (fun y => γ (j, y)) (Finset.mem_univ j)
            have hmem : k ∈ Finset.univ.erase j := hk
            have hk_le := Finset.single_le_sum (fun y _ => (hγ_mem.1 (j, y)).1) hmem
            linarith [hγ_mem.2.1 j]
          have hp1 : p j ≤ 1 := isProbDist_le_one hp j
          linarith [min_le_left (γ (j, j)) (γ (i, k))]
        · by_cases h2 : xy = (i, j)
          · subst h2
            simp only [h1, ↓reduceIte, hij_ne_jj, hij_ne_ik, sub_zero]
            have hle_row : γ (i, j) + γ (i, k) ≤ p i := by
              have := Finset.add_sum_erase Finset.univ (fun y => γ (i, y)) (Finset.mem_univ j)
              have hk_le := Finset.single_le_sum (fun y _ => (hγ_mem.1 (i, y)).1) hk
              linarith [hγ_mem.2.1 i]
            have hp1 : p i ≤ 1 := isProbDist_le_one hp i
            linarith [min_le_right (γ (j, j)) (γ (i, k))]
          · simp only [h1, h2, ↓reduceIte, add_zero]
            linarith [(hγ_mem.1 xy).2,
              show 0 ≤ if xy = (j, j) then δ else 0 by split_ifs <;> linarith,
              show 0 ≤ if xy = (i, k) then δ else 0 by split_ifs <;> linarith]
      exact ⟨by linarith [show 0 ≤ if xy = (j, k) then δ else 0 by split_ifs <;> linarith,
        show 0 ≤ if xy = (i, j) then δ else 0 by split_ifs <;> linarith], hadd1⟩
    have hγ'_m1 : ∀ x, ∑ y : α, γ' (x, y) = p x := by
      intro x
      dsimp [γ']
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hγ_mem.2.1 x]
      have s1 : ∑ y : α, (if (x, y) = (j, k) then δ else 0) = if x = j then δ else 0 := by
        by_cases hx : x = j <;> simp [hx]
      have s2 : ∑ y : α, (if (x, y) = (i, j) then δ else 0) = if x = i then δ else 0 := by
        by_cases hx : x = i <;> simp [hx]
      have s3 : ∑ y : α, (if (x, y) = (j, j) then δ else 0) = if x = j then δ else 0 := by
        by_cases hx : x = j <;> simp [hx]
      have s4 : ∑ y : α, (if (x, y) = (i, k) then δ else 0) = if x = i then δ else 0 := by
        by_cases hx : x = i <;> simp [hx]
      rw [s1, s2, s3, s4]; ring
    have hγ'_m2 : ∀ y, ∑ x : α, γ' (x, y) = q y := by
      intro y
      dsimp [γ']
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hγ_mem.2.2 y]
      have s1 : ∑ x : α, (if (x, y) = (j, k) then δ else 0) = if y = k then δ else 0 := by
        by_cases hy : y = k <;> simp [hy]
      have s2 : ∑ x : α, (if (x, y) = (i, j) then δ else 0) = if y = j then δ else 0 := by
        by_cases hy : y = j <;> simp [hy]
      have s3 : ∑ x : α, (if (x, y) = (j, j) then δ else 0) = if y = j then δ else 0 := by
        by_cases hy : y = j <;> simp [hy]
      have s4 : ∑ x : α, (if (x, y) = (i, k) then δ else 0) = if y = k then δ else 0 := by
        by_cases hy : y = k <;> simp [hy]
      rw [s1, s2, s3, s4]; ring
    have hγ'_mem : γ' ∈ C := ⟨hγ'_nn, hγ'_m1, hγ'_m2⟩
    have hobj_lt : obj γ' < obj γ := by
      dsimp [obj, γ']
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have s1 : ∑ x : α, (if (x, x) = (j, k) then δ else 0) = 0 :=
        Finset.sum_eq_zero (fun x _ => by
          have hne : (x, x) ≠ (j, k) := fun h =>
            hkj ((Prod.ext_iff.mp h).2.symm.trans (Prod.ext_iff.mp h).1)
          simp [hne])
      have s2 : ∑ x : α, (if (x, x) = (i, j) then δ else 0) = 0 :=
        Finset.sum_eq_zero (fun x _ => by
          have hne : (x, x) ≠ (i, j) := fun h =>
            hij ((Prod.ext_iff.mp h).1.symm.trans (Prod.ext_iff.mp h).2)
          simp [hne])
      have s3 : ∑ x : α, (if (x, x) = (j, j) then δ else 0) = δ := by simp
      have s4 : ∑ x : α, (if (x, x) = (i, k) then δ else 0) = if i = k then δ else 0 := by
        by_cases hik : i = k
        · subst hik; simp
        · simp only [hik, ↓reduceIte]
          exact Finset.sum_eq_zero (fun x _ => by
            have hne : (x, x) ≠ (i, k) := fun h =>
              hik ((Prod.ext_iff.mp h).1.symm.trans (Prod.ext_iff.mp h).2)
            simp [hne])
      rw [s1, s2, s3, s4]
      have h4_nn : 0 ≤ (if i = k then δ else 0) := by split_ifs <;> linarith
      linarith
    exact absurd (hγ_min hγ'_mem) (not_le.mpr hobj_lt)
  refine ⟨γ, ⟨fun xy => (hγ_mem.1 xy).1, ?_⟩, hγ_mem.2.1, hγ_mem.2.2, hdiag0⟩
  rw [Fintype.sum_prod_type]
  calc
    ∑ x : α, ∑ y : α, γ (x, y) = ∑ x : α, p x := Finset.sum_congr rfl (fun x _ => hγ_mem.2.1 x)
    _ = 1 := hp.2

/-- Word empirical count of symbol `a` in `u : Fin n → α`. -/
def wordCount {α : Type*} [DecidableEq α] {n : ℕ} (u : Fin n → α) (a : α) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => u i = a)).card

lemma wordCount_sum {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (u : Fin n → α) :
    ∑ a : α, wordCount u a = n := by
  unfold wordCount
  have hpart : ∑ a : α, (Finset.univ.filter (fun i : Fin n => u i = a)).card =
      (Finset.univ : Finset (Fin n)).card := by
    rw [← Finset.card_biUnion (fun a _ b _ hab => by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hab (h1.symm.trans h2))]
    congr 1
    ext i
    simp
  simpa using hpart

private lemma typeClass_card_eq_multinomial {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ)
    (c : α → ℕ) (hsum : ∑ a : α, c a = n) :
    (Finset.univ.filter (fun u : Fin n → α => ∀ a, wordCount u a = c a)).card =
      Nat.multinomial Finset.univ c := by
  induction n generalizing c with
  | zero =>
    have hc0 : ∀ a, c a = 0 := fun a =>
      Nat.eq_zero_of_le_zero (hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ a))
    have hmult : Nat.multinomial Finset.univ c = 1 := by
      have hm := Nat.multinomial_spec Finset.univ c
      rw [hsum, Nat.factorial_zero] at hm
      have hprod : ∏ a : α, Nat.factorial (c a) = 1 :=
        Finset.prod_eq_one (fun a _ => by simp [hc0 a])
      rw [hprod, one_mul] at hm
      exact hm
    rw [hmult]
    have hcard : (Finset.univ.filter (fun u : Fin 0 → α => ∀ a, wordCount u a = c a)).card = 1 := by
      have h1 : Finset.univ.filter (fun u : Fin 0 → α => ∀ a, wordCount u a = c a) =
          Finset.univ := by
        ext u; simp [wordCount, hc0]
      rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    exact hcard
  | succ k ih =>
    let S := Finset.univ.filter (fun u : Fin (k + 1) → α => ∀ a, wordCount u a = c a)
    have hsplit : S.card = ∑ a : α,
        (S.filter (fun u => u (Fin.last k) = a)).card := by
      rw [← Finset.card_biUnion (fun a _ b _ hab => by
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hab (h1.2.symm.trans h2.2))]
      congr 1
      ext u
      simp
    have hfiber : ∀ a : α,
        (S.filter (fun u => u (Fin.last k) = a)).card =
          if c a = 0 then 0 else Nat.multinomial Finset.univ (Function.update c a (c a - 1)) := by
      intro a
      by_cases hca : c a = 0
      · simp only [hca, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u hu heq
        have hwc := (Finset.mem_filter.mp hu).2 a
        have hmem : Fin.last k ∈ Finset.univ.filter (fun i => u i = a) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        have hpos : 0 < wordCount u a := Finset.card_pos.mpr ⟨Fin.last k, hmem⟩
        omega
      · simp only [hca, ↓reduceIte]
        let c' : α → ℕ := Function.update c a (c a - 1)
        have hsum' : ∑ b : α, c' b = k := by
          have hs := Finset.add_sum_erase Finset.univ c (Finset.mem_univ a)
          have hs' := Finset.add_sum_erase Finset.univ c' (Finset.mem_univ a)
          have hrest : ∑ b ∈ Finset.univ.erase a, c' b = ∑ b ∈ Finset.univ.erase a, c b :=
            Finset.sum_congr rfl (fun b hb => Function.update_of_ne (Finset.mem_erase.mp hb).1 _ _)
          have hca' : c' a = c a - 1 := Function.update_self a _ c
          rw [hrest, hca'] at hs'
          omega
        rw [← ih c' hsum']
        refine Finset.card_bij (fun u _ => fun i : Fin k => u i.castSucc)
          (fun u hu => ?_) (fun u1 hu1 u2 hu2 heq => ?_) (fun v hv => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          intro b
          have hub := (Finset.mem_filter.mp hu.1).2 b
          have hlast_eq : wordCount (fun i : Fin k => u i.castSucc) b =
              wordCount u b - (if u (Fin.last k) = b then 1 else 0) := by
            have hcard_u : wordCount u b =
                wordCount (fun i : Fin k => u i.castSucc) b +
                  (if u (Fin.last k) = b then 1 else 0) := by
              unfold wordCount
              have hfin : (Finset.univ.filter (fun i : Fin (k + 1) => u i = b)) =
                  (Finset.univ.filter (fun i : Fin k => u i.castSucc = b)).map
                    ⟨Fin.castSucc, Fin.castSucc_injective k⟩ ∪
                  (if u (Fin.last k) = b then {Fin.last k} else ∅) := by
                ext i
                induction i using Fin.lastCases with
                | cast j =>
                  by_cases h : u (Fin.last k) = b <;> simp [h, Fin.castSucc_ne_last]
                | last => simp; split_ifs with h <;> simp [h]
              rw [hfin, Finset.card_union_of_disjoint]
              · rw [Finset.card_map]
                split_ifs <;> simp
              · rw [Finset.disjoint_left]
                intro x hx1 hx2
                simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
                  Function.Embedding.coeFn_mk] at hx1
                rcases hx1 with ⟨j, _, rfl⟩
                split_ifs at hx2 with h
                · exact Fin.castSucc_ne_last j (Finset.mem_singleton.mp hx2)
                · simp at hx2
            rw [hcard_u, Nat.add_sub_cancel]
          rw [hlast_eq, hub, hu.2]
          by_cases hba : a = b
          · subst hba; simp [c', Function.update_self]
          · have hne : b ≠ a := Ne.symm hba
            simp [c', Function.update_of_ne hne, hba]
        · have hu1' := (Finset.mem_filter.mp hu1).2
          have hu2' := (Finset.mem_filter.mp hu2).2
          ext i
          induction i using Fin.lastCases with
          | cast j => exact congrFun heq j
          | last => rw [hu1', hu2']
        · let u : Fin (k + 1) → α := Fin.snoc v a
          refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            by simp [u]⟩, by ext j; simp [u]⟩
          intro b
          have hvb := (Finset.mem_filter.mp hv).2 b
          have hucard : wordCount u b = wordCount v b + (if a = b then 1 else 0) := by
            unfold wordCount
            have hfin : (Finset.univ.filter (fun i : Fin (k + 1) => u i = b)) =
                (Finset.univ.filter (fun i : Fin k => v i = b)).map
                  ⟨Fin.castSucc, Fin.castSucc_injective k⟩ ∪
                (if a = b then {Fin.last k} else ∅) := by
              ext i
              induction i using Fin.lastCases with
              | cast j => by_cases h : a = b <;> simp [u, h, Fin.castSucc_ne_last]
              | last => simp [u]; split_ifs with h <;> simp [h]
            rw [hfin, Finset.card_union_of_disjoint]
            · rw [Finset.card_map]; split_ifs <;> simp
            · rw [Finset.disjoint_left]
              intro x hx1 hx2
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
                Function.Embedding.coeFn_mk] at hx1
              rcases hx1 with ⟨j, _, rfl⟩
              split_ifs at hx2 with h
              · exact Fin.castSucc_ne_last j (Finset.mem_singleton.mp hx2)
              · simp at hx2
          rw [hucard, hvb]
          by_cases hba : a = b
          · subst hba; simp [c', Function.update_self]; omega
          · have hne : b ≠ a := Ne.symm hba
            simp [c', Function.update_of_ne hne, hba]
    rw [hsplit, Finset.sum_congr rfl (fun a _ => hfiber a)]
    -- Verify `(∏ b, (c b)!) * ∑ a, (if c a = 0 then 0 else multinomial c') = (k+1)!`:
    have hspec := Nat.multinomial_spec Finset.univ c
    rw [hsum] at hspec
    have hprod_pos : 0 < ∏ b : α, Nat.factorial (c b) :=
      Finset.prod_pos (fun b _ => Nat.factorial_pos _)
    rw [← Nat.mul_right_inj hprod_pos.ne', hspec, Finset.mul_sum]
    have hterm : ∀ a : α, (∏ b : α, Nat.factorial (c b)) *
        (if c a = 0 then 0 else Nat.multinomial Finset.univ (Function.update c a (c a - 1))) =
        c a * Nat.factorial k := by
      intro a
      by_cases hca : c a = 0
      · simp [hca]
      · simp only [hca, ↓reduceIte]
        let c' := Function.update c a (c a - 1)
        have hsum' : ∑ b : α, c' b = k := by
          have hs := Finset.add_sum_erase Finset.univ c (Finset.mem_univ a)
          have hs' := Finset.add_sum_erase Finset.univ c' (Finset.mem_univ a)
          have hrest : ∑ b ∈ Finset.univ.erase a, c' b = ∑ b ∈ Finset.univ.erase a, c b :=
            Finset.sum_congr rfl (fun b hb => Function.update_of_ne (Finset.mem_erase.mp hb).1 _ _)
          have hca' : c' a = c a - 1 := Function.update_self a _ c
          rw [hrest, hca'] at hs'
          omega
        have hspec' := Nat.multinomial_spec Finset.univ c'
        rw [hsum'] at hspec'
        have hprod_eq : ∏ b : α, Nat.factorial (c b) =
            c a * ∏ b : α, Nat.factorial (c' b) := by
          have hs := Finset.mul_prod_erase Finset.univ
            (fun b => Nat.factorial (c b)) (Finset.mem_univ a)
          have hs' := Finset.mul_prod_erase Finset.univ
            (fun b => Nat.factorial (c' b)) (Finset.mem_univ a)
          have hrest : ∏ b ∈ Finset.univ.erase a, Nat.factorial (c' b) =
              ∏ b ∈ Finset.univ.erase a, Nat.factorial (c b) :=
            Finset.prod_congr rfl (fun b hb => by
              rw [show c' b = c b from Function.update_of_ne (Finset.mem_erase.mp hb).1 _ _])
          have hfac : Nat.factorial (c a) = c a * Nat.factorial (c' a) := by
            have h1 : c a = (c a - 1) + 1 := by omega
            have h2 : c' a = c a - 1 := Function.update_self a _ c
            rw [h2]
            conv_lhs => rw [h1, Nat.factorial_succ]
            rw [← h1]
          rw [← hs, ← hs', hrest, hfac, mul_assoc]
        rw [hprod_eq, mul_assoc, hspec']
    rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.sum_mul, hsum, Nat.factorial_succ]

private lemma nat_pow_mul_factorial_le (u v : ℕ) :
    u ^ v * Nat.factorial u ≤ u ^ u * Nat.factorial v := by
  by_cases huv : u ≤ v
  · have hmul : u ^ (v - u) * Nat.factorial u ≤ Nat.factorial v := by
      induction v, huv using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [show m + 1 - u = (m - u) + 1 from by omega, pow_succ, Nat.factorial_succ]
        have hmu : u ≤ m + 1 := by omega
        calc
          u ^ (m - u) * u * Nat.factorial u = u * (u ^ (m - u) * Nat.factorial u) := by ring
          _ ≤ (m + 1) * Nat.factorial m := Nat.mul_le_mul hmu ih
    calc
      u ^ v * Nat.factorial u = u ^ (u + (v - u)) * Nat.factorial u := by
        rw [Nat.add_sub_cancel' huv]
      _ = u ^ u * (u ^ (v - u) * Nat.factorial u) := by rw [pow_add, mul_assoc]
      _ ≤ u ^ u * Nat.factorial v := Nat.mul_le_mul_left _ hmul
  · have hvu : v ≤ u := le_of_not_ge huv
    have hd : ∀ (d : ℕ), Nat.factorial (v + d) ≤ (v + d) ^ d * Nat.factorial v := by
      intro d
      induction d with
      | zero => simp
      | succ k ihk =>
        rw [show v + (k + 1) = (v + k) + 1 from by omega, Nat.factorial_succ, pow_succ]
        have hpow_le : (v + k) ^ k ≤ (v + k + 1) ^ k :=
          Nat.pow_le_pow_left (Nat.le_succ _) _
        calc
          (v + k + 1) * Nat.factorial (v + k)
              ≤ (v + k + 1) * ((v + k) ^ k * Nat.factorial v) := Nat.mul_le_mul_left _ ihk
          _ ≤ (v + k + 1) * ((v + k + 1) ^ k * Nat.factorial v) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow_le)
          _ = (v + k + 1) ^ k * (v + k + 1) * Nat.factorial v := by ring
    have hmul2 : Nat.factorial u ≤ u ^ (u - v) * Nat.factorial v := by
      have hu_eq : v + (u - v) = u := Nat.add_sub_cancel' hvu
      simpa [hu_eq] using hd (u - v)
    calc
      u ^ v * Nat.factorial u ≤ u ^ v * (u ^ (u - v) * Nat.factorial v) :=
        Nat.mul_le_mul_left _ hmul2
      _ = u ^ (v + (u - v)) * Nat.factorial v := by rw [← mul_assoc, ← pow_add]
      _ = u ^ u * Nat.factorial v := by rw [Nat.add_sub_cancel' hvu]

/-- Method-of-types cardinality lower bound: `|T_c| ≥ (n+1)^(-|α|) * 2^(n * H(c/n))`. -/
theorem method_of_types_card_lower_bound {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 0 < n) (c : α → ℕ) (hsum : ∑ a : α, c a = n) :
    let q : α → ℝ := fun a => (c a : ℝ) / (n : ℝ)
    ((Finset.univ.filter (fun u : Fin n → α => ∀ a, wordCount u a = c a)).card : ℝ) ≥
      ((n + 1 : ℝ) ^ (-(Fintype.card α : ℝ))) * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy q) := by
  classical
  intro q
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq : IsProbDist q := by
    refine ⟨fun a => div_nonneg (Nat.cast_nonneg _) hnR.le, ?_⟩
    dsimp [q]
    rw [← finset_sum_div, ← Nat.cast_sum, hsum, div_self hnR.ne']
  let T_c := Finset.univ.filter (fun u : Fin n → α => ∀ a, wordCount u a = c a)
  have hmult_c := typeClass_card_eq_multinomial n c hsum
  have hprob_sum :
      ∑ u : Fin n → α, (∏ i : Fin n, q (u i)) = 1 := by
    have hpow : (∑ a : α, q a) ^ n = ∑ u : Fin n → α, ∏ i : Fin n, q (u i) :=
      Fintype.sum_pow q n
    rw [hq.2, one_pow] at hpow
    exact hpow.symm
  -- Group `Fin n → α` by type vector `f : α → Fin (n + 1)`:
  let types : Finset (α → Fin (n + 1)) :=
    Finset.univ.filter (fun f => ∑ a : α, (f a).1 = n)
  let fiber (f : α → Fin (n + 1)) : Finset (Fin n → α) :=
    Finset.univ.filter (fun u => ∀ a, wordCount u a = (f a).1)
  have hpart : ∑ u : Fin n → α, (∏ i : Fin n, q (u i)) =
      ∑ f ∈ types, ∑ u ∈ fiber f, (∏ i : Fin n, q (u i)) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext u
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, types, fiber, true_and,
        true_iff]
      refine ⟨fun a => ⟨wordCount u a, Nat.lt_succ_of_le (by
        have hsum_wc : ∑ b : α, wordCount u b = n := wordCount_sum u
        have hle : wordCount u a ≤ ∑ b : α, wordCount u b :=
          Finset.single_le_sum (f := wordCount u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        omega)⟩,
        wordCount_sum u, fun a => rfl⟩
    · intro f1 _ f2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, fiber] at h1 h2
      exact hne (funext fun a => Fin.ext ((h1 a).symm.trans (h2 a)))
  have hfiber_val' : ∀ (f : α → Fin (n + 1)) (u : Fin n → α),
      u ∈ fiber f → ∏ i : Fin n, q (u i) = ∏ a : α, (q a) ^ (f a).1 := by
    intro f u hu
    have hwc : ∀ a, wordCount u a = (f a).1 := (Finset.mem_filter.mp hu).2
    calc
      ∏ i : Fin n, q (u i)
          = ∏ a : α, ∏ i ∈ Finset.univ.filter (fun i : Fin n => u i = a), q (u i) := by
            simpa using (Finset.prod_fiberwise Finset.univ u (fun i => q (u i))).symm
      _ = ∏ a : α, ∏ _i ∈ Finset.univ.filter (fun i : Fin n => u i = a), q a := by
            refine Finset.prod_congr rfl (fun a _ => Finset.prod_congr rfl (fun i hi => by
              rw [(Finset.mem_filter.mp hi).2]))
      _ = ∏ a : α, (q a) ^ (f a).1 := by
            refine Finset.prod_congr rfl (fun a _ => ?_)
            rw [Finset.prod_const, show (Finset.univ.filter (fun i : Fin n => u i = a)).card =
              wordCount u a from rfl, hwc a]
  have hdom : ∀ f ∈ types,
      ∑ u ∈ fiber f, (∏ i : Fin n, q (u i)) ≤
        (T_c.card : ℝ) * ∏ a : α, (q a) ^ (c a) := by
    intro f hf
    have hfsum : ∑ a : α, (f a).1 = n := (Finset.mem_filter.mp hf).2
    have hsum_eq : ∑ u ∈ fiber f, (∏ i : Fin n, q (u i)) =
        ((fiber f).card : ℝ) * ∏ a : α, (q a) ^ (f a).1 := by
      rw [Finset.sum_congr rfl (fun u hu => hfiber_val' f u hu), Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq, typeClass_card_eq_multinomial n (fun a => (f a).1) hfsum,
      show T_c.card = Nat.multinomial Finset.univ c from hmult_c]
    have hnat2 : Nat.multinomial Finset.univ (fun a => (f a).1) * ∏ a : α, c a ^ (f a).1 ≤
        Nat.multinomial Finset.univ c * ∏ a : α, c a ^ c a := by
      have hpf1 : 0 < ∏ a : α, Nat.factorial (c a) :=
        Finset.prod_pos (fun a _ => Nat.factorial_pos _)
      have hpf2 : 0 < ∏ a : α, Nat.factorial (f a).1 :=
        Finset.prod_pos (fun a _ => Nat.factorial_pos _)
      have hpos : 0 < (∏ a : α, Nat.factorial (c a)) * (∏ a : α, Nat.factorial (f a).1) :=
        Nat.mul_pos hpf1 hpf2
      rw [← Nat.mul_le_mul_left_iff hpos]
      have hL : ((∏ a : α, Nat.factorial (c a)) * ∏ a : α, Nat.factorial (f a).1) *
          (Nat.multinomial Finset.univ (fun a => (f a).1) * ∏ a : α, c a ^ (f a).1) =
          Nat.factorial n * ((∏ a : α, Nat.factorial (c a)) * ∏ a : α, c a ^ (f a).1) := by
        have hspec := Nat.multinomial_spec Finset.univ (fun a => (f a).1)
        rw [hfsum] at hspec
        calc
          _ = (∏ a : α, Nat.factorial (c a)) * ((∏ a : α, Nat.factorial (f a).1) *
                Nat.multinomial Finset.univ (fun a => (f a).1)) * ∏ a : α, c a ^ (f a).1 := by
              ring
          _ = (∏ a : α, Nat.factorial (c a)) * Nat.factorial n * ∏ a : α, c a ^ (f a).1 := by
              rw [hspec]
          _ = _ := by ring
      have hR : ((∏ a : α, Nat.factorial (c a)) * ∏ a : α, Nat.factorial (f a).1) *
          (Nat.multinomial Finset.univ c * ∏ a : α, c a ^ c a) =
          Nat.factorial n * ((∏ a : α, Nat.factorial (f a).1) * ∏ a : α, c a ^ c a) := by
        have hspec := Nat.multinomial_spec Finset.univ c
        rw [hsum] at hspec
        calc
          _ = (∏ a : α, Nat.factorial (f a).1) * ((∏ a : α, Nat.factorial (c a)) *
                Nat.multinomial Finset.univ c) * ∏ a : α, c a ^ c a := by ring
          _ = (∏ a : α, Nat.factorial (f a).1) * Nat.factorial n * ∏ a : α, c a ^ c a := by
              rw [hspec]
          _ = _ := by ring
      rw [hL, hR]
      refine Nat.mul_le_mul_left _ ?_
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod (fun a _ => ?_)
      simpa [mul_comm] using nat_pow_mul_factorial_le (c a) (f a).1
    have hdiv_pow : ∀ (g : α → ℕ) (hg : ∑ a : α, g a = n),
        ∏ a : α, (q a) ^ g a = ((∏ a : α, c a ^ g a : ℕ) : ℝ) / ((n : ℝ) ^ n) := by
      intro g hg
      dsimp [q]
      rw [Finset.prod_congr rfl (fun a _ => div_pow (c a : ℝ) (n : ℝ) (g a))]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hg]
      push_cast; rfl
    rw [hdiv_pow (fun a => (f a).1) hfsum, hdiv_pow c hsum]
    have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos hnR n
    rw [← mul_div_assoc, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hn_pow_pos.le
    exact_mod_cast hnat2
  have h1_le : 1 ≤ ((types.card : ℝ) * (T_c.card : ℝ)) * ∏ a : α, (q a) ^ (c a) := by
    calc
      (1 : ℝ) = ∑ f ∈ types, ∑ u ∈ fiber f, (∏ i : Fin n, q (u i)) := by
          rw [← hpart, hprob_sum]
      _ ≤ ∑ _f ∈ types, ((T_c.card : ℝ) * ∏ a : α, (q a) ^ (c a)) :=
          Finset.sum_le_sum (fun f hf => hdom f hf)
      _ = ((types.card : ℝ) * (T_c.card : ℝ)) * ∏ a : α, (q a) ^ (c a) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have htypes_le : (types.card : ℝ) ≤ (n + 1 : ℝ) ^ (Fintype.card α) := by
    have hc : types.card ≤ (n + 1) ^ Fintype.card α := by
      calc
        types.card ≤ (Finset.univ : Finset (α → Fin (n + 1))).card := Finset.card_filter_le _ _
        _ = (n + 1) ^ Fintype.card α := by simp
    exact_mod_cast hc
  have hprod_eq : ∏ a : α, (q a) ^ (c a) = (2 : ℝ) ^ (-(n : ℝ) * shannonEntropy q) := by
    have hterm : ∀ a : α, (q a) ^ (c a) =
        (2 : ℝ) ^ ((n : ℝ) * (if q a = 0 then 0 else q a * log2 (q a))) := by
      intro a
      by_cases hca0 : c a = 0
      · have hqa0 : q a = 0 := by dsimp [q]; simp [hca0]
        simp [hca0, hqa0]
      · have hqa_pos : 0 < q a := by
          dsimp [q]; exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hca0)) hnR
        have hca_eq : (c a : ℝ) = (n : ℝ) * q a := by
          dsimp [q]; field_simp [hnR.ne']
        simp only [hqa_pos.ne', ↓reduceIte]
        rw [← Real.rpow_natCast (q a) (c a), hca_eq]
        have hlog_eq : (2 : ℝ) ^ (log2 (q a)) = q a := by
          unfold log2
          conv_rhs => rw [← Real.exp_log hqa_pos]
          rw [Real.rpow_def_of_pos zero_lt_two]
          congr 1
          field_simp [log_two_pos.ne']
        conv_lhs => arg 1; rw [← hlog_eq]
        rw [← Real.rpow_mul zero_lt_two.le, mul_comm (log2 (q a)), mul_assoc]
    have hprod_rpow : ∀ (s : Finset α) (f : α → ℝ),
        (∏ a ∈ s, (2 : ℝ) ^ (f a)) = (2 : ℝ) ^ (∑ a ∈ s, f a) := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ih, Real.rpow_add zero_lt_two]
    rw [Finset.prod_congr rfl (fun a _ => hterm a), hprod_rpow]
    congr 1
    unfold shannonEntropy
    rw [← Finset.mul_sum]
    ring
  rw [hprod_eq] at h1_le
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * shannonEntropy q) :=
    Real.rpow_pos_of_pos zero_lt_two _
  have h2_inv : (2 : ℝ) ^ (-(n : ℝ) * shannonEntropy q) =
      ((2 : ℝ) ^ ((n : ℝ) * shannonEntropy q))⁻¹ := by
    rw [← Real.rpow_neg zero_lt_two.le, neg_mul]
  rw [h2_inv, ← div_eq_mul_inv, one_le_div h2_pos] at h1_le
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) ^ (Fintype.card α) := by positivity
  have hmul : (2 : ℝ) ^ ((n : ℝ) * shannonEntropy q) ≤
      (n + 1 : ℝ) ^ (Fintype.card α) * (T_c.card : ℝ) := by
    refine le_trans h1_le ?_
    exact mul_le_mul_of_nonneg_right htypes_le (Nat.cast_nonneg _)
  have hneg_eq : (n + 1 : ℝ) ^ (-(Fintype.card α : ℝ)) =
      ((n + 1 : ℝ) ^ (Fintype.card α))⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [hneg_eq, ge_iff_le, inv_mul_le_iff₀ hn1_pos]
  exact hmul

/-- Low-correlation (`≤ 3/4`) off-diagonal coupling when both marginals have `max ≤ 1/4` (§6.3). -/
lemma low_corr_tag_coupling {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q)
    (hp_max : ∀ x, p x ≤ 1 / 4) (hq_max : ∀ x, q x ≤ 1 / 4) :
    ∃ γ : α × α → ℝ, IsProbDist γ ∧
      (∀ x, ∑ y : α, γ (x, y) = p x) ∧
      (∀ y, ∑ x : α, γ (x, y) = q y) ∧
      (∀ x, γ (x, x) = 0) ∧
      (∀ x y, x ≠ y → (1 / 2 : ℝ) * p x * q y ≤ γ (x, y)) := by
  classical
  let p_res : α → ℝ := fun x => p x - (1 / 2 : ℝ) * p x * (1 - q x)
  let q_res : α → ℝ := fun y => q y - (1 / 2 : ℝ) * (1 - p y) * q y
  have hmass : ∑ x : α, p_res x = ∑ y : α, q_res y := by
    have hp_s : ∑ x : α, p_res x = 1 / 2 + (1 / 2 : ℝ) * ∑ x : α, p x * q x := by
      dsimp [p_res]
      have hpt : ∀ x : α, p x - (1 / 2 : ℝ) * p x * (1 - q x) =
          (1 / 2 : ℝ) * p x + (1 / 2 : ℝ) * (p x * q x) := fun x => by ring
      rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hp.2, mul_one]
    have hq_s : ∑ y : α, q_res y = 1 / 2 + (1 / 2 : ℝ) * ∑ y : α, p y * q y := by
      dsimp [q_res]
      have hpt : ∀ y : α, q y - (1 / 2 : ℝ) * (1 - p y) * q y =
          (1 / 2 : ℝ) * q y + (1 / 2 : ℝ) * (p y * q y) := fun y => by ring
      rw [Finset.sum_congr rfl (fun y _ => hpt y), Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hq.2, mul_one]
    rw [hp_s, hq_s]
  let M : ℝ := ∑ x : α, p_res x
  have hM_pos : 1 / 2 ≤ M := by
    dsimp [M, p_res]
    have hpt : ∀ x : α, p x - (1 / 2 : ℝ) * p x * (1 - q x) =
        (1 / 2 : ℝ) * p x + (1 / 2 : ℝ) * (p x * q x) := fun x => by ring
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hp.2, mul_one]
    have hnn : 0 ≤ ∑ x : α, p x * q x := Finset.sum_nonneg (fun x _ => mul_nonneg (hp.1 x) (hq.1 x))
    linarith
  have hM_gt0 : 0 < M := by linarith
  let p' : α → ℝ := fun x => p_res x / M
  let q' : α → ℝ := fun y => q_res y / M
  have hp'_nn : ∀ x, 0 ≤ p' x := fun x => by
    dsimp [p', p_res]
    refine div_nonneg ?_ hM_gt0.le
    have hq1 : q x ≤ 1 := isProbDist_le_one hq x
    nlinarith [hp.1 x, hq.1 x]
  have hq'_nn : ∀ y, 0 ≤ q' y := fun y => by
    dsimp [q', q_res]
    refine div_nonneg ?_ hM_gt0.le
    have hp1 : p y ≤ 1 := isProbDist_le_one hp y
    nlinarith [hp.1 y, hq.1 y]
  have hp' : IsProbDist p' := ⟨hp'_nn, by
    dsimp [p']; rw [← finset_sum_div]; exact div_self hM_gt0.ne'⟩
  have hq' : IsProbDist q' := ⟨hq'_nn, by
    dsimp [q']; rw [← finset_sum_div, ← hmass]; exact div_self hM_gt0.ne'⟩
  have hsum_le1 : ∀ x, p' x + q' x ≤ 1 := by
    intro x
    dsimp [p', q', p_res, q_res]
    rw [← add_div, div_le_one hM_gt0]
    have h1 : p x - (1 / 2 : ℝ) * p x * (1 - q x) ≤ (5 / 8 : ℝ) * p x := by
      have := hq_max x; nlinarith [hp.1 x]
    have h2 : q x - (1 / 2 : ℝ) * (1 - p x) * q x ≤ (5 / 8 : ℝ) * q x := by
      have := hp_max x; nlinarith [hq.1 x]
    have h3 : (5 / 8 : ℝ) * p x + (5 / 8 : ℝ) * q x ≤ 5 / 16 := by
      nlinarith [hp_max x, hq_max x]
    linarith
  obtain ⟨γ₀, hγ₀, hm1₀, hm2₀, hdiag₀⟩ := off_diagonal_coupling hp' hq' hsum_le1
  let γ : α × α → ℝ := fun xy =>
    (if xy.1 ≠ xy.2 then (1 / 2 : ℝ) * p xy.1 * q xy.2 else 0) + M * γ₀ xy
  have hγ_nn : ∀ xy, 0 ≤ γ xy := fun xy => by
    dsimp [γ]
    have h1 : 0 ≤ if xy.1 ≠ xy.2 then (1 / 2 : ℝ) * p xy.1 * q xy.2 else 0 := by
      split_ifs <;> [exact mul_nonneg (mul_nonneg (by norm_num) (hp.1 _)) (hq.1 _); exact le_rfl]
    exact add_nonneg h1 (mul_nonneg hM_gt0.le (hγ₀.1 _))
  have hm1 : ∀ x, ∑ y : α, γ (x, y) = p x := by
    intro x
    dsimp [γ]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hm1₀ x]
    have hpt : ∑ y : α, (if x ≠ y then (1 / 2 : ℝ) * p x * q y else 0) =
        (1 / 2 : ℝ) * p x * (1 - q x) := by
      have hsplit : ∑ y : α, ((if x ≠ y then (1 / 2 : ℝ) * p x * q y else 0) +
          (if x = y then (1 / 2 : ℝ) * p x * q y else 0)) =
          ∑ y : α, (1 / 2 : ℝ) * p x * q y :=
        Finset.sum_congr rfl (fun y _ => by by_cases h : x = y <;> simp [h])
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hq.2, mul_one] at hsplit
      have hdiag : ∑ y : α, (if x = y then (1 / 2 : ℝ) * p x * q y else 0) =
          (1 / 2 : ℝ) * p x * q x := by simp
      linarith
    rw [hpt, show M * p' x = p_res x from by dsimp [p']; field_simp [hM_gt0.ne']]
    dsimp [p_res]; ring
  have hm2 : ∀ y, ∑ x : α, γ (x, y) = q y := by
    intro y
    dsimp [γ]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hm2₀ y]
    have hpt : ∑ x : α, (if x ≠ y then (1 / 2 : ℝ) * p x * q y else 0) =
        (1 / 2 : ℝ) * (1 - p y) * q y := by
      have hsplit : ∑ x : α, ((if x ≠ y then (1 / 2 : ℝ) * p x * q y else 0) +
          (if x = y then (1 / 2 : ℝ) * p x * q y else 0)) =
          ∑ x : α, (1 / 2 : ℝ) * p x * q y :=
        Finset.sum_congr rfl (fun x _ => by by_cases h : x = y <;> simp [h])
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hp.2, mul_one] at hsplit
      have hdiag : ∑ x : α, (if x = y then (1 / 2 : ℝ) * p x * q y else 0) =
          (1 / 2 : ℝ) * p y * q y := by simp
      linarith
    rw [hpt, show M * q' y = q_res y from by dsimp [q']; field_simp [hM_gt0.ne']]
    dsimp [q_res]; ring
  have hγ_sum : ∑ xy : α × α, γ xy = 1 := by
    rw [Fintype.sum_prod_type]
    calc
      ∑ x : α, ∑ y : α, γ (x, y) = ∑ x : α, p x := Finset.sum_congr rfl (fun x _ => hm1 x)
      _ = 1 := hp.2
  refine ⟨γ, ⟨hγ_nn, hγ_sum⟩, hm1, hm2, fun x => by simp [γ, hdiag₀ x], fun x y hxy => ?_⟩
  have h1 : (if x ≠ y then (1 / 2 : ℝ) * p x * q y else 0) = 1 / 2 * p x * q y :=
    ite_eq_left_of_eq_true _ _ (eq_true hxy)
  dsimp [γ]
  rw [h1]
  linarith [mul_nonneg hM_gt0.le (hγ₀.1 (x, y))]

/-- Left marginal of a joint distribution. -/
noncomputable def margLeft {α β : Type*} [Fintype β] (μ : α × β → ℝ) (a : α) : ℝ :=
  ∑ b : β, μ (a, b)

/-- Right marginal of a joint distribution. -/
noncomputable def margRight {α β : Type*} [Fintype α] (μ : α × β → ℝ) (b : β) : ℝ :=
  ∑ a : α, μ (a, b)

/-- Conditional distribution of `β` given `a : α`. -/
noncomputable def condProb {α β : Type*} [Fintype β] (μ : α × β → ℝ) (a : α) (b : β) : ℝ :=
  if margLeft μ a = 0 then 0 else μ (a, b) / margLeft μ a

lemma margLeft_isProbDist {α β : Type*} [Fintype α] [Fintype β] {μ : α × β → ℝ}
    (hμ : IsProbDist μ) : IsProbDist (margLeft μ) := by
  refine ⟨fun a => Finset.sum_nonneg (fun b _ => hμ.1 (a, b)), ?_⟩
  change ∑ a : α, ∑ b : β, μ (a, b) = 1
  rw [← Fintype.sum_prod_type]
  exact hμ.2

lemma margRight_isProbDist {α β : Type*} [Fintype α] [Fintype β] {μ : α × β → ℝ}
    (hμ : IsProbDist μ) : IsProbDist (margRight μ) := by
  refine ⟨fun b => Finset.sum_nonneg (fun a _ => hμ.1 (a, b)), ?_⟩
  change ∑ b : β, ∑ a : α, μ (a, b) = 1
  rw [Finset.sum_comm, ← Fintype.sum_prod_type]
  exact hμ.2

lemma condProb_isProbDist {α β : Type*} [Fintype α] [Fintype β] {μ : α × β → ℝ}
    (hμ : IsProbDist μ) {a : α} (ha : margLeft μ a ≠ 0) : IsProbDist (condProb μ a) := by
  refine ⟨fun b => by
      unfold condProb; simp only [ha, ↓reduceIte]
      exact div_nonneg (hμ.1 (a, b)) ((margLeft_isProbDist hμ).1 a), ?_⟩
  unfold condProb
  simp only [ha, ↓reduceIte]
  rw [← finset_sum_div]
  exact div_self ha

lemma entropy_chain_rule {α β : Type*} [Fintype α] [Fintype β] {μ : α × β → ℝ}
    (hμ : IsProbDist μ) :
    shannonEntropy μ = shannonEntropy (margLeft μ) +
      ∑ a : α, margLeft μ a * shannonEntropy (condProb μ a) := by
  unfold shannonEntropy
  rw [Fintype.sum_prod_type]
  have hrow : ∀ a : α,
      (-∑ b : β, if μ (a, b) = 0 then 0 else μ (a, b) * log2 (μ (a, b))) =
        -(if margLeft μ a = 0 then 0 else margLeft μ a * log2 (margLeft μ a)) +
          margLeft μ a * (-∑ b : β, if condProb μ a b = 0 then 0
            else condProb μ a b * log2 (condProb μ a b)) := by
    intro a
    by_cases ha : margLeft μ a = 0
    · have h0 : ∀ b : β, μ (a, b) = 0 := fun b =>
        le_antisymm (le_of_not_gt (fun hgt => by
          have hle := Finset.single_le_sum (fun y _ => hμ.1 (a, y)) (Finset.mem_univ b)
          change μ (a, b) ≤ margLeft μ a at hle
          linarith)) (hμ.1 (a, b))
      simp [ha, h0]
    · simp only [ha, ↓reduceIte]
      have hterm : ∀ b : β,
          (if condProb μ a b = 0 then 0 else condProb μ a b * log2 (condProb μ a b)) =
            (if μ (a, b) = 0 then 0 else (μ (a, b) / margLeft μ a) *
              (log2 (μ (a, b)) - log2 (margLeft μ a))) := by
        intro b
        have hc_eq : condProb μ a b = μ (a, b) / margLeft μ a := by simp [condProb, ha]
        by_cases hmb : μ (a, b) = 0
        · simp [hc_eq, hmb]
        · have hc_ne : condProb μ a b ≠ 0 := by rw [hc_eq]; exact div_ne_zero hmb ha
          simp only [hc_ne, ↓reduceIte, hmb]
          rw [hc_eq]
          congr 1
          unfold log2
          rw [Real.log_div hmb ha, sub_div]
      rw [Finset.sum_congr rfl (fun b _ => hterm b)]
      have hmul_sum : margLeft μ a * ∑ b : β, (if μ (a, b) = 0 then 0 else
          (μ (a, b) / margLeft μ a) * (log2 (μ (a, b)) - log2 (margLeft μ a))) =
          (∑ b : β, if μ (a, b) = 0 then 0 else μ (a, b) * log2 (μ (a, b))) -
            margLeft μ a * log2 (margLeft μ a) := by
        rw [Finset.mul_sum]
        have hpt : ∀ b : β, margLeft μ a * (if μ (a, b) = 0 then 0 else
            (μ (a, b) / margLeft μ a) * (log2 (μ (a, b)) - log2 (margLeft μ a))) =
            (if μ (a, b) = 0 then 0 else μ (a, b) * log2 (μ (a, b))) -
              μ (a, b) * log2 (margLeft μ a) := by
          intro b
          by_cases hmb : μ (a, b) = 0
          · simp [hmb]
          · simp only [hmb, ↓reduceIte]
            field_simp [ha]
        rw [Finset.sum_congr rfl (fun b _ => hpt b), Finset.sum_sub_distrib, ← Finset.sum_mul]
        rfl
      linarith
  have hneg : (-∑ a : α, ∑ b : β, if μ (a, b) = 0 then 0 else μ (a, b) * log2 (μ (a, b))) =
      ∑ a : α, (-∑ b : β, if μ (a, b) = 0 then 0 else μ (a, b) * log2 (μ (a, b))) := by
    rw [Finset.sum_neg_distrib]
  rw [hneg, Finset.sum_congr rfl (fun a _ => hrow a), Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]

lemma shannonEntropy_word_le_sum_marginals {X : ℕ} (n : ℕ)
    {μ : Word X n → ℝ} (hμ : IsProbDist μ) :
    shannonEntropy μ ≤
      ∑ i : Fin n, shannonEntropy (fun x : Fin X =>
        ∑ u : Word X n, if u i = x then μ u else 0) := by
  let p : Fin n → Fin X → ℝ := fun i x => ∑ u : Word X n, if u i = x then μ u else 0
  have hp : ∀ i, IsProbDist (p i) := fun i => marginal_isProbDist hμ i
  let π : Word X n → ℝ := fun u => ∏ i : Fin n, p i (u i)
  have hπ : IsProbDist π := by
    refine ⟨fun u => Finset.prod_nonneg (fun i _ => (hp i).1 _), ?_⟩
    dsimp [π]
    have hprod_sum : ∀ (m : ℕ) (q : Fin m → Fin X → ℝ),
        (∑ u : Word X m, ∏ i : Fin m, q i (u i)) = ∏ i : Fin m, ∑ x : Fin X, q i x := by
      intro m q
      induction m with
      | zero => simp
      | succ k ih =>
        have hstep : ∑ u : Fin (k + 1) → Fin X, ∏ i : Fin (k + 1), q i (u i) =
            (∑ x : Fin X, q 0 x) * ∑ v : Fin k → Fin X, ∏ j : Fin k, q j.succ (v j) := by
          have heq : (∑ u : Fin (k + 1) → Fin X, ∏ i : Fin (k + 1), q i (u i)) =
              ∑ x : Fin X, ∑ v : Fin k → Fin X, q 0 x * ∏ j : Fin k, q j.succ (v j) := by
            have hprod_sum :
                (∑ x : Fin X, ∑ v : Fin k → Fin X, q 0 x * ∏ j : Fin k, q j.succ (v j)) =
                ∑ xv : Fin X × (Fin k → Fin X), q 0 xv.1 * ∏ j : Fin k, q j.succ (xv.2 j) :=
              (Fintype.sum_prod_type
                (fun xv : Fin X × (Fin k → Fin X) =>
                  q 0 xv.1 * ∏ j : Fin k, q j.succ (xv.2 j))).symm
            rw [hprod_sum]
            refine (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => Fin X))
              (fun xv => q 0 xv.1 * ∏ j : Fin k, q j.succ (xv.2 j))
              (fun u => ∏ i : Fin (k + 1), q i (u i))
              (fun xv => by simp [Fin.consEquiv, Fin.prod_univ_succ])).symm
          rw [heq]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rw [hstep, Fin.prod_univ_succ]
        congr 1
        exact ih (fun j => q j.succ)
    rw [hprod_sum n p]
    exact Finset.prod_eq_one (fun i _ => (hp i).2)
  have hac : ∀ u, μ u ≠ 0 → 0 < π u := by
    intro u hu
    have hu_pos : 0 < μ u := lt_of_le_of_ne (hμ.1 u) (Ne.symm hu)
    refine Finset.prod_pos (fun i _ => ?_)
    have hle : μ u ≤ p i (u i) := by
      dsimp [p]
      calc
        μ u = if u i = u i then μ u else 0 := by simp
        _ ≤ ∑ v : Word X n, (if v i = u i then μ v else 0) :=
            Finset.single_le_sum (f := fun v : Word X n => if v i = u i then μ v else 0)
              (fun v _ => by split_ifs <;> [exact hμ.1 v; exact le_rfl]) (Finset.mem_univ u)
    exact lt_of_lt_of_le hu_pos hle
  have hkl : 0 ≤ klDiv μ π := klDiv_nonneg hμ hπ hac
  have hkl_eq : klDiv μ π = (∑ i : Fin n, shannonEntropy (p i)) - shannonEntropy μ := by
    unfold klDiv shannonEntropy
    have hpt : ∀ u : Word X n, (if μ u = 0 then (0 : ℝ) else μ u * log2 (μ u / π u)) =
        (if μ u = 0 then 0 else μ u * log2 (μ u)) -
          ∑ i : Fin n, (if p i (u i) = 0 then 0 else μ u * log2 (p i (u i))) := by
      intro u
      by_cases hu : μ u = 0
      · simp [hu]
      · have hπ_pos : 0 < π u := hac u hu
        have hp_pos : ∀ i, 0 < p i (u i) := fun i => by
          have hu_pos : 0 < μ u := lt_of_le_of_ne (hμ.1 u) (Ne.symm hu)
          have hle : μ u ≤ p i (u i) := by
            dsimp [p]
            calc
              μ u = if u i = u i then μ u else 0 := by simp
              _ ≤ ∑ v : Word X n, (if v i = u i then μ v else 0) :=
                  Finset.single_le_sum (f := fun v : Word X n => if v i = u i then μ v else 0)
                    (fun v _ => by split_ifs <;> [exact hμ.1 v; exact le_rfl])
                    (Finset.mem_univ u)
          exact lt_of_lt_of_le hu_pos hle
        simp only [hu, ↓reduceIte]
        have hterm_i : ∑ i : Fin n, (if p i (u i) = 0 then 0 else μ u * log2 (p i (u i))) =
            μ u * ∑ i : Fin n, log2 (p i (u i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by simp [(hp_pos i).ne'])
        rw [hterm_i]
        have hlog_eq : log2 (μ u / π u) = log2 (μ u) - ∑ i : Fin n, log2 (p i (u i)) := by
          unfold log2
          rw [Real.log_div hu hπ_pos.ne']
          have hlog_prod : Real.log (π u) = ∑ i : Fin n, Real.log (p i (u i)) := by
            dsimp [π]
            exact Real.log_prod (fun i _ => (hp_pos i).ne')
          rw [hlog_prod, sub_div, finset_sum_div]
        rw [hlog_eq]; ring
    rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_sub_distrib]
    have hswap : ∑ u : Word X n, ∑ i : Fin n,
          (if p i (u i) = 0 then 0 else μ u * log2 (p i (u i))) =
        ∑ i : Fin n, ∑ x : Fin X, (if p i x = 0 then 0 else p i x * log2 (p i x)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hfib : ∑ u : Word X n, (if p i (u i) = 0 then 0 else μ u * log2 (p i (u i))) =
          ∑ x : Fin X, ∑ u ∈ Finset.univ.filter (fun u : Word X n => u i = x),
            (if p i x = 0 then 0 else μ u * log2 (p i x)) := by
        rw [← Finset.sum_fiberwise Finset.univ (fun u : Word X n => u i)
          (fun u => if p i (u i) = 0 then 0 else μ u * log2 (p i (u i)))]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun u hu => by
          rw [(Finset.mem_filter.mp hu).2]))
      rw [hfib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hpx : p i x = 0
      · simp [hpx]
      · simp only [hpx, ↓reduceIte, ← Finset.sum_mul]
        congr 1
        dsimp [p]
        rw [← Finset.sum_filter]
    rw [hswap, Finset.sum_neg_distrib]
    ring
  linarith

/-! ### Permutation 3-Coloring (§3.5) and One-Coordinate Domination (§3.4, Eq. 3.1) -/

/-- Any permutation on `Fin n` has a 3-coloring `c` where `c v = c (π⁻¹ v) ↔ π v = v`. -/
lemma perm_three_coloring (n : ℕ) (π : Equiv.Perm (Fin n)) :
    ∃ c : Fin n → Fin 3, ∀ v : Fin n, c v = c (π.symm v) ↔ π v = v := by
  classical
  have hgen : ∀ (m : ℕ) (S : Finset (Fin n)), S.card ≤ m →
      (∀ x ∈ S, π x ∈ S) →
      ∃ c : Fin n → Fin 3, ∀ v ∈ S, c v = c (π.symm v) ↔ π v = v := by
    intro m
    induction m with
    | zero =>
      intro S hm _
      have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
      subst hS
      exact ⟨fun _ => 0, fun v hv => by simp at hv⟩
    | succ k ih =>
      intro S hm hinv
      by_cases hSne : S = ∅
      · subst hSne
        exact ⟨fun _ => 0, fun v hv => by simp at hv⟩
      · obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
        have hpow_mem : ∀ j : ℕ, (π ^ j) x0 ∈ S := by
          intro j
          induction j with
          | zero => simpa using hx0
          | succ j ihj =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            exact hinv _ ihj
        have hpow_inv : ∀ j : ℕ, ((π ^ j) x0) ∈ S := hpow_mem
        have hex_per : ∃ L : ℕ, 0 < L ∧ (π ^ L) x0 = x0 := by
          have hinj_fail : ¬ Function.Injective (fun j : Fin (n + 1) => (π ^ j.1) x0) := by
            intro hinj
            have hcard := Fintype.card_le_of_injective _ hinj
            simp at hcard
          unfold Function.Injective at hinj_fail
          have hex : ∃ a b : Fin (n + 1), (π ^ a.1) x0 = (π ^ b.1) x0 ∧ a ≠ b := by
            by_contra hnone
            exact hinj_fail (fun a b hab => by
              by_contra hne
              exact hnone ⟨a, b, hab, hne⟩)
          obtain ⟨a, b, hab, hne⟩ := hex
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · refine ⟨b.1 - a.1, by omega, ?_⟩
            have hadd : (π ^ a.1) ((π ^ (b.1 - a.1)) x0) = (π ^ a.1) x0 := by
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, hab]
            exact (π ^ a.1).injective hadd
          · refine ⟨a.1 - b.1, by omega, ?_⟩
            have hadd : (π ^ b.1) ((π ^ (a.1 - b.1)) x0) = (π ^ b.1) x0 := by
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le, ← hab]
            exact (π ^ b.1).injective hadd
        let L : ℕ := Nat.find hex_per
        have hL_spec : 0 < L ∧ (π ^ L) x0 = x0 := Nat.find_spec hex_per
        have hL_min : ∀ d, 0 < d → d < L → (π ^ d) x0 ≠ x0 := fun d hd0 hdl =>
          fun heq => Nat.find_min hex_per hdl ⟨hd0, heq⟩
        let orb : Finset (Fin n) := (Finset.range L).image (fun i => (π ^ i) x0)
        have horb_sub : orb ⊆ S := by
          intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact hpow_mem i
        have horb_inj : ∀ i j : ℕ, i < L → j < L → (π ^ i) x0 = (π ^ j) x0 → i = j := by
          intro i j hi hj heq
          by_contra hne
          rcases lt_or_gt_of_ne hne with hij | hji
          · have hper : (π ^ (j - i)) x0 = x0 := by
              have h1 : (π ^ i) ((π ^ (j - i)) x0) = (π ^ i) x0 := by
                rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le, heq]
              exact (π ^ i).injective h1
            exact hL_min (j - i) (by omega) (by omega) hper
          · have hper : (π ^ (i - j)) x0 = x0 := by
              have h1 : (π ^ j) ((π ^ (i - j)) x0) = (π ^ j) x0 := by
                rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hji.le, ← heq]
              exact (π ^ j).injective h1
            exact hL_min (i - j) (by omega) (by omega) hper
        have horb_inv : ∀ x ∈ orb, π x ∈ orb := by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          have hiL : i < L := Finset.mem_range.mp hi
          rw [← Equiv.Perm.mul_apply, ← pow_succ']
          by_cases hi1 : i + 1 < L
          · exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr hi1, rfl⟩
          · have heqL : i + 1 = L := by omega
            rw [heqL, hL_spec.2]
            exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL_spec.1, by simp⟩
        have horb_symm : ∀ x ∈ orb, π.symm x ∈ orb := by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          have hiL : i < L := Finset.mem_range.mp hi
          cases i with
          | zero =>
            simp only [pow_zero, Equiv.Perm.coe_one, id_eq]
            refine Finset.mem_image.mpr ⟨L - 1, Finset.mem_range.mpr (by omega), ?_⟩
            apply π.injective
            rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
              Nat.sub_add_cancel hL_spec.1, hL_spec.2]
          | succ i' =>
            refine Finset.mem_image.mpr ⟨i', Finset.mem_range.mpr (by omega), ?_⟩
            apply π.injective
            rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ']
        let S' := S \ orb
        have hS'_inv : ∀ x ∈ S', π x ∈ S' := by
          intro x hx
          rw [Finset.mem_sdiff] at hx ⊢
          refine ⟨hinv x hx.1, fun hpi => hx.2 ?_⟩
          have hsym := horb_symm (π x) hpi
          simpa using hsym
        have hx0_orb : x0 ∈ orb :=
          Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL_spec.1, by simp⟩
        have hS'_card : S'.card ≤ k := by
          have hsub : orb ⊆ S := horb_sub
          have hcard_eq : S'.card = S.card - orb.card := Finset.card_sdiff_of_subset hsub
          have hpos : 0 < orb.card := Finset.card_pos.mpr ⟨x0, hx0_orb⟩
          omega
        obtain ⟨c', hc'⟩ := ih S' hS'_card hS'_inv
        let idxOf : Fin n → ℕ := fun v =>
          ((List.range L).find? (fun i => decide ((π ^ i) x0 = v))).getD 0
        have hidxOf_spec : ∀ {i : ℕ}, i < L → idxOf ((π ^ i) x0) = i := by
          intro i hiL
          dsimp [idxOf]
          have hfind : (List.range L).find? (fun j => decide ((π ^ j) x0 = (π ^ i) x0)) =
              some i := by
            rw [List.find?_eq_some_iff_append]
            refine ⟨decide_eq_true rfl, ?_⟩
            refine ⟨List.range i, (List.range (L - i - 1)).map (fun t => i + 1 + t), ?_, ?_⟩
            · have hL_split : L = i + (L - i) := by omega
              conv_lhs => rw [hL_split, List.range_add]
              congr 1
              have hLm : L - i = 1 + (L - i - 1) := by omega
              conv_lhs =>
                rw [hLm, List.range_add, List.map_append, show List.range 1 = [0] from rfl,
                  List.map_singleton, add_zero, List.singleton_append, List.map_map]
              congr 1
              refine List.map_congr_left (fun t _ => by simp [add_assoc])
            · intro j hj
              have hj_lt : j < i := List.mem_range.mp hj
              have hne : (π ^ j) x0 ≠ (π ^ i) x0 := fun heq => by
                have := horb_inj j i (by omega) hiL heq
                omega
              simp [hne]
          rw [hfind]; rfl
        let orbColor : ℕ → Fin 3 := fun i =>
          if L = 1 then 0 else if i = L - 1 then 2 else if i % 2 = 0 then 0 else 1
        let c : Fin n → Fin 3 := fun v => if v ∈ orb then orbColor (idxOf v) else c' v
        refine ⟨c, fun v hv => ?_⟩
        by_cases hv_orb : v ∈ orb
        · have hv_sym : π.symm v ∈ orb := horb_symm v hv_orb
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv_orb
          have hiL : i < L := Finset.mem_range.mp hi
          have hprev_eq : π.symm ((π ^ i) x0) =
              (π ^ (if i = 0 then L - 1 else i - 1)) x0 := by
            apply π.injective
            rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ']
            by_cases hi0 : i = 0
            · subst hi0
              simp only [↓reduceIte, pow_zero, Equiv.Perm.coe_one, id_eq]
              rw [Nat.sub_add_cancel hL_spec.1, hL_spec.2]
            · simp only [hi0, ↓reduceIte]
              rw [Nat.sub_add_cancel (by omega)]
          have hprev_lt : (if i = 0 then L - 1 else i - 1) < L := by
            split_ifs <;> omega
          have hcv : c ((π ^ i) x0) = orbColor i := by
            dsimp [c]
            simp only [hv_orb, ↓reduceIte, hidxOf_spec hiL]
          have hcsym : c (π.symm ((π ^ i) x0)) =
              orbColor (if i = 0 then L - 1 else i - 1) := by
            rw [hprev_eq]
            dsimp [c]
            have hmem_p : (π ^ (if i = 0 then L - 1 else i - 1)) x0 ∈ orb := by
              rw [← hprev_eq]; exact hv_sym
            simp only [hmem_p, ↓reduceIte, hidxOf_spec hprev_lt]
          rw [hcv, hcsym]
          by_cases hL1 : L = 1
          · have hi0 : i = 0 := by omega
            have hpi : π ((π ^ i) x0) = (π ^ i) x0 := by
              subst hi0; simpa [hL1, pow_one] using hL_spec.2
            simpa [orbColor, hL1, hi0] using hpi
          · have hL2 : 2 ≤ L := by omega
            have hpi_ne : π ((π ^ i) x0) ≠ (π ^ i) x0 := by
              intro hfix
              have hx0_fix : π x0 = x0 := by
                have h1 : (π ^ i) (π x0) = (π ^ i) x0 := by
                  rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
                  exact hfix
                exact (π ^ i).injective h1
              exact hL_min 1 zero_lt_one hL2 (by simpa using hx0_fix)
            have hcol_ne : orbColor i ≠ orbColor (if i = 0 then L - 1 else i - 1) := by
              dsimp [orbColor]
              simp only [hL1, ↓reduceIte]
              by_cases hi0 : i = 0
              · subst hi0
                have hm : L - 1 ≠ 0 := by omega
                simp only [hm.symm, Nat.zero_mod, ↓reduceIte]
                decide
              · by_cases hi_last : i = L - 1
                · subst hi_last
                  have hm1 : (L - 1 = 0) = False := eq_false (by omega)
                  have hm2 : (L - 1 - 1 = L - 1) = False := eq_false (by omega)
                  simp only [hm1, hm2, ↓reduceIte]
                  split_ifs <;> decide
                · have hm1 : i - 1 ≠ L - 1 := by omega
                  have hpar : (i - 1) % 2 ≠ i % 2 := by omega
                  simp only [hi0, hi_last, hm1, ↓reduceIte]
                  by_cases he : i % 2 = 0
                  · have ho : (i - 1) % 2 ≠ 0 := by omega
                    simp only [he, ho, ↓reduceIte]; decide
                  · have ho : (i - 1) % 2 = 0 := by omega
                    simp only [he, ho, ↓reduceIte]; decide
            simp [hcol_ne, hpi_ne]
        · have hv_S' : v ∈ S' := Finset.mem_sdiff.mpr ⟨hv, hv_orb⟩
          have hv_sym' : π.symm v ∉ orb := fun h => by
            exact hv_orb (by simpa using horb_inv (π.symm v) h)
          dsimp [c]
          simp only [hv_orb, hv_sym', ↓reduceIte]
          exact hc' v hv_S'
  obtain ⟨c, hc⟩ := hgen n Finset.univ (by simp) (fun _ _ => Finset.mem_univ _)
  exact ⟨c, fun v => hc v (Finset.mem_univ v)⟩

/-! ### TV-Lipschitz of `d_U, V, F, Ψ` & One-Coordinate Domination (§3.4, Eq. 3.1) -/

lemma tvDist_marginal_le_prob_ne {α : Type*} [Fintype α] [DecidableEq α] {γ : α × α → ℝ}
    (hγ : IsProbDist γ) :
    tvDist (margLeft γ) (margRight γ) ≤ ∑ xy : α × α, if xy.1 ≠ xy.2 then γ xy else 0 := by
  classical
  let S := Finset.univ.filter (fun x : α => margRight γ x ≤ margLeft γ x)
  have htv := (tvDist_pos_sum_eq (margLeft_isProbDist hγ) (margRight_isProbDist hγ)).1
  change tvDist (margLeft γ) (margRight γ) = ∑ x ∈ S, (margLeft γ x - margRight γ x) at htv
  rw [htv]
  have hterm : ∀ x : α, margLeft γ x - margRight γ x ≤
      ∑ y : α, (if x ≠ y then γ (x, y) else 0) := by
    intro x
    unfold margLeft margRight
    have h1 : ∑ y : α, γ (x, y) = γ (x, x) + ∑ y : α, (if x ≠ y then γ (x, y) else 0) := by
      have hs : ∑ y : α, γ (x, y) =
          (∑ y : α, if x = y then γ (x, y) else 0) +
            ∑ y : α, if x ≠ y then γ (x, y) else 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun y _ => by by_cases h : x = y <;> simp [h])
      rw [hs]
      simp
    have h2 : γ (x, x) ≤ ∑ y : α, γ (y, x) :=
      Finset.single_le_sum (fun y _ => hγ.1 (y, x)) (Finset.mem_univ x)
    linarith
  calc
    ∑ x ∈ S, (margLeft γ x - margRight γ x)
        ≤ ∑ x ∈ S, ∑ y : α, (if x ≠ y then γ (x, y) else 0) :=
          Finset.sum_le_sum (fun x _ => hterm x)
    _ ≤ ∑ x : α, ∑ y : α, (if x ≠ y then γ (x, y) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun x _ _ =>
            Finset.sum_nonneg (fun y _ => by split_ifs <;> [exact hγ.1 _; exact le_rfl]))
    _ = ∑ xy : α × α, (if xy.1 ≠ xy.2 then γ xy else 0) := by
          rw [Fintype.sum_prod_type]

lemma tvDist_pushforward_le {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    {μ μ' : Ω → ℝ} (_hμ : ∀ ω, 0 ≤ μ ω) (_hμ' : ∀ ω, 0 ≤ μ' ω) (f : Ω → α) :
    let p := fun x => ∑ ω : Ω, if f ω = x then μ ω else 0
    let p' := fun x => ∑ ω : Ω, if f ω = x then μ' ω else 0
    tvDist p p' ≤ tvDist μ μ' := by
  intro p p'
  unfold tvDist
  have hstep : ∑ x : α, |p x - p' x| ≤ ∑ ω : Ω, |μ ω - μ' ω| := by
    calc
      ∑ x : α, |∑ ω : Ω, (if f ω = x then μ ω else 0) -
          ∑ ω : Ω, (if f ω = x then μ' ω else 0)|
          = ∑ x : α, |∑ ω : Ω, (if f ω = x then μ ω - μ' ω else 0)| := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [← Finset.sum_sub_distrib]
              congr 1
              exact Finset.sum_congr rfl (fun ω _ => by split_ifs <;> ring)
      _ ≤ ∑ x : α, ∑ ω : Ω, (if f ω = x then |μ ω - μ' ω| else 0) := by
            refine Finset.sum_le_sum (fun x _ => ?_)
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
            exact Finset.sum_le_sum (fun ω _ => by split_ifs <;> simp)
      _ = ∑ ω : Ω, ∑ x : α, (if f ω = x then |μ ω - μ' ω| else 0) := Finset.sum_comm
      _ = ∑ ω : Ω, |μ ω - μ' ω| := Finset.sum_congr rfl (fun ω _ => by simp)
  linarith

lemma dU_R_lip {q : ℕ} (p₁ p₂ : Fin q → ℝ) :
    |dU_R p₁ - dU_R p₂| ≤ tvDist p₁ p₂ := by
  unfold dU_R tvDist
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  rw [abs_mul, abs_of_nonneg (by norm_num)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun x _ => ?_))
  simpa using abs_abs_sub_abs_le_abs_sub (p₁ x - 1 / (q : ℝ)) (p₂ x - 1 / (q : ℝ))

lemma sup'_probDist_lip {q : ℕ} (hq : 0 < q) {p₁ p₂ : Fin q → ℝ}
    (hp₁ : IsProbDist p₁) (hp₂ : IsProbDist p₂) :
    let ne := Finset.univ_nonempty_iff.mpr ⟨⟨0, hq⟩⟩
    |Finset.univ.sup' ne p₁ - Finset.univ.sup' ne p₂| ≤ tvDist p₁ p₂ := by
  intro ne
  have h12 : Finset.univ.sup' ne p₁ - Finset.univ.sup' ne p₂ ≤ tvDist p₁ p₂ := by
    refine sub_le_iff_le_add.mpr (Finset.sup'_le ne _ (fun x hx => ?_))
    have hle_tv : p₁ x - p₂ x ≤ tvDist p₁ p₂ := by
      let S := Finset.univ.filter (fun y : Fin q => p₂ y ≤ p₁ y)
      have htv := (tvDist_pos_sum_eq hp₁ hp₂).1
      change tvDist p₁ p₂ = ∑ y ∈ S, (p₁ y - p₂ y) at htv
      by_cases hmem : x ∈ S
      · rw [htv]
        exact Finset.single_le_sum (fun y hy => sub_nonneg.mpr (Finset.mem_filter.mp hy).2) hmem
      · have hlt : p₁ x < p₂ x := by
          by_contra hge
          exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, not_lt.mp hge⟩)
        linarith [tvDist_nonneg p₁ p₂]
    linarith [Finset.le_sup' p₂ hx]
  have h21 : Finset.univ.sup' ne p₂ - Finset.univ.sup' ne p₁ ≤ tvDist p₁ p₂ := by
    rw [tvDist_symm]
    refine sub_le_iff_le_add.mpr (Finset.sup'_le ne _ (fun x hx => ?_))
    have hle_tv : p₂ x - p₁ x ≤ tvDist p₂ p₁ := by
      let S := Finset.univ.filter (fun y : Fin q => p₁ y ≤ p₂ y)
      have htv := (tvDist_pos_sum_eq hp₂ hp₁).1
      change tvDist p₂ p₁ = ∑ y ∈ S, (p₂ y - p₁ y) at htv
      by_cases hmem : x ∈ S
      · rw [htv]
        exact Finset.single_le_sum (fun y hy => sub_nonneg.mpr (Finset.mem_filter.mp hy).2) hmem
      · have hlt : p₂ x < p₁ x := by
          by_contra hge
          exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, not_lt.mp hge⟩)
        linarith [tvDist_nonneg p₂ p₁]
    linarith [Finset.le_sup' p₁ hx]
  exact abs_le.mpr ⟨by linarith, h12⟩

lemma V_R_lip {q : ℕ} (hq : 0 < q) {p₁ p₂ : Fin q → ℝ}
    (hp₁ : IsProbDist p₁) (hp₂ : IsProbDist p₂) :
    |V_R hq p₁ - V_R hq p₂| ≤ tvDist p₁ p₂ := by
  unfold V_R
  have hmin : ∀ a1 a2 b1 b2 : ℝ, |min a1 b1 - min a2 b2| ≤ max |a1 - a2| |b1 - b2| := by
    intro a1 a2 b1 b2
    set M := max |a1 - a2| |b1 - b2|
    have ha : |a1 - a2| ≤ M := le_max_left _ _
    have hb : |b1 - b2| ≤ M := le_max_right _ _
    have ha' := abs_le.mp ha
    have hb' := abs_le.mp hb
    rw [abs_le]
    constructor
    · have hle : min a2 b2 - M ≤ min a1 b1 :=
        le_min (by linarith [min_le_left a2 b2, ha'.1, ha'.2])
          (by linarith [min_le_right a2 b2, hb'.1, hb'.2])
      linarith
    · have hle : min a1 b1 - M ≤ min a2 b2 :=
        le_min (by linarith [min_le_left a1 b1, ha'.1, ha'.2])
          (by linarith [min_le_right a1 b1, hb'.1, hb'.2])
      linarith
  refine le_trans (hmin _ _ _ _) (max_le ?_ ?_)
  · have hsup := sup'_probDist_lip hq hp₁ hp₂
    simpa [abs_sub_comm] using hsup
  · have hd := dU_R_lip p₁ p₂
    simpa [sub_sub_sub_cancel_right] using hd

lemma F_R_lip {q : ℕ} (p₁ p₂ : Fin q → ℝ) :
    |F_R p₁ - F_R p₂| ≤ 4 * tvDist p₁ p₂ := by
  unfold F_R
  have h1 : ∀ x y : ℝ, |min 1 (max 0 (2 - 4 * x)) - min 1 (max 0 (2 - 4 * y))| ≤ 4 * |x - y| := by
    intro x y
    have hmin_le : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := by
      intro a b
      have hab := abs_le.mp (le_refl |a - b|)
      rw [abs_le]
      constructor
      · have hle : min 1 b - |a - b| ≤ min 1 a :=
          le_min (by linarith [min_le_left 1 b, abs_nonneg (a - b)])
            (by linarith [min_le_right 1 b, hab.1, hab.2])
        linarith
      · have hle : min 1 a - |a - b| ≤ min 1 b :=
          le_min (by linarith [min_le_left 1 a, abs_nonneg (a - b)])
            (by linarith [min_le_right 1 a, hab.1, hab.2])
        linarith
    have hmax_le : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := by
      intro a b
      have hab := abs_le.mp (le_refl |a - b|)
      rw [abs_le]
      constructor
      · have hle : max 0 b ≤ max 0 a + |a - b| :=
          max_le (by linarith [le_max_left 0 a, abs_nonneg (a - b)])
            (by linarith [le_max_right 0 a, hab.1, hab.2])
        linarith
      · have hle : max 0 a ≤ max 0 b + |a - b| :=
          max_le (by linarith [le_max_left 0 b, abs_nonneg (a - b)])
            (by linarith [le_max_right 0 b, hab.1, hab.2])
        linarith
    refine le_trans (hmin_le _ _) (le_trans (hmax_le _ _) ?_)
    have hsub : (2 - 4 * x) - (2 - 4 * y) = -4 * (x - y) := by ring
    rw [hsub, abs_mul]
    norm_num
  exact le_trans (h1 (dU_R p₁) (dU_R p₂)) (by linarith [dU_R_lip p₁ p₂])

lemma F_R_bounds {q : ℕ} (p : Fin q → ℝ) : 0 ≤ F_R p ∧ F_R p ≤ 1 := by
  unfold F_R
  exact ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩

lemma abs_psiPolyR_le_K (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (j : ℕ)
    {zRaw : Fin 3 → ℝ} {zSig : Fin (3 * (P.nOps - 1) + 1) → ℝ}
    (hzR : ∀ i, 0 ≤ zRaw i ∧ zRaw i ≤ 1)
    (hzS : ∀ ℓ, 0 ≤ zSig ℓ ∧ zSig ℓ ≤ 1) :
    |psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j zRaw zSig| ≤
      (P.K : ℝ) := by
  let _ := hm
  let _ := hn
  unfold psiPolyR
  set readF : ℕ → Fin 3 → ℝ := fun u i =>
    if u = 0 then zRaw i
    else if h : 3 * (u - 1) + i.1 < 3 * (P.nOps - 1) + 1 then
      zSig ⟨3 * (u - 1) + i.1, h⟩
    else 0
  have hrf : ∀ u i, 0 ≤ readF u i ∧ readF u i ≤ 1 := fun u i => by
    dsimp [readF]
    split_ifs with h1 h2
    · exact hzR i
    · exact hzS _
    · exact ⟨le_rfl, zero_le_one⟩
  have h1 : |1 - (if T.accept (colorMatchVec P.mWords j) then (1 : ℝ) else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  have h2 : |∑ r : Fin P.mWords,
      if colorMatchBit j r.1 then (readF (wordNameIdx T r.1) 0 - zRaw 0) ^ 2 else 0| ≤
      (P.mWords : ℝ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      ∑ r : Fin P.mWords, _ ≤ ∑ _r : Fin P.mWords, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun r _ => ?_)
          split_ifs
          · have ha := hrf (wordNameIdx T r.1) 0; have hb := hzR 0
            rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
          · norm_num
      _ = (P.mWords : ℝ) := by simp
  have hprod_diff : ∀ a b c d : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      0 ≤ c → c ≤ 1 → 0 ≤ d → d ≤ 1 → |a * b - c * d| ≤ 1 := by
    intro a b c d ha0 ha1 hb0 hb1 hc0 hc1 hd0 hd1
    rw [abs_le]; constructor <;> nlinarith
  have hcol_diff : ∀ e1 e2 a b c d f g : ℝ,
      (e1 = 0 ∨ e1 = 1) → (e2 = 0 ∨ e2 = 1) →
      0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
      0 ≤ d → d ≤ 1 → 0 ≤ f → f ≤ 1 → 0 ≤ g → g ≤ 1 →
      |e1 * a * (b - c) - e2 * d * (f - g)| ≤ 2 := by
    intro e1 e2 a b c d f g he1 he2 ha0 ha1 hb0 hb1 hc0 hc1 hd0 hd1 hf0 hf1 hg0 hg1
    have h1x : |e1 * a * (b - c)| ≤ 1 := by
      rcases he1 with rfl | rfl
      · simp
      · rw [one_mul, abs_mul, abs_of_nonneg ha0]
        have hbc : |b - c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith
    have h2x : |e2 * d * (f - g)| ≤ 1 := by
      rcases he2 with rfl | rfl
      · simp
      · rw [one_mul, abs_mul, abs_of_nonneg hd0]
        have hfg : |f - g| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith
    exact le_trans (abs_sub _ _) (by linarith)
  have hrel : |∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) *
      (readF (opRelList T)[idx].1 0 * readF (opRelList T)[idx].2.1 1 -
        readF (opRelList T)[idx].2.2 0 * readF 0 1)| ≤
      2 * ∑ idx ∈ Finset.range (opRelList T).length, ((2 ^ idx : ℕ) : ℝ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      ∑ idx : Fin (opRelList T).length, _
          ≤ ∑ idx : Fin (opRelList T).length, (2 : ℝ) * ((2 ^ idx.1 : ℕ) : ℝ) := by
            refine Finset.sum_le_sum (fun idx _ => ?_)
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            let u1 := (opRelList T)[idx].1
            let u2 := (opRelList T)[idx].2.1
            let u3 := (opRelList T)[idx].2.2
            have hd := hprod_diff (readF u1 0) (readF u2 1) (readF u3 0) (readF 0 1)
              (hrf u1 0).1 (hrf u1 0).2 (hrf u2 1).1 (hrf u2 1).2
              (hrf u3 0).1 (hrf u3 0).2 (hrf 0 1).1 (hrf 0 1).2
            linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (2 ^ idx.1) : (0 : ℝ) ≤ _)]
      _ = 2 * ∑ idx ∈ Finset.range (opRelList T).length, ((2 ^ idx : ℕ) : ℝ) := by
            rw [← Finset.mul_sum,
              Fin.sum_univ_eq_sum_range (fun idx : ℕ => ((2 ^ idx : ℕ) : ℝ))]
  have hdiag : |∑ u : Fin P.nOps, ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) *
      (readF u.1 0 * readF u.1 2 - readF 0 0 * readF 0 2)| ≤
      2 * ∑ u ∈ Finset.range P.nOps, ((2 ^ ((opRelList T).length + u) : ℕ) : ℝ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      ∑ u : Fin P.nOps, _
          ≤ ∑ u : Fin P.nOps, (2 : ℝ) * ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) := by
            refine Finset.sum_le_sum (fun u _ => ?_)
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have hd := hprod_diff (readF u.1 0) (readF u.1 2) (readF 0 0) (readF 0 2)
              (hrf u.1 0).1 (hrf u.1 0).2 (hrf u.1 2).1 (hrf u.1 2).2
              (hrf 0 0).1 (hrf 0 0).2 (hrf 0 2).1 (hrf 0 2).2
            linarith [mul_le_mul_of_nonneg_left hd
              (Nat.cast_nonneg ((2 ^ ((opRelList T).length + u.1) : ℕ)) : (0 : ℝ) ≤ _)]
      _ = 2 * ∑ u ∈ Finset.range P.nOps, ((2 ^ ((opRelList T).length + u) : ℕ) : ℝ) := by
            rw [← Finset.mul_sum,
              Fin.sum_univ_eq_sum_range (fun u : ℕ => ((2 ^ ((opRelList T).length + u) : ℕ) : ℝ))]
  have hcol : |∑ rd : Fin P.mWords × Fin 3,
      let r := rd.1.1; let d := rd.2; let p := colorPairAt j r
      let bEq : ℝ := if p.2 = d then 1 else 0
      let cEq : ℝ := if p.1 = d then 1 else 0
      let idx := (opRelList T).length + P.nOps + 3 * r + d.1
      ((2 ^ idx : ℕ) : ℝ) *
        (bEq * readF (wordNameIdx T r) 0 *
          (readF (wordNameIdx T r) 1 - readF (wordNameIdx T r) 2) -
          cEq * readF 0 0 * (readF 0 1 - readF 0 2))| ≤
      2 * ∑ t ∈ Finset.range (3 * P.mWords),
        ((2 ^ ((opRelList T).length + P.nOps + t) : ℕ) : ℝ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hbij : (∑ rd : Fin P.mWords × Fin 3,
        ((2 ^ ((opRelList T).length + P.nOps + (3 * rd.1.1 + rd.2.1)) : ℕ) : ℝ)) =
        ∑ t ∈ Finset.range (3 * P.mWords),
          ((2 ^ ((opRelList T).length + P.nOps + t) : ℕ) : ℝ) := by
      have hind : ∀ (m : ℕ) (f : ℕ → ℝ),
          (∑ rd : Fin m × Fin 3, f (3 * rd.1.1 + rd.2.1)) =
            ∑ t ∈ Finset.range (3 * m), f t := by
        intro m f; induction m with
        | zero => simp
        | succ k ih =>
          rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
          have hhead : (∑ x : Fin k, ∑ y : Fin 3, f (3 * (x.castSucc : Fin (k + 1)).1 + y.1)) =
              ∑ t ∈ Finset.range (3 * k), f t := by
            simpa [Fintype.sum_prod_type] using ih
          have htail : (∑ y : Fin 3, f (3 * (Fin.last k : Fin (k + 1)).1 + y.1)) =
              f (3 * k) + f (3 * k + 1) + f (3 * k + 2) := by
            simp [Fin.sum_univ_three, add_assoc]
          have hrng : ∑ t ∈ Finset.range (3 * (k + 1)), f t =
              (∑ t ∈ Finset.range (3 * k), f t) +
                (f (3 * k) + f (3 * k + 1) + f (3 * k + 2)) := by
            rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 from by omega,
              Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]; ring
          rw [hhead, htail, hrng]
      exact hind P.mWords (fun t => ((2 ^ ((opRelList T).length + P.nOps + t) : ℕ) : ℝ))
    calc
      ∑ rd : Fin P.mWords × Fin 3, _ ≤
          ∑ rd : Fin P.mWords × Fin 3, (2 : ℝ) *
            ((2 ^ ((opRelList T).length + P.nOps + (3 * rd.1.1 + rd.2.1)) : ℕ) : ℝ) := by
        refine Finset.sum_le_sum (fun rd _ => ?_)
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        let r := rd.1.1; let d := rd.2; let p := colorPairAt j r
        let e1 : ℝ := if p.2 = d then 1 else 0
        let e2 : ℝ := if p.1 = d then 1 else 0
        let w := wordNameIdx T r
        have hc := hcol_diff e1 e2 (readF w 0) (readF w 1) (readF w 2)
          (readF 0 0) (readF 0 1) (readF 0 2)
          (by dsimp [e1]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl])
          (by dsimp [e2]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl])
          (hrf w 0).1 (hrf w 0).2 (hrf w 1).1 (hrf w 1).2 (hrf w 2).1 (hrf w 2).2
          (hrf 0 0).1 (hrf 0 0).2 (hrf 0 1).1 (hrf 0 1).2 (hrf 0 2).1 (hrf 0 2).2
        rw [show (opRelList T).length + P.nOps + 3 * rd.1.1 + rd.2.1 =
            (opRelList T).length + P.nOps + (3 * rd.1.1 + rd.2.1) from by omega]
        rw [mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
      _ = 2 * ∑ rd : Fin P.mWords × Fin 3, _ := (Finset.mul_sum _ _ _).symm
      _ = 2 * ∑ t ∈ Finset.range (3 * P.mWords), _ := by rw [hbij]
  have hK_split :
      ((∑ idx ∈ Finset.range (opRelList T).length, ((2 ^ idx : ℕ) : ℝ)) +
        ∑ u ∈ Finset.range P.nOps, ((2 ^ ((opRelList T).length + u) : ℕ) : ℝ)) +
        ∑ t ∈ Finset.range (3 * P.mWords),
          ((2 ^ ((opRelList T).length + P.nOps + t) : ℕ) : ℝ) =
      ∑ idx ∈ Finset.range P.numPsiTerms, ((2 ^ idx : ℕ) : ℝ) := by
    rw [← Finset.sum_range_add (fun idx => ((2 ^ idx : ℕ) : ℝ)),
      ← Finset.sum_range_add (fun idx => ((2 ^ idx : ℕ) : ℝ))]
    congr 2; unfold CompilerParams.numPsiTerms; omega
  have hK_eq : (P.K : ℝ) = 1 + (P.mWords : ℝ) +
      2 * ∑ idx ∈ Finset.range P.numPsiTerms, ((2 ^ idx : ℕ) : ℝ) := by
    unfold CompilerParams.K; push_cast; rfl
  have hA := abs_add_le
    (1 - (if T.accept (colorMatchVec P.mWords j) then (1 : ℝ) else 0) +
      (∑ r : Fin P.mWords,
        if colorMatchBit j r.1 then (readF (wordNameIdx T r.1) 0 - zRaw 0) ^ 2 else 0) +
      (∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) *
        (readF (opRelList T)[idx].1 0 * readF (opRelList T)[idx].2.1 1 -
          readF (opRelList T)[idx].2.2 0 * readF 0 1)) +
      (∑ u : Fin P.nOps, ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) *
        (readF u.1 0 * readF u.1 2 - readF 0 0 * readF 0 2)))
    (∑ rd : Fin P.mWords × Fin 3,
      let r := rd.1.1; let d := rd.2; let p := colorPairAt j r
      let bEq : ℝ := if p.2 = d then 1 else 0
      let cEq : ℝ := if p.1 = d then 1 else 0
      let idx := (opRelList T).length + P.nOps + 3 * r + d.1
      ((2 ^ idx : ℕ) : ℝ) *
        (bEq * readF (wordNameIdx T r) 0 *
          (readF (wordNameIdx T r) 1 - readF (wordNameIdx T r) 2) -
          cEq * readF 0 0 * (readF 0 1 - readF 0 2)))
  have hB := abs_add_le
    (1 - (if T.accept (colorMatchVec P.mWords j) then (1 : ℝ) else 0) +
      (∑ r : Fin P.mWords,
        if colorMatchBit j r.1 then (readF (wordNameIdx T r.1) 0 - zRaw 0) ^ 2 else 0) +
      (∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) *
        (readF (opRelList T)[idx].1 0 * readF (opRelList T)[idx].2.1 1 -
          readF (opRelList T)[idx].2.2 0 * readF 0 1)))
    (∑ u : Fin P.nOps, ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) *
      (readF u.1 0 * readF u.1 2 - readF 0 0 * readF 0 2))
  have hC := abs_add_le
    (1 - (if T.accept (colorMatchVec P.mWords j) then (1 : ℝ) else 0) +
      (∑ r : Fin P.mWords,
        if colorMatchBit j r.1 then (readF (wordNameIdx T r.1) 0 - zRaw 0) ^ 2 else 0))
    (∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) *
      (readF (opRelList T)[idx].1 0 * readF (opRelList T)[idx].2.1 1 -
        readF (opRelList T)[idx].2.2 0 * readF 0 1))
  have hD := abs_add_le
    (1 - (if T.accept (colorMatchVec P.mWords j) then (1 : ℝ) else 0))
    (∑ r : Fin P.mWords,
      if colorMatchBit j r.1 then (readF (wordNameIdx T r.1) 0 - zRaw 0) ^ 2 else 0)
  linarith

lemma psiPolyR_lip (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (j : ℕ)
    {zR1 zR2 : Fin 3 → ℝ} {zS1 zS2 : Fin (3 * (P.nOps - 1) + 1) → ℝ}
    (hzR1 : ∀ i, 0 ≤ zR1 i ∧ zR1 i ≤ 1) (hzR2 : ∀ i, 0 ≤ zR2 i ∧ zR2 i ≤ 1)
    (hzS1 : ∀ ℓ, 0 ≤ zS1 ℓ ∧ zS1 ℓ ≤ 1) (hzS2 : ∀ ℓ, 0 ≤ zS2 ℓ ∧ zS2 ℓ ≤ 1)
    {δ : ℝ} (hdR : ∀ i, |zR1 i - zR2 i| ≤ δ) (hdS : ∀ ℓ, |zS1 ℓ - zS2 ℓ| ≤ δ) :
    |psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j zR1 zS1 -
      psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j zR2 zS2| ≤
      8 * (P.K : ℝ) * δ := by
  let _ := hm
  let _ := hn
  have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg _) (hdR 0)
  unfold psiPolyR
  set rF1 : ℕ → Fin 3 → ℝ := fun u i =>
    if u = 0 then zR1 i
    else if h : 3 * (u - 1) + i.1 < 3 * (P.nOps - 1) + 1 then zS1 ⟨3 * (u - 1) + i.1, h⟩ else 0
  set rF2 : ℕ → Fin 3 → ℝ := fun u i =>
    if u = 0 then zR2 i
    else if h : 3 * (u - 1) + i.1 < 3 * (P.nOps - 1) + 1 then zS2 ⟨3 * (u - 1) + i.1, h⟩ else 0
  have hb1 : ∀ u i, 0 ≤ rF1 u i ∧ rF1 u i ≤ 1 := fun u i => by
    dsimp [rF1]; split_ifs
    · exact hzR1 i
    · exact hzS1 _
    · exact ⟨le_rfl, zero_le_one⟩
  have hb2 : ∀ u i, 0 ≤ rF2 u i ∧ rF2 u i ≤ 1 := fun u i => by
    dsimp [rF2]; split_ifs
    · exact hzR2 i
    · exact hzS2 _
    · exact ⟨le_rfl, zero_le_one⟩
  have hdiff : ∀ u i, |rF1 u i - rF2 u i| ≤ δ := fun u i => by
    dsimp [rF1, rF2]; split_ifs
    · exact hdR i
    · exact hdS _
    · simp [hδ_nn]
  have hprod_d : ∀ a1 a2 b1 b2 c1 c2 d1 d2 : ℝ,
      0 ≤ a1 → a1 ≤ 1 → 0 ≤ b1 → b1 ≤ 1 → 0 ≤ c1 → c1 ≤ 1 → 0 ≤ d1 → d1 ≤ 1 →
      0 ≤ a2 → a2 ≤ 1 → 0 ≤ b2 → b2 ≤ 1 → 0 ≤ c2 → c2 ≤ 1 → 0 ≤ d2 → d2 ≤ 1 →
      |a1 - a2| ≤ δ → |b1 - b2| ≤ δ → |c1 - c2| ≤ δ → |d1 - d2| ≤ δ →
      |(a1 * b1 - c1 * d1) - (a2 * b2 - c2 * d2)| ≤ 4 * δ := by
    intro a1 a2 b1 b2 c1 c2 d1 d2 ha1 ha1' hb1 hb1' hc1 hc1' hd1 hd1'
      ha2 ha2' hb2 hb2' hc2 hc2' hd2 hd2' da db dc dd
    have h1 : |a1 * b1 - a2 * b2| ≤ 2 * δ := by
      have hid : a1 * b1 - a2 * b2 = (a1 - a2) * b1 + a2 * (b1 - b2) := by ring
      rw [hid]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hb1, abs_of_nonneg ha2]
      nlinarith
    have h2 : |c1 * d1 - c2 * d2| ≤ 2 * δ := by
      have hid : c1 * d1 - c2 * d2 = (c1 - c2) * d1 + c2 * (d1 - d2) := by ring
      rw [hid]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hd1, abs_of_nonneg hc2]
      nlinarith
    have hsub : (a1 * b1 - c1 * d1) - (a2 * b2 - c2 * d2) =
        (a1 * b1 - a2 * b2) - (c1 * d1 - c2 * d2) := by ring
    rw [hsub]
    exact le_trans (abs_sub _ _) (by linarith)
  have hcol_d : ∀ e1 e2 : ℝ, (e1 = 0 ∨ e1 = 1) → (e2 = 0 ∨ e2 = 1) →
      ∀ a1 a2 b1 b2 c1 c2 d1 d2 f1 f2 g1 g2 : ℝ,
      0 ≤ a1 → a1 ≤ 1 → 0 ≤ b1 → b1 ≤ 1 → 0 ≤ c1 → c1 ≤ 1 →
      0 ≤ d1 → d1 ≤ 1 → 0 ≤ f1 → f1 ≤ 1 → 0 ≤ g1 → g1 ≤ 1 →
      0 ≤ a2 → a2 ≤ 1 → 0 ≤ b2 → b2 ≤ 1 → 0 ≤ c2 → c2 ≤ 1 →
      0 ≤ d2 → d2 ≤ 1 → 0 ≤ f2 → f2 ≤ 1 → 0 ≤ g2 → g2 ≤ 1 →
      |a1 - a2| ≤ δ → |b1 - b2| ≤ δ → |c1 - c2| ≤ δ →
      |d1 - d2| ≤ δ → |f1 - f2| ≤ δ → |g1 - g2| ≤ δ →
      |(e1 * a1 * (b1 - c1) - e2 * d1 * (f1 - g1)) -
        (e1 * a2 * (b2 - c2) - e2 * d2 * (f2 - g2))| ≤ 8 * δ := by
    intro e1 e2 he1 he2 a1 a2 b1 b2 c1 c2 d1 d2 f1 f2 g1 g2
      ha1 ha1' hb1 hb1' hc1 hc1' hd1 hd1' hf1 hf1' hg1 hg1'
      ha2 ha2' hb2 hb2' hc2 hc2' hd2 hd2' hf2 hf2' hg2 hg2'
      da db dc dd df dg
    have h1 : |e1 * a1 * (b1 - c1) - e1 * a2 * (b2 - c2)| ≤ 3 * δ := by
      rcases he1 with rfl | rfl
      · simp [hδ_nn]
      · have hid : 1 * a1 * (b1 - c1) - 1 * a2 * (b2 - c2) =
            (a1 - a2) * (b1 - c1) + a2 * ((b1 - b2) - (c1 - c2)) := by ring
        rw [hid]
        refine le_trans (abs_add_le _ _) ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ha2]
        have hbc1 : |b1 - c1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hbc_d : |(b1 - b2) - (c1 - c2)| ≤ 2 * δ := le_trans (abs_sub _ _) (by linarith)
        have hm1 : |a1 - a2| * |b1 - c1| ≤ δ * 1 :=
          mul_le_mul da hbc1 (abs_nonneg _) hδ_nn
        have hm2 : a2 * |(b1 - b2) - (c1 - c2)| ≤ 1 * (2 * δ) :=
          mul_le_mul ha2' hbc_d (abs_nonneg _) zero_le_one
        linarith
    have h2 : |e2 * d1 * (f1 - g1) - e2 * d2 * (f2 - g2)| ≤ 3 * δ := by
      rcases he2 with rfl | rfl
      · simp [hδ_nn]
      · have hid : 1 * d1 * (f1 - g1) - 1 * d2 * (f2 - g2) =
            (d1 - d2) * (f1 - g1) + d2 * ((f1 - f2) - (g1 - g2)) := by ring
        rw [hid]
        refine le_trans (abs_add_le _ _) ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hd2]
        have hfg1 : |f1 - g1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hfg_d : |(f1 - f2) - (g1 - g2)| ≤ 2 * δ := le_trans (abs_sub _ _) (by linarith)
        have hm1 : |d1 - d2| * |f1 - g1| ≤ δ * 1 :=
          mul_le_mul dd hfg1 (abs_nonneg _) hδ_nn
        have hm2 : d2 * |(f1 - f2) - (g1 - g2)| ≤ 1 * (2 * δ) :=
          mul_le_mul hd2' hfg_d (abs_nonneg _) zero_le_one
        linarith
    have hsub : (e1 * a1 * (b1 - c1) - e2 * d1 * (f1 - g1)) -
        (e1 * a2 * (b2 - c2) - e2 * d2 * (f2 - g2)) =
        (e1 * a1 * (b1 - c1) - e1 * a2 * (b2 - c2)) -
          (e2 * d1 * (f1 - g1) - e2 * d2 * (f2 - g2)) := by ring
    rw [hsub]
    exact le_trans (abs_sub _ _) (by linarith)
  have hsq : |∑ r : Fin P.mWords, (if colorMatchBit j r.1 then
        (rF1 (wordNameIdx T r.1) 0 - zR1 0) ^ 2 else 0) -
      ∑ r : Fin P.mWords, (if colorMatchBit j r.1 then
        (rF2 (wordNameIdx T r.1) 0 - zR2 0) ^ 2 else 0)| ≤ 4 * (P.mWords : ℝ) * δ := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      ∑ r : Fin P.mWords, _ ≤ ∑ _r : Fin P.mWords, (4 * δ) := by
          refine Finset.sum_le_sum (fun r _ => ?_)
          split_ifs
          · have ha1 := hb1 (wordNameIdx T r.1) 0; have ha2 := hb2 (wordNameIdx T r.1) 0
            have hid : (rF1 (wordNameIdx T r.1) 0 - zR1 0) ^ 2 -
                (rF2 (wordNameIdx T r.1) 0 - zR2 0) ^ 2 =
                ((rF1 (wordNameIdx T r.1) 0 - zR1 0) + (rF2 (wordNameIdx T r.1) 0 - zR2 0)) *
                  ((rF1 (wordNameIdx T r.1) 0 - rF2 (wordNameIdx T r.1) 0) - (zR1 0 - zR2 0)) := by
              ring
            rw [hid, abs_mul]
            have hf1 : |rF1 (wordNameIdx T r.1) 0 - zR1 0 + (rF2 (wordNameIdx T r.1) 0 - zR2 0)| ≤
                2 := by
              have hz1 := hzR1 0; have hz2 := hzR2 0
              exact abs_le.mpr ⟨by linarith, by linarith⟩
            have hf2 : |(rF1 (wordNameIdx T r.1) 0 - rF2 (wordNameIdx T r.1) 0) - (zR1 0 - zR2 0)| ≤
                2 * δ := le_trans (abs_sub _ _) (by linarith [hdiff (wordNameIdx T r.1) 0, hdR 0])
            have hm12 := mul_le_mul hf1 hf2 (abs_nonneg _) (by norm_num)
            linarith
          · simp [hδ_nn]
      _ = 4 * (P.mWords : ℝ) * δ := by simp; ring
  have hrel : |∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) *
        (rF1 (opRelList T)[idx].1 0 * rF1 (opRelList T)[idx].2.1 1 -
          rF1 (opRelList T)[idx].2.2 0 * rF1 0 1) -
      ∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) *
        (rF2 (opRelList T)[idx].1 0 * rF2 (opRelList T)[idx].2.1 1 -
          rF2 (opRelList T)[idx].2.2 0 * rF2 0 1)| ≤
      8 * δ * ∑ idx ∈ Finset.range (opRelList T).length, ((2 ^ idx : ℕ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      ∑ idx : Fin (opRelList T).length, _
          ≤ ∑ idx : Fin (opRelList T).length, (8 * δ) * ((2 ^ idx.1 : ℕ) : ℝ) := by
            refine Finset.sum_le_sum (fun idx _ => ?_)
            rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            let u1 := (opRelList T)[idx].1
            let u2 := (opRelList T)[idx].2.1
            let u3 := (opRelList T)[idx].2.2
            have hd := hprod_d (rF1 u1 0) (rF2 u1 0) (rF1 u2 1) (rF2 u2 1)
              (rF1 u3 0) (rF2 u3 0) (rF1 0 1) (rF2 0 1)
              (hb1 u1 0).1 (hb1 u1 0).2 (hb1 u2 1).1 (hb1 u2 1).2
              (hb1 u3 0).1 (hb1 u3 0).2 (hb1 0 1).1 (hb1 0 1).2
              (hb2 u1 0).1 (hb2 u1 0).2 (hb2 u2 1).1 (hb2 u2 1).2
              (hb2 u3 0).1 (hb2 u3 0).2 (hb2 0 1).1 (hb2 0 1).2
              (hdiff u1 0) (hdiff u2 1) (hdiff u3 0) (hdiff 0 1)
            have h8 : 4 * δ ≤ 8 * δ := by linarith
            calc
              ((2 ^ idx.1 : ℕ) : ℝ) * |_ - _| ≤ ((2 ^ idx.1 : ℕ) : ℝ) * (8 * δ) :=
                mul_le_mul_of_nonneg_left (le_trans hd h8) (Nat.cast_nonneg _)
              _ = 8 * δ * ((2 ^ idx.1 : ℕ) : ℝ) := by ring
      _ = 8 * δ * ∑ idx ∈ Finset.range (opRelList T).length, ((2 ^ idx : ℕ) : ℝ) := by
            rw [← Finset.mul_sum,
              Fin.sum_univ_eq_sum_range (fun idx : ℕ => ((2 ^ idx : ℕ) : ℝ))]
  have hdiag : |∑ u : Fin P.nOps, ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) *
        (rF1 u.1 0 * rF1 u.1 2 - rF1 0 0 * rF1 0 2) -
      ∑ u : Fin P.nOps, ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) *
        (rF2 u.1 0 * rF2 u.1 2 - rF2 0 0 * rF2 0 2)| ≤
      8 * δ * ∑ u ∈ Finset.range P.nOps, ((2 ^ ((opRelList T).length + u) : ℕ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      ∑ u : Fin P.nOps, _
          ≤ ∑ u : Fin P.nOps, (8 * δ) * ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) := by
            refine Finset.sum_le_sum (fun u _ => ?_)
            rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have hd := hprod_d (rF1 u.1 0) (rF2 u.1 0) (rF1 u.1 2) (rF2 u.1 2)
              (rF1 0 0) (rF2 0 0) (rF1 0 2) (rF2 0 2)
              (hb1 u.1 0).1 (hb1 u.1 0).2 (hb1 u.1 2).1 (hb1 u.1 2).2
              (hb1 0 0).1 (hb1 0 0).2 (hb1 0 2).1 (hb1 0 2).2
              (hb2 u.1 0).1 (hb2 u.1 0).2 (hb2 u.1 2).1 (hb2 u.1 2).2
              (hb2 0 0).1 (hb2 0 0).2 (hb2 0 2).1 (hb2 0 2).2
              (hdiff u.1 0) (hdiff u.1 2) (hdiff 0 0) (hdiff 0 2)
            have h8 : 4 * δ ≤ 8 * δ := by linarith
            calc
              ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) * |_ - _| ≤
                  ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) * (8 * δ) :=
                mul_le_mul_of_nonneg_left (le_trans hd h8) (Nat.cast_nonneg _)
              _ = 8 * δ * ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) := by ring
      _ = 8 * δ * ∑ u ∈ Finset.range P.nOps, ((2 ^ ((opRelList T).length + u) : ℕ) : ℝ) := by
            rw [← Finset.mul_sum,
              Fin.sum_univ_eq_sum_range (fun u : ℕ => ((2 ^ ((opRelList T).length + u) : ℕ) : ℝ))]
  have hcol : |(∑ rd : Fin P.mWords × Fin 3,
      let r := rd.1.1; let d := rd.2; let p := colorPairAt j r
      let bEq : ℝ := if p.2 = d then 1 else 0; let cEq : ℝ := if p.1 = d then 1 else 0
      let idx := (opRelList T).length + P.nOps + 3 * r + d.1
      ((2 ^ idx : ℕ) : ℝ) * (bEq * rF1 (wordNameIdx T r) 0 *
        (rF1 (wordNameIdx T r) 1 - rF1 (wordNameIdx T r) 2) -
          cEq * rF1 0 0 * (rF1 0 1 - rF1 0 2))) -
      (∑ rd : Fin P.mWords × Fin 3,
      let r := rd.1.1; let d := rd.2; let p := colorPairAt j r
      let bEq : ℝ := if p.2 = d then 1 else 0; let cEq : ℝ := if p.1 = d then 1 else 0
      let idx := (opRelList T).length + P.nOps + 3 * r + d.1
      ((2 ^ idx : ℕ) : ℝ) * (bEq * rF2 (wordNameIdx T r) 0 *
        (rF2 (wordNameIdx T r) 1 - rF2 (wordNameIdx T r) 2) - cEq * rF2 0 0 * (rF2 0 1 -
            rF2 0 2)))| ≤
      8 * δ * ∑ t ∈ Finset.range (3 * P.mWords),
        ((2 ^ ((opRelList T).length + P.nOps + t) : ℕ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hbij : (∑ rd : Fin P.mWords × Fin 3,
        ((2 ^ ((opRelList T).length + P.nOps + (3 * rd.1.1 + rd.2.1)) : ℕ) : ℝ)) =
        ∑ t ∈ Finset.range (3 * P.mWords),
          ((2 ^ ((opRelList T).length + P.nOps + t) : ℕ) : ℝ) := by
      have hind : ∀ (m : ℕ) (f : ℕ → ℝ),
          (∑ rd : Fin m × Fin 3, f (3 * rd.1.1 + rd.2.1)) =
            ∑ t ∈ Finset.range (3 * m), f t := by
        intro m f; induction m with
        | zero => simp
        | succ k ih =>
          rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
          have hhead : (∑ x : Fin k, ∑ y : Fin 3, f (3 * (x.castSucc : Fin (k + 1)).1 + y.1)) =
              ∑ t ∈ Finset.range (3 * k), f t := by
            simpa [Fintype.sum_prod_type] using ih
          have htail : (∑ y : Fin 3, f (3 * (Fin.last k : Fin (k + 1)).1 + y.1)) =
              f (3 * k) + f (3 * k + 1) + f (3 * k + 2) := by
            simp [Fin.sum_univ_three, add_assoc]
          have hrng : ∑ t ∈ Finset.range (3 * (k + 1)), f t =
              (∑ t ∈ Finset.range (3 * k), f t) +
                (f (3 * k) + f (3 * k + 1) + f (3 * k + 2)) := by
            rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 from by omega,
              Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]; ring
          rw [hhead, htail, hrng]
      exact hind P.mWords (fun t => ((2 ^ ((opRelList T).length + P.nOps + t) : ℕ) : ℝ))
    calc
      ∑ rd : Fin P.mWords × Fin 3, _ ≤
          ∑ rd : Fin P.mWords × Fin 3, (8 * δ) *
            ((2 ^ ((opRelList T).length + P.nOps + (3 * rd.1.1 + rd.2.1)) : ℕ) : ℝ) := by
        refine Finset.sum_le_sum (fun rd _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        let r := rd.1.1; let d := rd.2; let p := colorPairAt j r
        let e1 : ℝ := if p.2 = d then 1 else 0
        let e2 : ℝ := if p.1 = d then 1 else 0
        let w := wordNameIdx T r
        have hc := hcol_d e1 e2
          (by dsimp [e1]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl])
          (by dsimp [e2]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl])
          (rF1 w 0) (rF2 w 0) (rF1 w 1) (rF2 w 1) (rF1 w 2) (rF2 w 2)
          (rF1 0 0) (rF2 0 0) (rF1 0 1) (rF2 0 1) (rF1 0 2) (rF2 0 2)
          (hb1 w 0).1 (hb1 w 0).2 (hb1 w 1).1 (hb1 w 1).2 (hb1 w 2).1 (hb1 w 2).2
          (hb1 0 0).1 (hb1 0 0).2 (hb1 0 1).1 (hb1 0 1).2 (hb1 0 2).1 (hb1 0 2).2
          (hb2 w 0).1 (hb2 w 0).2 (hb2 w 1).1 (hb2 w 1).2 (hb2 w 2).1 (hb2 w 2).2
          (hb2 0 0).1 (hb2 0 0).2 (hb2 0 1).1 (hb2 0 1).2 (hb2 0 2).1 (hb2 0 2).2
          (hdiff w 0) (hdiff w 1) (hdiff w 2) (hdiff 0 0) (hdiff 0 1) (hdiff 0 2)
        rw [show (opRelList T).length + P.nOps + 3 * rd.1.1 + rd.2.1 =
            (opRelList T).length + P.nOps + (3 * rd.1.1 + rd.2.1) from by omega]
        rw [mul_comm (8 * δ)]
        exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
      _ = 8 * δ * ∑ rd : Fin P.mWords × Fin 3, _ := (Finset.mul_sum _ _ _).symm
      _ = 8 * δ * ∑ t ∈ Finset.range (3 * P.mWords), _ := by rw [hbij]
  have hK_split :
      ((∑ idx ∈ Finset.range (opRelList T).length, ((2 ^ idx : ℕ) : ℝ)) +
        ∑ u ∈ Finset.range P.nOps, ((2 ^ ((opRelList T).length + u) : ℕ) : ℝ)) +
        ∑ t ∈ Finset.range (3 * P.mWords),
          ((2 ^ ((opRelList T).length + P.nOps + t) : ℕ) : ℝ) =
      ∑ idx ∈ Finset.range P.numPsiTerms, ((2 ^ idx : ℕ) : ℝ) := by
    rw [← Finset.sum_range_add (fun idx => ((2 ^ idx : ℕ) : ℝ)),
      ← Finset.sum_range_add (fun idx => ((2 ^ idx : ℕ) : ℝ))]
    congr 2; unfold CompilerParams.numPsiTerms; omega
  have hK_eq : (P.K : ℝ) = 1 + (P.mWords : ℝ) +
      2 * ∑ idx ∈ Finset.range P.numPsiTerms, ((2 ^ idx : ℕ) : ℝ) := by
    unfold CompilerParams.K; push_cast; rfl
  have hsub_eq : ∀ a b c d e a' b' c' d' e' : ℝ, a = a' →
      (a + b + c + d + e) - (a' + b' + c' + d' + e') =
        (b - b') + (c - c') + (d - d') + (e - e') := by
    intro a b c d e a' b' c' d' e' ha; subst ha; ring
  rw [hsub_eq _ _ _ _ _ _ _ _ _ _ rfl]
  have h4tri : ∀ x1 x2 x3 x4 : ℝ, |x1 + x2 + x3 + x4| ≤ |x1| + |x2| + |x3| + |x4| := by
    intro x1 x2 x3 x4
    linarith [abs_add_le (x1 + x2 + x3) x4, abs_add_le (x1 + x2) x3, abs_add_le x1 x2]
  calc
    |_ + _ + _ + _| ≤ |_ - _| + |_ - _| + |_ - _| + |_ - _| := h4tri _ _ _ _
    _ ≤ 4 * (P.mWords : ℝ) * δ +
          8 * δ * ∑ idx ∈ Finset.range (opRelList T).length, ((2 ^ idx : ℕ) : ℝ) +
          8 * δ * ∑ u ∈ Finset.range P.nOps, ((2 ^ ((opRelList T).length + u) : ℕ) : ℝ) +
          8 * δ * ∑ t ∈ Finset.range (3 * P.mWords),
            ((2 ^ ((opRelList T).length + P.nOps + t) : ℕ) : ℝ) :=
        add_le_add (add_le_add (add_le_add hsq hrel) hdiag) hcol
    _ = (4 * (P.mWords : ℝ) +
          8 * ∑ idx ∈ Finset.range P.numPsiTerms, ((2 ^ idx : ℕ) : ℝ)) * δ := by
        rw [← hK_split]; ring
    _ ≤ 8 * (P.K : ℝ) * δ := by
        refine mul_le_mul_of_nonneg_right ?_ hδ_nn
        rw [hK_eq]
        have hm_nn : (0 : ℝ) ≤ P.mWords := Nat.cast_nonneg _
        have hs_nn : 0 ≤ ∑ idx ∈ Finset.range P.numPsiTerms, ((2 ^ idx : ℕ) : ℝ) :=
          Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
        linarith

private lemma dU_R_dirac {q : ℕ} (hq : 0 < q) (x0 : Fin q) :
    dU_R (fun x : Fin q => if x = x0 then (1 : ℝ) else 0) = 1 - 1 / (q : ℝ) := by
  unfold dU_R
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsum : ∑ x : Fin q, |(if x = x0 then (1 : ℝ) else 0) - 1 / (q : ℝ)| =
      (1 - 1 / (q : ℝ)) + ((q : ℝ) - 1) * (1 / (q : ℝ)) := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun x : Fin q => |(if x = x0 then (1 : ℝ) else 0) - 1 / (q : ℝ)|) (Finset.mem_univ x0)
    have h0 : |(1 : ℝ) - 1 / (q : ℝ)| = 1 - 1 / (q : ℝ) :=
      abs_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hq1 hqR.le))
    have hrest : ∑ x ∈ Finset.univ.erase x0,
        |(if x = x0 then (1 : ℝ) else 0) - 1 / (q : ℝ)| = ((q : ℝ) - 1) * (1 / (q : ℝ)) := by
      have hconst : ∀ x ∈ Finset.univ.erase x0,
          |(if x = x0 then (1 : ℝ) else 0) - 1 / (q : ℝ)| = 1 / (q : ℝ) := by
        intro x hx
        simp only [(Finset.mem_erase.mp hx).1, ↓reduceIte, zero_sub, abs_neg]
        exact abs_of_pos (one_div_pos.mpr hqR)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_univ x0), Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hq, Nat.cast_one]
    rw [← hsplit]
    simp only [↓reduceIte]
    rw [h0, hrest]
  rw [hsum]
  field [hqR.ne']

private lemma V_R_dirac {q : ℕ} (hq : 0 < q) (hq2 : 2 ≤ q) (x0 : Fin q) :
    V_R hq (fun x : Fin q => if x = x0 then (1 : ℝ) else 0) = 0 := by
  unfold V_R
  set p : Fin q → ℝ := fun x => if x = x0 then 1 else 0
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := fin_univ_nonempty hq
  have hmax : Finset.univ.sup' hne p = 1 := by
    refine le_antisymm (Finset.sup'_le hne p (fun x _ => by dsimp [p]; split_ifs <;> norm_num)) ?_
    exact le_trans (by simp [p]) (Finset.le_sup' p (Finset.mem_univ x0))
  have hd := dU_R_dirac hq x0
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hpos : (0 : ℝ) ≤ (1 - 1 / (q : ℝ)) - 1 / (q : ℝ) := by
    have h2q : 2 / (q : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hqR
    linarith [show 1 - 1 / (q : ℝ) - 1 / (q : ℝ) = 1 - 2 / (q : ℝ) from by ring]
  rw [hmax, hd]
  dsimp only
  rw [sub_self]
  exact min_eq_left hpos

private lemma F_R_dirac {q : ℕ} (hq4 : 4 ≤ q) (x0 : Fin q) :
    F_R (fun x : Fin q => if x = x0 then (1 : ℝ) else 0) = 0 := by
  unfold F_R
  rw [dU_R_dirac (by omega) x0]
  have hqR : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
  have hle : 2 - 4 * (1 - 1 / (q : ℝ)) ≤ 0 := by
    have h4q : 4 / (q : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hqR
    linarith [show 2 - 4 * (1 - 1 / (q : ℝ)) = 4 / (q : ℝ) - 2 from by ring]
  rw [max_eq_left hle]
  exact min_eq_right zero_le_one

private lemma V_R_uniform {q : ℕ} (hq : 0 < q) :
    V_R hq (fun _ : Fin q => 1 / (q : ℝ)) = -(1 / (q : ℝ)) := by
  unfold V_R dU_R
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := fin_univ_nonempty hq
  have hmax : Finset.univ.sup' hne (fun _ : Fin q => 1 / (q : ℝ)) = 1 / (q : ℝ) := by
    refine le_antisymm (Finset.sup'_le hne _ (fun _ _ => le_rfl)) ?_
    obtain ⟨x0, hx0⟩ := hne
    exact Finset.le_sup' (fun _ : Fin q => 1 / (q : ℝ)) hx0
  have hd : ((1 / 2 : ℝ) * ∑ _ : Fin q, |1 / (q : ℝ) - 1 / (q : ℝ)|) = 0 := by simp
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hle : -(1 / (q : ℝ)) ≤ 1 - 1 / (q : ℝ) := by
    have h1q : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ hq1 hq_pos.le
    have h0 : 0 ≤ 1 / (q : ℝ) := by positivity
    linarith
  rw [hmax, hd, zero_sub]
  exact min_eq_right hle

private lemma sum_sub_le_dU_R {q : ℕ} {p : Fin q → ℝ} (hp : ∑ x, p x = 1)
    (S : Finset (Fin q)) :
    ∑ x ∈ S, (p x - 1 / (q : ℝ)) ≤ dU_R p := by
  by_cases hq : q = 0
  · subst hq; simp at hp
  · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    have hzero : ∑ x : Fin q, (p x - 1 / (q : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, hp, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_one_div, div_self hqR.ne', sub_self]
    have hsdiff : ∑ x ∈ Sᶜ, (p x - 1 / (q : ℝ)) + ∑ x ∈ S, (p x - 1 / (q : ℝ)) = 0 := by
      rw [Finset.compl_eq_univ_sdiff, Finset.sum_sdiff (Finset.subset_univ S), hzero]
    have hneg : ∑ x ∈ S, (p x - 1 / (q : ℝ)) = ∑ x ∈ Sᶜ, -(p x - 1 / (q : ℝ)) := by
      rw [Finset.sum_neg_distrib]; linarith
    have hle1 : ∑ x ∈ S, (p x - 1 / (q : ℝ)) ≤ ∑ x ∈ S, |p x - 1 / (q : ℝ)| :=
      Finset.sum_le_sum (fun x _ => le_abs_self _)
    have hle2 : ∑ x ∈ Sᶜ, -(p x - 1 / (q : ℝ)) ≤ ∑ x ∈ Sᶜ, |p x - 1 / (q : ℝ)| :=
      Finset.sum_le_sum (fun x _ => neg_le_abs _)
    have htot : ∑ x ∈ Sᶜ, |p x - 1 / (q : ℝ)| + ∑ x ∈ S, |p x - 1 / (q : ℝ)| =
        ∑ x : Fin q, |p x - 1 / (q : ℝ)| := by
      rw [Finset.compl_eq_univ_sdiff]
      exact Finset.sum_sdiff (Finset.subset_univ S)
    unfold dU_R
    linarith

private lemma V_R_eq_dU_sub_of_dU_le_half {q : ℕ} (hq : 0 < q) {p : Fin q → ℝ}
    (hp : IsProbDist p) (hle : dU_R p ≤ 1 / 2) :
    V_R hq p = dU_R p - 1 / (q : ℝ) := by
  unfold V_R
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := fin_univ_nonempty hq
  obtain ⟨x0, _, hx0⟩ := Finset.exists_mem_eq_sup' hne p
  have hpt : p x0 - 1 / (q : ℝ) ≤ dU_R p := by
    simpa using sum_sub_le_dU_R hp.2 ({x0} : Finset (Fin q))
  rw [hx0]
  exact min_eq_right (by linarith)

private lemma dU_R_ge_of_nearPure {q : ℕ} (hq : 2 ≤ q) (vals : Fin q → Fin q)
    (hmax : q - 1 ≤ Finset.univ.sup (empiricalCounts q vals)) :
    1 - 2 / (q : ℝ) ≤ (dU_empQ q vals : ℝ) := by
  have hq_pos : 0 < q := by omega
  have hex : ∃ x0 : Fin q, q - 1 ≤ empiricalCounts q vals x0 := by
    by_contra hno
    have hsup_lt : Finset.univ.sup (empiricalCounts q vals) < q - 1 := by
      refine (Finset.sup_lt_iff (by simp only [Nat.bot_eq_zero]; omega)).mpr (fun x _ => ?_)
      by_contra hx
      exact hno ⟨x, Nat.le_of_not_lt hx⟩
    omega
  obtain ⟨x0, hx0⟩ := hex
  rw [dU_empQ_cast hq_pos vals]
  have hp_sum : ∑ x : Fin q, (empiricalCounts q vals x : ℝ) / (q : ℝ) = 1 := by
    rw [← finset_sum_div, ← Nat.cast_sum, empiricalCounts_sum,
      div_self (Nat.cast_ne_zero.mpr hq_pos.ne')]
  have hpt := sum_sub_le_dU_R hp_sum ({x0} : Finset (Fin q))
  simp only [Finset.sum_singleton] at hpt
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hx0R : (q : ℝ) - 1 ≤ (empiricalCounts q vals x0 : ℝ) := by
    have h1 : q - 1 ≤ empiricalCounts q vals x0 := hx0
    have hq1 : 1 ≤ q := by omega
    rw [← Nat.cast_one, ← Nat.cast_sub hq1]
    exact_mod_cast h1
  have hdiv : ((q : ℝ) - 1) / (q : ℝ) ≤ (empiricalCounts q vals x0 : ℝ) / (q : ℝ) :=
    div_le_div_of_nonneg_right hx0R hqR.le
  have hrew : ((q : ℝ) - 1) / (q : ℝ) - 1 / (q : ℝ) = 1 - 2 / (q : ℝ) := by
    field [hqR.ne']
  linarith

private lemma prob_disagree_ge_diff_point {P : CompilerParams}
    {ν : Fin P.M0 × (Fin P.lSig → Fin P.q) → ℝ} (hν : IsProbDist ν)
    (ℓ : Fin P.lSig) (x0 : Fin P.q) :
    (∑ m : Fin P.M0, if mainSig P m.1 ℓ = x0 then margLeft ν m else 0) -
      (∑ mc : Fin P.M0 × (Fin P.lSig → Fin P.q), if mc.2 ℓ = x0 then ν mc else 0) ≤
      ∑ mc : Fin P.M0 × (Fin P.lSig → Fin P.q),
        if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν mc else 0 := by
  have hleft : (∑ m : Fin P.M0, if mainSig P m.1 ℓ = x0 then margLeft ν m else 0) =
      ∑ mc : Fin P.M0 × (Fin P.lSig → Fin P.q), if mainSig P mc.1.1 ℓ = x0 then ν mc else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    by_cases hm : mainSig P m.1 ℓ = x0
    · simp [hm, margLeft]
    · simp [hm]
  rw [hleft, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun mc _ => ?_)
  have hnn := hν.1 mc
  by_cases h1 : mainSig P mc.1.1 ℓ = x0 <;> by_cases h2 : mc.2 ℓ = x0 <;>
    by_cases h3 : mainSig P mc.1.1 ℓ ≠ mc.2 ℓ <;>
    simp_all

private lemma list_find?_eq_some {α : Type*} (l : List α) (p : α → Bool) (a : α)
    (h : l.find? p = some a) : a ∈ l ∧ p a = true := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.find?] at h
    cases hpx : p x
    · rw [hpx] at h
      obtain ⟨hmem, hpa⟩ := ih h
      exact ⟨List.mem_cons_of_mem x hmem, hpa⟩
    · rw [hpx] at h
      cases h
      exact ⟨List.mem_cons_self, hpx⟩

lemma list_find?_eq_none {α : Type*} (l : List α) (p : α → Bool)
    (h : l.find? p = none) (a : α) (ha : a ∈ l) : p a = false := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.find?] at h
    cases hpx : p x
    · rw [hpx] at h
      rcases List.mem_cons.mp ha with rfl | ha_xs
      · exact hpx
      · exact ih h ha_xs
    · rw [hpx] at h
      simp at h

lemma list_range_filter_len_eq_fin_card (q : ℕ) (p : ℕ → Bool) :
    ((List.range q).filter p).length =
      (Finset.univ.filter (fun t : Fin q => p t.1)).card := by
  have hsum : ∀ n : ℕ, ((List.range n).filter p).length = ∑ t : Fin n, if p t.1 then 1 else 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih, Fin.sum_univ_castSucc]
      have htail : ([k].filter p).length = if p k then 1 else 0 := by
        cases h : p k <;> simp [h]
      rw [htail]
      rfl
  rw [hsum q, Finset.card_filter]

private lemma list_filter_inter_len_ge {α : Type*} (l : List α) (p1 p2 : α → Bool) :
    (l.filter p1).length + (l.filter p2).length ≤
      (l.filter (fun x => p1 x && p2 x)).length + l.length := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    cases h1 : p1 a
    · cases h2 : p2 a
      · simp only [List.filter_cons, h1, h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        omega
      · simp only [List.filter_cons, h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        omega
    · cases h2 : p2 a
      · simp only [List.filter_cons, h1, h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        omega
      · simp only [List.filter_cons, h1, h2, Bool.and_self, ↓reduceIte, List.length_cons]
        omega

lemma affineMarker_bijective_pow2 (k j γ : ℕ) :
    Function.Bijective (fun t : Fin (2 ^ k) =>
      (⟨affineMarker (2 ^ k) j γ t.1, Nat.mod_lt _ (pow_pos (by norm_num) k)⟩ : Fin (2 ^ k))) := by
  have hdvd_pow2 : ∀ (m d : ℕ), 2 ^ m ∣ (2 * j + 1) * d → 2 ^ m ∣ d := by
    intro m
    induction m with
    | zero => intro d _; simp
    | succ m ih =>
      intro d hd
      have h2 : 2 ∣ (2 * j + 1) * d :=
        dvd_trans ⟨2 ^ m, by ring⟩ hd
      have h2d : 2 ∣ d := by
        rcases Nat.prime_two.dvd_mul.mp h2 with hodd | hd2
        · omega
        · exact hd2
      rcases h2d with ⟨d', rfl⟩
      have hm : 2 ^ m ∣ (2 * j + 1) * d' := by
        rw [pow_succ', show (2 * j + 1) * (2 * d') = 2 * ((2 * j + 1) * d') from by ring] at hd
        exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hd
      obtain ⟨r, hr⟩ := ih d' hm
      exact ⟨r, by rw [hr]; ring⟩
  have hinj : Function.Injective (fun t : Fin (2 ^ k) =>
      (⟨affineMarker (2 ^ k) j γ t.1, Nat.mod_lt _ (pow_pos (by norm_num) k)⟩ :
        Fin (2 ^ k))) := by
    intro t1 t2 heq
    have hmod : affineMarker (2 ^ k) j γ t1.1 = affineMarker (2 ^ k) j γ t2.1 :=
      congrArg Fin.val heq
    unfold affineMarker at hmod
    have hmeq : ((2 * j + 1 : ℤ) * (t1.1 : ℤ) + γ) ≡
        ((2 * j + 1 : ℤ) * (t2.1 : ℤ) + γ) [ZMOD ((2 ^ k : ℕ) : ℤ)] := by
      rw [Int.ModEq]; exact_mod_cast hmod
    have hdiff_dvd : ((2 ^ k : ℕ) : ℤ) ∣ (2 * j + 1 : ℤ) * ((t1.1 : ℤ) - (t2.1 : ℤ)) := by
      have hs := hmeq.symm.sub_right (γ : ℤ)
      rw [show ((2 * j + 1 : ℤ) * (t2.1 : ℤ) + γ) - γ =
          (2 * j + 1 : ℤ) * (t2.1 : ℤ) from by ring,
        show ((2 * j + 1 : ℤ) * (t1.1 : ℤ) + γ) - γ =
          (2 * j + 1 : ℤ) * (t1.1 : ℤ) from by ring] at hs
      have hdvd := Int.modEq_iff_dvd.mp hs
      rwa [← mul_sub] at hdvd
    have hnat : 2 ^ k ∣ (2 * j + 1) * Int.natAbs ((t1.1 : ℤ) - (t2.1 : ℤ)) := by
      have h1 : (2 * j + 1) * Int.natAbs ((t1.1 : ℤ) - (t2.1 : ℤ)) =
          Int.natAbs ((2 * j + 1 : ℤ) * ((t1.1 : ℤ) - (t2.1 : ℤ))) := by
        rw [Int.natAbs_mul, show ((2 * j + 1 : ℤ)).natAbs = 2 * j + 1 from by omega]
      rw [h1]
      exact Int.ofNat_dvd_left.mp hdiff_dvd
    have hdvd_t := hdvd_pow2 k _ hnat
    have hzero : Int.natAbs ((t1.1 : ℤ) - (t2.1 : ℤ)) = 0 := by
      refine Nat.eq_zero_of_dvd_of_lt hdvd_t ?_
      have h1 := t1.2; have h2 := t2.2; omega
    ext; omega
  exact Finite.injective_iff_bijective.mp hinj

private lemma findAffineDatum_eq_of_match (q mWords j0 γ0 : ℕ) (hq_pos : 0 < q) (heven : 2 ∣ q)
    (hj0_m : j0 < 9 ^ mWords) (hq_ge32 : 32 ≤ q) (hq_half : 9 ^ mWords ≤ q / 2)
    (obs : ℕ → ℕ)
    (hmatch : q - 1 ≤ ((List.range q).filter (fun t => affineMarker q j0 γ0 t = obs t)).length) :
    findAffineDatum q mWords obs = some j0 := by
  unfold findAffineDatum
  set pred : ℕ → Bool := fun j =>
    (List.range q).any (fun γ =>
      decide (q - 1 ≤ ((List.range q).filter (fun t => affineMarker q j γ t = obs t)).length))
  have hp_j0 : pred j0 = true := by
    dsimp [pred]
    refine List.any_eq_true.mpr ⟨γ0 % q, List.mem_range.mpr (Nat.mod_lt γ0 hq_pos), ?_⟩
    rw [decide_eq_true_eq]
    have hmod_eq : ∀ t : ℕ, affineMarker q j0 (γ0 % q) t = affineMarker q j0 γ0 t := by
      intro t
      unfold affineMarker
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hfeq : (List.range q).filter (fun t => affineMarker q j0 (γ0 % q) t = obs t) =
        (List.range q).filter (fun t => affineMarker q j0 γ0 t = obs t) := by
      refine List.filter_congr (fun t _ => ?_)
      simp [hmod_eq t]
    rw [hfeq]
    exact hmatch
  cases hfind : (List.range (9 ^ mWords)).find? pred with
  | none =>
    have hfalse := list_find?_eq_none _ _ hfind j0 (List.mem_range.mpr hj0_m)
    rw [hp_j0] at hfalse
    cases hfalse
  | some j' =>
    obtain ⟨hj'_mem, hp_j'⟩ := list_find?_eq_some _ _ j' hfind
    have hj'_m : j' < 9 ^ mWords := List.mem_range.mp hj'_mem
    dsimp [pred] at hp_j'
    obtain ⟨γ', _, hγ'_match⟩ := List.any_eq_true.mp hp_j'
    rw [decide_eq_true_eq] at hγ'_match
    by_cases heq : j' = j0
    · simp [heq]
    · exfalso
      have hne : j0 ≠ j' := Ne.symm heq
      have hinter := list_filter_inter_len_ge (List.range q)
        (fun t => decide (affineMarker q j0 γ0 t = obs t))
        (fun t => decide (affineMarker q j' γ' t = obs t))
      rw [List.length_range] at hinter
      have hsub : ((List.range q).filter (fun t =>
          decide (affineMarker q j0 γ0 t = obs t) &&
          decide (affineMarker q j' γ' t = obs t))).length ≤
          ((List.range q).filter (fun t =>
            decide (affineMarker q j0 γ0 t = affineMarker q j' γ' t))).length := by
        have hlen_le : ∀ (l : List ℕ) (p1 p2 : ℕ → Bool),
            (∀ x ∈ l, p1 x = true → p2 x = true) →
            (l.filter p1).length ≤ (l.filter p2).length := by
          intro l p1 p2 himp
          induction l with
          | nil => simp
          | cons a xs ih =>
            have ih' := ih (fun x hx => himp x (List.mem_cons_of_mem a hx))
            cases h1 : p1 a <;> cases h2 : p2 a
            · simp [h1, h2, ih']
            · simp [h1, h2]; omega
            · exfalso
              have htrue := himp a List.mem_cons_self h1
              rw [h2] at htrue; cases htrue
            · simp [h1, h2, ih']
        refine hlen_le _ _ _ (fun t _ ht => ?_)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
        exact ht.1.trans ht.2.symm
      have hcard := list_range_filter_len_eq_fin_card q
        (fun t => decide (affineMarker q j0 γ0 t = affineMarker q j' γ' t))
      have hcard_eq : (Finset.univ.filter (fun t : Fin q =>
          decide (affineMarker q j0 γ0 t.1 = affineMarker q j' γ' t.1) = true)).card =
          (Finset.univ.filter (fun t : Fin q =>
            affineMarker q j0 γ0 t.1 = affineMarker q j' γ' t.1)).card := by
        simp only [Finset.card_filter]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        by_cases h : affineMarker q j0 γ0 t.1 = affineMarker q j' γ' t.1 <;> simp [h]
      have hj0_half : j0 < q / 2 := lt_of_lt_of_le hj0_m hq_half
      have hj'_half : j' < q / 2 := lt_of_lt_of_le hj'_m hq_half
      have hle_half := two_mul_sub_eq_mod_count_le q j0 j' γ0 γ' hq_pos heven hne hj0_half hj'_half
      omega

/-- Bayes loss of main question `qIdx` under main-letter distribution `p_main`. -/
noncomputable def mainBayesLoss (T : PermTest) (P : CompilerParams)
    (qIdx : Fin (P.M0 * P.M0 + P.M0 ^ P.q)) (p_main : Fin P.M0 → ℝ) : ℝ :=
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  Finset.univ.inf' (fin_univ_nonempty hq_pos) (fun aMain : Fin P.q =>
    ∑ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qIdx.1 aMain.1 : ℝ))

private lemma mainBayesLoss_le_eval (T : PermTest) (P : CompilerParams)
    (qIdx : Fin (P.M0 * P.M0 + P.M0 ^ P.q)) (p_main : Fin P.M0 → ℝ) (aMain : Fin P.q) :
    mainBayesLoss T P qIdx p_main ≤
      ∑ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qIdx.1 aMain.1 : ℝ) := by
  unfold mainBayesLoss
  exact Finset.inf'_le (fun a : Fin P.q =>
    ∑ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qIdx.1 a.1 : ℝ))
    (Finset.mem_univ aMain)

/-- RHS functional of §3.4 Eq. `(3.1)` on arbitrary posteriors. -/
private noncomputable def domRhsFn (T : PermTest) (P : CompilerParams)
    (hq_pos : 0 < P.q) (j0 : ℕ) (ν : Fin P.M0 × (Fin P.lSig → Fin P.q) → ℝ) : ℝ :=
  let pm := margLeft ν
  let qraw : Fin 4 → Fin P.q → ℝ := fun s x =>
    ∑ m : Fin P.M0, if mainRaw P m.1 s = x then pm m else 0
  let qC : Fin P.lSig → Fin P.q → ℝ := fun ℓ x =>
    ∑ mc, if mc.2 ℓ = x then ν mc else 0
  let pr : Fin P.lSig → ℝ := fun ℓ =>
    ∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν mc else 0
  let zr : Fin 3 → ℝ := fun i => F_R (qraw ⟨i.1, by omega⟩)
  let zc : Fin (3 * (P.nOps - 1) + 1) → ℝ := fun ℓ =>
    F_R (qC ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)
  (P.B : ℝ) + ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
    (pr ℓ + V_R hq_pos (qC ℓ) - V_R hq_pos (qraw (sigRawSlot P ℓ))) +
    (P.eps : ℝ) * psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j0 zr zc

private lemma e_term_nonneg_3_1 (P : CompilerParams) (hq_pos : 0 < P.q)
    (ν : Fin P.M0 × (Fin P.lSig → Fin P.q) → ℝ) (hν : IsProbDist ν) (ℓ : Fin P.lSig) :
    let pm := margLeft ν
    let qA : Fin P.q → ℝ := fun x => ∑ m : Fin P.M0, if mainSig P m.1 ℓ = x then pm m else 0
    let qC : Fin P.q → ℝ := fun x => ∑ mc, if mc.2 ℓ = x then ν mc else 0
    let pr : ℝ := ∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν mc else 0
    0 ≤ pr + V_R hq_pos qC - V_R hq_pos qA := by
  classical
  intro pm qA qC pr
  have hpm := margLeft_isProbDist hν
  have hqA : IsProbDist qA := ⟨fun x => Finset.sum_nonneg (fun m _ => by
    split_ifs <;> [exact hpm.1 m; exact le_rfl]), by
    dsimp [qA, pm]; rw [Finset.sum_comm]; simp [hpm.2]⟩
  have hqC : IsProbDist qC := ⟨fun x => Finset.sum_nonneg (fun mc _ => by
    split_ifs <;> [exact hν.1 mc; exact le_rfl]), by
    dsimp [qC]; rw [Finset.sum_comm]; simp [hν.2]⟩
  let γ : Fin P.q × Fin P.q → ℝ := fun ab =>
    ∑ mc, if mainSig P mc.1.1 ℓ = ab.1 ∧ mc.2 ℓ = ab.2 then ν mc else 0
  have hγ : IsProbDist γ := ⟨fun ab => Finset.sum_nonneg (fun mc _ => by
      split_ifs <;> [exact hν.1 mc; exact le_rfl]), by
    dsimp [γ]
    rw [Fintype.sum_prod_type]
    have hs : ∀ mc : Fin P.M0 × (Fin P.lSig → Fin P.q),
        ∑ a : Fin P.q, ∑ b : Fin P.q,
          (if mainSig P mc.1.1 ℓ = a ∧ mc.2 ℓ = b then ν mc else 0) = ν mc := by
      intro mc
      calc
        ∑ a : Fin P.q, ∑ b : Fin P.q,
            (if mainSig P mc.1.1 ℓ = a ∧ mc.2 ℓ = b then ν mc else 0)
            = ∑ a : Fin P.q, (if mainSig P mc.1.1 ℓ = a then
                ∑ b : Fin P.q, (if mc.2 ℓ = b then ν mc else 0) else 0) := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              by_cases ha : mainSig P mc.1.1 ℓ = a <;> simp [ha]
        _ = ∑ b : Fin P.q, (if mc.2 ℓ = b then ν mc else 0) := by
              rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]
        _ = ν mc := by
              rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]
    calc
      ∑ x : Fin P.q, ∑ x_1 : Fin P.q, ∑ mc,
          (if mainSig P mc.1.1 ℓ = x ∧ mc.2 ℓ = x_1 then ν mc else 0)
          = ∑ x : Fin P.q, ∑ mc, ∑ x_1 : Fin P.q,
              (if mainSig P mc.1.1 ℓ = x ∧ mc.2 ℓ = x_1 then ν mc else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ mc, ∑ x : Fin P.q, ∑ x_1 : Fin P.q,
            (if mainSig P mc.1.1 ℓ = x ∧ mc.2 ℓ = x_1 then ν mc else 0) := Finset.sum_comm
      _ = ∑ mc, ν mc := Finset.sum_congr rfl (fun mc _ => hs mc)
      _ = 1 := hν.2⟩
  have hmL : margLeft γ = qA := by
    ext a
    dsimp [margLeft, γ, qA, pm]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    by_cases hma : mainSig P m.1 ℓ = a
    · simp only [hma, true_and, ↓reduceIte]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun c _ => by
        rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte])
    · simp [hma]
  have hmR : margRight γ = qC := by
    ext b
    dsimp [margRight, γ, qC]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun mc _ => ?_)
    by_cases hcb : mc.2 ℓ = b
    · simp only [hcb, and_true, ↓reduceIte]
      rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]
    · simp [hcb]
  have hpr_eq : ∑ ab : Fin P.q × Fin P.q, (if ab.1 ≠ ab.2 then γ ab else 0) = pr := by
    dsimp [γ, pr]
    rw [Fintype.sum_prod_type]
    calc
      ∑ a : Fin P.q, ∑ b : Fin P.q, (if a ≠ b then ∑ mc,
          (if mainSig P mc.1.1 ℓ = a ∧ mc.2 ℓ = b then ν mc else 0) else 0)
          = ∑ mc, ∑ a : Fin P.q, ∑ b : Fin P.q, (if a ≠ b then
              (if mainSig P mc.1.1 ℓ = a ∧ mc.2 ℓ = b then ν mc else 0) else 0) := by
            have hpull : ∀ a b : Fin P.q, (if a ≠ b then ∑ mc,
                (if mainSig P mc.1.1 ℓ = a ∧ mc.2 ℓ = b then ν mc else 0) else 0) =
                ∑ mc, (if a ≠ b then
                  (if mainSig P mc.1.1 ℓ = a ∧ mc.2 ℓ = b then ν mc else 0) else 0) :=
              fun a b => by by_cases h : a ≠ b <;> simp [h]
            simp_rw [hpull]
            rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm), Finset.sum_comm]
      _ = ∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν mc else 0 := by
            refine Finset.sum_congr rfl (fun mc _ => ?_)
            have hinner : ∀ x : Fin P.q,
                (∑ y : Fin P.q, if x ≠ y then
                  (if mainSig P mc.1.1 ℓ = x ∧ mc.2 ℓ = y then ν mc else 0) else 0) =
                if mainSig P mc.1.1 ℓ = x then
                  (if x ≠ mc.2 ℓ then ν mc else 0) else 0 := by
              intro x
              by_cases hax : mainSig P mc.1.1 ℓ = x
              · subst hax
                rw [Finset.sum_eq_single (mc.2 ℓ)]
                · simp
                · intro y _ hyb; simp [Ne.symm hyb]
                · intro hb; exact absurd (Finset.mem_univ (mc.2 ℓ)) hb
              · simp [hax]
            simp_rw [hinner]
            rw [Finset.sum_eq_single (mainSig P mc.1.1 ℓ)]
            · simp
            · intro x _ hxa; simp [Ne.symm hxa]
            · intro ha; exact absurd (Finset.mem_univ (mainSig P mc.1.1 ℓ)) ha
  have htv := tvDist_marginal_le_prob_ne hγ
  rw [hmL, hmR, hpr_eq] at htv
  have hlip := V_R_lip hq_pos hqA hqC
  rw [abs_le] at hlip
  linarith

private lemma domRhsFn_pos_3_1 (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hq_pos : 0 < P.q) (j0 : ℕ)
    (ν : Fin P.M0 × (Fin P.lSig → Fin P.q) → ℝ) (hν : IsProbDist ν) :
    0 ≤ domRhsFn T P hq_pos j0 ν := by
  classical
  dsimp [domRhsFn]
  set pm := margLeft ν
  have hpm := margLeft_isProbDist hν
  have hqr : ∀ s, IsProbDist (fun x => ∑ m : Fin P.M0, if mainRaw P m.1 s = x then pm m else 0) :=
    fun s => ⟨fun _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> [exact hpm.1 _; exact
        le_rfl]),
      by dsimp [pm]; rw [Finset.sum_comm]; simp [hpm.2]⟩
  have hqc : ∀ ℓ, IsProbDist (fun x => ∑ mc, if mc.2 ℓ = x then ν mc else 0) :=
    fun ℓ => ⟨fun _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> [exact hν.1 _; exact
        le_rfl]),
      by rw [Finset.sum_comm]; simp [hν.2]⟩
  have hsum_osc : -2 * (P.Sa : ℝ) ≤ ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
      ((∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν mc else 0) +
        V_R hq_pos (fun x => ∑ mc, if mc.2 ℓ = x then ν mc else 0) -
        V_R hq_pos (fun x => ∑ m, if mainRaw P m.1 (sigRawSlot P ℓ) = x then pm m else 0)) := by
    calc
      -2 * (P.Sa : ℝ) = ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * (-2) := by
          rw [← Finset.sum_mul]
          have hSa_eq : (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ)) = (P.Sa : ℝ) := by
            unfold CompilerParams.Sa
            rw [Fin.sum_univ_eq_sum_range (fun ℓ : ℕ => (P.aSig ℓ : ℝ))]
            push_cast; rfl
          rw [hSa_eq]; ring
      _ ≤ _ := by
          refine Finset.sum_le_sum (fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          have hpr_nn : 0 ≤ ∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν mc else 0 :=
            Finset.sum_nonneg (fun _ _ => by split_ifs <;> [exact hν.1 _; exact le_rfl])
          have hv1 := V_R_bounds hq_pos (hqc ℓ)
          have hv2 := V_R_bounds hq_pos (hqr (sigRawSlot P ℓ))
          have hq_le1 : 1 / (P.q : ℝ) ≤ 1 := by
            have : (1 : ℝ) ≤ (P.q : ℝ) := by exact_mod_cast le_trans (by norm_num) P.q_ge_32
            exact div_le_one_of_le₀ this (by positivity)
          linarith
  have hpsi_bd : |psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j0
      (fun i => F_R (fun x => ∑ m, if mainRaw P m.1 ⟨i.1, by omega⟩ = x then pm m else 0))
      (fun ℓ => F_R (fun x => ∑ mc, if mc.2 ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩ = x
        then ν mc else 0))| ≤ (P.K : ℝ) :=
    abs_psiPolyR_le_K T P hm hn hr j0 (fun i => F_R_bounds _) (fun ℓ => F_R_bounds _)
  have heps_bd : (P.eps : ℝ) * |psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j0
      (fun i => F_R (fun x => ∑ m, if mainRaw P m.1 ⟨i.1, by omega⟩ = x then pm m else 0))
      (fun ℓ => F_R (fun x => ∑ mc, if mc.2 ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩ = x
        then ν mc else 0))| < 1 := by
    have h1 := mul_le_mul_of_nonneg_left hpsi_bd (Rat.cast_nonneg.mpr P.eps_pos.le)
    have h2 : (P.eps : ℝ) * (P.K : ℝ) < 1 := by exact_mod_cast P.eps_mul_K_lt_one
    exact lt_of_le_of_lt h1 h2
  have heps_gt : -1 < (P.eps : ℝ) * psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T)
      T.accept j0
      (fun i => F_R (fun x => ∑ m, if mainRaw P m.1 ⟨i.1, by omega⟩ = x then pm m else 0))
      (fun ℓ => F_R (fun x => ∑ mc, if mc.2 ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩ = x
        then ν mc else 0)) := by
    have heps_abs : |(P.eps : ℝ) * psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T)
        T.accept j0
        (fun i => F_R (fun x => ∑ m, if mainRaw P m.1 ⟨i.1, by omega⟩ = x then pm m else 0))
        (fun ℓ => F_R (fun x => ∑ mc, if mc.2 ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩
          = x then ν mc else 0))| < 1 := by
      rw [abs_mul, abs_of_nonneg (Rat.cast_nonneg.mpr P.eps_pos.le)]
      exact heps_bd
    exact (abs_lt.mp heps_abs).1
  have hB_eq : (P.B : ℝ) = 100 * ((P.Sa : ℝ) + (P.K : ℝ) + 1) := by
    unfold CompilerParams.B; push_cast; rfl
  have hSa_nn : (0 : ℝ) ≤ P.Sa := Nat.cast_nonneg _
  have hK_nn : (0 : ℝ) ≤ P.K := Nat.cast_nonneg _
  linarith

private lemma domRhsFn_lip_3_1 (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hq_pos : 0 < P.q) (j0 : ℕ)
    (ν₁ ν₂ : Fin P.M0 × (Fin P.lSig → Fin P.q) → ℝ)
    (hν₁ : IsProbDist ν₁) (hν₂ : IsProbDist ν₂) :
    |domRhsFn T P hq_pos j0 ν₁ - domRhsFn T P hq_pos j0 ν₂| ≤
      (3 * (P.Sa : ℝ) + 32 * (P.eps : ℝ) * (P.K : ℝ)) * tvDist ν₁ ν₂ := by
  classical
  have hpm₁ := margLeft_isProbDist hν₁
  have hpm₂ := margLeft_isProbDist hν₂
  have htv_pm : tvDist (margLeft ν₁) (margLeft ν₂) ≤ tvDist ν₁ ν₂ := by
    unfold margLeft tvDist
    calc
      (1 / 2 : ℝ) * ∑ m : Fin P.M0, |∑ c, ν₁ (m, c) - ∑ c, ν₂ (m, c)|
          ≤ (1 / 2 : ℝ) * ∑ m : Fin P.M0, ∑ c, |ν₁ (m, c) - ν₂ (m, c)| := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun m _ => ?_)) (by norm_num)
            rw [← Finset.sum_sub_distrib]
            exact Finset.abs_sum_le_sum_abs _ _
      _ = (1 / 2 : ℝ) * ∑ mc, |ν₁ mc - ν₂ mc| := by rw [Fintype.sum_prod_type]
  have htv_raw : ∀ s : Fin 4, tvDist
      (fun x => ∑ m, if mainRaw P m.1 s = x then margLeft ν₁ m else 0)
      (fun x => ∑ m, if mainRaw P m.1 s = x then margLeft ν₂ m else 0) ≤ tvDist ν₁ ν₂ :=
    fun s => le_trans (tvDist_pushforward_le hpm₁.1 hpm₂.1 (fun m => mainRaw P m.1 s)) htv_pm
  have htv_C : ∀ ℓ : Fin P.lSig, tvDist
      (fun x => ∑ mc, if mc.2 ℓ = x then ν₁ mc else 0)
      (fun x => ∑ mc, if mc.2 ℓ = x then ν₂ mc else 0) ≤ tvDist ν₁ ν₂ :=
    fun ℓ => tvDist_pushforward_le hν₁.1 hν₂.1 (fun mc => mc.2 ℓ)
  have hpr_diff : ∀ ℓ : Fin P.lSig,
      |(∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₁ mc else 0) -
        (∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₂ mc else 0)| ≤ tvDist ν₁ ν₂ := by
    intro ℓ
    let f : Fin P.M0 × (Fin P.lSig → Fin P.q) → Bool := fun mc =>
      decide (mainSig P mc.1.1 ℓ ≠ mc.2 ℓ)
    have hpf := tvDist_pushforward_le hν₁.1 hν₂.1 f
    have htrue1 : (∑ mc, if f mc = true then ν₁ mc else 0) =
        ∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₁ mc else 0 :=
      Finset.sum_congr rfl (fun mc _ => by simp [f])
    have htrue2 : (∑ mc, if f mc = true then ν₂ mc else 0) =
        ∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₂ mc else 0 :=
      Finset.sum_congr rfl (fun mc _ => by simp [f])
    have hfalse1 : (∑ mc, if f mc = false then ν₁ mc else 0) =
        1 - ∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₁ mc else 0 := by
      have hs : ∑ mc, ((if f mc = true then ν₁ mc else 0) +
          (if f mc = false then ν₁ mc else 0)) = 1 := by
        rw [← hν₁.2]; exact Finset.sum_congr rfl (fun mc _ => by cases f mc <;> simp)
      rw [Finset.sum_add_distrib, htrue1] at hs; linarith
    have hfalse2 : (∑ mc, if f mc = false then ν₂ mc else 0) =
        1 - ∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₂ mc else 0 := by
      have hs : ∑ mc, ((if f mc = true then ν₂ mc else 0) +
          (if f mc = false then ν₂ mc else 0)) = 1 := by
        rw [← hν₂.2]; exact Finset.sum_congr rfl (fun mc _ => by cases f mc <;> simp)
      rw [Finset.sum_add_distrib, htrue2] at hs; linarith
    unfold tvDist at hpf
    have hpf' : (1 / 2 : ℝ) * ∑ x : Bool,
        |(∑ ω, if f ω = x then ν₁ ω else 0) - (∑ ω, if f ω = x then ν₂ ω else 0)| ≤
        tvDist ν₁ ν₂ := hpf
    rw [Fintype.sum_bool, htrue1, htrue2, hfalse1, hfalse2] at hpf'
    have heq : (1 / 2 : ℝ) * (|(∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₁ mc else 0) -
        (∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₂ mc else 0)| +
        |(1 - ∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₁ mc else 0) -
        (1 - ∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₂ mc else 0)|) =
        |(∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₁ mc else 0) -
        (∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₂ mc else 0)| := by
      rw [show (1 - ∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₁ mc else 0) -
          (1 - ∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₂ mc else 0) =
          -((∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₁ mc else 0) -
            (∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₂ mc else 0)) from by ring, abs_neg]
      ring
    linarith
  have hpsi_d := psiPolyR_lip T P hm hn hr j0
    (fun i => F_R_bounds _) (fun i => F_R_bounds _)
    (fun ℓ => F_R_bounds _) (fun ℓ => F_R_bounds _)
    (fun i => le_trans (F_R_lip _ _) (mul_le_mul_of_nonneg_left (htv_raw ⟨i.1, by omega⟩)
      (by norm_num)))
    (fun ℓ => le_trans (F_R_lip _ _) (mul_le_mul_of_nonneg_left
      (htv_C ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩) (by norm_num)))
  have hqr1 : ∀ s, IsProbDist (fun x => ∑ m, if mainRaw P m.1 s = x then margLeft ν₁ m else 0) :=
    fun s => ⟨fun _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> [exact hpm₁.1 _; exact
        le_rfl]),
      by rw [Finset.sum_comm]; simp [hpm₁.2]⟩
  have hqr2 : ∀ s, IsProbDist (fun x => ∑ m, if mainRaw P m.1 s = x then margLeft ν₂ m else 0) :=
    fun s => ⟨fun _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> [exact hpm₂.1 _; exact
        le_rfl]),
      by rw [Finset.sum_comm]; simp [hpm₂.2]⟩
  have hqc1 : ∀ ℓ, IsProbDist (fun x => ∑ mc, if mc.2 ℓ = x then ν₁ mc else 0) :=
    fun ℓ => ⟨fun _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> [exact hν₁.1 _; exact
        le_rfl]),
      by rw [Finset.sum_comm]; simp [hν₁.2]⟩
  have hqc2 : ∀ ℓ, IsProbDist (fun x => ∑ mc, if mc.2 ℓ = x then ν₂ mc else 0) :=
    fun ℓ => ⟨fun _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> [exact hν₂.1 _; exact
        le_rfl]),
      by rw [Finset.sum_comm]; simp [hν₂.2]⟩
  dsimp [domRhsFn]
  have hsum_d : |∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
      ((∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₁ mc else 0) +
        V_R hq_pos (fun x => ∑ mc, if mc.2 ℓ = x then ν₁ mc else 0) -
        V_R hq_pos (fun x => ∑ m, if mainRaw P m.1 (sigRawSlot P ℓ) = x
          then margLeft ν₁ m else 0)) -
      ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
      ((∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₂ mc else 0) +
        V_R hq_pos (fun x => ∑ mc, if mc.2 ℓ = x then ν₂ mc else 0) -
        V_R hq_pos (fun x => ∑ m, if mainRaw P m.1 (sigRawSlot P ℓ) = x
          then margLeft ν₂ m else 0))| ≤ 3 * (P.Sa : ℝ) * tvDist ν₁ ν₂ := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      ∑ ℓ : Fin P.lSig, |(P.aSig ℓ.1 : ℝ) *
          ((∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₁ mc else 0) +
            V_R hq_pos (fun x => ∑ mc, if mc.2 ℓ = x then ν₁ mc else 0) -
            V_R hq_pos (fun x => ∑ m, if mainRaw P m.1 (sigRawSlot P ℓ) = x
              then margLeft ν₁ m else 0)) -
          (P.aSig ℓ.1 : ℝ) *
          ((∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₂ mc else 0) +
            V_R hq_pos (fun x => ∑ mc, if mc.2 ℓ = x then ν₂ mc else 0) -
            V_R hq_pos (fun x => ∑ m, if mainRaw P m.1 (sigRawSlot P ℓ) = x
              then margLeft ν₂ m else 0))| ≤
          ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * (3 * tvDist ν₁ ν₂) := by
        refine Finset.sum_le_sum (fun ℓ _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hv1 := le_trans (V_R_lip hq_pos (hqc1 ℓ) (hqc2 ℓ)) (htv_C ℓ)
        have hv2 := le_trans (V_R_lip hq_pos (hqr1 (sigRawSlot P ℓ)) (hqr2 (sigRawSlot P ℓ)))
          (htv_raw (sigRawSlot P ℓ))
        have hd3 := hpr_diff ℓ
        have hsub : ∀ x1 y1 z1 x2 y2 z2 : ℝ, (x1 + y1 - z1) - (x2 + y2 - z2) =
            (x1 - x2) + (y1 - y2) - (z1 - z2) := fun _ _ _ _ _ _ => by ring
        have h3tri : ∀ a b c : ℝ, |a + b - c| ≤ |a| + |b| + |c| := fun a b c => by
          calc
            |a + b - c| = |(a + b) + (-c)| := by ring_nf
            _ ≤ |a + b| + |-c| := abs_add_le _ _
            _ = |a + b| + |c| := by rw [abs_neg]
            _ ≤ (|a| + |b|) + |c| := add_le_add (abs_add_le a b) le_rfl
            _ = |a| + |b| + |c| := by ring
        rw [hsub]
        exact le_trans (h3tri _ _ _) (by linarith)
      _ = 3 * (P.Sa : ℝ) * tvDist ν₁ ν₂ := by
        rw [← Finset.sum_mul]
        have hSa_eq : (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ)) = (P.Sa : ℝ) := by
          unfold CompilerParams.Sa
          rw [Fin.sum_univ_eq_sum_range (fun ℓ : ℕ => (P.aSig ℓ : ℝ))]
          push_cast; rfl
        rw [hSa_eq]; ring
  have heps_d :
      |(P.eps : ℝ) * psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j0
          (fun i => F_R (fun x => ∑ m, if mainRaw P m.1 ⟨i.1, by omega⟩ = x then margLeft ν₁ m
            else 0))
          (fun ℓ => F_R (fun x => ∑ mc, if mc.2 ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩
            = x then ν₁ mc else 0)) -
        (P.eps : ℝ) * psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j0
          (fun i => F_R (fun x => ∑ m, if mainRaw P m.1 ⟨i.1, by omega⟩ = x then margLeft ν₂ m
            else 0))
          (fun ℓ => F_R (fun x => ∑ mc, if mc.2 ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩
            = x then ν₂ mc else 0))| ≤
      32 * (P.eps : ℝ) * (P.K : ℝ) * tvDist ν₁ ν₂ := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Rat.cast_nonneg.mpr P.eps_pos.le)]
    have hm1 := mul_le_mul_of_nonneg_left hpsi_d (Rat.cast_nonneg.mpr P.eps_pos.le)
    linarith
  have hsplit : ∀ B s1 s2 e1 e2 : ℝ, (B + s1 + e1) - (B + s2 + e2) = (s1 - s2) + (e1 - e2) :=
    fun _ _ _ _ _ => by ring
  rw [hsplit]
  exact le_trans (abs_add_le _ _) (by linarith)

private lemma peel_domination_3_1 (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hq_pos : 0 < P.q) (j0 : ℕ)
    (qIdx : Fin (P.M0 * P.M0 + P.M0 ^ P.q))
    (μ ν₁ : Fin P.M0 × (Fin P.lSig → Fin P.q) → ℝ)
    (hμ : IsProbDist μ) (hν₁ : IsProbDist ν₁) (u H : ℝ)
    (hsub : ∀ mc, u * ν₁ mc ≤ μ mc)
    (hH_lip : 3 * (P.Sa : ℝ) + 32 * (P.eps : ℝ) * (P.K : ℝ) ≤ H)
    (hcontact : H ≤ domRhsFn T P hq_pos j0 ν₁)
    (hmbl : mainBayesLoss T P qIdx (margLeft μ) ≤ u * H) :
    mainBayesLoss T P qIdx (margLeft μ) ≤ domRhsFn T P hq_pos j0 μ := by
  have hu_le1 : u ≤ 1 := by
    calc
      u = u * 1 := (mul_one u).symm
      _ = ∑ mc, u * ν₁ mc := by rw [← Finset.mul_sum, hν₁.2]
      _ ≤ ∑ mc, μ mc := Finset.sum_le_sum (fun mc _ => hsub mc)
      _ = 1 := hμ.2
  have htv_le : tvDist μ ν₁ ≤ 1 - u := by
    unfold tvDist
    have htri : ∑ mc, |μ mc - ν₁ mc| ≤ ∑ mc, ((μ mc - u * ν₁ mc) + (1 - u) * ν₁ mc) := by
      refine Finset.sum_le_sum (fun mc _ => ?_)
      have h1 : 0 ≤ μ mc - u * ν₁ mc := sub_nonneg.mpr (hsub mc)
      have h2 : 0 ≤ (1 - u) * ν₁ mc := mul_nonneg (sub_nonneg.mpr hu_le1) (hν₁.1 mc)
      have heq : μ mc - ν₁ mc = (μ mc - u * ν₁ mc) - (1 - u) * ν₁ mc := by ring
      rw [heq]
      calc
        |(μ mc - u * ν₁ mc) - (1 - u) * ν₁ mc|
            ≤ |μ mc - u * ν₁ mc| + |(1 - u) * ν₁ mc| := abs_sub _ _
        _ = (μ mc - u * ν₁ mc) + (1 - u) * ν₁ mc := by
            rw [abs_of_nonneg h1, abs_of_nonneg h2]
    have hsum_rhs : ∑ mc, ((μ mc - u * ν₁ mc) + (1 - u) * ν₁ mc) = 2 * (1 - u) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hμ.2, ← Finset.mul_sum,
        ← Finset.mul_sum, hν₁.2]
      ring
    linarith
  have htv_nn : 0 ≤ tvDist μ ν₁ := tvDist_nonneg _ _
  have hlip := domRhsFn_lip_3_1 T P hm hn hr hq_pos j0 μ ν₁ hμ hν₁
  have hdiff : domRhsFn T P hq_pos j0 ν₁ - domRhsFn T P hq_pos j0 μ ≤
      |domRhsFn T P hq_pos j0 μ - domRhsFn T P hq_pos j0 ν₁| := by
    rw [abs_sub_comm]; exact le_abs_self _
  have hmul1 : (3 * (P.Sa : ℝ) + 32 * (P.eps : ℝ) * (P.K : ℝ)) * tvDist μ ν₁ ≤
      H * tvDist μ ν₁ :=
    mul_le_mul_of_nonneg_right hH_lip htv_nn
  have hH_nn : 0 ≤ H := by
    have hSa_nn : (0 : ℝ) ≤ P.Sa := Nat.cast_nonneg _
    have heps_nn : (0 : ℝ) ≤ P.eps := Rat.cast_nonneg.mpr P.eps_pos.le
    have hK_nn : (0 : ℝ) ≤ P.K := Nat.cast_nonneg _
    have hepsK_nn : 0 ≤ (P.eps : ℝ) * (P.K : ℝ) := mul_nonneg heps_nn hK_nn
    linarith
  have hmul2 : H * tvDist μ ν₁ ≤ H * (1 - u) := mul_le_mul_of_nonneg_left htv_le hH_nn
  linarith

private lemma psiPolyR_zero_nonneg (T : PermTest) (P : CompilerParams) (j0 : ℕ) :
    0 ≤ psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j0
      (fun _ => 0) (fun _ => 0) := by
  unfold psiPolyR
  have hrf0 : ∀ u : ℕ, ∀ i : Fin 3,
      (if u = 0 then (0 : ℝ)
      else if h : 3 * (u - 1) + i.1 < 3 * (P.nOps - 1) + 1 then (0 : ℝ) else 0) = 0 := by
    intro u i; split_ifs <;> rfl
  simp_rw [hrf0]
  simp only [dite_eq_ite, ite_self]
  have h1 : (0 : ℝ) ≤ 1 -
      (if T.accept (colorMatchVec P.mWords j0) then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  have h2 : (∑ r : Fin P.mWords, if colorMatchBit j0 r.1 then ((0 : ℝ) - 0) ^ 2 else 0) =
      0 := Finset.sum_eq_zero (fun _ _ => by split_ifs <;> norm_num)
  have h3 : (∑ idx : Fin (opRelList T).length,
      ((2 ^ idx.1 : ℕ) : ℝ) * ((0 : ℝ) * 0 - 0 * 0)) = 0 :=
    Finset.sum_eq_zero (fun _ _ => by ring)
  have h4 : (∑ u : Fin P.nOps,
      ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) * ((0 : ℝ) * 0 - 0 * 0)) = 0 :=
    Finset.sum_eq_zero (fun _ _ => by ring)
  have h5 : (∑ rd : Fin P.mWords × Fin 3,
      ((2 ^ ((opRelList T).length + P.nOps + 3 * rd.1.1 + rd.2.1) : ℕ) : ℝ) *
        ((if (colorPairAt j0 rd.1.1).2 = rd.2 then (1 : ℝ) else 0) * 0 * (0 - 0) -
        (if (colorPairAt j0 rd.1.1).1 = rd.2 then (1 : ℝ) else 0) * 0 * (0 - 0))) = 0 :=
    Finset.sum_eq_zero (fun _ _ => by ring)
  linarith

private lemma pair_hcontact_3_1 (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hq_pos : 0 < P.q) (j0 : ℕ)
    (m1Fin m2Fin : Fin P.M0) (hm_ne : m1Fin ≠ m2Fin)
    (hpair_raw : ∀ r : Fin 4, mainRaw P m1Fin.1 r = mainRaw P m2Fin.1 r)
    (ν₁ : Fin P.M0 × (Fin P.lSig → Fin P.q) → ℝ) (hν₁ : IsProbDist ν₁)
    (hν₁_sum_m : ∀ m : Fin P.M0, (∑ c : Fin P.lSig → Fin P.q, ν₁ (m, c)) =
      if m = m1Fin then 1 / 2 else if m = m2Fin then 1 / 2 else 0) :
    (pairHeightQ P m1Fin.1 m2Fin.1 : ℝ) ≤ domRhsFn T P hq_pos j0 ν₁ := by
  classical
  have heps_lt_one : (P.eps : ℝ) * (P.K : ℝ) < 1 := by exact_mod_cast P.eps_mul_K_lt_one
  have heps_nn : (0 : ℝ) ≤ P.eps := Rat.cast_nonneg.mpr P.eps_pos.le
  have hq32R : (32 : ℝ) ≤ P.q := by exact_mod_cast P.q_ge_32
  have hq_ge_32 : 32 ≤ P.q := P.q_ge_32
  dsimp [domRhsFn]
  set pm₁ := margLeft ν₁
  set qraw₁ : Fin 4 → Fin P.q → ℝ := fun s x =>
    ∑ m : Fin P.M0, if mainRaw P m.1 s = x then pm₁ m else 0
  set qC₁ : Fin P.lSig → Fin P.q → ℝ := fun ℓ x =>
    ∑ mc, if mc.2 ℓ = x then ν₁ mc else 0
  set pr₁ : Fin P.lSig → ℝ := fun ℓ =>
    ∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₁ mc else 0
  set zr₁ : Fin 3 → ℝ := fun i => F_R (qraw₁ ⟨i.1, by omega⟩)
  set zc₁ : Fin (3 * (P.nOps - 1) + 1) → ℝ := fun ℓ =>
    F_R (qC₁ ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)
  have hpm₁ : IsProbDist pm₁ := margLeft_isProbDist hν₁
  have hpm₁_val : ∀ m : Fin P.M0, pm₁ m =
      if m = m1Fin then 1 / 2 else if m = m2Fin then 1 / 2 else 0 :=
    fun m => hν₁_sum_m m
  have hqraw₁_dirac : ∀ s : Fin 4, qraw₁ s =
      fun x : Fin P.q => if x = mainRaw P m1Fin.1 s then 1 else 0 := by
    intro s; ext x; dsimp [qraw₁]; simp_rw [hpm₁_val]
    have h1 : ∀ m : Fin P.M0,
        (if mainRaw P m.1 s = x then
          (if m = m1Fin then (1 / 2 : ℝ) else if m = m2Fin then 1 / 2 else 0) else 0) =
        (if m = m1Fin then (if mainRaw P m1Fin.1 s = x then 1 / 2 else 0) else 0) +
        (if m = m2Fin then (if mainRaw P m2Fin.1 s = x then 1 / 2 else 0) else 0) := by
      intro m
      by_cases hm1 : m = m1Fin
      · subst hm1; simp [hm_ne]
      · by_cases hm2 : m = m2Fin
        · subst hm2; simp [hm1]
        · simp [hm1, hm2]
    simp_rw [h1]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← hpair_raw s]
    by_cases hx : x = mainRaw P m1Fin.1 s
    · subst hx; simp; norm_num
    · have hne : mainRaw P m1Fin.1 s ≠ x := Ne.symm hx
      simp [hx, hne]
  have hVraw₁_zero : ∀ s : Fin 4, V_R hq_pos (qraw₁ s) = 0 := fun s => by
    rw [hqraw₁_dirac s]
    exact V_R_dirac hq_pos (le_trans (by norm_num) hq_ge_32) _
  have hzr₁_zero : ∀ i : Fin 3, zr₁ i = 0 := fun i => by
    dsimp [zr₁]; rw [hqraw₁_dirac]
    exact F_R_dirac (le_trans (by norm_num) hq_ge_32) _
  have hqc₁_prob : ∀ ℓ : Fin P.lSig, IsProbDist (qC₁ ℓ) := fun ℓ =>
    ⟨fun _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> [exact hν₁.1 _; exact le_rfl]),
      by dsimp [qC₁]; rw [Finset.sum_comm]; simp [hν₁.2]⟩
  have hE₁_ge : ∀ ℓ : Fin P.lSig,
      (if mainSig P m1Fin.1 ℓ = mainSig P m2Fin.1 ℓ then (0 : ℝ) else 1 / 2) ≤
        pr₁ ℓ + V_R hq_pos (qC₁ ℓ) - V_R hq_pos (qraw₁ (sigRawSlot P ℓ)) := by
    intro ℓ
    rw [hVraw₁_zero, sub_zero]
    by_cases hsig : mainSig P m1Fin.1 ℓ = mainSig P m2Fin.1 ℓ
    · simp only [hsig, ↓reduceIte]
      have hqA_dirac : (fun x : Fin P.q =>
          ∑ m : Fin P.M0, if mainSig P m.1 ℓ = x then pm₁ m else 0) =
          fun x => if x = mainSig P m1Fin.1 ℓ then 1 else 0 := by
        ext x; simp_rw [hpm₁_val]
        have h1 : ∀ m : Fin P.M0,
            (if mainSig P m.1 ℓ = x then
              (if m = m1Fin then (1 / 2 : ℝ) else if m = m2Fin then 1 / 2 else 0) else 0) =
            (if m = m1Fin then (if mainSig P m1Fin.1 ℓ = x then 1 / 2 else 0) else 0) +
            (if m = m2Fin then (if mainSig P m2Fin.1 ℓ = x then 1 / 2 else 0) else 0) := by
          intro m
          by_cases hm1 : m = m1Fin
          · subst hm1; simp [hm_ne]
          · by_cases hm2 : m = m2Fin
            · subst hm2; simp [hm1]
            · simp [hm1, hm2]
        simp_rw [h1]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← hsig]
        by_cases hx : x = mainSig P m1Fin.1 ℓ
        · subst hx; simp; norm_num
        · have hne : mainSig P m1Fin.1 ℓ ≠ x := Ne.symm hx
          simp [hx, hne]
      have hEn := e_term_nonneg_3_1 P hq_pos ν₁ hν₁ ℓ
      have hVA0 : V_R hq_pos (fun x : Fin P.q =>
          ∑ m : Fin P.M0, if mainSig P m.1 ℓ = x then pm₁ m else 0) = 0 := by
        rw [hqA_dirac]; exact V_R_dirac hq_pos (le_trans (by norm_num) hq_ge_32) _
      dsimp at hEn
      rw [hVA0, sub_zero] at hEn
      exact hEn
    · simp only [hsig, ↓reduceIte]
      set s1 := mainSig P m1Fin.1 ℓ
      set s2 := mainSig P m2Fin.1 ℓ
      set q1 : Fin P.q → ℝ := fun x =>
        ∑ c : Fin P.lSig → Fin P.q, if c ℓ = x then ν₁ (m1Fin, c) else 0
      set q2 : Fin P.q → ℝ := fun x =>
        ∑ c : Fin P.lSig → Fin P.q, if c ℓ = x then ν₁ (m2Fin, c) else 0
      have hq1_nn : ∀ x, 0 ≤ q1 x := fun x =>
        Finset.sum_nonneg (fun c _ => by split_ifs <;> [exact hν₁.1 _; exact le_rfl])
      have hq2_nn : ∀ x, 0 ≤ q2 x := fun x =>
        Finset.sum_nonneg (fun c _ => by split_ifs <;> [exact hν₁.1 _; exact le_rfl])
      have hq1_sum : ∑ x : Fin P.q, q1 x = 1 / 2 := by
        dsimp [q1]; rw [Finset.sum_comm]; simp [hν₁_sum_m m1Fin]
      have hq2_sum : ∑ x : Fin P.q, q2 x = 1 / 2 := by
        dsimp [q2]; rw [Finset.sum_comm]; simp [hν₁_sum_m m2Fin]
      have hqC_eq : ∀ x, qC₁ ℓ x = q1 x + q2 x := by
        intro x; dsimp [qC₁, q1, q2]; rw [Fintype.sum_prod_type]
        have hsplit_m : ∀ m : Fin P.M0,
            (∑ c, if c ℓ = x then ν₁ (m, c) else 0) =
            (if m = m1Fin then ∑ c, if c ℓ = x then ν₁ (m1Fin, c) else 0 else 0) +
            (if m = m2Fin then ∑ c, if c ℓ = x then ν₁ (m2Fin, c) else 0 else 0) := by
          intro m
          by_cases hm1 : m = m1Fin
          · subst hm1; simp [hm_ne]
          · by_cases hm2 : m = m2Fin
            · subst hm2; simp [hm1]
            · have hsum0 := hν₁_sum_m m
              rw [ite_eq_right_of_eq_false _ _ (eq_false hm1),
                ite_eq_right_of_eq_false _ _ (eq_false hm2)] at hsum0
              have hsub0 : ∑ c, (if c ℓ = x then ν₁ (m, c) else 0) = 0 :=
                le_antisymm
                  (le_trans (Finset.sum_le_sum (fun c _ => by
                    split_ifs <;> [exact le_rfl; exact hν₁.1 (m, c)])) hsum0.le)
                  (Finset.sum_nonneg (fun c _ => by
                    split_ifs <;> [exact hν₁.1 (m, c); exact le_rfl]))
              simp only [hm1, hm2, ↓reduceIte, hsub0, add_zero]
        rw [Finset.sum_congr rfl (fun m _ => hsplit_m m)]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hpr_eq : pr₁ ℓ = 1 - q1 s1 - q2 s2 := by
        dsimp [pr₁]; rw [Fintype.sum_prod_type]
        have hsplit_m : ∀ m : Fin P.M0,
            (∑ c, if mainSig P m.1 ℓ ≠ c ℓ then ν₁ (m, c) else 0) =
            (if m = m1Fin then ∑ c, if s1 ≠ c ℓ then ν₁ (m1Fin, c) else 0 else 0) +
            (if m = m2Fin then ∑ c, if s2 ≠ c ℓ then ν₁ (m2Fin, c) else 0 else 0) := by
          intro m
          by_cases hm1 : m = m1Fin
          · subst hm1; simp [hm_ne, s1]
          · by_cases hm2 : m = m2Fin
            · subst hm2; simp [hm1, s2]
            · have hsum0 := hν₁_sum_m m
              rw [ite_eq_right_of_eq_false _ _ (eq_false hm1),
                ite_eq_right_of_eq_false _ _ (eq_false hm2)] at hsum0
              have hsub0 : ∑ c, (if mainSig P m.1 ℓ ≠ c ℓ then ν₁ (m, c) else 0) = 0 :=
                le_antisymm
                  (le_trans (Finset.sum_le_sum (fun c _ => by
                    split_ifs <;> [exact le_rfl; exact hν₁.1 (m, c)])) hsum0.le)
                  (Finset.sum_nonneg (fun c _ => by
                    split_ifs <;> [exact hν₁.1 (m, c); exact le_rfl]))
              simp only [hm1, hm2, ↓reduceIte, hsub0, add_zero]
        rw [Finset.sum_congr rfl (fun m _ => hsplit_m m)]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have h1 : (∑ c, if s1 ≠ c ℓ then ν₁ (m1Fin, c) else 0) = 1 / 2 - q1 s1 := by
          have hs : ∑ c, ((if s1 ≠ c ℓ then ν₁ (m1Fin, c) else 0) +
              (if c ℓ = s1 then ν₁ (m1Fin, c) else 0)) = 1 / 2 := by
            have hsum_c : ∑ c, ν₁ (m1Fin, c) = 1 / 2 := by simpa using hν₁_sum_m m1Fin
            rw [← hsum_c]
            refine Finset.sum_congr rfl (fun c _ => ?_)
            by_cases hc : c ℓ = s1 <;> simp [hc, Ne.symm]
          rw [Finset.sum_add_distrib] at hs; dsimp [q1]; linarith
        have h2 : (∑ c, if s2 ≠ c ℓ then ν₁ (m2Fin, c) else 0) = 1 / 2 - q2 s2 := by
          have hs : ∑ c, ((if s2 ≠ c ℓ then ν₁ (m2Fin, c) else 0) +
              (if c ℓ = s2 then ν₁ (m2Fin, c) else 0)) = 1 / 2 := by
            have hsum_c : ∑ c, ν₁ (m2Fin, c) = 1 / 2 := by simpa using hν₁_sum_m m2Fin
            rw [← hsum_c]
            refine Finset.sum_congr rfl (fun c _ => ?_)
            by_cases hc : c ℓ = s2 <;> simp [hc, Ne.symm]
          rw [Finset.sum_add_distrib] at hs; dsimp [q2]; linarith
        rw [h1, h2]; ring
      have hV_ge : (1 / 2 : ℝ) - pr₁ ℓ ≤ V_R hq_pos (qC₁ ℓ) := by
        unfold V_R; dsimp only
        refine le_min ?_ ?_
        · have hne : (Finset.univ : Finset (Fin P.q)).Nonempty := fin_univ_nonempty hq_pos
          obtain ⟨x0, _, hx0⟩ := Finset.exists_mem_eq_sup' hne (qC₁ ℓ)
          rw [hx0, hqC_eq x0, hpr_eq]
          have hq1_le : ∀ S : Finset (Fin P.q), ∑ x ∈ S, q1 x ≤ 1 / 2 := fun S =>
            le_trans (Finset.sum_le_univ_sum_of_nonneg hq1_nn) hq1_sum.le
          have hq2_le : ∀ S : Finset (Fin P.q), ∑ x ∈ S, q2 x ≤ 1 / 2 := fun S =>
            le_trans (Finset.sum_le_univ_sum_of_nonneg hq2_nn) hq2_sum.le
          have hbound : q1 s1 + q2 s2 + q1 x0 + q2 x0 ≤ 3 / 2 := by
            by_cases hx1 : x0 = s1
            · subst hx1
              have hq1s := Finset.single_le_sum (fun y _ => hq1_nn y) (Finset.mem_univ s1)
              have h2s : q2 s1 + q2 s2 ≤ 1 / 2 := by
                have hs := hq2_le ({s1, s2} : Finset (Fin P.q))
                rw [Finset.sum_pair hsig] at hs; exact hs
              linarith [hq1_sum]
            · by_cases hx2 : x0 = s2
              · subst hx2
                have hq2s := Finset.single_le_sum (fun y _ => hq2_nn y) (Finset.mem_univ s2)
                have h1s : q1 s1 + q1 s2 ≤ 1 / 2 := by
                  have hs := hq1_le ({s1, s2} : Finset (Fin P.q))
                  rw [Finset.sum_pair hsig] at hs; exact hs
                linarith [hq2_sum]
              · have h1s : q1 s1 + q1 x0 ≤ 1 / 2 := by
                  have hs := hq1_le ({s1, x0} : Finset (Fin P.q))
                  rw [Finset.sum_pair (Ne.symm hx1)] at hs; exact hs
                have h2s : q2 s2 + q2 x0 ≤ 1 / 2 := by
                  have hs := hq2_le ({s2, x0} : Finset (Fin P.q))
                  rw [Finset.sum_pair (Ne.symm hx2)] at hs; exact hs
                linarith
          linarith
        · have hd_pair := sum_sub_le_dU_R (hqc₁_prob ℓ).2 ({s1, s2} : Finset (Fin P.q))
          rw [Finset.sum_pair hsig, hqC_eq s1, hqC_eq s2] at hd_pair
          have hq1_s2_nn : 0 ≤ q1 s2 := hq1_nn s2
          have hq2_s1_nn : 0 ≤ q2 s1 := hq2_nn s1
          have h3q : 3 / (P.q : ℝ) ≤ 1 / 2 := by
            have h6 : (6 : ℝ) ≤ P.q := by linarith
            have hq_p : (0 : ℝ) < P.q := Nat.cast_pos.mpr hq_pos
            rw [div_le_div_iff₀ hq_p (by norm_num : (0 : ℝ) < 2)]
            linarith
          have h3_eq : (3 : ℝ) / (P.q : ℝ) = 3 * (1 / (P.q : ℝ)) := by ring
          rw [hpr_eq]; linarith
      linarith
  have hH_sum : (pairHeightQ P m1Fin.1 m2Fin.1 : ℝ) =
      (P.B : ℝ) + ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
        (if mainSig P m1Fin.1 ℓ = mainSig P m2Fin.1 ℓ then (0 : ℝ) else 1 / 2) := by
    unfold pairHeightQ; push_cast
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    by_cases hs : mainSig P m1Fin.1 ℓ = mainSig P m2Fin.1 ℓ
    · simp [hs]
    · simp [hs]; ring
  by_cases hzc_zero : ∀ ℓ : Fin P.lSig, F_R (qC₁ ℓ) = 0
  · have hpsi_nn : 0 ≤ psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T)
        T.accept j0 zr₁ zc₁ := by
      have hzr_fn : zr₁ = fun _ => 0 := funext hzr₁_zero
      have hzc_fn : zc₁ = fun _ => 0 :=
        funext (fun ℓ => hzc_zero ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)
      rw [hzr_fn, hzc_fn]
      exact psiPolyR_zero_nonneg T P j0
    have hsum_le : ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
        (if mainSig P m1Fin.1 ℓ = mainSig P m2Fin.1 ℓ then (0 : ℝ) else 1 / 2) ≤
        ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
          (pr₁ ℓ + V_R hq_pos (qC₁ ℓ) - V_R hq_pos (qraw₁ (sigRawSlot P ℓ))) :=
      Finset.sum_le_sum (fun ℓ _ => mul_le_mul_of_nonneg_left (hE₁_ge ℓ) (Nat.cast_nonneg _))
    have heps_nn2 : 0 ≤ (P.eps : ℝ) * psiPolyR P.mWords P.nOps (opRelList T)
        (wordNameIdx T) T.accept j0 zr₁ zc₁ := mul_nonneg heps_nn hpsi_nn
    linarith
  · have hex : ∃ ℓ₀ : Fin P.lSig, F_R (qC₁ ℓ₀) ≠ 0 := by
      by_contra hno
      exact hzc_zero (fun ℓ => by by_contra hne; exact hno ⟨ℓ, hne⟩)
    obtain ⟨ℓ₀, hℓ₀⟩ := hex
    have hF_pos : 0 < F_R (qC₁ ℓ₀) := lt_of_le_of_ne (F_R_bounds _).1 (Ne.symm hℓ₀)
    have hdU_lt : dU_R (qC₁ ℓ₀) < 1 / 2 := by
      unfold F_R at hF_pos
      have hmax_pos : 0 < max 0 (2 - 4 * dU_R (qC₁ ℓ₀)) :=
        lt_of_lt_of_le hF_pos (min_le_right _ _)
      have h24 : 0 < 2 - 4 * dU_R (qC₁ ℓ₀) := by
        by_contra hle
        rw [max_eq_left (not_lt.mp hle)] at hmax_pos
        exact lt_irrefl _ hmax_pos
      linarith
    have hV_eq := V_R_eq_dU_sub_of_dU_le_half hq_pos (hqc₁_prob ℓ₀) hdU_lt.le
    have h1q : 1 / (P.q : ℝ) ≤ 1 / 32 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq32R
    have hextra : (if mainSig P m1Fin.1 ℓ₀ = mainSig P m2Fin.1 ℓ₀ then (0 : ℝ) else 1 / 2) +
        13 / 32 ≤ pr₁ ℓ₀ + V_R hq_pos (qC₁ ℓ₀) - V_R hq_pos (qraw₁ (sigRawSlot P ℓ₀)) := by
      rw [hVraw₁_zero, sub_zero, hV_eq]
      by_cases hsig0 : mainSig P m1Fin.1 ℓ₀ = mainSig P m2Fin.1 ℓ₀
      · simp only [hsig0, ↓reduceIte, zero_add]
        set s := mainSig P m1Fin.1 ℓ₀
        have hpr_ge := prob_disagree_ge_diff_point hν₁ ℓ₀ s
        have hqA_s : (∑ m : Fin P.M0, if mainSig P m.1 ℓ₀ = s then margLeft ν₁ m else 0) = 1 := by
          change (∑ m : Fin P.M0, if mainSig P m.1 ℓ₀ = s then pm₁ m else 0) = 1
          simp_rw [hpm₁_val]
          have h1 : ∀ m : Fin P.M0,
              (if mainSig P m.1 ℓ₀ = s then
                (if m = m1Fin then (1 / 2 : ℝ) else if m = m2Fin then 1 / 2 else 0) else 0) =
              (if m = m1Fin then (1 / 2 : ℝ) else 0) +
              (if m = m2Fin then (1 / 2 : ℝ) else 0) := by
            intro m
            by_cases hm1 : m = m1Fin
            · subst hm1; simp [hm_ne, s]
            · by_cases hm2 : m = m2Fin
              · subst hm2; simp [hm1, ← hsig0, s]
              · simp [hm1, hm2]
          simp_rw [h1]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          norm_num
        have hpt := sum_sub_le_dU_R (hqc₁_prob ℓ₀).2 ({s} : Finset (Fin P.q))
        simp only [Finset.sum_singleton] at hpt
        have hqC_eq' : (∑ mc, if mc.2 ℓ₀ = s then ν₁ mc else 0) = qC₁ ℓ₀ s := rfl
        have hpr_eq'' : (∑ mc, if mainSig P mc.1.1 ℓ₀ ≠ mc.2 ℓ₀ then ν₁ mc else 0) =
            pr₁ ℓ₀ := rfl
        linarith
      · simp only [hsig0, ↓reduceIte]
        set s1 := mainSig P m1Fin.1 ℓ₀
        set s2 := mainSig P m2Fin.1 ℓ₀
        set q1 : Fin P.q → ℝ := fun x =>
          ∑ c : Fin P.lSig → Fin P.q, if c ℓ₀ = x then ν₁ (m1Fin, c) else 0
        set q2 : Fin P.q → ℝ := fun x =>
          ∑ c : Fin P.lSig → Fin P.q, if c ℓ₀ = x then ν₁ (m2Fin, c) else 0
        have hqC_eq : ∀ x, qC₁ ℓ₀ x = q1 x + q2 x := fun x => by
          dsimp [qC₁, q1, q2]; rw [Fintype.sum_prod_type]
          have hsplit_m : ∀ m : Fin P.M0,
              (∑ c, if c ℓ₀ = x then ν₁ (m, c) else 0) =
              (if m = m1Fin then ∑ c, if c ℓ₀ = x then ν₁ (m1Fin, c) else 0 else 0) +
              (if m = m2Fin then ∑ c, if c ℓ₀ = x then ν₁ (m2Fin, c) else 0 else 0) := by
            intro m
            by_cases hm1 : m = m1Fin
            · subst hm1; simp [hm_ne]
            · by_cases hm2 : m = m2Fin
              · subst hm2; simp [hm1]
              · have hsum0 := hν₁_sum_m m
                rw [ite_eq_right_of_eq_false _ _ (eq_false hm1),
                  ite_eq_right_of_eq_false _ _ (eq_false hm2)] at hsum0
                have hsub0 : ∑ c, (if c ℓ₀ = x then ν₁ (m, c) else 0) = 0 :=
                  le_antisymm
                    (le_trans (Finset.sum_le_sum (fun c _ => by
                      split_ifs <;> [exact le_rfl; exact hν₁.1 (m, c)])) hsum0.le)
                    (Finset.sum_nonneg (fun c _ => by
                      split_ifs <;> [exact hν₁.1 (m, c); exact le_rfl]))
                simp only [hm1, hm2, ↓reduceIte, hsub0, add_zero]
          rw [Finset.sum_congr rfl (fun m _ => hsplit_m m)]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hpr_eq : pr₁ ℓ₀ = 1 - q1 s1 - q2 s2 := by
          dsimp [pr₁]; rw [Fintype.sum_prod_type]
          have hsplit_m : ∀ m : Fin P.M0,
              (∑ c, if mainSig P m.1 ℓ₀ ≠ c ℓ₀ then ν₁ (m, c) else 0) =
              (if m = m1Fin then ∑ c, if s1 ≠ c ℓ₀ then ν₁ (m1Fin, c) else 0 else 0) +
              (if m = m2Fin then ∑ c, if s2 ≠ c ℓ₀ then ν₁ (m2Fin, c) else 0 else 0) := by
            intro m
            by_cases hm1 : m = m1Fin
            · subst hm1; simp [hm_ne, s1]
            · by_cases hm2 : m = m2Fin
              · subst hm2; simp [hm1, s2]
              · have hsum0 := hν₁_sum_m m
                rw [ite_eq_right_of_eq_false _ _ (eq_false hm1),
                  ite_eq_right_of_eq_false _ _ (eq_false hm2)] at hsum0
                have hsub0 : ∑ c, (if mainSig P m.1 ℓ₀ ≠ c ℓ₀ then ν₁ (m, c) else 0) = 0 :=
                  le_antisymm
                    (le_trans (Finset.sum_le_sum (fun c _ => by
                      split_ifs <;> [exact le_rfl; exact hν₁.1 (m, c)])) hsum0.le)
                    (Finset.sum_nonneg (fun c _ => by
                      split_ifs <;> [exact hν₁.1 (m, c); exact le_rfl]))
                simp only [hm1, hm2, ↓reduceIte, hsub0, add_zero]
          rw [Finset.sum_congr rfl (fun m _ => hsplit_m m)]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have h1 : (∑ c, if s1 ≠ c ℓ₀ then ν₁ (m1Fin, c) else 0) = 1 / 2 - q1 s1 := by
            have hs : ∑ c, ((if s1 ≠ c ℓ₀ then ν₁ (m1Fin, c) else 0) +
                (if c ℓ₀ = s1 then ν₁ (m1Fin, c) else 0)) = 1 / 2 := by
              have hsum_c : ∑ c, ν₁ (m1Fin, c) = 1 / 2 := by simpa using hν₁_sum_m m1Fin
              rw [← hsum_c]
              refine Finset.sum_congr rfl (fun c _ => ?_)
              by_cases hc : c ℓ₀ = s1 <;> simp [hc, Ne.symm]
            rw [Finset.sum_add_distrib] at hs; dsimp [q1]; linarith
          have h2 : (∑ c, if s2 ≠ c ℓ₀ then ν₁ (m2Fin, c) else 0) = 1 / 2 - q2 s2 := by
            have hs : ∑ c, ((if s2 ≠ c ℓ₀ then ν₁ (m2Fin, c) else 0) +
                (if c ℓ₀ = s2 then ν₁ (m2Fin, c) else 0)) = 1 / 2 := by
              have hsum_c : ∑ c, ν₁ (m2Fin, c) = 1 / 2 := by simpa using hν₁_sum_m m2Fin
              rw [← hsum_c]
              refine Finset.sum_congr rfl (fun c _ => ?_)
              by_cases hc : c ℓ₀ = s2 <;> simp [hc, Ne.symm]
            rw [Finset.sum_add_distrib] at hs; dsimp [q2]; linarith
          rw [h1, h2]; ring
        have hd_pair := sum_sub_le_dU_R (hqc₁_prob ℓ₀).2 ({s1, s2} : Finset (Fin P.q))
        rw [Finset.sum_pair hsig0, hqC_eq s1, hqC_eq s2] at hd_pair
        have hq1_s2_nn : 0 ≤ q1 s2 :=
          Finset.sum_nonneg (fun c _ => by split_ifs <;> [exact hν₁.1 _; exact le_rfl])
        have hq2_s1_nn : 0 ≤ q2 s1 :=
          Finset.sum_nonneg (fun c _ => by split_ifs <;> [exact hν₁.1 _; exact le_rfl])
        have h2_eq : (2 : ℝ) / (P.q : ℝ) = 2 * (1 / (P.q : ℝ)) := by ring
        linarith
    have hsum_diff :
        ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
          (if mainSig P m1Fin.1 ℓ = mainSig P m2Fin.1 ℓ then (0 : ℝ) else 1 / 2) +
        (P.aSig ℓ₀.1 : ℝ) * (13 / 32) ≤
        ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
          (pr₁ ℓ + V_R hq_pos (qC₁ ℓ) - V_R hq_pos (qraw₁ (sigRawSlot P ℓ))) := by
      have hle_single : ∀ ℓ : Fin P.lSig,
          (P.aSig ℓ.1 : ℝ) *
            (if mainSig P m1Fin.1 ℓ = mainSig P m2Fin.1 ℓ then (0 : ℝ) else 1 / 2) +
            (if ℓ = ℓ₀ then (P.aSig ℓ₀.1 : ℝ) * (13 / 32) else 0) ≤
          (P.aSig ℓ.1 : ℝ) *
            (pr₁ ℓ + V_R hq_pos (qC₁ ℓ) - V_R hq_pos (qraw₁ (sigRawSlot P ℓ))) := by
        intro ℓ
        by_cases hℓ : ℓ = ℓ₀
        · subst hℓ; simp only [↓reduceIte, ← mul_add]
          exact mul_le_mul_of_nonneg_left hextra (Nat.cast_nonneg _)
        · simp only [hℓ, ↓reduceIte, add_zero]
          exact mul_le_mul_of_nonneg_left (hE₁_ge ℓ) (Nat.cast_nonneg _)
      calc
        _ = ∑ ℓ : Fin P.lSig,
            ((P.aSig ℓ.1 : ℝ) *
              (if mainSig P m1Fin.1 ℓ = mainSig P m2Fin.1 ℓ then (0 : ℝ) else 1 / 2) +
              (if ℓ = ℓ₀ then (P.aSig ℓ₀.1 : ℝ) * (13 / 32) else 0)) := by
            rw [Finset.sum_add_distrib]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        _ ≤ _ := Finset.sum_le_sum (fun ℓ _ => hle_single ℓ)
    have ha_ge : (2 : ℝ) ≤ (P.aSig ℓ₀.1 : ℝ) * (13 / 32) := by
      have ha0 : (64 * 32 : ℝ) ≤ P.aSig ℓ₀.1 := by
        unfold CompilerParams.aSig CompilerParams.wSig
        have hw : 1 ≤ 2 ^ ℓ₀.1 := Nat.one_le_pow _ _ (by norm_num)
        exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left 64 P.q_ge_32) hw
      linarith
    have hpsi_bd := abs_psiPolyR_le_K T P hm hn hr j0
      (fun i => F_R_bounds (qraw₁ ⟨i.1, by omega⟩))
      (fun ℓ => F_R_bounds (qC₁ ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩))
    have heps_bd : |(P.eps : ℝ) * psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T)
        T.accept j0 zr₁ zc₁| < 1 := by
      rw [abs_mul, abs_of_nonneg heps_nn]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpsi_bd heps_nn) heps_lt_one
    linarith [abs_lt.mp heps_bd]

private lemma pair_domination_3_1 (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hq_pos : 0 < P.q) (hM0_pos : 0 < P.M0)
    (j0 : ℕ) (μ : Fin P.M0 × (Fin P.lSig → Fin P.q) → ℝ) (hμ : IsProbDist μ)
    (qIdx : Fin (P.M0 * P.M0 + P.M0 ^ P.q)) (hq_lt : qIdx.1 < P.M0 * P.M0) :
    mainBayesLoss T P qIdx (margLeft μ) ≤ domRhsFn T P hq_pos j0 μ := by
  classical
  let p_main := margLeft μ
  have hp_main : IsProbDist p_main := margLeft_isProbDist hμ
  let m1 := qIdx.1 / P.M0
  let m2 := qIdx.1 % P.M0
  by_cases hpair : m1 ≠ m2 ∧ (∀ r : Fin 4, mainRaw P m1 r = mainRaw P m2 r)
  · let m1Fin : Fin P.M0 := ⟨m1, Nat.div_lt_of_lt_mul hq_lt⟩
    let m2Fin : Fin P.M0 := ⟨m2, Nat.mod_lt _ hM0_pos⟩
    have hm_ne : m1Fin ≠ m2Fin := fun h => hpair.1 (congrArg Fin.val h)
    have hpair_raw : ∀ r : Fin 4, mainRaw P m1Fin.1 r = mainRaw P m2Fin.1 r := hpair.2
    let H : ℝ := (pairHeightQ P m1 m2 : ℝ)
    let a0 : Fin P.q := ⟨0, hq_pos⟩
    let a1 : Fin P.q := ⟨1, lt_of_lt_of_le (by norm_num) P.q_ge_32⟩
    have hmbl0 : mainBayesLoss T P qIdx p_main ≤ 2 * H * p_main m1Fin := by
      refine le_trans (Finset.inf'_le _ (Finset.mem_univ a0)) ?_
      have hcostQ : ∀ m : Fin P.M0, mainQuestionCostQ T P m.1 qIdx.1 a0.1 =
          if m = m1Fin then 2 * pairHeightQ P m1 m2 else 0 := by
        intro m; unfold mainQuestionCostQ
        rw [ite_eq_left_of_eq_true _ _ (eq_true hq_lt)]
        have hpair' : qIdx.1 / P.M0 ≠ qIdx.1 % P.M0 ∧
            ∀ r : Fin 4, mainRaw P (qIdx.1 / P.M0) r = mainRaw P (qIdx.1 % P.M0) r := hpair
        rw [ite_eq_left_of_eq_true _ _ (eq_true hpair')]
        by_cases hm1 : m = m1Fin
        · subst hm1
          have hc : (a0.1 = 0 ∧ m1Fin.1 = qIdx.1 / P.M0) ∨
              (0 < a0.1 ∧ m1Fin.1 = qIdx.1 % P.M0) := Or.inl ⟨rfl, rfl⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hc),
            ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        · have hne : m.1 ≠ qIdx.1 / P.M0 := fun h => hm1 (Fin.ext h)
          have hfalse : ¬ ((a0.1 = 0 ∧ m.1 = qIdx.1 / P.M0) ∨
              (0 < a0.1 ∧ m.1 = qIdx.1 % P.M0)) := by
            intro h; rcases h with ⟨_, hm'⟩ | ⟨ha, _⟩
            · exact hne hm'
            · exact Nat.lt_irrefl 0 ha
          rw [ite_eq_right_of_eq_false _ _ (eq_false hfalse),
            ite_eq_right_of_eq_false _ _ (eq_false hm1)]
      have hcost : ∀ m : Fin P.M0,
          p_main m * (mainQuestionCostQ T P m.1 qIdx.1 a0.1 : ℝ) =
            if m = m1Fin then 2 * H * p_main m1Fin else 0 := by
        intro m; rw [hcostQ m]
        by_cases hm1 : m = m1Fin
        · subst hm1; simp only [↓reduceIte, Rat.cast_mul, Rat.cast_ofNat]; dsimp [H]; ring
        · simp only [hm1, ↓reduceIte, Rat.cast_zero, mul_zero]
      simp_rw [hcost]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact le_rfl
    have hmbl1 : mainBayesLoss T P qIdx p_main ≤ 2 * H * p_main m2Fin := by
      refine le_trans (Finset.inf'_le _ (Finset.mem_univ a1)) ?_
      have hcostQ : ∀ m : Fin P.M0, mainQuestionCostQ T P m.1 qIdx.1 a1.1 =
          if m = m2Fin then 2 * pairHeightQ P m1 m2 else 0 := by
        intro m; unfold mainQuestionCostQ
        rw [ite_eq_left_of_eq_true _ _ (eq_true hq_lt)]
        have hpair' : qIdx.1 / P.M0 ≠ qIdx.1 % P.M0 ∧
            ∀ r : Fin 4, mainRaw P (qIdx.1 / P.M0) r = mainRaw P (qIdx.1 % P.M0) r := hpair
        rw [ite_eq_left_of_eq_true _ _ (eq_true hpair')]
        by_cases hm2 : m = m2Fin
        · subst hm2
          have ha1 : 0 < a1.1 := by dsimp [a1]; omega
          have hc : (a1.1 = 0 ∧ m2Fin.1 = qIdx.1 / P.M0) ∨
              (0 < a1.1 ∧ m2Fin.1 = qIdx.1 % P.M0) := Or.inr ⟨ha1, rfl⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hc),
            ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        · have hne : m.1 ≠ qIdx.1 % P.M0 := fun h => hm2 (Fin.ext h)
          have ha10 : a1.1 ≠ 0 := by dsimp [a1]; omega
          have hfalse : ¬ ((a1.1 = 0 ∧ m.1 = qIdx.1 / P.M0) ∨
              (0 < a1.1 ∧ m.1 = qIdx.1 % P.M0)) := by
            intro h; rcases h with ⟨ha, _⟩ | ⟨_, hm'⟩
            · exact ha10 ha
            · exact hne hm'
          rw [ite_eq_right_of_eq_false _ _ (eq_false hfalse),
            ite_eq_right_of_eq_false _ _ (eq_false hm2)]
      have hcost : ∀ m : Fin P.M0,
          p_main m * (mainQuestionCostQ T P m.1 qIdx.1 a1.1 : ℝ) =
            if m = m2Fin then 2 * H * p_main m2Fin else 0 := by
        intro m; rw [hcostQ m]
        by_cases hm2 : m = m2Fin
        · subst hm2; simp only [↓reduceIte, Rat.cast_mul, Rat.cast_ofNat]; dsimp [H]; ring
        · simp only [hm2, ↓reduceIte, Rat.cast_zero, mul_zero]
      simp_rw [hcost]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact le_rfl
    let p1 : ℝ := p_main m1Fin
    let p2 : ℝ := p_main m2Fin
    let u : ℝ := 2 * min p1 p2
    have hmbl_u : mainBayesLoss T P qIdx p_main ≤ u * H := by
      dsimp [u]
      by_cases hle : p1 ≤ p2
      · rw [min_eq_left hle]; linarith
      · have hle2 : p2 ≤ p1 := le_of_not_ge hle
        rw [min_eq_right hle2]; linarith
    by_cases hu0 : u = 0
    · have hmbl_le0 : mainBayesLoss T P qIdx p_main ≤ 0 := by simpa [hu0] using hmbl_u
      exact le_trans hmbl_le0 (domRhsFn_pos_3_1 T P hm hn hr hq_pos j0 μ hμ)
    · have hp1_nn : 0 ≤ p1 := hp_main.1 m1Fin
      have hp2_nn : 0 ≤ p2 := hp_main.1 m2Fin
      have hu_pos : 0 < u := by
        dsimp [u] at hu0 ⊢
        have hmin_nn : 0 ≤ min p1 p2 := le_min hp1_nn hp2_nn
        have hmin_ne : min p1 p2 ≠ 0 := fun h => hu0 (by rw [h, mul_zero])
        exact mul_pos (by norm_num) (lt_of_le_of_ne hmin_nn hmin_ne.symm)
      have hp1_pos : 0 < p1 := by dsimp [u] at hu_pos; linarith [min_le_left p1 p2]
      have hp2_pos : 0 < p2 := by dsimp [u] at hu_pos; linarith [min_le_right p1 p2]
      let ν₁ : Fin P.M0 × (Fin P.lSig → Fin P.q) → ℝ := fun mc =>
        if mc.1 = m1Fin then (1 / (2 * p1)) * μ (m1Fin, mc.2)
        else if mc.1 = m2Fin then (1 / (2 * p2)) * μ (m2Fin, mc.2)
        else 0
      have hν₁_sum_m : ∀ m : Fin P.M0, (∑ c : Fin P.lSig → Fin P.q, ν₁ (m, c)) =
          if m = m1Fin then 1 / 2 else if m = m2Fin then 1 / 2 else 0 := by
        intro m
        by_cases hm1 : m = m1Fin
        · subst hm1
          simp only [ν₁, ↓reduceIte, ← Finset.mul_sum]
          have hp1_eq : (∑ c, μ (m1Fin, c)) = p1 := rfl
          rw [hp1_eq]; field_simp [hp1_pos.ne']
        · by_cases hm2 : m = m2Fin
          · subst hm2
            simp only [ν₁, hm1, ↓reduceIte, ← Finset.mul_sum]
            have hp2_eq : (∑ c, μ (m2Fin, c)) = p2 := rfl
            rw [hp2_eq]; field_simp [hp2_pos.ne']
          · simp [ν₁, hm1, hm2]
      have hν₁ : IsProbDist ν₁ := by
        refine ⟨fun mc => ?_, ?_⟩
        · dsimp [ν₁]
          split_ifs
          · exact mul_nonneg (by positivity) (hμ.1 _)
          · exact mul_nonneg (by positivity) (hμ.1 _)
          · exact le_rfl
        · rw [Fintype.sum_prod_type]
          simp_rw [hν₁_sum_m]
          have hsplit_ite : ∀ m : Fin P.M0,
              (if m = m1Fin then (1 / 2 : ℝ) else if m = m2Fin then 1 / 2 else 0) =
                (if m = m1Fin then (1 / 2 : ℝ) else 0) +
                  (if m = m2Fin then (1 / 2 : ℝ) else 0) := by
            intro m
            by_cases hm1 : m = m1Fin
            · subst hm1; simp [hm_ne]
            · simp [hm1]
          simp_rw [hsplit_ite]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          norm_num
      have hsub : ∀ mc, u * ν₁ mc ≤ μ mc := by
        intro mc; dsimp [ν₁]
        split_ifs with hm1 hm2
        · rw [← mul_assoc]
          have hle1 : u * (1 / (2 * p1)) ≤ 1 := by
            dsimp [u]
            have hdiv : min p1 p2 / p1 ≤ 1 := (div_le_one hp1_pos).mpr (min_le_left _ _)
            calc
              2 * min p1 p2 * (1 / (2 * p1)) = min p1 p2 / p1 := by field_simp [hp1_pos.ne']
              _ ≤ 1 := hdiv
          calc
            u * (1 / (2 * p1)) * μ (m1Fin, mc.2) ≤ 1 * μ (m1Fin, mc.2) :=
              mul_le_mul_of_nonneg_right hle1 (hμ.1 _)
            _ = μ mc := by rw [one_mul, ← hm1]
        · rw [← mul_assoc]
          have hle1 : u * (1 / (2 * p2)) ≤ 1 := by
            dsimp [u]
            have hdiv : min p1 p2 / p2 ≤ 1 := (div_le_one hp2_pos).mpr (min_le_right _ _)
            calc
              2 * min p1 p2 * (1 / (2 * p2)) = min p1 p2 / p2 := by field_simp [hp2_pos.ne']
              _ ≤ 1 := hdiv
          calc
            u * (1 / (2 * p2)) * μ (m2Fin, mc.2) ≤ 1 * μ (m2Fin, mc.2) :=
              mul_le_mul_of_nonneg_right hle1 (hμ.1 _)
            _ = μ mc := by rw [one_mul, ← hm2]
        · rw [mul_zero]; exact hμ.1 mc
      have hH_lip : 3 * (P.Sa : ℝ) + 32 * (P.eps : ℝ) * (P.K : ℝ) ≤ H := by
        have hB_le : (P.B : ℝ) ≤ H := by
          have hq_le : (P.B : ℚ) ≤ pairHeightQ P m1 m2 := by
            unfold pairHeightQ
            have hsum_nn : 0 ≤ ∑ ℓ : Fin P.lSig,
                (if mainSig P m1 ℓ = mainSig P m2 ℓ then (0 : ℚ) else (P.aSig ℓ.1 : ℚ)) :=
              Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
            linarith
          dsimp [H]; exact_mod_cast hq_le
        have hB_eq : (P.B : ℝ) = 100 * ((P.Sa : ℝ) + (P.K : ℝ) + 1) := by
          unfold CompilerParams.B; push_cast; rfl
        have hSa_nn : (0 : ℝ) ≤ P.Sa := Nat.cast_nonneg _
        have hK_nn : (0 : ℝ) ≤ P.K := Nat.cast_nonneg _
        have hepsK_lt : (P.eps : ℝ) * (P.K : ℝ) < 1 := by exact_mod_cast P.eps_mul_K_lt_one
        linarith
      have hcontact : H ≤ domRhsFn T P hq_pos j0 ν₁ :=
        pair_hcontact_3_1 T P hm hn hr hq_pos j0 m1Fin m2Fin hm_ne hpair_raw ν₁ hν₁ hν₁_sum_m
      exact peel_domination_3_1 T P hm hn hr hq_pos j0 qIdx μ ν₁ hμ hν₁ u H hsub hH_lip
        hcontact hmbl_u
  · have hzero : ∑ m : Fin P.M0, p_main m *
        (mainQuestionCostQ T P m.1 qIdx.1 (⟨0, hq_pos⟩ : Fin P.q).1 : ℝ) = 0 := by
      refine Finset.sum_eq_zero (fun m _ => ?_)
      have hcostQ : mainQuestionCostQ T P m.1 qIdx.1 (⟨0, hq_pos⟩ : Fin P.q).1 = 0 := by
        unfold mainQuestionCostQ
        rw [ite_eq_left_of_eq_true _ _ (eq_true hq_lt)]
        have hpair' : ¬ (qIdx.1 / P.M0 ≠ qIdx.1 % P.M0 ∧
            ∀ r : Fin 4, mainRaw P (qIdx.1 / P.M0) r = mainRaw P (qIdx.1 % P.M0) r) := hpair
        exact ite_eq_right_of_eq_false _ _ (eq_false hpair')
      rw [hcostQ, Rat.cast_zero, mul_zero]
    have hmbl0 : mainBayesLoss T P qIdx p_main ≤ 0 :=
      le_trans (mainBayesLoss_le_eval T P qIdx p_main ⟨0, hq_pos⟩) hzero.le
    exact le_trans hmbl0 (domRhsFn_pos_3_1 T P hm hn hr hq_pos j0 μ hμ)

private lemma probe_hzc_ne_ge_two_3_1 (P : CompilerParams) (hq_pos : 0 < P.q)
    (xs : Fin P.q → Fin P.M0)
    (ν₁ : Fin P.M0 × (Fin P.lSig → Fin P.q) → ℝ) (hν₁ : IsProbDist ν₁)
    (hnear : (List.finRange P.lSig).all
      (fun ℓ => isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ)) = true)
    (hqA₁_eq : ∀ ℓ : Fin P.lSig,
      (fun x => ∑ m : Fin P.M0, if mainSig P m.1 ℓ = x then margLeft ν₁ m else 0) =
        fun x => (empiricalCounts P.q (fun r => mainSig P (xs r).1 ℓ) x : ℝ) / (P.q : ℝ))
    (hVA_eq : ∀ ℓ : Fin P.lSig,
      V_R hq_pos (fun x => ∑ m : Fin P.M0, if mainSig P m.1 ℓ = x then margLeft ν₁ m else 0) =
        (V_empQ P.q (fun r => mainSig P (xs r).1 ℓ) : ℝ))
    (hhex : ∃ ℓ₀ : Fin P.lSig,
      F_R (fun x => ∑ mc, if mc.2 ℓ₀ = x then ν₁ mc else 0) ≠
        (F_empQ P.q (fun r => mainSig P (xs r).1 ℓ₀) : ℝ)) :
    2 ≤ ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
      ((∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₁ mc else 0) +
        V_R hq_pos (fun x => ∑ mc, if mc.2 ℓ = x then ν₁ mc else 0) -
        V_R hq_pos (fun x =>
          ∑ m : Fin P.M0, if mainSig P m.1 ℓ = x then margLeft ν₁ m else 0)) := by
  classical
  have hq32R : (32 : ℝ) ≤ P.q := by exact_mod_cast P.q_ge_32
  have hqR_pos : (0 : ℝ) < P.q := Nat.cast_pos.mpr hq_pos
  have h1q : 1 / (P.q : ℝ) ≤ 1 / 32 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq32R
  set pm₁ := margLeft ν₁
  set qA₁ : Fin P.lSig → Fin P.q → ℝ := fun ℓ x =>
    ∑ m : Fin P.M0, if mainSig P m.1 ℓ = x then pm₁ m else 0
  set qC₁ : Fin P.lSig → Fin P.q → ℝ := fun ℓ x =>
    ∑ mc, if mc.2 ℓ = x then ν₁ mc else 0
  set pr₁ : Fin P.lSig → ℝ := fun ℓ =>
    ∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₁ mc else 0
  set E₁ : Fin P.lSig → ℝ := fun ℓ => pr₁ ℓ + V_R hq_pos (qC₁ ℓ) - V_R hq_pos (qA₁ ℓ)
  have hE₁_nn : ∀ ℓ : Fin P.lSig, 0 ≤ E₁ ℓ := fun ℓ => e_term_nonneg_3_1 P hq_pos ν₁ hν₁ ℓ
  have hqc₁_prob : ∀ ℓ : Fin P.lSig, IsProbDist (qC₁ ℓ) := fun ℓ =>
    ⟨fun _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> [exact hν₁.1 _; exact le_rfl]),
      by dsimp [qC₁]; rw [Finset.sum_comm]; simp [hν₁.2]⟩
  obtain ⟨ℓ₀, hℓ₀⟩ := hhex
  have hnear_ℓ₀ : isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ₀) = true :=
    (List.all_eq_true.mp hnear) ℓ₀ (List.mem_finRange ℓ₀)
  unfold isNearPrototypeQ at hnear_ℓ₀
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hnear_ℓ₀
  have hEℓ₀_ge : 3 / 16 ≤ E₁ ℓ₀ := by
    dsimp [E₁]
    rcases hnear_ℓ₀ with hnp | hnu
    · have hdU_ge := dU_R_ge_of_nearPure (le_trans (by norm_num) P.q_ge_32)
        (fun r => mainSig P (xs r).1 ℓ₀) hnp
      have hF_0 : F_empQ P.q (fun r => mainSig P (xs r).1 ℓ₀) = 0 := by
        unfold F_empQ
        have hdU_Q : 1 / 2 ≤ dU_empQ P.q (fun r => mainSig P (xs r).1 ℓ₀) := by
          have hq16 : (1 / 2 : ℝ) ≤ 1 - 2 / (P.q : ℝ) := by
            have h2q : 2 / (P.q : ℝ) ≤ 2 / 32 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq32R
            linarith
          have h16_r : ((1 / 2 : ℚ) : ℝ) ≤ (dU_empQ P.q (fun r => mainSig P (xs r).1 ℓ₀) : ℝ) := by
            have h16_q : ((1 / 2 : ℚ) : ℝ) ≤ 1 - 2 / (P.q : ℝ) := by push_cast; exact hq16
            exact le_trans h16_q hdU_ge
          exact_mod_cast h16_r
        rw [max_eq_left (by linarith)]
        exact min_eq_right zero_le_one
      rw [hF_0, Rat.cast_zero] at hℓ₀
      have hF_pos : 0 < F_R (qC₁ ℓ₀) :=
        lt_of_le_of_ne (F_R_bounds _).1 (Ne.symm hℓ₀)
      have hdU_lt : dU_R (qC₁ ℓ₀) < 1 / 2 := by
        unfold F_R at hF_pos
        have hm := lt_of_lt_of_le hF_pos (min_le_right _ _)
        have h24 : 0 < 2 - 4 * dU_R (qC₁ ℓ₀) := by
          by_contra hle
          rw [max_eq_left (not_lt.mp hle)] at hm
          exact lt_irrefl _ hm
        linarith
      have hVC_eq := V_R_eq_dU_sub_of_dU_le_half hq_pos (hqc₁_prob ℓ₀) hdU_lt.le
      have hq32 : 32 ≤ P.q := P.q_ge_32
      have hex_x : ∃ x0 : Fin P.q, P.q - 1 ≤
          empiricalCounts P.q (fun r => mainSig P (xs r).1 ℓ₀) x0 := by
        by_contra hno
        have hsup_lt : Finset.univ.sup (empiricalCounts P.q
            (fun r => mainSig P (xs r).1 ℓ₀)) < P.q - 1 := by
          refine (Finset.sup_lt_iff (by simp only [Nat.bot_eq_zero]; omega)).mpr (fun x _ => ?_)
          by_contra hx; exact hno ⟨x, Nat.le_of_not_lt hx⟩
        omega
      obtain ⟨x0, hx0⟩ := hex_x
      have hpr_ge := prob_disagree_ge_diff_point hν₁ ℓ₀ x0
      have hqA_x0 : 1 - 1 / (P.q : ℝ) ≤
          ∑ m : Fin P.M0, if mainSig P m.1 ℓ₀ = x0 then pm₁ m else 0 := by
        change 1 - 1 / (P.q : ℝ) ≤ qA₁ ℓ₀ x0
        dsimp [qA₁]; rw [congrFun (hqA₁_eq ℓ₀) x0]
        have hx0R : (P.q : ℝ) - 1 ≤
            (empiricalCounts P.q (fun r => mainSig P (xs r).1 ℓ₀) x0 : ℝ) := by
          have hq1 : 1 ≤ P.q := by omega
          rw [← Nat.cast_one, ← Nat.cast_sub hq1]
          exact_mod_cast hx0
        have hdiv : ((P.q : ℝ) - 1) / (P.q : ℝ) ≤ _ :=
          div_le_div_of_nonneg_right hx0R hqR_pos.le
        have hq_id : ((P.q : ℝ) - 1) / (P.q : ℝ) = 1 - 1 / (P.q : ℝ) := by
          field_simp [hqR_pos.ne']
        linarith
      have hdU_C := sum_sub_le_dU_R (hqc₁_prob ℓ₀).2 ({x0} : Finset (Fin P.q))
      simp only [Finset.sum_singleton] at hdU_C
      have hVA_le : V_R hq_pos (qA₁ ℓ₀) ≤ 1 / (P.q : ℝ) := by
        rw [hVA_eq ℓ₀]
        have hq_le : V_empQ P.q (fun r => mainSig P (xs r).1 ℓ₀) ≤ 1 / (P.q : ℚ) := by
          unfold V_empQ
          refine le_trans (min_le_left _ _) ?_
          have hqR' : (0 : ℚ) < P.q := Nat.cast_pos.mpr hq_pos
          have hmax_le : ((P.q - 1 : ℕ) : ℚ) ≤
              ((Finset.univ.sup (empiricalCounts P.q
                (fun r => mainSig P (xs r).1 ℓ₀)) : ℕ) : ℚ) := by exact_mod_cast hnp
          have hq1 : 1 ≤ P.q := by omega
          rw [Nat.cast_sub hq1, Nat.cast_one] at hmax_le
          have hdiv := div_le_div_of_nonneg_right hmax_le hqR'.le
          have hq_id : 1 - ((P.q : ℚ) - 1) / P.q = 1 / P.q := by
            field_simp [hqR'.ne']; ring
          linarith
        have h1R := Rat.cast_le (K := ℝ).mpr hq_le
        push_cast at h1R; exact h1R
      have hpr_eq' : (∑ mc, if mainSig P mc.1.1 ℓ₀ ≠ mc.2 ℓ₀ then ν₁ mc else 0) = pr₁ ℓ₀ := rfl
      have hqC_eq' : (∑ mc, if mc.2 ℓ₀ = x0 then ν₁ mc else 0) = qC₁ ℓ₀ x0 := rfl
      linarith
    · have hF_1 : F_empQ P.q (fun r => mainSig P (xs r).1 ℓ₀) = 1 := by
        unfold F_empQ
        have hq32' : (32 : ℚ) ≤ P.q := by exact_mod_cast P.q_ge_32
        have h4q : 4 / (P.q : ℚ) ≤ 4 / 32 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq32'
        have h4_eq : (4 : ℚ) / (P.q : ℚ) = 4 * (1 / (P.q : ℚ)) := by ring
        have hnu' : dU_empQ P.q (fun r => mainSig P (xs r).1 ℓ₀) ≤ 1 / (P.q : ℚ) := hnu
        have h1le : 1 ≤ 2 - 4 * dU_empQ P.q (fun r => mainSig P (xs r).1 ℓ₀) := by linarith
        rw [max_eq_right (by linarith)]
        exact min_eq_left h1le
      rw [hF_1, Rat.cast_one] at hℓ₀
      have hF_lt : F_R (qC₁ ℓ₀) < 1 := lt_of_le_of_ne (F_R_bounds _).2 hℓ₀
      have hdU_gt : 1 / 4 < dU_R (qC₁ ℓ₀) := by
        unfold F_R at hF_lt
        have hlt2 : 2 - 4 * dU_R (qC₁ ℓ₀) < 1 := by
          by_contra hge
          have hle1 : 1 ≤ max 0 (2 - 4 * dU_R (qC₁ ℓ₀)) :=
            le_trans (not_lt.mp hge) (le_max_right _ _)
          rw [min_eq_left hle1] at hF_lt
          exact lt_irrefl _ hF_lt
        linarith
      have htv_ge : tvDist (qA₁ ℓ₀) (qC₁ ℓ₀) ≤ pr₁ ℓ₀ := by
        let γ : Fin P.q × Fin P.q → ℝ := fun ab =>
          ∑ mc, if mainSig P mc.1.1 ℓ₀ = ab.1 ∧ mc.2 ℓ₀ = ab.2 then ν₁ mc else 0
        have hγ : IsProbDist γ := ⟨fun ab => Finset.sum_nonneg (fun mc _ => by
            split_ifs <;> [exact hν₁.1 _; exact le_rfl]), by
          dsimp [γ]
          rw [Fintype.sum_prod_type]
          have hs : ∀ mc : Fin P.M0 × (Fin P.lSig → Fin P.q),
              ∑ x : Fin P.q, ∑ y : Fin P.q,
                (if mainSig P mc.1.1 ℓ₀ = x ∧ mc.2 ℓ₀ = y then ν₁ mc else 0) = ν₁ mc := by
            intro mc
            calc
              ∑ x : Fin P.q, ∑ y : Fin P.q,
                  (if mainSig P mc.1.1 ℓ₀ = x ∧ mc.2 ℓ₀ = y then ν₁ mc else 0)
                  = ∑ x : Fin P.q, (if mainSig P mc.1.1 ℓ₀ = x then
                      ∑ y : Fin P.q, (if mc.2 ℓ₀ = y then ν₁ mc else 0) else 0) := by
                    refine Finset.sum_congr rfl (fun x _ => ?_)
                    by_cases hx : mainSig P mc.1.1 ℓ₀ = x <;> simp [hx]
              _ = ∑ y : Fin P.q, (if mc.2 ℓ₀ = y then ν₁ mc else 0) := by
                    rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]
              _ = ν₁ mc := by
                    rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]
          calc
            ∑ x : Fin P.q, ∑ y : Fin P.q, ∑ mc,
                (if mainSig P mc.1.1 ℓ₀ = x ∧ mc.2 ℓ₀ = y then ν₁ mc else 0)
                = ∑ x : Fin P.q, ∑ mc, ∑ y : Fin P.q,
                    (if mainSig P mc.1.1 ℓ₀ = x ∧ mc.2 ℓ₀ = y then ν₁ mc else 0) :=
                  Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
            _ = ∑ mc, ∑ x : Fin P.q, ∑ y : Fin P.q,
                  (if mainSig P mc.1.1 ℓ₀ = x ∧ mc.2 ℓ₀ = y then ν₁ mc else 0) :=
                Finset.sum_comm
            _ = ∑ mc, ν₁ mc := Finset.sum_congr rfl (fun mc _ => hs mc)
            _ = 1 := hν₁.2⟩
        have hmL : margLeft γ = qA₁ ℓ₀ := by
          ext a; dsimp [margLeft, γ, qA₁, pm₁]
          simp_rw [Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          by_cases hm_a : mainSig P m.1 ℓ₀ = a
          · simp only [hm_a, true_and, ↓reduceIte]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun c _ => by
              rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte])
          · simp [hm_a]
        have hmR : margRight γ = qC₁ ℓ₀ := by
          ext b; dsimp [margRight, γ, qC₁]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun mc _ => ?_)
          by_cases hcb : mc.2 ℓ₀ = b
          · simp only [hcb, and_true, ↓reduceIte]
            rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]
          · simp [hcb]
        have hpr_eq : ∑ ab : Fin P.q × Fin P.q,
            (if ab.1 ≠ ab.2 then γ ab else 0) = pr₁ ℓ₀ := by
          dsimp [γ, pr₁]; rw [Fintype.sum_prod_type]
          calc
            ∑ a : Fin P.q, ∑ b : Fin P.q, (if a ≠ b then ∑ mc,
                (if mainSig P mc.1.1 ℓ₀ = a ∧ mc.2 ℓ₀ = b then ν₁ mc else 0) else 0)
                = ∑ mc, ∑ a : Fin P.q, ∑ b : Fin P.q, (if a ≠ b then
                    (if mainSig P mc.1.1 ℓ₀ = a ∧ mc.2 ℓ₀ = b then ν₁ mc else 0) else 0) := by
                  have hpull : ∀ a b : Fin P.q, (if a ≠ b then ∑ mc,
                      (if mainSig P mc.1.1 ℓ₀ = a ∧ mc.2 ℓ₀ = b then ν₁ mc else 0) else 0) =
                      ∑ mc, (if a ≠ b then
                        (if mainSig P mc.1.1 ℓ₀ = a ∧ mc.2 ℓ₀ = b then ν₁ mc else 0) else 0) :=
                    fun a b => by by_cases h : a ≠ b <;> simp [h]
                  simp_rw [hpull]
                  rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm), Finset.sum_comm]
            _ = _ := by
                refine Finset.sum_congr rfl (fun mc _ => ?_)
                have hinner : ∀ x : Fin P.q,
                    (∑ y : Fin P.q, if x ≠ y then
                      (if mainSig P mc.1.1 ℓ₀ = x ∧ mc.2 ℓ₀ = y then ν₁ mc else 0) else 0) =
                    if mainSig P mc.1.1 ℓ₀ = x then
                      (if x ≠ mc.2 ℓ₀ then ν₁ mc else 0) else 0 := by
                  intro x
                  by_cases hax : mainSig P mc.1.1 ℓ₀ = x
                  · subst hax
                    rw [Finset.sum_eq_single (mc.2 ℓ₀)]
                    · simp
                    · intro y _ hyb; simp [Ne.symm hyb]
                    · intro hb; exact absurd (Finset.mem_univ (mc.2 ℓ₀)) hb
                  · simp [hax]
                simp_rw [hinner]
                rw [Finset.sum_eq_single (mainSig P mc.1.1 ℓ₀)]
                · simp
                · intro x _ hxa; simp [Ne.symm hxa]
                · intro ha; exact absurd (Finset.mem_univ (mainSig P mc.1.1 ℓ₀)) ha
        have htv := tvDist_marginal_le_prob_ne hγ
        rwa [hmL, hmR, hpr_eq] at htv
      have hdU_lip := dU_R_lip (qA₁ ℓ₀) (qC₁ ℓ₀)
      have hdU_A : dU_R (qA₁ ℓ₀) ≤ 1 / (P.q : ℝ) := by
        dsimp [qA₁]; rw [hqA₁_eq ℓ₀, ← dU_empQ_cast hq_pos]
        have h1R := Rat.cast_le (K := ℝ).mpr hnu
        push_cast at h1R; exact h1R
      have hVC_bd := (V_R_bounds hq_pos (hqc₁_prob ℓ₀)).1
      have hVA_le : V_R hq_pos (qA₁ ℓ₀) ≤ 0 := by
        rw [hVA_eq ℓ₀]
        exact_mod_cast show V_empQ P.q (fun r => mainSig P (xs r).1 ℓ₀) ≤ 0 from by
          unfold V_empQ; exact le_trans (min_le_right _ _) (sub_nonpos.mpr hnu)
      linarith [abs_le.mp hdU_lip]
  have hterm_ge : 2 ≤ (P.aSig ℓ₀.1 : ℝ) * E₁ ℓ₀ := by
    have ha0 : (64 * 32 : ℝ) ≤ P.aSig ℓ₀.1 := by
      unfold CompilerParams.aSig CompilerParams.wSig
      have hw : 1 ≤ 2 ^ ℓ₀.1 := Nat.one_le_pow _ _ (by norm_num)
      exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left 64 P.q_ge_32) hw
    calc
      (2 : ℝ) ≤ 64 * 32 * (3 / 16) := by norm_num
      _ ≤ (P.aSig ℓ₀.1 : ℝ) * E₁ ℓ₀ :=
        mul_le_mul ha0 hEℓ₀_ge (by norm_num) (Nat.cast_nonneg _)
  change 2 ≤ ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * E₁ ℓ
  exact le_trans hterm_ge (Finset.single_le_sum
    (f := fun ℓ : Fin P.lSig => (P.aSig ℓ.1 : ℝ) * E₁ ℓ)
    (fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (hE₁_nn ℓ)) (Finset.mem_univ ℓ₀))

private lemma probe_hcontact_3_1 (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hq_pos : 0 < P.q)
    (j0 γ0 : ℕ) (hj0 : j0 < 9 ^ P.mWords)
    (μ : Fin P.M0 × (Fin P.lSig → Fin P.q) → ℝ)
    (hmarker : ∀ m c, μ (m, c) ≠ 0 →
      (c ⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩).1 =
        affineMarker P.q j0 γ0 (mainRaw P m.1 3).1)
    (xs : Fin P.q → Fin P.M0) (xs_inj : Function.Injective xs)
    (hraw_all : ∀ s : Fin 4,
      isPureTuple P.q hq_pos (fun r => mainRaw P (xs r).1 s) = true ∨
      isLatinTuple P.q (fun r => mainRaw P (xs r).1 s) = true)
    (ν₁ : Fin P.M0 × (Fin P.lSig → Fin P.q) → ℝ) (hν₁ : IsProbDist ν₁)
    (hν₁_supp : ∀ mc, ν₁ mc ≠ 0 → (∃ r : Fin P.q, xs r = mc.1) ∧ μ mc ≠ 0)
    (hν₁_sum_m : ∀ m : Fin P.M0, (∑ c : Fin P.lSig → Fin P.q, ν₁ (m, c)) =
      if ∃ r : Fin P.q, xs r = m then 1 / (P.q : ℝ) else 0) :
    (probeHeightQ T P xs : ℝ) ≤ domRhsFn T P hq_pos j0 ν₁ := by
  classical
  have heps_lt_one : (P.eps : ℝ) * (P.K : ℝ) < 1 := by exact_mod_cast P.eps_mul_K_lt_one
  have heps_nn : (0 : ℝ) ≤ P.eps := Rat.cast_nonneg.mpr P.eps_pos.le
  have hq32R : (32 : ℝ) ≤ P.q := by exact_mod_cast P.q_ge_32
  have hqR_pos : (0 : ℝ) < P.q := Nat.cast_pos.mpr hq_pos
  have hq_even : 2 ∣ P.q := by
    unfold CompilerParams.q
    have hk := P.five_le_kPow
    have hk1 : P.kPow = (P.kPow - 1) + 1 := by omega
    rw [hk1, pow_succ]
    exact ⟨2 ^ (P.kPow - 1), by ring⟩
  have hq_half : 9 ^ P.mWords ≤ P.q / 2 := by
    have h29 := P.q_ge_two_nine
    omega
  have himg_eq : Finset.univ.filter (fun m : Fin P.M0 => ∃ r : Fin P.q, xs r = m) =
      Finset.univ.image xs := by
    ext m; simp [eq_comm]
  dsimp [domRhsFn]
  set pm₁ := margLeft ν₁
  set qraw₁ : Fin 4 → Fin P.q → ℝ := fun s x =>
    ∑ m : Fin P.M0, if mainRaw P m.1 s = x then pm₁ m else 0
  set qC₁ : Fin P.lSig → Fin P.q → ℝ := fun ℓ x =>
    ∑ mc, if mc.2 ℓ = x then ν₁ mc else 0
  set pr₁ : Fin P.lSig → ℝ := fun ℓ =>
    ∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₁ mc else 0
  set zr₁ : Fin 3 → ℝ := fun i => F_R (qraw₁ ⟨i.1, by omega⟩)
  set zc₁ : Fin (3 * (P.nOps - 1) + 1) → ℝ := fun ℓ =>
    F_R (qC₁ ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)
  have hpm₁_val : ∀ m : Fin P.M0, pm₁ m =
      if ∃ r : Fin P.q, xs r = m then 1 / (P.q : ℝ) else 0 :=
    fun m => hν₁_sum_m m
  have hpush_emp : ∀ (g : Fin P.M0 → Fin P.q) (x : Fin P.q),
      (∑ m : Fin P.M0, if g m = x then pm₁ m else 0) =
      (empiricalCounts P.q (fun r => g (xs r)) x : ℝ) / (P.q : ℝ) := by
    intro g x
    simp_rw [hpm₁_val]
    have h1 : ∀ m : Fin P.M0,
        (if g m = x then (if ∃ r : Fin P.q, xs r = m then (1 / (P.q : ℝ)) else 0) else 0) =
        if ∃ r : Fin P.q, xs r = m then (if g m = x then 1 / (P.q : ℝ) else 0) else 0 := by
      intro m; by_cases h1 : g m = x <;> simp [h1]
    simp_rw [h1]
    rw [← Finset.sum_filter, himg_eq, Finset.sum_image (fun r1 _ r2 _ h => xs_inj h)]
    unfold empiricalCounts
    rw [Finset.card_filter, Nat.cast_sum, finset_sum_div]
    refine Finset.sum_congr rfl (fun r _ => by split_ifs <;> simp)
  have hqraw₁_eq : ∀ s : Fin 4, qraw₁ s =
      fun x => (empiricalCounts P.q (fun r => mainRaw P (xs r).1 s) x : ℝ) / (P.q : ℝ) :=
    fun s => funext (hpush_emp (fun m => mainRaw P m.1 s) ·)
  let qA₁ : Fin P.lSig → Fin P.q → ℝ := fun ℓ x =>
    ∑ m : Fin P.M0, if mainSig P m.1 ℓ = x then pm₁ m else 0
  have hqA₁_eq : ∀ ℓ : Fin P.lSig, qA₁ ℓ =
      fun x => (empiricalCounts P.q (fun r => mainSig P (xs r).1 ℓ) x : ℝ) / (P.q : ℝ) :=
    fun ℓ => funext (hpush_emp (fun m => mainSig P m.1 ℓ) ·)
  have hVA_eq : ∀ ℓ : Fin P.lSig,
      V_R hq_pos (qA₁ ℓ) = (V_empQ P.q (fun r => mainSig P (xs r).1 ℓ) : ℝ) := fun ℓ => by
    rw [hqA₁_eq ℓ, V_empQ_cast hq_pos]
  have hVraw_eq : ∀ s : Fin 4,
      V_R hq_pos (qraw₁ s) = (V_empQ P.q (fun r => mainRaw P (xs r).1 s) : ℝ) := fun s => by
    rw [hqraw₁_eq s, V_empQ_cast hq_pos]
  have hFraw_eq : ∀ s : Fin 4,
      F_R (qraw₁ s) = (F_empQ P.q (fun r => mainRaw P (xs r).1 s) : ℝ) := fun s => by
    rw [hqraw₁_eq s, F_empQ_cast hq_pos]
  let E₁ : Fin P.lSig → ℝ := fun ℓ => pr₁ ℓ + V_R hq_pos (qC₁ ℓ) - V_R hq_pos (qA₁ ℓ)
  have hE₁_nn : ∀ ℓ : Fin P.lSig, 0 ≤ E₁ ℓ := fun ℓ => e_term_nonneg_3_1 P hq_pos ν₁ hν₁ ℓ
  have hdiff_id : ((P.B : ℝ) + ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
      (pr₁ ℓ + V_R hq_pos (qC₁ ℓ) - V_R hq_pos (qraw₁ (sigRawSlot P ℓ))) +
      (P.eps : ℝ) * psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T)
        T.accept j0 zr₁ zc₁) - (probeHeightQ T P xs : ℝ) =
      (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * E₁ ℓ) +
        (P.eps : ℝ) * (psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T)
          T.accept j0 zr₁ zc₁ - (probePsiQ T P xs : ℝ)) := by
    have hH_def : (probeHeightQ T P xs : ℝ) = (P.B : ℝ) + (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
        (V_R hq_pos (qA₁ ℓ) - V_R hq_pos (qraw₁ (sigRawSlot P ℓ)))) +
        (P.eps : ℝ) * (probePsiQ T P xs : ℝ) := by
      unfold probeHeightQ; push_cast
      simp_rw [hVA_eq, hVraw_eq]
    rw [hH_def]
    have hsum_diff : (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
        (pr₁ ℓ + V_R hq_pos (qC₁ ℓ) - V_R hq_pos (qraw₁ (sigRawSlot P ℓ)))) -
        (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
          (V_R hq_pos (qA₁ ℓ) - V_R hq_pos (qraw₁ (sigRawSlot P ℓ)))) =
        ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * E₁ ℓ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun ℓ _ => ?_)
      dsimp [E₁]; ring
    linarith
  have hgoal_nonneg : 0 ≤ (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * E₁ ℓ) +
      (P.eps : ℝ) * (psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T)
        T.accept j0 zr₁ zc₁ - (probePsiQ T P xs : ℝ)) := by
    have hpsi_bd := abs_psiPolyR_le_K T P hm hn hr j0
      (fun i => F_R_bounds (qraw₁ ⟨i.1, by omega⟩))
      (fun ℓ => F_R_bounds (qC₁ ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩))
    have hprobe_bd : |(probePsiQ T P xs : ℝ)| ≤ (P.K : ℝ) := by
      exact_mod_cast abs_probePsiQ_le_K T P hm hn hr xs
    have heps_diff_bd : |(P.eps : ℝ) * (psiPolyR P.mWords P.nOps (opRelList T)
        (wordNameIdx T) T.accept j0 zr₁ zc₁ - (probePsiQ T P xs : ℝ))| < 2 := by
      rw [abs_mul, abs_of_nonneg heps_nn]
      have htri := abs_sub (psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T)
        T.accept j0 zr₁ zc₁) (probePsiQ T P xs : ℝ)
      calc
        (P.eps : ℝ) * |_| ≤ (P.eps : ℝ) * ((P.K : ℝ) + (P.K : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) heps_nn
        _ = 2 * ((P.eps : ℝ) * (P.K : ℝ)) := by ring
        _ < 2 := by linarith
    set nearAll : Bool :=
      (List.finRange P.lSig).all (fun ℓ =>
        isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ))
    by_cases hnear : nearAll = true
    · by_cases hzc : ∀ ℓ : Fin P.lSig, zc₁ ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩ =
          (F_empQ P.q (fun r => mainSig P (xs r).1 ℓ) : ℝ)
      · have hpsi_cmp : (probePsiQ T P xs : ℝ) ≤ psiPolyR P.mWords P.nOps (opRelList T)
            (wordNameIdx T) T.accept j0 zr₁ zc₁ ∨
            2 ≤ ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * E₁ ℓ := by
          have hzr_eq : ∀ i : Fin 3, zr₁ i =
              (F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨i.1, by omega⟩) : ℝ) :=
            fun i => hFraw_eq ⟨i.1, by omega⟩
          have hzc_eq : zc₁ = fun ℓ =>
              (F_empQ P.q (fun r =>
                mainSig P (xs r).1 ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩) : ℝ) :=
            funext (fun ℓ => hzc ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)
          let mIdx : Fin P.lSig := ⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩
          let tOfR : Fin P.q → Fin P.q := fun r => mainRaw P (xs r).1 3
          by_cases hpure : isPureTuple P.q hq_pos tOfR = true
          · left
            have hpure_b :
                isPureTuple P.q hq_pos (fun r => mainRaw P (xs r).1 3) = true := hpure
            have hc_const : ∃ y0 : Fin P.q, ∀ mc, ν₁ mc ≠ 0 → mc.2 mIdx = y0 := by
              dsimp [isPureTuple, tOfR] at hpure
              rw [decide_eq_true_eq] at hpure
              refine ⟨⟨affineMarker P.q j0 γ0 (mainRaw P (xs ⟨0, hq_pos⟩).1 3).1,
                Nat.mod_lt _ hq_pos⟩, fun mc hmc => ?_⟩
              obtain ⟨⟨r, hr_eq⟩, hμ_ne⟩ := hν₁_supp mc hmc
              ext
              rw [hmarker mc.1 mc.2 hμ_ne, ← hr_eq, hpure r]
            obtain ⟨y0, hy0⟩ := hc_const
            have hqc_dirac : qC₁ mIdx = fun x => if x = y0 then 1 else 0 := by
              ext x; dsimp [qC₁]
              by_cases hx : x = y0
              · subst hx
                have hsum1 : (∑ mc, if mc.2 mIdx = x then ν₁ mc else 0) = ∑ mc, ν₁ mc := by
                  refine Finset.sum_congr rfl (fun mc _ => ?_)
                  by_cases h0 : ν₁ mc = 0
                  · simp [h0]
                  · simp [hy0 mc h0]
                rw [hsum1, hν₁.2]; simp
              · have hsum0 : (∑ mc, if mc.2 mIdx = x then ν₁ mc else 0) = 0 := by
                  refine Finset.sum_eq_zero (fun mc _ => ?_)
                  by_cases h0 : ν₁ mc = 0
                  · simp [h0]
                  · simp [hy0 mc h0, Ne.symm hx]
                rw [hsum0]; simp [hx]
            have hzC_m0 : zc₁ ⟨mIdx.1, by unfold CompilerParams.lSig; exact mIdx.2⟩ = 0 := by
              dsimp [zc₁]
              rw [hqc_dirac]
              exact F_R_dirac (le_trans (by norm_num) P.q_ge_32) y0
            have hF_m0 : F_empQ P.q (fun r => mainSig P (xs r).1
                ⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩) = 0 := by
              have hR := hzc mIdx
              rw [hzC_m0] at hR
              exact_mod_cast hR.symm
            have hprobe_eqQ : probePsiQ T P xs =
                (Finset.univ : Finset (Fin (9 ^ P.mWords))).inf'
                  (Finset.univ_nonempty_iff.mpr ⟨⟨0, pow_pos (by norm_num) _⟩⟩)
                  (fun j => psiPolyQ P.mWords P.nOps (opRelList T) (wordNameIdx T)
                    T.accept j.1
                    (fun i => F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨i.1, by omega⟩))
                    (fun ℓ => F_empQ P.q (fun r => mainSig P (xs r).1
                      ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩))) := by
              unfold probePsiQ; dsimp only
              have hnear_b : (List.finRange P.lSig).all
                  (fun ℓ => isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ)) = true :=
                hnear
              simp only [hnear_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                hpure_b, hF_m0, zero_ne_one]
            have hle_j0 := Finset.inf'_le (fun j : Fin (9 ^ P.mWords) =>
                psiPolyQ P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j.1
                  (fun i => F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨i.1, by omega⟩))
                  (fun ℓ => F_empQ P.q (fun r => mainSig P (xs r).1
                    ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)))
              (Finset.mem_univ (⟨j0, hj0⟩ : Fin (9 ^ P.mWords)))
            rw [← hprobe_eqQ] at hle_j0
            have hle_j0R : (probePsiQ T P xs : ℝ) ≤ (psiPolyQ P.mWords P.nOps (opRelList T)
                (wordNameIdx T) T.accept j0
                  (fun i => F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨i.1, by omega⟩))
                  (fun ℓ => F_empQ P.q (fun r => mainSig P (xs r).1
                    ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)) : ℝ) :=
              Rat.cast_le (K := ℝ).mpr hle_j0
            rw [psiPolyQ_cast] at hle_j0R
            have hzr_fn : (fun i : Fin 3 =>
                (F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨i.1, by omega⟩) : ℝ)) = zr₁ :=
              funext (fun i => (hzr_eq i).symm)
            have hzc_fn : (fun ℓ =>
                (F_empQ P.q (fun r => mainSig P (xs r).1
                  ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩) : ℝ)) = zc₁ := hzc_eq.symm
            rw [hzr_fn, hzc_fn] at hle_j0R
            exact hle_j0R
          · have hpure_f : isPureTuple P.q hq_pos (fun r => mainRaw P (xs r).1 3) = false :=
              Bool.eq_false_iff.mpr hpure
            have hlatin3 : isLatinTuple P.q tOfR = true := by
              rcases hraw_all 3 with h3p | h3l
              · exfalso; exact hpure h3p
              · exact h3l
            unfold isLatinTuple at hlatin3
            rw [decide_eq_true_eq] at hlatin3
            have ht_bij : Function.Bijective tOfR :=
              Finite.surjective_iff_bijective.mp hlatin3
            let affMap : Fin P.q → Fin P.q := fun t =>
              ⟨affineMarker P.q j0 γ0 t.1, Nat.mod_lt _ hq_pos⟩
            have haff_bij : Function.Bijective affMap := by
              have hk : P.q = 2 ^ P.kPow := rfl
              have hbij0 := affineMarker_bijective_pow2 P.kPow j0 γ0
              refine Finite.injective_iff_bijective.mp (fun t1 t2 heq => ?_)
              have h1 : (⟨affineMarker (2 ^ P.kPow) j0 γ0 t1.1,
                  Nat.mod_lt _ (pow_pos (by norm_num) P.kPow)⟩ : Fin (2 ^ P.kPow)) =
                  ⟨affineMarker (2 ^ P.kPow) j0 γ0 t2.1,
                  Nat.mod_lt _ (pow_pos (by norm_num) P.kPow)⟩ := by
                ext
                have hv := congrArg Fin.val heq
                simpa [affMap, ← hk] using hv
              have ht := hbij0.injective h1
              exact Fin.ext (congrArg Fin.val ht)
            have hcomp_bij : Function.Bijective (fun r : Fin P.q => affMap (tOfR r)) :=
              haff_bij.comp ht_bij
            have hm_support : ∀ mc, ν₁ mc ≠ 0 →
                ∃ r : Fin P.q, xs r = mc.1 ∧ mc.2 mIdx = affMap (tOfR r) := by
              intro mc hmc
              obtain ⟨⟨r, hr_eq⟩, hμ_ne⟩ := hν₁_supp mc hmc
              refine ⟨r, hr_eq, Fin.ext ?_⟩
              rw [hmarker mc.1 mc.2 hμ_ne, ← hr_eq]
            have hqc_unif : qC₁ mIdx = fun _ => 1 / (P.q : ℝ) := by
              ext x; dsimp [qC₁]
              obtain ⟨rx, hrx⟩ := hcomp_bij.surjective x
              have hsplit_r : (∑ mc, if mc.2 mIdx = x then ν₁ mc else 0) =
                  ∑ r : Fin P.q, ∑ c : Fin P.lSig → Fin P.q,
                    if c mIdx = x then ν₁ (xs r, c) else 0 := by
                rw [Fintype.sum_prod_type]
                have h1 : ∀ m : Fin P.M0,
                    (∑ c, if c mIdx = x then ν₁ (m, c) else 0) =
                    if ∃ r : Fin P.q, xs r = m then
                      ∑ c, if c mIdx = x then ν₁ (m, c) else 0 else 0 := by
                  intro m
                  by_cases h : ∃ r, xs r = m
                  · simp only [h, ↓reduceIte]
                  · have hsum0 := hν₁_sum_m m
                    rw [ite_eq_right_of_eq_false _ _ (eq_false h)] at hsum0
                    have hsub0 : ∑ c, (if c mIdx = x then ν₁ (m, c) else 0) = 0 :=
                      le_antisymm
                        (le_trans (Finset.sum_le_sum (fun c _ => by
                          split_ifs <;> [exact le_rfl; exact hν₁.1 (m, c)])) hsum0.le)
                        (Finset.sum_nonneg (fun c _ => by
                          split_ifs <;> [exact hν₁.1 (m, c); exact le_rfl]))
                    simp only [h, ↓reduceIte, hsub0]
                rw [Finset.sum_congr rfl (fun m _ => h1 m)]
                rw [← Finset.sum_filter, himg_eq,
                  Finset.sum_image (fun r1 _ r2 _ h => xs_inj h)]
              rw [hsplit_r]
              have hterm : ∀ r : Fin P.q,
                  (∑ c : Fin P.lSig → Fin P.q, if c mIdx = x then ν₁ (xs r, c) else 0) =
                  if r = rx then 1 / (P.q : ℝ) else 0 := by
                intro r
                by_cases hr_eq : r = rx
                · subst hr_eq
                  have hall : (∑ c, if c mIdx = x then ν₁ (xs r, c) else 0) =
                      ∑ c, ν₁ (xs r, c) := by
                    refine Finset.sum_congr rfl (fun c _ => ?_)
                    by_cases h0 : ν₁ (xs r, c) = 0
                    · simp [h0]
                    · obtain ⟨r', hr', hcm⟩ := hm_support (xs r, c) h0
                      have hr_id : r' = r := xs_inj hr'
                      subst hr_id
                      have hc_eq : c mIdx = x := by dsimp only at hcm hrx; exact hcm.trans hrx
                      rw [ite_eq_left_of_eq_true _ _ (eq_true hc_eq)]
                  have hex_r : ∃ r' : Fin P.q, xs r' = xs r := ⟨r, rfl⟩
                  rw [hall, hν₁_sum_m (xs r), ite_eq_left_of_eq_true _ _ (eq_true hex_r)]
                  simp only [↓reduceIte]
                · have h0 : (∑ c, if c mIdx = x then ν₁ (xs r, c) else 0) = 0 := by
                    refine Finset.sum_eq_zero (fun c _ => ?_)
                    by_cases h0' : ν₁ (xs r, c) = 0
                    · simp [h0']
                    · obtain ⟨r', hr', hcm⟩ := hm_support (xs r, c) h0'
                      have hr_id : r' = r := xs_inj hr'
                      subst hr_id
                      have hne : affMap (tOfR r') ≠ x := fun heq =>
                        hr_eq (hcomp_bij.injective (heq.trans hrx.symm))
                      have hc_ne : c mIdx ≠ x := by dsimp only at hcm; rw [hcm]; exact hne
                      rw [ite_eq_right_of_eq_false _ _ (eq_false hc_ne)]
                  simp [hr_eq, h0]
              simp_rw [hterm]
              simp
            have hVC_unif : V_R hq_pos (qC₁ mIdx) = -(1 / (P.q : ℝ)) := by
              rw [hqc_unif]; exact V_R_uniform hq_pos
            let goodR : Finset (Fin P.q) := Finset.univ.filter (fun r : Fin P.q =>
              mainSig P (xs r).1 mIdx = affMap (tOfR r))
            by_cases hgood : P.q - 1 ≤ goodR.card
            · left
              have hobs_match : ∀ r ∈ goodR,
                  affineMarker P.q j0 γ0 (tOfR r).1 =
                    probeObservedMarker P xs (tOfR r).1 := by
                intro r hr_mem
                have hr_eq : mainSig P (xs r).1 mIdx = affMap (tOfR r) :=
                  (Finset.mem_filter.mp hr_mem).2
                unfold probeObservedMarker
                have hfind : (List.finRange P.q).find?
                    (fun r' => decide ((mainRaw P (xs r').1 3).1 = (tOfR r).1)) = some r := by
                  cases hf : (List.finRange P.q).find?
                      (fun r' => decide ((mainRaw P (xs r').1 3).1 = (tOfR r).1)) with
                  | none =>
                    have hf_none := list_find?_eq_none _ _ hf r (List.mem_finRange r)
                    simp [tOfR] at hf_none
                  | some r' =>
                    obtain ⟨_, hr'_t⟩ := list_find?_eq_some _ _ r' hf
                    rw [decide_eq_true_eq] at hr'_t
                    have hr'_eq : r' = r := ht_bij.injective (Fin.ext hr'_t)
                    rw [hr'_eq]
                rw [hfind]
                exact (congrArg Fin.val hr_eq).symm
              have hlen_ge : P.q - 1 ≤ ((List.range P.q).filter (fun t =>
                  affineMarker P.q j0 γ0 t = probeObservedMarker P xs t)).length := by
                rw [list_range_filter_len_eq_fin_card]
                have hcard_eq : (Finset.univ.filter (fun t : Fin P.q =>
                    decide (affineMarker P.q j0 γ0 t.1 =
                      probeObservedMarker P xs t.1) = true)).card =
                    (Finset.univ.filter (fun t : Fin P.q =>
                      affineMarker P.q j0 γ0 t.1 = probeObservedMarker P xs t.1)).card := by
                  simp only [Finset.card_filter]
                  refine Finset.sum_congr rfl (fun t _ => ?_)
                  by_cases h : affineMarker P.q j0 γ0 t.1 = probeObservedMarker P xs t.1 <;>
                    simp [h]
                rw [hcard_eq]
                refine le_trans hgood (Finset.card_le_card_of_injOn tOfR
                  (fun r hr_mem => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hobs_match r hr_mem⟩)
                  (fun r1 _ r2 _ h => ht_bij.injective h))
              have hfind_j0 := findAffineDatum_eq_of_match P.q P.mWords j0 γ0 hq_pos
                hq_even hj0 P.q_ge_32 hq_half (probeObservedMarker P xs) hlen_ge
              have hprobe_eq : (probePsiQ T P xs : ℝ) =
                  (psiPolyQ P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j0
                    (fun i => F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨i.1, by omega⟩))
                    (fun ℓ => F_empQ P.q (fun r => mainSig P (xs r).1
                      ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)) : ℝ) := by
                unfold probePsiQ; dsimp only
                have hnear_b : (List.finRange P.lSig).all
                    (fun ℓ => isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ)) = true :=
                  hnear
                simp only [hnear_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  hpure_f, hfind_j0]
              rw [hprobe_eq, psiPolyQ_cast]
              have hzr_fn : (fun i : Fin 3 =>
                  (F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨i.1, by omega⟩) : ℝ)) = zr₁ :=
                funext (fun i => (hzr_eq i).symm)
              rw [hzr_fn, ← hzc_eq]
            · right
              have hbad_ge : 2 ≤ (Finset.univ.filter (fun r : Fin P.q =>
                  mainSig P (xs r).1 mIdx ≠ affMap (tOfR r))).card := by
                have hcomp : goodR.card + (Finset.univ.filter (fun r : Fin P.q =>
                    mainSig P (xs r).1 mIdx ≠ affMap (tOfR r))).card = P.q := by
                  simp only [Finset.card_filter, goodR]
                  rw [← Finset.sum_add_distrib]
                  calc
                    ∑ x : Fin P.q,
                        ((if mainSig P (xs x).1 mIdx = affMap (tOfR x) then 1 else 0) +
                        if mainSig P (xs x).1 mIdx ≠ affMap (tOfR x) then 1 else 0) =
                        ∑ _x : Fin P.q, 1 := by
                      refine Finset.sum_congr rfl (fun x _ => ?_)
                      by_cases h : mainSig P (xs x).1 mIdx = affMap (tOfR x) <;> simp [h]
                    _ = P.q := by simp
                omega
              have hpr_ge : ((Finset.univ.filter (fun r : Fin P.q =>
                  mainSig P (xs r).1 mIdx ≠ affMap (tOfR r))).card : ℝ) / (P.q : ℝ) ≤
                  pr₁ mIdx := by
                dsimp [pr₁]; rw [Fintype.sum_prod_type]
                have h1 : ∀ m : Fin P.M0,
                    (∑ c, if mainSig P m.1 mIdx ≠ c mIdx then ν₁ (m, c) else 0) =
                    if ∃ r : Fin P.q, xs r = m then
                      ∑ c, if mainSig P m.1 mIdx ≠ c mIdx then ν₁ (m, c) else 0 else 0 := by
                  intro m
                  by_cases h : ∃ r, xs r = m
                  · simp only [h, ↓reduceIte]
                  · have hsum0 := hν₁_sum_m m
                    rw [ite_eq_right_of_eq_false _ _ (eq_false h)] at hsum0
                    have hsub0 : ∑ c, (if mainSig P m.1 mIdx ≠ c mIdx then ν₁ (m, c) else 0) =
                        0 :=
                      le_antisymm
                        (le_trans (Finset.sum_le_sum (fun c _ => by
                          split_ifs <;> [exact le_rfl; exact hν₁.1 (m, c)])) hsum0.le)
                        (Finset.sum_nonneg (fun c _ => by
                          split_ifs <;> [exact hν₁.1 (m, c); exact le_rfl]))
                    simp only [h, ↓reduceIte, hsub0]
                rw [Finset.sum_congr rfl (fun m _ => h1 m)]
                rw [← Finset.sum_filter, himg_eq,
                  Finset.sum_image (fun r1 _ r2 _ h => xs_inj h)]
                have hterm : ∀ r : Fin P.q,
                    (if mainSig P (xs r).1 mIdx ≠ affMap (tOfR r) then
                      1 / (P.q : ℝ) else 0) ≤
                    ∑ c, if mainSig P (xs r).1 mIdx ≠ c mIdx then ν₁ (xs r, c) else 0 := by
                  intro r
                  by_cases hr_ne : mainSig P (xs r).1 mIdx ≠ affMap (tOfR r)
                  · rw [ite_eq_left_of_eq_true _ _ (eq_true hr_ne)]
                    have hall : (∑ c, if mainSig P (xs r).1 mIdx ≠ c mIdx then
                        ν₁ (xs r, c) else 0) = ∑ c, ν₁ (xs r, c) := by
                      refine Finset.sum_congr rfl (fun c _ => ?_)
                      by_cases h0 : ν₁ (xs r, c) = 0
                      · simp [h0]
                      · obtain ⟨r', hr', hcm⟩ := hm_support (xs r, c) h0
                        have hr_id : r' = r := xs_inj hr'
                        subst hr_id
                        have hne_c : mainSig P (xs r).1 mIdx ≠ c mIdx := by
                          dsimp only at hcm; rw [hcm]; exact hr_ne
                        rw [ite_eq_left_of_eq_true _ _ (eq_true hne_c)]
                    have hex_r : ∃ r' : Fin P.q, xs r' = xs r := ⟨r, rfl⟩
                    rw [hall, hν₁_sum_m (xs r), ite_eq_left_of_eq_true _ _ (eq_true hex_r)]
                  · rw [ite_eq_right_of_eq_false _ _ (eq_false hr_ne)]
                    exact Finset.sum_nonneg (fun c _ => by
                      split_ifs <;> [exact hν₁.1 _; exact le_rfl])
                calc
                  ((Finset.univ.filter (fun r : Fin P.q =>
                      mainSig P (xs r).1 mIdx ≠ affMap (tOfR r))).card : ℝ) / (P.q : ℝ) =
                      ∑ r : Fin P.q, if mainSig P (xs r).1 mIdx ≠ affMap (tOfR r) then
                        1 / (P.q : ℝ) else 0 := by
                    rw [Finset.card_filter, Nat.cast_sum, finset_sum_div]
                    refine Finset.sum_congr rfl (fun r _ => by split_ifs <;> simp)
                  _ ≤ _ := Finset.sum_le_sum (fun r _ => hterm r)
              have hnear_m : isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 mIdx) = true :=
                (List.all_eq_true.mp hnear) mIdx (List.mem_finRange mIdx)
              unfold isNearPrototypeQ at hnear_m
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hnear_m
              have hEm_ge : 1 / (P.q : ℝ) ≤ E₁ mIdx := by
                dsimp [E₁]; rw [hVC_unif, hVA_eq mIdx]
                rcases hnear_m with hnp | hnu
                · have hex_x : ∃ x0 : Fin P.q, P.q - 1 ≤
                      empiricalCounts P.q (fun r => mainSig P (xs r).1 mIdx) x0 := by
                    by_contra hno
                    have hsup_lt : Finset.univ.sup (empiricalCounts P.q
                        (fun r => mainSig P (xs r).1 mIdx)) < P.q - 1 := by
                      refine (Finset.sup_lt_iff (by simp only [Nat.bot_eq_zero]; omega)).mpr
                        (fun x _ => ?_)
                      by_contra hx; exact hno ⟨x, Nat.le_of_not_lt hx⟩
                    omega
                  obtain ⟨x0, hx0⟩ := hex_x
                  have h1_good : (Finset.univ.filter (fun r : Fin P.q =>
                      mainSig P (xs r).1 mIdx = x0 ∧
                      mainSig P (xs r).1 mIdx = affMap (tOfR r))).card ≤ 1 := by
                    refine Finset.card_le_one.mpr (fun r1 hr1 r2 hr2 => ?_)
                    have h1 := (Finset.mem_filter.mp hr1).2
                    have h2 := (Finset.mem_filter.mp hr2).2
                    exact hcomp_bij.injective
                      (h1.2.symm.trans (h1.1.trans (h2.1.symm.trans h2.2)))
                  have hbad_cnt : P.q - 2 ≤ (Finset.univ.filter (fun r : Fin P.q =>
                      mainSig P (xs r).1 mIdx ≠ affMap (tOfR r))).card := by
                    set S1 := Finset.univ.filter (fun r : Fin P.q =>
                      mainSig P (xs r).1 mIdx = x0)
                    set S2 := Finset.univ.filter (fun r : Fin P.q =>
                      mainSig P (xs r).1 mIdx = affMap (tOfR r))
                    have hsub1 : (S1 \ S2).card ≤ (Finset.univ.filter (fun r : Fin P.q =>
                        mainSig P (xs r).1 mIdx ≠ affMap (tOfR r))).card := by
                      refine Finset.card_le_card (fun r hr => ?_)
                      have hr' := Finset.mem_sdiff.mp hr
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S2] at hr' ⊢
                      exact hr'.2
                    have hinter : S1 ∩ S2 = Finset.univ.filter (fun r : Fin P.q =>
                        mainSig P (xs r).1 mIdx = x0 ∧
                        mainSig P (xs r).1 mIdx = affMap (tOfR r)) := by
                      ext r; simp [S1, S2]
                    have hsdiff := Finset.card_sdiff_add_card_inter S1 S2
                    have hS1_ge : P.q - 1 ≤ S1.card := hx0
                    rw [hinter] at hsdiff; omega
                  have hbad_R : ((P.q : ℝ) - 2) / (P.q : ℝ) ≤ pr₁ mIdx := by
                    refine le_trans ?_ hpr_ge
                    refine div_le_div_of_nonneg_right ?_ hqR_pos.le
                    have hq2 : 2 ≤ P.q := by linarith [P.q_ge_32]
                    rw [← Nat.cast_ofNat, ← Nat.cast_sub hq2]
                    exact_mod_cast hbad_cnt
                  have hVA_le : (V_empQ P.q (fun r => mainSig P (xs r).1 mIdx) : ℝ) ≤
                      1 / (P.q : ℝ) := by
                    have hq_le : (V_empQ P.q (fun r => mainSig P (xs r).1 mIdx) : ℚ) ≤
                        1 / (P.q : ℚ) := by
                      unfold V_empQ
                      refine le_trans (min_le_left _ _) ?_
                      have hqR' : (0 : ℚ) < P.q := Nat.cast_pos.mpr hq_pos
                      have hmax_le : ((P.q - 1 : ℕ) : ℚ) ≤
                          ((Finset.univ.sup (empiricalCounts P.q
                            (fun r => mainSig P (xs r).1 mIdx)) : ℕ) : ℚ) := by
                        exact_mod_cast hnp
                      have hq1 : 1 ≤ P.q := by omega
                      rw [Nat.cast_sub hq1, Nat.cast_one] at hmax_le
                      have hdiv : ((P.q : ℚ) - 1) / P.q ≤ _ :=
                        div_le_div_of_nonneg_right hmax_le hqR'.le
                      have hq_id : 1 - ((P.q : ℚ) - 1) / P.q = 1 / P.q := by
                        field_simp [hqR'.ne']; ring
                      linarith
                    have h1R := Rat.cast_le (K := ℝ).mpr hq_le
                    push_cast at h1R; exact h1R
                  have h4q : 4 / (P.q : ℝ) ≤ 4 / 32 :=
                    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq32R
                  have h1q : 1 / (P.q : ℝ) ≤ 1 / 32 :=
                    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq32R
                  have h2_eq : (2 : ℝ) / (P.q : ℝ) = 2 * (1 / (P.q : ℝ)) := by ring
                  have hq_sub2 : ((P.q : ℝ) - 2) / (P.q : ℝ) = 1 - 2 / (P.q : ℝ) := by
                    field_simp [hqR_pos.ne']
                  linarith
                · have hVA_le : (V_empQ P.q (fun r => mainSig P (xs r).1 mIdx) : ℝ) ≤ 0 := by
                    have hq_le : V_empQ P.q (fun r => mainSig P (xs r).1 mIdx) ≤ 0 := by
                      unfold V_empQ
                      exact le_trans (min_le_right _ _) (sub_nonpos.mpr hnu)
                    exact_mod_cast hq_le
                  have hpr2 : 2 / (P.q : ℝ) ≤ pr₁ mIdx := by
                    refine le_trans ?_ hpr_ge
                    refine div_le_div_of_nonneg_right ?_ hqR_pos.le
                    exact_mod_cast hbad_ge
                  have h2_eq : (2 : ℝ) / (P.q : ℝ) = 2 * (1 / (P.q : ℝ)) := by ring
                  linarith
              have ha_m : 64 ≤ (P.aSig mIdx.1 : ℝ) * (1 / (P.q : ℝ)) := by
                unfold CompilerParams.aSig CompilerParams.wSig
                have hw : (1 : ℝ) ≤ ((2 ^ mIdx.1 : ℕ) : ℝ) := by
                  exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
                have heq : ((64 * P.q * 2 ^ mIdx.1 : ℕ) : ℝ) * (1 / (P.q : ℝ)) =
                    64 * ((2 ^ mIdx.1 : ℕ) : ℝ) := by
                  push_cast; field_simp [hqR_pos.ne']
                rw [heq]; linarith
              have hterm_ge : 2 ≤ (P.aSig mIdx.1 : ℝ) * E₁ mIdx := by
                calc
                  (2 : ℝ) ≤ 64 := by norm_num
                  _ ≤ (P.aSig mIdx.1 : ℝ) * (1 / (P.q : ℝ)) := ha_m
                  _ ≤ (P.aSig mIdx.1 : ℝ) * E₁ mIdx :=
                    mul_le_mul_of_nonneg_left hEm_ge (Nat.cast_nonneg _)
              exact le_trans hterm_ge (Finset.single_le_sum
                (f := fun ℓ : Fin P.lSig => (P.aSig ℓ.1 : ℝ) * E₁ ℓ)
                (fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (hE₁_nn ℓ)) (Finset.mem_univ mIdx))
        rcases hpsi_cmp with hpsi_le | hsum_ge
        · have hsum_nn : 0 ≤ ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * E₁ ℓ :=
            Finset.sum_nonneg (fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (hE₁_nn ℓ))
          have heps_nn2 : 0 ≤ (P.eps : ℝ) * (psiPolyR P.mWords P.nOps (opRelList T)
              (wordNameIdx T) T.accept j0 zr₁ zc₁ - (probePsiQ T P xs : ℝ)) :=
            mul_nonneg heps_nn (sub_nonneg.mpr hpsi_le)
          linarith
        · linarith [abs_lt.mp heps_diff_bd]
      · have hhex : ∃ ℓ₀ : Fin P.lSig,
            F_R (fun x => ∑ mc, if mc.2 ℓ₀ = x then ν₁ mc else 0) ≠
              (F_empQ P.q (fun r => mainSig P (xs r).1 ℓ₀) : ℝ) := by
          by_contra hno
          exact hzc (fun ℓ => by
            dsimp only [zc₁]
            by_contra hne
            exact hno ⟨ℓ, hne⟩)
        have hsum_ge := probe_hzc_ne_ge_two_3_1 P hq_pos xs ν₁ hν₁ hnear hqA₁_eq hVA_eq hhex
        linarith [abs_lt.mp heps_diff_bd]
    · have hprobe_negK : probePsiQ T P xs = -(P.K : ℚ) := by
        unfold probePsiQ; dsimp only
        have hnot : (List.finRange P.lSig).all
            (fun ℓ => isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ)) = false :=
          Bool.eq_false_iff.mpr hnear
        simp [hnot]
      have hsum_nn : 0 ≤ ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * E₁ ℓ :=
        Finset.sum_nonneg (fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (hE₁_nn ℓ))
      have hpsi_ge : -(P.K : ℝ) ≤ psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T)
          T.accept j0 zr₁ zc₁ := (abs_le.mp hpsi_bd).1
      have hprobe_eqR : (probePsiQ T P xs : ℝ) = -(P.K : ℝ) := by
        rw [hprobe_negK]; push_cast; rfl
      have heps_nn2 : 0 ≤ (P.eps : ℝ) * (psiPolyR P.mWords P.nOps (opRelList T)
          (wordNameIdx T) T.accept j0 zr₁ zc₁ - (probePsiQ T P xs : ℝ)) :=
        mul_nonneg heps_nn (by linarith)
      linarith
  linarith

private lemma probe_domination_3_1 (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hq_pos : 0 < P.q) (hM0_pos : 0 < P.M0)
    (j0 γ0 : ℕ) (hj0 : j0 < 9 ^ P.mWords)
    (μ : Fin P.M0 × (Fin P.lSig → Fin P.q) → ℝ) (hμ : IsProbDist μ)
    (hmarker : ∀ m c, μ (m, c) ≠ 0 →
      (c ⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩).1 =
        affineMarker P.q j0 γ0 (mainRaw P m.1 3).1)
    (qIdx : Fin (P.M0 * P.M0 + P.M0 ^ P.q)) (hq_lt : ¬ qIdx.1 < P.M0 * P.M0) :
    mainBayesLoss T P qIdx (margLeft μ) ≤ domRhsFn T P hq_pos j0 μ := by
  classical
  let p_main := margLeft μ
  have hp_main : IsProbDist p_main := margLeft_isProbDist hμ
  let pIdx := qIdx.1 - P.M0 * P.M0
  let xs : Fin P.q → Fin P.M0 := natToTuple hM0_pos P.q pIdx
  by_cases hval : isValidProbe P xs = true
  · have htag : ∀ r1 r2 : Fin P.q, mainTag P (xs r1).1 = mainTag P (xs r2).1 → r1 = r2 := by
      have h1 := hval
      unfold isValidProbe at h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact h1.1
    have hraw_all : ∀ s : Fin 4,
        isPureTuple P.q hq_pos (fun r => mainRaw P (xs r).1 s) = true ∨
        isLatinTuple P.q (fun r => mainRaw P (xs r).1 s) = true := by
      have h1 := hval
      unfold isValidProbe at h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact h1.2
    have xs_inj : Function.Injective xs := fun r1 r2 heq =>
      htag r1 r2 (congrArg (fun m => mainTag P m.1) heq)
    have hne_q : (Finset.univ : Finset (Fin P.q)).Nonempty := fin_univ_nonempty hq_pos
    obtain ⟨r_min, _, hr_min⟩ := Finset.exists_mem_eq_inf' hne_q (fun r => p_main (xs r))
    let p_min : ℝ := p_main (xs r_min)
    let u : ℝ := (P.q : ℝ) * p_min
    let H : ℝ := (probeHeightQ T P xs : ℝ)
    have hmbl_u : mainBayesLoss T P qIdx p_main ≤ u * H := by
      refine le_trans (Finset.inf'_le _ (Finset.mem_univ r_min)) ?_
      have hcostQ : ∀ m : Fin P.M0, mainQuestionCostQ T P m.1 qIdx.1 r_min.1 =
          if m = xs r_min then (P.q : ℚ) * probeHeightQ T P xs else 0 := by
        intro m; unfold mainQuestionCostQ
        rw [ite_eq_right_of_eq_false _ _ (eq_false hq_lt)]
        change (if isValidProbe P xs then
            if hact : r_min.1 < P.q then
              if (xs ⟨r_min.1, hact⟩).1 = m.1 then (P.q : ℚ) * probeHeightQ T P xs else 0
            else 0 else 0) = _
        rw [ite_eq_left_of_eq_true _ _ (eq_true hval)]
        simp only [r_min.2, ↓reduceDIte, Fin.eta]
        by_cases hm : m = xs r_min
        · subst hm; simp only [↓reduceIte]
        · have hne : (xs r_min).1 ≠ m.1 := fun h => hm (Fin.ext h.symm)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne),
            ite_eq_right_of_eq_false _ _ (eq_false hm)]
      have hcost : ∀ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qIdx.1 r_min.1 : ℝ) =
          if m = xs r_min then u * H else 0 := by
        intro m; rw [hcostQ m]
        by_cases hm : m = xs r_min
        · subst hm; simp only [↓reduceIte, Rat.cast_mul, Rat.cast_natCast]; dsimp [u, p_min, H]
          ring
        · simp only [hm, ↓reduceIte, Rat.cast_zero, mul_zero]
      simp_rw [hcost]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact le_rfl
    have hprobe_bds := probeHeightQ_bounds T P hm hn hr xs
    have hH_pos : 0 < H := by dsimp [H]; exact_mod_cast hprobe_bds.1
    by_cases hu0 : u = 0
    · have hmbl0 : mainBayesLoss T P qIdx p_main ≤ 0 := by simpa [hu0] using hmbl_u
      exact le_trans hmbl0 (domRhsFn_pos_3_1 T P hm hn hr hq_pos j0 μ hμ)
    · have hp_min_nn : 0 ≤ p_min := hp_main.1 (xs r_min)
      have hqR_pos : (0 : ℝ) < P.q := Nat.cast_pos.mpr hq_pos
      have hp_min_pos : 0 < p_min := by
        have hu_ne : u ≠ 0 := hu0
        dsimp [u] at hu_ne
        have hne0 : p_min ≠ 0 := fun h => hu_ne (by rw [h, mul_zero])
        exact lt_of_le_of_ne hp_min_nn hne0.symm
      have hp_xs_pos : ∀ r : Fin P.q, 0 < p_main (xs r) := fun r => by
        have hle : p_min ≤ p_main (xs r) := by
          dsimp [p_min]; rw [← hr_min]
          exact Finset.inf'_le (fun r' => p_main (xs r')) (Finset.mem_univ r)
        exact lt_of_lt_of_le hp_min_pos hle
      let ν₁ : Fin P.M0 × (Fin P.lSig → Fin P.q) → ℝ := fun mc =>
        if ∃ r : Fin P.q, xs r = mc.1 then
          (1 / ((P.q : ℝ) * p_main mc.1)) * μ mc
        else 0
      have himg_eq : Finset.univ.filter (fun m : Fin P.M0 => ∃ r : Fin P.q, xs r = m) =
          Finset.univ.image xs := by
        ext m; simp [eq_comm]
      have hν₁_sum_m : ∀ m : Fin P.M0, (∑ c : Fin P.lSig → Fin P.q, ν₁ (m, c)) =
          if ∃ r : Fin P.q, xs r = m then 1 / (P.q : ℝ) else 0 := by
        intro m
        by_cases hex : ∃ r : Fin P.q, xs r = m
        · obtain ⟨r, hr_eq⟩ := hex
          have hm_pos : 0 < p_main m := by rw [← hr_eq]; exact hp_xs_pos r
          have hex' : ∃ r' : Fin P.q, xs r' = m := ⟨r, hr_eq⟩
          simp only [ν₁, hex', ↓reduceIte, ← Finset.mul_sum]
          have hp_eq : (∑ c, μ (m, c)) = p_main m := rfl
          rw [hp_eq]
          field_simp [hqR_pos.ne', hm_pos.ne']
        · simp [ν₁, hex]
      have hν₁ : IsProbDist ν₁ := by
        refine ⟨fun mc => ?_, ?_⟩
        · dsimp [ν₁]
          split_ifs with hex
          · obtain ⟨r, hr_eq⟩ := hex
            have hm_pos : 0 < p_main mc.1 := by rw [← hr_eq]; exact hp_xs_pos r
            exact mul_nonneg (by positivity) (hμ.1 mc)
          · exact le_rfl
        · rw [Fintype.sum_prod_type]
          simp_rw [hν₁_sum_m]
          rw [← Finset.sum_filter, himg_eq, Finset.sum_image (fun r1 _ r2 _ h => xs_inj h)]
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div,
            div_self hqR_pos.ne']
      have hν₁_supp : ∀ mc, ν₁ mc ≠ 0 → (∃ r : Fin P.q, xs r = mc.1) ∧ μ mc ≠ 0 := by
        intro mc hmc
        have hex : ∃ r : Fin P.q, xs r = mc.1 := by
          by_contra hno
          exact hmc (by dsimp [ν₁]; rw [ite_eq_right_of_eq_false _ _ (eq_false hno)])
        refine ⟨hex, fun h0 => hmc ?_⟩
        dsimp [ν₁]; rw [ite_eq_left_of_eq_true _ _ (eq_true hex), h0, mul_zero]
      have hsub : ∀ mc, u * ν₁ mc ≤ μ mc := by
        intro mc; dsimp [ν₁]
        split_ifs with hex
        · obtain ⟨r, hr_eq⟩ := hex
          have hp_le : p_min ≤ p_main mc.1 := by
            dsimp [p_min]; rw [← hr_eq, ← hr_min]
            exact Finset.inf'_le (fun r' => p_main (xs r')) (Finset.mem_univ r)
          have hm_pos : 0 < p_main mc.1 := lt_of_lt_of_le hp_min_pos hp_le
          have hdiv : u * (1 / ((P.q : ℝ) * p_main mc.1)) ≤ 1 := by
            dsimp [u]
            calc
              (P.q : ℝ) * p_min * (1 / ((P.q : ℝ) * p_main mc.1)) =
                  p_min / p_main mc.1 := by field_simp [hqR_pos.ne', hm_pos.ne']
              _ ≤ 1 := (div_le_one hm_pos).mpr hp_le
          rw [← mul_assoc]
          calc
            u * (1 / ((P.q : ℝ) * p_main mc.1)) * μ mc ≤ 1 * μ mc :=
              mul_le_mul_of_nonneg_right hdiv (hμ.1 mc)
            _ = μ mc := one_mul _
        · rw [mul_zero]; exact hμ.1 mc
      have hH_lip : 3 * (P.Sa : ℝ) + 32 * (P.eps : ℝ) * (P.K : ℝ) ≤ H := by
        have hSa_nn : (0 : ℝ) ≤ P.Sa := Nat.cast_nonneg _
        have hK_nn : (0 : ℝ) ≤ P.K := Nat.cast_nonneg _
        have hB_eq : (P.B : ℝ) = 100 * ((P.Sa : ℝ) + (P.K : ℝ) + 1) := by
          unfold CompilerParams.B; push_cast; rfl
        have hosc : ∀ ℓ : Fin P.lSig,
            |V_empQ P.q (fun r => mainSig P (xs r).1 ℓ) -
              V_empQ P.q (fun r => mainRaw P (xs r).1 (sigRawSlot P ℓ))| ≤ 2 := by
          intro ℓ
          have hb1 := V_empQ_bounds hq_pos (fun r => mainSig P (xs r).1 ℓ)
          have hb2 := V_empQ_bounds hq_pos (fun r => mainRaw P (xs r).1 (sigRawSlot P ℓ))
          have hqinv : 1 / (P.q : ℚ) ≤ 1 := by
            have hq1 : (1 : ℚ) ≤ P.q := by exact_mod_cast le_trans (by norm_num) P.q_ge_32
            exact div_le_one_of_le₀ hq1 (by positivity)
          rw [abs_le]; constructor <;> linarith
        have hsum_abs : |∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℚ) *
            (V_empQ P.q (fun r => mainSig P (xs r).1 ℓ) -
              V_empQ P.q (fun r => mainRaw P (xs r).1 (sigRawSlot P ℓ)))| ≤ 2 * (P.Sa : ℚ) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          calc
            ∑ ℓ : Fin P.lSig, _ ≤ ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℚ) * 2 := by
                refine Finset.sum_le_sum (fun ℓ _ => ?_)
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                exact mul_le_mul_of_nonneg_left (hosc ℓ) (Nat.cast_nonneg _)
            _ = 2 * (P.Sa : ℚ) := by
                rw [← Finset.sum_mul, mul_comm]
                unfold CompilerParams.Sa
                rw [Fin.sum_univ_eq_sum_range (fun ℓ : ℕ => (P.aSig ℓ : ℚ))]
                push_cast; rfl
        have hpsi_bd : |P.eps * probePsiQ T P xs| < 1 := by
          rw [abs_mul, abs_of_pos P.eps_pos]
          exact lt_of_le_of_lt
            (mul_le_mul_of_nonneg_left (abs_probePsiQ_le_K T P hm hn hr xs) P.eps_pos.le)
            P.eps_mul_K_lt_one
        have hsumR : -2 * (P.Sa : ℝ) ≤ (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
            ((V_empQ P.q (fun r => mainSig P (xs r).1 ℓ) : ℝ) -
              (V_empQ P.q (fun r => mainRaw P (xs r).1 (sigRawSlot P ℓ)) : ℝ))) := by
          have h1 := (abs_le.mp hsum_abs).1
          have h1R : -2 * (P.Sa : ℝ) ≤ ((∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℚ) *
              (V_empQ P.q (fun r => mainSig P (xs r).1 ℓ) -
                V_empQ P.q (fun r => mainRaw P (xs r).1 (sigRawSlot P ℓ)))) : ℝ) := by
            exact_mod_cast h1
          push_cast at h1R; linarith
        have hpsiR : -1 < (P.eps : ℝ) * (probePsiQ T P xs : ℝ) := by
          have h1 : (-1 : ℝ) < (P.eps * probePsiQ T P xs : ℝ) := by
            exact_mod_cast (abs_lt.mp hpsi_bd).1
          exact h1
        have hH_def : H = (P.B : ℝ) + (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
            ((V_empQ P.q (fun r => mainSig P (xs r).1 ℓ) : ℝ) -
              (V_empQ P.q (fun r => mainRaw P (xs r).1 (sigRawSlot P ℓ)) : ℝ))) +
            (P.eps : ℝ) * (probePsiQ T P xs : ℝ) := by
          dsimp [H]; unfold probeHeightQ; push_cast; rfl
        have hepsK_lt : (P.eps : ℝ) * (P.K : ℝ) < 1 := by exact_mod_cast P.eps_mul_K_lt_one
        linarith
      have hcontact : H ≤ domRhsFn T P hq_pos j0 ν₁ :=
        probe_hcontact_3_1 T P hm hn hr hq_pos j0 γ0 hj0 μ hmarker xs xs_inj hraw_all ν₁ hν₁
          hν₁_supp hν₁_sum_m
      exact peel_domination_3_1 T P hm hn hr hq_pos j0 qIdx μ ν₁ hμ hν₁ u H hsub hH_lip
        hcontact hmbl_u
  · have hzero : ∑ m : Fin P.M0, p_main m *
        (mainQuestionCostQ T P m.1 qIdx.1 (⟨0, hq_pos⟩ : Fin P.q).1 : ℝ) = 0 := by
      refine Finset.sum_eq_zero (fun m _ => ?_)
      have hcostQ : mainQuestionCostQ T P m.1 qIdx.1 (⟨0, hq_pos⟩ : Fin P.q).1 = 0 := by
        unfold mainQuestionCostQ
        rw [ite_eq_right_of_eq_false _ _ (eq_false hq_lt)]
        change (if isValidProbe P xs then _ else 0) = 0
        exact ite_eq_right_of_eq_false _ _ (eq_false hval)
      rw [hcostQ, Rat.cast_zero, mul_zero]
    have hmbl0 : mainBayesLoss T P qIdx p_main ≤ 0 :=
      le_trans (mainBayesLoss_le_eval T P qIdx p_main ⟨0, hq_pos⟩) hzero.le
    exact le_trans hmbl0 (domRhsFn_pos_3_1 T P hm hn hr hq_pos j0 μ hμ)

/-- Expected main question loss bounded uniformly by §3.4 Eq. `(3.1)` for arbitrary posteriors. -/
theorem one_coord_domination_3_1 (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length)
    (j0 γ0 : ℕ) (hj0 : j0 < 9 ^ P.mWords)
    (μ : Fin P.M0 × (Fin P.lSig → Fin P.q) → ℝ) (hμ : IsProbDist μ)
    (hmarker : ∀ m c, μ (m, c) ≠ 0 →
      (c ⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩).1 =
        affineMarker P.q j0 γ0 (mainRaw P m.1 3).1)
    (qIdx : Fin (P.M0 * P.M0 + P.M0 ^ P.q)) :
    let hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
    let p_main : Fin P.M0 → ℝ := margLeft μ
    let _p_A : Fin P.lSig → Fin P.q → ℝ := fun ℓ x =>
      ∑ m : Fin P.M0, if mainSig P m.1 ℓ = x then p_main m else 0
    let p_raw : Fin 4 → Fin P.q → ℝ := fun s x =>
      ∑ m : Fin P.M0, if mainRaw P m.1 s = x then p_main m else 0
    let p_C : Fin P.lSig → Fin P.q → ℝ := fun ℓ x =>
      ∑ mc : Fin P.M0 × (Fin P.lSig → Fin P.q), if mc.2 ℓ = x then μ mc else 0
    let probDisagree : Fin P.lSig → ℝ := fun ℓ =>
      ∑ mc : Fin P.M0 × (Fin P.lSig → Fin P.q),
        if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then μ mc else 0
    let zRaw : Fin 3 → ℝ := fun i => F_R (p_raw ⟨i.1, by omega⟩)
    let zC : Fin (3 * (P.nOps - 1) + 1) → ℝ := fun ℓ =>
      F_R (p_C ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)
    mainBayesLoss T P qIdx p_main ≤ (P.B : ℝ) +
      ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
        (probDisagree ℓ + V_R hq_pos (p_C ℓ) - V_R hq_pos (p_raw (sigRawSlot P ℓ))) +
      (P.eps : ℝ) * psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j0 zRaw zC := by
  intro hq_pos p_main _p_A p_raw p_C probDisagree zRaw zC
  let _ := _p_A
  have hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0
    exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
  change mainBayesLoss T P qIdx p_main ≤ domRhsFn T P hq_pos j0 μ
  by_cases hq_lt : qIdx.1 < P.M0 * P.M0
  · exact pair_domination_3_1 T P hm hn hr hq_pos hM0_pos j0 μ hμ qIdx hq_lt
  · exact probe_domination_3_1 T P hm hn hr hq_pos hM0_pos j0 γ0 hj0 μ hμ hmarker qIdx hq_lt

end InfoAndDomination

end UMT2
