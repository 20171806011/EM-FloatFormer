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
# UMT-2 Chapter 4 Part 3: Information Inequalities, Completeness & ANOVA Coloring
-/

@[expose] public section

namespace UMT2

open scoped BigOperators

/-! ## Section 4: Finite Information Theory, Completeness & ANOVA Coloring -/

section CombinatoricsAndCompleteness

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
                  exact hqx.elim (hqx ▸ (hac x hne).ne')
                simp [hqx, hpx0]
              · simp [hqx]
                field_simp [hqx]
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
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      simpa using hsub.pow 2
    exact (hd1.neg.sub (hd2.const_mul 2)).differentiableAt.differentiableWithinAt
  have hnonpos : ∀ t ∈ interior (Set.Ioc 0 1), deriv f t ≤ 0 := by
    rw [interior_Ioc]
    intro t ht
    have ht_pos : 0 < t := ht.1
    have hd1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
    have hd2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (2 * (1 - t) * (-1)) t := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      simpa using hsub.pow 2
    have hdf : HasDerivAt f (-t⁻¹ - 2 * (2 * (1 - t) * (-1))) t :=
      hd1.neg.sub (hd2.const_mul 2)
    rw [hdf.deriv]
    have hEq : -t⁻¹ - 2 * (2 * (1 - t) * (-1)) = -((1 - 2 * t) ^ 2) / t := by
      field [ht_pos.ne']
    rw [hEq]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ht_pos.le
  have hant := antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) hcont hdiff hnonpos
  have hfa : f 1 ≤ f b := hant ⟨hb0, hb1⟩ ⟨zero_lt_one, le_rfl⟩ hb1
  dsimp [f] at hfa
  simp only [Real.log_one, neg_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_zero] at hfa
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
    have hd1 : HasDerivAt (fun x => Real.log a - Real.log x) (-t⁻¹) t := by
      simpa using (hasDerivAt_const t (Real.log a)).sub (Real.hasDerivAt_log ht_pos.ne')
    have hd2 : HasDerivAt (fun x => Real.log (1 - a) - Real.log (1 - x)) ((1 - t)⁻¹) t := by
      have hsub : HasDerivAt (fun x => 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hlog : HasDerivAt (fun x => Real.log (1 - x)) ((1 - t)⁻¹ * (-1)) t :=
        hsub.log h1mt_pos.ne'
      have hneg := (hasDerivAt_const t (Real.log (1 - a))).sub hlog
      convert hneg using 1
      ring
    have hd3 : HasDerivAt (fun x => 2 * (a - x) ^ 2) (-4 * (a - t)) t := by
      have hsub : HasDerivAt (fun x => a - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub a
      convert (hsub.pow 2).const_mul 2 using 1
      ring
    convert ((hd1.const_mul a).add (hd2.const_mul (1 - a))).sub hd3 using 1
    ring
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
    obtain ⟨x0⟩ := inferInstanceAs (Nonempty α)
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
        Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ x)
      have h2 : max (q x - p x) 0 ≤ d := by
        rw [← hd_q]
        exact Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ x)
      have hle1 : p x - q x ≤ 0 := by linarith [le_max_left (p x - q x) 0]
      have hle2 : q x - p x ≤ 0 := by linarith [le_max_left (q x - p x) 0]
      linarith
    refine ⟨fun xy => if xy.1 = xy.2 then p xy.1 else 0, ⟨fun xy => by
        split_ifs; exact hp.1 _; exact le_rfl, by
      rw [Fintype.sum_prod_type]
      simp [hp.2]⟩, fun x => by simp, fun y => by simp [hpq y], ?_⟩
    rw [← hd_eq, hd0]
    refine Finset.sum_eq_zero (fun xy _ => by split_ifs <;> simp)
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
      by_cases h : q x ≤ p x <;> simp [min_def, max_def, h]
    have hm2 : ∀ y, ∑ x : α, γ (x, y) = q y := by
      intro y
      dsimp [γ]
      rw [Finset.sum_add_distrib]
      have hdiag : ∑ x : α, (if x = y then min (p x) (q x) else 0) = min (p y) (q y) := by
        simp
      have hoff : ∑ x : α, (max (p x - q x) 0 * max (q y - p y) 0) / d = max (q y - p y) 0 := by
        rw [← finset_sum_div, ← Finset.sum_mul, d, div_mul_eq_mul_div,
          mul_div_cancel_left₀ _ hd0]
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
        intro x; by_cases h : q x ≤ p x <;> simp [min_def, max_def, h]
      rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib, hp.2]
    rw [hne_sum, hdiag_sum, hmin_sum, hd_eq]
    ring

/-- Off-diagonal coupling when `∀ x, p x + q x ≤ 1`. -/
lemma off_diagonal_coupling {α : Type*} [Fintype α] [DecidableEq α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsum : ∀ x, p x + q x ≤ 1) :
    ∃ γ : α × α → ℝ, IsProbDist γ ∧
      (∀ x, ∑ y : α, γ (x, y) = p x) ∧
      (∀ y, ∑ x : α, γ (x, y) = q y) ∧
      (∀ x, γ (x, x) = 0) := by
  let C : Set (α × α → ℝ) := { γ |
    (∀ xy, 0 ≤ γ xy ∧ γ xy ≤ 1) ∧
    (∀ x, ∑ y : α, γ (x, y) = p x) ∧
    (∀ y, ∑ x : α, γ (x, y) = q y) }
  have hC_ne : C.Nonempty := by
    refine ⟨fun xy => p xy.1 * q xy.2, ?_, ?_, ?_⟩
    · intro xy
      exact ⟨mul_nonneg (hp.1 _) (hq.1 _),
        mul_le_one₀ (isProbDist_le_one hp _) (hq.1 _) (isProbDist_le_one hq _)⟩
    · intro x
      rw [← Finset.mul_sum, hq.2, mul_one]
    · intro y
      rw [← Finset.sum_mul, hp.2, one_mul]
  have hC_compact : IsCompact C := by
    have hbox : IsCompact { γ : α × α → ℝ | ∀ xy, γ xy ∈ Set.Icc (0 : ℝ) 1 } :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hclosed : IsClosed C := by
      have heq : C = { γ : α × α → ℝ | ∀ xy, γ xy ∈ Set.Icc (0 : ℝ) 1 } ∩
          (⋂ x : α, { γ | ∑ y : α, γ (x, y) = p x }) ∩
          (⋂ y : α, { γ | ∑ x : α, γ (x, y) = q y }) := by
        ext γ
        simp only [C, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_Icc]
        tauto
      rw [heq]
      refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
      · exact isClosed_set_pi (fun _ _ => isClosed_Icc)
      · exact isClosed_iInter (fun x => isClosed_eq
          (continuous_finsetSum _ (fun y _ => continuous_apply (x, y))) continuous_const)
      · exact isClosed_iInter (fun y => isClosed_eq
          (continuous_finsetSum _ (fun x _ => continuous_apply (x, y))) continuous_const)
    exact hbox.of_isClosed_subset hclosed (fun γ hγ xy _ => hγ.1 xy)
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
        Finset.sum_eq_zero (fun x _ => by simp [hkj.symm])
      have s2 : ∑ x : α, (if (x, x) = (i, j) then δ else 0) = 0 :=
        Finset.sum_eq_zero (fun x _ => by simp [hij])
      have s3 : ∑ x : α, (if (x, x) = (j, j) then δ else 0) = δ := by simp
      have s4 : ∑ x : α, (if (x, x) = (i, k) then δ else 0) = if i = k then δ else 0 := by
        by_cases hik : i = k <;> simp [hik]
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
      rw [hsum, Finset.sum_congr rfl (fun a _ => by rw [hc0 a]), Nat.factorial_zero] at hm
      have hprod : ∏ a : α, (c a)! = 1 := Finset.prod_eq_one (fun a _ => by simp [hc0 a])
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
          have hub := hu.1 b
          have hlast_eq : wordCount (fun i : Fin k => u i.castSucc) b =
              wordCount u b - (if u (Fin.last k) = b then 1 else 0) := by
            unfold wordCount
            have hcard_u : (Finset.univ.filter (fun i : Fin (k + 1) => u i = b)).card =
                (Finset.univ.filter (fun i : Fin k => u i.castSucc = b)).card +
                  (if u (Fin.last k) = b then 1 else 0) := by
              have hfin : (Finset.univ.filter (fun i : Fin (k + 1) => u i = b)) =
                  (Finset.univ.filter (fun i : Fin k => u i.castSucc = b)).map
                    ⟨Fin.castSucc, Fin.castSucc_injective k⟩ ∪
                  (if u (Fin.last k) = b then {Fin.last k} else ∅) := by
                ext i
                induction i using Fin.lastCases with
                | cast j => simp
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
            omega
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
              | cast j => simp [u]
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
    have hprod_pos : 0 < ∏ b : α, (c b)! :=
      Finset.prod_pos (fun b _ => Nat.factorial_pos _)
    rw [← Nat.mul_left_inj hprod_pos.ne', hspec, Finset.mul_sum]
    have hterm : ∀ a : α, (∏ b : α, (c b)!) *
        (if c a = 0 then 0 else Nat.multinomial Finset.univ (Function.update c a (c a - 1))) =
        c a * k ! := by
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
        have hprod_eq : ∏ b : α, (c b)! = c a * ∏ b : α, (c' b)! := by
          have hs := Finset.mul_prod_erase Finset.univ (fun b => (c b)!) (Finset.mem_univ a)
          have hs' := Finset.mul_prod_erase Finset.univ (fun b => (c' b)!) (Finset.mem_univ a)
          have hrest : ∏ b ∈ Finset.univ.erase a, (c' b)! =
              ∏ b ∈ Finset.univ.erase a, (c b)! :=
            Finset.prod_congr rfl (fun b hb => by
              rw [show c' b = c b from Function.update_of_ne (Finset.mem_erase.mp hb).1 _ _])
          have hfac : (c a)! = c a * (c' a)! := by
            have h1 : c a = (c a - 1) + 1 := by omega
            have h2 : c' a = c a - 1 := Function.update_self a _ c
            rw [h2]
            conv_lhs => rw [h1, Nat.factorial_succ]
          rw [← hs, ← hs', hrest, hfac, mul_assoc]
        rw [hprod_eq, mul_assoc, hspec']
    rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.sum_mul, hsum, Nat.factorial_succ]
    ring

private lemma nat_pow_mul_factorial_le (u v : ℕ) :
    u ^ v * u ! ≤ u ^ u * v ! := by
  by_cases huv : u ≤ v
  · have hmul : u ^ (v - u) * u ! ≤ v ! := by
      induction v, huv using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [show m + 1 - u = (m - u) + 1 from by omega, pow_succ, Nat.factorial_succ]
        have hmu : u ≤ m + 1 := by omega
        calc
          u ^ (m - u) * u * u ! = u * (u ^ (m - u) * u !) := by ring
          _ ≤ (m + 1) * m ! := Nat.mul_le_mul hmu ih
    calc
      u ^ v * u ! = u ^ (u + (v - u)) * u ! := by rw [Nat.add_sub_cancel' huv]
      _ = u ^ u * (u ^ (v - u) * u !) := by rw [pow_add, mul_assoc]
      _ ≤ u ^ u * v ! := Nat.mul_le_mul_left _ hmul
  · have hvu : v ≤ u := le_of_not_ge huv
    have hmul : u ! ≤ u ^ (u - v) * v ! := by
      induction u, hvu using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [show m + 1 - v = (m - v) + 1 from by omega, pow_succ, Nat.factorial_succ]
        have hpow_le : m ^ (m - v) ≤ (m + 1) ^ (m - v) :=
          Nat.pow_le_pow_left (Nat.le_succ m) _
        have h1 : m ! ≤ (m + 1) ^ (m - v) * v ! := by
          have ih' := ih (by omega : ¬ m + 1 ≤ v)
          -- Instead, prove directly by induction on `d = u - v`: `∀ v, (v + d)! ≤ (v + d)^d * v!`.
          exact le_trans ih (Nat.mul_le_mul_right _ hpow_le)
        -- Clean induction on `d = m - v`: `(v + d)! ≤ (v + d)^d * v!`:
        calc
          (m + 1) * m ! ≤ (m + 1) * ((m + 1) ^ (m - v) * v !) := Nat.mul_le_mul_left _ h1
          _ = (m + 1) ^ (m - v) * (m + 1) * v ! := by ring
    -- Avoid unused `hm` issue by clean induction on `d = u - v`:
    clear hmul
    have hd : ∀ (d : ℕ), (v + d)! ≤ (v + d) ^ d * v ! := by
      intro d
      induction d with
      | zero => simp
      | succ k ihk =>
        rw [show v + (k + 1) = (v + k) + 1 from by omega, Nat.factorial_succ, pow_succ]
        have hpow_le : (v + k) ^ k ≤ (v + k + 1) ^ k :=
          Nat.pow_le_pow_left (Nat.le_succ _) _
        calc
          (v + k + 1) * (v + k)!
              ≤ (v + k + 1) * ((v + k) ^ k * v !) := Nat.mul_le_mul_left _ ihk
          _ ≤ (v + k + 1) * ((v + k + 1) ^ k * v !) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow_le)
          _ = (v + k + 1) ^ k * (v + k + 1) * v ! := by ring
    have hmul2 : u ! ≤ u ^ (u - v) * v ! := by
      have hu_eq : v + (u - v) = u := Nat.add_sub_cancel' hvu
      simpa [hu_eq] using hd (u - v)
    calc
      u ^ v * u ! ≤ u ^ v * (u ^ (u - v) * v !) := Nat.mul_le_mul_left _ hmul2
      _ = u ^ (v + (u - v)) * v ! := by rw [← mul_assoc, ← pow_add]
      _ = u ^ u * v ! := by rw [Nat.add_sub_cancel' hvu]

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
        have := wordCount_sum u
        exact this ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))⟩,
        wordCount_sum u, fun a => rfl⟩
    · intro f1 _ f2 _ hne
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
      have hpf1 : 0 < ∏ a : α, (c a)! := Finset.prod_pos (fun a _ => Nat.factorial_pos _)
      have hpf2 : 0 < ∏ a : α, (f a).1 ! := Finset.prod_pos (fun a _ => Nat.factorial_pos _)
      have hpos : 0 < (∏ a : α, (c a)!) * (∏ a : α, (f a).1 !) := Nat.mul_pos hpf1 hpf2
      rw [← Nat.mul_le_mul_left_iff hpos]
      have hL : ((∏ a : α, (c a)!) * ∏ a : α, (f a).1 !) *
          (Nat.multinomial Finset.univ (fun a => (f a).1) * ∏ a : α, c a ^ (f a).1) =
          n ! * ((∏ a : α, (c a)!) * ∏ a : α, c a ^ (f a).1) := by
        have hspec := Nat.multinomial_spec Finset.univ (fun a => (f a).1)
        rw [hfsum] at hspec
        calc
          _ = (∏ a : α, (c a)!) * ((∏ a : α, (f a).1 !) *
                Nat.multinomial Finset.univ (fun a => (f a).1)) * ∏ a : α, c a ^ (f a).1 := by
              ring
          _ = (∏ a : α, (c a)!) * n ! * ∏ a : α, c a ^ (f a).1 := by rw [hspec]
          _ = _ := by ring
      have hR : ((∏ a : α, (c a)!) * ∏ a : α, (f a).1 !) *
          (Nat.multinomial Finset.univ c * ∏ a : α, c a ^ c a) =
          n ! * ((∏ a : α, (f a).1 !) * ∏ a : α, c a ^ c a) := by
        have hspec := Nat.multinomial_spec Finset.univ c
        rw [hsum] at hspec
        calc
          _ = (∏ a : α, (f a).1 !) * ((∏ a : α, (c a)!) *
                Nat.multinomial Finset.univ c) * ∏ a : α, c a ^ c a := by ring
          _ = (∏ a : α, (f a).1 !) * n ! * ∏ a : α, c a ^ c a := by rw [hspec]
          _ = _ := by ring
      rw [hL, hR]
      refine Nat.mul_le_mul_left _ ?_
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod' (fun a _ => ?_)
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
          rw [← Real.exp_log hqa_pos, Real.rpow_def_of_pos zero_lt_two]
          congr 1
          field_simp [log_two_pos.ne']
        conv_lhs => rw [← hlog_eq]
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
lemma low_corr_tag_coupling {α : Type*} [Fintype α] [DecidableEq α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q)
    (hp_max : ∀ x, p x ≤ 1 / 4) (hq_max : ∀ x, q x ≤ 1 / 4) :
    ∃ γ : α × α → ℝ, IsProbDist γ ∧
      (∀ x, ∑ y : α, γ (x, y) = p x) ∧
      (∀ y, ∑ x : α, γ (x, y) = q y) ∧
      (∀ x, γ (x, x) = 0) ∧
      (∀ x y, x ≠ y → (1 / 2 : ℝ) * p x * q y ≤ γ (x, y)) := by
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
  dsimp [γ]
  simp only [hxy, ne_eq, not_false_eq_true, ↓reduceIte]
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

lemma condProb_isProbDist {α β : Type*} [Fintype β] {μ : α × β → ℝ} (hμ : IsProbDist μ)
    {a : α} (ha : margLeft μ a ≠ 0) : IsProbDist (condProb μ a) := by
  refine ⟨fun b => by unfold condProb; simp only [ha, ↓reduceIte]; exact div_nonneg (hμ.1 _)
    (Finset.sum_nonneg (fun _ _ => hμ.1 _)), ?_⟩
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
          simp only [hc_ne, ↓reduceIte, hmb, hc_eq]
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
            ring
        rw [Finset.sum_congr rfl (fun b _ => hpt b), Finset.sum_sub_distrib, ← Finset.sum_mul]
        rfl
      linarith
  have hneg : (-∑ a : α, ∑ b : β, if μ (a, b) = 0 then 0 else μ (a, b) * log2 (μ (a, b))) =
      ∑ a : α, (-∑ b : β, if μ (a, b) = 0 then 0 else μ (a, b) * log2 (μ (a, b))) := by
    rw [Finset.sum_neg_distrib]
  rw [hneg, Finset.sum_congr rfl (fun a _ => hrow a), Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]

lemma shannonEntropy_word_le_sum_marginals {α : Type*} [Fintype α] (n : ℕ)
    {μ : Word α n → ℝ} (hμ : IsProbDist μ) :
    shannonEntropy μ ≤
      ∑ i : Fin n, shannonEntropy (fun x => ∑ u : Word α n, if u i = x then μ u else 0) := by
  let p : Fin n → α → ℝ := fun i x => ∑ u : Word α n, if u i = x then μ u else 0
  have hp : ∀ i, IsProbDist (p i) := fun i => marginal_isProbDist hμ i
  let π : Word α n → ℝ := fun u => ∏ i : Fin n, p i (u i)
  have hπ : IsProbDist π := by
    refine ⟨fun u => Finset.prod_nonneg (fun i _ => (hp i).1 _), ?_⟩
    dsimp [π]
    have hprod_sum : (∑ u : Word α n, ∏ i : Fin n, p i (u i)) = ∏ i : Fin n, ∑ x : α, p i x := by
      induction n with
      | zero => simp
      | succ k ih =>
        have hstep : ∑ u : Fin (k + 1) → α, ∏ i : Fin (k + 1), p i (u i) =
            (∑ x : α, p 0 x) * ∑ v : Fin k → α, ∏ j : Fin k, p j.succ (v j) := by
          have heq : (∑ u : Fin (k + 1) → α, ∏ i : Fin (k + 1), p i (u i)) =
              ∑ x : α, ∑ v : Fin k → α, p 0 x * ∏ j : Fin k, p j.succ (v j) := by
            refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => α)).symm _ _
              (fun u => ?_)
            simp [Fin.prod_univ_succ]
          rw [heq]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rw [hstep, Fin.prod_univ_succ]
        congr 1
        exact ih (fun j => p j.succ) (fun j => hp j.succ)
    rw [hprod_sum]
    exact Finset.prod_eq_one (fun i _ => (hp i).2)
  have hac : ∀ u, μ u ≠ 0 → 0 < π u := by
    intro u hu
    have hu_pos : 0 < μ u := lt_of_le_of_ne (hμ.1 u) (Ne.symm hu)
    refine Finset.prod_pos (fun i _ => ?_)
    have hle : μ u ≤ p i (u i) := by
      dsimp [p]
      calc
        μ u = if u i = u i then μ u else 0 := by simp
        _ ≤ ∑ v : Word α n, (if v i = u i then μ v else 0) :=
            Finset.single_le_sum (fun v _ => by split_ifs <;> [exact hμ.1 v; exact le_rfl])
              (Finset.mem_univ u)
    exact lt_of_lt_of_le hu_pos hle
  have hkl : 0 ≤ klDiv μ π := klDiv_nonneg hμ hπ hac
  have hkl_eq : klDiv μ π = (∑ i : Fin n, shannonEntropy (p i)) - shannonEntropy μ := by
    unfold klDiv shannonEntropy
    have hpt : ∀ u : Word α n, (if μ u = 0 then (0 : ℝ) else μ u * log2 (μ u / π u)) =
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
              _ ≤ ∑ v : Word α n, (if v i = u i then μ v else 0) :=
                  Finset.single_le_sum (fun v _ => by split_ifs <;> [exact hμ.1 v; exact le_rfl])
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
    have hswap : ∑ u : Word α n, ∑ i : Fin n,
          (if p i (u i) = 0 then 0 else μ u * log2 (p i (u i))) =
        ∑ i : Fin n, ∑ x : α, (if p i x = 0 then 0 else p i x * log2 (p i x)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hfib : ∑ u : Word α n, (if p i (u i) = 0 then 0 else μ u * log2 (p i (u i))) =
          ∑ x : α, ∑ u ∈ Finset.univ.filter (fun u : Word α n => u i = x),
            (if p i x = 0 then 0 else μ u * log2 (p i x)) := by
        rw [← Finset.sum_fiberwise Finset.univ (fun u : Word α n => u i)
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
          have hcard_eq := Finset.card_sdiff_of_subset hsub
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
              rw [hLm, List.range_add, List.map_append, List.map_singleton]
              simp [add_assoc]
              congr 1
              rw [List.map_map]
              refine List.map_congr_left (fun t _ => by simp; omega)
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
              subst hi0; simpa [hL1] using hL_spec.2
            simp [orbColor, hL1, hi0, hpi]
          · have hL2 : 2 ≤ L := by omega
            have hpi_ne : π ((π ^ i) x0) ≠ (π ^ i) x0 := by
              intro hfix
              have hx0_fix : π x0 = x0 := by
                have h1 : (π ^ i) (π x0) = (π ^ i) x0 := by
                  rw [← Equiv.Perm.mul_apply, ← pow_succ', pow_succ, Equiv.Perm.mul_apply]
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
                  have hm1 : L - 1 ≠ 0 := by omega
                  have hm2 : L - 1 - 1 ≠ L - 1 := by omega
                  simp [hm1, hm2]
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
  exact hgen n Finset.univ (by simp) (fun _ _ => Finset.mem_univ _)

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
    {μ μ' : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ' : ∀ ω, 0 ≤ μ' ω) (f : Ω → α) :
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
  have h1 : dU_R p₁ - dU_R p₂ =
      (1 / 2 : ℝ) * ∑ x : Fin q, (|p₁ x - 1 / (q : ℝ)| - |p₂ x - 1 / (q : ℝ)|) := by
    unfold dU_R
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  change |(1 / 2 : ℝ) * ∑ x : Fin q, (|p₁ x - 1 / (q : ℝ)| - |p₂ x - 1 / (q : ℝ)|)| ≤ _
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
    rw [abs_le, le_max_iff]
    constructor
    · by_cases ha : |a1 - a2| ≤ max |a1 - a2| |b1 - b2|
      · have h1 : a2 - a1 ≤ max |a1 - a2| |b1 - b2| := by
          linarith [abs_le.mp (le_max_left |a1 - a2| |b1 - b2|)]
        have h2 : b2 - b1 ≤ max |a1 - a2| |b1 - b2| := by
          linarith [abs_le.mp (le_max_right |a1 - a2| |b1 - b2|)]
        linarith [min_le_left a1 b1, min_le_right a1 b1,
            le_min (by linarith : min a1 b1 - max |a1 - a2| |b1 - b2| ≤ a2)
          (by linarith : min a1 b1 - max |a1 - a2| |b1 - b2| ≤ b2)]
      · exact absurd (le_max_left _ _) ha
    · have h1 : a1 - a2 ≤ max |a1 - a2| |b1 - b2| := by
        linarith [abs_le.mp (le_max_left |a1 - a2| |b1 - b2|)]
      have h2 : b1 - b2 ≤ max |a1 - a2| |b1 - b2| := by
        linarith [abs_le.mp (le_max_right |a1 - a2| |b1 - b2|)]
      linarith [min_le_left a2 b2, min_le_right a2 b2, le_min (by linarith : min a2 b2 - max |a1 -
          a2| |b1 - b2| ≤ a1)
        (by linarith : min a2 b2 - max |a1 - a2| |b1 - b2| ≤ b1)]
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
    have hmin_le : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b => by
      rw [abs_le]; constructor <;>
        [linarith [min_le_left 1 a, min_le_right 1 a,
            le_min (by linarith [abs_le.mp (le_refl |a-b|)] : min 1 a - |a - b| ≤ 1)
          (by linarith [abs_le.mp (le_refl |a-b|)] : min 1 a - |a - b| ≤ b)];
         linarith [min_le_left 1 b, min_le_right 1 b,
             le_min (by linarith [abs_le.mp (le_refl |a-b|)] : min 1 b - |a - b| ≤ 1)
          (by linarith [abs_le.mp (le_refl |a-b|)] : min 1 b - |a - b| ≤ a)]]
    have hmax_le : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
      rw [abs_le]; constructor <;>
        [linarith [le_max_left 0 b, le_max_right 0 b,
            max_le (by linarith [abs_le.mp (le_refl |a-b|)] : 0 ≤ max 0 b + |a - b|)
          (by linarith [abs_le.mp (le_refl |a-b|)] : a ≤ max 0 b + |a - b|)];
         linarith [le_max_left 0 a, le_max_right 0 a,
             max_le (by linarith [abs_le.mp (le_refl |a-b|)] : 0 ≤ max 0 a + |a - b|)
          (by linarith [abs_le.mp (le_refl |a-b|)] : b ≤ max 0 a + |a - b|)]]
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
  unfold psiPolyR
  set readF : ℕ → Fin 3 → ℝ := fun u i =>
    if u = 0 then zRaw i
    else if h : 3 * (u - 1) + i.1 < 3 * (P.nOps - 1) + 1 then
      zSig ⟨3 * (u - 1) + i.1, h⟩
    else 0
  have hrf : ∀ u i, 0 ≤ readF u i ∧ readF u i ≤ 1 := fun u i => by
    dsimp [readF]; split_ifs with h1 h2; exact hzR i; exact hzS _; exact ⟨le_rfl, zero_le_one⟩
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
            have hd := hprod_diff _ _ _ _ (hrf _ 0).1 (hrf _ 0).2 (hrf _ 1).1 (hrf _ 1).2
              (hrf _ 0).1 (hrf _ 0).2 (hrf _ 1).1 (hrf _ 1).2
            linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (2 ^ idx.1) : (0 : ℝ) ≤ _)]
      _ = 2 * ∑ idx ∈ Finset.range (opRelList T).length, ((2 ^ idx : ℕ) : ℝ) := by
            rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  have hdiag : |∑ u : Fin P.nOps, ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) *
      (readF u.1 0 * readF u.1 2 - readF 0 0 * readF 0 2)| ≤
      2 * ∑ u ∈ Finset.range P.nOps, ((2 ^ ((opRelList T).length + u) : ℕ) : ℝ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      ∑ u : Fin P.nOps, _
          ≤ ∑ u : Fin P.nOps, (2 : ℝ) * ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) := by
            refine Finset.sum_le_sum (fun u _ => ?_)
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have hd := hprod_diff _ _ _ _ (hrf _ 0).1 (hrf _ 0).2 (hrf _ 2).1 (hrf _ 2).2
              (hrf _ 0).1 (hrf _ 0).2 (hrf _ 2).1 (hrf _ 2).2
            linarith [mul_le_mul_of_nonneg_left hd
              (Nat.cast_nonneg (2 ^ ((opRelList T).length + u.1)) : (0 : ℝ) ≤ _)]
      _ = 2 * ∑ u ∈ Finset.range P.nOps, ((2 ^ ((opRelList T).length + u) : ℕ) : ℝ) := by
            rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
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
    have hstep1 : ∑ rd : Fin P.mWords × Fin 3, _ ≤
        ∑ rd : Fin P.mWords × Fin 3, (2 : ℝ) *
          ((2 ^ ((opRelList T).length + P.nOps + (3 * rd.1.1 + rd.2.1)) : ℕ) : ℝ) := by
      refine Finset.sum_le_sum (fun rd _ => ?_)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hc := hcol_diff _ _ _ _ _ _ _ _
        (by split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl])
        (by split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl])
        (hrf _ 0).1 (hrf _ 0).2 (hrf _ 1).1 (hrf _ 1).2 (hrf _ 2).1 (hrf _ 2).2
        (hrf _ 0).1 (hrf _ 0).2 (hrf _ 1).1 (hrf _ 1).2 (hrf _ 2).1 (hrf _ 2).2
      rw [show (opRelList T).length + P.nOps + 3 * rd.1.1 + rd.2.1 =
          (opRelList T).length + P.nOps + (3 * rd.1.1 + rd.2.1) from by omega]
      exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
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
          rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc, ← Fintype.sum_prod_type]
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
      ∑ rd : Fin P.mWords × Fin 3, _ ≤ _ := hstep1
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
  have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg _) (hdR 0)
  unfold psiPolyR
  set rF1 : ℕ → Fin 3 → ℝ := fun u i =>
    if u = 0 then zR1 i
    else if h : 3 * (u - 1) + i.1 < 3 * (P.nOps - 1) + 1 then zS1 ⟨3 * (u - 1) + i.1, h⟩ else 0
  set rF2 : ℕ → Fin 3 → ℝ := fun u i =>
    if u = 0 then zR2 i
    else if h : 3 * (u - 1) + i.1 < 3 * (P.nOps - 1) + 1 then zS2 ⟨3 * (u - 1) + i.1, h⟩ else 0
  have hb1 : ∀ u i, 0 ≤ rF1 u i ∧ rF1 u i ≤ 1 := fun u i => by
    dsimp [rF1]; split_ifs; exact hzR1 i; exact hzS1 _; exact ⟨le_rfl, zero_le_one⟩
  have hb2 : ∀ u i, 0 ≤ rF2 u i ∧ rF2 u i ≤ 1 := fun u i => by
    dsimp [rF2]; split_ifs; exact hzR2 i; exact hzS2 _; exact ⟨le_rfl, zero_le_one⟩
  have hdiff : ∀ u i, |rF1 u i - rF2 u i| ≤ δ := fun u i => by
    dsimp [rF1, rF2]; split_ifs; exact hdR i; exact hdS _; simp [hδ_nn]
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
        nlinarith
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
        nlinarith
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
            nlinarith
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
            have hd := hprod_d _ _ _ _ _ _ _ _
              (hb1 _ 0).1 (hb1 _ 0).2 (hb1 _ 1).1 (hb1 _ 1).2
              (hb1 _ 0).1 (hb1 _ 0).2 (hb1 _ 1).1 (hb1 _ 1).2
              (hb2 _ 0).1 (hb2 _ 0).2 (hb2 _ 1).1 (hb2 _ 1).2
              (hb2 _ 0).1 (hb2 _ 0).2 (hb2 _ 1).1 (hb2 _ 1).2
              (hdiff _ 0) (hdiff _ 1) (hdiff _ 0) (hdiff _ 1)
            have h8 : 4 * δ ≤ 8 * δ := by linarith
            nlinarith [Nat.cast_nonneg (2 ^ idx.1) : (0 : ℝ) ≤ _]
      _ = 8 * δ * ∑ idx ∈ Finset.range (opRelList T).length, ((2 ^ idx : ℕ) : ℝ) := by
            rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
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
            have hd := hprod_d _ _ _ _ _ _ _ _
              (hb1 _ 0).1 (hb1 _ 0).2 (hb1 _ 2).1 (hb1 _ 2).2
              (hb1 _ 0).1 (hb1 _ 0).2 (hb1 _ 2).1 (hb1 _ 2).2
              (hb2 _ 0).1 (hb2 _ 0).2 (hb2 _ 2).1 (hb2 _ 2).2
              (hb2 _ 0).1 (hb2 _ 0).2 (hb2 _ 2).1 (hb2 _ 2).2
              (hdiff _ 0) (hdiff _ 2) (hdiff _ 0) (hdiff _ 2)
            nlinarith [Nat.cast_nonneg (2 ^ ((opRelList T).length + u.1)) : (0 : ℝ) ≤ _]
      _ = 8 * δ * ∑ u ∈ Finset.range P.nOps, ((2 ^ ((opRelList T).length + u) : ℕ) : ℝ) := by
            rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  have hcol : |∑ rd : Fin P.mWords × Fin 3,
      let r := rd.1.1; let d := rd.2; let p := colorPairAt j r
      let bEq : ℝ := if p.2 = d then 1 else 0; let cEq : ℝ := if p.1 = d then 1 else 0
      let idx := (opRelList T).length + P.nOps + 3 * r + d.1
      ((2 ^ idx : ℕ) : ℝ) * (bEq * rF1 (wordNameIdx T r) 0 *
        (rF1 (wordNameIdx T r) 1 - rF1 (wordNameIdx T r) 2) - cEq * rF1 0 0 * (rF1 0 1 - rF1 0 2)) -
      ∑ rd : Fin P.mWords × Fin 3,
      let r := rd.1.1; let d := rd.2; let p := colorPairAt j r
      let bEq : ℝ := if p.2 = d then 1 else 0; let cEq : ℝ := if p.1 = d then 1 else 0
      let idx := (opRelList T).length + P.nOps + 3 * r + d.1
      ((2 ^ idx : ℕ) : ℝ) * (bEq * rF2 (wordNameIdx T r) 0 *
        (rF2 (wordNameIdx T r) 1 - rF2 (wordNameIdx T r) 2) - cEq * rF2 0 0 * (rF2 0 1 -
            rF2 0 2))| ≤
      8 * δ * ∑ t ∈ Finset.range (3 * P.mWords),
        ((2 ^ ((opRelList T).length + P.nOps + t) : ℕ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hstep1 : ∑ rd : Fin P.mWords × Fin 3, _ ≤
        ∑ rd : Fin P.mWords × Fin 3, (8 * δ) *
          ((2 ^ ((opRelList T).length + P.nOps + (3 * rd.1.1 + rd.2.1)) : ℕ) : ℝ) := by
      refine Finset.sum_le_sum (fun rd _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hc := hcol_d _ _
        (by split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl])
        (by split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl])
        _ _ _ _ _ _ _ _ _ _ _ _
        (hb1 _ 0).1 (hb1 _ 0).2 (hb1 _ 1).1 (hb1 _ 1).2 (hb1 _ 2).1 (hb1 _ 2).2
        (hb1 _ 0).1 (hb1 _ 0).2 (hb1 _ 1).1 (hb1 _ 1).2 (hb1 _ 2).1 (hb1 _ 2).2
        (hb2 _ 0).1 (hb2 _ 0).2 (hb2 _ 1).1 (hb2 _ 1).2 (hb2 _ 2).1 (hb2 _ 2).2
        (hb2 _ 0).1 (hb2 _ 0).2 (hb2 _ 1).1 (hb2 _ 1).2 (hb2 _ 2).1 (hb2 _ 2).2
        (hdiff _ 0) (hdiff _ 1) (hdiff _ 2) (hdiff _ 0) (hdiff _ 1) (hdiff _ 2)
      rw [show (opRelList T).length + P.nOps + 3 * rd.1.1 + rd.2.1 =
          (opRelList T).length + P.nOps + (3 * rd.1.1 + rd.2.1) from by omega]
      exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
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
          rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc, ← Fintype.sum_prod_type]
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
      ∑ rd : Fin P.mWords × Fin 3, _ ≤ _ := hstep1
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
  have hA := abs_add_le
    ((_ - _) + (_ - _) + (_ - _)) (_ - _)
  have hB := abs_add_le ((_ - _) + (_ - _)) (_ - _)
  have hC := abs_add_le (_ - _) (_ - _)
  calc
    |_ + _ + _ + _| ≤ _ := hA
    _ ≤ |_ + _| + |_ - _| + |_ - _| := by linarith [hB]
    _ ≤ |_ - _| + |_ - _| + |_ - _| + |_ - _| := by linarith [hC]
    _ ≤ 4 * (P.mWords : ℝ) * δ +
          8 * δ * ∑ idx ∈ Finset.range (opRelList T).length, ((2 ^ idx : ℕ) : ℝ) +
          8 * δ * ∑ u ∈ Finset.range P.nOps, ((2 ^ ((opRelList T).length + u) : ℕ) : ℝ) +
          8 * δ * ∑ t ∈ Finset.range (3 * P.mWords),
            ((2 ^ ((opRelList T).length + P.nOps + t) : ℕ) : ℝ) := by linarith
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
  rw [hmax, hd, sub_self]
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
  · subst hq; simp [dU_R]
  · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    have hzero : ∑ x : Fin q, (p x - 1 / (q : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, hp, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_one_div, div_self hqR.ne', sub_self]
    have hsdiff : ∑ x ∈ Sᶜ, (p x - 1 / (q : ℝ)) + ∑ x ∈ S, (p x - 1 / (q : ℝ)) = 0 := by
      rw [Finset.sum_sdiff (Finset.subset_univ S), hzero]
    have hneg : ∑ x ∈ S, (p x - 1 / (q : ℝ)) = ∑ x ∈ Sᶜ, -(p x - 1 / (q : ℝ)) := by
      rw [Finset.sum_neg_distrib]; linarith
    have hle1 : ∑ x ∈ S, (p x - 1 / (q : ℝ)) ≤ ∑ x ∈ S, |p x - 1 / (q : ℝ)| :=
      Finset.sum_le_sum (fun x _ => le_abs_self _)
    have hle2 : ∑ x ∈ Sᶜ, -(p x - 1 / (q : ℝ)) ≤ ∑ x ∈ Sᶜ, |p x - 1 / (q : ℝ)| :=
      Finset.sum_le_sum (fun x _ => neg_le_abs _)
    have htot : ∑ x ∈ Sᶜ, |p x - 1 / (q : ℝ)| + ∑ x ∈ S, |p x - 1 / (q : ℝ)| =
        ∑ x : Fin q, |p x - 1 / (q : ℝ)| :=
      Finset.sum_sdiff (Finset.subset_univ S)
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
      refine (Finset.sup_lt_iff (by omega)).mpr (fun x _ => ?_)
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
    simp_all [le_rfl]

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

private lemma list_find?_eq_none {α : Type*} (l : List α) (p : α → Bool)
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

private lemma list_range_filter_len_eq_fin_card (q : ℕ) (p : ℕ → Bool) :
    ((List.range q).filter p).length =
      (Finset.univ.filter (fun t : Fin q => p t.1)).card := by
  have hsum : ∀ n : ℕ, ((List.range n).filter p).length = ∑ t : Fin n, if p t.1 then 1 else 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih, Fin.sum_univ_castSucc]
      have htail : ([k].filter p).length = if p k then 1 else 0 := by cases p k <;> simp
      rw [htail]
      rfl
  rw [hsum q, Finset.card_filter]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  cases p t.1 <;> simp

private lemma list_filter_inter_len_ge {α : Type*} (l : List α) (p1 p2 : α → Bool) :
    (l.filter p1).length + (l.filter p2).length ≤
      (l.filter (fun x => p1 x && p2 x)).length + l.length := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    cases h1 : p1 a
    · cases h2 : p2 a
      · simp only [List.filter_cons, h1, h2, Bool.and_false, ↓reduceIte]
        omega
      · simp only [List.filter_cons, h1, h2, Bool.false_and, ↓reduceIte, List.length_cons]
        omega
    · cases h2 : p2 a
      · simp only [List.filter_cons, h1, h2, Bool.and_false, ↓reduceIte, List.length_cons]
        omega
      · simp only [List.filter_cons, h1, h2, Bool.and_self, ↓reduceIte, List.length_cons]
        omega

private lemma affineMarker_bijective_pow2 (k j γ : ℕ) :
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
        have hmul : 2 * (2 ^ m) ∣ 2 * ((2 * j + 1) * d') := by
          simpa [pow_succ', mul_assoc] using hd
        exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hmul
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
        rw [Int.natAbs_mul]; simp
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
    refine List.any_iff_exists.mpr ⟨γ0 % q, List.mem_range.mpr (Nat.mod_lt γ0 hq_pos), ?_⟩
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
    obtain ⟨γ', _, hγ'_match⟩ := List.any_iff_exists.mp hp_j'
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
            · simp [List.filter_cons, h1, h2, ih']
            · simp [List.filter_cons, h1, h2]; omega
            · exfalso
              have htrue := himp a List.mem_cons_self h1
              rw [h2] at htrue; cases htrue
            · simp [List.filter_cons, h1, h2, ih']
        refine hlen_le _ _ _ (fun t _ ht => ?_)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
        exact ht.1.trans ht.2.symm
      have hcard := list_range_filter_len_eq_fin_card q
        (fun t => decide (affineMarker q j0 γ0 t = affineMarker q j' γ' t))
      have hcard_eq : (Finset.univ.filter (fun t : Fin q =>
          decide (affineMarker q j0 γ0 t.1 = affineMarker q j' γ' t.1) = true)).card =
          (Finset.univ.filter (fun t : Fin q =>
            affineMarker q j0 γ0 t.1 = affineMarker q j' γ' t.1)).card := by
        congr 1; ext t; simp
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
    let p_A : Fin P.lSig → Fin P.q → ℝ := fun ℓ x =>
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
  classical
  intro hq_pos p_main p_A p_raw p_C probDisagree zRaw zC
  -- First, basic nonnegativity and bounds for `V_R`, `F_R`, and `E_ℓ`:
  have hp_main : IsProbDist p_main := margLeft_isProbDist hμ
  have hp_A : ∀ ℓ, IsProbDist (p_A ℓ) := fun ℓ => by
    refine ⟨fun x => Finset.sum_nonneg (fun m _ => by split_ifs <;> [exact hp_main.1 m; exact
        le_rfl]),
      ?_⟩
    change ∑ x : Fin P.q, ∑ m : Fin P.M0, (if mainSig P m.1 ℓ = x then p_main m else 0) = 1
    rw [Finset.sum_comm]
    simp [hp_main.2]
  have hp_raw : ∀ s, IsProbDist (p_raw s) := fun s => by
    refine ⟨fun x => Finset.sum_nonneg (fun m _ => by split_ifs <;> [exact hp_main.1 m; exact
        le_rfl]),
      ?_⟩
    change ∑ x : Fin P.q, ∑ m : Fin P.M0, (if mainRaw P m.1 s = x then p_main m else 0) = 1
    rw [Finset.sum_comm]
    simp [hp_main.2]
  have hp_C : ∀ ℓ, IsProbDist (p_C ℓ) := fun ℓ => by
    refine ⟨fun x => Finset.sum_nonneg (fun mc _ => by split_ifs <;> [exact hμ.1 mc; exact le_rfl]),
      ?_⟩
    change ∑ x : Fin P.q, ∑ mc, (if mc.2 ℓ = x then μ mc else 0) = 1
    rw [Finset.sum_comm]
    simp [hμ.2]
  have hE_nonneg : ∀ (ν : Fin P.M0 × (Fin P.lSig → Fin P.q) → ℝ) (hν : IsProbDist ν)
      (ℓ : Fin P.lSig),
      let pm := margLeft ν
      let qA : Fin P.q → ℝ := fun x => ∑ m : Fin P.M0, if mainSig P m.1 ℓ = x then pm m else 0
      let qC : Fin P.q → ℝ := fun x => ∑ mc, if mc.2 ℓ = x then ν mc else 0
      let pr : ℝ := ∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν mc else 0
      0 ≤ pr + V_R hq_pos qC - V_R hq_pos qA := by
    intro ν hν ℓ pm qA qC pr
    have hpm := margLeft_isProbDist hν
    have hqA : IsProbDist qA := ⟨fun x => Finset.sum_nonneg (fun m _ => by
      split_ifs <;> [exact hpm.1 m; exact le_rfl]), by
      dsimp [qA]; rw [Finset.sum_comm]; simp [hpm.2]⟩
    have hqC : IsProbDist qC := ⟨fun x => Finset.sum_nonneg (fun mc _ => by
      split_ifs <;> [exact hν.1 mc; exact le_rfl]), by
      dsimp [qC]; rw [Finset.sum_comm]; simp [hν.2]⟩
    let γ : Fin P.q × Fin P.q → ℝ := fun ab =>
      ∑ mc, if mainSig P mc.1.1 ℓ = ab.1 ∧ mc.2 ℓ = ab.2 then ν mc else 0
    have hγ : IsProbDist γ := ⟨fun ab => Finset.sum_nonneg (fun mc _ => by
        split_ifs <;> [exact hν.1 mc; exact le_rfl]), by
      dsimp [γ]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have hs : ∀ mc : Fin P.M0 × (Fin P.lSig → Fin P.q),
          ∑ a : Fin P.q, ∑ b : Fin P.q,
            (if mainSig P mc.1.1 ℓ = a ∧ mc.2 ℓ = b then ν mc else 0) = ν mc := by
        intro mc
        simp [Finset.sum_ite_eq']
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
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte])
      · simp [hma]
    have hmR : margRight γ = qC := by
      ext b
      dsimp [margRight, γ, qC]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun mc _ => ?_)
      by_cases hcb : mc.2 ℓ = b
      · simp [hcb]
      · simp [hcb]
    have hpr_eq : ∑ ab : Fin P.q × Fin P.q, (if ab.1 ≠ ab.2 then γ ab else 0) = pr := by
      dsimp [γ, pr]
      rw [Fintype.sum_prod_type]
      calc
        ∑ a : Fin P.q, ∑ b : Fin P.q, (if a ≠ b then ∑ mc,
            (if mainSig P mc.1.1 ℓ = a ∧ mc.2 ℓ = b then ν mc else 0) else 0)
            = ∑ mc, ∑ a : Fin P.q, ∑ b : Fin P.q, (if a ≠ b then
                (if mainSig P mc.1.1 ℓ = a ∧ mc.2 ℓ = b then ν mc else 0) else 0) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun _ _ => ?_)
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun mc _ => Finset.sum_congr rfl (fun _ _ => by
                split_ifs <;> simp))
        _ = ∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν mc else 0 := by
              refine Finset.sum_congr rfl (fun mc _ => ?_)
              by_cases hne : mainSig P mc.1.1 ℓ ≠ mc.2 ℓ
              · simp [hne]
              · simp [hne]
    have htv := tvDist_marginal_le_prob_ne hγ
    rw [hmL, hmR, hpr_eq] at htv
    have hlip := V_R_lip hq_pos hqA hqC
    rw [abs_le] at hlip
    linarith
  -- Define RHS as a functional on arbitrary probability distributions `ν`:
  let rhsFn : (Fin P.M0 × (Fin P.lSig → Fin P.q) → ℝ) → ℝ := fun ν =>
    let pm := margLeft ν
    let qraw : Fin 4 → Fin P.q → ℝ := fun s x => ∑ m : Fin P.M0, if mainRaw P m.1 s =
        x then pm m else 0
    let qC : Fin P.lSig → Fin P.q → ℝ := fun ℓ x => ∑ mc, if mc.2 ℓ = x then ν mc else 0
    let pr : Fin P.lSig → ℝ := fun ℓ => ∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν mc else 0
    let zr : Fin 3 → ℝ := fun i => F_R (qraw ⟨i.1, by omega⟩)
    let zc : Fin (3 * (P.nOps - 1) + 1) → ℝ := fun ℓ =>
      F_R (qC ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)
    (P.B : ℝ) + ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
      (pr ℓ + V_R hq_pos (qC ℓ) - V_R hq_pos (qraw (sigRawSlot P ℓ))) +
      (P.eps : ℝ) * psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j0 zr zc
  -- Step 1: Show `0 ≤ rhsFn ν` for EVERY `ν` (`IsProbDist`), AND prove TV-Lipschitz of `rhsFn`!
  have hrhs_pos : ∀ ν, IsProbDist ν → 0 ≤ rhsFn ν := by
    intro ν hν
    dsimp [rhsFn]
    set pm := margLeft ν
    have hpm := margLeft_isProbDist hν
    have hqr : ∀ s, IsProbDist (fun x => ∑ m : Fin P.M0, if mainRaw P m.1 s = x then pm m else 0) :=
      fun s => ⟨fun _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> [exact hpm.1 _; exact
          le_rfl]),
        by rw [Finset.sum_comm]; simp [hpm.2]⟩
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
              unfold CompilerParams.Sa; rw [Fin.sum_univ_eq_sum_range]; push_cast; rfl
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
      linarith [abs_le.mp heps_bd]
    have hB_eq : (P.B : ℝ) = 100 * ((P.Sa : ℝ) + (P.K : ℝ) + 1) := by
      unfold CompilerParams.B; push_cast; rfl
    have hSa_nn : (0 : ℝ) ≤ P.Sa := Nat.cast_nonneg _
    have hK_nn : (0 : ℝ) ≤ P.K := Nat.cast_nonneg _
    linarith
  -- Wait: first complete Lipschitz bound + uniform contact lemmas!
  -- Actually let's check TV-Lipschitz bound of `rhsFn`:
  have hrhs_lip : ∀ ν₁ ν₂ : Fin P.M0 × (Fin P.lSig → Fin P.q) → ℝ,
      IsProbDist ν₁ → IsProbDist ν₂ →
      |rhsFn ν₁ - rhsFn ν₂| ≤ (3 * (P.Sa : ℝ) + 32 * (P.eps : ℝ) * (P.K : ℝ)) * tvDist ν₁ ν₂ := by
    intro ν₁ ν₂ hν₁ hν₂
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
        (fun x => ∑ m, if mainRaw P m.1 s = x then margLeft ν₂ m else 0) ≤ tvDist ν₁ ν₂ := by
      intro s
      exact le_trans (tvDist_pushforward_le hpm₁.1 hpm₂.1 (fun m => mainRaw P m.1 s)) htv_pm
    have htv_C : ∀ ℓ : Fin P.lSig, tvDist
        (fun x => ∑ mc, if mc.2 ℓ = x then ν₁ mc else 0)
        (fun x => ∑ mc, if mc.2 ℓ = x then ν₂ mc else 0) ≤ tvDist ν₁ ν₂ :=
      fun ℓ => tvDist_pushforward_le hν₁.1 hν₂.1 (fun mc => mc.2 ℓ)
    have hpr_diff : ∀ ℓ : Fin P.lSig,
        |(∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₁ mc else 0) -
          (∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₂ mc else 0)| ≤ tvDist ν₁ ν₂ := by
      intro ℓ
      let S := Finset.univ.filter (fun mc : Fin P.M0 × (Fin P.lSig → Fin P.q) =>
        mainSig P mc.1.1 ℓ ≠ mc.2 ℓ)
      let f : Fin P.M0 × (Fin P.lSig → Fin P.q) → Bool := fun mc =>
        decide (mainSig P mc.1.1 ℓ ≠ mc.2 ℓ)
      have hpf := tvDist_pushforward_le hν₁.1 hν₂.1 f
      have htrue1 : (∑ mc, if f mc = true then ν₁ mc else 0) =
          ∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₁ mc else 0 := by
        refine Finset.sum_congr rfl (fun mc _ => by simp [f])
      have htrue2 : (∑ mc, if f mc = true then ν₂ mc else 0) =
          ∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν₂ mc else 0 := by
        refine Finset.sum_congr rfl (fun mc _ => by simp [f])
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
      rw [Fintype.sum_bool, htrue1, htrue2, hfalse1, hfalse2] at hpf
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
    dsimp [rhsFn]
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
        ∑ ℓ : Fin P.lSig, _ ≤ ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * (3 * tvDist ν₁ ν₂) := by
          refine Finset.sum_le_sum (fun ℓ _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hv1 := le_trans (V_R_lip hq_pos (hqc1 ℓ) (hqc2 ℓ)) (htv_C ℓ)
          have hv2 := le_trans (V_R_lip hq_pos (hqr1 (sigRawSlot P ℓ)) (hqr2 (sigRawSlot P ℓ)))
            (htv_raw (sigRawSlot P ℓ))
          have hd3 := hpr_diff ℓ
          have hsub : ∀ x1 y1 z1 x2 y2 z2 : ℝ, (x1 + y1 - z1) - (x2 + y2 - z2) =
              (x1 - x2) + (y1 - y2) - (z1 - z2) := fun _ _ _ _ _ _ => by ring
          rw [hsub]
          have htri := abs_sub ((_ - _) + (_ - _)) (_ - _)
          have htri2 := abs_add_le (_ - _) (_ - _)
          linarith
        _ = 3 * (P.Sa : ℝ) * tvDist ν₁ ν₂ := by
          rw [← Finset.sum_mul]
          have hSa_eq : (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ)) = (P.Sa : ℝ) := by
            unfold CompilerParams.Sa; rw [Fin.sum_univ_eq_sum_range]; push_cast; rfl
          rw [hSa_eq]; ring
    have heps_d : |(P.eps : ℝ) * _ - (P.eps : ℝ) * _| ≤ 32 * (P.eps : ℝ) * (P.K : ℝ) *
        tvDist ν₁ ν₂ := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Rat.cast_nonneg.mpr P.eps_pos.le)]
      have hm1 := mul_le_mul_of_nonneg_left hpsi_d (Rat.cast_nonneg.mpr P.eps_pos.le)
      linarith
    have hsplit : ((P.B : ℝ) + _ + (P.eps : ℝ) * _) - ((P.B : ℝ) + _ + (P.eps : ℝ) * _) =
        (_ - _) + ((P.eps : ℝ) * _ - (P.eps : ℝ) * _) := by ring
    rw [hsplit]
    exact le_trans (abs_add_le _ _) (by linarith)
  have hpeel : ∀ (ν₁ : Fin P.M0 × (Fin P.lSig → Fin P.q) → ℝ), IsProbDist ν₁ →
      ∀ u H : ℝ, (∀ mc, u * ν₁ mc ≤ μ mc) →
      3 * (P.Sa : ℝ) + 32 * (P.eps : ℝ) * (P.K : ℝ) ≤ H → H ≤ rhsFn ν₁ →
      mainBayesLoss T P qIdx p_main ≤ u * H →
      mainBayesLoss T P qIdx p_main ≤ rhsFn μ := by
    intro ν₁ hν₁ u H hsub hH_lip hcontact hmbl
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
    have hlip := hrhs_lip μ ν₁ hμ hν₁
    have hdiff : rhsFn ν₁ - rhsFn μ ≤ |rhsFn μ - rhsFn ν₁| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have hmul1 : (3 * (P.Sa : ℝ) + 32 * (P.eps : ℝ) * (P.K : ℝ)) * tvDist μ ν₁ ≤
        H * tvDist μ ν₁ :=
      mul_le_mul_of_nonneg_right hH_lip htv_nn
    have hH_nn : 0 ≤ H := by
      have hSa_nn : (0 : ℝ) ≤ P.Sa := Nat.cast_nonneg _
      have heps_nn : (0 : ℝ) ≤ P.eps := Rat.cast_nonneg.mpr P.eps_pos.le
      have hK_nn : (0 : ℝ) ≤ P.K := Nat.cast_nonneg _
      linarith
    have hmul2 : H * tvDist μ ν₁ ≤ H * (1 - u) := mul_le_mul_of_nonneg_left htv_le hH_nn
    linarith
  have hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0
    exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
  have heps_lt_one : (P.eps : ℝ) * (P.K : ℝ) < 1 := by exact_mod_cast P.eps_mul_K_lt_one
  have heps_nn : (0 : ℝ) ≤ P.eps := Rat.cast_nonneg.mpr P.eps_pos.le
  have hq32R : (32 : ℝ) ≤ P.q := by exact_mod_cast P.q_ge_32
  have hq_even : 2 ∣ P.q := by
    unfold CompilerParams.q
    have hk := P.five_le_kPow
    have hk1 : P.kPow = (P.kPow - 1) + 1 := by omega
    rw [hk1, pow_succ]
    exact ⟨2 ^ (P.kPow - 1), by ring⟩
  have hq_half : 9 ^ P.mWords ≤ P.q / 2 := by
    have h29 := P.q_ge_two_nine
    omega
  change mainBayesLoss T P qIdx p_main ≤ rhsFn μ
  by_cases hq_lt : qIdx.1 < P.M0 * P.M0
  · set m1 := qIdx.1 / P.M0
    set m2 := qIdx.1 % P.M0
    by_cases hpair : m1 ≠ m2 ∧ (∀ r : Fin 4, mainRaw P m1 r = mainRaw P m2 r)
    · let m1Fin : Fin P.M0 := ⟨m1, Nat.div_lt_of_lt_mul hq_lt⟩
      let m2Fin : Fin P.M0 := ⟨m2, Nat.mod_lt _ hM0_pos⟩
      have hm_ne : m1Fin ≠ m2Fin := fun h => hpair.1 (congrArg Fin.val h)
      let H : ℝ := (pairHeightQ P m1 m2 : ℝ)
      let a0 : Fin P.q := ⟨0, hq_pos⟩
      let a1 : Fin P.q := ⟨1, lt_of_lt_of_le (by norm_num) P.q_ge_32⟩
      have hmbl0 : mainBayesLoss T P qIdx p_main ≤ 2 * H * p_main m1Fin := by
        refine le_trans (Finset.inf'_le _ (Finset.mem_univ a0)) ?_
        have hcost : ∀ m : Fin P.M0,
            p_main m * (mainQuestionCostQ T P m.1 qIdx.1 a0.1 : ℝ) =
              if m = m1Fin then 2 * H * p_main m1Fin else 0 := by
          intro m
          unfold mainQuestionCostQ
          simp only [hq_lt, ↓reduceIte, hpair]
          by_cases hm1 : m = m1Fin
          · subst hm1
            simp only [a0, m1Fin, ↓reduceIte, and_self, true_or, Rat.cast_mul, Rat.cast_ofNat]
            dsimp [H]; ring
          · have hne : m.1 ≠ m1 := fun h => hm1 (Fin.ext h)
            have hfalse : ¬ ((a0.1 = 0 ∧ m.1 = m1) ∨ (0 < a0.1 ∧ m.1 = m2)) := by
              simp [a0, hne]
            simp [hfalse]
        simp_rw [hcost]
        simp
      have hmbl1 : mainBayesLoss T P qIdx p_main ≤ 2 * H * p_main m2Fin := by
        refine le_trans (Finset.inf'_le _ (Finset.mem_univ a1)) ?_
        have hcost : ∀ m : Fin P.M0,
            p_main m * (mainQuestionCostQ T P m.1 qIdx.1 a1.1 : ℝ) =
              if m = m2Fin then 2 * H * p_main m2Fin else 0 := by
          intro m
          unfold mainQuestionCostQ
          simp only [hq_lt, ↓reduceIte, hpair]
          by_cases hm2 : m = m2Fin
          · subst hm2
            have ha1 : (0 : ℕ) < a1.1 := by dsimp [a1]; omega
            simp only [m2Fin, ha1, and_self, or_true, ↓reduceIte, Rat.cast_mul, Rat.cast_ofNat]
            dsimp [H]; ring
          · have hne : m.1 ≠ m2 := fun h => hm2 (Fin.ext h)
            have ha10 : a1.1 ≠ 0 := by dsimp [a1]; omega
            have hfalse : ¬ ((a1.1 = 0 ∧ m.1 = m1) ∨ (0 < a1.1 ∧ m.1 = m2)) := by
              simp [ha10, hne]
            simp [hfalse]
        simp_rw [hcost]
        simp
      let p1 : ℝ := p_main m1Fin
      let p2 : ℝ := p_main m2Fin
      let u : ℝ := 2 * min p1 p2
      have hmbl_u : mainBayesLoss T P qIdx p_main ≤ u * H := by
        dsimp [u]
        by_cases hle : p1 ≤ p2
        · rw [min_eq_left hle]
          calc
            mainBayesLoss T P qIdx p_main ≤ 2 * H * p1 := hmbl0
            _ = 2 * p1 * H := by ring
        · have hle2 : p2 ≤ p1 := le_of_not_ge hle
          rw [min_eq_right hle2]
          calc
            mainBayesLoss T P qIdx p_main ≤ 2 * H * p2 := hmbl1
            _ = 2 * p2 * H := by ring
      by_cases hu0 : u = 0
      · have hmbl_le0 : mainBayesLoss T P qIdx p_main ≤ 0 := by
          simpa [hu0] using hmbl_u
        exact le_trans hmbl_le0 (hrhs_pos μ hμ)
      · have hp1_nn : 0 ≤ p1 := hp_main.1 m1Fin
        have hp2_nn : 0 ≤ p2 := hp_main.1 m2Fin
        have hu_pos : 0 < u := by
          dsimp [u] at hu0 ⊢
          have hmin_nn : 0 ≤ min p1 p2 := le_min hp1_nn hp2_nn
          have hmin_ne : min p1 p2 ≠ 0 := fun h => hu0 (by rw [h, mul_zero])
          exact mul_pos (by norm_num) (lt_of_le_of_ne hmin_nn hmin_ne.symm)
        have hp1_pos : 0 < p1 := lt_of_lt_of_le (by
          dsimp [u] at hu_pos; exact lt_of_lt_of_le (by linarith) (min_le_left p1 p2))
          (le_rfl)
        have hp2_pos : 0 < p2 := lt_of_lt_of_le (by
          dsimp [u] at hu_pos; exact lt_of_lt_of_le (by linarith) (min_le_right p1 p2))
          (le_rfl)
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
            rw [hp1_eq]
            field_simp [hp1_pos.ne']
          · by_cases hm2 : m = m2Fin
            · subst hm2
              simp only [ν₁, hm1, ↓reduceIte, ← Finset.mul_sum]
              have hp2_eq : (∑ c, μ (m2Fin, c)) = p2 := rfl
              rw [hp2_eq]
              field_simp [hp2_pos.ne']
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
            simp_rw [hsplit_ite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
              ↓reduceIte]
            norm_num
        have hsub : ∀ mc, u * ν₁ mc ≤ μ mc := by
          intro mc
          dsimp [ν₁]
          split_ifs with hm1 hm2
          · rw [← mul_assoc]
            have hle1 : u * (1 / (2 * p1)) ≤ 1 := by
              dsimp [u]
              have hdiv : min p1 p2 / p1 ≤ 1 := (div_le_one hp1_pos).mpr (min_le_left _ _)
              calc
                2 * min p1 p2 * (1 / (2 * p1)) = min p1 p2 / p1 := by
                    field_simp [hp1_pos.ne']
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
                2 * min p1 p2 * (1 / (2 * p2)) = min p1 p2 / p2 := by
                    field_simp [hp2_pos.ne']
                _ ≤ 1 := hdiv
            calc
              u * (1 / (2 * p2)) * μ (m2Fin, mc.2) ≤ 1 * μ (m2Fin, mc.2) :=
                mul_le_mul_of_nonneg_right hle1 (hμ.1 _)
              _ = μ mc := by rw [one_mul, ← hm2]
          · rw [mul_zero]; exact hμ.1 mc
        have hH_lip : 3 * (P.Sa : ℝ) + 32 * (P.eps : ℝ) * (P.K : ℝ) ≤ H := by
          have hB_le : (P.B : ℝ) ≤ H := by
            dsimp [H]; unfold pairHeightQ; push_cast
            have hsum_nn : 0 ≤ ∑ ℓ : Fin P.lSig,
                (if mainSig P m1 ℓ = mainSig P m2 ℓ then (0 : ℝ) else (P.aSig ℓ.1 : ℝ)) :=
              Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
            linarith
          have hB_eq : (P.B : ℝ) = 100 * ((P.Sa : ℝ) + (P.K : ℝ) + 1) := by
            unfold CompilerParams.B; push_cast; rfl
          have hSa_nn : (0 : ℝ) ≤ P.Sa := Nat.cast_nonneg _
          have hK_nn : (0 : ℝ) ≤ P.K := Nat.cast_nonneg _
          linarith
        have hcontact : H ≤ rhsFn ν₁ := by
          dsimp [rhsFn]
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
              fun x : Fin P.q => if x = mainRaw P m1 s then 1 else 0 := by
            intro s
            ext x
            dsimp [qraw₁]
            simp_rw [hpm₁_val]
            have h1 : ∀ m : Fin P.M0,
                (if mainRaw P m.1 s = x then
                  (if m = m1Fin then (1 / 2 : ℝ) else if m = m2Fin then 1 / 2 else 0) else 0) =
                (if m = m1Fin then (if mainRaw P m1 s = x then 1 / 2 else 0) else 0) +
                (if m = m2Fin then (if mainRaw P m2 s = x then 1 / 2 else 0) else 0) := by
              intro m
              by_cases hm1 : m = m1Fin
              · subst hm1; simp [hm_ne, m1Fin]
              · by_cases hm2 : m = m2Fin
                · subst hm2; simp [hm1, m2Fin]
                · simp [hm1, hm2]
            simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [← hpair.2 s]
            by_cases hx : x = mainRaw P m1 s
            · subst hx; simp; norm_num
            · have hne : mainRaw P m1 s ≠ x := Ne.symm hx
              simp [hx, hne]
          have hVraw₁_zero : ∀ s : Fin 4, V_R hq_pos (qraw₁ s) = 0 := fun s => by
            rw [hqraw₁_dirac s]
            exact V_R_dirac hq_pos (le_trans (by norm_num) P.q_ge_32) _
          have hzr₁_zero : ∀ i : Fin 3, zr₁ i = 0 := fun i => by
            dsimp [zr₁]; rw [hqraw₁_dirac]
            exact F_R_dirac (le_trans (by norm_num) P.q_ge_32) _
          have hqc₁_prob : ∀ ℓ : Fin P.lSig, IsProbDist (qC₁ ℓ) := fun ℓ =>
            ⟨fun _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> [exact hν₁.1 _; exact le_rfl]),
              by dsimp [qC₁]; rw [Finset.sum_comm]; simp [hν₁.2]⟩
          have hqraw₁_prob : ∀ s : Fin 4, IsProbDist (qraw₁ s) := fun s =>
            ⟨fun _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> [exact hpm₁.1 _; exact
                le_rfl]),
              by dsimp [qraw₁]; rw [Finset.sum_comm]; simp [hpm₁.2]⟩
          have hE₁_ge : ∀ ℓ : Fin P.lSig,
              (if mainSig P m1 ℓ = mainSig P m2 ℓ then (0 : ℝ) else 1 / 2) ≤
                pr₁ ℓ + V_R hq_pos (qC₁ ℓ) - V_R hq_pos (qraw₁ (sigRawSlot P ℓ)) := by
            intro ℓ
            rw [hVraw₁_zero, sub_zero]
            by_cases hsig : mainSig P m1 ℓ = mainSig P m2 ℓ
            · simp only [hsig, ↓reduceIte]
              have hqA_dirac : (fun x : Fin P.q =>
                  ∑ m : Fin P.M0, if mainSig P m.1 ℓ = x then pm₁ m else 0) =
                  fun x => if x = mainSig P m1 ℓ then 1 else 0 := by
                ext x
                simp_rw [hpm₁_val]
                have h1 : ∀ m : Fin P.M0,
                    (if mainSig P m.1 ℓ = x then
                      (if m = m1Fin then (1 / 2 : ℝ) else if m = m2Fin then 1 / 2 else 0) else 0) =
                    (if m = m1Fin then (if mainSig P m1 ℓ = x then 1 / 2 else 0) else 0) +
                    (if m = m2Fin then (if mainSig P m2 ℓ = x then 1 / 2 else 0) else 0) := by
                  intro m
                  by_cases hm1 : m = m1Fin
                  · subst hm1; simp [hm_ne, m1Fin]
                  · by_cases hm2 : m = m2Fin
                    · subst hm2; simp [hm1, m2Fin]
                    · simp [hm1, hm2]
                simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                    ↓reduceIte]
                rw [← hsig]
                by_cases hx : x = mainSig P m1 ℓ
                · subst hx; simp; norm_num
                · have hne : mainSig P m1 ℓ ≠ x := Ne.symm hx
                  simp [hx, hne]
              have hEn := hE_nonneg ν₁ hν₁ ℓ
              have hVA0 : V_R hq_pos (fun x : Fin P.q =>
                  ∑ m : Fin P.M0, if mainSig P m.1 ℓ = x then pm₁ m else 0) = 0 := by
                rw [hqA_dirac]; exact V_R_dirac hq_pos (le_trans (by norm_num) P.q_ge_32) _
              dsimp at hEn
              rw [hVA0, sub_zero] at hEn
              exact hEn
            · simp only [hsig, ↓reduceIte]
              set s1 := mainSig P m1 ℓ
              set s2 := mainSig P m2 ℓ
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
                intro x
                dsimp [qC₁, q1, q2]
                rw [Fintype.sum_prod_type]
                have hsplit_m : ∀ m : Fin P.M0,
                    (∑ c, if c ℓ = x then ν₁ (m, c) else 0) =
                    (if m = m1Fin then ∑ c, if c ℓ = x then ν₁ (m1Fin, c) else 0 else 0) +
                    (if m = m2Fin then ∑ c, if c ℓ = x then ν₁ (m2Fin, c) else 0 else 0) := by
                  intro m
                  by_cases hm1 : m = m1Fin
                  · subst hm1; simp [hm_ne]
                  · by_cases hm2 : m = m2Fin
                    · subst hm2; simp [hm1]
                    · simp [hm1, hm2, ν₁]
                simp_rw [hsplit_m, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                  ↓reduceIte]
              have hpr_eq : pr₁ ℓ = 1 - q1 s1 - q2 s2 := by
                dsimp [pr₁]
                rw [Fintype.sum_prod_type]
                have hsplit_m : ∀ m : Fin P.M0,
                    (∑ c, if mainSig P m.1 ℓ ≠ c ℓ then ν₁ (m, c) else 0) =
                    (if m = m1Fin then ∑ c, if s1 ≠ c ℓ then ν₁ (m1Fin, c) else 0 else 0) +
                    (if m = m2Fin then ∑ c, if s2 ≠ c ℓ then ν₁ (m2Fin, c) else 0 else 0) := by
                  intro m
                  by_cases hm1 : m = m1Fin
                  · subst hm1; simp [hm_ne, s1, m1Fin]
                  · by_cases hm2 : m = m2Fin
                    · subst hm2; simp [hm1, s2, m2Fin]
                    · simp [hm1, hm2, ν₁]
                simp_rw [hsplit_m, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                  ↓reduceIte]
                have h1 : (∑ c, if s1 ≠ c ℓ then ν₁ (m1Fin, c) else 0) = 1 / 2 - q1 s1 := by
                  have hs : ∑ c, ((if s1 ≠ c ℓ then ν₁ (m1Fin, c) else 0) +
                      (if c ℓ = s1 then ν₁ (m1Fin, c) else 0)) = 1 / 2 := by
                    have hsum_c : ∑ c, ν₁ (m1Fin, c) = 1 / 2 := by simpa using hν₁_sum_m m1Fin
                    rw [← hsum_c]
                    refine Finset.sum_congr rfl (fun c _ => ?_)
                    by_cases hc : c ℓ = s1 <;> simp [hc, Ne.symm]
                  rw [Finset.sum_add_distrib] at hs
                  dsimp [q1]
                  linarith
                have h2 : (∑ c, if s2 ≠ c ℓ then ν₁ (m2Fin, c) else 0) = 1 / 2 - q2 s2 := by
                  have hs : ∑ c, ((if s2 ≠ c ℓ then ν₁ (m2Fin, c) else 0) +
                      (if c ℓ = s2 then ν₁ (m2Fin, c) else 0)) = 1 / 2 := by
                    have hsum_c : ∑ c, ν₁ (m2Fin, c) = 1 / 2 := by simpa using hν₁_sum_m m2Fin
                    rw [← hsum_c]
                    refine Finset.sum_congr rfl (fun c _ => ?_)
                    by_cases hc : c ℓ = s2 <;> simp [hc, Ne.symm]
                  rw [Finset.sum_add_distrib] at hs
                  dsimp [q2]
                  linarith
                rw [h1, h2]; ring
              unfold V_R
              refine le_min ?_ ?_
              · have hne : (Finset.univ : Finset (Fin P.q)).Nonempty := fin_univ_nonempty hq_pos
                obtain ⟨x0, _, hx0⟩ := Finset.exists_mem_eq_sup' hne (qC₁ ℓ)
                rw [hx0, hqC_eq x0, hpr_eq]
                have hq1_le : ∀ S : Finset (Fin P.q), ∑ x ∈ S, q1 x ≤ 1 / 2 := fun S => by
                  calc
                    ∑ x ∈ S, q1 x ≤ ∑ x : Fin P.q, q1 x :=
                      Finset.sum_le_univ_sum_of_nonneg hq1_nn
                    _ = 1 / 2 := hq1_sum
                have hq2_le : ∀ S : Finset (Fin P.q), ∑ x ∈ S, q2 x ≤ 1 / 2 := fun S => by
                  calc
                    ∑ x ∈ S, q2 x ≤ ∑ x : Fin P.q, q2 x :=
                      Finset.sum_le_univ_sum_of_nonneg hq2_nn
                    _ = 1 / 2 := hq2_sum
                have hbound : q1 s1 + q2 s2 + q1 x0 + q2 x0 ≤ 3 / 2 := by
                  by_cases hx1 : x0 = s1
                  · subst hx1
                    have hq1s := Finset.single_le_sum (fun y _ => hq1_nn y) (Finset.mem_univ x0)
                    have h2s : q2 x0 + q2 s2 ≤ 1 / 2 := by
                      have hs := hq2_le ({x0, s2} : Finset (Fin P.q))
                      rw [Finset.sum_pair hsig] at hs
                      exact hs
                    linarith [hq1_sum]
                  · by_cases hx2 : x0 = s2
                    · subst hx2
                      have hq2s := Finset.single_le_sum (fun y _ => hq2_nn y) (Finset.mem_univ x0)
                      have h1s : q1 s1 + q1 x0 ≤ 1 / 2 := by
                        have hs := hq1_le ({s1, x0} : Finset (Fin P.q))
                        rw [Finset.sum_pair (Ne.symm hx1)] at hs
                        exact hs
                      linarith [hq2_sum]
                    · have h1s : q1 s1 + q1 x0 ≤ 1 / 2 := by
                        have hs := hq1_le ({s1, x0} : Finset (Fin P.q))
                        rw [Finset.sum_pair (Ne.symm hx1)] at hs
                        exact hs
                      have h2s : q2 s2 + q2 x0 ≤ 1 / 2 := by
                        have hs := hq2_le ({s2, x0} : Finset (Fin P.q))
                        rw [Finset.sum_pair (Ne.symm hx2)] at hs
                        exact hs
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
                rw [hpr_eq]
                linarith
          have hH_sum : H = (P.B : ℝ) + ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
              (if mainSig P m1 ℓ = mainSig P m2 ℓ then (0 : ℝ) else 1 / 2) := by
            dsimp [H]; unfold pairHeightQ; push_cast
            rw [Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl (fun ℓ _ => ?_)
            by_cases hs : mainSig P m1 ℓ = mainSig P m2 ℓ
            · simp [hs]
            · simp [hs]; ring
          by_cases hzc_zero : ∀ ℓ : Fin P.lSig, F_R (qC₁ ℓ) = 0
          · have hpsi_nn : 0 ≤ psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T)
                T.accept j0 zr₁ zc₁ := by
              unfold psiPolyR
              have hrf0 : ∀ u : ℕ, ∀ i : Fin 3,
                  (if u = 0 then zr₁ i
                  else if h : 3 * (u - 1) + i.1 < 3 * (P.nOps - 1) + 1 then
                    zc₁ ⟨3 * (u - 1) + i.1, h⟩
                  else 0) = 0 := by
                intro u i
                split_ifs with h1 h2
                · exact hzr₁_zero i
                · exact hzc_zero ⟨3 * (u - 1) + i.1, by unfold CompilerParams.lSig; exact h2⟩
                · rfl
              simp only [hrf0, hzr₁_zero]
              have h1 : (0 : ℝ) ≤ 1 -
                  (if T.accept (colorMatchVec P.mWords j0) then (1 : ℝ) else 0) := by
                split_ifs <;> norm_num
              have h2 : (∑ r : Fin P.mWords, if colorMatchBit j0 r.1 then ((0 : ℝ) -
                  0) ^ 2 else 0) =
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
                    (if (colorPairAt j0 rd.1.1).1 = rd.2 then (1 : ℝ) else 0) * 0 * (0 - 0))) =
                  0 :=
                Finset.sum_eq_zero (fun _ _ => by ring)
              linarith
            have hsum_le : ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
                (if mainSig P m1 ℓ = mainSig P m2 ℓ then (0 : ℝ) else 1 / 2) ≤
                ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
                  (pr₁ ℓ + V_R hq_pos (qC₁ ℓ) - V_R hq_pos (qraw₁ (sigRawSlot P ℓ))) :=
              Finset.sum_le_sum (fun ℓ _ => mul_le_mul_of_nonneg_left (hE₁_ge ℓ) (Nat.cast_nonneg
                  _))
            have heps_nn2 : 0 ≤ (P.eps : ℝ) * psiPolyR P.mWords P.nOps (opRelList T)
                (wordNameIdx T) T.accept j0 zr₁ zc₁ := mul_nonneg heps_nn hpsi_nn
            linarith
          · have hex : ∃ ℓ₀ : Fin P.lSig, F_R (qC₁ ℓ₀) ≠ 0 := by
              by_contra hno
              exact hzc_zero (fun ℓ => by by_contra hne; exact hno ⟨ℓ, hne⟩)
            obtain ⟨ℓ₀, hℓ₀⟩ := hex
            have hF_pos : 0 < F_R (qC₁ ℓ₀) :=
              lt_of_le_of_ne (F_R_bounds _).1 (Ne.symm hℓ₀)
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
            have hextra : (if mainSig P m1 ℓ₀ = mainSig P m2 ℓ₀ then (0 : ℝ) else 1 / 2) +
                13 / 32 ≤ pr₁ ℓ₀ + V_R hq_pos (qC₁ ℓ₀) - V_R hq_pos (qraw₁ (sigRawSlot P ℓ₀)) := by
              rw [hVraw₁_zero, sub_zero, hV_eq]
              by_cases hsig0 : mainSig P m1 ℓ₀ = mainSig P m2 ℓ₀
              · simp only [hsig0, ↓reduceIte, zero_add]
                set s := mainSig P m1 ℓ₀
                have hpr_ge := prob_disagree_ge_diff_point hν₁ ℓ₀ s
                have hqA_s : (∑ m : Fin P.M0, if mainSig P m.1 ℓ₀ = s then pm₁ m else 0) = 1 := by
                  simp_rw [hpm₁_val]
                  have h1 : ∀ m : Fin P.M0,
                      (if mainSig P m.1 ℓ₀ = s then
                        (if m = m1Fin then (1 / 2 : ℝ) else if m = m2Fin then 1 /
                            2 else 0) else 0) =
                      (if m = m1Fin then (1 / 2 : ℝ) else 0) +
                      (if m = m2Fin then (1 / 2 : ℝ) else 0) := by
                    intro m
                    by_cases hm1 : m = m1Fin
                    · subst hm1; simp [hm_ne, m1Fin, s]
                    · by_cases hm2 : m = m2Fin
                      · subst hm2; simp [hm1, m2Fin, ← hsig0, s]
                      · simp [hm1, hm2]
                  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                    ↓reduceIte]
                  norm_num
                have hpt := sum_sub_le_dU_R (hqc₁_prob ℓ₀).2 ({s} : Finset (Fin P.q))
                simp only [Finset.sum_singleton] at hpt
                have h2q : 2 / (P.q : ℝ) ≤ 2 / 32 := by
                  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq32R
                have hpr_eq' : (∑ mc, if mc.2 ℓ₀ = s then ν₁ mc else 0) = qC₁ ℓ₀ s := rfl
                have hpr_eq'' : (∑ mc, if mainSig P mc.1.1 ℓ₀ ≠ mc.2 ℓ₀ then ν₁ mc else 0) =
                    pr₁ ℓ₀ := rfl
                linarith
              · simp only [hsig0, ↓reduceIte]
                set s1 := mainSig P m1 ℓ₀
                set s2 := mainSig P m2 ℓ₀
                set q1 : Fin P.q → ℝ := fun x =>
                  ∑ c : Fin P.lSig → Fin P.q, if c ℓ₀ = x then ν₁ (m1Fin, c) else 0
                set q2 : Fin P.q → ℝ := fun x =>
                  ∑ c : Fin P.lSig → Fin P.q, if c ℓ₀ = x then ν₁ (m2Fin, c) else 0
                have hqC_eq : ∀ x, qC₁ ℓ₀ x = q1 x + q2 x := fun x => by
                  dsimp [qC₁, q1, q2]
                  rw [Fintype.sum_prod_type]
                  have hsplit_m : ∀ m : Fin P.M0,
                      (∑ c, if c ℓ₀ = x then ν₁ (m, c) else 0) =
                      (if m = m1Fin then ∑ c, if c ℓ₀ = x then ν₁ (m1Fin, c) else 0 else 0) +
                      (if m = m2Fin then ∑ c, if c ℓ₀ = x then ν₁ (m2Fin, c) else 0 else 0) := by
                    intro m
                    by_cases hm1 : m = m1Fin
                    · subst hm1; simp [hm_ne]
                    · by_cases hm2 : m = m2Fin
                      · subst hm2; simp [hm1]
                      · simp [hm1, hm2, ν₁]
                  simp_rw [hsplit_m, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                    ↓reduceIte]
                have hpr_eq : pr₁ ℓ₀ = 1 - q1 s1 - q2 s2 := by
                  dsimp [pr₁]
                  rw [Fintype.sum_prod_type]
                  have hsplit_m : ∀ m : Fin P.M0,
                      (∑ c, if mainSig P m.1 ℓ₀ ≠ c ℓ₀ then ν₁ (m, c) else 0) =
                      (if m = m1Fin then ∑ c, if s1 ≠ c ℓ₀ then ν₁ (m1Fin, c) else 0 else 0) +
                      (if m = m2Fin then ∑ c, if s2 ≠ c ℓ₀ then ν₁ (m2Fin, c) else 0 else 0) := by
                    intro m
                    by_cases hm1 : m = m1Fin
                    · subst hm1; simp [hm_ne, s1, m1Fin]
                    · by_cases hm2 : m = m2Fin
                      · subst hm2; simp [hm1, s2, m2Fin]
                      · simp [hm1, hm2, ν₁]
                  simp_rw [hsplit_m, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                    ↓reduceIte]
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
                have h3q : 3 / (P.q : ℝ) ≤ 3 / 32 :=
                  div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq32R
                linarith
            have hsum_diff :
                ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
                  (if mainSig P m1 ℓ = mainSig P m2 ℓ then (0 : ℝ) else 1 / 2) +
                (P.aSig ℓ₀.1 : ℝ) * (13 / 32) ≤
                ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
                  (pr₁ ℓ + V_R hq_pos (qC₁ ℓ) - V_R hq_pos (qraw₁ (sigRawSlot P ℓ))) := by
              have hle_single : ∀ ℓ : Fin P.lSig,
                  (P.aSig ℓ.1 : ℝ) *
                    (if mainSig P m1 ℓ = mainSig P m2 ℓ then (0 : ℝ) else 1 / 2) +
                    (if ℓ = ℓ₀ then (P.aSig ℓ₀.1 : ℝ) * (13 / 32) else 0) ≤
                  (P.aSig ℓ.1 : ℝ) *
                    (pr₁ ℓ + V_R hq_pos (qC₁ ℓ) - V_R hq_pos (qraw₁ (sigRawSlot P ℓ))) := by
                intro ℓ
                by_cases hℓ : ℓ = ℓ₀
                · subst hℓ
                  simp only [↓reduceIte, ← mul_add]
                  exact mul_le_mul_of_nonneg_left hextra (Nat.cast_nonneg _)
                · simp only [hℓ, ↓reduceIte, add_zero]
                  exact mul_le_mul_of_nonneg_left (hE₁_ge ℓ) (Nat.cast_nonneg _)
              calc
                _ = ∑ ℓ : Fin P.lSig,
                    ((P.aSig ℓ.1 : ℝ) *
                      (if mainSig P m1 ℓ = mainSig P m2 ℓ then (0 : ℝ) else 1 / 2) +
                      (if ℓ = ℓ₀ then (P.aSig ℓ₀.1 : ℝ) * (13 / 32) else 0)) := by
                    rw [Finset.sum_add_distrib]; simp
                _ ≤ _ := Finset.sum_le_sum (fun ℓ _ => hle_single ℓ)
            have ha_ge : (2 : ℝ) ≤ (P.aSig ℓ₀.1 : ℝ) * (13 / 32) := by
              have ha0 : (64 * 32 : ℝ) ≤ P.aSig ℓ₀.1 := by
                unfold CompilerParams.aSig CompilerParams.wSig
                have hw : 1 ≤ 2 ^ ℓ₀.1 := Nat.one_le_pow _ _ (by norm_num)
                have hmul : 64 * 32 * 1 ≤ 64 * P.q * 2 ^ ℓ₀.1 := by
                  exact Nat.mul_le_mul (Nat.mul_le_mul_left 64 P.q_ge_32) hw
                exact_mod_cast hmul
              linarith
            have hpsi_bd := abs_psiPolyR_le_K T P hm hn hr j0
              (fun i => F_R_bounds _) (fun ℓ => F_R_bounds _)
            have heps_bd : |(P.eps : ℝ) * psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T)
                T.accept j0 zr₁ zc₁| < 1 := by
              rw [abs_mul, abs_of_nonneg heps_nn]
              exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpsi_bd heps_nn) heps_lt_one
            linarith [abs_le.mp heps_bd]
        exact hpeel ν₁ hν₁ u H hsub hH_lip hcontact hmbl_u
    · have hzero : ∑ m : Fin P.M0, p_main m *
          (mainQuestionCostQ T P m.1 qIdx.1 (⟨0, hq_pos⟩ : Fin P.q).1 : ℝ) = 0 := by
        refine Finset.sum_eq_zero (fun m _ => ?_)
        unfold mainQuestionCostQ
        simp [hq_lt, hpair]
      have hmbl0 : mainBayesLoss T P qIdx p_main ≤ 0 :=
        le_trans (Finset.inf'_le _ (Finset.mem_univ ⟨0, hq_pos⟩)) (le_of_eq hzero)
      exact le_trans hmbl0 (hrhs_pos μ hμ)
  · let pIdx := qIdx.1 - P.M0 * P.M0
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
        have hcost : ∀ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qIdx.1 r_min.1 : ℝ) =
            if m = xs r_min then u * H else 0 := by
          intro m
          unfold mainQuestionCostQ
          simp only [hq_lt, ↓reduceIte]
          change p_main m * ((if isValidProbe P xs then
              if hact : r_min.1 < P.q then
                if (xs ⟨r_min.1, hact⟩).1 = m.1 then (P.q : ℚ) * probeHeightQ T P xs else 0
              else 0 else 0) : ℝ) = _
          simp only [hval, ↓reduceIte, r_min.2, Fin.eta]
          by_cases hm : m = xs r_min
          · subst hm
            simp only [↓reduceIte, Rat.cast_mul, Rat.cast_natCast]
            dsimp [u, p_min, H]; ring
          · have hne : (xs r_min).1 ≠ m.1 := fun h => hm (Fin.ext h.symm)
            simp [hne]
        simp_rw [hcost]
        simp
      have hprobe_bds := probeHeightQ_bounds T P hm hn hr xs
      have hH_pos : 0 < H := by exact_mod_cast hprobe_bds.1
      by_cases hu0 : u = 0
      · have hmbl0 : mainBayesLoss T P qIdx p_main ≤ 0 := by simpa [hu0] using hmbl_u
        exact le_trans hmbl0 (hrhs_pos μ hμ)
      · have hp_min_nn : 0 ≤ p_min := hp_main.1 (xs r_min)
        have hqR_pos : (0 : ℝ) < P.q := Nat.cast_pos.mpr hq_pos
        have hp_min_pos : 0 < p_min := by
          have hu_ne : u ≠ 0 := hu0
          dsimp [u] at hu_ne
          have hne0 : p_min ≠ 0 := fun h => hu_ne (by rw [h, mul_zero])
          exact lt_of_le_of_ne hp_min_nn hne0.symm
        have hp_xs_pos : ∀ r : Fin P.q, 0 < p_main (xs r) := fun r => by
          have hle : p_min ≤ p_main (xs r) := by
            rw [hr_min]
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
            simp only [ν₁, hex, ↓reduceIte, ← Finset.mul_sum]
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
        have hsub : ∀ mc, u * ν₁ mc ≤ μ mc := by
          intro mc
          dsimp [ν₁]
          split_ifs with hex
          · obtain ⟨r, hr_eq⟩ := hex
            have hp_le : p_min ≤ p_main mc.1 := by
              rw [← hr_eq, hr_min]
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
                  unfold CompilerParams.Sa; rw [Fin.sum_univ_eq_sum_range]; push_cast; rfl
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
            push_cast at h1R
            linarith
          have hpsiR : -1 < (P.eps : ℝ) * (probePsiQ T P xs : ℝ) := by
            have h1 : (-1 : ℝ) < (P.eps * probePsiQ T P xs : ℝ) := by
              exact_mod_cast (abs_le.mp hpsi_bd).1
            push_cast at h1; exact h1
          have hH_def : H = (P.B : ℝ) + (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
              ((V_empQ P.q (fun r => mainSig P (xs r).1 ℓ) : ℝ) -
                (V_empQ P.q (fun r => mainRaw P (xs r).1 (sigRawSlot P ℓ)) : ℝ))) +
              (P.eps : ℝ) * (probePsiQ T P xs : ℝ) := by
            dsimp [H]; unfold probeHeightQ; push_cast; rfl
          linarith
        have hcontact : H ≤ rhsFn ν₁ := by
          dsimp [rhsFn]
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
            rw [Finset.card_filter, Nat.cast_sum]
            rw [finset_sum_div]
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
          have hFA_eq : ∀ ℓ : Fin P.lSig,
              F_R (qA₁ ℓ) = (F_empQ P.q (fun r => mainSig P (xs r).1 ℓ) : ℝ) := fun ℓ => by
            rw [hqA₁_eq ℓ, F_empQ_cast hq_pos]
          have hFraw_eq : ∀ s : Fin 4,
              F_R (qraw₁ s) = (F_empQ P.q (fun r => mainRaw P (xs r).1 s) : ℝ) := fun s => by
            rw [hqraw₁_eq s, F_empQ_cast hq_pos]
          let E₁ : Fin P.lSig → ℝ := fun ℓ => pr₁ ℓ + V_R hq_pos (qC₁ ℓ) - V_R hq_pos (qA₁ ℓ)
          have hE₁_nn : ∀ ℓ : Fin P.lSig, 0 ≤ E₁ ℓ := fun ℓ => hE_nonneg ν₁ hν₁ ℓ
          have hdiff_id : ((P.B : ℝ) + ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
              (pr₁ ℓ + V_R hq_pos (qC₁ ℓ) - V_R hq_pos (qraw₁ (sigRawSlot P ℓ))) +
              (P.eps : ℝ) * psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T)
                T.accept j0 zr₁ zc₁) - H =
              (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * E₁ ℓ) +
                (P.eps : ℝ) * (psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T)
                  T.accept j0 zr₁ zc₁ - (probePsiQ T P xs : ℝ)) := by
            have hH_def : H = (P.B : ℝ) + (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
                (V_R hq_pos (qA₁ ℓ) - V_R hq_pos (qraw₁ (sigRawSlot P ℓ)))) +
                (P.eps : ℝ) * (probePsiQ T P xs : ℝ) := by
              dsimp [H]; unfold probeHeightQ; push_cast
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
              (fun i => F_R_bounds _) (fun ℓ => F_R_bounds _)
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
                    have hc_const : ∃ y0 : Fin P.q, ∀ mc, ν₁ mc ≠ 0 → mc.2 mIdx = y0 := by
                      dsimp [isPureTuple, tOfR] at hpure
                      rw [decide_eq_true_eq] at hpure
                      refine ⟨⟨affineMarker P.q j0 γ0 (mainRaw P (xs ⟨0, hq_pos⟩).1 3).1,
                        Nat.mod_lt _ hq_pos⟩, fun mc hmc => ?_⟩
                      have hex : ∃ r : Fin P.q, xs r = mc.1 := by
                        by_contra hno; exact hmc (by simp [ν₁, hno])
                      obtain ⟨r, hr_eq⟩ := hex
                      have hμ_ne : μ mc ≠ 0 := by
                        intro h0; exact hmc (by simp [ν₁, hex, h0])
                      ext
                      rw [hmarker mc.1 mc.2 hμ_ne, ← hr_eq, hpure r]
                    obtain ⟨y0, hy0⟩ := hc_const
                    have hqc_dirac : qC₁ mIdx = fun x => if x = y0 then 1 else 0 := by
                      ext x
                      dsimp [qC₁]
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
                    have hzC_m0 : zc₁ ⟨mIdx.1, by unfold CompilerParams.lSig; exact mIdx.2⟩ =
                        0 := by
                      dsimp [zc₁]
                      have hFin : (⟨mIdx.1, by unfold CompilerParams.lSig; exact mIdx.2⟩ :
                          Fin P.lSig) = mIdx := rfl
                      rw [hFin, hqc_dirac]
                      exact F_R_dirac (le_trans (by norm_num) P.q_ge_32) y0
                    have hF_m0 : F_empQ P.q (fun r => mainSig P (xs r).1 mIdx) = 0 := by
                      have hR := hzc mIdx
                      rw [hzC_m0] at hR
                      exact_mod_cast hR.symm
                    have hprobe_eq : (probePsiQ T P xs : ℝ) =
                        ((Finset.univ : Finset (Fin (9 ^ P.mWords))).inf'
                          (Finset.univ_nonempty_iff.mpr ⟨⟨0, pow_pos (by norm_num) _⟩⟩)
                          (fun j => psiPolyQ P.mWords P.nOps (opRelList T) (wordNameIdx T)
                            T.accept j.1
                            (fun i => F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨i.1, by omega⟩))
                            (fun ℓ => F_empQ P.q (fun r => mainSig P (xs r).1
                              ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩))) : ℝ) := by
                      unfold probePsiQ
                      have hnear_b : (List.finRange P.lSig).all
                          (fun ℓ => isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ)) = true :=
                        hnear
                      simp only [hnear_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                        hpure, hF_m0, zero_ne_one]
                      rfl
                    rw [hprobe_eq]
                    have hj0_fin : Fin (9 ^ P.mWords) := ⟨j0, hj0⟩
                    have hle_j0 := Finset.inf'_le (fun j : Fin (9 ^ P.mWords) =>
                        psiPolyQ P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j.1
                          (fun i => F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨i.1, by omega⟩))
                          (fun ℓ => F_empQ P.q (fun r => mainSig P (xs r).1
                            ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)))
                      (Finset.mem_univ hj0_fin)
                    have hle_j0R : (probePsiQ T P xs : ℝ) ≤ (psiPolyQ P.mWords P.nOps (opRelList T)
                        (wordNameIdx T) T.accept j0
                          (fun i => F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨i.1, by omega⟩))
                          (fun ℓ => F_empQ P.q (fun r => mainSig P (xs r).1
                            ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)) : ℝ) := by
                      rw [hprobe_eq]; exact_mod_cast hle_j0
                    rw [psiPolyQ_cast] at hle_j0R
                    have hzr_fn : (fun i : Fin 3 =>
                        (F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨i.1, by omega⟩) : ℝ)) = zr₁ :=
                      funext (fun i => (hzr_eq i).symm)
                    have hzc_fn : (fun ℓ =>
                        (F_empQ P.q (fun r => mainSig P (xs r).1
                          ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩) : ℝ)) = zc₁ :=
                      hzc_eq.symm
                    rw [hzr_fn, hzc_fn] at hle_j0R
                    exact hle_j0R
                  · have hlatin3 : isLatinTuple P.q tOfR = true := by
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
                      have hex : ∃ r : Fin P.q, xs r = mc.1 := by
                        by_contra hno; exact hmc (by simp [ν₁, hno])
                      obtain ⟨r, hr_eq⟩ := hex
                      have hμ_ne : μ mc ≠ 0 := fun h0 => hmc (by simp [ν₁, hex, h0])
                      refine ⟨r, hr_eq, Fin.ext ?_⟩
                      rw [hmarker mc.1 mc.2 hμ_ne, ← hr_eq]
                      rfl
                    have hqc_unif : qC₁ mIdx = fun _ => 1 / (P.q : ℝ) := by
                      ext x
                      dsimp [qC₁]
                      obtain ⟨rx, hrx⟩ := hcomp_bij.surjective x
                      have hsplit_r : (∑ mc, if mc.2 mIdx = x then ν₁ mc else 0) =
                          ∑ r : Fin P.q, ∑ c : Fin P.lSig → Fin P.q,
                            if c mIdx = x then ν₁ (xs r, c) else 0 := by
                        rw [Fintype.sum_prod_type]
                        have h1 : ∀ m : Fin P.M0,
                            (∑ c, if c mIdx = x then ν₁ (m, c) else 0) =
                            if ∃ r : Fin P.q, xs r = m then
                              ∑ c, if c mIdx = x then ν₁ (m, c) else 0 else 0 := by
                          intro m; by_cases h : ∃ r, xs r = m <;> simp [h, ν₁]
                        simp_rw [h1]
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
                              simp [hcm, hrx]
                          rw [hall, hν₁_sum_m (xs r)]
                          simp [xs r]
                        · have h0 : (∑ c, if c mIdx = x then ν₁ (xs r, c) else 0) = 0 := by
                            refine Finset.sum_eq_zero (fun c _ => ?_)
                            by_cases h0' : ν₁ (xs r, c) = 0
                            · simp [h0']
                            · obtain ⟨r', hr', hcm⟩ := hm_support (xs r, c) h0'
                              have hr_id : r' = r := xs_inj hr'
                              subst hr_id
                              have hne : affMap (tOfR r') ≠ x := fun heq =>
                                hr_eq (hcomp_bij.injective (heq.trans hrx.symm))
                              simp [hcm, hne]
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
                            (fun r' => decide ((mainRaw P (xs r').1 3).1 = (tOfR r).1)) =
                            some r := by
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
                              affineMarker P.q j0 γ0 t.1 =
                                probeObservedMarker P xs t.1)).card := by
                          congr 1; ext t; simp
                        rw [hcard_eq]
                        refine le_trans hgood (Finset.card_le_card_of_injOn tOfR
                          (fun r hr_mem => Finset.mem_filter.mpr
                            ⟨Finset.mem_univ _, hobs_match r hr_mem⟩)
                          (fun r1 _ r2 _ h => ht_bij.injective h))
                      have hfind_j0 := findAffineDatum_eq_of_match P.q P.mWords j0 γ0 hq_pos
                        hq_even hj0 P.q_ge_32 hq_half (probeObservedMarker P xs) hlen_ge
                      have hprobe_eq : (probePsiQ T P xs : ℝ) =
                          (psiPolyQ P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j0
                            (fun i => F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨i.1, by omega⟩))
                            (fun ℓ => F_empQ P.q (fun r => mainSig P (xs r).1
                              ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)) : ℝ) := by
                        unfold probePsiQ
                        have hnear_b : (List.finRange P.lSig).all
                            (fun ℓ => isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ)) =
                                true :=
                          hnear
                        simp only [hnear_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                          hpure, hfind_j0]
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
                          simpa [goodR, Finset.card_univ, Fintype.card_fin] using
                            Finset.card_filter_add_card_filter_not
                              (fun r : Fin P.q => mainSig P (xs r).1 mIdx = affMap (tOfR r))
                        omega
                      have hpr_ge : ((Finset.univ.filter (fun r : Fin P.q =>
                          mainSig P (xs r).1 mIdx ≠ affMap (tOfR r))).card : ℝ) / (P.q : ℝ) ≤
                          pr₁ mIdx := by
                        dsimp [pr₁]
                        rw [Fintype.sum_prod_type]
                        have h1 : ∀ m : Fin P.M0,
                            (∑ c, if mainSig P m.1 mIdx ≠ c mIdx then ν₁ (m, c) else 0) =
                            if ∃ r : Fin P.q, xs r = m then
                              ∑ c, if mainSig P m.1 mIdx ≠ c mIdx then ν₁ (m, c) else 0 else 0 := by
                          intro m; by_cases h : ∃ r, xs r = m <;> simp [h, ν₁]
                        simp_rw [h1]
                        rw [← Finset.sum_filter, himg_eq,
                          Finset.sum_image (fun r1 _ r2 _ h => xs_inj h)]
                        have hterm : ∀ r : Fin P.q,
                            (if mainSig P (xs r).1 mIdx ≠ affMap (tOfR r) then
                              1 / (P.q : ℝ) else 0) ≤
                            ∑ c, if mainSig P (xs r).1 mIdx ≠ c mIdx then ν₁ (xs r, c) else 0 := by
                          intro r
                          by_cases hr_ne : mainSig P (xs r).1 mIdx ≠ affMap (tOfR r)
                          · simp only [hr_ne, ↓reduceIte]
                            have hall : (∑ c, if mainSig P (xs r).1 mIdx ≠ c mIdx then
                                ν₁ (xs r, c) else 0) = ∑ c, ν₁ (xs r, c) := by
                              refine Finset.sum_congr rfl (fun c _ => ?_)
                              by_cases h0 : ν₁ (xs r, c) = 0
                              · simp [h0]
                              · obtain ⟨r', hr', hcm⟩ := hm_support (xs r, c) h0
                                have hr_id : r' = r := xs_inj hr'
                                subst hr_id
                                simp [hcm, hr_ne]
                            rw [hall, hν₁_sum_m (xs r)]
                            simp [xs r]
                          · simp only [hr_ne, ↓reduceIte]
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
                      have hnear_m : isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 mIdx) =
                          true :=
                        (List.all_eq_true.mp hnear) mIdx (List.mem_finRange mIdx)
                      unfold isNearPrototypeQ at hnear_m
                      simp only [Bool.or_eq_true, decide_eq_true_eq] at hnear_m
                      have hEm_ge : 1 / (P.q : ℝ) ≤ E₁ mIdx := by
                        dsimp [E₁]
                        rw [hVC_unif, hVA_eq mIdx]
                        rcases hnear_m with hnp | hnu
                        · have hex_x : ∃ x0 : Fin P.q, P.q - 1 ≤
                              empiricalCounts P.q (fun r => mainSig P (xs r).1 mIdx) x0 := by
                            by_contra hno
                            have hsup_lt : Finset.univ.sup (empiricalCounts P.q
                                (fun r => mainSig P (xs r).1 mIdx)) < P.q - 1 := by
                              refine (Finset.sup_lt_iff (by omega)).mpr (fun x _ => ?_)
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
                            rw [hinter] at hsdiff
                            omega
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
                                  (Finset.univ.sup (empiricalCounts P.q
                                    (fun r => mainSig P (xs r).1 mIdx)) : ℚ) := by
                                exact_mod_cast hnp
                              have hq1 : 1 ≤ P.q := by omega
                              rw [Nat.cast_sub hq1, Nat.cast_one] at hmax_le
                              have hdiv : ((P.q : ℚ) - 1) / P.q ≤ _ :=
                                div_le_div_of_nonneg_right hmax_le hqR'.le
                              linarith [show 1 - ((P.q : ℚ) - 1) / P.q = 1 / P.q from by
                                field [hqR'.ne']]
                            exact_mod_cast hq_le
                          have h4q : 4 / (P.q : ℝ) ≤ 4 / 32 :=
                            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq32R
                          have h1q : 1 / (P.q : ℝ) ≤ 1 / 32 :=
                            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq32R
                          linarith [show ((P.q : ℝ) - 2) / (P.q : ℝ) = 1 - 2 / (P.q : ℝ) from by
                            field [hqR_pos.ne']]
                        · have hVA_le : (V_empQ P.q (fun r => mainSig P (xs r).1 mIdx) : ℝ) ≤
                              0 := by
                            have hq_le : V_empQ P.q (fun r => mainSig P (xs r).1 mIdx) ≤ 0 := by
                              unfold V_empQ
                              exact le_trans (min_le_right _ _) (sub_nonpos.mpr hnu)
                            exact_mod_cast hq_le
                          have hpr2 : 2 / (P.q : ℝ) ≤ pr₁ mIdx := by
                            refine le_trans ?_ hpr_ge
                            refine div_le_div_of_nonneg_right ?_ hqR_pos.le
                            exact_mod_cast hbad_ge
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
                        (fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (hE₁_nn ℓ))
                        (Finset.mem_univ mIdx))
                rcases hpsi_cmp with hpsi_le | hsum_ge
                · have hsum_nn : 0 ≤ ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * E₁ ℓ :=
                    Finset.sum_nonneg (fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (hE₁_nn ℓ))
                  have heps_nn2 : 0 ≤ (P.eps : ℝ) * (psiPolyR P.mWords P.nOps (opRelList T)
                      (wordNameIdx T) T.accept j0 zr₁ zc₁ - (probePsiQ T P xs : ℝ)) :=
                    mul_nonneg heps_nn (sub_nonneg.mpr hpsi_le)
                  linarith
                · linarith [abs_lt.mp heps_diff_bd]
              · have hex : ∃ ℓ₀ : Fin P.lSig, zc₁ ⟨ℓ₀.1,
                    by unfold CompilerParams.lSig; exact ℓ₀.2⟩ ≠
                    (F_empQ P.q (fun r => mainSig P (xs r).1 ℓ₀) : ℝ) := by
                  by_contra hno; exact hzc (fun ℓ => by by_contra hne; exact hno ⟨ℓ, hne⟩)
                obtain ⟨ℓ₀, hℓ₀⟩ := hex
                have hnear_ℓ₀ : isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ₀) = true :=
                  (List.all_eq_true.mp hnear) ℓ₀ (List.mem_finRange ℓ₀)
                unfold isNearPrototypeQ at hnear_ℓ₀
                simp only [Bool.or_eq_true, decide_eq_true_eq] at hnear_ℓ₀
                have hFin_eq : qC₁ ℓ₀ =
                    qC₁ ⟨ℓ₀.1, by unfold CompilerParams.lSig; exact ℓ₀.2⟩ := rfl
                have hEℓ₀_ge : 3 / 16 ≤ E₁ ℓ₀ := by
                  dsimp [E₁]
                  rcases hnear_ℓ₀ with hnp | hnu
                  · have hdU_ge := dU_R_ge_of_nearPure (le_trans (by norm_num) P.q_ge_32)
                      (fun r => mainSig P (xs r).1 ℓ₀) hnp
                    have hF_0 : F_empQ P.q (fun r => mainSig P (xs r).1 ℓ₀) = 0 := by
                      unfold F_empQ
                      have hdU_Q : 1 / 2 ≤ dU_empQ P.q (fun r => mainSig P (xs r).1 ℓ₀) := by
                        have h1 : (1 - 2 / (P.q : ℝ)) ≤ _ := hdU_ge
                        have hq16 : (1 / 2 : ℝ) ≤ 1 - 2 / (P.q : ℝ) := by
                          have h2q : 2 / (P.q : ℝ) ≤ 2 / 32 :=
                            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq32R
                          linarith
                        exact_mod_cast le_trans hq16 h1
                      rw [max_eq_left (by linarith)]
                      exact min_eq_right zero_le_one
                    rw [hF_0, Rat.cast_zero] at hℓ₀
                    have hF_pos : 0 < F_R (qC₁ ℓ₀) :=
                      lt_of_le_of_ne (F_R_bounds _).1 (by simpa [zc₁, hFin_eq] using hℓ₀.symm)
                    have hdU_lt : dU_R (qC₁ ℓ₀) < 1 / 2 := by
                      unfold F_R at hF_pos
                      have hm := lt_of_lt_of_le hF_pos (min_le_right _ _)
                      have h24 : 0 < 2 - 4 * dU_R (qC₁ ℓ₀) := by
                        by_contra hle
                        rw [max_eq_left (not_lt.mp hle)] at hm
                        exact lt_irrefl _ hm
                      linarith
                    have hVC_eq := V_R_eq_dU_sub_of_dU_le_half hq_pos (hqc₁_prob ℓ₀) hdU_lt.le
                    have hex_x : ∃ x0 : Fin P.q, P.q - 1 ≤
                        empiricalCounts P.q (fun r => mainSig P (xs r).1 ℓ₀) x0 := by
                      by_contra hno
                      have hsup_lt : Finset.univ.sup (empiricalCounts P.q
                          (fun r => mainSig P (xs r).1 ℓ₀)) < P.q - 1 := by
                        refine (Finset.sup_lt_iff (by omega)).mpr (fun x _ => ?_)
                        by_contra hx; exact hno ⟨x, Nat.le_of_not_lt hx⟩
                      omega
                    obtain ⟨x0, hx0⟩ := hex_x
                    have hpr_ge := prob_disagree_ge_diff_point hν₁ ℓ₀ x0
                    have hqA_x0 : 1 - 1 / (P.q : ℝ) ≤
                        ∑ m : Fin P.M0, if mainSig P m.1 ℓ₀ = x0 then pm₁ m else 0 := by
                      change 1 - 1 / (P.q : ℝ) ≤ qA₁ ℓ₀ x0
                      rw [hqA₁_eq ℓ₀]
                      have hx0R : (P.q : ℝ) - 1 ≤
                          (empiricalCounts P.q (fun r => mainSig P (xs r).1 ℓ₀) x0 : ℝ) := by
                        have hq1 : 1 ≤ P.q := by omega
                        rw [← Nat.cast_one, ← Nat.cast_sub hq1]
                        exact_mod_cast hx0
                      have hdiv : ((P.q : ℝ) - 1) / (P.q : ℝ) ≤ _ :=
                        div_le_div_of_nonneg_right hx0R hqR_pos.le
                      linarith [show ((P.q : ℝ) - 1) / (P.q : ℝ) = 1 - 1 / (P.q : ℝ) from by
                        field [hqR_pos.ne']]
                    have hdU_C := sum_sub_le_dU_R (hqc₁_prob ℓ₀).2 ({x0} : Finset (Fin P.q))
                    simp only [Finset.sum_singleton] at hdU_C
                    have hVA_le : V_R hq_pos (qA₁ ℓ₀) ≤ 1 / (P.q : ℝ) := by
                      rw [hVA_eq ℓ₀]
                      have hq_le : V_empQ P.q (fun r => mainSig P (xs r).1 ℓ₀) ≤ 1 / (P.q : ℚ) := by
                        unfold V_empQ
                        refine le_trans (min_le_left _ _) ?_
                        have hqR' : (0 : ℚ) < P.q := Nat.cast_pos.mpr hq_pos
                        have hmax_le : ((P.q - 1 : ℕ) : ℚ) ≤ _ := by exact_mod_cast hnp
                        have hq1 : 1 ≤ P.q := by omega
                        rw [Nat.cast_sub hq1, Nat.cast_one] at hmax_le
                        have hdiv := div_le_div_of_nonneg_right hmax_le hqR'.le
                        linarith [show 1 - ((P.q : ℚ) - 1) / P.q = 1 / P.q from by
                          field [hqR'.ne']]
                      exact_mod_cast hq_le
                    have h4q : 4 / (P.q : ℝ) ≤ 4 / 32 :=
                      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq32R
                    have hpr_eq' : (∑ mc, if mainSig P mc.1.1 ℓ₀ ≠ mc.2 ℓ₀ then ν₁ mc else 0) =
                        pr₁ ℓ₀ := rfl
                    have hqC_eq' : (∑ mc, if mc.2 ℓ₀ = x0 then ν₁ mc else 0) = qC₁ ℓ₀ x0 := rfl
                    linarith
                  · have hF_1 : F_empQ P.q (fun r => mainSig P (xs r).1 ℓ₀) = 1 := by
                      unfold F_empQ
                      have hq32' : (32 : ℚ) ≤ P.q := by exact_mod_cast P.q_ge_32
                      have h4q : 4 / (P.q : ℚ) ≤ 4 / 32 :=
                        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq32'
                      have h1le : 1 ≤ 2 - 4 * dU_empQ P.q (fun r => mainSig P (xs r).1 ℓ₀) := by
                        linarith [show dU_empQ P.q (fun r => mainSig P (xs r).1 ℓ₀) ≤ 1 /
                            (P.q : ℚ) from hnu]
                      rw [max_eq_right (by linarith)]
                      exact min_eq_left h1le
                    rw [hF_1, Rat.cast_one] at hℓ₀
                    have hF_lt : F_R (qC₁ ℓ₀) < 1 :=
                      lt_of_le_of_ne (F_R_bounds _).2 (by simpa [zc₁, hFin_eq] using hℓ₀)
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
                        calc
                          ∑ x : Fin P.q, ∑ y : Fin P.q, ∑ mc,
                              (if mainSig P mc.1.1 ℓ₀ = x ∧ mc.2 ℓ₀ = y then ν₁ mc else 0)
                              = ∑ x : Fin P.q, ∑ mc, ∑ y : Fin P.q,
                                  (if mainSig P mc.1.1 ℓ₀ = x ∧ mc.2 ℓ₀ = y then ν₁ mc else 0) :=
                                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
                          _ = ∑ mc, ∑ x : Fin P.q, ∑ y : Fin P.q,
                                (if mainSig P mc.1.1 ℓ₀ = x ∧ mc.2 ℓ₀ = y then ν₁ mc else 0) :=
                              Finset.sum_comm
                          _ = ∑ mc, ν₁ mc := Finset.sum_congr rfl (fun mc _ => by
                              simp [Finset.sum_ite_eq'])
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
                            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte])
                        · simp [hm_a]
                      have hmR : margRight γ = qC₁ ℓ₀ := by
                        ext b; dsimp [margRight, γ, qC₁]
                        rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl (fun mc _ => ?_)
                        by_cases hcb : mc.2 ℓ₀ = b <;> simp [hcb]
                      have hpr_eq : ∑ ab : Fin P.q × Fin P.q,
                          (if ab.1 ≠ ab.2 then γ ab else 0) = pr₁ ℓ₀ := by
                        dsimp [γ, pr₁]; rw [Fintype.sum_prod_type]
                        calc
                          ∑ a : Fin P.q, ∑ b : Fin P.q, (if a ≠ b then ∑ mc,
                              (if mainSig P mc.1.1 ℓ₀ = a ∧ mc.2 ℓ₀ = b then ν₁ mc else 0) else 0)
                              = ∑ mc, ∑ a : Fin P.q, ∑ b : Fin P.q, (if a ≠ b then
                                  (if mainSig P mc.1.1 ℓ₀ = a ∧ mc.2 ℓ₀ = b then ν₁ mc else 0)
                                  else 0) := by
                                rw [Finset.sum_comm]
                                refine Finset.sum_congr rfl (fun _ _ => ?_)
                                rw [Finset.sum_comm]
                                refine Finset.sum_congr rfl (fun mc _ =>
                                  Finset.sum_congr rfl (fun _ _ => by split_ifs <;> simp))
                          _ = _ := Finset.sum_congr rfl (fun mc _ => by
                              by_cases hne : mainSig P mc.1.1 ℓ₀ ≠ mc.2 ℓ₀ <;> simp [hne])
                      have htv := tvDist_marginal_le_prob_ne hγ
                      rwa [hmL, hmR, hpr_eq] at htv
                    have hdU_lip := dU_R_lip (qA₁ ℓ₀) (qC₁ ℓ₀)
                    have hdU_A : dU_R (qA₁ ℓ₀) ≤ 1 / (P.q : ℝ) := by
                      rw [hqA₁_eq ℓ₀, ← dU_empQ_cast hq_pos]
                      exact_mod_cast hnu
                    have hVC_bd := (V_R_bounds hq_pos (hqc₁_prob ℓ₀)).1
                    have hVA_le : V_R hq_pos (qA₁ ℓ₀) ≤ 0 := by
                      rw [hVA_eq ℓ₀]
                      exact_mod_cast show V_empQ P.q (fun r => mainSig P (xs r).1 ℓ₀) ≤ 0 from
                        le_trans (min_le_right _ _) (sub_nonpos.mpr hnu)
                    have h2q : 2 / (P.q : ℝ) ≤ 2 / 32 :=
                      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq32R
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
                have hsum_ge : 2 ≤ ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * E₁ ℓ :=
                  le_trans hterm_ge (Finset.single_le_sum
                    (fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (hE₁_nn ℓ))
                    (Finset.mem_univ ℓ₀))
                linarith [abs_lt.mp heps_diff_bd]
            · have hprobe_negK : probePsiQ T P xs = -(P.K : ℚ) := by
                unfold probePsiQ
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
        exact hpeel ν₁ hν₁ u H hsub hH_lip hcontact hmbl_u
    · have hzero : ∑ m : Fin P.M0, p_main m *
          (mainQuestionCostQ T P m.1 qIdx.1 (⟨0, hq_pos⟩ : Fin P.q).1 : ℝ) = 0 := by
        refine Finset.sum_eq_zero (fun m _ => ?_)
        unfold mainQuestionCostQ
        simp only [hq_lt, ↓reduceIte]
        change p_main m * ((if isValidProbe P xs then _ else 0) : ℝ) = 0
        simp [hval]
      have hmbl0 : mainBayesLoss T P qIdx p_main ≤ 0 :=
        le_trans (Finset.inf'_le _ (Finset.mem_univ ⟨0, hq_pos⟩)) (le_of_eq hzero)
      exact le_trans hmbl0 (hrhs_pos μ hμ)

/-! ### Completeness Helpers: χ² KL Bound, `g` Splitting, and Shift Automorphisms -/

private lemma klDiv_le_chiSq {α : Type*} [Fintype α] {t p : α → ℝ}
    (ht : IsProbDist t) (hp : IsProbDist p) (hp_pos : ∀ x, 0 < p x) :
    klDiv t p ≤ (∑ x : α, (t x - p x) ^ 2 / p x) / Real.log 2 := by
  unfold klDiv log2
  have hlog : ∀ x : α, (if t x = 0 then (0 : ℝ) else t x * Real.log (t x / p x)) ≤
      (t x - p x) ^ 2 / p x + (t x - p x) := by
    intro x
    by_cases htx : t x = 0
    · simp only [htx, ↓reduceIte, zero_sub, neg_sq]
      have hdiv : (-p x) ^ 2 = p x * p x := by ring
      have hpx := (hp_pos x).ne'
      field [hpx]
    · simp only [htx, ↓reduceIte]
      have htx_pos : 0 < t x := lt_of_le_of_ne (ht.1 x) (Ne.symm htx)
      have h1 := Real.log_le_sub_one_of_pos (div_pos htx_pos (hp_pos x))
      have h2 : t x * Real.log (t x / p x) ≤ t x * (t x / p x - 1) :=
        mul_le_mul_of_nonneg_left h1 htx_pos.le
      have hid : t x * (t x / p x - 1) = (t x - p x) ^ 2 / p x + (t x - p x) := by
        have hpx := (hp_pos x).ne'
        field [hpx]
      linarith
  have hsum_zero : ∑ x : α, (t x - p x) = 0 := by
    rw [Finset.sum_sub_distrib, ht.2, hp.2, sub_self]
  have hsum_le : ∑ x : α, (if t x = 0 then (0 : ℝ) else t x * Real.log (t x / p x)) ≤
      ∑ x : α, (t x - p x) ^ 2 / p x := by
    calc
      _ ≤ ∑ x : α, ((t x - p x) ^ 2 / p x + (t x - p x)) := Finset.sum_le_sum (fun x _ => hlog x)
      _ = (∑ x : α, (t x - p x) ^ 2 / p x) + ∑ x : α, (t x - p x) := Finset.sum_add_distrib
      _ = ∑ x : α, (t x - p x) ^ 2 / p x := by rw [hsum_zero, add_zero]
  have hrew : (∑ x : α, (if t x = 0 then (0 : ℝ) else t x * (Real.log (t x / p x) / Real.log 2))) =
      (∑ x : α, (if t x = 0 then (0 : ℝ) else t x * Real.log (t x / p x))) / Real.log 2 := by
    rw [finset_sum_div]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs <;> [simp; ring]
  rw [hrew]
  exact div_le_div_of_nonneg_right hsum_le log_two_pos.le

private lemma K_J_le_of_hasJCoverSize_ch4 {T : LossTable} {b : ℕ+} {D : ℚ} {hD : 0 ≤ D} {K : ℕ}
    (h : HasJCoverSize T b D K) : K_J T b D hD ≤ K := by
  classical
  by_cases hle : K ≤ T.X ^ b.1
  · exact Nat.find_min' (exists_exact_J_cover T b D hD) ⟨hle, h⟩
  · exact le_trans (K_J_spec T b D hD).1 (le_of_not_ge hle)

private lemma permTest_g_le_P0 (T : PermTest) {D r0 rt : ℚ} (hD0 : 0 < D) (hD1 : D < 1)
    (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0)
    {p : Fin (permTestToLossTable T D r0 rt).X → ℝ} (hp : IsProbDist p) :
    let P := compilerParamsOf T D r0 rt
    g (permTestToLossTable T D r0 rt) p ≤ (P.P0 : ℝ) / (P.denom : ℝ) := by
  intro P
  set L := permTestToLossTable T D r0 rt
  have hP_exact := compilerParamsOf_exact hD0 hD1 hr0 hrt1 hrt2
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  have ha_pen_lt : P.q * P.N_buf < L.A := by
    change P.q * P.N_buf < 2 * (P.q * P.N_buf)
    have : 0 < P.q * P.N_buf := Nat.mul_pos hq_pos hN_pos
    omega
  let aPen : Fin L.A := ⟨P.q * P.N_buf, ha_pen_lt⟩
  refine Finset.sup'_le (fin_univ_nonempty L.hQ) _ (fun q _ => ?_)
  refine le_trans (Finset.inf'_le (fun a : Fin L.A => ∑ x : Fin L.X, p x * (L.c x q a : ℝ))
    (Finset.mem_univ aPen)) ?_
  have hcost : ∀ x : Fin L.X, (L.c x q aPen : ℝ) = (P.P0 : ℝ) / (P.denom : ℝ) := by
    intro _x
    change ((if aPen.1 < P.q * P.N_buf then _ else P.P0 / P.denom) : ℝ) = _
    have hnot : ¬ aPen.1 < P.q * P.N_buf := by dsimp [aPen]; omega
    simp [hnot]
  simp_rw [hcost, ← Finset.sum_mul, hp.2, one_mul]
  exact le_rfl

private lemma permTest_g_le_main_add_buf (T : PermTest) {D r0 rt : ℚ} (hD0 : 0 < D) (hD1 : D < 1)
    (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0)
    {p : Fin (permTestToLossTable T D r0 rt).X → ℝ} (hp : IsProbDist p) :
    let P := compilerParamsOf T D r0 rt
    let p_main : Fin P.M0 → ℝ := fun m => ∑ y : Fin P.N_buf,
      p ⟨m.1 * P.N_buf + y.1, by
        have h1 : m.1 * P.N_buf + y.1 < P.M := by
          calc
            m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
            _ = (m.1 + 1) * P.N_buf := by ring
            _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2
        exact h1⟩
    let p_buf : Fin P.N_buf → ℝ := fun y => ∑ m : Fin P.M0,
      p ⟨m.1 * P.N_buf + y.1, by
        have h1 : m.1 * P.N_buf + y.1 < P.M := by
          calc
            m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
            _ = (m.1 + 1) * P.N_buf := by ring
            _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2
        exact h1⟩
    ∀ aBuf : Fin P.N_buf,
      g (permTestToLossTable T D r0 rt) p ≤
        ((Finset.univ.sup' (fin_univ_nonempty (by
            have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
            have hM0 : 0 < P.M0 := by
              unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq _) P.T_tag_pos
            positivity : 0 < P.M0 * P.M0 + P.M0 ^ P.q))
            (fun qIdx => mainBayesLoss T P qIdx p_main)) +
          ∑ y : Fin P.N_buf, p_buf y * (bufCostQ P y aBuf : ℝ)) / (P.denom : ℝ) := by
  intro P p_main p_buf aBuf
  set L := permTestToLossTable T D r0 rt
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  have hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
  have hden_pos : (0 : ℝ) < (P.denom : ℝ) := by exact_mod_cast P.denom_bounds.1
  have heq_X : L.X = P.M0 * P.N_buf := rfl
  have heq_Q : L.Q = P.M0 * P.M0 + P.M0 ^ P.q := rfl
  refine Finset.sup'_le (fin_univ_nonempty L.hQ) _ (fun q _ => ?_)
  let qIdx : Fin (P.M0 * P.M0 + P.M0 ^ P.q) := ⟨q.1, q.2⟩
  obtain ⟨aMain, _, haMain⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty hq_pos)
    (fun aM : Fin P.q => ∑ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qIdx.1 aM.1 : ℝ))
  have ha_lt : aMain.1 * P.N_buf + aBuf.1 < P.q * P.N_buf := by
    calc
      aMain.1 * P.N_buf + aBuf.1 < aMain.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left aBuf.2 _
      _ = (aMain.1 + 1) * P.N_buf := by ring
      _ ≤ P.q * P.N_buf := Nat.mul_le_mul_right _ aMain.2
  have ha_lt_A : aMain.1 * P.N_buf + aBuf.1 < L.A := by
    change aMain.1 * P.N_buf + aBuf.1 < 2 * (P.q * P.N_buf)
    omega
  let act : Fin L.A := ⟨aMain.1 * P.N_buf + aBuf.1, ha_lt_A⟩
  refine le_trans (Finset.inf'_le (fun a : Fin L.A => ∑ x : Fin L.X, p x * (L.c x q a : ℝ))
    (Finset.mem_univ act)) ?_
  have hact_div : act.1 / P.N_buf = aMain.1 := by
    dsimp [act]; rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN_pos,
      Nat.div_eq_of_lt aBuf.2, zero_add]
  have hact_mod : act.1 % P.N_buf = aBuf.1 := by
    dsimp [act]; rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt aBuf.2]
  let e : Fin P.M0 × Fin P.N_buf ≃ Fin L.X :=
    { toFun := fun my => ⟨my.1.1 * P.N_buf + my.2.1, by
        rw [heq_X]
        calc
          my.1.1 * P.N_buf + my.2.1 < my.1.1 * P.N_buf + P.N_buf :=
            Nat.add_lt_add_left my.2.2 _
          _ = (my.1.1 + 1) * P.N_buf := by ring
          _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ my.1.2⟩
      invFun := fun x => (⟨x.1 / P.N_buf, Nat.div_lt_of_lt_mul (by
        rw [mul_comm]; exact lt_of_lt_of_eq x.2 heq_X)⟩,
        ⟨x.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩)
      left_inv := fun my => by
        ext
        · simp [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN_pos, Nat.div_eq_of_lt my.2.2]
        · simp [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt my.2.2]
      right_inv := fun x => by
        ext; simp [Nat.div_add_mod] }
  have hsum_split : ∑ x : Fin L.X, p x * (L.c x q act : ℝ) =
      ((∑ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qIdx.1 aMain.1 : ℝ)) +
        ∑ y : Fin P.N_buf, p_buf y * (bufCostQ P y aBuf : ℝ)) / (P.denom : ℝ) := by
    rw [← Equiv.sum_comp e]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ m : Fin P.M0, ∀ y : Fin P.N_buf,
        p (e (m, y)) * (L.c (e (m, y)) q act : ℝ) =
        p (e (m, y)) * ((mainQuestionCostQ T P m.1 qIdx.1 aMain.1 : ℝ) +
          (bufCostQ P y aBuf : ℝ)) / (P.denom : ℝ) := by
      intro m y
      have hdiv : (e (m, y)).1 / P.N_buf = m.1 := by
        dsimp [e]; rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN_pos,
          Nat.div_eq_of_lt y.2, zero_add]
      have hmod : (e (m, y)).1 % P.N_buf = y.1 := by
        dsimp [e]; rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.2]
      change p (e (m, y)) * ((if act.1 < P.q * P.N_buf then
          (mainQuestionCostQ T P ((e (m, y)).1 / P.N_buf) q.1 (act.1 / P.N_buf) +
            bufCostQ P ⟨(e (m, y)).1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
              ⟨act.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩) / P.denom
          else P.P0 / P.denom) : ℝ) = _
      have hy_fin : (⟨(e (m, y)).1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ : Fin P.N_buf) = y := by
        ext; exact hmod
      have ha_fin : (⟨act.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ : Fin P.N_buf) = aBuf := by
        ext; exact hact_mod
      simp only [ha_lt, ↓reduceIte, hdiv, hact_div, hy_fin, ha_fin, Rat.cast_div, Rat.cast_add]
      ring
    simp_rw [hterm, ← finset_sum_div]
    congr 1
    have hsplit_my : ∑ m : Fin P.M0, ∑ y : Fin P.N_buf,
        p (e (m, y)) * ((mainQuestionCostQ T P m.1 qIdx.1 aMain.1 : ℝ) +
          (bufCostQ P y aBuf : ℝ)) =
        (∑ m : Fin P.M0, ∑ y : Fin P.N_buf,
          p (e (m, y)) * (mainQuestionCostQ T P m.1 qIdx.1 aMain.1 : ℝ)) +
        ∑ m : Fin P.M0, ∑ y : Fin P.N_buf, p (e (m, y)) * (bufCostQ P y aBuf : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun m _ => by rw [← Finset.sum_add_distrib]; refine
        Finset.sum_congr rfl (fun y _ => by ring))
    rw [hsplit_my]
    congr 1
    · refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [← Finset.sum_mul]; rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [← Finset.sum_mul]; rfl
  rw [hsum_split]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  have hmbl : (∑ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qIdx.1 aMain.1 : ℝ)) =
      mainBayesLoss T P qIdx p_main := haMain.symm
  rw [hmbl]
  have hsup := Finset.le_sup' (fun q' : Fin (P.M0 * P.M0 + P.M0 ^ P.q) =>
      mainBayesLoss T P q' p_main) (Finset.mem_univ qIdx)
  linarith

lemma mainIdxEncode_eta (P : CompilerParams) (m : Fin P.M0) :
    mainIdxEncode P (mainRaw P m.1) (mainSig P m.1) (mainTag P m.1) = m := by
  unfold mainIdxEncode mainRaw mainSig mainTag
  set hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  set L : ℕ := 4 + P.lSig
  have hu : (fun i : Fin L => if h : i.1 < 4 then
      natToTuple hq L (m.1 % P.q ^ L) ⟨i.1, by omega⟩
      else natToTuple hq L (m.1 % P.q ^ L) ⟨4 + (i.1 - 4), by omega⟩) =
      natToTuple hq L (m.1 % P.q ^ L) := by
    ext i
    by_cases hi : i.1 < 4
    · simp [hi]
    · have heq : (⟨4 + (i.1 - 4), by omega⟩ : Fin L) = i := by ext; omega
      simp [hi, heq]
  rw [hu, tupleToNat_natToTuple hq L (m.1 % P.q ^ L) (Nat.mod_lt _ (pow_pos hq L))]
  have hdiv_lt : m.1 / P.q ^ L < P.T_tag := by
    have hm := m.2
    unfold CompilerParams.M0 at hm
    exact Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hm)
  ext
  rw [Nat.mod_eq_of_lt hdiv_lt, Nat.div_add_mod']

private lemma findAffineDatum_shift_any_imp (q j d3 dm : ℕ) (hq : 0 < q) (obsA obsB : ℕ → ℕ)
    (hA_lt : ∀ t : Fin q, obsA t.1 < q)
    (hrel : ∀ t : Fin q, obsB ((t.1 + d3) % q) = (obsA t.1 + dm) % q)
    (hex : ∃ γB < q, q - 1 ≤
      ((List.range q).filter (fun t => decide (affineMarker q j γB t = obsB t))).length) :
    ∃ γA < q, q - 1 ≤
      ((List.range q).filter (fun t => decide (affineMarker q j γA t = obsA t))).length := by
  obtain ⟨γB, _, hcnt⟩ := hex
  let γA := (γB + (2 * j + 1) * d3 + (q - dm % q)) % q
  refine ⟨γA, Nat.mod_lt _ hq, ?_⟩
  rw [list_range_filter_len_eq_fin_card] at hcnt ⊢
  let f : Fin q → Fin q := fun t => ⟨(t.1 + d3) % q, Nat.mod_lt _ hq⟩
  let g : Fin q → Fin q := fun t' => ⟨(t'.1 + (q - d3 % q)) % q, Nat.mod_lt _ hq⟩
  have hfg : ∀ t' : Fin q, f (g t') = t' := by
    intro t'; ext; dsimp [f, g]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hd_lt : d3 % q < q := Nat.mod_lt _ hq
    have hmod := Nat.div_add_mod d3 q
    rw [show t'.1 + (q - d3 % q) + d3 = t'.1 + (d3 / q + 1) * q from by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t'.2]
  have hgf : ∀ t : Fin q, g (f t) = t := by
    intro t; ext; dsimp [f, g]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hd_lt : d3 % q < q := Nat.mod_lt _ hq
    have hmod := Nat.div_add_mod d3 q
    rw [show t.1 + d3 + (q - d3 % q) = t.1 + (d3 / q + 1) * q from by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.2]
  have hcard_eq : (Finset.univ.filter (fun t' : Fin q =>
      decide (affineMarker q j γB t'.1 = obsB t'.1) = true)).card =
      (Finset.univ.filter (fun t : Fin q =>
      decide (affineMarker q j γB (f t).1 = obsB (f t).1) = true)).card := by
    symm
    refine Finset.card_nbij' f g ?_ ?_ (fun t _ => hgf t) (fun t' _ => hfg t')
    · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht
    · intro t' ht'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht' ⊢
      rwa [hfg t']
  rw [hcard_eq] at hcnt
  refine le_trans hcnt (Finset.card_le_card (fun t ht => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at ht ⊢
  have hm_eq : affineMarker q j γB (f t).1 = (obsA t.1 + dm) % q := ht.trans (hrel t)
  have haff : affineMarker q j γB (f t).1 = (affineMarker q j γA t.1 + dm) % q := by
    unfold affineMarker γA; dsimp [f]
    have hdm_lt : dm % q < q := Nat.mod_lt _ hq
    have hmod := Nat.div_add_mod dm q
    have hsum1 : ((2 * j + 1) * t.1 + (γB + (2 * j + 1) * d3 + (q - dm % q)) + dm) =
        ((2 * j + 1) * (t.1 + d3) + γB) + (dm / q + 1) * q := by
      have h1 : (q - dm % q) + dm = (dm / q + 1) * q := by omega
      calc
        (2 * j + 1) * t.1 + (γB + (2 * j + 1) * d3 + (q - dm % q)) + dm
            = (2 * j + 1) * t.1 + (2 * j + 1) * d3 + γB + ((q - dm % q) + dm) := by ring
        _ = (2 * j + 1) * (t.1 + d3) + γB + (dm / q + 1) * q := by rw [h1]; ring
    calc
      ((2 * j + 1) * ((t.1 + d3) % q) + γB) % q
          = ((2 * j + 1) * (t.1 + d3) + γB) % q := by
            rw [Nat.add_mod, Nat.mul_mod (2 * j + 1), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      _ = (((2 * j + 1) * (t.1 + d3) + γB) + (dm / q + 1) * q) % q :=
            (Nat.add_mul_mod_self_right _ _ _).symm
      _ = ((2 * j + 1) * t.1 + (γB + (2 * j + 1) * d3 + (q - dm % q)) + dm) % q := by
            rw [hsum1]
      _ = ((2 * j + 1) * t.1 + (γB + (2 * j + 1) * d3 + (q - dm % q)) % q + dm) % q := by
            rw [Nat.add_mod _ dm, Nat.add_mod ((2 * j + 1) * t.1), Nat.mod_mod,
              ← Nat.add_mod ((2 * j + 1) * t.1), ← Nat.add_mod _ dm]
      _ = (((2 * j + 1) * t.1 + γA) % q + dm) % q := by
            rw [Nat.add_mod _ dm, Nat.mod_mod, ← Nat.add_mod _ dm]
  have hmod_cancel : (affineMarker q j γA t.1 + dm) % q = (obsA t.1 + dm) % q := by
    rw [← haff, hm_eq]
  have hlt1 : affineMarker q j γA t.1 < q := Nat.mod_lt _ hq
  have hlt2 : obsA t.1 < q := hA_lt t
  have hdm_lt : dm % q < q := Nat.mod_lt _ hq
  have hmod := Nat.div_add_mod dm q
  have hcancel : ∀ x : ℕ, x < q → (x + dm + (q - dm % q)) % q = x := fun x hx => by
    rw [show x + dm + (q - dm % q) = x + (dm / q + 1) * q from by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  calc
    affineMarker q j γA t.1
        = ((affineMarker q j γA t.1 + dm) + (q - dm % q)) % q := (hcancel _ hlt1).symm
    _ = ((affineMarker q j γA t.1 + dm) % q + (q - dm % q)) % q := by
          rw [Nat.add_mod _ (q - dm % q), Nat.mod_mod, ← Nat.add_mod _ (q - dm % q)]
    _ = ((obsA t.1 + dm) % q + (q - dm % q)) % q := by rw [hmod_cancel]
    _ = ((obsA t.1 + dm) + (q - dm % q)) % q := by
          rw [Nat.add_mod _ (q - dm % q), Nat.mod_mod, ← Nat.add_mod _ (q - dm % q)]
    _ = obsA t.1 := hcancel _ hlt2

private lemma findAffineDatum_shift_eq (q mWords : ℕ) (hq : 0 < q) (d3 dm : ℕ)
    (obs1 obs2 : ℕ → ℕ)
    (h1_lt : ∀ t : Fin q, obs1 t.1 < q) (h2_lt : ∀ t : Fin q, obs2 t.1 < q)
    (hrel : ∀ t : Fin q, obs2 ((t.1 + d3) % q) = (obs1 t.1 + dm) % q) :
    findAffineDatum q mWords obs2 = findAffineDatum q mWords obs1 := by
  unfold findAffineDatum
  congr 1; funext j
  simp only [Bool.eq_iff_iff, List.any_iff_exists, List.mem_range, decide_eq_true_eq]
  constructor
  · exact findAffineDatum_shift_any_imp q j d3 dm hq obs1 obs2 h1_lt hrel
  · refine findAffineDatum_shift_any_imp q j (q - d3 % q) (q - dm % q) hq obs2 obs1 h2_lt ?_
    intro t'
    let t : Fin q := ⟨(t'.1 + (q - d3 % q)) % q, Nat.mod_lt _ hq⟩
    have htf : (t.1 + d3) % q = t'.1 := by
      dsimp [t]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hd_lt : d3 % q < q := Nat.mod_lt _ hq
      have hmod := Nat.div_add_mod d3 q
      rw [show t'.1 + (q - d3 % q) + d3 = t'.1 + (d3 / q + 1) * q from by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t'.2]
    have h1 := hrel t
    rw [htf] at h1
    have hdm_lt : dm % q < q := Nat.mod_lt _ hq
    have hmod := Nat.div_add_mod dm q
    calc
      obs1 t.1 = (obs1 t.1 + (dm / q + 1) * q) % q := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (h1_lt t)]
      _ = (obs1 t.1 + dm + (q - dm % q)) % q := by
            congr 1; omega
      _ = ((obs1 t.1 + dm) % q + (q - dm % q)) % q := by
            rw [Nat.add_mod _ (q - dm % q), Nat.mod_mod, ← Nat.add_mod _ (q - dm % q)]
      _ = (obs2 t'.1 + (q - dm % q)) % q := by rw [← h1]

/-- Permutation on `Fin P.M0` shifting `(raw, sig, tag)` by `(dRaw, dSig, dTag)`. -/
def shiftPermM (P : CompilerParams) (dRaw : Fin 4 → Fin P.q)
    (dSig : Fin P.lSig → Fin P.q) (dTag : Fin P.T_tag) : Equiv.Perm (Fin P.M0) where
  toFun m := mainIdxEncode P (fun r => mainRaw P m.1 r + dRaw r)
    (fun ℓ => mainSig P m.1 ℓ + dSig ℓ) (mainTag P m.1 + dTag)
  invFun m := mainIdxEncode P (fun r => mainRaw P m.1 r - dRaw r)
    (fun ℓ => mainSig P m.1 ℓ - dSig ℓ) (mainTag P m.1 - dTag)
  left_inv m := by
    simp only [mainRaw_mainIdxEncode, mainSig_mainIdxEncode, mainTag_mainIdxEncode,
      add_sub_cancel_right]
    exact mainIdxEncode_eta P m
  right_inv m := by
    simp only [mainRaw_mainIdxEncode, mainSig_mainIdxEncode, mainTag_mainIdxEncode,
      sub_add_cancel]
    exact mainIdxEncode_eta P m

private lemma shiftPermM_fields (P : CompilerParams) (dRaw : Fin 4 → Fin P.q)
    (dSig : Fin P.lSig → Fin P.q) (dTag : Fin P.T_tag) (m : Fin P.M0) :
    (∀ r, mainRaw P (shiftPermM P dRaw dSig dTag m).1 r = mainRaw P m.1 r + dRaw r) ∧
    (∀ ℓ, mainSig P (shiftPermM P dRaw dSig dTag m).1 ℓ = mainSig P m.1 ℓ + dSig ℓ) ∧
    mainTag P (shiftPermM P dRaw dSig dTag m).1 = mainTag P m.1 + dTag :=
  ⟨fun r => mainRaw_mainIdxEncode P _ _ _ r,
   fun ℓ => mainSig_mainIdxEncode P _ _ _ ℓ,
   mainTag_mainIdxEncode P _ _ _⟩

/-- Permutation on `Fin P.M` shifting `(raw, sig, tag, buf)` by decoded shift `s : Fin P.M`. -/
def shiftPermX (P : CompilerParams) (s : Fin P.M) : Equiv.Perm (Fin P.M) :=
  let hN := P.N_buf_bounds.1
  let ms := s.1 / P.N_buf
  let bs : Fin P.N_buf := ⟨s.1 % P.N_buf, Nat.mod_lt _ hN⟩
  let σM := shiftPermM P (mainRaw P ms) (mainSig P ms) (mainTag P ms)
  { toFun := fun x =>
      let m : Fin P.M0 := ⟨x.1 / P.N_buf, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact x.2)⟩
      let b : Fin P.N_buf := ⟨x.1 % P.N_buf, Nat.mod_lt _ hN⟩
      ⟨(σM m).1 * P.N_buf + (b + bs).1, by
        unfold CompilerParams.M
        calc
          (σM m).1 * P.N_buf + (b + bs).1 < (σM m).1 * P.N_buf + P.N_buf :=
            Nat.add_lt_add_left (b + bs).2 _
          _ = ((σM m).1 + 1) * P.N_buf := by ring
          _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ (σM m).2⟩
    invFun := fun x =>
      let m : Fin P.M0 := ⟨x.1 / P.N_buf, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact x.2)⟩
      let b : Fin P.N_buf := ⟨x.1 % P.N_buf, Nat.mod_lt _ hN⟩
      ⟨(σM.symm m).1 * P.N_buf + (b - bs).1, by
        unfold CompilerParams.M
        calc
          (σM.symm m).1 * P.N_buf + (b - bs).1 < (σM.symm m).1 * P.N_buf + P.N_buf :=
            Nat.add_lt_add_left (b - bs).2 _
          _ = ((σM.symm m).1 + 1) * P.N_buf := by ring
          _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ (σM.symm m).2⟩
    left_inv := fun x => by
      dsimp
      have hdiv : ∀ (a : Fin P.M0) (c : Fin P.N_buf), (a.1 * P.N_buf + c.1) / P.N_buf = a.1 :=
        fun a c => by
          rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt c.2, zero_add]
      have hmod : ∀ (a : Fin P.M0) (c : Fin P.N_buf), (a.1 * P.N_buf + c.1) % P.N_buf = c.1 :=
        fun a c => by
          rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2]
      ext
      simp only [hdiv, hmod, Fin.eta, Equiv.symm_apply_apply, add_sub_cancel_right]
      exact Nat.div_add_mod' x.1 P.N_buf
    right_inv := fun x => by
      dsimp
      have hdiv : ∀ (a : Fin P.M0) (c : Fin P.N_buf), (a.1 * P.N_buf + c.1) / P.N_buf = a.1 :=
        fun a c => by
          rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt c.2, zero_add]
      have hmod : ∀ (a : Fin P.M0) (c : Fin P.N_buf), (a.1 * P.N_buf + c.1) % P.N_buf = c.1 :=
        fun a c => by
          rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2]
      ext
      simp only [hdiv, hmod, Fin.eta, Equiv.apply_symm_apply, sub_add_cancel]
      exact Nat.div_add_mod' x.1 P.N_buf }

private lemma shiftPermX_transitive_unique (P : CompilerParams) (x0 y : Fin P.M) :
    ∃! s : Fin P.M, shiftPermX P s x0 = y := by
  have hN := P.N_buf_bounds.1
  let m0 : Fin P.M0 := ⟨x0.1 / P.N_buf, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact x0.2)⟩
  let b0 : Fin P.N_buf := ⟨x0.1 % P.N_buf, Nat.mod_lt _ hN⟩
  let m1 : Fin P.M0 := ⟨y.1 / P.N_buf, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact y.2)⟩
  let b1 : Fin P.N_buf := ⟨y.1 % P.N_buf, Nat.mod_lt _ hN⟩
  let ms := mainIdxEncode P (fun r => mainRaw P m1.1 r - mainRaw P m0.1 r)
    (fun ℓ => mainSig P m1.1 ℓ - mainSig P m0.1 ℓ) (mainTag P m1.1 - mainTag P m0.1)
  let bs := b1 - b0
  let s : Fin P.M := ⟨ms.1 * P.N_buf + bs.1, by
    unfold CompilerParams.M
    calc
      ms.1 * P.N_buf + bs.1 < ms.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left bs.2 _
      _ = (ms.1 + 1) * P.N_buf := by ring
      _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ ms.2⟩
  refine ⟨s, ?_, ?_⟩
  · ext
    have hs_div : s.1 / P.N_buf = ms.1 := by
      dsimp [s]; rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN,
        Nat.div_eq_of_lt bs.2, zero_add]
    have hs_mod : s.1 % P.N_buf = bs.1 := by
      dsimp [s]; rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bs.2]
    dsimp [shiftPermX]
    rw [hs_div, hs_mod]
    have hσM : shiftPermM P (mainRaw P ms.1) (mainSig P ms.1) (mainTag P ms.1) m0 = m1 := by
      unfold shiftPermM
      dsimp [ms]
      simp only [mainRaw_mainIdxEncode, mainSig_mainIdxEncode, mainTag_mainIdxEncode,
        sub_add_cancel]
      exact mainIdxEncode_eta P m1
    rw [hσM]
    have hb : (⟨s.1 % P.N_buf, Nat.mod_lt _ hN⟩ : Fin P.N_buf) = bs := by ext; exact hs_mod
    have hadd : b0 + bs = b1 := sub_add_cancel b1 b0
    dsimp [b0, b1, bs] at hadd ⊢
    rw [hadd]
    exact Nat.div_add_mod' y.1 P.N_buf
  · intro s' hs'
    have hs'_div : s'.1 / P.N_buf < P.M0 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact s'.2)
    have hx_eq : (shiftPermX P s' x0).1 = y.1 := congrArg Fin.val hs'
    have hdiv_y : ((shiftPermX P s' x0).1) / P.N_buf = y.1 / P.N_buf := congrArg (· / P.N_buf) hx_eq
    have hmod_y : ((shiftPermX P s' x0).1) % P.N_buf = y.1 % P.N_buf := congrArg (· % P.N_buf) hx_eq
    dsimp [shiftPermX] at hdiv_y hmod_y
    rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt (Fin.isLt _),
      zero_add] at hdiv_y
    rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fin.isLt _)] at hmod_y
    have hσ_eq : shiftPermM P (mainRaw P (s'.1 / P.N_buf)) (mainSig P (s'.1 / P.N_buf))
        (mainTag P (s'.1 / P.N_buf)) m0 = m1 := Fin.ext hdiv_y
    have hfields := shiftPermM_fields P (mainRaw P (s'.1 / P.N_buf))
      (mainSig P (s'.1 / P.N_buf)) (mainTag P (s'.1 / P.N_buf)) m0
    have hr_s : ∀ r, mainRaw P (s'.1 / P.N_buf) r = mainRaw P m1.1 r - mainRaw P m0.1 r := by
      intro r
      have h1 := hfields.1 r
      rw [hσ_eq] at h1
      exact eq_sub_of_add_eq' h1.symm
    have hsg_s : ∀ ℓ, mainSig P (s'.1 / P.N_buf) ℓ = mainSig P m1.1 ℓ - mainSig P m0.1 ℓ := by
      intro ℓ
      have h1 := hfields.2.1 ℓ
      rw [hσ_eq] at h1
      exact eq_sub_of_add_eq' h1.symm
    have htg_s : mainTag P (s'.1 / P.N_buf) = mainTag P m1.1 - mainTag P m0.1 := by
      have h1 := hfields.2.2
      rw [hσ_eq] at h1
      exact eq_sub_of_add_eq' h1.symm
    have hm_s' : (⟨s'.1 / P.N_buf, hs'_div⟩ : Fin P.M0) = ms := by
      rw [← mainIdxEncode_eta P ⟨s'.1 / P.N_buf, hs'_div⟩]
      dsimp [ms]
      congr 1 <;> [exact funext hr_s; exact funext hsg_s; exact htg_s]
    have hb_s' : (⟨s'.1 % P.N_buf, Nat.mod_lt _ hN⟩ : Fin P.N_buf) = bs := by
      have hb_eq : b0 + ⟨s'.1 % P.N_buf, Nat.mod_lt _ hN⟩ = b1 := Fin.ext hmod_y
      dsimp [bs]
      exact eq_sub_of_add_eq' hb_eq
    ext
    dsimp [s]
    rw [← congrArg Fin.val hm_s', ← congrArg Fin.val hb_s']
    exact Nat.div_add_mod' s'.1 P.N_buf

private lemma empiricalCounts_perm_image {q : ℕ} (σ : Equiv.Perm (Fin q)) (vals : Fin q → Fin q)
    (x : Fin q) :
    empiricalCounts q (fun r => σ (vals r)) (σ x) = empiricalCounts q vals x := by
  unfold empiricalCounts
  congr 1; ext r; simp [σ.apply_eq_iff_eq]

private lemma dU_empQ_perm {q : ℕ} (σ : Equiv.Perm (Fin q)) (vals : Fin q → Fin q) :
    dU_empQ q (fun r => σ (vals r)) = dU_empQ q vals := by
  unfold dU_empQ
  congr 1
  refine congrArg Nat.cast ?_
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [empiricalCounts_perm_image]

private lemma V_empQ_perm {q : ℕ} (σ : Equiv.Perm (Fin q)) (vals : Fin q → Fin q) :
    V_empQ q (fun r => σ (vals r)) = V_empQ q vals := by
  unfold V_empQ
  have hsup : Finset.univ.sup (empiricalCounts q (fun r => σ (vals r))) =
      Finset.univ.sup (empiricalCounts q vals) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le (fun y _ => ?_)
      rw [← σ.apply_symm_apply y, empiricalCounts_perm_image]
      exact Finset.le_sup (Finset.mem_univ (σ.symm y))
    · refine Finset.sup_le (fun x _ => ?_)
      rw [← empiricalCounts_perm_image σ vals x]
      exact Finset.le_sup (Finset.mem_univ (σ x))
  rw [hsup, dU_empQ_perm]

private lemma F_empQ_perm {q : ℕ} (σ : Equiv.Perm (Fin q)) (vals : Fin q → Fin q) :
    F_empQ q (fun r => σ (vals r)) = F_empQ q vals := by
  unfold F_empQ; rw [dU_empQ_perm]

private lemma isNearPrototypeQ_perm {q : ℕ} (σ : Equiv.Perm (Fin q)) (vals : Fin q → Fin q) :
    isNearPrototypeQ q (fun r => σ (vals r)) = isNearPrototypeQ q vals := by
  unfold isNearPrototypeQ
  have hsup : Finset.univ.sup (empiricalCounts q (fun r => σ (vals r))) =
      Finset.univ.sup (empiricalCounts q vals) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le (fun y _ => ?_)
      rw [← σ.apply_symm_apply y, empiricalCounts_perm_image]
      exact Finset.le_sup (Finset.mem_univ (σ.symm y))
    · refine Finset.sup_le (fun x _ => ?_)
      rw [← empiricalCounts_perm_image σ vals x]
      exact Finset.le_sup (Finset.mem_univ (σ x))
  rw [hsup, dU_empQ_perm]

private lemma isPureTuple_perm {q : ℕ} (hq : 0 < q) (σ : Equiv.Perm (Fin q))
    (vals : Fin q → Fin q) :
    isPureTuple q hq (fun r => σ (vals r)) = isPureTuple q hq vals := by
  unfold isPureTuple; simp [σ.apply_eq_iff_eq]

private lemma isLatinTuple_perm {q : ℕ} (σ : Equiv.Perm (Fin q)) (vals : Fin q → Fin q) :
    isLatinTuple q (fun r => σ (vals r)) = isLatinTuple q vals := by
  unfold isLatinTuple
  simp only [Bool.eq_iff_iff, decide_eq_true_eq]
  constructor
  · intro h x; obtain ⟨r, hr⟩ := h (σ x); exact ⟨r, σ.injective hr⟩
  · intro h y; obtain ⟨r, hr⟩ := h (σ.symm y); exact ⟨r, by rw [hr, σ.apply_symm_apply]⟩

private lemma shiftPermX_table_equiv (T : PermTest) (D r0 rt : ℚ)
    (s : Fin (permTestToLossTable T D r0 rt).X) :
    let L := permTestToLossTable T D r0 rt
    let P := compilerParamsOf T D r0 rt
    ∃ (qShift : Equiv.Perm (Fin L.Q)) (aShift : Fin L.Q → Equiv.Perm (Fin L.A)),
      ∀ x q a, L.c (shiftPermX P s x) (qShift q) (aShift q a) = L.c x q a := by
  intro L P
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  have hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
  let ms := s.1 / P.N_buf
  let bs : Fin P.N_buf := ⟨s.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
  let dRaw := mainRaw P ms
  let dSig := mainSig P ms
  let dTag := mainTag P ms
  let σM : Equiv.Perm (Fin P.M0) := shiftPermM P dRaw dSig dTag
  let qFun : Equiv.Perm (Fin P.M0) → Fin L.Q → Fin L.Q := fun π q =>
    if hq : q.1 < P.M0 * P.M0 then
      let m1 : Fin P.M0 := ⟨q.1 / P.M0, Nat.div_lt_of_lt_mul hq⟩
      let m2 : Fin P.M0 := ⟨q.1 % P.M0, Nat.mod_lt _ hM0_pos⟩
      ⟨(π m1).1 * P.M0 + (π m2).1, by
        change (π m1).1 * P.M0 + (π m2).1 < P.M0 * P.M0 + P.M0 ^ P.q
        have hlt : (π m1).1 * P.M0 + (π m2).1 < P.M0 * P.M0 := by
          calc
            (π m1).1 * P.M0 + (π m2).1 < (π m1).1 * P.M0 + P.M0 := Nat.add_lt_add_left (π m2).2 _
            _ = ((π m1).1 + 1) * P.M0 := by ring
            _ ≤ P.M0 * P.M0 := Nat.mul_le_mul_right _ (π m1).2
        omega⟩
    else
      let pIdx := q.1 - P.M0 * P.M0
      let xs := natToTuple hM0_pos P.q pIdx
      let tup := tupleToNat P.M0 P.q (fun r => π (xs r))
      ⟨P.M0 * P.M0 + tup, by
        change P.M0 * P.M0 + tup < P.M0 * P.M0 + P.M0 ^ P.q
        have htup := tupleToNat_lt hM0_pos P.q (fun r => π (xs r))
        omega⟩
  have hqFun_comp : ∀ (π₁ π₂ : Equiv.Perm (Fin P.M0)) (q : Fin L.Q),
      qFun π₁ (qFun π₂ q) = qFun (π₁ * π₂) q := by
    intro π₁ π₂ q
    by_cases hq : q.1 < P.M0 * P.M0
    · dsimp [qFun]
      have hlt2 : (π₂ ⟨q.1 / P.M0, Nat.div_lt_of_lt_mul hq⟩).1 * P.M0 +
          (π₂ ⟨q.1 % P.M0, Nat.mod_lt _ hM0_pos⟩).1 < P.M0 * P.M0 := by
        calc
          _ < (π₂ ⟨q.1 / P.M0, Nat.div_lt_of_lt_mul hq⟩).1 * P.M0 + P.M0 :=
            Nat.add_lt_add_left (Fin.isLt _) _
          _ = ((π₂ ⟨q.1 / P.M0, Nat.div_lt_of_lt_mul hq⟩).1 + 1) * P.M0 := by ring
          _ ≤ P.M0 * P.M0 := Nat.mul_le_mul_right _ (Fin.isLt _)
      simp only [hq, ↓reduceDIte, hlt2]
      ext
      have hdiv : ((π₂ ⟨q.1 / P.M0, Nat.div_lt_of_lt_mul hq⟩).1 * P.M0 +
          (π₂ ⟨q.1 % P.M0, Nat.mod_lt _ hM0_pos⟩).1) / P.M0 =
          (π₂ ⟨q.1 / P.M0, Nat.div_lt_of_lt_mul hq⟩).1 := by
        rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hM0_pos,
          Nat.div_eq_of_lt (Fin.isLt _), zero_add]
      have hmod : ((π₂ ⟨q.1 / P.M0, Nat.div_lt_of_lt_mul hq⟩).1 * P.M0 +
          (π₂ ⟨q.1 % P.M0, Nat.mod_lt _ hM0_pos⟩).1) % P.M0 =
          (π₂ ⟨q.1 % P.M0, Nat.mod_lt _ hM0_pos⟩).1 := by
        rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fin.isLt _)]
      have hm1 : (⟨((π₂ ⟨q.1 / P.M0, Nat.div_lt_of_lt_mul hq⟩).1 * P.M0 +
          (π₂ ⟨q.1 % P.M0, Nat.mod_lt _ hM0_pos⟩).1) / P.M0,
          Nat.div_lt_of_lt_mul hlt2⟩ : Fin P.M0) = π₂ ⟨q.1 / P.M0, Nat.div_lt_of_lt_mul hq⟩ := by
        ext; exact hdiv
      have hm2 : (⟨((π₂ ⟨q.1 / P.M0, Nat.div_lt_of_lt_mul hq⟩).1 * P.M0 +
          (π₂ ⟨q.1 % P.M0, Nat.mod_lt _ hM0_pos⟩).1) % P.M0,
          Nat.mod_lt _ hM0_pos⟩ : Fin P.M0) = π₂ ⟨q.1 % P.M0, Nat.mod_lt _ hM0_pos⟩ := by
        ext; exact hmod
      rw [hm1, hm2]; rfl
    · dsimp [qFun]
      have htup2 : tupleToNat P.M0 P.q (fun r => π₂ (natToTuple hM0_pos P.q (q.1 - P.M0 *
          P.M0) r)) <
          P.M0 ^ P.q := tupleToNat_lt hM0_pos P.q _
      have hge2 : ¬ (P.M0 * P.M0 + tupleToNat P.M0 P.q
          (fun r => π₂ (natToTuple hM0_pos P.q (q.1 - P.M0 * P.M0) r)) < P.M0 * P.M0) := by omega
      simp only [hq, ↓reduceDIte, hge2]
      ext
      rw [show P.M0 * P.M0 + tupleToNat P.M0 P.q _ - P.M0 * P.M0 =
          tupleToNat P.M0 P.q (fun r => π₂ (natToTuple hM0_pos P.q (q.1 - P.M0 * P.M0) r)) from by
          omega]
      rw [natToTuple_tupleToNat hM0_pos P.q]
      rfl
  have hqFun_one : ∀ q : Fin L.Q, qFun 1 q = q := by
    intro q
    by_cases hq : q.1 < P.M0 * P.M0
    · dsimp [qFun]; simp only [hq, ↓reduceDIte, Equiv.Perm.one_apply]
      ext; exact Nat.div_add_mod' q.1 P.M0
    · dsimp [qFun]; simp only [hq, ↓reduceDIte, Equiv.Perm.one_apply]
      have hlt_q : q.1 - P.M0 * P.M0 < P.M0 ^ P.q := by
        have hq' : q.1 < P.M0 * P.M0 + P.M0 ^ P.q := q.2
        omega
      ext
      rw [tupleToNat_natToTuple hM0_pos P.q (q.1 - P.M0 * P.M0) hlt_q]
      omega
  let qShift : Equiv.Perm (Fin L.Q) :=
    { toFun := qFun σM
      invFun := qFun σM.symm
      left_inv := fun q => by
        change qFun (σM⁻¹ * σM) q = q
        rw [inv_mul_cancel, hqFun_one]
      right_inv := fun q => by
        change qFun (σM * σM⁻¹) q = q
        rw [mul_inv_cancel, hqFun_one] }
  let aShift : Fin L.Q → Equiv.Perm (Fin L.A) := fun _ =>
    { toFun := fun a =>
        if ha : a.1 < P.q * P.N_buf then
          let aM := a.1 / P.N_buf
          let aB : Fin P.N_buf := ⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
          ⟨aM * P.N_buf + (aB + bs).1, by
            change aM * P.N_buf + (aB + bs).1 < 2 * (P.q * P.N_buf)
            have haM : aM < P.q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ha)
            calc
              aM * P.N_buf + (aB + bs).1 < aM * P.N_buf + P.N_buf :=
                Nat.add_lt_add_left (aB + bs).2 _
              _ = (aM + 1) * P.N_buf := by ring
              _ ≤ P.q * P.N_buf := Nat.mul_le_mul_right _ haM
              _ < 2 * (P.q * P.N_buf) := by
                have hpos : 0 < P.q * P.N_buf := Nat.mul_pos hq_pos hN_pos
                omega⟩
        else a
      invFun := fun a =>
        if ha : a.1 < P.q * P.N_buf then
          let aM := a.1 / P.N_buf
          let aB : Fin P.N_buf := ⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
          ⟨aM * P.N_buf + (aB - bs).1, by
            change aM * P.N_buf + (aB - bs).1 < 2 * (P.q * P.N_buf)
            have haM : aM < P.q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ha)
            calc
              aM * P.N_buf + (aB - bs).1 < aM * P.N_buf + P.N_buf :=
                Nat.add_lt_add_left (aB - bs).2 _
              _ = (aM + 1) * P.N_buf := by ring
              _ ≤ P.q * P.N_buf := Nat.mul_le_mul_right _ haM
              _ < 2 * (P.q * P.N_buf) := by
                have hpos : 0 < P.q * P.N_buf := Nat.mul_pos hq_pos hN_pos
                omega⟩
        else a
      left_inv := fun a => by
        by_cases ha : a.1 < P.q * P.N_buf
        · have haM : a.1 / P.N_buf < P.q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ha)
          have hlt' : (a.1 / P.N_buf) * P.N_buf +
              (⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ + bs).1 < P.q * P.N_buf := by
            calc
              _ < (a.1 / P.N_buf) * P.N_buf + P.N_buf := Nat.add_lt_add_left (Fin.isLt _) _
              _ = (a.1 / P.N_buf + 1) * P.N_buf := by ring
              _ ≤ P.q * P.N_buf := Nat.mul_le_mul_right _ haM
          dsimp; simp only [ha, ↓reduceDIte, hlt']
          have hdiv : ((a.1 / P.N_buf) * P.N_buf +
              (⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ + bs).1) / P.N_buf = a.1 / P.N_buf := by
            rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN_pos,
              Nat.div_eq_of_lt (Fin.isLt _), zero_add]
          have hmod : ((a.1 / P.N_buf) * P.N_buf +
              (⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ + bs).1) % P.N_buf =
              (⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ + bs).1 := by
            rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fin.isLt _)]
          have hb_eq : (⟨((a.1 / P.N_buf) * P.N_buf +
              (⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ + bs).1) % P.N_buf,
              Nat.mod_lt _ hN_pos⟩ : Fin P.N_buf) =
              ⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ + bs := by ext; exact hmod
          ext; rw [hdiv, hb_eq, add_sub_cancel_right]
          exact Nat.div_add_mod' a.1 P.N_buf
        · dsimp; simp [ha]
      right_inv := fun a => by
        by_cases ha : a.1 < P.q * P.N_buf
        · have haM : a.1 / P.N_buf < P.q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ha)
          have hlt' : (a.1 / P.N_buf) * P.N_buf +
              (⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ - bs).1 < P.q * P.N_buf := by
            calc
              _ < (a.1 / P.N_buf) * P.N_buf + P.N_buf := Nat.add_lt_add_left (Fin.isLt _) _
              _ = (a.1 / P.N_buf + 1) * P.N_buf := by ring
              _ ≤ P.q * P.N_buf := Nat.mul_le_mul_right _ haM
          dsimp; simp only [ha, ↓reduceDIte, hlt']
          have hdiv : ((a.1 / P.N_buf) * P.N_buf +
              (⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ - bs).1) / P.N_buf = a.1 / P.N_buf := by
            rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN_pos,
              Nat.div_eq_of_lt (Fin.isLt _), zero_add]
          have hmod : ((a.1 / P.N_buf) * P.N_buf +
              (⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ - bs).1) % P.N_buf =
              (⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ - bs).1 := by
            rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fin.isLt _)]
          have hb_eq : (⟨((a.1 / P.N_buf) * P.N_buf +
              (⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ - bs).1) % P.N_buf,
              Nat.mod_lt _ hN_pos⟩ : Fin P.N_buf) =
              ⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ - bs := by ext; exact hmod
          ext; rw [hdiv, hb_eq, sub_add_cancel]
          exact Nat.div_add_mod' a.1 P.N_buf
        · dsimp; simp [ha] }
  refine ⟨qShift, aShift, fun x q a => ?_⟩
  by_cases ha : a.1 < P.q * P.N_buf
  · have haM : a.1 / P.N_buf < P.q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ha)
    have ha_shift_lt : (aShift q a).1 < P.q * P.N_buf := by
      dsimp [aShift]; simp only [ha, ↓reduceDIte]
      calc
        _ < (a.1 / P.N_buf) * P.N_buf + P.N_buf := Nat.add_lt_add_left (Fin.isLt _) _
        _ = (a.1 / P.N_buf + 1) * P.N_buf := by ring
        _ ≤ P.q * P.N_buf := Nat.mul_le_mul_right _ haM
    change ((if (aShift q a).1 < P.q * P.N_buf then _ else _) : ℚ) =
      if a.1 < P.q * P.N_buf then _ else _
    simp only [ha_shift_lt, ↓reduceIte, ha]
    have hx_div : (shiftPermX P s x).1 / P.N_buf =
        (σM ⟨x.1 / P.N_buf, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact x.2)⟩).1 := by
      dsimp [shiftPermX]
      rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN_pos, Nat.div_eq_of_lt (Fin.isLt _),
        zero_add]
      rfl
    have hx_mod : (shiftPermX P s x).1 % P.N_buf =
        (⟨x.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ + bs).1 := by
      dsimp [shiftPermX]
      rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fin.isLt _)]
      rfl
    have ha_div : (aShift q a).1 / P.N_buf = a.1 / P.N_buf := by
      dsimp [aShift]; simp only [ha, ↓reduceDIte]
      rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN_pos, Nat.div_eq_of_lt (Fin.isLt _),
        zero_add]
    have ha_mod : (aShift q a).1 % P.N_buf =
        (⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ + bs).1 := by
      dsimp [aShift]; simp only [ha, ↓reduceDIte]
      rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fin.isLt _)]
    have hbuf_eq : bufCostQ P ⟨(shiftPermX P s x).1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
        ⟨(aShift q a).1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ =
        bufCostQ P ⟨x.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
          ⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ := by
      unfold bufCostQ
      rw [hx_mod, ha_mod]
      let xb : Fin P.N_buf := ⟨x.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
      let ab : Fin P.N_buf := ⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
      have hsub_mod : ((xb + bs).1 + P.N_buf - (ab + bs).1) % P.N_buf =
          (xb.1 + P.N_buf - ab.1) % P.N_buf := by
        have hxb' : (xb + bs).1 = (xb.1 + bs.1) % P.N_buf := Fin.val_add xb bs
        have hab' : (ab + bs).1 = (ab.1 + bs.1) % P.N_buf := Fin.val_add ab bs
        have h1 : (xb.1 + bs.1) % P.N_buf < P.N_buf := Nat.mod_lt _ hN_pos
        have h2 : (ab.1 + bs.1) % P.N_buf < P.N_buf := Nat.mod_lt _ hN_pos
        have hmod1 := Nat.div_add_mod (xb.1 + bs.1) P.N_buf
        have hmod2 := Nat.div_add_mod (ab.1 + bs.1) P.N_buf
        have hdiff_eq : (xb + bs).1 + P.N_buf - (ab + bs).1 +
            ((xb.1 + bs.1) / P.N_buf + 2) * P.N_buf =
            (xb.1 + P.N_buf - ab.1) + ((ab.1 + bs.1) / P.N_buf + 2) * P.N_buf := by
          rw [hxb', hab']
          have hxb_lt := xb.2; have hab_lt := ab.2
          omega
        have hleft := Nat.add_mul_mod_self_right ((xb + bs).1 + P.N_buf - (ab + bs).1)
          P.N_buf ((xb.1 + bs.1) / P.N_buf + 2)
        have hright := Nat.add_mul_mod_self_right (xb.1 + P.N_buf - ab.1)
          P.N_buf ((ab.1 + bs.1) / P.N_buf + 2)
        rw [← hleft, ← hright, hdiff_eq]
      simp [hsub_mod]
    have hmain_eq : mainQuestionCostQ T P ((shiftPermX P s x).1 / P.N_buf) (qShift q).1
        ((aShift q a).1 / P.N_buf) =
        mainQuestionCostQ T P (x.1 / P.N_buf) q.1 (a.1 / P.N_buf) := by
      rw [hx_div, ha_div]
      let mx : Fin P.M0 := ⟨x.1 / P.N_buf, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact x.2)⟩
      by_cases hq_lt : q.1 < P.M0 * P.M0
      · have hq'_lt : (qShift q).1 < P.M0 * P.M0 := by
          dsimp [qShift, qFun]; simp only [hq_lt, ↓reduceDIte]
          calc
            _ < (σM ⟨q.1 / P.M0, Nat.div_lt_of_lt_mul hq_lt⟩).1 * P.M0 + P.M0 :=
              Nat.add_lt_add_left (Fin.isLt _) _
            _ = ((σM ⟨q.1 / P.M0, Nat.div_lt_of_lt_mul hq_lt⟩).1 + 1) * P.M0 := by ring
            _ ≤ P.M0 * P.M0 := Nat.mul_le_mul_right _ (Fin.isLt _)
        let m1 : Fin P.M0 := ⟨q.1 / P.M0, Nat.div_lt_of_lt_mul hq_lt⟩
        let m2 : Fin P.M0 := ⟨q.1 % P.M0, Nat.mod_lt _ hM0_pos⟩
        have hq'_div : (qShift q).1 / P.M0 = (σM m1).1 := by
          dsimp [qShift, qFun]; simp only [hq_lt, ↓reduceDIte]
          rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hM0_pos,
            Nat.div_eq_of_lt (Fin.isLt _), zero_add]
        have hq'_mod : (qShift q).1 % P.M0 = (σM m2).1 := by
          dsimp [qShift, qFun]; simp only [hq_lt, ↓reduceDIte]
          rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fin.isLt _)]
        unfold mainQuestionCostQ
        simp only [hq'_lt, ↓reduceIte, hq_lt]
        rw [hq'_div, hq'_mod]
        have hne_iff : ((σM m1).1 ≠ (σM m2).1 ∧
            ∀ r : Fin 4, mainRaw P (σM m1).1 r = mainRaw P (σM m2).1 r) ↔
            (m1.1 ≠ m2.1 ∧ ∀ r : Fin 4, mainRaw P m1.1 r = mainRaw P m2.1 r) := by
          have h1 : (σM m1).1 ≠ (σM m2).1 ↔ m1.1 ≠ m2.1 := by
            rw [ne_eq, ne_eq, ← Fin.ext_iff, ← Fin.ext_iff, σM.injective.eq_iff]
          have h2 : (∀ r : Fin 4, mainRaw P (σM m1).1 r = mainRaw P (σM m2).1 r) ↔
              ∀ r : Fin 4, mainRaw P m1.1 r = mainRaw P m2.1 r := by
            refine forall_congr' (fun r => ?_)
            rw [(shiftPermM_fields P dRaw dSig dTag m1).1 r,
              (shiftPermM_fields P dRaw dSig dTag m2).1 r]
            simp
          exact and_congr h1 h2
        have hp_eq : pairHeightQ P (σM m1).1 (σM m2).1 = pairHeightQ P m1.1 m2.1 := by
          unfold pairHeightQ
          congr 2; congr 1
          refine Finset.sum_congr rfl (fun ℓ _ => ?_)
          rw [(shiftPermM_fields P dRaw dSig dTag m1).2.1 ℓ,
            (shiftPermM_fields P dRaw dSig dTag m2).2.1 ℓ]
          simp
        have hmeq1 : (σM mx).1 = (σM m1).1 ↔ mx.1 = m1.1 := by
          rw [← Fin.ext_iff, ← Fin.ext_iff, σM.injective.eq_iff]
        have hmeq2 : (σM mx).1 = (σM m2).1 ↔ mx.1 = m2.1 := by
          rw [← Fin.ext_iff, ← Fin.ext_iff, σM.injective.eq_iff]
        by_cases hc : m1.1 ≠ m2.1 ∧ ∀ r : Fin 4, mainRaw P m1.1 r = mainRaw P m2.1 r
        · have hc' : (σM m1).1 ≠ (σM m2).1 ∧
              ∀ r : Fin 4, mainRaw P (σM m1).1 r = mainRaw P (σM m2).1 r := hne_iff.mpr hc
          simp only [hc, hc', ↓reduceIte, hp_eq, hmeq1, hmeq2]
        · have hc' : ¬ ((σM m1).1 ≠ (σM m2).1 ∧
              ∀ r : Fin 4, mainRaw P (σM m1).1 r =
                  mainRaw P (σM m2).1 r) := fun h => hc (hne_iff.mp h)
          simp only [hc, hc', ↓reduceIte]
      · have hq'_ge : ¬ (qShift q).1 < P.M0 * P.M0 := by
          dsimp [qShift, qFun]; simp only [hq_lt, ↓reduceDIte]; omega
        let xs : Fin P.q → Fin P.M0 := natToTuple hM0_pos P.q (q.1 - P.M0 * P.M0)
        let xs' : Fin P.q → Fin P.M0 := fun r => σM (xs r)
        have hxs'_eq : natToTuple hM0_pos P.q ((qShift q).1 - P.M0 * P.M0) = xs' := by
          dsimp [qShift, qFun]
          simp only [hq_lt, ↓reduceDIte]
          rw [show P.M0 * P.M0 + tupleToNat P.M0 P.q (fun r => σM (xs r)) - P.M0 * P.M0 =
              tupleToNat P.M0 P.q (fun r => σM (xs r)) from by omega]
          exact natToTuple_tupleToNat hM0_pos P.q _
        unfold mainQuestionCostQ
        simp only [hq'_ge, ↓reduceIte, hq_lt]
        change (if isValidProbe P (natToTuple hM0_pos P.q ((qShift q).1 - P.M0 * P.M0)) then
            if hact : a.1 / P.N_buf < P.q then
              if (natToTuple hM0_pos P.q ((qShift q).1 - P.M0 * P.M0)
                ⟨a.1 / P.N_buf, hact⟩).1 = (σM mx).1 then
                (P.q : ℚ) * probeHeightQ T P
                  (natToTuple hM0_pos P.q ((qShift q).1 - P.M0 * P.M0)) else 0
            else 0 else 0) = _
        rw [hxs'_eq]
        let σRaw : Fin 4 → Equiv.Perm (Fin P.q) := fun s =>
          { toFun := fun x => x + dRaw s
            invFun := fun x => x - dRaw s
            left_inv := fun x => add_sub_cancel_right x (dRaw s)
            right_inv := fun x => sub_add_cancel x (dRaw s) }
        let σSig : Fin P.lSig → Equiv.Perm (Fin P.q) := fun ℓ =>
          { toFun := fun x => x + dSig ℓ
            invFun := fun x => x - dSig ℓ
            left_inv := fun x => add_sub_cancel_right x (dSig ℓ)
            right_inv := fun x => sub_add_cancel x (dSig ℓ) }
        let σTag : Equiv.Perm (Fin P.T_tag) :=
          { toFun := fun x => x + dTag
            invFun := fun x => x - dTag
            left_inv := fun x => add_sub_cancel_right x dTag
            right_inv := fun x => sub_add_cancel x dTag }
        have hraw_s : ∀ s r, mainRaw P (xs' r).1 s = σRaw s (mainRaw P (xs r).1 s) := fun s r =>
          (shiftPermM_fields P dRaw dSig dTag (xs r)).1 s
        have hsig_ℓ : ∀ ℓ r, mainSig P (xs' r).1 ℓ = σSig ℓ (mainSig P (xs r).1 ℓ) := fun ℓ r =>
          (shiftPermM_fields P dRaw dSig dTag (xs r)).2.1 ℓ
        have htag_r : ∀ r, mainTag P (xs' r).1 = σTag (mainTag P (xs r).1) := fun r =>
          (shiftPermM_fields P dRaw dSig dTag (xs r)).2.2
        have hval_eq : isValidProbe P xs' = isValidProbe P xs := by
          unfold isValidProbe
          have h1 : (∀ r1 r2 : Fin P.q, mainTag P (xs' r1).1 = mainTag P (xs' r2).1 → r1 = r2) ↔
              (∀ r1 r2 : Fin P.q, mainTag P (xs r1).1 = mainTag P (xs r2).1 → r1 = r2) := by
            simp only [htag_r, σTag.apply_eq_iff_eq]
          have h2 : (∀ s : Fin 4,
              isPureTuple P.q hq_pos (fun r => mainRaw P (xs' r).1 s) = true ∨
              isLatinTuple P.q (fun r => mainRaw P (xs' r).1 s) = true) ↔
              (∀ s : Fin 4,
              isPureTuple P.q hq_pos (fun r => mainRaw P (xs r).1 s) = true ∨
              isLatinTuple P.q (fun r => mainRaw P (xs r).1 s) = true) := by
            refine forall_congr' (fun s => ?_)
            have hp : (fun r => mainRaw P (xs' r).1 s) = fun r => σRaw s (mainRaw P (xs r).1 s) :=
              funext (hraw_s s)
            rw [hp, isPureTuple_perm hq_pos (σRaw s), isLatinTuple_perm (σRaw s)]
          simp only [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, h1, h2]
        rw [hval_eq]
        by_cases hv : isValidProbe P xs = true
        · simp only [hv, ↓reduceIte, haM]
          have hmeq : (xs' ⟨a.1 / P.N_buf, haM⟩).1 = (σM mx).1 ↔
              (xs ⟨a.1 / P.N_buf, haM⟩).1 = mx.1 := by
            dsimp [xs']
            rw [← Fin.ext_iff, ← Fin.ext_iff, σM.injective.eq_iff]
          have hprobe_eq : probeHeightQ T P xs' = probeHeightQ T P xs := by
            unfold probeHeightQ
            have hVs : ∀ ℓ, V_empQ P.q (fun r => mainSig P (xs' r).1 ℓ) =
                V_empQ P.q (fun r => mainSig P (xs r).1 ℓ) := fun ℓ => by
              rw [show (fun r => mainSig P (xs' r).1 ℓ) = fun r => σSig ℓ (mainSig P (xs r).1 ℓ)
                from funext (hsig_ℓ ℓ), V_empQ_perm]
            have hVr : ∀ s, V_empQ P.q (fun r => mainRaw P (xs' r).1 s) =
                V_empQ P.q (fun r => mainRaw P (xs r).1 s) := fun s => by
              rw [show (fun r => mainRaw P (xs' r).1 s) = fun r => σRaw s (mainRaw P (xs r).1 s)
                from funext (hraw_s s), V_empQ_perm]
            have hpsi : probePsiQ T P xs' = probePsiQ T P xs := by
              unfold probePsiQ
              have hnear : (List.finRange P.lSig).all (fun ℓ =>
                  isNearPrototypeQ P.q (fun r => mainSig P (xs' r).1 ℓ)) =
                  (List.finRange P.lSig).all (fun ℓ =>
                  isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ)) := by
                congr 1; funext ℓ
                rw [show (fun r => mainSig P (xs' r).1 ℓ) = fun r => σSig ℓ (mainSig P (xs r).1 ℓ)
                  from funext (hsig_ℓ ℓ), isNearPrototypeQ_perm]
              have hFs : ∀ ℓ, F_empQ P.q (fun r => mainSig P (xs' r).1 ℓ) =
                  F_empQ P.q (fun r => mainSig P (xs r).1 ℓ) := fun ℓ => by
                rw [show (fun r => mainSig P (xs' r).1 ℓ) = fun r => σSig ℓ (mainSig P (xs r).1 ℓ)
                  from funext (hsig_ℓ ℓ), F_empQ_perm]
              have hFr : ∀ s, F_empQ P.q (fun r => mainRaw P (xs' r).1 s) =
                  F_empQ P.q (fun r => mainRaw P (xs r).1 s) := fun s => by
                rw [show (fun r => mainRaw P (xs' r).1 s) = fun r => σRaw s (mainRaw P (xs r).1 s)
                  from funext (hraw_s s), F_empQ_perm]
              have hpure : isPureTuple P.q hq_pos (fun r => mainRaw P (xs' r).1 3) =
                  isPureTuple P.q hq_pos (fun r => mainRaw P (xs r).1 3) := by
                rw [show (fun r => mainRaw P (xs' r).1 3) = fun r => σRaw 3 (mainRaw P (xs r).1 3)
                  from funext (hraw_s 3), isPureTuple_perm]
              simp only [hnear]
              split_ifs with h1 hp3
              · rfl
              · simp_rw [hFs, hFr, hp3]; rfl
              · have hv_raw3 : isPureTuple P.q hq_pos (fun r => mainRaw P (xs r).1 3) = true ∨
                    isLatinTuple P.q (fun r => mainRaw P (xs r).1 3) = true := by
                  have h1' := hv; unfold isValidProbe at h1'
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1'
                  exact h1'.2 3
                have hlat3 : isLatinTuple P.q (fun r => mainRaw P (xs r).1 3) = true := by
                  rcases hv_raw3 with h3p | h3l
                  · exfalso; exact hp3 (hpure.trans h3p)
                  · exact h3l
                unfold isLatinTuple at hlat3
                rw [decide_eq_true_eq] at hlat3
                let mIdx : Fin P.lSig := ⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩
                have hobs_lt : ∀ obs_xs : Fin P.q → Fin P.M0, ∀ t : Fin P.q,
                    probeObservedMarker P obs_xs t.1 < P.q := fun obs_xs t => by
                  unfold probeObservedMarker
                  cases (List.finRange P.q).find?
                      (fun r => decide ((mainRaw P (obs_xs r).1 3).1 = t.1)) with
                  | none => exact hq_pos
                  | some r => exact (mainSig P (obs_xs r).1 mIdx).2
                have hrel : ∀ t : Fin P.q,
                    probeObservedMarker P xs' ((t.1 + (dRaw 3).1) % P.q) =
                      (probeObservedMarker P xs t.1 + (dSig mIdx).1) % P.q := by
                  intro t
                  unfold probeObservedMarker
                  have hpred : ∀ r : Fin P.q,
                      decide ((mainRaw P (xs' r).1 3).1 = (t.1 + (dRaw 3).1) % P.q) =
                      decide ((mainRaw P (xs r).1 3).1 = t.1) := fun r => by
                    have hraw_eq : mainRaw P (xs' r).1 3 = mainRaw P (xs r).1 3 + dRaw 3 :=
                      (shiftPermM_fields P dRaw dSig dTag (xs r)).1 3
                    simp only [Bool.eq_iff_iff, decide_eq_true_eq]
                    rw [show ((mainRaw P (xs' r).1 3).1 = (t.1 + (dRaw 3).1) % P.q) ↔
                        mainRaw P (xs' r).1 3 = t + dRaw 3 from Fin.ext_iff.symm, hraw_eq,
                      show ((mainRaw P (xs r).1 3).1 = t.1) ↔
                        mainRaw P (xs r).1 3 = t from Fin.ext_iff.symm]
                    exact add_right_inj (dRaw 3)
                  simp_rw [hpred]
                  obtain ⟨r0, hr0⟩ := hlat3 t
                  cases hf : (List.finRange P.q).find?
                      (fun r => decide ((mainRaw P (xs r).1 3).1 = t.1)) with
                  | none =>
                    have hnone := list_find?_eq_none _ _ hf r0 (List.mem_finRange r0)
                    have htrue : decide ((mainRaw P (xs r0).1 3).1 = t.1) = true :=
                      decide_eq_true (congrArg Fin.val hr0)
                    rw [htrue] at hnone
                    cases hnone
                  | some r =>
                    dsimp
                    have hsig_eq : mainSig P (xs' r).1 mIdx = mainSig P (xs r).1 mIdx + dSig mIdx :=
                      (shiftPermM_fields P dRaw dSig dTag (xs r)).2.1 mIdx
                    exact congrArg Fin.val hsig_eq
                have hfind_eq := findAffineDatum_shift_eq P.q P.mWords hq_pos (dRaw 3).1
                  (dSig mIdx).1 (probeObservedMarker P xs) (probeObservedMarker P xs')
                  (hobs_lt xs) (hobs_lt xs') hrel
                rw [hfind_eq]
                simp_rw [hFs, hFr]
            simp_rw [hVs, hVr, hpsi]
          simp only [hmeq, hprobe_eq]
        · simp [hv]
    rw [hmain_eq, hbuf_eq]
  · have ha_shift_ge : ¬ (aShift q a).1 < P.q * P.N_buf := by
      dsimp [aShift]; simp [ha]
    change ((if (aShift q a).1 < P.q * P.N_buf then _ else P.P0 / P.denom) : ℚ) =
      if a.1 < P.q * P.N_buf then _ else P.P0 / P.denom
    simp [ha, ha_shift_ge]

private lemma hasJCoverSize_of_feasible_shift_orbit (T : PermTest) {D r0 rt : ℚ}
    (hD0 : 0 ≤ D) (b : ℕ+) (B : Finset (Word (permTestToLossTable T D r0 rt).X b.1))
    (hB : B.Nonempty) (dec : JDecoder (permTestToLossTable T D r0 rt) b.1)
    (hfeas : IsJFeasible (permTestToLossTable T D r0 rt) b D B dec) :
    ∃ K : ℕ, 1 ≤ K ∧
      K ≤ Nat.ceil ((Real.log (((permTestToLossTable T D r0 rt).X ^ b.1 : ℕ) : ℝ) + 1) /
        ((B.card : ℝ) / ((permTestToLossTable T D r0 rt).X ^ b.1 : ℝ))) ∧
      HasJCoverSize (permTestToLossTable T D r0 rt) b D K := by
  classical
  let L := permTestToLossTable T D r0 rt
  let P := compilerParamsOf T D r0 rt
  let covers : Word L.X b.1 → Word L.X b.1 → Prop := fun τ u =>
    (fun i => (shiftPermX P (τ i)).symm (u i)) ∈ B
  let π : Word L.X b.1 → ℝ := fun _ => 1 / ((L.X ^ b.1 : ℕ) : ℝ)
  have hcard_W : Fintype.card (Word L.X b.1) = L.X ^ b.1 := by
    simp [Fintype.card_fin]
  have hW_pos : (0 : ℝ) < ((L.X ^ b.1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (pow_pos L.hX b.1)
  have hπ : IsProbDist π := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp [π, hcard_W, div_self hW_pos.ne']
  let p_min : ℝ := (B.card : ℝ) / ((L.X ^ b.1 : ℕ) : ℝ)
  have hp0 : 0 < p_min := div_pos (Nat.cast_pos.mpr hB.card_pos) hW_pos
  have hp1 : p_min ≤ 1 := by
    rw [div_le_one hW_pos]
    have hle : B.card ≤ (Finset.univ : Finset (Word L.X b.1)).card := Finset.card_le_univ B
    rw [Finset.card_univ, hcard_W] at hle
    exact_mod_cast hle
  have hcov_prob : ∀ u ∈ (Finset.univ : Finset (Word L.X b.1)),
      p_min ≤ ∑ τ : Word L.X b.1, if covers τ u then π τ else 0 := by
    intro u _
    let f : Word L.X b.1 → Word L.X b.1 := fun w0 i =>
      Classical.choose (shiftPermX_transitive_unique P (w0 i) (u i)).exists
    have hf_spec : ∀ w0 i, shiftPermX P (f w0 i) (w0 i) = u i := fun w0 i =>
      Classical.choose_spec (shiftPermX_transitive_unique P (w0 i) (u i)).exists
    have hf_inj : Set.InjOn f (B : Set (Word L.X b.1)) := by
      intro w1 _ w2 _ hfeq
      ext1 i
      have h1 := hf_spec w1 i
      have h2 := hf_spec w2 i
      have hs : f w1 i = f w2 i := congrFun hfeq i
      rw [← hs] at h2
      exact congrArg Fin.val ((shiftPermX P (f w1 i)).injective (h1.trans h2.symm))
    have hf_mem : ∀ w0 ∈ B, f w0 ∈ Finset.univ.filter (fun τ => covers τ u) := by
      intro w0 hw0
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp [covers]
      have heq : (fun i => (shiftPermX P (f w0 i)).symm (u i)) = w0 := by
        ext1 i; exact (shiftPermX P (f w0 i)).symm_apply_eq.mpr (hf_spec w0 i).symm
      rwa [heq]
    have hcard_le : B.card ≤ (Finset.univ.filter (fun τ => covers τ u)).card :=
      Finset.card_le_card_of_injOn f hf_mem hf_inj
    have hsum_eq : (∑ τ : Word L.X b.1, if covers τ u then π τ else 0) =
        ((Finset.univ.filter (fun τ => covers τ u)).card : ℝ) / ((L.X ^ b.1 : ℕ) : ℝ) := by
      rw [← Finset.sum_filter]
      simp [π, div_eq_mul_inv]
    rw [hsum_eq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hW_pos.le
  obtain ⟨K, hK1, hKle, cs, hcs⟩ := exists_greedy_cover covers π hπ Finset.univ
    Finset.univ_nonempty p_min hp0 hp1 hcov_prob
  refine ⟨K, hK1, ?_, hK1, fun k => Finset.univ.filter (covers (cs k)), ?_, ?_⟩
  · simpa [Finset.card_univ, hcard_W] using hKle
  · intro u
    obtain ⟨k, hk⟩ := hcs u (Finset.mem_univ u)
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hk⟩⟩
  · intro k
    let τ := cs k
    let qs (i : Fin b.1) := Classical.choose (shiftPermX_table_equiv T D r0 rt (τ i))
    let as (i : Fin b.1) :=
      Classical.choose (Classical.choose_spec (shiftPermX_table_equiv T D r0 rt (τ i)))
    have hcs_eq : ∀ i x q a,
        L.c (shiftPermX P (τ i) x) (qs i q) (as i q a) = L.c x q a := fun i =>
      Classical.choose_spec
        (Classical.choose_spec (shiftPermX_table_equiv T D r0 rt (τ i)))
    let dec' : JDecoder L b.1 := fun q i =>
      let q' : Fin L.Q := (qs i).symm (q i)
      let p0 := dec (fun j => (qs j).symm (q j)) i
      { probs := fun a => p0.probs ((as i q').symm a)
        nonneg := fun a => p0.nonneg _
        sum_one := by
          rw [← Equiv.sum_comp (as i q').symm]
          exact p0.sum_one }
    refine ⟨dec', fun x hx q => ?_⟩
    have hx_mem : (fun i => (shiftPermX P (τ i)).symm (x i)) ∈ B :=
      (Finset.mem_filter.mp hx).2
    let x0 : Word L.X b.1 := fun i => (shiftPermX P (τ i)).symm (x i)
    let q0 : Fin b.1 → Fin L.Q := fun i => (qs i).symm (q i)
    have hfeas0 := hfeas x0 hx_mem q0
    have hsum_eq : (∑ i : Fin b.1, ∑ a : Fin L.A, (dec' q i).probs a * (L.c (x i) (q i) a : ℝ)) =
        ∑ i : Fin b.1, ∑ a0 : Fin L.A, (dec q0 i).probs a0 * (L.c (x0 i) (q0 i) a0 : ℝ) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Equiv.sum_comp (as i (q0 i))]
      refine Finset.sum_congr rfl (fun a0 _ => ?_)
      dsimp [dec', q0]
      rw [Equiv.symm_apply_apply]
      have hx_eq : x i = shiftPermX P (τ i) (x0 i) :=
        ((shiftPermX P (τ i)).apply_symm_apply (x i)).symm
      have hq_eq : q i = qs i (q0 i) := ((qs i).apply_symm_apply (q i)).symm
      rw [hx_eq, hq_eq, hcs_eq i (x0 i) (q0 i) a0]
    rw [hsum_eq]
    exact hfeas0

private lemma exists_colorDatum_of_pairs (m : ℕ) (f : Fin m → Fin 3 × Fin 3) :
    ∃ j : ℕ, j < 9 ^ m ∧ ∀ r : Fin m, colorPairAt j r.1 = f r := by
  let u : Fin m → Fin 9 := fun r => ⟨3 * (f r).1.1 + (f r).2.1, by omega⟩
  refine ⟨tupleToNat 9 m u, tupleToNat_lt (by norm_num) m u, fun r => ?_⟩
  unfold colorPairAt
  have hd : digitAt 9 (tupleToNat 9 m u) r.1 = (u r).1 :=
    digitAt_tupleToNat (by norm_num) m u r
  have hdiv : (tupleToNat 9 m u / 9 ^ r.1) % 9 = 3 * (f r).1.1 + (f r).2.1 := hd
  dsimp only
  rw [hdiv]
  ext
  · dsimp only
    omega
  · dsimp only
    omega

private lemma colorMatchVec_of_pairs (m : ℕ) (f : Fin m → Fin 3 × Fin 3)
    (j : ℕ) (hj : ∀ r : Fin m, colorPairAt j r.1 = f r) :
    colorMatchVec m j = (List.finRange m).map (fun r => decide ((f r).1 = (f r).2)) := by
  unfold colorMatchVec
  have hr : List.range m = (List.finRange m).map Fin.val :=
    List.ext_getElem (by simp) (fun i _ _ => by simp)
  rw [hr, List.map_map]
  refine List.map_congr_left (fun r _ => ?_)
  dsimp [Function.comp_apply, colorMatchBit]
  rw [hj r]

noncomputable def gibbsSigCost (P : CompilerParams) (ℓ : Fin P.lSig) (e : Fin P.q) : ℝ :=
  if e.1 = 0 then 0 else (P.aSig ℓ.1 : ℝ)

noncomputable def gibbsSigZ (P : CompilerParams) (ℓ : Fin P.lSig) : ℝ :=
  ∑ e : Fin P.q, (2 : ℝ) ^ (-gibbsSigCost P ℓ e)

noncomputable def gibbsSigProb (P : CompilerParams) (ℓ : Fin P.lSig) (e : Fin P.q) : ℝ :=
  (2 : ℝ) ^ (-gibbsSigCost P ℓ e) / gibbsSigZ P ℓ

lemma permTest_gibbs_sig_prop (P : CompilerParams) :
    (∀ ℓ, IsProbDist (gibbsSigProb P ℓ) ∧ ∀ e, 0 < gibbsSigProb P ℓ e) ∧
    (∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, gibbsSigProb P ℓ e * gibbsSigCost P ℓ e) < 1 ∧
    (∑ ℓ : Fin P.lSig, log2 (gibbsSigZ P ℓ)) = log2 (P.Z_num : ℝ) - (P.Sa : ℝ) := by
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hqR_pos : (0 : ℝ) < P.q := Nat.cast_pos.mpr hq_pos
  let e0 : Fin P.q := ⟨0, hq_pos⟩
  have hZ_eq : ∀ ℓ : Fin P.lSig, gibbsSigZ P ℓ =
      ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := by
    intro ℓ
    unfold gibbsSigZ gibbsSigCost
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun e : Fin P.q => (2 : ℝ) ^ (-(if e.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))))
      (Finset.mem_univ e0)
    have he0 : (2 : ℝ) ^ (-(if e0.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))) = 1 := by
      simp [e0]
    have hrest : ∑ e ∈ Finset.univ.erase e0,
        (2 : ℝ) ^ (-(if e.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))) =
        ((P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := by
      have hconst : ∀ e ∈ Finset.univ.erase e0,
          (2 : ℝ) ^ (-(if e.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))) =
            1 / ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := by
        intro e he
        have hne : e.1 ≠ 0 := fun h => (Finset.mem_erase.mp he).1 (Fin.ext h)
        simp only [hne, ↓reduceIte, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
        push_cast; rfl
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_univ e0), Finset.card_fin, nsmul_eq_mul, mul_one_div]
    rw [← hsplit, he0, hrest]
    have h2pos : (0 : ℝ) < ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := by positivity
    have h1q : 1 ≤ P.q := by omega
    have h2le : 1 ≤ 2 ^ P.aSig ℓ.1 := Nat.one_le_two_pow
    have hcast : ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) =
        ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) + ((P.q - 1 : ℕ) : ℝ) := by
      rw [show 2 ^ P.aSig ℓ.1 + P.q - 1 = 2 ^ P.aSig ℓ.1 + (P.q - 1) from by omega]
      push_cast; rfl
    rw [hcast]
    field_simp [h2pos.ne']
  have hZ_pos : ∀ ℓ, 0 < gibbsSigZ P ℓ := fun ℓ => by
    rw [hZ_eq ℓ]
    have hq32 := P.q_ge_32
    have hnum : (0 : ℝ) < ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 2 ^ P.aSig ℓ.1 + P.q - 1)
    exact div_pos hnum (by positivity)
  refine ⟨fun ℓ => ⟨⟨fun e => div_nonneg (Real.rpow_pos_of_pos zero_lt_two _).le
      (hZ_pos ℓ).le, by
    dsimp [gibbsSigProb]; rw [← finset_sum_div]; exact div_self (hZ_pos ℓ).ne'⟩,
    fun e => div_pos (Real.rpow_pos_of_pos zero_lt_two _) (hZ_pos ℓ)⟩, ?_, ?_⟩
  · have hpow_cube : ∀ n : ℕ, 32 ≤ n → n ^ 3 ≤ 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => rw [pow_succ]; nlinarith
    have hterm : ∀ ℓ : Fin P.lSig,
        (∑ e : Fin P.q, gibbsSigProb P ℓ e * gibbsSigCost P ℓ e) ≤
          ((2 : ℝ) ^ (ℓ.1 + 4))⁻¹ := by
      intro ℓ
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun e : Fin P.q => gibbsSigProb P ℓ e * gibbsSigCost P ℓ e) (Finset.mem_univ e0)
      have he0 : gibbsSigProb P ℓ e0 * gibbsSigCost P ℓ e0 = 0 := by
        simp [gibbsSigCost, e0]
      have hrest : ∑ e ∈ Finset.univ.erase e0, gibbsSigProb P ℓ e * gibbsSigCost P ℓ e =
          ((P.q - 1 : ℕ) : ℝ) * (P.aSig ℓ.1 : ℝ) / ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by
        have hconst : ∀ e ∈ Finset.univ.erase e0,
            gibbsSigProb P ℓ e * gibbsSigCost P ℓ e =
              (P.aSig ℓ.1 : ℝ) / ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by
          intro e he
          have hne : e.1 ≠ 0 := fun h => (Finset.mem_erase.mp he).1 (Fin.ext h)
          unfold gibbsSigProb gibbsSigCost
          rw [hZ_eq ℓ]
          simp only [hne, ↓reduceIte, Real.rpow_neg zero_le_two, Real.rpow_natCast]
          have h2pos : (0 : ℝ) < ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := by positivity
          have hnum : (0 : ℝ) < ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by
            have := P.q_ge_32
            exact_mod_cast (by omega : 0 < 2 ^ P.aSig ℓ.1 + P.q - 1)
          push_cast
          field_simp [h2pos.ne', hnum.ne']
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem
          (Finset.mem_univ e0), Finset.card_fin, nsmul_eq_mul]
        ring
      rw [← hsplit, he0, zero_add, hrest]
      have ha_ge : 32 ≤ P.aSig ℓ.1 := by
        unfold CompilerParams.aSig CompilerParams.wSig
        have h1 : 1 ≤ 2 ^ ℓ.1 := Nat.one_le_two_pow
        nlinarith [P.q_ge_32]
      have hpow_a := hpow_cube (P.aSig ℓ.1) ha_ge
      have hpow_l : 16 * 2 ^ ℓ.1 = 2 ^ (ℓ.1 + 4) := by rw [pow_add]; ring
      have hq_le_a : P.q - 1 ≤ P.aSig ℓ.1 := by
        unfold CompilerParams.aSig CompilerParams.wSig
        have h1 : 1 ≤ 2 ^ ℓ.1 := Nat.one_le_two_pow
        nlinarith [P.q_ge_32]
      have h2a_le : 2 ^ (ℓ.1 + 4) ≤ P.aSig ℓ.1 := by
        unfold CompilerParams.aSig CompilerParams.wSig
        rw [← hpow_l]
        have hq32 := P.q_ge_32
        nlinarith
      have h1 : (P.q - 1) * P.aSig ℓ.1 * 2 ^ (ℓ.1 + 4) ≤ (P.aSig ℓ.1) ^ 3 := by
        calc
          (P.q - 1) * P.aSig ℓ.1 * 2 ^ (ℓ.1 + 4)
              ≤ P.aSig ℓ.1 * P.aSig ℓ.1 * P.aSig ℓ.1 :=
                Nat.mul_le_mul (Nat.mul_le_mul_right _ hq_le_a) h2a_le
          _ = (P.aSig ℓ.1) ^ 3 := by ring
      have hq1 : 1 ≤ P.q := by omega
      have hnat_le : (P.q - 1) * P.aSig ℓ.1 * 2 ^ (ℓ.1 + 4) ≤ 2 ^ P.aSig ℓ.1 + P.q - 1 := by
        have := le_trans h1 hpow_a
        omega
      have hnum : (0 : ℝ) < ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < 2 ^ P.aSig ℓ.1 + P.q - 1)
      rw [div_le_iff₀ hnum, mul_comm ((2 : ℝ) ^ (ℓ.1 + 4))⁻¹ _, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      have hnatR : ((P.q - 1 : ℕ) : ℝ) * (P.aSig ℓ.1 : ℝ) * ((2 : ℝ) ^ (ℓ.1 + 4)) ≤
          ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by exact_mod_cast hnat_le
      linarith
    have hgeom : ∀ L : ℕ, ∑ ℓ ∈ Finset.range L, ((2 : ℝ) ^ (ℓ + 4))⁻¹ ≤
        1 / 8 - ((2 : ℝ) ^ (L + 3))⁻¹ := by
      intro L
      induction L with
      | zero => norm_num
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hstep : ((2 : ℝ) ^ (k + 3))⁻¹ = 2 * ((2 : ℝ) ^ (k + 4))⁻¹ := by
          rw [show k + 4 = (k + 3) + 1 from by omega, pow_succ]; ring_nf; field
        have hstep2 : ((2 : ℝ) ^ (k + 1 + 3))⁻¹ = ((2 : ℝ) ^ (k + 4))⁻¹ := by
          congr 1; omega
        linarith
    calc
      ∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, gibbsSigProb P ℓ e * gibbsSigCost P ℓ e
          ≤ ∑ ℓ : Fin P.lSig, ((2 : ℝ) ^ (ℓ.1 + 4))⁻¹ :=
            Finset.sum_le_sum (fun ℓ _ => hterm ℓ)
      _ = ∑ ℓ ∈ Finset.range P.lSig, ((2 : ℝ) ^ (ℓ + 4))⁻¹ := by
            rw [Fin.sum_univ_eq_sum_range]
      _ ≤ 1 / 8 - ((2 : ℝ) ^ (P.lSig + 3))⁻¹ := hgeom P.lSig
      _ < 1 := by
            have hinv_pos : (0 : ℝ) < ((2 : ℝ) ^ (P.lSig + 3))⁻¹ := by positivity
            linarith
  · have hprod_eq : ∏ ℓ : Fin P.lSig, gibbsSigZ P ℓ =
        (P.Z_num : ℝ) / ((2 ^ P.Sa : ℕ) : ℝ) := by
      have h1 : ∏ ℓ : Fin P.lSig, gibbsSigZ P ℓ =
          ∏ ℓ ∈ Finset.range P.lSig,
            ((2 ^ P.aSig ℓ + P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ : ℕ) : ℝ) := by
        rw [Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl (fun ℓ hℓ => ?_)
        exact hZ_eq ⟨ℓ, Finset.mem_range.mp hℓ⟩
      rw [h1, Finset.prod_div_distrib]
      congr 1
      · unfold CompilerParams.Z_num; push_cast; rfl
      · unfold CompilerParams.Sa
        clear h1 hZ_eq hZ_pos
        induction P.lSig with
        | zero => simp
        | succ n ih =>
          rw [Finset.prod_range_succ, Finset.sum_range_succ, pow_add]; push_cast; rw [ih]
    have hlog_prod : ∀ (L : ℕ) (f : ℕ → ℝ), (∀ i < L, 0 < f i) →
        log2 (∏ i ∈ Finset.range L, f i) = ∑ i ∈ Finset.range L, log2 (f i) := by
      intro L f hf
      induction L with
      | zero => simp
      | succ k ih =>
        have hpos_prod : 0 < ∏ i ∈ Finset.range k, f i :=
          Finset.prod_pos (fun i hi => hf i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
        have hfk : 0 < f k := hf k (Nat.lt_succ_self k)
        rw [Finset.prod_range_succ, Finset.sum_range_succ]
        unfold log2
        rw [Real.log_mul hpos_prod.ne' hfk.ne', add_div]
        congr 1
        exact ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hsum_log : (∑ ℓ : Fin P.lSig, log2 (gibbsSigZ P ℓ)) =
        log2 (∏ ℓ : Fin P.lSig, gibbsSigZ P ℓ) := by
      let f : ℕ → ℝ := fun ℓ =>
        ((2 ^ P.aSig ℓ + P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ : ℕ) : ℝ)
      have hf : ∀ ℓ < P.lSig, 0 < f ℓ := fun ℓ _ => by
        dsimp [f]
        have := P.q_ge_32
        exact div_pos (by exact_mod_cast (by omega : 0 < 2 ^ P.aSig ℓ + P.q - 1)) (by positivity)
      have hs : (∑ ℓ : Fin P.lSig, log2 (gibbsSigZ P ℓ)) =
          ∑ ℓ ∈ Finset.range P.lSig, log2 (f ℓ) := by
        rw [Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
        rw [hZ_eq ⟨ℓ, Finset.mem_range.mp hℓ⟩]
      have hp : (∏ ℓ : Fin P.lSig, gibbsSigZ P ℓ) = ∏ ℓ ∈ Finset.range P.lSig, f ℓ := by
        rw [Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl (fun ℓ hℓ => ?_)
        rw [hZ_eq ⟨ℓ, Finset.mem_range.mp hℓ⟩]
      rw [hs, hp, hlog_prod P.lSig f hf]
    rw [hsum_log, hprod_eq]
    have hZ_pos_R : (0 : ℝ) < (P.Z_num : ℝ) := by
      exact_mod_cast lt_trans (by positivity) P.Z_num_bounds.1
    have hSa_pos : (0 : ℝ) < ((2 ^ P.Sa : ℕ) : ℝ) := by positivity
    unfold log2
    rw [Real.log_div hZ_pos_R.ne' hSa_pos.ne', sub_div]
    congr 1
    rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]
    have h2ne : Real.log 2 ≠ 0 := log_two_pos.ne'
    have hlog2_eq : Real.log (2 : ℕ) / Real.log 2 = 1 := by
      rw [Nat.cast_ofNat, div_self h2ne]
    rw [hlog2_eq, mul_one]

noncomputable def gibbsBufCost (P : CompilerParams) (y : Fin P.N_buf) : ℝ :=
  (bufCostQ P y ⟨0, P.N_buf_bounds.1⟩ : ℝ)

noncomputable def gibbsBufZ (P : CompilerParams) : ℝ :=
  ∑ y : Fin P.N_buf, (2 : ℝ) ^ (-gibbsBufCost P y)

noncomputable def gibbsBufProb (P : CompilerParams) (y : Fin P.N_buf) : ℝ :=
  (2 : ℝ) ^ (-gibbsBufCost P y) / gibbsBufZ P

private lemma permTest_gibbs_buf_prop (P : CompilerParams) :
    IsProbDist (gibbsBufProb P) ∧ (∀ y, 0 < gibbsBufProb P y) ∧
    (∑ y : Fin P.N_buf, gibbsBufProb P y * gibbsBufCost P y) < 1 ∧
    log2 (gibbsBufZ P) = (1 + (P.Sa : ℝ) - (P.h : ℝ)) + log2 ((2 ^ P.H_buf - 1 : ℕ) : ℝ) := by
  have hN := P.N_buf_bounds
  have hN_pos : 0 < P.N_buf := hN.1
  have hN0_lt : P.N0 < P.N_buf := hN.2.1
  have hZ_lt := hN.2.2
  have hb_cost : ∀ y : Fin P.N_buf,
      gibbsBufCost P y = if y.1 < P.N0 then 0 else (P.H_buf : ℝ) := fun y => by
    unfold gibbsBufCost bufCostQ
    have hmod : (y.1 + P.N_buf - 0) % P.N_buf = y.1 := by
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt y.2]
    simp only [hmod]
    split_ifs <;> simp
  have hc1 : (Finset.univ.filter (fun y : Fin P.N_buf => y.1 < P.N0)).card = P.N0 := by
    symm
    rw [← Fintype.card_fin P.N0]
    refine Finset.card_nbij'
      (fun a : Fin P.N0 => ⟨a.1, lt_trans a.2 hN0_lt⟩)
      (fun y : Fin P.N_buf => if h : y.1 < P.N0 then ⟨y.1, h⟩ else ⟨0, by
        unfold CompilerParams.N0; omega⟩)
      ?_ ?_ ?_ ?_
    · intro a _; simp [a.2]
    · intro y hy
      have hy' : y.1 < P.N0 := (Finset.mem_filter.mp hy).2
      simp [hy']
    · intro a _; simp [a.2]
    · intro y hy
      have hy' : y.1 < P.N0 := (Finset.mem_filter.mp hy).2
      ext; simp [hy']
  have hc2 : (Finset.univ.filter (fun y : Fin P.N_buf => ¬ y.1 < P.N0)).card = P.N_buf - P.N0 := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin P.N_buf)))
      (p := fun y : Fin P.N_buf => y.1 < P.N0)
    rw [Finset.card_univ, Fintype.card_fin, hc1] at htot
    omega
  have hZ_sum : gibbsBufZ P =
      (P.N0 : ℝ) + ((P.N_buf - P.N0 : ℕ) : ℝ) * (2 : ℝ) ^ (-(P.H_buf : ℝ)) := by
    unfold gibbsBufZ
    simp_rw [hb_cost]
    have hpart : ∀ y : Fin P.N_buf,
        (2 : ℝ) ^ (-(if y.1 < P.N0 then (0 : ℝ) else (P.H_buf : ℝ))) =
          (if y.1 < P.N0 then 1 else 0) +
          (if ¬ y.1 < P.N0 then (2 : ℝ) ^ (-(P.H_buf : ℝ)) else 0) := by
      intro y; by_cases hy : y.1 < P.N0 <;> simp [hy]
    simp_rw [hpart, Finset.sum_add_distrib, ← Finset.sum_filter]
    rw [Finset.sum_const, hc1, nsmul_eq_mul, mul_one, Finset.sum_const, hc2, nsmul_eq_mul]
  have hH_ge : 34 ≤ P.H_buf := by
    have h1 := P.h_bounds.1
    have h2 : 32 ≤ P.s0 := by unfold CompilerParams.s0; omega
    unfold CompilerParams.H_buf; omega
  have h2H_ge1 : 1 ≤ 2 ^ P.H_buf := Nat.one_le_two_pow
  have hZ_factor : gibbsBufZ P =
      (2 : ℝ) ^ (1 + (P.Sa : ℝ) - (P.h : ℝ)) * ((2 ^ P.H_buf - 1 : ℕ) : ℝ) := by
    have hN0_eq : (P.N0 : ℝ) = (2 : ℝ) ^ (1 + (P.Sa : ℝ) + (P.s0 : ℝ)) - (P.Z_num : ℝ) := by
      unfold CompilerParams.N0
      rw [Nat.cast_sub hZ_lt.le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_add,
        Nat.cast_one]
      norm_cast
      rw [← Real.rpow_natCast (2 : ℝ) (1 + P.Sa + P.s0)]
      push_cast; ring_nf
    have hNbuf_eq : (P.N_buf : ℝ) =
        (P.Z_num : ℝ) * (((2 : ℝ) ^ (P.H_buf : ℝ)) - 1) := by
      unfold CompilerParams.N_buf
      rw [Nat.cast_mul, Nat.cast_sub h2H_ge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        ← Real.rpow_natCast (2 : ℝ) P.H_buf]
    have hdiff_eq : ((P.N_buf - P.N0 : ℕ) : ℝ) =
        (P.Z_num : ℝ) * (2 : ℝ) ^ (P.H_buf : ℝ) -
          (2 : ℝ) ^ (1 + (P.Sa : ℝ) + (P.s0 : ℝ)) := by
      rw [Nat.cast_sub hN0_lt.le, hNbuf_eq, hN0_eq]; ring
    have h2H_pos : (0 : ℝ) < (2 : ℝ) ^ (P.H_buf : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
    have hmul_pow : (2 : ℝ) ^ (1 + (P.Sa : ℝ) + (P.s0 : ℝ)) * (2 : ℝ) ^ (-(P.H_buf : ℝ)) =
        (2 : ℝ) ^ (1 + (P.Sa : ℝ) - (P.h : ℝ)) := by
      rw [← Real.rpow_add zero_lt_two]
      congr 1
      have hHb : (P.H_buf : ℝ) = (P.h : ℝ) + (P.s0 : ℝ) := by
        unfold CompilerParams.H_buf; push_cast; rfl
      rw [hHb]; ring
    have hpow_H : (2 : ℝ) ^ (1 + (P.Sa : ℝ) - (P.h : ℝ)) * (2 : ℝ) ^ (P.H_buf : ℝ) =
        (2 : ℝ) ^ (1 + (P.Sa : ℝ) + (P.s0 : ℝ)) := by
      rw [← Real.rpow_add zero_lt_two]
      congr 1
      have hHb : (P.H_buf : ℝ) = (P.h : ℝ) + (P.s0 : ℝ) := by
        unfold CompilerParams.H_buf; push_cast; rfl
      rw [hHb]; ring
    have hsub_cast : ((2 ^ P.H_buf - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (P.H_buf : ℝ) - 1 := by
      rw [Nat.cast_sub h2H_ge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        ← Real.rpow_natCast (2 : ℝ) P.H_buf]
    rw [hZ_sum, hdiff_eq, hN0_eq, sub_mul, mul_assoc, ← Real.rpow_add zero_lt_two,
      add_neg_cancel, Real.rpow_zero, mul_one, hmul_pow, hsub_cast, mul_sub, mul_one, hpow_H]
    ring
  have hZ_pos : 0 < gibbsBufZ P := by
    rw [hZ_factor]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 + (P.Sa : ℝ) - (P.h : ℝ)) :=
      Real.rpow_pos_of_pos zero_lt_two _
    have h2H_gt1 : (0 : ℝ) < ((2 ^ P.H_buf - 1 : ℕ) : ℝ) := by
      have : 4 ≤ 2 ^ P.H_buf := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hH_ge)
      exact_mod_cast (by omega : 0 < 2 ^ P.H_buf - 1)
    exact mul_pos h2pos h2H_gt1
  refine ⟨⟨fun y => div_nonneg (Real.rpow_pos_of_pos zero_lt_two _).le hZ_pos.le, by
      dsimp [gibbsBufProb]; rw [← finset_sum_div]; exact div_self hZ_pos.ne'⟩,
    fun y => div_pos (Real.rpow_pos_of_pos zero_lt_two _) hZ_pos, ?_, ?_⟩
  · have hsum_cost : (∑ y : Fin P.N_buf, gibbsBufProb P y * gibbsBufCost P y) =
        ((P.N_buf - P.N0 : ℕ) : ℝ) * (2 : ℝ) ^ (-(P.H_buf : ℝ)) * (P.H_buf : ℝ) / gibbsBufZ P := by
      unfold gibbsBufProb
      simp_rw [hb_cost]
      have hpart : ∀ y : Fin P.N_buf,
          (2 : ℝ) ^ (-(if y.1 < P.N0 then (0 : ℝ) else (P.H_buf : ℝ))) / gibbsBufZ P *
            (if y.1 < P.N0 then (0 : ℝ) else (P.H_buf : ℝ)) =
          if ¬ y.1 < P.N0 then (2 : ℝ) ^ (-(P.H_buf : ℝ)) * (P.H_buf : ℝ) / gibbsBufZ P else 0 := by
        intro y; by_cases hy : y.1 < P.N0 <;> simp [hy]
      simp_rw [hpart, ← Finset.sum_filter, Finset.sum_const, hc2, nsmul_eq_mul]
      ring
    rw [hsum_cost, div_lt_one hZ_pos]
    have hnum_lt : ((P.N_buf - P.N0 : ℕ) : ℝ) * (2 : ℝ) ^ (-(P.H_buf : ℝ)) <
        (2 : ℝ) ^ (1 + (P.Sa : ℝ)) := by
      have hNbuf_eq : (P.N_buf : ℝ) =
          (P.Z_num : ℝ) * (((2 : ℝ) ^ (P.H_buf : ℝ)) - 1) := by
        unfold CompilerParams.N_buf
        rw [Nat.cast_mul, Nat.cast_sub h2H_ge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
          ← Real.rpow_natCast (2 : ℝ) P.H_buf]
      have hdiff_le : ((P.N_buf - P.N0 : ℕ) : ℝ) ≤ (P.N_buf : ℝ) := by
        exact_mod_cast Nat.sub_le P.N_buf P.N0
      have hle_Z : ((P.N_buf - P.N0 : ℕ) : ℝ) * (2 : ℝ) ^ (-(P.H_buf : ℝ)) ≤ (P.Z_num : ℝ) := by
        calc
          ((P.N_buf - P.N0 : ℕ) : ℝ) * (2 : ℝ) ^ (-(P.H_buf : ℝ))
              ≤ (P.Z_num : ℝ) * (((2 : ℝ) ^ (P.H_buf : ℝ)) - 1) *
                (2 : ℝ) ^ (-(P.H_buf : ℝ)) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos zero_lt_two _).le
                linarith
          _ = (P.Z_num : ℝ) * (1 - (2 : ℝ) ^ (-(P.H_buf : ℝ))) := by
                rw [mul_assoc, sub_mul, one_mul, ← Real.rpow_add zero_lt_two, add_neg_cancel,
                  Real.rpow_zero]
          _ ≤ (P.Z_num : ℝ) := by
                refine mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
                have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(P.H_buf : ℝ)) :=
                  Real.rpow_pos_of_pos zero_lt_two _
                linarith
      have hZ_ltR : (P.Z_num : ℝ) < (2 : ℝ) ^ (1 + (P.Sa : ℝ)) := by
        have h1 : (P.Z_num : ℝ) < ((2 ^ (1 + P.Sa) : ℕ) : ℝ) := by
          exact_mod_cast P.Z_num_bounds.2
        rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (1 + P.Sa), Nat.cast_add,
          Nat.cast_one] at h1
      exact lt_of_le_of_lt hle_Z hZ_ltR
    have hZ_ge : (2 : ℝ) ^ ((P.Sa : ℝ) + (P.s0 : ℝ)) ≤ gibbsBufZ P := by
      rw [hZ_factor]
      have h2H_half : (2 : ℝ) ^ ((P.H_buf : ℝ) - 1) ≤ ((2 ^ P.H_buf - 1 : ℕ) : ℝ) := by
        have h1 : 2 ^ (P.H_buf - 1) + 1 ≤ 2 ^ P.H_buf := by
          have hp : 2 ^ P.H_buf = 2 * 2 ^ (P.H_buf - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ P.H_buf)]
          have hp1 : 1 ≤ 2 ^ (P.H_buf - 1) := Nat.one_le_two_pow
          omega
        have h1R : ((2 ^ (P.H_buf - 1) : ℕ) : ℝ) ≤ ((2 ^ P.H_buf - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 ^ (P.H_buf - 1) ≤ 2 ^ P.H_buf - 1)
        rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (P.H_buf - 1),
          Nat.cast_sub (by omega : 1 ≤ P.H_buf), Nat.cast_one] at h1R
      have hmul_half : (2 : ℝ) ^ ((P.Sa : ℝ) + (P.s0 : ℝ)) =
          (2 : ℝ) ^ (1 + (P.Sa : ℝ) - (P.h : ℝ)) * (2 : ℝ) ^ ((P.H_buf : ℝ) - 1) := by
        rw [← Real.rpow_add zero_lt_two]
        congr 1
        have hHb : (P.H_buf : ℝ) = (P.h : ℝ) + (P.s0 : ℝ) := by
          unfold CompilerParams.H_buf; push_cast; rfl
        rw [hHb]; ring
      rw [hmul_half]
      exact mul_le_mul_of_nonneg_left h2H_half (Real.rpow_pos_of_pos zero_lt_two _).le
    have hHb_lt : 2 * (P.H_buf : ℝ) < (2 : ℝ) ^ (P.s0 : ℝ) := by
      have hb : 2 * (P.h + P.s0) < 2 ^ P.s0 := P.h_bounds.2.2
      have hbR : (2 * (P.h + P.s0) : ℝ) < ((2 ^ P.s0 : ℕ) : ℝ) := by exact_mod_cast hb
      have hHb : (P.H_buf : ℝ) = (P.h : ℝ) + (P.s0 : ℝ) := by
        unfold CompilerParams.H_buf; push_cast; rfl
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) P.s0] at hbR
      linarith
    have hH_nn : (0 : ℝ) ≤ (P.H_buf : ℝ) := Nat.cast_nonneg _
    have hmul_lt : ((P.N_buf - P.N0 : ℕ) : ℝ) * (2 : ℝ) ^ (-(P.H_buf : ℝ)) * (P.H_buf : ℝ) ≤
        (2 : ℝ) ^ (1 + (P.Sa : ℝ)) * (P.H_buf : ℝ) :=
      mul_le_mul_of_nonneg_right hnum_lt.le hH_nn
    have hsplit_2 : (2 : ℝ) ^ ((P.Sa : ℝ) + (P.s0 : ℝ)) =
        (2 : ℝ) ^ (P.Sa : ℝ) * (2 : ℝ) ^ (P.s0 : ℝ) := Real.rpow_add zero_lt_two _ _
    have hsplit_1 : (2 : ℝ) ^ (1 + (P.Sa : ℝ)) = 2 * (2 : ℝ) ^ (P.Sa : ℝ) := by
      rw [Real.rpow_add zero_lt_two, Real.rpow_one]
    have hSa_pos : (0 : ℝ) < (2 : ℝ) ^ (P.Sa : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
    have hfin_lt : (2 : ℝ) ^ (1 + (P.Sa : ℝ)) * (P.H_buf : ℝ) <
        (2 : ℝ) ^ ((P.Sa : ℝ) + (P.s0 : ℝ)) := by
      rw [hsplit_1, hsplit_2]
      calc
        2 * (2 : ℝ) ^ (P.Sa : ℝ) * (P.H_buf : ℝ) = (2 : ℝ) ^ (P.Sa : ℝ) * (2 * (P.H_buf : ℝ)) := by
          ring
        _ < (2 : ℝ) ^ (P.Sa : ℝ) * (2 : ℝ) ^ (P.s0 : ℝ) := mul_lt_mul_of_pos_left hHb_lt hSa_pos
    exact lt_of_le_of_lt hmul_lt (lt_of_lt_of_le hfin_lt hZ_ge)
  · rw [hZ_factor]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 + (P.Sa : ℝ) - (P.h : ℝ)) :=
      Real.rpow_pos_of_pos zero_lt_two _
    have h2H_gt1 : (0 : ℝ) < ((2 ^ P.H_buf - 1 : ℕ) : ℝ) := by
      have : 4 ≤ 2 ^ P.H_buf := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hH_ge)
      exact_mod_cast (by omega : 0 < 2 ^ P.H_buf - 1)
    unfold log2
    rw [Real.log_mul h2pos.ne' h2H_gt1.ne', add_div, Real.log_rpow zero_lt_two]
    congr 1
    have h2ne : Real.log 2 ≠ 0 := log_two_pos.ne'
    field_simp [h2ne]

private lemma card_filter_pi {α : Type*} [Fintype α] [DecidableEq α] {β : α → Type*}
    [∀ a, Fintype (β a)] (p : ∀ a, β a → Prop) [∀ a, DecidablePred (p a)] :
    (Finset.univ.filter (fun f : (a : α) → β a => ∀ a, p a (f a))).card =
      ∏ a : α, (Finset.univ.filter (fun y : β a => p a y)).card := by
  classical
  have h1 : (Finset.univ.filter (fun f : (a : α) → β a => ∀ a, p a (f a))).card =
      Fintype.card {f : (a : α) → β a // ∀ a, p a (f a)} := by
    rw [Fintype.card_coe]; rfl
  have h2 : Fintype.card {f : (a : α) → β a // ∀ a, p a (f a)} =
      Fintype.card ((a : α) → {y : β a // p a y}) :=
    Fintype.card_congr (Equiv.subtypePiEquivPi (p := p))
  have h3 : Fintype.card ((a : α) → {y : β a // p a y}) =
      ∏ a : α, Fintype.card {y : β a // p a y} := Fintype.card_pi
  have h4 : (∏ a : α, Fintype.card {y : β a // p a y}) =
      ∏ a : α, (Finset.univ.filter (fun y : β a => p a y)).card := by
    refine Finset.prod_congr rfl (fun a _ => ?_)
    rw [Fintype.card_coe]
    rfl
  exact h1.trans (h2.trans (h3.trans h4))

private lemma permTest_type_set_feasible_and_card (T : PermTest) {D r0 rt : ℚ}
    (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0)
    (M : FinitePermModel T) (k : ℕ+) (k₂ : ℕ)
    (cSig : Fin (compilerParamsOf T D r0 rt).lSig → Fin (compilerParamsOf T D r0 rt).q → ℕ)
    (hcSig : ∀ ℓ, ∑ e, cSig ℓ e = k.1)
    (cBuf : Fin (compilerParamsOf T D r0 rt).N_buf → ℕ) (hcBuf : ∑ y, cBuf y = k.1)
    (hbudget :
      let P := compilerParamsOf T D r0 rt
      let dS_type : ℝ := ∑ ℓ : Fin P.lSig, ∑ e : Fin P.q,
        ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e
      let dB_type : ℝ := ∑ y : Fin P.N_buf, ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y
      ((k.1 * M.size + k₂ : ℕ) : ℝ) * (rt : ℝ) ≤
        ((k.1 * M.size : ℕ) : ℝ) * ((P.lSig : ℝ) * (P.kPow : ℝ) + (P.h : ℝ) - 1 -
          dS_type - dB_type - (P.eps : ℝ) * (1 - (acceptanceFrac T M : ℝ)))) :
    let P := compilerParamsOf T D r0 rt
    let L := permTestToLossTable T D r0 rt
    let b : ℕ+ := ⟨k.1 * M.size + k₂, Nat.add_pos_left (Nat.mul_pos k.2 M.hSize) k₂⟩
    ∃ B : Finset (Word L.X b.1), B.Nonempty ∧
      (∃ dec : JDecoder L b.1, IsJFeasible L b D B dec) ∧
      ((B.card : ℝ) / ((L.X ^ b.1 : ℕ) : ℝ)) =
        (∏ ℓ : Fin P.lSig,
          (((Finset.univ.filter (fun u : Fin k.1 → Fin P.q =>
            ∀ e, wordCount u e = cSig ℓ e)).card : ℝ) / ((P.q ^ k.1 : ℕ) : ℝ)) ^ M.size) *
        (((Finset.univ.filter (fun u : Fin k.1 → Fin P.N_buf =>
          ∀ y, wordCount u y = cBuf y)).card : ℝ) / ((P.N_buf ^ k.1 : ℕ) : ℝ)) ^ M.size := by
  classical
  intro P L b
  have hP_exact := compilerParamsOf_exact hD0 hD1 hr0 hrt1 hrt2
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  have hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
  have hden_pos : (0 : ℝ) < (P.denom : ℝ) := by exact_mod_cast P.denom_bounds.1
  let e0 : Fin P.q := ⟨0, hq_pos⟩
  let b0 : Fin P.N_buf := ⟨0, hN_pos⟩
  let mIdx : Fin P.lSig := ⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩
  have hm : P.mWords = T.words.length := rfl
  have hn : P.nOps = totalOps T := rfl
  have hr : P.numRels = (opRelList T).length := rfl
  have hlSig_eq : P.lSig = 3 * (P.nOps - 1) + 1 := rfl
  -- Three-coloring for every tested word `r : Fin T.words.length`:
  let col : Fin T.words.length → Fin M.size → Fin 3 := fun r =>
    Classical.choose (perm_three_coloring M.size (evalWord M.gens T.words[r]))
  have hcol : ∀ r v, col r v = col r ((evalWord M.gens T.words[r])⁻¹ v) ↔
      evalWord M.gens T.words[r] v = v := fun r =>
    Classical.choose_spec (perm_three_coloring M.size (evalWord M.gens T.words[r]))
  let bCol : Fin T.words.length → Fin M.size → Fin 3 := fun r v =>
    col r ((evalWord M.gens T.words[r])⁻¹ v)
  let jV : Fin M.size → ℕ := fun v =>
    Classical.choose (exists_colorDatum_of_pairs P.mWords
      (fun r => (col ⟨r.1, hm ▸ r.2⟩ v, bCol ⟨r.1, hm ▸ r.2⟩ v)))
  have hjV_spec : ∀ v, jV v < 9 ^ P.mWords ∧ ∀ r : Fin P.mWords,
      colorPairAt (jV v) r.1 = (col ⟨r.1, hm ▸ r.2⟩ v, bCol ⟨r.1, hm ▸ r.2⟩ v) := fun v =>
    Classical.choose_spec (exists_colorDatum_of_pairs P.mWords
      (fun r => (col ⟨r.1, hm ▸ r.2⟩ v, bCol ⟨r.1, hm ▸ r.2⟩ v)))
  -- Coordinate split `Fin b.1 ≃ (Fin k.1 × Fin M.size) ⊕ Fin k₂`:
  let coordEquiv : (Fin k.1 × Fin M.size) ⊕ Fin k₂ ≃ Fin b.1 :=
    { toFun := fun
        | Sum.inl uv => ⟨uv.1.1 * M.size + uv.2.1, by
            dsimp [b]
            calc
              uv.1.1 * M.size + uv.2.1 < uv.1.1 * M.size + M.size := Nat.add_lt_add_left uv.2.2 _
              _ = (uv.1.1 + 1) * M.size := by ring
              _ ≤ k.1 * M.size := Nat.mul_le_mul_right _ uv.1.2
              _ ≤ k.1 * M.size + k₂ := Nat.le_add_right _ _⟩
        | Sum.inr t => ⟨k.1 * M.size + t.1, by dsimp [b]; omega⟩
      invFun := fun pos =>
        if h : pos.1 < k.1 * M.size then
          Sum.inl (⟨pos.1 / M.size, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h)⟩,
            ⟨pos.1 % M.size, Nat.mod_lt _ M.hSize⟩)
        else Sum.inr ⟨pos.1 - k.1 * M.size, by dsimp [b] at pos; omega⟩
      left_inv := fun
        | Sum.inl uv => by
          have hlt : uv.1.1 * M.size + uv.2.1 < k.1 * M.size := by
            calc
              _ < uv.1.1 * M.size + M.size := Nat.add_lt_add_left uv.2.2 _
              _ = (uv.1.1 + 1) * M.size := by ring
              _ ≤ k.1 * M.size := Nat.mul_le_mul_right _ uv.1.2
          simp only [hlt, ↓reduceDIte]
          congr 1; ext
          · rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ M.hSize,
              Nat.div_eq_of_lt uv.2.2, zero_add]
          · rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt uv.2.2]
        | Sum.inr t => by
          have hge : ¬ k.1 * M.size + t.1 < k.1 * M.size := by omega
          simp [hge]
      right_inv := fun pos => by
        by_cases h : pos.1 < k.1 * M.size
        · simp only [h, ↓reduceDIte]; ext; exact Nat.div_add_mod' pos.1 M.size
        · simp only [h, ↓reduceDIte]; ext; omega }
  -- Single-letter split `Fin L.X ≃ (Fin 4 → Fin P.q) × (Fin P.lSig → Fin P.q) × Fin P.T_tag × Fin
  -- P.N_buf`:
  let xEquiv : Fin L.X ≃
      (Fin 4 → Fin P.q) × (Fin P.lSig → Fin P.q) × Fin P.T_tag × Fin P.N_buf :=
    { toFun := fun x =>
        let m : Fin P.M0 := ⟨x.1 / P.N_buf, Nat.div_lt_of_lt_mul (by
          rw [mul_comm]; exact x.2)⟩
        let y : Fin P.N_buf := ⟨x.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
        (mainRaw P m.1, mainSig P m.1, mainTag P m.1, y)
      invFun := fun rst =>
        let m := mainIdxEncode P rst.1 rst.2.1 rst.2.2.1
        ⟨m.1 * P.N_buf + rst.2.2.2.1, by
          change m.1 * P.N_buf + rst.2.2.2.1 < P.M0 * P.N_buf
          calc
            m.1 * P.N_buf + rst.2.2.2.1 < m.1 * P.N_buf + P.N_buf :=
              Nat.add_lt_add_left rst.2.2.2.2 _
            _ = (m.1 + 1) * P.N_buf := by ring
            _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩
      left_inv := fun x => by
        dsimp
        have hm_eq : mainIdxEncode P (mainRaw P (x.1 / P.N_buf)) (mainSig P (x.1 / P.N_buf))
            (mainTag P (x.1 / P.N_buf)) =
            ⟨x.1 / P.N_buf, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact x.2)⟩ :=
          mainIdxEncode_eta P ⟨x.1 / P.N_buf, _⟩
        ext
        rw [congrArg Fin.val hm_eq]
        exact Nat.div_add_mod' x.1 P.N_buf
      right_inv := fun rst => by
        dsimp
        have hdiv : ((mainIdxEncode P rst.1 rst.2.1 rst.2.2.1).1 * P.N_buf + rst.2.2.2.1) /
            P.N_buf = (mainIdxEncode P rst.1 rst.2.1 rst.2.2.1).1 := by
          rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN_pos,
            Nat.div_eq_of_lt rst.2.2.2.2, zero_add]
        have hmod : ((mainIdxEncode P rst.1 rst.2.1 rst.2.2.1).1 * P.N_buf + rst.2.2.2.1) %
            P.N_buf = rst.2.2.2.1 := by
          rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt rst.2.2.2.2]
        rcases rst with ⟨rw1, sg1, tg1, bf1⟩
        dsimp at hdiv hmod ⊢
        rw [hdiv]
        have hmr := mainRaw_mainIdxEncode P rw1 sg1 tg1
        have hms := mainSig_mainIdxEncode P rw1 sg1 tg1
        have hmt := mainTag_mainIdxEncode P rw1 sg1 tg1
        ext <;> simp [hmr, hms, hmt, hmod] }
  let opPerm : Fin P.lSig → Equiv.Perm (Fin M.size) := fun ℓ =>
    if ℓ.1 < P.lSig - 1 then evalOpName T M (ℓ.1 / 3 + 1) else 1
  let centerOfRaw : ((Fin k.1 × Fin M.size) → Fin 4 → Fin P.q) →
      Fin k.1 → Fin M.size → Fin P.lSig → Fin P.q := fun rawVec u v ℓ =>
    if hℓ : ℓ.1 < P.lSig - 1 then
      rawVec (u, (opPerm ℓ)⁻¹ v) (sigRawSlot P ℓ)
    else
      ⟨affineMarker P.q (jV v) 0 (rawVec (u, v) 3).1, Nat.mod_lt _ hq_pos⟩
  let rawOf (w : Word L.X b.1) (uv : Fin k.1 × Fin M.size) : Fin 4 → Fin P.q :=
    (xEquiv (w (coordEquiv (Sum.inl uv)))).1
  let sigOf (w : Word L.X b.1) (uv : Fin k.1 × Fin M.size) : Fin P.lSig → Fin P.q :=
    (xEquiv (w (coordEquiv (Sum.inl uv)))).2.1
  let bufOf (w : Word L.X b.1) (uv : Fin k.1 × Fin M.size) : Fin P.N_buf :=
    (xEquiv (w (coordEquiv (Sum.inl uv)))).2.2.2
  let errOf (w : Word L.X b.1) (v : Fin M.size) (ℓ : Fin P.lSig) (u : Fin k.1) : Fin P.q :=
    sigOf w (u, v) ℓ - centerOfRaw (rawOf w) u v ℓ
  let B₀ : Finset (Word L.X b.1) := Finset.univ.filter (fun w =>
    (∀ v : Fin M.size, ∀ ℓ : Fin P.lSig, ∀ e : Fin P.q,
      wordCount (errOf w v ℓ) e = cSig ℓ e) ∧
    (∀ v : Fin M.size, ∀ y : Fin P.N_buf,
      wordCount (fun u : Fin k.1 => bufOf w (u, v)) y = cBuf y))
  -- Exact equivalence for `Word L.X b.1` separating `(raw, tag, err, buf, tail)`:
  let fullEquiv : Word L.X b.1 ≃
      ((Fin k.1 × Fin M.size) → Fin 4 → Fin P.q) ×
      ((Fin k.1 × Fin M.size) → Fin P.T_tag) ×
      ((Fin M.size × Fin P.lSig) → (Fin k.1 → Fin P.q)) ×
      (Fin M.size → (Fin k.1 → Fin P.N_buf)) ×
      (Fin k₂ → Fin L.X) :=
    { toFun := fun w =>
        (rawOf w, fun uv => (xEquiv (w (coordEquiv (Sum.inl uv)))).2.2.1,
          fun vℓ => errOf w vℓ.1 vℓ.2, fun v u => bufOf w (u, v),
          fun t => w (coordEquiv (Sum.inr t)))
      invFun := fun data pos =>
        match coordEquiv.symm pos with
        | Sum.inl uv => xEquiv.symm (data.1 uv,
            fun ℓ => centerOfRaw data.1 uv.1 uv.2 ℓ + data.2.2.1 (uv.2, ℓ) uv.1,
            data.2.1 uv, data.2.2.2.1 uv.2 uv.1)
        | Sum.inr t => data.2.2.2.2 t
      left_inv := fun w => by
        ext1 pos
        cases hsp : coordEquiv.symm pos with
        | inl uv =>
          dsimp
          have hpos : coordEquiv (Sum.inl uv) = pos := by
            rw [← hsp]; exact coordEquiv.apply_symm_apply pos
          rw [← hpos]
          have hsum : (fun ℓ => centerOfRaw (rawOf w) uv.1 uv.2 ℓ + errOf w uv.2 uv.1 ℓ) =
              sigOf w uv := by
            ext ℓ; dsimp [errOf, sigOf]; exact add_sub_cancel _ _
          dsimp [rawOf, sigOf, bufOf]
          have hsub : (fun ℓ => centerOfRaw (fun uv => (xEquiv (w (coordEquiv (Sum.inl uv)))).1)
              uv.1 uv.2 ℓ + ((xEquiv (w (coordEquiv (Sum.inl (uv.1, uv.2))))).2.1 ℓ -
              centerOfRaw (fun uv => (xEquiv (w (coordEquiv (Sum.inl uv)))).1) uv.1 uv.2 ℓ)) =
              (xEquiv (w (coordEquiv (Sum.inl uv)))).2.1 := by
            ext ℓ; exact add_sub_cancel _ _
          rw [hsub]
          exact xEquiv.symm_apply_apply _
        | inr t =>
          dsimp
          have hpos : coordEquiv (Sum.inr t) = pos := by
            rw [← hsp]; exact coordEquiv.apply_symm_apply pos
          rw [hpos]
      right_inv := fun data => by
        rcases data with ⟨rwV, tgV, errV, bfV, tlV⟩
        have hraw : rawOf (fun pos => match coordEquiv.symm pos with
            | Sum.inl uv => xEquiv.symm (rwV uv, fun ℓ => centerOfRaw rwV uv.1 uv.2 ℓ +
                errV (uv.2, ℓ) uv.1, tgV uv, bfV uv.2 uv.1)
            | Sum.inr t => tlV t) = rwV := by
          ext1 uv; dsimp [rawOf]
          rw [coordEquiv.symm_apply_apply, xEquiv.apply_symm_apply]
        have hsig : ∀ uv ℓ, sigOf (fun pos => match coordEquiv.symm pos with
            | Sum.inl uv => xEquiv.symm (rwV uv, fun ℓ => centerOfRaw rwV uv.1 uv.2 ℓ +
                errV (uv.2, ℓ) uv.1, tgV uv, bfV uv.2 uv.1)
            | Sum.inr t => tlV t) uv ℓ = centerOfRaw rwV uv.1 uv.2 ℓ + errV (uv.2, ℓ) uv.1 := by
          intro uv ℓ; dsimp [sigOf]
          rw [coordEquiv.symm_apply_apply, xEquiv.apply_symm_apply]
        have htg : (fun uv => (xEquiv ((fun pos => match coordEquiv.symm pos with
            | Sum.inl uv => xEquiv.symm (rwV uv, fun ℓ => centerOfRaw rwV uv.1 uv.2 ℓ +
                errV (uv.2, ℓ) uv.1, tgV uv, bfV uv.2 uv.1)
            | Sum.inr t => tlV t) (coordEquiv (Sum.inl uv)))).2.2.1) = tgV := by
          ext1 uv; dsimp; rw [coordEquiv.symm_apply_apply, xEquiv.apply_symm_apply]
        have hbf : (fun v u => bufOf (fun pos => match coordEquiv.symm pos with
            | Sum.inl uv => xEquiv.symm (rwV uv, fun ℓ => centerOfRaw rwV uv.1 uv.2 ℓ +
                errV (uv.2, ℓ) uv.1, tgV uv, bfV uv.2 uv.1)
            | Sum.inr t => tlV t) (u, v)) = bfV := by
          ext1 v; ext1 u; dsimp [bufOf]
          rw [coordEquiv.symm_apply_apply, xEquiv.apply_symm_apply]
        have herr : (fun vℓ : Fin M.size × Fin P.lSig => errOf (fun pos =>
            match coordEquiv.symm pos with
            | Sum.inl uv => xEquiv.symm (rwV uv, fun ℓ => centerOfRaw rwV uv.1 uv.2 ℓ +
                errV (uv.2, ℓ) uv.1, tgV uv, bfV uv.2 uv.1)
            | Sum.inr t => tlV t) vℓ.1 vℓ.2) = errV := by
          ext1 vℓ; ext1 u; dsimp [errOf]
          rw [hraw, hsig (u, vℓ.1) vℓ.2, add_sub_cancel_left]
        have htl : (fun t => (fun pos => match coordEquiv.symm pos with
            | Sum.inl uv => xEquiv.symm (rwV uv, fun ℓ => centerOfRaw rwV uv.1 uv.2 ℓ +
                errV (uv.2, ℓ) uv.1, tgV uv, bfV uv.2 uv.1)
            | Sum.inr t => tlV t) (coordEquiv (Sum.inr t))) = tlV := by
          ext1 t; dsimp; rw [coordEquiv.symm_apply_apply]
        ext1
        · exact hraw
        · ext1
          · exact htg
          · ext1
            · exact herr
            · ext1
              · exact hbf
              · exact htl }
  -- Compute `B₀.card` and show `B₀.Nonempty`:
  have hB₀_card : B₀.card =
      ((P.q ^ 4 * P.T_tag) ^ (k.1 * M.size)) *
      (∏ ℓ : Fin P.lSig,
        (Finset.univ.filter (fun u : Fin k.1 → Fin P.q => ∀ e, wordCount u e = cSig ℓ e)).card ^
          M.size) *
      ((Finset.univ.filter (fun u : Fin k.1 → Fin P.N_buf =>
        ∀ y, wordCount u y = cBuf y)).card ^ M.size) *
      (L.X ^ k₂) := by
    let errSet := Finset.univ.filter
      (fun ef : (Fin M.size × Fin P.lSig) → (Fin k.1 → Fin P.q) =>
        ∀ vℓ : Fin M.size × Fin P.lSig, ∀ e, wordCount (ef vℓ) e = cSig vℓ.2 e)
    let bufSet := Finset.univ.filter
      (fun bf : Fin M.size → (Fin k.1 → Fin P.N_buf) =>
        ∀ v : Fin M.size, ∀ y, wordCount (bf v) y = cBuf y)
    let imgSet := Finset.univ ×ˢ Finset.univ ×ˢ errSet ×ˢ bufSet ×ˢ Finset.univ
    have hcard_bij : B₀.card = imgSet.card := by
      refine Finset.card_nbij' fullEquiv fullEquiv.symm ?_ ?_
        (fun w _ => fullEquiv.left_inv w) (fun d _ => fullEquiv.right_inv d)
      · intro w hw
        have hw' := (Finset.mem_filter.mp hw).2
        simp only [imgSet, Finset.mem_product, Finset.mem_univ, true_and, errSet, bufSet,
          Finset.mem_filter]
        exact ⟨fun vℓ => hw'.1 vℓ.1 vℓ.2, hw'.2⟩
      · intro d hd
        simp only [imgSet, Finset.mem_product, Finset.mem_univ, true_and, errSet, bufSet,
          Finset.mem_filter] at hd
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hback := fullEquiv.right_inv d
        have herr_eq : (fun vℓ : Fin M.size × Fin P.lSig =>
            errOf (fullEquiv.symm d) vℓ.1 vℓ.2) = d.2.2.1 :=
          congrArg (fun z => z.2.2.1) hback
        have hbuf_eq : (fun v u => bufOf (fullEquiv.symm d) (u, v)) = d.2.2.2.1 :=
          congrArg (fun z => z.2.2.2.1) hback
        refine ⟨fun v ℓ => ?_, fun v => ?_⟩
        · have he := congrFun herr_eq (v, ℓ)
          dsimp at he
          rw [he]
          exact hd.1 (v, ℓ)
        · have hb := congrFun hbuf_eq v
          dsimp at hb
          rw [hb]
          exact hd.2 v
    rw [hcard_bij]
    simp only [imgSet, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin]
    have herr_card : errSet.card = ∏ ℓ : Fin P.lSig,
        (Finset.univ.filter (fun u : Fin k.1 → Fin P.q => ∀ e, wordCount u e = cSig ℓ e)).card ^
          M.size := by
      dsimp [errSet]
      rw [card_filter_pi (fun (vℓ : Fin M.size × Fin P.lSig) (u : Fin k.1 → Fin P.q) =>
        ∀ e, wordCount u e = cSig vℓ.2 e)]
      rw [Fintype.prod_prod_type, Finset.prod_comm]
      refine Finset.prod_congr rfl (fun ℓ _ => by simp)
    have hbuf_card : bufSet.card =
        (Finset.univ.filter (fun u : Fin k.1 → Fin P.N_buf =>
          ∀ y, wordCount u y = cBuf y)).card ^ M.size := by
      dsimp [bufSet]
      rw [card_filter_pi (fun (_ : Fin M.size) (u : Fin k.1 → Fin P.N_buf) =>
        ∀ y, wordCount u y = cBuf y)]
      simp
    rw [herr_card, hbuf_card]
    have hpow_rt : (P.q ^ 4) ^ (k.1 * M.size) * P.T_tag ^ (k.1 * M.size) =
        (P.q ^ 4 * P.T_tag) ^ (k.1 * M.size) := by rw [← mul_pow]
    calc
      (P.q ^ 4) ^ (k.1 * M.size) * (P.T_tag ^ (k.1 * M.size) * (errSet.card *
          (bufSet.card * L.X ^ k₂)))
          = ((P.q ^ 4) ^ (k.1 * M.size) * P.T_tag ^ (k.1 * M.size)) * errSet.card *
              bufSet.card * L.X ^ k₂ := by ring
      _ = _ := by rw [hpow_rt, herr_card, hbuf_card]
  have hB₀_ne : B₀.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hmt
    have hc0 : B₀.card = 0 := by rw [hmt]; simp
    rw [hB₀_card] at hc0
    have hSig_ne : ∀ ℓ, 0 < (Finset.univ.filter (fun u : Fin k.1 → Fin P.q =>
        ∀ e, wordCount u e = cSig ℓ e)).card := fun ℓ => by
      have hm := method_of_types_card_lower_bound k.2 (cSig ℓ) (hcSig ℓ)
      have hpos : (0 : ℝ) < ((k.1 + 1 : ℝ) ^ (-(Fintype.card (Fin P.q) : ℝ))) *
          (2 : ℝ) ^ ((k.1 : ℝ) * shannonEntropy (fun e => (cSig ℓ e : ℝ) / (k.1 : ℝ))) :=
        mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos zero_lt_two _)
      exact_mod_cast lt_of_lt_of_le hpos hm
    have hBuf_ne : 0 < (Finset.univ.filter (fun u : Fin k.1 → Fin P.N_buf =>
        ∀ y, wordCount u y = cBuf y)).card := by
      have hm := method_of_types_card_lower_bound k.2 cBuf hcBuf
      have hpos : (0 : ℝ) < ((k.1 + 1 : ℝ) ^ (-(Fintype.card (Fin P.N_buf) : ℝ))) *
          (2 : ℝ) ^ ((k.1 : ℝ) * shannonEntropy (fun y => (cBuf y : ℝ) / (k.1 : ℝ))) :=
        mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos zero_lt_two _)
      exact_mod_cast lt_of_lt_of_le hpos hm
    have hprod_pos : 0 < ∏ ℓ : Fin P.lSig,
        (Finset.univ.filter (fun u : Fin k.1 → Fin P.q => ∀ e, wordCount u e = cSig ℓ e)).card ^
          M.size := Finset.prod_pos (fun ℓ _ => pow_pos (hSig_ne ℓ) _)
    have hpos_all : 0 < ((P.q ^ 4 * P.T_tag) ^ (k.1 * M.size)) *
        (∏ ℓ : Fin P.lSig, (Finset.univ.filter (fun u : Fin k.1 → Fin P.q =>
          ∀ e, wordCount u e = cSig ℓ e)).card ^ M.size) *
        ((Finset.univ.filter (fun u : Fin k.1 → Fin P.N_buf =>
          ∀ y, wordCount u y = cBuf y)).card ^ M.size) * (L.X ^ k₂) :=
      mul_pos (mul_pos (mul_pos (pow_pos (mul_pos (pow_pos hq_pos _) P.T_tag_pos) _) hprod_pos)
        (pow_pos hBuf_ne _)) (pow_pos L.hX _)
    omega
  -- Prove `IsJFeasible L b D B₀ dec` via `posterior_risk_1_2_J`:
  have hfeas : ∃ dec : JDecoder L b.1, IsJFeasible L b D B₀ dec := by
    rw [posterior_risk_1_2_J L b D B₀ hB₀_ne]
    intro μ hμ hsupp
    have hμ_sumB : ∑ w ∈ B₀, μ w = 1 := by
      rw [← hμ.2]
      symm
      exact Finset.sum_subset (Finset.subset_univ B₀) (fun w _ hw => hsupp w hw)
    have hpos_split : (∑ pos : Fin b.1, g L (fun x => ∑ w : Word L.X b.1,
        if w pos = x then μ w else 0)) =
        (∑ u : Fin k.1, ∑ v : Fin M.size, g L (fun x => ∑ w : Word L.X b.1,
          if w (coordEquiv (Sum.inl (u, v))) = x then μ w else 0)) +
        ∑ t : Fin k₂, g L (fun x => ∑ w : Word L.X b.1,
          if w (coordEquiv (Sum.inr t)) = x then μ w else 0) := by
      rw [← Equiv.sum_comp coordEquiv, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [hpos_split]
    have htail_le : ∑ t : Fin k₂, g L (fun x => ∑ w : Word L.X b.1,
        if w (coordEquiv (Sum.inr t)) = x then μ w else 0) ≤
        (k₂ : ℝ) * ((P.P0 : ℝ) / (P.denom : ℝ)) := by
      calc
        _ ≤ ∑ _t : Fin k₂, ((P.P0 : ℝ) / (P.denom : ℝ)) := by
          refine Finset.sum_le_sum (fun t _ => permTest_g_le_P0 T hD0 hD1 hr0 hrt1 hrt2 ?_)
          exact ⟨fun x => Finset.sum_nonneg (fun w _ => by split_ifs <;> [exact hμ.1 w; exact
              le_rfl]),
            by rw [Finset.sum_comm]; simp [hμ.2]⟩
        _ = (k₂ : ℝ) * ((P.P0 : ℝ) / (P.denom : ℝ)) := by simp
    -- Active coordinates `(u, v) : Fin k.1 × Fin M.size`:
    let pMainUV (u : Fin k.1) (v : Fin M.size) (m : Fin P.M0) : ℝ :=
      ∑ w : Word L.X b.1, if (w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf = m.1 then μ w else 0
    let pRawUV (u : Fin k.1) (v : Fin M.size) (s : Fin 4) (x : Fin P.q) : ℝ :=
      ∑ w : Word L.X b.1, if rawOf w (u, v) s = x then μ w else 0
    let pBufUV (u : Fin k.1) (v : Fin M.size) (y : Fin P.N_buf) : ℝ :=
      ∑ w : Word L.X b.1, if bufOf w (u, v) = y then μ w else 0
    let pCUV (u : Fin k.1) (v : Fin M.size) (ℓ : Fin P.lSig) (x : Fin P.q) : ℝ :=
      ∑ w : Word L.X b.1, if centerOfRaw (rawOf w) u v ℓ = x then μ w else 0
    let prUV (u : Fin k.1) (v : Fin M.size) (ℓ : Fin P.lSig) : ℝ :=
      ∑ w : Word L.X b.1,
        if sigOf w (u, v) ℓ ≠ centerOfRaw (rawOf w) u v ℓ then μ w else 0
    have huv_bound : ∀ u : Fin k.1, ∀ v : Fin M.size,
        g L (fun x => ∑ w : Word L.X b.1,
          if w (coordEquiv (Sum.inl (u, v))) = x then μ w else 0) ≤
        ((P.B : ℝ) +
          ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
            (prUV u v ℓ + V_R hq_pos (pCUV u v ℓ) - V_R hq_pos (pRawUV u v (sigRawSlot P ℓ))) +
          (P.eps : ℝ) * psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept (jV v)
            (fun i => F_R (pRawUV u v ⟨i.1, by omega⟩))
            (fun ℓ => F_R (pCUV u v ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)) +
          ∑ y : Fin P.N_buf, pBufUV u v y * gibbsBufCost P y) / (P.denom : ℝ) := by
      intro u v
      let px : Fin L.X → ℝ := fun x =>
        ∑ w : Word L.X b.1, if w (coordEquiv (Sum.inl (u, v))) = x then μ w else 0
      have hpx : IsProbDist px :=
        ⟨fun x => Finset.sum_nonneg (fun w _ => by split_ifs <;> [exact hμ.1 w; exact le_rfl]),
          by dsimp [px]; rw [Finset.sum_comm]; simp [hμ.2]⟩
      have hg_split := permTest_g_le_main_add_buf T hD0 hD1 hr0 hrt1 hrt2 hpx b0
      let ν : Fin P.M0 × (Fin P.lSig → Fin P.q) → ℝ := fun mc =>
        ∑ w : Word L.X b.1,
          if (w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf = mc.1.1 ∧
            centerOfRaw (rawOf w) u v = mc.2 then μ w else 0
      have hν : IsProbDist ν := by
        refine ⟨fun mc => Finset.sum_nonneg (fun w _ => by
            split_ifs <;> [exact hμ.1 w; exact le_rfl]), ?_⟩
        dsimp [ν]
        rw [Finset.sum_comm]
        have hw1 : ∀ w : Word L.X b.1, ∑ mc : Fin P.M0 × (Fin P.lSig → Fin P.q),
            (if (w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf = mc.1.1 ∧
              centerOfRaw (rawOf w) u v = mc.2 then μ w else 0) = μ w := by
          intro w
          let m0 : Fin P.M0 := ⟨(w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf,
            Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact (w _).2)⟩
          have heq : ∀ mc : Fin P.M0 × (Fin P.lSig → Fin P.q),
              ((w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf = mc.1.1 ∧
                centerOfRaw (rawOf w) u v = mc.2) ↔
              mc = (m0, centerOfRaw (rawOf w) u v) := fun mc => by
            constructor
            · rintro ⟨h1, h2⟩; exact Prod.ext (Fin.ext h1.symm) h2.symm
            · intro h; subst h; exact ⟨rfl, rfl⟩
          simp [heq]
        simp_rw [hw1, hμ.2]
      have hmL_eq : margLeft ν = pMainUV u v := by
        ext m; dsimp [margLeft, ν, pMainUV]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        by_cases hm_eq : (w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf = m.1
        · simp [hm_eq]
        · simp [hm_eq]
      have hraw_eq : ∀ s : Fin 4,
          (fun x : Fin P.q => ∑ m : Fin P.M0, if mainRaw P m.1 s = x then margLeft ν m else 0) =
          pRawUV u v s := by
        intro s; ext x; rw [hmL_eq]
        dsimp [pMainUV, pRawUV, rawOf, xEquiv]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        have hlt : (w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf < P.M0 :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact (w _).2)
        have hsum_m : ∀ (f : Fin P.M0 → ℝ), (∑ m : Fin P.M0,
            if m = ⟨(w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf, hlt⟩ then f m else 0) =
            f ⟨(w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf, hlt⟩ := fun f => by simp
        by_cases hrx : mainRaw P ((w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf) s = x
        · simp only [hrx, ↓reduceIte]
          have hs' : (∑ m : Fin P.M0, if mainRaw P m.1 s = x then
              (if (w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf = m.1 then μ w else 0) else 0) =
              ∑ m : Fin P.M0, if m = ⟨(w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf, hlt⟩
                then μ w else 0 := by
            refine Finset.sum_congr rfl (fun m _ => ?_)
            by_cases hm_eq : m = ⟨(w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf, hlt⟩
            · subst hm_eq; simp [hrx]
            · have hne : (w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf ≠ m.1 := fun h =>
                hm_eq (Fin.ext h.symm)
              simp [hm_eq, hne]
          rw [hs']; simp
        · simp only [hrx, ↓reduceIte]
          refine Finset.sum_eq_zero (fun m _ => ?_)
          by_cases hm_eq : (w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf = m.1
          · rw [← hm_eq]; simp [hrx]
          · simp [hm_eq]
      have hC_eq : ∀ ℓ : Fin P.lSig,
          (fun x : Fin P.q => ∑ mc, if mc.2 ℓ = x then ν mc else 0) = pCUV u v ℓ := by
        intro ℓ; ext x; dsimp [ν, pCUV]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        have hlt : (w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf < P.M0 :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact (w _).2)
        let mc0 : Fin P.M0 × (Fin P.lSig → Fin P.q) :=
          (⟨(w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf, hlt⟩, centerOfRaw (rawOf w) u v)
        have hiff : ∀ mc : Fin P.M0 × (Fin P.lSig → Fin P.q),
            ((w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf = mc.1.1 ∧
              centerOfRaw (rawOf w) u v = mc.2) ↔ mc = mc0 := fun mc => by
          constructor
          · rintro ⟨h1, h2⟩; exact Prod.ext (Fin.ext h1.symm) h2.symm
          · intro h; subst h; exact ⟨rfl, rfl⟩
        by_cases hcx : centerOfRaw (rawOf w) u v ℓ = x
        · simp only [hcx, ↓reduceIte]
          have hs' : (∑ mc : Fin P.M0 × (Fin P.lSig → Fin P.q),
              if mc.2 ℓ = x then (if (w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf = mc.1.1 ∧
                centerOfRaw (rawOf w) u v = mc.2 then μ w else 0) else 0) =
              ∑ mc, if mc = mc0 then μ w else 0 := by
            refine Finset.sum_congr rfl (fun mc _ => ?_)
            rw [hiff mc]
            by_cases hmc : mc = mc0
            · subst hmc; simp [mc0, hcx]
            · simp [hmc]
          rw [hs']; simp
        · simp only [hcx, ↓reduceIte]
          refine Finset.sum_eq_zero (fun mc _ => ?_)
          rw [hiff mc]
          by_cases hmc : mc = mc0
          · subst hmc; simp [mc0, hcx]
          · simp [hmc]
      have hpr_eq : ∀ ℓ : Fin P.lSig,
          (∑ mc, if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then ν mc else 0) = prUV u v ℓ := by
        intro ℓ; dsimp [ν, prUV, sigOf, xEquiv]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        have hlt : (w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf < P.M0 :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact (w _).2)
        let mc0 : Fin P.M0 × (Fin P.lSig → Fin P.q) :=
          (⟨(w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf, hlt⟩, centerOfRaw (rawOf w) u v)
        have hiff : ∀ mc : Fin P.M0 × (Fin P.lSig → Fin P.q),
            ((w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf = mc.1.1 ∧
              centerOfRaw (rawOf w) u v = mc.2) ↔ mc = mc0 := fun mc => by
          constructor
          · rintro ⟨h1, h2⟩; exact Prod.ext (Fin.ext h1.symm) h2.symm
          · intro h; subst h; exact ⟨rfl, rfl⟩
        by_cases hne : mainSig P ((w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf) ℓ ≠
            centerOfRaw (rawOf w) u v ℓ
        · simp only [hne, ↓reduceIte]
          have hs' : (∑ mc : Fin P.M0 × (Fin P.lSig → Fin P.q),
              if mainSig P mc.1.1 ℓ ≠ mc.2 ℓ then
                (if (w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf = mc.1.1 ∧
                  centerOfRaw (rawOf w) u v = mc.2 then μ w else 0) else 0) =
              ∑ mc, if mc = mc0 then μ w else 0 := by
            refine Finset.sum_congr rfl (fun mc _ => ?_)
            rw [hiff mc]
            by_cases hmc : mc = mc0
            · subst hmc; simp [mc0, hne]
            · simp [hmc]
          rw [hs']; simp
        · simp only [hne, ↓reduceIte]
          refine Finset.sum_eq_zero (fun mc _ => ?_)
          rw [hiff mc]
          by_cases hmc : mc = mc0
          · subst hmc; simp [mc0, hne]
          · simp [hmc]
      have hmarker : ∀ m c, ν (m, c) ≠ 0 →
          (c mIdx).1 = affineMarker P.q (jV v) 0 (mainRaw P m.1 3).1 := by
        intro m c hmc
        have hex : ∃ w : Word L.X b.1,
            (w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf = m.1 ∧
            centerOfRaw (rawOf w) u v = c := by
          by_contra hno
          exact hmc (Finset.sum_eq_zero (fun w _ => by
            split_ifs with hc
            · exfalso; exact hno ⟨w, hc⟩
            · rfl))
        obtain ⟨w, hwm, hwc⟩ := hex
        rw [← hwc, ← hwm]
        dsimp [centerOfRaw, mIdx, rawOf, xEquiv]
        have hnot : ¬ P.lSig - 1 < P.lSig - 1 := Nat.lt_irrefl _
        simp [hnot]
      have hpM_eq : (fun m : Fin P.M0 => ∑ y : Fin P.N_buf, px ⟨m.1 * P.N_buf + y.1, by
          calc
            m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
            _ = (m.1 + 1) * P.N_buf := by ring
            _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩) = margLeft ν := by
        rw [hmL_eq]; ext m; dsimp [px, pMainUV]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        have hlt_w : (w (coordEquiv (Sum.inl (u, v)))).1 < P.M0 * P.N_buf := (w _).2
        have hm_eq : (∃ y : Fin P.N_buf, (⟨m.1 * P.N_buf + y.1, by
            calc
              _ < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
              _ = (m.1 + 1) * P.N_buf := by ring
              _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ : Fin L.X) =
            w (coordEquiv (Sum.inl (u, v)))) ↔
            (w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf = m.1 := by
          constructor
          · rintro ⟨y, hy⟩
            have h1 := congrArg (fun x : Fin L.X => x.1 / P.N_buf) hy
            dsimp at h1
            rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN_pos, Nat.div_eq_of_lt y.2,
              zero_add] at h1
            exact h1.symm
          · intro hd
            refine ⟨⟨(w (coordEquiv (Sum.inl (u, v)))).1 % P.N_buf, Nat.mod_lt _ hN_pos⟩, ?_⟩
            ext; dsimp; rw [← hd]; exact Nat.div_add_mod' _ P.N_buf
        by_cases hd : (w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf = m.1
        · simp only [hd, ↓reduceIte]
          obtain ⟨y0, hy0⟩ := hm_eq.mpr hd
          have hs' : (∑ y : Fin P.N_buf, if w (coordEquiv (Sum.inl (u, v))) =
              ⟨m.1 * P.N_buf + y.1, _⟩ then μ w else 0) =
              ∑ y : Fin P.N_buf, if y = y0 then μ w else 0 := by
            refine Finset.sum_congr rfl (fun y _ => ?_)
            by_cases hy : y = y0
            · subst hy; simp [hy0]
            · have hne : w (coordEquiv (Sum.inl (u, v))) ≠ ⟨m.1 * P.N_buf + y.1, _⟩ := by
                intro heq
                have h2 := hy0.trans heq
                have hmod := congrArg (fun z : Fin L.X => z.1 % P.N_buf) h2
                dsimp at hmod
                rw [add_comm (m.1 * P.N_buf), mul_comm m.1 P.N_buf,
                  Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y0.2,
                  add_comm (m.1 * P.N_buf), mul_comm m.1 P.N_buf,
                  Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.2] at hmod
                exact hy (Fin.ext hmod.symm)
              simp [hy, hne]
          rw [hs']; simp
        · simp only [hd, ↓reduceIte]
          refine Finset.sum_eq_zero (fun y _ => ?_)
          have hne : w (coordEquiv (Sum.inl (u, v))) ≠ ⟨m.1 * P.N_buf + y.1, _⟩ := fun heq =>
            hd (hm_eq.mp ⟨y, heq.symm⟩)
          simp [hne]
      have hpB_eq : (fun y : Fin P.N_buf => ∑ m : Fin P.M0, px ⟨m.1 * P.N_buf + y.1, by
          calc
            m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
            _ = (m.1 + 1) * P.N_buf := by ring
            _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩) = pBufUV u v := by
        ext y; dsimp [px, pBufUV, bufOf, xEquiv]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        have hm_eq : ∀ m : Fin P.M0, (w (coordEquiv (Sum.inl (u, v))) =
            ⟨m.1 * P.N_buf + y.1, _⟩) ↔
            ((w (coordEquiv (Sum.inl (u, v)))).1 % P.N_buf = y.1 ∧
              (w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf = m.1) := fun m => by
          constructor
          · intro heq
            have h1 := congrArg Fin.val heq
            dsimp at h1
            rw [h1]
            exact ⟨by rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.2],
              by rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN_pos,
                Nat.div_eq_of_lt y.2, zero_add]⟩
          · rintro ⟨hm1, hm2⟩
            ext; dsimp; rw [← hm1, ← hm2]; exact Nat.div_add_mod' _ P.N_buf
        by_cases hwy : (w (coordEquiv (Sum.inl (u, v)))).1 % P.N_buf = y.1
        · have hwy_fin : (⟨(w (coordEquiv (Sum.inl (u, v)))).1 % P.N_buf,
              Nat.mod_lt _ hN_pos⟩ : Fin P.N_buf) = y := Fin.ext hwy
          simp only [hwy_fin, ↓reduceIte]
          let m0 : Fin P.M0 := ⟨(w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf,
            Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact (w _).2)⟩
          have hs' : (∑ m : Fin P.M0, if w (coordEquiv (Sum.inl (u, v))) =
              ⟨m.1 * P.N_buf + y.1, _⟩ then μ w else 0) =
              ∑ m : Fin P.M0, if m = m0 then μ w else 0 := by
            refine Finset.sum_congr rfl (fun m _ => ?_)
            rw [hm_eq m]
            by_cases hm : m = m0
            · subst hm; simp [m0, hwy]
            · have hne : (w (coordEquiv (Sum.inl (u, v)))).1 / P.N_buf ≠ m.1 := fun h =>
                hm (Fin.ext h.symm)
              simp [hm, hne]
          rw [hs']; simp
        · have hwy_fin : (⟨(w (coordEquiv (Sum.inl (u, v)))).1 % P.N_buf,
              Nat.mod_lt _ hN_pos⟩ : Fin P.N_buf) ≠ y := fun h => hwy (congrArg Fin.val h)
          simp only [hwy_fin, ↓reduceIte]
          refine Finset.sum_eq_zero (fun m _ => ?_)
          rw [hm_eq m]; simp [hwy]
      have hsup_le : Finset.univ.sup' (fin_univ_nonempty (by positivity :
          0 < P.M0 * P.M0 + P.M0 ^ P.q)) (fun qIdx => mainBayesLoss T P qIdx (margLeft ν)) ≤
          (P.B : ℝ) +
          ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
            (prUV u v ℓ + V_R hq_pos (pCUV u v ℓ) - V_R hq_pos (pRawUV u v (sigRawSlot P ℓ))) +
          (P.eps : ℝ) * psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept (jV v)
            (fun i => F_R (pRawUV u v ⟨i.1, by omega⟩))
            (fun ℓ => F_R (pCUV u v ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)) := by
        refine Finset.sup'_le _ _ (fun qIdx _ => ?_)
        have hdom := one_coord_domination_3_1 T P hm hn hr (jV v) 0 (hjV_spec v).1 ν hν
          hmarker qIdx
        dsimp at hdom
        simp_rw [hraw_eq, hC_eq, hpr_eq] at hdom
        exact hdom
      dsimp at hg_split
      rw [hpM_eq, hpB_eq] at hg_split
      refine le_trans hg_split (div_le_div_of_nonneg_right ?_ hden_pos.le)
      have hbuf_eq : ∑ y : Fin P.N_buf, pBufUV u v y * (bufCostQ P y b0 : ℝ) =
          ∑ y : Fin P.N_buf, pBufUV u v y * gibbsBufCost P y := rfl
      rw [hbuf_eq]
      linarith
    -- Sum `huv_bound` over `u` and `v`, using permutation invariance for `V_R` and `psiPolyR`:
    have hpC_shift : ∀ (u : Fin k.1) (v : Fin M.size) (ℓ : Fin P.lSig),
        ℓ.1 < P.lSig - 1 → pCUV u v ℓ = pRawUV u ((opPerm ℓ)⁻¹ v) (sigRawSlot P ℓ) := by
      intro u v ℓ hℓ
      ext x; dsimp [pCUV, pRawUV, centerOfRaw]
      simp [hℓ]
    have hVm_zero : ∀ (u : Fin k.1) (v : Fin M.size),
        V_R hq_pos (pCUV u v mIdx) = V_R hq_pos (pRawUV u v (sigRawSlot P mIdx)) := by
      intro u v
      let aff : Equiv.Perm (Fin P.q) :=
        have hk : P.q = 2 ^ P.kPow := rfl
        have hbij0 := affineMarker_bijective_pow2 P.kPow (jV v) 0
        Equiv.ofBijective (fun t : Fin P.q => ⟨affineMarker P.q (jV v) 0 t.1, Nat.mod_lt _ hq_pos⟩)
          (Finite.injective_iff_bijective.mp (fun t1 t2 heq => by
            have h1 : (⟨affineMarker (2 ^ P.kPow) (jV v) 0 t1.1,
                Nat.mod_lt _ (pow_pos (by norm_num) P.kPow)⟩ : Fin (2 ^ P.kPow)) =
                ⟨affineMarker (2 ^ P.kPow) (jV v) 0 t2.1,
                Nat.mod_lt _ (pow_pos (by norm_num) P.kPow)⟩ := by
              ext; exact_mod_cast congrArg Fin.val heq
            exact Fin.ext (congrArg Fin.val (hbij0.injective h1))))
      have hslot : sigRawSlot P mIdx = 3 := by
        unfold sigRawSlot; dsimp [mIdx]; simp [Nat.lt_irrefl]
      rw [hslot]
      have hpush : ∀ x : Fin P.q, pCUV u v mIdx (aff x) = pRawUV u v 3 x := by
        intro x; dsimp [pCUV, pRawUV, centerOfRaw, mIdx]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        have hnot : ¬ P.lSig - 1 < P.lSig - 1 := Nat.lt_irrefl _
        simp only [hnot, ↓reduceDIte]
        have heq_aff : (⟨affineMarker P.q (jV v) 0 (rawOf w (u, v) 3).1,
            Nat.mod_lt _ hq_pos⟩ : Fin P.q) = aff (rawOf w (u, v) 3) := rfl
        rw [heq_aff, aff.apply_eq_iff_eq]
      have hdU_eq : dU_R (pCUV u v mIdx) = dU_R (pRawUV u v 3) := by
        unfold dU_R; congr 1; rw [← Equiv.sum_comp aff]
        refine Finset.sum_congr rfl (fun x _ => by rw [hpush x])
      have hsup_eq : Finset.univ.sup' (fin_univ_nonempty hq_pos) (pCUV u v mIdx) =
          Finset.univ.sup' (fin_univ_nonempty hq_pos) (pRawUV u v 3) := by
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le _ _ (fun y _ => ?_)
          rw [← aff.apply_symm_apply y, hpush]
          exact Finset.le_sup' (pRawUV u v 3) (Finset.mem_univ (aff.symm y))
        · refine Finset.sup'_le _ _ (fun x _ => ?_)
          rw [← hpush x]
          exact Finset.le_sup' (pCUV u v mIdx) (Finset.mem_univ (aff x))
      unfold V_R; rw [hdU_eq, hsup_eq]
    have hV_sum_zero : ∀ u : Fin k.1,
        ∑ v : Fin M.size, ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
          (V_R hq_pos (pCUV u v ℓ) - V_R hq_pos (pRawUV u v (sigRawSlot P ℓ))) = 0 := by
      intro u
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun ℓ _ => ?_)
      rw [← Finset.mul_sum]
      by_cases hℓ : ℓ.1 < P.lSig - 1
      · have heq : (∑ v : Fin M.size, (V_R hq_pos (pCUV u v ℓ) -
            V_R hq_pos (pRawUV u v (sigRawSlot P ℓ)))) = 0 := by
          rw [Finset.sum_sub_distrib]
          have h1 : ∑ v : Fin M.size, V_R hq_pos (pCUV u v ℓ) =
              ∑ v : Fin M.size, V_R hq_pos (pRawUV u v (sigRawSlot P ℓ)) := by
            simp_rw [hpC_shift u _ ℓ hℓ]
            exact Equiv.sum_comp (opPerm ℓ)⁻¹ (fun v' => V_R hq_pos (pRawUV u v' (sigRawSlot P ℓ)))
          rw [h1, sub_self]
        rw [heq, mul_zero]
      · have hm_eq : ℓ = mIdx := Fin.ext (by
          have hlt := ℓ.2
          dsimp [mIdx]; omega)
        subst hm_eq
        have heq : (∑ v : Fin M.size, (V_R hq_pos (pCUV u v mIdx) -
            V_R hq_pos (pRawUV u v (sigRawSlot P mIdx)))) = 0 :=
          Finset.sum_eq_zero (fun v _ => by rw [hVm_zero u v, sub_self])
        rw [heq, mul_zero]
    have hpsi_sum : ∀ u : Fin k.1,
        ∑ v : Fin M.size, psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept (jV v)
          (fun i => F_R (pRawUV u v ⟨i.1, by omega⟩))
          (fun ℓ => F_R (pCUV u v ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)) =
        (M.size : ℝ) * (1 - (acceptanceFrac T M : ℝ)) := by
      intro u
      let fR (v : Fin M.size) (i : Fin 3) : ℝ := F_R (pRawUV u v ⟨i.1, by omega⟩)
      have hread_id : ∀ v : Fin M.size, ∀ opIdx : ℕ, opIdx < P.nOps → ∀ i : Fin 3,
          (if opIdx = 0 then fR v i
          else if h : 3 * (opIdx - 1) + i.1 < 3 * (P.nOps - 1) + 1 then
            F_R (pCUV u v ⟨3 * (opIdx - 1) + i.1, by unfold CompilerParams.lSig; exact h⟩)
          else 0) = fR ((evalOpName T M opIdx)⁻¹ v) i := by
        intro v opIdx hop i
        by_cases h0 : opIdx = 0
        · subst h0; simp [evalOpName_zero]
        · have hlt_sig : 3 * (opIdx - 1) + i.1 < 3 * (P.nOps - 1) + 1 := by omega
          have hlt_m : 3 * (opIdx - 1) + i.1 < P.lSig - 1 := by rw [hlSig_eq]; omega
          simp only [h0, ↓reduceIte, hlt_sig, ↓reduceDIte]
          let ℓ_op : Fin P.lSig := ⟨3 * (opIdx - 1) + i.1, by rw [hlSig_eq]; exact hlt_sig⟩
          rw [hpC_shift u v ℓ_op hlt_m]
          have hop_eq : opPerm ℓ_op = evalOpName T M opIdx := by
            dsimp [opPerm, ℓ_op]
            simp only [hlt_m, ↓reduceIte]
            congr 1; omega
          have hslot_eq : sigRawSlot P ℓ_op = ⟨i.1, by omega⟩ := by
            unfold sigRawSlot; simp only [hlt_m, ↓reduceDIte]
            ext; dsimp [ℓ_op]; omega
          rw [hop_eq, hslot_eq]
      have hterm_v : ∀ v : Fin M.size,
          psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept (jV v)
            (fun i => F_R (pRawUV u v ⟨i.1, by omega⟩))
            (fun ℓ => F_R (pCUV u v ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)) =
          (1 - (if vertexPasses T M v then (1 : ℝ) else 0)) +
          (∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) *
            (fR ((evalOpName T M (opRelList T)[idx].1)⁻¹ v) 0 *
              fR ((evalOpName T M (opRelList T)[idx].2.1)⁻¹ v) 1 -
              fR ((evalOpName T M (opRelList T)[idx].2.2)⁻¹ v) 0 * fR v 1)) +
          (∑ op : Fin P.nOps, ((2 ^ ((opRelList T).length + op.1) : ℕ) : ℝ) *
            (fR ((evalOpName T M op.1)⁻¹ v) 0 * fR ((evalOpName T M op.1)⁻¹ v) 2 -
              fR v 0 * fR v 2)) +
          (∑ rd : Fin P.mWords × Fin 3,
            let r := rd.1.1; let d := rd.2
            let bEq : ℝ := if bCol ⟨r, hm ▸ rd.1.2⟩ v = d then 1 else 0
            let cEq : ℝ := if col ⟨r, hm ▸ rd.1.2⟩ v = d then 1 else 0
            ((2 ^ ((opRelList T).length + P.nOps + 3 * r + d.1) : ℕ) : ℝ) *
              (bEq * fR ((evalOpName T M (wordNameIdx T r))⁻¹ v) 0 *
                (fR ((evalOpName T M (wordNameIdx T r))⁻¹ v) 1 -
                 fR ((evalOpName T M (wordNameIdx T r))⁻¹ v) 2) -
                cEq * fR v 0 * (fR v 1 - fR v 2))) := by
        intro v
        unfold psiPolyR
        have hn_pos : 0 < P.nOps := by rw [hn]; exact totalOps_pos T
        have hacc : T.accept (colorMatchVec P.mWords (jV v)) = vertexPasses T M v := by
          rw [colorMatchVec_of_pairs P.mWords _ (jV v) (hjV_spec v).2]
          unfold vertexPasses
          congr 1
          have hr_eq : T.words = (List.finRange T.words.length).map (fun r => T.words[r]) := by
            simpa using (List.map_getElem_finRange T.words).symm
          conv_rhs => rw [hr_eq, List.map_map]
          have hm_fin : (List.finRange P.mWords).map (fun r =>
              decide ((col ⟨r.1, hm ▸ r.2⟩ v, bCol ⟨r.1, hm ▸ r.2⟩ v).1 =
                (col ⟨r.1, hm ▸ r.2⟩ v, bCol ⟨r.1, hm ▸ r.2⟩ v).2)) =
              (List.finRange T.words.length).map (fun r =>
                decide (evalWord M.gens T.words[r] v = v)) := by
            have heq_m : P.mWords = T.words.length := hm
            subst heq_m
            refine List.map_congr_left (fun r _ => ?_)
            dsimp
            exact decide_eq_decide.mpr (hcol r v)
          exact hm_fin
        have hwordSq0 : (∑ r : Fin P.mWords,
            if colorMatchBit (jV v) r.1 then
              ((if wordNameIdx T r.1 = 0 then fR v 0
                else if h : 3 * (wordNameIdx T r.1 - 1) + 0 < 3 * (P.nOps - 1) + 1 then
                  F_R (pCUV u v ⟨3 * (wordNameIdx T r.1 - 1) + 0,
                    by unfold CompilerParams.lSig; exact h⟩)
                else 0) - fR v 0) ^ 2 else 0) = 0 := by
          refine Finset.sum_eq_zero (fun r _ => ?_)
          by_cases hbit : colorMatchBit (jV v) r.1 = true
          · simp only [hbit, ↓reduceIte]
            have hlt_w : wordNameIdx T r.1 < P.nOps := by rw [hn]; exact wordNameIdx_lt T r.1
            rw [hread_id v (wordNameIdx T r.1) hlt_w 0]
            have hp_eq := (hjV_spec v).2 r
            have hmatch : col ⟨r.1, hm ▸ r.2⟩ v = bCol ⟨r.1, hm ▸ r.2⟩ v := by
              unfold colorMatchBit at hbit
              rw [hp_eq] at hbit
              exact of_decide_eq_true hbit
            have hfix : evalWord M.gens T.words[⟨r.1, hm ▸ r.2⟩] v = v := (hcol _ v).mp hmatch
            have hw_eq : evalOpName T M (wordNameIdx T r.1) =
                evalWord M.gens T.words[⟨r.1, hm ▸ r.2⟩] := by
              rw [evalOpName_wordNameIdx, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (hm ▸ r.2)]
              rfl
            rw [hw_eq, Equiv.Perm.inv_eq_iff_eq.mpr hfix.symm, sub_self, sq, zero_mul]
          · simp [hbit]
        have hrel_rw : ∀ idx : Fin (opRelList T).length,
            (let rel := (opRelList T)[idx];
            (if rel.1 = 0 then fR v 0 else if h : 3 * (rel.1 - 1) + 0 < 3 * (P.nOps - 1) + 1 then
              F_R (pCUV u v ⟨3 * (rel.1 - 1) + 0, by unfold CompilerParams.lSig; exact h⟩)
              else 0) *
            (if rel.2.1 = 0 then fR v 1
              else if h : 3 * (rel.2.1 - 1) + 1 < 3 * (P.nOps - 1) + 1 then
                F_R (pCUV u v ⟨3 * (rel.2.1 - 1) + 1, by unfold CompilerParams.lSig; exact h⟩)
              else 0) -
            (if rel.2.2 = 0 then fR v 0
              else if h : 3 * (rel.2.2 - 1) + 0 < 3 * (P.nOps - 1) + 1 then
                F_R (pCUV u v ⟨3 * (rel.2.2 - 1) + 0, by unfold CompilerParams.lSig; exact h⟩)
              else 0) * fR v 1) =
            (fR ((evalOpName T M (opRelList T)[idx].1)⁻¹ v) 0 *
              fR ((evalOpName T M (opRelList T)[idx].2.1)⁻¹ v) 1 -
              fR ((evalOpName T M (opRelList T)[idx].2.2)⁻¹ v) 0 * fR v 1) := by
          intro idx
          have hlt := opRelList_lt T (opRelList T)[idx] (List.getElem_mem idx.2)
          rw [← hn] at hlt
          rw [hread_id v _ hlt.1 0, hread_id v _ hlt.2.1 1, hread_id v _ hlt.2.2 0]
        have hdiag_rw : ∀ op : Fin P.nOps,
            ((if op.1 = 0 then fR v 0 else if h : 3 * (op.1 - 1) + 0 < 3 * (P.nOps - 1) + 1 then
              F_R (pCUV u v ⟨3 * (op.1 - 1) + 0, by unfold CompilerParams.lSig; exact h⟩)
              else 0) *
            (if op.1 = 0 then fR v 2 else if h : 3 * (op.1 - 1) + 2 < 3 * (P.nOps - 1) + 1 then
              F_R (pCUV u v ⟨3 * (op.1 - 1) + 2, by unfold CompilerParams.lSig; exact h⟩)
              else 0) - fR v 0 * fR v 2) =
            (fR ((evalOpName T M op.1)⁻¹ v) 0 * fR ((evalOpName T M op.1)⁻¹ v) 2 -
              fR v 0 * fR v 2) := fun op => by
          rw [hread_id v op.1 op.2 0, hread_id v op.1 op.2 2]
        have hcol_rw : ∀ rd : Fin P.mWords × Fin 3,
            (let r := rd.1.1; let d := rd.2; let p := colorPairAt (jV v) r;
            let bEq : ℝ := if p.2 = d then 1 else 0;
            let cEq : ℝ := if p.1 = d then 1 else 0;
            let idx := (opRelList T).length + P.nOps + 3 * r + d.1;
            ((2 ^ idx : ℕ) : ℝ) *
              (bEq * (if wordNameIdx T r = 0 then fR v 0
                else if h : 3 * (wordNameIdx T r - 1) + 0 < 3 * (P.nOps - 1) + 1 then
                  F_R (pCUV u v ⟨3 * (wordNameIdx T r - 1) + 0,
                    by unfold CompilerParams.lSig; exact h⟩) else 0) *
                ((if wordNameIdx T r = 0 then fR v 1
                  else if h : 3 * (wordNameIdx T r - 1) + 1 < 3 * (P.nOps - 1) + 1 then
                    F_R (pCUV u v ⟨3 * (wordNameIdx T r - 1) + 1,
                      by unfold CompilerParams.lSig; exact h⟩) else 0) -
                 (if wordNameIdx T r = 0 then fR v 2
                  else if h : 3 * (wordNameIdx T r - 1) + 2 < 3 * (P.nOps - 1) + 1 then
                    F_R (pCUV u v ⟨3 * (wordNameIdx T r - 1) + 2,
                      by unfold CompilerParams.lSig; exact h⟩) else 0)) -
                cEq * fR v 0 * (fR v 1 - fR v 2))) =
            ((2 ^ ((opRelList T).length + P.nOps + 3 * rd.1.1 + rd.2.1) : ℕ) : ℝ) *
              ((if bCol ⟨rd.1.1, hm ▸ rd.1.2⟩ v = rd.2 then (1 : ℝ) else 0) *
                fR ((evalOpName T M (wordNameIdx T rd.1.1))⁻¹ v) 0 *
                (fR ((evalOpName T M (wordNameIdx T rd.1.1))⁻¹ v) 1 -
                 fR ((evalOpName T M (wordNameIdx T rd.1.1))⁻¹ v) 2) -
                (if col ⟨rd.1.1, hm ▸ rd.1.2⟩ v = rd.2 then (1 : ℝ) else 0) *
                  fR v 0 * (fR v 1 - fR v 2)) := by
          intro rd
          have hlt_w : wordNameIdx T rd.1.1 < P.nOps := by rw [hn]; exact wordNameIdx_lt T rd.1.1
          have hp_eq := (hjV_spec v).2 rd.1
          dsimp
          rw [hp_eq, hread_id v _ hlt_w 0, hread_id v _ hlt_w 1, hread_id v _ hlt_w 2]
        rw [hacc]
        have hread0 : (if (0 : ℕ) = 0 then fR v 0 else 0) = fR v 0 := rfl
        have hwsq_eq : (∑ r : Fin P.mWords,
            if colorMatchBit (jV v) r.1 then
              ((if wordNameIdx T r.1 = 0 then fR v 0
                else if h : 3 * (wordNameIdx T r.1 - 1) + 0 < 3 * (P.nOps - 1) + 1 then
                  F_R (pCUV u v ⟨3 * (wordNameIdx T r.1 - 1) + 0,
                    by unfold CompilerParams.lSig; exact h⟩)
                else 0) - fR v 0) ^ 2 else 0) = 0 := hwordSq0
        simp only [↓reduceIte] at *
        have h1_w : (∑ r : Fin P.mWords,
            if colorMatchBit (jV v) r.1 then
              ((if wordNameIdx T r.1 = 0 then fR v 0
                else if h : 3 * (wordNameIdx T r.1 - 1) + 0 < 3 * (P.nOps - 1) + 1 then
                  F_R (pCUV u v ⟨3 * (wordNameIdx T r.1 - 1) + 0,
                    by unfold CompilerParams.lSig; exact h⟩)
                else 0) - fR v 0) ^ 2 else 0) = 0 := hwordSq0
        change (1 - (if vertexPasses T M v then (1 : ℝ) else 0)) + _ + _ + _ + _ = _
        have hrel_s : (∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) * _) =
            ∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) *
              (fR ((evalOpName T M (opRelList T)[idx].1)⁻¹ v) 0 *
                fR ((evalOpName T M (opRelList T)[idx].2.1)⁻¹ v) 1 -
                fR ((evalOpName T M (opRelList T)[idx].2.2)⁻¹ v) 0 * fR v 1) := by
          refine Finset.sum_congr rfl (fun idx _ => by rw [hrel_rw idx])
        have hdiag_s : (∑ op : Fin P.nOps, ((2 ^ ((opRelList T).length + op.1) : ℕ) : ℝ) * _) =
            ∑ op : Fin P.nOps, ((2 ^ ((opRelList T).length + op.1) : ℕ) : ℝ) *
              (fR ((evalOpName T M op.1)⁻¹ v) 0 * fR ((evalOpName T M op.1)⁻¹ v) 2 -
                fR v 0 * fR v 2) := by
          refine Finset.sum_congr rfl (fun op _ => by rw [hdiag_rw op])
        have hcol_s : (∑ rd : Fin P.mWords × Fin 3, _) =
            ∑ rd : Fin P.mWords × Fin 3,
              ((2 ^ ((opRelList T).length + P.nOps + 3 * rd.1.1 + rd.2.1) : ℕ) : ℝ) *
                ((if bCol ⟨rd.1.1, hm ▸ rd.1.2⟩ v = rd.2 then (1 : ℝ) else 0) *
                  fR ((evalOpName T M (wordNameIdx T rd.1.1))⁻¹ v) 0 *
                  (fR ((evalOpName T M (wordNameIdx T rd.1.1))⁻¹ v) 1 -
                   fR ((evalOpName T M (wordNameIdx T rd.1.1))⁻¹ v) 2) -
                  (if col ⟨rd.1.1, hm ▸ rd.1.2⟩ v = rd.2 then (1 : ℝ) else 0) *
                    fR v 0 * (fR v 1 - fR v 2)) :=
          Finset.sum_congr rfl (fun rd _ => hcol_rw rd)
        rw [h1_w, hrel_s, hdiag_s, hcol_s, add_zero]
      simp_rw [hterm_v, Finset.sum_add_distrib]
      have hs1 : ∑ v : Fin M.size, (1 - (if vertexPasses T M v then (1 : ℝ) else 0)) =
          (M.size : ℝ) * (1 - (acceptanceFrac T M : ℝ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
        unfold acceptanceFrac
        have hM_posR : (0 : ℝ) < (M.size : ℝ) := Nat.cast_pos.mpr M.hSize
        have hc_eq : (∑ v : Fin M.size, if vertexPasses T M v then (1 : ℝ) else 0) =
            ((Finset.univ.filter (fun v : Fin M.size => vertexPasses T M v = true)).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl (fun v _ => by split_ifs <;> simp)
        rw [hc_eq]
        push_cast
        field_simp [hM_posR.ne']
      have hs2 : ∑ v : Fin M.size, ∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) *
          (fR ((evalOpName T M (opRelList T)[idx].1)⁻¹ v) 0 *
            fR ((evalOpName T M (opRelList T)[idx].2.1)⁻¹ v) 1 -
            fR ((evalOpName T M (opRelList T)[idx].2.2)⁻¹ v) 0 * fR v 1) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero (fun idx _ => ?_)
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        have hrel_eq := evalOpName_rel_eq T M (opRelList T)[idx] (List.getElem_mem idx.2)
        have hcomp : ∑ v : Fin M.size,
            fR ((evalOpName T M (opRelList T)[idx].1)⁻¹ v) 0 *
              fR ((evalOpName T M (opRelList T)[idx].2.1)⁻¹ v) 1 =
            ∑ v' : Fin M.size,
              fR ((evalOpName T M (opRelList T)[idx].2.2)⁻¹ v') 0 * fR v' 1 := by
          rw [hrel_eq, mul_inv_rev]
          exact Equiv.sum_comp (evalOpName T M (opRelList T)[idx].2.1)⁻¹
            (fun v' => fR ((evalOpName T M (opRelList T)[idx].2.2)⁻¹ v') 0 * fR v' 1)
        rw [hcomp, sub_self, mul_zero]
      have hs3 : ∑ v : Fin M.size, ∑ op : Fin P.nOps,
          ((2 ^ ((opRelList T).length + op.1) : ℕ) : ℝ) *
            (fR ((evalOpName T M op.1)⁻¹ v) 0 * fR ((evalOpName T M op.1)⁻¹ v) 2 -
              fR v 0 * fR v 2) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero (fun op _ => ?_)
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        have hcomp := Equiv.sum_comp (evalOpName T M op.1)⁻¹ (fun v' => fR v' 0 * fR v' 2)
        rw [hcomp, sub_self, mul_zero]
      have hs4 : ∑ v : Fin M.size, ∑ rd : Fin P.mWords × Fin 3,
          ((2 ^ ((opRelList T).length + P.nOps + 3 * rd.1.1 + rd.2.1) : ℕ) : ℝ) *
            ((if bCol ⟨rd.1.1, hm ▸ rd.1.2⟩ v = rd.2 then (1 : ℝ) else 0) *
              fR ((evalOpName T M (wordNameIdx T rd.1.1))⁻¹ v) 0 *
              (fR ((evalOpName T M (wordNameIdx T rd.1.1))⁻¹ v) 1 -
               fR ((evalOpName T M (wordNameIdx T rd.1.1))⁻¹ v) 2) -
              (if col ⟨rd.1.1, hm ▸ rd.1.2⟩ v = rd.2 then (1 : ℝ) else 0) *
                fR v 0 * (fR v 1 - fR v 2)) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero (fun rd _ => ?_)
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        have hw_eq : evalOpName T M (wordNameIdx T rd.1.1) =
            evalWord M.gens T.words[⟨rd.1.1, hm ▸ rd.1.2⟩] := by
          rw [evalOpName_wordNameIdx, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (hm ▸ rd.1.2)]
          rfl
        have hcomp := Equiv.sum_comp (evalWord M.gens T.words[⟨rd.1.1, hm ▸ rd.1.2⟩])⁻¹
          (fun v' => (if col ⟨rd.1.1, hm ▸ rd.1.2⟩ v' = rd.2 then (1 : ℝ) else 0) *
            fR v' 0 * (fR v' 1 - fR v' 2))
        have hb_eq : ∀ v : Fin M.size,
            bCol ⟨rd.1.1, hm ▸ rd.1.2⟩ v =
              col ⟨rd.1.1, hm ▸ rd.1.2⟩ ((evalWord M.gens T.words[⟨rd.1.1, hm ▸ rd.1.2⟩])⁻¹ v) :=
          fun _ => rfl
        simp_rw [hw_eq, hb_eq]
        rw [hcomp, sub_self, mul_zero]
      rw [hs1, hs2, hs3, hs4, add_zero, add_zero, add_zero]
    have hpr_sum : ∑ u : Fin k.1, ∑ v : Fin M.size, ∑ ℓ : Fin P.lSig,
        (P.aSig ℓ.1 : ℝ) * prUV u v ℓ =
        ((k.1 * M.size : ℕ) : ℝ) * ∑ ℓ : Fin P.lSig, ∑ e : Fin P.q,
          ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e := by
      have hswap : (∑ u : Fin k.1, ∑ v : Fin M.size, ∑ ℓ : Fin P.lSig,
          (P.aSig ℓ.1 : ℝ) * prUV u v ℓ) =
          ∑ v : Fin M.size, ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ u : Fin k.1, prUV u v ℓ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun v _ => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun ℓ _ => by rw [Finset.mul_sum]))
      rw [hswap]
      have hpr_vℓ : ∀ v : Fin M.size, ∀ ℓ : Fin P.lSig,
          (P.aSig ℓ.1 : ℝ) * (∑ u : Fin k.1, prUV u v ℓ) =
            (k.1 : ℝ) * ∑ e : Fin P.q, ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e := by
        intro v ℓ
        have hk_posR : (0 : ℝ) < k.1 := Nat.cast_pos.mpr k.2
        have hcost_eq : (k.1 : ℝ) * ∑ e : Fin P.q,
            ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e =
            ∑ e : Fin P.q, (cSig ℓ e : ℝ) * gibbsSigCost P ℓ e := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun e _ => by field_simp [hk_posR.ne'])
        rw [hcost_eq]
        dsimp [prUV]
        rw [Finset.sum_comm]
        have hsum_w : (∑ w : Word L.X b.1, ∑ u : Fin k.1,
            if sigOf w (u, v) ℓ ≠ centerOfRaw (rawOf w) u v ℓ then μ w else 0) =
            ∑ w ∈ B₀, μ w * ∑ u : Fin k.1,
              if sigOf w (u, v) ℓ ≠ centerOfRaw (rawOf w) u v ℓ then (1 : ℝ) else 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ B₀) (fun w _ hw => by
            simp [hsupp w hw])]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun u _ => by split_ifs <;> ring)
        rw [hsum_w, Finset.mul_sum]
        have hw_const : ∀ w ∈ B₀, (P.aSig ℓ.1 : ℝ) * (μ w * ∑ u : Fin k.1,
            if sigOf w (u, v) ℓ ≠ centerOfRaw (rawOf w) u v ℓ then (1 : ℝ) else 0) =
            μ w * ∑ e : Fin P.q, (cSig ℓ e : ℝ) * gibbsSigCost P ℓ e := by
          intro w hw
          have hw_cnt := (Finset.mem_filter.mp hw).2.1 v ℓ
          have hsum_e : ∑ u : Fin k.1,
              (if errOf w v ℓ u ≠ 0 then (P.aSig ℓ.1 : ℝ) else 0) =
              ∑ e : Fin P.q, (cSig ℓ e : ℝ) * gibbsSigCost P ℓ e := by
            have hpart := Finset.sum_fiberwise (Finset.univ : Finset (Fin k.1)) (errOf w v ℓ)
              (fun u => if errOf w v ℓ u ≠ 0 then (P.aSig ℓ.1 : ℝ) else 0)
            rw [← hpart]
            refine Finset.sum_congr rfl (fun e _ => ?_)
            have hc_e : (Finset.univ.filter (fun u : Fin k.1 => errOf w v ℓ u = e)).card =
                cSig ℓ e := hw_cnt e
            by_cases he0 : e.1 = 0
            · have he_eq0 : e = e0 := Fin.ext he0
              subst he_eq0
              have h0 : ∑ u ∈ Finset.univ.filter (fun u : Fin k.1 => errOf w v ℓ u = e0),
                  (if errOf w v ℓ u ≠ 0 then (P.aSig ℓ.1 : ℝ) else 0) = 0 :=
                Finset.sum_eq_zero (fun u hu => by
                  have := (Finset.mem_filter.mp hu).2
                  simp [this, e0])
              rw [h0]; simp [gibbsSigCost, he0]
            · have he_ne0 : e ≠ 0 := fun h => he0 (congrArg Fin.val h)
              have h1 : ∑ u ∈ Finset.univ.filter (fun u : Fin k.1 => errOf w v ℓ u = e),
                  (if errOf w v ℓ u ≠ 0 then (P.aSig ℓ.1 : ℝ) else 0) =
                  (cSig ℓ e : ℝ) * (P.aSig ℓ.1 : ℝ) := by
                have hconst : ∀ u ∈ Finset.univ.filter (fun u : Fin k.1 => errOf w v ℓ u = e),
                    (if errOf w v ℓ u ≠ 0 then (P.aSig ℓ.1 : ℝ) else 0) = (P.aSig ℓ.1 : ℝ) := by
                  intro u hu; simp [(Finset.mem_filter.mp hu).2, he_ne0]
                rw [Finset.sum_congr rfl hconst, Finset.sum_const, hc_e, nsmul_eq_mul]
              rw [h1]; simp [gibbsSigCost, he0]
          have herr_ne : ∀ u : Fin k.1,
              (sigOf w (u, v) ℓ ≠ centerOfRaw (rawOf w) u v ℓ) ↔ (errOf w v ℓ u ≠ 0) :=
            fun u => sub_ne_zero
          simp_rw [herr_ne]
          calc
            (P.aSig ℓ.1 : ℝ) * (μ w * ∑ u : Fin k.1, if errOf w v ℓ u ≠ 0 then (1 : ℝ) else 0)
                = μ w * ∑ u : Fin k.1, if errOf w v ℓ u ≠ 0 then (P.aSig ℓ.1 : ℝ) else 0 := by
                  rw [mul_left_comm, Finset.mul_sum]
                  congr 1; refine Finset.sum_congr rfl (fun u _ => by split_ifs <;> ring)
            _ = μ w * ∑ e : Fin P.q, (cSig ℓ e : ℝ) * gibbsSigCost P ℓ e := by rw [hsum_e]
        rw [Finset.sum_congr rfl hw_const, ← Finset.sum_mul, hμ_sumB, one_mul]
      simp_rw [hpr_vℓ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hbuf_sum : ∑ u : Fin k.1, ∑ v : Fin M.size, ∑ y : Fin P.N_buf,
        pBufUV u v y * gibbsBufCost P y =
        ((k.1 * M.size : ℕ) : ℝ) * ∑ y : Fin P.N_buf,
          ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y := by
      have hswap : (∑ u : Fin k.1, ∑ v : Fin M.size, ∑ y : Fin P.N_buf,
          pBufUV u v y * gibbsBufCost P y) =
          ∑ v : Fin M.size, ∑ u : Fin k.1, ∑ y : Fin P.N_buf, pBufUV u v y * gibbsBufCost P y :=
        Finset.sum_comm
      rw [hswap]
      have hbuf_v : ∀ v : Fin M.size,
          (∑ u : Fin k.1, ∑ y : Fin P.N_buf, pBufUV u v y * gibbsBufCost P y) =
            (k.1 : ℝ) * ∑ y : Fin P.N_buf, ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y := by
        intro v
        have hk_posR : (0 : ℝ) < k.1 := Nat.cast_pos.mpr k.2
        have hcost_eq : (k.1 : ℝ) * ∑ y : Fin P.N_buf,
            ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y =
            ∑ y : Fin P.N_buf, (cBuf y : ℝ) * gibbsBufCost P y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => by field_simp [hk_posR.ne'])
        rw [hcost_eq]
        dsimp [pBufUV]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        have hswap2 : (∑ y : Fin P.N_buf, ∑ u : Fin k.1, ∑ w : Word L.X b.1,
            (if bufOf w (u, v) = y then μ w else 0) * gibbsBufCost P y) =
            ∑ w ∈ B₀, μ w * ∑ u : Fin k.1, ∑ y : Fin P.N_buf,
              if bufOf w (u, v) = y then gibbsBufCost P y else 0 := by
          rw [Finset.sum_comm]
          have h1 : (∑ u : Fin k.1, ∑ y : Fin P.N_buf, ∑ w : Word L.X b.1,
              (if bufOf w (u, v) = y then μ w else 0) * gibbsBufCost P y) =
              ∑ w : Word L.X b.1, μ w * ∑ u : Fin k.1, ∑ y : Fin P.N_buf,
                if bufOf w (u, v) = y then gibbsBufCost P y else 0 := by
            rw [Finset.sum_comm]
            have h2 : ∀ u : Fin k.1, (∑ y : Fin P.N_buf, ∑ w : Word L.X b.1,
                (if bufOf w (u, v) = y then μ w else 0) * gibbsBufCost P y) =
                ∑ w : Word L.X b.1, ∑ y : Fin P.N_buf,
                  (if bufOf w (u, v) = y then μ w else 0) * gibbsBufCost P y :=
              fun u => Finset.sum_comm
            simp_rw [h2]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun w _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> ring)
          rw [h1, ← Finset.sum_subset (Finset.subset_univ B₀) (fun w _ hw => by simp [hsupp w hw])]
        rw [hswap2]
        have hw_const : ∀ w ∈ B₀, μ w * (∑ u : Fin k.1, ∑ y : Fin P.N_buf,
            if bufOf w (u, v) = y then gibbsBufCost P y else 0) =
            μ w * ∑ y : Fin P.N_buf, (cBuf y : ℝ) * gibbsBufCost P y := by
          intro w hw
          have hw_cnt := (Finset.mem_filter.mp hw).2.2 v
          have hsum_u : ∑ u : Fin k.1, ∑ y : Fin P.N_buf,
              (if bufOf w (u, v) = y then gibbsBufCost P y else 0) =
              ∑ y : Fin P.N_buf, (cBuf y : ℝ) * gibbsBufCost P y := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            have hconst : ∑ u : Fin k.1, (if bufOf w (u, v) = y then gibbsBufCost P y else 0) =
                ((Finset.univ.filter (fun u : Fin k.1 => bufOf w (u, v) = y)).card : ℝ) *
                  gibbsBufCost P y := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            rw [hconst, show (Finset.univ.filter (fun u : Fin k.1 => bufOf w (u, v) = y)).card =
              cBuf y from hw_cnt y]
          rw [hsum_u]
        rw [Finset.sum_congr rfl hw_const, ← Finset.sum_mul, hμ_sumB, one_mul]
      simp_rw [hbuf_v, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hact_sum_le : ∑ u : Fin k.1, ∑ v : Fin M.size, g L (fun x => ∑ w : Word L.X b.1,
        if w (coordEquiv (Sum.inl (u, v))) = x then μ w else 0) ≤
        ((k.1 * M.size : ℕ) : ℝ) * ((P.B : ℝ) +
          (∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e) +
          (∑ y : Fin P.N_buf, ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y) +
          (P.eps : ℝ) * (1 - (acceptanceFrac T M : ℝ))) / (P.denom : ℝ) := by
      calc
        _ ≤ ∑ u : Fin k.1, ∑ v : Fin M.size,
            (((P.B : ℝ) +
              ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
                (prUV u v ℓ + V_R hq_pos (pCUV u v ℓ) - V_R hq_pos (pRawUV u v (sigRawSlot P ℓ))) +
              (P.eps : ℝ) * psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept (jV v)
                (fun i => F_R (pRawUV u v ⟨i.1, by omega⟩))
                (fun ℓ => F_R (pCUV u v ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)) +
              ∑ y : Fin P.N_buf, pBufUV u v y * gibbsBufCost P y) / (P.denom : ℝ)) :=
          Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => huv_bound u v))
        _ = (∑ u : Fin k.1, ∑ v : Fin M.size,
            ((P.B : ℝ) +
              ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
                (prUV u v ℓ + V_R hq_pos (pCUV u v ℓ) - V_R hq_pos (pRawUV u v (sigRawSlot P ℓ))) +
              (P.eps : ℝ) * psiPolyR P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept (jV v)
                (fun i => F_R (pRawUV u v ⟨i.1, by omega⟩))
                (fun ℓ => F_R (pCUV u v ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)) +
              ∑ y : Fin P.N_buf, pBufUV u v y * gibbsBufCost P y)) / (P.denom : ℝ) := by
          simp_rw [← finset_sum_div]
        _ = _ := by
          congr 1
          have hsplit_sig : ∀ u v, (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
              (prUV u v ℓ + V_R hq_pos (pCUV u v ℓ) - V_R hq_pos (pRawUV u v (sigRawSlot P ℓ)))) =
              (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * prUV u v ℓ) +
              ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
                (V_R hq_pos (pCUV u v ℓ) - V_R hq_pos (pRawUV u v (sigRawSlot P ℓ))) := by
            intro u v; rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun ℓ _ => by ring)
          simp_rw [hsplit_sig, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hV_sum_zero, mul_zero, add_zero,
            hpsi_sum, hpr_sum, hbuf_sum]
          push_cast; ring
    have hD_eq : (P.denom : ℝ) * (D : ℝ) = (P.P0 : ℝ) - (rt : ℝ) := by
      have hden_def : P.denom = (P.P0 - P.rt) / P.D := rfl
      have hdenR : (P.denom : ℝ) = ((P.P0 : ℝ) - (rt : ℝ)) / (D : ℝ) := by
        rw [hden_def, hP_exact.2.2, hP_exact.1]
        push_cast; rfl
      have hD_ne : (D : ℝ) ≠ 0 := (by exact_mod_cast hD0.ne')
      rw [hdenR, div_mul_cancel₀ _ hD_ne]
    have hP0_eq : (P.P0 : ℝ) = (P.B : ℝ) + ((P.lSig : ℝ) * (P.kPow : ℝ) + (P.h : ℝ) - 1) := by
      unfold CompilerParams.P0 CompilerParams.P0_nat
      have hle : 1 ≤ P.B + P.lSig * P.kPow + P.h := by have := P.B_pos; omega
      rw [Nat.cast_sub hle]; push_cast; ring
    have htot_mul : ((k.1 * M.size : ℕ) : ℝ) * ((P.B : ℝ) +
          (∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e) +
          (∑ y : Fin P.N_buf, ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y) +
          (P.eps : ℝ) * (1 - (acceptanceFrac T M : ℝ))) + (k₂ : ℝ) * (P.P0 : ℝ) ≤
        (b.1 : ℝ) * ((P.denom : ℝ) * (D : ℝ)) := by
      have hb_cast : (b.1 : ℝ) = ((k.1 * M.size : ℕ) : ℝ) + (k₂ : ℝ) := by
        dsimp [b]; push_cast; rfl
      rw [hD_eq, hb_cast]
      have hbd := hbudget
      dsimp at hbd
      have hb_cast' : ((k.1 * M.size + k₂ : ℕ) : ℝ) = ((k.1 * M.size : ℕ) : ℝ) + (k₂ : ℝ) := by
        push_cast; rfl
      rw [hb_cast'] at hbd
      rw [hP0_eq]
      linarith
    calc
      _ ≤ ((k.1 * M.size : ℕ) : ℝ) * ((P.B : ℝ) +
            (∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e) +
            (∑ y : Fin P.N_buf, ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y) +
            (P.eps : ℝ) * (1 - (acceptanceFrac T M : ℝ))) / (P.denom : ℝ) +
          (k₂ : ℝ) * ((P.P0 : ℝ) / (P.denom : ℝ)) := add_le_add hact_sum_le htail_le
      _ = (((k.1 * M.size : ℕ) : ℝ) * ((P.B : ℝ) +
            (∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e) +
            (∑ y : Fin P.N_buf, ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y) +
            (P.eps : ℝ) * (1 - (acceptanceFrac T M : ℝ))) + (k₂ : ℝ) * (P.P0 : ℝ)) /
            (P.denom : ℝ) := by ring
      _ ≤ ((b.1 : ℝ) * ((P.denom : ℝ) * (D : ℝ))) / (P.denom : ℝ) :=
          div_le_div_of_nonneg_right htot_mul hden_pos.le
      _ = (b.1 : ℝ) * (D : ℝ) := by field_simp [hden_pos.ne']
  -- Finally compute the exact card ratio `B₀.card / L.X ^ b.1`:
  refine ⟨B₀, hB₀_ne, hfeas, ?_⟩
  have hX_split : ((L.X ^ b.1 : ℕ) : ℝ) =
      ((P.q ^ 4 * P.T_tag : ℕ) : ℝ) ^ (k.1 * M.size) *
      (((P.q ^ k.1 : ℕ) : ℝ) ^ M.size) ^ P.lSig *
      ((P.N_buf ^ k.1 : ℕ) : ℝ) ^ M.size *
      ((L.X ^ k₂ : ℕ) : ℝ) := by
    have hLX : L.X = P.q ^ (4 + P.lSig) * P.T_tag * P.N_buf := rfl
    have hb1 : b.1 = k.1 * M.size + k₂ := rfl
    rw [hb1, pow_add]
    conv_lhs => rw [hLX]
    have hnat : (P.q ^ (4 + P.lSig) * P.T_tag * P.N_buf) ^ (k.1 * M.size) =
        (P.q ^ 4 * P.T_tag) ^ (k.1 * M.size) * ((P.q ^ k.1) ^ M.size) ^ P.lSig *
          (P.N_buf ^ k.1) ^ M.size := by
      rw [mul_pow, mul_pow, pow_add, mul_pow]
      have h1 : (P.q ^ P.lSig) ^ (k.1 * M.size) = ((P.q ^ k.1) ^ M.size) ^ P.lSig := by
        rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
      rw [h1]; ring
    push_cast
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul,
      ← Nat.cast_mul, ← Nat.cast_mul, ← hnat]
    push_cast; rfl
  have hprod_sig : ∏ ℓ : Fin P.lSig,
      (((Finset.univ.filter (fun u : Fin k.1 → Fin P.q =>
        ∀ e, wordCount u e = cSig ℓ e)).card : ℝ) / ((P.q ^ k.1 : ℕ) : ℝ)) ^ M.size =
      (∏ ℓ : Fin P.lSig, ((Finset.univ.filter (fun u : Fin k.1 → Fin P.q =>
        ∀ e, wordCount u e = cSig ℓ e)).card : ℝ) ^ M.size) /
        (((P.q ^ k.1 : ℕ) : ℝ) ^ M.size) ^ P.lSig := by
    simp_rw [div_pow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
  rw [hB₀_card, hX_split, hprod_sig]
  have h1_pos : (0 : ℝ) < ((P.q ^ 4 * P.T_tag : ℕ) : ℝ) ^ (k.1 * M.size) := by
    have := P.T_tag_pos; positivity
  have h2_pos : (0 : ℝ) < (((P.q ^ k.1 : ℕ) : ℝ) ^ M.size) ^ P.lSig := by positivity
  have h3_pos : (0 : ℝ) < ((P.N_buf ^ k.1 : ℕ) : ℝ) ^ M.size := by positivity
  have h4_pos : (0 : ℝ) < ((L.X ^ k₂ : ℕ) : ℝ) := by have := L.hX; positivity
  push_cast
  rw [div_pow]
  field_simp [h1_pos.ne', h2_pos.ne', h3_pos.ne', h4_pos.ne']

/-- Exact §3.5 + §6.6 + §7.5 Completeness: if `testValue T = 1`, then
    `R_J (permTestToLossTable T D r0 rt) D ≤ (rt : ℝ)`. -/
theorem permTest_completeness_core (T : PermTest) (hval : testValue T = 1)
    {D r0 rt : ℚ} (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0)
    (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0) :
    R_J (permTestToLossTable T D r0 rt) D hD0.le ≤ (rt : ℝ) := by
  classical
  let P := compilerParamsOf T D r0 rt
  let L := permTestToLossTable T D r0 rt
  have hP_exact := compilerParamsOf_exact hD0 hD1 hr0 hrt1 hrt2
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  have hsig := permTest_gibbs_sig_prop P
  have hbuf := permTest_gibbs_buf_prop P
  let d_s : ℝ := ∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, gibbsSigProb P ℓ e * gibbsSigCost P ℓ e
  let d_b : ℝ := ∑ y : Fin P.N_buf, gibbsBufProb P y * gibbsBufCost P y
  have hds_nn : 0 ≤ d_s := Finset.sum_nonneg (fun ℓ _ => Finset.sum_nonneg (fun e _ =>
    mul_nonneg ((hsig.1 ℓ).1.1 e) (by unfold gibbsSigCost; split_ifs <;> positivity)))
  have hdb_nn : 0 ≤ d_b := Finset.sum_nonneg (fun y _ =>
    mul_nonneg (hbuf.1.1 y) (by unfold gibbsBufCost bufCostQ; split_ifs <;> positivity))
  have hds_lt1 : d_s < 1 := hsig.2.1
  have hdb_lt1 : d_b < 1 := hbuf.2.2.1
  let r_ideal : ℝ := (P.lSig : ℝ) * (P.kPow : ℝ) + (P.h : ℝ) - 1 - (d_s + d_b)
  have hrt_pos : (0 : ℝ) < (rt : ℝ) := by
    have hr0R : (0 : ℝ) < (r0 : ℝ) := by exact_mod_cast hr0
    have hrt1R : (r0 : ℝ) / 2 ≤ (rt : ℝ) := by exact_mod_cast hrt1
    linarith
  have hr_ideal_ge : (rt : ℝ) + 6 ≤ r_ideal := by
    have hbh := P.h_bounds.2.1
    have h1mD_le : (1 - (P.D : ℝ)) ≤ 1 := by
      have hD_nn : (0 : ℝ) ≤ (P.D : ℝ) := by rw [hP_exact.1]; exact_mod_cast hD0.le
      linarith
    have hh_nn : (0 : ℝ) ≤ (P.h : ℝ) := Nat.cast_nonneg _
    have hbhR : 2 * (P.q : ℝ) * (P.B : ℝ) + (P.s0 : ℝ) + (P.r0 : ℝ) + 5 ≤
        (1 - (P.D : ℝ)) * (P.h : ℝ) := by exact_mod_cast hbh
    have h1mD_le_h : (1 - (P.D : ℝ)) * (P.h : ℝ) ≤ (P.h : ℝ) :=
      mul_le_of_le_one_left hh_nn h1mD_le
    have hq_nn : (0 : ℝ) ≤ (P.q : ℝ) := Nat.cast_nonneg _
    have hB_nn : (0 : ℝ) ≤ (P.B : ℝ) := Nat.cast_nonneg _
    have hs0_nn : (0 : ℝ) ≤ (P.s0 : ℝ) := Nat.cast_nonneg _
    have hr0_le_h : (r0 : ℝ) + 5 ≤ (P.h : ℝ) := by
      rw [← hP_exact.2.1]
      linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hq_nn) hB_nn]
    have hrt_le_r0 : (rt : ℝ) ≤ (r0 : ℝ) := by exact_mod_cast hrt2
    have hlk_ge : (5 : ℝ) ≤ (P.lSig : ℝ) * (P.kPow : ℝ) := by
      have h1 : 1 ≤ P.lSig := P.lSig_pos
      have h2 : 5 ≤ P.kPow := P.five_le_kPow
      exact_mod_cast Nat.mul_le_mul h1 h2
    dsimp [r_ideal]
    linarith
  refine le_of_forall_pos_le_add (fun δ_err hδ => ?_)
  have heps_pos : (0 : ℝ) < (P.eps : ℝ) := by exact_mod_cast P.eps_pos
  -- Choose `α > 0` small enough so that `P.eps * α ≤ 1` and `(rt * P.eps * α) / (r_ideal - 1) ≤
  -- δ_err / 4`:
  let α : ℝ := min (1 / (P.eps : ℝ))
    ((δ_err / 4) * (r_ideal - 1) / ((rt : ℝ) * (P.eps : ℝ)))
  have hri_gt1 : 0 < r_ideal - 1 := by linarith
  have hα_pos : 0 < α := lt_min (div_pos one_pos heps_pos)
    (div_pos (mul_pos (div_pos hδ (by norm_num)) hri_gt1) (mul_pos hrt_pos heps_pos))
  have heps_α_le1 : (P.eps : ℝ) * α ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_left _ _) heps_pos.le
    rwa [mul_div_cancel₀ _ heps_pos.ne'] at h1
  have heps_α_gap : (rt : ℝ) * ((P.eps : ℝ) * α) ≤ (δ_err / 4) * (r_ideal - 1) := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_pos hrt_pos heps_pos).le
    have hrew : (rt : ℝ) * (P.eps : ℝ) *
        ((δ_err / 4) * (r_ideal - 1) / ((rt : ℝ) * (P.eps : ℝ))) = (δ_err / 4) * (r_ideal - 1) := by
      field_simp [hrt_pos.ne', heps_pos.ne']
    linarith [hrew]
  -- Extract a finite permutation model `M` with `1 - α < acceptanceFrac T M`:
  let S_acc : Set ℝ := { v : ℝ | ∃ M : FinitePermModel T, v = (acceptanceFrac T M : ℝ) }
  have hS_ne : S_acc.Nonempty := by
    let M1 : FinitePermModel T := ⟨1, Nat.one_pos, fun _ => 1⟩
    exact ⟨(acceptanceFrac T M1 : ℝ), M1, rfl⟩
  have hS_lt : 1 - α < sSup S_acc := by
    change 1 - α < testValue T
    linarith
  obtain ⟨vM, ⟨M, rfl⟩, hvM⟩ := exists_lt_of_lt_csSup hS_ne hS_lt
  let α_M : ℝ := 1 - (acceptanceFrac T M : ℝ)
  have hαM_nn : 0 ≤ α_M := by
    have hle1 : (acceptanceFrac T M : ℝ) ≤ 1 := by exact_mod_cast acceptanceFrac_le_one T M
    linarith
  have hαM_lt : α_M < α := by dsimp [α_M]; linarith
  -- Choose `k₁ : ℕ+` so the rounded Gibbs types have `kl_sig + kl_buf ≤ δ_err / 4`:
  let e0 : Fin P.q := ⟨0, hq_pos⟩
  let b0 : Fin P.N_buf := ⟨0, hN_pos⟩
  obtain ⟨eMin, _, heMin⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty hq_pos)
    (fun e : Fin P.q => Finset.univ.inf' (fin_univ_nonempty P.lSig_pos)
      (fun ℓ : Fin P.lSig => gibbsSigProb P ℓ e))
  let p_sig_min : ℝ := Finset.univ.inf' (fin_univ_nonempty P.lSig_pos)
    (fun ℓ : Fin P.lSig => gibbsSigProb P ℓ eMin)
  have hp_sig_min_pos : 0 < p_sig_min := by
    dsimp [p_sig_min]
    obtain ⟨ℓ0, _, hℓ0⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty P.lSig_pos)
      (fun ℓ : Fin P.lSig => gibbsSigProb P ℓ eMin)
    rw [hℓ0]; exact (hsig.1 ℓ0).2 eMin
  have hp_sig_ge : ∀ ℓ e, p_sig_min ≤ gibbsSigProb P ℓ e := fun ℓ e => by
    have h1 := Finset.inf'_le (fun e' : Fin P.q => Finset.univ.inf' (fin_univ_nonempty P.lSig_pos)
      (fun ℓ' : Fin P.lSig => gibbsSigProb P ℓ' e')) (Finset.mem_univ e)
    have h2 := Finset.inf'_le (fun ℓ' : Fin P.lSig => gibbsSigProb P ℓ' e) (Finset.mem_univ ℓ)
    dsimp [p_sig_min]
    linarith [heMin]
  obtain ⟨yMin, _, hyMin⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty hN_pos)
    (gibbsBufProb P)
  let p_buf_min : ℝ := gibbsBufProb P yMin
  have hp_buf_min_pos : 0 < p_buf_min := hbuf.2.1 yMin
  have hp_buf_ge : ∀ y, p_buf_min ≤ gibbsBufProb P y := fun y => by
    dsimp [p_buf_min]; rw [hyMin]
    exact Finset.inf'_le (gibbsBufProb P) (Finset.mem_univ y)
  let C_kl : ℝ := ((P.lSig : ℝ) * (P.q : ℝ) ^ 3 / p_sig_min +
    (P.N_buf : ℝ) ^ 3 / p_buf_min) / Real.log 2
  have hCkl_nn : 0 ≤ C_kl := by positivity
  let k₁_nat : ℕ := Nat.ceil (C_kl / (δ_err / 4)) + 1
  let k₁ : ℕ+ := ⟨k₁_nat, Nat.succ_pos _⟩
  have hk₁_ge : C_kl ≤ (k₁.1 : ℝ) * (δ_err / 4) := by
    have h1 : C_kl / (δ_err / 4) ≤ (k₁.1 : ℝ) := by
      dsimp [k₁, k₁_nat]; push_cast; linarith [Nat.le_ceil (C_kl / (δ_err / 4))]
    exact (div_le_iff₀ (div_pos hδ (by norm_num))).mp h1
  let cSig₀ : Fin P.lSig → Fin P.q → ℕ := fun ℓ e =>
    if e.1 = 0 then k₁.1 - ∑ e' ∈ Finset.univ.erase e0,
      Nat.floor ((k₁.1 : ℝ) * gibbsSigProb P ℓ e')
    else Nat.floor ((k₁.1 : ℝ) * gibbsSigProb P ℓ e)
  let cBuf₀ : Fin P.N_buf → ℕ := fun y =>
    if y.1 = 0 then k₁.1 - ∑ y' ∈ Finset.univ.erase b0,
      Nat.floor ((k₁.1 : ℝ) * gibbsBufProb P y')
    else Nat.floor ((k₁.1 : ℝ) * gibbsBufProb P y)
  have hcSig₀_le : ∀ ℓ (e : Fin P.q), e ≠ e0 →
      (cSig₀ ℓ e : ℝ) ≤ (k₁.1 : ℝ) * gibbsSigProb P ℓ e := fun ℓ e hne => by
    have hne0 : e.1 ≠ 0 := fun h => hne (Fin.ext h)
    dsimp [cSig₀]; simp only [hne0, ↓reduceIte]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) ((hsig.1 ℓ).1.1 e))
  have hcSig₀_sum_erase : ∀ ℓ : Fin P.lSig,
      ∑ e' ∈ Finset.univ.erase e0, Nat.floor ((k₁.1 : ℝ) * gibbsSigProb P ℓ e') ≤ k₁.1 := by
    intro ℓ
    have h1 : ((∑ e' ∈ Finset.univ.erase e0,
        Nat.floor ((k₁.1 : ℝ) * gibbsSigProb P ℓ e') : ℕ) : ℝ) ≤ (k₁.1 : ℝ) := by
      rw [Nat.cast_sum]
      calc
        _ ≤ ∑ e' ∈ Finset.univ.erase e0, (k₁.1 : ℝ) * gibbsSigProb P ℓ e' :=
          Finset.sum_le_sum (fun e' _ =>
            Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) ((hsig.1 ℓ).1.1 e')))
        _ ≤ ∑ e' : Fin P.q, (k₁.1 : ℝ) * gibbsSigProb P ℓ e' :=
          Finset.sum_le_univ_sum_of_nonneg (fun e' =>
            mul_nonneg (Nat.cast_nonneg _) ((hsig.1 ℓ).1.1 e'))
        _ = (k₁.1 : ℝ) := by rw [← Finset.mul_sum, (hsig.1 ℓ).1.2, mul_one]
    exact_mod_cast h1
  have hcSig₀_sum : ∀ ℓ, ∑ e, cSig₀ ℓ e = k₁.1 := by
    intro ℓ
    rw [← Finset.add_sum_erase Finset.univ (cSig₀ ℓ) (Finset.mem_univ e0)]
    have h0 : cSig₀ ℓ e0 = k₁.1 - ∑ e' ∈ Finset.univ.erase e0,
        Nat.floor ((k₁.1 : ℝ) * gibbsSigProb P ℓ e') := by simp [cSig₀, e0]
    have hrest : ∑ e' ∈ Finset.univ.erase e0, cSig₀ ℓ e' =
        ∑ e' ∈ Finset.univ.erase e0, Nat.floor ((k₁.1 : ℝ) * gibbsSigProb P ℓ e') := by
      refine Finset.sum_congr rfl (fun e' he' => ?_)
      have hne : e'.1 ≠ 0 := fun h => (Finset.mem_erase.mp he').1 (Fin.ext h)
      simp [cSig₀, hne]
    rw [h0, hrest, Nat.sub_add_cancel (hcSig₀_sum_erase ℓ)]
  have hcBuf₀_le : ∀ y : Fin P.N_buf, y ≠ b0 →
      (cBuf₀ y : ℝ) ≤ (k₁.1 : ℝ) * gibbsBufProb P y := fun y hne => by
    have hne0 : y.1 ≠ 0 := fun h => hne (Fin.ext h)
    dsimp [cBuf₀]; simp only [hne0, ↓reduceIte]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hbuf.1.1 y))
  have hcBuf₀_sum_erase :
      ∑ y' ∈ Finset.univ.erase b0, Nat.floor ((k₁.1 : ℝ) * gibbsBufProb P y') ≤ k₁.1 := by
    have h1 : ((∑ y' ∈ Finset.univ.erase b0,
        Nat.floor ((k₁.1 : ℝ) * gibbsBufProb P y') : ℕ) : ℝ) ≤ (k₁.1 : ℝ) := by
      rw [Nat.cast_sum]
      calc
        _ ≤ ∑ y' ∈ Finset.univ.erase b0, (k₁.1 : ℝ) * gibbsBufProb P y' :=
          Finset.sum_le_sum (fun y' _ =>
            Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hbuf.1.1 y')))
        _ ≤ ∑ y' : Fin P.N_buf, (k₁.1 : ℝ) * gibbsBufProb P y' :=
          Finset.sum_le_univ_sum_of_nonneg (fun y' => mul_nonneg (Nat.cast_nonneg _) (hbuf.1.1 y'))
        _ = (k₁.1 : ℝ) := by rw [← Finset.mul_sum, hbuf.1.2, mul_one]
    exact_mod_cast h1
  have hcBuf₀_sum : ∑ y, cBuf₀ y = k₁.1 := by
    rw [← Finset.add_sum_erase Finset.univ cBuf₀ (Finset.mem_univ b0)]
    have h0 : cBuf₀ b0 = k₁.1 - ∑ y' ∈ Finset.univ.erase b0,
        Nat.floor ((k₁.1 : ℝ) * gibbsBufProb P y') := by simp [cBuf₀, b0]
    have hrest : ∑ y' ∈ Finset.univ.erase b0, cBuf₀ y' =
        ∑ y' ∈ Finset.univ.erase b0, Nat.floor ((k₁.1 : ℝ) * gibbsBufProb P y') := by
      refine Finset.sum_congr rfl (fun y' hy' => ?_)
      have hne : y'.1 ≠ 0 := fun h => (Finset.mem_erase.mp hy').1 (Fin.ext h)
      simp [cBuf₀, hne]
    rw [h0, hrest, Nat.sub_add_cancel hcBuf₀_sum_erase]
  let tSig₀ : Fin P.lSig → Fin P.q → ℝ := fun ℓ e => (cSig₀ ℓ e : ℝ) / (k₁.1 : ℝ)
  let tBuf₀ : Fin P.N_buf → ℝ := fun y => (cBuf₀ y : ℝ) / (k₁.1 : ℝ)
  have htSig₀_prob : ∀ ℓ, IsProbDist (tSig₀ ℓ) := fun ℓ =>
    ⟨fun e => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), by
      dsimp [tSig₀]; rw [← finset_sum_div, ← Nat.cast_sum, hcSig₀_sum,
        div_self (Nat.cast_ne_zero.mpr k₁.2.ne')]⟩
  have htBuf₀_prob : IsProbDist tBuf₀ :=
    ⟨fun y => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), by
      dsimp [tBuf₀]; rw [← finset_sum_div, ← Nat.cast_sum, hcBuf₀_sum,
        div_self (Nat.cast_ne_zero.mpr k₁.2.ne')]⟩
  let dS_type : ℝ := ∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, tSig₀ ℓ e * gibbsSigCost P ℓ e
  let dB_type : ℝ := ∑ y : Fin P.N_buf, tBuf₀ y * gibbsBufCost P y
  have hdS_le : dS_type ≤ d_s := by
    refine Finset.sum_le_sum (fun ℓ _ => Finset.sum_le_sum (fun e _ => ?_))
    by_cases he : e = e0
    · subst he; simp [gibbsSigCost, e0]
    · have hk1_pos : (0 : ℝ) < (k₁.1 : ℝ) := Nat.cast_pos.mpr k₁.2
      have hle : tSig₀ ℓ e ≤ gibbsSigProb P ℓ e :=
        (div_le_iff₀ hk1_pos).mpr (by rw [mul_comm]; exact hcSig₀_le ℓ e he)
      exact mul_le_mul_of_nonneg_right hle (by unfold gibbsSigCost; split_ifs <;> positivity)
  have hdB_le : dB_type ≤ d_b := by
    refine Finset.sum_le_sum (fun y _ => ?_)
    by_cases hy : y = b0
    · subst hy
      have hbc : gibbsBufCost P b0 = 0 := by
        unfold gibbsBufCost bufCostQ b0
        have hN0_pos : 0 < P.N0 := by have := P.N_buf_bounds.2.2; unfold CompilerParams.N0; omega
        simp [hN0_pos]
      rw [hbc, mul_zero, mul_zero]
    · have hk1_pos : (0 : ℝ) < (k₁.1 : ℝ) := Nat.cast_pos.mpr k₁.2
      have hle : tBuf₀ y ≤ gibbsBufProb P y :=
        (div_le_iff₀ hk1_pos).mpr (by rw [mul_comm]; exact hcBuf₀_le y hy)
      exact mul_le_mul_of_nonneg_right hle (by unfold gibbsBufCost bufCostQ; split_ifs <;>
          positivity)
  have hk₁_pos : (0 : ℝ) < (k₁.1 : ℝ) := Nat.cast_pos.mpr k₁.2
  have hdiff_sig : ∀ ℓ e, |tSig₀ ℓ e - gibbsSigProb P ℓ e| ≤ (P.q : ℝ) / (k₁.1 : ℝ) := by
    intro ℓ e
    have hpt : ∀ e' ≠ e0, |tSig₀ ℓ e' - gibbsSigProb P ℓ e'| ≤ 1 / (k₁.1 : ℝ) := by
      intro e' he'
      have hne0 : e'.1 ≠ 0 := fun h => he' (Fin.ext h)
      have h1 : (cSig₀ ℓ e' : ℝ) ≤ (k₁.1 : ℝ) * gibbsSigProb P ℓ e' := hcSig₀_le ℓ e' he'
      have h2 : (k₁.1 : ℝ) * gibbsSigProb P ℓ e' - 1 < (cSig₀ ℓ e' : ℝ) := by
        dsimp [cSig₀]; simp only [hne0, ↓reduceIte]; exact Nat.sub_one_lt_floor _
      rw [abs_le]; constructor
      · have := div_lt_div_of_pos_right h2 hk₁_pos
        rw [sub_div, mul_div_cancel_left₀ _ hk₁_pos.ne'] at this
        linarith
      · have := div_le_div_of_nonneg_right h1 hk₁_pos.le
        rw [mul_div_cancel_left₀ _ hk₁_pos.ne'] at this
        linarith
    by_cases he : e = e0
    · subst he
      have hsum0 : tSig₀ ℓ e0 - gibbsSigProb P ℓ e0 =
          - ∑ e' ∈ Finset.univ.erase e0, (tSig₀ ℓ e' - gibbsSigProb P ℓ e') := by
        have htot : ∑ e' : Fin P.q, (tSig₀ ℓ e' - gibbsSigProb P ℓ e') = 0 := by
          rw [Finset.sum_sub_distrib, (htSig₀_prob ℓ).2, (hsig.1 ℓ).1.2, sub_self]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e0)] at htot
        linarith
      rw [hsum0, abs_neg]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc
        ∑ e' ∈ Finset.univ.erase e0, |tSig₀ ℓ e' - gibbsSigProb P ℓ e'|
            ≤ ∑ _e' ∈ Finset.univ.erase e0, (1 / (k₁.1 : ℝ)) :=
              Finset.sum_le_sum (fun e' he' => hpt e' (Finset.mem_erase.mp he').1)
        _ = ((P.q - 1 : ℕ) : ℝ) / (k₁.1 : ℝ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ e0),
                Finset.card_fin, nsmul_eq_mul, mul_one_div]
        _ ≤ (P.q : ℝ) / (k₁.1 : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ hk₁_pos.le
              exact_mod_cast Nat.sub_le P.q 1
    · refine le_trans (hpt e he) ?_
      refine div_le_div_of_nonneg_right ?_ hk₁_pos.le
      exact_mod_cast (by omega : 1 ≤ P.q)
  have hdiff_buf : ∀ y, |tBuf₀ y - gibbsBufProb P y| ≤ (P.N_buf : ℝ) / (k₁.1 : ℝ) := by
    intro y
    have hpt : ∀ y' ≠ b0, |tBuf₀ y' - gibbsBufProb P y'| ≤ 1 / (k₁.1 : ℝ) := by
      intro y' hy'
      have hne0 : y'.1 ≠ 0 := fun h => hy' (Fin.ext h)
      have h1 : (cBuf₀ y' : ℝ) ≤ (k₁.1 : ℝ) * gibbsBufProb P y' := hcBuf₀_le y' hy'
      have h2 : (k₁.1 : ℝ) * gibbsBufProb P y' - 1 < (cBuf₀ y' : ℝ) := by
        dsimp [cBuf₀]; simp only [hne0, ↓reduceIte]; exact Nat.sub_one_lt_floor _
      rw [abs_le]; constructor
      · have := div_lt_div_of_pos_right h2 hk₁_pos
        rw [sub_div, mul_div_cancel_left₀ _ hk₁_pos.ne'] at this
        linarith
      · have := div_le_div_of_nonneg_right h1 hk₁_pos.le
        rw [mul_div_cancel_left₀ _ hk₁_pos.ne'] at this
        linarith
    by_cases hy : y = b0
    · subst hy
      have hsum0 : tBuf₀ b0 - gibbsBufProb P b0 =
          - ∑ y' ∈ Finset.univ.erase b0, (tBuf₀ y' - gibbsBufProb P y') := by
        have htot : ∑ y' : Fin P.N_buf, (tBuf₀ y' - gibbsBufProb P y') = 0 := by
          rw [Finset.sum_sub_distrib, htBuf₀_prob.2, hbuf.1.2, sub_self]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b0)] at htot
        linarith
      rw [hsum0, abs_neg]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc
        ∑ y' ∈ Finset.univ.erase b0, |tBuf₀ y' - gibbsBufProb P y'|
            ≤ ∑ _y' ∈ Finset.univ.erase b0, (1 / (k₁.1 : ℝ)) :=
              Finset.sum_le_sum (fun y' hy' => hpt y' (Finset.mem_erase.mp hy').1)
        _ = ((P.N_buf - 1 : ℕ) : ℝ) / (k₁.1 : ℝ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b0),
                Finset.card_fin, nsmul_eq_mul, mul_one_div]
        _ ≤ (P.N_buf : ℝ) / (k₁.1 : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ hk₁_pos.le
              exact_mod_cast Nat.sub_le P.N_buf 1
    · refine le_trans (hpt y hy) ?_
      refine div_le_div_of_nonneg_right ?_ hk₁_pos.le
      exact_mod_cast hN_pos
  let kl_sig : ℝ := ∑ ℓ : Fin P.lSig, klDiv (tSig₀ ℓ) (gibbsSigProb P ℓ)
  let kl_buf : ℝ := klDiv tBuf₀ (gibbsBufProb P)
  have hkl_tot_le : kl_sig + kl_buf ≤ δ_err / 4 := by
    have hk1_ge1 : (1 : ℝ) ≤ (k₁.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k₁.2
    have hks : kl_sig ≤ ((P.lSig : ℝ) * (P.q : ℝ) ^ 3 / p_sig_min) /
        ((k₁.1 : ℝ) * Real.log 2) := by
      calc
        kl_sig ≤ ∑ ℓ : Fin P.lSig,
            (∑ e : Fin P.q, (tSig₀ ℓ e - gibbsSigProb P ℓ e) ^ 2 / gibbsSigProb P ℓ e) /
              Real.log 2 := Finset.sum_le_sum (fun ℓ _ =>
                klDiv_le_chiSq (htSig₀_prob ℓ) (hsig.1 ℓ).1 (hsig.1 ℓ).2)
        _ ≤ ∑ ℓ : Fin P.lSig,
            (∑ _e : Fin P.q, ((P.q : ℝ) / (k₁.1 : ℝ)) ^ 2 / p_sig_min) / Real.log 2 := by
              refine Finset.sum_le_sum (fun ℓ _ => div_le_div_of_nonneg_right
                (Finset.sum_le_sum (fun e _ => ?_)) log_two_pos.le)
              have hsq : (tSig₀ ℓ e - gibbsSigProb P ℓ e) ^ 2 ≤ ((P.q : ℝ) / (k₁.1 : ℝ)) ^ 2 := by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_sig ℓ e) 2
              exact div_le_div₀ (by positivity) hsq hp_sig_min_pos (hp_sig_ge ℓ e)
        _ = ((P.lSig : ℝ) * (P.q : ℝ) ^ 3 / p_sig_min) / ((k₁.1 : ℝ) ^ 2 * Real.log 2) := by
              simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        _ ≤ _ := by
              refine div_le_div_of_nonneg_left (by positivity)
                (mul_pos hk₁_pos log_two_pos) ?_
              have hk_sq : (k₁.1 : ℝ) ≤ (k₁.1 : ℝ) ^ 2 := by nlinarith
              exact mul_le_mul_of_nonneg_right hk_sq log_two_pos.le
    have hkb : kl_buf ≤ ((P.N_buf : ℝ) ^ 3 / p_buf_min) / ((k₁.1 : ℝ) * Real.log 2) := by
      calc
        kl_buf ≤ (∑ y : Fin P.N_buf, (tBuf₀ y - gibbsBufProb P y) ^ 2 / gibbsBufProb P y) /
            Real.log 2 := klDiv_le_chiSq htBuf₀_prob hbuf.1 hbuf.2.1
        _ ≤ (∑ _y : Fin P.N_buf, ((P.N_buf : ℝ) / (k₁.1 : ℝ)) ^ 2 / p_buf_min) / Real.log 2 := by
              refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun y _ => ?_)) log_two_pos.le
              have hsq : (tBuf₀ y - gibbsBufProb P y) ^ 2 ≤ ((P.N_buf : ℝ) / (k₁.1 : ℝ)) ^ 2 := by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_buf y) 2
              exact div_le_div₀ (by positivity) hsq hp_buf_min_pos (hp_buf_ge y)
        _ = ((P.N_buf : ℝ) ^ 3 / p_buf_min) / ((k₁.1 : ℝ) ^ 2 * Real.log 2) := by
              simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        _ ≤ _ := by
              refine div_le_div_of_nonneg_left (by positivity)
                (mul_pos hk₁_pos log_two_pos) ?_
              have hk_sq : (k₁.1 : ℝ) ≤ (k₁.1 : ℝ) ^ 2 := by nlinarith
              exact mul_le_mul_of_nonneg_right hk_sq log_two_pos.le
    have hsum_div : kl_sig + kl_buf ≤ C_kl / (k₁.1 : ℝ) := by
      dsimp [C_kl]
      have heq : (((P.lSig : ℝ) * (P.q : ℝ) ^ 3 / p_sig_min +
          (P.N_buf : ℝ) ^ 3 / p_buf_min) / Real.log 2) / (k₁.1 : ℝ) =
          ((P.lSig : ℝ) * (P.q : ℝ) ^ 3 / p_sig_min) / ((k₁.1 : ℝ) * Real.log 2) +
          ((P.N_buf : ℝ) ^ 3 / p_buf_min) / ((k₁.1 : ℝ) * Real.log 2) := by ring
      linarith
    exact le_trans hsum_div ((div_le_iff₀ hk₁_pos).mpr hk₁_ge)
  -- Define `r_type` and `r_lo`, and choose multiplier `m₁ : ℕ+` to absorb all `O(log b / b)` terms:
  let r_type : ℝ := (P.lSig : ℝ) * (P.kPow : ℝ) + (P.h : ℝ) - 1 - (dS_type + dB_type)
  let r_lo : ℝ := r_type - (P.eps : ℝ) * α_M
  have hr_type_ge : r_ideal ≤ r_type := by dsimp [r_type, r_ideal]; linarith
  have hr_lo_gt : (rt : ℝ) + 5 ≤ r_lo := by
    have heps_aM : (P.eps : ℝ) * α_M ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hαM_lt.le heps_pos.le) heps_α_le1
    dsimp [r_lo]; linarith
  have hr_lo_pos : 0 < r_lo := by linarith
  have hmain_rate_le : ((rt : ℝ) / r_lo) * (r_type + kl_sig + kl_buf) ≤ (rt : ℝ) + δ_err / 2 := by
    have hrt_le_rlo : (rt : ℝ) / r_lo ≤ 1 := (div_le_one hr_lo_pos).mpr (by linarith)
    have hkl_nn : 0 ≤ kl_sig + kl_buf := add_nonneg
      (Finset.sum_nonneg (fun ℓ _ => klDiv_nonneg (htSig₀_prob ℓ) (hsig.1 ℓ).1))
      (klDiv_nonneg htBuf₀_prob hbuf.1)
    have hterm2 : ((rt : ℝ) / r_lo) * (kl_sig + kl_buf) ≤ δ_err / 4 :=
      le_trans (mul_le_mul_of_nonneg_right hrt_le_rlo hkl_nn) hkl_tot_le
    have hterm1 : ((rt : ℝ) / r_lo) * r_type ≤ (rt : ℝ) + δ_err / 4 := by
      have heps_aM : (P.eps : ℝ) * α_M ≤ (P.eps : ℝ) * α :=
        mul_le_mul_of_nonneg_left hαM_lt.le heps_pos.le
      have hden_ge : r_ideal - 1 ≤ r_lo := by linarith
      have h1 : (rt : ℝ) * r_type - (rt : ℝ) * r_lo = (rt : ℝ) * ((P.eps : ℝ) * α_M) := by
        dsimp [r_lo]; ring
      have h2 : (rt : ℝ) * ((P.eps : ℝ) * α_M) ≤ (δ_err / 4) * r_lo := by
        calc
          (rt : ℝ) * ((P.eps : ℝ) * α_M) ≤ (rt : ℝ) * ((P.eps : ℝ) * α) :=
            mul_le_mul_of_nonneg_left heps_aM hrt_pos.le
          _ ≤ (δ_err / 4) * (r_ideal - 1) := heps_α_gap
          _ ≤ (δ_err / 4) * r_lo := mul_le_mul_of_nonneg_left hden_ge (by positivity)
      have h3 : (rt : ℝ) * r_type ≤ ((rt : ℝ) + δ_err / 4) * r_lo := by linarith
      calc
        ((rt : ℝ) / r_lo) * r_type = ((rt : ℝ) * r_type) / r_lo := by ring
        _ ≤ (((rt : ℝ) + δ_err / 4) * r_lo) / r_lo := div_le_div_of_nonneg_right h3 hr_lo_pos.le
        _ = (rt : ℝ) + δ_err / 4 := by field_simp [hr_lo_pos.ne']
    linarith [show ((rt : ℝ) / r_lo) * (r_type + kl_sig + kl_buf) =
      ((rt : ℝ) / r_lo) * r_type + ((rt : ℝ) / r_lo) * (kl_sig + kl_buf) from by ring]
  -- Bound the tail error from `m₁` using `log x ≤ 2 * sqrt x`:
  let C_dim : ℝ := (M.size : ℝ) * ((P.lSig : ℝ) * (P.q : ℝ) + (P.N_buf : ℝ))
  let C_log : ℝ := 2 * (Real.sqrt (Real.log (L.X : ℝ) + 2) + 2 * C_dim + 2) / Real.log 2 +
    (r_type + kl_sig + kl_buf + 2)
  have hClog_pos : 0 < C_log := by
    have h1 : 0 ≤ Real.sqrt (Real.log (L.X : ℝ) + 2) := Real.sqrt_nonneg _
    have h2 : 0 ≤ C_dim := by positivity
    have hkl_nn : 0 ≤ kl_sig + kl_buf := add_nonneg
      (Finset.sum_nonneg (fun ℓ _ => klDiv_nonneg (htSig₀_prob ℓ) (hsig.1 ℓ).1))
      (klDiv_nonneg htBuf₀_prob hbuf.1)
    have hrt_nn : 0 ≤ r_type := by linarith
    have hdiv_pos : 0 < 2 * (Real.sqrt (Real.log (L.X : ℝ) + 2) + 2 * C_dim + 2) / Real.log 2 :=
      div_pos (by linarith) log_two_pos
    linarith
  let m₁_nat : ℕ := Nat.ceil ((C_log / (δ_err / 2)) ^ 2) + 1
  let m₁ : ℕ+ := ⟨m₁_nat, Nat.succ_pos _⟩
  let k : ℕ+ := ⟨m₁.1 * k₁.1, Nat.mul_pos m₁.2 k₁.2⟩
  let cSig : Fin P.lSig → Fin P.q → ℕ := fun ℓ e => m₁.1 * cSig₀ ℓ e
  let cBuf : Fin P.N_buf → ℕ := fun y => m₁.1 * cBuf₀ y
  have hcSig_sum : ∀ ℓ, ∑ e, cSig ℓ e = k.1 := fun ℓ => by
    dsimp [cSig, k]; rw [← Finset.mul_sum, hcSig₀_sum]
  have hcBuf_sum : ∑ y, cBuf y = k.1 := by
    dsimp [cBuf, k]; rw [← Finset.mul_sum, hcBuf₀_sum]
  have hdS_eq : (∑ ℓ : Fin P.lSig, ∑ e : Fin P.q,
      ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e) = dS_type := by
    refine Finset.sum_congr rfl (fun ℓ _ => Finset.sum_congr rfl (fun e _ => ?_))
    dsimp [cSig, k, tSig₀]
    have hm1_ne : (m₁.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m₁.2.ne'
    push_cast; rw [mul_div_mul_left _ _ hm1_ne]
  have hdB_eq : (∑ y : Fin P.N_buf, ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y) = dB_type := by
    refine Finset.sum_congr rfl (fun y _ => ?_)
    dsimp [cBuf, k, tBuf₀]
    have hm1_ne : (m₁.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m₁.2.ne'
    push_cast; rw [mul_div_mul_left _ _ hm1_ne]
  let k₂ : ℕ := Nat.floor (((k.1 * M.size : ℕ) : ℝ) * (r_lo - (rt : ℝ)) / (rt : ℝ))
  let b : ℕ+ := ⟨k.1 * M.size + k₂, Nat.add_pos_left (Nat.mul_pos k.2 M.hSize) k₂⟩
  have hbudget : ((k.1 * M.size + k₂ : ℕ) : ℝ) * (rt : ℝ) ≤
      ((k.1 * M.size : ℕ) : ℝ) * ((P.lSig : ℝ) * (P.kPow : ℝ) + (P.h : ℝ) - 1 -
        (∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, ((cSig ℓ e : ℝ) / (k.1 : ℝ)) * gibbsSigCost P ℓ e) -
        (∑ y : Fin P.N_buf, ((cBuf y : ℝ) / (k.1 : ℝ)) * gibbsBufCost P y) -
        (P.eps : ℝ) * (1 - (acceptanceFrac T M : ℝ))) := by
    rw [hdS_eq, hdB_eq]
    have hk₂_le : (k₂ : ℝ) ≤ ((k.1 * M.size : ℕ) : ℝ) * (r_lo - (rt : ℝ)) / (rt : ℝ) :=
      Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hrt_pos.le)
    have hmul : (k₂ : ℝ) * (rt : ℝ) ≤ ((k.1 * M.size : ℕ) : ℝ) * (r_lo - (rt : ℝ)) :=
      (le_div_iff₀ hrt_pos).mp hk₂_le
    have hadd : ((k.1 * M.size : ℕ) : ℝ) * (rt : ℝ) + (k₂ : ℝ) * (rt : ℝ) ≤
        ((k.1 * M.size : ℕ) : ℝ) * r_lo := by linarith
    have hr_lo_eq : r_lo = (P.lSig : ℝ) * (P.kPow : ℝ) + (P.h : ℝ) - 1 -
        dS_type - dB_type - (P.eps : ℝ) * (1 - (acceptanceFrac T M : ℝ)) := by
      dsimp [r_lo, r_type, α_M]; ring
    rw [← hr_lo_eq]; push_cast; linarith
  obtain ⟨B₀, hB₀_ne, ⟨dec, hfeas⟩, hcard_ratio⟩ :=
    permTest_type_set_feasible_and_card T hD0 hD1 hr0 hrt1 hrt2 M k k₂ cSig hcSig_sum
      cBuf hcBuf_sum hbudget
  obtain ⟨K, hK1, hKle, hJcov⟩ := hasJCoverSize_of_feasible_shift_orbit T hD0.le b B₀ hB₀_ne
    dec hfeas
  have hKJ_le : (K_J L b D hD0.le : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast K_J_le_of_hasJCoverSize_ch4 hJcov
  -- Lower bound `(B₀.card / L.X ^ b.1)` via `method_of_types_card_lower_bound` and
  -- `klDiv_gibbs_eq`:
  have hratio_lb : ((k.1 + 1 : ℝ) ^ (-C_dim)) *
      (2 : ℝ) ^ (-((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) ≤
      (B₀.card : ℝ) / ((L.X ^ b.1 : ℕ) : ℝ) := by
    have hsig_lb : ∀ ℓ : Fin P.lSig,
        ((k.1 + 1 : ℝ) ^ (-(P.q : ℝ))) * (2 : ℝ) ^ ((k.1 : ℝ) * shannonEntropy (tSig₀ ℓ)) ≤
        ((Finset.univ.filter (fun u : Fin k.1 → Fin P.q => ∀ e, wordCount u e = cSig ℓ e)).card :
          ℝ) := fun ℓ => by
      have hm := method_of_types_card_lower_bound k.2 (cSig ℓ) (hcSig_sum ℓ)
      have hfreq : (fun e : Fin P.q => (cSig ℓ e : ℝ) / (k.1 : ℝ)) = tSig₀ ℓ := by
        ext e; dsimp [cSig, k, tSig₀]
        have hm1_ne : (m₁.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m₁.2.ne'
        push_cast; rw [mul_div_mul_left _ _ hm1_ne]
      rw [hfreq] at hm
      simpa only [Fintype.card_fin] using hm
    have hbuf_lb :
        ((k.1 + 1 : ℝ) ^ (-(P.N_buf : ℝ))) * (2 : ℝ) ^ ((k.1 : ℝ) * shannonEntropy tBuf₀) ≤
        ((Finset.univ.filter (fun u : Fin k.1 → Fin P.N_buf =>
          ∀ y, wordCount u y = cBuf y)).card : ℝ) := by
      have hm := method_of_types_card_lower_bound k.2 cBuf hcBuf_sum
      have hfreq : (fun y : Fin P.N_buf => (cBuf y : ℝ) / (k.1 : ℝ)) = tBuf₀ := by
        ext y; dsimp [cBuf, k, tBuf₀]
        have hm1_ne : (m₁.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m₁.2.ne'
        push_cast; rw [mul_div_mul_left _ _ hm1_ne]
      rw [hfreq] at hm
      simpa only [Fintype.card_fin] using hm
    have hq_pow_eq : ((P.q ^ k.1 : ℕ) : ℝ) = (2 : ℝ) ^ ((k.1 : ℝ) * (P.kPow : ℝ)) := by
      have hq_def : P.q = 2 ^ P.kPow := rfl
      rw [hq_def, ← pow_mul, mul_comm P.kPow k.1, Nat.cast_pow, Nat.cast_ofNat,
        ← Real.rpow_natCast (2 : ℝ) (k.1 * P.kPow), Nat.cast_mul]
    have hN_pow_eq : ((P.N_buf ^ k.1 : ℕ) : ℝ) = (2 : ℝ) ^ ((k.1 : ℝ) * log2 (P.N_buf : ℝ)) := by
      have hN_posR : (0 : ℝ) < (P.N_buf : ℝ) := Nat.cast_pos.mpr hN_pos
      rw [Nat.cast_pow, ← Real.rpow_natCast (P.N_buf : ℝ) k.1]
      have hid : (P.N_buf : ℝ) = (2 : ℝ) ^ log2 (P.N_buf : ℝ) := by
        unfold log2
        rw [← Real.exp_log hN_posR]
        conv_lhs => rw [← Real.exp_log hN_posR]
        rw [Real.rpow_def_of_pos zero_lt_two, mul_div_cancel₀ _ log_two_pos.ne']
      conv_lhs => rw [hid, ← Real.rpow_mul zero_lt_two, mul_comm (log2 (P.N_buf : ℝ)) (k.1 : ℝ)]
    have hsig_div : ∀ ℓ : Fin P.lSig,
        ((k.1 + 1 : ℝ) ^ (-((M.size : ℝ) * (P.q : ℝ)))) *
          (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ))) ≤
        (((Finset.univ.filter (fun u : Fin k.1 → Fin P.q => ∀ e, wordCount u e = cSig ℓ e)).card :
          ℝ) / ((P.q ^ k.1 : ℕ) : ℝ)) ^ M.size := fun ℓ => by
      have h1 : ((k.1 + 1 : ℝ) ^ (-(P.q : ℝ))) *
          (2 : ℝ) ^ ((k.1 : ℝ) * (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ))) ≤
          ((Finset.univ.filter (fun u : Fin k.1 → Fin P.q =>
            ∀ e, wordCount u e = cSig ℓ e)).card : ℝ) / ((P.q ^ k.1 : ℕ) : ℝ) := by
        have hpos_q : (0 : ℝ) < ((P.q ^ k.1 : ℕ) : ℝ) := by positivity
        rw [hq_pow_eq, mul_sub, Real.rpow_sub zero_lt_two, mul_div_assoc]
        exact div_le_div_of_nonneg_right (hsig_lb ℓ) (Real.rpow_pos_of_pos zero_lt_two _).le
      have hpow := pow_le_pow_left₀ (by positivity) h1 M.size
      have hlhs : (((k.1 + 1 : ℝ) ^ (-(P.q : ℝ))) *
          (2 : ℝ) ^ ((k.1 : ℝ) * (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ)))) ^ M.size =
          ((k.1 + 1 : ℝ) ^ (-((M.size : ℝ) * (P.q : ℝ)))) *
          (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ))) := by
        rw [mul_pow, ← Real.rpow_natCast ((k.1 + 1 : ℝ) ^ (-(P.q : ℝ))) M.size,
          ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ _) M.size,
          ← Real.rpow_mul zero_lt_two]
        congr 1 <;> [congr 1; congr 1]
        · ring
        · push_cast; ring
      rwa [hlhs] at hpow
    have hbuf_div :
        ((k.1 + 1 : ℝ) ^ (-((M.size : ℝ) * (P.N_buf : ℝ)))) *
          (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (shannonEntropy tBuf₀ - log2 (P.N_buf : ℝ))) ≤
        (((Finset.univ.filter (fun u : Fin k.1 → Fin P.N_buf =>
          ∀ y, wordCount u y = cBuf y)).card : ℝ) / ((P.N_buf ^ k.1 : ℕ) : ℝ)) ^ M.size := by
      have h1 : ((k.1 + 1 : ℝ) ^ (-(P.N_buf : ℝ))) *
          (2 : ℝ) ^ ((k.1 : ℝ) * (shannonEntropy tBuf₀ - log2 (P.N_buf : ℝ))) ≤
          ((Finset.univ.filter (fun u : Fin k.1 → Fin P.N_buf =>
            ∀ y, wordCount u y = cBuf y)).card : ℝ) / ((P.N_buf ^ k.1 : ℕ) : ℝ) := by
        rw [hN_pow_eq, mul_sub, Real.rpow_sub zero_lt_two, mul_div_assoc]
        exact div_le_div_of_nonneg_right hbuf_lb (Real.rpow_pos_of_pos zero_lt_two _).le
      have hpow := pow_le_pow_left₀ (by positivity) h1 M.size
      have hlhs : (((k.1 + 1 : ℝ) ^ (-(P.N_buf : ℝ))) *
          (2 : ℝ) ^ ((k.1 : ℝ) * (shannonEntropy tBuf₀ - log2 (P.N_buf : ℝ)))) ^ M.size =
          ((k.1 + 1 : ℝ) ^ (-((M.size : ℝ) * (P.N_buf : ℝ)))) *
          (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) *
            (shannonEntropy tBuf₀ - log2 (P.N_buf : ℝ))) := by
        rw [mul_pow, ← Real.rpow_natCast ((k.1 + 1 : ℝ) ^ (-(P.N_buf : ℝ))) M.size,
          ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ _) M.size,
          ← Real.rpow_mul zero_lt_two]
        congr 1 <;> [congr 1; congr 1]
        · ring
        · push_cast; ring
      rwa [hlhs] at hpow
    have hprod_sig_lb :
        ((k.1 + 1 : ℝ) ^ (-((M.size : ℝ) * (P.lSig : ℝ) * (P.q : ℝ)))) *
          (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) *
            (∑ ℓ : Fin P.lSig, (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ)))) ≤
        ∏ ℓ : Fin P.lSig,
          (((Finset.univ.filter (fun u : Fin k.1 → Fin P.q => ∀ e, wordCount u e = cSig ℓ e)).card :
            ℝ) / ((P.q ^ k.1 : ℕ) : ℝ)) ^ M.size := by
      calc
        _ = ∏ ℓ : Fin P.lSig, (((k.1 + 1 : ℝ) ^ (-((M.size : ℝ) * (P.q : ℝ)))) *
            (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ)))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
            ← Real.rpow_natCast ((k.1 + 1 : ℝ) ^ _) P.lSig, ← Real.rpow_mul (by positivity)]
          have h2p : ∏ ℓ : Fin P.lSig,
              (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ))) =
              (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) *
                ∑ ℓ : Fin P.lSig, (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ))) := by
            clear hsig_div hbuf_div
            rw [Finset.mul_sum]
            induction (Finset.univ : Finset (Fin P.lSig)) using Finset.induction with
            | empty => simp
            | @insert x s hx ih =>
              rw [Finset.prod_insert hx, Finset.sum_insert hx, Real.rpow_add zero_lt_two, ih]
          rw [h2p]; congr 2; ring
        _ ≤ _ := Finset.prod_le_prod (fun ℓ _ => by positivity) (fun ℓ _ => hsig_div ℓ)
    have hgibbs_sum_id :
        (∑ ℓ : Fin P.lSig, (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ))) +
          (shannonEntropy tBuf₀ - log2 (P.N_buf : ℝ)) =
        -(r_type + kl_sig + kl_buf) := by
      have hsig_id : ∀ ℓ : Fin P.lSig, shannonEntropy (tSig₀ ℓ) =
          (∑ e : Fin P.q, tSig₀ ℓ e * gibbsSigCost P ℓ e) + log2 (gibbsSigZ P ℓ) -
            klDiv (tSig₀ ℓ) (gibbsSigProb P ℓ) := fun ℓ => by
        have hke := klDiv_gibbs_eq (gibbsSigCost P ℓ) (htSig₀_prob ℓ)
        change shannonEntropy (tSig₀ ℓ) - ∑ e : Fin P.q, tSig₀ ℓ e * gibbsSigCost P ℓ e =
          log2 (gibbsSigZ P ℓ) - klDiv (tSig₀ ℓ) (gibbsSigProb P ℓ) at hke
        linarith
      have hbuf_id : shannonEntropy tBuf₀ =
          (∑ y : Fin P.N_buf, tBuf₀ y * gibbsBufCost P y) + log2 (gibbsBufZ P) -
            klDiv tBuf₀ (gibbsBufProb P) := by
        have hke := klDiv_gibbs_eq (gibbsBufCost P) htBuf₀_prob
        change shannonEntropy tBuf₀ - ∑ y : Fin P.N_buf, tBuf₀ y * gibbsBufCost P y =
          log2 (gibbsBufZ P) - klDiv tBuf₀ (gibbsBufProb P) at hke
        linarith
      have hlogN : log2 (P.N_buf : ℝ) =
          log2 (P.Z_num : ℝ) + log2 ((2 ^ P.H_buf - 1 : ℕ) : ℝ) := by
        unfold CompilerParams.N_buf
        have hZ_posR : (0 : ℝ) < (P.Z_num : ℝ) := by
          exact_mod_cast lt_trans (by positivity) P.Z_num_bounds.1
        have h2H_gt1 : (0 : ℝ) < ((2 ^ P.H_buf - 1 : ℕ) : ℝ) := by
          have hH_ge : 34 ≤ P.H_buf := by
            have h1 := P.h_bounds.1
            have h2 : 32 ≤ P.s0 := by unfold CompilerParams.s0; omega
            unfold CompilerParams.H_buf; omega
          have : 4 ≤
              2 ^ P.H_buf := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hH_ge)
          exact_mod_cast (by omega : 0 < 2 ^ P.H_buf - 1)
        rw [Nat.cast_mul]
        unfold log2
        rw [Real.log_mul hZ_posR.ne' h2H_gt1.ne', add_div]
      simp_rw [hsig_id]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hconst_k : ∑ _ℓ : Fin P.lSig, (P.kPow : ℝ) = (P.lSig : ℝ) * (P.kPow : ℝ) := by simp
      rw [hconst_k, hsig.2.2, hbuf_id, hbuf.2.2.2, hlogN]
      dsimp [dS_type, dB_type, kl_sig, kl_buf, r_type]
      ring
    rw [hcard_ratio]
    have hmul_all := mul_le_mul hprod_sig_lb hbuf_div (by positivity) (by positivity)
    have hlhs_eq :
        (((k.1 + 1 : ℝ) ^ (-((M.size : ℝ) * (P.lSig : ℝ) * (P.q : ℝ)))) *
          (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) *
            (∑ ℓ : Fin P.lSig, (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ))))) *
        (((k.1 + 1 : ℝ) ^ (-((M.size : ℝ) * (P.N_buf : ℝ)))) *
          (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (shannonEntropy tBuf₀ - log2 (P.N_buf : ℝ)))) =
        ((k.1 + 1 : ℝ) ^ (-C_dim)) *
          (2 : ℝ) ^ (-((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) := by
      have hk_pow : ((k.1 + 1 : ℝ) ^ (-((M.size : ℝ) * (P.lSig : ℝ) * (P.q : ℝ)))) *
          ((k.1 + 1 : ℝ) ^ (-((M.size : ℝ) * (P.N_buf : ℝ)))) = (k.1 + 1 : ℝ) ^ (-C_dim) := by
        rw [← Real.rpow_add (by positivity)]
        congr 1; dsimp [C_dim]; ring
      have h2_pow : (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) *
            (∑ ℓ : Fin P.lSig, (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ)))) *
          (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (shannonEntropy tBuf₀ - log2 (P.N_buf : ℝ))) =
          (2 : ℝ) ^ (-((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) := by
        rw [← Real.rpow_add zero_lt_two, ← mul_add, hgibbs_sum_id]
        congr 1; ring
      calc
        _ = (((k.1 + 1 : ℝ) ^ (-((M.size : ℝ) * (P.lSig : ℝ) * (P.q : ℝ)))) *
              ((k.1 + 1 : ℝ) ^ (-((M.size : ℝ) * (P.N_buf : ℝ))))) *
            ((2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) *
              (∑ ℓ : Fin P.lSig, (shannonEntropy (tSig₀ ℓ) - (P.kPow : ℝ)))) *
              (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) *
                (shannonEntropy tBuf₀ - log2 (P.N_buf : ℝ)))) := by ring
        _ = _ := by rw [hk_pow, h2_pow]
    linarith
  -- Bound `log2 (K_J L b D hD0.le) / b.1`:
  have hlog_sqrt : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ 2 * Real.sqrt x := fun x hx => by
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    have h1 := Real.log_le_sub_one_of_pos hsq_pos
    have hlog2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      conv_lhs => rw [← Real.sq_sqrt (by linarith : 0 ≤ x), Real.log_pow]
      ring
    linarith
  have hK_upper : (K_J L b D hD0.le : ℝ) ≤
      ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) * (k.1 + 1 : ℝ) ^ C_dim *
        (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) := by
    have hceil_le : (K : ℝ) ≤
        ((Real.log (((L.X ^ b.1 : ℕ) : ℝ)) + 1) / ((B₀.card : ℝ) / ((L.X ^ b.1 : ℕ) : ℝ))) + 1 := by
      have hc := Nat.ceil_lt_add_one (div_nonneg (add_nonneg
        (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.one_le_pow b.1 L.X L.hX))) zero_le_one)
        (div_nonneg (Nat.cast_nonneg _) (by positivity)))
      have hc_le : (K : ℝ) ≤ (Nat.ceil ((Real.log (((L.X ^ b.1 : ℕ) : ℝ)) + 1) /
          ((B₀.card : ℝ) / ((L.X ^ b.1 : ℕ) : ℝ))) : ℝ) := by exact_mod_cast hKle
      linarith
    have hlog_X : Real.log (((L.X ^ b.1 : ℕ) : ℝ)) = (b.1 : ℝ) * Real.log (L.X : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    have hdiv_le : (Real.log (((L.X ^ b.1 : ℕ) : ℝ)) + 1) /
        ((B₀.card : ℝ) / ((L.X ^ b.1 : ℕ) : ℝ)) + 1 ≤
        ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) * (k.1 + 1 : ℝ) ^ C_dim *
          (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) := by
      have hl_pos : 0 < ((k.1 + 1 : ℝ) ^ (-C_dim)) *
          (2 : ℝ) ^ (-((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) := by positivity
      have hnum_nn : 0 ≤ (b.1 : ℝ) * Real.log (L.X : ℝ) + 1 :=
        add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast L.hX)))
          zero_le_one
      have hinv_eq : (((k.1 + 1 : ℝ) ^ (-C_dim)) *
          (2 : ℝ) ^ (-((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)))⁻¹ =
          (k.1 + 1 : ℝ) ^ C_dim *
            (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) := by
        rw [mul_inv, Real.rpow_neg (by positivity), inv_inv]
        congr 1
        rw [show -((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf) =
          -(((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) from by ring,
          Real.rpow_neg zero_le_two, inv_inv]
      have h1 : ((b.1 : ℝ) * Real.log (L.X : ℝ) + 1) / ((B₀.card : ℝ) / ((L.X ^ b.1 : ℕ) : ℝ)) ≤
          ((b.1 : ℝ) * Real.log (L.X : ℝ) + 1) * (k.1 + 1 : ℝ) ^ C_dim *
            (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) := by
        rw [div_eq_mul_inv]
        calc
          _ ≤ ((b.1 : ℝ) * Real.log (L.X : ℝ) + 1) *
              (((k.1 + 1 : ℝ) ^ (-C_dim)) *
                (2 : ℝ) ^ (-((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)))⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hl_pos hratio_lb) hnum_nn
          _ = _ := by rw [hinv_eq, mul_assoc]
      have hprod_ge1 : 1 ≤ (k.1 + 1 : ℝ) ^ C_dim *
          (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) := by
        have h1_c : 1 ≤ (k.1 + 1 : ℝ) ^ C_dim :=
          Real.one_le_rpow (by linarith [show (0 : ℝ) ≤ k.1 from Nat.cast_nonneg _]) (by positivity)
        have h2_c : 1 ≤ (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) := by
          have hkl_nn : 0 ≤ kl_sig + kl_buf := add_nonneg
            (Finset.sum_nonneg (fun ℓ _ => klDiv_nonneg (htSig₀_prob ℓ) (hsig.1 ℓ).1))
            (klDiv_nonneg htBuf₀_prob hbuf.1)
          exact Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
        nlinarith
      rw [hlog_X]
      linarith
    exact le_trans hKJ_le (le_trans hceil_le hdiv_le)
  have hb_posR : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
  have hRJ_le_b : R_J L D hD0.le ≤ log2 (K_J L b D hD0.le : ℝ) / (b.1 : ℝ) := by
    have hbdd : BddBelow (Set.range (fun b' : ℕ+ => log2 (K_J L b' D hD0.le : ℝ) / (b'.1 : ℝ))) :=
      ⟨0, by rintro _ ⟨b', rfl⟩; exact div_nonneg (log2_nonneg
        (by exact_mod_cast K_J_ge_one L b' D hD0.le)) (Nat.cast_nonneg _)⟩
    exact ciInf_le hbdd b
  have hKJ_pos : (0 : ℝ) < (K_J L b D hD0.le : ℝ) := by exact_mod_cast K_J_ge_one L b D hD0.le
  have hlogK_le : log2 (K_J L b D hD0.le : ℝ) ≤
      ((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf) +
        (Real.log ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) + C_dim * Real.log (k.1 + 1 : ℝ)) /
          Real.log 2 := by
    have h1 := log2_le_log2 hKJ_pos hK_upper
    have hpos1 : 0 < (b.1 : ℝ) * Real.log (L.X : ℝ) + 2 := by
      have hLX_ge1 : (1 : ℝ) ≤ (L.X : ℝ) := by exact_mod_cast L.hX
      linarith [mul_nonneg hb_posR.le (Real.log_nonneg hLX_ge1)]
    have hpos2 : 0 < (k.1 + 1 : ℝ) ^ C_dim := Real.rpow_pos_of_pos (by positivity) _
    have hpos3 : 0 < (2 : ℝ) ^ (((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf)) :=
      Real.rpow_pos_of_pos zero_lt_two _
    unfold log2 at h1 ⊢
    rw [Real.log_mul (mul_pos hpos1 hpos2).ne' hpos3.ne', Real.log_mul hpos1.ne' hpos2.ne',
      Real.log_rpow (by positivity : (0 : ℝ) < k.1 + 1), Real.log_rpow zero_lt_two] at h1
    have hrew : (Real.log ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) + C_dim * Real.log (k.1 + 1 : ℝ) +
        ((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf) * Real.log 2) / Real.log 2 =
        ((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf) +
          (Real.log ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) + C_dim * Real.log (k.1 + 1 : ℝ)) /
            Real.log 2 := by
      field [log_two_pos.ne']
    linarith
  have hkm_div_le : ((k.1 * M.size : ℕ) : ℝ) / (b.1 : ℝ) ≤ (rt : ℝ) / r_lo + 1 / (b.1 : ℝ) := by
    have hk₂_gt : ((k.1 * M.size : ℕ) : ℝ) * (r_lo - (rt : ℝ)) / (rt : ℝ) - 1 < (k₂ : ℝ) := by
      have := Nat.lt_floor_add_one (((k.1 * M.size : ℕ) : ℝ) * (r_lo - (rt : ℝ)) / (rt : ℝ))
      linarith
    have hmul_lt : ((k.1 * M.size : ℕ) : ℝ) * r_lo < ((b.1 : ℝ) + 1) * (rt : ℝ) := by
      have hb_eq : (b.1 : ℝ) = ((k.1 * M.size : ℕ) : ℝ) + (k₂ : ℝ) := by dsimp [b]; push_cast; rfl
      have h1 : ((k.1 * M.size : ℕ) : ℝ) * (r_lo - (rt : ℝ)) - (rt : ℝ) < (k₂ : ℝ) * (rt : ℝ) := by
        have hlt := mul_lt_mul_of_pos_right hk₂_gt hrt_pos
        rw [sub_mul, div_mul_cancel₀ _ hrt_pos.ne'] at hlt
        linarith
      rw [hb_eq]; linarith
    have h1 : ((k.1 * M.size : ℕ) : ℝ) / (b.1 : ℝ) ≤ ((b.1 : ℝ) + 1) / (b.1 : ℝ) *
        ((rt : ℝ) / r_lo) := by
      rw [div_le_iff₀ hb_posR]
      calc
        ((k.1 * M.size : ℕ) : ℝ) = (((k.1 * M.size : ℕ) : ℝ) * r_lo) / r_lo := by
          field_simp [hr_lo_pos.ne']
        _ ≤ (((b.1 : ℝ) + 1) * (rt : ℝ)) / r_lo :=
          div_le_div_of_nonneg_right hmul_lt.le hr_lo_pos.le
        _ = ((b.1 : ℝ) + 1) / (b.1 : ℝ) * ((rt : ℝ) / r_lo) * (b.1 : ℝ) := by
          field_simp [hb_posR.ne', hr_lo_pos.ne']
    have h2 : ((b.1 : ℝ) + 1) / (b.1 : ℝ) * ((rt : ℝ) / r_lo) =
        (rt : ℝ) / r_lo + (1 / (b.1 : ℝ)) * ((rt : ℝ) / r_lo) := by
      field [hb_posR.ne']
    have hrt_le1 : (rt : ℝ) / r_lo ≤ 1 := (div_le_one hr_lo_pos).mpr (by linarith)
    have h3 : (1 / (b.1 : ℝ)) * ((rt : ℝ) / r_lo) ≤ 1 / (b.1 : ℝ) :=
      mul_le_of_le_one_right (by positivity) hrt_le1
    linarith
  have hsqrt_b : C_log / Real.sqrt (b.1 : ℝ) ≤ δ_err / 2 := by
    have hb_ge_m1 : (m₁.1 : ℝ) ≤ (b.1 : ℝ) := by
      have hm1_le : m₁.1 ≤ b.1 := by
        dsimp [b, k]
        have hk1 : 1 ≤ k₁.1 := k₁.2
        have hM1 : 1 ≤ M.size := M.hSize
        nlinarith
      exact_mod_cast hm1_le
    have hm1_ge : (C_log / (δ_err / 2)) ^ 2 ≤ (m₁.1 : ℝ) := by
      dsimp [m₁, m₁_nat]; push_cast; linarith [Nat.le_ceil ((C_log / (δ_err / 2)) ^ 2)]
    have hsqrt_ge : C_log / (δ_err / 2) ≤ Real.sqrt (b.1 : ℝ) := by
      rw [← Real.sqrt_sq hClog_pos.le]
      exact Real.sqrt_le_sqrt (le_trans hm1_ge hb_ge_m1)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hb_posR)]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_ge (div_pos hδ (by norm_num)).le
    have heq : (δ_err / 2) * (C_log / (δ_err / 2)) = C_log := by field_simp [hδ.ne']
    linarith
  have hb_ge1 : (1 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt b.2
  have htail_err : (Real.log ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) +
      C_dim * Real.log (k.1 + 1 : ℝ)) / ((b.1 : ℝ) * Real.log 2) +
      (1 / (b.1 : ℝ)) * (r_type + kl_sig + kl_buf) ≤ δ_err / 2 := by
    have harg1 : 1 ≤ (b.1 : ℝ) * Real.log (L.X : ℝ) + 2 := by
      have hLX : (1 : ℝ) ≤ (L.X : ℝ) := by exact_mod_cast L.hX
      linarith [mul_nonneg hb_posR.le (Real.log_nonneg hLX)]
    have harg2 : 1 ≤ (k.1 + 1 : ℝ) := by linarith [show (0 : ℝ) ≤ k.1 from Nat.cast_nonneg _]
    have hlog1 := hlog_sqrt _ harg1
    have hlog2 := hlog_sqrt _ harg2
    have hsq1 : Real.sqrt ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) ≤
        Real.sqrt (b.1 : ℝ) * Real.sqrt (Real.log (L.X : ℝ) + 2) := by
      have hle : (b.1 : ℝ) * Real.log (L.X : ℝ) + 2 ≤
          (b.1 : ℝ) * (Real.log (L.X : ℝ) + 2) := by nlinarith
      calc
        _ ≤ Real.sqrt ((b.1 : ℝ) * (Real.log (L.X : ℝ) + 2)) := Real.sqrt_le_sqrt hle
        _ = Real.sqrt (b.1 : ℝ) * Real.sqrt (Real.log (L.X : ℝ) + 2) :=
          Real.sqrt_mul hb_posR.le _
    have hsq2 : Real.sqrt (k.1 + 1 : ℝ) ≤ Real.sqrt (b.1 : ℝ) * 2 := by
      have hk_le_b : (k.1 + 1 : ℝ) ≤ 4 * (b.1 : ℝ) := by
        have hk_le : k.1 ≤ b.1 := by dsimp [b]; nlinarith [M.hSize]
        have hk_leR : (k.1 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast hk_le
        linarith
      calc
        _ ≤ Real.sqrt (4 * (b.1 : ℝ)) := Real.sqrt_le_sqrt hk_le_b
        _ = Real.sqrt (2 ^ 2 * (b.1 : ℝ)) := by norm_num
        _ = 2 * Real.sqrt (b.1 : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt (b.1 : ℝ) * 2 := by ring
    have hb_eq_sq : (b.1 : ℝ) = Real.sqrt (b.1 : ℝ) * Real.sqrt (b.1 : ℝ) :=
      (Real.mul_self_sqrt hb_posR.le).symm
    have hsqrt_pos : 0 < Real.sqrt (b.1 : ℝ) := Real.sqrt_pos.mpr hb_posR
    have hsqrt_ge1 : 1 ≤ Real.sqrt (b.1 : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hb_ge1
    have hkl_nn : 0 ≤ kl_sig + kl_buf := add_nonneg
      (Finset.sum_nonneg (fun ℓ _ => klDiv_nonneg (htSig₀_prob ℓ) (hsig.1 ℓ).1))
      (klDiv_nonneg htBuf₀_prob hbuf.1)
    have hr_nn : 0 ≤ r_type + kl_sig + kl_buf := by linarith
    have hterm1_le : (Real.log ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) +
        C_dim * Real.log (k.1 + 1 : ℝ)) / ((b.1 : ℝ) * Real.log 2) ≤
        (2 * (Real.sqrt (Real.log (L.X : ℝ) + 2) + 2 * C_dim + 2) / Real.log 2) /
          Real.sqrt (b.1 : ℝ) := by
      have hC_nn : 0 ≤ C_dim := by positivity
      have hnum : Real.log ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) +
          C_dim * Real.log (k.1 + 1 : ℝ) ≤
          2 * (Real.sqrt (Real.log (L.X : ℝ) + 2) + 2 * C_dim + 2) * Real.sqrt (b.1 : ℝ) := by
        calc
          _ ≤ 2 * (Real.sqrt (b.1 : ℝ) * Real.sqrt (Real.log (L.X : ℝ) + 2)) +
              C_dim * (2 * (Real.sqrt (b.1 : ℝ) * 2)) := by
                have hc1 := mul_le_mul_of_nonneg_left hsq1 (by norm_num : (0 : ℝ) ≤ 2)
                have hc2 := mul_le_mul_of_nonneg_left hsq2 (by norm_num : (0 : ℝ) ≤ 2)
                linarith [mul_le_mul_of_nonneg_left (le_trans hlog2 hc2) hC_nn]
          _ = 2 * (Real.sqrt (Real.log (L.X : ℝ) + 2) + 2 * C_dim) * Real.sqrt (b.1 : ℝ) := by ring
          _ ≤ _ := by nlinarith [hsqrt_pos]
      calc
        (Real.log ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) + C_dim * Real.log (k.1 + 1 : ℝ)) /
            ((b.1 : ℝ) * Real.log 2)
            ≤ (2 * (Real.sqrt (Real.log (L.X : ℝ) + 2) + 2 * C_dim + 2) * Real.sqrt (b.1 : ℝ)) /
                (Real.sqrt (b.1 : ℝ) * Real.sqrt (b.1 : ℝ) * Real.log 2) := by
              rw [← hb_eq_sq]
              exact div_le_div_of_nonneg_right hnum (mul_pos hb_posR log_two_pos).le
        _ = (2 * (Real.sqrt (Real.log (L.X : ℝ) + 2) + 2 * C_dim + 2) / Real.log 2) /
              Real.sqrt (b.1 : ℝ) := by
            field_simp [hsqrt_pos.ne', log_two_pos.ne']
    have hterm2_le : (1 / (b.1 : ℝ)) * (r_type + kl_sig + kl_buf) ≤
        (r_type + kl_sig + kl_buf + 2) / Real.sqrt (b.1 : ℝ) := by
      have hsqrt_le_b : Real.sqrt (b.1 : ℝ) ≤ (b.1 : ℝ) := by
        calc
          Real.sqrt (b.1 : ℝ) = 1 * Real.sqrt (b.1 : ℝ) := (one_mul _).symm
          _ ≤ Real.sqrt (b.1 : ℝ) * Real.sqrt (b.1 : ℝ) :=
            mul_le_mul_of_nonneg_right hsqrt_ge1 hsqrt_pos.le
          _ = (b.1 : ℝ) := hb_eq_sq.symm
      calc
        (1 / (b.1 : ℝ)) * (r_type + kl_sig + kl_buf) = (r_type + kl_sig + kl_buf) / (b.1 : ℝ) := by
          ring
        _ ≤ (r_type + kl_sig + kl_buf + 2) / (b.1 : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hb_posR.le
        _ ≤ (r_type + kl_sig + kl_buf + 2) / Real.sqrt (b.1 : ℝ) :=
          div_le_div_of_nonneg_left (by linarith) hsqrt_pos hsqrt_le_b
    have hsum_le : (Real.log ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) +
        C_dim * Real.log (k.1 + 1 : ℝ)) / ((b.1 : ℝ) * Real.log 2) +
        (1 / (b.1 : ℝ)) * (r_type + kl_sig + kl_buf) ≤ C_log / Real.sqrt (b.1 : ℝ) := by
      dsimp [C_log]
      linarith [show ((2 * (Real.sqrt (Real.log (L.X : ℝ) + 2) + 2 * C_dim + 2) / Real.log 2 +
        (r_type + kl_sig + kl_buf + 2)) / Real.sqrt (b.1 : ℝ)) =
        (2 * (Real.sqrt (Real.log (L.X : ℝ) + 2) + 2 * C_dim + 2) / Real.log 2) /
          Real.sqrt (b.1 : ℝ) +
        (r_type + kl_sig + kl_buf + 2) / Real.sqrt (b.1 : ℝ) from by ring]
    exact le_trans hsum_le hsqrt_b
  have hfin : R_J L D hD0.le ≤ (rt : ℝ) + δ_err := by
    have h1 := div_le_div_of_nonneg_right hlogK_le hb_posR.le
    have hkl_nn : 0 ≤ kl_sig + kl_buf := add_nonneg
      (Finset.sum_nonneg (fun ℓ _ => klDiv_nonneg (htSig₀_prob ℓ) (hsig.1 ℓ).1))
      (klDiv_nonneg htBuf₀_prob hbuf.1)
    have hr_nn : 0 ≤ r_type + kl_sig + kl_buf := by linarith
    have hmul_le : (((k.1 * M.size : ℕ) : ℝ) / (b.1 : ℝ)) * (r_type + kl_sig + kl_buf) ≤
        ((rt : ℝ) / r_lo) * (r_type + kl_sig + kl_buf) +
          (1 / (b.1 : ℝ)) * (r_type + kl_sig + kl_buf) := by
      calc
        _ ≤ ((rt : ℝ) / r_lo + 1 / (b.1 : ℝ)) * (r_type + kl_sig + kl_buf) :=
          mul_le_mul_of_nonneg_right hkm_div_le hr_nn
        _ = _ := by ring
    have hrew1 : (((k.1 * M.size : ℕ) : ℝ) * (r_type + kl_sig + kl_buf) +
        (Real.log ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) + C_dim * Real.log (k.1 + 1 : ℝ)) /
          Real.log 2) / (b.1 : ℝ) =
        (((k.1 * M.size : ℕ) : ℝ) / (b.1 : ℝ)) * (r_type + kl_sig + kl_buf) +
          (Real.log ((b.1 : ℝ) * Real.log (L.X : ℝ) + 2) + C_dim * Real.log (k.1 + 1 : ℝ)) /
            ((b.1 : ℝ) * Real.log 2) := by
      ring
    linarith
  exact hfin

/-! ### Soundness Module 6A: Entropy Splitting, Buffer Active/Passive Branches & Eq. (6.1) -/

private lemma entropy_split_subset_le {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {p : α → ℝ} (hp : IsProbDist p) (S : Finset α) :
    shannonEntropy p ≤
      1 + (∑ x ∈ S, p x) * log2 (S.card : ℝ) +
        (1 - ∑ x ∈ S, p x) * log2 (Fintype.card α : ℝ) := by
  have hN_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw_nn : 0 ≤ ∑ x ∈ S, p x := Finset.sum_nonneg (fun x _ => hp.1 x)
  have hw_le1 : ∑ x ∈ S, p x ≤ 1 := by
    calc
      ∑ x ∈ S, p x ≤ ∑ x : α, p x := Finset.sum_le_univ_sum_of_nonneg hp.1
      _ = 1 := hp.2
  have hcomp_sum : ∑ x ∈ Sᶜ, p x = 1 - ∑ x ∈ S, p x := by
    have hs := Finset.sum_add_sum_compl S p
    rw [hp.2] at hs
    linarith
  by_cases hS : S.card = 0
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    subst hSe
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero, sub_zero,
      one_mul]
    linarith [shannonEntropy_le_log2_card hp]
  · by_cases hSc : Sᶜ.card = 0
    · have hSce : Sᶜ = ∅ := Finset.card_eq_zero.mp hSc
      have hSu : S = Finset.univ := Finset.compl_eq_empty_iff.mp hSce
      subst hSu
      simp only [hp.2, one_mul, Finset.card_univ, sub_self, zero_mul, add_zero]
      linarith [shannonEntropy_le_log2_card hp]
    · have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
      have hSc_pos : (0 : ℝ) < (Sᶜ.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hSc)
      let u : α → ℝ := fun x =>
        if x ∈ S then (1 / 2 : ℝ) / (S.card : ℝ) else (1 / 2 : ℝ) / (Sᶜ.card : ℝ)
      have hu : IsProbDist u := by
        refine ⟨fun x => by dsimp [u]; split_ifs <;> positivity, ?_⟩
        rw [← Finset.sum_add_sum_compl S u]
        have h1 : ∑ x ∈ S, u x = 1 / 2 := by
          have hc : ∀ x ∈ S, u x = (1 / 2 : ℝ) / (S.card : ℝ) := fun x hx => by simp [u, hx]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
          field_simp [hS_pos.ne']
        have h2 : ∑ x ∈ Sᶜ, u x = 1 / 2 := by
          have hc : ∀ x ∈ Sᶜ, u x = (1 / 2 : ℝ) / (Sᶜ.card : ℝ) := fun x hx => by
            have hnotin : x ∉ S := (Finset.mem_compl.mp hx)
            simp [u, hnotin]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
          field_simp [hSc_pos.ne']
        linarith
      have hu_pos : ∀ x : α, 0 < u x := fun x => by dsimp [u]; split_ifs <;> positivity
      have hkl := klDiv_nonneg hp hu (fun x _ => hu_pos x)
      unfold klDiv shannonEntropy at hkl ⊢
      have hlog_uS : ∀ x ∈ S, log2 (u x) = -1 - log2 (S.card : ℝ) := fun x hx => by
        dsimp [u]; simp only [hx, ↓reduceIte]
        unfold log2
        rw [Real.log_div (by norm_num) hS_pos.ne', one_div, Real.log_inv]
        rw [sub_div, neg_div, div_self log_two_pos.ne']
      have hlog_uSc : ∀ x ∈ Sᶜ, log2 (u x) = -1 - log2 (Sᶜ.card : ℝ) := fun x hx => by
        have hnotin : x ∉ S := Finset.mem_compl.mp hx
        dsimp [u]; simp only [hnotin, ↓reduceIte]
        unfold log2
        have hrew : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
        rw [Real.log_div (by norm_num) hSc_pos.ne', hrew]
        field [log_two_pos.ne']
      have hpt : ∀ x : α, (if p x = 0 then (0 : ℝ) else p x * log2 (p x / u x)) =
          (if p x = 0 then 0 else p x * log2 (p x)) - p x * log2 (u x) := by
        intro x
        by_cases hx : p x = 0
        · simp [hx]
        · simp only [hx, ↓reduceIte]
          have hpx_pos : 0 < p x := lt_of_le_of_ne (hp.1 x) (Ne.symm hx)
          unfold log2
          rw [Real.log_div hpx_pos.ne' (hu_pos x).ne', sub_div]
          ring
      have hsum_u : ∑ x : α, p x * log2 (u x) =
          -(1 : ℝ) - (∑ x ∈ S, p x) * log2 (S.card : ℝ) -
            (1 - ∑ x ∈ S, p x) * log2 (Sᶜ.card : ℝ) := by
        rw [← Finset.sum_add_sum_compl S (fun x => p x * log2 (u x))]
        have h1 : ∑ x ∈ S, p x * log2 (u x) =
            (∑ x ∈ S, p x) * (-1 - log2 (S.card : ℝ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x hx => by rw [hlog_uS x hx])
        have h2 : ∑ x ∈ Sᶜ, p x * log2 (u x) =
            (1 - ∑ x ∈ S, p x) * (-1 - log2 (Sᶜ.card : ℝ)) := by
          rw [← hcomp_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x hx => by rw [hlog_uSc x hx])
        rw [h1, h2]; ring
      have hkl_rew : ∑ x : α, (if p x = 0 then (0 : ℝ) else p x * log2 (p x / u x)) =
          (∑ x : α, if p x = 0 then 0 else p x * log2 (p x)) - ∑ x : α, p x * log2 (u x) := by
        simp_rw [hpt, Finset.sum_sub_distrib]
      have hSc_le : log2 (Sᶜ.card : ℝ) ≤ log2 (Fintype.card α : ℝ) := by
        refine log2_le_log2 hSc_pos ?_
        exact_mod_cast (Finset.card_le_univ Sᶜ).trans_eq (Finset.card_univ)
      have h1mw_nn : 0 ≤ 1 - ∑ x ∈ S, p x := sub_nonneg.mpr hw_le1
      have hmul_le : (1 - ∑ x ∈ S, p x) * log2 (Sᶜ.card : ℝ) ≤
          (1 - ∑ x ∈ S, p x) * log2 (Fintype.card α : ℝ) :=
        mul_le_mul_of_nonneg_left hSc_le h1mw_nn
      linarith

/-- Buffer Bayes loss `b_p = min_a E_p bufCostQ(y, a)`. -/
noncomputable def bufBayesLoss (P : CompilerParams) (p : Fin P.N_buf → ℝ) : ℝ :=
  Finset.univ.inf' (fin_univ_nonempty P.N_buf_bounds.1) (fun a : Fin P.N_buf =>
    ∑ y : Fin P.N_buf, p y * (bufCostQ P y a : ℝ))

/-- Main-question supremum `g_main(p_main)` in unscaled units. -/
noncomputable def mainG (T : PermTest) (P : CompilerParams) (p_main : Fin P.M0 → ℝ) : ℝ :=
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
  Finset.univ.sup' (fin_univ_nonempty (by positivity : 0 < P.M0 * P.M0 + P.M0 ^ P.q))
    (fun qIdx => mainBayesLoss T P qIdx p_main)

lemma mainG_bounds (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length)
    {p_main : Fin P.M0 → ℝ} (hp : IsProbDist p_main) :
    0 ≤ mainG T P p_main ∧ mainG T P p_main ≤ 2 * (P.B : ℝ) := by
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
  unfold mainG
  constructor
  · let q0 : Fin (P.M0 * P.M0 + P.M0 ^ P.q) := ⟨0, by positivity⟩
    refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ q0))
    refine Finset.le_inf' _ _ (fun aMain _ => Finset.sum_nonneg (fun m _ => ?_))
    exact mul_nonneg (hp.1 m) (by exact_mod_cast (mainQuestionCostQ_bounds_and_zero T P hm hn hr
      m.1 q0.1).1 aMain |>.1)
  · refine Finset.sup'_le _ _ (fun qIdx _ => ?_)
    have hact_le : ∀ m : Fin P.M0, ∃ aM : Fin P.q,
        (mainQuestionCostQ T P m.1 qIdx.1 aM.1 : ℝ) ≤ 2 * (P.B : ℝ) := fun m => by
      obtain ⟨aM, haM⟩ := (mainQuestionCostQ_bounds_and_zero T P hm hn hr m.1 qIdx.1).2
      exact ⟨aM, by rw [haM]; norm_num; exact Nat.cast_nonneg _⟩
    by_cases hq_lt : qIdx.1 < P.M0 * P.M0
    · let m1 : Fin P.M0 := ⟨qIdx.1 / P.M0, Nat.div_lt_of_lt_mul hq_lt⟩
      let m2 : Fin P.M0 := ⟨qIdx.1 % P.M0, Nat.mod_lt _ hM0_pos⟩
      by_cases hcond : m1.1 ≠ m2.1 ∧ ∀ r : Fin 4, mainRaw P m1.1 r = mainRaw P m2.1 r
      · let H : ℝ := (pairHeightQ P m1.1 m2.1 : ℝ)
        have hH_le : H ≤ 2 * (P.B : ℝ) := by
          have hb := (pairHeightQ_bounds P m1.1 m2.1).2
          exact_mod_cast hb.le
        have hH_nn : 0 ≤ H := by
          exact_mod_cast (pairHeightQ_bounds P m1.1 m2.1).1
        have hm_ne : m1 ≠ m2 := fun h => hcond.1 (congrArg Fin.val h)
        have hsum_le1 : p_main m1 + p_main m2 ≤ 1 := by
          calc
            p_main m1 + p_main m2 = ∑ m ∈ ({m1, m2} : Finset (Fin P.M0)), p_main m := by
              rw [Finset.sum_pair hm_ne]
            _ ≤ ∑ m : Fin P.M0, p_main m := Finset.sum_le_univ_sum_of_nonneg hp.1
            _ = 1 := hp.2
        by_cases hp12 : p_main m1 ≤ p_main m2
        · refine le_trans (Finset.inf'_le _ (Finset.mem_univ ⟨0, hq_pos⟩)) ?_
          have hcost : ∀ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qIdx.1 0 : ℝ) =
              if m = m1 then 2 * H * p_main m1 else 0 := by
            intro m; unfold mainQuestionCostQ
            simp only [hq_lt, ↓reduceIte, hcond]
            by_cases hm : m = m1
            · subst hm; simp [m1, H]; ring
            · have hne : m.1 ≠ m1.1 := fun h => hm (Fin.ext h)
              simp [hne]
          simp_rw [hcost, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have h2p : 2 * p_main m1 ≤ 1 := by linarith
          calc
            2 * H * p_main m1 = H * (2 * p_main m1) := by ring
            _ ≤ H * 1 := mul_le_mul_of_nonneg_left h2p hH_nn
            _ = H := mul_one _
            _ ≤ 2 * (P.B : ℝ) := hH_le
        · let a1 : Fin P.q := ⟨1, lt_of_lt_of_le (by norm_num) P.q_ge_32⟩
          refine le_trans (Finset.inf'_le _ (Finset.mem_univ a1)) ?_
          have hcost : ∀ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qIdx.1 a1.1 : ℝ) =
              if m = m2 then 2 * H * p_main m2 else 0 := by
            intro m; unfold mainQuestionCostQ
            simp only [hq_lt, ↓reduceIte, hcond]
            by_cases hm : m = m2
            · subst hm
              have ha1p : 0 < a1.1 := by dsimp [a1]; omega
              simp [m2, H, ha1p]; ring
            · have hne : m.1 ≠ m2.1 := fun h => hm (Fin.ext h)
              have ha10 : a1.1 ≠ 0 := by dsimp [a1]; omega
              simp [ha10, hne]
          simp_rw [hcost, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have h2p : 2 * p_main m2 ≤ 1 := by linarith
          calc
            2 * H * p_main m2 = H * (2 * p_main m2) := by ring
            _ ≤ H * 1 := mul_le_mul_of_nonneg_left h2p hH_nn
            _ = H := mul_one _
            _ ≤ 2 * (P.B : ℝ) := hH_le
      · refine le_trans (Finset.inf'_le _ (Finset.mem_univ ⟨0, hq_pos⟩)) ?_
        have hzero : ∑ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qIdx.1 0 : ℝ) = 0 := by
          refine Finset.sum_eq_zero (fun m _ => ?_)
          unfold mainQuestionCostQ
          simp [hq_lt, hcond]
        rw [hzero]; positivity
    · let xs : Fin P.q → Fin P.M0 := natToTuple hM0_pos P.q (qIdx.1 - P.M0 * P.M0)
      by_cases hval : isValidProbe P xs = true
      · have htag : ∀ r1 r2 : Fin P.q, mainTag P (xs r1).1 = mainTag P (xs r2).1 → r1 = r2 := by
          have h1 := hval; unfold isValidProbe at h1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1
        have xs_inj : Function.Injective xs := fun r1 r2 heq =>
          htag r1 r2 (congrArg (fun m => mainTag P m.1) heq)
        obtain ⟨r_min, _, hr_min⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty hq_pos)
          (fun r => p_main (xs r))
        refine le_trans (Finset.inf'_le _ (Finset.mem_univ r_min)) ?_
        let H : ℝ := (probeHeightQ T P xs : ℝ)
        have hprobe := probeHeightQ_bounds T P hm hn hr xs
        have hH_nn : 0 ≤ H := by exact_mod_cast hprobe.1.le
        have hH_le : H ≤ 2 * (P.B : ℝ) := by exact_mod_cast hprobe.2.le
        have hcost : ∀ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qIdx.1 r_min.1 : ℝ) =
            if m = xs r_min then (P.q : ℝ) * H * p_main (xs r_min) else 0 := by
          intro m; unfold mainQuestionCostQ
          simp only [hq_lt, ↓reduceIte]
          change p_main m * ((if isValidProbe P xs then
            if hact : r_min.1 < P.q then
              if (xs ⟨r_min.1, hact⟩).1 = m.1 then (P.q : ℚ) * probeHeightQ T P xs else 0
            else 0 else 0) : ℝ) = _
          simp only [hval, ↓reduceIte, r_min.2, Fin.eta]
          by_cases hm_eq : m = xs r_min
          · subst hm_eq; simp only [↓reduceIte, Rat.cast_mul, Rat.cast_natCast]; dsimp [H]; ring
          · have hne : (xs r_min).1 ≠ m.1 := fun h => hm_eq (Fin.ext h.symm)
            simp [hne]
        simp_rw [hcost, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hqp_le1 : (P.q : ℝ) * p_main (xs r_min) ≤ 1 := by
          calc
            (P.q : ℝ) * p_main (xs r_min) = ∑ _r : Fin P.q, p_main (xs r_min) := by simp
            _ ≤ ∑ r : Fin P.q, p_main (xs r) := Finset.sum_le_sum (fun r _ => by
                rw [hr_min]; exact Finset.inf'_le _ (Finset.mem_univ r))
            _ = ∑ m ∈ Finset.univ.image xs, p_main m :=
                (Finset.sum_image (fun r1 _ r2 _ h => xs_inj h)).symm
            _ ≤ ∑ m : Fin P.M0, p_main m := Finset.sum_le_univ_sum_of_nonneg hp.1
            _ = 1 := hp.2
        calc
          (P.q : ℝ) * H * p_main (xs r_min) = H * ((P.q : ℝ) * p_main (xs r_min)) := by ring
          _ ≤ H * 1 := mul_le_mul_of_nonneg_left hqp_le1 hH_nn
          _ = H := mul_one _
          _ ≤ 2 * (P.B : ℝ) := hH_le
      · refine le_trans (Finset.inf'_le _ (Finset.mem_univ ⟨0, hq_pos⟩)) ?_
        have hzero : ∑ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qIdx.1 0 : ℝ) = 0 := by
          refine Finset.sum_eq_zero (fun m _ => ?_)
          unfold mainQuestionCostQ
          simp only [hq_lt, ↓reduceIte]
          change p_main m * ((if isValidProbe P xs then _ else 0) : ℝ) = 0
          simp [hval]
        rw [hzero]; positivity

private lemma bufBayesLoss_concave {P : CompilerParams} {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : IsProbDist w) (ps : ι → Fin P.N_buf → ℝ) :
    ∑ i : ι, w i * bufBayesLoss P (ps i) ≤
      bufBayesLoss P (fun y => ∑ i : ι, w i * ps i y) := by
  unfold bufBayesLoss
  obtain ⟨aStar, _, haStar⟩ := Finset.exists_mem_eq_inf'
    (fin_univ_nonempty P.N_buf_bounds.1)
    (fun a : Fin P.N_buf => ∑ y : Fin P.N_buf, (∑ i : ι, w i * ps i y) * (bufCostQ P y a : ℝ))
  rw [haStar]
  calc
    ∑ i : ι, w i * Finset.univ.inf' (fin_univ_nonempty P.N_buf_bounds.1)
        (fun a => ∑ y : Fin P.N_buf, ps i y * (bufCostQ P y a : ℝ))
        ≤ ∑ i : ι, w i * (∑ y : Fin P.N_buf, ps i y * (bufCostQ P y aStar : ℝ)) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
            (Finset.inf'_le _ (Finset.mem_univ aStar)) (hw.1 i))
    _ = ∑ y : Fin P.N_buf, (∑ i : ι, w i * ps i y) * (bufCostQ P y aStar : ℝ) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun i _ => by ring))

/-! ### Module 6A (cont.): Buffer Active/Passive Branches & Eq. (6.1) -/

lemma log2_two_pow (n : ℕ) : log2 ((2 ^ n : ℕ) : ℝ) = (n : ℝ) := by
  unfold log2
  push_cast
  rw [Real.log_pow, mul_div_cancel_right₀ _ log_two_pos.ne']

lemma log2_mul_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x * y) = log2 x + log2 y := by
  unfold log2
  rw [Real.log_mul hx.ne' hy.ne', add_div]

private lemma log2_div_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x / y) = log2 x - log2 y := by
  unfold log2
  rw [Real.log_div hx.ne' hy.ne', sub_div]

lemma shannonEntropy_equiv_invariant {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : β → ℝ) :
    shannonEntropy (fun a => p (e a)) = shannonEntropy p := by
  unfold shannonEntropy
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma log2_Z_num_sub_Sa (P : CompilerParams) :
    0 < log2 (P.Z_num : ℝ) - (P.Sa : ℝ) ∧ log2 (P.Z_num : ℝ) - (P.Sa : ℝ) < 1 := by
  have hZ := P.Z_num_bounds
  have h1 : (2 ^ P.Sa : ℝ) < (P.Z_num : ℝ) := by exact_mod_cast hZ.1
  have h2 : (P.Z_num : ℝ) < (2 ^ (1 + P.Sa) : ℝ) := by exact_mod_cast hZ.2
  have hlt1 : log2 ((2 ^ P.Sa : ℕ) : ℝ) < log2 (P.Z_num : ℝ) := by
    refine log2_lt_log2 (by positivity) ?_
    exact_mod_cast hZ.1
  have hlt2 : log2 (P.Z_num : ℝ) < log2 ((2 ^ (1 + P.Sa) : ℕ) : ℝ) := by
    refine log2_lt_log2 (Nat.cast_pos.mpr (lt_trans (by positivity) hZ.1)) ?_
    exact_mod_cast hZ.2
  rw [log2_two_pow] at hlt1 hlt2
  push_cast at hlt2
  constructor <;> linarith

noncomputable def permTestCs (P : CompilerParams) : ℝ :=
  (P.lSig : ℝ) * (P.kPow : ℝ) - (log2 (P.Z_num : ℝ) - (P.Sa : ℝ))

noncomputable def permTestCmain (P : CompilerParams) : ℝ :=
  (P.B : ℝ) + permTestCs P

noncomputable def permTestCb (P : CompilerParams) : ℝ :=
  log2 (P.N_buf : ℝ) - log2 (gibbsBufZ P)

noncomputable def permTestLp (P : CompilerParams) (p : Fin P.N_buf → ℝ) : ℝ :=
  shannonEntropy p - log2 (gibbsBufZ P)

def permTestH0 (P : CompilerParams) : ℝ := (P.s0 : ℝ) / 8

noncomputable def permTestTheta (P : CompilerParams) (p : Fin P.N_buf → ℝ) : ℝ :=
  if bufBayesLoss P p ≤ (P.h : ℝ) then 1 else 0

noncomputable def permTestJp (P : CompilerParams) (p : Fin P.N_buf → ℝ) : ℝ :=
  (1 / 4 : ℝ) * (1 - permTestTheta P p) * (permTestCb P - permTestLp P p)

lemma permTestCmain_bounds (P : CompilerParams) :
    (P.B : ℝ) ≤ permTestCmain P ∧
    permTestCmain P ≤ 2 * (P.B : ℝ) ∧
    permTestCmain P + permTestCb P = (P.P0 : ℝ) := by
  have hZ := P.Z_num_bounds
  have hZa := log2_Z_num_sub_Sa P
  have hq : P.kPow ≤ P.q := (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  have hlk_le_Sa : P.lSig * P.kPow ≤ P.Sa := by
    unfold CompilerParams.Sa
    calc
      P.lSig * P.kPow = ∑ _ℓ ∈ Finset.range P.lSig, P.kPow := by simp
      _ ≤ ∑ ℓ ∈ Finset.range P.lSig, P.aSig ℓ := by
          refine Finset.sum_le_sum (fun ℓ _ => ?_)
          unfold CompilerParams.aSig CompilerParams.wSig
          have hw : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
          nlinarith
  have hSa_le_B : P.Sa ≤ P.B := by unfold CompilerParams.B; omega
  have hlk_le_SaR : (P.lSig : ℝ) * (P.kPow : ℝ) ≤ (P.Sa : ℝ) := by exact_mod_cast hlk_le_Sa
  have hSa_le_BR : (P.Sa : ℝ) ≤ (P.B : ℝ) := by exact_mod_cast hSa_le_B
  have h1_le_lk : 1 ≤ P.lSig * P.kPow := Nat.mul_pos P.lSig_pos (by omega : 0 < P.kPow)
  have h1_le_lkR : (1 : ℝ) ≤ (P.lSig : ℝ) * (P.kPow : ℝ) := by exact_mod_cast h1_le_lk
  have hCs_nn : 0 ≤ permTestCs P := by unfold permTestCs; linarith
  have hCs_le_B : permTestCs P ≤ (P.B : ℝ) := by unfold permTestCs; linarith
  have hbuf := permTest_gibbs_buf_prop P
  have hh_ge32 : 32 ≤ P.h := le_trans (by unfold CompilerParams.s0; omega) P.h_bounds.1
  have hH_buf_ge : 4 ≤ P.H_buf := by unfold CompilerParams.H_buf; omega
  have h2H_gt1 : 1 < 2 ^ P.H_buf :=
    lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hH_buf_ge)
  have hZ_pos : (0 : ℝ) < (P.Z_num : ℝ) := Nat.cast_pos.mpr (lt_trans (by positivity) hZ.1)
  have h2Hm1_pos : (0 : ℝ) < ((2 ^ P.H_buf - 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt h2H_gt1)
  have hN_eq : (P.N_buf : ℝ) = (P.Z_num : ℝ) * ((2 ^ P.H_buf - 1 : ℕ) : ℝ) := by
    unfold CompilerParams.N_buf; push_cast; rfl
  have hlogN : log2 (P.N_buf : ℝ) =
      log2 (P.Z_num : ℝ) + log2 ((2 ^ P.H_buf - 1 : ℕ) : ℝ) := by
    rw [hN_eq, log2_mul_pos hZ_pos h2Hm1_pos]
  have hCb_eq : permTestCb P = (P.h : ℝ) - 1 + (log2 (P.Z_num : ℝ) - (P.Sa : ℝ)) := by
    unfold permTestCb
    rw [hlogN, hbuf.2.2.2]
    ring
  have hP0_eq : (P.P0 : ℝ) = (P.B : ℝ) + (P.lSig : ℝ) * (P.kPow : ℝ) + (P.h : ℝ) - 1 := by
    unfold CompilerParams.P0 CompilerParams.P0_nat
    have hge1 : 1 ≤ P.B + P.lSig * P.kPow + P.h := by omega
    rw [Nat.cast_sub hge1]
    push_cast; ring
  refine ⟨by unfold permTestCmain; linarith, by unfold permTestCmain; linarith, ?_⟩
  unfold permTestCmain permTestCs
  rw [hCb_eq, hP0_eq]
  ring

private lemma permTestCb_bounds (P : CompilerParams) :
    (P.h : ℝ) - 1 < permTestCb P ∧ permTestCb P < (P.h : ℝ) := by
  have hZa := log2_Z_num_sub_Sa P
  have hbuf := permTest_gibbs_buf_prop P
  have hZ := P.Z_num_bounds
  have hh_ge32 : 32 ≤ P.h := le_trans (by unfold CompilerParams.s0; omega) P.h_bounds.1
  have hH_buf_ge : 4 ≤ P.H_buf := by unfold CompilerParams.H_buf; omega
  have h2H_gt1 : 1 < 2 ^ P.H_buf :=
    lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hH_buf_ge)
  have hZ_pos : (0 : ℝ) < (P.Z_num : ℝ) := Nat.cast_pos.mpr (lt_trans (by positivity) hZ.1)
  have h2Hm1_pos : (0 : ℝ) < ((2 ^ P.H_buf - 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt h2H_gt1)
  have hN_eq : (P.N_buf : ℝ) = (P.Z_num : ℝ) * ((2 ^ P.H_buf - 1 : ℕ) : ℝ) := by
    unfold CompilerParams.N_buf; push_cast; rfl
  have hCb_eq : permTestCb P = (P.h : ℝ) - 1 + (log2 (P.Z_num : ℝ) - (P.Sa : ℝ)) := by
    unfold permTestCb
    rw [hN_eq, log2_mul_pos hZ_pos h2Hm1_pos, hbuf.2.2.2]
    ring
  rw [hCb_eq]
  constructor <;> linarith

private lemma permTest_buf_branches (P : CompilerParams)
    {p : Fin P.N_buf → ℝ} (hp : IsProbDist p)
    {g_val : ℝ} (hg0 : 0 ≤ g_val) (hg1 : g_val ≤ 2 * (P.B : ℝ)) :
    permTestLp P p ≤ bufBayesLoss P p ∧
    permTestLp P p ≤ permTestCb P ∧
    permTestCmain P + permTestCb P = (P.P0 : ℝ) ∧
    permTestLp P p + permTestCmain P +
      permTestTheta P p * (g_val - permTestCmain P) +
      (1 - permTestTheta P p) * permTestH0 P + permTestJp P p ≤
        g_val + bufBayesLoss P p ∧
    permTestLp P p + permTestCmain P +
      permTestTheta P p * (g_val - permTestCmain P) +
      permTestTheta P p * permTestH0 P + permTestJp P p ≤ (P.P0 : ℝ) := by
  have hN := P.N_buf_bounds
  have hN_pos : 0 < P.N_buf := hN.1
  have hN0_lt : P.N0 < P.N_buf := hN.2.1
  have hN0_pos : 0 < P.N0 := by
    have hZ_lt := hN.2.2
    unfold CompilerParams.N0; omega
  obtain ⟨aStar, _, haStar⟩ := Finset.exists_mem_eq_inf'
    (fin_univ_nonempty hN_pos)
    (fun a : Fin P.N_buf => ∑ y : Fin P.N_buf, p y * (bufCostQ P y a : ℝ))
  have hb_eq : bufBayesLoss P p = ∑ y : Fin P.N_buf, p y * (bufCostQ P y aStar : ℝ) := haStar
  let shiftE : Fin P.N_buf ≃ Fin P.N_buf :=
    { toFun := fun y => ⟨(y.1 + P.N_buf - aStar.1) % P.N_buf, Nat.mod_lt _ hN_pos⟩
      invFun := fun z => ⟨(z.1 + aStar.1) % P.N_buf, Nat.mod_lt _ hN_pos⟩
      left_inv := fun y => by
        ext
        have h1 : (y.1 + P.N_buf - aStar.1) % P.N_buf + aStar.1 ≡
            (y.1 + P.N_buf - aStar.1) + aStar.1 [MOD P.N_buf] :=
          Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
        have h2 : y.1 + P.N_buf - aStar.1 + aStar.1 = y.1 + P.N_buf := by omega
        rw [h2] at h1
        simpa [Nat.ModEq, Nat.add_mod_right, Nat.mod_eq_of_lt y.2] using h1
      right_inv := fun z => by
        ext
        have h1 : (z.1 + aStar.1) % P.N_buf + P.N_buf - aStar.1 ≡
            z.1 + aStar.1 + P.N_buf - aStar.1 [MOD P.N_buf] := by
          have hz1 := (z.1 + aStar.1) % P.N_buf
          have ha_le1 : aStar.1 ≤ (z.1 + aStar.1) % P.N_buf + P.N_buf := by omega
          have ha_le2 : aStar.1 ≤ z.1 + aStar.1 + P.N_buf := by omega
          rw [Nat.modEq_iff_dvd]
          have hsub : (((z.1 + aStar.1) % P.N_buf + P.N_buf - aStar.1 : ℕ) : ℤ) -
              ((z.1 + aStar.1 + P.N_buf - aStar.1 : ℕ) : ℤ) =
              (((z.1 + aStar.1) % P.N_buf : ℕ) : ℤ) - ((z.1 + aStar.1 : ℕ) : ℤ) := by
            omega
          rw [hsub]
          exact Nat.modEq_iff_dvd.mp (Nat.mod_modEq _ _)
        have h2 : z.1 + aStar.1 + P.N_buf - aStar.1 = z.1 + P.N_buf := by omega
        rw [h2] at h1
        simpa [Nat.ModEq, Nat.add_mod_right, Nat.mod_eq_of_lt z.2] using h1 }
  let p_sh : Fin P.N_buf → ℝ := fun z => p (shiftE.symm z)
  have hp_sh : IsProbDist p_sh := by
    refine ⟨fun z => hp.1 _, ?_⟩
    exact (Fintype.sum_equiv shiftE.symm _ _ (fun _ => rfl)).trans hp.2
  have hH_sh : shannonEntropy p_sh = shannonEntropy p :=
    shannonEntropy_equiv_invariant shiftE.symm p
  have hcost_sh : ∀ y : Fin P.N_buf, bufCostQ P y aStar =
      bufCostQ P (shiftE y) ⟨0, hN_pos⟩ := by
    intro y
    unfold bufCostQ
    have h0 : ((shiftE y).1 + P.N_buf - 0) % P.N_buf = (shiftE y).1 := by
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (shiftE y).2]
    rw [h0]
    rfl
  have hsum_sh : ∑ y : Fin P.N_buf, p y * (bufCostQ P y aStar : ℝ) =
      ∑ z : Fin P.N_buf, p_sh z * gibbsBufCost P z := by
    refine (Fintype.sum_equiv shiftE _ _ (fun y => ?_))
    dsimp [p_sh, gibbsBufCost]
    rw [shiftE.symm_apply_apply, hcost_sh y]
  have hZ_sh : ∑ z : Fin P.N_buf, (2 : ℝ) ^ (-gibbsBufCost P z) = gibbsBufZ P := rfl
  have hkl := klDiv_gibbs_eq (gibbsBufCost P) hp_sh
  have hZ_pos_buf : 0 < gibbsBufZ P := by
    unfold gibbsBufZ
    exact Finset.sum_pos (fun _ _ => by positivity) (fin_univ_nonempty hN_pos)
  have hkl_nn : 0 ≤ klDiv p_sh (fun z => (2 : ℝ) ^ (-gibbsBufCost P z) /
      ∑ y : Fin P.N_buf, (2 : ℝ) ^ (-gibbsBufCost P y)) :=
    klDiv_nonneg hp_sh ⟨fun _ => by positivity, by
      rw [← finset_sum_div, div_self hZ_pos_buf.ne']⟩ (fun _ _ => by positivity)
  have hLp_le_bp : permTestLp P p ≤ bufBayesLoss P p := by
    unfold permTestLp
    rw [hb_eq, hsum_sh, ← hH_sh, ← hZ_sh]
    linarith
  have hLp_le_Cb : permTestLp P p ≤ permTestCb P := by
    unfold permTestLp permTestCb
    have hle := @shannonEntropy_le_log2_card _ _ ⟨⟨0, hN_pos⟩⟩ _ hp
    rw [Fintype.card_fin] at hle
    linarith
  have hCm := permTestCmain_bounds P
  have hCb := permTestCb_bounds P
  -- Subset splitting on zero-cost set `S_opt` for `aStar`
  let S_opt : Finset (Fin P.N_buf) :=
    Finset.univ.filter (fun y : Fin P.N_buf => (shiftE y).1 < P.N0)
  have hS_card : S_opt.card = P.N0 := by
    symm
    rw [← Fintype.card_fin P.N0]
    refine Finset.card_nbij'
      (fun a : Fin P.N0 => shiftE.symm ⟨a.1, lt_trans a.2 hN0_lt⟩)
      (fun y : Fin P.N_buf => if hy : (shiftE y).1 < P.N0 then ⟨(shiftE y).1, hy⟩
        else ⟨0, hN0_pos⟩) ?_ ?_ ?_ ?_
    · intro a _
      simp [S_opt, shiftE.apply_symm_apply, a.2]
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp [hy]
    · intro a _
      simp [shiftE.apply_symm_apply, a.2]
    · intro y hy
      have hy' : (shiftE y).1 < P.N0 := (Finset.mem_filter.mp hy).2
      simp [hy', shiftE.symm_apply_apply]
  have hb_mass : bufBayesLoss P p = (1 - ∑ y ∈ S_opt, p y) * (P.H_buf : ℝ) := by
    rw [hb_eq]
    have hpt : ∀ y : Fin P.N_buf, p y * (bufCostQ P y aStar : ℝ) =
        if y ∈ S_opt then 0 else p y * (P.H_buf : ℝ) := by
      intro y
      have hy_mem : y ∈ S_opt ↔ (shiftE y).1 < P.N0 := by simp [S_opt]
      unfold bufCostQ
      by_cases hy : (shiftE y).1 < P.N0
      · have hmem : y ∈ S_opt := hy_mem.mpr hy
        have hlt : (y.1 + P.N_buf - aStar.1) % P.N_buf < P.N0 := hy
        simp [hmem, hlt]
      · have hnot : y ∉ S_opt := fun h => hy (hy_mem.mp h)
        have hnlt : ¬ (y.1 + P.N_buf - aStar.1) % P.N_buf < P.N0 := hy
        simp [hnot, hnlt]
    rw [Finset.sum_congr rfl (fun y _ => hpt y)]
    rw [← Finset.sum_add_sum_compl S_opt (fun y => if y ∈ S_opt then 0 else p y * (P.H_buf : ℝ))]
    have h1 : ∑ y ∈ S_opt, (if y ∈ S_opt then (0 : ℝ) else p y * (P.H_buf : ℝ)) = 0 :=
      Finset.sum_eq_zero (fun y hy => by simp [hy])
    have h2 : ∑ y ∈ S_optᶜ, (if y ∈ S_opt then (0 : ℝ) else p y * (P.H_buf : ℝ)) =
        (∑ y ∈ S_optᶜ, p y) * (P.H_buf : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun y hy => by
        have hnot : y ∉ S_opt := Finset.mem_compl.mp hy
        simp [hnot])
    have hcompl : ∑ y ∈ S_optᶜ, p y = 1 - ∑ y ∈ S_opt, p y := by
      have h := Finset.sum_add_sum_compl S_opt p
      rw [hp.2] at h; linarith
    rw [h1, zero_add, h2, hcompl]
  have hs0_ge32 : 32 ≤ P.s0 := by unfold CompilerParams.s0; omega
  have hh_ge32 : 32 ≤ P.h := le_trans hs0_ge32 P.h_bounds.1
  have hH_buf_pos : (0 : ℝ) < (P.H_buf : ℝ) := by
    unfold CompilerParams.H_buf; exact_mod_cast (by omega : 0 < P.h + P.s0)
  have hsplit := entropy_split_subset_le hp S_opt
  rw [Fintype.card_fin, hS_card] at hsplit
  have hsum_S : ∑ y ∈ S_opt, p y = 1 - bufBayesLoss P p / (P.H_buf : ℝ) := by
    rw [hb_mass]; field [hH_buf_pos.ne']
  have h1mS : 1 - ∑ y ∈ S_opt, p y = bufBayesLoss P p / (P.H_buf : ℝ) := by
    rw [hsum_S]; ring
  have hN_div_N0 : (P.h : ℝ) - 2 ≤ log2 (P.N_buf : ℝ) - log2 (P.N0 : ℝ) := by
    have hZ := P.Z_num_bounds
    have hZ_lt := hN.2.2
    have hN0_lt_pow : P.N0 < 2 ^ (1 + P.Sa + P.s0) := by
      unfold CompilerParams.N0; omega
    have h2H_ge : 2 ^ (P.H_buf - 1) ≤ 2 ^ P.H_buf - 1 := by
      have hge1 : 1 ≤ P.H_buf := by unfold CompilerParams.H_buf; omega
      have hpow_ge : 2 ≤ 2 ^ (P.H_buf - 1) :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by
          unfold CompilerParams.H_buf; omega))
      have hpow_eq : 2 ^ P.H_buf = 2 * 2 ^ (P.H_buf - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hge1]
      omega
    have hN_ge_pow : 2 ^ (P.Sa + P.H_buf - 1) ≤ P.N_buf := by
      unfold CompilerParams.N_buf
      calc
        2 ^ (P.Sa + P.H_buf - 1) = 2 ^ P.Sa * 2 ^ (P.H_buf - 1) := by
            rw [← pow_add]; congr 1; unfold CompilerParams.H_buf; omega
        _ ≤ P.Z_num * (2 ^ P.H_buf - 1) := Nat.mul_le_mul hZ.1.le h2H_ge
    have hN0_mul : P.N0 * 2 ^ (P.h - 2) < P.N_buf := by
      calc
        P.N0 * 2 ^ (P.h - 2) < 2 ^ (1 + P.Sa + P.s0) * 2 ^ (P.h - 2) :=
            Nat.mul_lt_mul_of_pos_right hN0_lt_pow (by positivity)
        _ = 2 ^ (P.Sa + P.H_buf - 1) := by
            rw [← pow_add]; congr 1; unfold CompilerParams.H_buf; omega
        _ ≤ P.N_buf := hN_ge_pow
    have hlt_log := log2_lt_log2 (Nat.cast_pos.mpr (Nat.mul_pos hN0_pos (by positivity)))
      (by exact_mod_cast hN0_mul : ((P.N0 * 2 ^ (P.h - 2) : ℕ) : ℝ) < (P.N_buf : ℝ))
    rw [Nat.cast_mul, log2_mul_pos (Nat.cast_pos.mpr hN0_pos) (by positivity), log2_two_pow]
      at hlt_log
    have hh_sub : ((P.h - 2 : ℕ) : ℝ) = (P.h : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hh_sub] at hlt_log
    linarith
  have hCb_sub_Lp_eq : permTestCb P - permTestLp P p =
      log2 (P.N_buf : ℝ) - shannonEntropy p := by
    unfold permTestCb permTestLp; ring
  have h1mb_nn : 0 ≤ 1 - bufBayesLoss P p / (P.H_buf : ℝ) := by
    rw [← hsum_S]
    exact Finset.sum_nonneg (fun y _ => hp.1 y)
  have hCb_sub_Lp_ge :
      (1 - bufBayesLoss P p / (P.H_buf : ℝ)) * ((P.h : ℝ) - 2) - 1 ≤
        permTestCb P - permTestLp P p := by
    rw [hCb_sub_Lp_eq]
    have h1 : log2 (P.N_buf : ℝ) - shannonEntropy p ≥
        (∑ y ∈ S_opt, p y) * (log2 (P.N_buf : ℝ) - log2 (P.N0 : ℝ)) - 1 := by
      have heq : log2 (P.N_buf : ℝ) -
          (1 + (∑ y ∈ S_opt, p y) * log2 (P.N0 : ℝ) +
            (1 - ∑ y ∈ S_opt, p y) * log2 (P.N_buf : ℝ)) =
          (∑ y ∈ S_opt, p y) * (log2 (P.N_buf : ℝ) - log2 (P.N0 : ℝ)) - 1 := by ring
      linarith
    have h2 : (∑ y ∈ S_opt, p y) * ((P.h : ℝ) - 2) ≤
        (∑ y ∈ S_opt, p y) * (log2 (P.N_buf : ℝ) - log2 (P.N0 : ℝ)) :=
      mul_le_mul_of_nonneg_left hN_div_N0 (Finset.sum_nonneg (fun _ _ => hp.1 _))
    rw [← hsum_S]
    linarith
  -- Key numerical slack: `(3/4) * ((s0 / (h + s0)) * (h - 2) - 1) ≥ s0 / 8 + 2 * B`
  have hslack_ge : permTestH0 P + 2 * (P.B : ℝ) ≤
      (3 / 4 : ℝ) * (((P.s0 : ℝ) / (P.H_buf : ℝ)) * ((P.h : ℝ) - 2) - 1) := by
    have hq_ge : 32 ≤ P.q := P.q_ge_32
    have hB_ge : 100 ≤ P.B := P.B_pos
    have hs0_big : 2 ^ 14 * 32 * P.B ≤ P.s0 := by
      have h1 : 2 ^ 14 * 32 * P.B ≤ 2 ^ 14 * P.q * P.B := by nlinarith
      have h2 : 2 ^ 14 * P.q * P.B ≤ P.s0 := by unfold CompilerParams.s0; omega
      exact le_trans h1 h2
    have hs0_le_h : (P.s0 : ℝ) ≤ (P.h : ℝ) := by exact_mod_cast P.h_bounds.1
    have hH_le_2h : (P.H_buf : ℝ) ≤ 2 * (P.h : ℝ) := by
      unfold CompilerParams.H_buf; push_cast; linarith
    have hh_big : (2 ^ 19 : ℝ) * (P.B : ℝ) ≤ (P.h : ℝ) := by
      have : (2 ^ 19 : ℝ) * (P.B : ℝ) ≤ (P.s0 : ℝ) := by exact_mod_cast hs0_big
      linarith
    have hB_geR : (100 : ℝ) ≤ (P.B : ℝ) := by exact_mod_cast hB_ge
    have hdiv_ge : (9 / 20 : ℝ) * (P.s0 : ℝ) ≤
        ((P.s0 : ℝ) / (P.H_buf : ℝ)) * ((P.h : ℝ) - 2) := by
      rw [mul_comm_div, le_div_iff₀ hH_buf_pos]
      have h1 : (9 / 20 : ℝ) * (P.s0 : ℝ) * (P.H_buf : ℝ) ≤
          (9 / 20 : ℝ) * (P.s0 : ℝ) * (2 * (P.h : ℝ)) :=
        mul_le_mul_of_nonneg_left hH_le_2h (by positivity)
      have h2 : (9 / 10 : ℝ) * (P.h : ℝ) ≤ (P.h : ℝ) - 2 := by linarith
      have h3 : (P.s0 : ℝ) * ((9 / 10 : ℝ) * (P.h : ℝ)) ≤ (P.s0 : ℝ) * ((P.h : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      linarith
    have hs0_geR : (2 ^ 19 : ℝ) * (P.B : ℝ) ≤ (P.s0 : ℝ) := by exact_mod_cast hs0_big
    unfold permTestH0
    linarith
  have hslack_full : permTestH0 P + 2 * (P.B : ℝ) ≤
      ((P.s0 : ℝ) / (P.H_buf : ℝ)) * ((P.h : ℝ) - 2) - 1 := by
    have h0 : 0 ≤ permTestH0 P + 2 * (P.B : ℝ) := by unfold permTestH0; positivity
    linarith
  refine ⟨hLp_le_bp, hLp_le_Cb, hCm.2.2, ?_, ?_⟩
  · by_cases hact : bufBayesLoss P p ≤ (P.h : ℝ)
    · have hθ : permTestTheta P p = 1 := by unfold permTestTheta; simp [hact]
      have hJp : permTestJp P p = 0 := by unfold permTestJp; rw [hθ]; ring
      rw [hθ, hJp]
      linarith
    · have hθ : permTestTheta P p = 0 := by unfold permTestTheta; simp [hact]
      have hJp : permTestJp P p = (1 / 4 : ℝ) * (permTestCb P - permTestLp P p) := by
        unfold permTestJp; rw [hθ]; ring
      rw [hθ, hJp]
      have hb_gt : (P.h : ℝ) < bufBayesLoss P p := lt_of_not_ge hact
      have hbp_sub_Lp_ge_Cb :
          permTestCb P - permTestLp P p ≤ bufBayesLoss P p - permTestLp P p := by
        linarith [hCb.2]
      have hbp_sub_Lp_ge :
          (P.h : ℝ) - (P.h : ℝ) + ((P.s0 : ℝ) / (P.H_buf : ℝ)) * ((P.h : ℝ) - 2) - 1 ≤
            bufBayesLoss P p - permTestLp P p := by
        have hlin : (1 - bufBayesLoss P p / (P.H_buf : ℝ)) * ((P.h : ℝ) - 2) =
            (P.h : ℝ) - 2 - bufBayesLoss P p * (((P.h : ℝ) - 2) / (P.H_buf : ℝ)) := by ring
        have hcoeff_pos : 0 ≤ 1 - (((P.h : ℝ) - 2) / (P.H_buf : ℝ)) := by
          rw [sub_nonneg, div_le_one hH_buf_pos]
          unfold CompilerParams.H_buf; push_cast; linarith
        have hstep : ((P.h : ℝ) - permTestCb P) +
            ((P.h : ℝ) - 2 - (P.h : ℝ) * (((P.h : ℝ) - 2) / (P.H_buf : ℝ))) - 1 ≤
            (bufBayesLoss P p - permTestCb P) + (permTestCb P - permTestLp P p) := by
          have hmul_b : (P.h : ℝ) * (1 - (((P.h : ℝ) - 2) / (P.H_buf : ℝ))) ≤
              bufBayesLoss P p * (1 - (((P.h : ℝ) - 2) / (P.H_buf : ℝ))) :=
            mul_le_mul_of_nonneg_right hb_gt.le hcoeff_pos
          linarith [hCb_sub_Lp_ge, hCb.2]
        have hs0_eq : 1 - (P.h : ℝ) / (P.H_buf : ℝ) = (P.s0 : ℝ) / (P.H_buf : ℝ) := by
          have hH_eq : (P.H_buf : ℝ) = (P.h : ℝ) + (P.s0 : ℝ) := by
            unfold CompilerParams.H_buf; push_cast; rfl
          field_simp [hH_buf_pos.ne']; linarith
        have hs0_eq2 : (P.h : ℝ) - 2 - (P.h : ℝ) * (((P.h : ℝ) - 2) / (P.H_buf : ℝ)) =
            ((P.s0 : ℝ) / (P.H_buf : ℝ)) * ((P.h : ℝ) - 2) := by
          rw [← hs0_eq]; ring
        linarith [hstep, hs0_eq2]
      have h34 : permTestCmain P + permTestH0 P ≤
          (3 / 4 : ℝ) * (bufBayesLoss P p - permTestLp P p) := by
        linarith [hCm.2.1, hslack_ge, hbp_sub_Lp_ge]
      linarith [h34, hbp_sub_Lp_ge_Cb]
  · by_cases hact : bufBayesLoss P p ≤ (P.h : ℝ)
    · have hθ : permTestTheta P p = 1 := by unfold permTestTheta; simp [hact]
      have hJp : permTestJp P p = 0 := by unfold permTestJp; rw [hθ]; ring
      rw [hθ, hJp]
      have h1mb_ge : (P.s0 : ℝ) / (P.H_buf : ℝ) ≤ 1 - bufBayesLoss P p / (P.H_buf : ℝ) := by
        have hdiv : bufBayesLoss P p / (P.H_buf : ℝ) ≤ (P.h : ℝ) / (P.H_buf : ℝ) :=
          div_le_div_of_nonneg_right hact hH_buf_pos.le
        have hs0_eq : 1 - (P.h : ℝ) / (P.H_buf : ℝ) = (P.s0 : ℝ) / (P.H_buf : ℝ) := by
          have hH_eq : (P.H_buf : ℝ) = (P.h : ℝ) + (P.s0 : ℝ) := by
            unfold CompilerParams.H_buf; push_cast; rfl
          field_simp [hH_buf_pos.ne']; linarith
        linarith
      have hCb_ge : ((P.s0 : ℝ) / (P.H_buf : ℝ)) * ((P.h : ℝ) - 2) - 1 ≤
          permTestCb P - permTestLp P p := by
        have hm := mul_le_mul_of_nonneg_right h1mb_ge (by linarith : (0 : ℝ) ≤ (P.h : ℝ) - 2)
        linarith [hCb_sub_Lp_ge]
      linarith [hCm.2.2, hslack_full, hCb_ge]
    · have hθ : permTestTheta P p = 0 := by unfold permTestTheta; simp [hact]
      have hJp : permTestJp P p = (1 / 4 : ℝ) * (permTestCb P - permTestLp P p) := by
        unfold permTestJp; rw [hθ]; ring
      rw [hθ, hJp]
      have h0 : 0 ≤ permTestCb P - permTestLp P p := by linarith [hLp_le_Cb]
      linarith [hCm.2.2]

private lemma permTest_g_lower_split (T : PermTest) {D r0 rt : ℚ} (hD0 : 0 < D) (hD1 : D < 1)
    (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0)
    {p : Fin (permTestToLossTable T D r0 rt).X → ℝ} (hp : IsProbDist p) :
    let P := compilerParamsOf T D r0 rt
    let p_main : Fin P.M0 → ℝ := fun m => ∑ y : Fin P.N_buf,
      p ⟨m.1 * P.N_buf + y.1, by
        have h1 : m.1 * P.N_buf + y.1 < P.M := by
          calc
            m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
            _ = (m.1 + 1) * P.N_buf := by ring
            _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2
        exact h1⟩
    let p_buf : Fin P.N_buf → ℝ := fun y => ∑ m : Fin P.M0,
      p ⟨m.1 * P.N_buf + y.1, by
        have h1 : m.1 * P.N_buf + y.1 < P.M := by
          calc
            m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
            _ = (m.1 + 1) * P.N_buf := by ring
            _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2
        exact h1⟩
    min (P.P0 : ℝ) (mainG T P p_main + bufBayesLoss P p_buf) ≤
      (P.denom : ℝ) * g (permTestToLossTable T D r0 rt) p := by
  intro P p_main p_buf
  set L := permTestToLossTable T D r0 rt
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  have hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
  have hden_pos : (0 : ℝ) < (P.denom : ℝ) := by exact_mod_cast P.denom_bounds.1
  have heq_X : L.X = P.M0 * P.N_buf := rfl
  have heq_Q : L.Q = P.M0 * P.M0 + P.M0 ^ P.q := rfl
  let e : Fin P.M0 × Fin P.N_buf ≃ Fin L.X :=
    { toFun := fun my => ⟨my.1.1 * P.N_buf + my.2.1, by
        rw [heq_X]
        calc
          my.1.1 * P.N_buf + my.2.1 < my.1.1 * P.N_buf + P.N_buf :=
            Nat.add_lt_add_left my.2.2 _
          _ = (my.1.1 + 1) * P.N_buf := by ring
          _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ my.1.2⟩
      invFun := fun x => (⟨x.1 / P.N_buf, Nat.div_lt_of_lt_mul (by
        rw [mul_comm]; exact lt_of_lt_of_eq x.2 heq_X)⟩,
        ⟨x.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩)
      left_inv := fun my => by
        ext
        · simp [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN_pos, Nat.div_eq_of_lt my.2.2]
        · simp [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt my.2.2]
      right_inv := fun x => by ext; simp [Nat.div_add_mod] }
  have hp_main_eq : ∀ m, p_main m = ∑ y : Fin P.N_buf, p (e (m, y)) := fun _ => rfl
  have hp_buf_eq : ∀ y, p_buf y = ∑ m : Fin P.M0, p (e (m, y)) := fun _ => rfl
  obtain ⟨qStar, _, hqStar⟩ := Finset.exists_mem_eq_sup'
    (fin_univ_nonempty (by positivity : 0 < P.M0 * P.M0 + P.M0 ^ P.q))
    (fun qIdx => mainBayesLoss T P qIdx p_main)
  have hmainG_eq : mainG T P p_main = mainBayesLoss T P qStar p_main := by
    unfold mainG; exact hqStar
  let qL : Fin L.Q := ⟨qStar.1, by rw [heq_Q]; exact qStar.2⟩
  have hg_ge : h_q L p qL ≤ g L p := Finset.le_sup' (fun q => h_q L p q) (Finset.mem_univ qL)
  rw [hmainG_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg_ge hden_pos.le)
  unfold h_q
  obtain ⟨act, _, hact_eq⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty L.hA)
    (fun a : Fin L.A => ∑ x : Fin L.X, p x * (L.c x qL a : ℝ))
  rw [hact_eq]
  by_cases hact : act.1 < P.q * P.N_buf
    · let aMain : Fin P.q := ⟨act.1 / P.N_buf, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hact)⟩
      let aBuf : Fin P.N_buf := ⟨act.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
      have hsum_split : (P.denom : ℝ) * ∑ x : Fin L.X, p x * (L.c x qL act : ℝ) =
          (∑ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qStar.1 aMain.1 : ℝ)) +
            ∑ y : Fin P.N_buf, p_buf y * (bufCostQ P y aBuf : ℝ) := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.mul_sum]
        have hpt : ∀ m : Fin P.M0, (P.denom : ℝ) * ∑ y : Fin P.N_buf,
            p (e (m, y)) * (L.c (e (m, y)) qL act : ℝ) =
            p_main m * (mainQuestionCostQ T P m.1 qStar.1 aMain.1 : ℝ) +
              ∑ y : Fin P.N_buf, p (e (m, y)) * (bufCostQ P y aBuf : ℝ) := by
          intro m
          rw [Finset.mul_sum]
          have hin : ∀ y : Fin P.N_buf, (P.denom : ℝ) *
              (p (e (m, y)) * (L.c (e (m, y)) qL act : ℝ)) =
              p (e (m, y)) * (mainQuestionCostQ T P m.1 qStar.1 aMain.1 : ℝ) +
                p (e (m, y)) * (bufCostQ P y aBuf : ℝ) := by
            intro y
            have hdiv : (e (m, y)).1 / P.N_buf = m.1 := by
              dsimp [e]; rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN_pos,
                Nat.div_eq_of_lt y.2, zero_add]
            have hmod : (e (m, y)).1 % P.N_buf = y.1 := by
              dsimp [e]; rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.2]
            have hy_fin : (⟨(e (m, y)).1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ : Fin P.N_buf) = y := by
              ext; exact hmod
            change (P.denom : ℝ) * (p (e (m, y)) * ((if act.1 < P.q * P.N_buf then
                (mainQuestionCostQ T P ((e (m, y)).1 / P.N_buf) qL.1 (act.1 / P.N_buf) +
                  bufCostQ P ⟨(e (m, y)).1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
                    ⟨act.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩) / P.denom
                else P.P0 / P.denom) : ℝ)) = _
            simp only [hact, ↓reduceIte, hdiv, hy_fin, Rat.cast_div, Rat.cast_add]
            change (P.denom : ℝ) * (p (e (m, y)) *
              (((mainQuestionCostQ T P m.1 qStar.1 aMain.1 : ℝ) +
                (bufCostQ P y aBuf : ℝ)) / (P.denom : ℝ))) = _
            field_simp [hden_pos.ne']
          rw [Finset.sum_congr rfl (fun y _ => hin y), Finset.sum_add_distrib, ← Finset.sum_mul,
            hp_main_eq m]
        rw [Finset.sum_congr rfl (fun m _ => hpt m), Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => by rw [← Finset.sum_mul, hp_buf_eq y])
      rw [hsum_split]
      have hm_le : mainBayesLoss T P qStar p_main ≤
          ∑ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qStar.1 aMain.1 : ℝ) := by
        unfold mainBayesLoss
        exact Finset.inf'_le _ (Finset.mem_univ aMain)
      have hb_le : bufBayesLoss P p_buf ≤ ∑ y : Fin P.N_buf, p_buf y * (bufCostQ P y aBuf : ℝ) := by
        unfold bufBayesLoss
        exact Finset.inf'_le _ (Finset.mem_univ aBuf)
      exact le_trans (min_le_right _ _) (add_le_add hm_le hb_le)
    · have hpen : (P.denom : ℝ) * ∑ x : Fin L.X, p x * (L.c x qL act : ℝ) = (P.P0 : ℝ) := by
        have hc : ∀ x : Fin L.X, (L.c x qL act : ℝ) = (P.P0 : ℝ) / (P.denom : ℝ) := fun x => by
          change ((if act.1 < P.q * P.N_buf then _ else P.P0 / P.denom) : ℝ) = _
          simp [hact]
        simp_rw [hc, ← Finset.sum_mul, hp.2, one_mul]
        field_simp [hden_pos.ne']
      rw [hpen]
      exact min_le_left _ _

noncomputable def permTestMainEquivBuf (P : CompilerParams) (b : ℕ) :
    Word P.M b ≃ Word P.M0 b × Word P.N_buf b :=
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  have hM0_pos : 0 < P.M0 := by
    have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq _) P.T_tag_pos
  { toFun := fun u =>
      (fun i => ⟨(u i).1 / P.N_buf, Nat.div_lt_of_lt_mul (by
          rw [mul_comm]; exact (u i).2)⟩,
       fun i => ⟨(u i).1 % P.N_buf, Nat.mod_lt _ hN_pos⟩)
    invFun := fun xy i => ⟨(xy.1 i).1 * P.N_buf + (xy.2 i).1, by
      change (xy.1 i).1 * P.N_buf + (xy.2 i).1 < P.M0 * P.N_buf
      calc
        (xy.1 i).1 * P.N_buf + (xy.2 i).1 < (xy.1 i).1 * P.N_buf + P.N_buf :=
          Nat.add_lt_add_left (xy.2 i).2 _
        _ = ((xy.1 i).1 + 1) * P.N_buf := by ring
        _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ (xy.1 i).2⟩
    left_inv := fun u => by ext i; simp [Nat.div_add_mod]
    right_inv := fun xy => by
      ext i
      · simp [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN_pos,
          Nat.div_eq_of_lt (xy.2 i).2]
      · simp [add_comm, mul_comm, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (xy.2 i).2] }

private lemma permTest_eq_6_1 (T : PermTest) {D r0 rt : ℚ} (hD0 : 0 < D) (hD1 : D < 1)
    (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0)
    (b : ℕ+) {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : IsProbDist w)
    (μ : ι → Word (permTestToLossTable T D r0 rt).X b.1 → ℝ)
    (hμ : ∀ z, IsProbDist (μ z))
    {D_lim K_bound : ℝ} (hK_pos : 0 < K_bound)
    (h_cost : ∑ z : ι, w z *
      (∑ i : Fin b.1, g (permTestToLossTable T D r0 rt)
        (fun x => ∑ u : Word (permTestToLossTable T D r0 rt).X b.1,
          if u i = x then μ z u else 0)) ≤ (b.1 : ℝ) * D_lim)
    (h_rate : (b.1 : ℝ) * log2 ((permTestToLossTable T D r0 rt).X : ℝ) -
      ∑ z : ι, w z * shannonEntropy (μ z) ≤ log2 K_bound) :
    let P := compilerParamsOf T D r0 rt
    let L := permTestToLossTable T D r0 rt
    let eMB := permTestMainEquivBuf P b.1
    let px : ι → Word P.M0 b.1 → ℝ := fun z => margLeft (fun xy => μ z (eMB.symm xy))
    let pbuf : ι → Word P.M0 b.1 → Fin b.1 → Fin P.N_buf → ℝ := fun z x i y =>
      ∑ v : Word P.N_buf b.1, if v i = y then condProb (fun xy => μ z (eMB.symm xy)) x v else 0
    let thetaBar : ι → Fin b.1 → ℝ := fun z i =>
      ∑ x : Word P.M0 b.1, px z x * permTestTheta P (pbuf z x i)
    let gammaCorr : ι → ℝ := fun z =>
      ∑ x : Word P.M0 b.1, px z x *
        ((∑ i : Fin b.1, shannonEntropy (pbuf z x i)) -
          shannonEntropy (condProb (fun xy => μ z (eMB.symm xy)) x))
    let gammaBuf : ι → ℝ := fun z =>
      ∑ x : Word P.M0 b.1, px z x * ∑ i : Fin b.1, permTestJp P (pbuf z x i)
    (∀ z, 0 ≤ gammaCorr z) ∧
    (∀ z, 0 ≤ gammaBuf z) ∧
    ∑ z : ι, w z * ((∑ i : Fin b.1,
        (thetaBar z i * (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then px z x else 0) -
          permTestCmain P) +
        permTestH0 P * min (thetaBar z i) (1 - thetaBar z i))) + gammaCorr z + gammaBuf z) ≤
      (∑ z : ι, w z * shannonEntropy (px z)) - (b.1 : ℝ) * log2 (P.M0 : ℝ) +
        (log2 K_bound - (b.1 : ℝ) * (rt : ℝ)) + (b.1 : ℝ) * (P.denom : ℝ) * (D_lim - (D : ℝ)) := by
  intro P L eMB px pbuf thetaBar gammaCorr gammaBuf
  have hP_exact := compilerParamsOf_exact hD0 hD1 hr0 hrt1 hrt2
  have hm : P.mWords = T.words.length := rfl
  have hn : P.nOps = totalOps T := rfl
  have hr : P.numRels = (opRelList T).length := rfl
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  have hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
  have hden_pos : (0 : ℝ) < (P.denom : ℝ) := by exact_mod_cast P.denom_bounds.1
  have hCm := permTestCmain_bounds P
  have hCb := permTestCb_bounds P
  have hjoint : ∀ z : ι, IsProbDist (fun xy : Word P.M0 b.1 × Word P.N_buf b.1 =>
      μ z (eMB.symm xy)) := fun z => by
    refine ⟨fun xy => (hμ z).1 _, ?_⟩
    exact (Fintype.sum_equiv eMB.symm _ _ (fun _ => rfl)).trans (hμ z).2
  have hpx_prob : ∀ z : ι, IsProbDist (px z) := fun z => margLeft_isProbDist (hjoint z)
  have hpbuf_prob : ∀ z x i, px z x ≠ 0 → IsProbDist (pbuf z x i) := fun z x i hx =>
    marginal_isProbDist (condProb_isProbDist (hjoint z) hx) i
  have hgammaCorr_nn : ∀ z : ι, 0 ≤ gammaCorr z := by
    intro z
    refine Finset.sum_nonneg (fun x _ => ?_)
    by_cases hx : px z x = 0
    · simp [hx]
    · refine mul_nonneg ((hpx_prob z).1 x) (sub_nonneg.mpr ?_)
      exact shannonEntropy_word_le_sum_marginals b.1 (condProb_isProbDist (hjoint z) hx)
  have hgammaBuf_nn : ∀ z : ι, 0 ≤ gammaBuf z := by
    intro z
    refine Finset.sum_nonneg (fun x _ => mul_nonneg ((hpx_prob z).1 x)
      (Finset.sum_nonneg (fun i _ => ?_)))
    by_cases hx : px z x = 0
    · simp [hx]
    · have hbr := permTest_buf_branches P (hpbuf_prob z x i hx) (g_val := 0) le_rfl (by positivity)
      unfold permTestJp
      have hθ01 : 0 ≤ 1 - permTestTheta P (pbuf z x i) := by
        unfold permTestTheta; split_ifs <;> norm_num
      exact mul_nonneg (mul_nonneg (by norm_num) hθ01) (sub_nonneg.mpr hbr.2.1)
  have hsingle_z : ∀ z : ι,
      (∑ i : Fin b.1,
        (thetaBar z i * (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then px z x else 0) -
          permTestCmain P) +
        permTestH0 P * min (thetaBar z i) (1 - thetaBar z i))) + gammaCorr z + gammaBuf z ≤
      shannonEntropy (px z) - shannonEntropy (μ z) + (b.1 : ℝ) * log2 (P.N_buf : ℝ) -
        (b.1 : ℝ) * (P.P0 : ℝ) +
        (P.denom : ℝ) * ∑ i : Fin b.1, g L (fun x => ∑ u : Word L.X b.1,
          if u i = x then μ z u else 0) := by
    intro z
    have hH_mu : shannonEntropy (μ z) = shannonEntropy (px z) +
        (∑ x : Word P.M0 b.1, px z x * ∑ i : Fin b.1, shannonEntropy (pbuf z x i)) -
          gammaCorr z := by
      have hinv := shannonEntropy_equiv_invariant eMB.symm (μ z)
      have hch := entropy_chain_rule (hjoint z)
      change shannonEntropy (fun xy => μ z (eMB.symm xy)) = shannonEntropy (μ z) at hinv
      rw [hinv] at hch
      have heq_px : margLeft (fun xy => μ z (eMB.symm xy)) = px z := rfl
      rw [heq_px] at hch
      dsimp [gammaCorr]
      rw [hch]
      have hpt : ∀ x : Word P.M0 b.1,
          px z x * shannonEntropy (condProb (fun xy => μ z (eMB.symm xy)) x) =
          px z x * (∑ i : Fin b.1, shannonEntropy (pbuf z x i)) -
            px z x * ((∑ i : Fin b.1, shannonEntropy (pbuf z x i)) -
              shannonEntropy (condProb (fun xy => μ z (eMB.symm xy)) x)) := fun x => by ring
      rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib]
      ring
    have h_coord : ∀ i : Fin b.1,
        thetaBar z i * (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then px z x else 0) -
          permTestCmain P) +
        permTestH0 P * min (thetaBar z i) (1 - thetaBar z i) +
        ∑ x : Word P.M0 b.1, px z x * (permTestLp P (pbuf z x i) + permTestCmain P +
          permTestJp P (pbuf z x i)) ≤
        (P.denom : ℝ) * g L (fun x => ∑ u : Word L.X b.1, if u i = x then μ z u else 0) := by
      intro i
      let q_i : Fin L.X → ℝ := fun x => ∑ u : Word L.X b.1, if u i = x then μ z u else 0
      have hq_i_prob : IsProbDist q_i := marginal_isProbDist (hμ z) i
      let q_main : Fin P.M0 → ℝ := fun m => ∑ y : Fin P.N_buf,
        q_i ⟨m.1 * P.N_buf + y.1, by
          change m.1 * P.N_buf + y.1 < P.M0 * P.N_buf
          calc
            m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
            _ = (m.1 + 1) * P.N_buf := by ring
            _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩
      let q_buf : Fin P.N_buf → ℝ := fun y => ∑ m : Fin P.M0,
        q_i ⟨m.1 * P.N_buf + y.1, by
          change m.1 * P.N_buf + y.1 < P.M0 * P.N_buf
          calc
            m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
            _ = (m.1 + 1) * P.N_buf := by ring
            _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩
      have hq_main_eq : q_main = fun m => ∑ x : Word P.M0 b.1, if x i = m then px z x else 0 := by
        ext m
        dsimp [q_main, q_i, px, margLeft]
        have hsum_u : ∑ y : Fin P.N_buf, ∑ u : Word L.X b.1,
            (if u i = ⟨m.1 * P.N_buf + y.1, by
              change m.1 * P.N_buf + y.1 < P.M0 * P.N_buf
              calc
                m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                _ = (m.1 + 1) * P.N_buf := by ring
                _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ then μ z u else 0) =
            ∑ x : Word P.M0 b.1, if x i = m then ∑ v : Word P.N_buf b.1, μ z (eMB.symm (x, v))
            else 0 := by
          rw [Finset.sum_comm]
          have hcomp : ∀ u : Word L.X b.1,
              (∑ y : Fin P.N_buf, if u i = ⟨m.1 * P.N_buf + y.1, by
                change m.1 * P.N_buf + y.1 < P.M0 * P.N_buf
                calc
                  m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                  _ = (m.1 + 1) * P.N_buf := by ring
                  _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ then μ z u else 0) =
              if (eMB u).1 i = m then μ z u else 0 := by
            intro u
            by_cases hxi : (eMB u).1 i = m
            · simp only [hxi, ↓reduceIte]
              have hu_eq : u i = ⟨m.1 * P.N_buf + ((eMB u).2 i).1, by
                change m.1 * P.N_buf + ((eMB u).2 i).1 < P.M0 * P.N_buf
                calc
                  m.1 * P.N_buf + ((eMB u).2 i).1 < m.1 * P.N_buf + P.N_buf :=
                    Nat.add_lt_add_left ((eMB u).2 i).2 _
                  _ = (m.1 + 1) * P.N_buf := by ring
                  _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ := by
                ext
                dsimp [eMB] at hxi ⊢
                rw [← hxi, mul_comm, Nat.div_add_mod]
              rw [Finset.sum_eq_single ((eMB u).2 i)]
              · simp [hu_eq]
              · intro y _ hy
                have hne : u i ≠ ⟨m.1 * P.N_buf + y.1, by
                  change m.1 * P.N_buf + y.1 < P.M0 * P.N_buf
                  calc
                    m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                    _ = (m.1 + 1) * P.N_buf := by ring
                    _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ := by
                  intro heq
                  apply hy
                  ext
                  have := congrArg Fin.val heq
                  have hdiv : (u i).1 / P.N_buf = m.1 := by
                    rw [this, add_comm, mul_comm, Nat.add_mul_div_left _ _ hN_pos,
                      Nat.div_eq_of_lt y.2, zero_add]
                  dsimp [eMB]
                  rw [this, add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.2]
                simp [hne]
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            · simp only [hxi, ↓reduceIte]
              refine Finset.sum_eq_zero (fun y _ => ?_)
              have hne : u i ≠ ⟨m.1 * P.N_buf + y.1, by
                change m.1 * P.N_buf + y.1 < P.M0 * P.N_buf
                calc
                  m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                  _ = (m.1 + 1) * P.N_buf := by ring
                  _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ := by
                intro heq
                apply hxi
                ext
                have := congrArg Fin.val heq
                dsimp [eMB]
                rw [this, add_comm, mul_comm, Nat.add_mul_div_left _ _ hN_pos,
                  Nat.div_eq_of_lt y.2, zero_add]
              simp [hne]
          rw [Finset.sum_congr rfl (fun u _ => hcomp u)]
          rw [← Equiv.sum_comp eMB.symm, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          simp_rw [eMB.apply_symm_apply]
          by_cases hxi : x i = m <;> simp [hxi]
        exact hsum_u
      have hq_buf_eq : q_buf = fun y => ∑ x : Word P.M0 b.1, px z x * pbuf z x i y := by
        ext y
        dsimp [q_buf, q_i, pbuf, condProb, px, margLeft]
        have hsum_u : ∑ m : Fin P.M0, ∑ u : Word L.X b.1,
            (if u i = ⟨m.1 * P.N_buf + y.1, by
              change m.1 * P.N_buf + y.1 < P.M0 * P.N_buf
              calc
                m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                _ = (m.1 + 1) * P.N_buf := by ring
                _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ then μ z u else 0) =
            ∑ x : Word P.M0 b.1, (∑ v : Word P.N_buf b.1, μ z (eMB.symm (x, v))) *
              ∑ v : Word P.N_buf b.1, (if v i = y then
                (if (∑ v' : Word P.N_buf b.1, μ z (eMB.symm (x, v'))) = 0 then 0
                  else μ z (eMB.symm (x, v)) / ∑ v' : Word P.N_buf b.1, μ z (eMB.symm (x, v')))
                else 0) := by
          rw [Finset.sum_comm]
          have hcomp : ∀ u : Word L.X b.1,
              (∑ m : Fin P.M0, if u i = ⟨m.1 * P.N_buf + y.1, by
                change m.1 * P.N_buf + y.1 < P.M0 * P.N_buf
                calc
                  m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                  _ = (m.1 + 1) * P.N_buf := by ring
                  _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ then μ z u else 0) =
              if (eMB u).2 i = y then μ z u else 0 := by
            intro u
            by_cases hyi : (eMB u).2 i = y
            · simp only [hyi, ↓reduceIte]
              rw [Finset.sum_eq_single ((eMB u).1 i)]
              · have heq : u i = ⟨((eMB u).1 i).1 * P.N_buf + y.1, by
                  change ((eMB u).1 i).1 * P.N_buf + y.1 < P.M0 * P.N_buf
                  calc
                    ((eMB u).1 i).1 * P.N_buf + y.1 < ((eMB u).1 i).1 * P.N_buf + P.N_buf :=
                      Nat.add_lt_add_left y.2 _
                    _ = (((eMB u).1 i).1 + 1) * P.N_buf := by ring
                    _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ ((eMB u).1 i).2⟩ := by
                  ext
                  dsimp [eMB] at hyi ⊢
                  rw [← hyi, mul_comm, Nat.div_add_mod]
                simp [heq]
              · intro m _ hm_ne
                have hne : u i ≠ ⟨m.1 * P.N_buf + y.1, by
                  change m.1 * P.N_buf + y.1 < P.M0 * P.N_buf
                  calc
                    m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                    _ = (m.1 + 1) * P.N_buf := by ring
                    _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ := by
                  intro heq; apply hm_ne; ext
                  have := congrArg Fin.val heq
                  dsimp [eMB]
                  rw [this, add_comm, mul_comm, Nat.add_mul_div_left _ _ hN_pos,
                    Nat.div_eq_of_lt y.2, zero_add]
                simp [hne]
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            · simp only [hyi, ↓reduceIte]
              refine Finset.sum_eq_zero (fun m _ => ?_)
              have hne : u i ≠ ⟨m.1 * P.N_buf + y.1, by
                change m.1 * P.N_buf + y.1 < P.M0 * P.N_buf
                calc
                  m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                  _ = (m.1 + 1) * P.N_buf := by ring
                  _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ := by
                intro heq; apply hyi; ext
                have := congrArg Fin.val heq
                dsimp [eMB]
                rw [this, add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.2]
              simp [hne]
          rw [Finset.sum_congr rfl (fun u _ => hcomp u), ← Equiv.sum_comp eMB.symm,
            Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          simp_rw [eMB.apply_symm_apply]
          by_cases hx : (∑ v' : Word P.N_buf b.1, μ z (eMB.symm (x, v'))) = 0
          · have h0 : ∀ v : Word P.N_buf b.1, μ z (eMB.symm (x, v)) = 0 := fun v =>
              le_antisymm (le_of_not_gt (fun hgt => by
                have hle := Finset.single_le_sum (fun v' _ => (hμ z).1 (eMB.symm (x, v')))
                  (Finset.mem_univ v)
                linarith)) ((hμ z).1 _)
            simp [hx, h0]
          · simp only [hx, ↓reduceIte]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun v _ => ?_)
            split_ifs with hv
            · field_simp [hx]
            · simp
        exact hsum_u
      have hg_low := permTest_g_lower_split T hD0 hD1 hr0 hrt1 hrt2 hq_i_prob
      dsimp only at hg_low
      change min (P.P0 : ℝ) (mainG T P q_main + bufBayesLoss P q_buf) ≤ (P.denom : ℝ) * g L q_i
        at hg_low
      have hqm_prob : IsProbDist q_main := by
        rw [hq_main_eq]; exact marginal_isProbDist (hpx_prob z) i
      have hg_bnd := mainG_bounds T P hm hn hr hqm_prob
      let g_i : ℝ := mainG T P q_main
      have hcon : ∑ x : Word P.M0 b.1, px z x * bufBayesLoss P (pbuf z x i) ≤
          bufBayesLoss P q_buf := by
        rw [hq_buf_eq]
        exact bufBayesLoss_concave (px z) (hpx_prob z) (fun x => pbuf z x i)
      have hbr1 : ∑ x : Word P.M0 b.1, px z x *
          (permTestLp P (pbuf z x i) + permTestCmain P +
            permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
            (1 - permTestTheta P (pbuf z x i)) * permTestH0 P + permTestJp P (pbuf z x i)) ≤
          g_i + bufBayesLoss P q_buf := by
        have hsum_le : ∑ x : Word P.M0 b.1, px z x *
            (permTestLp P (pbuf z x i) + permTestCmain P +
              permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
              (1 - permTestTheta P (pbuf z x i)) * permTestH0 P + permTestJp P (pbuf z x i)) ≤
            ∑ x : Word P.M0 b.1, px z x * (g_i + bufBayesLoss P (pbuf z x i)) := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          by_cases hx : px z x = 0
          · simp [hx]
          · exact mul_le_mul_of_nonneg_left
              (permTest_buf_branches P (hpbuf_prob z x i hx) hg_bnd.1 hg_bnd.2).2.2.2.1
              ((hpx_prob z).1 x)
        have hrhs_eq : ∑ x : Word P.M0 b.1, px z x * (g_i + bufBayesLoss P (pbuf z x i)) =
            g_i + ∑ x : Word P.M0 b.1, px z x * bufBayesLoss P (pbuf z x i) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hpx_prob z).2, one_mul]
        linarith
      have hsplit_sum : ∑ x : Word P.M0 b.1, px z x *
          (permTestLp P (pbuf z x i) + permTestCmain P +
            permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
            permTestJp P (pbuf z x i)) =
          thetaBar z i * (g_i - permTestCmain P) +
            ∑ x : Word P.M0 b.1, px z x * (permTestLp P (pbuf z x i) + permTestCmain P +
              permTestJp P (pbuf z x i)) := by
        have hpt : ∀ x : Word P.M0 b.1,
            px z x * (permTestLp P (pbuf z x i) + permTestCmain P +
              permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) + permTestJp P (pbuf z x i)) =
            (px z x * permTestTheta P (pbuf z x i)) * (g_i - permTestCmain P) +
              px z x * (permTestLp P (pbuf z x i) + permTestCmain P + permTestJp P (pbuf z x i)) :=
          fun x => by ring
        rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib, ← Finset.sum_mul]
        rfl
      have hH0_nn : 0 ≤ permTestH0 P := by unfold permTestH0; positivity
      have hmin_le1 : permTestH0 P * min (thetaBar z i) (1 - thetaBar z i) ≤
          ∑ x : Word P.M0 b.1, px z x * ((1 - permTestTheta P (pbuf z x i)) * permTestH0 P) := by
        have heq : ∑ x : Word P.M0 b.1, px z x * ((1 - permTestTheta P (pbuf z x i)) *
            permTestH0 P) = permTestH0 P * (1 - thetaBar z i) := by
          have hpt : ∀ x : Word P.M0 b.1,
              px z x * ((1 - permTestTheta P (pbuf z x i)) * permTestH0 P) =
              permTestH0 P * (px z x - px z x * permTestTheta P (pbuf z x i)) := fun x => by ring
          rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum, Finset.sum_sub_distrib,
            (hpx_prob z).2]
          rfl
        rw [heq]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) hH0_nn
      have hmin_le2 : permTestH0 P * min (thetaBar z i) (1 - thetaBar z i) ≤
          ∑ x : Word P.M0 b.1, px z x * (permTestTheta P (pbuf z x i) * permTestH0 P) := by
        have heq : ∑ x : Word P.M0 b.1, px z x * (permTestTheta P (pbuf z x i) * permTestH0 P) =
            permTestH0 P * thetaBar z i := by
          have hpt : ∀ x : Word P.M0 b.1,
              px z x * (permTestTheta P (pbuf z x i) * permTestH0 P) =
              permTestH0 P * (px z x * permTestTheta P (pbuf z x i)) := fun x => by ring
          rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum]
          rfl
        rw [heq]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) hH0_nn
      have hbr2_real : ∑ x : Word P.M0 b.1, px z x *
          (permTestLp P (pbuf z x i) + permTestCmain P +
            permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
            permTestTheta P (pbuf z x i) * permTestH0 P + permTestJp P (pbuf z x i)) ≤
          (P.P0 : ℝ) := by
        calc
          ∑ x : Word P.M0 b.1, px z x * _ ≤ ∑ x : Word P.M0 b.1, px z x * (P.P0 : ℝ) := by
              refine Finset.sum_le_sum (fun x _ => ?_)
              by_cases hx : px z x = 0
              · simp [hx]
              · exact mul_le_mul_of_nonneg_left
                  (permTest_buf_branches P (hpbuf_prob z x i hx) hg_bnd.1 hg_bnd.2).2.2.2.2
                  ((hpx_prob z).1 x)
          _ = (P.P0 : ℝ) := by rw [← Finset.sum_mul, (hpx_prob z).2, one_mul]
      have hle_a : thetaBar z i * (g_i - permTestCmain P) +
          permTestH0 P * min (thetaBar z i) (1 - thetaBar z i) +
          ∑ x : Word P.M0 b.1, px z x * (permTestLp P (pbuf z x i) + permTestCmain P +
            permTestJp P (pbuf z x i)) ≤ g_i + bufBayesLoss P q_buf := by
        have hsum1 : ∑ x : Word P.M0 b.1, px z x *
            (permTestLp P (pbuf z x i) + permTestCmain P +
              permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
              (1 - permTestTheta P (pbuf z x i)) * permTestH0 P + permTestJp P (pbuf z x i)) =
            (∑ x : Word P.M0 b.1, px z x * (permTestLp P (pbuf z x i) + permTestCmain P +
              permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
              permTestJp P (pbuf z x i))) +
            ∑ x : Word P.M0 b.1, px z x * ((1 - permTestTheta P (pbuf z x i)) * permTestH0 P) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun x _ => by ring)
        linarith [hbr1, hsplit_sum, hmin_le1, hsum1]
      have hle_b : thetaBar z i * (g_i - permTestCmain P) +
          permTestH0 P * min (thetaBar z i) (1 - thetaBar z i) +
          ∑ x : Word P.M0 b.1, px z x * (permTestLp P (pbuf z x i) + permTestCmain P +
            permTestJp P (pbuf z x i)) ≤ (P.P0 : ℝ) := by
        have hsum2 : ∑ x : Word P.M0 b.1, px z x *
            (permTestLp P (pbuf z x i) + permTestCmain P +
              permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
              permTestTheta P (pbuf z x i) * permTestH0 P + permTestJp P (pbuf z x i)) =
            (∑ x : Word P.M0 b.1, px z x * (permTestLp P (pbuf z x i) + permTestCmain P +
              permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
              permTestJp P (pbuf z x i))) +
            ∑ x : Word P.M0 b.1, px z x * (permTestTheta P (pbuf z x i) * permTestH0 P) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun x _ => by ring)
        linarith [hbr2_real, hsplit_sum, hmin_le2, hsum2]
      rw [← hq_main_eq]
      exact le_trans (le_min hle_b hle_a) hg_low
    have hsum_coord := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h_coord i)
    rw [Finset.sum_add_distrib] at hsum_coord
    have hsum_lp : ∑ i : Fin b.1, ∑ x : Word P.M0 b.1,
        px z x * (permTestLp P (pbuf z x i) + permTestCmain P + permTestJp P (pbuf z x i)) =
        (∑ x : Word P.M0 b.1, px z x * ∑ i : Fin b.1, shannonEntropy (pbuf z x i)) +
          (b.1 : ℝ) * (permTestCmain P - log2 (gibbsBufZ P)) + gammaBuf z := by
      rw [Finset.sum_comm]
      dsimp [gammaBuf]
      have hpt : ∀ x : Word P.M0 b.1, (∑ i : Fin b.1,
          px z x * (permTestLp P (pbuf z x i) + permTestCmain P + permTestJp P (pbuf z x i))) =
          px z x * (∑ i : Fin b.1, shannonEntropy (pbuf z x i)) +
            px z x * ((b.1 : ℝ) * (permTestCmain P - log2 (gibbsBufZ P))) +
            px z x * ∑ i : Fin b.1, permTestJp P (pbuf z x i) := by
        intro x
        unfold permTestLp
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, (hpx_prob z).2, one_mul]
    have hCm_sub : permTestCmain P - log2 (gibbsBufZ P) = (P.P0 : ℝ) - log2 (P.N_buf : ℝ) := by
      unfold permTestCb at hCm
      linarith [hCm.2.2]
    rw [hsum_lp, hCm_sub, ← Finset.mul_sum] at hsum_coord
    linarith
  have havg := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hsingle_z z) (hw.1 z))
  simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at havg
  have hw_cst : ∀ c : ℝ, ∑ z : ι, w z * c = c := fun c => by
    rw [← Finset.sum_mul, hw.2, one_mul]
  rw [hw_cst, hw_cst] at havg
  have hX_eq : (L.X : ℝ) = (P.M0 : ℝ) * (P.N_buf : ℝ) := by
    have : L.X = P.M0 * P.N_buf := rfl
    rw [this]; push_cast; rfl
  have hlogX : log2 (L.X : ℝ) = log2 (P.M0 : ℝ) + log2 (P.N_buf : ℝ) := by
    rw [hX_eq, log2_mul_pos (Nat.cast_pos.mpr hM0_pos) (Nat.cast_pos.mpr hN_pos)]
  have hcost_mul : ∑ z : ι, w z * ((P.denom : ℝ) *
      ∑ i : Fin b.1, g L (fun x => ∑ u : Word L.X b.1, if u i = x then μ z u else 0)) ≤
      (P.denom : ℝ) * ((b.1 : ℝ) * D_lim) := by
    have heq : ∑ z : ι, w z * ((P.denom : ℝ) *
        ∑ i : Fin b.1, g L (fun x => ∑ u : Word L.X b.1, if u i = x then μ z u else 0)) =
        (P.denom : ℝ) * ∑ z : ι, w z *
          ∑ i : Fin b.1, g L (fun x => ∑ u : Word L.X b.1, if u i = x then μ z u else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z _ => by ring)
    rw [heq]
    exact mul_le_mul_of_nonneg_left h_cost hden_pos.le
  have hdenD : (P.denom : ℝ) * (D : ℝ) = (P.P0 : ℝ) - (rt : ℝ) := by
    have h1 : (P.denom : ℝ) = ((P.P0 : ℝ) - (P.rt : ℝ)) / (P.D : ℝ) := by
      unfold CompilerParams.denom; push_cast; rfl
    have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    rw [h1, hP_exact.1, hP_exact.2.2]
    field_simp [hD_posR.ne']
  have hden_lim : (P.denom : ℝ) * ((b.1 : ℝ) * D_lim) - (b.1 : ℝ) * (P.P0 : ℝ) =
      -(b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * (P.denom : ℝ) * (D_lim - (D : ℝ)) := by
    calc
      (P.denom : ℝ) * ((b.1 : ℝ) * D_lim) - (b.1 : ℝ) * (P.P0 : ℝ) =
          (b.1 : ℝ) * ((P.denom : ℝ) * (D : ℝ)) - (b.1 : ℝ) * (P.P0 : ℝ) +
            (b.1 : ℝ) * (P.denom : ℝ) * (D_lim - (D : ℝ)) := by ring
      _ = -(b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * (P.denom : ℝ) * (D_lim - (D : ℝ)) := by
          rw [hdenD]; ring
  rw [hlogX, mul_add] at h_rate
  exact ⟨hgammaCorr_nn, hgammaBuf_nn, by linarith⟩

/-! ### Soundness Module 6B: Two-Copy Coupling, History Correlation `3/4` & Eq. (6.2) -/

lemma permTest_eq_6_1_ensemble (T : PermTest) {D r0 rt : ℚ} (hD0 : 0 < D) (hD1 : D < 1)
    (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0)
    (b : ℕ+) {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : IsProbDist w)
    (μ : ι → Word (permTestToLossTable T D r0 rt).X b.1 → ℝ)
    (hμ : ∀ z, IsProbDist (μ z))
    (l : ι → Word (permTestToLossTable T D r0 rt).X b.1 → ℝ)
    (hl : ∀ z, IsUpperVector (permTestToLossTable T D r0 rt) b (l z))
    (κ : ι → Type*) [∀ z, Fintype (κ z)] [∀ z, Nonempty (κ z)]
    (lam : ∀ z, κ z → ℝ) (hlam : ∀ z, IsProbDist (lam z))
    (nu : ∀ z, κ z → Word (compilerParamsOf T D r0 rt).M0 b.1 → ℝ)
    (hnu : ∀ z α, IsProbDist (nu z α))
    (hmean : ∀ z x, ∑ α : κ z, lam z α * nu z α x =
      margLeft (fun xy => μ z ((permTestMainEquivBuf (compilerParamsOf T D r0 rt) b.1).symm xy)) x)
    {D_lim K_bound : ℝ} (hK_pos : 0 < K_bound)
    (h_cost : ∑ z : ι, w z *
      ∑ u : Word (permTestToLossTable T D r0 rt).X b.1, μ z u * l z u ≤ (b.1 : ℝ) * D_lim)
    (h_rate : (b.1 : ℝ) * log2 ((permTestToLossTable T D r0 rt).X : ℝ) -
      ∑ z : ι, w z * shannonEntropy (μ z) ≤ log2 K_bound) :
    let P := compilerParamsOf T D r0 rt
    let L := permTestToLossTable T D r0 rt
    let eMB := permTestMainEquivBuf P b.1
    let px : ι → Word P.M0 b.1 → ℝ := fun z => margLeft (fun xy => μ z (eMB.symm xy))
    let pbuf : ι → Word P.M0 b.1 → Fin b.1 → Fin P.N_buf → ℝ := fun z x i y =>
      ∑ v : Word P.N_buf b.1, if v i = y then condProb (fun xy => μ z (eMB.symm xy)) x v else 0
    let thetaBar : ∀ z, κ z → Fin b.1 → ℝ := fun z α i =>
      ∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)
    let gammaCorr : ι → ℝ := fun z =>
      ∑ x : Word P.M0 b.1, px z x *
        ((∑ i : Fin b.1, shannonEntropy (pbuf z x i)) -
          shannonEntropy (condProb (fun xy => μ z (eMB.symm xy)) x))
    let gammaBuf : ι → ℝ := fun z =>
      ∑ x : Word P.M0 b.1, px z x * ∑ i : Fin b.1, permTestJp P (pbuf z x i)
    (∀ z, 0 ≤ gammaCorr z) ∧
    (∀ z, 0 ≤ gammaBuf z) ∧
    ∑ z : ι, w z *
      ((∑ α : κ z, lam z α * ∑ i : Fin b.1,
        (thetaBar z α i *
          (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
            permTestCmain P) +
         permTestH0 P * min (thetaBar z α i) (1 - thetaBar z α i))) +
        gammaCorr z + gammaBuf z) ≤
      (∑ z : ι, w z * shannonEntropy (px z)) - (b.1 : ℝ) * log2 (P.M0 : ℝ) +
        (log2 K_bound - (b.1 : ℝ) * (rt : ℝ)) + (b.1 : ℝ) * (P.denom : ℝ) * (D_lim - (D : ℝ)) := by
  intro P L eMB px pbuf thetaBar gammaCorr gammaBuf
  have hP_exact := compilerParamsOf_exact hD0 hD1 hr0 hrt1 hrt2
  have hm : P.mWords = T.words.length := rfl
  have hn : P.nOps = totalOps T := rfl
  have hr : P.numRels = (opRelList T).length := rfl
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  have hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
  have hden_pos : (0 : ℝ) < (P.denom : ℝ) := by exact_mod_cast P.denom_bounds.1
  have hCm := permTestCmain_bounds P
  have hCb := permTestCb_bounds P
  have hjoint : ∀ z : ι, IsProbDist (fun xy : Word P.M0 b.1 × Word P.N_buf b.1 =>
      μ z (eMB.symm xy)) := fun z => by
    refine ⟨fun xy => (hμ z).1 _, ?_⟩
    exact (Fintype.sum_equiv eMB.symm _ _ (fun _ => rfl)).trans (hμ z).2
  have hpx_prob : ∀ z : ι, IsProbDist (px z) := fun z => margLeft_isProbDist (hjoint z)
  have hpbuf_prob : ∀ z x i, px z x ≠ 0 → IsProbDist (pbuf z x i) := fun z x i hx =>
    marginal_isProbDist (condProb_isProbDist (hjoint z) hx) i
  have hnu_px0 : ∀ z α, lam z α ≠ 0 → ∀ x, px z x = 0 → nu z α x = 0 := by
    intro z α hlam_ne x hpx0
    by_contra hnu_ne
    have hlam_pos : 0 < lam z α := lt_of_le_of_ne ((hlam z).1 α) (Ne.symm hlam_ne)
    have hnu_pos : 0 < nu z α x := lt_of_le_of_ne ((hnu z α).1 x) (Ne.symm hnu_ne)
    have hle : lam z α * nu z α x ≤ ∑ α' : κ z, lam z α' * nu z α' x :=
      Finset.single_le_sum (fun α' _ => mul_nonneg ((hlam z).1 α') ((hnu z α').1 x))
        (Finset.mem_univ α)
    have heq : ∑ α' : κ z, lam z α' * nu z α' x = px z x := hmean z x
    have hmul_pos : 0 < lam z α * nu z α x := mul_pos hlam_pos hnu_pos
    linarith
  have hgammaCorr_nn : ∀ z : ι, 0 ≤ gammaCorr z := by
    intro z
    refine Finset.sum_nonneg (fun x _ => ?_)
    by_cases hx : px z x = 0
    · simp [hx]
    · refine mul_nonneg ((hpx_prob z).1 x) (sub_nonneg.mpr ?_)
      exact shannonEntropy_word_le_sum_marginals b.1 (condProb_isProbDist (hjoint z) hx)
  have hgammaBuf_nn : ∀ z : ι, 0 ≤ gammaBuf z := by
    intro z
    refine Finset.sum_nonneg (fun x _ => mul_nonneg ((hpx_prob z).1 x)
      (Finset.sum_nonneg (fun i _ => ?_)))
    by_cases hx : px z x = 0
    · simp [hx]
    · have hbr := permTest_buf_branches P (hpbuf_prob z x i hx) (g_val := 0) le_rfl (by positivity)
      unfold permTestJp
      have hθ01 : 0 ≤ 1 - permTestTheta P (pbuf z x i) := by
        unfold permTestTheta; split_ifs <;> norm_num
      exact mul_nonneg (mul_nonneg (by norm_num) hθ01) (sub_nonneg.mpr hbr.2.1)
  -- Lift each `nu z α` using `condProb (μ z)`
  let μ_lift : ∀ z, κ z → Word L.X b.1 → ℝ := fun z α u =>
    nu z α (eMB u).1 * condProb (fun xy => μ z (eMB.symm xy)) (eMB u).1 (eMB u).2
  have hμ_lift_prob : ∀ z α, lam z α ≠ 0 → IsProbDist (μ_lift z α) := by
    intro z α hlam_ne
    refine ⟨fun u => ?_, ?_⟩
    · have h1 := (hnu z α).1 (eMB u).1
      by_cases hx : px z (eMB u).1 = 0
      · simp [μ_lift, condProb, hx]
      · exact mul_nonneg h1 ((condProb_isProbDist (hjoint z) hx).1 _)
    · rw [← Equiv.sum_comp eMB.symm, Fintype.sum_prod_type]
      have hpt : ∀ x : Word P.M0 b.1,
          (∑ v : Word P.N_buf b.1, μ_lift z α (eMB.symm (x, v))) = nu z α x := by
        intro x
        have hstep : ∀ v : Word P.N_buf b.1,
            μ_lift z α (eMB.symm (x, v)) =
              nu z α x * condProb (fun xy => μ z (eMB.symm xy)) x v := fun v => by
          simp [μ_lift, eMB.apply_symm_apply]
        rw [Finset.sum_congr rfl (fun v _ => hstep v), ← Finset.mul_sum]
        by_cases hx : px z x = 0
        · rw [hnu_px0 z α hlam_ne x hx, zero_mul]
        · rw [(condProb_isProbDist (hjoint z) hx).2, mul_one]
      rw [Finset.sum_congr rfl (fun x _ => hpt x), (hnu z α).2]
  have hμ_lift_mean : ∀ z u, ∑ α : κ z, lam z α * μ_lift z α u = μ z u := by
    intro z u
    dsimp [μ_lift]
    have hpt : ∀ α : κ z,
        lam z α * (nu z α (eMB u).1 * condProb (fun xy => μ z (eMB.symm xy)) (eMB u).1 (eMB u).2) =
        (lam z α * nu z α (eMB u).1) *
          condProb (fun xy => μ z (eMB.symm xy)) (eMB u).1 (eMB u).2 := fun α => by ring
    rw [Finset.sum_congr rfl (fun α _ => hpt α), ← Finset.sum_mul, hmean z (eMB u).1]
    by_cases hx : px z (eMB u).1 = 0
    · have h0 : μ z u = 0 := by
        have hmem := Finset.single_le_sum (fun v _ => (hμ z).1 (eMB.symm ((eMB u).1, v)))
          (Finset.mem_univ (eMB u).2)
        have hsymm : eMB.symm (eMB u) = u := eMB.symm_apply_apply u
        rw [hsymm] at hmem
        change μ z u ≤ px z (eMB u).1 at hmem
        linarith [(hμ z).1 u]
      rw [hx, zero_mul, h0]
    · dsimp [condProb]
      change px z (eMB u).1 * (if px z (eMB u).1 = 0 then 0
        else μ z (eMB.symm (eMB u)) / px z (eMB u).1) = μ z u
      simp only [hx, ↓reduceIte, eMB.symm_apply_apply]
      field_simp [hx]
  have hsingle_z : ∀ z : ι,
      (∑ α : κ z, lam z α * ∑ i : Fin b.1,
        (thetaBar z α i *
          (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
            permTestCmain P) +
         permTestH0 P * min (thetaBar z α i) (1 - thetaBar z α i))) +
        gammaCorr z + gammaBuf z ≤
      shannonEntropy (px z) - shannonEntropy (μ z) + (b.1 : ℝ) * log2 (P.N_buf : ℝ) -
        (b.1 : ℝ) * (P.P0 : ℝ) +
        (P.denom : ℝ) * ∑ u : Word L.X b.1, μ z u * l z u := by
    intro z
    have hH_mu : shannonEntropy (μ z) = shannonEntropy (px z) +
        (∑ x : Word P.M0 b.1, px z x * ∑ i : Fin b.1, shannonEntropy (pbuf z x i)) -
          gammaCorr z := by
      have hinv := shannonEntropy_equiv_invariant eMB.symm (μ z)
      have hch := entropy_chain_rule (hjoint z)
      change shannonEntropy (fun xy => μ z (eMB.symm xy)) = shannonEntropy (μ z) at hinv
      rw [hinv] at hch
      have heq_px : margLeft (fun xy => μ z (eMB.symm xy)) = px z := rfl
      rw [heq_px] at hch
      dsimp [gammaCorr]
      rw [hch]
      have hpt : ∀ x : Word P.M0 b.1,
          px z x * shannonEntropy (condProb (fun xy => μ z (eMB.symm xy)) x) =
          px z x * (∑ i : Fin b.1, shannonEntropy (pbuf z x i)) -
            px z x * ((∑ i : Fin b.1, shannonEntropy (pbuf z x i)) -
              shannonEntropy (condProb (fun xy => μ z (eMB.symm xy)) x)) := fun x => by ring
      rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib]
      ring
    have hα_bound : ∀ α : κ z, lam z α ≠ 0 →
        ∑ i : Fin b.1,
          (thetaBar z α i *
            (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
              permTestCmain P) +
           permTestH0 P * min (thetaBar z α i) (1 - thetaBar z α i) +
           ∑ x : Word P.M0 b.1, nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P +
             permTestJp P (pbuf z x i))) ≤
        (P.denom : ℝ) * ∑ u : Word L.X b.1, μ_lift z α u * l z u := by
      intro α hlam_ne
      have h_coord : ∀ i : Fin b.1,
          thetaBar z α i *
            (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
              permTestCmain P) +
           permTestH0 P * min (thetaBar z α i) (1 - thetaBar z α i) +
           ∑ x : Word P.M0 b.1, nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P +
             permTestJp P (pbuf z x i)) ≤
          (P.denom : ℝ) * g L (fun x => ∑ u : Word L.X b.1,
            if u i = x then μ_lift z α u else 0) := by
        intro i
        let q_i : Fin L.X → ℝ := fun x => ∑ u : Word L.X b.1, if u i = x then μ_lift z α u else 0
        have hq_i_prob : IsProbDist q_i := marginal_isProbDist (hμ_lift_prob z α hlam_ne) i
        let q_main : Fin P.M0 → ℝ := fun m => ∑ y : Fin P.N_buf,
          q_i ⟨m.1 * P.N_buf + y.1, by
            change m.1 * P.N_buf + y.1 < P.M0 * P.N_buf
            calc
              m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
              _ = (m.1 + 1) * P.N_buf := by ring
              _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩
        let q_buf : Fin P.N_buf → ℝ := fun y => ∑ m : Fin P.M0,
          q_i ⟨m.1 * P.N_buf + y.1, by
            change m.1 * P.N_buf + y.1 < P.M0 * P.N_buf
            calc
              m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
              _ = (m.1 + 1) * P.N_buf := by ring
              _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩
        have hq_main_eq : q_main = fun m =>
            ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0 := by
          ext m
          dsimp [q_main, q_i]
          rw [Finset.sum_comm]
          have hcomp : ∀ u : Word L.X b.1,
              (∑ y : Fin P.N_buf, if u i = ⟨m.1 * P.N_buf + y.1, by
                change m.1 * P.N_buf + y.1 < P.M0 * P.N_buf
                calc
                  m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                  _ = (m.1 + 1) * P.N_buf := by ring
                  _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ then μ_lift z α u else 0) =
              if (eMB u).1 i = m then μ_lift z α u else 0 := by
            intro u
            by_cases hxi : (eMB u).1 i = m
            · simp only [hxi, ↓reduceIte]
              have hu_eq : u i = ⟨m.1 * P.N_buf + ((eMB u).2 i).1, by
                change m.1 * P.N_buf + ((eMB u).2 i).1 < P.M0 * P.N_buf
                calc
                  m.1 * P.N_buf + ((eMB u).2 i).1 < m.1 * P.N_buf + P.N_buf :=
                    Nat.add_lt_add_left ((eMB u).2 i).2 _
                  _ = (m.1 + 1) * P.N_buf := by ring
                  _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ := by
                ext
                dsimp [eMB] at hxi ⊢
                rw [← hxi, mul_comm, Nat.div_add_mod]
              rw [Finset.sum_eq_single ((eMB u).2 i)]
              · simp [hu_eq]
              · intro y _ hy
                have hne : u i ≠ ⟨m.1 * P.N_buf + y.1, by
                  change m.1 * P.N_buf + y.1 < P.M0 * P.N_buf
                  calc
                    m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                    _ = (m.1 + 1) * P.N_buf := by ring
                    _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ := by
                  intro heq; apply hy; ext
                  have := congrArg Fin.val heq
                  dsimp [eMB]
                  rw [this, add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.2]
                simp [hne]
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            · simp only [hxi, ↓reduceIte]
              refine Finset.sum_eq_zero (fun y _ => ?_)
              have hne : u i ≠ ⟨m.1 * P.N_buf + y.1, by
                change m.1 * P.N_buf + y.1 < P.M0 * P.N_buf
                calc
                  m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                  _ = (m.1 + 1) * P.N_buf := by ring
                  _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ := by
                intro heq; apply hxi; ext
                have := congrArg Fin.val heq
                dsimp [eMB]
                rw [this, add_comm, mul_comm, Nat.add_mul_div_left _ _ hN_pos,
                  Nat.div_eq_of_lt y.2, zero_add]
              simp [hne]
          rw [Finset.sum_congr rfl (fun u _ => hcomp u), ← Equiv.sum_comp eMB.symm,
            Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          by_cases hxi : x i = m
          · have hsum_v : (∑ v : Word P.N_buf b.1,
                if (eMB (eMB.symm (x, v))).1 i = m then μ_lift z α (eMB.symm (x, v)) else 0) =
                nu z α x := by
              have hpt_v : ∀ v : Word P.N_buf b.1,
                  (if (eMB (eMB.symm (x, v))).1 i = m then
                    μ_lift z α (eMB.symm (x, v)) else 0) =
                  nu z α x * condProb (fun xy => μ z (eMB.symm xy)) x v := fun v => by
                rw [eMB.apply_symm_apply]
                simp [hxi, μ_lift]
              rw [Finset.sum_congr rfl (fun v _ => hpt_v v), ← Finset.mul_sum]
              by_cases hx : px z x = 0
              · rw [hnu_px0 z α hlam_ne x hx, zero_mul]
              · rw [(condProb_isProbDist (hjoint z) hx).2, mul_one]
            rw [hsum_v]
            simp [hxi]
          · simp only [hxi, ↓reduceIte]
            refine Finset.sum_eq_zero (fun v _ => ?_)
            rw [eMB.apply_symm_apply]
            simp [hxi]
        have hq_buf_eq : q_buf = fun y => ∑ x : Word P.M0 b.1, nu z α x * pbuf z x i y := by
          ext y
          dsimp [q_buf, q_i, pbuf]
          rw [Finset.sum_comm]
          have hcomp : ∀ u : Word L.X b.1,
              (∑ m : Fin P.M0, if u i = ⟨m.1 * P.N_buf + y.1, by
                change m.1 * P.N_buf + y.1 < P.M0 * P.N_buf
                calc
                  m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                  _ = (m.1 + 1) * P.N_buf := by ring
                  _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ then μ_lift z α u else 0) =
              if (eMB u).2 i = y then μ_lift z α u else 0 := by
            intro u
            by_cases hyi : (eMB u).2 i = y
            · simp only [hyi, ↓reduceIte]
              rw [Finset.sum_eq_single ((eMB u).1 i)]
              · have heq : u i = ⟨((eMB u).1 i).1 * P.N_buf + y.1, by
                  change ((eMB u).1 i).1 * P.N_buf + y.1 < P.M0 * P.N_buf
                  calc
                    ((eMB u).1 i).1 * P.N_buf + y.1 < ((eMB u).1 i).1 * P.N_buf + P.N_buf :=
                      Nat.add_lt_add_left y.2 _
                    _ = (((eMB u).1 i).1 + 1) * P.N_buf := by ring
                    _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ ((eMB u).1 i).2⟩ := by
                  ext
                  dsimp [eMB] at hyi ⊢
                  rw [← hyi, mul_comm, Nat.div_add_mod]
                simp [heq]
              · intro m _ hm_ne
                have hne : u i ≠ ⟨m.1 * P.N_buf + y.1, by
                  change m.1 * P.N_buf + y.1 < P.M0 * P.N_buf
                  calc
                    m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                    _ = (m.1 + 1) * P.N_buf := by ring
                    _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ := by
                  intro heq; apply hm_ne; ext
                  have := congrArg Fin.val heq
                  dsimp [eMB]
                  rw [this, add_comm, mul_comm, Nat.add_mul_div_left _ _ hN_pos,
                    Nat.div_eq_of_lt y.2, zero_add]
                simp [hne]
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            · simp only [hyi, ↓reduceIte]
              refine Finset.sum_eq_zero (fun m _ => ?_)
              have hne : u i ≠ ⟨m.1 * P.N_buf + y.1, by
                change m.1 * P.N_buf + y.1 < P.M0 * P.N_buf
                calc
                  m.1 * P.N_buf + y.1 < m.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left y.2 _
                  _ = (m.1 + 1) * P.N_buf := by ring
                  _ ≤ P.M0 * P.N_buf := Nat.mul_le_mul_right _ m.2⟩ := by
                intro heq; apply hyi; ext
                have := congrArg Fin.val heq
                dsimp [eMB]
                rw [this, add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.2]
              simp [hne]
          rw [Finset.sum_congr rfl (fun u _ => hcomp u), ← Equiv.sum_comp eMB.symm,
            Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [eMB.apply_symm_apply]
          by_cases hv : v i = y
          · simp [hv, μ_lift, eMB.apply_symm_apply]
          · simp [hv]
        have hg_low := permTest_g_lower_split T hD0 hD1 hr0 hrt1 hrt2 hq_i_prob
        dsimp only at hg_low
        change min (P.P0 : ℝ) (mainG T P q_main + bufBayesLoss P q_buf) ≤ (P.denom : ℝ) * g L q_i
          at hg_low
        have hqm_prob : IsProbDist q_main := by
          rw [hq_main_eq]; exact marginal_isProbDist (hnu z α) i
        have hg_bnd := mainG_bounds T P hm hn hr hqm_prob
        let g_i : ℝ := mainG T P q_main
        have hcon : ∑ x : Word P.M0 b.1, nu z α x * bufBayesLoss P (pbuf z x i) ≤
            bufBayesLoss P q_buf := by
          rw [hq_buf_eq]
          exact bufBayesLoss_concave (nu z α) (hnu z α) (fun x => pbuf z x i)
        have hbr1 : ∑ x : Word P.M0 b.1, nu z α x *
            (permTestLp P (pbuf z x i) + permTestCmain P +
              permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
              (1 - permTestTheta P (pbuf z x i)) * permTestH0 P + permTestJp P (pbuf z x i)) ≤
            g_i + bufBayesLoss P q_buf := by
          have hsum_le : ∑ x : Word P.M0 b.1, nu z α x *
              (permTestLp P (pbuf z x i) + permTestCmain P +
                permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
                (1 - permTestTheta P (pbuf z x i)) * permTestH0 P + permTestJp P (pbuf z x i)) ≤
              ∑ x : Word P.M0 b.1, nu z α x * (g_i + bufBayesLoss P (pbuf z x i)) := by
            refine Finset.sum_le_sum (fun x _ => ?_)
            by_cases hnx : nu z α x = 0
            · simp [hnx]
            · have hpx_ne : px z x ≠ 0 := fun h0 => hnx (hnu_px0 z α hlam_ne x h0)
              exact mul_le_mul_of_nonneg_left
                (permTest_buf_branches P (hpbuf_prob z x i hpx_ne) hg_bnd.1 hg_bnd.2).2.2.2.1
                ((hnu z α).1 x)
          have hrhs_eq : ∑ x : Word P.M0 b.1, nu z α x * (g_i + bufBayesLoss P (pbuf z x i)) =
              g_i + ∑ x : Word P.M0 b.1, nu z α x * bufBayesLoss P (pbuf z x i) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hnu z α).2, one_mul]
          linarith
        have hbr2_real : ∑ x : Word P.M0 b.1, nu z α x *
            (permTestLp P (pbuf z x i) + permTestCmain P +
              permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
              permTestTheta P (pbuf z x i) * permTestH0 P + permTestJp P (pbuf z x i)) ≤
            (P.P0 : ℝ) := by
          calc
            ∑ x : Word P.M0 b.1, nu z α x * _ ≤ ∑ x : Word P.M0 b.1, nu z α x * (P.P0 : ℝ) := by
                refine Finset.sum_le_sum (fun x _ => ?_)
                by_cases hnx : nu z α x = 0
                · simp [hnx]
                · have hpx_ne : px z x ≠ 0 := fun h0 => hnx (hnu_px0 z α hlam_ne x h0)
                  exact mul_le_mul_of_nonneg_left
                    (permTest_buf_branches P (hpbuf_prob z x i hpx_ne) hg_bnd.1 hg_bnd.2).2.2.2.2
                    ((hnu z α).1 x)
            _ = (P.P0 : ℝ) := by rw [← Finset.sum_mul, (hnu z α).2, one_mul]
        have hsplit_sum : ∑ x : Word P.M0 b.1, nu z α x *
            (permTestLp P (pbuf z x i) + permTestCmain P +
              permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
              permTestJp P (pbuf z x i)) =
            thetaBar z α i * (g_i - permTestCmain P) +
              ∑ x : Word P.M0 b.1, nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P +
                permTestJp P (pbuf z x i)) := by
          have hpt : ∀ x : Word P.M0 b.1,
              nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P +
                permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
                permTestJp P (pbuf z x i)) =
              (nu z α x * permTestTheta P (pbuf z x i)) * (g_i - permTestCmain P) +
                nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P +
                  permTestJp P (pbuf z x i)) :=
            fun x => by ring
          rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib, ← Finset.sum_mul]
          rfl
        have hH0_nn : 0 ≤ permTestH0 P := by unfold permTestH0; positivity
        have hmin_le1 : permTestH0 P * min (thetaBar z α i) (1 - thetaBar z α i) ≤
            ∑ x : Word P.M0 b.1, nu z α x *
              ((1 - permTestTheta P (pbuf z x i)) * permTestH0 P) := by
          have heq : ∑ x : Word P.M0 b.1, nu z α x * ((1 - permTestTheta P (pbuf z x i)) *
              permTestH0 P) = permTestH0 P * (1 - thetaBar z α i) := by
            have hpt : ∀ x : Word P.M0 b.1,
                nu z α x * ((1 - permTestTheta P (pbuf z x i)) * permTestH0 P) =
                permTestH0 P * (nu z α x - nu z α x * permTestTheta P (pbuf z x i)) :=
              fun x => by ring
            rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum, Finset.sum_sub_distrib,
              (hnu z α).2]
            rfl
          rw [heq]
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) hH0_nn
        have hmin_le2 : permTestH0 P * min (thetaBar z α i) (1 - thetaBar z α i) ≤
            ∑ x : Word P.M0 b.1, nu z α x * (permTestTheta P (pbuf z x i) * permTestH0 P) := by
          have heq : ∑ x : Word P.M0 b.1, nu z α x * (permTestTheta P (pbuf z x i) * permTestH0 P) =
              permTestH0 P * thetaBar z α i := by
            have hpt : ∀ x : Word P.M0 b.1,
                nu z α x * (permTestTheta P (pbuf z x i) * permTestH0 P) =
                permTestH0 P * (nu z α x * permTestTheta P (pbuf z x i)) := fun x => by ring
            rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum]
            rfl
          rw [heq]
          exact mul_le_mul_of_nonneg_left (min_le_left _ _) hH0_nn
        have hle_a : thetaBar z α i * (g_i - permTestCmain P) +
            permTestH0 P * min (thetaBar z α i) (1 - thetaBar z α i) +
            ∑ x : Word P.M0 b.1, nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P +
              permTestJp P (pbuf z x i)) ≤ g_i + bufBayesLoss P q_buf := by
          have hsum1 : ∑ x : Word P.M0 b.1, nu z α x *
              (permTestLp P (pbuf z x i) + permTestCmain P +
                permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
                (1 - permTestTheta P (pbuf z x i)) * permTestH0 P + permTestJp P (pbuf z x i)) =
              (∑ x : Word P.M0 b.1, nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P +
                permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
                permTestJp P (pbuf z x i))) +
              ∑ x : Word P.M0 b.1, nu z α x *
                ((1 - permTestTheta P (pbuf z x i)) * permTestH0 P) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun x _ => by ring)
          linarith [hbr1, hsplit_sum, hmin_le1, hsum1]
        have hle_b : thetaBar z α i * (g_i - permTestCmain P) +
            permTestH0 P * min (thetaBar z α i) (1 - thetaBar z α i) +
            ∑ x : Word P.M0 b.1, nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P +
              permTestJp P (pbuf z x i)) ≤ (P.P0 : ℝ) := by
          have hsum2 : ∑ x : Word P.M0 b.1, nu z α x *
              (permTestLp P (pbuf z x i) + permTestCmain P +
                permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
                permTestTheta P (pbuf z x i) * permTestH0 P + permTestJp P (pbuf z x i)) =
              (∑ x : Word P.M0 b.1, nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P +
                permTestTheta P (pbuf z x i) * (g_i - permTestCmain P) +
                permTestJp P (pbuf z x i))) +
              ∑ x : Word P.M0 b.1, nu z α x * (permTestTheta P (pbuf z x i) * permTestH0 P) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun x _ => by ring)
          linarith [hbr2_real, hsplit_sum, hmin_le2, hsum2]
        rw [← hq_main_eq]
        exact le_trans (le_min hle_b hle_a) hg_low
      have hup := (hl z).2.2 (μ_lift z α) (hμ_lift_prob z α hlam_ne)
      have hup_mul := mul_le_mul_of_nonneg_left hup hden_pos.le
      rw [Finset.mul_sum] at hup_mul
      have hsum_c := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h_coord i)
      rw [Finset.sum_add_distrib] at hsum_c
      exact le_trans hsum_c hup_mul
    have h_l_sum : ∑ α : κ z, ∑ i : Fin b.1, lam z α * (∑ x : Word P.M0 b.1,
        nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P + permTestJp P (pbuf z x i))) =
        (∑ x : Word P.M0 b.1, px z x * ∑ i : Fin b.1, shannonEntropy (pbuf z x i)) +
          (b.1 : ℝ) * (permTestCmain P - log2 (gibbsBufZ P)) + gammaBuf z := by
      have hswap : ∀ α : κ z, (∑ i : Fin b.1, lam z α * ∑ x : Word P.M0 b.1,
          nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P + permTestJp P (pbuf z x i))) =
          ∑ x : Word P.M0 b.1, (lam z α * nu z α x) * ∑ i : Fin b.1,
            (permTestLp P (pbuf z x i) + permTestCmain P + permTestJp P (pbuf z x i)) := by
        intro α
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => by
          rw [Finset.mul_sum]; simp_rw [← Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by ring))
      rw [Finset.sum_congr rfl (fun α _ => hswap α), Finset.sum_comm]
      have hpx_eq : ∀ x : Word P.M0 b.1, (∑ α : κ z, (lam z α * nu z α x) *
          ∑ i : Fin b.1, (permTestLp P (pbuf z x i) + permTestCmain P +
            permTestJp P (pbuf z x i))) =
          px z x * (∑ i : Fin b.1, shannonEntropy (pbuf z x i)) +
            px z x * ((b.1 : ℝ) * (permTestCmain P - log2 (gibbsBufZ P))) +
            px z x * ∑ i : Fin b.1, permTestJp P (pbuf z x i) := by
        intro x
        rw [← Finset.sum_mul, hmean z x]
        unfold permTestLp
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      rw [Finset.sum_congr rfl (fun x _ => hpx_eq x), Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.sum_mul, (hpx_prob z).2, one_mul]
    have h_u_sum : ∑ α : κ z, lam z α *
        ((P.denom : ℝ) * ∑ u : Word L.X b.1, μ_lift z α u * l z u) =
        (P.denom : ℝ) * ∑ u : Word L.X b.1, μ z u * l z u := by
      have hswap : ∀ α : κ z, lam z α *
          ((P.denom : ℝ) * ∑ u : Word L.X b.1, μ_lift z α u * l z u) =
          (P.denom : ℝ) * ∑ u : Word L.X b.1, (lam z α * μ_lift z α u) * l z u := by
        intro α; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun u _ => by ring)
      rw [Finset.sum_congr rfl (fun α _ => hswap α), ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl (fun u _ => by rw [← Finset.sum_mul, hμ_lift_mean z u])
    have hCm_sub : permTestCmain P - log2 (gibbsBufZ P) = (P.P0 : ℝ) - log2 (P.N_buf : ℝ) := by
      unfold permTestCb at hCm
      linarith [hCm.2.2]
    have hα_split : ∑ α : κ z, (∑ i : Fin b.1, lam z α *
        (thetaBar z α i *
          (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
            permTestCmain P) +
         permTestH0 P * min (thetaBar z α i) (1 - thetaBar z α i) +
         ∑ x : Word P.M0 b.1, nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P +
           permTestJp P (pbuf z x i)))) =
        (∑ α : κ z, lam z α * ∑ i : Fin b.1,
          (thetaBar z α i *
            (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
              permTestCmain P) +
           permTestH0 P * min (thetaBar z α i) (1 - thetaBar z α i))) +
        ∑ α : κ z, ∑ i : Fin b.1, lam z α * (∑ x : Word P.M0 b.1,
          nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P +
            permTestJp P (pbuf z x i))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun α _ => by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => by ring))
    have hα_sum_add : ∑ α : κ z, ∑ i : Fin b.1, lam z α *
        (thetaBar z α i *
          (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
            permTestCmain P) +
         permTestH0 P * min (thetaBar z α i) (1 - thetaBar z α i) +
         ∑ x : Word P.M0 b.1, nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P +
           permTestJp P (pbuf z x i))) ≤
        (P.denom : ℝ) * ∑ u : Word L.X b.1, μ z u * l z u := by
      have h1 : ∀ α : κ z, ∑ i : Fin b.1, lam z α *
          (thetaBar z α i *
            (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
              permTestCmain P) +
           permTestH0 P * min (thetaBar z α i) (1 - thetaBar z α i) +
           ∑ x : Word P.M0 b.1, nu z α x * (permTestLp P (pbuf z x i) + permTestCmain P +
             permTestJp P (pbuf z x i))) ≤
          lam z α * ((P.denom : ℝ) * ∑ u : Word L.X b.1, μ_lift z α u * l z u) := by
        intro α
        by_cases hlam_ne : lam z α = 0
        · simp [hlam_ne]
        · rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hα_bound α hlam_ne) ((hlam z).1 α)
      have h2 := Finset.sum_le_sum (fun α (_ : α ∈ Finset.univ) => h1 α)
      rwa [h_u_sum] at h2
    rw [hα_split, h_l_sum, hCm_sub] at hα_sum_add
    linarith
  have havg := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hsingle_z z) (hw.1 z))
  simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at havg
  have hw_cst : ∀ c : ℝ, ∑ z : ι, w z * c = c := fun c => by
    rw [← Finset.sum_mul, hw.2, one_mul]
  rw [hw_cst, hw_cst] at havg
  have hX_eq : (L.X : ℝ) = (P.M0 : ℝ) * (P.N_buf : ℝ) := by
    have : L.X = P.M0 * P.N_buf := rfl
    rw [this]; push_cast; rfl
  have hlogX : log2 (L.X : ℝ) = log2 (P.M0 : ℝ) + log2 (P.N_buf : ℝ) := by
    rw [hX_eq, log2_mul_pos (Nat.cast_pos.mpr hM0_pos) (Nat.cast_pos.mpr hN_pos)]
  have hcost_mul : ∑ z : ι, w z * ((P.denom : ℝ) * ∑ u : Word L.X b.1, μ z u * l z u) ≤
      (P.denom : ℝ) * ((b.1 : ℝ) * D_lim) := by
    have heq : ∑ z : ι, w z * ((P.denom : ℝ) * ∑ u : Word L.X b.1, μ z u * l z u) =
        (P.denom : ℝ) * ∑ z : ι, w z * ∑ u : Word L.X b.1, μ z u * l z u := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun z _ => by ring)
    rw [heq]
    exact mul_le_mul_of_nonneg_left h_cost hden_pos.le
  have hdenD : (P.denom : ℝ) * (D : ℝ) = (P.P0 : ℝ) - (rt : ℝ) := by
    have h1 : (P.denom : ℝ) = ((P.P0 : ℝ) - (P.rt : ℝ)) / (P.D : ℝ) := by
      unfold CompilerParams.denom; push_cast; rfl
    have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    rw [h1, hP_exact.1, hP_exact.2.2]
    field_simp [hD_posR.ne']
  have hden_lim : (P.denom : ℝ) * ((b.1 : ℝ) * D_lim) - (b.1 : ℝ) * (P.P0 : ℝ) =
      -(b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * (P.denom : ℝ) * (D_lim - (D : ℝ)) := by
    calc
      (P.denom : ℝ) * ((b.1 : ℝ) * D_lim) - (b.1 : ℝ) * (P.P0 : ℝ) =
          (b.1 : ℝ) * ((P.denom : ℝ) * (D : ℝ)) - (b.1 : ℝ) * (P.P0 : ℝ) +
            (b.1 : ℝ) * (P.denom : ℝ) * (D_lim - (D : ℝ)) := by ring
      _ = -(b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * (P.denom : ℝ) * (D_lim - (D : ℝ)) := by
          rw [hdenD]; ring
  rw [hlogX, mul_add] at h_rate
  exact ⟨hgammaCorr_nn, hgammaBuf_nn, by linarith⟩

lemma finset_cauchy_schwarz {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) := by
  let A : ℝ := ∑ i ∈ s, f i ^ 2
  let B : ℝ := ∑ i ∈ s, f i * g i
  let C : ℝ := ∑ i ∈ s, g i ^ 2
  have hA_nn : 0 ≤ A := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hC_nn : 0 ≤ C := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := by
    intro t
    have hsum_nn : 0 ≤ ∑ i ∈ s, (f i * t - g i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hcomp : ∑ i ∈ s, (f i * t - g i) ^ 2 = A * t ^ 2 - 2 * B * t + C := by
      have hpt : ∀ i ∈ s, (f i * t - g i) ^ 2 =
          f i ^ 2 * t ^ 2 - (2 * t) * (f i * g i) + g i ^ 2 := fun i _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]
      dsimp [A, B, C]; ring
    linarith
  by_cases hA0 : A = 0
  · have hf0 : ∀ i ∈ s, f i = 0 := fun i hi => by
      have hsq : f i ^ 2 ≤ A := Finset.single_le_sum (fun j _ => sq_nonneg (f j)) hi
      have hsq0 : f i ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have hB0 : B = 0 := Finset.sum_eq_zero (fun i hi => by simp [hf0 i hi])
    rw [show (∑ i ∈ s, f i * g i) = B from rfl, hB0, hA0]
    norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hspec := hquad (B / A)
    have heq : A * (B / A) ^ 2 - 2 * B * (B / A) + C = C - B ^ 2 / A := by
      field [hA_pos.ne']
    rw [heq] at hspec
    have h1 : B ^ 2 / A ≤ C := sub_nonneg.mp hspec
    rw [div_le_iff₀ hA_pos] at h1
    simpa [A, B, C, mul_comm] using h1

noncomputable def probExp {α : Type*} [Fintype α] (p : α → ℝ) (f : α → ℝ) : ℝ :=
  ∑ x : α, p x * f x

noncomputable def probVar {α : Type*} [Fintype α] (p : α → ℝ) (f : α → ℝ) : ℝ :=
  ∑ x : α, p x * (f x - probExp p f) ^ 2

noncomputable def probCov {α β : Type*} [Fintype α] [Fintype β]
    (γ : α × β → ℝ) (f : α → ℝ) (g : β → ℝ) : ℝ :=
  ∑ xy : α × β, γ xy * ((f xy.1 - probExp (margLeft γ) f) * (g xy.2 - probExp (margRight γ) g))

lemma probVar_nonneg {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∀ x, 0 ≤ p x)
    (f : α → ℝ) : 0 ≤ probVar p f :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (hp x) (sq_nonneg _))

private lemma probExp_add {α : Type*} [Fintype α] (p : α → ℝ) (f g : α → ℝ) :
    probExp p (fun x => f x + g x) = probExp p f + probExp p g := by
  unfold probExp
  simp_rw [mul_add, Finset.sum_add_distrib]

private lemma probExp_const {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∑ x, p x = 1) (c : ℝ) :
    probExp p (fun _ => c) = c := by
  unfold probExp
  rw [← Finset.sum_mul, hp, one_mul]

private lemma probVar_sub_const {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∑ x, p x = 1)
    (f : α → ℝ) (c : ℝ) :
    probVar p (fun x => f x - c) = probVar p f := by
  unfold probVar
  have hexp : probExp p (fun x => f x - c) = probExp p f - c := by
    unfold probExp
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [hexp]; ring_nf

private lemma probCov_sub_const {α β : Type*} [Fintype α] [Fintype β] {γ : α × β → ℝ}
    (hγ : ∑ xy, γ xy = 1) (f : α → ℝ) (g : β → ℝ) (c d : ℝ) :
    probCov γ (fun x => f x - c) (fun y => g y - d) = probCov γ f g := by
  unfold probCov
  have h1 : ∑ x : α, margLeft γ x = 1 := by
    unfold margLeft; rw [← Fintype.sum_prod_type]; exact hγ
  have h2 : ∑ y : β, margRight γ y = 1 := by
    unfold margRight; rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact hγ
  have he1 : probExp (margLeft γ) (fun x => f x - c) = probExp (margLeft γ) f - c := by
    unfold probExp
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]
  have he2 : probExp (margRight γ) (fun y => g y - d) = probExp (margRight γ) g - d := by
    unfold probExp
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h2, one_mul]
  refine Finset.sum_congr rfl (fun xy _ => ?_)
  rw [he1, he2]; ring_nf

lemma probVar_eq_exp_sq_sub_sq {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : ∑ x, p x = 1) (f : α → ℝ) (c : ℝ) :
    probVar p f = ∑ x : α, p x * (f x - c) ^ 2 - (probExp p (fun x => f x - c)) ^ 2 := by
  rw [← probVar_sub_const hp f c]
  unfold probVar
  set f' : α → ℝ := fun x => f x - c
  set μ : ℝ := probExp p f'
  have hpt : ∀ x : α, p x * (f' x - μ) ^ 2 =
      p x * f' x ^ 2 - 2 * μ * (p x * f' x) + μ ^ 2 * p x := fun x => by ring
  rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hp, mul_one]
  change ∑ x : α, p x * f' x ^ 2 - 2 * μ * μ + μ ^ 2 = _
  ring

lemma probCov_eq_exp_prod_sub {α β : Type*} [Fintype α] [Fintype β] {γ : α × β → ℝ}
    (hγ : ∑ xy, γ xy = 1) (f : α → ℝ) (g : β → ℝ) (c d : ℝ) :
    probCov γ f g = ∑ xy : α × β, γ xy * ((f xy.1 - c) * (g xy.2 - d)) -
      probExp (margLeft γ) (fun x => f x - c) * probExp (margRight γ) (fun y => g y - d) := by
  rw [← probCov_sub_const hγ f g c d]
  unfold probCov
  set f' : α → ℝ := fun x => f x - c
  set g' : β → ℝ := fun y => g y - d
  set μ1 : ℝ := probExp (margLeft γ) f'
  set μ2 : ℝ := probExp (margRight γ) g'
  have hpt : ∀ xy : α × β, γ xy * ((f' xy.1 - μ1) * (g' xy.2 - μ2)) =
      γ xy * (f' xy.1 * g' xy.2) - μ2 * (γ xy * f' xy.1) - μ1 * (γ xy * g' xy.2) +
        (μ1 * μ2) * γ xy := fun xy => by ring
  rw [Finset.sum_congr rfl (fun xy _ => hpt xy), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hγ, mul_one]
  have hsum_f : ∑ xy : α × β, γ xy * f' xy.1 = μ1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_mul]
    rfl
  have hsum_g : ∑ xy : α × β, γ xy * g' xy.2 = μ2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    rfl
  rw [hsum_f, hsum_g]
  ring

private lemma probCov_smul_left {α β : Type*} [Fintype α] [Fintype β] (γ : α × β → ℝ)
    (c : ℝ) (f : α → ℝ) (g : β → ℝ) :
    probCov γ (fun x => c * f x) g = c * probCov γ f g := by
  unfold probCov probExp
  have he : ∑ x : α, margLeft γ x * (c * f x) = c * ∑ x : α, margLeft γ x * f x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by ring)
  rw [he, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun xy _ => by ring)

private lemma probCov_smul_right {α β : Type*} [Fintype α] [Fintype β] (γ : α × β → ℝ)
    (c : ℝ) (f : α → ℝ) (g : β → ℝ) :
    probCov γ f (fun y => c * g y) = c * probCov γ f g := by
  unfold probCov probExp
  have he : ∑ y : β, margRight γ y * (c * g y) = c * ∑ y : β, margRight γ y * g y := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring)
  rw [he, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun xy _ => by ring)

private lemma probVar_smul {α : Type*} [Fintype α] (p : α → ℝ) (c : ℝ) (f : α → ℝ) :
    probVar p (fun x => c * f x) = c ^ 2 * probVar p f := by
  unfold probVar probExp
  have he : ∑ x : α, p x * (c * f x) = c * ∑ x : α, p x * f x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by ring)
  rw [he, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => by ring)

lemma abs_probCov_le_sqrt {α β : Type*} [Fintype α] [Fintype β] {γ : α × β → ℝ}
    (hγ : IsProbDist γ) (f : α → ℝ) (g : β → ℝ) :
    |probCov γ f g| ≤ Real.sqrt (probVar (margLeft γ) f * probVar (margRight γ) g) := by
  have hcs := finset_cauchy_schwarz (Finset.univ : Finset (α × β))
    (fun xy => Real.sqrt (γ xy) * (f xy.1 - probExp (margLeft γ) f))
    (fun xy => Real.sqrt (γ xy) * (g xy.2 - probExp (margRight γ) g))
  have hsum_fg : ∑ xy : α × β,
      (Real.sqrt (γ xy) * (f xy.1 - probExp (margLeft γ) f)) *
        (Real.sqrt (γ xy) * (g xy.2 - probExp (margRight γ) g)) = probCov γ f g := by
    unfold probCov
    refine Finset.sum_congr rfl (fun xy _ => ?_)
    have heq : (Real.sqrt (γ xy) * (f xy.1 - probExp (margLeft γ) f)) *
        (Real.sqrt (γ xy) * (g xy.2 - probExp (margRight γ) g)) =
        (Real.sqrt (γ xy) * Real.sqrt (γ xy)) *
          ((f xy.1 - probExp (margLeft γ) f) * (g xy.2 - probExp (margRight γ) g)) := by ring
    rw [heq, Real.mul_self_sqrt (hγ.1 xy)]
  have hsum_f : ∑ xy : α × β,
      (Real.sqrt (γ xy) * (f xy.1 - probExp (margLeft γ) f)) ^ 2 = probVar (margLeft γ) f := by
    have hpt : ∀ xy : α × β, (Real.sqrt (γ xy) * (f xy.1 - probExp (margLeft γ) f)) ^ 2 =
        γ xy * (f xy.1 - probExp (margLeft γ) f) ^ 2 := fun xy => by
      rw [mul_pow, Real.sq_sqrt (hγ.1 xy)]
    rw [Finset.sum_congr rfl (fun xy _ => hpt xy), Fintype.sum_prod_type]
    unfold probVar margLeft
    refine Finset.sum_congr rfl (fun x _ => by rw [← Finset.sum_mul])
  have hsum_g : ∑ xy : α × β,
      (Real.sqrt (γ xy) * (g xy.2 - probExp (margRight γ) g)) ^ 2 = probVar (margRight γ) g := by
    have hpt : ∀ xy : α × β, (Real.sqrt (γ xy) * (g xy.2 - probExp (margRight γ) g)) ^ 2 =
        γ xy * (g xy.2 - probExp (margRight γ) g) ^ 2 := fun xy => by
      rw [mul_pow, Real.sq_sqrt (hγ.1 xy)]
    rw [Finset.sum_congr rfl (fun xy _ => hpt xy), Fintype.sum_prod_type, Finset.sum_comm]
    unfold probVar margRight
    refine Finset.sum_congr rfl (fun y _ => by rw [← Finset.sum_mul])
  rw [hsum_fg, hsum_f, hsum_g] at hcs
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hcs

private lemma indep_coupling_corr {α β : Type*} [Fintype α] [Fintype β] {p : α → ℝ} {q : β → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (f : α → ℝ) (g : β → ℝ) :
    let γ : α × β → ℝ := fun xy => p xy.1 * q xy.2
    IsProbDist γ ∧ margLeft γ = p ∧ margRight γ = q ∧ probCov γ f g = 0 := by
  intro γ
  have hγ : IsProbDist γ := ⟨fun xy => mul_nonneg (hp.1 _) (hq.1 _), by
    dsimp [γ]; rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hq.2, mul_one]; exact hp.2⟩
  have hml : margLeft γ = p := by
    ext x; dsimp [margLeft, γ]; rw [← Finset.mul_sum, hq.2, mul_one]
  have hmr : margRight γ = q := by
    ext y; dsimp [margRight, γ]; rw [← Finset.sum_mul, hp.2, one_mul]
  have hcov : probCov γ f g = 0 := by
    unfold probCov
    rw [hml, hmr, Fintype.sum_prod_type]
    have h1 : ∀ x : α, (∑ y : β, p x * q y *
        ((f x - probExp p f) * (g y - probExp q g))) =
        (p x * (f x - probExp p f)) * ∑ y : β, q y * (g y - probExp q g) := fun x => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring)
    have h2 : ∑ y : β, q y * (g y - probExp q g) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2, mul_one]
      change probExp q g - probExp q g = 0; ring
    simp_rw [h1, h2, mul_zero, Finset.sum_const_zero]
  exact ⟨hγ, hml, hmr, hcov⟩

private lemma no_common_center_indep_disagree {α : Type*} [Fintype α] [DecidableEq α]
    {p q : α → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hno : ∀ c : α, ¬ (3 / 4 ≤ p c ∧ 3 / 4 ≤ q c)) :
    ∑ x : α, p x * q x ≤ 3 / 4 := by
  by_cases hex : ∃ c : α, 3 / 4 ≤ p c
  · obtain ⟨c, hpc⟩ := hex
    have hqc : q c < 3 / 4 := lt_of_not_ge (fun h => hno c ⟨hpc, h⟩)
    have hpc1 : p c ≤ 1 := isProbDist_le_one hp c
    have hqc0 : 0 ≤ q c := hq.1 c
    have hrest : ∑ x ∈ Finset.univ.erase c, p x * q x ≤ (1 - p c) * (1 - q c) := by
      have hp_rest : ∑ x ∈ Finset.univ.erase c, p x = 1 - p c := by
        have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ c)
        linarith [hp.2]
      have hq_le : ∀ x ∈ Finset.univ.erase c, q x ≤ 1 - q c := fun x hx => by
        have hne : c ≠ x := (Finset.mem_erase.mp hx).1.symm
        have hsum := Finset.single_le_sum (fun y _ => hq.1 y) (Finset.mem_univ c)
        have h2 : q c + q x ≤ ∑ y : α, q y := by
          rw [← Finset.add_sum_erase Finset.univ q (Finset.mem_univ c)]
          exact add_le_add_left (Finset.single_le_sum (fun y _ => hq.1 y)
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ x⟩)) (q c)
        linarith [hq.2]
      calc
        ∑ x ∈ Finset.univ.erase c, p x * q x ≤
            ∑ x ∈ Finset.univ.erase c, p x * (1 - q c) :=
          Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hq_le x hx) (hp.1 x))
        _ = (1 - p c) * (1 - q c) := by rw [← Finset.sum_mul, hp_rest]
    rw [← Finset.add_sum_erase Finset.univ (fun x => p x * q x) (Finset.mem_univ c)]
    have hpoly : p c * q c + (1 - p c) * (1 - q c) ≤ 3 / 4 := by
      nlinarith
    linarith
  · have hp_le : ∀ x : α, p x ≤ 3 / 4 := fun x =>
      le_of_lt (lt_of_not_ge (fun h => hex ⟨x, h⟩))
    calc
      ∑ x : α, p x * q x ≤ ∑ x : α, (3 / 4 : ℝ) * q x :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hp_le x) (hq.1 x))
      _ = 3 / 4 := by rw [← Finset.mul_sum, hq.2, mul_one]

private lemma low_corr_tag_single_step {α : Type*} [Fintype α] [DecidableEq α]
    {p q : α → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hp_max : ∀ x, p x ≤ 1 / 4) (hq_max : ∀ x, q x ≤ 1 / 4)
    {γ : α × α → ℝ} (hγ : IsProbDist γ)
    (hml : ∀ x, ∑ y : α, γ (x, y) = p x)
    (hmr : ∀ y, ∑ x : α, γ (x, y) = q y)
    (hlow : ∀ x y, x ≠ y → (1 / 2 : ℝ) * p x * q y ≤ γ (x, y))
    (f g : α → ℝ) :
    |probCov γ f g| ≤ (3 / 4 : ℝ) * Real.sqrt (probVar p f * probVar q g) := by
  have hml_eq : margLeft γ = p := funext hml
  have hmr_eq : margRight γ = q := funext hmr
  have haux : ∀ (f' g' : α → ℝ), probVar p f' + probVar q g' - 2 * probCov γ f' g' ≥
      (1 / 4 : ℝ) * (probVar p f' + probVar q g') := by
    intro f' g'
    let f0 : α → ℝ := fun x => f' x - probExp p f'
    let g0 : α → ℝ := fun y => g' y - probExp q g'
    have hcov_eq : probCov γ f' g' = ∑ xy : α × α, γ xy * (f0 xy.1 * g0 xy.2) := by
      unfold probCov
      rw [hml_eq, hmr_eq]
      rfl
    have hvf_eq : probVar p f' = ∑ xy : α × α, γ xy * f0 xy.1 ^ 2 := by
      rw [Fintype.sum_prod_type]
      unfold probVar
      refine Finset.sum_congr rfl (fun x _ => by rw [← Finset.sum_mul, hml x])
    have hvg_eq : probVar q g' = ∑ xy : α × α, γ xy * g0 xy.2 ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      unfold probVar
      refine Finset.sum_congr rfl (fun y _ => by rw [← Finset.sum_mul, hmr y])
    have hsq_exp : ∑ xy : α × α, γ xy * (f0 xy.1 - g0 xy.2) ^ 2 =
        probVar p f' + probVar q g' - 2 * probCov γ f' g' := by
      rw [hvf_eq, hvg_eq, hcov_eq]
      have hpt : ∀ xy : α × α, γ xy * (f0 xy.1 - g0 xy.2) ^ 2 =
          γ xy * f0 xy.1 ^ 2 + γ xy * g0 xy.2 ^ 2 - 2 * (γ xy * (f0 xy.1 * g0 xy.2)) :=
        fun xy => by ring
      rw [Finset.sum_congr rfl (fun xy _ => hpt xy), Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    have hlow_sum : (1 / 2 : ℝ) * ∑ xy : α × α,
        (if xy.1 ≠ xy.2 then p xy.1 * q xy.2 * (f0 xy.1 - g0 xy.2) ^ 2 else 0) ≤
        ∑ xy : α × α, γ xy * (f0 xy.1 - g0 xy.2) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun xy _ => ?_)
      by_cases hne : xy.1 ≠ xy.2
      · simp only [hne, ↓reduceIte]
        have h1 := hlow xy.1 xy.2 hne
        have h2 : (1 / 2 : ℝ) * (p xy.1 * q xy.2 * (f0 xy.1 - g0 xy.2) ^ 2) =
            ((1 / 2 : ℝ) * p xy.1 * q xy.2) * (f0 xy.1 - g0 xy.2) ^ 2 := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      · simp only [hne, ↓reduceIte, mul_zero]
        exact mul_nonneg (hγ.1 xy) (sq_nonneg _)
    have hind_all : ∑ xy : α × α, p xy.1 * q xy.2 * (f0 xy.1 - g0 xy.2) ^ 2 =
        probVar p f' + probVar q g' := by
      have hf0_e : ∑ x : α, p x * f0 x = 0 := by
        dsimp [f0]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, mul_one]
        change probExp p f' - probExp p f' = 0; ring
      have hg0_e : ∑ y : α, q y * g0 y = 0 := by
        dsimp [g0]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2, mul_one]
        change probExp q g' - probExp q g' = 0; ring
      have hpt : ∀ xy : α × α, p xy.1 * q xy.2 * (f0 xy.1 - g0 xy.2) ^ 2 =
          (p xy.1 * f0 xy.1 ^ 2) * q xy.2 + p xy.1 * (q xy.2 * g0 xy.2 ^ 2) -
            2 * (p xy.1 * f0 xy.1) * (q xy.2 * g0 xy.2) := fun xy => by ring
      rw [Finset.sum_congr rfl (fun xy _ => hpt xy), Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      have h1 : ∑ x : α, ∑ y : α, (p x * f0 x ^ 2) * q y = probVar p f' := by
        simp_rw [← Finset.mul_sum, hq.2, mul_one]; rfl
      have h2 : ∑ x : α, ∑ y : α, p x * (q y * g0 y ^ 2) = probVar q g' := by
        simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, hp.2, one_mul]; rfl
      have h3 : ∑ x : α, ∑ y : α, 2 * (p x * f0 x) * (q y * g0 y) = 0 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, hg0_e, mul_zero, Finset.sum_const_zero]
      rw [h1, h2, h3, sub_zero]
    have hdiag_le : ∑ xy : α × α,
        (if xy.1 = xy.2 then p xy.1 * q xy.2 * (f0 xy.1 - g0 xy.2) ^ 2 else 0) ≤
        (1 / 2 : ℝ) * (probVar p f' + probVar q g') := by
      have hpt : ∀ xy : α × α,
          (if xy.1 = xy.2 then p xy.1 * q xy.2 * (f0 xy.1 - g0 xy.2) ^ 2 else 0) ≤
          if xy.1 = xy.2 then (1 / 2 : ℝ) * (p xy.1 * f0 xy.1 ^ 2 + q xy.2 * g0 xy.2 ^ 2)
            else 0 := by
        intro xy
        by_cases heq : xy.1 = xy.2
        · simp only [heq, ↓reduceIte]
          have hsq : (f0 xy.2 - g0 xy.2) ^ 2 ≤ 2 * f0 xy.2 ^ 2 + 2 * g0 xy.2 ^ 2 := by
            nlinarith [sq_nonneg (f0 xy.2 + g0 xy.2)]
          have hmul : p xy.2 * q xy.2 * (f0 xy.2 - g0 xy.2) ^ 2 ≤
              p xy.2 * q xy.2 * (2 * f0 xy.2 ^ 2 + 2 * g0 xy.2 ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (mul_nonneg (hp.1 _) (hq.1 _))
          have hq14 : q xy.2 * (2 * f0 xy.2 ^ 2) ≤ (1 / 2 : ℝ) * f0 xy.2 ^ 2 := by
            nlinarith [hq_max xy.2, sq_nonneg (f0 xy.2)]
          have hp14 : p xy.2 * (2 * g0 xy.2 ^ 2) ≤ (1 / 2 : ℝ) * g0 xy.2 ^ 2 := by
            nlinarith [hp_max xy.2, sq_nonneg (g0 xy.2)]
          have hm1 := mul_le_mul_of_nonneg_left hq14 (hp.1 xy.2)
          have hm2 := mul_le_mul_of_nonneg_left hp14 (hq.1 xy.2)
          linarith
        · simp [heq]
      refine le_trans (Finset.sum_le_sum (fun xy _ => hpt xy)) ?_
      rw [Fintype.sum_prod_type]
      have hcoll : ∑ x : α, ∑ y : α,
          (if x = y then (1 / 2 : ℝ) * (p x * f0 x ^ 2 + q y * g0 y ^ 2) else 0) =
          (1 / 2 : ℝ) * (probVar p f' + probVar q g') := by
        have hin : ∀ x : α, ∑ y : α,
            (if x = y then (1 / 2 : ℝ) * (p x * f0 x ^ 2 + q y * g0 y ^ 2) else 0) =
            (1 / 2 : ℝ) * (p x * f0 x ^ 2 + q x * g0 x ^ 2) := fun x => by
          rw [Finset.sum_eq_single x]
          · simp
          · intro y _ hne; simp [Ne.symm hne]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        rw [Finset.sum_congr rfl (fun x _ => hin x), ← Finset.mul_sum, Finset.sum_add_distrib]
        rfl
      rw [hcoll]
    have hsplit_all : ∑ xy : α × α, p xy.1 * q xy.2 * (f0 xy.1 - g0 xy.2) ^ 2 =
        (∑ xy : α × α, if xy.1 ≠ xy.2 then p xy.1 * q xy.2 * (f0 xy.1 - g0 xy.2) ^ 2 else 0) +
        ∑ xy : α × α, if xy.1 = xy.2 then p xy.1 * q xy.2 * (f0 xy.1 - g0 xy.2) ^ 2 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun xy _ => by by_cases h : xy.1 = xy.2 <;> simp [h])
    linarith
  have hcov_pos : ∀ f' g' : α → ℝ, 2 * probCov γ f' g' ≤
      (3 / 4 : ℝ) * (probVar p f' + probVar q g') := fun f' g' => by
    linarith [haux f' g']
  have hvf_nn : 0 ≤ probVar p f := probVar_nonneg hp.1 f
  have hvg_nn : 0 ≤ probVar q g := probVar_nonneg hq.1 g
  by_cases hzero : probVar p f = 0 ∨ probVar q g = 0
  · have hcs := abs_probCov_le_sqrt hγ f g
    rw [hml_eq, hmr_eq] at hcs
    rcases hzero with hf0 | hg0
    · rw [hf0, zero_mul, Real.sqrt_zero] at hcs ⊢; linarith
    · rw [hg0, mul_zero, Real.sqrt_zero] at hcs ⊢; linarith
  · push Not at hzero
    have hvf_pos : 0 < probVar p f := lt_of_le_of_ne hvf_nn (Ne.symm hzero.1)
    have hvg_pos : 0 < probVar q g := lt_of_le_of_ne hvg_nn (Ne.symm hzero.2)
    let a : ℝ := Real.sqrt (probVar p f)
    let b : ℝ := Real.sqrt (probVar q g)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr hvf_pos
    have hb_pos : 0 < b := Real.sqrt_pos.mpr hvg_pos
    have hva : probVar p (fun x => (1 / a) * f x) = 1 := by
      rw [probVar_smul, one_div, inv_pow, Real.sq_sqrt hvf_nn, inv_mul_cancel₀ hvf_pos.ne']
    have hvb : probVar q (fun y => (1 / b) * g y) = 1 := by
      rw [probVar_smul, one_div, inv_pow, Real.sq_sqrt hvg_nn, inv_mul_cancel₀ hvg_pos.ne']
    have hvb_neg : probVar q (fun y => (-1 / b) * g y) = 1 := by
      rw [probVar_smul]
      have hsq : (-1 / b) ^ 2 = (1 / b) ^ 2 := by ring
      rw [hsq, one_div, inv_pow, Real.sq_sqrt hvg_nn, inv_mul_cancel₀ hvg_pos.ne']
    have hp1 := hcov_pos (fun x => (1 / a) * f x) (fun y => (1 / b) * g y)
    have hp2 := hcov_pos (fun x => (1 / a) * f x) (fun y => (-1 / b) * g y)
    rw [hva, hvb, probCov_smul_left, probCov_smul_right] at hp1
    rw [hva, hvb_neg, probCov_smul_left, probCov_smul_right] at hp2
    have habs_norm : |probCov γ f g / (a * b)| ≤ 3 / 4 := by
      rw [abs_le]
      have h1 : (1 / a) * ((1 / b) * probCov γ f g) = probCov γ f g / (a * b) := by ring
      have h2 : (1 / a) * ((-1 / b) * probCov γ f g) = -(probCov γ f g / (a * b)) := by ring
      constructor <;> linarith
    have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
    rw [abs_div, abs_of_pos hab_pos, div_le_iff₀ hab_pos] at habs_norm
    have hsqrt_eq : a * b = Real.sqrt (probVar p f * probVar q g) :=
      (Real.sqrt_mul hvf_nn (probVar q g)).symm
    linarith [hsqrt_eq]

noncomputable def antiCenterCoupling {α : Type*} [Fintype α] [DecidableEq α]
    (c : α) (p q : α → ℝ) : α × α → ℝ := fun xy =>
  if xy.1 = c ∧ xy.2 = c then p c + q c - 1
  else if xy.2 = c then p xy.1
  else if xy.1 = c then q xy.2
  else 0

private lemma antiCenterCoupling_prop {α : Type*} [Fintype α] [DecidableEq α]
    (c : α) {p q : α → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hpc : 3 / 4 ≤ p c) (hqc : 3 / 4 ≤ q c) (f g : α → ℝ) :
    let γ := antiCenterCoupling c p q
    IsProbDist γ ∧
    (∀ x, margLeft γ x = p x) ∧
    (∀ y, margRight γ y = q y) ∧
    (∑ xy : α × α, γ xy * (if xy.1 ≠ xy.2 then (1 : ℝ) else 0) = (1 - p c) + (1 - q c)) ∧
    |probCov γ f g| ≤ (1 / 3 : ℝ) * Real.sqrt (probVar p f * probVar q g) := by
  intro γ
  have hml : ∀ x, ∑ y : α, γ (x, y) = p x := by
    intro x
    by_cases hx : x = c
    · subst hx
      rw [← Finset.add_sum_erase Finset.univ (fun y => γ (c, y)) (Finset.mem_univ c)]
      have hc : γ (c, c) = p c + q c - 1 := by simp [γ, antiCenterCoupling]
      have hrest : ∑ y ∈ Finset.univ.erase c, γ (c, y) = 1 - q c := by
        have hpt : ∀ y ∈ Finset.univ.erase c, γ (c, y) = q y := fun y hy => by
          have hne : y ≠ c := (Finset.mem_erase.mp hy).1
          simp [γ, antiCenterCoupling, hne]
        rw [Finset.sum_congr rfl hpt]
        have h := Finset.add_sum_erase Finset.univ q (Finset.mem_univ c)
        linarith [hq.2]
      linarith
    · rw [Finset.sum_eq_single c]
      · simp [γ, antiCenterCoupling, hx]
      · intro y _ hy
        simp [γ, antiCenterCoupling, hx, hy]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
  have hmr : ∀ y, ∑ x : α, γ (x, y) = q y := by
    intro y
    by_cases hy : y = c
    · subst hy
      rw [← Finset.add_sum_erase Finset.univ (fun x => γ (x, c)) (Finset.mem_univ c)]
      have hc : γ (c, c) = p c + q c - 1 := by simp [γ, antiCenterCoupling]
      have hrest : ∑ x ∈ Finset.univ.erase c, γ (x, c) = 1 - p c := by
        have hpt : ∀ x ∈ Finset.univ.erase c, γ (x, c) = p x := fun x hx => by
          have hne : x ≠ c := (Finset.mem_erase.mp hx).1
          simp [γ, antiCenterCoupling, hne]
        rw [Finset.sum_congr rfl hpt]
        have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ c)
        linarith [hp.2]
      linarith
    · rw [Finset.sum_eq_single c]
      · simp [γ, antiCenterCoupling, hy]
      · intro x _ hx
        simp [γ, antiCenterCoupling, hx, hy]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
  have hγ : IsProbDist γ := by
    refine ⟨fun xy => ?_, ?_⟩
    · dsimp [γ, antiCenterCoupling]
      split_ifs
      · linarith
      · exact hp.1 _
      · exact hq.1 _
      · exact le_rfl
    · rw [Fintype.sum_prod_type]
      simp_rw [hml]
      exact hp.2
  have hdis : ∑ xy : α × α, γ xy * (if xy.1 ≠ xy.2 then (1 : ℝ) else 0) =
      (1 - p c) + (1 - q c) := by
    have hdiag : ∑ xy : α × α, γ xy * (if xy.1 = xy.2 then (1 : ℝ) else 0) = p c + q c - 1 := by
      rw [Fintype.sum_prod_type]
      have hpt : ∀ x : α, (∑ y : α, γ (x, y) * (if x = y then (1 : ℝ) else 0)) =
          if x = c then p c + q c - 1 else 0 := by
        intro x
        rw [Finset.sum_eq_single x]
        · by_cases hx : x = c
          · subst hx; simp [γ, antiCenterCoupling]
          · simp [γ, antiCenterCoupling, hx]
        · intro y _ hy; simp [Ne.symm hy]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have htot : ∑ xy : α × α, γ xy =
        (∑ xy : α × α, γ xy * (if xy.1 ≠ xy.2 then (1 : ℝ) else 0)) +
        ∑ xy : α × α, γ xy * (if xy.1 = xy.2 then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun xy _ => by by_cases h : xy.1 = xy.2 <;> simp [h])
    rw [hγ.2, hdiag] at htot
    linarith
  have hcov_bound : |probCov γ f g| ≤ (1 / 3 : ℝ) * Real.sqrt (probVar p f * probVar q g) := by
    have hml_eq : margLeft γ = p := funext hml
    have hmr_eq : margRight γ = q := funext hmr
    rw [probCov_eq_exp_prod_sub hγ.2 f g (f c) (g c), hml_eq, hmr_eq]
    have hprod0 : ∑ xy : α × α, γ xy * ((f xy.1 - f c) * (g xy.2 - g c)) = 0 := by
      refine Finset.sum_eq_zero (fun xy _ => ?_)
      by_cases h1 : xy.1 = c
      · simp [h1]
      · by_cases h2 : xy.2 = c
        · simp [h2]
        · simp [γ, antiCenterCoupling, h1, h2]
    rw [hprod0, zero_sub, abs_neg, abs_mul]
    set A : ℝ := probExp p (fun x => f x - f c)
    set B : ℝ := probExp q (fun y => g y - g c)
    let α1 : ℝ := 1 - p c
    let β1 : ℝ := 1 - q c
    have hα_bnd : 0 ≤ α1 ∧ α1 ≤ 1 / 4 := ⟨sub_nonneg.mpr (isProbDist_le_one hp c), by linarith⟩
    have hβ_bnd : 0 ≤ β1 ∧ β1 ≤ 1 / 4 := ⟨sub_nonneg.mpr (isProbDist_le_one hq c), by linarith⟩
    have hA_sq : 3 * A ^ 2 ≤ probVar p f := by
      have hcs := finset_cauchy_schwarz (Finset.univ.erase c)
        (fun x => Real.sqrt (p x)) (fun x => Real.sqrt (p x) * (f x - f c))
      have hA_eq : A =
          ∑ x ∈ Finset.univ.erase c, Real.sqrt (p x) * (Real.sqrt (p x) * (f x - f c)) := by
        unfold probExp A
        rw [← Finset.add_sum_erase Finset.univ (fun x => p x * (f x - f c)) (Finset.mem_univ c)]
        simp only [sub_self, mul_zero, zero_add]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [← mul_assoc, Real.mul_self_sqrt (hp.1 x)]
      have hp_rest : ∑ x ∈ Finset.univ.erase c, Real.sqrt (p x) ^ 2 = α1 := by
        have hpt : ∀ x ∈ Finset.univ.erase c, Real.sqrt (p x) ^ 2 = p x := fun x _ =>
          Real.sq_sqrt (hp.1 x)
        rw [Finset.sum_congr rfl hpt]
        have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ c)
        linarith [hp.2]
      have hf_rest : ∑ x ∈ Finset.univ.erase c, (Real.sqrt (p x) * (f x - f c)) ^ 2 =
          ∑ x : α, p x * (f x - f c) ^ 2 := by
        have hpt : ∀ x ∈ Finset.univ.erase c, (Real.sqrt (p x) * (f x - f c)) ^ 2 =
            p x * (f x - f c) ^ 2 := fun x _ => by rw [mul_pow, Real.sq_sqrt (hp.1 x)]
        rw [Finset.sum_congr rfl hpt]
        rw [← Finset.add_sum_erase Finset.univ (fun x => p x * (f x - f c) ^ 2) (Finset.mem_univ c)]
        simp
      rw [← hA_eq, hp_rest, hf_rest] at hcs
      have hvar_eq := probVar_eq_exp_sq_sub_sq hp.2 f (f c)
      change probVar p f = ∑ x : α, p x * (f x - f c) ^ 2 - A ^ 2 at hvar_eq
      nlinarith
    have hB_sq : 3 * B ^ 2 ≤ probVar q g := by
      have hcs := finset_cauchy_schwarz (Finset.univ.erase c)
        (fun y => Real.sqrt (q y)) (fun y => Real.sqrt (q y) * (g y - g c))
      have hB_eq : B =
          ∑ y ∈ Finset.univ.erase c, Real.sqrt (q y) * (Real.sqrt (q y) * (g y - g c)) := by
        unfold probExp B
        rw [← Finset.add_sum_erase Finset.univ (fun y => q y * (g y - g c)) (Finset.mem_univ c)]
        simp only [sub_self, mul_zero, zero_add]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [← mul_assoc, Real.mul_self_sqrt (hq.1 y)]
      have hq_rest : ∑ y ∈ Finset.univ.erase c, Real.sqrt (q y) ^ 2 = β1 := by
        have hpt : ∀ y ∈ Finset.univ.erase c, Real.sqrt (q y) ^ 2 = q y := fun y _ =>
          Real.sq_sqrt (hq.1 y)
        rw [Finset.sum_congr rfl hpt]
        have h := Finset.add_sum_erase Finset.univ q (Finset.mem_univ c)
        linarith [hq.2]
      have hg_rest : ∑ y ∈ Finset.univ.erase c, (Real.sqrt (q y) * (g y - g c)) ^ 2 =
          ∑ y : α, q y * (g y - g c) ^ 2 := by
        have hpt : ∀ y ∈ Finset.univ.erase c, (Real.sqrt (q y) * (g y - g c)) ^ 2 =
            q y * (g y - g c) ^ 2 := fun y _ => by rw [mul_pow, Real.sq_sqrt (hq.1 y)]
        rw [Finset.sum_congr rfl hpt]
        rw [← Finset.add_sum_erase Finset.univ (fun y => q y * (g y - g c) ^ 2) (Finset.mem_univ c)]
        simp
      rw [← hB_eq, hq_rest, hg_rest] at hcs
      have hvar_eq := probVar_eq_exp_sq_sub_sq hq.2 g (g c)
      change probVar q g = ∑ y : α, q y * (g y - g c) ^ 2 - B ^ 2 at hvar_eq
      nlinarith
    have hmul_sq : (|A| * |B|) ^ 2 ≤ (1 / 9 : ℝ) * (probVar p f * probVar q g) := by
      calc
        (|A| * |B|) ^ 2 = A ^ 2 * B ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
        _ ≤ ((1 / 3 : ℝ) * probVar p f) * ((1 / 3 : ℝ) * probVar q g) :=
          mul_le_mul (by linarith) (by linarith) (sq_nonneg B) (by
            have := probVar_nonneg hp.1 f; positivity)
        _ = (1 / 9 : ℝ) * (probVar p f * probVar q g) := by ring
    have hrw := Real.sqrt_le_sqrt hmul_sq
    rw [Real.sqrt_sq (mul_nonneg (abs_nonneg A) (abs_nonneg B)),
      Real.sqrt_mul (by norm_num),
      show Real.sqrt (1 / 9 : ℝ) = 1 / 3 from by
        rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 from by norm_num, Real.sqrt_sq (by norm_num)]] at hrw
    exact hrw
  exact ⟨hγ, fun x => hml x, fun y => hmr y, hdis, hcov_bound⟩

def IsStepBoundedCorrCoupling :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] (ρ : ℝ),
      ((∀ i, α i) × (∀ i, α i) → ℝ) → Prop
  | 0, _, _, γ => IsProbDist γ
  | n + 1, α, ρ, γ =>
      let e := Fin.snocEquiv α
      let γ_init : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc) → ℝ :=
        fun xy => ∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, xy.1), e (b, xy.2))
      IsProbDist γ ∧
      IsStepBoundedCorrCoupling n (fun i => α i.castSucc) ρ γ_init ∧
      ∃ (p_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ)
        (q_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ),
        (∀ x, IsProbDist (p_step x)) ∧
        (∀ x', IsProbDist (q_step x')) ∧
        (∀ x a, margLeft γ (e (a, x)) = margLeft γ_init x * p_step x a) ∧
        (∀ x' b, margRight γ (e (b, x')) = margRight γ_init x' * q_step x' b) ∧
        (∀ x x', γ_init (x, x') ≠ 0 →
          let κ : α (Fin.last n) × α (Fin.last n) → ℝ :=
            fun ab => γ (e (ab.1, x), e (ab.2, x')) / γ_init (x, x')
          IsProbDist κ ∧
          (∀ a, margLeft κ a = p_step x a) ∧
          (∀ b, margRight κ b = q_step x' b) ∧
          (∀ f g : α (Fin.last n) → ℝ,
            |probCov κ f g| ≤ ρ * Real.sqrt (probVar (p_step x) f * probVar (q_step x') g)))

private lemma isProbDist_from_coupling_left {α β : Type*} [Fintype α] [Fintype β]
    {γ : α × β → ℝ} (hγ : IsProbDist γ) : IsProbDist (margLeft γ) :=
  margLeft_isProbDist hγ

lemma history_coupling_corr_bound :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] {ρ : ℝ} (hρ : 0 ≤ ρ)
      (γ : (∀ i, α i) × (∀ i, α i) → ℝ)
      (hγ : IsStepBoundedCorrCoupling N α ρ γ) (F G : (∀ i, α i) → ℝ),
      |probCov γ F G| ≤ ρ * Real.sqrt (probVar (margLeft γ) F * probVar (margRight γ) G)
  | 0, α, _, ρ, hρ, γ, hγ, F, G => by
      have hp_l := margLeft_isProbDist hγ
      have hp_r := margRight_isProbDist hγ
      have huniq : ∀ x y : ∀ i : Fin 0, α i, x = y := fun x y => by ext i; exact Fin.elim0 i
      let x0 : ∀ i : Fin 0, α i := fun i => Fin.elim0 i
      have hcov0 : probCov γ F G = 0 := by
        unfold probCov probExp
        refine Finset.sum_eq_zero (fun xy _ => ?_)
        have hx : xy.1 = x0 := huniq _ _
        have hy : xy.2 = x0 := huniq _ _
        have he1 : ∑ x : ∀ i : Fin 0, α i, margLeft γ x * F x = F x0 := by
          rw [Finset.sum_eq_single x0]
          · have hm1 : margLeft γ x0 = 1 := by
              have h := hp_l.2
              rw [Finset.sum_eq_single x0] at h
              · exact h
              · intro x _ hne; exact (hne (huniq x x0)).elim
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            rw [hm1, one_mul]
          · intro x _ hne; exact (hne (huniq x x0)).elim
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        have he2 : ∑ y : ∀ i : Fin 0, α i, margRight γ y * G y = G x0 := by
          rw [Finset.sum_eq_single x0]
          · have hm1 : margRight γ x0 = 1 := by
              have h := hp_r.2
              rw [Finset.sum_eq_single x0] at h
              · exact h
              · intro y _ hne; exact (hne (huniq y x0)).elim
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            rw [hm1, one_mul]
          · intro y _ hne; exact (hne (huniq y x0)).elim
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        rw [he1, he2, hx, hy, sub_self, zero_mul, mul_zero]
      rw [hcov0, abs_zero]
      exact mul_nonneg hρ (Real.sqrt_nonneg _)
  | n + 1, α, _, ρ, hρ, γ, hγ, F, G => by
      rcases hγ with ⟨hγ_prob, hγ_init, p_step, q_step, hp_s, hq_s, hpf, hqf, hstep⟩
      let e := Fin.snocEquiv α
      let γ_init : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc) → ℝ :=
        fun xy => ∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, xy.1), e (b, xy.2))
      have hγ_init_prob : IsProbDist γ_init := by
        refine ⟨fun xy => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hγ_prob.1 _)),
          ?_⟩
        dsimp [γ_init]
        rw [Fintype.sum_prod_type]
        have he_prod : ((α (Fin.last n) × (∀ i : Fin n, α i.castSucc)) ×
            (α (Fin.last n) × (∀ i : Fin n, α i.castSucc))) ≃
            ((∀ i, α i) × (∀ i, α i)) := Equiv.prodCongr e e
        calc
          ∑ x : ∀ i : Fin n, α i.castSucc, ∑ x' : ∀ i : Fin n, α i.castSucc,
              ∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, x), e (b, x'))
              = ∑ p1 : α (Fin.last n) × (∀ i : Fin n, α i.castSucc),
                  ∑ p2 : α (Fin.last n) × (∀ i : Fin n, α i.castSucc), γ (e p1, e p2) := by
                rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun a _ => ?_)
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun x _ => ?_)
                rw [Finset.sum_comm]
          _ = ∑ z : (∀ i, α i) × (∀ i, α i), γ z := by
                rw [← Fintype.sum_prod_type]
                exact Fintype.sum_equiv he_prod _ _ (fun _ => rfl)
          _ = 1 := hγ_prob.2
      let p_init := margLeft γ_init
      let q_init := margRight γ_init
      have hp_init : IsProbDist p_init := margLeft_isProbDist hγ_init_prob
      have hq_init : IsProbDist q_init := margRight_isProbDist hγ_init_prob
      let F_bar : (∀ i : Fin n, α i.castSucc) → ℝ := fun x =>
        ∑ a : α (Fin.last n), p_step x a * F (e (a, x))
      let G_bar : (∀ i : Fin n, α i.castSucc) → ℝ := fun x' =>
        ∑ b : α (Fin.last n), q_step x' b * G (e (b, x'))
      have hEF : probExp (margLeft γ) F = probExp p_init F_bar := by
        unfold probExp
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        have hpt : ∀ a : α (Fin.last n), margLeft γ (e (a, x)) * F (e (a, x)) =
            p_init x * (p_step x a * F (e (a, x))) := fun a => by rw [hpf x a]; ring
        rw [Finset.sum_congr rfl (fun a _ => hpt a), ← Finset.mul_sum]
      have hEG : probExp (margRight γ) G = probExp q_init G_bar := by
        unfold probExp
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x' _ => ?_)
        have hpt : ∀ b : α (Fin.last n), margRight γ (e (b, x')) * G (e (b, x')) =
            q_init x' * (q_step x' b * G (e (b, x'))) := fun b => by rw [hqf x' b]; ring
        rw [Finset.sum_congr rfl (fun b _ => hpt b), ← Finset.mul_sum]
      have hVarF : probVar (margLeft γ) F = probVar p_init F_bar +
          ∑ x : ∀ i : Fin n, α i.castSucc,
            p_init x * probVar (p_step x) (fun a => F (e (a, x))) := by
        unfold probVar
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm, hEF]
        have hpt : ∀ x : ∀ i : Fin n, α i.castSucc,
            (∑ a : α (Fin.last n),
              margLeft γ (e (a, x)) * (F (e (a, x)) - probExp p_init F_bar) ^ 2) =
            p_init x * (F_bar x - probExp p_init F_bar) ^ 2 +
              p_init x * probVar (p_step x) (fun a => F (e (a, x))) := by
          intro x
          have hsum_a : ∑ a : α (Fin.last n),
              margLeft γ (e (a, x)) * (F (e (a, x)) - probExp p_init F_bar) ^ 2 =
              p_init x * ∑ a : α (Fin.last n), p_step x a *
                ((F (e (a, x)) - F_bar x) + (F_bar x - probExp p_init F_bar)) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun a _ => by rw [hpf x a]; ring)
          have h0 : ∑ a : α (Fin.last n), p_step x a * (F (e (a, x)) - F_bar x) = 0 := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hp_s x).2, mul_one]
            change F_bar x - F_bar x = 0; ring
          have hexp : ∑ a : α (Fin.last n), p_step x a *
              ((F (e (a, x)) - F_bar x) + (F_bar x - probExp p_init F_bar)) ^ 2 =
              probVar (p_step x) (fun a => F (e (a, x))) +
                (F_bar x - probExp p_init F_bar) ^ 2 := by
            have hpt2 : ∀ a : α (Fin.last n),
                p_step x a * ((F (e (a, x)) - F_bar x) + (F_bar x - probExp p_init F_bar)) ^ 2 =
                p_step x a * (F (e (a, x)) - F_bar x) ^ 2 +
                  (2 * (F_bar x - probExp p_init F_bar)) * (p_step x a * (F (e (a, x)) - F_bar x)) +
                  p_step x a * (F_bar x - probExp p_init F_bar) ^ 2 := fun a => by ring
            rw [Finset.sum_congr rfl (fun a _ => hpt2 a), Finset.sum_add_distrib,
              Finset.sum_add_distrib, ← Finset.mul_sum, h0, mul_zero, add_zero, ← Finset.sum_mul,
              (hp_s x).2, one_mul]
            rfl
          rw [hsum_a, hexp]
          ring
        rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib]
      have hVarG : probVar (margRight γ) G = probVar q_init G_bar +
          ∑ x' : ∀ i : Fin n, α i.castSucc,
            q_init x' * probVar (q_step x') (fun b => G (e (b, x'))) := by
        unfold probVar
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm, hEG]
        have hpt : ∀ x' : ∀ i : Fin n, α i.castSucc,
            (∑ b : α (Fin.last n), margRight γ (e (b, x')) *
              (G (e (b, x')) - probExp q_init G_bar) ^ 2) =
            q_init x' * (G_bar x' - probExp q_init G_bar) ^ 2 +
              q_init x' * probVar (q_step x') (fun b => G (e (b, x'))) := by
          intro x'
          have hsum_b : ∑ b : α (Fin.last n),
              margRight γ (e (b, x')) * (G (e (b, x')) - probExp q_init G_bar) ^ 2 =
              q_init x' * ∑ b : α (Fin.last n), q_step x' b *
                ((G (e (b, x')) - G_bar x') + (G_bar x' - probExp q_init G_bar)) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun b _ => by rw [hqf x' b]; ring)
          have h0 : ∑ b : α (Fin.last n), q_step x' b * (G (e (b, x')) - G_bar x') = 0 := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hq_s x').2, mul_one]
            change G_bar x' - G_bar x' = 0; ring
          have hexp : ∑ b : α (Fin.last n), q_step x' b *
              ((G (e (b, x')) - G_bar x') + (G_bar x' - probExp q_init G_bar)) ^ 2 =
              probVar (q_step x') (fun b => G (e (b, x'))) +
                (G_bar x' - probExp q_init G_bar) ^ 2 := by
            have hpt2 : ∀ b : α (Fin.last n),
                q_step x' b * ((G (e (b, x')) - G_bar x') + (G_bar x' - probExp q_init G_bar)) ^ 2 =
                q_step x' b * (G (e (b, x')) - G_bar x') ^ 2 +
                  (2 * (G_bar x' - probExp q_init G_bar)) *
                    (q_step x' b * (G (e (b, x')) - G_bar x')) +
                  q_step x' b * (G_bar x' - probExp q_init G_bar) ^ 2 := fun b => by ring
            rw [Finset.sum_congr rfl (fun b _ => hpt2 b), Finset.sum_add_distrib,
              Finset.sum_add_distrib, ← Finset.mul_sum, h0, mul_zero, add_zero, ← Finset.sum_mul,
              (hq_s x').2, one_mul]
            rfl
          rw [hsum_b, hexp]
          ring
        rw [Finset.sum_congr rfl (fun x' _ => hpt x'), Finset.sum_add_distrib]
      have hCov_split : probCov γ F G = probCov γ_init F_bar G_bar +
          ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
            if γ_init xy = 0 then 0 else γ_init xy *
              probCov (fun ab => γ (e (ab.1, xy.1), e (ab.2, xy.2)) / γ_init xy)
                (fun a => F (e (a, xy.1))) (fun b => G (e (b, xy.2))) := by
        unfold probCov
        rw [hEF, hEG]
        let he_prod : ((α (Fin.last n) × (∀ i : Fin n, α i.castSucc)) ×
            (α (Fin.last n) × (∀ i : Fin n, α i.castSucc))) ≃
            ((∀ i, α i) × (∀ i, α i)) := Equiv.prodCongr e e
        rw [← Equiv.sum_comp he_prod, Fintype.sum_prod_type, Fintype.sum_prod_type,
          Fintype.sum_prod_type]
        rw [Fintype.sum_prod_type]
        have hreord : (∑ a : α (Fin.last n), ∑ x : ∀ i : Fin n, α i.castSucc,
            ∑ b : α (Fin.last n), ∑ x' : ∀ i : Fin n, α i.castSucc,
              γ (e (a, x), e (b, x')) * ((F (e (a, x)) - probExp p_init F_bar) *
                (G (e (b, x')) - probExp q_init G_bar))) =
            ∑ x : ∀ i : Fin n, α i.castSucc, ∑ x' : ∀ i : Fin n, α i.castSucc,
              ∑ a : α (Fin.last n), ∑ b : α (Fin.last n),
                γ (e (a, x), e (b, x')) * ((F (e (a, x)) - probExp p_init F_bar) *
                  (G (e (b, x')) - probExp q_init G_bar)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x' _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.sum_comm]
        have hreord2 : (∑ x : ∀ i : Fin n, α i.castSucc, ∑ x' : ∀ i : Fin n, α i.castSucc,
            γ_init (x, x') * ((F_bar x - probExp p_init F_bar) *
              (G_bar x' - probExp q_init G_bar))) =
            ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
              γ_init xy * ((F_bar xy.1 - probExp p_init F_bar) *
                (G_bar xy.2 - probExp q_init G_bar)) := by
          rw [Fintype.sum_prod_type]
        rw [hreord, ← hreord2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun x' _ => ?_)
        by_cases h0 : γ_init (x, x') = 0
        · have hγ0 : ∀ a b, γ (e (a, x), e (b, x')) = 0 := fun a b => by
            have hle1 : ∑ b' : α (Fin.last n), γ (e (a, x), e (b', x')) ≤ γ_init (x, x') :=
              Finset.single_le_sum (fun a' _ => Finset.sum_nonneg (fun _ _ => hγ_prob.1 _))
                (Finset.mem_univ a)
            have hle2 : γ (e (a, x), e (b, x')) ≤
                ∑ b' : α (Fin.last n), γ (e (a, x), e (b', x')) :=
              Finset.single_le_sum (fun _ _ => hγ_prob.1 _) (Finset.mem_univ b)
            linarith [hγ_prob.1 (e (a, x), e (b, x'))]
          simp [h0, hγ0]
        · simp only [h0, ↓reduceIte]
          obtain ⟨hκ_prob, hκl, hκr, _⟩ := hstep x x' h0
          let κ : α (Fin.last n) × α (Fin.last n) → ℝ :=
            fun ab => γ (e (ab.1, x), e (ab.2, x')) / γ_init (x, x')
          have hml_κ : margLeft κ = p_step x := funext hκl
          have hmr_κ : margRight κ = q_step x' := funext hκr
          have hcov_κ : γ_init (x, x') * probCov κ
              (fun a => F (e (a, x))) (fun b => G (e (b, x'))) =
              ∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, x), e (b, x')) *
                ((F (e (a, x)) - F_bar x) * (G (e (b, x')) - G_bar x')) := by
            unfold probCov
            rw [hml_κ, hmr_κ, Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            dsimp [κ, F_bar, G_bar]
            field_simp [h0]
          have hcross1 : ∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, x), e (b, x')) *
              ((F (e (a, x)) - F_bar x) * (G_bar x' - probExp q_init G_bar)) = 0 := by
            have hpt : ∀ a : α (Fin.last n), (∑ b : α (Fin.last n), γ (e (a, x), e (b, x')) *
                ((F (e (a, x)) - F_bar x) * (G_bar x' - probExp q_init G_bar))) =
                γ_init (x, x') * (p_step x a * (F (e (a, x)) - F_bar x)) *
                  (G_bar x' - probExp q_init G_bar) := fun a => by
              have hsum_b : ∑ b : α (Fin.last n), γ (e (a, x), e (b, x')) =
                  γ_init (x, x') * p_step x a := by
                have := hκl a
                unfold margLeft at this
                rw [← finset_sum_div, div_eq_iff h0, mul_comm] at this
                exact this
              calc
                ∑ b : α (Fin.last n), γ (e (a, x), e (b, x')) *
                    ((F (e (a, x)) - F_bar x) * (G_bar x' - probExp q_init G_bar)) =
                    (∑ b : α (Fin.last n), γ (e (a, x), e (b, x'))) *
                      ((F (e (a, x)) - F_bar x) * (G_bar x' - probExp q_init G_bar)) := by
                  rw [Finset.sum_mul]
                _ = γ_init (x, x') * (p_step x a * (F (e (a, x)) - F_bar x)) *
                      (G_bar x' - probExp q_init G_bar) := by rw [hsum_b]; ring
            rw [Finset.sum_congr rfl (fun a _ => hpt a)]
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
            have h0_a : ∑ a : α (Fin.last n), p_step x a * (F (e (a, x)) - F_bar x) = 0 := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hp_s x).2, mul_one]
              change F_bar x - F_bar x = 0; ring
            rw [h0_a, zero_mul, mul_zero]
          have hcross2 : ∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, x), e (b, x')) *
              ((F_bar x - probExp p_init F_bar) * (G (e (b, x')) - G_bar x')) = 0 := by
            rw [Finset.sum_comm]
            have hpt : ∀ b : α (Fin.last n), (∑ a : α (Fin.last n), γ (e (a, x), e (b, x')) *
                ((F_bar x - probExp p_init F_bar) * (G (e (b, x')) - G_bar x'))) =
                γ_init (x, x') * (F_bar x - probExp p_init F_bar) *
                  (q_step x' b * (G (e (b, x')) - G_bar x')) := fun b => by
              have hsum_a : ∑ a : α (Fin.last n), γ (e (a, x), e (b, x')) =
                  γ_init (x, x') * q_step x' b := by
                have := hκr b
                unfold margRight at this
                rw [← finset_sum_div, div_eq_iff h0, mul_comm] at this
                exact this
              calc
                ∑ a : α (Fin.last n), γ (e (a, x), e (b, x')) *
                    ((F_bar x - probExp p_init F_bar) * (G (e (b, x')) - G_bar x')) =
                    (∑ a : α (Fin.last n), γ (e (a, x), e (b, x'))) *
                      ((F_bar x - probExp p_init F_bar) * (G (e (b, x')) - G_bar x')) := by
                  rw [Finset.sum_mul]
                _ = γ_init (x, x') * (F_bar x - probExp p_init F_bar) *
                      (q_step x' b * (G (e (b, x')) - G_bar x')) := by rw [hsum_a]; ring
            rw [Finset.sum_congr rfl (fun b _ => hpt b), ← Finset.mul_sum]
            have h0_b : ∑ b : α (Fin.last n), q_step x' b * (G (e (b, x')) - G_bar x') = 0 := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hq_s x').2, mul_one]
              change G_bar x' - G_bar x' = 0; ring
            rw [h0_b, mul_zero]
          have hconst_ab : ∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, x), e (b, x')) *
              ((F_bar x - probExp p_init F_bar) * (G_bar x' - probExp q_init G_bar)) =
              γ_init (x, x') * ((F_bar x - probExp p_init F_bar) *
                (G_bar x' - probExp q_init G_bar)) := by
            simp_rw [← Finset.sum_mul]; rfl
          have hdecomp : ∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, x), e (b, x')) *
              ((F (e (a, x)) - probExp p_init F_bar) *
                (G (e (b, x')) - probExp q_init G_bar)) =
              (∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, x), e (b, x')) *
                ((F_bar x - probExp p_init F_bar) * (G_bar x' - probExp q_init G_bar))) +
              (∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, x), e (b, x')) *
                ((F (e (a, x)) - F_bar x) * (G_bar x' - probExp q_init G_bar))) +
              (∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, x), e (b, x')) *
                ((F_bar x - probExp p_init F_bar) * (G (e (b, x')) - G_bar x'))) +
              (∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, x), e (b, x')) *
                ((F (e (a, x)) - F_bar x) * (G (e (b, x')) - G_bar x'))) := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
          rw [hdecomp, hconst_ab, hcross1, hcross2, add_zero, add_zero, hcov_κ]
      have hih := history_coupling_corr_bound n (fun i => α i.castSucc) hρ γ_init
        hγ_init F_bar G_bar
      let A1 : ℝ := probVar p_init F_bar
      let B1 : ℝ := probVar q_init G_bar
      let A2 : ℝ := ∑ x : ∀ i : Fin n, α i.castSucc,
        p_init x * probVar (p_step x) (fun a => F (e (a, x)))
      let B2 : ℝ := ∑ x' : ∀ i : Fin n, α i.castSucc,
        q_init x' * probVar (q_step x') (fun b => G (e (b, x')))
      have hA1_nn : 0 ≤ A1 := probVar_nonneg hp_init.1 F_bar
      have hB1_nn : 0 ≤ B1 := probVar_nonneg hq_init.1 G_bar
      have hA2_nn : 0 ≤ A2 := Finset.sum_nonneg (fun x _ =>
        mul_nonneg (hp_init.1 x) (probVar_nonneg (hp_s x).1 _))
      have hB2_nn : 0 ≤ B2 := Finset.sum_nonneg (fun x' _ =>
        mul_nonneg (hq_init.1 x') (probVar_nonneg (hq_s x').1 _))
      have hstep_abs : |∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
          if γ_init xy = 0 then 0 else γ_init xy *
            probCov (fun ab => γ (e (ab.1, xy.1), e (ab.2, xy.2)) / γ_init xy)
              (fun a => F (e (a, xy.1))) (fun b => G (e (b, xy.2)))| ≤
          ρ * Real.sqrt (A2 * B2) := by
        have h1 : |∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
            if γ_init xy = 0 then 0 else γ_init xy *
              probCov (fun ab => γ (e (ab.1, xy.1), e (ab.2, xy.2)) / γ_init xy)
                (fun a => F (e (a, xy.1))) (fun b => G (e (b, xy.2)))| ≤
            ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
              ρ * (Real.sqrt (γ_init xy * probVar (p_step xy.1) (fun a => F (e (a, xy.1)))) *
                Real.sqrt (γ_init xy * probVar (q_step xy.2) (fun b => G (e (b, xy.2))))) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun xy _ => ?_))
          by_cases h0 : γ_init xy = 0
          · simp only [h0, ↓reduceIte, abs_zero, zero_mul, Real.sqrt_zero]
            positivity
          · simp only [h0, ↓reduceIte, abs_mul, abs_of_nonneg (hγ_init_prob.1 xy)]
            have hb := (hstep xy.1 xy.2 h0).2.2.2 (fun a => F (e (a, xy.1)))
              (fun b => G (e (b, xy.2)))
            have hmul := mul_le_mul_of_nonneg_left hb (hγ_init_prob.1 xy)
            have hrw : γ_init xy * (ρ * Real.sqrt (probVar (p_step xy.1)
                (fun a => F (e (a, xy.1))) * probVar (q_step xy.2)
                (fun b => G (e (b, xy.2))))) =
                ρ * (Real.sqrt (γ_init xy * probVar (p_step xy.1) (fun a => F (e (a, xy.1)))) *
                  Real.sqrt (γ_init xy * probVar (q_step xy.2)
                    (fun b => G (e (b, xy.2))))) := by
              rw [Real.sqrt_mul (hγ_init_prob.1 xy), Real.sqrt_mul (hγ_init_prob.1 xy),
                Real.sqrt_mul (probVar_nonneg (hp_s xy.1).1 _)]
              have heq_sq : Real.sqrt (γ_init xy) * Real.sqrt (γ_init xy) = γ_init xy :=
                Real.mul_self_sqrt (hγ_init_prob.1 xy)
              calc
                γ_init xy * (ρ * (Real.sqrt (probVar (p_step xy.1) _) *
                    Real.sqrt (probVar (q_step xy.2) _)))
                    = ρ * ((Real.sqrt (γ_init xy) * Real.sqrt (γ_init xy)) *
                        (Real.sqrt (probVar (p_step xy.1) _) *
                          Real.sqrt (probVar (q_step xy.2) _))) := by rw [heq_sq]; ring
                _ = ρ * (Real.sqrt (γ_init xy) * Real.sqrt (probVar (p_step xy.1) _) *
                      (Real.sqrt (γ_init xy) * Real.sqrt (probVar (q_step xy.2) _))) := by ring
            linarith
        have hcs := finset_cauchy_schwarz
          (Finset.univ : Finset ((∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc)))
          (fun xy => Real.sqrt (γ_init xy * probVar (p_step xy.1) (fun a => F (e (a, xy.1)))))
          (fun xy => Real.sqrt (γ_init xy * probVar (q_step xy.2) (fun b => G (e (b, xy.2)))))
        have hsq1 : ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
            Real.sqrt (γ_init xy * probVar (p_step xy.1) (fun a => F (e (a, xy.1)))) ^ 2 = A2 := by
          have hpt : ∀ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
              Real.sqrt (γ_init xy * probVar (p_step xy.1) (fun a => F (e (a, xy.1)))) ^ 2 =
              γ_init xy * probVar (p_step xy.1) (fun a => F (e (a, xy.1))) := fun xy =>
            Real.sq_sqrt (mul_nonneg (hγ_init_prob.1 xy) (probVar_nonneg (hp_s xy.1).1 _))
          rw [Finset.sum_congr rfl (fun xy _ => hpt xy), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun x _ => by rw [← Finset.sum_mul]; rfl)
        have hsq2 : ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
            Real.sqrt (γ_init xy * probVar (q_step xy.2) (fun b => G (e (b, xy.2)))) ^ 2 = B2 := by
          have hpt : ∀ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
              Real.sqrt (γ_init xy * probVar (q_step xy.2) (fun b => G (e (b, xy.2)))) ^ 2 =
              γ_init xy * probVar (q_step xy.2) (fun b => G (e (b, xy.2))) := fun xy =>
            Real.sq_sqrt (mul_nonneg (hγ_init_prob.1 xy) (probVar_nonneg (hq_s xy.2).1 _))
          rw [Finset.sum_congr rfl (fun xy _ => hpt xy), Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x' _ => by rw [← Finset.sum_mul]; rfl)
        rw [hsq1, hsq2] at hcs
        have hsqrt_cs : ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
            Real.sqrt (γ_init xy * probVar (p_step xy.1) (fun a => F (e (a, xy.1)))) *
              Real.sqrt (γ_init xy * probVar (q_step xy.2) (fun b => G (e (b, xy.2)))) ≤
            Real.sqrt (A2 * B2) := by
          have hnn : 0 ≤ ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
              Real.sqrt (γ_init xy * probVar (p_step xy.1) (fun a => F (e (a, xy.1)))) *
                Real.sqrt (γ_init xy * probVar (q_step xy.2) (fun b => G (e (b, xy.2)))) :=
            Finset.sum_nonneg (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          rw [← Real.sqrt_sq hnn]
          exact Real.sqrt_le_sqrt hcs
        rw [← Finset.mul_sum] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_left hsqrt_cs hρ)
      have htri : |probCov γ F G| ≤ ρ * (Real.sqrt (A1 * B1) + Real.sqrt (A2 * B2)) := by
        rw [hCov_split]
        exact le_trans (abs_add_le _ _) (by linarith [hih, hstep_abs])
      have hpair : Real.sqrt (A1 * B1) + Real.sqrt (A2 * B2) ≤
          Real.sqrt ((A1 + A2) * (B1 + B2)) := by
        have hnn : 0 ≤ Real.sqrt (A1 * B1) + Real.sqrt (A2 * B2) :=
          add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        rw [← Real.sqrt_sq hnn]
        refine Real.sqrt_le_sqrt ?_
        have hsq_sum : (Real.sqrt (A1 * B1) + Real.sqrt (A2 * B2)) ^ 2 =
            A1 * B1 + A2 * B2 + 2 * (Real.sqrt (A1 * B2) * Real.sqrt (A2 * B1)) := by
          rw [add_sq, Real.sq_sqrt (mul_nonneg hA1_nn hB1_nn),
            Real.sq_sqrt (mul_nonneg hA2_nn hB2_nn)]
          have hm1 : Real.sqrt (A1 * B1) * Real.sqrt (A2 * B2) =
              Real.sqrt (A1 * B2) * Real.sqrt (A2 * B1) := by
            rw [Real.sqrt_mul hA1_nn, Real.sqrt_mul hA2_nn, Real.sqrt_mul hA1_nn,
              Real.sqrt_mul hA2_nn]
            ring
          linarith
        have h2le : 2 * (Real.sqrt (A1 * B2) * Real.sqrt (A2 * B1)) ≤ A1 * B2 + A2 * B1 := by
          nlinarith [sq_nonneg (Real.sqrt (A1 * B2) - Real.sqrt (A2 * B1)),
            Real.sq_sqrt (mul_nonneg hA1_nn hB2_nn), Real.sq_sqrt (mul_nonneg hA2_nn hB1_nn)]
        linarith
      rw [hVarF, hVarG]
      exact le_trans htri (mul_le_mul_of_nonneg_left hpair hρ)

private lemma low_corr_history_mode_bound {Ω : Type*} [Fintype Ω]
    {γ : Ω × Ω → ℝ} (hγ : IsProbDist γ) {p : Ω → ℝ}
    (hml : margLeft γ = p) (hmr : margRight γ = p)
    (θ : Ω → ℝ) (hθ01 : ∀ x, θ x = 0 ∨ θ x = 1)
    (hcorr : |probCov γ θ θ| ≤ (3 / 4 : ℝ) * Real.sqrt (probVar p θ * probVar p θ)) :
    let eθ := probExp p θ
    let S : ℝ := if 1 / 2 ≤ eθ then 1 else 0
    let m : ℝ := min eθ (1 - eθ)
    probExp p (fun x => |θ x - S|) = m ∧
    m / 4 ≤ ∑ xy : Ω × Ω, γ xy * |θ xy.1 - θ xy.2| := by
  intro eθ S m
  have hp : IsProbDist p := hml ▸ margLeft_isProbDist hγ
  have heθ_bnd : 0 ≤ eθ ∧ eθ ≤ 1 := by
    have h0 : ∀ x, 0 ≤ p x * θ x := fun x =>
      mul_nonneg (hp.1 x) (by rcases hθ01 x with h | h <;> linarith)
    have h1 : ∀ x, p x * θ x ≤ p x := fun x =>
      mul_le_of_le_one_right (hp.1 x) (by rcases hθ01 x with h | h <;> linarith)
    exact ⟨Finset.sum_nonneg (fun x _ => h0 x),
      le_trans (Finset.sum_le_sum (fun x _ => h1 x)) hp.2.le⟩
  have hm_eq : probExp p (fun x => |θ x - S|) = m := by
    by_cases hS : 1 / 2 ≤ eθ
    · have hS1 : S = 1 := by dsimp [S]; simp [hS]
      have hm1 : m = 1 - eθ := min_eq_right (by linarith)
      rw [hS1, hm1]
      unfold probExp
      have hpt : ∀ x : Ω, p x * |θ x - 1| = p x - p x * θ x := fun x => by
        rcases hθ01 x with h | h
        · rw [h]; norm_num
        · rw [h]; norm_num
      rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib, hp.2]
      rfl
    · have hS0 : S = 0 := by dsimp [S]; simp [hS]
      have hm0 : m = eθ := min_eq_left (by linarith)
      rw [hS0, hm0]
      unfold probExp
      have hpt : ∀ x : Ω, p x * |θ x - 0| = p x * θ x := fun x => by
        rcases hθ01 x with h | h
        · rw [h]; norm_num
        · rw [h]; norm_num
      rw [Finset.sum_congr rfl (fun x _ => hpt x)]
      rfl
  have hvar_eq : probVar p θ = eθ * (1 - eθ) := by
    have hsq : ∀ x : Ω, θ x ^ 2 = θ x := fun x => by
      rcases hθ01 x with h | h <;> simp [h]
    have hvar := probVar_eq_exp_sq_sub_sq hp.2 θ 0
    have he0 : probExp p (fun x => θ x - 0) = eθ := by
      unfold probExp eθ; simp
    have hsq_sum : ∑ x : Ω, p x * (θ x - 0) ^ 2 = eθ := by
      simp_rw [sub_zero, hsq]; rfl
    rw [hvar, he0, hsq_sum]
    ring
  have hsqrt_var : Real.sqrt (probVar p θ * probVar p θ) = probVar p θ :=
    Real.sqrt_mul_self (probVar_nonneg hp.1 θ)
  rw [hsqrt_var] at hcorr
  have hdiff_sq : ∑ xy : Ω × Ω, γ xy * |θ xy.1 - θ xy.2| =
      2 * probVar p θ - 2 * probCov γ θ θ := by
    have hpt1 : ∀ xy : Ω × Ω, γ xy * |θ xy.1 - θ xy.2| =
        γ xy * (θ xy.1 - θ xy.2) ^ 2 := fun xy => by
      rcases hθ01 xy.1 with h1 | h1 <;> rcases hθ01 xy.2 with h2 | h2 <;> simp [h1, h2]
    rw [Finset.sum_congr rfl (fun xy _ => hpt1 xy)]
    have hcov_eq := probCov_eq_exp_prod_sub hγ.2 θ θ eθ eθ
    have hvf_eq : probVar p θ = ∑ xy : Ω × Ω, γ xy * (θ xy.1 - eθ) ^ 2 := by
      rw [Fintype.sum_prod_type]
      unfold probVar
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hmx : ∑ y : Ω, γ (x, y) = p x := by rw [← hml]; rfl
      rw [← Finset.sum_mul, hmx]
      rfl
    have hvg_eq : probVar p θ = ∑ xy : Ω × Ω, γ xy * (θ xy.2 - eθ) ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      unfold probVar
      refine Finset.sum_congr rfl (fun y _ => ?_)
      have hmy : ∑ x : Ω, γ (x, y) = p y := by rw [← hmr]; rfl
      rw [← Finset.sum_mul, hmy]
      rfl
    have he1 : probExp (margLeft γ) (fun x => θ x - eθ) = 0 := by
      rw [hml]; unfold probExp
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, mul_one]
      change eθ - eθ = 0; ring
    have he2 : probExp (margRight γ) (fun y => θ y - eθ) = 0 := by
      rw [hmr]; unfold probExp
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, mul_one]
      change eθ - eθ = 0; ring
    rw [he1, mul_zero, sub_zero] at hcov_eq
    have hsq_pt : ∀ xy : Ω × Ω, γ xy * (θ xy.1 - θ xy.2) ^ 2 =
        γ xy * (θ xy.1 - eθ) ^ 2 + γ xy * (θ xy.2 - eθ) ^ 2 -
          2 * (γ xy * ((θ xy.1 - eθ) * (θ xy.2 - eθ))) := fun xy => by ring
    rw [Finset.sum_congr rfl (fun xy _ => hsq_pt xy), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← hvf_eq, ← hvg_eq, ← hcov_eq]
    ring
  have hm_bnd : eθ * (1 - eθ) ≥ m / 2 := by
    by_cases h12 : eθ ≤ 1 - eθ
    · have hm_l : m = eθ := min_eq_left h12
      rw [hm_l]
      nlinarith [heθ_bnd.1]
    · have hm_r : m = 1 - eθ := min_eq_right (le_of_not_ge h12)
      rw [hm_r]
      nlinarith [heθ_bnd.2]
  have hcov_le : probCov γ θ θ ≤ (3 / 4 : ℝ) * probVar p θ := (abs_le.mp hcorr).2
  refine ⟨hm_eq, ?_⟩
  linarith [hvar_eq]

lemma isProbDist_dirac_step {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) :
    IsProbDist (fun a : α => if a = a₀ then (1 : ℝ) else 0) :=
  isProbDist_dirac a₀

noncomputable def buildStepCoupling :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)],
      (∀ i, α i) →
      ((∀ i, α i) → ℝ) → ((∀ i, α i) → ℝ) →
      (∀ (i : Fin N) (p0 q0 : α i → ℝ), (α i × α i → ℝ)) →
      ((∀ i, α i) × (∀ i, α i) → ℝ)
  | 0, _, _, _, _, _, _, _ => fun _ => 1
  | n + 1, α, _, _, inhab, p, q, stepOp =>
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x =>
        ∑ a : α (Fin.last n), p (e (a, x))
      let q_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x' =>
        ∑ b : α (Fin.last n), q (e (b, x'))
      let p_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x a =>
        if p_init x = 0 then (if a = inhab (Fin.last n) then 1 else 0)
        else p (e (a, x)) / p_init x
      let q_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x' b =>
        if q_init x' = 0 then (if b = inhab (Fin.last n) then 1 else 0)
        else q (e (b, x')) / q_init x'
      let γ_init := buildStepCoupling n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init (fun i => stepOp i.castSucc)
      fun uv =>
        let ax := e.symm uv.1
        let bx := e.symm uv.2
        γ_init (ax.2, bx.2) * stepOp (Fin.last n) (p_step ax.2) (q_step bx.2) (ax.1, bx.1)

lemma buildStepCoupling_prop :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i)
      (p q : (∀ i, α i) → ℝ) (hp : IsProbDist p) (hq : IsProbDist q)
      {ρ : ℝ} (hρ : 0 ≤ ρ)
      (stepOp : ∀ (i : Fin N) (p0 q0 : α i → ℝ), (α i × α i → ℝ))
      (hstepOp : ∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
        let κ := stepOp i p0 q0
        IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
        (∀ f g : α i → ℝ, |probCov κ f g| ≤ ρ * Real.sqrt (probVar p0 f * probVar q0 g))),
      let γ := buildStepCoupling N α inhab p q stepOp
      IsProbDist γ ∧
      margLeft γ = p ∧
      margRight γ = q ∧
      IsStepBoundedCorrCoupling N α ρ γ
  | 0, α, _, _, inhab, p, q, hp, hq, ρ, hρ, stepOp, _ => by
      let γ := buildStepCoupling 0 α inhab p q stepOp
      have huniq : ∀ x y : ∀ i : Fin 0, α i, x = y := fun x y => by ext i; exact Fin.elim0 i
      let x0 : ∀ i : Fin 0, α i := fun i => Fin.elim0 i
      have hp1 : p x0 = 1 := by
        have h := hp.2
        rw [Finset.sum_eq_single x0] at h
        · exact h
        · intro x _ hx; exact (hx (huniq x x0)).elim
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      have hq1 : q x0 = 1 := by
        have h := hq.2
        rw [Finset.sum_eq_single x0] at h
        · exact h
        · intro x _ hx; exact (hx (huniq x x0)).elim
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      have hγ : IsProbDist γ := ⟨fun _ => zero_le_one, by
        rw [Finset.sum_eq_single (x0, x0)]
        · rfl
        · intro xy _ hxy
          exfalso; apply hxy; ext i <;> exact Fin.elim0 i
        · intro hk; exact (hk (Finset.mem_univ _)).elim⟩
      have hml : margLeft γ = p := by
        ext x
        rw [huniq x x0]
        unfold margLeft γ buildStepCoupling
        rw [Finset.sum_eq_single x0]
        · exact hp1.symm
        · intro y _ hy; exact (hy (huniq y x0)).elim
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      have hmr : margRight γ = q := by
        ext y
        rw [huniq y x0]
        unfold margRight γ buildStepCoupling
        rw [Finset.sum_eq_single x0]
        · exact hq1.symm
        · intro x _ hx; exact (hx (huniq x x0)).elim
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      exact ⟨hγ, hml, hmr, hγ⟩
  | n + 1, α, _, _, inhab, p, q, hp, hq, ρ, hρ, stepOp, hstepOp => by
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x =>
        ∑ a : α (Fin.last n), p (e (a, x))
      let q_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x' =>
        ∑ b : α (Fin.last n), q (e (b, x'))
      let p_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x a =>
        if p_init x = 0 then (if a = inhab (Fin.last n) then 1 else 0)
        else p (e (a, x)) / p_init x
      let q_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x' b =>
        if q_init x' = 0 then (if b = inhab (Fin.last n) then 1 else 0)
        else q (e (b, x')) / q_init x'
      have hp_init : IsProbDist p_init := by
        refine ⟨fun x => Finset.sum_nonneg (fun a _ => hp.1 _), ?_⟩
        dsimp [p_init]
        rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2
      have hq_init : IsProbDist q_init := by
        refine ⟨fun x' => Finset.sum_nonneg (fun b _ => hq.1 _), ?_⟩
        dsimp [q_init]
        rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hq.2
      have hp_s : ∀ x, IsProbDist (p_step x) := fun x => by
        by_cases hx : p_init x = 0
        · simp only [p_step, hx, ↓reduceIte]; exact isProbDist_dirac_step _
        · refine ⟨fun a => by dsimp [p_step]; simp only [hx, ↓reduceIte]; exact div_nonneg
            (hp.1 _) (hp_init.1 x), ?_⟩
          dsimp [p_step]; simp only [hx, ↓reduceIte]; rw [← finset_sum_div]; exact div_self hx
      have hq_s : ∀ x', IsProbDist (q_step x') := fun x' => by
        by_cases hx' : q_init x' = 0
        · simp only [q_step, hx', ↓reduceIte]; exact isProbDist_dirac_step _
        · refine ⟨fun b => by dsimp [q_step]; simp only [hx', ↓reduceIte]; exact div_nonneg
            (hq.1 _) (hq_init.1 x'), ?_⟩
          dsimp [q_step]; simp only [hx', ↓reduceIte]; rw [← finset_sum_div]; exact div_self hx'
      let γ_init := buildStepCoupling n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init (fun i => stepOp i.castSucc)
      have hih := buildStepCoupling_prop n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init hp_init hq_init hρ
        (fun i => stepOp i.castSucc) (fun i p0 q0 hp0 hq0 => hstepOp i.castSucc p0 q0 hp0 hq0)
      rcases hih with ⟨hγ_init_prob, hml_init, hmr_init, hcorr_init⟩
      let γ := buildStepCoupling (n + 1) α inhab p q stepOp
      have hstep_last : ∀ x x',
          let κ := stepOp (Fin.last n) (p_step x) (q_step x')
          IsProbDist κ ∧ margLeft κ = p_step x ∧ margRight κ = q_step x' ∧
          (∀ f g : α (Fin.last n) → ℝ,
            |probCov κ f g| ≤ ρ * Real.sqrt (probVar (p_step x) f * probVar (q_step x') g)) :=
        fun x x' => hstepOp (Fin.last n) (p_step x) (q_step x') (hp_s x) (hq_s x')
      have he_prod : ((α (Fin.last n) × (∀ i : Fin n, α i.castSucc)) ×
          (α (Fin.last n) × (∀ i : Fin n, α i.castSucc))) ≃
          ((∀ i, α i) × (∀ i, α i)) := Equiv.prodCongr e e
      have hγ_eval : ∀ a b x x',
          γ (e (a, x), e (b, x')) =
            γ_init (x, x') * stepOp (Fin.last n) (p_step x) (q_step x') (a, b) := by
        intro a b x x'
        change γ_init ((e.symm (e (a, x))).2, (e.symm (e (b, x'))).2) *
          stepOp (Fin.last n) (p_step (e.symm (e (a, x))).2)
            (q_step (e.symm (e (b, x'))).2)
            ((e.symm (e (a, x))).1, (e.symm (e (b, x'))).1) = _
        simp [e.symm_apply_apply]
      have hγ_init_eq : (fun xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc) =>
          ∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, xy.1), e (b, xy.2))) = γ_init := by
        ext ⟨x, x'⟩
        simp_rw [hγ_eval, ← Finset.mul_sum]
        rw [← Fintype.sum_prod_type, (hstep_last x x').1.2, mul_one]
      have hml : margLeft γ = p := by
        ext u
        obtain ⟨⟨a, x⟩, rfl⟩ := e.surjective u
        unfold margLeft
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        simp_rw [hγ_eval]
        have hsum_x' : ∀ x' : ∀ i : Fin n, α i.castSucc,
            (∑ b : α (Fin.last n),
              γ_init (x, x') * stepOp (Fin.last n) (p_step x) (q_step x') (a, b)) =
            γ_init (x, x') * p_step x a := fun x' => by
          rw [← Finset.mul_sum]
          congr 1
          have := (hstep_last x x').2.1
          exact congrFun this a
        rw [Finset.sum_comm]
        simp_rw [hsum_x', ← Finset.sum_mul]
        have hml_x : ∑ x' : ∀ i : Fin n, α i.castSucc, γ_init (x, x') = p_init x := by
          rw [← hml_init]; rfl
        rw [hml_x]
        by_cases hx : p_init x = 0
        · have h0 : p (e (a, x)) = 0 := by
            have hle := Finset.single_le_sum (fun a' _ => hp.1 (e (a', x))) (Finset.mem_univ a)
            change p (e (a, x)) ≤ p_init x at hle
            linarith [hp.1 (e (a, x))]
          rw [hx, zero_mul, h0]
        · dsimp [p_step]; simp only [hx, ↓reduceIte]; field_simp [hx]
      have hmr : margRight γ = q := by
        ext v
        obtain ⟨⟨b, x'⟩, rfl⟩ := e.surjective v
        unfold margRight
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        simp_rw [hγ_eval]
        have hsum_x : ∀ x : ∀ i : Fin n, α i.castSucc,
            (∑ a : α (Fin.last n),
              γ_init (x, x') * stepOp (Fin.last n) (p_step x) (q_step x') (a, b)) =
            γ_init (x, x') * q_step x' b := fun x => by
          rw [← Finset.mul_sum]
          congr 1
          have := (hstep_last x x').2.2.1
          exact congrFun this b
        rw [Finset.sum_comm]
        simp_rw [hsum_x, ← Finset.sum_mul]
        have hmr_x' : ∑ x : ∀ i : Fin n, α i.castSucc, γ_init (x, x') = q_init x' := by
          rw [← hmr_init]; rfl
        rw [hmr_x']
        by_cases hx' : q_init x' = 0
        · have h0 : q (e (b, x')) = 0 := by
            have hle := Finset.single_le_sum (fun b' _ => hq.1 (e (b', x'))) (Finset.mem_univ b)
            change q (e (b, x')) ≤ q_init x' at hle
            linarith [hq.1 (e (b, x'))]
          rw [hx', zero_mul, h0]
        · dsimp [q_step]; simp only [hx', ↓reduceIte]; field_simp [hx']
      have hγ_prob : IsProbDist γ := by
        refine ⟨fun uv => mul_nonneg (hγ_init_prob.1 _) ((hstep_last _ _).1.1 _), ?_⟩
        rw [Fintype.sum_prod_type]
        have h1 : ∑ u : ∀ i, α i, ∑ v : ∀ i, α i, γ (u, v) = ∑ u : ∀ i, α i, margLeft γ u := rfl
        rw [h1, hml, hp.2]
      have hcorr : IsStepBoundedCorrCoupling (n + 1) α ρ γ := by
        refine ⟨hγ_prob, ?_, p_step, q_step, hp_s, hq_s, ?_, ?_, ?_⟩
        · simpa [IsStepBoundedCorrCoupling, hγ_init_eq] using hcorr_init
        · intro x a
          have heq_ml : margLeft (fun xy : (∀ i : Fin n, α i.castSucc) ×
              (∀ i : Fin n, α i.castSucc) => ∑ a0, ∑ b0, γ (e (a0, xy.1), e (b0, xy.2))) x =
              p_init x := by
            have hfun := hγ_init_eq
            change margLeft (fun xy => ∑ a0, ∑ b0, γ (e (a0, xy.1), e (b0, xy.2))) x = p_init x
            rw [hfun, hml_init]
          rw [heq_ml, hml]
          by_cases hx : p_init x = 0
          · have h0 : p (e (a, x)) = 0 := by
              have hle := Finset.single_le_sum (fun a' _ => hp.1 (e (a', x))) (Finset.mem_univ a)
              change p (e (a, x)) ≤ p_init x at hle
              linarith [hp.1 (e (a, x))]
            rw [hx, zero_mul, h0]
          · dsimp [p_step]; simp only [hx, ↓reduceIte]; field_simp [hx]
        · intro x' b
          have heq_mr : margRight (fun xy : (∀ i : Fin n, α i.castSucc) ×
              (∀ i : Fin n, α i.castSucc) => ∑ a0, ∑ b0, γ (e (a0, xy.1), e (b0, xy.2))) x' =
              q_init x' := by
            have hfun := hγ_init_eq
            change margRight (fun xy => ∑ a0, ∑ b0, γ (e (a0, xy.1), e (b0, xy.2))) x' = q_init x'
            rw [hfun, hmr_init]
          rw [heq_mr, hmr]
          by_cases hx' : q_init x' = 0
          · have h0 : q (e (b, x')) = 0 := by
              have hle := Finset.single_le_sum (fun b' _ => hq.1 (e (b', x'))) (Finset.mem_univ b)
              change q (e (b, x')) ≤ q_init x' at hle
              linarith [hq.1 (e (b, x'))]
            rw [hx', zero_mul, h0]
          · dsimp [q_step]; simp only [hx', ↓reduceIte]; field_simp [hx']
        · intro x x' hne
          have hgi : (∑ a0 : α (Fin.last n), ∑ b0 : α (Fin.last n),
              γ (e (a0, x), e (b0, x'))) = γ_init (x, x') := congrFun hγ_init_eq (x, x')
          have hne' : γ_init (x, x') ≠ 0 := by rw [← hgi]; exact hne
          have hκ_eq : (fun ab : α (Fin.last n) × α (Fin.last n) =>
              γ (e (ab.1, x), e (ab.2, x')) /
                (∑ a0, ∑ b0, γ (e (a0, x), e (b0, x')))) =
              stepOp (Fin.last n) (p_step x) (q_step x') := by
            ext ab
            rw [hgi, hγ_eval ab.1 ab.2 x x', mul_div_cancel_left₀ _ hne']
          rw [hκ_eq]
          exact hstep_last x x'
      exact ⟨hγ_prob, hml, hmr, hcorr⟩

noncomputable def expectedStepSum :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)],
      (∀ i, α i) →
      ((∀ i, α i) → ℝ) → ((∀ i, α i) → ℝ) →
      (∀ (i : Fin N) (p0 q0 : α i → ℝ), (α i × α i → ℝ)) →
      (∀ (i : Fin N) (p0 q0 : α i → ℝ) (κ : α i × α i → ℝ), ℝ) → ℝ
  | 0, _, _, _, _, _, _, _, _ => 0
  | n + 1, α, _, _, inhab, p, q, stepOp, stepCost =>
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x =>
        ∑ a : α (Fin.last n), p (e (a, x))
      let q_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x' =>
        ∑ b : α (Fin.last n), q (e (b, x'))
      let p_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x a =>
        if p_init x = 0 then (if a = inhab (Fin.last n) then 1 else 0)
        else p (e (a, x)) / p_init x
      let q_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x' b =>
        if q_init x' = 0 then (if b = inhab (Fin.last n) then 1 else 0)
        else q (e (b, x')) / q_init x'
      let γ_init := buildStepCoupling n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init (fun i => stepOp i.castSucc)
      expectedStepSum n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q_init (fun i => stepOp i.castSucc) (fun i => stepCost i.castSucc) +
      ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
        γ_init xy * stepCost (Fin.last n) (p_step xy.1) (q_step xy.2)
          (stepOp (Fin.last n) (p_step xy.1) (q_step xy.2))

lemma expectedStepSum_add :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i) (p q : (∀ i, α i) → ℝ)
      (stepOp : ∀ (i : Fin N) (p0 q0 : α i → ℝ), (α i × α i → ℝ))
      (c1 c2 : ∀ (i : Fin N) (p0 q0 : α i → ℝ) (κ : α i × α i → ℝ), ℝ),
      expectedStepSum N α inhab p q stepOp (fun i p0 q0 κ => c1 i p0 q0 κ + c2 i p0 q0 κ) =
        expectedStepSum N α inhab p q stepOp c1 + expectedStepSum N α inhab p q stepOp c2
  | 0, _, _, _, _, _, _, _, _, _ => by simp [expectedStepSum]
  | n + 1, α, _, _, inhab, p, q, stepOp, c1, c2 => by
      dsimp only [expectedStepSum]
      rw [expectedStepSum_add n (fun i => α i.castSucc)]
      simp_rw [mul_add, Finset.sum_add_distrib]
      ring

lemma expectedStepSum_sub :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i) (p q : (∀ i, α i) → ℝ)
      (stepOp : ∀ (i : Fin N) (p0 q0 : α i → ℝ), (α i × α i → ℝ))
      (c1 c2 : ∀ (i : Fin N) (p0 q0 : α i → ℝ) (κ : α i × α i → ℝ), ℝ),
      expectedStepSum N α inhab p q stepOp (fun i p0 q0 κ => c1 i p0 q0 κ - c2 i p0 q0 κ) =
        expectedStepSum N α inhab p q stepOp c1 - expectedStepSum N α inhab p q stepOp c2
  | 0, _, _, _, _, _, _, _, _, _ => by simp [expectedStepSum]
  | n + 1, α, _, _, inhab, p, q, stepOp, c1, c2 => by
      dsimp only [expectedStepSum]
      rw [expectedStepSum_sub n (fun i => α i.castSucc)]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring

lemma expectedStepSum_mono :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i) (p q : (∀ i, α i) → ℝ) (hp : IsProbDist p) (hq : IsProbDist q)
      {ρ : ℝ} (hρ : 0 ≤ ρ)
      (stepOp : ∀ (i : Fin N) (p0 q0 : α i → ℝ), (α i × α i → ℝ))
      (hstepOp : ∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
        let κ := stepOp i p0 q0
        IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
        (∀ f g : α i → ℝ, |probCov κ f g| ≤ ρ * Real.sqrt (probVar p0 f * probVar q0 g)))
      (c1 c2 : ∀ (i : Fin N) (p0 q0 : α i → ℝ) (κ : α i × α i → ℝ), ℝ)
      (hle : ∀ i p0 q0, IsProbDist p0 → IsProbDist q0 →
        c1 i p0 q0 (stepOp i p0 q0) ≤ c2 i p0 q0 (stepOp i p0 q0)),
      expectedStepSum N α inhab p q stepOp c1 ≤ expectedStepSum N α inhab p q stepOp c2
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => le_rfl
  | n + 1, α, _, _, inhab, p, q, hp, hq, ρ, hρ, stepOp, hstepOp, c1, c2, hle => by
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x =>
        ∑ a : α (Fin.last n), p (e (a, x))
      let q_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x' =>
        ∑ b : α (Fin.last n), q (e (b, x'))
      let p_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x a =>
        if p_init x = 0 then (if a = inhab (Fin.last n) then 1 else 0)
        else p (e (a, x)) / p_init x
      let q_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x' b =>
        if q_init x' = 0 then (if b = inhab (Fin.last n) then 1 else 0)
        else q (e (b, x')) / q_init x'
      have hp_init : IsProbDist p_init := ⟨fun x => Finset.sum_nonneg (fun _ _ => hp.1 _), by
        dsimp [p_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2⟩
      have hq_init : IsProbDist q_init := ⟨fun x' => Finset.sum_nonneg (fun _ _ => hq.1 _), by
        dsimp [q_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hq.2⟩
      have hp_s : ∀ x, IsProbDist (p_step x) := fun x => by
        by_cases hx : p_init x = 0
        · simp only [p_step, hx, ↓reduceIte]; exact isProbDist_dirac_step _
        · refine ⟨fun a => by dsimp [p_step]; simp only [hx, ↓reduceIte]; exact div_nonneg
            (hp.1 _) (hp_init.1 x), ?_⟩
          dsimp [p_step]; simp only [hx, ↓reduceIte]; rw [← finset_sum_div]; exact div_self hx
      have hq_s : ∀ x', IsProbDist (q_step x') := fun x' => by
        by_cases hx' : q_init x' = 0
        · simp only [q_step, hx', ↓reduceIte]; exact isProbDist_dirac_step _
        · refine ⟨fun b => by dsimp [q_step]; simp only [hx', ↓reduceIte]; exact div_nonneg
            (hq.1 _) (hq_init.1 x'), ?_⟩
          dsimp [q_step]; simp only [hx', ↓reduceIte]; rw [← finset_sum_div]; exact div_self hx'
      let γ_init := buildStepCoupling n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init (fun i => stepOp i.castSucc)
      have hγ_init := (buildStepCoupling_prop n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init hp_init hq_init hρ
        (fun i => stepOp i.castSucc)
        (fun i p0 q0 hp0 hq0 => hstepOp i.castSucc p0 q0 hp0 hq0)).1
      have hih := expectedStepSum_mono n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q_init hp_init hq_init hρ (fun i => stepOp i.castSucc)
        (fun i p0 q0 hp0 hq0 => hstepOp i.castSucc p0 q0 hp0 hq0)
        (fun i => c1 i.castSucc) (fun i => c2 i.castSucc)
        (fun i p0 q0 hp0 hq0 => hle i.castSucc p0 q0 hp0 hq0)
      have htail : ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
          γ_init xy * c1 (Fin.last n) (p_step xy.1) (q_step xy.2)
            (stepOp (Fin.last n) (p_step xy.1) (q_step xy.2)) ≤
          ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
          γ_init xy * c2 (Fin.last n) (p_step xy.1) (q_step xy.2)
            (stepOp (Fin.last n) (p_step xy.1) (q_step xy.2)) :=
        Finset.sum_le_sum (fun xy _ => mul_le_mul_of_nonneg_left
          (hle (Fin.last n) (p_step xy.1) (q_step xy.2) (hp_s xy.1) (hq_s xy.2))
          (hγ_init.1 xy))
      dsimp only [expectedStepSum]
      exact add_le_add hih htail

lemma expectedStepSum_const :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i) (p q : (∀ i, α i) → ℝ) (hp : IsProbDist p) (hq : IsProbDist q)
      {ρ : ℝ} (hρ : 0 ≤ ρ)
      (stepOp : ∀ (i : Fin N) (p0 q0 : α i → ℝ), (α i × α i → ℝ))
      (hstepOp : ∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
        let κ := stepOp i p0 q0
        IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
        (∀ f g : α i → ℝ, |probCov κ f g| ≤ ρ * Real.sqrt (probVar p0 f * probVar q0 g)))
      (f : Fin N → ℝ),
      expectedStepSum N α inhab p q stepOp (fun i _ _ _ => f i) = ∑ i : Fin N, f i
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [expectedStepSum]
  | n + 1, α, _, _, inhab, p, q, hp, hq, ρ, hρ, stepOp, hstepOp, f => by
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x =>
        ∑ a : α (Fin.last n), p (e (a, x))
      let q_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x' =>
        ∑ b : α (Fin.last n), q (e (b, x'))
      have hp_init : IsProbDist p_init := ⟨fun x => Finset.sum_nonneg (fun _ _ => hp.1 _), by
        dsimp [p_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2⟩
      have hq_init : IsProbDist q_init := ⟨fun x' => Finset.sum_nonneg (fun _ _ => hq.1 _), by
        dsimp [q_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hq.2⟩
      let γ_init := buildStepCoupling n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init (fun i => stepOp i.castSucc)
      have hγ_init := (buildStepCoupling_prop n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init hp_init hq_init hρ
        (fun i => stepOp i.castSucc)
        (fun i p0 q0 hp0 hq0 => hstepOp i.castSucc p0 q0 hp0 hq0)).1
      dsimp only [expectedStepSum]
      rw [expectedStepSum_const n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q_init hp_init hq_init hρ (fun i => stepOp i.castSucc)
        (fun i p0 q0 hp0 hq0 => hstepOp i.castSucc p0 q0 hp0 hq0) (fun i => f i.castSucc)]
      rw [← Finset.sum_mul, hγ_init.2, one_mul, Fin.sum_univ_castSucc]

lemma expectedStepSum_entropy_left :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i) (p q : (∀ i, α i) → ℝ) (hp : IsProbDist p) (hq : IsProbDist q)
      {ρ : ℝ} (hρ : 0 ≤ ρ)
      (stepOp : ∀ (i : Fin N) (p0 q0 : α i → ℝ), (α i × α i → ℝ))
      (hstepOp : ∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
        let κ := stepOp i p0 q0
        IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
        (∀ f g : α i → ℝ, |probCov κ f g| ≤ ρ * Real.sqrt (probVar p0 f * probVar q0 g))),
      expectedStepSum N α inhab p q stepOp (fun _ p0 _ _ => shannonEntropy p0) =
        shannonEntropy p
  | 0, α, _, _, _, p, _, hp, _, _, _, _, _ => by
      have huniq : ∀ x y : ∀ i : Fin 0, α i, x = y := fun x y => by ext i; exact Fin.elim0 i
      let x0 : ∀ i : Fin 0, α i := fun i => Fin.elim0 i
      have hp1 : p x0 = 1 := by
        have h := hp.2
        rw [Finset.sum_eq_single x0] at h
        · exact h
        · intro x _ hx; exact (hx (huniq x x0)).elim
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      have hH0 : shannonEntropy p = 0 := by
        unfold shannonEntropy
        rw [Finset.sum_eq_single x0]
        · simp [hp1, log2_one]
        · intro x _ hx; exact (hx (huniq x x0)).elim
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      simp [expectedStepSum, hH0]
  | n + 1, α, _, _, inhab, p, q, hp, hq, ρ, hρ, stepOp, hstepOp => by
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x =>
        ∑ a : α (Fin.last n), p (e (a, x))
      let q_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x' =>
        ∑ b : α (Fin.last n), q (e (b, x'))
      let p_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x a =>
        if p_init x = 0 then (if a = inhab (Fin.last n) then 1 else 0)
        else p (e (a, x)) / p_init x
      have hp_init : IsProbDist p_init := ⟨fun x => Finset.sum_nonneg (fun _ _ => hp.1 _), by
        dsimp [p_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2⟩
      have hq_init : IsProbDist q_init := ⟨fun x' => Finset.sum_nonneg (fun _ _ => hq.1 _), by
        dsimp [q_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hq.2⟩
      let γ_init := buildStepCoupling n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init (fun i => stepOp i.castSucc)
      have hγ_init := buildStepCoupling_prop n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init hp_init hq_init hρ
        (fun i => stepOp i.castSucc) (fun i p0 q0 hp0 hq0 => hstepOp i.castSucc p0 q0 hp0 hq0)
      let eSwap : ((∀ i : Fin n, α i.castSucc) × α (Fin.last n)) ≃ (∀ i, α i) :=
        (Equiv.prodComm _ _).trans e
      have hjoint : IsProbDist (fun xa => p (eSwap xa)) := ⟨fun _ => hp.1 _,
        (Fintype.sum_equiv eSwap _ _ (fun _ => rfl)).trans hp.2⟩
      have hch := entropy_chain_rule hjoint
      have hinv : shannonEntropy (fun xa => p (eSwap xa)) = shannonEntropy p :=
        shannonEntropy_equiv_invariant eSwap p
      have hml_eq : margLeft (fun xa => p (eSwap xa)) = p_init := by
        ext x; rfl
      rw [hinv, hml_eq] at hch
      have hlast : ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
          γ_init xy * shannonEntropy (p_step xy.1) =
          ∑ x : ∀ i : Fin n, α i.castSucc,
            p_init x * shannonEntropy (condProb (fun xa => p (eSwap xa)) x) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        have hmx : ∑ x' : ∀ i : Fin n, α i.castSucc, γ_init (x, x') = p_init x := by
          rw [← hγ_init.2.1]; rfl
        rw [← Finset.sum_mul, hmx]
        by_cases hx : p_init x = 0
        · simp [hx]
        · congr 1
          ext a
          simp [p_step, condProb, hx, hml_eq, eSwap]
      dsimp only [expectedStepSum]
      rw [expectedStepSum_entropy_left n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q_init hp_init hq_init hρ (fun i => stepOp i.castSucc)
        (fun i p0 q0 hp0 hq0 => hstepOp i.castSucc p0 q0 hp0 hq0), hlast, ← hch]

lemma expectedStepSum_entropy_right :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i) (p q : (∀ i, α i) → ℝ) (hp : IsProbDist p) (hq : IsProbDist q)
      {ρ : ℝ} (hρ : 0 ≤ ρ)
      (stepOp : ∀ (i : Fin N) (p0 q0 : α i → ℝ), (α i × α i → ℝ))
      (hstepOp : ∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
        let κ := stepOp i p0 q0
        IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
        (∀ f g : α i → ℝ, |probCov κ f g| ≤ ρ * Real.sqrt (probVar p0 f * probVar q0 g))),
      expectedStepSum N α inhab p q stepOp (fun _ _ q0 _ => shannonEntropy q0) =
        shannonEntropy q
  | 0, α, _, _, _, _, q, _, hq, _, _, _, _ => by
      have huniq : ∀ x y : ∀ i : Fin 0, α i, x = y := fun x y => by ext i; exact Fin.elim0 i
      let x0 : ∀ i : Fin 0, α i := fun i => Fin.elim0 i
      have hq1 : q x0 = 1 := by
        have h := hq.2
        rw [Finset.sum_eq_single x0] at h
        · exact h
        · intro x _ hx; exact (hx (huniq x x0)).elim
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      have hH0 : shannonEntropy q = 0 := by
        unfold shannonEntropy
        rw [Finset.sum_eq_single x0]
        · simp [hq1, log2_one]
        · intro x _ hx; exact (hx (huniq x x0)).elim
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      simp [expectedStepSum, hH0]
  | n + 1, α, _, _, inhab, p, q, hp, hq, ρ, hρ, stepOp, hstepOp => by
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x =>
        ∑ a : α (Fin.last n), p (e (a, x))
      let q_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x' =>
        ∑ b : α (Fin.last n), q (e (b, x'))
      let q_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x' b =>
        if q_init x' = 0 then (if b = inhab (Fin.last n) then 1 else 0)
        else q (e (b, x')) / q_init x'
      have hp_init : IsProbDist p_init := ⟨fun x => Finset.sum_nonneg (fun _ _ => hp.1 _), by
        dsimp [p_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2⟩
      have hq_init : IsProbDist q_init := ⟨fun x' => Finset.sum_nonneg (fun _ _ => hq.1 _), by
        dsimp [q_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hq.2⟩
      let γ_init := buildStepCoupling n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init (fun i => stepOp i.castSucc)
      have hγ_init := buildStepCoupling_prop n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init hp_init hq_init hρ
        (fun i => stepOp i.castSucc) (fun i p0 q0 hp0 hq0 => hstepOp i.castSucc p0 q0 hp0 hq0)
      let eSwap : ((∀ i : Fin n, α i.castSucc) × α (Fin.last n)) ≃ (∀ i, α i) :=
        (Equiv.prodComm _ _).trans e
      have hjoint : IsProbDist (fun xa => q (eSwap xa)) := ⟨fun _ => hq.1 _,
        (Fintype.sum_equiv eSwap _ _ (fun _ => rfl)).trans hq.2⟩
      have hch := entropy_chain_rule hjoint
      have hinv : shannonEntropy (fun xa => q (eSwap xa)) = shannonEntropy q :=
        shannonEntropy_equiv_invariant eSwap q
      have hmr_eq : margLeft (fun xa => q (eSwap xa)) = q_init := by
        ext x'; rfl
      rw [hinv, hmr_eq] at hch
      have hlast : ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
          γ_init xy * shannonEntropy (q_step xy.2) =
          ∑ x' : ∀ i : Fin n, α i.castSucc,
            q_init x' * shannonEntropy (condProb (fun xa => q (eSwap xa)) x') := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x' _ => ?_)
        have hmx : ∑ x : ∀ i : Fin n, α i.castSucc, γ_init (x, x') = q_init x' := by
          rw [← hγ_init.2.2.1]; rfl
        rw [← Finset.sum_mul, hmx]
        by_cases hx' : q_init x' = 0
        · simp [hx']
        · congr 1
          ext b
          simp [q_step, condProb, hx', hmr_eq, eSwap]
      dsimp only [expectedStepSum]
      rw [expectedStepSum_entropy_right n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q_init hp_init hq_init hρ (fun i => stepOp i.castSucc)
        (fun i p0 q0 hp0 hq0 => hstepOp i.castSucc p0 q0 hp0 hq0), hlast, ← hch]

lemma expectedStepSum_pair_eval :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i) (p q : (∀ i, α i) → ℝ) (hp : IsProbDist p) (hq : IsProbDist q)
      {ρ : ℝ} (hρ : 0 ≤ ρ)
      (stepOp : ∀ (i : Fin N) (p0 q0 : α i → ℝ), (α i × α i → ℝ))
      (hstepOp : ∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
        let κ := stepOp i p0 q0
        IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
        (∀ f g : α i → ℝ, |probCov κ f g| ≤ ρ * Real.sqrt (probVar p0 f * probVar q0 g)))
      (f : ∀ i : Fin N, α i × α i → ℝ),
      let γ := buildStepCoupling N α inhab p q stepOp
      (∑ uv : (∀ i, α i) × (∀ i, α i), γ uv * ∑ i : Fin N, f i (uv.1 i, uv.2 i)) =
        expectedStepSum N α inhab p q stepOp (fun i _ _ κ => ∑ ab, κ ab * f i ab)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, f => by simp [expectedStepSum]
  | n + 1, α, _, _, inhab, p, q, hp, hq, ρ, hρ, stepOp, hstepOp, f => by
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x =>
        ∑ a : α (Fin.last n), p (e (a, x))
      let q_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x' =>
        ∑ b : α (Fin.last n), q (e (b, x'))
      let p_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x a =>
        if p_init x = 0 then (if a = inhab (Fin.last n) then 1 else 0)
        else p (e (a, x)) / p_init x
      let q_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x' b =>
        if q_init x' = 0 then (if b = inhab (Fin.last n) then 1 else 0)
        else q (e (b, x')) / q_init x'
      have hp_init : IsProbDist p_init := ⟨fun x => Finset.sum_nonneg (fun _ _ => hp.1 _), by
        dsimp [p_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2⟩
      have hq_init : IsProbDist q_init := ⟨fun x' => Finset.sum_nonneg (fun _ _ => hq.1 _), by
        dsimp [q_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hq.2⟩
      have hp_s : ∀ x, IsProbDist (p_step x) := fun x => by
        by_cases hx : p_init x = 0
        · simp only [p_step, hx, ↓reduceIte]; exact isProbDist_dirac_step _
        · refine ⟨fun a => by dsimp [p_step]; simp only [hx, ↓reduceIte]; exact div_nonneg
            (hp.1 _) (hp_init.1 x), ?_⟩
          dsimp [p_step]; simp only [hx, ↓reduceIte]; rw [← finset_sum_div]; exact div_self hx
      have hq_s : ∀ x', IsProbDist (q_step x') := fun x' => by
        by_cases hx' : q_init x' = 0
        · simp only [q_step, hx', ↓reduceIte]; exact isProbDist_dirac_step _
        · refine ⟨fun b => by dsimp [q_step]; simp only [hx', ↓reduceIte]; exact div_nonneg
            (hq.1 _) (hq_init.1 x'), ?_⟩
          dsimp [q_step]; simp only [hx', ↓reduceIte]; rw [← finset_sum_div]; exact div_self hx'
      let γ_init := buildStepCoupling n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) p_init q_init (fun i => stepOp i.castSucc)
      let γ := buildStepCoupling (n + 1) α inhab p q stepOp
      have he_prod : ((α (Fin.last n) × (∀ i : Fin n, α i.castSucc)) ×
          (α (Fin.last n) × (∀ i : Fin n, α i.castSucc))) ≃
          ((∀ i, α i) × (∀ i, α i)) := Equiv.prodCongr e e
      have hγ_eval : ∀ a b x x',
          γ (e (a, x), e (b, x')) =
            γ_init (x, x') * stepOp (Fin.last n) (p_step x) (q_step x') (a, b) := by
        intro a b x x'
        change γ_init ((e.symm (e (a, x))).2, (e.symm (e (b, x'))).2) *
          stepOp (Fin.last n) (p_step (e.symm (e (a, x))).2)
            (q_step (e.symm (e (b, x'))).2)
            ((e.symm (e (a, x))).1, (e.symm (e (b, x'))).1) = _
        simp [e.symm_apply_apply]
      have hsplit_u :
          ∑ uv : (∀ i, α i) × (∀ i, α i), γ uv * ∑ i : Fin (n + 1), f i (uv.1 i, uv.2 i) =
          (∑ uv : (∀ i, α i) × (∀ i, α i),
            γ uv * ∑ i : Fin n, f i.castSucc (uv.1 i.castSucc, uv.2 i.castSucc)) +
          ∑ uv : (∀ i, α i) × (∀ i, α i),
            γ uv * f (Fin.last n) (uv.1 (Fin.last n), uv.2 (Fin.last n)) := by
        simp_rw [Fin.sum_univ_castSucc, mul_add, Finset.sum_add_distrib]
      have hpref : ∑ uv : (∀ i, α i) × (∀ i, α i), γ uv *
            ∑ i : Fin n, f i.castSucc (uv.1 i.castSucc, uv.2 i.castSucc) =
          ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
            γ_init xy * ∑ i : Fin n, f i.castSucc (xy.1 i, xy.2 i) := by
        rw [← Equiv.sum_comp he_prod, Fintype.sum_prod_type, Fintype.sum_prod_type,
          Fintype.sum_prod_type]
        have hreord : (∑ a : α (Fin.last n), ∑ x : ∀ i : Fin n, α i.castSucc,
            ∑ b : α (Fin.last n), ∑ x' : ∀ i : Fin n, α i.castSucc,
              γ (e (a, x), e (b, x')) *
                ∑ i : Fin n, f i.castSucc ((e (a, x)) i.castSucc, (e (b, x')) i.castSucc)) =
            ∑ x : ∀ i : Fin n, α i.castSucc, ∑ x' : ∀ i : Fin n, α i.castSucc,
              (∑ a : α (Fin.last n), ∑ b : α (Fin.last n), γ (e (a, x), e (b, x'))) *
                ∑ i : Fin n, f i.castSucc (x i, x' i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x' _ => ?_)
          rw [Finset.sum_comm]
          have hpt : ∀ b a, γ (e (a, x), e (b, x')) *
              ∑ i : Fin n, f i.castSucc ((e (a, x)) i.castSucc, (e (b, x')) i.castSucc) =
              γ (e (a, x), e (b, x')) * ∑ i : Fin n, f i.castSucc (x i, x' i) := by
            intro b a
            congr 1
            refine Finset.sum_congr rfl (fun i _ => ?_)
            dsimp [e]
            rw [Fin.snocEquiv_apply, Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_castSucc]
          simp_rw [hpt, ← Finset.sum_mul]
          rw [Finset.sum_comm]
        rw [hreord, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
        congr 1
        simp_rw [hγ_eval, ← Finset.mul_sum]
        rw [← Fintype.sum_prod_type,
          (hstepOp (Fin.last n) (p_step x) (q_step x') (hp_s x) (hq_s x')).1.2, mul_one]
      have hlast : ∑ uv : (∀ i, α i) × (∀ i, α i),
            γ uv * f (Fin.last n) (uv.1 (Fin.last n), uv.2 (Fin.last n)) =
          ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
            γ_init xy * ∑ ab : α (Fin.last n) × α (Fin.last n),
              stepOp (Fin.last n) (p_step xy.1) (q_step xy.2) ab * f (Fin.last n) ab := by
        rw [← Equiv.sum_comp he_prod, Fintype.sum_prod_type, Fintype.sum_prod_type,
          Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        have hreord : (∑ x : ∀ i : Fin n, α i.castSucc, ∑ a : α (Fin.last n),
            ∑ b : α (Fin.last n), ∑ x' : ∀ i : Fin n, α i.castSucc,
              γ (e (a, x), e (b, x')) *
                f (Fin.last n) ((e (a, x)) (Fin.last n), (e (b, x')) (Fin.last n))) =
            ∑ x : ∀ i : Fin n, α i.castSucc, ∑ x' : ∀ i : Fin n, α i.castSucc,
              γ_init (x, x') * ∑ ab : α (Fin.last n) × α (Fin.last n),
                stepOp (Fin.last n) (p_step x) (q_step x') ab * f (Fin.last n) ab := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x' _ => ?_)
          rw [Finset.sum_comm]
          have hcomm1 : (∑ b : α (Fin.last n), ∑ a : α (Fin.last n),
              γ (e (a, x), e (b, x')) *
                f (Fin.last n) ((e (a, x)) (Fin.last n), (e (b, x')) (Fin.last n))) =
              ∑ a : α (Fin.last n), ∑ b : α (Fin.last n),
                γ (e (a, x), e (b, x')) * f (Fin.last n) (a, b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
            dsimp [e]
            rw [Fin.snocEquiv_apply, Fin.snocEquiv_apply, Fin.snoc_last, Fin.snoc_last]
          rw [hcomm1, Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun a _ => by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun b _ => by rw [hγ_eval, mul_assoc]))
        rw [hreord, Fintype.sum_prod_type]
      rw [hsplit_u, hpref, hlast]
      dsimp only [expectedStepSum]
      rw [expectedStepSum_pair_eval n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q_init hp_init hq_init hρ (fun i => stepOp i.castSucc)
        (fun i p0 q0 hp0 hq0 => hstepOp i.castSucc p0 q0 hp0 hq0) (fun i => f i.castSucc)]

private lemma transportStepCoupling_prop {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (step : (β → ℝ) → (β → ℝ) → (β × β → ℝ))
    {ρ : ℝ}
    (hstep : ∀ (p' q' : β → ℝ), IsProbDist p' → IsProbDist q' →
      let κ := step p' q'
      IsProbDist κ ∧ margLeft κ = p' ∧ margRight κ = q' ∧
      (∀ f g : β → ℝ, |probCov κ f g| ≤ ρ * Real.sqrt (probVar p' f * probVar q' g)))
    {p0 q0 : α → ℝ} (hp0 : IsProbDist p0) (hq0 : IsProbDist q0) :
    let p' : β → ℝ := fun b => p0 (e.symm b)
    let q' : β → ℝ := fun b => q0 (e.symm b)
    let κ : α × α → ℝ := fun ab => step p' q' (e ab.1, e ab.2)
    IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
    (∀ f g : α → ℝ, |probCov κ f g| ≤ ρ * Real.sqrt (probVar p0 f * probVar q0 g)) := by
  intro p' q' κ
  have hp' : IsProbDist p' := ⟨fun _ => hp0.1 _,
    (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).trans hp0.2⟩
  have hq' : IsProbDist q' := ⟨fun _ => hq0.1 _,
    (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).trans hq0.2⟩
  obtain ⟨hκ', hml', hmr', hcov'⟩ := hstep p' q' hp' hq'
  have hκ : IsProbDist κ := ⟨fun _ => hκ'.1 _,
    (Fintype.sum_equiv (Equiv.prodCongr e e) _ _ (fun _ => rfl)).trans hκ'.2⟩
  have hml : margLeft κ = p0 := by
    ext a
    unfold margLeft
    change ∑ a2 : α, step p' q' (e a, e a2) = p0 a
    rw [Fintype.sum_equiv e (fun a2 => step p' q' (e a, e a2)) (fun b2 => step p' q' (e a, b2))
      (fun _ => rfl)]
    have h1 := congrFun hml' (e a)
    dsimp [margLeft] at h1
    rw [h1]
    simp [p']
  have hmr : margRight κ = q0 := by
    ext a2
    unfold margRight
    change ∑ a1 : α, step p' q' (e a1, e a2) = q0 a2
    rw [Fintype.sum_equiv e (fun a1 => step p' q' (e a1, e a2)) (fun b1 => step p' q' (b1, e a2))
      (fun _ => rfl)]
    have h1 := congrFun hmr' (e a2)
    dsimp [margRight] at h1
    rw [h1]
    simp [q']
  have hcov : ∀ f g : α → ℝ,
      |probCov κ f g| ≤ ρ * Real.sqrt (probVar p0 f * probVar q0 g) := by
    intro f g
    let f' : β → ℝ := fun b => f (e.symm b)
    let g' : β → ℝ := fun b => g (e.symm b)
    have hef : probExp p0 f = probExp p' f' :=
      (Fintype.sum_equiv e _ _ (fun a => by simp [p', f'])).symm
    have heg : probExp q0 g = probExp q' g' :=
      (Fintype.sum_equiv e _ _ (fun a => by simp [q', g'])).symm
    have hvf : probVar p0 f = probVar p' f' := by
      unfold probVar
      rw [hef]
      exact (Fintype.sum_equiv e _ _ (fun a => by simp [p', f'])).symm
    have hvg : probVar q0 g = probVar q' g' := by
      unfold probVar
      rw [heg]
      exact (Fintype.sum_equiv e _ _ (fun a => by simp [q', g'])).symm
    have hce : probCov κ f g = probCov (step p' q') f' g' := by
      unfold probCov
      rw [hml, hmr, hml', hmr', hef, heg]
      exact (Fintype.sum_equiv (Equiv.prodCongr e e) _ _ (fun ab => by
        simp [κ, f', g'])).symm
    rw [hce, hvf, hvg]
    exact hcov' f' g'
  exact ⟨hκ, hml, hmr, hcov⟩

def stepAlpha (P : CompilerParams) (b : ℕ) (k : Fin (b * (P.lSig + 1))) : Type :=
  if k.1 % (P.lSig + 1) < P.lSig then Fin P.q else Fin P.T_tag

noncomputable instance stepAlphaFintype (P : CompilerParams) (b : ℕ)
    (k : Fin (b * (P.lSig + 1))) : Fintype (stepAlpha P b k) := by
  unfold stepAlpha
  split_ifs <;> infer_instance

instance stepAlphaDecidableEq (P : CompilerParams) (b : ℕ)
    (k : Fin (b * (P.lSig + 1))) : DecidableEq (stepAlpha P b k) := by
  unfold stepAlpha
  split_ifs <;> infer_instance

def stepAlphaInhab (P : CompilerParams) (b : ℕ) (k : Fin (b * (P.lSig + 1))) :
    stepAlpha P b k := by
  unfold stepAlpha
  split_ifs
  · exact ⟨0, lt_of_lt_of_le (by norm_num) P.q_ge_32⟩
  · exact ⟨0, P.T_tag_pos⟩

noncomputable def stepAlphaEquivSig (P : CompilerParams) (b : ℕ)
    {k : Fin (b * (P.lSig + 1))} (hk : k.1 % (P.lSig + 1) < P.lSig) :
    stepAlpha P b k ≃ Fin P.q :=
  Equiv.cast (by unfold stepAlpha; simp [hk])

noncomputable def stepAlphaEquivTag (P : CompilerParams) (b : ℕ)
    {k : Fin (b * (P.lSig + 1))} (hk : ¬ k.1 % (P.lSig + 1) < P.lSig) :
    stepAlpha P b k ≃ Fin P.T_tag :=
  Equiv.cast (by unfold stepAlpha; simp [hk])

noncomputable def mainM0Equiv (P : CompilerParams) :
    Fin P.M0 ≃ (Fin 4 → Fin P.q) × (Fin P.lSig → Fin P.q) × Fin P.T_tag where
  toFun m := (mainRaw P m.1, mainSig P m.1, mainTag P m.1)
  invFun rst := mainIdxEncode P rst.1 rst.2.1 rst.2.2
  left_inv m := mainIdxEncode_eta P m
  right_inv rst := by
    ext r
    · exact mainRaw_mainIdxEncode P rst.1 rst.2.1 rst.2.2 r
    · exact mainSig_mainIdxEncode P rst.1 rst.2.1 rst.2.2 r
    · exact congrArg Fin.val (mainTag_mainIdxEncode P rst.1 rst.2.1 rst.2.2)

noncomputable def stepTupleEquiv (P : CompilerParams) (b : ℕ) :
    (Fin b → (Fin P.lSig → Fin P.q) × Fin P.T_tag) ≃
      (∀ k : Fin (b * (P.lSig + 1)), stepAlpha P b k) where
  toFun f k :=
    let i : Fin b := ⟨k.1 / (P.lSig + 1), Nat.div_lt_of_lt_mul (by
      rw [mul_comm]; exact k.2)⟩
    let s := k.1 % (P.lSig + 1)
    if hs : s < P.lSig then
      (stepAlphaEquivSig P b hs).symm ((f i).1 ⟨s, hs⟩)
    else
      (stepAlphaEquivTag P b hs).symm (f i).2
  invFun y i :=
    (fun ℓ =>
      let k : Fin (b * (P.lSig + 1)) := ⟨i.1 * (P.lSig + 1) + ℓ.1, by
        calc
          i.1 * (P.lSig + 1) + ℓ.1 < i.1 * (P.lSig + 1) + (P.lSig + 1) := by
            have := ℓ.2; omega
          _ = (i.1 + 1) * (P.lSig + 1) := by ring
          _ ≤ b * (P.lSig + 1) := Nat.mul_le_mul_right _ i.2⟩
      have hs : k.1 % (P.lSig + 1) < P.lSig := by
        dsimp [k]
        rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        exact ℓ.2
      stepAlphaEquivSig P b hs (y k),
    let k : Fin (b * (P.lSig + 1)) := ⟨i.1 * (P.lSig + 1) + P.lSig, by
      calc
        i.1 * (P.lSig + 1) + P.lSig < i.1 * (P.lSig + 1) + (P.lSig + 1) := by omega
        _ = (i.1 + 1) * (P.lSig + 1) := by ring
        _ ≤ b * (P.lSig + 1) := Nat.mul_le_mul_right _ i.2⟩
    have hns : ¬ k.1 % (P.lSig + 1) < P.lSig := by
      dsimp [k]
      rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    stepAlphaEquivTag P b hns (y k))
  left_inv f := by
    ext i
    refine Prod.ext ?_ ?_
    · ext ℓ
      have hdiv : (i.1 * (P.lSig + 1) + ℓ.1) / (P.lSig + 1) = i.1 := by
        rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt (by omega : ℓ.1 < P.lSig + 1), zero_add]
      have hmod : (i.1 * (P.lSig + 1) + ℓ.1) % (P.lSig + 1) = ℓ.1 := by
        rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      dsimp only
      split_ifs with hs
      · have hi_eq : (⟨(i.1 * (P.lSig + 1) + ℓ.1) / (P.lSig + 1),
            Nat.div_lt_of_lt_mul (by rw [mul_comm]; calc
              i.1 * (P.lSig + 1) + ℓ.1 < (i.1 + 1) * (P.lSig + 1) := by
                have := ℓ.2; nlinarith
              _ ≤ b * (P.lSig + 1) := Nat.mul_le_mul_right _ i.2)⟩ : Fin b) = i := by
          ext; exact hdiv
        simp only [Equiv.apply_symm_apply]
        have hℓ_eq : (⟨(i.1 * (P.lSig + 1) + ℓ.1) % (P.lSig + 1), hs⟩ : Fin P.lSig) = ℓ := by
          ext; exact hmod
        rw [hi_eq, hℓ_eq]
      · exfalso; apply hs; rw [hmod]; exact ℓ.2
    · have hdiv : (i.1 * (P.lSig + 1) + P.lSig) / (P.lSig + 1) = i.1 := by
        rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt (by omega : P.lSig < P.lSig + 1), zero_add]
      have hmod : (i.1 * (P.lSig + 1) + P.lSig) % (P.lSig + 1) = P.lSig := by
        rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      dsimp only
      split_ifs with hs
      · exfalso; rw [hmod] at hs; omega
      · have hi_eq : (⟨(i.1 * (P.lSig + 1) + P.lSig) / (P.lSig + 1),
            Nat.div_lt_of_lt_mul (by rw [mul_comm]; calc
              i.1 * (P.lSig + 1) + P.lSig < (i.1 + 1) * (P.lSig + 1) := by nlinarith
              _ ≤ b * (P.lSig + 1) := Nat.mul_le_mul_right _ i.2)⟩ : Fin b) = i := by
          ext; exact hdiv
        simp only [Equiv.apply_symm_apply]
        rw [hi_eq]
  right_inv y := by
    ext k
    dsimp only
    by_cases hs : k.1 % (P.lSig + 1) < P.lSig
    · simp only [hs, ↓reduceIte]
      have hmod : (k.1 / (P.lSig + 1) * (P.lSig + 1) + k.1 % (P.lSig + 1)) = k.1 := by
        rw [mul_comm]; exact Nat.div_add_mod k.1 (P.lSig + 1)
      have hk_eq : (⟨k.1 / (P.lSig + 1) * (P.lSig + 1) + k.1 % (P.lSig + 1), by
          calc
            k.1 / (P.lSig + 1) * (P.lSig + 1) + k.1 % (P.lSig + 1) = k.1 := hmod
            _ < b * (P.lSig + 1) := k.2⟩ : Fin (b * (P.lSig + 1))) = k := by
        ext; exact hmod
      have hcast : ∀ (k' : Fin (b * (P.lSig + 1))) (hk : k' = k)
          (h1 : k'.1 % (P.lSig + 1) < P.lSig),
          (stepAlphaEquivSig P b hs).symm (stepAlphaEquivSig P b h1 (y k')) = y k := by
        rintro k' rfl h1
        simp
      exact hcast _ hk_eq _
    · simp only [hs, ↓reduceIte]
      have hmod_val : k.1 % (P.lSig + 1) = P.lSig := by
        have hlt := Nat.mod_lt k.1 (by omega : 0 < P.lSig + 1)
        omega
      have hk_eq : (⟨k.1 / (P.lSig + 1) * (P.lSig + 1) + P.lSig, by
          calc
            k.1 / (P.lSig + 1) * (P.lSig + 1) + P.lSig =
                (P.lSig + 1) * (k.1 / (P.lSig + 1)) + k.1 % (P.lSig + 1) := by
              rw [hmod_val, mul_comm]
            _ = k.1 := Nat.div_add_mod k.1 (P.lSig + 1)
            _ < b * (P.lSig + 1) := k.2⟩ : Fin (b * (P.lSig + 1))) = k := by
        ext
        rw [← hmod_val, mul_comm]
        exact Nat.div_add_mod k.1 (P.lSig + 1)
      have hcast : ∀ (k' : Fin (b * (P.lSig + 1))) (hk : k' = k)
          (h1 : ¬ k'.1 % (P.lSig + 1) < P.lSig),
          (stepAlphaEquivTag P b hs).symm (stepAlphaEquivTag P b h1 (y k')) = y k := by
        rintro k' rfl h1
        simp
      exact hcast _ hk_eq _

noncomputable def rawFiberEquiv (P : CompilerParams) (b : ℕ) :
    Word P.M0 b ≃
      Word (Fin 4 → Fin P.q) b × (∀ k : Fin (b * (P.lSig + 1)), stepAlpha P b k) :=
  let e1 : Word P.M0 b ≃ (Fin b → (Fin 4 → Fin P.q) × (Fin P.lSig → Fin P.q) × Fin P.T_tag) :=
    Equiv.piCongrRight (fun _ => mainM0Equiv P)
  let e2 : (Fin b → (Fin 4 → Fin P.q) × (Fin P.lSig → Fin P.q) × Fin P.T_tag) ≃
      Word (Fin 4 → Fin P.q) b × (Fin b → (Fin P.lSig → Fin P.q) × Fin P.T_tag) :=
    Equiv.arrowProdEquivProdArrow _ _ _
  e1.trans (e2.trans (Equiv.prodCongr (Equiv.refl _) (stepTupleEquiv P b)))

private lemma pair_contact_two_point_lower (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length)
    (m1 m2 : Fin P.M0) (hraw : ∀ r : Fin 4, mainRaw P m1.1 r = mainRaw P m2.1 r) :
    (P.B : ℝ) * (if mainTag P m1.1 ≠ mainTag P m2.1 then (1 : ℝ) else 0) +
      (1 / 2 : ℝ) * ∑ ℓ : Fin P.lSig, (P.aSig ℓ : ℝ) *
        (if mainSig P m1.1 ℓ ≠ mainSig P m2.1 ℓ then (1 : ℝ) else 0) ≤
      mainG T P (fun m => (1 / 2 : ℝ) * (if m = m1 then 1 else 0) +
        (1 / 2 : ℝ) * (if m = m2 then 1 else 0)) := by
  let p_main : Fin P.M0 → ℝ := fun m =>
    (1 / 2 : ℝ) * (if m = m1 then 1 else 0) + (1 / 2 : ℝ) * (if m = m2 then 1 else 0)
  have hp_main : IsProbDist p_main := ⟨fun m => by dsimp [p_main]; split_ifs <;> norm_num, by
    dsimp [p_main]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    norm_num⟩
  by_cases hm_eq : m1 = m2
  · subst hm_eq
    have htag0 : (if mainTag P m1.1 ≠ mainTag P m1.1 then (1 : ℝ) else 0) = 0 := by simp
    have hsig0 : ∀ ℓ : Fin P.lSig,
        (if mainSig P m1.1 ℓ ≠ mainSig P m1.1 ℓ then (1 : ℝ) else 0) = 0 := fun ℓ => by simp
    rw [htag0, mul_zero, zero_add]
    simp_rw [hsig0, mul_zero, Finset.sum_const_zero, mul_zero]
    exact (mainG_bounds T P hm hn hr hp_main).1
  · have hm_ne : m1.1 ≠ m2.1 := fun h => hm_eq (Fin.ext h)
    have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
    have hM0_pos : 0 < P.M0 := by
      unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
    have hpair_lt : m1.1 * P.M0 + m2.1 < P.M0 * P.M0 := by
      calc
        m1.1 * P.M0 + m2.1 < m1.1 * P.M0 + P.M0 := Nat.add_lt_add_left m2.2 _
        _ = (m1.1 + 1) * P.M0 := by ring
        _ ≤ P.M0 * P.M0 := Nat.mul_le_mul_right _ m1.2
    let qIdx : Fin (P.M0 * P.M0 + P.M0 ^ P.q) := ⟨m1.1 * P.M0 + m2.1, by omega⟩
    have hdiv : qIdx.1 / P.M0 = m1.1 := by
      dsimp [qIdx]; rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hM0_pos,
        Nat.div_eq_of_lt m2.2, zero_add]
    have hmod : qIdx.1 % P.M0 = m2.1 := by
      dsimp [qIdx]; rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m2.2]
    have hcond : qIdx.1 / P.M0 ≠ qIdx.1 % P.M0 ∧
        (∀ r : Fin 4, mainRaw P (qIdx.1 / P.M0) r = mainRaw P (qIdx.1 % P.M0) r) := by
      rw [hdiv, hmod]; exact ⟨hm_ne, hraw⟩
    have hge_q : (pairHeightQ P m1.1 m2.1 : ℝ) ≤ mainBayesLoss T P qIdx p_main := by
      unfold mainBayesLoss
      refine Finset.le_inf' _ (Finset.mem_univ ⟨0, hq_pos⟩) (fun aM _ => ?_)
      have hsplit_sum : ∑ m : Fin P.M0, p_main m * (mainQuestionCostQ T P m.1 qIdx.1 aM.1 : ℝ) =
          (1 / 2 : ℝ) * (mainQuestionCostQ T P m1.1 qIdx.1 aM.1 : ℝ) +
          (1 / 2 : ℝ) * (mainQuestionCostQ T P m2.1 qIdx.1 aM.1 : ℝ) := by
        dsimp [p_main]
        have hpt : ∀ m : Fin P.M0,
            ((1 / 2 : ℝ) * (if m = m1 then 1 else 0) + (1 / 2 : ℝ) * (if m = m2 then 1 else 0)) *
              (mainQuestionCostQ T P m.1 qIdx.1 aM.1 : ℝ) =
            (if m = m1 then (1 / 2 : ℝ) * (mainQuestionCostQ T P m1.1 qIdx.1 aM.1 : ℝ) else 0) +
            (if m = m2 then (1 / 2 : ℝ) * (mainQuestionCostQ T P m2.1 qIdx.1 aM.1 : ℝ) else 0) := by
          intro m
          by_cases h1 : m = m1 <;> by_cases h2 : m = m2
          · exfalso; exact hm_eq (h1.symm.trans h2)
          · subst h1; simp [h2]; ring
          · subst h2; simp [h1]; ring
          · simp [h1, h2]
        rw [Finset.sum_congr rfl (fun m _ => hpt m), Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.sum_ite_eq']
        simp
      rw [hsplit_sum]
      by_cases ha0 : aM.1 = 0
      · have hc1 : mainQuestionCostQ T P m1.1 qIdx.1 aM.1 = 0 := by
          unfold mainQuestionCostQ; simp [hpair_lt, hcond, ha0, hmod, hm_ne]
        have hc2 : mainQuestionCostQ T P m2.1 qIdx.1 aM.1 = 2 * pairHeightQ P m1.1 m2.1 := by
          unfold mainQuestionCostQ; simp [hpair_lt, hcond, ha0, hdiv, hmod]
        rw [hc1, hc2]; push_cast; ring_nf; exact le_rfl
      · have hc1 : mainQuestionCostQ T P m1.1 qIdx.1 aM.1 = 2 * pairHeightQ P m1.1 m2.1 := by
          unfold mainQuestionCostQ; simp [hpair_lt, hcond, ha0, hdiv, hmod]
        have hc2 : mainQuestionCostQ T P m2.1 qIdx.1 aM.1 = 0 := by
          unfold mainQuestionCostQ; simp [hpair_lt, hcond, ha0, hdiv, hm_ne.symm]
        rw [hc1, hc2]; push_cast; ring_nf; exact le_rfl
    have hsup : mainBayesLoss T P qIdx p_main ≤ mainG T P p_main := by
      unfold mainG
      exact Finset.le_sup' (fun q => mainBayesLoss T P q p_main) (Finset.mem_univ qIdx)
    have hpair_eq : (pairHeightQ P m1.1 m2.1 : ℝ) =
        (P.B : ℝ) + (1 / 2 : ℝ) * ∑ ℓ : Fin P.lSig, (P.aSig ℓ : ℝ) *
          (if mainSig P m1.1 ℓ ≠ mainSig P m2.1 ℓ then (1 : ℝ) else 0) := by
      unfold pairHeightQ
      push_cast
      congr 2
      refine Finset.sum_congr rfl (fun ℓ _ => ?_)
      by_cases h : mainSig P m1.1 ℓ = mainSig P m2.1 ℓ <;> simp [h]
    have htag_le : (P.B : ℝ) * (if mainTag P m1.1 ≠ mainTag P m2.1 then (1 : ℝ) else 0) ≤
        (P.B : ℝ) := by
      split_ifs <;> linarith [(Nat.cast_nonneg P.B : (0 : ℝ) ≤ (P.B : ℝ))]
    linarith

noncomputable def sigCouplingFn (q : ℕ) (p' q' : Fin q → ℝ) : Fin q × Fin q → ℝ :=
  if h : IsProbDist p' ∧ IsProbDist q' ∧ ∃ c : Fin q, 3 / 4 ≤ p' c ∧ 3 / 4 ≤ q' c then
    antiCenterCoupling (Classical.choose h.2.2) p' q'
  else
    fun xy => p' xy.1 * q' xy.2

noncomputable def tagCouplingFn (T_tag : ℕ) (p' q' : Fin T_tag → ℝ) :
    Fin T_tag × Fin T_tag → ℝ :=
  if h : IsProbDist p' ∧ IsProbDist q' ∧
      (∀ t : Fin T_tag, p' t ≤ 1 / 4) ∧ (∀ t : Fin T_tag, q' t ≤ 1 / 4) then
    Classical.choose (low_corr_tag_coupling h.1 h.2.1 h.2.2.1 h.2.2.2)
  else
    fun xy => p' xy.1 * q' xy.2

private lemma sigCouplingFn_prop {q : ℕ} (p' q' : Fin q → ℝ)
    (hp' : IsProbDist p') (hq' : IsProbDist q') :
    let κ := sigCouplingFn q p' q'
    IsProbDist κ ∧ margLeft κ = p' ∧ margRight κ = q' ∧
    (∀ f g : Fin q → ℝ,
      |probCov κ f g| ≤ (3 / 4 : ℝ) * Real.sqrt (probVar p' f * probVar q' g)) := by
  intro κ
  by_cases h : IsProbDist p' ∧ IsProbDist q' ∧ ∃ c : Fin q, 3 / 4 ≤ p' c ∧ 3 / 4 ≤ q' c
  · have hc := Classical.choose_spec h.2.2
    have hprop := antiCenterCoupling_prop (Classical.choose h.2.2) hp' hq' hc.1 hc.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [κ, sigCouplingFn]; simp only [h, ↓reduceDIte]
      exact (hprop (fun _ => 0) (fun _ => 0)).1
    · ext x; dsimp [κ, sigCouplingFn]; simp only [h, ↓reduceDIte]
      exact (hprop (fun _ => 0) (fun _ => 0)).2.1 x
    · ext y; dsimp [κ, sigCouplingFn]; simp only [h, ↓reduceDIte]
      exact (hprop (fun _ => 0) (fun _ => 0)).2.2.1 y
    · intro f g
      have hcov := (hprop f g).2.2.2.2
      have hvar_nn : 0 ≤ probVar p' f * probVar q' g :=
        mul_nonneg (probVar_nonneg hp'.1 f) (probVar_nonneg hq'.1 g)
      have hsq_nn : 0 ≤ Real.sqrt (probVar p' f * probVar q' g) := Real.sqrt_nonneg _
      have heq_κ : κ = antiCenterCoupling (Classical.choose h.2.2) p' q' := by
        dsimp [κ, sigCouplingFn]; simp [h]
      rw [heq_κ]
      linarith
  · have heq_κ : κ = fun xy => p' xy.1 * q' xy.2 := by
      dsimp [κ, sigCouplingFn]; simp [h]
    rw [heq_κ]
    refine ⟨(indep_coupling_corr hp' hq' (fun _ => 0) (fun _ => 0)).1,
      (indep_coupling_corr hp' hq' (fun _ => 0) (fun _ => 0)).2.1,
      (indep_coupling_corr hp' hq' (fun _ => 0) (fun _ => 0)).2.2.1, ?_⟩
    intro f g
    rw [(indep_coupling_corr hp' hq' f g).2.2.2, abs_zero]
    positivity

private lemma tagCouplingFn_prop {T_tag : ℕ} (p' q' : Fin T_tag → ℝ)
    (hp' : IsProbDist p') (hq' : IsProbDist q') :
    let κ := tagCouplingFn T_tag p' q'
    IsProbDist κ ∧ margLeft κ = p' ∧ margRight κ = q' ∧
    (∀ f g : Fin T_tag → ℝ,
      |probCov κ f g| ≤ (3 / 4 : ℝ) * Real.sqrt (probVar p' f * probVar q' g)) := by
  intro κ
  by_cases h : IsProbDist p' ∧ IsProbDist q' ∧
      (∀ t : Fin T_tag, p' t ≤ 1 / 4) ∧ (∀ t : Fin T_tag, q' t ≤ 1 / 4)
  · have hspec := Classical.choose_spec (low_corr_tag_coupling h.1 h.2.1 h.2.2.1 h.2.2.2)
    have heq_κ : κ = Classical.choose (low_corr_tag_coupling h.1 h.2.1 h.2.2.1 h.2.2.2) := by
      dsimp [κ, tagCouplingFn]; simp [h]
    rw [heq_κ]
    refine ⟨hspec.1, funext hspec.2.1, funext hspec.2.2.1, fun f g =>
      low_corr_tag_single_step h.1 h.2.1 h.2.2.1 h.2.2.2 hspec.1 hspec.2.1 hspec.2.2.1
        hspec.2.2.2.2 f g⟩
  · have heq_κ : κ = fun xy => p' xy.1 * q' xy.2 := by
      dsimp [κ, tagCouplingFn]; simp [h]
    rw [heq_κ]
    refine ⟨(indep_coupling_corr hp' hq' (fun _ => 0) (fun _ => 0)).1,
      (indep_coupling_corr hp' hq' (fun _ => 0) (fun _ => 0)).2.1,
      (indep_coupling_corr hp' hq' (fun _ => 0) (fun _ => 0)).2.2.1, ?_⟩
    intro f g
    rw [(indep_coupling_corr hp' hq' f g).2.2.2, abs_zero]
    positivity

noncomputable def permTestStepOp (P : CompilerParams) (b : ℕ) (mask : Fin b → Bool) :
    ∀ (k : Fin (b * (P.lSig + 1))),
      (stepAlpha P b k → ℝ) → (stepAlpha P b k → ℝ) → (stepAlpha P b k × stepAlpha P b k → ℝ) :=
  fun k p0 q0 =>
    let i : Fin b := ⟨k.1 / (P.lSig + 1), Nat.div_lt_of_lt_mul (by
      rw [mul_comm]; exact k.2)⟩
    if mask i then
      if hs : k.1 % (P.lSig + 1) < P.lSig then
        let e := stepAlphaEquivSig P b hs
        fun ab => sigCouplingFn P.q (fun x => p0 (e.symm x)) (fun x => q0 (e.symm x))
          (e ab.1, e ab.2)
      else
        let e := stepAlphaEquivTag P b hs
        fun ab => tagCouplingFn P.T_tag (fun x => p0 (e.symm x)) (fun x => q0 (e.symm x))
          (e ab.1, e ab.2)
    else
      fun ab => p0 ab.1 * q0 ab.2

lemma permTestStepOp_prop (P : CompilerParams) (b : ℕ) (mask : Fin b → Bool)
    (k : Fin (b * (P.lSig + 1))) (p0 q0 : stepAlpha P b k → ℝ)
    (hp0 : IsProbDist p0) (hq0 : IsProbDist q0) :
    let κ := permTestStepOp P b mask k p0 q0
    IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
    (∀ f g : stepAlpha P b k → ℝ,
      |probCov κ f g| ≤ (3 / 4 : ℝ) * Real.sqrt (probVar p0 f * probVar q0 g)) := by
  intro κ
  let i : Fin b := ⟨k.1 / (P.lSig + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
  by_cases hm : mask i = true
  · by_cases hs : k.1 % (P.lSig + 1) < P.lSig
    · have heq : κ = fun ab => sigCouplingFn P.q
          (fun x => p0 ((stepAlphaEquivSig P b hs).symm x))
          (fun x => q0 ((stepAlphaEquivSig P b hs).symm x))
          ((stepAlphaEquivSig P b hs) ab.1, (stepAlphaEquivSig P b hs) ab.2) := by
        dsimp [κ, permTestStepOp]
        change (if mask i then if hs' : k.1 % (P.lSig + 1) < P.lSig then _ else _ else _) = _
        simp only [hm, ↓reduceIte, hs]
      rw [heq]
      exact transportStepCoupling_prop (stepAlphaEquivSig P b hs) (sigCouplingFn P.q)
        (fun p' q' => sigCouplingFn_prop p' q') hp0 hq0
    · have heq : κ = fun ab => tagCouplingFn P.T_tag
          (fun x => p0 ((stepAlphaEquivTag P b hs).symm x))
          (fun x => q0 ((stepAlphaEquivTag P b hs).symm x))
          ((stepAlphaEquivTag P b hs) ab.1, (stepAlphaEquivTag P b hs) ab.2) := by
        dsimp [κ, permTestStepOp]
        change (if mask i then if hs' : k.1 % (P.lSig + 1) < P.lSig then _ else _ else _) = _
        simp only [hm, ↓reduceIte, hs]
      rw [heq]
      exact transportStepCoupling_prop (stepAlphaEquivTag P b hs) (tagCouplingFn P.T_tag)
        (fun p' q' => tagCouplingFn_prop p' q') hp0 hq0
  · have hm_f : mask i = false := Bool.eq_false_iff.mpr hm
    have heq : κ = fun ab => p0 ab.1 * q0 ab.2 := by
      dsimp [κ, permTestStepOp]
      change (if mask i then _ else _) = _
      simp [hm_f]
    rw [heq]
    refine ⟨(indep_coupling_corr hp0 hq0 (fun _ => 0) (fun _ => 0)).1,
      (indep_coupling_corr hp0 hq0 (fun _ => 0) (fun _ => 0)).2.1,
      (indep_coupling_corr hp0 hq0 (fun _ => 0) (fun _ => 0)).2.2.1, ?_⟩
    intro f g
    rw [(indep_coupling_corr hp0 hq0 f g).2.2.2, abs_zero]
    positivity

noncomputable def prodStepEquiv (P : CompilerParams) (b : ℕ) :
    Fin b × Fin (P.lSig + 1) ≃ Fin (b * (P.lSig + 1)) where
  toFun is := ⟨is.1.1 * (P.lSig + 1) + is.2.1, by
    calc
      is.1.1 * (P.lSig + 1) + is.2.1 < is.1.1 * (P.lSig + 1) + (P.lSig + 1) :=
        Nat.add_lt_add_left is.2.2 _
      _ = (is.1.1 + 1) * (P.lSig + 1) := by ring
      _ ≤ b * (P.lSig + 1) := Nat.mul_le_mul_right _ is.1.2⟩
  invFun k :=
    (⟨k.1 / (P.lSig + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩,
     ⟨k.1 % (P.lSig + 1), Nat.mod_lt _ (by omega)⟩)
  left_inv is := by
    ext
    · simp [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < P.lSig + 1),
        Nat.div_eq_of_lt is.2.2]
    · simp [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt is.2.2]
  right_inv k := by ext; simp [mul_comm, Nat.div_add_mod]

lemma rawFiberEquiv_symm_mainRaw (P : CompilerParams) (b : ℕ)
    (R : Word (Fin 4 → Fin P.q) b)
    (y : ∀ k : Fin (b * (P.lSig + 1)), stepAlpha P b k) (i : Fin b) :
    mainRaw P ((rawFiberEquiv P b).symm (R, y) i).1 = R i := by
  unfold rawFiberEquiv
  simp only [Equiv.trans_symm, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.piCongrRight_symm,
    Equiv.piCongrRight_apply, Equiv.arrowProdEquivProdArrow]
  change mainRaw P ((mainM0Equiv P).symm (R i, (stepTupleEquiv P b).symm y i)).1 = R i
  ext r
  exact mainRaw_mainIdxEncode P (R i) _ _ r

lemma rawFiberEquiv_symm_mainSig (P : CompilerParams) (b : ℕ)
    (R : Word (Fin 4 → Fin P.q) b)
    (y : ∀ k : Fin (b * (P.lSig + 1)), stepAlpha P b k) (i : Fin b) (ℓ : Fin P.lSig)
    (hs : (prodStepEquiv P b (i, ℓ.castSucc)).1 % (P.lSig + 1) < P.lSig) :
    mainSig P ((rawFiberEquiv P b).symm (R, y) i).1 ℓ =
      stepAlphaEquivSig P b hs (y (prodStepEquiv P b (i, ℓ.castSucc))) := by
  unfold rawFiberEquiv
  simp only [Equiv.trans_symm, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.piCongrRight_symm,
    Equiv.piCongrRight_apply, Equiv.arrowProdEquivProdArrow]
  change mainSig P ((mainM0Equiv P).symm (R i, (stepTupleEquiv P b).symm y i)).1 ℓ = _
  rw [show ((mainM0Equiv P).symm (R i, (stepTupleEquiv P b).symm y i)) =
      mainIdxEncode P (R i) ((stepTupleEquiv P b).symm y i).1
        ((stepTupleEquiv P b).symm y i).2 from rfl, mainSig_mainIdxEncode]
  dsimp [stepTupleEquiv]
  have hk_eq : (⟨i.1 * (P.lSig + 1) + ℓ.1, by
      calc
        i.1 * (P.lSig + 1) + ℓ.1 < i.1 * (P.lSig + 1) + (P.lSig + 1) := by
          have := ℓ.2; omega
        _ = (i.1 + 1) * (P.lSig + 1) := by ring
        _ ≤ b * (P.lSig + 1) := Nat.mul_le_mul_right _ i.2⟩ : Fin (b * (P.lSig + 1))) =
      prodStepEquiv P b (i, ℓ.castSucc) := rfl
  have hcast : ∀ (k1 k2 : Fin (b * (P.lSig + 1))) (hk : k1 = k2)
      (h1 : k1.1 % (P.lSig + 1) < P.lSig) (h2 : k2.1 % (P.lSig + 1) < P.lSig),
      stepAlphaEquivSig P b h1 (y k1) = stepAlphaEquivSig P b h2 (y k2) := by
    rintro k1 k2 rfl h1 h2; rfl
  exact hcast _ _ hk_eq _ hs

lemma rawFiberEquiv_symm_mainTag (P : CompilerParams) (b : ℕ)
    (R : Word (Fin 4 → Fin P.q) b)
    (y : ∀ k : Fin (b * (P.lSig + 1)), stepAlpha P b k) (i : Fin b)
    (hns : ¬ (prodStepEquiv P b (i, Fin.last P.lSig)).1 % (P.lSig + 1) < P.lSig) :
    mainTag P ((rawFiberEquiv P b).symm (R, y) i).1 =
      stepAlphaEquivTag P b hns (y (prodStepEquiv P b (i, Fin.last P.lSig))) := by
  unfold rawFiberEquiv
  simp only [Equiv.trans_symm, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.piCongrRight_symm,
    Equiv.piCongrRight_apply, Equiv.arrowProdEquivProdArrow]
  change mainTag P ((mainM0Equiv P).symm (R i, (stepTupleEquiv P b).symm y i)).1 = _
  rw [show ((mainM0Equiv P).symm (R i, (stepTupleEquiv P b).symm y i)) =
      mainIdxEncode P (R i) ((stepTupleEquiv P b).symm y i).1
        ((stepTupleEquiv P b).symm y i).2 from rfl, mainTag_mainIdxEncode]
  dsimp [stepTupleEquiv]
  have hk_eq : (⟨i.1 * (P.lSig + 1) + P.lSig, by
      calc
        i.1 * (P.lSig + 1) + P.lSig < i.1 * (P.lSig + 1) + (P.lSig + 1) := by omega
        _ = (i.1 + 1) * (P.lSig + 1) := by ring
        _ ≤ b * (P.lSig + 1) := Nat.mul_le_mul_right _ i.2⟩ : Fin (b * (P.lSig + 1))) =
      prodStepEquiv P b (i, Fin.last P.lSig) := rfl
  have hcast : ∀ (k1 k2 : Fin (b * (P.lSig + 1))) (hk : k1 = k2)
      (h1 : ¬ k1.1 % (P.lSig + 1) < P.lSig) (h2 : ¬ k2.1 % (P.lSig + 1) < P.lSig),
      stepAlphaEquivTag P b h1 (y k1) = stepAlphaEquivTag P b h2 (y k2) := by
    rintro k1 k2 rfl h1 h2; rfl
  exact hcast _ _ hk_eq _ hns

noncomputable def gibbsSigCenterProb (P : CompilerParams) (ℓ : Fin P.lSig) (c : Fin P.q)
    (x : Fin P.q) : ℝ :=
  (2 : ℝ) ^ (-(if x = c then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))) / gibbsSigZ P ℓ

lemma gibbsSigCenterProb_prop (P : CompilerParams) (ℓ : Fin P.lSig) (c : Fin P.q)
    {p' : Fin P.q → ℝ} (hp' : IsProbDist p') :
    IsProbDist (gibbsSigCenterProb P ℓ c) ∧
    (∀ x, 0 < gibbsSigCenterProb P ℓ c x) ∧
    log2 (gibbsSigZ P ℓ) - shannonEntropy p' + (P.aSig ℓ.1 : ℝ) * (1 - p' c) =
      klDiv p' (gibbsSigCenterProb P ℓ c) := by
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  let cost : Fin P.q → ℝ := fun x => if x = c then 0 else (P.aSig ℓ.1 : ℝ)
  have hZ_eq : ∑ x : Fin P.q, (2 : ℝ) ^ (-cost x) = gibbsSigZ P ℓ := by
    unfold gibbsSigZ gibbsSigCost
    let e0 : Fin P.q := ⟨0, hq_pos⟩
    have hsplit1 := Finset.add_sum_erase Finset.univ (fun x : Fin P.q => (2 : ℝ) ^ (-cost x))
      (Finset.mem_univ c)
    have hsplit2 := Finset.add_sum_erase Finset.univ
      (fun e : Fin P.q => (2 : ℝ) ^ (-(if e.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))))
      (Finset.mem_univ e0)
    have hc_val : (2 : ℝ) ^ (-cost c) = 1 := by simp [cost]
    have he0_val : (2 : ℝ) ^ (-(if e0.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))) = 1 := by
      simp [e0]
    have hr1 : ∑ x ∈ Finset.univ.erase c, (2 : ℝ) ^ (-cost x) =
        ((P.q - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(P.aSig ℓ.1 : ℝ)) := by
      have hpt : ∀ x ∈ Finset.univ.erase c, (2 : ℝ) ^ (-cost x) = (2 : ℝ) ^ (-(P.aSig ℓ.1 : ℝ)) :=
        fun x hx => by simp [cost, (Finset.mem_erase.mp hx).1]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c),
        Finset.card_fin, nsmul_eq_mul]
    have hr2 : ∑ e ∈ Finset.univ.erase e0,
        (2 : ℝ) ^ (-(if e.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))) =
        ((P.q - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(P.aSig ℓ.1 : ℝ)) := by
      have hpt : ∀ e ∈ Finset.univ.erase e0,
          (2 : ℝ) ^ (-(if e.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))) =
            (2 : ℝ) ^ (-(P.aSig ℓ.1 : ℝ)) := fun e he => by
        have hne : e.1 ≠ 0 := fun h => (Finset.mem_erase.mp he).1 (Fin.ext h)
        simp [hne]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ e0),
        Finset.card_fin, nsmul_eq_mul]
    linarith
  have hZ_pos : 0 < gibbsSigZ P ℓ := by
    rw [← hZ_eq]
    exact Finset.sum_pos (fun _ _ => by positivity) (fin_univ_nonempty hq_pos)
  have hprob : IsProbDist (gibbsSigCenterProb P ℓ c) := ⟨fun _ => by
    unfold gibbsSigCenterProb; exact div_nonneg (by positivity) hZ_pos.le, by
    unfold gibbsSigCenterProb; rw [← finset_sum_div, ← hZ_eq, div_self hZ_pos.ne']⟩
  have hpos : ∀ x, 0 < gibbsSigCenterProb P ℓ c x := fun x => by
    unfold gibbsSigCenterProb; exact div_pos (by positivity) hZ_pos
  have hkl := @klDiv_gibbs_eq _ _ ⟨c⟩ cost hp'
  have hkl_fun : (fun x : Fin P.q => (2 : ℝ) ^ (-cost x) / ∑ y : Fin P.q, (2 : ℝ) ^ (-cost y)) =
      gibbsSigCenterProb P ℓ c := by
    ext x; rw [hZ_eq]; rfl
  have hcost_exp : ∑ x : Fin P.q, p' x * cost x = (P.aSig ℓ.1 : ℝ) * (1 - p' c) := by
    have hpt : ∀ x : Fin P.q, p' x * cost x =
        (P.aSig ℓ.1 : ℝ) * (if x = c then 0 else p' x) := fun x => by
      dsimp [cost]; by_cases h : x = c <;> simp [h]; ring
    rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum]
    have hsplit := Finset.add_sum_erase Finset.univ p' (Finset.mem_univ c)
    have hsum_er : ∑ x : Fin P.q, (if x = c then (0 : ℝ) else p' x) = 1 - p' c := by
      rw [← Finset.add_sum_erase Finset.univ (fun x => if x = c then (0 : ℝ) else p' x)
        (Finset.mem_univ c)]
      have h1 : (if c = c then (0 : ℝ) else p' c) = 0 := by simp
      have h2 : ∑ x ∈ Finset.univ.erase c, (if x = c then (0 : ℝ) else p' x) =
          ∑ x ∈ Finset.univ.erase c, p' x :=
        Finset.sum_congr rfl (fun x hx => by simp [(Finset.mem_erase.mp hx).1])
      linarith [hp'.2]
    rw [hsum_er]
  rw [hZ_eq, hkl_fun, hcost_exp] at hkl
  exact ⟨hprob, hpos, by linarith⟩

noncomputable def permTestTargetConst (P : CompilerParams) (b : ℕ) (mask : Fin b → Bool)
    (k : Fin (b * (P.lSig + 1))) : ℝ :=
  let i : Fin b := ⟨k.1 / (P.lSig + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
  let s := k.1 % (P.lSig + 1)
  if mask i then
    if hs : s < P.lSig then log2 (gibbsSigZ P ⟨s, hs⟩)
    else log2 (P.T_tag : ℝ) - (P.B : ℝ)
  else
    if s < P.lSig then (P.kPow : ℝ)
    else log2 (P.T_tag : ℝ)

noncomputable def permTestPairCostTerm (P : CompilerParams) (b : ℕ) (mask : Fin b → Bool)
    (k : Fin (b * (P.lSig + 1))) (_p0 _q0 : stepAlpha P b k → ℝ)
    (κ : stepAlpha P b k × stepAlpha P b k → ℝ) : ℝ :=
  let i : Fin b := ⟨k.1 / (P.lSig + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
  let s := k.1 % (P.lSig + 1)
  if mask i then
    if s < P.lSig then
      ((P.aSig s : ℝ) / 2) * ∑ ab : stepAlpha P b k × stepAlpha P b k,
        κ ab * (if ab.1 ≠ ab.2 then (1 : ℝ) else 0)
    else
      (P.B : ℝ) * ∑ ab : stepAlpha P b k × stepAlpha P b k,
        κ ab * (if ab.1 ≠ ab.2 then (1 : ℝ) else 0)
  else 0

noncomputable def permTestStepSlack (P : CompilerParams) (b : ℕ) (mask : Fin b → Bool)
    (k : Fin (b * (P.lSig + 1))) (p0 q0 : stepAlpha P b k → ℝ)
    (κ : stepAlpha P b k × stepAlpha P b k → ℝ) : ℝ :=
  permTestTargetConst P b mask k - (shannonEntropy p0 + shannonEntropy q0) / 2 +
    permTestPairCostTerm P b mask k p0 q0 κ

private lemma permTestTargetConst_sum (P : CompilerParams) (b : ℕ) (mask : Fin b → Bool) :
    (∑ k : Fin (b * (P.lSig + 1)), permTestTargetConst P b mask k) =
      (b : ℝ) * (log2 (P.M0 : ℝ) - 4 * (P.kPow : ℝ)) -
        ∑ i : Fin b, if mask i then permTestCmain P else 0 := by
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hM0_eq : log2 (P.M0 : ℝ) =
      (4 + (P.lSig : ℝ)) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ) := by
    have h1 : (P.M0 : ℝ) = (2 : ℝ) ^ ((4 + P.lSig) * P.kPow) * (P.T_tag : ℝ) := by
      unfold CompilerParams.M0 CompilerParams.q
      push_cast
      rw [← pow_mul]
      ring
    have h2 : log2 ((2 : ℝ) ^ ((4 + P.lSig) * P.kPow)) = ((4 + P.lSig) * P.kPow : ℕ) := by
      simpa using log2_two_pow ((4 + P.lSig) * P.kPow)
    rw [h1, log2_mul_pos (by positivity) (Nat.cast_pos.mpr P.T_tag_pos)]
    push_cast at h2 ⊢
    rw [h2]
    ring
  have hsig_Z := permTest_gibbs_sig_prop P
  have hCm_eq : permTestCmain P =
      (P.B : ℝ) + (P.lSig : ℝ) * (P.kPow : ℝ) - ∑ ℓ : Fin P.lSig, log2 (gibbsSigZ P ℓ) := by
    unfold permTestCmain permTestCs
    linarith [hsig_Z.2.2]
  rw [← Equiv.sum_comp (prodStepEquiv P b), Fintype.sum_prod_type]
  have hrow : ∀ i : Fin b, (∑ s : Fin (P.lSig + 1),
      permTestTargetConst P b mask (prodStepEquiv P b (i, s))) =
      (log2 (P.M0 : ℝ) - 4 * (P.kPow : ℝ)) - if mask i then permTestCmain P else 0 := by
    intro i
    have hk_div : ∀ s : Fin (P.lSig + 1), (prodStepEquiv P b (i, s)).1 / (P.lSig + 1) = i.1 :=
      fun s => by
        dsimp [prodStepEquiv]
        rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < P.lSig + 1),
          Nat.div_eq_of_lt s.2, zero_add]
    have hk_mod : ∀ s : Fin (P.lSig + 1), (prodStepEquiv P b (i, s)).1 % (P.lSig + 1) = s.1 :=
      fun s => by
        dsimp [prodStepEquiv]
        rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
    rw [Fin.sum_univ_castSucc]
    have hlast_nlt : ¬ (prodStepEquiv P b (i, Fin.last P.lSig)).1 % (P.lSig + 1) < P.lSig := by
      rw [hk_mod]; simp
    by_cases hm : mask i = true
    · have hi_eq : ∀ s : Fin (P.lSig + 1), (⟨(prodStepEquiv P b (i, s)).1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact (prodStepEquiv P b (i, s)).2)⟩ : Fin b) =
          i := fun s => by ext; exact hk_div s
      have hsig_part : ∑ s : Fin P.lSig, permTestTargetConst P b mask
          (prodStepEquiv P b (i, s.castSucc)) = ∑ ℓ : Fin P.lSig, log2 (gibbsSigZ P ℓ) := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        have hs_lt : (prodStepEquiv P b (i, s.castSucc)).1 % (P.lSig + 1) < P.lSig := by
          rw [hk_mod]; exact s.2
        unfold permTestTargetConst
        rw [hi_eq s.castSucc]
        simp only [hm, ↓reduceIte, hs_lt]
        congr 2; ext; exact hk_mod s.castSucc
      have htag_part : permTestTargetConst P b mask (prodStepEquiv P b (i, Fin.last P.lSig)) =
          log2 (P.T_tag : ℝ) - (P.B : ℝ) := by
        unfold permTestTargetConst
        rw [hi_eq (Fin.last P.lSig)]
        simp only [hm, ↓reduceIte, hlast_nlt]
      rw [hsig_part, htag_part, hm]
      simp only [↓reduceIte]
      linarith [hM0_eq, hCm_eq]
    · have hm_f : mask i = false := Bool.eq_false_iff.mpr hm
      have hi_eq : ∀ s : Fin (P.lSig + 1), (⟨(prodStepEquiv P b (i, s)).1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact (prodStepEquiv P b (i, s)).2)⟩ : Fin b) =
          i := fun s => by ext; exact hk_div s
      have hsig_part : ∑ s : Fin P.lSig, permTestTargetConst P b mask
          (prodStepEquiv P b (i, s.castSucc)) = (P.lSig : ℝ) * (P.kPow : ℝ) := by
        have hpt : ∀ s : Fin P.lSig, permTestTargetConst P b mask
            (prodStepEquiv P b (i, s.castSucc)) = (P.kPow : ℝ) := fun s => by
          have hs_lt : (prodStepEquiv P b (i, s.castSucc)).1 % (P.lSig + 1) < P.lSig := by
            rw [hk_mod]; exact s.2
          unfold permTestTargetConst
          rw [hi_eq s.castSucc]
          simp [hm_f, hs_lt]
        rw [Finset.sum_congr rfl (fun s _ => hpt s), Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
      have htag_part : permTestTargetConst P b mask (prodStepEquiv P b (i, Fin.last P.lSig)) =
          log2 (P.T_tag : ℝ) := by
        unfold permTestTargetConst
        rw [hi_eq (Fin.last P.lSig)]
        simp [hm_f, hlast_nlt]
      rw [hsig_part, htag_part, hm_f]
      simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
      linarith [hM0_eq]
  rw [Finset.sum_congr rfl (fun i _ => hrow i), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]

private lemma permTest_kl_uniform_eq {T_tag : ℕ} (hT : 0 < T_tag) {p' : Fin T_tag → ℝ}
    (hp' : IsProbDist p') :
    log2 (T_tag : ℝ) - shannonEntropy p' = klDiv p' (fun _ => 1 / (T_tag : ℝ)) := by
  have hT_pos : (0 : ℝ) < (T_tag : ℝ) := Nat.cast_pos.mpr hT
  unfold klDiv shannonEntropy
  have hpt : ∀ t : Fin T_tag,
      (if p' t = 0 then (0 : ℝ) else p' t * log2 (p' t / (1 / (T_tag : ℝ)))) =
      (if p' t = 0 then 0 else p' t * log2 (p' t)) + p' t * log2 (T_tag : ℝ) := by
    intro t
    by_cases ht : p' t = 0
    · simp [ht]
    · simp only [ht, ↓reduceIte]
      have ht_pos : 0 < p' t := lt_of_le_of_ne (hp'.1 t) (Ne.symm ht)
      rw [one_div (T_tag : ℝ), div_inv_eq_mul, log2_mul_pos ht_pos hT_pos]
      ring
  rw [Finset.sum_congr rfl (fun t _ => hpt t), Finset.sum_add_distrib, ← Finset.sum_mul, hp'.2,
    one_mul]
  ring

lemma permTestStepSlack_lower_props (P : CompilerParams) (b : ℕ) (mask : Fin b → Bool)
    (k : Fin (b * (P.lSig + 1))) (p0 q0 : stepAlpha P b k → ℝ)
    (hp0 : IsProbDist p0) (hq0 : IsProbDist q0) :
    let i : Fin b := ⟨k.1 / (P.lSig + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
    let s := k.1 % (P.lSig + 1)
    let κ := permTestStepOp P b mask k p0 q0
    0 ≤ permTestStepSlack P b mask k p0 q0 κ ∧
    (mask i = true → ∀ hs : s < P.lSig,
      let e := stepAlphaEquivSig P b hs
      let p' : Fin P.q → ℝ := fun x => p0 (e.symm x)
      let q' : Fin P.q → ℝ := fun x => q0 (e.symm x)
      let ℓ : Fin P.lSig := ⟨s, hs⟩
      (∀ c : Fin P.q, 3 / 4 ≤ p' c ∧ 3 / 4 ≤ q' c →
        (1 / 2 : ℝ) * klDiv p' (gibbsSigCenterProb P ℓ c) ≤
          permTestStepSlack P b mask k p0 q0 κ) ∧
      ((∀ c : Fin P.q, ¬ (3 / 4 ≤ p' c ∧ 3 / 4 ≤ q' c)) →
        (1 : ℝ) ≤ permTestStepSlack P b mask k p0 q0 κ)) ∧
    (mask i = true → ∀ hns : ¬ s < P.lSig,
      let e := stepAlphaEquivTag P b hns
      let p' : Fin P.T_tag → ℝ := fun x => p0 (e.symm x)
      let q' : Fin P.T_tag → ℝ := fun x => q0 (e.symm x)
      (((∀ t, p' t ≤ 1 / 4) ∧ (∀ t, q' t ≤ 1 / 4)) →
        (1 / 2 : ℝ) * klDiv p' (fun _ => 1 / (P.T_tag : ℝ)) ≤
          permTestStepSlack P b mask k p0 q0 κ) ∧
      ((¬ ((∀ t, p' t ≤ 1 / 4) ∧ (∀ t, q' t ≤ 1 / 4))) →
        (1 : ℝ) ≤ permTestStepSlack P b mask k p0 q0 κ)) ∧
    (mask i = false →
      (∀ hs : s < P.lSig,
        ((P.kPow : ℝ) - shannonEntropy p0) / 2 ≤ permTestStepSlack P b mask k p0 q0 κ ∧
        0 ≤ (P.kPow : ℝ) - shannonEntropy p0) ∧
      (∀ _hns : ¬ s < P.lSig,
        (log2 (P.T_tag : ℝ) - shannonEntropy p0) / 2 ≤ permTestStepSlack P b mask k p0 q0 κ ∧
        0 ≤ log2 (P.T_tag : ℝ) - shannonEntropy p0)) := by
  intro i s κ
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hT_pos : 0 < P.T_tag := P.T_tag_pos
  have hlogq : log2 (P.q : ℝ) = (P.kPow : ℝ) := by
    unfold CompilerParams.q
    exact log2_two_pow P.kPow
  have hlogT : log2 (P.T_tag : ℝ) = 16 * ((P.B : ℝ) + 1) := by
    unfold CompilerParams.T_tag
    rw [log2_two_pow]
    push_cast; rfl
  have hs_active_fn : mask i = true → ∀ hs : s < P.lSig,
      let e := stepAlphaEquivSig P b hs
      let p' : Fin P.q → ℝ := fun x => p0 (e.symm x)
      let q' : Fin P.q → ℝ := fun x => q0 (e.symm x)
      let ℓ : Fin P.lSig := ⟨s, hs⟩
      (∀ c : Fin P.q, 3 / 4 ≤ p' c ∧ 3 / 4 ≤ q' c →
        (1 / 2 : ℝ) * klDiv p' (gibbsSigCenterProb P ℓ c) ≤
          permTestStepSlack P b mask k p0 q0 κ) ∧
      ((∀ c : Fin P.q, ¬ (3 / 4 ≤ p' c ∧ 3 / 4 ≤ q' c)) →
        (1 : ℝ) ≤ permTestStepSlack P b mask k p0 q0 κ) := by
    intro hm hs e p' q' ℓ
    have hp' : IsProbDist p' := ⟨fun _ => hp0.1 _,
      (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).trans hp0.2⟩
    have hq' : IsProbDist q' := ⟨fun _ => hq0.1 _,
      (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).trans hq0.2⟩
    have hHp : shannonEntropy p' = shannonEntropy p0 := shannonEntropy_equiv_invariant e.symm p0
    have hHq : shannonEntropy q' = shannonEntropy q0 := shannonEntropy_equiv_invariant e.symm q0
    have hκ_eq : κ = fun ab => sigCouplingFn P.q p' q' (e ab.1, e ab.2) := by
      dsimp [κ, permTestStepOp]
      change (if mask i then if hs' : s < P.lSig then _ else _ else _) = _
      simp [hm, hs, e, p', q']
    have hdis_eq : (∑ ab : stepAlpha P b k × stepAlpha P b k,
        κ ab * (if ab.1 ≠ ab.2 then (1 : ℝ) else 0)) =
        ∑ xy : Fin P.q × Fin P.q,
          sigCouplingFn P.q p' q' xy * (if xy.1 ≠ xy.2 then (1 : ℝ) else 0) := by
      rw [hκ_eq]
      exact Fintype.sum_equiv (Equiv.prodCongr e e) _ _ (fun ab => by
        have hne : (ab.1 ≠ ab.2) ↔ (e ab.1 ≠ e ab.2) := (e.injective.ne_iff).symm
        simp [hne])
    have hslack_eq : permTestStepSlack P b mask k p0 q0 κ =
        log2 (gibbsSigZ P ℓ) - (shannonEntropy p' + shannonEntropy q') / 2 +
        ((P.aSig s : ℝ) / 2) * ∑ xy : Fin P.q × Fin P.q,
          sigCouplingFn P.q p' q' xy * (if xy.1 ≠ xy.2 then (1 : ℝ) else 0) := by
      unfold permTestStepSlack permTestTargetConst permTestPairCostTerm
      change (if mask i then if hs' : s < P.lSig then _ else _ else _) -
          (shannonEntropy p0 + shannonEntropy q0) / 2 +
          (if mask i then if s < P.lSig then _ else _ else _) = _
      simp only [hm, ↓reduceIte, hs]
      rw [hHp, hHq, hdis_eq]
      rfl
    constructor
    · intro c hc
      have hhex : ∃ c0 : Fin P.q, 3 / 4 ≤ p' c0 ∧ 3 / 4 ≤ q' c0 := ⟨c, hc⟩
      have hcond : IsProbDist p' ∧ IsProbDist q' ∧
          ∃ c0 : Fin P.q, 3 / 4 ≤ p' c0 ∧ 3 / 4 ≤ q' c0 := ⟨hp', hq', hhex⟩
      have hc0_eq : Classical.choose hcond.2.2 = c := by
        have hc0 := Classical.choose_spec hcond.2.2
        by_contra hne
        have hsum : p' (Classical.choose hcond.2.2) + p' c ≤ 1 := by
          rw [← Finset.add_sum_erase Finset.univ p' (Finset.mem_univ c)]
          have hle := Finset.single_le_sum (fun x _ => hp'.1 x)
            (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
          linarith [hp'.2]
        linarith [hc0.1, hc.1]
      have hsig_eq : sigCouplingFn P.q p' q' = antiCenterCoupling c p' q' := by
        unfold sigCouplingFn; simp only [hcond, ↓reduceDIte]; rw [hc0_eq]
      have hprop := antiCenterCoupling_prop c hp' hq' hc.1 hc.2 (fun _ => 0) (fun _ => 0)
      rw [hslack_eq, hsig_eq, hprop.2.2.2.1]
      have hkl1 := gibbsSigCenterProb_prop P ℓ c hp'
      have hkl2 := gibbsSigCenterProb_prop P ℓ c hq'
      have hkl2_nn : 0 ≤ klDiv q' (gibbsSigCenterProb P ℓ c) :=
        klDiv_nonneg hq' hkl2.1 (fun x _ => hkl2.2.1 x)
      have ha_eq : (P.aSig s : ℝ) = (P.aSig ℓ.1 : ℝ) := rfl
      rw [ha_eq]
      linarith [hkl1.2.2, hkl2.2.2]
    · intro hno
      have hcond : ¬ (IsProbDist p' ∧ IsProbDist q' ∧
          ∃ c0 : Fin P.q, 3 / 4 ≤ p' c0 ∧ 3 / 4 ≤ q' c0) := fun h =>
        let ⟨c, hc⟩ := h.2.2; hno c hc
      have hsig_eq : sigCouplingFn P.q p' q' = fun xy => p' xy.1 * q' xy.2 := by
        unfold sigCouplingFn; simp [hcond]
      have hdis_ge : 1 / 4 ≤ ∑ xy : Fin P.q × Fin P.q,
          (p' xy.1 * q' xy.2) * (if xy.1 ≠ xy.2 then (1 : ℝ) else 0) := by
        have htot : (∑ xy : Fin P.q × Fin P.q, p' xy.1 * q' xy.2) =
            (∑ xy : Fin P.q × Fin P.q, (p' xy.1 * q' xy.2) *
              (if xy.1 ≠ xy.2 then (1 : ℝ) else 0)) +
            ∑ xy : Fin P.q × Fin P.q, (p' xy.1 * q' xy.2) *
              (if xy.1 = xy.2 then (1 : ℝ) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun xy _ => by by_cases h : xy.1 = xy.2 <;> simp [h])
        have hind := (indep_coupling_corr hp' hq' (fun _ => 0) (fun _ => 0)).1.2
        have hdiag : ∑ xy : Fin P.q × Fin P.q, (p' xy.1 * q' xy.2) *
            (if xy.1 = xy.2 then (1 : ℝ) else 0) = ∑ x : Fin P.q, p' x * q' x := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun x _ => by
            rw [Finset.sum_eq_single x]
            · simp
            · intro y _ hne; simp [Ne.symm hne]
            · intro hk; exact (hk (Finset.mem_univ _)).elim)
        have hno_le := no_common_center_indep_disagree hp' hq' hno
        linarith
      have hHp_le : shannonEntropy p' ≤ (P.kPow : ℝ) := by
        have h := @shannonEntropy_le_log2_card _ _ ⟨⟨0, hq_pos⟩⟩ _ hp'
        rw [Fintype.card_fin, hlogq] at h; exact h
      have hHq_le : shannonEntropy q' ≤ (P.kPow : ℝ) := by
        have h := @shannonEntropy_le_log2_card _ _ ⟨⟨0, hq_pos⟩⟩ _ hq'
        rw [Fintype.card_fin, hlogq] at h; exact h
      have hZ_ge1 : 0 ≤ log2 (gibbsSigZ P ℓ) := by
        refine log2_nonneg ?_
        unfold gibbsSigZ gibbsSigCost
        have h1 : (2 : ℝ) ^ (-(if (⟨0, hq_pos⟩ : Fin P.q).1 = 0 then (0 : ℝ) else
            (P.aSig ℓ.1 : ℝ))) = 1 := by simp
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hq_pos⟩ : Fin P.q)), h1]
        have hnn : 0 ≤ ∑ e ∈ Finset.univ.erase (⟨0, hq_pos⟩ : Fin P.q),
            (2 : ℝ) ^ (-(if e.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))) :=
          Finset.sum_nonneg (fun _ _ => by positivity)
        linarith
      have ha_big : (P.kPow : ℝ) + 1 ≤ (P.aSig s : ℝ) / 8 := by
        have h1 : P.kPow ≤ P.q := (Nat.lt_pow_self (by norm_num : 1 < 2)).le
        have h2 : 32 ≤ P.q := P.q_ge_32
        have h3 : 1 ≤ CompilerParams.wSig s := by
          unfold CompilerParams.wSig; exact Nat.one_le_two_pow
        have h4 : P.aSig s = 64 * P.q * CompilerParams.wSig s := rfl
        have h5 : 64 * P.q ≤ P.aSig s := by nlinarith
        have h1R : (P.kPow : ℝ) ≤ (P.q : ℝ) := by exact_mod_cast h1
        have h2R : (32 : ℝ) ≤ (P.q : ℝ) := by exact_mod_cast h2
        have h5R : 64 * (P.q : ℝ) ≤ (P.aSig s : ℝ) := by exact_mod_cast h5
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdis_ge (by positivity : (0 : ℝ) ≤ (P.aSig s : ℝ) / 2)
      rw [hslack_eq, hsig_eq]
      linarith
  have ht_active_fn : mask i = true → ∀ hns : ¬ s < P.lSig,
      let e := stepAlphaEquivTag P b hns
      let p' : Fin P.T_tag → ℝ := fun x => p0 (e.symm x)
      let q' : Fin P.T_tag → ℝ := fun x => q0 (e.symm x)
      (((∀ t, p' t ≤ 1 / 4) ∧ (∀ t, q' t ≤ 1 / 4)) →
        (1 / 2 : ℝ) * klDiv p' (fun _ => 1 / (P.T_tag : ℝ)) ≤
          permTestStepSlack P b mask k p0 q0 κ) ∧
      ((¬ ((∀ t, p' t ≤ 1 / 4) ∧ (∀ t, q' t ≤ 1 / 4))) →
        (1 : ℝ) ≤ permTestStepSlack P b mask k p0 q0 κ) := by
    intro hm hns e p' q'
    have hp' : IsProbDist p' := ⟨fun _ => hp0.1 _,
      (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).trans hp0.2⟩
    have hq' : IsProbDist q' := ⟨fun _ => hq0.1 _,
      (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).trans hq0.2⟩
    have hHp : shannonEntropy p' = shannonEntropy p0 := shannonEntropy_equiv_invariant e.symm p0
    have hHq : shannonEntropy q' = shannonEntropy q0 := shannonEntropy_equiv_invariant e.symm q0
    have hκ_eq : κ = fun ab => tagCouplingFn P.T_tag p' q' (e ab.1, e ab.2) := by
      dsimp [κ, permTestStepOp]
      change (if mask i then if hs' : s < P.lSig then _ else _ else _) = _
      simp [hm, hns, e, p', q']
    have hdis_eq : (∑ ab : stepAlpha P b k × stepAlpha P b k,
        κ ab * (if ab.1 ≠ ab.2 then (1 : ℝ) else 0)) =
        ∑ xy : Fin P.T_tag × Fin P.T_tag,
          tagCouplingFn P.T_tag p' q' xy * (if xy.1 ≠ xy.2 then (1 : ℝ) else 0) := by
      rw [hκ_eq]
      exact Fintype.sum_equiv (Equiv.prodCongr e e) _ _ (fun ab => by
        have hne : (ab.1 ≠ ab.2) ↔ (e ab.1 ≠ e ab.2) := (e.injective.ne_iff).symm
        simp [hne])
    have hslack_eq : permTestStepSlack P b mask k p0 q0 κ =
        log2 (P.T_tag : ℝ) - (P.B : ℝ) - (shannonEntropy p' + shannonEntropy q') / 2 +
        (P.B : ℝ) * ∑ xy : Fin P.T_tag × Fin P.T_tag,
          tagCouplingFn P.T_tag p' q' xy * (if xy.1 ≠ xy.2 then (1 : ℝ) else 0) := by
      unfold permTestStepSlack permTestTargetConst permTestPairCostTerm
      change (if mask i then if hs' : s < P.lSig then _ else _ else _) -
          (shannonEntropy p0 + shannonEntropy q0) / 2 +
          (if mask i then if s < P.lSig then _ else _ else _) = _
      simp only [hm, ↓reduceIte, hns]
      rw [hHp, hHq, hdis_eq]
    constructor
    · intro hmax
      have hcond : IsProbDist p' ∧ IsProbDist q' ∧
          (∀ t : Fin P.T_tag, p' t ≤ 1 / 4) ∧ (∀ t : Fin P.T_tag, q' t ≤ 1 / 4) :=
        ⟨hp', hq', hmax.1, hmax.2⟩
      have hspec := Classical.choose_spec (low_corr_tag_coupling hcond.1 hcond.2.1 hcond.2.2.1
        hcond.2.2.2)
      have htag_eq : tagCouplingFn P.T_tag p' q' =
          Classical.choose (low_corr_tag_coupling hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2) := by
        unfold tagCouplingFn; simp [hcond]
      have hdis1 : (∑ xy : Fin P.T_tag × Fin P.T_tag,
          tagCouplingFn P.T_tag p' q' xy * (if xy.1 ≠ xy.2 then (1 : ℝ) else 0)) = 1 := by
        rw [htag_eq]
        have htot : (∑ xy : Fin P.T_tag × Fin P.T_tag,
            Classical.choose (low_corr_tag_coupling hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2) xy) =
            (∑ xy, Classical.choose (low_corr_tag_coupling hcond.1 hcond.2.1 hcond.2.2.1
              hcond.2.2.2) xy * (if xy.1 ≠ xy.2 then (1 : ℝ) else 0)) +
            ∑ xy, Classical.choose (low_corr_tag_coupling hcond.1 hcond.2.1 hcond.2.2.1
              hcond.2.2.2) xy * (if xy.1 = xy.2 then (1 : ℝ) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun xy _ => by by_cases h : xy.1 = xy.2 <;> simp [h])
        have hdiag0 : ∑ xy : Fin P.T_tag × Fin P.T_tag,
            Classical.choose (low_corr_tag_coupling hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2) xy *
              (if xy.1 = xy.2 then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero (fun xy _ => by
            by_cases h : xy.1 = xy.2
            · rw [h, hspec.2.2.2.1 xy.2, zero_mul]
            · simp [h])
        rw [hspec.1.2, hdiag0, add_zero] at htot
        exact htot.symm
      rw [hslack_eq, hdis1, mul_one]
      have hkl_p := permTest_kl_uniform_eq hT_pos hp'
      have hkl_q := permTest_kl_uniform_eq hT_pos hq'
      have hkl_q_nn : 0 ≤ klDiv q' (fun _ => 1 / (P.T_tag : ℝ)) :=
        klDiv_nonneg hq' ⟨fun _ => by positivity, by
          simp [div_self (Nat.cast_pos.mpr hT_pos).ne']⟩ (fun _ _ => by positivity)
      linarith
    · intro hnot
      have hcond : ¬ (IsProbDist p' ∧ IsProbDist q' ∧
          (∀ t : Fin P.T_tag, p' t ≤ 1 / 4) ∧ (∀ t : Fin P.T_tag, q' t ≤ 1 / 4)) := fun h =>
        hnot ⟨h.2.2.1, h.2.2.2⟩
      have htag_eq : tagCouplingFn P.T_tag p' q' = fun xy => p' xy.1 * q' xy.2 := by
        unfold tagCouplingFn; simp [hcond]
      have hdis_nn : 0 ≤ ∑ xy : Fin P.T_tag × Fin P.T_tag,
          tagCouplingFn P.T_tag p' q' xy * (if xy.1 ≠ xy.2 then (1 : ℝ) else 0) := by
        rw [htag_eq]
        exact Finset.sum_nonneg (fun xy _ =>
          mul_nonneg (mul_nonneg (hp'.1 _) (hq'.1 _)) (by split_ifs <;> norm_num))
      have hHp_le : shannonEntropy p' ≤ log2 (P.T_tag : ℝ) := by
        have h := @shannonEntropy_le_log2_card _ _ ⟨⟨0, hT_pos⟩⟩ _ hp'
        rw [Fintype.card_fin] at h; exact h
      have hHq_le : shannonEntropy q' ≤ log2 (P.T_tag : ℝ) := by
        have h := @shannonEntropy_le_log2_card _ _ ⟨⟨0, hT_pos⟩⟩ _ hq'
        rw [Fintype.card_fin] at h; exact h
      have hlogT_nn : 0 ≤ log2 (P.T_tag : ℝ) := by rw [hlogT]; positivity
      have hsmall : shannonEntropy p' + shannonEntropy q' ≤
          1 + (7 / 4 : ℝ) * log2 (P.T_tag : ℝ) := by
        have hsplit : (∃ t0, 1 / 4 < p' t0) ∨ (∃ t0, 1 / 4 < q' t0) := by
          by_contra hnone
          push Not at hnone
          exact hnot ⟨hnone.1, hnone.2⟩
        rcases hsplit with ⟨t0, ht0⟩ | ⟨t0, ht0⟩
        · have hs := @entropy_split_subset_le _ _ _ ⟨t0⟩ _ hp' {t0}
          simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, log2_one,
            mul_zero, add_zero, Fintype.card_fin] at hs
          have h1m : 1 - p' t0 ≤ 3 / 4 := by linarith
          have hm := mul_le_mul_of_nonneg_right h1m hlogT_nn
          linarith
        · have hs := @entropy_split_subset_le _ _ _ ⟨t0⟩ _ hq' {t0}
          simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, log2_one,
            mul_zero, add_zero, Fintype.card_fin] at hs
          have h1m : 1 - q' t0 ≤ 3 / 4 := by linarith
          have hm := mul_le_mul_of_nonneg_right h1m hlogT_nn
          linarith
      have hB_ge : (100 : ℝ) ≤ (P.B : ℝ) := by exact_mod_cast P.B_pos
      have hmul_nn : 0 ≤ (P.B : ℝ) * ∑ xy : Fin P.T_tag × Fin P.T_tag,
          tagCouplingFn P.T_tag p' q' xy * (if xy.1 ≠ xy.2 then (1 : ℝ) else 0) :=
        mul_nonneg (Nat.cast_nonneg _) hdis_nn
      rw [hslack_eq]
      linarith [hlogT]
  have hpass_fn : mask i = false →
      (∀ hs : s < P.lSig,
        ((P.kPow : ℝ) - shannonEntropy p0) / 2 ≤ permTestStepSlack P b mask k p0 q0 κ ∧
        0 ≤ (P.kPow : ℝ) - shannonEntropy p0) ∧
      (∀ hns : ¬ s < P.lSig,
        (log2 (P.T_tag : ℝ) - shannonEntropy p0) / 2 ≤ permTestStepSlack P b mask k p0 q0 κ ∧
        0 ≤ log2 (P.T_tag : ℝ) - shannonEntropy p0) := by
    intro hm
    constructor
    · intro hs
      let e := stepAlphaEquivSig P b hs
      have hcard : Fintype.card (stepAlpha P b k) = P.q := Fintype.card_congr e
      have hp_le := @shannonEntropy_le_log2_card _ _ ⟨e.symm ⟨0, hq_pos⟩⟩ _ hp0
      have hq_le := @shannonEntropy_le_log2_card _ _ ⟨e.symm ⟨0, hq_pos⟩⟩ _ hq0
      rw [hcard, hlogq] at hp_le hq_le
      have hslack : permTestStepSlack P b mask k p0 q0 κ =
          (P.kPow : ℝ) - (shannonEntropy p0 + shannonEntropy q0) / 2 := by
        unfold permTestStepSlack permTestTargetConst permTestPairCostTerm
        change (if mask i then _ else if s < P.lSig then _ else _) -
            (shannonEntropy p0 + shannonEntropy q0) / 2 +
            (if mask i then _ else 0) = _
        simp [hm, hs]
      rw [hslack]
      exact ⟨by linarith, by linarith⟩
    · intro hns
      let e := stepAlphaEquivTag P b hns
      have hcard : Fintype.card (stepAlpha P b k) = P.T_tag := Fintype.card_congr e
      have hp_le := @shannonEntropy_le_log2_card _ _ ⟨e.symm ⟨0, hT_pos⟩⟩ _ hp0
      have hq_le := @shannonEntropy_le_log2_card _ _ ⟨e.symm ⟨0, hT_pos⟩⟩ _ hq0
      rw [hcard] at hp_le hq_le
      have hslack : permTestStepSlack P b mask k p0 q0 κ =
          log2 (P.T_tag : ℝ) - (shannonEntropy p0 + shannonEntropy q0) / 2 := by
        unfold permTestStepSlack permTestTargetConst permTestPairCostTerm
        change (if mask i then _ else if s < P.lSig then _ else _) -
            (shannonEntropy p0 + shannonEntropy q0) / 2 +
            (if mask i then _ else 0) = _
        simp [hm, hns]
      rw [hslack]
      exact ⟨by linarith, by linarith⟩
  have hnn : 0 ≤ permTestStepSlack P b mask k p0 q0 κ := by
    by_cases hm : mask i = true
    · by_cases hs : s < P.lSig
      · let e := stepAlphaEquivSig P b hs
        let p' : Fin P.q → ℝ := fun x => p0 (e.symm x)
        let q' : Fin P.q → ℝ := fun x => q0 (e.symm x)
        have hp' : IsProbDist p' := ⟨fun _ => hp0.1 _,
          (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).trans hp0.2⟩
        by_cases hex : ∃ c : Fin P.q, 3 / 4 ≤ p' c ∧ 3 / 4 ≤ q' c
        · obtain ⟨c, hc⟩ := hex
          have h1 := (hs_active_fn hm hs).1 c hc
          have hkl := gibbsSigCenterProb_prop P ⟨s, hs⟩ c hp'
          have hkl_nn := klDiv_nonneg hp' hkl.1 (fun x _ => hkl.2.1 x)
          linarith
        · push Not at hex
          linarith [(hs_active_fn hm hs).2 hex]
      · let e := stepAlphaEquivTag P b hs
        let p' : Fin P.T_tag → ℝ := fun x => p0 (e.symm x)
        let q' : Fin P.T_tag → ℝ := fun x => q0 (e.symm x)
        have hp' : IsProbDist p' := ⟨fun _ => hp0.1 _,
          (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).trans hp0.2⟩
        by_cases hmax : (∀ t, p' t ≤ 1 / 4) ∧ (∀ t, q' t ≤ 1 / 4)
        · have h1 := (ht_active_fn hm hs).1 hmax
          have hkl_nn : 0 ≤ klDiv p' (fun _ => 1 / (P.T_tag : ℝ)) :=
            klDiv_nonneg hp' ⟨fun _ => by positivity, by
              simp [div_self (Nat.cast_pos.mpr hT_pos).ne']⟩ (fun _ _ => by positivity)
          linarith
        · linarith [(ht_active_fn hm hs).2 hmax]
    · have hm_f : mask i = false := Bool.eq_false_iff.mpr hm
      by_cases hs : s < P.lSig
      · have h1 := (hpass_fn hm_f).1 hs; linarith
      · have h1 := (hpass_fn hm_f).2 hs; linarith
  exact ⟨hnn, hs_active_fn, ht_active_fn, hpass_fn⟩

structure Eq62Witness (T : PermTest) (D r0 rt : ℚ) (b : ℕ+) (ι : Type*) [Fintype ι] where
  P : CompilerParams
  w : ι → ℝ
  hw : IsProbDist w
  px : ι → Word P.M0 b.1 → ℝ
  hpx : ∀ z, IsProbDist (px z)
  pRaw : ι → Word (Fin 4 → Fin P.q) b.1 → ℝ
  hpRaw : ∀ z, IsProbDist (pRaw z)
  pFib : ι → Word (Fin 4 → Fin P.q) b.1 →
    (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ
  hpFib : ∀ z R, IsProbDist (pFib z R)
  S_mask : ι → Word (Fin 4 → Fin P.q) b.1 → Fin b.1 → Bool
  gammaCorr : ι → ℝ
  hgammaCorr : ∀ z, 0 ≤ gammaCorr z
  gammaBuf : ι → ℝ
  hgammaBuf : ∀ z, 0 ≤ gammaBuf z
  thetaDiffExp : ι → Word (Fin 4 → Fin P.q) b.1 → ℝ
  hthetaDiffExp : ∀ z R, 0 ≤ thetaDiffExp z R
  thetaModeDist : ι → Word (Fin 4 → Fin P.q) b.1 → ℝ
  hthetaMode_le : ∀ z R, thetaModeDist z R ≤ 4 * thetaDiffExp z R
  s_tot : ℝ
  hs_nn : 0 ≤ s_tot
  h_main_eq62 :
    (∑ z : ι, w z * (gammaCorr z + gammaBuf z)) +
    (∑ z : ι, w z * ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy (pRaw z))) +
    (∑ z : ι, w z * ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw z R *
      (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
        (permTestStepSlack P b.1 (S_mask z R)) + thetaDiffExp z R)) ≤ s_tot
  h_rawDeficit_nn : ∀ z, 0 ≤ (b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy (pRaw z)
  h_stepSlack_nn : ∀ z R, 0 ≤ expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
    (stepAlphaInhab P b.1) (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
    (permTestStepSlack P b.1 (S_mask z R))
  h_px_decomp : ∀ z x, px z x = pRaw z (rawFiberEquiv P b.1 x).1 *
    pFib z (rawFiberEquiv P b.1 x).1 (rawFiberEquiv P b.1 x).2
  h_S_mask_def : ∀ z R i,
    (S_mask z R i = true → 1 / 2 ≤ ∑ y, pFib z R y *
      (if permTestTheta P _ = 1 then 1 else 0)) ∨ True

lemma permTest_eq_6_2 (T : PermTest) {D r0 rt : ℚ} (hD0 : 0 < D) (hD1 : D < 1)
    (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0)
    (b : ℕ+) {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : IsProbDist w)
    (μ : ι → Word (permTestToLossTable T D r0 rt).X b.1 → ℝ)
    (hμ : ∀ z, IsProbDist (μ z))
    (l : ι → Word (permTestToLossTable T D r0 rt).X b.1 → ℝ)
    (hl : ∀ z, IsUpperVector (permTestToLossTable T D r0 rt) b (l z))
    {D_lim K_bound : ℝ} (hK_pos : 0 < K_bound)
    (h_cost : ∑ z : ι, w z *
      ∑ u : Word (permTestToLossTable T D r0 rt).X b.1, μ z u * l z u ≤ (b.1 : ℝ) * D_lim)
    (h_rate : (b.1 : ℝ) * log2 ((permTestToLossTable T D r0 rt).X : ℝ) -
      ∑ z : ι, w z * shannonEntropy (μ z) ≤ log2 K_bound) :
    let P := compilerParamsOf T D r0 rt
    let s_tot : ℝ := log2 K_bound - (b.1 : ℝ) * (rt : ℝ) +
      (b.1 : ℝ) * (P.denom : ℝ) * (D_lim - (D : ℝ))
    let eMB := permTestMainEquivBuf P b.1
    let px : ι → Word P.M0 b.1 → ℝ := fun z => margLeft (fun xy => μ z (eMB.symm xy))
    let pbuf : ι → Word P.M0 b.1 → Fin b.1 → Fin P.N_buf → ℝ := fun z x i y =>
      ∑ v : Word P.N_buf b.1, if v i = y then condProb (fun xy => μ z (eMB.symm xy)) x v else 0
    let eRF := rawFiberEquiv P b.1
    let pRaw : ι → Word (Fin 4 → Fin P.q) b.1 → ℝ := fun z =>
      margLeft (fun Ry => px z (eRF.symm Ry))
    let pFib : ι → Word (Fin 4 → Fin P.q) b.1 →
        (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ := fun z R y =>
      if pRaw z R = 0 then (if y = stepAlphaInhab P b.1 then 1 else 0)
      else condProb (fun Ry => px z (eRF.symm Ry)) R y
    let S_mask : ι → Word (Fin 4 → Fin P.q) b.1 → Fin b.1 → Bool := fun z R i =>
      decide (1 / 2 ≤ ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
        pFib z R y * permTestTheta P (pbuf z (eRF.symm (R, y)) i))
    let gammaCorr : ι → ℝ := fun z =>
      ∑ x : Word P.M0 b.1, px z x *
        ((∑ i : Fin b.1, shannonEntropy (pbuf z x i)) -
          shannonEntropy (condProb (fun xy => μ z (eMB.symm xy)) x))
    let gammaBuf : ι → ℝ := fun z =>
      ∑ x : Word P.M0 b.1, px z x * ∑ i : Fin b.1, permTestJp P (pbuf z x i)
    (0 ≤ s_tot) ∧
    (∀ z, 0 ≤ gammaCorr z ∧ 0 ≤ gammaBuf z) ∧
    (∀ z, 0 ≤ (b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy (pRaw z)) ∧
    (∀ z R, 0 ≤ expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
      (permTestStepSlack P b.1 (S_mask z R))) ∧
    (∑ z : ι, w z * (gammaCorr z + gammaBuf z)) +
    (∑ z : ι, w z * ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy (pRaw z))) +
    (∑ z : ι, w z * ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw z R *
      (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
        (permTestStepSlack P b.1 (S_mask z R)) +
       (1 / 4 : ℝ) * ∑ i : Fin b.1, ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
         pFib z R y * |permTestTheta P (pbuf z (eRF.symm (R, y)) i) -
           (if S_mask z R i then (1 : ℝ) else 0)|)) ≤ s_tot := by
  intro P s_tot eMB px pbuf eRF pRaw pFib S_mask gammaCorr gammaBuf
  have hm : P.mWords = T.words.length := rfl
  have hn : P.nOps = totalOps T := rfl
  have hr : P.numRels = (opRelList T).length := rfl
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hjoint : ∀ z : ι, IsProbDist (fun xy : Word P.M0 b.1 × Word P.N_buf b.1 =>
      μ z (eMB.symm xy)) := fun z => ⟨fun _ => (hμ z).1 _,
    (Fintype.sum_equiv eMB.symm _ _ (fun _ => rfl)).trans (hμ z).2⟩
  have hpx_prob : ∀ z : ι, IsProbDist (px z) := fun z => margLeft_isProbDist (hjoint z)
  have hpx_rf : ∀ z : ι, IsProbDist (fun Ry : Word (Fin 4 → Fin P.q) b.1 ×
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) => px z (eRF.symm Ry)) := fun z =>
    ⟨fun _ => (hpx_prob z).1 _,
      (Fintype.sum_equiv eRF.symm _ _ (fun _ => rfl)).trans (hpx_prob z).2⟩
  have hpRaw_prob : ∀ z : ι, IsProbDist (pRaw z) := fun z => margLeft_isProbDist (hpx_rf z)
  have hpFib_prob : ∀ z R, IsProbDist (pFib z R) := fun z R => by
    by_cases hR : pRaw z R = 0
    · simp only [pFib, hR, ↓reduceIte]; exact isProbDist_dirac_step _
    · simp only [pFib, hR, ↓reduceIte]; exact condProb_isProbDist (hpx_rf z) hR
  -- Define two-copy coupling `γ z R`
  let γ : ι → Word (Fin 4 → Fin P.q) b.1 →
      ((∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
       (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ) := fun z R =>
    buildStepCoupling (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
  have hγ_prop : ∀ z R, IsProbDist (γ z R) ∧ margLeft (γ z R) = pFib z R ∧
      margRight (γ z R) = pFib z R ∧
      IsStepBoundedCorrCoupling (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (3 / 4 : ℝ) (γ z R) :=
    fun z R => buildStepCoupling_prop (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib z R) (pFib z R) (hpFib_prob z R) (hpFib_prob z R)
      (by norm_num) (permTestStepOp P b.1 (S_mask z R))
      (fun k p0 q0 => permTestStepOp_prop P b.1 (S_mask z R) k p0 q0)
  let κ_type : ι → Type := fun _ =>
    Word (Fin 4 → Fin P.q) b.1 ×
      ((∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
       (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k))
  have hκ_ne : ∀ z, Nonempty (κ_type z) := fun _ =>
    ⟨(fun _ _ => ⟨0, hq_pos⟩, stepAlphaInhab P b.1, stepAlphaInhab P b.1)⟩
  let lam : ∀ z, κ_type z → ℝ := fun z α => pRaw z α.1 * γ z α.1 α.2
  have hlam : ∀ z, IsProbDist (lam z) := fun z => ⟨fun α => mul_nonneg ((hpRaw_prob z).1 _)
    ((hγ_prop z α.1).1.1 _), by
    dsimp [lam]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (hγ_prop z _).1.2, mul_one]
    exact (hpRaw_prob z).2⟩
  let nu : ∀ z, κ_type z → Word P.M0 b.1 → ℝ := fun _ α x =>
    (1 / 2 : ℝ) * (if x = eRF.symm (α.1, α.2.1) then 1 else 0) +
    (1 / 2 : ℝ) * (if x = eRF.symm (α.1, α.2.2) then 1 else 0)
  have hnu : ∀ z α, IsProbDist (nu z α) := fun z α => ⟨fun x => by
    dsimp [nu]; split_ifs <;> norm_num, by
    dsimp [nu]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; norm_num⟩
  have hmean : ∀ z x, ∑ α : κ_type z, lam z α * nu z α x = px z x := by
    intro z x
    let R0 := (eRF x).1
    let y0 := (eRF x).2
    have hpt : ∀ α : κ_type z, lam z α * nu z α x =
        (1 / 2 : ℝ) * (if α.1 = R0 ∧ α.2.1 = y0 then pRaw z R0 * γ z R0 (y0, α.2.2) else 0) +
        (1 / 2 : ℝ) * (if α.1 = R0 ∧ α.2.2 = y0 then pRaw z R0 * γ z R0 (α.2.1, y0) else 0) := by
      intro α
      have h1 : (x = eRF.symm (α.1, α.2.1)) ↔ (α.1 = R0 ∧ α.2.1 = y0) := by
        rw [← eRF.apply_eq_iff_eq_symm_apply]
        exact ⟨fun h => ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩,
          fun h => Prod.ext h.1.symm h.2.symm⟩
      have h2 : (x = eRF.symm (α.1, α.2.2)) ↔ (α.1 = R0 ∧ α.2.2 = y0) := by
        rw [← eRF.apply_eq_iff_eq_symm_apply]
        exact ⟨fun h => ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩,
          fun h => Prod.ext h.1.symm h.2.symm⟩
      dsimp [lam, nu]
      by_cases ha1 : α.1 = R0 ∧ α.2.1 = y0 <;> by_cases ha2 : α.1 = R0 ∧ α.2.2 = y0
      · have h1' : x = eRF.symm (α.1, α.2.1) := h1.mpr ha1
        have h2' : x = eRF.symm (α.1, α.2.2) := h2.mpr ha2
        simp only [h1', h2', ↓reduceIte, ha1, ha2, and_self, ha1.1, ha1.2, ha2.2]; ring
      · have h1' : x = eRF.symm (α.1, α.2.1) := h1.mpr ha1
        have h2' : x ≠ eRF.symm (α.1, α.2.2) := fun hh => ha2 (h2.mp hh)
        simp only [h1', h2', ↓reduceIte, ha1, ha2, and_self, ha1.1, ha1.2]; ring
      · have h1' : x ≠ eRF.symm (α.1, α.2.1) := fun hh => ha1 (h1.mp hh)
        have h2' : x = eRF.symm (α.1, α.2.2) := h2.mpr ha2
        simp only [h1', h2', ↓reduceIte, ha1, ha2, and_self, ha2.1, ha2.2]; ring
      · have h1' : x ≠ eRF.symm (α.1, α.2.1) := fun hh => ha1 (h1.mp hh)
        have h2' : x ≠ eRF.symm (α.1, α.2.2) := fun hh => ha2 (h2.mp hh)
        simp [h1', h2', ha1, ha2]
    rw [Finset.sum_congr rfl (fun α _ => hpt α), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have hs1 : ∑ α : κ_type z,
        (if α.1 = R0 ∧ α.2.1 = y0 then pRaw z R0 * γ z R0 (y0, α.2.2) else 0) =
        pRaw z R0 * pFib z R0 y0 := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single R0]
      · simp only [true_and, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single y0]
        · simp only [↓reduceIte, ← Finset.mul_sum]
          congr 1
          have := congrFun (hγ_prop z R0).2.1 y0
          exact this
        · intro y _ hy; simp [hy]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      · intro R _ hR; simp [hR]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    have hs2 : ∑ α : κ_type z,
        (if α.1 = R0 ∧ α.2.2 = y0 then pRaw z R0 * γ z R0 (α.2.1, y0) else 0) =
        pRaw z R0 * pFib z R0 y0 := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single R0]
      · simp only [true_and, Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single y0]
        · simp only [↓reduceIte, ← Finset.mul_sum]
          congr 1
          have := congrFun (hγ_prop z R0).2.2.1 y0
          exact this
        · intro y _ hy; simp [hy]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      · intro R _ hR; simp [hR]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    have hpx_val : pRaw z R0 * pFib z R0 y0 = px z x := by
      by_cases hR0 : pRaw z R0 = 0
      · have h0 : px z x = 0 := by
          have hmem := Finset.single_le_sum (fun y _ => (hpx_prob z).1 (eRF.symm (R0, y)))
            (Finset.mem_univ y0)
          have hsymm : eRF.symm (R0, y0) = x := eRF.symm_apply_apply x
          rw [hsymm] at hmem
          change px z x ≤ pRaw z R0 at hmem
          linarith [(hpx_prob z).1 x]
        rw [hR0, zero_mul, h0]
      · dsimp [pFib, condProb]
        simp only [hR0, ↓reduceIte]
        have heq : (eRF.symm (R0, y0)) = x := eRF.symm_apply_apply x
        change pRaw z R0 * ((if pRaw z R0 = 0 then 0 else px z (eRF.symm (R0, y0)) / pRaw z R0)) =
          px z x
        simp only [hR0, ↓reduceIte, heq]
        field_simp [hR0]
    rw [hs1, hs2, hpx_val]; ring
  have h61 := @permTest_eq_6_1_ensemble T D r0 rt hD0 hD1 hr0 hrt1 hrt2 b ι _ ‹Nonempty ι› w hw μ hμ
    l hl κ_type _ hκ_ne lam hlam nu hnu hmean D_lim K_bound hK_pos h_cost h_rate
  dsimp only at h61
  -- Analyze each `z` inner term
  have hraw_nn : ∀ z, 0 ≤ (b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy (pRaw z) := by
    intro z
    have hcard : Fintype.card (Word (Fin 4 → Fin P.q) b.1) = P.q ^ (4 * b.1) := by
      simp only [Fintype.card_fun, Fintype.card_fin]
      rw [← pow_mul, mul_comm 4 b.1]
    have hle := @shannonEntropy_le_log2_card _ _ ⟨fun _ _ => ⟨0, hq_pos⟩⟩ _ (hpRaw_prob z)
    rw [hcard] at hle
    have hpow : log2 ((P.q ^ (4 * b.1) : ℕ) : ℝ) = (b.1 : ℝ) * 4 * (P.kPow : ℝ) := by
      have : (P.q ^ (4 * b.1) : ℕ) = 2 ^ (4 * b.1 * P.kPow) := by
        unfold CompilerParams.q; rw [← pow_mul]; ring
      rw [this, log2_two_pow]
      push_cast; ring
    linarith
  have hslack_nn : ∀ z R, 0 ≤ expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
      (permTestStepSlack P b.1 (S_mask z R)) := by
    intro z R
    have h0 : (0 : ℝ) = expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
        (fun _ _ _ _ => (0 : ℝ)) := by
      rw [expectedStepSum_const _ _ _ _ _ (hpFib_prob z R) (hpFib_prob z R) (by norm_num)
        _ (fun k p0 q0 => permTestStepOp_prop P b.1 (S_mask z R) k p0 q0)]
      simp
    rw [h0]
    exact expectedStepSum_mono _ _ _ _ _ (hpFib_prob z R) (hpFib_prob z R) (by norm_num)
      _ (fun k p0 q0 => permTestStepOp_prop P b.1 (S_mask z R) k p0 q0) _ _
      (fun k p0 q0 hp0 hq0 => (permTestStepSlack_lower_props P b.1 (S_mask z R) k p0 q0 hp0 hq0).1)
  have hsingle_z : ∀ z : ι,
      (b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy (pRaw z) +
      ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw z R *
        (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
          (permTestStepSlack P b.1 (S_mask z R)) +
         (1 / 4 : ℝ) * ∑ i : Fin b.1, ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
           pFib z R y * |permTestTheta P (pbuf z (eRF.symm (R, y)) i) -
             (if S_mask z R i then (1 : ℝ) else 0)|) ≤
      (∑ α : κ_type z, lam z α * ∑ i : Fin b.1,
        ((∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)) *
          (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
            permTestCmain P) +
         permTestH0 P * min (∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i))
           (1 - ∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)))) -
      shannonEntropy (px z) + (b.1 : ℝ) * log2 (P.M0 : ℝ) := by
    intro z
    have hH_px : shannonEntropy (px z) = shannonEntropy (pRaw z) +
        ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw z R * shannonEntropy (pFib z R) := by
      have hinv := shannonEntropy_equiv_invariant eRF.symm (px z)
      have hch := entropy_chain_rule (hpx_rf z)
      change shannonEntropy (fun Ry => px z (eRF.symm Ry)) = shannonEntropy (px z) at hinv
      rw [hinv] at hch
      have hml_eq : margLeft (fun Ry => px z (eRF.symm Ry)) = pRaw z := rfl
      rw [hml_eq] at hch
      rw [hch]
      congr 1
      refine Finset.sum_congr rfl (fun R _ => ?_)
      by_cases hR : pRaw z R = 0
      · simp [hR]
      · congr 1
        dsimp [pFib]
        simp [hR]
    have hR_bound : ∀ R : Word (Fin 4 → Fin P.q) b.1,
        expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
          (permTestStepSlack P b.1 (S_mask z R)) +
        (1 / 4 : ℝ) * ∑ i : Fin b.1, ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
          pFib z R y * |permTestTheta P (pbuf z (eRF.symm (R, y)) i) -
            (if S_mask z R i then (1 : ℝ) else 0)| ≤
        (∑ yy : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
            (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k),
          γ z R yy * ∑ i : Fin b.1,
            ((∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i)) *
              (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z ⟨R, yy⟩ x else 0) -
                permTestCmain P) +
             permTestH0 P * min
               (∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i))
               (1 - ∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i)))) -
        shannonEntropy (pFib z R) + (b.1 : ℝ) * (log2 (P.M0 : ℝ) - 4 * (P.kPow : ℝ)) := by
      intro R
      -- Step 1: Decompose `expectedStepSum permTestStepSlack`
      have hslack_split : expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
          (stepAlphaInhab P b.1) (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
          (permTestStepSlack P b.1 (S_mask z R)) =
          ((b.1 : ℝ) * (log2 (P.M0 : ℝ) - 4 * (P.kPow : ℝ)) -
            ∑ i : Fin b.1, if S_mask z R i then permTestCmain P else 0) -
          shannonEntropy (pFib z R) +
          expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
            (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
            (permTestPairCostTerm P b.1 (S_mask z R)) := by
        have heq_f : permTestStepSlack P b.1 (S_mask z R) =
            fun k p0 q0 κ => (permTestTargetConst P b.1 (S_mask z R) k -
              (shannonEntropy p0 + shannonEntropy q0) / 2) +
              permTestPairCostTerm P b.1 (S_mask z R) k p0 q0 κ := rfl
        rw [heq_f, expectedStepSum_add, expectedStepSum_sub,
          expectedStepSum_const _ _ _ _ _ (hpFib_prob z R) (hpFib_prob z R) (by norm_num)
            _ (fun k p0 q0 => permTestStepOp_prop P b.1 (S_mask z R) k p0 q0),
          permTestTargetConst_sum]
        have hH_avg : expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
            (stepAlphaInhab P b.1) (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
            (fun _ p0 q0 _ => (shannonEntropy p0 + shannonEntropy q0) / 2) =
            shannonEntropy (pFib z R) := by
          have h1 : (fun (k : Fin (b.1 * (P.lSig + 1))) (p0 q0 : stepAlpha P b.1 k → ℝ)
              (_κ : stepAlpha P b.1 k × stepAlpha P b.1 k → ℝ) =>
              (shannonEntropy p0 + shannonEntropy q0) / 2) = fun k p0 q0 _ =>
              (1 / 2 : ℝ) * shannonEntropy p0 + (1 / 2 : ℝ) * shannonEntropy q0 := by
            ext k p0 q0 κ; ring
          have hl_e := expectedStepSum_entropy_left (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
            (stepAlphaInhab P b.1) (pFib z R) (pFib z R) (hpFib_prob z R) (hpFib_prob z R)
            (by norm_num) (permTestStepOp P b.1 (S_mask z R))
            (fun k p0 q0 => permTestStepOp_prop P b.1 (S_mask z R) k p0 q0)
          have hr_e := expectedStepSum_entropy_right (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
            (stepAlphaInhab P b.1) (pFib z R) (pFib z R) (hpFib_prob z R) (hpFib_prob z R)
            (by norm_num) (permTestStepOp P b.1 (S_mask z R))
            (fun k p0 q0 => permTestStepOp_prop P b.1 (S_mask z R) k p0 q0)
          have hhalf : ∀ c1 c2 : ∀ (k : Fin (b.1 * (P.lSig + 1)))
              (p0 q0 : stepAlpha P b.1 k → ℝ) (κ : stepAlpha P b.1 k × stepAlpha P b.1 k → ℝ), ℝ,
              expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
                (fun k p0 q0 κ => (c1 k p0 q0 κ + c2 k p0 q0 κ) / 2) =
              (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R)) c1 +
              expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R)) c2) / 2 := by
            intro c1 c2
            have heq2 : (fun k p0 q0 κ => (c1 k p0 q0 κ + c2 k p0 q0 κ) / 2) =
                (fun k p0 q0 κ => c1 k p0 q0 κ + c2 k p0 q0 κ -
                  (c1 k p0 q0 κ + c2 k p0 q0 κ) / 2) := by
              ext k p0 q0 κ; ring
            have hadd := expectedStepSum_add (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
              (stepAlphaInhab P b.1) (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
              (fun k p0 q0 κ => (c1 k p0 q0 κ + c2 k p0 q0 κ) / 2)
              (fun k p0 q0 κ => (c1 k p0 q0 κ + c2 k p0 q0 κ) / 2)
            have heq3 : (fun k p0 q0 κ => (c1 k p0 q0 κ + c2 k p0 q0 κ) / 2 +
                (c1 k p0 q0 κ + c2 k p0 q0 κ) / 2) =
                fun k p0 q0 κ => c1 k p0 q0 κ + c2 k p0 q0 κ := by
              ext k p0 q0 κ; ring
            rw [heq3, expectedStepSum_add] at hadd
            linarith
          rw [hhalf (fun _ p0 _ _ => shannonEntropy p0) (fun _ _ q0 _ => shannonEntropy q0),
            hl_e, hr_e]
          ring
        rw [hH_avg]
      -- Step 2: Pair cost term ≤ `∑ yy, γ z R yy * ∑ i, if S_mask z R i then mainG ... else 0`
      let stepPairFn : ∀ k : Fin (b.1 * (P.lSig + 1)),
          stepAlpha P b.1 k × stepAlpha P b.1 k → ℝ := fun k ab =>
        let i : Fin b.1 := ⟨k.1 / (P.lSig + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
        let s := k.1 % (P.lSig + 1)
        if S_mask z R i then
          if s < P.lSig then ((P.aSig s : ℝ) / 2) * (if ab.1 ≠ ab.2 then (1 : ℝ) else 0)
          else (P.B : ℝ) * (if ab.1 ≠ ab.2 then (1 : ℝ) else 0)
        else 0
      have hpair_eval : expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
          (stepAlphaInhab P b.1) (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
          (permTestPairCostTerm P b.1 (S_mask z R)) =
          ∑ yy : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
              (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k),
            γ z R yy * ∑ k : Fin (b.1 * (P.lSig + 1)), stepPairFn k (yy.1 k, yy.2 k) := by
        have hpe := expectedStepSum_pair_eval (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
          (stepAlphaInhab P b.1) (pFib z R) (pFib z R) (hpFib_prob z R) (hpFib_prob z R)
          (by norm_num) (permTestStepOp P b.1 (S_mask z R))
          (fun k p0 q0 => permTestStepOp_prop P b.1 (S_mask z R) k p0 q0) stepPairFn
        rw [← hpe]
        congr 1
        ext k p0 q0 κ
        dsimp [permTestPairCostTerm, stepPairFn]
        split_ifs
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun ab _ => by ring)
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun ab _ => by ring)
        · simp
      have hpair_pt : ∀ yy : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
          (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k),
          ∑ k : Fin (b.1 * (P.lSig + 1)), stepPairFn k (yy.1 k, yy.2 k) ≤
          ∑ i : Fin b.1, if S_mask z R i then
            mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z ⟨R, yy⟩ x else 0)
            else 0 := by
        intro yy
        rw [← Equiv.sum_comp (prodStepEquiv P b.1), Fintype.sum_prod_type]
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hk_div : ∀ s : Fin (P.lSig + 1),
            (prodStepEquiv P b.1 (i, s)).1 / (P.lSig + 1) = i.1 := fun s => by
          dsimp [prodStepEquiv]
          rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < P.lSig + 1),
            Nat.div_eq_of_lt s.2, zero_add]
        have hk_mod : ∀ s : Fin (P.lSig + 1),
            (prodStepEquiv P b.1 (i, s)).1 % (P.lSig + 1) = s.1 := fun s => by
          dsimp [prodStepEquiv]
          rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
        have hi_eq : ∀ s : Fin (P.lSig + 1), (⟨(prodStepEquiv P b.1 (i, s)).1 / (P.lSig + 1),
            Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact (prodStepEquiv P b.1 (i, s)).2)⟩ :
              Fin b.1) = i := fun s => by ext; exact hk_div s
        by_cases hm_i : S_mask z R i = true
        · simp only [hm_i, ↓reduceIte]
          let m1 : Fin P.M0 := (eRF.symm (R, yy.1)) i
          let m2 : Fin P.M0 := (eRF.symm (R, yy.2)) i
          have hraw : ∀ r : Fin 4, mainRaw P m1.1 r = mainRaw P m2.1 r := fun r => by
            rw [rawFiberEquiv_symm_mainRaw P b.1 R yy.1 i,
              rawFiberEquiv_symm_mainRaw P b.1 R yy.2 i]
          have hmarg : (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z ⟨R, yy⟩ x else 0) =
              fun m => (1 / 2 : ℝ) * (if m = m1 then 1 else 0) +
                (1 / 2 : ℝ) * (if m = m2 then 1 else 0) := by
            ext m
            dsimp [nu]
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            have h1 : ∑ x : Word P.M0 b.1, (if x i = m then
                if x = eRF.symm (R, yy.1) then (1 : ℝ) else 0 else 0) =
                if m = m1 then 1 else 0 := by
              rw [Finset.sum_eq_single (eRF.symm (R, yy.1))]
              · by_cases h : m1 = m <;> simp [m1, h, eq_comm]
              · intro x _ hx; simp [hx]
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            have h2 : ∑ x : Word P.M0 b.1, (if x i = m then
                if x = eRF.symm (R, yy.2) then (1 : ℝ) else 0 else 0) =
                if m = m2 then 1 else 0 := by
              rw [Finset.sum_eq_single (eRF.symm (R, yy.2))]
              · by_cases h : m2 = m <;> simp [m2, h, eq_comm]
              · intro x _ hx; simp [hx]
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            rw [h1, h2]
          rw [hmarg]
          have hpair_lo := pair_contact_two_point_lower T P hm hn hr m1 m2 hraw
          -- Match each coordinate `s : Fin (P.lSig + 1)` with `mainSig` and `mainTag`
          rw [Fin.sum_univ_castSucc]
          have hsig_eq : (∑ s : Fin P.lSig, stepPairFn (prodStepEquiv P b.1 (i, s.castSucc))
              (yy.1 (prodStepEquiv P b.1 (i, s.castSucc)),
               yy.2 (prodStepEquiv P b.1 (i, s.castSucc)))) =
              (1 / 2 : ℝ) * ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
                (if mainSig P m1.1 ℓ ≠ mainSig P m2.1 ℓ then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun ℓ _ => ?_)
            have hs_lt : (prodStepEquiv P b.1 (i, ℓ.castSucc)).1 % (P.lSig + 1) < P.lSig := by
              rw [hk_mod]; exact ℓ.2
            dsimp [stepPairFn]
            rw [hi_eq ℓ.castSucc]
            simp only [hm_i, ↓reduceIte, hs_lt, hk_mod]
            have hne_eq : (yy.1 (prodStepEquiv P b.1 (i, ℓ.castSucc)) ≠
                yy.2 (prodStepEquiv P b.1 (i, ℓ.castSucc))) ↔
                (mainSig P m1.1 ℓ ≠ mainSig P m2.1 ℓ) := by
              rw [rawFiberEquiv_symm_mainSig P b.1 R yy.1 i ℓ hs_lt,
                rawFiberEquiv_symm_mainSig P b.1 R yy.2 i ℓ hs_lt]
              exact ((stepAlphaEquivSig P b.1 hs_lt).injective.ne_iff).symm
            rw [hne_eq]; ring
          have htag_eq : stepPairFn (prodStepEquiv P b.1 (i, Fin.last P.lSig))
              (yy.1 (prodStepEquiv P b.1 (i, Fin.last P.lSig)),
               yy.2 (prodStepEquiv P b.1 (i, Fin.last P.lSig))) =
              (P.B : ℝ) * (if mainTag P m1.1 ≠ mainTag P m2.1 then (1 : ℝ) else 0) := by
            have hns : ¬ (prodStepEquiv P b.1 (i, Fin.last P.lSig)).1 % (P.lSig + 1) < P.lSig := by
              rw [hk_mod]; simp
            dsimp [stepPairFn]
            rw [hi_eq (Fin.last P.lSig)]
            simp only [hm_i, ↓reduceIte, hns]
            have hne_eq : (yy.1 (prodStepEquiv P b.1 (i, Fin.last P.lSig)) ≠
                yy.2 (prodStepEquiv P b.1 (i, Fin.last P.lSig))) ↔
                (mainTag P m1.1 ≠ mainTag P m2.1) := by
              rw [rawFiberEquiv_symm_mainTag P b.1 R yy.1 i hns,
                rawFiberEquiv_symm_mainTag P b.1 R yy.2 i hns]
              exact ((stepAlphaEquivTag P b.1 hns).injective.ne_iff).symm
            rw [hne_eq]
          rw [hsig_eq, htag_eq]
          linarith
        · have hm_f : S_mask z R i = false := Bool.eq_false_iff.mpr hm_i
          simp only [hm_f, Bool.false_eq_true, ↓reduceIte]
          have hzero : ∀ s : Fin (P.lSig + 1), stepPairFn (prodStepEquiv P b.1 (i, s))
              (yy.1 (prodStepEquiv P b.1 (i, s)), yy.2 (prodStepEquiv P b.1 (i, s))) = 0 :=
            fun s => by dsimp [stepPairFn]; rw [hi_eq s]; simp [hm_f]
          rw [Finset.sum_eq_zero (fun s _ => hzero s)]
      have hpair_avg : expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
          (stepAlphaInhab P b.1) (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
          (permTestPairCostTerm P b.1 (S_mask z R)) ≤
          ∑ yy : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
              (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k),
            γ z R yy * ∑ i : Fin b.1, if S_mask z R i then
              mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z ⟨R, yy⟩ x else 0)
              else 0 := by
        rw [hpair_eval]
        exact Finset.sum_le_sum (fun yy _ =>
          mul_le_mul_of_nonneg_left (hpair_pt yy) ((hγ_prop z R).1.1 yy))
      -- Step 3: Compare `θ_bar` vs `S_mask z R i` using `low_corr_history_mode_bound`
      have hmode_bound : ∀ i : Fin b.1,
          let θ : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ :=
            fun y => permTestTheta P (pbuf z (eRF.symm (R, y)) i)
          let S_bit : ℝ := if S_mask z R i then 1 else 0
          (1 / 4 : ℝ) * ∑ y, pFib z R y * |θ y - S_bit| ≤
            ∑ yy, γ z R yy *
              (((θ yy.1 + θ yy.2) / 2 - S_bit) *
                (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z ⟨R, yy⟩ x else 0) -
                  permTestCmain P) +
               permTestH0 P * min ((θ yy.1 + θ yy.2) / 2) (1 - (θ yy.1 + θ yy.2) / 2)) := by
        intro i θ S_bit
        have hθ01 : ∀ y, θ y = 0 ∨ θ y = 1 := fun y => by
          unfold permTestTheta; split_ifs <;> simp [θ]
        have hcorr_i := history_coupling_corr_bound (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
          (by norm_num) (γ z R) (hγ_prop z R).2.2.2 θ θ
        rw [(hγ_prop z R).2.1, (hγ_prop z R).2.2.1] at hcorr_i
        have hmb := low_corr_history_mode_bound (hγ_prop z R).1 (hγ_prop z R).2.1
          (hγ_prop z R).2.2.1 θ hθ01 hcorr_i
        have hS_eq : (if (1 / 2 : ℝ) ≤ probExp (pFib z R) θ then (1 : ℝ) else 0) = S_bit := by
          dsimp [S_bit, S_mask, probExp]; by_cases h : 1 / 2 ≤ ∑ y, pFib z R y * θ y <;> simp [h]
        rw [hS_eq] at hmb
        have hCm := permTestCmain_bounds P
        have hpt : ∀ yy : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
            (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k),
            ((θ yy.1 + θ yy.2) / 2 - S_bit) *
              (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z ⟨R, yy⟩ x else 0) -
                permTestCmain P) +
            permTestH0 P * min ((θ yy.1 + θ yy.2) / 2) (1 - (θ yy.1 + θ yy.2) / 2) ≥
            - (P.B : ℝ) * (|θ yy.1 - S_bit| + |θ yy.2 - S_bit|) +
              (permTestH0 P / 2) * |θ yy.1 - θ yy.2| := by
          intro yy
          have hg_bnd := mainG_bounds T P hm hn hr (marginal_isProbDist (hnu z ⟨R, yy⟩) i)
          have hgm : |mainG T P (fun m => ∑ x : Word P.M0 b.1,
              if x i = m then nu z ⟨R, yy⟩ x else 0) - permTestCmain P| ≤ 2 * (P.B : ℝ) := by
            rw [abs_le]; constructor <;> linarith [hg_bnd.1, hg_bnd.2, hCm.1, hCm.2.1]
          have hdiff_le : |(θ yy.1 + θ yy.2) / 2 - S_bit| ≤
              (|θ yy.1 - S_bit| + |θ yy.2 - S_bit|) / 2 := by
            have heq : (θ yy.1 + θ yy.2) / 2 - S_bit =
                ((θ yy.1 - S_bit) + (θ yy.2 - S_bit)) / 2 := by ring
            rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
          have hterm1 : -((P.B : ℝ) * (|θ yy.1 - S_bit| + |θ yy.2 - S_bit|)) ≤
              ((θ yy.1 + θ yy.2) / 2 - S_bit) * (mainG T P (fun m => ∑ x : Word P.M0 b.1,
                if x i = m then nu z ⟨R, yy⟩ x else 0) - permTestCmain P) := by
            have habs : |((θ yy.1 + θ yy.2) / 2 - S_bit) *
                (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z ⟨R, yy⟩ x else 0) -
                  permTestCmain P)| ≤ (P.B : ℝ) * (|θ yy.1 - S_bit| + |θ yy.2 - S_bit|) := by
              rw [abs_mul]
              have hm1 := mul_le_mul hdiff_le hgm (abs_nonneg _)
                (div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num))
              linarith
            linarith [(abs_le.mp habs).1]
          have hmin_eq : min ((θ yy.1 + θ yy.2) / 2) (1 - (θ yy.1 + θ yy.2) / 2) =
              (1 / 2 : ℝ) * (1 - |θ yy.1 - θ yy.2|) * 0 + (1 / 2 : ℝ) * |θ yy.1 - θ yy.2| := by
            rcases hθ01 yy.1 with h1 | h1 <;> rcases hθ01 yy.2 with h2 | h2
            · rw [h1, h2]; norm_num [min_def]
            · rw [h1, h2]; norm_num [min_def]
            · rw [h1, h2]; norm_num [min_def]
            · rw [h1, h2]; norm_num [min_def]
          have hmin_eq' : min ((θ yy.1 + θ yy.2) / 2) (1 - (θ yy.1 + θ yy.2) / 2) =
              (1 / 2 : ℝ) * |θ yy.1 - θ yy.2| := by linarith
          rw [hmin_eq']
          linarith
        have havg_i := Finset.sum_le_sum (fun yy _ =>
          mul_le_mul_of_nonneg_left (hpt yy) ((hγ_prop z R).1.1 yy))
        have hS_l : (∑ yy, γ z R yy * (-(P.B : ℝ) * (|θ yy.1 - S_bit| + |θ yy.2 - S_bit|) +
            (permTestH0 P / 2) * |θ yy.1 - θ yy.2|)) =
            -(2 * (P.B : ℝ)) * probExp (pFib z R) (fun y => |θ y - S_bit|) +
            (permTestH0 P / 2) * ∑ yy, γ z R yy * |θ yy.1 - θ yy.2| := by
          have hl_sum : ∑ yy, γ z R yy * |θ yy.1 - S_bit| =
              probExp (pFib z R) (fun y => |θ y - S_bit|) := by
            rw [Fintype.sum_prod_type]
            unfold probExp
            refine Finset.sum_congr rfl (fun y1 _ => by
              have hml : ∑ y2, γ z R (y1, y2) = pFib z R y1 := by
                rw [← (hγ_prop z R).2.1]; rfl
              rw [← Finset.sum_mul, hml])
          have hr_sum : ∑ yy, γ z R yy * |θ yy.2 - S_bit| =
              probExp (pFib z R) (fun y => |θ y - S_bit|) := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            unfold probExp
            refine Finset.sum_congr rfl (fun y2 _ => by
              have hmr : ∑ y1, γ z R (y1, y2) = pFib z R y2 := by
                rw [← (hγ_prop z R).2.2.1]; rfl
              rw [← Finset.sum_mul, hmr])
          have hpt2 : ∀ yy, γ z R yy * (-(P.B : ℝ) * (|θ yy.1 - S_bit| + |θ yy.2 - S_bit|) +
              (permTestH0 P / 2) * |θ yy.1 - θ yy.2|) =
              -(P.B : ℝ) * (γ z R yy * |θ yy.1 - S_bit|) -
                (P.B : ℝ) * (γ z R yy * |θ yy.2 - S_bit|) +
                (permTestH0 P / 2) * (γ z R yy * |θ yy.1 - θ yy.2|) := fun yy => by ring
          rw [Finset.sum_congr rfl (fun yy _ => hpt2 yy), Finset.sum_add_distrib,
            Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
            hl_sum, hr_sum]
          ring
        have hH0_slack : (1 : ℝ) ≤ permTestH0 P / 2 - 8 * (P.B : ℝ) := by
          have hs0_big : 2 ^ 14 * 32 * P.B ≤ P.s0 := by
            have h1 : 2 ^ 14 * 32 * P.B ≤ 2 ^ 14 * P.q * P.B := by nlinarith [P.q_ge_32]
            have h2 : 2 ^ 14 * P.q * P.B ≤ P.s0 := by unfold CompilerParams.s0; omega
            exact le_trans h1 h2
          have hs0R : (2 ^ 19 : ℝ) * (P.B : ℝ) ≤ (P.s0 : ℝ) := by exact_mod_cast hs0_big
          have hBR : (100 : ℝ) ≤ (P.B : ℝ) := by exact_mod_cast P.B_pos
          unfold permTestH0
          linarith
        have h1_mul : (∑ yy, γ z R yy * |θ yy.1 - θ yy.2|) ≤
            (permTestH0 P / 2 - 8 * (P.B : ℝ)) * ∑ yy, γ z R yy * |θ yy.1 - θ yy.2| := by
          have hnn : 0 ≤ ∑ yy, γ z R yy * |θ yy.1 - θ yy.2| :=
            Finset.sum_nonneg (fun yy _ => mul_nonneg ((hγ_prop z R).1.1 yy) (abs_nonneg _))
          linarith [mul_le_mul_of_nonneg_right hH0_slack hnn]
        have hm_eq := hmb.1
        have hdiff_ge := hmb.2
        linarith
      -- Combine Steps 1, 2, 3 for fixed `R`
      have htheta_eq : ∀ yy : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
          (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k), ∀ i : Fin b.1,
          (∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i)) =
          (permTestTheta P (pbuf z (eRF.symm (R, yy.1)) i) +
            permTestTheta P (pbuf z (eRF.symm (R, yy.2)) i)) / 2 := by
        intro yy i
        dsimp [nu]
        simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hs1 : ∑ x : Word P.M0 b.1,
            (if x = eRF.symm (R, yy.1) then (1 : ℝ) else 0) * permTestTheta P (pbuf z x i) =
            permTestTheta P (pbuf z (eRF.symm (R, yy.1)) i) := by
          rw [Finset.sum_eq_single (eRF.symm (R, yy.1))]
          · simp
          · intro x _ hx; simp [hx]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        have hs2 : ∑ x : Word P.M0 b.1,
            (if x = eRF.symm (R, yy.2) then (1 : ℝ) else 0) * permTestTheta P (pbuf z x i) =
            permTestTheta P (pbuf z (eRF.symm (R, yy.2)) i) := by
          rw [Finset.sum_eq_single (eRF.symm (R, yy.2))]
          · simp
          · intro x _ hx; simp [hx]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        rw [hs1, hs2]; ring
      have hsum_mode := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hmode_bound i)
      rw [← Finset.mul_sum] at hsum_mode
      have hswap_yy : (∑ i : Fin b.1, ∑ yy, γ z R yy *
          (((permTestTheta P (pbuf z (eRF.symm (R, yy.1)) i) +
              permTestTheta P (pbuf z (eRF.symm (R, yy.2)) i)) / 2 -
            (if S_mask z R i then (1 : ℝ) else 0)) *
            (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z ⟨R, yy⟩ x else 0) -
              permTestCmain P) +
           permTestH0 P * min
             ((permTestTheta P (pbuf z (eRF.symm (R, yy.1)) i) +
                permTestTheta P (pbuf z (eRF.symm (R, yy.2)) i)) / 2)
             (1 - (permTestTheta P (pbuf z (eRF.symm (R, yy.1)) i) +
                permTestTheta P (pbuf z (eRF.symm (R, yy.2)) i)) / 2))) +
          (∑ yy, γ z R yy * ∑ i : Fin b.1, if S_mask z R i then
            mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z ⟨R, yy⟩ x else 0)
            else 0) -
          ∑ i : Fin b.1, (if S_mask z R i then permTestCmain P else 0) =
          ∑ yy, γ z R yy * ∑ i : Fin b.1,
            ((∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i)) *
              (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z ⟨R, yy⟩ x else 0) -
                permTestCmain P) +
             permTestH0 P * min
               (∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i))
               (1 - ∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i))) := by
        rw [Finset.sum_comm]
        have hconst_i : ∑ i : Fin b.1, (if S_mask z R i then permTestCmain P else 0) =
            ∑ yy, γ z R yy * ∑ i : Fin b.1, (if S_mask z R i then permTestCmain P else 0) := by
          rw [← Finset.sum_mul, (hγ_prop z R).1.2, one_mul]
        rw [hconst_i, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun yy _ => ?_)
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← mul_sub]
        congr 1
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [htheta_eq yy i]
        by_cases hm_i : S_mask z R i = true
        · simp only [hm_i, ↓reduceIte]; ring
        · simp only [hm_i, Bool.false_eq_true, ↓reduceIte]; ring
      linarith
    have havg_R := Finset.sum_le_sum (fun R (_ : R ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hR_bound R) ((hpRaw_prob z).1 R))
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at havg_R
    have hR_cst : ∑ R : Word (Fin 4 → Fin P.q) b.1,
        pRaw z R * ((b.1 : ℝ) * (log2 (P.M0 : ℝ) - 4 * (P.kPow : ℝ))) =
        (b.1 : ℝ) * (log2 (P.M0 : ℝ) - 4 * (P.kPow : ℝ)) := by
      rw [← Finset.sum_mul, (hpRaw_prob z).2, one_mul]
    have hR_lam : ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw z R *
        (∑ yy, γ z R yy * ∑ i : Fin b.1,
          ((∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i)) *
            (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z ⟨R, yy⟩ x else 0) -
              permTestCmain P) +
           permTestH0 P * min
             (∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i))
             (1 - ∑ x : Word P.M0 b.1, nu z ⟨R, yy⟩ x * permTestTheta P (pbuf z x i)))) =
        ∑ α : κ_type z, lam z α * ∑ i : Fin b.1,
          ((∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)) *
            (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
              permTestCmain P) +
           permTestH0 P * min (∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i))
             (1 - ∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i))) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun R _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun yy _ => by dsimp [lam]; ring))
    rw [hR_cst, hR_lam] at havg_R
    linarith
  have havg_z := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hsingle_z z) (hw.1 z))
  simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at havg_z
  have hz_cst : ∑ z : ι, w z * ((b.1 : ℝ) * log2 (P.M0 : ℝ)) = (b.1 : ℝ) * log2 (P.M0 : ℝ) := by
    rw [← Finset.sum_mul, hw.2, one_mul]
  rw [hz_cst] at havg_z
  have htot_le : (∑ z : ι, w z * (gammaCorr z + gammaBuf z)) +
      (∑ z : ι, w z * ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy (pRaw z))) +
      (∑ z : ι, w z * ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw z R *
        (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
          (permTestStepSlack P b.1 (S_mask z R)) +
         (1 / 4 : ℝ) * ∑ i : Fin b.1, ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
           pFib z R y * |permTestTheta P (pbuf z (eRF.symm (R, y)) i) -
             (if S_mask z R i then (1 : ℝ) else 0)|)) ≤ s_tot := by
    have h61_rew : (∑ z : ι, w z * ∑ α : κ_type z, lam z α * ∑ i : Fin b.1,
        ((∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)) *
          (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
            permTestCmain P) +
         permTestH0 P * min (∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i))
           (1 - ∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)))) +
        ∑ z : ι, w z * (gammaCorr z + gammaBuf z) ≤
        (∑ z : ι, w z * shannonEntropy (px z)) - (b.1 : ℝ) * log2 (P.M0 : ℝ) + s_tot := by
      have hl_rew : ∑ z : ι, w z * ((∑ α : κ_type z, lam z α * ∑ i : Fin b.1,
          ((∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)) *
            (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
              permTestCmain P) +
           permTestH0 P * min (∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i))
             (1 - ∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)))) +
          gammaCorr z + gammaBuf z) =
          (∑ z : ι, w z * ∑ α : κ_type z, lam z α * ∑ i : Fin b.1,
            ((∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)) *
              (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu z α x else 0) -
                permTestCmain P) +
             permTestH0 P * min (∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i))
               (1 - ∑ x : Word P.M0 b.1, nu z α x * permTestTheta P (pbuf z x i)))) +
          ∑ z : ι, w z * (gammaCorr z + gammaBuf z) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun z _ => by ring)
      linarith [h61.2.2, hl_rew]
    linarith
  have hs_nn : 0 ≤ s_tot := by
    have h1 : 0 ≤ ∑ z : ι, w z * (gammaCorr z + gammaBuf z) :=
      Finset.sum_nonneg (fun z _ => mul_nonneg (hw.1 z) (add_nonneg (h61.1 z) (h61.2.1 z)))
    have h2 : 0 ≤ ∑ z : ι, w z * ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy (pRaw z)) :=
      Finset.sum_nonneg (fun z _ => mul_nonneg (hw.1 z) (hraw_nn z))
    have h3 : 0 ≤ ∑ z : ι, w z * ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw z R *
        (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib z R) (pFib z R) (permTestStepOp P b.1 (S_mask z R))
          (permTestStepSlack P b.1 (S_mask z R)) +
         (1 / 4 : ℝ) * ∑ i : Fin b.1, ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
           pFib z R y * |permTestTheta P (pbuf z (eRF.symm (R, y)) i) -
             (if S_mask z R i then (1 : ℝ) else 0)|) :=
      Finset.sum_nonneg (fun z _ => mul_nonneg (hw.1 z) (Finset.sum_nonneg (fun R _ =>
        mul_nonneg ((hpRaw_prob z).1 R) (add_nonneg (hslack_nn z R) (mul_nonneg (by norm_num)
          (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
            mul_nonneg ((hpFib_prob z R).1 _) (abs_nonneg _)))))))))
    linarith
  exact ⟨hs_nn, fun z => ⟨h61.1 z, h61.2.1 z⟩, hraw_nn, hslack_nn, htot_le⟩

/-! ### Soundness Module 6D: Dimension-Free ANOVA Coloring Lemma (§5.1, `C_d = 10^5 q^2`) -/

noncomputable def vecInnerQ {q d : ℕ}
    (u v : (Fin d → Fin q) → Fin q → ℝ) : ℝ :=
  (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, ∑ y : Fin q, u x y * v x y

noncomputable def vecNormSqQ {q d : ℕ}
    (u : (Fin d → Fin q) → Fin q → ℝ) : ℝ :=
  vecInnerQ u u

noncomputable def avgCoordOp {q d : ℕ} (i : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) : (Fin d → Fin q) → Fin q → ℝ :=
  fun x y => (1 / (q : ℝ)) * ∑ a : Fin q, φ (Function.update x i a) y

noncomputable def diffCoordOp {q d : ℕ} (i : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) : (Fin d → Fin q) → Fin q → ℝ :=
  fun x y => φ x y - avgCoordOp i φ x y

noncomputable def offDiagCoordOp {q d : ℕ} (i : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) : (Fin d → Fin q) → Fin q → ℝ :=
  fun x y => (1 / ((q : ℝ) - 1)) * ∑ a ∈ Finset.univ.erase (x i), φ (Function.update x i a) y

noncomputable def applyCoordList {q d : ℕ}
    (op : Fin d → ((Fin d → Fin q) → Fin q → ℝ) → (Fin d → Fin q) → Fin q → ℝ) :
    List (Fin d) → ((Fin d → Fin q) → Fin q → ℝ) → (Fin d → Fin q) → Fin q → ℝ
  | [], φ => φ
  | i :: l, φ => op i (applyCoordList op l φ)

noncomputable def anovaComp {q d : ℕ} (S : Finset (Fin d))
    (φ : (Fin d → Fin q) → Fin q → ℝ) : (Fin d → Fin q) → Fin q → ℝ :=
  applyCoordList (fun i => if i ∈ S then diffCoordOp i else avgCoordOp i) (List.finRange d) φ

private lemma vecInnerQ_add_left {q d : ℕ} (u₁ u₂ v : (Fin d → Fin q) → Fin q → ℝ) :
    vecInnerQ (fun x y => u₁ x y + u₂ x y) v = vecInnerQ u₁ v + vecInnerQ u₂ v := by
  unfold vecInnerQ
  have h1 : ∑ x : Fin d → Fin q, ∑ y : Fin q, (u₁ x y + u₂ x y) * v x y =
      (∑ x : Fin d → Fin q, ∑ y : Fin q, u₁ x y * v x y) +
      ∑ x : Fin d → Fin q, ∑ y : Fin q, u₂ x y * v x y := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [h1, mul_add]

private lemma vecInnerQ_add_right {q d : ℕ} (u v₁ v₂ : (Fin d → Fin q) → Fin q → ℝ) :
    vecInnerQ u (fun x y => v₁ x y + v₂ x y) = vecInnerQ u v₁ + vecInnerQ u v₂ := by
  unfold vecInnerQ
  have h1 : ∑ x : Fin d → Fin q, ∑ y : Fin q, u x y * (v₁ x y + v₂ x y) =
      (∑ x : Fin d → Fin q, ∑ y : Fin q, u x y * v₁ x y) +
      ∑ x : Fin d → Fin q, ∑ y : Fin q, u x y * v₂ x y := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [h1, mul_add]

private lemma vecInnerQ_smul_left {q d : ℕ} (c : ℝ) (u v : (Fin d → Fin q) → Fin q → ℝ) :
    vecInnerQ (fun x y => c * u x y) v = c * vecInnerQ u v := by
  unfold vecInnerQ
  have h1 : ∑ x : Fin d → Fin q, ∑ y : Fin q, (c * u x y) * v x y =
      c * ∑ x : Fin d → Fin q, ∑ y : Fin q, u x y * v x y := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring))
  rw [h1]; ring

lemma vecInnerQ_smul_right {q d : ℕ} (c : ℝ) (u v : (Fin d → Fin q) → Fin q → ℝ) :
    vecInnerQ u (fun x y => c * v x y) = c * vecInnerQ u v := by
  unfold vecInnerQ
  have h1 : ∑ x : Fin d → Fin q, ∑ y : Fin q, u x y * (c * v x y) =
      c * ∑ x : Fin d → Fin q, ∑ y : Fin q, u x y * v x y := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring))
  rw [h1]; ring

private lemma vecInnerQ_symm {q d : ℕ} (u v : (Fin d → Fin q) → Fin q → ℝ) :
    vecInnerQ u v = vecInnerQ v u := by
  unfold vecInnerQ
  congr 1
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => mul_comm _ _))

lemma vecNormSqQ_nonneg {q d : ℕ} (u : (Fin d → Fin q) → Fin q → ℝ) :
    0 ≤ vecNormSqQ u := by
  unfold vecNormSqQ vecInnerQ
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)))

def updateInvEquiv {q d : ℕ} (i : Fin d) :
    (Fin d → Fin q) × Fin q ≃ (Fin d → Fin q) × Fin q where
  toFun xa := (Function.update xa.1 i xa.2, xa.1 i)
  invFun yb := (Function.update yb.1 i yb.2, yb.1 i)
  left_inv xa := by
    ext j
    · by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    · simp
  right_inv yb := by
    ext j
    · by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    · simp

private lemma sum_update_equiv {q d : ℕ} (i : Fin d) (f : (Fin d → Fin q) → ℝ) :
    (∑ x : Fin d → Fin q, ∑ a : Fin q, f (Function.update x i a)) =
      (q : ℝ) * ∑ x : Fin d → Fin q, f x := by
  rw [← Fintype.sum_prod_type]
  have h1 := Fintype.sum_equiv (updateInvEquiv (q := q) (d := d) i)
    (fun xa => f (Function.update xa.1 i xa.2)) (fun yb => f yb.1) (fun _ => rfl)
  rw [h1, Fintype.sum_prod_type]
  simp [mul_comm]

private lemma avgCoordOp_comm {q d : ℕ} (i j : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    avgCoordOp i (avgCoordOp j φ) = avgCoordOp j (avgCoordOp i φ) := by
  ext x y
  unfold avgCoordOp
  by_cases hij : i = j
  · subst hij; rfl
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
    rw [Function.update_comm (Ne.symm hij)]

private lemma avgCoordOp_idem {q d : ℕ} (hq : 0 < q) (i : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    avgCoordOp i (avgCoordOp i φ) = avgCoordOp i φ := by
  ext x y
  unfold avgCoordOp
  have hqR : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  have hpt : ∀ a : Fin q,
      (1 / (q : ℝ)) * ∑ b : Fin q, φ (Function.update (Function.update x i a) i b) y =
      (1 / (q : ℝ)) * ∑ b : Fin q, φ (Function.update x i b) y := fun a => by
    congr 1; refine Finset.sum_congr rfl (fun b _ => ?_); rw [Function.update_idem]
  rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hqR]

private lemma avgCoordOp_selfAdj {q d : ℕ} (i : Fin d)
    (u v : (Fin d → Fin q) → Fin q → ℝ) :
    vecInnerQ (avgCoordOp i u) v = vecInnerQ u (avgCoordOp i v) := by
  unfold vecInnerQ avgCoordOp
  congr 1
  have hl : (∑ x : Fin d → Fin q, ∑ y : Fin q,
      ((1 / (q : ℝ)) * ∑ a : Fin q, u (Function.update x i a) y) * v x y) =
      (1 / (q : ℝ)) * ∑ y : Fin q, ∑ xa : (Fin d → Fin q) × Fin q,
        u (Function.update xa.1 i xa.2) y * v xa.1 y := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => by ring)
  have hr : (∑ x : Fin d → Fin q, ∑ y : Fin q,
      u x y * ((1 / (q : ℝ)) * ∑ a : Fin q, v (Function.update x i a) y)) =
      (1 / (q : ℝ)) * ∑ y : Fin q, ∑ xa : (Fin d → Fin q) × Fin q,
        u xa.1 y * v (Function.update xa.1 i xa.2) y := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => by ring)
  rw [hl, hr]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  refine Fintype.sum_equiv (updateInvEquiv (q := q) (d := d) i) _ _ (fun xa => ?_)
  dsimp [updateInvEquiv]
  have h1 : Function.update (Function.update xa.1 i xa.2) i (xa.1 i) = xa.1 := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [h1, mul_comm]

private lemma diffCoordOp_comm_avg {q d : ℕ} (i j : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    diffCoordOp i (avgCoordOp j φ) = avgCoordOp j (diffCoordOp i φ) := by
  ext x y
  unfold diffCoordOp avgCoordOp
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hc := congrFun (congrFun (avgCoordOp_comm i j φ) x) y
  unfold avgCoordOp at hc
  linarith

private lemma diffCoordOp_comm {q d : ℕ} (i j : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    diffCoordOp i (diffCoordOp j φ) = diffCoordOp j (diffCoordOp i φ) := by
  ext x y
  unfold diffCoordOp
  have h1 : avgCoordOp i (fun x' y' => φ x' y' - avgCoordOp j φ x' y') x y =
      avgCoordOp i φ x y - avgCoordOp i (avgCoordOp j φ) x y := by
    unfold avgCoordOp
    simp_rw [Finset.sum_sub_distrib, mul_sub]
  have h2 : avgCoordOp j (fun x' y' => φ x' y' - avgCoordOp i φ x' y') x y =
      avgCoordOp j φ x y - avgCoordOp j (avgCoordOp i φ) x y := by
    unfold avgCoordOp
    simp_rw [Finset.sum_sub_distrib, mul_sub]
  rw [h1, h2, avgCoordOp_comm i j φ]
  ring

private lemma diffCoordOp_selfAdj {q d : ℕ} (i : Fin d)
    (u v : (Fin d → Fin q) → Fin q → ℝ) :
    vecInnerQ (diffCoordOp i u) v = vecInnerQ u (diffCoordOp i v) := by
  have heq1 : diffCoordOp i u = fun x y => u x y + (-1 : ℝ) * avgCoordOp i u x y := by
    ext x y; unfold diffCoordOp; ring
  have heq2 : diffCoordOp i v = fun x y => v x y + (-1 : ℝ) * avgCoordOp i v x y := by
    ext x y; unfold diffCoordOp; ring
  rw [heq1, heq2, vecInnerQ_add_left, vecInnerQ_add_right, vecInnerQ_smul_left,
    vecInnerQ_smul_right, avgCoordOp_selfAdj]

private lemma avgCoordOp_diffCoordOp {q d : ℕ} (hq : 0 < q) (i : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    avgCoordOp i (diffCoordOp i φ) = fun _ _ => 0 := by
  ext x y
  have h1 : avgCoordOp i (diffCoordOp i φ) x y =
      avgCoordOp i φ x y - avgCoordOp i (avgCoordOp i φ) x y := by
    unfold avgCoordOp diffCoordOp
    simp_rw [Finset.sum_sub_distrib, mul_sub]
  rw [h1, avgCoordOp_idem hq i φ, sub_self]

private lemma diffCoordOp_avgCoordOp {q d : ℕ} (hq : 0 < q) (i : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    diffCoordOp i (avgCoordOp i φ) = fun _ _ => 0 := by
  rw [diffCoordOp_comm_avg, avgCoordOp_diffCoordOp hq i φ]
  ext x y; unfold avgCoordOp; simp

private lemma diffCoordOp_idem {q d : ℕ} (hq : 0 < q) (i : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    diffCoordOp i (diffCoordOp i φ) = diffCoordOp i φ := by
  ext x y
  unfold diffCoordOp
  have h0 := congrFun (congrFun (avgCoordOp_diffCoordOp hq i φ) x) y
  unfold diffCoordOp at h0
  rw [h0, sub_zero]

private lemma offDiagCoordOp_eq {q d : ℕ} (hq : 2 ≤ q) (i : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    let lam : ℝ := 1 / ((q : ℝ) - 1)
    offDiagCoordOp i φ = fun x y => avgCoordOp i φ x y - lam * diffCoordOp i φ x y := by
  intro lam
  ext x y
  unfold offDiagCoordOp avgCoordOp diffCoordOp
  have hsplit := Finset.add_sum_erase Finset.univ (fun a : Fin q => φ (Function.update x i a) y)
    (Finset.mem_univ (x i))
  have hself : Function.update x i (x i) = x := Function.update_eq_self (x i) x
  rw [hself] at hsplit
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hqm1 : (q : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    linarith
  have hsum_er : ∑ a ∈ Finset.univ.erase (x i), φ (Function.update x i a) y =
      (∑ a : Fin q, φ (Function.update x i a) y) - φ x y := by linarith
  rw [hsum_er]
  dsimp [lam]
  field_simp [hq0, hqm1]
  ring

private lemma offDiagCoordOp_avg {q d : ℕ} (hq : 2 ≤ q) (i j : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    offDiagCoordOp i (avgCoordOp j φ) = avgCoordOp j (offDiagCoordOp i φ) := by
  rw [offDiagCoordOp_eq hq i, offDiagCoordOp_eq hq i]
  ext x y
  have h1 : avgCoordOp j (fun x' y' => avgCoordOp i φ x' y' -
      (1 / ((q : ℝ) - 1)) * diffCoordOp i φ x' y') x y =
      avgCoordOp j (avgCoordOp i φ) x y -
      (1 / ((q : ℝ) - 1)) * avgCoordOp j (diffCoordOp i φ) x y := by
    unfold avgCoordOp
    simp_rw [Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]
    ring
  rw [h1, avgCoordOp_comm i j φ, diffCoordOp_comm_avg i j φ]

private lemma offDiagCoordOp_diff {q d : ℕ} (hq : 2 ≤ q) (i j : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    offDiagCoordOp i (diffCoordOp j φ) = diffCoordOp j (offDiagCoordOp i φ) := by
  rw [offDiagCoordOp_eq hq i, offDiagCoordOp_eq hq i]
  ext x y
  have h1 : diffCoordOp j (fun x' y' => avgCoordOp i φ x' y' -
      (1 / ((q : ℝ) - 1)) * diffCoordOp i φ x' y') x y =
      diffCoordOp j (avgCoordOp i φ) x y -
      (1 / ((q : ℝ) - 1)) * diffCoordOp j (diffCoordOp i φ) x y := by
    unfold diffCoordOp avgCoordOp
    simp_rw [Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]
    ring
  rw [h1, diffCoordOp_comm_avg j i φ, diffCoordOp_comm i j φ]

private lemma offDiagCoordOp_avg_self {q d : ℕ} (hq : 2 ≤ q) (i : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    offDiagCoordOp i (avgCoordOp i φ) = avgCoordOp i φ := by
  rw [offDiagCoordOp_eq hq i, avgCoordOp_idem (by omega) i φ, diffCoordOp_avgCoordOp (by omega) i φ]
  ext x y; simp

private lemma offDiagCoordOp_diff_self {q d : ℕ} (hq : 2 ≤ q) (i : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    offDiagCoordOp i (diffCoordOp i φ) =
      fun x y => -(1 / ((q : ℝ) - 1)) * diffCoordOp i φ x y := by
  rw [offDiagCoordOp_eq hq i, avgCoordOp_diffCoordOp (by omega) i φ,
    diffCoordOp_idem (by omega) i φ]
  ext x y; simp

private lemma applyCoordList_add {q d : ℕ}
    (op : Fin d → ((Fin d → Fin q) → Fin q → ℝ) → (Fin d → Fin q) → Fin q → ℝ)
    (hop_add : ∀ i φ₁ φ₂, op i (fun x y => φ₁ x y + φ₂ x y) =
      fun x y => op i φ₁ x y + op i φ₂ x y) :
    ∀ (l : List (Fin d)) (φ₁ φ₂ : (Fin d → Fin q) → Fin q → ℝ),
      applyCoordList op l (fun x y => φ₁ x y + φ₂ x y) =
        fun x y => applyCoordList op l φ₁ x y + applyCoordList op l φ₂ x y
  | [], _, _ => rfl
  | i :: l, φ₁, φ₂ => by
      dsimp only [applyCoordList]
      rw [applyCoordList_add op hop_add l φ₁ φ₂, hop_add i]

private lemma applyCoordList_smul {q d : ℕ}
    (op : Fin d → ((Fin d → Fin q) → Fin q → ℝ) → (Fin d → Fin q) → Fin q → ℝ)
    (hop_smul : ∀ i (c : ℝ) φ, op i (fun x y => c * φ x y) = fun x y => c * op i φ x y) :
    ∀ (l : List (Fin d)) (c : ℝ) (φ : (Fin d → Fin q) → Fin q → ℝ),
      applyCoordList op l (fun x y => c * φ x y) =
        fun x y => c * applyCoordList op l φ x y
  | [], _, _ => rfl
  | i :: l, c, φ => by
      dsimp only [applyCoordList]
      rw [applyCoordList_smul op hop_smul l c φ, hop_smul i]

lemma applyCoordList_sum {q d : ℕ}
    (op : Fin d → ((Fin d → Fin q) → Fin q → ℝ) → (Fin d → Fin q) → Fin q → ℝ)
    (hop_add : ∀ i φ₁ φ₂, op i (fun x y => φ₁ x y + φ₂ x y) =
      fun x y => op i φ₁ x y + op i φ₂ x y)
    (hop_zero : ∀ i, op i (fun _ _ => 0) = fun _ _ => 0)
    {ι : Type*} (s : Finset ι) (l : List (Fin d))
    (φs : ι → (Fin d → Fin q) → Fin q → ℝ) :
    applyCoordList op l (fun x y => ∑ a ∈ s, φs a x y) =
      fun x y => ∑ a ∈ s, applyCoordList op l (φs a) x y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      clear φs
      induction l with
      | nil => rfl
      | cons i l ih => dsimp [applyCoordList]; rw [ih, hop_zero]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [applyCoordList_add op hop_add l (φs a) (fun x y => ∑ b ∈ s, φs b x y), ih]

private lemma avgCoordOp_add {q d : ℕ} (i : Fin d) (φ₁ φ₂ : (Fin d → Fin q) → Fin q → ℝ) :
    avgCoordOp i (fun x y => φ₁ x y + φ₂ x y) =
      fun x y => avgCoordOp i φ₁ x y + avgCoordOp i φ₂ x y := by
  ext x y; unfold avgCoordOp; simp_rw [Finset.sum_add_distrib, mul_add]

private lemma avgCoordOp_smul {q d : ℕ} (i : Fin d) (c : ℝ) (φ : (Fin d → Fin q) → Fin q → ℝ) :
    avgCoordOp i (fun x y => c * φ x y) = fun x y => c * avgCoordOp i φ x y := by
  ext x y; unfold avgCoordOp; simp_rw [← Finset.mul_sum]; ring

private lemma avgCoordOp_zero {q d : ℕ} (i : Fin d) :
    avgCoordOp (q := q) (d := d) i (fun _ _ => 0) = fun _ _ => 0 := by
  ext x y; unfold avgCoordOp; simp

private lemma diffCoordOp_add {q d : ℕ} (i : Fin d) (φ₁ φ₂ : (Fin d → Fin q) → Fin q → ℝ) :
    diffCoordOp i (fun x y => φ₁ x y + φ₂ x y) =
      fun x y => diffCoordOp i φ₁ x y + diffCoordOp i φ₂ x y := by
  ext x y; unfold diffCoordOp
  rw [congrFun (congrFun (avgCoordOp_add i φ₁ φ₂) x) y]
  ring

private lemma diffCoordOp_smul {q d : ℕ} (i : Fin d) (c : ℝ) (φ : (Fin d → Fin q) → Fin q → ℝ) :
    diffCoordOp i (fun x y => c * φ x y) = fun x y => c * diffCoordOp i φ x y := by
  ext x y; unfold diffCoordOp
  rw [congrFun (congrFun (avgCoordOp_smul i c φ) x) y]
  ring

private lemma diffCoordOp_zero {q d : ℕ} (i : Fin d) :
    diffCoordOp (q := q) (d := d) i (fun _ _ => 0) = fun _ _ => 0 := by
  ext x y; unfold diffCoordOp; rw [avgCoordOp_zero]; simp

lemma offDiagCoordOp_add {q d : ℕ} (i : Fin d) (φ₁ φ₂ : (Fin d → Fin q) → Fin q → ℝ) :
    offDiagCoordOp i (fun x y => φ₁ x y + φ₂ x y) =
      fun x y => offDiagCoordOp i φ₁ x y + offDiagCoordOp i φ₂ x y := by
  ext x y; unfold offDiagCoordOp; simp_rw [Finset.sum_add_distrib, mul_add]

private lemma offDiagCoordOp_smul {q d : ℕ} (i : Fin d) (c : ℝ)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    offDiagCoordOp i (fun x y => c * φ x y) = fun x y => c * offDiagCoordOp i φ x y := by
  ext x y; unfold offDiagCoordOp; simp_rw [← Finset.mul_sum]; ring

lemma offDiagCoordOp_zero {q d : ℕ} (i : Fin d) :
    offDiagCoordOp (q := q) (d := d) i (fun _ _ => 0) = fun _ _ => 0 := by
  ext x y; unfold offDiagCoordOp; simp

private lemma applyCoordList_comm_single {q d : ℕ}
    (op : Fin d → ((Fin d → Fin q) → Fin q → ℝ) → (Fin d → Fin q) → Fin q → ℝ)
    (sop : ((Fin d → Fin q) → Fin q → ℝ) → (Fin d → Fin q) → Fin q → ℝ)
    (hcomm : ∀ j φ, op j (sop φ) = sop (op j φ)) :
    ∀ (l : List (Fin d)) (φ : (Fin d → Fin q) → Fin q → ℝ),
      applyCoordList op l (sop φ) = sop (applyCoordList op l φ)
  | [], _ => rfl
  | j :: l, φ => by
      dsimp only [applyCoordList]
      rw [applyCoordList_comm_single op sop hcomm l φ, hcomm j]

private lemma anova_sum_subsets {q d : ℕ} :
    ∀ (l : List (Fin d)) (hl : l.Nodup) (φ : (Fin d → Fin q) → Fin q → ℝ) (x : Fin d → Fin q)
      (y : Fin q),
      ∑ S ∈ l.toFinset.powerset,
        applyCoordList (fun i => if i ∈ S then diffCoordOp i else avgCoordOp i) l φ x y = φ x y
  | [], _, _, _, _ => by simp [applyCoordList]
  | i :: l, hl, φ, x, y => by
      have hi_not : i ∉ l := (List.nodup_cons.mp hl).1
      have hl' : l.Nodup := (List.nodup_cons.mp hl).2
      have hi_fin : i ∉ l.toFinset := by simpa using hi_not
      have htoF : (i :: l).toFinset = insert i l.toFinset := by simp
      rw [htoF, Finset.powerset_insert]
      have hdisj : Disjoint l.toFinset.powerset (Finset.image (insert i) l.toFinset.powerset) := by
        rw [Finset.disjoint_left]
        intro S hS1 hS2
        rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
        have h1 : i ∈ insert i T := Finset.mem_insert_self i T
        have h2 : i ∉ l.toFinset := hi_fin
        exact h2 (Finset.mem_powerset.mp hS1 h1)
      rw [Finset.sum_union hdisj]
      have h1 : ∑ S ∈ l.toFinset.powerset,
          applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j)
            (i :: l) φ x y =
          avgCoordOp i (fun x' y' => ∑ S ∈ l.toFinset.powerset,
            applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j)
              l φ x' y') x y := by
        have hpt : ∀ S ∈ l.toFinset.powerset,
            applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j) (i :: l) φ x y =
            avgCoordOp i (applyCoordList
              (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j) l φ) x y := by
          intro S hS
          have hnotS : i ∉ S := fun h => hi_fin (Finset.mem_powerset.mp hS h)
          simp [applyCoordList, hnotS]
        rw [Finset.sum_congr rfl hpt]
        have heq := congrFun (congrFun (applyCoordList_sum (fun _ => avgCoordOp i)
          (fun _ => avgCoordOp_add i) (fun _ => avgCoordOp_zero i) l.toFinset.powerset [i]
          (fun S => applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j) l φ))
          x) y
        exact heq.symm
      have h2 : ∑ S ∈ Finset.image (insert i) l.toFinset.powerset,
          applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j)
            (i :: l) φ x y =
          diffCoordOp i (fun x' y' => ∑ S ∈ l.toFinset.powerset,
            applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j)
              l φ x' y') x y := by
        rw [Finset.sum_image (fun S1 hS1 S2 hS2 heq => by
          have h1n : i ∉ S1 := fun h => hi_fin (Finset.mem_powerset.mp hS1 h)
          have h2n : i ∉ S2 := fun h => hi_fin (Finset.mem_powerset.mp hS2 h)
          ext a
          have ha := Finset.ext_iff.mp heq a
          by_cases hai : a = i
          · subst hai; tauto
          · simpa [Finset.mem_insert, hai] using ha)]
        have hpt : ∀ S ∈ l.toFinset.powerset,
            applyCoordList (fun j => if j ∈ insert i S then diffCoordOp j else avgCoordOp j)
              (i :: l) φ x y =
            diffCoordOp i (applyCoordList
              (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j) l φ) x y := by
          intro S hS
          have hsame : applyCoordList
              (fun j => if j ∈ insert i S then diffCoordOp j else avgCoordOp j) l φ =
              applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j) l φ := by
            have hin : ∀ (l0 : List (Fin d)), (∀ j ∈ l0, j ≠ i) →
                applyCoordList
                  (fun j => if j ∈ insert i S then diffCoordOp j else avgCoordOp j) l0 φ =
                applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j) l0 φ := by
              intro l0 hl0
              induction l0 with
              | nil => rfl
              | cons k l0' ih0 =>
                  dsimp only [applyCoordList]
                  have hne : k ≠ i := hl0 k (List.mem_cons_self)
                  rw [ih0 (fun j hj => hl0 j (List.mem_cons_of_mem _ hj))]
                  simp [Finset.mem_insert, hne]
            exact hin l (fun j hj heq => hi_not (heq ▸ hj))
          dsimp only [applyCoordList]
          simp only [Finset.mem_insert_self, ↓reduceIte]
          rw [hsame]
        rw [Finset.sum_congr rfl hpt]
        have heq := congrFun (congrFun (applyCoordList_sum (fun _ => diffCoordOp i)
          (fun _ => diffCoordOp_add i) (fun _ => diffCoordOp_zero i) l.toFinset.powerset [i]
          (fun S => applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j) l φ))
          x) y
        exact heq.symm
      have hih : ∀ x' y', (∑ S ∈ l.toFinset.powerset,
          applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j) l φ x' y') =
          φ x' y' := fun x' y' => anova_sum_subsets l hl' φ x' y'
      have hih_fun : (fun x' y' => ∑ S ∈ l.toFinset.powerset,
          applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j)
            l φ x' y') = φ := by
        ext x' y'; exact hih x' y'
      rw [h1, h2, hih_fun]
      unfold diffCoordOp
      ring

lemma anova_sum_all {q d : ℕ} (φ : (Fin d → Fin q) → Fin q → ℝ) (x : Fin d → Fin q)
    (y : Fin q) :
    ∑ S : Finset (Fin d), anovaComp S φ x y = φ x y := by
  have hpow : (Finset.univ : Finset (Finset (Fin d))) = (List.finRange d).toFinset.powerset := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_powerset, true_iff]
    intro i _
    exact List.mem_toFinset.mpr (List.mem_finRange i)
  rw [← Finset.sum_congr hpow (fun _ _ => rfl)]
  exact anova_sum_subsets (List.finRange d) (List.nodup_finRange d) φ x y

private lemma anova_mixed_orthog {q d : ℕ} (hq : 0 < q) :
    ∀ (l : List (Fin d)) (S₁ S₂ : Finset (Fin d)) (φ ψ : (Fin d → Fin q) → Fin q → ℝ),
      (∃ i ∈ l, (i ∈ S₁ ↔ i ∉ S₂)) →
      vecInnerQ
        (applyCoordList (fun j => if j ∈ S₁ then diffCoordOp j else avgCoordOp j) l φ)
        (applyCoordList (fun j => if j ∈ S₂ then diffCoordOp j else avgCoordOp j) l ψ) = 0
  | [], _, _, _, _, ⟨i, hi, _⟩ => by simp at hi
  | j :: l, S₁, S₂, φ, ψ, ⟨i, hi, hdiff⟩ => by
      dsimp only [applyCoordList]
      have hcomm1_S2 : ∀ k ψ0,
          (if k ∈ S₂ then diffCoordOp k else avgCoordOp k) (avgCoordOp j ψ0) =
          avgCoordOp j ((if k ∈ S₂ then diffCoordOp k else avgCoordOp k) ψ0) := fun k ψ0 => by
        split_ifs
        · exact diffCoordOp_comm_avg k j ψ0
        · exact avgCoordOp_comm k j ψ0
      have hcomm2_S2 : ∀ k ψ0,
          (if k ∈ S₂ then diffCoordOp k else avgCoordOp k) (diffCoordOp j ψ0) =
          diffCoordOp j ((if k ∈ S₂ then diffCoordOp k else avgCoordOp k) ψ0) := fun k ψ0 => by
        split_ifs
        · exact diffCoordOp_comm k j ψ0
        · exact (diffCoordOp_comm_avg j k ψ0).symm
      by_cases hj_diff : j ∈ S₁ ↔ j ∉ S₂
      · by_cases hj1 : j ∈ S₁
        · have hj2 : j ∉ S₂ := hj_diff.mp hj1
          simp only [hj1, ↓reduceIte, hj2]
          rw [diffCoordOp_selfAdj j, diffCoordOp_avgCoordOp hq j]
          unfold vecInnerQ; simp
        · have hj2 : j ∈ S₂ := of_not_not (fun h => hj1 (hj_diff.mpr h))
          simp only [hj1, ↓reduceIte, hj2]
          rw [avgCoordOp_selfAdj j, avgCoordOp_diffCoordOp hq j]
          unfold vecInnerQ; simp
      · have hj_ne : i ≠ j := fun heq => hj_diff (heq ▸ hdiff)
        have hi' : i ∈ l := (List.mem_cons.mp hi).resolve_left hj_ne
        have hsame : j ∈ S₁ ↔ j ∈ S₂ := by tauto
        by_cases hj1 : j ∈ S₁
        · have hj2 : j ∈ S₂ := hsame.mp hj1
          simp only [hj1, ↓reduceIte, hj2]
          rw [diffCoordOp_selfAdj j, diffCoordOp_idem hq j,
            ← applyCoordList_comm_single _ (diffCoordOp j) hcomm2_S2 l]
          exact anova_mixed_orthog hq l S₁ S₂ φ (diffCoordOp j ψ) ⟨i, hi', hdiff⟩
        · have hj2 : j ∉ S₂ := fun h => hj1 (hsame.mpr h)
          simp only [hj1, ↓reduceIte, hj2]
          rw [avgCoordOp_selfAdj j, avgCoordOp_idem hq j,
            ← applyCoordList_comm_single _ (avgCoordOp j) hcomm1_S2 l]
          exact anova_mixed_orthog hq l S₁ S₂ φ (avgCoordOp j ψ) ⟨i, hi', hdiff⟩

lemma anovaComp_orthog {q d : ℕ} (hq : 0 < q) {S₁ S₂ : Finset (Fin d)} (hne : S₁ ≠ S₂)
    (φ ψ : (Fin d → Fin q) → Fin q → ℝ) :
    vecInnerQ (anovaComp S₁ φ) (anovaComp S₂ ψ) = 0 := by
  have hex : ∃ i : Fin d, (i ∈ S₁ ↔ i ∉ S₂) := by
    by_contra hnone
    apply hne
    ext i
    have hnone' := not_exists.mp hnone i
    by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp_all
  obtain ⟨i, hi⟩ := hex
  exact anova_mixed_orthog hq (List.finRange d) S₁ S₂ φ ψ ⟨i, List.mem_finRange i, hi⟩

lemma vecInnerQ_sum_left {q d : ℕ} {ι : Type*} (s : Finset ι)
    (us : ι → (Fin d → Fin q) → Fin q → ℝ) (v : (Fin d → Fin q) → Fin q → ℝ) :
    vecInnerQ (fun x y => ∑ a ∈ s, us a x y) v = ∑ a ∈ s, vecInnerQ (us a) v := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold vecInnerQ; simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [vecInnerQ_add_left, ih]

lemma vecInnerQ_sum_right {q d : ℕ} {ι : Type*} (s : Finset ι)
    (u : (Fin d → Fin q) → Fin q → ℝ) (vs : ι → (Fin d → Fin q) → Fin q → ℝ) :
    vecInnerQ u (fun x y => ∑ b ∈ s, vs b x y) = ∑ b ∈ s, vecInnerQ u (vs b) := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold vecInnerQ; simp
  | @insert b s hb ih =>
      simp only [Finset.sum_insert hb]
      rw [vecInnerQ_add_right, ih]

private lemma vecNormSqQ_sum_orthog {q d : ℕ} {ι : Type*} (s : Finset ι)
    (u : ι → (Fin d → Fin q) → Fin q → ℝ)
    (horth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → vecInnerQ (u a) (u b) = 0) :
    vecNormSqQ (fun x y => ∑ a ∈ s, u a x y) = ∑ a ∈ s, vecNormSqQ (u a) := by
  classical
  unfold vecNormSqQ
  rw [vecInnerQ_sum_left]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [vecInnerQ_sum_right, Finset.sum_eq_single a]
  · intro b hb hne; exact horth a ha b hb hne.symm
  · intro hk; exact (hk ha).elim

lemma vecNormSqQ_anova_decomp {q d : ℕ} (hq : 0 < q)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    vecNormSqQ φ = ∑ S : Finset (Fin d), vecNormSqQ (anovaComp S φ) := by
  have heq : φ = fun x y => ∑ S : Finset (Fin d), anovaComp S φ x y := by
    ext x y; exact (anova_sum_all φ x y).symm
  conv_lhs => rw [heq]
  exact vecNormSqQ_sum_orthog Finset.univ (fun S => anovaComp S φ)
    (fun S₁ _ S₂ _ hne => anovaComp_orthog hq hne φ φ)

private lemma offDiagCoordList_mixed {q d : ℕ} (hq : 2 ≤ q) :
    ∀ (l : List (Fin d)) (S : Finset (Fin d)) (φ : (Fin d → Fin q) → Fin q → ℝ),
      applyCoordList offDiagCoordOp l
        (applyCoordList (fun i => if i ∈ S then diffCoordOp i else avgCoordOp i) l φ) =
      fun x y => (-(1 / ((q : ℝ) - 1))) ^ (l.filter (fun i => decide (i ∈ S))).length *
        applyCoordList (fun i => if i ∈ S then diffCoordOp i else avgCoordOp i) l φ x y
  | [], _, _ => by simp [applyCoordList]
  | j :: l, S, φ => by
      let lam : ℝ := 1 / ((q : ℝ) - 1)
      let rest := applyCoordList (fun i => if i ∈ S then diffCoordOp i else avgCoordOp i) l φ
      have hcomm : ∀ k ψ0,
          offDiagCoordOp k ((if j ∈ S then diffCoordOp j else avgCoordOp j) ψ0) =
          (if j ∈ S then diffCoordOp j else avgCoordOp j) (offDiagCoordOp k ψ0) := fun k ψ0 => by
        split_ifs
        · exact offDiagCoordOp_diff hq k j ψ0
        · exact offDiagCoordOp_avg hq k j ψ0
      dsimp only [applyCoordList]
      rw [← applyCoordList_comm_single offDiagCoordOp
        (if j ∈ S then diffCoordOp j else avgCoordOp j) hcomm l rest]
      rw [offDiagCoordList_mixed hq l S φ]
      have hsmul1 : (if j ∈ S then diffCoordOp j else avgCoordOp j)
          (fun x y => (-lam) ^ (l.filter (fun i => decide (i ∈ S))).length * rest x y) =
          fun x y => (-lam) ^ (l.filter (fun i => decide (i ∈ S))).length *
            (if j ∈ S then diffCoordOp j else avgCoordOp j) rest x y := by
        split_ifs
        · exact diffCoordOp_smul j _ rest
        · exact avgCoordOp_smul j _ rest
      rw [hsmul1, offDiagCoordOp_smul]
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte, List.filter_cons, decide_true, List.length_cons, pow_succ]
        rw [offDiagCoordOp_diff_self hq j rest]
        ext x y; dsimp [lam]; ring
      · simp only [hj, ↓reduceIte, List.filter_cons, decide_false, Bool.false_eq_true]
        rw [offDiagCoordOp_avg_self hq j rest]

lemma offDiagCoordOp_anovaComp {q d : ℕ} (hq : 2 ≤ q) (S : Finset (Fin d))
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    applyCoordList offDiagCoordOp (List.finRange d) (anovaComp S φ) =
      fun x y => (-(1 / ((q : ℝ) - 1))) ^ S.card * anovaComp S φ x y := by
  have hlen : ((List.finRange d).filter (fun i => decide (i ∈ S))).length = S.card := by
    have hnodup : ((List.finRange d).filter (fun i => decide (i ∈ S))).Nodup :=
      (List.nodup_finRange d).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext i
    simp [List.mem_finRange]
  have h1 := offDiagCoordList_mixed hq (List.finRange d) S φ
  rw [hlen] at h1
  exact h1

private lemma offDiagList_kernel {q d : ℕ} (hq : 2 ≤ q) :
    ∀ (l : List (Fin d)) (hl : l.Nodup) (ψ : (Fin d → Fin q) → Fin q → ℝ)
      (x : Fin d → Fin q) (y : Fin q),
      applyCoordList offDiagCoordOp l ψ x y =
        ∑ x' : Fin d → Fin q,
          (if ∀ j : Fin d, j ∉ l → x' j = x j then
            ∏ j ∈ l.toFinset, (if x' j = x j then 0 else (1 : ℝ) / ((q : ℝ) - 1)) else 0) *
          ψ x' y
  | [], _, ψ, x, y => by
      dsimp [applyCoordList]
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hne
        have hnot : ¬ ∀ j : Fin d, j ∉ ([] : List (Fin d)) → x' j = x j := by
          intro h; apply hne; ext j; exact h j (by simp)
        simp [hnot]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
  | i :: l, hl, ψ, x, y => by
      have hi_not : i ∉ l := (List.nodup_cons.mp hl).1
      have hl' : l.Nodup := (List.nodup_cons.mp hl).2
      have hi_fin : i ∉ l.toFinset := by simpa using hi_not
      dsimp only [applyCoordList]
      unfold offDiagCoordOp
      have hih : ∀ a : Fin q,
          applyCoordList offDiagCoordOp l ψ (Function.update x i a) y =
          ∑ x' : Fin d → Fin q,
            (if ∀ j : Fin d, j ∉ l → x' j = Function.update x i a j then
              ∏ j ∈ l.toFinset, (if x' j = Function.update x i a j then 0
                else (1 : ℝ) / ((q : ℝ) - 1)) else 0) * ψ x' y :=
        fun a => offDiagList_kernel hq l hl' ψ (Function.update x i a) y
      simp_rw [hih, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x' _ => ?_)
      have hprod_eq : ∀ a : Fin q,
          (∏ j ∈ l.toFinset, (if x' j = Function.update x i a j then 0
            else (1 : ℝ) / ((q : ℝ) - 1))) =
          ∏ j ∈ l.toFinset, (if x' j = x j then 0 else (1 : ℝ) / ((q : ℝ) - 1)) := fun a => by
        refine Finset.prod_congr rfl (fun j hj => ?_)
        have hne : j ≠ i := fun heq => hi_fin (heq ▸ hj)
        simp [hne]
      by_cases hcond : ∀ j : Fin d, j ∉ i :: l → x' j = x j
      · have htoF : (i :: l).toFinset = insert i l.toFinset := by simp
        by_cases hxi : x' i = x i
        · have h0 : ∑ a ∈ Finset.univ.erase (x i), (1 / ((q : ℝ) - 1)) *
              ((if ∀ j : Fin d, j ∉ l → x' j = Function.update x i a j then
                ∏ j ∈ l.toFinset, (if x' j = Function.update x i a j then 0
                  else (1 : ℝ) / ((q : ℝ) - 1)) else 0) * ψ x' y) = 0 := by
            refine Finset.sum_eq_zero (fun a ha => ?_)
            have hne_a : a ≠ x i := (Finset.mem_erase.mp ha).1
            have hnot : ¬ ∀ j : Fin d, j ∉ l → x' j = Function.update x i a j := by
              intro h
              have hxi' := h i hi_not
              simp only [hxi, Function.update_self] at hxi'
              exact hne_a hxi'.symm
            simp [hnot]
          rw [h0, htoF, Finset.prod_insert hi_fin]
          simp [hcond, hxi]
        · have hsingle : ∑ a ∈ Finset.univ.erase (x i), (1 / ((q : ℝ) - 1)) *
              ((if ∀ j : Fin d, j ∉ l → x' j = Function.update x i a j then
                ∏ j ∈ l.toFinset, (if x' j = Function.update x i a j then 0
                  else (1 : ℝ) / ((q : ℝ) - 1)) else 0) * ψ x' y) =
              (1 / ((q : ℝ) - 1)) * ((∏ j ∈ l.toFinset,
                (if x' j = x j then 0 else (1 : ℝ) / ((q : ℝ) - 1))) * ψ x' y) := by
            rw [Finset.sum_eq_single (x' i)]
            · have hall : ∀ j : Fin d, j ∉ l → x' j = Function.update x i (x' i) j :=
                fun j hj => by
                  by_cases hji : j = i
                  · subst hji; simp
                  · simp [hji, hcond j (by simp [List.mem_cons, hji, hj])]
              simp [hall, hprod_eq]
            · intro a ha hne_a
              have hnot : ¬ ∀ j : Fin d, j ∉ l → x' j = Function.update x i a j := by
                intro h
                have hxi' := h i hi_not
                simp only [Function.update_self] at hxi'
                exact hne_a hxi'.symm
              simp [hnot]
            · intro hk
              exfalso; apply hk
              exact Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ _⟩
          rw [hsingle, htoF, Finset.prod_insert hi_fin]
          simp only [hcond, ↓reduceIte, hxi]
          ring
      · have h0 : ∑ a ∈ Finset.univ.erase (x i), (1 / ((q : ℝ) - 1)) *
            ((if ∀ j : Fin d, j ∉ l → x' j = Function.update x i a j then
              ∏ j ∈ l.toFinset, (if x' j = Function.update x i a j then 0
                else (1 : ℝ) / ((q : ℝ) - 1)) else 0) * ψ x' y) = 0 := by
          refine Finset.sum_eq_zero (fun a ha => ?_)
          have hnot : ¬ ∀ j : Fin d, j ∉ l → x' j = Function.update x i a j := by
            intro h
            apply hcond
            intro j hj
            have hjl : j ∉ l := fun h1 => hj (List.mem_cons_of_mem _ h1)
            have hji : j ≠ i := fun h1 => hj (h1 ▸ List.mem_cons_self)
            have := h j hjl
            simpa [hji] using this
          simp [hnot]
        rw [h0]
        simp [hcond]

lemma vecInnerQ_offDiag_eq {q d : ℕ} (hq : 2 ≤ q)
    (φ ψ : (Fin d → Fin q) → Fin q → ℝ) :
    vecInnerQ φ (applyCoordList offDiagCoordOp (List.finRange d) ψ) =
      ∑ x : Fin d → Fin q, ∑ x' : Fin d → Fin q,
        (q : ℝ) ^ (-(d : ℤ)) *
          (∏ j : Fin d, (if x' j = x j then 0 else (1 : ℝ) / ((q : ℝ) - 1))) *
          ∑ y : Fin q, φ x y * ψ x' y := by
  unfold vecInnerQ
  have hk : ∀ x y, applyCoordList offDiagCoordOp (List.finRange d) ψ x y =
      ∑ x' : Fin d → Fin q,
        (∏ j : Fin d, (if x' j = x j then 0 else (1 : ℝ) / ((q : ℝ) - 1))) * ψ x' y := by
    intro x y
    have h1 := offDiagList_kernel hq (List.finRange d) (List.nodup_finRange d) ψ x y
    have hall : ∀ x' : Fin d → Fin q, (∀ j : Fin d, j ∉ List.finRange d → x' j = x j) :=
      fun _ j hj => (hj (List.mem_finRange j)).elim
    have htoF : (List.finRange d).toFinset = Finset.univ := by
      ext j; simp [List.mem_finRange]
    simpa [hall, htoF] using h1
  simp_rw [hk, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => by ring)

private lemma avgCoordList_sum_one_and_const {q d : ℕ} (hq : 0 < q) :
    ∀ (l : List (Fin d)) (φ : (Fin d → Fin q) → Fin q → ℝ),
      (∀ x, ∑ y : Fin q, φ x y = 1) →
      (∀ x, ∑ y : Fin q, applyCoordList avgCoordOp l φ x y = 1) ∧
      (∀ i ∈ l, ∀ x a y,
        applyCoordList avgCoordOp l φ (Function.update x i a) y =
          applyCoordList avgCoordOp l φ x y)
  | [], φ, h1 => ⟨h1, fun _ hi => by simp at hi⟩
  | j :: l, φ, h1 => by
      obtain ⟨ih_sum, ih_const⟩ := avgCoordList_sum_one_and_const hq l φ h1
      have hqR : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
      have hsum : ∀ x, ∑ y : Fin q, applyCoordList avgCoordOp (j :: l) φ x y = 1 := by
        intro x
        dsimp only [applyCoordList, avgCoordOp]
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hpt : ∀ a : Fin q,
            ∑ y : Fin q, applyCoordList avgCoordOp l φ (Function.update x j a) y = 1 :=
          fun a => ih_sum _
        rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
        field_simp [hqR]
      have hconst : ∀ i ∈ j :: l, ∀ x a y,
          applyCoordList avgCoordOp (j :: l) φ (Function.update x i a) y =
            applyCoordList avgCoordOp (j :: l) φ x y := by
        intro i hi x a y
        rcases List.mem_cons.mp hi with rfl | hil
        · dsimp only [applyCoordList, avgCoordOp]
          congr 1; refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Function.update_idem]
        · dsimp only [applyCoordList]
          unfold avgCoordOp
          congr 1; refine Finset.sum_congr rfl (fun b _ => ?_)
          by_cases hij : i = j
          · subst hij; rw [Function.update_idem]
          · rw [Function.update_comm hij]
            exact ih_const i hil (Function.update x j b) a y
      exact ⟨hsum, hconst⟩

private lemma eta_ge_mu_and_e0 {q d : ℕ} (hq : 32 ≤ q) {Ξ : Type*} [Fintype Ξ]
    (ξLaw : Ξ → ℝ) (hξ : IsProbDist ξLaw)
    (f : (Fin d → Fin q) → Ξ → Fin q) :
    let Y : (Fin d → Fin q) → Ξ → Fin q → ℝ := fun x s y => if f x s = y then 1 else 0
    let Ybar : (Fin d → Fin q) → Fin q → ℝ := fun x y => ∑ s : Ξ, ξLaw s * Y x s y
    let μ : (Fin d → Fin q) → Fin q → ℝ := anovaComp ∅ Ybar
    let g_coord : Fin d → (Fin d → Fin q) → Fin q → ℝ := fun i => anovaComp {i} Ybar
    let L : (Fin d → Fin q) → Fin q → ℝ := fun x y => μ x y + ∑ i : Fin d, g_coord i x y
    let e_seed : ℝ := 1 - vecNormSqQ Ybar
    let res : ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => 2 ≤ S.card),
      vecNormSqQ (anovaComp S Ybar)
    let e_0 : ℝ := res + e_seed
    let lam : ℝ := 1 / ((q : ℝ) - 1)
    let Uq : (Fin d → Fin q) → Fin q → ℝ := fun _ _ => 1 / (q : ℝ)
    let η : ℝ := ∑ x : Fin d → Fin q, ∑ x' : Fin d → Fin q, ∑ s1 : Ξ, ∑ s2 : Ξ,
      (q : ℝ) ^ (-(d : ℤ)) * (∏ i : Fin d, if x' i = x i then 0 else lam) *
        ξLaw s1 * ξLaw s2 * (if f x s1 = f x' s2 then (1 : ℝ) else 0)
    0 ≤ e_seed ∧ 0 ≤ res ∧ 0 ≤ e_0 ∧
    (∀ x y, 0 ≤ μ x y) ∧
    (∀ x, ∑ y : Fin q, μ x y = 1) ∧
    (∀ x₁ x₂ y, μ x₁ y = μ x₂ y) ∧
    (1 + lam) * vecNormSqQ (fun x y => μ x y - Uq x y) + (lam - lam ^ 3) * e_0 ≤ η ∧
    e_0 ≤ 2 * (q : ℝ) * η := by
  intro Y Ybar μ g_coord L e_seed res e_0 lam Uq η
  have hq0 : 0 < q := by omega
  have hq2 : 2 ≤ q := by omega
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq0
  have hlam_pos : 0 < lam := by
    dsimp [lam]; exact one_div_pos.mpr (by exact_mod_cast (by omega : 0 < q - 1))
  have hlam_lt1 : lam < 1 := by
    dsimp [lam]; rw [div_lt_one (by exact_mod_cast (by omega : 0 < q - 1))]
    exact_mod_cast (by omega : 2 < q)
  have he_seed_eq : e_seed = (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, ∑ s : Ξ,
      ξLaw s * ∑ y : Fin q, (Y x s y - Ybar x y) ^ 2 := by
    have hY1 : ∀ x s, ∑ y : Fin q, Y x s y ^ 2 = 1 := fun x s => by
      dsimp [Y]
      rw [Finset.sum_eq_single (f x s)]
      · simp
      · intro y _ hne; simp [Ne.symm hne]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    have hsum_y : ∀ x : Fin d → Fin q, ∑ s : Ξ, ξLaw s * ∑ y : Fin q, (Y x s y - Ybar x y) ^ 2 =
        1 - ∑ y : Fin q, Ybar x y ^ 2 := by
      intro x
      have hpt : ∀ s : Ξ, ξLaw s * ∑ y : Fin q, (Y x s y - Ybar x y) ^ 2 =
          ξLaw s * 1 - 2 * ∑ y : Fin q, (ξLaw s * Y x s y) * Ybar x y +
            ξLaw s * ∑ y : Fin q, Ybar x y ^ 2 := by
        intro s
        have h1 : ∑ y : Fin q, (Y x s y - Ybar x y) ^ 2 =
            ∑ y : Fin q, Y x s y ^ 2 - 2 * ∑ y : Fin q, Y x s y * Ybar x y +
              ∑ y : Fin q, Ybar x y ^ 2 := by
          have hqpt : ∀ y, (Y x s y - Ybar x y) ^ 2 =
              Y x s y ^ 2 - 2 * (Y x s y * Ybar x y) + Ybar x y ^ 2 := fun y => by ring
          simp_rw [hqpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [h1, hY1 x s]; ring_nf
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring)
      rw [Finset.sum_congr rfl (fun s _ => hpt s), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hξ.2, one_mul, Finset.sum_comm]
      have hbar_sq : ∑ y : Fin q, ∑ s : Ξ, (ξLaw s * Y x s y) * Ybar x y =
          ∑ y : Fin q, Ybar x y ^ 2 := by
        refine Finset.sum_congr rfl (fun y _ => by
          rw [← Finset.sum_mul]; change Ybar x y * Ybar x y = _; ring)
      rw [← Finset.mul_sum, hbar_sq]
      have h3 : ∑ s : Ξ, ξLaw s * ∑ y : Fin q, Ybar x y ^ 2 = ∑ y : Fin q, Ybar x y ^ 2 := by
        rw [← Finset.sum_mul, hξ.2, one_mul]
      rw [h3]; ring
    simp_rw [hsum_y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    have hq_pow : (q : ℝ) ^ (-(d : ℤ)) * ((q ^ d : ℕ) : ℝ) = 1 := by
      push_cast; rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hq_posR d).ne']
    unfold e_seed vecNormSqQ vecInnerQ
    rw [mul_sub, hq_pow]
  have he_seed_nn : 0 ≤ e_seed := by
    rw [he_seed_eq]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun s _ =>
      mul_nonneg (hξ.1 s) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))))
  have hres_nn : 0 ≤ res := Finset.sum_nonneg (fun _ _ => vecNormSqQ_nonneg _)
  have he0_nn : 0 ≤ e_0 := add_nonneg he_seed_nn hres_nn
  have hμ_eq_avg : μ = applyCoordList avgCoordOp (List.finRange d) Ybar := by
    dsimp [μ, anovaComp]; simp
  have hμ_nn : ∀ x y, 0 ≤ μ x y := by
    rw [hμ_eq_avg]
    have havg_nn : ∀ (l : List (Fin d)) (φ : (Fin d → Fin q) → Fin q → ℝ),
        (∀ x' y', 0 ≤ φ x' y') → ∀ x' y', 0 ≤ applyCoordList avgCoordOp l φ x' y' := by
      intro l
      induction l with
      | nil => intro φ h x' y'; exact h x' y'
      | cons j l ih =>
          intro φ h x' y'
          dsimp [applyCoordList, avgCoordOp]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun a _ => ih φ h _ y'))
    exact havg_nn (List.finRange d) Ybar (fun x y => Finset.sum_nonneg (fun s _ =>
      mul_nonneg (hξ.1 s) (by dsimp [Y]; split_ifs <;> norm_num)))
  have hYbar_sum : ∀ x, ∑ y : Fin q, Ybar x y = 1 := fun x => by
    dsimp [Ybar, Y]
    rw [Finset.sum_comm]
    have hpt : ∀ s : Ξ, ∑ y : Fin q, ξLaw s * (if f x s = y then (1 : ℝ) else 0) = ξLaw s := by
      intro s
      rw [Finset.sum_eq_single (f x s)]
      · simp
      · intro y _ hne; simp [Ne.symm hne]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    rw [Finset.sum_congr rfl (fun s _ => hpt s), hξ.2]
  have hμ_props := avgCoordList_sum_one_and_const hq0 (List.finRange d) Ybar hYbar_sum
  have hμ_sum1 : ∀ x, ∑ y : Fin q, μ x y = 1 := fun x => by
    rw [hμ_eq_avg]; exact hμ_props.1 x
  have hμ_const : ∀ x₁ x₂ y, μ x₁ y = μ x₂ y := by
    have hstep : ∀ (k : ℕ) (hk : k ≤ d) (x₁ x₂ : Fin d → Fin q)
        (hagree : ∀ j : Fin d, k ≤ j.1 → x₁ j = x₂ j) (y : Fin q),
        μ x₁ y = μ x₂ y := by
      intro k
      induction k with
      | zero =>
          intro _ x₁ x₂ hagree y
          have hx : x₁ = x₂ := funext (fun j => hagree j (Nat.zero_le _))
          rw [hx]
      | succ k ih =>
          intro hk x₁ x₂ hagree y
          let j0 : Fin d := ⟨k, by omega⟩
          let x_mid := Function.update x₁ j0 (x₂ j0)
          have h1 : μ x₁ y = μ x_mid y := by
            rw [hμ_eq_avg]
            exact (hμ_props.2 j0 (List.mem_finRange j0) x₁ (x₂ j0) y).symm
          have h2 : μ x_mid y = μ x₂ y := by
            refine ih (by omega) x_mid x₂ (fun j hj => ?_) y
            by_cases hjj : j = j0
            · subst hjj; simp [x_mid]
            · have hgt : k + 1 ≤ j.1 := by
                have hne : j.1 ≠ k := fun h => hjj (Fin.ext h)
                omega
              simp [x_mid, hjj, hagree j hgt]
          exact h1.trans h2
    exact fun x₁ x₂ y => hstep d le_rfl x₁ x₂ (fun j hj => by exfalso; exact (not_lt.mpr hj) j.2) y
  have hη_eq : η = vecInnerQ Ybar (applyCoordList offDiagCoordOp (List.finRange d) Ybar) := by
    rw [vecInnerQ_offDiag_eq hq2 Ybar Ybar]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
    have hprod_y : (∑ y : Fin q, Ybar x y * Ybar x' y) =
        ∑ s1 : Ξ, ∑ s2 : Ξ, ξLaw s1 * ξLaw s2 * (if f x s1 = f x' s2 then (1 : ℝ) else 0) := by
      have hpt : ∀ s1 s2 : Ξ, ξLaw s1 * ξLaw s2 * (if f x s1 = f x' s2 then (1 : ℝ) else 0) =
          ∑ y : Fin q, (ξLaw s1 * Y x s1 y) * (ξLaw s2 * Y x' s2 y) := by
        intro s1 s2
        dsimp [Y]
        by_cases heq : f x s1 = f x' s2
        · simp only [heq, ↓reduceIte, mul_one]
          rw [Finset.sum_eq_single (f x' s2)]
          · simp; ring
          · intro y _ hy; simp [Ne.symm hy]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        · simp only [heq, ↓reduceIte, mul_zero]
          refine Finset.sum_eq_zero (fun y _ => ?_)
          by_cases h1 : f x s1 = y
          · have h2 : f x' s2 ≠ y := fun hh => heq (h1.trans hh.symm)
            simp [h1, h2]
          · simp [h1]
      rw [Finset.sum_comm]
      have hswap : (∑ s2 : Ξ, ∑ s1 : Ξ, ξLaw s1 * ξLaw s2 *
          (if f x s1 = f x' s2 then (1 : ℝ) else 0)) =
          ∑ y : Fin q, (∑ s1 : Ξ, ξLaw s1 * Y x s1 y) * (∑ s2 : Ξ, ξLaw s2 * Y x' s2 y) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun s2 _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun s1 _ => ?_)
        rw [hpt s1 s2]
        refine Finset.sum_congr rfl (fun y _ => by ring)
      rw [hswap]
      rfl
    rw [hprod_y, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s1 _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun s2 _ => by ring))
  have hT_sum : applyCoordList offDiagCoordOp (List.finRange d) Ybar =
      fun x y => ∑ S : Finset (Fin d), (-lam) ^ S.card * anovaComp S Ybar x y := by
    have hsumY : Ybar = fun x y => ∑ S : Finset (Fin d), anovaComp S Ybar x y := by
      ext x y; exact (anova_sum_all Ybar x y).symm
    conv_lhs => rw [hsumY]
    rw [applyCoordList_sum offDiagCoordOp (fun _ => offDiagCoordOp_add)
      (fun _ => offDiagCoordOp_zero) Finset.univ (List.finRange d)]
    ext x y
    refine Finset.sum_congr rfl (fun S _ => ?_)
    exact congrFun (congrFun (offDiagCoordOp_anovaComp hq2 S Ybar) x) y
  have hη_anova : η = ∑ S : Finset (Fin d), (-lam) ^ S.card * vecNormSqQ (anovaComp S Ybar) := by
    rw [hη_eq, hT_sum]
    have hsumY : Ybar = fun x y => ∑ S : Finset (Fin d), anovaComp S Ybar x y := by
      ext x y; exact (anova_sum_all Ybar x y).symm
    conv_lhs => rw [hsumY]
    rw [vecInnerQ_sum_left Finset.univ (fun S => anovaComp S Ybar)]
    refine Finset.sum_congr rfl (fun S₁ _ => ?_)
    rw [vecInnerQ_sum_right Finset.univ (anovaComp S₁ Ybar)
      (fun S₂ x y => (-lam) ^ S₂.card * anovaComp S₂ Ybar x y)]
    rw [Finset.sum_eq_single S₁]
    · rw [vecInnerQ_smul_right]; rfl
    · intro S₂ _ hne
      rw [vecInnerQ_smul_right, anovaComp_orthog hq0 hne.symm Ybar Ybar, mul_zero]
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  -- Split `Finset.univ : Finset (Finset (Fin d))` into `|S| = 0`, `|S| = 1`, `|S| ≥ 2`
  have hsplit_norm : vecNormSqQ Ybar = vecNormSqQ μ +
      (∑ i : Fin d, vecNormSqQ (g_coord i)) + res := by
    rw [vecNormSqQ_anova_decomp hq0 Ybar]
    let S0 : Finset (Finset (Fin d)) := {∅}
    let S1 : Finset (Finset (Fin d)) := Finset.univ.image (fun i : Fin d => ({i} : Finset (Fin d)))
    let S2 : Finset (Finset (Fin d)) := Finset.univ.filter (fun S : Finset (Fin d) => 2 ≤ S.card)
    have hu_eq : (Finset.univ : Finset (Finset (Fin d))) = S0 ∪ (S1 ∪ S2) := by
      ext S
      simp only [S0, S1, S2, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_filter, true_and, true_iff]
      by_cases h0 : S.card = 0
      · left; exact Finset.card_eq_zero.mp h0
      · by_cases h1 : S.card = 1
        · right; left
          obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
          exact ⟨i, hi.symm⟩
        · right; right; omega
    have hd0 : Disjoint S0 (S1 ∪ S2) := by
      rw [Finset.disjoint_left]
      intro S hS0 hS12
      rw [Finset.mem_singleton.mp hS0] at hS12
      simp only [S1, S2, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hS12
      rcases hS12 with ⟨i, hi⟩ | hcard
      · exact Finset.singleton_ne_empty i hi
      · simp at hcard
    have hd12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS1 with ⟨i, _, rfl⟩
      have hc := (Finset.mem_filter.mp hS2).2
      simp at hc
    rw [hu_eq, Finset.sum_union hd0, Finset.sum_union hd12]
    have hs0 : ∑ S ∈ S0, vecNormSqQ (anovaComp S Ybar) = vecNormSqQ μ := by simp [S0, μ]
    have hs1 : ∑ S ∈ S1, vecNormSqQ (anovaComp S Ybar) = ∑ i : Fin d, vecNormSqQ (g_coord i) := by
      dsimp [S1]
      rw [Finset.sum_image (fun i₁ _ i₂ _ h => Finset.singleton_injective h)]
    rw [hs0, hs1, add_assoc]
  have hsplit_eta : η = vecNormSqQ μ - lam * (∑ i : Fin d, vecNormSqQ (g_coord i)) +
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => 2 ≤ S.card),
        (-lam) ^ S.card * vecNormSqQ (anovaComp S Ybar) := by
    rw [hη_anova]
    let S0 : Finset (Finset (Fin d)) := {∅}
    let S1 : Finset (Finset (Fin d)) := Finset.univ.image (fun i : Fin d => ({i} : Finset (Fin d)))
    let S2 : Finset (Finset (Fin d)) := Finset.univ.filter (fun S : Finset (Fin d) => 2 ≤ S.card)
    have hu_eq : (Finset.univ : Finset (Finset (Fin d))) = S0 ∪ (S1 ∪ S2) := by
      ext S
      simp only [S0, S1, S2, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_filter, true_and, true_iff]
      by_cases h0 : S.card = 0
      · left; exact Finset.card_eq_zero.mp h0
      · by_cases h1 : S.card = 1
        · right; left
          obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
          exact ⟨i, hi.symm⟩
        · right; right; omega
    have hd0 : Disjoint S0 (S1 ∪ S2) := by
      rw [Finset.disjoint_left]
      intro S hS0 hS12
      rw [Finset.mem_singleton.mp hS0] at hS12
      simp only [S1, S2, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hS12
      rcases hS12 with ⟨i, hi⟩ | hcard
      · exact Finset.singleton_ne_empty i hi
      · simp at hcard
    have hd12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS1 with ⟨i, _, rfl⟩
      have hc := (Finset.mem_filter.mp hS2).2
      simp at hc
    rw [hu_eq, Finset.sum_union hd0, Finset.sum_union hd12]
    have hs0 : ∑ S ∈ S0, (-lam) ^ S.card * vecNormSqQ (anovaComp S Ybar) = vecNormSqQ μ := by
      simp [S0, μ]
    have hs1 : ∑ S ∈ S1, (-lam) ^ S.card * vecNormSqQ (anovaComp S Ybar) =
        -lam * ∑ i : Fin d, vecNormSqQ (g_coord i) := by
      dsimp [S1]
      rw [Finset.sum_image (fun i₁ _ i₂ _ h => Finset.singleton_injective h), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by simp [g_coord]; ring)
    rw [hs0, hs1]; ring
  have hμ_norm : vecNormSqQ μ = 1 / (q : ℝ) + vecNormSqQ (fun x y => μ x y - Uq x y) := by
    have horth : vecInnerQ Uq (fun x y => μ x y - Uq x y) = 0 := by
      unfold vecInnerQ
      have hpt : ∀ x : Fin d → Fin q, ∑ y : Fin q, Uq x y * (μ x y - Uq x y) = 0 := fun x => by
        dsimp [Uq]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, hμ_sum1 x, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]
        field [hq_posR.ne']
      simp_rw [hpt, Finset.sum_const_zero, mul_zero]
    have hUq_norm : vecNormSqQ Uq = 1 / (q : ℝ) := by
      unfold vecNormSqQ vecInnerQ Uq
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul]
      have hq_pow : (q : ℝ) ^ (-(d : ℤ)) * ((q ^ d : ℕ) : ℝ) = 1 := by
        push_cast; rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hq_posR d).ne']
      calc
        (q : ℝ) ^ (-(d : ℤ)) * (((q ^ d : ℕ) : ℝ) * ((q : ℝ) * (1 / (q : ℝ) * (1 / (q : ℝ))))) =
            ((q : ℝ) ^ (-(d : ℤ)) * ((q ^ d : ℕ) : ℝ)) *
              ((q : ℝ) * (1 / (q : ℝ) * (1 / (q : ℝ)))) := by ring
        _ = 1 * (1 / (q : ℝ)) := by rw [hq_pow]; field_simp [hq_posR.ne']
        _ = 1 / (q : ℝ) := one_mul _
    have hsplit_mu : μ = fun x y => Uq x y + (μ x y - Uq x y) := by ext x y; ring
    unfold vecNormSqQ at hUq_norm ⊢
    conv_lhs => rw [hsplit_mu]
    rw [vecInnerQ_add_left, vecInnerQ_add_right, vecInnerQ_add_right, horth,
      vecInnerQ_symm (fun x y => μ x y - Uq x y) Uq, horth, hUq_norm]
    ring
  have hres_pow : -lam ^ 3 * res ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => 2 ≤ S.card),
      (-lam) ^ S.card * vecNormSqQ (anovaComp S Ybar) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun S hS => ?_)
    have hc2 : 2 ≤ S.card := (Finset.mem_filter.mp hS).2
    refine mul_le_mul_of_nonneg_right ?_ (vecNormSqQ_nonneg _)
    by_cases heven : Even S.card
    · have h0 : 0 ≤ (-lam) ^ S.card := heven.pow_nonneg _
      have hneg : -lam ^ 3 ≤ 0 := by positivity
      linarith
    · have hodd : Odd S.card := Nat.not_even_iff_odd.mp heven
      have hc3 : 3 ≤ S.card := by
        have : S.card ≠ 2 := fun h => heven (h ▸ even_two)
        omega
      rw [hodd.neg_pow]
      have hpow : lam ^ S.card ≤ lam ^ 3 := pow_le_pow_of_le_one hlam_pos.le hlam_lt1.le hc3
      linarith
  have hmain_eta :
      (1 + lam) * vecNormSqQ (fun x y => μ x y - Uq x y) + (lam - lam ^ 3) * e_0 ≤ η := by
    have hW_eq : ∑ i : Fin d, vecNormSqQ (g_coord i) =
        1 - 1 / (q : ℝ) - vecNormSqQ (fun x y => μ x y - Uq x y) - e_0 := by
      unfold e_0 e_seed at *
      linarith [hsplit_norm, hμ_norm]
    have hid : 1 / (q : ℝ) - lam * (1 - 1 / (q : ℝ)) = 0 := by
      dsimp [lam]
      have hqm1 : (q : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
        linarith
      field_simp [hq_posR.ne', hqm1]
      ring
    have hlam3_seed : 0 ≤ lam ^ 3 * e_seed := mul_nonneg (pow_nonneg hlam_pos.le 3) he_seed_nn
    rw [hsplit_eta]
    linarith [hμ_norm, hW_eq, hres_pow, hid, hlam3_seed]
  have he0_eta : e_0 ≤ 2 * (q : ℝ) * η := by
    have hq_ge : (32 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hlam_diff : 1 / (2 * (q : ℝ)) ≤ lam - lam ^ 3 := by
      dsimp [lam]
      have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      rw [div_le_iff₀ (by positivity)]
      have hmul : (lam - lam ^ 3) * (2 * (q : ℝ)) =
          (2 * (q : ℝ) * ((q : ℝ) ^ 2 - 2 * (q : ℝ))) / ((q : ℝ) - 1) ^ 3 := by
        have : (1 / ((q : ℝ) - 1) - (1 / ((q : ℝ) - 1)) ^ 3) * (2 * (q : ℝ)) =
            (2 * (q : ℝ) * (((q : ℝ) - 1) ^ 2 - 1)) / ((q : ℝ) - 1) ^ 3 := by
          field [hqm1.ne']
        linarith [show ((q : ℝ) - 1) ^ 2 - 1 = (q : ℝ) ^ 2 - 2 * (q : ℝ) from by ring]
      -- Direct polynomial clearing: `(q - 1)^3 ≤ 2 * q * (q^2 - 2q)`
      have hpoly : ((q : ℝ) - 1) ^ 3 ≤ 2 * (q : ℝ) * ((q : ℝ) ^ 2 - 2 * (q : ℝ)) := by nlinarith
      have hnum : (1 / ((q : ℝ) - 1) - (1 / ((q : ℝ) - 1)) ^ 3) * (2 * (q : ℝ)) =
          (2 * (q : ℝ) * ((q : ℝ) ^ 2 - 2 * (q : ℝ))) / ((q : ℝ) - 1) ^ 3 := by
        field [hqm1.ne']
      have hdiv : 1 ≤ (2 * (q : ℝ) * ((q : ℝ) ^ 2 - 2 * (q : ℝ))) / ((q : ℝ) - 1) ^ 3 :=
        (one_le_div (pow_pos hqm1 3)).mpr hpoly
      have heq_goal : (1 : ℝ) ≤ (1 / ((q : ℝ) - 1) - (1 / ((q : ℝ) - 1)) ^ 3) * (2 * (q : ℝ)) := by
        linarith
      linarith
    have hmu_nn : 0 ≤ (1 + lam) * vecNormSqQ (fun x y => μ x y - Uq x y) :=
      mul_nonneg (by linarith) (vecNormSqQ_nonneg _)
    have hstep1 : e_0 / (2 * (q : ℝ)) ≤ η := by
      have hm := mul_le_mul_of_nonneg_right hlam_diff he0_nn
      linarith
    rw [div_le_iff₀ (by positivity)] at hstep1
    linarith
  exact ⟨he_seed_nn, hres_nn, he0_nn, hμ_nn, hμ_sum1, hμ_const, hmain_eta, he0_eta⟩

lemma anovaComp_const_outside {q d : ℕ} (hq : 0 < q) :
    ∀ (l : List (Fin d)) (S : Finset (Fin d)) (φ : (Fin d → Fin q) → Fin q → ℝ)
      (i : Fin d) (hi_l : i ∈ l) (hi_S : i ∉ S) (x : Fin d → Fin q) (a : Fin q) (y : Fin q),
      applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j) l φ
        (Function.update x i a) y =
      applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j) l φ x y
  | [], _, _, i, hi, _, _, _, _ => by simp at hi
  | j :: l, S, φ, i, hi_l, hi_S, x, a, y => by
      rcases List.mem_cons.mp hi_l with rfl | hil
      · dsimp only [applyCoordList]
        simp only [hi_S, ↓reduceIte]
        unfold avgCoordOp
        congr 1; refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [Function.update_idem]
      · dsimp only [applyCoordList]
        have hih : ∀ x' y',
            applyCoordList (fun k => if k ∈ S then diffCoordOp k else avgCoordOp k) l φ
              (Function.update x' i a) y' =
            applyCoordList (fun k => if k ∈ S then diffCoordOp k else avgCoordOp k) l φ x' y' :=
          fun x' y' => anovaComp_const_outside hq l S φ i hil hi_S x' a y'
        have havg_upd : ∀ x' y',
            avgCoordOp j (applyCoordList (fun k => if k ∈ S then diffCoordOp k else avgCoordOp k)
              l φ) (Function.update x' i a) y' =
            avgCoordOp j (applyCoordList (fun k => if k ∈ S then diffCoordOp k else avgCoordOp k)
              l φ) x' y' := by
          intro x' y'
          unfold avgCoordOp
          congr 1; refine Finset.sum_congr rfl (fun b _ => ?_)
          by_cases hij : i = j
          · subst hij; rw [Function.update_idem]
          · rw [Function.update_comm hij]; exact hih _ y'
        by_cases hj : j ∈ S
        · simp only [hj, ↓reduceIte]
          unfold diffCoordOp
          rw [hih x y, havg_upd x y]
        · simp only [hj, ↓reduceIte]
          exact havg_upd x y

private lemma g_coord_depends_only_on_i {q d : ℕ} (hq : 0 < q) (i : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) {x₁ x₂ : Fin d → Fin q} (hagree : x₁ i = x₂ i)
    (y : Fin q) :
    anovaComp {i} φ x₁ y = anovaComp {i} φ x₂ y := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ d) (z₁ z₂ : Fin d → Fin q)
      (hz : z₁ i = z₂ i) (hrest : ∀ j : Fin d, k ≤ j.1 → z₁ j = z₂ j),
      anovaComp {i} φ z₁ y = anovaComp {i} φ z₂ y := by
    intro k
    induction k with
    | zero =>
        intro _ z₁ z₂ _ hrest
        have hz : z₁ = z₂ := funext (fun j => hrest j (Nat.zero_le _))
        rw [hz]
    | succ k ih =>
        intro hk z₁ z₂ hz hrest
        let j0 : Fin d := ⟨k, by omega⟩
        by_cases hj : j0 = i
        · refine ih (by omega) z₁ z₂ hz (fun j hjk => ?_)
          by_cases hjj : j = j0
          · rw [hjj, hj, hz]
          · have hgt : k + 1 ≤ j.1 := by have hne : j.1 ≠ k := fun h => hjj (Fin.ext h); omega
            exact hrest j hgt
        · let z_mid := Function.update z₁ j0 (z₂ j0)
          have h1 : anovaComp {i} φ z₁ y = anovaComp {i} φ z_mid y := by
            unfold anovaComp
            have hnot : j0 ∉ ({i} : Finset (Fin d)) := by simp [hj]
            exact (anovaComp_const_outside hq (List.finRange d) {i} φ j0
              (List.mem_finRange j0) hnot z₁ (z₂ j0) y).symm
          have h2 : anovaComp {i} φ z_mid y = anovaComp {i} φ z₂ y := by
            refine ih (by omega) z_mid z₂ ?_ (fun j hjk => ?_)
            · simp [z_mid, Ne.symm hj, hz]
            · by_cases hjj : j = j0
              · subst hjj; simp [z_mid]
              · have hgt : k + 1 ≤ j.1 := by have hne : j.1 ≠ k := fun h => hjj (Fin.ext h); omega
                simp [z_mid, hjj, hrest j hgt]
          exact h1.trans h2
  exact hstep d le_rfl x₁ x₂ hagree (fun j hj => by exfalso; exact (not_lt.mpr hj) j.2)

private lemma coord_proj_eq_anova_sum {q d : ℕ} (hq : 0 < q) :
    ∀ (l : List (Fin d)) (hl : l.Nodup) (S : Finset (Fin d))
      (φ : (Fin d → Fin q) → Fin q → ℝ) (x : Fin d → Fin q) (y : Fin q),
      ∑ T ∈ (l.toFinset ∩ S).powerset,
        applyCoordList (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j) l φ x y =
      applyCoordList (fun j => if j ∈ S then id else avgCoordOp j) l φ x y
  | [], _, _, _, _, _ => by simp [applyCoordList]
  | i :: l, hl, S, φ, x, y => by
      have hi_not : i ∉ l := (List.nodup_cons.mp hl).1
      have hl' : l.Nodup := (List.nodup_cons.mp hl).2
      have hi_fin : i ∉ l.toFinset := by simpa using hi_not
      by_cases hiS : i ∈ S
      · have htoF : (i :: l).toFinset ∩ S = insert i (l.toFinset ∩ S) := by
          ext k; simp [List.mem_cons, hiS]; tauto
        have hi_inter : i ∉ l.toFinset ∩ S := fun h => hi_fin (Finset.mem_inter.mp h).1
        rw [htoF, Finset.powerset_insert]
        have hdisj : Disjoint (l.toFinset ∩ S).powerset
            (Finset.image (insert i) (l.toFinset ∩ S).powerset) := by
          rw [Finset.disjoint_left]
          intro T hT1 hT2
          rcases Finset.mem_image.mp hT2 with ⟨U, _, rfl⟩
          exact hi_inter (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self i U))
        rw [Finset.sum_union hdisj]
        have h1 : ∑ T ∈ (l.toFinset ∩ S).powerset,
            applyCoordList (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j)
              (i :: l) φ x y =
            avgCoordOp i (fun x' y' => ∑ T ∈ (l.toFinset ∩ S).powerset,
              applyCoordList (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j)
                l φ x' y') x y := by
          have hpt : ∀ T ∈ (l.toFinset ∩ S).powerset,
              applyCoordList (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j)
                (i :: l) φ x y =
              avgCoordOp i (applyCoordList
                (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j) l φ) x y := by
            intro T hT
            have hnotT : i ∉ T := fun h => hi_inter (Finset.mem_powerset.mp hT h)
            simp [applyCoordList, hnotT]
          rw [Finset.sum_congr rfl hpt]
          exact (congrFun (congrFun (applyCoordList_sum (fun _ => avgCoordOp i)
            (fun _ => avgCoordOp_add i) (fun _ => avgCoordOp_zero i) (l.toFinset ∩ S).powerset [i]
            (fun T => applyCoordList
              (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j) l φ)) x) y).symm
        have h2 : ∑ T ∈ Finset.image (insert i) (l.toFinset ∩ S).powerset,
            applyCoordList (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j)
              (i :: l) φ x y =
            diffCoordOp i (fun x' y' => ∑ T ∈ (l.toFinset ∩ S).powerset,
              applyCoordList (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j)
                l φ x' y') x y := by
          rw [Finset.sum_image (fun T1 hT1 T2 hT2 heq => by
            have h1n : i ∉ T1 := fun h => hi_inter (Finset.mem_powerset.mp hT1 h)
            have h2n : i ∉ T2 := fun h => hi_inter (Finset.mem_powerset.mp hT2 h)
            ext a
            have ha := Finset.ext_iff.mp heq a
            by_cases hai : a = i
            · subst hai; tauto
            · simpa [Finset.mem_insert, hai] using ha)]
          have hpt : ∀ T ∈ (l.toFinset ∩ S).powerset,
              applyCoordList (fun j => if j ∈ insert i T then diffCoordOp j else avgCoordOp j)
                (i :: l) φ x y =
              diffCoordOp i (applyCoordList
                (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j) l φ) x y := by
            intro T _
            have hsame : applyCoordList
                (fun j => if j ∈ insert i T then diffCoordOp j else avgCoordOp j) l φ =
                applyCoordList (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j) l φ := by
              have hin : ∀ (l0 : List (Fin d)), (∀ j ∈ l0, j ≠ i) →
                  applyCoordList
                    (fun j => if j ∈ insert i T then diffCoordOp j else avgCoordOp j) l0 φ =
                  applyCoordList
                    (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j) l0 φ := by
                intro l0 hl0
                induction l0 with
                | nil => rfl
                | cons k l0' ih0 =>
                    dsimp only [applyCoordList]
                    have hne : k ≠ i := hl0 k List.mem_cons_self
                    rw [ih0 (fun j hj => hl0 j (List.mem_cons_of_mem _ hj))]
                    simp [Finset.mem_insert, hne]
              exact hin l (fun j hj heq => hi_not (heq ▸ hj))
            dsimp only [applyCoordList]
            simp only [Finset.mem_insert_self, ↓reduceIte]
            rw [hsame]
          rw [Finset.sum_congr rfl hpt]
          exact (congrFun (congrFun (applyCoordList_sum (fun _ => diffCoordOp i)
            (fun _ => diffCoordOp_add i) (fun _ => diffCoordOp_zero i)
            (l.toFinset ∩ S).powerset [i]
            (fun T => applyCoordList
              (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j) l φ)) x) y).symm
        have hih : (fun x' y' => ∑ T ∈ (l.toFinset ∩ S).powerset,
            applyCoordList (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j)
              l φ x' y') =
            applyCoordList (fun j => if j ∈ S then id else avgCoordOp j) l φ := by
          ext x' y'; exact coord_proj_eq_anova_sum hq l hl' S φ x' y'
        rw [h1, h2, hih]
        dsimp only [applyCoordList]
        simp only [hiS, ↓reduceIte, id_eq]
        unfold diffCoordOp
        ring
      · have htoF : (i :: l).toFinset ∩ S = l.toFinset ∩ S := by
          ext k
          simp only [List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hkl, hkS⟩
            · exact (hiS hkS).elim
            · exact ⟨hkl, hkS⟩
          · rintro ⟨hkl, hkS⟩
            exact ⟨Or.inr hkl, hkS⟩
        rw [htoF]
        have h1 : ∑ T ∈ (l.toFinset ∩ S).powerset,
            applyCoordList (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j)
              (i :: l) φ x y =
            avgCoordOp i (fun x' y' => ∑ T ∈ (l.toFinset ∩ S).powerset,
              applyCoordList (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j)
                l φ x' y') x y := by
          have hpt' : ∀ T ∈ (l.toFinset ∩ S).powerset,
              applyCoordList (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j)
                (i :: l) φ x y =
              avgCoordOp i (applyCoordList
                (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j) l φ) x y := by
            intro T hT
            have hnotT : i ∉ T := fun h =>
              hiS (Finset.mem_inter.mp (Finset.mem_powerset.mp hT h)).2
            simp [applyCoordList, hnotT]
          rw [Finset.sum_congr rfl hpt']
          exact (congrFun (congrFun (applyCoordList_sum (fun _ => avgCoordOp i)
            (fun _ => avgCoordOp_add i) (fun _ => avgCoordOp_zero i) (l.toFinset ∩ S).powerset [i]
            (fun T => applyCoordList
              (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j) l φ)) x) y).symm
        have hih : (fun x' y' => ∑ T ∈ (l.toFinset ∩ S).powerset,
            applyCoordList (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j)
              l φ x' y') =
            applyCoordList (fun j => if j ∈ S then id else avgCoordOp j) l φ := by
          ext x' y'; exact coord_proj_eq_anova_sum hq l hl' S φ x' y'
        rw [h1, hih]
        dsimp only [applyCoordList]
        simp only [hiS, ↓reduceIte]

private lemma sum_merge_eq_avgComplList {q d : ℕ} (hq : 0 < q) :
    ∀ (l : List (Fin d)) (hl : l.Nodup) (S : Finset (Fin d))
      (φ : (Fin d → Fin q) → Fin q → ℝ) (x x' : Fin d → Fin q) (y : Fin q),
      (∑ z : Fin d → Fin q,
        φ (fun j => if j ∈ l ∧ j ∈ S then z j else x j) y) =
      (q : ℝ) ^ d *
        applyCoordList (fun j => if j ∈ S then avgCoordOp j else id) l φ x y
  | [], _, S, φ, x, _, y => by
      have hconst : ∀ z : Fin d → Fin q,
          φ (fun j => if j ∈ ([] : List (Fin d)) ∧ j ∈ S then z j else x j) y = φ x y := by
        intro z; congr 1; ext j; simp
      rw [Finset.sum_congr rfl (fun z _ => hconst z), Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      simp [applyCoordList]
  | i :: l, hl, S, φ, x, x', y => by
      have hi_not : i ∉ l := (List.nodup_cons.mp hl).1
      have hl' : l.Nodup := (List.nodup_cons.mp hl).2
      have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      by_cases hiS : i ∈ S
      · have hupd := sum_update_equiv (q := q) (d := d) i
          (fun z => φ (fun j => if j ∈ i :: l ∧ j ∈ S then z j else x j) y)
        have hpt_upd : ∀ z : Fin d → Fin q, ∀ a : Fin q,
            φ (fun j => if j ∈ i :: l ∧ j ∈ S then (Function.update z i a) j else x j) y =
            φ (fun j => if j ∈ l ∧ j ∈ S then z j else (Function.update x i a) j) y := by
          intro z a
          congr 1; ext j
          by_cases hj : j = i
          · subst hj; simp [hiS, hi_not]
          · simp [hj, List.mem_cons]
        have hsum_a : (∑ z : Fin d → Fin q, ∑ a : Fin q,
            φ (fun j => if j ∈ i :: l ∧ j ∈ S then (Function.update z i a) j else x j) y) =
            (q : ℝ) * ((q : ℝ) ^ d *
              applyCoordList (fun j => if j ∈ S then avgCoordOp j else id) (i :: l) φ x y) := by
          rw [Finset.sum_comm]
          have hinner : ∀ a : Fin q, (∑ z : Fin d → Fin q,
              φ (fun j => if j ∈ i :: l ∧ j ∈ S then (Function.update z i a) j else x j) y) =
              (q : ℝ) ^ d *
                applyCoordList (fun j => if j ∈ S then avgCoordOp j else id) l φ
                  (Function.update x i a) y := fun a => by
            rw [Finset.sum_congr rfl (fun z _ => hpt_upd z a)]
            exact sum_merge_eq_avgComplList hq l hl' S φ (Function.update x i a) x' y
          rw [Finset.sum_congr rfl (fun a _ => hinner a), ← Finset.mul_sum]
          dsimp only [applyCoordList]
          simp only [hiS, ↓reduceIte]
          unfold avgCoordOp
          ring
        have hmul_eq : (q : ℝ) * ∑ z : Fin d → Fin q,
            φ (fun j => if j ∈ i :: l ∧ j ∈ S then z j else x j) y =
            (q : ℝ) * ((q : ℝ) ^ d *
              applyCoordList (fun j => if j ∈ S then avgCoordOp j else id) (i :: l) φ x y) := by
          rw [← hsum_a]
          exact hupd.symm
        exact mul_left_cancel₀ hqR_pos.ne' hmul_eq
      · have hsame : ∀ z : Fin d → Fin q,
            φ (fun j => if j ∈ i :: l ∧ j ∈ S then z j else x j) y =
            φ (fun j => if j ∈ l ∧ j ∈ S then z j else x j) y := fun z => by
          congr 1; ext j
          by_cases hj : j = i
          · subst hj; simp [hiS, hi_not]
          · simp [hj, List.mem_cons]
        rw [Finset.sum_congr rfl (fun z _ => hsame z),
          sum_merge_eq_avgComplList hq l hl' S φ x x' y]
        dsimp only [applyCoordList]
        simp [hiS]

def splitCoordEquiv (q : ℕ) {d : ℕ} (S : Finset (Fin d)) :
    (Fin d → Fin q) ≃ ((i : { i : Fin d // i ∈ S }) → Fin q) ×
      ((j : { j : Fin d // j ∉ S }) → Fin q) where
  toFun x := (fun i => x i.1, fun j => x j.1)
  invFun ab i := if h : i ∈ S then ab.1 ⟨i, h⟩ else ab.2 ⟨i, h⟩
  left_inv x := by ext i; by_cases h : i ∈ S <;> simp [h]
  right_inv ab := by
    ext i
    · simp [i.2]
    · simp [i.2]

private lemma rect_WS_WT_le_272 {q d : ℕ} (hq : 32 ≤ q) {Ξ : Type*} [Fintype Ξ]
    (ξLaw : Ξ → ℝ) (hξ : IsProbDist ξLaw) (f : (Fin d → Fin q) → Ξ → Fin q)
    (S : Finset (Fin d)) :
    let Y : (Fin d → Fin q) → Ξ → Fin q → ℝ := fun x s y => if f x s = y then 1 else 0
    let Ybar : (Fin d → Fin q) → Fin q → ℝ := fun x y => ∑ s : Ξ, ξLaw s * Y x s y
    let g_coord : Fin d → (Fin d → Fin q) → Fin q → ℝ := fun i => anovaComp {i} Ybar
    let e_seed : ℝ := 1 - vecNormSqQ Ybar
    let res : ℝ := ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin d) => 2 ≤ U.card),
      vecNormSqQ (anovaComp U Ybar)
    let e_0 : ℝ := res + e_seed
    let W_S : ℝ := ∑ i ∈ S, vecNormSqQ (g_coord i)
    let W_T : ℝ := ∑ i ∈ Sᶜ, vecNormSqQ (g_coord i)
    W_S * W_T ≤ 272 * e_0 := by
  intro Y Ybar g_coord e_seed res e_0 W_S W_T
  have hq0 : 0 < q := by omega
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq0
  have hη_props := eta_ge_mu_and_e0 hq ξLaw hξ f
  dsimp only at hη_props
  have he_seed_nn : 0 ≤ e_seed := hη_props.1
  have he0_nn : 0 ≤ e_0 := hη_props.2.2.1
  have hW_S_nn : 0 ≤ W_S := Finset.sum_nonneg (fun _ _ => vecNormSqQ_nonneg _)
  have hW_T_nn : 0 ≤ W_T := Finset.sum_nonneg (fun _ _ => vecNormSqQ_nonneg _)
  have hW_tot_le1 : W_S + W_T ≤ 1 := by
    have hsplit_norm : vecNormSqQ Ybar = vecNormSqQ (anovaComp ∅ Ybar) +
        (∑ i : Fin d, vecNormSqQ (g_coord i)) + res := by
      rw [vecNormSqQ_anova_decomp hq0 Ybar]
      let U0 : Finset (Finset (Fin d)) := {∅}
      let U1 : Finset (Finset (Fin d)) :=
        Finset.univ.image (fun i : Fin d => ({i} : Finset (Fin d)))
      let U2 : Finset (Finset (Fin d)) := Finset.univ.filter (fun U : Finset (Fin d) => 2 ≤ U.card)
      have hu_eq : (Finset.univ : Finset (Finset (Fin d))) = U0 ∪ (U1 ∪ U2) := by
        ext U
        simp only [U0, U1, U2, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_filter, true_and, true_iff]
        by_cases h0 : U.card = 0
        · left; exact Finset.card_eq_zero.mp h0
        · by_cases h1 : U.card = 1
          · right; left; obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1; exact ⟨i, hi.symm⟩
          · right; right; omega
      have hd0 : Disjoint U0 (U1 ∪ U2) := by
        rw [Finset.disjoint_left]; intro U h0 h12
        rw [Finset.mem_singleton.mp h0] at h12
        simp only [U1, U2, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at h12
        rcases h12 with ⟨i, hi⟩ | hc
        · exact Finset.singleton_ne_empty i hi
        · simp at hc
      have hd12 : Disjoint U1 U2 := by
        rw [Finset.disjoint_left]; intro U h1 h2
        rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
        have hc := (Finset.mem_filter.mp h2).2; simp at hc
      rw [hu_eq, Finset.sum_union hd0, Finset.sum_union hd12]
      have hs0 : ∑ U ∈ U0, vecNormSqQ (anovaComp U Ybar) = vecNormSqQ (anovaComp ∅ Ybar) := by
        simp [U0]
      have hs1 : ∑ U ∈ U1, vecNormSqQ (anovaComp U Ybar) = ∑ i : Fin d, vecNormSqQ (g_coord i) := by
        dsimp [U1]; rw [Finset.sum_image (fun i₁ _ i₂ _ h => Finset.singleton_injective h)]
      rw [hs0, hs1, add_assoc]
    have hST_eq : W_S + W_T = ∑ i : Fin d, vecNormSqQ (g_coord i) :=
      Finset.sum_add_sum_compl S (fun i => vecNormSqQ (g_coord i))
    have h1 : vecNormSqQ Ybar ≤ 1 := by unfold e_seed at he_seed_nn; linarith
    linarith [vecNormSqQ_nonneg (anovaComp ∅ Ybar), hη_props.2.1]
  have hW_S_le1 : W_S ≤ 1 := by linarith
  have hW_T_le1 : W_T ≤ 1 := by linarith
  -- Rectangle corners on `(Fin d → Fin q) × (Fin d → Fin q)`
  let merge : Finset (Fin d) → (Fin d → Fin q) → (Fin d → Fin q) → (Fin d → Fin q) :=
    fun U A B i => if i ∈ U then A i else B i
  let μ : (Fin d → Fin q) → Fin q → ℝ := anovaComp ∅ Ybar
  let L : (Fin d → Fin q) → Fin q → ℝ := fun x y => μ x y + ∑ i : Fin d, g_coord i x y
  have hL_norm : (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, ∑ y : Fin q,
      (L x y - Ybar x y) ^ 2 = res := by
    have hsub_eq : (fun x y => Ybar x y - L x y) = fun x y =>
        ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin d) => 2 ≤ U.card), anovaComp U Ybar x y := by
      ext x y
      have htot := anova_sum_all Ybar x y
      let U0 : Finset (Finset (Fin d)) := {∅}
      let U1 : Finset (Finset (Fin d)) :=
        Finset.univ.image (fun i : Fin d => ({i} : Finset (Fin d)))
      let U2 : Finset (Finset (Fin d)) := Finset.univ.filter (fun U : Finset (Fin d) => 2 ≤ U.card)
      have hu_eq : (Finset.univ : Finset (Finset (Fin d))) = U0 ∪ (U1 ∪ U2) := by
        ext U
        simp only [U0, U1, U2, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_filter, true_and, true_iff]
        by_cases h0 : U.card = 0
        · left; exact Finset.card_eq_zero.mp h0
        · by_cases h1 : U.card = 1
          · right; left; obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1; exact ⟨i, hi.symm⟩
          · right; right; omega
      have hd0 : Disjoint U0 (U1 ∪ U2) := by
        rw [Finset.disjoint_left]; intro U h0 h12
        rw [Finset.mem_singleton.mp h0] at h12
        simp only [U1, U2, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at h12
        rcases h12 with ⟨i, hi⟩ | hc
        · exact Finset.singleton_ne_empty i hi
        · simp at hc
      have hd12 : Disjoint U1 U2 := by
        rw [Finset.disjoint_left]; intro U h1 h2
        rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
        have hc := (Finset.mem_filter.mp h2).2; simp at hc
      rw [← htot, hu_eq, Finset.sum_union hd0, Finset.sum_union hd12]
      have hs0 : ∑ U ∈ U0, anovaComp U Ybar x y = μ x y := by simp [U0, μ]
      have hs1 : ∑ U ∈ U1, anovaComp U Ybar x y = ∑ i : Fin d, g_coord i x y := by
        dsimp [U1]; rw [Finset.sum_image (fun i₁ _ i₂ _ h => Finset.singleton_injective h)]
      rw [hs0, hs1]; dsimp [L]; ring
    have hnorm : vecNormSqQ (fun x y => L x y - Ybar x y) = res := by
      have hsq : ∀ x y, (L x y - Ybar x y) ^ 2 = (Ybar x y - L x y) ^ 2 := fun x y => by ring
      have heq_n : vecNormSqQ (fun x y => L x y - Ybar x y) =
          vecNormSqQ (fun x y => Ybar x y - L x y) := by
        unfold vecNormSqQ vecInnerQ
        congr 1; refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))
      rw [heq_n, hsub_eq]
      exact vecNormSqQ_sum_orthog _ (fun U => anovaComp U Ybar)
        (fun U₁ _ U₂ _ hne => anovaComp_orthog hq0 hne Ybar Ybar)
    unfold vecNormSqQ vecInnerQ at hnorm
    simpa [sq] using hnorm
  have hYL_err : (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, ∑ s : Ξ,
      ξLaw s * ∑ y : Fin q, (Y x s y - L x y) ^ 2 = e_0 := by
    have hsum_y : ∀ x : Fin d → Fin q, ∑ s : Ξ, ξLaw s * ∑ y : Fin q, (Y x s y - L x y) ^ 2 =
        (∑ s : Ξ, ξLaw s * ∑ y : Fin q, (Y x s y - Ybar x y) ^ 2) +
        ∑ y : Fin q, (L x y - Ybar x y) ^ 2 := by
      intro x
      have hpt : ∀ s : Ξ, ξLaw s * ∑ y : Fin q, (Y x s y - L x y) ^ 2 =
          ξLaw s * ∑ y : Fin q, (Y x s y - Ybar x y) ^ 2 +
          2 * ∑ y : Fin q, (ξLaw s * (Y x s y - Ybar x y)) * (Ybar x y - L x y) +
          ξLaw s * ∑ y : Fin q, (Ybar x y - L x y) ^ 2 := by
        intro s
        have hin : ∀ y : Fin q, (Y x s y - L x y) ^ 2 =
            (Y x s y - Ybar x y) ^ 2 + 2 * (Y x s y - Ybar x y) * (Ybar x y - L x y) +
              (Ybar x y - L x y) ^ 2 := fun y => by ring
        simp_rw [hin, Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
        ring_nf
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring)
      rw [Finset.sum_congr rfl (fun s _ => hpt s), Finset.sum_add_distrib, Finset.sum_add_distrib]
      have h0 :
          ∑ s : Ξ, 2 * ∑ y : Fin q, (ξLaw s * (Y x s y - Ybar x y)) * (Ybar x y - L x y) = 0 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hin :
            ∀ y : Fin q, ∑ s : Ξ, (ξLaw s * (Y x s y - Ybar x y)) * (Ybar x y - L x y) = 0 := by
          intro y
          rw [← Finset.sum_mul]
          have hbar0 : ∑ s : Ξ, ξLaw s * (Y x s y - Ybar x y) = 0 := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hξ.2, mul_one]
            change Ybar x y - Ybar x y = 0; ring
          rw [hbar0, zero_mul]
        rw [Finset.sum_congr rfl (fun y _ => hin y), Finset.sum_const_zero, mul_zero]
      have hL2 : ∑ s : Ξ, ξLaw s * ∑ y : Fin q, (Ybar x y - L x y) ^ 2 =
          ∑ y : Fin q, (L x y - Ybar x y) ^ 2 := by
        rw [← Finset.sum_mul, hξ.2, one_mul]
        refine Finset.sum_congr rfl (fun y _ => by ring)
      rw [h0, add_zero, hL2]
    simp_rw [hsum_y, Finset.sum_add_distrib, mul_add]
    have he_seed_eq : (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, ∑ s : Ξ,
        ξLaw s * ∑ y : Fin q, (Y x s y - Ybar x y) ^ 2 = e_seed := by
      -- Prove directly via `1 - vecNormSqQ Ybar`
      have hY1 : ∀ x s, ∑ y : Fin q, Y x s y ^ 2 = 1 := fun x s => by
        dsimp [Y]; rw [Finset.sum_eq_single (f x s)]; · simp
        · intro y _ hne; simp [Ne.symm hne]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      have hyx : ∀ x : Fin d → Fin q, ∑ s : Ξ, ξLaw s * ∑ y : Fin q, (Y x s y - Ybar x y) ^ 2 =
          1 - ∑ y : Fin q, Ybar x y ^ 2 := by
        intro x
        have hpt : ∀ s : Ξ, ξLaw s * ∑ y : Fin q, (Y x s y - Ybar x y) ^ 2 =
            ξLaw s * 1 - 2 * ∑ y : Fin q, (ξLaw s * Y x s y) * Ybar x y +
              ξLaw s * ∑ y : Fin q, Ybar x y ^ 2 := by
          intro s
          have h1 : ∑ y : Fin q, (Y x s y - Ybar x y) ^ 2 =
              ∑ y : Fin q, Y x s y ^ 2 - 2 * ∑ y : Fin q, Y x s y * Ybar x y +
                ∑ y : Fin q, Ybar x y ^ 2 := by
            have hqpt : ∀ y, (Y x s y - Ybar x y) ^ 2 =
                Y x s y ^ 2 - 2 * (Y x s y * Ybar x y) + Ybar x y ^ 2 := fun y => by ring
            simp_rw [hqpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [h1, hY1 x s]; ring_nf
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring)
        rw [Finset.sum_congr rfl (fun s _ => hpt s), Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, hξ.2, one_mul, Finset.sum_comm]
        have hbar_sq : ∑ y : Fin q, ∑ s : Ξ, (ξLaw s * Y x s y) * Ybar x y =
            ∑ y : Fin q, Ybar x y ^ 2 := by
          refine Finset.sum_congr rfl (fun y _ => by
            rw [← Finset.sum_mul]; change Ybar x y * Ybar x y = _; ring)
        rw [← Finset.mul_sum, hbar_sq]
        have h3 : ∑ s : Ξ, ξLaw s * ∑ y : Fin q, Ybar x y ^ 2 = ∑ y : Fin q, Ybar x y ^ 2 := by
          rw [← Finset.sum_mul, hξ.2, one_mul]
        rw [h3]; ring
      simp_rw [hyx, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      have hq_pow : (q : ℝ) ^ (-(d : ℤ)) * ((q ^ d : ℕ) : ℝ) = 1 := by
        push_cast; rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hq_posR d).ne']
      unfold e_seed vecNormSqQ vecInnerQ
      rw [mul_sub, hq_pow]
    rw [he_seed_eq, hL_norm]
    dsimp [e_0]; ring
  -- Measure helper on `Ω := (Fin d → Fin q) × (Fin d → Fin q) × Ξ × Ξ × Ξ × Ξ`
  let wFull : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ) → ℝ := fun p =>
    (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * ξLaw p.2.1 * ξLaw p.2.2.1 *
      ξLaw p.2.2.2.1 * ξLaw p.2.2.2.2
  have hwFull_prob : IsProbDist wFull := by
    refine ⟨fun p => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (hξ.1 _)) (hξ.1 _)) (hξ.1 _)) (hξ.1 _), ?_⟩
    dsimp [wFull]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hξ.2, mul_one]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]
    have hq_pow : (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * (((q ^ d : ℕ) : ℝ) * ((q ^ d : ℕ) : ℝ)) = 1 := by
      push_cast; rw [sub_eq_add_neg, zpow_add₀ hq_posR.ne', zpow_neg, zpow_natCast]
      field_simp [(pow_pos hq_posR d).ne']
    nlinarith [hq_pow]
  -- Corner points for `p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ)`
  let z00 : ((Fin d → Fin q) × (Fin d → Fin q)) → (Fin d → Fin q) := fun xx => xx.1
  let z10 : ((Fin d → Fin q) × (Fin d → Fin q)) → (Fin d → Fin q) := fun xx => merge S xx.2 xx.1
  let z01 : ((Fin d → Fin q) × (Fin d → Fin q)) → (Fin d → Fin q) := fun xx => merge S xx.1 xx.2
  let z11 : ((Fin d → Fin q) × (Fin d → Fin q)) → (Fin d → Fin q) := fun xx => xx.2
  have hL_alt0 : ∀ xx y, L (z00 xx) y - L (z10 xx) y - L (z01 xx) y + L (z11 xx) y = 0 := by
    intro xx y
    dsimp [L]
    have hμ0 : μ (z00 xx) y = μ (z10 xx) y ∧ μ (z01 xx) y = μ (z11 xx) y :=
      ⟨hη_props.2.2.2.2.2 _ _ y, hη_props.2.2.2.2.2 _ _ y⟩
    have hg_pt : ∀ i : Fin d,
        g_coord i (z00 xx) y - g_coord i (z10 xx) y -
          g_coord i (z01 xx) y + g_coord i (z11 xx) y = 0 := by
      intro i
      by_cases hi : i ∈ S
      · have h1 : g_coord i (z00 xx) y = g_coord i (z01 xx) y :=
          g_coord_depends_only_on_i hq0 i Ybar (by simp [z00, z01, merge, hi]) y
        have h2 : g_coord i (z10 xx) y = g_coord i (z11 xx) y :=
          g_coord_depends_only_on_i hq0 i Ybar (by simp [z10, z11, merge, hi]) y
        linarith
      · have h1 : g_coord i (z00 xx) y = g_coord i (z10 xx) y :=
          g_coord_depends_only_on_i hq0 i Ybar (by simp [z00, z10, merge, hi]) y
        have h2 : g_coord i (z01 xx) y = g_coord i (z11 xx) y :=
          g_coord_depends_only_on_i hq0 i Ybar (by simp [z01, z11, merge, hi]) y
        linarith
    have hsum_0 : (∑ i : Fin d, g_coord i (z00 xx) y) - (∑ i : Fin d, g_coord i (z10 xx) y) -
        (∑ i : Fin d, g_coord i (z01 xx) y) + ∑ i : Fin d, g_coord i (z11 xx) y = 0 := by
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero (fun i _ => hg_pt i)
    linarith [hμ0.1, hμ0.2]
  -- Each marginal corner `(z, s)` has expected `∑ y, (Y z s y - L z y)^2 = e_0`
  have hcorner_err : ∀ (zfn : ((Fin d → Fin q) × (Fin d → Fin q)) → (Fin d → Fin q))
      (sfn : (Ξ × Ξ × Ξ × Ξ) → Ξ)
      (hz_bij : ∃ (eZ : ((Fin d → Fin q) × (Fin d → Fin q)) ≃
        ((Fin d → Fin q) × (Fin d → Fin q))), ∀ xx, zfn xx = (eZ xx).1)
      (hs_bij : ∃ (eS : (Ξ × Ξ × Ξ × Ξ) ≃ (Ξ × Ξ × Ξ × Ξ)),
        (∀ ss, sfn ss = (eS ss).1) ∧
        (∀ ss, ξLaw ss.1 * ξLaw ss.2.1 * ξLaw ss.2.2.1 * ξLaw ss.2.2.2 =
          ξLaw (eS ss).1 * ξLaw (eS ss).2.1 * ξLaw (eS ss).2.2.1 * ξLaw (eS ss).2.2.2)),
      ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        wFull p * ∑ y : Fin q, (Y (zfn p.1) (sfn p.2) y - L (zfn p.1) y) ^ 2 = e_0 := by
    intro zfn sfn ⟨eZ, hz_bij⟩ ⟨eS, hs_bij, hs_law⟩
    have hreord : (∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        wFull p * ∑ y : Fin q, (Y (zfn p.1) (sfn p.2) y - L (zfn p.1) y) ^ 2) =
        ∑ xx : (Fin d → Fin q) × (Fin d → Fin q),
          ∑ ss : Ξ × Ξ × Ξ × Ξ,
            ((q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
              (ξLaw (eS ss).1 * ξLaw (eS ss).2.1 * ξLaw (eS ss).2.2.1 * ξLaw (eS ss).2.2.2)) *
            ∑ y : Fin q, (Y (eZ xx).1 (eS ss).1 y - L (eZ xx).1 y) ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun xx _ => Finset.sum_congr rfl (fun ss _ => ?_))
      dsimp [wFull]
      rw [hz_bij xx, hs_bij ss, ← hs_law ss]
      ring
    rw [hreord, Fintype.sum_equiv eZ _ (fun xx => ∑ ss : Ξ × Ξ × Ξ × Ξ,
        ((q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
          (ξLaw ss.1 * ξLaw ss.2.1 * ξLaw ss.2.2.1 * ξLaw ss.2.2.2)) *
        ∑ y : Fin q, (Y xx.1 ss.1 y - L xx.1 y) ^ 2) (fun xx => by
          refine Fintype.sum_equiv eS _ _ (fun ss => rfl))]
    rw [Fintype.sum_prod_type]
    have hx2 : ∀ x1 : Fin d → Fin q, (∑ x2 : Fin d → Fin q, ∑ ss : Ξ × Ξ × Ξ × Ξ,
        ((q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
          (ξLaw ss.1 * ξLaw ss.2.1 * ξLaw ss.2.2.1 * ξLaw ss.2.2.2)) *
        ∑ y : Fin q, (Y x1 ss.1 y - L x1 y) ^ 2) =
        ((q ^ d : ℕ) : ℝ) * ∑ ss : Ξ × Ξ × Ξ × Ξ,
          ((q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
            (ξLaw ss.1 * ξLaw ss.2.1 * ξLaw ss.2.2.1 * ξLaw ss.2.2.2)) *
          ∑ y : Fin q, (Y x1 ss.1 y - L x1 y) ^ 2 := by
      intro x1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hx2, ← Finset.mul_sum]
    have hss_sum : ∀ x1 : Fin d → Fin q, (∑ ss : Ξ × Ξ × Ξ × Ξ,
        ((q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
          (ξLaw ss.1 * ξLaw ss.2.1 * ξLaw ss.2.2.1 * ξLaw ss.2.2.2)) *
        ∑ y : Fin q, (Y x1 ss.1 y - L x1 y) ^ 2) =
        (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
          ∑ s1 : Ξ, ξLaw s1 * ∑ y : Fin q, (Y x1 s1 y - L x1 y) ^ 2 := by
      intro x1
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hpt : ∀ s1 s2 s3 s4 : Ξ, ((q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
          (ξLaw s1 * ξLaw s2 * ξLaw s3 * ξLaw s4)) * ∑ y : Fin q, (Y x1 s1 y - L x1 y) ^ 2 =
          ((q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * (ξLaw s1 * ∑ y : Fin q, (Y x1 s1 y - L x1 y) ^ 2)) *
            (ξLaw s2 * (ξLaw s3 * ξLaw s4)) := fun s1 s2 s3 s4 => by ring
      simp_rw [hpt, ← Finset.mul_sum, hξ.2, mul_one, ← Finset.mul_sum]
    simp_rw [hss_sum]
    have hq_pow : ((q ^ d : ℕ) : ℝ) * (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) = (q : ℝ) ^ (-(d : ℤ)) := by
      push_cast; rw [sub_eq_add_neg, zpow_add₀ hq_posR.ne', zpow_neg, zpow_natCast]
      field_simp [(pow_pos hq_posR d).ne']
    rw [← Finset.mul_sum, ← mul_assoc, hq_pow]
    exact hYL_err
  -- Construct the explicit corner bijections
  have hc00 : ∑ p, wFull p * ∑ y : Fin q, (Y (z00 p.1) p.2.1 y - L (z00 p.1) y) ^ 2 = e_0 :=
    hcorner_err z00 (fun ss => ss.1) ⟨Equiv.refl _, fun _ => rfl⟩
      ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl⟩
  have heZ10 : ∃ (eZ : ((Fin d → Fin q) × (Fin d → Fin q)) ≃
      ((Fin d → Fin q) × (Fin d → Fin q))), ∀ xx, z10 xx = (eZ xx).1 := by
    refine ⟨{ toFun := fun xx => (merge S xx.2 xx.1, merge S xx.1 xx.2)
              invFun := fun xx => (merge S xx.2 xx.1, merge S xx.1 xx.2)
              left_inv := fun xx => by
                ext i <;> by_cases h : i ∈ S <;> simp [merge, h]
              right_inv := fun xx => by
                ext i <;> by_cases h : i ∈ S <;> simp [merge, h] }, fun _ => rfl⟩
  have hc10 : ∑ p, wFull p * ∑ y : Fin q, (Y (z10 p.1) p.2.2.1 y - L (z10 p.1) y) ^ 2 = e_0 :=
    hcorner_err z10 (fun ss => ss.2.1) heZ10
      ⟨{ toFun := fun ss => (ss.2.1, ss.1, ss.2.2.1, ss.2.2.2)
         invFun := fun ss => (ss.2.1, ss.1, ss.2.2.1, ss.2.2.2)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl }, fun _ => rfl, fun ss => by ring⟩
  have heZ01 : ∃ (eZ : ((Fin d → Fin q) × (Fin d → Fin q)) ≃
      ((Fin d → Fin q) × (Fin d → Fin q))), ∀ xx, z01 xx = (eZ xx).1 := by
    refine ⟨{ toFun := fun xx => (merge S xx.1 xx.2, merge S xx.2 xx.1)
              invFun := fun xx => (merge S xx.1 xx.2, merge S xx.2 xx.1)
              left_inv := fun xx => by
                ext i <;> by_cases h : i ∈ S <;> simp [merge, h]
              right_inv := fun xx => by
                ext i <;> by_cases h : i ∈ S <;> simp [merge, h] }, fun _ => rfl⟩
  have hc01 : ∑ p, wFull p * ∑ y : Fin q, (Y (z01 p.1) p.2.2.2.1 y - L (z01 p.1) y) ^ 2 = e_0 :=
    hcorner_err z01 (fun ss => ss.2.2.1) heZ01
      ⟨{ toFun := fun ss => (ss.2.2.1, ss.2.1, ss.1, ss.2.2.2)
         invFun := fun ss => (ss.2.2.1, ss.2.1, ss.1, ss.2.2.2)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl }, fun _ => rfl, fun ss => by ring⟩
  have hc11 : ∑ p, wFull p * ∑ y : Fin q, (Y (z11 p.1) p.2.2.2.2 y - L (z11 p.1) y) ^ 2 = e_0 :=
    hcorner_err z11 (fun ss => ss.2.2.2) ⟨Equiv.prodComm _ _, fun _ => rfl⟩
      ⟨{ toFun := fun ss => (ss.2.2.2, ss.2.1, ss.2.2.1, ss.1)
         invFun := fun ss => (ss.2.2.2, ss.2.1, ss.2.2.1, ss.1)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl }, fun _ => rfl, fun ss => by ring⟩
  -- 1) `Pr[f z00 s00 ≠ f z10 s10 ∧ f z00 s00 ≠ f z01 s01] ≤ 16 * e_0`
  have h16 : ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
      wFull p * (if f (z00 p.1) p.2.1 ≠ f (z10 p.1) p.2.2.1 ∧
        f (z00 p.1) p.2.1 ≠ f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0) ≤ 16 * e_0 := by
    have hpt : ∀ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        (if f (z00 p.1) p.2.1 ≠ f (z10 p.1) p.2.2.1 ∧
          f (z00 p.1) p.2.1 ≠ f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0) ≤
        4 * ((∑ y, (Y (z00 p.1) p.2.1 y - L (z00 p.1) y) ^ 2) +
          (∑ y, (Y (z10 p.1) p.2.2.1 y - L (z10 p.1) y) ^ 2) +
          (∑ y, (Y (z01 p.1) p.2.2.2.1 y - L (z01 p.1) y) ^ 2) +
          (∑ y, (Y (z11 p.1) p.2.2.2.2 y - L (z11 p.1) y) ^ 2)) := by
      intro p
      by_cases hcond : f (z00 p.1) p.2.1 ≠ f (z10 p.1) p.2.2.1 ∧
          f (z00 p.1) p.2.1 ≠ f (z01 p.1) p.2.2.2.1
      · simp only [hcond, ↓reduceIte]
        let a := f (z00 p.1) p.2.1
        have h1 : (1 : ℝ) ≤ (Y (z00 p.1) p.2.1 a - Y (z10 p.1) p.2.2.1 a -
            Y (z01 p.1) p.2.2.2.1 a + Y (z11 p.1) p.2.2.2.2 a) ^ 2 := by
          have ha00 : Y (z00 p.1) p.2.1 a = 1 := by simp [Y, a]
          have ha10 : Y (z10 p.1) p.2.2.1 a = 0 := by simp [Y, a, hcond.1.symm]
          have ha01 : Y (z01 p.1) p.2.2.2.1 a = 0 := by simp [Y, a, hcond.2.symm]
          have ha11 : 0 ≤ Y (z11 p.1) p.2.2.2.2 a := by dsimp [Y]; split_ifs <;> norm_num
          rw [ha00, ha10, ha01]
          nlinarith
        have h2 : (Y (z00 p.1) p.2.1 a - Y (z10 p.1) p.2.2.1 a -
            Y (z01 p.1) p.2.2.2.1 a + Y (z11 p.1) p.2.2.2.2 a) ^ 2 ≤
            4 * ((Y (z00 p.1) p.2.1 a - L (z00 p.1) a) ^ 2 +
              (Y (z10 p.1) p.2.2.1 a - L (z10 p.1) a) ^ 2 +
              (Y (z01 p.1) p.2.2.2.1 a - L (z01 p.1) a) ^ 2 +
              (Y (z11 p.1) p.2.2.2.2 a - L (z11 p.1) a) ^ 2) := by
          have hL0 := hL_alt0 p.1 a
          have heq : Y (z00 p.1) p.2.1 a - Y (z10 p.1) p.2.2.1 a -
              Y (z01 p.1) p.2.2.2.1 a + Y (z11 p.1) p.2.2.2.2 a =
              (Y (z00 p.1) p.2.1 a - L (z00 p.1) a) -
              (Y (z10 p.1) p.2.2.1 a - L (z10 p.1) a) -
              (Y (z01 p.1) p.2.2.2.1 a - L (z01 p.1) a) +
              (Y (z11 p.1) p.2.2.2.2 a - L (z11 p.1) a) := by linarith
          rw [heq]
          nlinarith [sq_nonneg ((Y (z00 p.1) p.2.1 a - L (z00 p.1) a) +
              (Y (z10 p.1) p.2.2.1 a - L (z10 p.1) a)),
            sq_nonneg ((Y (z01 p.1) p.2.2.2.1 a - L (z01 p.1) a) +
              (Y (z11 p.1) p.2.2.2.2 a - L (z11 p.1) a)),
            sq_nonneg ((Y (z00 p.1) p.2.1 a - L (z00 p.1) a) -
              (Y (z10 p.1) p.2.2.1 a - L (z10 p.1) a) +
              (Y (z01 p.1) p.2.2.2.1 a - L (z01 p.1) a) -
              (Y (z11 p.1) p.2.2.2.2 a - L (z11 p.1) a))]
        have h3 : (Y (z00 p.1) p.2.1 a - L (z00 p.1) a) ^ 2 ≤
            ∑ y, (Y (z00 p.1) p.2.1 y - L (z00 p.1) y) ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
        have h4 : (Y (z10 p.1) p.2.2.1 a - L (z10 p.1) a) ^ 2 ≤
            ∑ y, (Y (z10 p.1) p.2.2.1 y - L (z10 p.1) y) ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
        have h5 : (Y (z01 p.1) p.2.2.2.1 a - L (z01 p.1) a) ^ 2 ≤
            ∑ y, (Y (z01 p.1) p.2.2.2.1 y - L (z01 p.1) y) ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
        have h6 : (Y (z11 p.1) p.2.2.2.2 a - L (z11 p.1) a) ^ 2 ≤
            ∑ y, (Y (z11 p.1) p.2.2.2.2 y - L (z11 p.1) y) ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
        linarith
      · simp only [hcond, ↓reduceIte]
        exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    have hsum := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpt p) (hwFull_prob.1 p))
    simp_rw [mul_add, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hc00, hc10,
      hc01, hc11] at hsum
    linarith
  -- 2) Edge disagreement probabilities ≥ `W_S` and `W_T`
  have hedge_S_dis : W_S ≤ ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
      wFull p * (if f (z00 p.1) p.2.1 ≠ f (z10 p.1) p.2.2.1 then (1 : ℝ) else 0) := by
    let P_T : (Fin d → Fin q) → Fin q → ℝ :=
      applyCoordList (fun j => if j ∈ S then avgCoordOp j else id) (List.finRange d) Ybar
    have heq_eq : ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        wFull p * (if f (z00 p.1) p.2.1 = f (z10 p.1) p.2.2.1 then (1 : ℝ) else 0) =
        vecNormSqQ P_T := by
      have hss_eval : ∀ x1 x2 : Fin d → Fin q,
          ∑ ss : Ξ × Ξ × Ξ × Ξ,
            (ξLaw ss.1 * ξLaw ss.2.1 * ξLaw ss.2.2.1 * ξLaw ss.2.2.2) *
              (if f x1 ss.1 = f x2 ss.2.1 then (1 : ℝ) else 0) =
          ∑ y : Fin q, Ybar x1 y * Ybar x2 y := by
        intro x1 x2
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
        have h34 : ∀ s1 s2 : Ξ, (∑ s3 : Ξ, ∑ s4 : Ξ,
            (ξLaw s1 * ξLaw s2 * ξLaw s3 * ξLaw s4) *
              (if f x1 s1 = f x2 s2 then (1 : ℝ) else 0)) =
            (ξLaw s1 * ξLaw s2) * (if f x1 s1 = f x2 s2 then (1 : ℝ) else 0) := by
          intro s1 s2
          have hpt : ∀ s3 s4 : Ξ, (ξLaw s1 * ξLaw s2 * ξLaw s3 * ξLaw s4) *
              (if f x1 s1 = f x2 s2 then (1 : ℝ) else 0) =
              ((ξLaw s1 * ξLaw s2) * (if f x1 s1 = f x2 s2 then (1 : ℝ) else 0)) *
                (ξLaw s3 * ξLaw s4) := fun _ _ => by ring
          simp_rw [hpt, ← Finset.mul_sum, hξ.2, mul_one]
        simp_rw [h34]
        dsimp [Ybar, Y]
        have hpt : ∀ s1 s2 : Ξ, (ξLaw s1 * ξLaw s2) *
            (if f x1 s1 = f x2 s2 then (1 : ℝ) else 0) =
            ∑ y : Fin q, (ξLaw s1 * (if f x1 s1 = y then (1 : ℝ) else 0)) *
              (ξLaw s2 * (if f x2 s2 = y then (1 : ℝ) else 0)) := by
          intro s1 s2
          by_cases h12 : f x1 s1 = f x2 s2
          · simp only [h12, ↓reduceIte, mul_one]
            rw [Finset.sum_eq_single (f x2 s2)]
            · simp; ring
            · intro y _ hy; simp [Ne.symm hy]
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          · simp only [h12, ↓reduceIte, mul_zero]
            refine Finset.sum_eq_zero (fun y _ => ?_)
            by_cases hy1 : f x1 s1 = y
            · have hy2 : f x2 s2 ≠ y := fun h => h12 (hy1.trans h.symm)
              simp [hy1, hy2]
            · simp [hy1]
        rw [Finset.sum_congr rfl (fun s1 _ => Finset.sum_congr rfl (fun s2 _ => hpt s1 s2))]
        rw [Finset.sum_comm]
        have hswap : ∀ s2 : Ξ, (∑ s1 : Ξ, ∑ y : Fin q,
            (ξLaw s1 * (if f x1 s1 = y then (1 : ℝ) else 0)) *
              (ξLaw s2 * (if f x2 s2 = y then (1 : ℝ) else 0))) =
            ∑ y : Fin q, (∑ s1 : Ξ, ξLaw s1 * (if f x1 s1 = y then (1 : ℝ) else 0)) *
              (ξLaw s2 * (if f x2 s2 = y then (1 : ℝ) else 0)) := fun s2 => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => by rw [Finset.sum_mul])
        simp_rw [hswap]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => by rw [← Finset.mul_sum])
      have hlhs : (∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
          wFull p * (if f (z00 p.1) p.2.1 = f (z10 p.1) p.2.2.1 then (1 : ℝ) else 0)) =
          (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * ∑ x1 : Fin d → Fin q, ∑ x2 : Fin d → Fin q,
            ∑ y : Fin q, Ybar x1 y * Ybar (merge S x2 x1) y := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x1 _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x2 _ => ?_)
        have hpt : ∀ ss : Ξ × Ξ × Ξ × Ξ,
            wFull ((x1, x2), ss) *
              (if f (z00 (x1, x2)) ss.1 = f (z10 (x1, x2)) ss.2.1 then (1 : ℝ) else 0) =
            (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
              ((ξLaw ss.1 * ξLaw ss.2.1 * ξLaw ss.2.2.1 * ξLaw ss.2.2.2) *
                (if f x1 ss.1 = f (merge S x2 x1) ss.2.1 then (1 : ℝ) else 0)) := fun ss => by
          dsimp [wFull, z00, z10]; ring
        rw [Finset.sum_congr rfl (fun ss _ => hpt ss), ← Finset.mul_sum,
          hss_eval x1 (merge S x2 x1)]
      have hmerge_eq : ∀ x1 x2 : Fin d → Fin q,
          merge S x2 x1 = (fun j => if j ∈ List.finRange d ∧ j ∈ S then x2 j else x1 j) := by
        intro x1 x2; ext j; simp [merge, List.mem_finRange]
      have hsum_x2 : ∀ x1 : Fin d → Fin q, ∀ y : Fin q,
          ∑ x2 : Fin d → Fin q, Ybar x1 y * Ybar (merge S x2 x1) y =
          (q : ℝ) ^ d * (Ybar x1 y * P_T x1 y) := by
        intro x1 y
        rw [← Finset.mul_sum]
        have hmg := sum_merge_eq_avgComplList hq0 (List.finRange d) (List.nodup_finRange d) S
          Ybar x1 x1 y
        have heq_f : (∑ x2 : Fin d → Fin q, Ybar (merge S x2 x1) y) =
            ∑ z : Fin d → Fin q,
              Ybar (fun j => if j ∈ List.finRange d ∧ j ∈ S then z j else x1 j) y :=
          Finset.sum_congr rfl (fun z _ => by rw [hmerge_eq x1 z])
        rw [heq_f, hmg]; ring
      have hinner_pt : vecInnerQ Ybar P_T = vecNormSqQ P_T := by
        have hPT_eq : P_T = fun x y => ∑ U ∈ (Sᶜ).powerset, anovaComp U Ybar x y := by
          ext x y
          have h1 := coord_proj_eq_anova_sum hq0 (List.finRange d) (List.nodup_finRange d) (Sᶜ)
            Ybar x y
          have hinter : (List.finRange d).toFinset ∩ Sᶜ = Sᶜ := by
            ext k; simp [List.mem_finRange]
          have heq_op : (fun j => if j ∈ Sᶜ then id else avgCoordOp (q := q) (d := d) j) =
              fun j => if j ∈ S then avgCoordOp j else id := by
            ext1 j; by_cases hj : j ∈ S <;> simp [hj]
          rw [hinter] at h1
          rw [← h1]
          dsimp [P_T]
          rw [heq_op]
        have hY_eq : Ybar = fun x y => ∑ U : Finset (Fin d), anovaComp U Ybar x y := by
          ext x y; exact (anova_sum_all Ybar x y).symm
        conv_lhs => rw [hY_eq, hPT_eq]
        rw [vecInnerQ_sum_left Finset.univ (fun U => anovaComp U Ybar)]
        have hsub : ∑ U : Finset (Fin d), vecInnerQ (anovaComp U Ybar)
            (fun x y => ∑ V ∈ (Sᶜ).powerset, anovaComp V Ybar x y) =
            ∑ U ∈ (Sᶜ).powerset, vecNormSqQ (anovaComp U Ybar) := by
          have hpt_u : ∀ U : Finset (Fin d), vecInnerQ (anovaComp U Ybar)
              (fun x y => ∑ V ∈ (Sᶜ).powerset, anovaComp V Ybar x y) =
              if U ∈ (Sᶜ).powerset then vecNormSqQ (anovaComp U Ybar) else 0 := by
            intro U
            rw [vecInnerQ_sum_right (Sᶜ).powerset (anovaComp U Ybar) (fun V => anovaComp V Ybar)]
            by_cases hU : U ∈ (Sᶜ).powerset
            · simp only [hU, ↓reduceIte]
              rw [Finset.sum_eq_single U]
              · rfl
              · intro V hV hne; exact anovaComp_orthog hq0 hne.symm Ybar Ybar
              · intro hk; exact (hk hU).elim
            · simp only [hU, ↓reduceIte]
              refine Finset.sum_eq_zero (fun V hV => ?_)
              have hne : U ≠ V := fun heq => hU (heq ▸ hV)
              exact anovaComp_orthog hq0 hne Ybar Ybar
          rw [Finset.sum_congr rfl (fun U _ => hpt_u U), Finset.sum_ite_mem, Finset.univ_inter]
        rw [hsub]
        conv_rhs => rw [hPT_eq]
        exact (vecNormSqQ_sum_orthog (Sᶜ).powerset (fun V => anovaComp V Ybar)
          (fun V₁ _ V₂ _ hne => anovaComp_orthog hq0 hne Ybar Ybar)).symm
      rw [hlhs]
      have hreord2 : (∑ x1 : Fin d → Fin q, ∑ x2 : Fin d → Fin q, ∑ y : Fin q,
          Ybar x1 y * Ybar (merge S x2 x1) y) =
          (q : ℝ) ^ d * ∑ x1 : Fin d → Fin q, ∑ y : Fin q, Ybar x1 y * P_T x1 y := by
        have hin : ∀ x1 : Fin d → Fin q, (∑ x2 : Fin d → Fin q, ∑ y : Fin q,
            Ybar x1 y * Ybar (merge S x2 x1) y) =
            (q : ℝ) ^ d * ∑ y : Fin q, Ybar x1 y * P_T x1 y := fun x1 => by
          rw [Finset.sum_comm]
          simp_rw [hsum_x2 x1, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl (fun x1 _ => hin x1), ← Finset.mul_sum]
      rw [hreord2, ← mul_assoc, ← hinner_pt]
      unfold vecInnerQ
      have hq_pow : (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * (q : ℝ) ^ d = (q : ℝ) ^ (-(d : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add₀ hq_posR.ne', zpow_neg, zpow_natCast]
        field_simp [(pow_pos hq_posR d).ne']
      rw [hq_pow]
    have hPT_le : vecNormSqQ P_T ≤ 1 - W_S := by
      have hPT_eq : P_T = fun x y => ∑ U ∈ (Sᶜ).powerset, anovaComp U Ybar x y := by
        ext x y
        have h1 := coord_proj_eq_anova_sum hq0 (List.finRange d) (List.nodup_finRange d) (Sᶜ)
          Ybar x y
        have hinter : (List.finRange d).toFinset ∩ Sᶜ = Sᶜ := by
          ext k; simp [List.mem_finRange]
        have heq_op : (fun j => if j ∈ Sᶜ then id else avgCoordOp (q := q) (d := d) j) =
            fun j => if j ∈ S then avgCoordOp j else id := by
          ext1 j; by_cases hj : j ∈ S <;> simp [hj]
        rw [hinter] at h1
        rw [← h1]
        dsimp [P_T]
        rw [heq_op]
      have hPT_norm : vecNormSqQ P_T = ∑ U ∈ (Sᶜ).powerset, vecNormSqQ (anovaComp U Ybar) := by
        rw [hPT_eq]
        exact vecNormSqQ_sum_orthog (Sᶜ).powerset (fun V => anovaComp V Ybar)
          (fun V₁ _ V₂ _ hne => anovaComp_orthog hq0 hne Ybar Ybar)
      have hsub1 : (Sᶜ).powerset ⊆ Finset.univ := Finset.subset_univ _
      have hdisj : Disjoint (Sᶜ).powerset (S.image (fun i : Fin d => ({i} : Finset (Fin d)))) := by
        rw [Finset.disjoint_left]
        intro U hU1 hU2
        rcases Finset.mem_image.mp hU2 with ⟨i, hiS, rfl⟩
        have hic := Finset.mem_powerset.mp hU1 (Finset.mem_singleton_self i)
        exact (Finset.mem_compl.mp hic) hiS
      have hsum_sub : ∑ U ∈ (Sᶜ).powerset ∪ S.image (fun i : Fin d => ({i} : Finset (Fin d))),
          vecNormSqQ (anovaComp U Ybar) ≤
          ∑ U : Finset (Fin d), vecNormSqQ (anovaComp U Ybar) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => vecNormSqQ_nonneg _)
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun i₁ _ i₂ _ h => Finset.singleton_injective h),
        ← hPT_norm, ← vecNormSqQ_anova_decomp hq0 Ybar] at hsum_sub
      have hY1 : vecNormSqQ Ybar ≤ 1 := by unfold e_seed at he_seed_nn; linarith
      linarith
    have hsplit_tot : ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        wFull p * (if f (z00 p.1) p.2.1 ≠ f (z10 p.1) p.2.2.1 then (1 : ℝ) else 0) +
        ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        wFull p * (if f (z00 p.1) p.2.1 = f (z10 p.1) p.2.2.1 then (1 : ℝ) else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ p, wFull p * (if f (z00 p.1) p.2.1 ≠ f (z10 p.1) p.2.2.1 then (1 : ℝ) else 0) +
          wFull p * (if f (z00 p.1) p.2.1 = f (z10 p.1) p.2.2.1 then (1 : ℝ) else 0) = wFull p :=
        fun p => by by_cases h : f (z00 p.1) p.2.1 = f (z10 p.1) p.2.2.1 <;> simp [h]
      rw [Finset.sum_congr rfl (fun p _ => hpt p), hwFull_prob.2]
    linarith
  -- Similarly `W_T ≤ Pr[f z00 s00 ≠ f z01 s01]` by replacing `S` with `Sᶜ`
  have hedge_T_dis : W_T ≤ ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
      wFull p * (if f (z00 p.1) p.2.1 ≠ f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0) := by
    let P_S : (Fin d → Fin q) → Fin q → ℝ :=
      applyCoordList (fun j => if j ∈ Sᶜ then avgCoordOp j else id) (List.finRange d) Ybar
    have hmerge_compl : ∀ xx, z01 xx = merge Sᶜ xx.2 xx.1 := by
      intro xx; ext i; by_cases hi : i ∈ S <;> simp [z01, merge, hi]
    have heq_eq : ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        wFull p * (if f (z00 p.1) p.2.1 = f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0) =
        vecNormSqQ P_S := by
      have hss_eval : ∀ x1 x2 : Fin d → Fin q,
          ∑ ss : Ξ × Ξ × Ξ × Ξ,
            (ξLaw ss.1 * ξLaw ss.2.1 * ξLaw ss.2.2.1 * ξLaw ss.2.2.2) *
              (if f x1 ss.1 = f x2 ss.2.2.1 then (1 : ℝ) else 0) =
          ∑ y : Fin q, Ybar x1 y * Ybar x2 y := by
        intro x1 x2
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hperm : ∀ s1 s3 : Ξ, (∑ s2 : Ξ, ∑ s4 : Ξ,
            (ξLaw s1 * ξLaw s2 * ξLaw s3 * ξLaw s4) *
              (if f x1 s1 = f x2 s3 then (1 : ℝ) else 0)) =
            (ξLaw s1 * ξLaw s3) * (if f x1 s1 = f x2 s3 then (1 : ℝ) else 0) := by
          intro s1 s3
          have hpt : ∀ s2 s4 : Ξ, (ξLaw s1 * ξLaw s2 * ξLaw s3 * ξLaw s4) *
              (if f x1 s1 = f x2 s3 then (1 : ℝ) else 0) =
              ((ξLaw s1 * ξLaw s3) * (if f x1 s1 = f x2 s3 then (1 : ℝ) else 0)) *
                (ξLaw s2 * ξLaw s4) := fun _ _ => by ring
          simp_rw [hpt, ← Finset.mul_sum, hξ.2, mul_one]
        have hswap23 : ∀ s1 : Ξ, (∑ s2 : Ξ, ∑ s3 : Ξ, ∑ s4 : Ξ,
            (ξLaw s1 * ξLaw s2 * ξLaw s3 * ξLaw s4) *
              (if f x1 s1 = f x2 s3 then (1 : ℝ) else 0)) =
            ∑ s3 : Ξ, (ξLaw s1 * ξLaw s3) * (if f x1 s1 = f x2 s3 then (1 : ℝ) else 0) := by
          intro s1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun s3 _ => hperm s1 s3)
        simp_rw [hswap23]
        dsimp [Ybar, Y]
        have hpt : ∀ s1 s3 : Ξ, (ξLaw s1 * ξLaw s3) *
            (if f x1 s1 = f x2 s3 then (1 : ℝ) else 0) =
            ∑ y : Fin q, (ξLaw s1 * (if f x1 s1 = y then (1 : ℝ) else 0)) *
              (ξLaw s3 * (if f x2 s3 = y then (1 : ℝ) else 0)) := by
          intro s1 s3
          by_cases h13 : f x1 s1 = f x2 s3
          · simp only [h13, ↓reduceIte, mul_one]
            rw [Finset.sum_eq_single (f x2 s3)]
            · simp; ring
            · intro y _ hy; simp [Ne.symm hy]
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          · simp only [h13, ↓reduceIte, mul_zero]
            refine Finset.sum_eq_zero (fun y _ => ?_)
            by_cases hy1 : f x1 s1 = y
            · have hy3 : f x2 s3 ≠ y := fun h => h13 (hy1.trans h.symm)
              simp [hy1, hy3]
            · simp [hy1]
        rw [Finset.sum_congr rfl (fun s1 _ => Finset.sum_congr rfl (fun s3 _ => hpt s1 s3))]
        rw [Finset.sum_comm]
        have hswap : ∀ s3 : Ξ, (∑ s1 : Ξ, ∑ y : Fin q,
            (ξLaw s1 * (if f x1 s1 = y then (1 : ℝ) else 0)) *
              (ξLaw s3 * (if f x2 s3 = y then (1 : ℝ) else 0))) =
            ∑ y : Fin q, (∑ s1 : Ξ, ξLaw s1 * (if f x1 s1 = y then (1 : ℝ) else 0)) *
              (ξLaw s3 * (if f x2 s3 = y then (1 : ℝ) else 0)) := fun s3 => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => by rw [Finset.sum_mul])
        simp_rw [hswap]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => by rw [← Finset.mul_sum])
      have hlhs : (∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
          wFull p * (if f (z00 p.1) p.2.1 = f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0)) =
          (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * ∑ x1 : Fin d → Fin q, ∑ x2 : Fin d → Fin q,
            ∑ y : Fin q, Ybar x1 y * Ybar (merge Sᶜ x2 x1) y := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x1 _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x2 _ => ?_)
        have hpt : ∀ ss : Ξ × Ξ × Ξ × Ξ,
            wFull ((x1, x2), ss) *
              (if f (z00 (x1, x2)) ss.1 = f (z01 (x1, x2)) ss.2.2.1 then (1 : ℝ) else 0) =
            (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
              ((ξLaw ss.1 * ξLaw ss.2.1 * ξLaw ss.2.2.1 * ξLaw ss.2.2.2) *
                (if f x1 ss.1 = f (merge Sᶜ x2 x1) ss.2.2.1 then (1 : ℝ) else 0)) := fun ss => by
          rw [hmerge_compl (x1, x2)]; dsimp [wFull, z00]; ring
        rw [Finset.sum_congr rfl (fun ss _ => hpt ss), ← Finset.mul_sum,
          hss_eval x1 (merge Sᶜ x2 x1)]
      have hmerge_eq : ∀ x1 x2 : Fin d → Fin q,
          merge Sᶜ x2 x1 = (fun j => if j ∈ List.finRange d ∧ j ∈ Sᶜ then x2 j else x1 j) := by
        intro x1 x2; ext j; simp [merge, List.mem_finRange]
      have hsum_x2 : ∀ x1 : Fin d → Fin q, ∀ y : Fin q,
          ∑ x2 : Fin d → Fin q, Ybar x1 y * Ybar (merge Sᶜ x2 x1) y =
          (q : ℝ) ^ d * (Ybar x1 y * P_S x1 y) := by
        intro x1 y
        rw [← Finset.mul_sum]
        have hmg := sum_merge_eq_avgComplList hq0 (List.finRange d) (List.nodup_finRange d) (Sᶜ)
          Ybar x1 x1 y
        have heq_f : (∑ x2 : Fin d → Fin q, Ybar (merge Sᶜ x2 x1) y) =
            ∑ z : Fin d → Fin q,
              Ybar (fun j => if j ∈ List.finRange d ∧ j ∈ Sᶜ then z j else x1 j) y :=
          Finset.sum_congr rfl (fun z _ => by rw [hmerge_eq x1 z])
        rw [heq_f, hmg]; ring
      have hinner_pt : vecInnerQ Ybar P_S = vecNormSqQ P_S := by
        have hPS_eq : P_S = fun x y => ∑ U ∈ S.powerset, anovaComp U Ybar x y := by
          ext x y
          have h1 := coord_proj_eq_anova_sum hq0 (List.finRange d) (List.nodup_finRange d) S
            Ybar x y
          have hinter : (List.finRange d).toFinset ∩ S = S := by
            ext k; simp [List.mem_finRange]
          have heq_op : (fun j => if j ∈ S then id else avgCoordOp (q := q) (d := d) j) =
              fun j => if j ∈ Sᶜ then avgCoordOp j else id := by
            ext1 j; by_cases hj : j ∈ S <;> simp [hj]
          rw [hinter] at h1
          rw [← h1]
          dsimp [P_S]
          rw [heq_op]
        have hY_eq : Ybar = fun x y => ∑ U : Finset (Fin d), anovaComp U Ybar x y := by
          ext x y; exact (anova_sum_all Ybar x y).symm
        conv_lhs => rw [hY_eq, hPS_eq]
        rw [vecInnerQ_sum_left Finset.univ (fun U => anovaComp U Ybar)]
        have hsub : ∑ U : Finset (Fin d), vecInnerQ (anovaComp U Ybar)
            (fun x y => ∑ V ∈ S.powerset, anovaComp V Ybar x y) =
            ∑ U ∈ S.powerset, vecNormSqQ (anovaComp U Ybar) := by
          have hpt_u : ∀ U : Finset (Fin d), vecInnerQ (anovaComp U Ybar)
              (fun x y => ∑ V ∈ S.powerset, anovaComp V Ybar x y) =
              if U ∈ S.powerset then vecNormSqQ (anovaComp U Ybar) else 0 := by
            intro U
            rw [vecInnerQ_sum_right S.powerset (anovaComp U Ybar) (fun V => anovaComp V Ybar)]
            by_cases hU : U ∈ S.powerset
            · simp only [hU, ↓reduceIte]
              rw [Finset.sum_eq_single U]
              · rfl
              · intro V hV hne; exact anovaComp_orthog hq0 hne.symm Ybar Ybar
              · intro hk; exact (hk hU).elim
            · simp only [hU, ↓reduceIte]
              refine Finset.sum_eq_zero (fun V hV => ?_)
              have hne : U ≠ V := fun heq => hU (heq ▸ hV)
              exact anovaComp_orthog hq0 hne Ybar Ybar
          rw [Finset.sum_congr rfl (fun U _ => hpt_u U), Finset.sum_ite_mem, Finset.univ_inter]
        rw [hsub]
        conv_rhs => rw [hPS_eq]
        exact (vecNormSqQ_sum_orthog S.powerset (fun V => anovaComp V Ybar)
          (fun V₁ _ V₂ _ hne => anovaComp_orthog hq0 hne Ybar Ybar)).symm
      rw [hlhs]
      have hreord2 : (∑ x1 : Fin d → Fin q, ∑ x2 : Fin d → Fin q, ∑ y : Fin q,
          Ybar x1 y * Ybar (merge Sᶜ x2 x1) y) =
          (q : ℝ) ^ d * ∑ x1 : Fin d → Fin q, ∑ y : Fin q, Ybar x1 y * P_S x1 y := by
        have hin : ∀ x1 : Fin d → Fin q, (∑ x2 : Fin d → Fin q, ∑ y : Fin q,
            Ybar x1 y * Ybar (merge Sᶜ x2 x1) y) =
            (q : ℝ) ^ d * ∑ y : Fin q, Ybar x1 y * P_S x1 y := fun x1 => by
          rw [Finset.sum_comm]
          simp_rw [hsum_x2 x1, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl (fun x1 _ => hin x1), ← Finset.mul_sum]
      rw [hreord2, ← mul_assoc, ← hinner_pt]
      unfold vecInnerQ
      have hq_pow : (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * (q : ℝ) ^ d = (q : ℝ) ^ (-(d : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add₀ hq_posR.ne', zpow_neg, zpow_natCast]
        field_simp [(pow_pos hq_posR d).ne']
      rw [hq_pow]
    have hPS_le : vecNormSqQ P_S ≤ 1 - W_T := by
      have hPS_eq : P_S = fun x y => ∑ U ∈ S.powerset, anovaComp U Ybar x y := by
        ext x y
        have h1 := coord_proj_eq_anova_sum hq0 (List.finRange d) (List.nodup_finRange d) S
          Ybar x y
        have hinter : (List.finRange d).toFinset ∩ S = S := by
          ext k; simp [List.mem_finRange]
        have heq_op : (fun j => if j ∈ S then id else avgCoordOp (q := q) (d := d) j) =
            fun j => if j ∈ Sᶜ then avgCoordOp j else id := by
          ext1 j; by_cases hj : j ∈ S <;> simp [hj]
        rw [hinter] at h1
        rw [← h1]
        dsimp [P_S]
        rw [heq_op]
      have hPS_norm : vecNormSqQ P_S = ∑ U ∈ S.powerset, vecNormSqQ (anovaComp U Ybar) := by
        rw [hPS_eq]
        exact vecNormSqQ_sum_orthog S.powerset (fun V => anovaComp V Ybar)
          (fun V₁ _ V₂ _ hne => anovaComp_orthog hq0 hne Ybar Ybar)
      have hdisj : Disjoint S.powerset (Sᶜ.image (fun i : Fin d => ({i} : Finset (Fin d)))) := by
        rw [Finset.disjoint_left]
        intro U hU1 hU2
        rcases Finset.mem_image.mp hU2 with ⟨i, hic, rfl⟩
        exact (Finset.mem_compl.mp hic) (Finset.mem_powerset.mp hU1 (Finset.mem_singleton_self i))
      have hsum_sub : ∑ U ∈ S.powerset ∪ Sᶜ.image (fun i : Fin d => ({i} : Finset (Fin d))),
          vecNormSqQ (anovaComp U Ybar) ≤
          ∑ U : Finset (Fin d), vecNormSqQ (anovaComp U Ybar) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => vecNormSqQ_nonneg _)
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun i₁ _ i₂ _ h => Finset.singleton_injective h),
        ← hPS_norm, ← vecNormSqQ_anova_decomp hq0 Ybar] at hsum_sub
      have hY1 : vecNormSqQ Ybar ≤ 1 := by unfold e_seed at he_seed_nn; linarith
      linarith
    have hsplit_tot : ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        wFull p * (if f (z00 p.1) p.2.1 ≠ f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0) +
        ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        wFull p * (if f (z00 p.1) p.2.1 = f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ p, wFull p * (if f (z00 p.1) p.2.1 ≠ f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0) +
          wFull p * (if f (z00 p.1) p.2.1 = f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0) = wFull p :=
        fun p => by by_cases h : f (z00 p.1) p.2.1 = f (z01 p.1) p.2.2.2.1 <;> simp [h]
      rw [Finset.sum_congr rfl (fun p _ => hpt p), hwFull_prob.2]
    linarith
  -- 3) Edge approximation failures `≤ 64 * e_0`
  have herr_edge_S : ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
      wFull p * (if 1 / 16 ≤ ∑ y : Fin q, ((L (z00 p.1) y - L (z10 p.1) y) -
        (Y (z00 p.1) p.2.1 y - Y (z10 p.1) p.2.2.1 y)) ^ 2 then (1 : ℝ) else 0) ≤
      64 * e_0 := by
    have hpt : ∀ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        (if 1 / 16 ≤ ∑ y : Fin q, ((L (z00 p.1) y - L (z10 p.1) y) -
          (Y (z00 p.1) p.2.1 y - Y (z10 p.1) p.2.2.1 y)) ^ 2 then (1 : ℝ) else 0) ≤
        32 * ((∑ y, (Y (z00 p.1) p.2.1 y - L (z00 p.1) y) ^ 2) +
          ∑ y, (Y (z10 p.1) p.2.2.1 y - L (z10 p.1) y) ^ 2) := by
      intro p
      by_cases hbig : 1 / 16 ≤ ∑ y : Fin q, ((L (z00 p.1) y - L (z10 p.1) y) -
          (Y (z00 p.1) p.2.1 y - Y (z10 p.1) p.2.2.1 y)) ^ 2
      · simp only [hbig, ↓reduceIte]
        have hsq : ∑ y : Fin q, ((L (z00 p.1) y - L (z10 p.1) y) -
            (Y (z00 p.1) p.2.1 y - Y (z10 p.1) p.2.2.1 y)) ^ 2 ≤
            2 * ((∑ y, (Y (z00 p.1) p.2.1 y - L (z00 p.1) y) ^ 2) +
              ∑ y, (Y (z10 p.1) p.2.2.1 y - L (z10 p.1) y) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum (fun y _ => ?_)
          nlinarith [sq_nonneg ((Y (z00 p.1) p.2.1 y - L (z00 p.1) y) +
            (Y (z10 p.1) p.2.2.1 y - L (z10 p.1) y))]
        linarith
      · simp only [hbig, ↓reduceIte]
        exact mul_nonneg (by norm_num) (add_nonneg
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    have hsum := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpt p) (hwFull_prob.1 p))
    simp_rw [mul_add, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hc00, hc10]
      at hsum
    linarith
  have herr_edge_T : ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
      wFull p * (if 1 / 16 ≤ ∑ y : Fin q, ((L (z00 p.1) y - L (z01 p.1) y) -
        (Y (z00 p.1) p.2.1 y - Y (z01 p.1) p.2.2.2.1 y)) ^ 2 then (1 : ℝ) else 0) ≤
      64 * e_0 := by
    have hpt : ∀ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        (if 1 / 16 ≤ ∑ y : Fin q, ((L (z00 p.1) y - L (z01 p.1) y) -
          (Y (z00 p.1) p.2.1 y - Y (z01 p.1) p.2.2.2.1 y)) ^ 2 then (1 : ℝ) else 0) ≤
        32 * ((∑ y, (Y (z00 p.1) p.2.1 y - L (z00 p.1) y) ^ 2) +
          ∑ y, (Y (z01 p.1) p.2.2.2.1 y - L (z01 p.1) y) ^ 2) := by
      intro p
      by_cases hbig : 1 / 16 ≤ ∑ y : Fin q, ((L (z00 p.1) y - L (z01 p.1) y) -
          (Y (z00 p.1) p.2.1 y - Y (z01 p.1) p.2.2.2.1 y)) ^ 2
      · simp only [hbig, ↓reduceIte]
        have hsq : ∑ y : Fin q, ((L (z00 p.1) y - L (z01 p.1) y) -
            (Y (z00 p.1) p.2.1 y - Y (z01 p.1) p.2.2.2.1 y)) ^ 2 ≤
            2 * ((∑ y, (Y (z00 p.1) p.2.1 y - L (z00 p.1) y) ^ 2) +
              ∑ y, (Y (z01 p.1) p.2.2.2.1 y - L (z01 p.1) y) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum (fun y _ => ?_)
          nlinarith [sq_nonneg ((Y (z00 p.1) p.2.1 y - L (z00 p.1) y) +
            (Y (z01 p.1) p.2.2.2.1 y - L (z01 p.1) y))]
        linarith
      · simp only [hbig, ↓reduceIte]
        exact mul_nonneg (by norm_num) (add_nonneg
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    have hsum := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpt p) (hwFull_prob.1 p))
    simp_rw [mul_add, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hc00, hc01]
      at hsum
    linarith
  -- 4) Events on `L`: `‖L00 - L10‖^2 > 1/4` and `‖L00 - L01‖^2 > 1/4`
  let pL_S : ℝ := ∑ xx : (Fin d → Fin q) × (Fin d → Fin q),
    (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
      (if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z10 xx) y) ^ 2 then (1 : ℝ) else 0)
  let pL_T : ℝ := ∑ xx : (Fin d → Fin q) × (Fin d → Fin q),
    (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
      (if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z01 xx) y) ^ 2 then (1 : ℝ) else 0)
  have hLS_low : W_S - 64 * e_0 ≤ pL_S := by
    have hpL_S_full : pL_S = ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        wFull p *
          (if 1 / 4 < ∑ y : Fin q, (L (z00 p.1) y - L (z10 p.1) y) ^ 2 then (1 : ℝ) else 0) := by
      dsimp [pL_S, wFull]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun xx _ => ?_)
      have hss : (∑ ss : Ξ × Ξ × Ξ × Ξ,
          ((q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * ξLaw ss.1 * ξLaw ss.2.1 *
            ξLaw ss.2.2.1 * ξLaw ss.2.2.2) *
          (if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z10 xx) y) ^ 2 then (1 : ℝ) else 0)) =
          (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
            (if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z10 xx) y) ^ 2 then (1 : ℝ) else 0) := by
        rw [← Finset.sum_mul, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
        have h1 : ∑ s1 : Ξ, ∑ s2 : Ξ, ∑ s3 : Ξ, ∑ s4 : Ξ,
            (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * ξLaw s1 * ξLaw s2 * ξLaw s3 * ξLaw s4 =
            (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) := by
          have hpt : ∀ s1 s2 s3 s4 : Ξ,
              (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * ξLaw s1 * ξLaw s2 * ξLaw s3 * ξLaw s4 =
              (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * (ξLaw s1 * (ξLaw s2 * (ξLaw s3 * ξLaw s4))) :=
            fun _ _ _ _ => by ring
          simp_rw [hpt, ← Finset.mul_sum, hξ.2, mul_one]
        rw [h1]
      exact hss.symm
    have hpt : ∀ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        (if f (z00 p.1) p.2.1 ≠ f (z10 p.1) p.2.2.1 then (1 : ℝ) else 0) ≤
        (if 1 / 4 < ∑ y : Fin q, (L (z00 p.1) y - L (z10 p.1) y) ^ 2 then (1 : ℝ) else 0) +
        (if 1 / 16 ≤ ∑ y : Fin q, ((L (z00 p.1) y - L (z10 p.1) y) -
          (Y (z00 p.1) p.2.1 y - Y (z10 p.1) p.2.2.1 y)) ^ 2 then (1 : ℝ) else 0) := by
      intro p
      by_cases hne : f (z00 p.1) p.2.1 ≠ f (z10 p.1) p.2.2.1
      · simp only [hne, ↓reduceIte]
        by_cases hbig : 1 / 16 ≤ ∑ y : Fin q, ((L (z00 p.1) y - L (z10 p.1) y) -
            (Y (z00 p.1) p.2.1 y - Y (z10 p.1) p.2.2.1 y)) ^ 2
        · simp only [hbig, ↓reduceIte]
          have hnn : 0 ≤ (if 1 / 4 < ∑ y, (L (z00 p.1) y - L (z10 p.1) y) ^ 2 then
              (1 : ℝ) else 0) := by split_ifs <;> norm_num
          linarith
        · have hsm : ∑ y, ((L (z00 p.1) y - L (z10 p.1) y) -
              (Y (z00 p.1) p.2.1 y - Y (z10 p.1) p.2.2.1 y)) ^ 2 < 1 / 16 := lt_of_not_ge hbig
          have hY2 : ∑ y : Fin q, (Y (z00 p.1) p.2.1 y - Y (z10 p.1) p.2.2.1 y) ^ 2 = 2 := by
            have hpt_y : ∀ y : Fin q, (Y (z00 p.1) p.2.1 y - Y (z10 p.1) p.2.2.1 y) ^ 2 =
                (if y = f (z00 p.1) p.2.1 then (1 : ℝ) else 0) +
                (if y = f (z10 p.1) p.2.2.1 then (1 : ℝ) else 0) := by
              intro y
              dsimp [Y]
              by_cases h1 : f (z00 p.1) p.2.1 = y <;> by_cases h2 : f (z10 p.1) p.2.2.1 = y
              · exfalso; exact hne (h1.trans h2.symm)
              · simp [h1, h2, eq_comm]
              · simp [h1, h2, eq_comm]
              · simp [h1, h2, eq_comm]
            rw [Finset.sum_congr rfl (fun y _ => hpt_y y), Finset.sum_add_distrib]
            simp
          have hL_gt : 1 / 4 < ∑ y : Fin q, (L (z00 p.1) y - L (z10 p.1) y) ^ 2 := by
            have h2sq : ∑ y : Fin q, (Y (z00 p.1) p.2.1 y - Y (z10 p.1) p.2.2.1 y) ^ 2 ≤
                2 * (∑ y, (L (z00 p.1) y - L (z10 p.1) y) ^ 2) +
                2 * ∑ y, ((L (z00 p.1) y - L (z10 p.1) y) -
                  (Y (z00 p.1) p.2.1 y - Y (z10 p.1) p.2.2.1 y)) ^ 2 := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_le_sum (fun y _ => ?_)
              nlinarith [sq_nonneg (2 * (L (z00 p.1) y - L (z10 p.1) y) -
                (Y (z00 p.1) p.2.1 y - Y (z10 p.1) p.2.2.1 y))]
            linarith
          simp [hL_gt, hbig]
      · simp only [hne, ↓reduceIte]
        exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    have hsum := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpt p) (hwFull_prob.1 p))
    simp_rw [mul_add, Finset.sum_add_distrib] at hsum
    linarith [hpL_S_full, hedge_S_dis, herr_edge_S]
  have hLT_low : W_T - 64 * e_0 ≤ pL_T := by
    have hpL_T_full : pL_T = ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        wFull p *
          (if 1 / 4 < ∑ y : Fin q, (L (z00 p.1) y - L (z01 p.1) y) ^ 2 then (1 : ℝ) else 0) := by
      dsimp [pL_T, wFull]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun xx _ => ?_)
      have hss : (∑ ss : Ξ × Ξ × Ξ × Ξ,
          ((q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * ξLaw ss.1 * ξLaw ss.2.1 *
            ξLaw ss.2.2.1 * ξLaw ss.2.2.2) *
          (if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z01 xx) y) ^ 2 then (1 : ℝ) else 0)) =
          (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
            (if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z01 xx) y) ^ 2 then (1 : ℝ) else 0) := by
        rw [← Finset.sum_mul, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
        have h1 : ∑ s1 : Ξ, ∑ s2 : Ξ, ∑ s3 : Ξ, ∑ s4 : Ξ,
            (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * ξLaw s1 * ξLaw s2 * ξLaw s3 * ξLaw s4 =
            (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) := by
          have hpt : ∀ s1 s2 s3 s4 : Ξ,
              (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * ξLaw s1 * ξLaw s2 * ξLaw s3 * ξLaw s4 =
              (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * (ξLaw s1 * (ξLaw s2 * (ξLaw s3 * ξLaw s4))) :=
            fun _ _ _ _ => by ring
          simp_rw [hpt, ← Finset.mul_sum, hξ.2, mul_one]
        rw [h1]
      exact hss.symm
    have hpt : ∀ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        (if f (z00 p.1) p.2.1 ≠ f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0) ≤
        (if 1 / 4 < ∑ y : Fin q, (L (z00 p.1) y - L (z01 p.1) y) ^ 2 then (1 : ℝ) else 0) +
        (if 1 / 16 ≤ ∑ y : Fin q, ((L (z00 p.1) y - L (z01 p.1) y) -
          (Y (z00 p.1) p.2.1 y - Y (z01 p.1) p.2.2.2.1 y)) ^ 2 then (1 : ℝ) else 0) := by
      intro p
      by_cases hne : f (z00 p.1) p.2.1 ≠ f (z01 p.1) p.2.2.2.1
      · simp only [hne, ↓reduceIte]
        by_cases hbig : 1 / 16 ≤ ∑ y : Fin q, ((L (z00 p.1) y - L (z01 p.1) y) -
            (Y (z00 p.1) p.2.1 y - Y (z01 p.1) p.2.2.2.1 y)) ^ 2
        · simp only [hbig, ↓reduceIte]
          have hnn : 0 ≤ (if 1 / 4 < ∑ y, (L (z00 p.1) y - L (z01 p.1) y) ^ 2 then
              (1 : ℝ) else 0) := by split_ifs <;> norm_num
          linarith
        · have hsm : ∑ y, ((L (z00 p.1) y - L (z01 p.1) y) -
              (Y (z00 p.1) p.2.1 y - Y (z01 p.1) p.2.2.2.1 y)) ^ 2 < 1 / 16 := lt_of_not_ge hbig
          have hY2 : ∑ y : Fin q, (Y (z00 p.1) p.2.1 y - Y (z01 p.1) p.2.2.2.1 y) ^ 2 = 2 := by
            have hpt_y : ∀ y : Fin q, (Y (z00 p.1) p.2.1 y - Y (z01 p.1) p.2.2.2.1 y) ^ 2 =
                (if y = f (z00 p.1) p.2.1 then (1 : ℝ) else 0) +
                (if y = f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0) := by
              intro y; dsimp [Y]
              by_cases h1 : f (z00 p.1) p.2.1 = y <;> by_cases h2 : f (z01 p.1) p.2.2.2.1 = y
              · exfalso; exact hne (h1.trans h2.symm)
              · simp [h1, h2, eq_comm]
              · simp [h1, h2, eq_comm]
              · simp [h1, h2, eq_comm]
            rw [Finset.sum_congr rfl (fun y _ => hpt_y y), Finset.sum_add_distrib]
            simp
          have hL_gt : 1 / 4 < ∑ y : Fin q, (L (z00 p.1) y - L (z01 p.1) y) ^ 2 := by
            have h2sq : ∑ y : Fin q, (Y (z00 p.1) p.2.1 y - Y (z01 p.1) p.2.2.2.1 y) ^ 2 ≤
                2 * (∑ y, (L (z00 p.1) y - L (z01 p.1) y) ^ 2) +
                2 * ∑ y, ((L (z00 p.1) y - L (z01 p.1) y) -
                  (Y (z00 p.1) p.2.1 y - Y (z01 p.1) p.2.2.2.1 y)) ^ 2 := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_le_sum (fun y _ => ?_)
              nlinarith [sq_nonneg (2 * (L (z00 p.1) y - L (z01 p.1) y) -
                (Y (z00 p.1) p.2.1 y - Y (z01 p.1) p.2.2.2.1 y))]
            linarith
          simp [hL_gt, hbig]
      · simp only [hne, ↓reduceIte]
        exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    have hsum := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpt p) (hwFull_prob.1 p))
    simp_rw [mul_add, Finset.sum_add_distrib] at hsum
    linarith [hpL_T_full, hedge_T_dis, herr_edge_T]
  -- 5) Independence of `L_S` and `L_T` via `splitCoordEquiv`
  have hindep_L : pL_S * pL_T =
      ∑ xx : (Fin d → Fin q) × (Fin d → Fin q), (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
        ((if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z10 xx) y) ^ 2 then (1 : ℝ) else 0) *
         (if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z01 xx) y) ^ 2 then (1 : ℝ) else 0)) := by
    let eSC := splitCoordEquiv q S
    let ePair : (Fin d → Fin q) × (Fin d → Fin q) ≃
        (((i : {i // i ∈ S}) → Fin q) × ((i : {i // i ∈ S}) → Fin q)) ×
        (((j : {j // j ∉ S}) → Fin q) × ((j : {j // j ∉ S}) → Fin q)) :=
      (Equiv.prodCongr eSC eSC).trans
        { toFun := fun abcd => ((abcd.1.1, abcd.2.1), (abcd.1.2, abcd.2.2))
          invFun := fun acbd => ((acbd.1.1, acbd.2.1), (acbd.1.2, acbd.2.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hdepS : ∀ x1 x2 x1' x2' : Fin d → Fin q,
        (∀ i ∈ S, x1 i = x1' i ∧ x2 i = x2' i) →
        (∑ y : Fin q, (L (z00 (x1, x2)) y - L (z10 (x1, x2)) y) ^ 2) =
        ∑ y : Fin q, (L (z00 (x1', x2')) y - L (z10 (x1', x2')) y) ^ 2 := by
      intro x1 x2 x1' x2' hag
      refine Finset.sum_congr rfl (fun y _ => ?_)
      have hdiff_eq : L (z00 (x1, x2)) y - L (z10 (x1, x2)) y =
          ∑ i ∈ S, (g_coord i x1 y - g_coord i x2 y) := by
        dsimp [L, z00, z10]
        rw [hη_props.2.2.2.2.2 x1 (merge S x2 x1) y]
        have heq1 : (∑ i : Fin d, g_coord i x1 y) - ∑ i : Fin d, g_coord i (merge S x2 x1) y =
            ∑ i : Fin d, (g_coord i x1 y - g_coord i (merge S x2 x1) y) :=
          (Finset.sum_sub_distrib _ _).symm
        have hpt : ∀ i : Fin d, g_coord i x1 y - g_coord i (merge S x2 x1) y =
            if i ∈ S then g_coord i x1 y - g_coord i x2 y else 0 := by
          intro i; by_cases hi : i ∈ S
          · simp only [hi, ↓reduceIte]
            rw [g_coord_depends_only_on_i hq0 i Ybar (by simp [merge, hi]) y]
          · simp only [hi, ↓reduceIte]
            rw [g_coord_depends_only_on_i hq0 i Ybar (by simp [merge, hi]) y, sub_self]
        rw [show μ x1 y + (∑ i : Fin d, g_coord i x1 y) -
            (μ x1 y + ∑ i : Fin d, g_coord i (merge S x2 x1) y) =
            (∑ i : Fin d, g_coord i x1 y) - ∑ i : Fin d, g_coord i (merge S x2 x1) y from by ring,
          heq1, Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_ite_mem, Finset.univ_inter]
      have hdiff_eq' : L (z00 (x1', x2')) y - L (z10 (x1', x2')) y =
          ∑ i ∈ S, (g_coord i x1' y - g_coord i x2' y) := by
        dsimp [L, z00, z10]
        rw [hη_props.2.2.2.2.2 x1' (merge S x2' x1') y]
        have heq1 : (∑ i : Fin d, g_coord i x1' y) - ∑ i : Fin d, g_coord i (merge S x2' x1') y =
            ∑ i : Fin d, (g_coord i x1' y - g_coord i (merge S x2' x1') y) :=
          (Finset.sum_sub_distrib _ _).symm
        have hpt : ∀ i : Fin d, g_coord i x1' y - g_coord i (merge S x2' x1') y =
            if i ∈ S then g_coord i x1' y - g_coord i x2' y else 0 := by
          intro i; by_cases hi : i ∈ S
          · simp only [hi, ↓reduceIte]
            rw [g_coord_depends_only_on_i hq0 i Ybar (by simp [merge, hi]) y]
          · simp only [hi, ↓reduceIte]
            rw [g_coord_depends_only_on_i hq0 i Ybar (by simp [merge, hi]) y, sub_self]
        rw [show μ x1' y + (∑ i : Fin d, g_coord i x1' y) -
            (μ x1' y + ∑ i : Fin d, g_coord i (merge S x2' x1') y) =
            (∑ i : Fin d, g_coord i x1' y) -
              ∑ i : Fin d, g_coord i (merge S x2' x1') y from by ring,
          heq1, Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_ite_mem, Finset.univ_inter]
      rw [hdiff_eq, hdiff_eq']
      congr 1
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [g_coord_depends_only_on_i hq0 i Ybar (hag i hi).1 y,
        g_coord_depends_only_on_i hq0 i Ybar (hag i hi).2 y]
    have hdepT : ∀ x1 x2 x1' x2' : Fin d → Fin q,
        (∀ j ∉ S, x1 j = x1' j ∧ x2 j = x2' j) →
        (∑ y : Fin q, (L (z00 (x1, x2)) y - L (z01 (x1, x2)) y) ^ 2) =
        ∑ y : Fin q, (L (z00 (x1', x2')) y - L (z01 (x1', x2')) y) ^ 2 := by
      intro x1 x2 x1' x2' hag
      refine Finset.sum_congr rfl (fun y _ => ?_)
      have hdiff_eq : L (z00 (x1, x2)) y - L (z01 (x1, x2)) y =
          ∑ j ∈ Sᶜ, (g_coord j x1 y - g_coord j x2 y) := by
        dsimp [L, z00, z01]
        rw [hη_props.2.2.2.2.2 x1 (merge S x1 x2) y]
        have heq1 : (∑ i : Fin d, g_coord i x1 y) - ∑ i : Fin d, g_coord i (merge S x1 x2) y =
            ∑ i : Fin d, (g_coord i x1 y - g_coord i (merge S x1 x2) y) :=
          (Finset.sum_sub_distrib _ _).symm
        have hpt : ∀ i : Fin d, g_coord i x1 y - g_coord i (merge S x1 x2) y =
            if i ∈ Sᶜ then g_coord i x1 y - g_coord i x2 y else 0 := by
          intro i; by_cases hi : i ∈ S
          · have hnc : i ∉ Sᶜ := Finset.notMem_compl.mpr hi
            simp only [hnc, ↓reduceIte]
            rw [g_coord_depends_only_on_i hq0 i Ybar (by simp [merge, hi]) y, sub_self]
          · have hc : i ∈ Sᶜ := Finset.mem_compl.mpr hi
            simp only [hc, ↓reduceIte]
            rw [g_coord_depends_only_on_i hq0 i Ybar (by simp [merge, hi]) y]
        rw [show μ x1 y + (∑ i : Fin d, g_coord i x1 y) -
            (μ x1 y + ∑ i : Fin d, g_coord i (merge S x1 x2) y) =
            (∑ i : Fin d, g_coord i x1 y) - ∑ i : Fin d, g_coord i (merge S x1 x2) y from by ring,
          heq1, Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_ite_mem, Finset.univ_inter]
      have hdiff_eq' : L (z00 (x1', x2')) y - L (z01 (x1', x2')) y =
          ∑ j ∈ Sᶜ, (g_coord j x1' y - g_coord j x2' y) := by
        dsimp [L, z00, z01]
        rw [hη_props.2.2.2.2.2 x1' (merge S x1' x2') y]
        have heq1 : (∑ i : Fin d, g_coord i x1' y) - ∑ i : Fin d, g_coord i (merge S x1' x2') y =
            ∑ i : Fin d, (g_coord i x1' y - g_coord i (merge S x1' x2') y) :=
          (Finset.sum_sub_distrib _ _).symm
        have hpt : ∀ i : Fin d, g_coord i x1' y - g_coord i (merge S x1' x2') y =
            if i ∈ Sᶜ then g_coord i x1' y - g_coord i x2' y else 0 := by
          intro i; by_cases hi : i ∈ S
          · have hnc : i ∉ Sᶜ := Finset.notMem_compl.mpr hi
            simp only [hnc, ↓reduceIte]
            rw [g_coord_depends_only_on_i hq0 i Ybar (by simp [merge, hi]) y, sub_self]
          · have hc : i ∈ Sᶜ := Finset.mem_compl.mpr hi
            simp only [hc, ↓reduceIte]
            rw [g_coord_depends_only_on_i hq0 i Ybar (by simp [merge, hi]) y]
        rw [show μ x1' y + (∑ i : Fin d, g_coord i x1' y) -
            (μ x1' y + ∑ i : Fin d, g_coord i (merge S x1' x2') y) =
            (∑ i : Fin d, g_coord i x1' y) -
              ∑ i : Fin d, g_coord i (merge S x1' x2') y from by ring,
          heq1, Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_ite_mem, Finset.univ_inter]
      rw [hdiff_eq, hdiff_eq']
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' := Finset.mem_compl.mp hj
      rw [g_coord_depends_only_on_i hq0 j Ybar (hag j hj').1 y,
        g_coord_depends_only_on_i hq0 j Ybar (hag j hj').2 y]
    let fS : (((i : {i // i ∈ S}) → Fin q) × ((i : {i // i ∈ S}) → Fin q)) → ℝ := fun a12 =>
      let xx := ePair.symm (a12, (fun _ => ⟨0, hq0⟩, fun _ => ⟨0, hq0⟩))
      if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z10 xx) y) ^ 2 then 1 else 0
    let fT : (((j : {j // j ∉ S}) → Fin q) × ((j : {j // j ∉ S}) → Fin q)) → ℝ := fun b12 =>
      let xx := ePair.symm ((fun _ => ⟨0, hq0⟩, fun _ => ⟨0, hq0⟩), b12)
      if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z01 xx) y) ^ 2 then 1 else 0
    have hfS_eq : ∀ xx, (if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z10 xx) y) ^ 2 then
        (1 : ℝ) else 0) = fS (ePair xx).1 := fun xx => by
      dsimp [fS]
      have h1 := hdepS xx.1 xx.2 (ePair.symm ((ePair xx).1,
        (fun _ => ⟨0, hq0⟩, fun _ => ⟨0, hq0⟩))).1
        (ePair.symm ((ePair xx).1, (fun _ => ⟨0, hq0⟩, fun _ => ⟨0, hq0⟩))).2
        (fun i hi => by simp [ePair, eSC, splitCoordEquiv, hi])
      rw [h1]
    have hfT_eq : ∀ xx, (if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z01 xx) y) ^ 2 then
        (1 : ℝ) else 0) = fT (ePair xx).2 := fun xx => by
      dsimp [fT]
      have h1 := hdepT xx.1 xx.2 (ePair.symm ((fun _ => ⟨0, hq0⟩, fun _ => ⟨0, hq0⟩),
        (ePair xx).2)).1
        (ePair.symm ((fun _ => ⟨0, hq0⟩, fun _ => ⟨0, hq0⟩), (ePair xx).2)).2
        (fun j hj => by simp [ePair, eSC, splitCoordEquiv, hj])
      rw [h1]
    have hcard_S : (Fintype.card (((i : {i // i ∈ S}) → Fin q) ×
        ((i : {i // i ∈ S}) → Fin q)) : ℝ) = (q : ℝ) ^ (2 * S.card) := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      push_cast; rw [← pow_add, two_mul]
    have hcard_T : (Fintype.card (((j : {j // j ∉ S}) → Fin q) ×
        ((j : {j // j ∉ S}) → Fin q)) : ℝ) = (q : ℝ) ^ (2 * (Sᶜ).card) := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      push_cast
      have hcc : Fintype.card {j : Fin d // j ∉ S} = (Sᶜ).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight (fun j => (Finset.mem_compl).symm))
      rw [hcc, ← pow_add, two_mul]
    have hpow_ST : (q : ℝ) ^ (2 * S.card) * (q : ℝ) ^ (2 * (Sᶜ).card) = ((q ^ d : ℕ) : ℝ) ^ 2 := by
      rw [← pow_add, ← mul_add, Finset.card_add_card_compl]
      push_cast; rw [pow_mul, mul_comm 2 d, pow_mul]
    have hpS_fact : pL_S = (∑ a12, fS a12) / (q : ℝ) ^ (2 * S.card) := by
      dsimp [pL_S]
      simp_rw [hfS_eq]
      rw [← Finset.mul_sum, ← Equiv.sum_comp ePair.symm, Fintype.sum_prod_type]
      simp_rw [ePair.apply_symm_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.sum_mul, hcard_T]
      have hq_inv : (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) = 1 / ((q ^ d : ℕ) : ℝ) ^ 2 := by
        push_cast; rw [sub_eq_add_neg, zpow_add₀ hq_posR.ne', zpow_neg, zpow_natCast]
        field [(pow_pos hq_posR d).ne']
      rw [hq_inv, ← hpow_ST]
      field_simp [(pow_pos hq_posR (2 * S.card)).ne', (pow_pos hq_posR (2 * (Sᶜ).card)).ne']
    have hpT_fact : pL_T = (∑ b12, fT b12) / (q : ℝ) ^ (2 * (Sᶜ).card) := by
      dsimp [pL_T]
      simp_rw [hfT_eq]
      rw [← Finset.mul_sum, ← Equiv.sum_comp ePair.symm, Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [ePair.apply_symm_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.sum_mul, hcard_S]
      have hq_inv : (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) = 1 / ((q ^ d : ℕ) : ℝ) ^ 2 := by
        push_cast; rw [sub_eq_add_neg, zpow_add₀ hq_posR.ne', zpow_neg, zpow_natCast]
        field [(pow_pos hq_posR d).ne']
      rw [hq_inv, ← hpow_ST]
      field_simp [(pow_pos hq_posR (2 * S.card)).ne', (pow_pos hq_posR (2 * (Sᶜ).card)).ne']
    have hboth_fact : (∑ xx, (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
        ((if 1 / 4 < ∑ y, (L (z00 xx) y - L (z10 xx) y) ^ 2 then (1 : ℝ) else 0) *
         (if 1 / 4 < ∑ y, (L (z00 xx) y - L (z01 xx) y) ^ 2 then (1 : ℝ) else 0))) =
        ((∑ a12, fS a12) * (∑ b12, fT b12)) / ((q ^ d : ℕ) : ℝ) ^ 2 := by
      simp_rw [hfS_eq, hfT_eq]
      rw [← Finset.mul_sum, ← Equiv.sum_comp ePair.symm, Fintype.sum_prod_type]
      simp_rw [ePair.apply_symm_apply, ← Finset.mul_sum, ← Finset.sum_mul]
      have hq_inv : (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) = 1 / ((q ^ d : ℕ) : ℝ) ^ 2 := by
        push_cast; rw [sub_eq_add_neg, zpow_add₀ hq_posR.ne', zpow_neg, zpow_natCast]
        field [(pow_pos hq_posR d).ne']
      rw [hq_inv]; ring
    rw [hpS_fact, hpT_fact, hboth_fact, ← hpow_ST]
    ring
  -- 6) Bound `pL_S * pL_T ≤ 144 * e_0`
  have hpL_prod : pL_S * pL_T ≤ 144 * e_0 := by
    have hjoint_le : ∑ xx : (Fin d → Fin q) × (Fin d → Fin q), (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
        ((if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z10 xx) y) ^ 2 then (1 : ℝ) else 0) *
         (if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z01 xx) y) ^ 2 then (1 : ℝ) else 0)) ≤
        (∑ p, wFull p * (if f (z00 p.1) p.2.1 ≠ f (z10 p.1) p.2.2.1 ∧
          f (z00 p.1) p.2.1 ≠ f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0)) +
        (∑ p, wFull p * (if 1 / 16 ≤ ∑ y, ((L (z00 p.1) y - L (z10 p.1) y) -
          (Y (z00 p.1) p.2.1 y - Y (z10 p.1) p.2.2.1 y)) ^ 2 then (1 : ℝ) else 0)) +
        (∑ p, wFull p * (if 1 / 16 ≤ ∑ y, ((L (z00 p.1) y - L (z01 p.1) y) -
          (Y (z00 p.1) p.2.1 y - Y (z01 p.1) p.2.2.2.1 y)) ^ 2 then (1 : ℝ) else 0)) := by
      have hlhs_full : (∑ xx : (Fin d → Fin q) × (Fin d → Fin q), (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
          ((if 1 / 4 < ∑ y, (L (z00 xx) y - L (z10 xx) y) ^ 2 then (1 : ℝ) else 0) *
           (if 1 / 4 < ∑ y, (L (z00 xx) y - L (z01 xx) y) ^ 2 then (1 : ℝ) else 0))) =
          ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ), wFull p *
            ((if 1 / 4 < ∑ y, (L (z00 p.1) y - L (z10 p.1) y) ^ 2 then (1 : ℝ) else 0) *
             (if 1 / 4 < ∑ y, (L (z00 p.1) y - L (z01 p.1) y) ^ 2 then (1 : ℝ) else 0)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun xx _ => ?_)
        have hss : (∑ ss : Ξ × Ξ × Ξ × Ξ, wFull (xx, ss) *
            ((if 1 / 4 < ∑ y, (L (z00 xx) y - L (z10 xx) y) ^ 2 then (1 : ℝ) else 0) *
             (if 1 / 4 < ∑ y, (L (z00 xx) y - L (z01 xx) y) ^ 2 then (1 : ℝ) else 0))) =
            (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
              ((if 1 / 4 < ∑ y, (L (z00 xx) y - L (z10 xx) y) ^ 2 then (1 : ℝ) else 0) *
               (if 1 / 4 < ∑ y, (L (z00 xx) y - L (z01 xx) y) ^ 2 then (1 : ℝ) else 0)) := by
          rw [← Finset.sum_mul, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
          have h1 : ∑ s1 : Ξ, ∑ s2 : Ξ, ∑ s3 : Ξ, ∑ s4 : Ξ, wFull (xx, (s1, s2, s3, s4)) =
              (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) := by
            have hpt : ∀ s1 s2 s3 s4 : Ξ, wFull (xx, (s1, s2, s3, s4)) =
                (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * (ξLaw s1 * (ξLaw s2 * (ξLaw s3 * ξLaw s4))) :=
              fun _ _ _ _ => by dsimp [wFull]; ring
            simp_rw [hpt, ← Finset.mul_sum, hξ.2, mul_one]
          rw [h1]
        exact hss.symm
      rw [hlhs_full, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left ?_ (hwFull_prob.1 p))
      by_cases hS_big : 1 / 4 < ∑ y : Fin q, (L (z00 p.1) y - L (z10 p.1) y) ^ 2
      · by_cases hT_big : 1 / 4 < ∑ y : Fin q, (L (z00 p.1) y - L (z01 p.1) y) ^ 2
        · simp only [hS_big, hT_big, ↓reduceIte, mul_one]
          by_cases heS : 1 / 16 ≤ ∑ y, ((L (z00 p.1) y - L (z10 p.1) y) -
              (Y (z00 p.1) p.2.1 y - Y (z10 p.1) p.2.2.1 y)) ^ 2
          · simp only [heS, ↓reduceIte]
            have hnn1 : 0 ≤ (if f (z00 p.1) p.2.1 ≠ f (z10 p.1) p.2.2.1 ∧
                f (z00 p.1) p.2.1 ≠ f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0) := by
              split_ifs <;> norm_num
            have hnn2 : 0 ≤ (if 1 / 16 ≤ ∑ y, ((L (z00 p.1) y - L (z01 p.1) y) -
                (Y (z00 p.1) p.2.1 y - Y (z01 p.1) p.2.2.2.1 y)) ^ 2 then (1 : ℝ) else 0) := by
              split_ifs <;> norm_num
            linarith
          · by_cases heT : 1 / 16 ≤ ∑ y, ((L (z00 p.1) y - L (z01 p.1) y) -
                (Y (z00 p.1) p.2.1 y - Y (z01 p.1) p.2.2.2.1 y)) ^ 2
            · simp only [heT, ↓reduceIte]
              have hnn1 : 0 ≤ (if f (z00 p.1) p.2.1 ≠ f (z10 p.1) p.2.2.1 ∧
                  f (z00 p.1) p.2.1 ≠ f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0) := by
                split_ifs <;> norm_num
              have hnn2 : 0 ≤ (if 1 / 16 ≤ ∑ y, ((L (z00 p.1) y - L (z10 p.1) y) -
                  (Y (z00 p.1) p.2.1 y - Y (z10 p.1) p.2.2.1 y)) ^ 2 then (1 : ℝ) else 0) := by
                split_ifs <;> norm_num
              linarith
            · have hne_S : f (z00 p.1) p.2.1 ≠ f (z10 p.1) p.2.2.1 := by
                intro heq
                have hY0 : ∑ y, (Y (z00 p.1) p.2.1 y - Y (z10 p.1) p.2.2.1 y) ^ 2 = 0 := by
                  refine Finset.sum_eq_zero (fun y _ => by simp [Y, heq])
                have hL_le : ∑ y, (L (z00 p.1) y - L (z10 p.1) y) ^ 2 =
                    ∑ y, ((L (z00 p.1) y - L (z10 p.1) y) -
                      (Y (z00 p.1) p.2.1 y - Y (z10 p.1) p.2.2.1 y)) ^ 2 := by
                  refine Finset.sum_congr rfl (fun y _ => by simp [Y, heq])
                linarith [lt_of_not_ge heS]
              have hne_T : f (z00 p.1) p.2.1 ≠ f (z01 p.1) p.2.2.2.1 := by
                intro heq
                have hL_le : ∑ y, (L (z00 p.1) y - L (z01 p.1) y) ^ 2 =
                    ∑ y, ((L (z00 p.1) y - L (z01 p.1) y) -
                      (Y (z00 p.1) p.2.1 y - Y (z01 p.1) p.2.2.2.1 y)) ^ 2 := by
                  refine Finset.sum_congr rfl (fun y _ => by simp [Y, heq])
                linarith [lt_of_not_ge heT]
              simp only [hne_S, hne_T, and_self, ↓reduceIte]
              have hnn1 : 0 ≤ (if 1 / 16 ≤ ∑ y, ((L (z00 p.1) y - L (z10 p.1) y) -
                  (Y (z00 p.1) p.2.1 y - Y (z10 p.1) p.2.2.1 y)) ^ 2 then (1 : ℝ) else 0) := by
                split_ifs <;> norm_num
              have hnn2 : 0 ≤ (if 1 / 16 ≤ ∑ y, ((L (z00 p.1) y - L (z01 p.1) y) -
                  (Y (z00 p.1) p.2.1 y - Y (z01 p.1) p.2.2.2.1 y)) ^ 2 then (1 : ℝ) else 0) := by
                split_ifs <;> norm_num
              linarith
        · simp only [hT_big, ↓reduceIte, mul_zero]
          exact add_nonneg (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
            (by split_ifs <;> norm_num)
      · simp only [hS_big, ↓reduceIte, zero_mul]
        exact add_nonneg (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
          (by split_ifs <;> norm_num)
    linarith [hindep_L, hjoint_le, h16, herr_edge_S, herr_edge_T]
  by_cases hbigS : W_S ≤ 64 * e_0
  · calc
      W_S * W_T ≤ (64 * e_0) * 1 := mul_le_mul hbigS hW_T_le1 hW_T_nn (by positivity)
      _ ≤ 272 * e_0 := by linarith
  · by_cases hbigT : W_T ≤ 64 * e_0
    · calc
        W_S * W_T ≤ 1 * (64 * e_0) := mul_le_mul hW_S_le1 hbigT hW_T_nn (by positivity)
        _ ≤ 272 * e_0 := by linarith
    · have hS64 : 0 ≤ W_S - 64 * e_0 := sub_nonneg.mpr (le_of_not_ge hbigS)
      have hT64 : 0 ≤ W_T - 64 * e_0 := sub_nonneg.mpr (le_of_not_ge hbigT)
      have hm := mul_le_mul hLS_low hLT_low hT64 (by linarith)
      have hprod : (W_S - 64 * e_0) * (W_T - 64 * e_0) ≤ 144 * e_0 := le_trans hm hpL_prod
      have hsq_nn : 0 ≤ (64 * e_0) ^ 2 := sq_nonneg _
      nlinarith [hW_tot_le1, he0_nn]

private lemma subset_split_pair_count {d : ℕ} (i j : Fin d) (hne : i ≠ j) :
    4 * (Finset.univ.filter (fun S : Finset (Fin d) => i ∈ S ∧ j ∉ S)).card = 2 ^ d := by
  let A00 := Finset.univ.filter (fun S : Finset (Fin d) => i ∉ S ∧ j ∉ S)
  let A10 := Finset.univ.filter (fun S : Finset (Fin d) => i ∈ S ∧ j ∉ S)
  let A01 := Finset.univ.filter (fun S : Finset (Fin d) => i ∉ S ∧ j ∈ S)
  let A11 := Finset.univ.filter (fun S : Finset (Fin d) => i ∈ S ∧ j ∈ S)
  have h10_00 : A00.card = A10.card := Finset.card_nbij' (fun S => insert i S) (fun S => S.erase i)
    (fun S hS => by
      simp only [A00, A10, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact ⟨Finset.mem_insert_self i S, fun hj => hS.2 (Finset.mem_insert.mp hj |>.resolve_left
        hne.symm)⟩)
    (fun S hS => by
      simp only [A10, A00, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact ⟨Finset.notMem_erase i S, fun hj => hS.2 (Finset.mem_of_mem_erase hj)⟩)
    (fun S hS => by
      simp only [A00, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact Finset.erase_insert hS.1)
    (fun S hS => by
      simp only [A10, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact Finset.insert_erase hS.1)
  have h10_01 : A01.card = A10.card := Finset.card_nbij'
    (fun S => insert i (S.erase j)) (fun S => insert j (S.erase i))
    (fun S hS => by
      simp only [A01, A10, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact ⟨Finset.mem_insert_self i _, fun hj => by
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact hne rfl
        · exact Finset.notMem_erase j S hj'⟩)
    (fun S hS => by
      simp only [A10, A01, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact ⟨fun hi => by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hne rfl
        · exact Finset.notMem_erase i S hi', Finset.mem_insert_self j _⟩)
    (fun S hS => by
      simp only [A01, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      ext k
      by_cases hk1 : k = i <;> by_cases hk2 : k = j
      · subst hk1; exact (hne hk2).elim
      · subst hk1; simp [hS.1, hne]
      · subst hk2; simp [hS.2, Ne.symm hne]
      · simp [hk1, hk2])
    (fun S hS => by
      simp only [A10, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      ext k
      by_cases hk1 : k = i <;> by_cases hk2 : k = j
      · subst hk1; exact (hne hk2).elim
      · subst hk1; simp [hS.1, hne]
      · subst hk2; simp [hS.2, Ne.symm hne]
      · simp [hk1, hk2])
  have h10_11 : A11.card = A10.card := Finset.card_nbij' (fun S => S.erase j) (fun S => insert j S)
    (fun S hS => by
      simp only [A11, A10, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact ⟨Finset.mem_erase.mpr ⟨hne, hS.1⟩, Finset.notMem_erase j S⟩)
    (fun S hS => by
      simp only [A10, A11, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact ⟨Finset.mem_insert_of_mem hS.1, Finset.mem_insert_self j S⟩)
    (fun S hS => by
      simp only [A11, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact Finset.insert_erase hS.2)
    (fun S hS => by
      simp only [A10, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact Finset.erase_insert hS.2)
  have hu : (Finset.univ : Finset (Finset (Fin d))) = (A00 ∪ A10) ∪ (A01 ∪ A11) := by
    ext S
    simp only [A00, A10, A01, A11, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff]
    by_cases h1 : i ∈ S <;> by_cases h2 : j ∈ S <;> tauto
  have hd01 : Disjoint A00 A10 := by
    rw [Finset.disjoint_left]; intro S h1 h2
    exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hd23 : Disjoint A01 A11 := by
    rw [Finset.disjoint_left]; intro S h1 h2
    exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hdL : Disjoint (A00 ∪ A10) (A01 ∪ A11) := by
    rw [Finset.disjoint_left]; intro S h1 h2
    have hj1 : j ∉ S := by
      rcases Finset.mem_union.mp h1 with h | h <;> exact (Finset.mem_filter.mp h).2.2
    have hj2 : j ∈ S := by
      rcases Finset.mem_union.mp h2 with h | h <;> exact (Finset.mem_filter.mp h).2.2
    exact hj1 hj2
  have hcard_u : (Finset.univ : Finset (Finset (Fin d))).card = 2 ^ d := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  rw [hu, Finset.card_union_of_disjoint hdL, Finset.card_union_of_disjoint hd01,
    Finset.card_union_of_disjoint hd23, h10_00, h10_01, h10_11] at hcard_u
  omega

/-- Dimension-free §5.1 ANOVA Coloring Lemma (`C_d = 10^5 q^2`). -/
theorem coloring_lemma_5_1 {q d : ℕ} (hq : 32 ≤ q) (hd : 1 ≤ d)
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
    (ξLaw : Ξ → ℝ) (hξ : IsProbDist ξLaw)
    (f : (Fin d → Fin q) → Ξ → Fin q) :
    let lam : ℝ := 1 / ((q : ℝ) - 1)
    let η : ℝ := ∑ x : Fin d → Fin q, ∑ x' : Fin d → Fin q, ∑ s1 : Ξ, ∑ s2 : Ξ,
      (q : ℝ) ^ (-(d : ℤ)) * (∏ i : Fin d, if x' i = x i then 0 else lam) *
        ξLaw s1 * ξLaw s2 * (if f x s1 = f x' s2 then (1 : ℝ) else 0)
    ∃ (i : Fin d) (σ : Equiv.Perm (Fin q)),
      ∑ x : Fin d → Fin q, ∑ s : Ξ,
        (q : ℝ) ^ (-(d : ℤ)) * ξLaw s * (if f x s ≠ σ (x i) then (1 : ℝ) else 0) ≤
      (100000 * (q : ℝ) ^ 2) * η := by
  intro lam η
  have hq0 : 0 < q := by omega
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq0
  have hq_ge32 : (32 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hη_nn : 0 ≤ η := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun s1 _ => Finset.sum_nonneg (fun s2 _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (Finset.prod_nonneg (fun _ _ => by split_ifs <;> positivity))) (hξ.1 s1)) (hξ.1 s2))
        (by split_ifs <;> norm_num)))))
  by_cases hbig : 1 ≤ (100000 * (q : ℝ) ^ 2) * η
  · let i0 : Fin d := ⟨0, hd⟩
    refine ⟨i0, Equiv.refl (Fin q), le_trans ?_ hbig⟩
    have hpt : ∀ x : Fin d → Fin q, ∀ s : Ξ,
        (q : ℝ) ^ (-(d : ℤ)) * ξLaw s *
          (if f x s ≠ (Equiv.refl (Fin q)) (x i0) then (1 : ℝ) else 0) ≤
        (q : ℝ) ^ (-(d : ℤ)) * ξLaw s := fun x s =>
      mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (mul_nonneg (by positivity) (hξ.1 s))
    calc
      ∑ x : Fin d → Fin q, ∑ s : Ξ,
          (q : ℝ) ^ (-(d : ℤ)) * ξLaw s *
            (if f x s ≠ (Equiv.refl (Fin q)) (x i0) then (1 : ℝ) else 0) ≤
          ∑ x : Fin d → Fin q, ∑ s : Ξ, (q : ℝ) ^ (-(d : ℤ)) * ξLaw s :=
        Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun s _ => hpt x s))
      _ = 1 := by
        simp_rw [← Finset.mul_sum, hξ.2, mul_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast; rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_pos hq_posR d).ne']
  · have hη_lt : (100000 * (q : ℝ) ^ 2) * η < 1 := lt_of_not_ge hbig
    have hη_props := eta_ge_mu_and_e0 hq ξLaw hξ f
    dsimp only at hη_props
    let Y : (Fin d → Fin q) → Ξ → Fin q → ℝ := fun x s y => if f x s = y then 1 else 0
    let Ybar : (Fin d → Fin q) → Fin q → ℝ := fun x y => ∑ s : Ξ, ξLaw s * Y x s y
    let μ : (Fin d → Fin q) → Fin q → ℝ := anovaComp ∅ Ybar
    let g_coord : Fin d → (Fin d → Fin q) → Fin q → ℝ := fun i => anovaComp {i} Ybar
    let e_seed : ℝ := 1 - vecNormSqQ Ybar
    let res : ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => 2 ≤ S.card),
      vecNormSqQ (anovaComp S Ybar)
    let e_0 : ℝ := res + e_seed
    let Uq : (Fin d → Fin q) → Fin q → ℝ := fun _ _ => 1 / (q : ℝ)
    let W : Fin d → ℝ := fun i => vecNormSqQ (g_coord i)
    let Wtot : ℝ := ∑ i : Fin d, W i
    have he0_nn : 0 ≤ e_0 := hη_props.2.2.1
    have he0_le : e_0 ≤ 2 * (q : ℝ) * η := hη_props.2.2.2.2.2.2.2
    have he0_small : e_0 < 1 / (50000 * (q : ℝ)) := by
      have h1 : 2 * (q : ℝ) * η < 2 * (q : ℝ) * (1 / (100000 * (q : ℝ) ^ 2)) := by
        refine mul_lt_mul_of_pos_left ?_ (by positivity)
        rw [lt_div_iff₀ (by positivity)]; exact hη_lt
      have h2 : 2 * (q : ℝ) * (1 / (100000 * (q : ℝ) ^ 2)) = 1 / (50000 * (q : ℝ)) := by
        field [hq_posR.ne']
      linarith
    have hμ_diff_le : vecNormSqQ (fun x y => μ x y - Uq x y) < 1 / (100000 * (q : ℝ) ^ 2) := by
      have hlam_pos : 0 < lam := by
        dsimp [lam]; exact one_div_pos.mpr (by exact_mod_cast (by omega : 0 < q - 1))
      have hlam_diff_nn : 0 ≤ lam - lam ^ 3 := by
        have hlam_lt1 : lam < 1 := by
          dsimp [lam]; rw [div_lt_one (by exact_mod_cast (by omega : 0 < q - 1))]
          exact_mod_cast (by omega : 2 < q)
        have hsq : lam ^ 3 ≤ lam := by
          calc
            lam ^ 3 = lam * lam ^ 2 := by ring
            _ ≤ lam * 1 := mul_le_mul_of_nonneg_left (sq_le_one_iff_abs_le_one.mpr
                (abs_of_pos hlam_pos ▸ hlam_lt1.le)) hlam_pos.le
            _ = lam := mul_one _
        linarith
      have hmain := hη_props.2.2.2.2.2.2.1
      have h1 : vecNormSqQ (fun x y => μ x y - Uq x y) ≤
          (1 + lam) * vecNormSqQ (fun x y => μ x y - Uq x y) := by
        have hnn := vecNormSqQ_nonneg (fun x y => μ x y - Uq x y)
        linarith [mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 1 + lam) hnn]
      have h2 : vecNormSqQ (fun x y => μ x y - Uq x y) ≤ η := by
        nlinarith [mul_nonneg hlam_diff_nn he0_nn]
      have h3 : η < 1 / (100000 * (q : ℝ) ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]; exact hη_lt
      linarith
    -- Prove `Wtot > 3/4`
    have hWtot_gt : 3 / 4 < Wtot := by
      have hsplit_norm : vecNormSqQ Ybar = vecNormSqQ μ + Wtot + res := by
        rw [vecNormSqQ_anova_decomp hq0 Ybar]
        let U0 : Finset (Finset (Fin d)) := {∅}
        let U1 : Finset (Finset (Fin d)) :=
          Finset.univ.image (fun i : Fin d => ({i} : Finset (Fin d)))
        let U2 : Finset (Finset (Fin d)) :=
          Finset.univ.filter (fun U : Finset (Fin d) => 2 ≤ U.card)
        have hu_eq : (Finset.univ : Finset (Finset (Fin d))) = U0 ∪ (U1 ∪ U2) := by
          ext U
          simp only [U0, U1, U2, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_filter, true_and, true_iff]
          by_cases h0 : U.card = 0
          · left; exact Finset.card_eq_zero.mp h0
          · by_cases h1 : U.card = 1
            · right; left; obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1; exact ⟨i, hi.symm⟩
            · right; right; omega
        have hd0 : Disjoint U0 (U1 ∪ U2) := by
          rw [Finset.disjoint_left]; intro U h0 h12
          rw [Finset.mem_singleton.mp h0] at h12
          simp only [U1, U2, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and] at h12
          rcases h12 with ⟨i, hi⟩ | hc
          · exact Finset.singleton_ne_empty i hi
          · simp at hc
        have hd12 : Disjoint U1 U2 := by
          rw [Finset.disjoint_left]; intro U h1 h2
          rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
          have hc := (Finset.mem_filter.mp h2).2; simp at hc
        rw [hu_eq, Finset.sum_union hd0, Finset.sum_union hd12]
        have hs0 : ∑ U ∈ U0, vecNormSqQ (anovaComp U Ybar) = vecNormSqQ μ := by simp [U0, μ]
        have hs1 : ∑ U ∈ U1, vecNormSqQ (anovaComp U Ybar) = Wtot := by
          dsimp [U1, Wtot, W]
          rw [Finset.sum_image (fun i₁ _ i₂ _ h => Finset.singleton_injective h)]
        rw [hs0, hs1, add_assoc]
      have hμ_norm : vecNormSqQ μ = 1 / (q : ℝ) + vecNormSqQ (fun x y => μ x y - Uq x y) := by
        have horth : vecInnerQ Uq (fun x y => μ x y - Uq x y) = 0 := by
          unfold vecInnerQ
          have hpt : ∀ x : Fin d → Fin q, ∑ y : Fin q, Uq x y * (μ x y - Uq x y) = 0 := fun x => by
            dsimp [Uq]
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, hη_props.2.2.2.2.1 x,
              Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            field [hq_posR.ne']
          simp_rw [hpt, Finset.sum_const_zero, mul_zero]
        have hUq_norm : vecNormSqQ Uq = 1 / (q : ℝ) := by
          unfold vecNormSqQ vecInnerQ Uq
          simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul]
          have hq_pow : (q : ℝ) ^ (-(d : ℤ)) * ((q ^ d : ℕ) : ℝ) = 1 := by
            push_cast; rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hq_posR d).ne']
          calc
            (q : ℝ) ^ (-(d : ℤ)) * (((q ^ d : ℕ) : ℝ) * ((q : ℝ) * (1 / (q : ℝ) * (1 / (q : ℝ))))) =
                ((q : ℝ) ^ (-(d : ℤ)) * ((q ^ d : ℕ) : ℝ)) *
                  ((q : ℝ) * (1 / (q : ℝ) * (1 / (q : ℝ)))) := by ring
            _ = 1 * (1 / (q : ℝ)) := by rw [hq_pow]; field_simp [hq_posR.ne']
            _ = 1 / (q : ℝ) := one_mul _
        have hsplit_mu : μ = fun x y => Uq x y + (μ x y - Uq x y) := by ext x y; ring
        unfold vecNormSqQ at hUq_norm ⊢
        conv_lhs => rw [hsplit_mu]
        rw [vecInnerQ_add_left, vecInnerQ_add_right, vecInnerQ_add_right, horth,
          vecInnerQ_symm (fun x y => μ x y - Uq x y) Uq, horth, hUq_norm]
        ring
      have h1q : 1 / (q : ℝ) ≤ 1 / 32 := by
        rw [div_le_div_iff₀ hq_posR (by norm_num)]; linarith
      have hsmall1 : 1 / (100000 * (q : ℝ) ^ 2) ≤ 1 / (100000 * 32 ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hq_ge32]
      have hsmall2 : 1 / (50000 * (q : ℝ)) ≤ 1 / (50000 * 32) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have hW_eq : Wtot = 1 - 1 / (q : ℝ) - vecNormSqQ (fun x y => μ x y - Uq x y) - e_0 := by
        unfold e_0 e_seed at *
        linarith [hsplit_norm, hμ_norm]
      linarith
    -- Random subset split: `Wtot - W iStar ≤ 1500 * e_0`
    obtain ⟨iStar, _, hiStar⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty hd) W
    have hW_max : ∀ i : Fin d, W i ≤ W iStar := fun i => by
      rw [hiStar]; exact Finset.le_sup' W (Finset.mem_univ i)
    have hsplit_var : Wtot - W iStar ≤ 1500 * e_0 := by
      have hsum_subsets : ∑ S : Finset (Fin d), (∑ i ∈ S, W i) * (∑ j ∈ Sᶜ, W j) =
          ((2 ^ d : ℕ) : ℝ) / 4 * (Wtot ^ 2 - ∑ i : Fin d, W i ^ 2) := by
        have hlhs : ∑ S : Finset (Fin d), (∑ i ∈ S, W i) * (∑ j ∈ Sᶜ, W j) =
            ∑ i : Fin d, ∑ j : Fin d, (W i * W j) *
              ((Finset.univ.filter (fun S : Finset (Fin d) => i ∈ S ∧ j ∉ S)).card : ℝ) := by
          have hpt : ∀ S : Finset (Fin d), (∑ i ∈ S, W i) * (∑ j ∈ Sᶜ, W j) =
              ∑ i : Fin d, ∑ j : Fin d,
                if i ∈ S ∧ j ∉ S then W i * W j else 0 := fun S => by
            rw [← Finset.sum_ite_mem Finset.univ S, Finset.univ_inter]
            have h2 : ∑ j ∈ Sᶜ, W j = ∑ j : Fin d, if j ∉ S then W j else 0 := by
              rw [← Finset.sum_ite_mem Finset.univ (Sᶜ), Finset.univ_inter]
              refine Finset.sum_congr rfl (fun j _ => by simp [Finset.mem_compl])
            rw [h2, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun i _ => by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j _ => by
                by_cases h1 : i ∈ S <;> by_cases h2 : j ∉ S <;> simp [h1, h2]))
          rw [Finset.sum_congr rfl (fun S _ => hpt S), Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => by
            rw [← Finset.sum_ite_mem Finset.univ
              (Finset.univ.filter (fun S : Finset (Fin d) => i ∈ S ∧ j ∉ S))]
            simp only [Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm])
        have hdiag_split : ∑ i : Fin d, ∑ j : Fin d, (W i * W j) *
            ((Finset.univ.filter (fun S : Finset (Fin d) => i ∈ S ∧ j ∉ S)).card : ℝ) =
            ((2 ^ d : ℕ) : ℝ) / 4 * (∑ i : Fin d, ∑ j : Fin d,
              if i = j then 0 else W i * W j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases heq : i = j
          · subst heq
            have h0 : (Finset.univ.filter (fun S : Finset (Fin d) => i ∈ S ∧ i ∉ S)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro S hS
              have hc := (Finset.mem_filter.mp hS).2
              exact hc.2 hc.1
            simp [h0]
          · simp only [heq, ↓reduceIte]
            have hc : (4 : ℝ) * ((Finset.univ.filter (fun S : Finset (Fin d) =>
                i ∈ S ∧ j ∉ S)).card : ℝ) = ((2 ^ d : ℕ) : ℝ) := by
              exact_mod_cast subset_split_pair_count i j heq
            linarith
        have hoff_eq : (∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else W i * W j) =
            Wtot ^ 2 - ∑ i : Fin d, W i ^ 2 := by
          have htot : Wtot ^ 2 = ∑ i : Fin d, ∑ j : Fin d, W i * W j := by
            unfold Wtot; rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
          have hdiag : ∑ i : Fin d, W i ^ 2 = ∑ i : Fin d, ∑ j : Fin d,
              if i = j then W i * W j else 0 := by
            refine Finset.sum_congr rfl (fun i _ => by
              rw [Finset.sum_eq_single i]
              · simp [sq]
              · intro j _ hne; simp [Ne.symm hne]
              · intro hk; exact (hk (Finset.mem_univ _)).elim)
          rw [htot, hdiag, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun i _ => by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun j _ => by by_cases h : i = j <;> simp [h]))
        rw [hlhs, hdiag_split, hoff_eq]
      have hrect_all : ∑ S : Finset (Fin d), (∑ i ∈ S, W i) * (∑ j ∈ Sᶜ, W j) ≤
          ((2 ^ d : ℕ) : ℝ) * (272 * e_0) := by
        calc
          ∑ S : Finset (Fin d), (∑ i ∈ S, W i) * (∑ j ∈ Sᶜ, W j) ≤
              ∑ _S : Finset (Fin d), (272 * e_0) :=
            Finset.sum_le_sum (fun S _ => rect_WS_WT_le_272 hq ξLaw hξ f S)
          _ = ((2 ^ d : ℕ) : ℝ) * (272 * e_0) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset,
              Fintype.card_fin, nsmul_eq_mul]
      have h2d_pos : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := by positivity
      have hW_diff : Wtot ^ 2 - ∑ i : Fin d, W i ^ 2 ≤ 1088 * e_0 := by
        rw [hsum_subsets] at hrect_all
        nlinarith [div_mul_cancel₀ ((2 ^ d : ℕ) : ℝ) (by norm_num : (4 : ℝ) ≠ 0)]
      have hsum_sq_le : ∑ i : Fin d, W i ^ 2 ≤ Wtot * W iStar := by
        calc
          ∑ i : Fin d, W i ^ 2 ≤ ∑ i : Fin d, W i * W iStar :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hW_max i)
              (vecNormSqQ_nonneg _))
          _ = Wtot * W iStar := by rw [← Finset.sum_mul]
      have hmul_le : Wtot * (Wtot - W iStar) ≤ 1088 * e_0 := by linarith
      have hW_diff_nn : 0 ≤ Wtot - W iStar := by
        have hle := Finset.single_le_sum (fun i _ => vecNormSqQ_nonneg (g_coord i))
          (Finset.mem_univ iStar)
        linarith
      nlinarith
    -- Modal predictor from coordinate `iStar`
    let P_iStar : (Fin d → Fin q) → Fin q → ℝ := fun x y => μ x y + g_coord iStar x y
    have hPi_eq : P_iStar = applyCoordList
        (fun j => if j ∈ ({iStar} : Finset (Fin d)) then id else avgCoordOp j)
        (List.finRange d) Ybar := by
      ext x y
      have h1 := coord_proj_eq_anova_sum hq0 (List.finRange d) (List.nodup_finRange d) {iStar}
        Ybar x y
      have hinter : (List.finRange d).toFinset ∩ {iStar} = ({iStar} : Finset (Fin d)) := by
        ext k; simp [List.mem_finRange]
      rw [hinter] at h1
      have hpow_1 : ({iStar} : Finset (Fin d)).powerset = {∅, {iStar}} := by
        ext U
        simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton,
          Finset.subset_singleton_iff]
      rw [hpow_1, Finset.sum_pair (Finset.singleton_ne_empty iStar).symm] at h1
      exact h1
    have hPi_nn : ∀ x y, 0 ≤ P_iStar x y := by
      rw [hPi_eq]
      have hgen : ∀ (l : List (Fin d)) (φ : (Fin d → Fin q) → Fin q → ℝ),
          (∀ x' y', 0 ≤ φ x' y') → ∀ x' y',
            0 ≤ applyCoordList (fun j => if j ∈ ({iStar} : Finset (Fin d)) then id
              else avgCoordOp j) l φ x' y' := by
        intro l
        induction l with
        | nil => intro φ h x' y'; exact h x' y'
        | cons j l ih =>
            intro φ h x' y'
            dsimp only [applyCoordList]
            by_cases hj : j ∈ ({iStar} : Finset (Fin d))
            · simp only [hj, ↓reduceIte, id_eq]; exact ih φ h x' y'
            · simp only [hj, ↓reduceIte]; unfold avgCoordOp
              exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => ih φ h _ y'))
      exact hgen (List.finRange d) Ybar (fun x y => Finset.sum_nonneg (fun s _ =>
        mul_nonneg (hξ.1 s) (by dsimp [Y]; split_ifs <;> norm_num)))
    have hPi_sum1 : ∀ x, ∑ y : Fin q, P_iStar x y = 1 := by
      rw [hPi_eq]
      have hYbar_sum : ∀ x, ∑ y : Fin q, Ybar x y = 1 := fun x => by
        dsimp [Ybar, Y]; rw [Finset.sum_comm]
        have hpt : ∀ s : Ξ, ∑ y : Fin q, ξLaw s * (if f x s = y then (1 : ℝ) else 0) =
            ξLaw s := fun s => by
          rw [Finset.sum_eq_single (f x s)]
          · simp
          · intro y _ hne; simp [Ne.symm hne]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        rw [Finset.sum_congr rfl (fun s _ => hpt s), hξ.2]
      have hgen : ∀ (l : List (Fin d)) (φ : (Fin d → Fin q) → Fin q → ℝ),
          (∀ x', ∑ y : Fin q, φ x' y = 1) → ∀ x', ∑ y : Fin q,
            applyCoordList (fun j => if j ∈ ({iStar} : Finset (Fin d)) then id
              else avgCoordOp j) l φ x' y = 1 := by
        intro l
        induction l with
        | nil => intro φ h x'; exact h x'
        | cons j l ih =>
            intro φ h x'
            dsimp only [applyCoordList]
            by_cases hj : j ∈ ({iStar} : Finset (Fin d))
            · simp only [hj, ↓reduceIte, id_eq]; exact ih φ h x'
            · simp only [hj, ↓reduceIte]; unfold avgCoordOp
              rw [← Finset.mul_sum, Finset.sum_comm]
              have hpt : ∀ a : Fin q, ∑ y : Fin q,
                  applyCoordList (fun k => if k ∈ ({iStar} : Finset (Fin d)) then id
                    else avgCoordOp k) l φ (Function.update x' j a) y = 1 := fun a => ih φ h _
              rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_const, Finset.card_fin,
                nsmul_eq_mul]
              field_simp [hq_posR.ne']
      exact hgen (List.finRange d) Ybar hYbar_sum
    let v : Fin q → Fin q → ℝ := fun a y => P_iStar (fun _ => a) y
    have hv_dep : ∀ x y, P_iStar x y = v (x iStar) y := fun x y => by
      dsimp [v, P_iStar]
      rw [hη_props.2.2.2.2.2 x (fun _ => x iStar) y,
        g_coord_depends_only_on_i hq0 iStar Ybar rfl y]
    let τ : Fin q → Fin q := fun a =>
      (Finset.exists_mem_eq_sup' (fin_univ_nonempty hq0) (v a)).choose
    have hτ_max : ∀ a y, v a y ≤ v a (τ a) := fun a y => by
      have hs := (Finset.exists_mem_eq_sup' (fin_univ_nonempty hq0) (v a)).choose_spec.2
      change Finset.univ.sup' (fin_univ_nonempty hq0) (v a) = v a (τ a) at hs
      rw [← hs]
      exact Finset.le_sup' (v a) (Finset.mem_univ y)
    have herr_τ : ∑ x : Fin d → Fin q, ∑ s : Ξ,
        (q : ℝ) ^ (-(d : ℤ)) * ξLaw s * (if f x s ≠ τ (x iStar) then (1 : ℝ) else 0) ≤
        1501 * e_0 := by
      have h1 : ∑ x : Fin d → Fin q, ∑ s : Ξ,
          (q : ℝ) ^ (-(d : ℤ)) * ξLaw s * (if f x s ≠ τ (x iStar) then (1 : ℝ) else 0) =
          1 - (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, Ybar x (τ (x iStar)) := by
        have htot : ∀ x : Fin d → Fin q, ∑ s : Ξ,
            (q : ℝ) ^ (-(d : ℤ)) * ξLaw s * (if f x s ≠ τ (x iStar) then (1 : ℝ) else 0) =
            (q : ℝ) ^ (-(d : ℤ)) * (1 - Ybar x (τ (x iStar))) := fun x => by
          have hpt : ∀ s : Ξ, (q : ℝ) ^ (-(d : ℤ)) * ξLaw s *
              (if f x s ≠ τ (x iStar) then (1 : ℝ) else 0) =
              (q : ℝ) ^ (-(d : ℤ)) * (ξLaw s - ξLaw s * Y x s (τ (x iStar))) := by
            intro s; dsimp [Y]; by_cases h : f x s = τ (x iStar) <;> simp [h]; ring
          rw [Finset.sum_congr rfl (fun s _ => hpt s), ← Finset.mul_sum, Finset.sum_sub_distrib,
            hξ.2]
          rfl
        rw [Finset.sum_congr rfl (fun x _ => htot x), ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, mul_sub]
        have hq_pow : (q : ℝ) ^ (-(d : ℤ)) * ((q ^ d : ℕ) : ℝ) = 1 := by
          push_cast; rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hq_posR d).ne']
        rw [hq_pow]
      have horth_Pi : vecInnerQ (fun x y => Ybar x y - P_iStar x y) P_iStar = 0 := by
        have hsub : (fun x y => Ybar x y - P_iStar x y) = fun x y =>
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) =>
              S ≠ ∅ ∧ S ≠ {iStar}), anovaComp S Ybar x y := by
          ext x y
          have htot := anova_sum_all Ybar x y
          rw [← htot]
          have hdisj : Disjoint ({∅, {iStar}} : Finset (Finset (Fin d)))
              (Finset.univ.filter (fun S : Finset (Fin d) => S ≠ ∅ ∧ S ≠ {iStar})) := by
            rw [Finset.disjoint_left]; intro S h1 h2
            have hf := (Finset.mem_filter.mp h2).2
            rcases Finset.mem_insert.mp h1 with rfl | h1'
            · exact hf.1 rfl
            · exact hf.2 (Finset.mem_singleton.mp h1')
          have hu : (Finset.univ : Finset (Finset (Fin d))) =
              {∅, {iStar}} ∪ Finset.univ.filter (fun S : Finset (Fin d) =>
                S ≠ ∅ ∧ S ≠ {iStar}) := by
            ext S; simp; tauto
          rw [hu, Finset.sum_union hdisj,
            Finset.sum_pair (Finset.singleton_ne_empty iStar).symm]
          dsimp [P_iStar, μ, g_coord]; ring
        rw [hsub, vecInnerQ_sum_left]
        refine Finset.sum_eq_zero (fun S hS => ?_)
        have hne := (Finset.mem_filter.mp hS).2
        dsimp [P_iStar]
        rw [vecInnerQ_add_right, anovaComp_orthog hq0 hne.1 Ybar Ybar,
          anovaComp_orthog hq0 hne.2 Ybar Ybar, add_zero]
      have hPi_Ybar_inner : vecInnerQ Ybar P_iStar = vecNormSqQ P_iStar := by
        have h1 : Ybar = fun x y => (Ybar x y - P_iStar x y) + P_iStar x y := by ext x y; ring
        conv_lhs => rw [h1]
        rw [vecInnerQ_add_left, horth_Pi, zero_add]
        rfl
      have hτ_avg : (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, Ybar x (τ (x iStar)) =
          (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, P_iStar x (τ (x iStar)) := by
        congr 1
        have heq_f : (fun x : Fin d → Fin q => Ybar x (τ (x iStar))) =
            (fun x => ∑ y : Fin q, Ybar x y * (if τ (x iStar) = y then (1 : ℝ) else 0)) := by
          ext x
          rw [Finset.sum_eq_single (τ (x iStar))]
          · simp
          · intro y _ hne; simp [Ne.symm hne]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        have heq_g : (fun x : Fin d → Fin q => P_iStar x (τ (x iStar))) =
            (fun x => ∑ y : Fin q, P_iStar x y * (if τ (x iStar) = y then (1 : ℝ) else 0)) := by
          ext x
          rw [Finset.sum_eq_single (τ (x iStar))]
          · simp
          · intro y _ hne; simp [Ne.symm hne]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        -- Notice `fun x y => if τ (x iStar) = y then 1 else 0` is orthogonal to `Ybar - P_iStar`
        -- since it depends only on `x iStar`!
        let indτ : (Fin d → Fin q) → Fin q → ℝ := fun x y =>
          if τ (x iStar) = y then 1 else 0
        have hind_proj : applyCoordList (fun j => if j ∈ ({iStar} : Finset (Fin d)) then id
            else avgCoordOp j) (List.finRange d) indτ = indτ := by
          have hgen : ∀ (l : List (Fin d)),
              applyCoordList (fun j => if j ∈ ({iStar} : Finset (Fin d)) then id
                else avgCoordOp j) l indτ = indτ := by
            intro l
            induction l with
            | nil => rfl
            | cons j l ih =>
                dsimp only [applyCoordList]
                rw [ih]
                by_cases hj : j ∈ ({iStar} : Finset (Fin d))
                · simp [hj]
                · simp only [hj, ↓reduceIte]
                  ext x y
                  unfold avgCoordOp
                  have hjne : j ≠ iStar := fun h => hj (Finset.mem_singleton.mpr h)
                  have hpt : ∀ a : Fin q, indτ (Function.update x j a) y = indτ x y := fun a => by
                    simp [indτ, hjne.symm]
                  rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_const, Finset.card_fin,
                    nsmul_eq_mul]
                  field_simp [hq_posR.ne']
          exact hgen (List.finRange d)
        have hind_sum : indτ = anovaComp ∅ indτ + anovaComp {iStar} indτ := by
          have h1 := coord_proj_eq_anova_sum hq0 (List.finRange d) (List.nodup_finRange d) {iStar}
            indτ
          have hinter : (List.finRange d).toFinset ∩ {iStar} = ({iStar} : Finset (Fin d)) := by
            ext k; simp [List.mem_finRange]
          have hpow_1 : ({iStar} : Finset (Fin d)).powerset = {∅, {iStar}} := by
            ext U; simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton,
              Finset.subset_singleton_iff]
          ext x y
          have h1xy := h1 x y
          rw [hinter, hpow_1, Finset.sum_pair (Finset.singleton_ne_empty iStar).symm] at h1xy
          have h2xy := congrFun (congrFun hind_proj x) y
          dsimp [applyCoordList] at h1xy h2xy
          rw [← h1xy, h2xy]
          rfl
        have hdiff_orth : vecInnerQ (fun x y => Ybar x y - P_iStar x y) indτ = 0 := by
          have hsub : (fun x y => Ybar x y - P_iStar x y) = fun x y =>
              ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) =>
                S ≠ ∅ ∧ S ≠ {iStar}), anovaComp S Ybar x y := by
            ext x y
            have htot := anova_sum_all Ybar x y
            rw [← htot]
            have hdisj : Disjoint ({∅, {iStar}} : Finset (Finset (Fin d)))
                (Finset.univ.filter (fun S : Finset (Fin d) => S ≠ ∅ ∧ S ≠ {iStar})) := by
              rw [Finset.disjoint_left]; intro S h1 h2
              have hf := (Finset.mem_filter.mp h2).2
              rcases Finset.mem_insert.mp h1 with rfl | h1'
              · exact hf.1 rfl
              · exact hf.2 (Finset.mem_singleton.mp h1')
            have hu : (Finset.univ : Finset (Finset (Fin d))) =
                {∅, {iStar}} ∪ Finset.univ.filter (fun S : Finset (Fin d) =>
                  S ≠ ∅ ∧ S ≠ {iStar}) := by
              ext S; simp; tauto
            rw [hu, Finset.sum_union hdisj,
              Finset.sum_pair (Finset.singleton_ne_empty iStar).symm]
            dsimp [P_iStar, μ, g_coord]; ring
          rw [hsub, vecInnerQ_sum_left]
          refine Finset.sum_eq_zero (fun S hS => ?_)
          have hne := (Finset.mem_filter.mp hS).2
          rw [hind_sum]
          change vecInnerQ (anovaComp S Ybar)
            (fun x y => anovaComp ∅ indτ x y + anovaComp {iStar} indτ x y) = 0
          rw [vecInnerQ_add_right, anovaComp_orthog hq0 hne.1 Ybar indτ,
            anovaComp_orthog hq0 hne.2 Ybar indτ, add_zero]
        have heq_inn : vecInnerQ Ybar indτ = vecInnerQ P_iStar indτ := by
          have h1 : Ybar = fun x y => (Ybar x y - P_iStar x y) + P_iStar x y := by ext x y; ring
          conv_lhs => rw [h1]
          rw [vecInnerQ_add_left, hdiff_orth, zero_add]
        unfold vecInnerQ at heq_inn
        have h1 : ∑ x : Fin d → Fin q, ∑ y : Fin q, Ybar x y * indτ x y =
            ∑ x : Fin d → Fin q, ∑ y : Fin q, P_iStar x y * indτ x y :=
          mul_left_cancel₀ (by positivity : (q : ℝ) ^ (-(d : ℤ)) ≠ 0) heq_inn
        rw [Finset.sum_congr rfl (fun x _ => congrFun heq_f x),
          Finset.sum_congr rfl (fun x _ => congrFun heq_g x)]
        exact h1
      have hPi_le_max : vecNormSqQ P_iStar ≤
          (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, P_iStar x (τ (x iStar)) := by
        unfold vecNormSqQ vecInnerQ
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => ?_)) (by positivity)
        calc
          ∑ y : Fin q, P_iStar x y * P_iStar x y ≤
              ∑ y : Fin q, P_iStar x y * P_iStar x (τ (x iStar)) :=
            Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
              (by rw [hv_dep x y, hv_dep x (τ (x iStar))]; exact hτ_max (x iStar) y) (hPi_nn x y))
          _ = P_iStar x (τ (x iStar)) := by rw [← Finset.sum_mul, hPi_sum1 x, one_mul]
      have hPi_norm : vecNormSqQ P_iStar = vecNormSqQ μ + W iStar := by
        dsimp [P_iStar, W]
        unfold vecNormSqQ
        rw [vecInnerQ_add_left, vecInnerQ_add_right, vecInnerQ_add_right,
          anovaComp_orthog hq0 (Finset.singleton_ne_empty iStar).symm Ybar Ybar,
          anovaComp_orthog hq0 (Finset.singleton_ne_empty iStar) Ybar Ybar, add_zero, zero_add]
      have hW_eq_norm : vecNormSqQ Ybar = vecNormSqQ μ + Wtot + res := by
        rw [vecNormSqQ_anova_decomp hq0 Ybar]
        let U0 : Finset (Finset (Fin d)) := {∅}
        let U1 : Finset (Finset (Fin d)) :=
          Finset.univ.image (fun i : Fin d => ({i} : Finset (Fin d)))
        let U2 : Finset (Finset (Fin d)) :=
          Finset.univ.filter (fun U : Finset (Fin d) => 2 ≤ U.card)
        have hu_eq : (Finset.univ : Finset (Finset (Fin d))) = U0 ∪ (U1 ∪ U2) := by
          ext U
          simp only [U0, U1, U2, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_filter, true_and, true_iff]
          by_cases h0 : U.card = 0
          · left; exact Finset.card_eq_zero.mp h0
          · by_cases h1 : U.card = 1
            · right; left; obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1; exact ⟨i, hi.symm⟩
            · right; right; omega
        have hd0 : Disjoint U0 (U1 ∪ U2) := by
          rw [Finset.disjoint_left]; intro U h0 h12
          rw [Finset.mem_singleton.mp h0] at h12
          simp only [U1, U2, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and] at h12
          rcases h12 with ⟨i, hi⟩ | hc
          · exact Finset.singleton_ne_empty i hi
          · simp at hc
        have hd12 : Disjoint U1 U2 := by
          rw [Finset.disjoint_left]; intro U h1 h2
          rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
          have hc := (Finset.mem_filter.mp h2).2; simp at hc
        rw [hu_eq, Finset.sum_union hd0, Finset.sum_union hd12]
        have hs0 : ∑ U ∈ U0, vecNormSqQ (anovaComp U Ybar) = vecNormSqQ μ := by simp [U0, μ]
        have hs1 : ∑ U ∈ U1, vecNormSqQ (anovaComp U Ybar) = Wtot := by
          dsimp [U1, Wtot, W]
          rw [Finset.sum_image (fun i₁ _ i₂ _ h => Finset.singleton_injective h)]
        rw [hs0, hs1, add_assoc]
      have h1mPi : 1 - vecNormSqQ P_iStar = (Wtot - W iStar) + e_0 := by
        unfold e_0 e_seed; linarith [hPi_norm, hW_eq_norm]
      linarith
    -- Surjectivity of `τ`
    have hτ_surj : Function.Surjective τ := by
      intro b
      by_contra hmiss
      push Not at hmiss
      have hμ_ge : 1 / (2 * (q : ℝ)) < μ (fun _ => ⟨0, hq0⟩) b := by
        have hsq_b : (μ (fun _ => ⟨0, hq0⟩) b - 1 / (q : ℝ)) ^ 2 ≤
            vecNormSqQ (fun x y => μ x y - Uq x y) := by
          unfold vecNormSqQ vecInnerQ Uq
          have hconst : ∀ x : Fin d → Fin q,
              ∑ y : Fin q, (μ x y - 1 / (q : ℝ)) * (μ x y - 1 / (q : ℝ)) =
              ∑ y : Fin q, (μ (fun _ => ⟨0, hq0⟩) y - 1 / (q : ℝ)) ^ 2 := fun x => by
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [hη_props.2.2.2.2.2 x (fun _ => ⟨0, hq0⟩) y]; ring
          rw [Finset.sum_congr rfl (fun x _ => hconst x), Finset.sum_const, Finset.card_univ,
            Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
          have hq_pow : (q : ℝ) ^ (-(d : ℤ)) * ((q ^ d : ℕ) : ℝ) = 1 := by
            push_cast; rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hq_posR d).ne']
          rw [← mul_assoc, hq_pow, one_mul]
          exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
        have hsq_lt : (μ (fun _ => ⟨0, hq0⟩) b - 1 / (q : ℝ)) ^ 2 < (1 / (300 * (q : ℝ))) ^ 2 := by
          have h1 : 1 / (100000 * (q : ℝ) ^ 2) < (1 / (300 * (q : ℝ))) ^ 2 := by
            rw [one_div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_pos_of_pos hq_posR]
          linarith
        have habs := abs_lt_of_sq_lt_sq' hsq_lt (by positivity)
        have hq_ne : (q : ℝ) ≠ 0 := hq_posR.ne'
        have hhalf : 1 / (2 * (q : ℝ)) + 1 / (300 * (q : ℝ)) ≤ 1 / (q : ℝ) := by
          field_simp [hq_ne]; linarith
        linarith [(abs_lt.mp habs).1]
      have hμ_le : μ (fun _ => ⟨0, hq0⟩) b ≤ 1501 * e_0 := by
        have hμ_eq_Pr : μ (fun _ => ⟨0, hq0⟩) b =
            ∑ x : Fin d → Fin q, ∑ s : Ξ,
              (q : ℝ) ^ (-(d : ℤ)) * ξLaw s * (if f x s = b then (1 : ℝ) else 0) := by
          have hconst_x : μ (fun _ => ⟨0, hq0⟩) b =
              (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, μ x b := by
            have hpt : ∀ x : Fin d → Fin q, μ x b = μ (fun _ => ⟨0, hq0⟩) b :=
              fun x => hη_props.2.2.2.2.2 x (fun _ => ⟨0, hq0⟩) b
            rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_const, Finset.card_univ,
              Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
            have hq_pow : (q : ℝ) ^ (-(d : ℤ)) * ((q ^ d : ℕ) : ℝ) = 1 := by
              push_cast; rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hq_posR d).ne']
            rw [hq_pow, one_mul]
          let ind_b : (Fin d → Fin q) → Fin q → ℝ := fun _ y => if y = b then 1 else 0
          have hYbar_ind : vecInnerQ Ybar ind_b = vecInnerQ μ ind_b := by
            have hY : Ybar = fun x y => ∑ S : Finset (Fin d), anovaComp S Ybar x y := by
              ext x y; exact (anova_sum_all Ybar x y).symm
            have havg_ind : ∀ (l : List (Fin d)),
                applyCoordList avgCoordOp l ind_b = ind_b := by
              intro l; induction l with
              | nil => rfl
              | cons j l ih =>
                  dsimp only [applyCoordList]; rw [ih]
                  ext x y; unfold avgCoordOp
                  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
                  field_simp [hq_posR.ne']
            have hind_anova0 : ind_b = anovaComp ∅ ind_b := (havg_ind (List.finRange d)).symm
            conv_lhs => rw [hY, hind_anova0]
            rw [vecInnerQ_sum_left Finset.univ (fun S => anovaComp S Ybar),
              Finset.sum_eq_single ∅]
            · rw [← hind_anova0]
            · intro S _ hne; exact anovaComp_orthog hq0 hne Ybar ind_b
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          have h1 : (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, Ybar x b =
              (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, μ x b := by
            have hsum_y : ∀ (φ : (Fin d → Fin q) → Fin q → ℝ),
                ∑ x : Fin d → Fin q, ∑ y : Fin q, φ x y * ind_b x y =
                ∑ x : Fin d → Fin q, φ x b := fun φ => by
              refine Finset.sum_congr rfl (fun x _ => by
                rw [Finset.sum_eq_single b]
                · simp [ind_b]
                · intro y _ hy; simp [ind_b, hy]
                · intro hk; exact (hk (Finset.mem_univ _)).elim)
            unfold vecInnerQ at hYbar_ind
            rw [hsum_y Ybar, hsum_y μ] at hYbar_ind
            exact hYbar_ind.symm
          rw [hconst_x, ← h1, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          dsimp [Ybar, Y]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s _ => by ring)
        rw [hμ_eq_Pr]
        refine le_trans (Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun s _ => ?_))) herr_τ
        by_cases hfx : f x s = b
        · have hne : f x s ≠ τ (x iStar) := by rw [hfx]; exact (hmiss (x iStar)).symm
          simp [hfx, hne]
        · simp [hfx]
      have h1501_lt : 1501 * e_0 < 1 / (2 * (q : ℝ)) := by
        have h1 : 1501 * e_0 < 1501 * (1 / (50000 * (q : ℝ))) :=
          mul_lt_mul_of_pos_left he0_small (by norm_num)
        have h2 : 1501 * (1 / (50000 * (q : ℝ))) ≤ 1 / (2 * (q : ℝ)) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        linarith
      linarith
    have hτ_bij : Function.Bijective τ := Finite.surjective_iff_bijective.mp hτ_surj
    let σ : Equiv.Perm (Fin q) := Equiv.ofBijective τ hτ_bij
    refine ⟨iStar, σ, ?_⟩
    have hσ_eq : ∀ a, σ a = τ a := fun _ => rfl
    simp_rw [hσ_eq]
    have h3002 : 1501 * e_0 ≤ (100000 * (q : ℝ) ^ 2) * η := by
      have h1 : 1501 * e_0 ≤ 1501 * (2 * (q : ℝ) * η) :=
        mul_le_mul_of_nonneg_left he0_le (by norm_num)
      have h2 : 1501 * (2 * (q : ℝ)) ≤ 100000 * (q : ℝ) ^ 2 := by nlinarith [hq_ge32]
      have h3 : (1501 * (2 * (q : ℝ))) * η ≤ (100000 * (q : ℝ) ^ 2) * η :=
        mul_le_mul_of_nonneg_right h2 hη_nn
      linarith
    exact le_trans herr_τ h3002

/-! ### Soundness Module 6C: Active Subset Extraction, 1-Role & q-Role Probe Bounds -/

end CombinatoricsAndCompleteness

end UMT2
