import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.BigOperators

namespace Q1LateModal
open Finset Real

variable {I C A : Type*} [Fintype I] [Fintype C] [Fintype A]

theorem constant_weights_sum (T : Type*) [Fintype T] [Nonempty T] :
    (∑ _ : T, (Fintype.card T : ℝ)⁻¹) = 1 := by
  have h : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [h]

theorem product_mass_for_slot [Nonempty I] (p : ℝ) (z : I → ℝ) (hp : 0 ≤ p)
    (hz : ∀ i, 0 ≤ z i) (prod_bound : p ≤ ∏ i, z i) :
    p ^ ((Fintype.card I : ℝ)⁻¹) ≤
      ∑ i, (Fintype.card I : ℝ)⁻¹*z i := by
  have e : 0 ≤ (Fintype.card I : ℝ)⁻¹ := by positivity
  have M := geom_mean_le_arith_mean_weighted (univ : Finset I)
    (fun _ : I => (Fintype.card I : ℝ)⁻¹) z (by intros; exact e)
    (constant_weights_sum I) (fun i _ => hz i)
  rw [Real.finsetProd_rpow _ _ (fun i _ => hz i) _] at M
  exact (rpow_le_rpow hp prod_bound e).trans M

/-- The Jensen step has uniform label weights, not uniform nonempty-cell
weights silently replacing the actual prior masses. Empty labels are allowed. -/
theorem message_mass_penalty [Nonempty I] [Nonempty C]
    (p : C → ℝ) (hp : ∀ c, 0 ≤ p c) (hs : ∑ c, p c = 1) :
    ((Fintype.card C : ℝ)⁻¹) ^ ((Fintype.card I : ℝ)⁻¹)
      ≤ ∑ c, p c * (p c) ^ ((Fintype.card I : ℝ)⁻¹) := by
  let t : ℝ := (Fintype.card C : ℝ)⁻¹
  let d : ℝ := (Fintype.card I : ℝ)⁻¹
  have ht : 0 < t := by
    unfold t
    exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hd : 0 ≤ d := by unfold d; positivity
  have hpower : 1 ≤ d+1 := by linarith
  have j := (convexOn_rpow hpower).map_sum_le
    (t := (univ : Finset C)) (w := fun _ => t) (p := p)
    (fun _ _ => ht.le) (constant_weights_sum C)
    (fun c _ => show p c ∈ Set.Ici 0 from hp c)
  simp only [smul_eq_mul, ← mul_sum, hs, mul_one] at j
  have js : ∑ c, t * p c ^ (d+1) = t * (∑ c, p c * (p c)^d) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro c _
    rw [rpow_add_one' (hp c) (by positivity),mul_comm ((p c)^d)]
  change t^d ≤ _
  rw [rpow_add_one ht.ne',mul_comm (t^d) t] at j
  rw [show (∑ i : C, t * (p i)^(d+1)) = t * (∑ i : C, (p i)^(d+1)) from (mul_sum ..).symm] at js
  rw [js] at j
  exact le_of_mul_le_mul_left j ht

theorem no_miss_label_tradeoff [Nonempty I] [Nonempty C] (p : C → ℝ) (z : C → I → ℝ)
    (hp : ∀ c, 0 ≤ p c) (hs : ∑ c, p c = 1) (hz : ∀ c i, 0 ≤ z c i)
    (box : ∀ c, p c ≤ ∏ i, z c i) :
    ((Fintype.card C : ℝ)⁻¹) ^ ((Fintype.card I : ℝ)⁻¹)
      ≤ ∑ c, p c * (∑ i, (Fintype.card I : ℝ)⁻¹ * z c i) := by
  refine (message_mass_penalty (I := I) p hp hs).trans (sum_le_sum ?_)
  intro c _
  exact mul_le_mul_of_nonneg_left (product_mass_for_slot (p c) (z c) (hp c) (hz c) (box c)) (hp c)

variable [DecidableEq I]

noncomputable def encoderFiber (E : (I → A) → C) (c : C) : Finset (I → A) := by
  classical exact univ.filter fun x => E x = c

noncomputable def acceptSet (D : C → I → A → Prop) (c : C) (i : I) : Finset A := by
  classical exact univ.filter (D c i)

theorem encoderFiber_total (E : (I → A) → C) :
    (∑ c, (encoderFiber E c).card) = Fintype.card (I → A) := by
  classical
  exact (card_eq_sum_card_fiberwise (f := E) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)).symm

omit [Fintype C] in
theorem no_miss_fiber_geometry (E : (I → A) → C) (D : C → I → A → Prop)
    (h : ∀ (x : I → A) i, D (E x) i (x i)) (c : C) :
    (encoderFiber E c).card ≤ ∏ i, (acceptSet D c i).card := by
  classical
  rw [← Fintype.card_piFinset]
  apply card_le_card
  intro x hx
  have ec : E x = c := (mem_filter.mp (show x ∈ univ.filter _ from hx)).2
  rw [Fintype.mem_piFinset]
  intro i
  apply mem_filter.mpr
  exact ⟨mem_univ _, by rw [← ec]; exact h x i⟩

noncomputable def nullAlert (E : (I → A) → C) (D : C → I → A → Prop) : ℝ :=
    ∑ c, ((encoderFiber E c).card / (Fintype.card (I → A) : ℝ)) *
      (∑ i, (Fintype.card I : ℝ)⁻¹ * ((acceptSet D c i).card / (Fintype.card A : ℝ)))

/-- One full-support equality compatibility test under an independent uniform
null word; the slot's false alert uses the *whole* old cache distribution. -/
theorem finite_zero_miss_slot [Nonempty I] [Nonempty C] [Nonempty A]
    (E : (I → A) → C) (D : C → I → A → Prop)
    (h : ∀ (x : I → A) i, D (E x) i (x i)) :
    ((Fintype.card C : ℝ)⁻¹) ^ ((Fintype.card I : ℝ)⁻¹) ≤ nullAlert E D := by
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hAll : (0 : ℝ) < Fintype.card (I → A) := by exact_mod_cast Fintype.card_pos
  unfold nullAlert
  apply no_miss_label_tradeoff
  · intro c; positivity
  · rw [← sum_div]
    have hh : ∑ c, ((encoderFiber E c).card : ℝ) = Fintype.card (I → A) := by
      exact_mod_cast encoderFiber_total E
    rw [hh,div_self hAll.ne']
  · intro c i; positivity
  · intro c
    rw [prod_div_distrib]
    have e : (∏ _ : I, (Fintype.card A : ℝ)) = Fintype.card (I → A) := by
      rw [Fintype.card_pi, Nat.cast_prod]
    rw [e]
    exact div_le_div_of_nonneg_right (by exact_mod_cast no_miss_fiber_geometry E D h c) hAll.le

theorem alphabet_collision_floor [Nonempty I] [Nonempty A]
    (E : (I → A) → C) (D : C → I → A → Prop)
    (h : ∀ (x : I → A) i, D (E x) i (x i)) :
    (Fintype.card A : ℝ)⁻¹ ≤ nullAlert E D := by
  classical
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hw : (∑ c, ((encoderFiber E c).card / (Fintype.card (I → A) : ℝ))) = 1 := by
    rw [← sum_div]
    have q : (∑ c, ((encoderFiber E c).card : ℝ)) = Fintype.card (I → A) := by
      exact_mod_cast encoderFiber_total E
    rw [q,div_self (by exact_mod_cast (Fintype.card_ne_zero (α := I → A)))]
  unfold nullAlert
  calc
    _ = ∑ c, ((encoderFiber E c).card / (Fintype.card (I → A) : ℝ)) *
        (Fintype.card A : ℝ)⁻¹ := by rw [← sum_mul,hw,one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro c _
      by_cases hc : (encoderFiber E c).Nonempty
      · obtain ⟨x,hx⟩ := hc
        have ec : E x = c := (mem_filter.mp (show x ∈ univ.filter _ from hx)).2
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          _ = ∑ i : I, (Fintype.card I : ℝ)⁻¹ * (Fintype.card A : ℝ)⁻¹ := by
              rw [← sum_mul,constant_weights_sum,one_mul]
          _ ≤ _ := by
            apply sum_le_sum
            intro i _
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [← one_div]
            apply div_le_div_of_nonneg_right _ hA.le
            have e : x i ∈ acceptSet D c i := mem_filter.mpr ⟨mem_univ _, ec ▸ h x i⟩
            exact_mod_cast card_pos.mpr ⟨_,e⟩
      · have e : (encoderFiber E c).card = 0 := by
          rw [not_nonempty_iff_eq_empty] at hc
          rw [hc,card_empty]
        simp [e]

#print axioms constant_weights_sum
#print axioms product_mass_for_slot
#print axioms message_mass_penalty
#print axioms no_miss_label_tradeoff
#print axioms encoderFiber_total
#print axioms no_miss_fiber_geometry
#print axioms finite_zero_miss_slot
#print axioms alphabet_collision_floor
end Q1LateModal
