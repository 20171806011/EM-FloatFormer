import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace QueryFrontier
open Finset
open scoped Classical

def countTwoMass (l : ℝ) := (l^2+4*l-1)/(8*l)

theorem countTwo_moment {l u : ℝ} (hl : 1 < l) :
    (1-u)*l+u*l^2=((1+l)/2)^3 ↔ u=countTwoMass l := by
  have hl0 : 0 < l := by linarith
  have hc : 0 < l*(l-1) := mul_pos hl0 (by linarith)
  have hm : (1-countTwoMass l)*l+(countTwoMass l)*l^2=((1+l)/2)^3 := by
    unfold countTwoMass
    field_simp; ring
  constructor
  · intro h
    apply mul_right_cancel₀ hc.ne'
    nlinarith only [h,hm]
  · rintro rfl
    exact hm

theorem twoMass_gt_half {l : ℝ} (hl : 1 < l) : 1/2 < countTwoMass l := by
  unfold countTwoMass
  rw [lt_div_iff₀ (by linarith : 0 < 8*l)]
  nlinarith

theorem twoMass_feasible {l : ℝ} (hl : 1 < l) :
    countTwoMass l ≤ 1 ↔ l^2-4*l-1 ≤ 0 := by
  unfold countTwoMass
  rw [div_le_iff₀ (by linarith : 0 < 8*l)]
  constructor <;> intro h <;> linarith

theorem old_cancel (u v w : Bool)
    (h : u.toNat + v.toNat = (!u).toNat + w.toNat) : v = !u ∧ w = u := by
  cases u <;> cases v <;> cases w <;> simp_all

theorem no_double_pair_point {H : Type} {c a b : Finset H} (hD : Disjoint a b)
    (ha : 2 ≤ a.card) (hb : 2 ≤ b.card)
    (hac : a ⊆ c) (hbc : b ⊆ c) (hC : c.card ≤ 3) : False := by
  have hh := (card_le_card (union_subset hac hbc)).trans hC
  rw [card_union_of_disjoint hD] at hh
  omega

theorem half_sets_overlap {I : Type} [Fintype I] (w : I → ℝ) (h : ∑ i, w i = 1)
    (hw : ∀ i, 0 ≤ w i) {A B : Finset I}
    (hA : 1/2 < ∑ i ∈ A, w i) (hB : 1/2 < ∑ i ∈ B, w i) :
    ∃ i, i∈A ∧ i∈B := by
  by_contra! hn
  have hd : Disjoint A B := by
    rw [disjoint_left]
    exact hn
  have hu : (∑ i ∈ A∪B, w i) ≤ ∑ i, w i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hw i)
  rw [sum_union hd,h] at hu
  linarith

def ppart (l : ℝ) := (l-1)/(4*l)
def qpart (l : ℝ) := countTwoMass l/2

theorem same_two_window_plan {l : ℝ} (hl : 1 < l) (hu : l^2-4*l-1 ≤ 0) :
    0 ≤ ppart l ∧ ppart l ≤ qpart l ∧ qpart l ≤ 1/2 ∧
    l * ppart l + 1/2 = (l+1)/4 ∧
    l * (2*qpart l - ppart l) = (l+1)^2/8 := by
  have h2 : 0 < l := by linarith
  have hlb := twoMass_gt_half hl
  have hub := (twoMass_feasible hl).mpr hu
  have hple : ppart l ≤ qpart l := by
    simp only [ppart,qpart,countTwoMass]
    rw [div_div,show (8*l*2)=16*l by ring]
    have he : (l-1)/(4*l)=4*(l-1)/(16*l) := by field_simp; norm_num
    rw [he]
    apply (div_le_div_iff_of_pos_right (by positivity : 0 < 16*l)).mpr
    nlinarith
  refine ⟨div_nonneg (by linarith) (by positivity),hple,by unfold qpart; linarith,?_,?_⟩
  · unfold ppart
    field_simp; ring
  · unfold ppart qpart countTwoMass
    field_simp; ring

theorem fixture_intervals :
    ppart 3 = 1/6 ∧ qpart 3 = 5/12 ∧ countTwoMass 3=5/6 := by
  norm_num [ppart,qpart,countTwoMass]

end QueryFrontier

