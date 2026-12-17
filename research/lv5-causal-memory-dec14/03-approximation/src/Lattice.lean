import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Exact one-row reduction of an arbitrary decoder (possibly non-monotone)
to the threshold with the same number of positive answers. -/
noncomputable section
namespace ThresholdGrid
open Finset

def gap (x a : ℕ) : ℕ := x - a + (a - x)
def cumulative (g : ℕ → ℝ) (d : ℕ) : ℝ := ∑ j ∈ range d, g j

def rowLoss (g : ℕ → ℝ) (x : ℕ) (S : Finset ℕ) : ℝ :=
  (∑ j ∈ range x \ S, g (x-1-j)) + ∑ j ∈ S \ range x, g (j-x)

theorem gap_swap (x a : ℕ) : gap x a = gap a x := by unfold gap; omega

theorem gap_zero (x a : ℕ) : gap x a = 0 ↔ x = a := by unfold gap; omega

theorem cumulative_mono {g : ℕ → ℝ} (hn : ∀ k, 0 ≤ g k) : Monotone (cumulative g) := by
  intro m n h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => hn i)

theorem cumulative_lb {g : ℕ → ℝ} (hg : Monotone g) (T : Finset ℕ) :
    cumulative g T.card ≤ ∑ j ∈ T, g j := by
  induction T using Finset.induction_on_max with
  | empty => simp [cumulative]
  | insert a T h ih =>
    have ha : a ∉ T := fun hin => (lt_irrefl a) (h a hin)
    have hsub : T ⊆ range a := fun x hx => mem_range.mpr (h x hx)
    have hc := card_le_card hsub
    rw [card_range] at hc
    rw [card_insert_of_notMem ha, sum_insert ha, add_comm (g a), cumulative,
      sum_range_succ]
    exact add_le_add ih (hg hc)

theorem cumulative_mapped {g : ℕ → ℝ} (hg : Monotone g) (T : Finset ℕ)
    (f : ℕ → ℕ) (hf : Set.InjOn f T) :
    cumulative g T.card ≤ ∑ j ∈ T, g (f j) := by
  have h := cumulative_lb hg (T.image f)
  rwa [card_image_of_injOn hf,sum_image hf] at h

theorem row_lower {g : ℕ → ℝ} (hg : Monotone g) (hn : ∀ k, 0 ≤ g k)
    (x : ℕ) (S : Finset ℕ) : cumulative g (gap x S.card) ≤ rowLoss g x S := by
  have h1 := card_sdiff_add_card_inter (range x) S
  have h2 := card_sdiff_add_card_inter S (range x)
  rw [card_range] at h1
  rw [inter_comm S _] at h2
  unfold rowLoss gap
  rcases le_total S.card x with hx | hx
  · apply le_add_of_le_of_nonneg _ (sum_nonneg (fun i _ => hn _))
    apply le_trans (cumulative_mono hn (show _ ≤ (range x \ S).card by omega))
    apply cumulative_mapped hg
    intro i hi j hj he
    have hi' := mem_range.mp (mem_sdiff.mp hi).1
    have hj' := mem_range.mp (mem_sdiff.mp hj).1
    omega
  · apply le_add_of_nonneg_of_le (sum_nonneg (fun i _ => hn _))
    apply le_trans (cumulative_mono hn (show _ ≤ (S \ range x).card by omega))
    apply cumulative_mapped hg
    intro i hi j hj he
    have hi' : ¬i<x := fun h => (mem_sdiff.mp hi).2 (mem_range.mpr h)
    have hj' : ¬j<x := fun h => (mem_sdiff.mp hj).2 (mem_range.mpr h)
    dsimp at he
    omega

theorem range_diff (a b : ℕ) : range b \ range a = Ico a b := by
  ext j
  simp only [mem_sdiff,mem_range,mem_Ico]
  omega

theorem row_attained (g : ℕ → ℝ) (x a : ℕ) :
    rowLoss g x (range a) = cumulative g (gap x a) := by
  unfold rowLoss cumulative gap
  rw [range_diff,range_diff,sum_Ico_eq_sum_range,sum_Ico_eq_sum_range]
  rcases le_total a x with hx | hx
  · rw [Nat.sub_eq_zero_of_le hx,add_zero,range_zero,sum_empty,add_zero,
      ←sum_range_reflect g (x-a)]
    apply sum_congr rfl
    intro i _
    congr 1
    omega
  · rw [Nat.sub_eq_zero_of_le hx,zero_add,range_zero,sum_empty,zero_add]
    simp

theorem row_minimum {g : ℕ → ℝ} (hg : Monotone g) (hn : ∀ k, 0 ≤ g k)
    (x : ℕ) (S : Finset ℕ) : rowLoss g x (range S.card) ≤ rowLoss g x S := by
  rw [row_attained]
  exact row_lower hg hn x S

def increment (r : ℝ) (k : ℕ) := r^(2*k+1) - (r^(2*k+1))⁻¹

theorem inc_bound {r : ℝ} (hr : 1 ≤ r) (k : ℕ) :
    (2*(k:ℝ)+1)*(r-1) ≤ increment r k := by
  have h0 : 0 < r := by linarith
  have h := one_add_mul_le_pow (by linarith : -2 ≤ r-1) (2*k+1)
  rw [show 1+(r-1)=r by ring] at h
  push_cast at h
  have h' := inv_le_one_of_one_le₀ (one_le_pow₀ hr (n:=2*k+1))
  unfold increment
  linarith only [h,h']

theorem inc_nonnegative {r : ℝ} (hr : 1 ≤ r) (k : ℕ) : 0 ≤ increment r k :=
  le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr hr)) (inc_bound hr k)

theorem inc_mono {r : ℝ} (hr : 1 ≤ r) : Monotone (increment r) := by
  intro i j h
  have hp := pow_le_pow_right₀ hr (show 2*i+1 ≤ 2*j+1 by omega)
  have h0 : 0 < r := zero_lt_one.trans_le hr
  have H := one_div_le_one_div_of_le (by positivity) hp
  simp only [one_div] at H
  exact sub_le_sub hp H

theorem quadratic_floor {r : ℝ} (hr : 1 ≤ r) (d : ℕ) :
    (d:ℝ)^2 * (r-1) ≤ cumulative (increment r) d := by
  induction d with
  | zero => simp [cumulative]
  | succ d ih =>
    unfold cumulative at ih ⊢
    rw [sum_range_succ]
    push_cast
    linarith only [ih,inc_bound hr d]

theorem closed_product {r : ℝ} (hr : 1 < r) (d : ℕ) :
    (r-r⁻¹) * cumulative (increment r) d = (r^d - (r^d)⁻¹)^2 := by
  have h : 0 < r := by linarith
  induction d with
  | zero => simp [cumulative]
  | succ d ih =>
    unfold cumulative at ih ⊢
    rw [sum_range_succ,mul_add,ih,increment,pow_succ r (2*d),Nat.mul_comm 2 d,pow_mul,pow_succ]
    field_simp
    ring

theorem closed_form {r : ℝ} (hr : 1 < r) (d : ℕ) :
    cumulative (increment r) d = (r^d - (r^d)⁻¹)^2 / (r-r⁻¹) := by
  have h := inv_le_one_of_one_le₀ hr.le
  have hp : 0 < r-r⁻¹ := by linarith
  apply (eq_div_iff hp.ne').mpr
  rw [mul_comm,closed_product hr]

end ThresholdGrid
