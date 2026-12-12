import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

noncomputable section
namespace Buy
open Finset

/-- Unnormalized gain relative to always keeping the cached answer.
    n is branch mass and h is mass on which the cache is wrong. -/
def gain (r n h : ℝ) : ℝ := max 0 (max (h-r*n) (2*h-n))

theorem gain_low {r n h : ℝ} (hr : r ≤ 1/2) (hn : 0 ≤ n)
    (low : h ≤ r*n) : gain r n h = 0 := by
  have m := mul_le_mul_of_nonneg_right hr hn
  exact max_eq_left (max_le (by linarith) (by linarith))

theorem gain_mid {r n h : ℝ} (l : r*n ≤ h) (u : h ≤ (1-r)*n) :
    gain r n h = h-r*n := by
  unfold gain
  rw [max_eq_left (by linarith : 2*h-n ≤ h-r*n),max_eq_right (by linarith)]

theorem gain_high {r n h : ℝ} (hr : r ≤ 1/2) (hn : 0 ≤ n)
    (high : (1-r)*n ≤ h) : gain r n h = 2*h-n := by
  have m := mul_le_mul_of_nonneg_right hr hn
  unfold gain
  rw [max_eq_right (by linarith : h-r*n ≤ 2*h-n),max_eq_right (by linarith)]

theorem gain_hinges {r n : ℝ} (h : ℝ) (hr : r ≤ 1/2) (hn : 0 ≤ n) :
    gain r n h = max 0 (h-r*n) + max 0 (h-(1-r)*n) := by
  have m := mul_le_mul_of_nonneg_right hr hn
  rcases le_total h (r*n) with l|l
  · rw [gain_low hr hn l,max_eq_left (by linarith),max_eq_left (by linarith),add_zero]
  rcases le_total h ((1-r)*n) with u|u
  · rw [gain_mid l u,max_eq_right (by linarith),max_eq_left (by linarith),add_zero]
  rw [gain_high hr hn u,max_eq_right (by linarith),max_eq_right (by linarith)]
  ring

abbrev Mix := Fin 4 → ℝ
def knot (r : ℝ) : Mix := ![0,r,1-r,1]
def worth (r : ℝ) : Mix := ![0,0,1-2*r,1]
def total (v : Mix) : ℝ := ∑ k, v k
def inner (v z : Mix) : ℝ := ∑ k, v k * z k

theorem knot_gain {r : ℝ} (l : 0 ≤ r) (u : r ≤ 1/2) (k : Fin 4) :
    0 ≤ knot r k ∧ knot r k ≤ 1 ∧ gain r 1 (knot r k) = worth r k := by
  fin_cases k <;> norm_num [knot,worth,gain] <;> grind

theorem split_atom {r n h : ℝ} (l : 0 < r) (u : r < 1/2)
    (hp : 0 ≤ h) (hh : h ≤ n) :
    ∃ v : Mix, (∀ k, 0 ≤ v k) ∧ total v = n ∧ inner v (knot r) = h ∧
      inner v (worth r) = gain r n h := by
  have hr : 0 < 1-2*r := by linarith
  have hn : 0 ≤ n := hp.trans hh
  rcases le_total h (r*n) with lo|lo
  · refine ⟨![n-h/r,h/r,0,0],?_,?_,?_,?_⟩
    · intro k; fin_cases k <;> norm_num
      · have z : h/r ≤ n := (div_le_iff₀ l).mpr (by linarith)
        linarith
      · exact div_nonneg hp l.le
    · simp [total,Fin.sum_univ_four]
    · simp [inner,knot,Fin.sum_univ_four,div_mul_cancel₀ _ l.ne']
    · simp [inner,worth,Fin.sum_univ_four,gain_low u.le hn lo]
  rcases le_total h ((1-r)*n) with hi|hi
  · refine ⟨![0,((1-r)*n-h)/(1-2*r),(h-r*n)/(1-2*r),0],?_,?_,?_,?_⟩
    · intro k; fin_cases k <;> norm_num
      · exact div_nonneg (sub_nonneg.mpr hi) hr.le
      · exact div_nonneg (sub_nonneg.mpr lo) hr.le
    · simp [total,Fin.sum_univ_four]
      apply mul_right_cancel₀ hr.ne'
      rw [add_mul,div_mul_cancel₀ _ hr.ne',div_mul_cancel₀ _ hr.ne']
      ring
    · simp [inner,knot,Fin.sum_univ_four]
      apply mul_right_cancel₀ hr.ne'
      rw [add_mul,mul_right_comm _ r (1-2*r),mul_right_comm _ (1-r) (1-2*r),
        div_mul_cancel₀ _ hr.ne',div_mul_cancel₀ _ hr.ne']
      ring
    · simp [inner,worth,Fin.sum_univ_four,gain_mid lo hi,div_mul_cancel₀ _ hr.ne']
  refine ⟨![0,0,(n-h)/r,(h-(1-r)*n)/r],?_,?_,?_,?_⟩
  · intro k; fin_cases k <;> norm_num
    · exact div_nonneg (sub_nonneg.mpr hh) l.le
    · exact div_nonneg (sub_nonneg.mpr hi) l.le
  · simp [total,Fin.sum_univ_four]
    field_simp
    ring
  · simp [inner,knot,Fin.sum_univ_four]
    field_simp
    ring
  · simp [inner,worth,Fin.sum_univ_four,gain_high u.le hn hi]
    field_simp
    ring

/-- Hiding which knot generated a transcript cannot increase its optimized gain. -/
theorem hidden_knot {r : ℝ} (l : 0 ≤ r) (u : r ≤ 1/2) (v : Mix)
    (hv : ∀ k, 0 ≤ v k) :
    0 ≤ inner v (knot r) ∧ inner v (knot r) ≤ total v ∧
    gain r (total v) (inner v (knot r)) ≤ inner v (worth r) := by
  refine ⟨sum_nonneg fun k _ => mul_nonneg (hv k) (knot_gain l u k).1,?_,?_⟩
  · exact sum_le_sum fun k _ => mul_le_of_le_one_right (hv k) (knot_gain l u k).2.1
  have b (k : Fin 4) := (knot_gain l u k).2.2
  unfold gain at b
  unfold gain inner total
  apply max_le
  · exact sum_nonneg fun k _ => mul_nonneg (hv k) ((le_max_left _ _).trans_eq (b k))
  apply max_le
  · rw [mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro k _
    have p := mul_le_mul_of_nonneg_left
      (((le_max_left _ _).trans (le_max_right _  _)).trans_eq (b k)) (hv k)
    linarith
  · rw [mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro k _
    have p := mul_le_mul_of_nonneg_left
      (((le_max_right _ _).trans (le_max_right _ _)).trans_eq (b k)) (hv k)
    linarith

end Buy
end
#print axioms Buy.gain_low
#print axioms Buy.gain_mid
#print axioms Buy.gain_high
#print axioms Buy.gain_hinges
#print axioms Buy.knot_gain
#print axioms Buy.split_atom
#print axioms Buy.hidden_knot
