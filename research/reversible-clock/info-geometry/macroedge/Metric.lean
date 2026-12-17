import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace MacroGeometry

/-- The primitive clock energy plus time price, with α=w² and b+λ=r². -/
theorem clock_square (w r t : ℝ) (ht : t ≠ 0) :
    w^2/t + r^2*t - 2*w*r = (w-r*t)^2/t := by
  field_simp; ring
theorem clock_min (w r t : ℝ) (ht : 0 < t) :
    2*w*r ≤ w^2/t + r^2*t := by
  rw [← sub_nonneg,clock_square w r t (ne_of_gt ht)]
  exact div_nonneg (sq_nonneg _) (le_of_lt ht)
theorem clock_attains (w r : ℝ) (hw : 0<w) (hr : 0<r) :
    w^2/(w/r) + r^2*(w/r) = 2*w*r := by
  field_simp [ne_of_gt hw,ne_of_gt hr]; ring

theorem variance_pair {ι : Type*} (S : Finset ι) (p y : ι → ℝ)
    (h : ∑ i ∈ S, p i = 1) :
    (∑ i ∈ S, p i*(y i)^2) - (∑ i ∈ S, p i*y i)^2 =
      (∑ i ∈ S, ∑ j ∈ S, p i*p j*(y i-y j)^2)/2 := by
  have each (i : ι) :
      (∑ j ∈ S,p i*p j*(y i-y j)^2) =
      p i*(y i)^2*(∑ j ∈ S,p j) +
        p i*(∑ j ∈ S,p j*(y j)^2) -
        2*p i*y i*(∑ j ∈ S,p j*y j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [each, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, h]
  have hr : (∑ x ∈ S,2*p x*y x) = 2*∑ x ∈ S,p x*y x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hr]; ring

theorem pair_price (x y : ℝ) (hs : x+y ≠ 0) :
    (x-y)^2 = (x^2-y^2)^2/(x+y)^2 := by
  field_simp; ring

theorem denominator_drop (a b u v : ℝ)
    (ha : 0<a) (hab : a≤b) :
    (u-v)^2/b^2 ≤ (u-v)^2/a^2 := by
  apply div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos ha 2)
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0≤b+a by linarith)]
theorem denominator_strict (a b u v : ℝ)
    (ha : 0<a) (hab : a<b) (huv : u≠v) :
    (u-v)^2/b^2 < (u-v)^2/a^2 := by
  apply div_lt_div_of_pos_left (sq_pos_of_ne_zero (sub_ne_zero.mpr huv)) (pow_pos ha 2)
  nlinarith [mul_pos (sub_pos.mpr hab) (show 0<b+a by linarith)]

theorem root_example (z : ℝ) (hz : z^2=2) :
    (3*z/2)^2=(7:ℝ)/2+1 ∧
    (5*z/2)^2=(7:ℝ)/2+9 ∧ (2*z)^2=(7:ℝ)/2+9/2 ∧
    (3*z/2+5*z/2)/2=2*z := by
  constructor <;> try nlinarith
  constructor <;> try nlinarith
  constructor <;> nlinarith

theorem time_example (z : ℝ) (hz : 0<z) :
    (1:ℝ)/(3*z/2)+1/(5*z/2)>2/(2*z) := by
  have h := mul_pos hz (show 0<(15:ℝ) by norm_num)
  apply (lt_of_mul_lt_mul_right ?_ (le_of_lt h))
  field_simp [ne_of_gt hz]; nlinarith

#print axioms clock_square
#print axioms clock_min
#print axioms clock_attains
#print axioms variance_pair
#print axioms pair_price
#print axioms denominator_drop
#print axioms denominator_strict
#print axioms root_example
#print axioms time_example
end MacroGeometry
