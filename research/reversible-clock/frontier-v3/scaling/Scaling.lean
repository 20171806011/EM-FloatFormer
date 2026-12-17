import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
namespace ReversibleFrontierV3

/-- Compress uniform time by q; reciprocal work grows but retention decreases. -/
theorem compression_cost (a b q : ℝ) (hb : 0 ≤ b) (hq : 0 < q) (hq1 : q ≤ 1) :
    a / q + q * b ≤ (a + b) / q := by
  apply (le_div_iff₀ hq).2
  have hq2 : q*q ≤ 1 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hq2 hb
  have hs : (a / q + q*b)*q = a+(q*q)*b := by
    field_simp
  rw [hs]
  nlinarith

/-- A minimum-work route with this uniform retention upper bound beats
    every higher-work route covered by the stated next work level. -/
theorem small_deadline_gap (u v m d : ℝ) (hd : 0 < d)
    (hgap : m*d^2 < v^2-u^2) :
    u^2/d + m*d < v^2/d := by
  apply (lt_div_iff₀ hd).2
  have hs : (u^2/d + m*d)*d = u^2+m*d^2 := by field_simp
  rw [hs]
  linarith

/-- Fixed-scale dimensional normalization for a primitive. -/
theorem normalize_energy (a gamma m d x : ℝ) (ha : a ≠ 0) (hd : d ≠ 0)
    (hx : x ≠ 0) :
    a/(d*x) + gamma*m*(d*x) = (a/d)*(1/x + (gamma*d^2/a)*m*x) := by
  field_simp

/-- Completing the local square gives a one-sided uniform-clock error. -/
theorem square_clock_bound (t u z : ℝ) (ht : 0 < t) (hu : 0 < u) :
    -(t^2*u*z^2)/4 ≤ (u-t)^2/(t^2*u) + z*(u-t) := by
  have hp : 0 < t^2*u := mul_pos (pow_pos ht _) hu
  have hh : 0 ≤ (u-t+ (t^2*u*z)/2)^2 := sq_nonneg _
  have hr : ((u-t)^2/(t^2*u))*(t^2*u) = (u-t)^2 :=
    div_mul_cancel₀ _ (ne_of_gt hp)
  apply (le_of_mul_le_mul_right ?_ hp)
  rw [add_mul,hr]
  nlinarith only [hh]

#print axioms compression_cost
#print axioms small_deadline_gap
#print axioms normalize_energy
#print axioms square_clock_bound
end ReversibleFrontierV3
