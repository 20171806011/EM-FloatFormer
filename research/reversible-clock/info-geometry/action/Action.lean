import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ComputationGeometry

theorem action_square
    (a b time : ℝ) (ht : 0 < time) :
    (a - b*time)^2/time = a^2/time+b^2*time-2*a*b := by
  apply (div_eq_iff ht.ne').2
  field_simp; ring

theorem pointwise_price
    (g r l time : ℝ) (hg : 0 ≤ g) (hr : 0 ≤ r+l) (ht : 0 < time) :
    2*Real.sqrt g*Real.sqrt (r+l) ≤ g/time+r*time+l*time := by
  have hs := action_square (Real.sqrt g) (Real.sqrt (r+l)) time ht
  rw [Real.sq_sqrt hg, Real.sq_sqrt hr] at hs
  have hn : 0 ≤ (Real.sqrt g - Real.sqrt (r+l)*time)^2/time :=
    div_nonneg (sq_nonneg _) ht.le
  nlinarith only [hn, hs]

theorem pointwise_price_touch
    (g q : ℝ) (hg : 0 < g) (hq : 0 < q) :
    let t := Real.sqrt g / Real.sqrt q
    g/t+q*t = 2*Real.sqrt g*Real.sqrt q := by
  dsimp
  have u := (Real.sqrt_pos.2 hg).ne'
  have v := (Real.sqrt_pos.2 hq).ne'
  have h1 := Real.sq_sqrt hg.le
  have h2 := Real.sq_sqrt hq.le
  field_simp
  nlinarith only [congrArg (fun x : ℝ => x * (Real.sqrt q)^2) h1,
    congrArg (fun x : ℝ => x * (Real.sqrt g)^2) h2]

theorem chart_gauge
    (g r time h : ℝ) (ht : 0 < time) (hh : 0 < h) :
    (g*h^2)/(time*h)+r*(time*h) = h*(g/time+r*time) := by
  field_simp

theorem calibration_upper
    (g r c G R C time upper : ℝ)
    (ht : 0 < time) (hg : G ≤ upper*g) (hr : R ≤ upper*r) (hc : C ≤ upper*c) :
    G/time+R*time+C ≤ upper*(g/time+r*time+c) := by
  have h1 := div_le_div_of_nonneg_right hg ht.le
  have h2 := mul_le_mul_of_nonneg_right hr ht.le
  rw [mul_div_assoc] at h1
  nlinarith only [h1,h2,hc]

theorem capacity_sandwich
    (m m' cap delta : ℝ) (a : m' ≤ m+delta) (b : m ≤ m'+delta) :
    (m ≤ cap-delta → m' ≤ cap) ∧ (m' ≤ cap → m ≤ cap+delta) := by
  constructor <;> intro h <;> linarith

end ComputationGeometry
#print axioms ComputationGeometry.action_square
#print axioms ComputationGeometry.pointwise_price
#print axioms ComputationGeometry.pointwise_price_touch
#print axioms ComputationGeometry.chart_gauge
#print axioms ComputationGeometry.calibration_upper
#print axioms ComputationGeometry.capacity_sandwich
