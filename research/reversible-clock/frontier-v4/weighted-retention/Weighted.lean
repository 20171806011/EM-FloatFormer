import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace WeightedRetention

/-- Cauchy for the two deleted steps, expressed in square-root work units. -/
theorem pair_work (p q x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (p+q)^2/(x+y) ≤ p^2/x + q^2/y := by
  have hp : 0 < x*y*(x+y) := mul_pos (mul_pos hx hy) (add_pos hx hy)
  have id :
      ((p^2/x + q^2/y) - (p+q)^2/(x+y))*(x*y*(x+y)) = (p*y-q*x)^2 := by
    field_simp
    ; ring
  have nonneg : 0 ≤ ((p^2/x+q^2/y)-(p+q)^2/(x+y))*(x*y*(x+y)) := by
    rw [id]; exact sq_nonneg _
  have := nonneg_of_mul_nonneg_left nonneg hp
  linarith

/-- A direct, checkable retention break-even inequality. -/
theorem weighted_gain (a b gamma w d duration r saved : ℝ)
    (_ha : 0 < a) (hb : 0 ≤ b) (hg : 0 < gamma) (hw : 0 < w)
    (ht : 0 < duration) (hD : r+duration < d)
    (hsv : a^2/duration + gamma*(b+w/2)*duration - gamma*w*r ≤ saved) :
    2*a*Real.sqrt (gamma*(b+3*w/2)) - gamma*w*d < saved := by
  let v : ℝ := gamma*(b+3*w/2)
  have hv : 0 ≤ v := mul_nonneg hg.le (by linarith)
  have hv2 : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv
  have square : (a- Real.sqrt v * duration)^2 / duration =
      a^2/duration + v*duration - 2*a*Real.sqrt v := by
    field_simp
    nlinarith [mul_eq_mul_left_iff.mp (show duration^2 * (Real.sqrt v)^2 = duration^2 * v by rw [hv2])]
  have hn : 0 ≤ (a- Real.sqrt v * duration)^2/duration :=
    div_nonneg (sq_nonneg _) (le_of_lt ht)
  have hd := mul_lt_mul_of_pos_left hD (mul_pos hg hw)
  dsimp [v] at *
  nlinarith only [square,hn,hd,hsv]

end WeightedRetention
#print axioms WeightedRetention.pair_work
#print axioms WeightedRetention.weighted_gain
