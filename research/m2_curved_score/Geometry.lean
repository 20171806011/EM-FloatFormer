import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace M2CurvedGeometry

/-- The two sensor means stay close in the sheared rectangle. -/
theorem second_mean {s s' y y' b H σ : ℝ} (hy : |y-y'| ≤ σ)
    (hs : |s-s'| ≤ H) (hb : |b| *H ≤ σ) :
    |(y-b*s)-(y'-b*s')| ≤ 2*σ := by
  rw [show (y-b*s)-(y'-b*s') = (y-y') - b*(s-s') by ring]
  calc
    _ ≤ |y-y'| + |b*(s-s')| := abs_sub _ _
    _ = |y-y'| + |b| *|s-s'| := by rw [abs_mul]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hs (abs_nonneg b)]

/-- Two accurate targets remove Z. The geometric input F' ≥ 2 can then be used. -/
theorem two_target_difference {s s' z z' t u R : ℝ} (F : ℝ → ℝ)
    (h₀ : |(z-t*F s)-(z'-t*F s')| ≤ R)
    (h₁ : |(z-u*F s)-(z'-u*F s')| ≤ R) :
    |u-t| * |F s-F s'| ≤ 2*R := by
  rw [← abs_mul, show (u-t)*(F s-F s') =
    ((z-t*F s)-(z'-t*F s'))-((z-u*F s)-(z'-u*F s')) by ring]
  exact (abs_sub _ _).trans (by linarith)

/-- Dimension-dependent area and mass are accounted for separately. -/
theorem rectangle_account {k θ bad n M H σ Δ P : ℝ}
    (hn : 0 ≤ n) (hm : 0 ≤ M)
    (hH : 0 < H) 
    (cover : θ ≤ bad+n*k*M*σ*Δ^2)
    (rect : k*(H*σ) ≤ P) :
    θ ≤ bad+n*M*Δ^2*P/H := by
  apply cover.trans
  apply add_le_add_right
  apply (le_div_iff₀ hH).mpr
  have hh := mul_le_mul_of_nonneg_left rect (mul_nonneg (mul_nonneg hn hm) (sq_nonneg Δ))
  linarith only [show n*k*M*σ*Δ^2*H = (n*M*Δ^2)*(k*(H*σ)) by ring, hh]

/-- In the positive retained mass regime the square-root width contributes to the count. -/
theorem positive_mass {θ bad n h c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hh : 0 < h) (hb : bad ≤ θ/2) (hineq : θ ≤ bad+c*n*r^2/h) :
    θ*h/(2*c*r^2) ≤ n := by
  apply (div_le_iff₀ (by positivity)).mpr
  have hsub : θ/2 ≤ c*n*r^2/h := by linarith
  have hcross := (le_div_iff₀ hh).mp hsub
  linarith only [show θ*h = 2*(θ/2*h) by ring, hcross,
    show n*(2*c*r^2) = 2*(c*n*r^2) by ring]

theorem conditional_width_exponents (a : ℝ) :
    (2-(1-a)/2)/2 = 3/4+a/4 := by ring
theorem upper_width_frontier : (3/4 : ℚ)+(3/7)/4 = 6/7 := by norm_num
end M2CurvedGeometry
#print axioms M2CurvedGeometry.second_mean
#print axioms M2CurvedGeometry.two_target_difference
#print axioms M2CurvedGeometry.rectangle_account
#print axioms M2CurvedGeometry.positive_mass
#print axioms M2CurvedGeometry.conditional_width_exponents
#print axioms M2CurvedGeometry.upper_width_frontier
