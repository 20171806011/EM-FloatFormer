import TapeLaw

namespace FullCube

/-- Two atoms at horizon three. The counts are independent finite data.
    Normalize so that the larger count multiplies p (1-p)^2. -/
theorem quadratic_peak {p : ℝ} : p*(1-p)^2+p^2*(1-p) ≤ 1/4 := by
  nlinarith [sq_nonneg (p-1/2)]

theorem cubic_peak {p : ℝ} (h : p≤1) : 2*p*(1-p)^2 ≤ 8/27 := by
  have b := mul_nonneg (sq_nonneg (3*p-1)) (show 0≤4-3*p by linarith)
  linarith

theorem attain :
    let f (a b p : ℝ) := a*p*(1-p)^2+b*p^2*(1-p)
    f 1 1 (1/2) = 1/4 ∧ f 2 0 (1/3) = 8/27 ∧ f 2 2 (1/2) = 1/2 := by
  norm_num

#print axioms quadratic_peak
#print axioms cubic_peak
#print axioms attain
end FullCube
