import GaussianSech
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule

open Set Filter MeasureTheory
open scoped Interval

namespace M2Gaussian

noncomputable def envelope (x : ℝ) : ℝ := Real.exp (-(x^2/2))
noncomputable def inner (y x : ℝ) : ℝ := envelope x * sech (x*(y/2))
noncomputable def innerD (y x : ℝ) : ℝ :=
  (-x * envelope x) * sech (x*(y/2)) + envelope x * (sechD (x*(y/2)) * (y/2))
noncomputable def innerDD (y x : ℝ) : ℝ :=
  ((x^2-1) * envelope x) * sech (x*(y/2)) +
  2 * (-x * envelope x) * (sechD (x*(y/2)) * (y/2)) +
  envelope x * (sechDD (x*(y/2)) * (y/2)^2)

private theorem envelope_d (x : ℝ) : HasDerivAt envelope (-x * envelope x) x := by
  convert ((((hasDerivAt_id x).pow 2).div_const 2).neg.exp) using 1 <;>
    first | rfl | simp [envelope]; ring

private theorem envelope_dd (x : ℝ) :
    HasDerivAt (fun t => -t * envelope t) ((x^2-1)*envelope x) x := by
  convert ((hasDerivAt_id x).neg.mul (envelope_d x)) using 1 <;> first | rfl | simp; ring

set_option maxHeartbeats 1800000 in
private theorem scaled_s_d (y x : ℝ) :
    HasDerivAt (fun t => sech (t*(y/2))) (sechD (x*(y/2))*(y/2)) x := by
  convert (sech_hasDerivAt (x*(y/2))).comp x ((hasDerivAt_id x).mul_const (y/2))
    using 1 <;> first | rfl | simp

private theorem scaled_s_dd (y x : ℝ) :
    HasDerivAt (fun t => sechD (t*(y/2))*(y/2)) (sechDD (x*(y/2))*(y/2)^2) x := by
  simpa [pow_two, mul_assoc] using (((sechD_hasDerivAt _).comp x
    ((hasDerivAt_id x).mul_const (y/2))).mul_const (y/2))

theorem inner_d (y x : ℝ) : HasDerivAt (inner y) (innerD y x) x :=
  (envelope_d x).mul (scaled_s_d y x)

theorem inner_dd (y x : ℝ) : HasDerivAt (innerD y) (innerDD y x) x := by
  convert (((envelope_dd x).mul (scaled_s_d y x)).add
    ((envelope_d x).mul (scaled_s_dd y x))) using 1 <;> first
    | rfl
    | dsimp [innerDD]; ring

private theorem envelope_bounds (x : ℝ) :
    |envelope x| ≤ 1 ∧ |-x * envelope x| ≤ 1 ∧ |(x^2-1)*envelope x| ≤ 1 := by
  have hE := Real.exp_pos (x^2/2)
  have h := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ x^2/2)
  have h₀ : (1 : ℝ) ≤ Real.exp (x^2/2) := Real.one_le_exp (by positivity)
  have h₁ : |x| ≤ Real.exp (x^2/2) := by nlinarith [sq_nonneg (|x|-1), sq_abs x, sq_nonneg (x^2/2)]
  have h₂ : |x^2-1| ≤ Real.exp (x^2/2) := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (x^2/2-1), sq_nonneg x]
  simp only [envelope, Real.exp_neg, abs_mul, abs_inv, abs_of_pos hE, abs_neg]
  exact ⟨inv_le_one_of_one_le₀ h₀,
    by rw [← div_eq_mul_inv]; exact (div_le_one hE).mpr h₁,
    by rw [← div_eq_mul_inv]; exact (div_le_one hE).mpr h₂⟩

private theorem unit_product {x z : ℝ} (hx : |x| ≤ 1) (hz : |z| ≤ 1) : |x*z| ≤ 1 := by
  rw [abs_mul]
  calc |x| * |z| ≤ 1 * 1 := mul_le_mul hx hz (abs_nonneg z) zero_le_one
       _ = 1 := one_mul 1

private theorem scaled_product {x n : ℝ} (hx : |x| ≤ 1) (hn : 0 ≤ n) : |x*n| ≤ n := by
  rw [abs_mul, abs_of_nonneg hn]
  exact (mul_le_mul_of_nonneg_right hx hn).trans_eq (one_mul n)

private theorem product_bound {a b c f g h p : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hf : |f| ≤ 1) (hg : |g| ≤ 1) (hh : |h| ≤ 1) (hp : 0 ≤ p) :
    |c*f + 2*b*(g*p) + a*(h*p^2)| ≤ 1+2*p+p^2 := by
  have h₁ : |c*f| ≤ 1 := unit_product hc hf
  have h₂ : |2*b*(g*p)| ≤ 2*p := by
    rw [show 2*b*(g*p) = (b*g)*(2*p) by ring]
    exact scaled_product (unit_product hb hg) (mul_nonneg (by norm_num) hp)
  have h₃ : |a*(h*p^2)| ≤ p^2 := by
    rw [← mul_assoc]
    exact scaled_product (unit_product ha hh) (sq_nonneg p)
  have lhs : |c*f + 2*b*(g*p)| ≤ 1+2*p :=
    (abs_add_le (c*f) (2*b*(g*p))).trans (add_le_add h₁ h₂)
  exact (abs_add_le (c*f+2*b*(g*p)) (a*(h*p^2))).trans (add_le_add lhs h₃)

theorem inner_curvature {y : ℝ} (hy : 0 ≤ y) (x : ℝ) :
    |innerDD y x| ≤ 1+y+y^2/4 := by
  obtain ⟨h₀,h₁,h₂⟩ := envelope_bounds x
  have hs : |sech (x*(y/2))| ≤ 1 := by rw [abs_of_pos (sech_pos _)]; exact sech_le_one _
  unfold innerDD
  apply (product_bound h₀ h₁ h₂ hs (abs_sechD_le (x*(y/2))) (abs_sechDD_le (x*(y/2)))
    (by positivity : 0 ≤ y/2)).trans
  linarith

/-- Analytic error in the inner composite trapezoidal computation. -/
theorem inner_trapezoid {y : ℝ} (hy : 0 ≤ y) :
    |trapezoidal_integral (inner y) 3072 0 8 - ∫ x in (0:ℝ)..8, inner y x| ≤
      8*(1+y+y^2/4)/(12*384^2) := by
  have hc : ContDiff ℝ 2 (inner y) := by
    unfold inner envelope sech
    fun_prop (disch := intro t; exact (Real.cosh_pos _).ne')
  have hbound (x : ℝ) : |iteratedDerivWithin 2 (inner y) [[(0:ℝ),8]] x| ≤ 1+y+y^2/4 := by
    by_cases hx : x ∈ [[(0:ℝ),8]]
    · rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (by norm_num)) hc.contDiffAt hx,
        iteratedDeriv_succ, iteratedDeriv_one]
      have hd : deriv (inner y) = innerD y := funext fun t => (inner_d y t).deriv
      rw [hd, (inner_dd y x).deriv]
      exact inner_curvature hy x
    · have hcl : x ∉ closure [[(0:ℝ),8]] := by simpa only [isClosed_uIcc.closure_eq] using hx
      rw [iteratedDerivWithin_succ, derivWithin_zero_of_not_accPt (fun h => hcl h.clusterPt.mem_closure),
        abs_zero]
      positivity
  have h := trapezoidal_error_le_of_c2 hc.contDiffOn hbound (by norm_num : 0 < 3072)
  unfold trapezoidal_error at h
  convert h using 1
  norm_num
  ring

#print axioms inner_d
#print axioms inner_dd
#print axioms inner_curvature
#print axioms inner_trapezoid

end M2Gaussian
