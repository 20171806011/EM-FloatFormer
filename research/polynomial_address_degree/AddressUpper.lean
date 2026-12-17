import GaussianApproximation
import Mathlib.Tactic
namespace PolynomialAddress
open MeasureTheory ProbabilityTheory Set

/-- The old guard is already a quarter-period guard; cache is unchanged. -/
theorem inherited_quarter_guard {r σ U H P E : ℝ}
    (hr : 0<r) (hH : 4*(σ+r)+12*σ*U≤H) (hP : H≤P)
    (hE : E≤σ+3*σ*U+r/4) : E<P/4 := by linarith

theorem smoothed_good_error {v q T r : ℝ}
    (hq : |q-T|≤r/4) (hv : |v-q|≤r/16) : |v-T|≤5*r/16 := by
  have h := abs_sub_le v q T
  linarith

/-- No clipping: the temporary trigonometric decoder grows at most linearly. -/
theorem unbounded_tail_envelope {B T R σ H z : ℝ}
    (hB : |B-T|≤σ+3*σ*|z|) (hR : |R|≤H) :
    |(B-R)-T|≤σ+H+3*σ*|z| := by
  have h := abs_sub (B-T) R
  have hid : (B-R)-T=(B-T)-R := by ring
  rw [hid]
  linarith

theorem tail_square_bound {a σ z e : ℝ} (ha : 0≤a) (hσ : 0≤σ)
    (he : |e|≤a+3*σ*|z|) : e^2≤2*a^2+18*σ^2*z^2 := by
  have hh := (sq_le_sq₀ (abs_nonneg e) (by positivity)).mpr he
  rw [sq_abs] at hh
  nlinarith [sq_nonneg (a-3*σ*|z|),sq_abs z]

/-- Original guard constants make the uncut Gaussian tail harmless. -/
theorem tail_coefficient {σ H U : ℝ} (hσ : 0≤σ) (hU : 1≤U)
    (hH : 12*σ*U≤H) (hH1 : H≤1) :
    4*(σ+H)^2+36*σ^2*(U+1)≤8 := by
  have hH0 : 0≤H := le_trans (by positivity) hH
  have hsmall : 12*σ≤H := le_trans (by nlinarith) hH
  have hprod := mul_le_mul_of_nonneg_left hH hσ
  have hprod' := mul_le_mul_of_nonneg_left hsmall hH0
  have hsq : σ^2≤H^2/144 := by nlinarith
  have hHsq : H^2≤1 := by nlinarith
  nlinarith [mul_nonneg hσ (show 0≤U-1 by linarith),sq_nonneg (H-12*σ)]

theorem tail_budget {r σ H U E : ℝ}
    (hc : 4*(σ+H)^2+36*σ^2*(U+1)≤8)
    (hE : E≤(4*(σ+H)^2+36*σ^2*(U+1))*(r^2/128)) : E≤r^2/16 := by
  have h := mul_le_mul_of_nonneg_right hc (show 0≤r^2/128 by positivity)
  nlinarith

/-- Full Gaussian expectation budgets, not a truncated-noise empirical score. -/
theorem full_risk_budget {r good bad approx risk : ℝ}
    (hg : good≤(5*r/16)^2) (hb : bad≤r^2/16) (ha : approx≤(r/16)^2)
    (hrisk : risk≤2*(good+bad)+2*approx) : risk≤21*r^2/64 := by nlinarith

theorem raw_real_polynomial_form (A c y : ℝ) (p : Polynomial ℝ) :
    A+c*y-p.eval y=(Polynomial.C A+Polynomial.C c*Polynomial.X-p).eval y := by
  simp only [Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X]

end PolynomialAddress
#print axioms PolynomialAddress.inherited_quarter_guard
#print axioms PolynomialAddress.smoothed_good_error
#print axioms PolynomialAddress.unbounded_tail_envelope
#print axioms PolynomialAddress.tail_square_bound
#print axioms PolynomialAddress.tail_coefficient
#print axioms PolynomialAddress.tail_budget
#print axioms PolynomialAddress.full_risk_budget
#print axioms PolynomialAddress.raw_real_polynomial_form
