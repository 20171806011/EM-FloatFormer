import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AdaptiveAudit

theorem eliminated_bad_round (m h e p : ℝ) (hh : 0 < h)
    (half : m ≤ 2*h) (he : 0 ≤ e) (hm : h*p ≤ m*e) : e+p ≤ 3*e := by
  have : m*e ≤ 2*h*e := by nlinarith only [mul_le_mul_of_nonneg_right half he]
  have hp : h*p ≤ h*(2*e) := by nlinarith
  by_contra! hbad
  have hv := mul_lt_mul_of_pos_left (show 2*e < p by linarith) hh
  exact (not_lt_of_ge hp) hv

theorem geometric_error_budget (b q : ℝ) (n : ℕ) :
    (Finset.range n).sum (fun r => b * q^r * (1-q)) = b*(1-q^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem kl_reverse_arithmetic (d : ℝ) (hd : 0 ≤ d) (hdu : d ≤ 1/4)
    (k : ℝ) (hb : k*(1-4*d^2) ≤ 2*d^2) : k ≤ 8/3*d^2 := by
  have hd2 : d^2 ≤ 1/16 := by nlinarith [mul_nonneg (sub_nonneg.mpr hdu) (show 0 ≤ 1/4+d by linarith)]
  by_contra! h
  have hk : 0 ≤ k := by nlinarith [sq_nonneg d]
  have hp := mul_nonneg hk (show 0 ≤ (1-4*d^2)-3/4 by linarith)
  nlinarith

theorem adaptive_rate_arithmetic (k d g n : ℝ)
    (h1 : 2*k*g^2 ≤ (8/3*d^2)*n) : 3/4*k*g^2 ≤ d^2*n := by
  linarith

end AdaptiveAudit

#print axioms AdaptiveAudit.eliminated_bad_round
#print axioms AdaptiveAudit.geometric_error_budget
#print axioms AdaptiveAudit.kl_reverse_arithmetic
#print axioms AdaptiveAudit.adaptive_rate_arithmetic
