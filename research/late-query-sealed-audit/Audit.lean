import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Audit
theorem signed_cross_cancels (a b : ℝ) :
    ((1+a)*(1+b)+(1-a)*(1-b))/2 = 1+a*b := by ring

theorem same_label_moment (d p : ℝ) :
    1-p+p*(((1-2*d)^2+(1+2*d)^2)/2) = 1+4*p*d^2 := by ring

theorem different_label_moment (d p q : ℝ) :
    1-p-q+p*((1-2*d+1+2*d)/2)+q*((1-2*d+1+2*d)/2) = 1 := by ring

theorem uniform_mixture_excess (k x : ℝ) (hk : k ≠ 0) :
    (k*x+k*(k-1))/(k*k)-1 = (x-1)/k := by field_simp; ring

theorem detectable_moment_lower (v s c : ℝ) (hs : 0 ≤ s)
    (h1 : s ≤ v) (h3 : 4*v^2 ≤ c) :
    4*s^2 ≤ c := by
  have hprod := mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ v+s by linarith)
  nlinarith

end Audit

#print axioms Audit.signed_cross_cancels
#print axioms Audit.same_label_moment
#print axioms Audit.different_label_moment
#print axioms Audit.uniform_mixture_excess
#print axioms Audit.detectable_moment_lower
