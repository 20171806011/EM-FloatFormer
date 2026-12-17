import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace M2TargetFibers
noncomputable def F (s : ℝ) : ℝ := s+Real.exp s

theorem F_grows {s s' : ℝ} (hs : 0 ≤ s) (horder : s ≤ s') :
    2*(s'-s) ≤ F s'-F s := by
  have he := Real.add_one_le_exp (s'-s)
  have hdelta := show 0 ≤ s'-s by linarith
  have hs' : 1 ≤ Real.exp s := by simpa using (Real.exp_le_exp.mpr hs)
  have hm := mul_le_mul_of_nonneg_left (show s'-s ≤ Real.exp (s'-s)-1 by linarith)
    (Real.exp_pos s).le
  have hg := mul_le_mul_of_nonneg_right hs' hdelta
  have hprod : Real.exp s*(Real.exp (s'-s)-1)=Real.exp s'-Real.exp s := by
    rw [mul_sub, mul_one, ← Real.exp_add, show s+(s'-s)=s' by ring]
  unfold F
  nlinarith only [hm, hg, hprod]

/-- Two query outputs on a shared observation remove the q=0 coordinate.
At fixed reading the true possible S-values lie in one short interval. -/
theorem state_diameter {s s' z z' t u K : ℝ} (hs : 0 ≤ s) (horder : s ≤ s')
    (hb : 0 < u-t) (h₀ : |(z'-t*F s')-(z-t*F s)| ≤ K)
    (h₁ : |(z'-u*F s')-(z-u*F s)| ≤ K) :
    s'-s ≤ K/(u-t) := by
  apply (le_div_iff₀ hb).mpr
  have hp := F_grows hs horder
  have hh : (u-t)*(F s'-F s) ≤ 2*K := by
    rw [show (u-t)*(F s'-F s) =
      ((z'-t*F s')-(z-t*F s))-((z'-u*F s')-(z-u*F s)) by ring]
    exact (le_abs_self _).trans ((abs_sub _ _).trans (by linarith))
  have he := mul_le_mul_of_nonneg_left hp hb.le
  nlinarith only [he, hh]

end M2TargetFibers
#print axioms M2TargetFibers.F_grows
#print axioms M2TargetFibers.state_diameter
