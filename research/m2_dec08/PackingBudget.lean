import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite-resolution balance after integrating the good source sections. -/
namespace M2PackingBudget

theorem cube {q a R : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (hR : 0 ≤ R)
    (split : ∀ u : ℝ, 0 < u → q*u^2 ≤ a*u^3 + R) :
    q^3 ≤ 8*a^2*R := by
  by_cases hp : q = 0
  · subst q
    simpa using (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (sq_nonneg a)) hR)
  have hq' : 0 < q := lt_of_le_of_ne hq (Ne.symm hp)
  let u := q/(2*(a+1))
  have hu : 0 < u := by dsimp [u]; positivity
  have heu : 2*(a+1)*u=q := by dsimp [u]; field_simp
  have hru : 0 < R := by
    have h := split u hu
    nlinarith [sq_pos_of_pos hu, mul_pos hu (sq_pos_of_pos hu),
      congrArg (fun p : ℝ => p*u^2) heu]
  let v := Real.sqrt (2*R/q)
  have hv : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have hv2 : v^2=2*R/q := Real.sq_sqrt (by positivity)
  have hvq : v^2*q=2*R := (eq_div_iff hq'.ne').mp hv2
  have hh := split v hv
  have first : q ≤ 2*a*v := by
    by_contra! hn
    have he := mul_lt_mul_of_pos_right hn (sq_pos_of_pos hv)
    nlinarith
  have second := mul_nonneg (sub_nonneg.mpr first)
    (show 0 ≤ 2*a*v+q by positivity)
  have last := mul_nonneg (show 0 ≤ (2*a*v)^2-q^2 by nlinarith) hq
  nlinarith [congrArg (fun p : ℝ => 4*a^2*p) hvq]

#print axioms cube
end M2PackingBudget
