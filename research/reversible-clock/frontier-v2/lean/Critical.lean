import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact minimization of the critical-scale relaxed expression. -/
namespace FrontierRelaxation

noncomputable def g (p s : ℝ) : ℝ :=
  (8/3)*((Real.sqrt (s+p))^3 - (Real.sqrt s)^3) + 8*(1-p)*Real.sqrt s

noncomputable def polynomial (u t : ℝ) : ℝ :=
  (8/3)*(t^3-u^3) + 8*(1-(t^2-u^2))*u

theorem parametrize {s p : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p) :
    g p s = polynomial (Real.sqrt s) (Real.sqrt (s+p)) := by
  unfold g polynomial
  rw [Real.sq_sqrt hs, Real.sq_sqrt (add_nonneg hs hp)]
  ring

theorem interior_gap (u t : ℝ) :
    polynomial u t - polynomial u (2*u) = (8/3)*(t-2*u)^2*(t+u) := by
  unfold polynomial
  ring

theorem endpoint_gap (u t v : ℝ) :
    polynomial u t - polynomial u v =
      (8/3)*(v-t)*((3/2)*(2*u-v)*(t+v)+(v-t)*(t+v/2)) := by
  unfold polynomial
  ring

theorem clipped_unique {s : ℝ} (hs : 0 < s) :
    0 ≤ min (3*s) 1 ∧ min (3*s) 1 ≤ 1 ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 1 → p ≠ min (3*s) 1 → g (min (3*s) 1) s < g p s := by
  refine ⟨le_min (by positivity) zero_le_one, min_le_right _ _, ?_⟩
  intro p hp hlo hne
  let u := Real.sqrt s
  let t := Real.sqrt (s+p)
  have hu : 0 < u := Real.sqrt_pos.2 hs
  have ht : 0 < t := Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg hs hp)
  have u2 : u^2 = s := Real.sq_sqrt hs.le
  have t2 : t^2 = s+p := Real.sq_sqrt (add_nonneg hs.le hp)
  by_cases cut : 3*s ≤ 1
  · rw [min_eq_left cut] at hne ⊢
    have h3 : 0 ≤ 3*s := by positivity
    have root : Real.sqrt (s+3*s) = 2*u := by
      apply (Real.sqrt_eq_iff_eq_sq (add_nonneg hs.le h3) (by positivity)).2
      nlinarith
    have hdiff : t-2*u ≠ 0 := by
      intro hz
      apply hne
      have he : t = 2*u := sub_eq_zero.mp hz
      rw [he] at t2
      nlinarith
    rw [parametrize hs.le h3, root, parametrize hs.le hp]
    change polynomial u (2*u) < polynomial u t
    have hpos : 0 < (8/3:ℝ)*(t-2*u)^2*(t+u) :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hdiff)) (add_pos ht hu)
    linarith [interior_gap u t]
  · have cut' : 1 ≤ 3*s := le_of_lt (lt_of_not_ge cut)
    rw [min_eq_right cut'] at hne ⊢
    let v := Real.sqrt (s+1)
    have hv : 0 < v := Real.sqrt_pos.2 (by linarith)
    have v2 : v^2 = s+1 := Real.sq_sqrt (by linarith)
    have htv : t < v := Real.sqrt_lt_sqrt (add_nonneg hs.le hp)
      (add_lt_add_right (lt_of_le_of_ne hlo hne) s)
    have cap : v ≤ 2*u := by nlinarith [sq_nonneg (v-2*u)]
    rw [parametrize hs.le zero_le_one, parametrize hs.le hp]
    change polynomial u v < polynomial u t
    have hterm : 0 < (8/3:ℝ)*(v-t)*((3/2)*(2*u-v)*(t+v)+(v-t)*(t+v/2)) := by
      have hvt : 0 < v-t := sub_pos.mpr htv
      have hcap : 0 ≤ 2*u-v := sub_nonneg.mpr cap
      positivity
    linarith [endpoint_gap u t v]

#print axioms parametrize
#print axioms interior_gap
#print axioms endpoint_gap
#print axioms clipped_unique
end FrontierRelaxation
