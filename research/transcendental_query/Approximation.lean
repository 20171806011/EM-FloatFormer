import Mathlib.Tactic

namespace TrueQuery

theorem projection_identity (x y t q : ℝ) :
    (x-t*y)-(x-q*y)=-(t-q)*y := by ring

theorem perturbation_bound (x y t q η A : ℝ) (hη : 0≤η)
    (he : |t-q|≤η) (hy : |y|≤A) :
    |(x-t*y)-(x-q*y)|≤η*A := by
  rw [projection_identity,abs_mul,abs_neg]
  exact mul_le_mul he hy (abs_nonneg _) hη

theorem nonzero_gap_transfer (x y t q g η A : ℝ) (hη : 0≤η)
    (he : |t-q|≤η) (hy : |y|≤A) (hg : g≤|x-q*y|) :
    g-η*A≤|x-t*y| := by
  have hb:=perturbation_bound x y t q η A hη he hy
  have ht:=abs_sub_le (x-q*y) (x-t*y) 0
  rw [sub_zero,sub_zero,abs_sub_comm (x-q*y)] at ht
  linarith

/-- A zero approximant projection is not protected by a nonzero gap bound. -/
theorem collapsed_projection (q t y : ℝ) :
    q*y-q*y=0 ∧ q*y-t*y=(q-t)*y := by constructor <;> ring

theorem collapsed_counterexample (r σ q : ℝ) (hr : 0<r) (hσ : 4*r<σ) :
    ∃ t x y : ℝ, x-q*y=0 ∧ 2*r< |x-t*y| ∧ |x-t*y|<σ := by
  refine ⟨q+3*r,q,1,?_,?_,?_⟩ <;> simp only [mul_one]
  · ring
  · have hid : q-(q+3*r)=-(3*r) := by ring
    rw [hid,abs_neg,abs_of_pos (by positivity)]
    linarith
  · have hid : q-(q+3*r)=-(3*r) := by ring
    rw [hid,abs_neg,abs_of_pos (by positivity)]
    linarith

theorem field_guard (H P η A E : ℝ) (hP : 0<P)
    (h : 2*E+η*A<H/P) : 2*E<H/P-η*A := by linarith

/-- Changing the query in the answer would add a separate target bias. -/
theorem query_bias (z f t q : ℝ) : |(z-t*f)-(z-q*f)|=|t-q| *|f| := by
  rw [projection_identity,abs_mul,abs_neg]
end TrueQuery
#print axioms TrueQuery.projection_identity
#print axioms TrueQuery.perturbation_bound
#print axioms TrueQuery.nonzero_gap_transfer
#print axioms TrueQuery.collapsed_projection
#print axioms TrueQuery.collapsed_counterexample
#print axioms TrueQuery.field_guard
#print axioms TrueQuery.query_bias
