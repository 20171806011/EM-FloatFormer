import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Query-pair risk budgeting on a finite grid. An unordered edge is given
one orientation. Its two endpoint incidences are both charged. -/
namespace M3GridDispersion

/-- A bound on each query's total pair weight controls the averaged
risk at the two endpoints of the sampled edge. -/
theorem pair_risk_budget {ι : Type*} [Fintype ι] (w : ι → ι → ℝ)
    (risk : ι → ℝ) (cap : ℝ) (hr : ∀ i, 0 ≤ risk i)
    (load : ∀ i, (∑ j, w i j) + (∑ j, w j i) ≤ cap) :
    (∑ i, ∑ j, w i j * (risk i + risk j)) ≤ cap * ∑ i, risk i := by
  calc
    _ = (∑ i, ∑ j, w i j * risk i) + (∑ i, ∑ j, w i j * risk j) := by
      simp only [mul_add, Finset.sum_add_distrib]
    _ = (∑ i, ∑ j, w i j * risk i) + (∑ j, ∑ i, w i j * risk j) := by
      congr 1
      exact Finset.sum_comm
    _ = ∑ i, ((∑ j, w i j) + (∑ j, w j i)) * risk i := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ ∑ i, cap * risk i := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (load i) (hr i)
    _ = _ := (Finset.mul_sum ..).symm

#print axioms pair_risk_budget

end M3GridDispersion
