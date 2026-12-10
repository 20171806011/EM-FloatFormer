import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace M2Merge
variable {ι : Type*}

/-- The exact weighted projection equation after subtracting the minimizer. -/
theorem centered_sum (s : Finset ι) (w x : ι → ℝ) (m : ℝ)
    (hm : (∑ i ∈ s, w i*x i) = (∑ i ∈ s, w i)*m) :
    ∑ i ∈ s, w i*(x i-m) = 0 := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ←Finset.sum_mul, hm, sub_self]

/-- Exact excess true squared risk for using the wrong common branch predictor. -/
theorem variance_change (s : Finset ι) (w x : ι → ℝ) (m c : ℝ)
    (hm : (∑ i ∈ s, w i*x i) = (∑ i ∈ s, w i)*m) :
    (∑ i ∈ s, w i*(x i-c)^2) =
      (∑ i ∈ s, w i*(x i-m)^2) + (∑ i ∈ s, w i)*(c-m)^2 := by
  have decomp (i : ι) :
      w i*(x i-c)^2 = w i*(x i-m)^2 + 2*(m-c)*(w i*(x i-m)) + w i*(c-m)^2 := by ring
  simp_rw [decomp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ←Finset.mul_sum,
      centered_sum s w x m hm, mul_zero, add_zero, ←Finset.sum_mul]

/-- Pair dispersion equals twice centered variance times total mass, at the
actual weighted message barycenter. No uniform-weight assumption. -/
theorem pair_variance (s : Finset ι) (w x : ι → ℝ) (m : ℝ)
    (hm : (∑ i ∈ s, w i*x i) = (∑ i ∈ s, w i)*m) :
    (∑ i ∈ s, ∑ j ∈ s, w i*w j*(x i-x j)^2) =
      2*(∑ i ∈ s, w i)*(∑ i ∈ s, w i*(x i-m)^2) := by
  have line (i : ι) :
      (∑ j ∈ s, w i*w j*(x i-x j)^2) =
        w i*((∑ j ∈ s, w j*(x j-m)^2) + (∑ j ∈ s, w j)*(x i-m)^2) := by
    simp_rw [mul_assoc (w i)]
    rw [←Finset.mul_sum]
    congr 1
    simp_rw [(show ∀ j, (x i-x j)^2=(x j-x i)^2 by intro j; ring)]
    exact variance_change s w x m (x i) hm
  simp_rw [line, mul_add]
  rw [Finset.sum_add_distrib, ←Finset.sum_mul]
  have second (i : ι) : w i*((∑ j ∈ s, w j)*(x i-m)^2) =
                        (∑ j ∈ s, w j)*(w i*(x i-m)^2) := by ring
  simp_rw [second, ←Finset.mul_sum]
  ring

/-- Thinning or forgetting old tags only decreases the cost of fitting a
constant to a hidden mixture. The finite fibre assumption is explicit. -/
theorem fit_thin (s : Finset ι) (b w x : ι → ℝ) (c : ℝ)
    (hw : ∀ i ∈ s, b i ≤ w i) :
    ∑ i ∈ s, b i*(x i-c)^2 ≤ ∑ i ∈ s, w i*(x i-c)^2 := by
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hw i hi) (sq_nonneg _)

/-- Transfer an observed fibre cost to affine predictors without an
uncancelled first-order or linear term. -/
theorem perturb_cost (s : Finset ι) (b x v : ι → ℝ) (c : ℝ)
    (hb : ∀ i ∈ s, 0≤b i) :
    ∑ i ∈ s, b i*(v i-c)^2 ≤
      2*(∑ i ∈ s, b i*(x i-c)^2)+2*(∑ i ∈ s,b i*(v i-x i)^2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have h : (v i-c)^2 ≤ 2*(x i-c)^2+2*(v i-x i)^2 := by nlinarith [sq_nonneg ((x i-c)-(v i-x i))]
  have h' := mul_le_mul_of_nonneg_left h (hb i hi)
  linarith only [h']

/-- The quadratic central-window moment controls both affine coefficients.
For any fixed interval the integral gives coefficients W and W^3/12. -/
theorem affine_coefficients (a b m : ℝ) :
    a^2+b^2 ≤ (1+2*m^2)*a^2+2*(b+m*a)^2 := by
  nlinarith [sq_nonneg (b+2*m*a)]

/-- A fixed smooth change of intercept (here t c(s)) does not destroy the
two-dimensional estimate. -/
theorem intercept_transfer (s q a b k : ℝ) (hs : s^2≤a^2)
    (hb : q^2≤2*b^2+2*k^2*s^2) :
    s^2+q^2 ≤ (1+2*k^2)*a^2+2*b^2 := by
  have := mul_le_mul_of_nonneg_left hs (show 0≤1+2*k^2 by positivity)
  nlinarith only [hb,this]

end M2Merge

#print axioms M2Merge.centered_sum
#print axioms M2Merge.variance_change
#print axioms M2Merge.pair_variance
#print axioms M2Merge.fit_thin
#print axioms M2Merge.perturb_cost
#print axioms M2Merge.affine_coefficients
#print axioms M2Merge.intercept_transfer
