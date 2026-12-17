import Std

/-! Denominator-cleared stability inequality for the flat action profile.
    The profile is M(x)=2*m*x. The moment J and squared ray parameter k²
    enter only as their product. The error E is in the inequality after
    multiplication by 3*A. -/
namespace M2FlatTent
open Lean.Grind Std

theorem factorization {R : Type} [CommRing R] (A d k J m : R) :
    A^2*(2*A*d^2-3*m*d^2+A*k^2*J*m^3) =
      d^2*(m-A)^2*(m+2*A) + (k^2*A^3*J-d^2)*m^3 := by grind

section Ordered
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

/-- Explicit stability bound even with positive discretization error. -/
theorem surplus_bound (A d k J m E : R) (hA : 0 ≤ A) (hm : 0 ≤ m)
    (h : 2*A*d^2 ≤ 3*m*d^2-A*k^2*J*m^3+E) :
    (k^2*A^3*J-d^2)*m^3 ≤ A^2*E := by
  have aux := OrderedRing.mul_le_mul_of_nonneg_left h (OrderedRing.sq_nonneg (a := A))
  have pos := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := d)) (OrderedRing.sq_nonneg (a := m-A)))
    (show 0 ≤ m+2*A by grind)
  have fac := factorization A d k J m
  grind

/-- At a strict threshold surplus, a sufficiently accurate flat shell
    cannot meet the collision inequality. -/
theorem exclude (A d k J m E : R) (hA : 0 ≤ A) (hm : 0 ≤ m)
    (hgap : A^2*E < (k^2*A^3*J-d^2)*m^3) :
    ¬(2*A*d^2 ≤ 3*m*d^2-A*k^2*J*m^3+E) := by
  intro h
  have hs := surplus_bound A d k J m E hA hm h
  grind

/-- A genuine zero-error collision (d,A>0) forces the necessary
    threshold, including the possibility m=0 in its hypotheses. -/
theorem exact_threshold (A d k J m : R) (hA : 0 < A) (hd : 0 < d) (hm : 0 ≤ m)
    (h : 2*A*d^2 ≤ 3*m*d^2-A*k^2*J*m^3) : k^2*A^3*J ≤ d^2 := by
  have hd₂ := OrderedRing.mul_pos hd hd
  have hAd := OrderedRing.mul_pos hA hd₂
  have hm' : 0 < m := by
    by_cases hz : m = 0
    · subst m; grind
    · grind
  have hm₃ := OrderedRing.mul_pos (OrderedRing.mul_pos hm' hm') hm'
  have hs := surplus_bound A d k J m 0 (by grind) hm (by grind)
  by_cases hc : k^2*A^3*J ≤ d^2
  · exact hc
  · have ht : 0 < k^2*A^3*J-d^2 := by grind
    have hp := OrderedRing.mul_pos ht hm₃
    grind

end Ordered

/-- Positive gap for the lower endpoint of the moment enclosure in flat_certificate.py.
The analytic enclosure of J is an input to that final comparison. -/
theorem certified_tent_margin :
    1933^2 * 4273805665871673898407547006718653 * 4 >
    1000^2 * 121 * 527765581332480000000000000000000 := by decide

#print axioms certified_tent_margin
#print axioms factorization
#print axioms surplus_bound
#print axioms exclude
#print axioms exact_threshold
end M2FlatTent
