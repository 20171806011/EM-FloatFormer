import InnerSum
import InnerReduction

namespace M2Inner

theorem certified_node_lower {r : ℚ} (hr : 0 ≤ r) (hm : r ≤ 6) :
    value (lowerNode (gaussianBase 1 3072) r) ≤ M2Gaussian.overlap (r:ℝ) :=
  node_lower_of_trapezoid hr hm (twiceTrapezoid_sound hr hm)

theorem audit_implies_overlap (base : List Nat) (hb : gaussianBase 1 3072 = base)
    (offset : Nat) (eta step : ℚ) (factor : Nat) (hs : List Nat)
    (ha : audit base offset eta step factor hs = true) (j : Nat) (hj : j < hs.length)
    (hr : 0 ≤ eta + ((offset+j : Nat) : ℚ) * step)
    (hm : eta + ((offset+j : Nat) : ℚ) * step ≤ 6) :
    value (hs[j]*factor) ≤ M2Gaussian.overlap ((eta + ((offset+j : Nat) : ℚ)*step : ℚ) : ℝ) := by
  have hi := audit_nth base offset eta step factor hs ha j hj
  rw [← hb] at hi
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) (Nat.cast_nonneg scale)).trans
    (certified_node_lower hr hm)

#print axioms certified_node_lower
#print axioms audit_implies_overlap

end M2Inner
