import Std

namespace Fiber

/-- Bayes error before and after a deterministic merger with opposite margins. -/
theorem opposite_margins_gap (a b c d : Int) (h1 : c ≤ a) (h2 : b ≤ d) :
    min (a+b) (c+d) - (min a c + min b d) = min (a-c) (d-b) := by
  simp [Int.min_def]
  split <;> split <;> split <;> omega

theorem aligned_margins_no_gap (a b c d : Int) (h1 : c ≤ a) (h2 : d ≤ b) :
    min (a+b) (c+d) - (min a c + min b d) = 0 := by
  simp [Int.min_def]
  split <;> split <;> split <;> omega

/-- Pair-prior ceiling in the k-fiber example, clearing denominators. -/
theorem pair_ceiling_cleared (k a b : Int) (hk : 0 ≤ k) :
    (k+1)*min (k*a) b ≤ k*(a+b) := by
  by_cases h : k*a ≤ b
  · have hm := Int.mul_le_mul_of_nonneg_left h hk
    simp only [Int.min_eq_left h,Int.add_mul,Int.mul_add,Int.one_mul]
    omega
  · have hn : b ≤ k*a := by omega
    simp only [Int.min_eq_right hn,Int.add_mul,Int.mul_add,Int.one_mul]
    omega

theorem pair_ceiling_attained (k a : Int) :
    (k+1)*min (k*a) (k*a) = k*(a+k*a) := by
  simp [Int.add_mul,Int.mul_add,Int.add_comm]

/-- At balanced old and new masses each bin of the pooled transcript ties. -/
theorem balanced_cell_tie (m : Int) : min m m - (min m 0 + min 0 m) = m
    ↔ 0 ≤ m := by
  by_cases h : 0 ≤ m
  · simp [Int.min_eq_right h,Int.min_eq_left h,h]
  · have hh : m ≤ 0 := by omega
    simp [Int.min_eq_left hh,Int.min_eq_right hh,h]
    omega

def signedAbs (x : Int) := max x (-x)

theorem min_risk_identity (a b : Int) :
    2 * min a b = a+b-signedAbs (a-b) := by
  simp [Int.min_def,Int.max_def,signedAbs]
  split <;> split <;> omega

#print axioms min_risk_identity
#print axioms opposite_margins_gap
#print axioms aligned_margins_no_gap
#print axioms pair_ceiling_cleared
#print axioms pair_ceiling_attained
#print axioms balanced_cell_tie
end Fiber
