import Std

namespace NearOptimalViews

def bit (b : Bool) : Int := if b then 1 else 0
def cells (x y z w : Int) : Int := x+y+z+w
def modeU (x y z w : Int) : Int := x+y-z-w
def modeV (x y z w : Int) : Int := x+z-y-w
def captureNum (a b c d e : Int) : Int := a*d*d + 2*c*d*e + b*e*e
def captureDen (p : Int) : Int := p*(4-p)

theorem all_deterministic_recaptures
    (a b c M : Int) (hM : 0 ≤ M) (ha : a ≤ M) (hb : b ≤ M)
    (hplus : a+b+2*c ≤ 3*M) (hminus : a+b-2*c ≤ 3*M)
    (x y z w : Bool) :
    captureNum a b c (modeU (bit x) (bit y) (bit z) (bit w))
                    (modeV (bit x) (bit y) (bit z) (bit w)) ≤
        M * captureDen (cells (bit x) (bit y) (bit z) (bit w)) := by
  cases x <;> cases y <;> cases z <;> cases w <;>
    simp [bit, cells, modeU, modeV, captureNum, captureDen, Int.mul_neg,
          Int.neg_mul, Int.mul_add, Int.add_mul, Int.mul_sub] <;> omega

theorem chance_mode_intersection
    (x y z w N : Int) (hx : 0 ≤ x ∧ x ≤ N) (hy : 0 ≤ y ∧ y ≤ N)
    (hz : 0 ≤ z ∧ z ≤ N) (hw : 0 ≤ w ∧ w ≤ N) :
    let p := cells x y z w
    let v := modeV x y z w
    v ≤ p ∧ -v ≤ p ∧ v ≤ 4*N-p ∧ -v ≤ 4*N-p := by
  simp [cells, modeV]
  omega

theorem square_under_cell_balance
    (k p v : Int) (h1 : 0 ≤ p) 
    (h3 : (if v < 0 then -v else v) ≤ p)
    (h4 : (if v < 0 then -v else v) ≤ k-p) :
    v*v ≤ p*(k-p) := by
  by_cases h : v < 0
  · simp [h] at h3 h4
    rw [← Int.neg_mul_neg]
    exact Int.mul_le_mul h3 h4 (by omega) h1
  · simp [h] at h3 h4
    exact Int.mul_le_mul h3 h4 (by omega) h1

theorem complement_same_kernel (x y z w N : Int) :
    cells (N-x) (N-y) (N-z) (N-w) = 4*N-cells x y z w ∧
    modeU (N-x) (N-y) (N-z) (N-w) = -modeU x y z w ∧
    modeV (N-x) (N-y) (N-z) (N-w) = -modeV x y z w := by
  simp [cells, modeU, modeV]
  omega

theorem phase_pair_removes_mixed_term (A B u v : Int) :
    (A*u+B*v)*(A*u+B*v)+(A*u-B*v)*(A*u-B*v) =
      (A*u)*(A*u)+(A*u)*(A*u)+(B*v)*(B*v)+(B*v)*(B*v) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
             Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem balanced_design_bound (m0 m1 d0 d1 : Int)
    (h0 : d0 ≤ m0) (h1 : d1 ≤ m1) (quota : d0=d1) :
    d0 ≤ min m0 m1 ∧ d1 ≤ min m0 m1 := by
  simp [Int.min_def]
  split <;> omega

theorem balanced_design_attained (m0 m1 : Int) (h0 : 0 ≤ m0) (h1 : 0 ≤ m1) :
    ∃ d0 d1 : Int, -m0 ≤ d0 ∧ d0 ≤ m0 ∧ -m1 ≤ d1 ∧ d1 ≤ m1 ∧
        d0=d1 ∧ d0=min m0 m1 := by
  refine ⟨min m0 m1, min m0 m1, ?_⟩
  simp [Int.min_def]
  split <;> omega

theorem any_quota_bound (m0 m1 d0 d1 k : Int)
    (h0 : d0 ≤ m0) (h1 : d1 ≤ m1) (quota : d0-d1=k) :
    min d0 d1 ≤ min m1 (m0-k)+min k 0 := by
  simp only [Int.min_def]
  repeat first | split | omega

theorem any_quota_attained (m0 m1 k : Int)
    (h0 : 0 ≤ m0) (h1 : 0 ≤ m1)
    (hmin : -(m0+m1) ≤ k) (hmax : k ≤ m0+m1) :
    ∃ d0 d1 : Int, -m0 ≤ d0 ∧ d0 ≤ m0 ∧ -m1 ≤ d1 ∧ d1 ≤ m1 ∧
        d0-d1=k ∧ min d0 d1=min m1 (m0-k)+min k 0 := by
  refine ⟨min m1 (m0-k)+k, min m1 (m0-k), ?_⟩
  simp only [Int.min_def]
  repeat first | split | omega

theorem fixed_allocation_can_never_both_favor (d : Int) :
    ¬(0 < d ∧ 0 < -d) := by omega

theorem clipped_edge_support
    (x y s t : Int) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (u : Int) :
    s*(x+t*u)+t*(y-s*u)=s*x+t*y := by
  rcases hs with h|h <;> rcases ht with k|k <;> subst s <;> subst t <;>
    simp [Int.mul_add, Int.mul_sub] <;> omega

theorem perspective_cauchy_numerator (r s p q x y : Int) :
    (r*p+s*q)*(r*q*x*x+s*p*y*y)-p*q*(r*x+s*y)*(r*x+s*y) =
      r*s*(q*x-p*y)*(q*x-p*y) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
             Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

end NearOptimalViews

#print axioms NearOptimalViews.all_deterministic_recaptures
#print axioms NearOptimalViews.chance_mode_intersection
#print axioms NearOptimalViews.square_under_cell_balance
#print axioms NearOptimalViews.complement_same_kernel
#print axioms NearOptimalViews.phase_pair_removes_mixed_term
#print axioms NearOptimalViews.balanced_design_bound
#print axioms NearOptimalViews.balanced_design_attained
#print axioms NearOptimalViews.any_quota_bound
#print axioms NearOptimalViews.any_quota_attained
#print axioms NearOptimalViews.fixed_allocation_can_never_both_favor
#print axioms NearOptimalViews.clipped_edge_support
#print axioms NearOptimalViews.perspective_cauchy_numerator
