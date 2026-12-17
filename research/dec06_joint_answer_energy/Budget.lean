import Std
namespace Budget

/-- Cells are both, correct only, timely only, neither. -/
theorem joint_bounds (w x y z : Nat) :
    let n := w+x+y+z
    let c := w+x
    let t := w+y
    c+t ≤ n+w ∧ w ≤ c ∧ w ≤ t := by
  dsimp; omega

theorem exact_joint_table (n c t j : Nat)
    (hc : j ≤ c) (ht : j ≤ t) (hn : c+t ≤ n+j) :
    j+(c-j)+(t-j)+(n+j-c-t)=n ∧ j+(c-j)=c ∧ j+(t-j)=t := by
  omega

/-- If energy difference is measured in equally scaled nonnegative integer
units, the worst case over marginally compatible counts uses least new
success and most old success. -/
theorem cross_product_order (e0 e1 j0 j1 hi0 lo1 : Nat)
    (h0 : j0 ≤ hi0) (h1 : lo1 ≤ j1) (h : e1*hi0 < e0*lo1) :
    e1*j0 < e0*j1 := by
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left e1 h0)
    (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left e0 h1))

theorem one_hundred_witness :
    (97 : Nat)*95 > 100*90 ∧ (97 : Nat)*90 < 100*95 := by decide

#print axioms joint_bounds
#print axioms exact_joint_table
#print axioms cross_product_order
#print axioms one_hundred_witness
end Budget
