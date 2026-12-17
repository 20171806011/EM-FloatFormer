import Std

namespace FourRuns

def runSign (i : Fin 4) : Bool := i.val % 2 = 1

theorem four_alternating_support_uses_each_run :
    ∀ (a b c d : Fin 4), a ≤ b → b ≤ c → c ≤ d →
      runSign a ≠ runSign b → runSign b ≠ runSign c →
      runSign c ≠ runSign d →
      a.val = 0 ∧ b.val = 1 ∧ c.val = 2 ∧ d.val = 3 := by
  intro a b c d hab hbc hcd hs₁ hs₂ hs₃
  have h₁ : a.val < b.val := by
    exact Nat.lt_of_le_of_ne hab (by
      intro he
      exact hs₁ (by simp [runSign,he]))
  have h₂ : b.val < c.val := by
    exact Nat.lt_of_le_of_ne hbc (by
      intro he
      exact hs₂ (by simp [runSign,he]))
  have h₃ : c.val < d.val := by
    exact Nat.lt_of_le_of_ne hcd (by
      intro he
      exact hs₃ (by simp [runSign,he]))
  omega

theorem gaussian_exponent_factor (y a b : Int) :
    (y-a)*(y-a)-(y-b)*(y-b) = (b-a)*(y+y-a-b) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.add_mul,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem complemented_probability_has_opposite_half
    (n x cap : Int) (h : cap+cap < n) :
    (x ≤ cap → x+x < n) ∧ (n-x ≤ cap → n < x+x) := by omega

theorem mixture_path_direction (n s avg individual : Int) :
    (n-s)*avg+s*individual-n*avg = s*(individual-avg) := by
  simp only [Int.sub_mul, Int.mul_sub]
  omega

-- d*w-m*v is a weight update after clearing d>0.
theorem deletion_preserves_nonneg (w v m d : Int) (hw : 0 ≤ w)
    (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hk : 0 < v → m*v ≤ d*w) : 0 ≤ d*w-m*v := by
  by_cases hv : 0 < v
  · have h := hk hv
    omega
  · have h₀ := Int.mul_nonneg hd hw
    have h₁ := Int.mul_nonpos_of_nonneg_of_nonpos hm (by omega : v ≤ 0)
    omega

theorem first_positive_coordinate_dies (w v : Int) : v*w-w*v=0 := by
  simp [Int.mul_comm]

def baseRow (xs : List (Int × Int × Int)) : Int :=
  (xs.map (fun x => x.1 * x.2.2)).sum

def dirRow (xs : List (Int × Int × Int)) : Int :=
  (xs.map (fun x => x.2.1 * x.2.2)).sum

def updRow (d m : Int) (xs : List (Int × Int × Int)) : Int :=
  (xs.map (fun x => (d*x.1-m*x.2.1)*x.2.2)).sum

theorem deletion_boundary_row_invariant (xs : List (Int × Int × Int))
    (d m : Int) : updRow d m xs = d*baseRow xs-m*dirRow xs := by
  induction xs with
  | nil => simp [updRow, baseRow, dirRow]
  | cons x xs ih =>
    simp only [updRow,baseRow,dirRow,List.map_cons,List.sum_cons] at *
    rw [ih]
    simp only [Int.sub_mul, Int.mul_add, Int.mul_assoc]
    omega

theorem preserve_crossings_through_deletion (xs : List (Int × Int × Int))
    (d m : Int) (h₁ : baseRow xs=0) (h₂ : dirRow xs=0) :
    updRow d m xs=0 := by
  simp [deletion_boundary_row_invariant,h₁,h₂]

theorem four_state_cubic_factor (x y : Int) :
    x*x*x+x*x*x - ((x*x*y)+(x*x*y)+(x*x*y)+(x*x*y)+(x*x*y)+(x*x*y)+(x*x*y))
      + ((x*y*y)+(x*y*y)+(x*y*y)+(x*y*y)+(x*y*y)+(x*y*y)+(x*y*y))
      - (y*y*y+y*y*y) =
      (x+x-y)*(x-y)*(x-y-y) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem weighted_pointwise_min (a b p k : Int) (hk : 0 ≤ k) (hp : k ≤ p) :
    p * min a b ≤ (p-k)*a+k*b := by
  simp only [Int.min_def]
  split
  · rename_i hab
    have h := Int.mul_nonneg hk (show 0 ≤ b-a by omega)
    simp only [Int.sub_mul,Int.mul_sub] at *
    omega
  · rename_i hab
    have h := Int.mul_nonneg (show 0 ≤ p-k by omega) (show 0 ≤ a-b by omega)
    simp only [Int.sub_mul,Int.mul_sub] at *
    omega

#print axioms four_alternating_support_uses_each_run
#print axioms gaussian_exponent_factor
#print axioms complemented_probability_has_opposite_half
#print axioms mixture_path_direction
#print axioms deletion_preserves_nonneg
#print axioms first_positive_coordinate_dies
#print axioms deletion_boundary_row_invariant
#print axioms preserve_crossings_through_deletion
#print axioms four_state_cubic_factor
#print axioms weighted_pointwise_min

end FourRuns
