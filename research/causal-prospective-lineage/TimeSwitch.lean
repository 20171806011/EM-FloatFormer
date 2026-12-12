import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Arrow
noncomputable section
open Finset

/-- A question p,q accepts exactly p<c and a≤q. On the k-th
diagonal we sum over q with p=q-k. -/
def accepted (r s k c a : ℤ) : Finset ℤ :=
  (Ico 0 (s-1)).filter fun q => 0 ≤ q-k ∧ q-k < r-1 ∧ q-k < c ∧ a ≤ q

theorem accepted_iff (r s k c a q : ℤ) :
    q ∈ accepted r s k c a ↔
    0 ≤ q ∧ q < s-1 ∧ 0 ≤ q-k ∧ q-k < r-1 ∧ q-k < c ∧ a ≤ q := by
  simp [accepted,and_assoc]

theorem accepted_interval (r s k c a : ℤ) (hc : c < r) (ha : 0 ≤ a) :
    accepted r s k c a = Ico (max k a) (min (s-1) (c+k)) := by
  ext q
  rw [accepted_iff,mem_Ico]
  omega

/-- Same row, column and lag histograms force the same sum on each
cutoff diagonal. The right side consists only of those three statistics. -/
theorem diagonal_sum (r s k c a : ℤ) (hc : 0 ≤ c) (hc' : c < r)
    (ha : 0 ≤ a) (ha' : a < s) (hk : k < s-1) :
    ((accepted r s k c a).card : ℤ) =
    max (k - (a-c)) 0 - max (c+k-(s-1)) 0 - max (k-a) 0 := by
  rw [accepted_interval r s k c a hc' ha,Int.card_Ico]
  omega

abbrev Score := ℤ → ℤ → ℝ

/-- Signed six-cell transfer, applied to a test function. -/
def hex (u v : ℤ) (f : Score) :=
  -f u v + f u (v+1) + f (u+1) v - f (u+1) (v+2)
    - f (u+2) (v+1) + f (u+2) (v+2)

theorem hex_row (u v : ℤ) (f : ℤ → ℝ) : hex u v (fun x _ => f x) = 0 := by
  unfold hex
  ring

theorem hex_col (u v : ℤ) (f : ℤ → ℝ) : hex u v (fun _ y => f y) = 0 := by
  unfold hex
  ring

theorem hex_lag (u v : ℤ) (f : ℤ → ℝ) : hex u v (fun x y => f (y-x)) = 0 := by
  dsimp [hex]
  rw [show v+2-(u+1) = v+1-u by omega,
      show v+1-(u+2) = v-(u+1) by omega,show v+2-(u+2) = v-u by omega]
  ring

def gate (p q : ℤ) : Score := fun c a => if p < c ∧ a ≤ q then 1 else 0

set_option maxHeartbeats 600000 in
theorem adjacent_transfer (u v p q : ℤ) :
    hex u v (gate p q) = (if p=u ∧ q=v then 1 else 0)
       - (if p=u+1 ∧ q=v+1 then 1 else 0) := by
  unfold hex gate
  split_ifs <;> first | omega | norm_num

/-- Chaining switches removes all intermediate cuts. -/
theorem endpoint_transfer (u v p q : ℤ) (n : ℕ) :
    ∑ i ∈ range n, hex (u+i) (v+i) (gate p q) =
      (if p=u ∧ q=v then 1 else 0) - (if p=u+n ∧ q=v+n then 1 else 0) := by
  let f := fun i : ℕ => if p=u+i ∧ q=v+i then (1:ℝ) else 0
  have h (i : ℕ) : hex (u+i) (v+i) (gate p q) = f i - f (i+1) := by
    rw [adjacent_transfer]
    simp [f,add_assoc]
  simp_rw [h]
  rw [sum_range_sub']
  simp [f]

def silent3 (D : Score) : Prop :=
  (∀ i, D i 0 + D i 1 + D i 2 = 0) ∧
  (∀ j, D 0 j + D 1 j + D 2 j = 0) ∧
  D 0 2 = 0 ∧ D 2 0 = 0 ∧ D 0 1 + D 1 2 = 0 ∧
  D 1 0 + D 2 1 = 0 ∧ D 0 0 + D 1 1 + D 2 2 = 0

theorem only_hex3 (D : Score) (h : silent3 D) :
    ∃ z, D 0 0 = -z ∧ D 0 1 = z ∧ D 0 2 = 0 ∧
      D 1 0 = z ∧ D 1 1 = 0 ∧ D 1 2 = -z ∧
      D 2 0 = 0 ∧ D 2 1 = -z ∧ D 2 2 = z := by
  obtain ⟨r,c,h1,h2,h3,h4,h5⟩ := h
  refine ⟨D 1 0,?_⟩
  repeat' apply And.intro
  all_goals linarith [r 0,r 1,r 2,c 0,c 1,c 2]

/-- The two probability laws need only be bounded on the three
positive cells for this one-sided discrepancy estimate. -/
theorem gap3 (P Q : Score)
    (h : silent3 (fun i j => P i j - Q i j))
    (mass : P 0 1 + P 1 0 + P 2 2 ≤ 1)
    (nn : 0 ≤ Q 0 1 + Q 1 0 + Q 2 2) :
    P 1 0 + P 2 0 - (Q 1 0 + Q 2 0) ≤ 1/3 := by
  obtain ⟨_,_,h1,_,h2,_,_,h3,_,h4⟩ := only_hex3 _ h
  linarith

end
end Arrow
#print axioms Arrow.accepted_iff
#print axioms Arrow.accepted_interval
#print axioms Arrow.diagonal_sum
#print axioms Arrow.hex_row
#print axioms Arrow.hex_col
#print axioms Arrow.hex_lag
#print axioms Arrow.adjacent_transfer
#print axioms Arrow.endpoint_transfer
#print axioms Arrow.only_hex3
#print axioms Arrow.gap3
