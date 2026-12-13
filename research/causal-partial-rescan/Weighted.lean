import Threshold
namespace Rescan
open Finset
open scoped Classical

theorem dist_left {α : Type} (S : Finset α) (f : α → ℕ) (a : ℕ) :
    a*(∑ x∈S,f x)=∑ x∈S,a*f x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S n ih => rw [sum_insert n,sum_insert n,Nat.mul_add,ih]

theorem dist_right {α : Type} (S : Finset α) (f : α → ℕ) (a : ℕ) :
    (∑ x∈S,f x)*a=∑ x∈S,f x*a := by
  rw [Nat.mul_comm,dist_left]
  exact sum_congr rfl fun _ _ => Nat.mul_comm _ _

variable {I : Finset ℕ} {w c x y : ℕ → ℕ}

/-- Prefix cuts and normalized downward expansion suffice. Everything
is integral: a factorial clears denominators only in this proof. -/
theorem weighted (cut : Prefix I w c) (small : ∀ i∈I,y i≤w i)
    (expand : ∀ i∈I,∀ t∈I,t≤i → y i*c t≤w i*x t) :
    (∑ i∈I,y i)≤∑ t∈I,x t := by
  let D := (∑ i∈I,w i).factorial
  let f := fun i => D / (w i) * (y i)
  let g := fun t => if c t=0 then D else min D (D*x t/c t)
  have low (i) (m : i∈I) : f i≤D :=
    (Nat.mul_le_mul_left _ (small i m)).trans (Nat.div_mul_le_self _ _)
  have high (t) (_ : t∈I) : g t≤D := by unfold g;split <;> omega
  have exactLeft (i) (m : i∈I) : f i*w i=D*y i := by
    by_cases h : w i=0
    · have a := small i m
      rw [h,show y i=0 by omega,Nat.mul_zero,Nat.mul_zero]
    have e := Nat.dvd_factorial (Nat.pos_of_ne_zero h)
      (show w i≤∑ j∈I,w j from single_le_sum (fun _ _ => Nat.zero_le _) m)
    unfold f
    rw [Nat.mul_comm _ (w i),←Nat.mul_assoc,Nat.mul_div_cancel' e]
  have right (t) : g t*c t≤D*x t := by
    unfold g
    split
    · rename_i h
      rw [h,Nat.mul_zero];exact Nat.zero_le _
    exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  have up : ∀ i∈I,∀ t∈I,t≤i → f i≤g t := by
    intro i m t n h
    unfold g
    split
    · exact low i m
    rename_i ok
    refine le_min (low _ m) ((Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero ok)).mpr ?_)
    by_cases z : w i=0
    · simp [f,z]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero z)
    calc
      _ = (f i*w i)*c t := by rw [←Nat.mul_assoc,Nat.mul_comm (w i)]
      _ = D*(y i*c t) := by rw [exactLeft _ m,Nat.mul_assoc]
      _ ≤ D*(w i*x t) := Nat.mul_le_mul_left _ (expand _ m _ n h)
      _ = _ := Nat.mul_left_comm _ _ _
  apply Nat.le_of_mul_le_mul_left _ (show 0<D from Nat.factorial_pos _)
  rw [dist_left,dist_left]
  calc
    _ = ∑ i∈I,f i*w i := (sum_congr rfl exactLeft).symm
    _ ≤ ∑ t∈I,g t*c t := integrate cut up low high
    _ ≤ _ := sum_le_sum fun t _ => right t

#print axioms dist_left
#print axioms dist_right
#print axioms weighted
end Rescan
