import Hit
namespace Flush
open Finset
open scoped Classical

/-- The supporting line for integer pair counts, exact at both endpoints. -/
theorem pair_step (h : ℕ) : (h+1).choose 2=h.choose 2+h := by
  change h.succ.choose (1:ℕ).succ=_
  rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.add_comm]

theorem twice_pairs (h : ℕ) : 2*((h+1).choose 2)=(h+1)*h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [pair_step (h+1),Nat.mul_add,ih,Nat.add_mul (h+1) 1 (h+1),Nat.one_mul,Nat.mul_add (h+1) h 1,Nat.mul_one]
    omega

theorem tangent (h t : ℕ) : t*h≤h.choose 2+(t+1).choose 2 := by
  induction t generalizing h with
  | zero => simp
  | succ t ih =>
    cases h with
    | zero => simp
    | succ h =>
      rw [pair_step h,pair_step (t+1),Nat.succ_mul,Nat.mul_succ]
      have e := ih h
      omega

theorem equality (t : ℕ) :
    t.choose 2+(t+1).choose 2=t*t ∧
    (t+1).choose 2+(t+1).choose 2=t*(t+1) := by
  have a := twice_pairs t
  rw [Nat.mul_comm (t+1) t,Nat.mul_add,Nat.mul_one] at a
  have b := pair_step t
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem exact_at {h t : ℕ} (near : h=t ∨ h=t+1) :
    h.choose 2+(t+1).choose 2=t*h := by
  rcases near with rfl|rfl
  · exact (equality _).1
  exact (equality _).2

/-- Split one balanced group away, preserving the same two possible
sizes in each of the r remaining groups. -/
theorem next_size {r t k : ℕ} (lo : (r+1)*t≤k) (hi : k≤(r+1)*(t+1)) :
    ∃ h : ℕ,(h=t ∨ h=t+1) ∧ h≤k ∧ r*t≤k-h ∧ k-h≤r*(t+1) := by
  rw [Nat.add_mul,Nat.one_mul] at lo hi
  rw [Nat.mul_add,Nat.mul_one] at hi ⊢
  by_cases e : k=r*t+t
  · exact ⟨t,Or.inl rfl,by omega,by omega,by omega⟩
  exact ⟨t+1,Or.inr rfl,by omega,by omega,by omega⟩

#print axioms pair_step
#print axioms twice_pairs
#print axioms tangent
#print axioms equality
#print axioms exact_at
#print axioms next_size
end Flush
