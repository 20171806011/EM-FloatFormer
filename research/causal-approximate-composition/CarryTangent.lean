import CarryExactCost

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {b A C n g t m i j p u v k : ℕ}

theorem stretch_linear (b A i : ℕ) : stretch b A 0 i = A*stretch b 1 0 i := by
  induction i with
  | zero => simp [stretch]
  | succ i h =>
    rw [stretch,h,stretch]
    ring

theorem stretch_term (b A i : ℕ) :
    stretch b A 0 (i+1) = stretch b A 0 i + A*b^i := by
  induction i with
  | zero => simp [stretch]
  | succ i h =>
    rw [stretch] at h
    rw [stretch,stretch,pow_succ]
    linarith [congrArg (b * ·) h]

def Supports (b A t i : ℕ) :=
  (i = 0 ∨ A*b^(i-1) ≤ t) ∧ t ≤ A*b^i

theorem tangent (q : 1 ≤ b) (h : Supports b A t i) (k : ℕ) :
    stretch b A 0 i + k*t ≤ stretch b A 0 k + i*t := by
  have mon (x y : ℕ) (e : x ≤ y) : A*b^x ≤ A*b^y :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right q e)
  rcases le_total i k with s|s
  · induction k,s using Nat.le_induction with
    | base => exact le_rfl
    | succ k d ih =>
      have g := h.2.trans (mon _ _ d)
      rw [Nat.succ_mul,stretch_term]
      omega
  induction s using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ k z ih =>
    have g : A*b^k ≤ t := (mon _ (i-1) (by omega)).trans
      (h.1.resolve_left (by omega))
    rw [Nat.succ_mul,stretch_term] at ih
    omega

theorem reach_price (q : 1 ≤ b)
    (l : Supports b A t i) (r : Supports b C t j) (d : t ≤ g)
    (h : n+(i+j)*t ≤ stretch b A 0 i + stretch b C 0 j + m*t) :
    FitsAt n b A C g 0 m := by
  intro u p v s
  have x := tangent q l u
  have y := tangent q r v
  have z := Nat.mul_le_mul_left p d
  rw [← s,Nat.add_mul,Nat.add_mul,Nat.add_mul] at h
  omega

def Merger (b A C g m i p j t : ℕ) :=
  i+p+j = m ∧ Supports b A t i ∧ Supports b C t j ∧ t ≤ g ∧ (p = 0 ∨ g ≤ t)

theorem merge_terms (q : 1 ≤ b) (A C g m : ℕ) :
    ∃ i p j t, Merger b A C g m i p j t := by
  have w (a i : ℕ) : a*b^i ≤ a*b^(i+1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right q (by omega))
  induction m with
  | zero => exact ⟨0,0,0,0,rfl,⟨Or.inl rfl,Nat.zero_le _⟩,⟨Or.inl rfl,Nat.zero_le _⟩,
      Nat.zero_le _,Or.inl rfl⟩
  | succ m ih =>
    obtain ⟨i,p,j,t,h,⟨l,s⟩,⟨r,u⟩,e,v⟩ := ih
    by_cases f : g ≤ A*b^i ∧ g ≤ C*b^j
    · exact ⟨i,p+1,j,g,by omega,⟨by omega,f.1⟩,⟨by omega,f.2⟩,le_rfl,Or.inr le_rfl⟩
    rcases le_total (A*b^i) (C*b^j) with k|k
    · exact ⟨i+1,p,j,A*b^i,by omega,⟨Or.inr le_rfl,w A i⟩,⟨by omega,k⟩,
        by omega,by omega⟩
    · exact ⟨i,p,j+1,C*b^j,by omega,⟨by omega,k⟩,⟨Or.inr le_rfl,w C j⟩,
        by omega,by omega⟩

theorem sorted_capacity (q : 1 ≤ b) (f : Merger b A C g m i p j t) :
    FitsAt n b A C g 0 m ↔ n ≤ stretch b A 0 i + p*g + stretch b C 0 j := by
  obtain ⟨x,l,r,y,z⟩ := f
  refine ⟨fun e => e i p j x,fun h => reach_price q l r y ?_⟩
  have w : p*g = p*t := by
    rcases z with s|s
    · simp [s]
    rw [le_antisymm s y]
  rw [w] at h
  rw [← x,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

end Carry

#print axioms Carry.stretch_linear
#print axioms Carry.stretch_term
#print axioms Carry.tangent
#print axioms Carry.reach_price
#print axioms Carry.merge_terms
#print axioms Carry.sorted_capacity
