import Lean

theorem oneBitElim_upper (rest : Nat) (s : Bool → Nat) (b : Bool) :
    rest + s b ≤ rest + max (s false) (s true) := by
  cases b <;> omega

theorem oneBitElim_attained (rest : Nat) (s : Bool → Nat) :
    ∃ b : Bool, rest + s b = rest + max (s false) (s true) := by
  by_cases h : s false ≤ s true
  · exact ⟨true, by omega⟩
  · exact ⟨false, by omega⟩

theorem selfPairImpossible (bit : Bool) : ¬ (bit = false ∧ bit = true) := by
  cases bit <;> decide

#print axioms oneBitElim_upper
#print axioms oneBitElim_attained
#print axioms selfPairImpossible
