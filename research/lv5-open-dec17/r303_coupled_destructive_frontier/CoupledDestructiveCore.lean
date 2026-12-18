import Lean

def bx (a b : Bool) := a != b
def mismatch (x y : Bool) : Nat := if x == y then 0 else 1

theorem fusion_obstruction (f : Bool → Bool) :
    mismatch (f false) false + mismatch (f true) true +
    (mismatch (f true) false + mismatch (f false) true) = 2 := by
  cases h0 : f false <;> cases h1 : f true <;> simp [mismatch]

theorem certified_fusion (payload polarity : Bool) :
    bx (bx payload polarity) polarity = payload := by
  cases payload <;> cases polarity <;> decide

theorem shielding (x y : Bool) :
    (bx (bx x y) y = x) ∧ (bx (bx x y) x = y) := by
  cases x <;> cases y <;> decide

theorem routed_read (gate h dummy0 dummy1 : Bool) :
    (if gate then (if gate then h else dummy1)
      else (if gate then dummy0 else h)) = h := by
  cases gate <;> rfl

theorem fewer_seeds_than_worlds (n0 n1 n2 : Nat) (h : n0+n1+n2 ≤ 2) :
    n0 = 0 ∨ n1 = 0 ∨ n2 = 0 := by omega

theorem three_worlds_four_fair_seeds (n0 n1 n2 : Nat) (h : n0+n1+n2 ≤ 4) :
    n0 ≤ 1 ∨ n1 ≤ 1 ∨ n2 ≤ 1 := by omega

#print axioms fusion_obstruction
#print axioms certified_fusion
#print axioms shielding
#print axioms routed_read
#print axioms fewer_seeds_than_worlds
#print axioms three_worlds_four_fair_seeds
