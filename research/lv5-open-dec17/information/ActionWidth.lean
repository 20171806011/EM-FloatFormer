import Std
namespace ActionWidth
/-- Changing the erased target and one unread mate does not change
the stored group parity. -/
theorem unread_pair_collision (target mate rest : Bool) :
    ((!target ^^ !mate) ^^ rest) = ((target ^^ mate) ^^ rest) := by
  cases target <;> cases mate <;> cases rest <;> decide

/-- Two available support completions that exchange a bit of one
colour for the other force opposite target answers. -/
theorem opposite_support_choices (a b remainder : Bool) (h : a ≠ b) :
    remainder ^^ a ≠ remainder ^^ b := by
  cases a <;> cases b <;> cases remainder <;> simp at h ⊢

/-- The alternating-colour adversary's count combines confirmed
members and the at-least 2u−1 exploratory reads. -/
theorem partial_budget_lower {N A r g u e : Nat}
    (hU : N ≤ A+u) (hg : 0 < g)
    (he : 2*u ≤ e+1) (hr : (g-1)+e ≤ r) :
    g+2*N ≤ r+2*A+2 := by omega

/-- Flipping the normalised mask adds just the known size parity. -/
theorem complement_normalisation (sum sizeParity : Bool) :
    (sum ^^ sizeParity) ^^ sizeParity = sum := by
  cases sum <;> cases sizeParity <;> decide

#print axioms unread_pair_collision
#print axioms opposite_support_choices
#print axioms partial_budget_lower
#print axioms complement_normalisation
end ActionWidth

