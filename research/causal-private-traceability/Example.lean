import Threshold
namespace Sealed.Rate
noncomputable section
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem first_175 :
    Fintype.card (Index 3 25)=175 ∧ target 3 25=2^173 := by
  rw [index_size]
  decide

theorem one_percent :
    feasible (Index 3 25) ((1:R)/100) (2^173) ∧
      ∀ W, feasible (Index 3 25) ((1:R)/100) W → 2^173≤W := by
  rw [←first_175.2]
  apply critical (by decide) (by decide) _ (by positivity)
  rw [show 25*2^3=200 by decide]
  norm_num

theorem stricter (δ : R) (nn : 0≤δ) (sm : δ<1/100) :
    ¬feasible (Index 3 25) δ (2^173) := by
  rw [←first_175.2,exact_threshold (by decide) (by decide) _ nn,not_le,
    show 25*2^3=200 by decide]
  push_cast
  linarith

#print axioms first_175
#print axioms one_percent
#print axioms stricter
end
end Sealed.Rate
