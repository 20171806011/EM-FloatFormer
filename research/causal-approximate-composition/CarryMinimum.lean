import CarryDiagnostics

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {D : Type} [Fintype D] {Z : D → Type} [∀ i, Fintype (Z i)] {H : ∀ i, Pair (Z i)} {ρ : ℝ} {a : Atomic (1/2) ρ}

/-- At the fixed symmetric reference, three independent probes are necessary
even with arbitrary finite output alphabets and arbitrary nonnegative tolerances. -/
theorem three_necessary (h : ρ < 1/3) (k : UniversalProbes a H) : 3 ≤ Fintype.card D := by
  obtain ⟨⟨i,l⟩,⟨j,m⟩,z,r⟩ := diagnosis_bounds k
  have ij : i ≠ j := by
    intro e
    subst j
    linarith only [l,m,(three_caps (k.1 i).1).1]
  have iz : i ≠ z := by
    intro e
    subst z
    linarith only [l,r,h,(three_caps (k.1 i).1).2.1]
  have jz : j ≠ z := by
    intro e
    subst z
    linarith only [m,r,h,(three_caps (k.1 j).1).2.2]
  have n : ({i,j,z} : Finset D).card = 3 := by simp [ij,iz,jz]
  exact n.symm.trans_le (Finset.card_le_univ _)

end Carry

#print axioms Carry.three_necessary
