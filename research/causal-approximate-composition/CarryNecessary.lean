import CarryDistances

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {D : Type} [Fintype D] {Z : D → Type} [∀ i, Fintype (Z i)]
  {H : ∀ i, Pair (Z i)} {c ρ : ℝ} {a : Atomic c ρ}

/-- The minimum number of source-independent diagnostics. Even if arbitrary
supported tests are allowed, a family giving a sound implication on binary input
pairs must have three tests off the endpoint and at least two at it. -/
theorem necessary_count (p : DetectBinary a H) :
    2 ≤ Fintype.card D ∧ (ρ < c/(1+c) → 3 ≤ Fintype.card D) := by
  obtain ⟨b,z,L,M,R,x,y,e,l,m,r⟩ := spectrum a.pos a.small
  obtain ⟨⟨i,u⟩,⟨j,v⟩,k,w⟩ := reach_spectrum p x y l m r
  have ij : i ≠ j := by
    intro eq
    subst j
    exact (first_incompatible a (p.1 i) x y l m).not_ge (add_le_add u v)
  constructor
  · have q : ({i,j} : Finset D).card = 2 := by simp [ij]
    exact q.symm.trans_le (Finset.card_le_univ _)
  intro h
  have ik : i ≠ k := by
    intro eq
    subst k
    exact (other_incompatible a (p.1 i) y e l m r h).1.not_ge (add_le_add u w)
  have jk : j ≠ k := by
    intro eq
    subst k
    exact (other_incompatible a (p.1 j) y e l m r h).2.not_ge (add_le_add v w)
  have q : ({i,j,k} : Finset D).card = 3 := by simp [ij,ik,jk]
  exact q.symm.trans_le (Finset.card_le_univ _)

end Carry

#print axioms Carry.necessary_count
