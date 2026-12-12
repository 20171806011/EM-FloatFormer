import Pairs
namespace Timing
open Finset
open scoped Classical

variable {k H W q : ℕ}

/-- A serial writer must commit one of two first sites on a blank board.
The entire layer of k-sets missing both sites is unreachable. -/
theorem first_shadow (r : Routed k H W q) (pos : 0<k) :
    2^k+(H-2).choose k≤H.choose k := by
  obtain ⟨w,p,_,ok⟩ := r
  let i : Fin k := ⟨0,pos⟩
  let f := (w i).out (sense ∅)
  let A := univ.image f
  let B := univ \ A
  let S := univ.image (cut w)
  have used : ∀ x,action w x i∈A := by
    intro x
    exact mem_image.mpr ⟨x i,mem_univ _,rfl⟩
  have dis : Disjoint S (B.powersetCard k) := by
    apply disjoint_left.mpr
    intro E m h
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    have hit : action w x i∈cut w x := by
      rw [physical]
      exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    exact (mem_sdiff.mp ((mem_powersetCard.mp h).1 hit)).2 (used x)
  have sub : S ∪ B.powersetCard k ⊆ (univ : Finset (Fin H)).powersetCard k := by
    intro E m
    refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
    rcases mem_union.mp m with h|h
    · obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact ok.cut x
    exact (mem_powersetCard.mp h).2
  have n : S.card=2^k := by
    rw [show S=univ.image (cut w) from rfl,card_image_of_injective _ (inject_cut ok),
      card_univ,address_count]
  have bound : H-2≤B.card := by
    have small : A.card≤2 := by
      apply le_trans card_image_le
      rw [card_univ,Fintype.card_bool]
    rw [show B=univ \ A from rfl,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have g := card_le_card sub
  rw [card_union_of_disjoint dis,n,card_powersetCard,card_powersetCard,
    card_univ,Fintype.card_fin] at g
  exact (Nat.add_le_add_left (Nat.choose_le_choose k bound) _).trans g

theorem early_cost : Preselected (Addr 13) Unit 18 13 18 ∧
    ∀ W q,¬Routed 13 18 W q := by
  constructor
  · rw [full_exact (by decide) (by decide),address_count,Fintype.card_unit]
    decide
  intro _ _ h
  have bad : ¬(2^13+(18-2).choose 13≤Nat.choose 18 13) := by decide
  exact bad (first_shadow h (by decide))

#print axioms first_shadow
#print axioms early_cost
end Timing
