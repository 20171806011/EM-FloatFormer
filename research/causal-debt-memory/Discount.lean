import Sharing
namespace Flush
open Finset
open scoped Classical

variable {L : Type} [DecidableEq L] {U Q : Finset L} {s r d l M : ℕ}

theorem swap_iff :
    Shares (U.powersetCard s) Q d ↔ d<s ∧ s<U.card ∧ 2≤(U \ Q).card := by
  constructor
  · rintro ⟨B,b,C,c,diff,pat,e⟩
    obtain ⟨subB,hB⟩ := mem_powersetCard.mp b
    obtain ⟨subC,hC⟩ := mem_powersetCard.mp c
    have notBC : ¬B⊆C := fun p => diff (eq_of_subset_of_card_le p (by omega))
    have notCB : ¬C⊆B := fun p => diff (eq_of_subset_of_card_le p (by omega)).symm
    obtain ⟨i,m,g⟩ := not_subset.mp notBC
    obtain ⟨j,n,h⟩ := not_subset.mp notCB
    have neq : i≠j := by rintro rfl;contradiction
    have a : i∈U \ Q := mem_sdiff.mpr ⟨subB m,fun k =>
      g (mem_inter.mp (pat ▸ mem_inter.mpr ⟨m,k⟩ : i∈C ∩ Q)).1⟩
    have z : j∈U \ Q := mem_sdiff.mpr ⟨subC n,fun k =>
      h (mem_inter.mp (pat.symm ▸ mem_inter.mpr ⟨n,k⟩ : j∈B ∩ Q)).1⟩
    refine ⟨?_,?_,one_lt_card.mpr ⟨i,a,j,z,neq⟩⟩
    · by_contra fail
      have k : B ∩ C=B := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact notBC (k ▸ (inter_subset_right : B ∩ C⊆C))
    by_contra fail
    have k : B=U := eq_of_subset_of_card_le subB (by omega)
    exact h (k.symm ▸ subC n)
  rintro ⟨small,room,wide⟩
  obtain ⟨i,m,j,n,neq⟩ := one_lt_card.mp wide
  obtain ⟨a,x⟩ := mem_sdiff.mp m
  obtain ⟨b,y⟩ := mem_sdiff.mp n
  have pair : ({i,j} : Finset L)⊆U := insert_subset a (singleton_subset_iff.mpr b)
  have enough : s-1≤(U \ {i,j}).card := by rw [card_sdiff_of_subset pair,card_pair neq];omega
  obtain ⟨A,sub,h⟩ := exists_subset_card_eq enough
  have ni : i∉A := fun g => (mem_sdiff.mp (sub g)).2 (mem_insert_self _ _)
  have nj : j∉A := fun g => (mem_sdiff.mp (sub g)).2 (by simp)
  have keep : A⊆U := sub.trans sdiff_subset
  have B : insert i A∈U.powersetCard s :=
    mem_powersetCard.mpr ⟨insert_subset a keep,by rw [card_insert_of_notMem ni];omega⟩
  have C : insert j A∈U.powersetCard s :=
    mem_powersetCard.mpr ⟨insert_subset b keep,by rw [card_insert_of_notMem nj];omega⟩
  refine ⟨_,B,_,C,?_,?_,?_⟩
  · intro g
    have t : i∈insert j A := g ▸ mem_insert_self _ _
    exact ni ((mem_insert.mp t).resolve_left neq)
  · rw [insert_inter_of_notMem x,insert_inter_of_notMem y]
  exact (show d≤A.card by omega).trans
    (card_le_card (subset_inter (subset_insert _ _) (subset_insert _ _)))

theorem discount (q : Q⊆U) :
    cost (U.powersetCard s) Q (s-r)<U.card.choose s ↔
      0<s ∧ s<U.card ∧ 0<r ∧ 2≤U.card-Q.card := by
  rw [←card_powersetCard,sharing (slice U s) (Nat.sub_le _ _),swap_iff,
      card_sdiff_of_subset q]
  omega

theorem minimal_size (q : Q⊆U) (total : r+l=s) (later : 0<l)
    (saves : cost (U.powersetCard s) Q (s-r)<U.card.choose s) :
    3≤U.card ∧ Q.card+2≤U.card := by
  have h := (discount q).mp saves
  omega

theorem three (size : U.card=3) :
    (Feasible (U.powersetCard 2) ∅ 1 1 M ↔ 2≤M) ∧
    (Feasible (U.powersetCard 2) ∅ 0 2 M ↔ 3≤M) := by
  have h : 2≤U.card := by omega
  rw [closed_iff (empty_subset _) h (by decide : 2-1≤2),all_late_any h,size,card_empty]
  exact ⟨and_iff_right le_rfl,and_iff_right le_rfl⟩

theorem four (size : U.card=4) (sub : Q⊆U) (q : Q.card=2) :
    (Feasible (U.powersetCard 2) Q 1 1 M ↔ 4≤M) ∧
    (Feasible (U.powersetCard 2) Q 0 2 M ↔ 6≤M) := by
  have h : 2≤U.card := by omega
  rw [closed_iff sub h (by decide : 2-1≤2),all_late_any h,size,q]
  exact ⟨and_iff_right le_rfl,and_iff_right le_rfl⟩

#print axioms swap_iff
#print axioms discount
#print axioms minimal_size
#print axioms three
#print axioms four
end Flush
