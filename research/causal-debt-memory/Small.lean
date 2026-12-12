import PairExact
import Criterion
namespace Flush
open Finset
open scoped Classical

variable {L : Type} [DecidableEq L] {U : Finset L} {s d : ℕ}

theorem one_exact (space : s≤U.card) (pos : 0<s) :
    price (U.powersetCard s) 1=U.card-s+1 := by
  apply Nat.le_antisymm
  · obtain ⟨A,sub,e⟩ := exists_subset_card_eq (show U.card-s+1≤U.card by omega)
    let F : Family L := A.image (fun j => {j})
    have cover : Hits (U.powersetCard s) 1 F := by
      constructor
      · intro D h
        obtain ⟨j,_,rfl⟩ := mem_image.mp h
        exact card_singleton _
      intro B h
      obtain ⟨u,n⟩ := mem_powersetCard.mp h
      have hit : ∃ j∈B,j∈A := by
        by_contra fail
        push Not at fail
        have z : B⊆U \ A := fun j m => mem_sdiff.mpr ⟨u m,fail _ m⟩
        have q := card_le_card z
        rw [card_sdiff_of_subset sub,e,n] at q
        omega
      obtain ⟨j,m,b⟩ := hit
      exact ⟨{j},mem_image.mpr ⟨j,b,rfl⟩,singleton_subset_iff.mpr m⟩
    exact (minimal cover).trans (card_image_le.trans e.le)
  apply lower (slice U s) pos
  intro F cover
  let A := U.filter fun i => ({i} : Finset L)∈F
  have sub : A⊆U := filter_subset _ _
  have bound : A.card≤F.card := by
    let f : L → Finset L := fun i => {i}
    have inj : Function.Injective f := by intro i j e;simpa [f] using e
    have q : A.image f⊆F := by
      intro D m
      obtain ⟨i,h,rfl⟩ := mem_image.mp m
      exact (mem_filter.mp h).2
    have g := card_le_card q
    rwa [card_image_of_injective _ inj] at g
  have low : (U \ A).card<s := by
    by_contra fail
    obtain ⟨B,m,n⟩ := exists_subset_card_eq (le_of_not_gt fail)
    obtain ⟨D,h,g⟩ := cover.meets B (mem_powersetCard.mpr ⟨m.trans sdiff_subset,n⟩)
    obtain ⟨j,rfl⟩ := card_eq_one.mp (cover.size _ h)
    have q := mem_sdiff.mp (m (singleton_subset_iff.mp g))
    exact q.2 (mem_filter.mpr ⟨q.1,h⟩)
  rw [card_sdiff_of_subset sub] at low
  omega

def smallPrice (n s d : ℕ) :=
  if n<s then 0 else if d=0 then 1 else if d=1 then n-s+1 else pairPrice n (s-1)

theorem empty_price (L : Type) (d : ℕ) : price (∅ : Family L) d=0 := by
  have h : Hits (∅ : Family L) d ∅ :=
    ⟨fun _ m => False.elim (notMem_empty _ m),fun _ m => False.elim (notMem_empty _ m)⟩
  exact Nat.eq_zero_of_le_zero (minimal h)

theorem small_exact (U : Finset L) (valid : d≤s) (few : d≤2) :
    price (U.powersetCard s) d=smallPrice U.card s d := by
  rw [smallPrice]
  split
  · rename_i bad
    have h : U.powersetCard s=∅ := by
      by_contra p
      exact (not_le_of_gt bad) (powersetCard_nonempty.mp (nonempty_iff_ne_empty.mpr p))
    rw [h,empty_price]
  rename_i ok
  have space := le_of_not_gt ok
  split
  · rename_i g
    subst d
    exact no_debt (slice _ _) (powersetCard_nonempty.mpr space)
  split
  · rename_i e
    subst d
    exact one_exact space valid
  have h : d=2 := by omega
  rw [h]
  have e := pair_exact U (s-1) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1≤s)] at e

#print axioms one_exact
#print axioms empty_price
#print axioms small_exact
end Flush
