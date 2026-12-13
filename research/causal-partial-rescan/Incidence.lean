import Counts
namespace Rescan
open Finset
open scoped Classical

variable {A B : Type} [DecidableEq A] [DecidableEq B]
  {P : Finset A} {N : Finset B} {Y : Family A B} {s h i t : ℕ}

omit [DecidableEq B] in
theorem row_count (ok : t≤h) {x : Board A B} (m : x∈bands Y i) :
    ((pieces (shadow Y h) t).filter fun T => T⊆x.1).card=i.choose t := by
  obtain ⟨a,b⟩ := mem_filter.mp m
  have e : (pieces (shadow Y h) t).filter (fun T => T⊆x.1)=x.1.powersetCard t := by
    ext T
    rw [mem_filter,pieces,mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨_,n⟩,sub⟩;exact ⟨sub,n⟩
    rintro ⟨sub,n⟩
    have g := tape_mem.mpr (show T⊆x.1 ∧ T.card≤h from ⟨sub,n.le.trans ok⟩)
    exact ⟨⟨mem_biUnion.mpr ⟨x,a,g⟩,n⟩,sub⟩
  rw [e,card_powersetCard,b]

theorem column_bound (sub : Y⊆layer P N s) {T : Finset A}
    (m : T∈pieces (shadow Y h) t) (i : ℕ) :
    ((bands Y i).filter fun x => T⊆x.1).card≤
      (P.card-t).choose (i-t)*N.card.choose (s-i) := by
  obtain ⟨c,sz⟩ := mem_filter.mp m
  have a := mem_powerset.mp (shadow_sub sub h c)
  let Z := (bands Y i).filter fun x => T⊆x.1
  let f := fun x : Board A B => (x.1 \ T,x.2)
  have inj : Set.InjOn f ↑Z := by
    intro x p y q e
    have v := (mem_filter.mp (show x∈Z from p)).2
    have w := (mem_filter.mp (show y∈Z from q)).2
    obtain ⟨l,r⟩ := Prod.mk.inj e
    exact Prod.ext (by rw [←sdiff_union_of_subset v,l,sdiff_union_of_subset w]) r
  have ok : Z.image f⊆(P \ T).powersetCard (i-t) ×ˢ N.powersetCard (s-i) := by
    intro y g
    obtain ⟨x,n,rfl⟩ := mem_image.mp g
    obtain ⟨k,u⟩ := mem_filter.mp n
    obtain ⟨v,w⟩ := mem_filter.mp k
    obtain ⟨b,o,z⟩ := layer_mem.mp (sub v)
    unfold weight at z
    apply mem_product.mpr
    constructor
    · apply mem_powersetCard.mpr
      change x.1 \ T⊆P \ T ∧ (x.1 \ T).card=i-t
      rw [card_sdiff_of_subset u,w,sz]
      refine ⟨?_,rfl⟩
      intro j h
      obtain ⟨d,e⟩ := mem_sdiff.mp h
      exact mem_sdiff.mpr ⟨b d,e⟩
    exact mem_powersetCard.mpr ⟨o,show x.2.card=s-i by omega⟩
  have q := card_le_card ok
  rwa [card_image_iff.mpr inj,card_product,card_powersetCard,card_powersetCard,
    card_sdiff_of_subset a,sz] at q

theorem flags (sub : Y⊆layer P N s) (ok : t≤h) (i : ℕ) :
    (bands Y i).card*i.choose t≤
      (pieces (shadow Y h) t).card*((P.card-t).choose (i-t)*N.card.choose (s-i)) := by
  let Z := bands Y i
  let W := pieces (shadow Y h) t
  calc
    _ = ∑ _x∈Z,i.choose t := by simp [Z]
    _ = ∑ x∈Z,∑ T∈W,if T⊆x.1 then 1 else (0:ℕ) := by
      apply sum_congr rfl
      intro x a
      have e := row_count ok (show x∈bands Y i from a)
      rw [card_eq_sum_ones,sum_filter] at e
      exact e.symm
    _ = ∑ T∈W,∑ x∈Z,if T⊆x.1 then 1 else (0:ℕ) := sum_comm
    _ ≤ ∑ _T∈W,(P.card-t).choose (i-t)*N.card.choose (s-i) := by
      apply sum_le_sum
      intro T m
      have e := column_bound sub (show T∈pieces (shadow Y h) t from m) i
      rw [card_eq_sum_ones,sum_filter] at e
      exact e
    _ = _ := by simp [W]

#print axioms row_count
#print axioms column_bound
#print axioms flags
end Rescan
