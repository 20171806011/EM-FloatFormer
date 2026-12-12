import Base
namespace Rescan
open Finset
open scoped Classical

variable {A B : Type} {P : Finset A} {N : Finset B} {X Y : Family A B}
  {s h i : ℕ}

def bands (X : Family A B) (i : ℕ) := X.filter fun x => x.1.card=i
def pieces (F : Finset (Finset A)) (t : ℕ) := F.filter fun T => T.card=t

def demand (p n s i : ℕ) :=
  if i≤s then p.choose i*n.choose (s-i) else 0

def slots (p h M t : ℕ) := M*(if t≤h then p.choose t else 0)

theorem band_eq (P : Finset A) (N : Finset B) (s i : ℕ) :
    bands (layer P N s) i=if i≤s then
      P.powersetCard i ×ˢ N.powersetCard (s-i) else ∅ := by
  ext x
  rw [bands,mem_filter,layer_mem]
  unfold weight
  split
  · rw [mem_product,mem_powersetCard,mem_powersetCard]
    constructor
    · rintro ⟨⟨a,b,c⟩,e⟩
      exact ⟨⟨a,e⟩,b,by omega⟩
    rintro ⟨⟨a,e⟩,b,c⟩
    exact ⟨⟨a,b,by omega⟩,e⟩
  exact iff_of_false (by rintro ⟨⟨_,_,e⟩,f⟩;omega) (notMem_empty _)

theorem band_count (P : Finset A) (N : Finset B) (s i : ℕ) :
    (bands (layer P N s) i).card=demand P.card N.card s i := by
  rw [band_eq,demand]
  split
  · rw [card_product,card_powersetCard,card_powersetCard]
  rfl

theorem band_le (sub : Y⊆layer P N s) (i : ℕ) :
    (bands Y i).card≤demand P.card N.card s i := by
  rw [←band_count]
  exact card_le_card (filter_subset_filter _ sub)

theorem sum_bands (sub : Y⊆layer P N s) :
    (∑ i∈range (P.card+1),(bands Y i).card)=Y.card := by
  have m : Set.MapsTo (fun x : Board A B => x.1.card) ↑Y ↑(range (P.card+1)) :=
    fun _ a => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (layer_mem.mp (sub a)).1))
  exact (card_eq_sum_card_fiberwise m).symm

theorem sum_pieces {F : Finset (Finset A)} (sub : F⊆P.powerset) :
    (∑ i∈range (P.card+1),(pieces F i).card)=F.card := by
  have m : Set.MapsTo (fun T : Finset A => T.card) ↑F ↑(range (P.card+1)) :=
    fun _ a => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp (sub a))))
  exact (card_eq_sum_card_fiberwise m).symm

theorem tapes_pieces (P : Finset A) (a h i : ℕ) :
    (pieces (tapes P (min h a)) i).card=
      if i≤a then (if i≤h then P.card.choose i else 0) else 0 := by
  have e : pieces (tapes P (min h a)) i=
      if i≤a ∧ i≤h then P.powersetCard i else ∅ := by
    ext T
    rw [pieces,mem_filter,tape_mem]
    split
    · rw [mem_powersetCard]
      exact ⟨fun g => ⟨g.1.1,g.2⟩,fun g => ⟨⟨g.1,by omega⟩,g.2⟩⟩
    exact iff_of_false (by rintro ⟨⟨_,u⟩,v⟩;omega) (notMem_empty _)
  rw [e]
  split
  · rename_i m
    rw [card_powersetCard,ite_eq_left m.1,ite_eq_left m.2]
  simp only [card_empty]
  split_ifs <;> omega

variable [DecidableEq A]

theorem shadow_sub (sub : Y⊆layer P N s) (h : ℕ) :
    shadow Y h⊆P.powerset := by
  intro T a
  obtain ⟨x,g,m⟩ := mem_biUnion.mp a
  exact mem_powerset.mpr ((tape_mem.mp m).1.trans (layer_mem.mp (sub g)).1)

#print axioms band_eq
#print axioms band_count
#print axioms band_le
#print axioms sum_bands
#print axioms sum_pieces
#print axioms tapes_pieces
#print axioms shadow_sub
end Rescan
