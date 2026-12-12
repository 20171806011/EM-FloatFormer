import Expansion
namespace Rescan
open Finset
open scoped Classical

variable {A B : Type} {P : Finset A} {N : Finset B} {s h a p n M : ℕ}

def initial (P : Finset A) (N : Finset B) (s a : ℕ) :=
  (layer P N s).filter (fun x => x.1.card≤a)

theorem first_count (P : Finset A) (N : Finset B) (s a : ℕ) :
    (initial P N s a).card=
       ∑ i∈upto (range (P.card+1)) a,demand P.card N.card s i := by
  have g : Set.MapsTo (fun x : Board A B => x.1.card) ↑(initial P N s a)
      ↑(upto (range (P.card+1)) a) := by
    intro x m
    obtain ⟨k,v⟩ := mem_filter.mp (show x∈initial P N s a from m)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (card_le_card (layer_mem.mp k).1)),v⟩
  rw [card_eq_sum_card_fiberwise g]
  apply sum_congr rfl
  intro i m
  rw [←band_count]
  have le := (mem_filter.mp m).2
  have e : (initial P N s a).filter (fun x => x.1.card=i)=bands (layer P N s) i := by
    ext x
    rw [mem_filter,initial,mem_filter,bands,mem_filter]
    exact ⟨fun g => ⟨g.1.1,g.2⟩,fun g => ⟨⟨g.1,g.2.le.trans le⟩,g.2⟩⟩
  rw [e]

theorem last_count (P : Finset A) (a h M : ℕ) :
    M*(tapes P (min h a)).card=∑ t∈upto (range (P.card+1)) a,slots P.card h M t := by
  have sub : tapes P (min h a)⊆P.powerset := filter_subset _ _
  rw [←sum_pieces sub,dist_left,upto,sum_filter]
  apply sum_congr rfl
  intro i _
  rw [tapes_pieces,slots]
  split <;> simp

variable [DecidableEq A] [DecidableEq B]

omit [DecidableEq B] in
theorem necessary (hall : Hall (layer P N s) h M) : Cuts P.card N.card s h M := by
  intro i _
  let Y := initial P N s i
  have sub : Y⊆layer P N s := filter_subset _ _
  have t : shadow Y h⊆tapes P (min h i) := by
    intro T m
    obtain ⟨x,v,g⟩ := mem_biUnion.mp m
    obtain ⟨b,c⟩ := tape_mem.mp g
    exact tape_mem.mpr ⟨b.trans (layer_mem.mp (sub v)).1,
      le_min c ((card_le_card b).trans (mem_filter.mp v).2)⟩
  rw [←first_count,←last_count]
  exact (hall Y sub).trans (Nat.mul_le_mul_left _ (card_le_card t))

theorem prefix_iff : Hall (layer P N s) h M ↔ Cuts P.card N.card s h M :=
  ⟨necessary,sufficient⟩

theorem prefix_formula :
    Cuts p n s h M ↔ ∀ a≤p,(∑ i∈range (a+1),demand p n s i)≤
       M*(∑ t∈range (a+1),if t≤h then p.choose t else 0) := by
  have e (a) (m : a≤p) : upto (range (p+1)) a=range (a+1) := by
    ext t
    rw [upto,mem_filter,mem_range,mem_range]
    omega
  unfold Cuts Prefix
  constructor
  · intro g a m
    have j := g a (mem_range.mpr (Nat.lt_succ_of_le m))
    rw [e a m] at j
    rw [dist_left]
    exact j
  intro g a m
  have q := Nat.le_of_lt_succ (mem_range.mp m)
  have j := g a q
  rw [dist_left] at j
  rw [e a q]
  exact j

#print axioms first_count
#print axioms last_count
#print axioms necessary
#print axioms prefix_iff
#print axioms prefix_formula
end Rescan
