import Extend
namespace Timing
open Finset
open scoped Classical

variable {k H W q : ℕ}

theorem short_read_gap (r : Routed k H W q) (save : H<2*k) : k+1≤q := by
  obtain ⟨_,_,_,ok⟩ := r
  have low := must_read ok
  by_contra h
  have eq : q=k := by omega
  have u := upper ok
  rw [eq,address_count,Fintype.card_unit,one_mul,volume,min_eq_left (by omega)] at u
  have below : patterns k (H-k) k ⊂ univ := by
    apply (ssubset_iff_of_subset (subset_univ _)).mpr
    refine ⟨∅,mem_univ _,?_⟩
    rw [in_patterns,card_empty];omega
  have d := card_lt_card below
  rw [card_univ,Fintype.card_finset,Fintype.card_fin] at d
  exact (not_lt_of_ge u) d

theorem five_batch {W q : ℕ} (wr : 2≤W) (rd : 4≤q) : Batches 3 5 W q := by
  refine ⟨five,pick,fixed_both.1,fixed_both.2,fun x => (table x).1.le.trans wr,
    by decide,fun x => (table x).2.1,?_,fun x => (table x).2.2⟩
  intro x
  change pick.cost _≤q
  rw [pick,gather_cost]
  exact rd

theorem one_short_build (big : 3≤k) (wr : 2≤W) (rd : k+1≤q) :
    Batches k (2*k-1) W q := by
  induction k, big using Nat.le_induction generalizing q with
  | base => exact five_batch wr rd
  | succ k h ih =>
    rw [show 2*(k+1)-1=2*k-1+2 by omega]
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q≠0 by omega)
    exact append_pair (ih (by omega : k+1≤r))

theorem one_short_necessary (pos : 0<k) (r : Routed k (2*k-1) W q) :
    3≤k ∧ 2≤W ∧ k+1≤q := by
  have low := paid_floor r (by omega)
  refine ⟨?_,by omega,short_read_gap r (by omega)⟩
  have sh := first_shadow r pos
  by_contra h
  have choices : k=1 ∨ k=2 := by omega
  rcases choices with rfl|rfl <;> revert sh <;> decide

/-- Saving exactly one of the 2k sites costs two old reads while
writing and one additional old read at the query. -/
theorem one_short_exact (pos : 0<k) :
    Routed k (2*k-1) W q ↔ 3≤k ∧ 2≤W ∧ k+1≤q :=
  ⟨one_short_necessary pos,fun h => forget_batch (one_short_build h.1 h.2.1 h.2.2)⟩

theorem one_short_fixed (pos : 0<k) :
    Batches k (2*k-1) W q ↔ 3≤k ∧ 2≤W ∧ k+1≤q :=
  ⟨fun h => one_short_necessary pos (forget_batch h),fun h => one_short_build h.1 h.2.1 h.2.2⟩

#print axioms short_read_gap
#print axioms five_batch
#print axioms one_short_build
#print axioms one_short_necessary
#print axioms one_short_exact
#print axioms one_short_fixed
end Timing
