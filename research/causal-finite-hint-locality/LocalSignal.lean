import Depth
namespace Reveal
open Finset
variable {J O : Type} [Fintype J] [DecidableEq J] [Fintype O]
variable {C S : Book J} {b n i : ℕ}
open scoped Classical

def Test (C : Book J) (b : ℕ) (O : Type) (n : ℕ) :=
  ∀ S, S⊆C → S.card≤n → FreeB S b O

theorem pair_of_card (letters : 2≤Fintype.card O) :
    ∃ tag : Bool → O, Function.Injective tag := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Bool≤Fintype.card O by rw [Fintype.card_bool];exact letters)
  exact ⟨e,e.injective⟩

theorem free_down (pos : 0<b) (letters : 2≤Fintype.card O)
    (sub : S⊆C) (ok : FreeB C b O) : FreeB S b O := by
  obtain ⟨_,inj⟩ := pair_of_card letters
  have all := (dynamic_test pos inj).mp ok
  exact (dynamic_test pos inj).mpr fun _ below => all _ (Subset.trans below sub)

theorem test_reduced (pos : 0<b) (letters : 2≤Fintype.card O) :
    Test C b O n ↔ Reduced C b O n := by
  obtain ⟨_,inj⟩ := pair_of_card letters
  constructor
  · exact fun test _ sub small => (dynamic_test pos inj).mp
      (test _ sub small) _ (Subset.refl _)
  exact fun test _ sub small => (dynamic_test pos inj).mpr
    (fun _ below => test _ (Subset.trans below sub) ((card_le_card below).trans small))

theorem narrow_test (batch : 2≤b) (letters : 2≤Fintype.card O)
    (narrow : Fintype.card O≤b) (f : First b (Fintype.card O) i) :
    FreeB C b O ↔ Test C b O (b*i+1) := by
  have pos : 0<b := by omega
  constructor
  · exact fun ok _ sub _ => free_down pos letters sub ok
  intro test
  obtain ⟨tag,inj⟩ := pair_of_card letters
  obtain ⟨h,rfl,ticks⟩ := first_long narrow f
  apply (dynamic_test pos inj).mpr
  intro H sub bad
  obtain ⟨W,y,crit⟩ := choose_minor sub bad
  have lim := minor_size (tag false) batch narrow ticks f.fit crit
  exact (test_reduced pos letters).mp test W y lim crit.1

theorem broad_test (batch : 2≤b) (wide : b<Fintype.card O) :
    FreeB C b O ↔ Test C b O (b+2) := by
  have pos : 0<b := by omega
  have letters : 2≤Fintype.card O := by omega
  have room : Room O (b+1) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin];exact wide)
  constructor
  · exact fun ok _ sub _ => free_down pos letters sub ok
  intro test
  by_cases live : C.Nonempty
  · apply (finite_test batch room live).mpr
    intro A sub small bad
    exact (finite_test batch room bad.1).mp (test _ sub small) _ (Subset.refl _) small bad
  obtain ⟨_,inj⟩ := pair_of_card letters
  apply (dynamic_test pos inj).mpr
  intro A sub bad
  obtain ⟨w,m⟩ := bad.1
  exact live ⟨w,sub m⟩

/-- Locality for universal protection on a fixed alphabet. Test subbooks
against all their processes, not just their static radii. -/
theorem signal_locality (batch : 2≤b) (letters : 2≤Fintype.card O)
    (f : First b (Fintype.card O) i) :
    FreeB C b O ↔ Test C b O (spanLimit b (Fintype.card O) i) := by
  by_cases small : Fintype.card O≤b
  · rw [spanLimit,ite_eq_left small]
    exact narrow_test batch letters small f
  rw [spanLimit,ite_eq_right small]
  exact broad_test batch (by omega)

theorem obstruction_test (batch : 2≤b) (letters : 2≤Fintype.card O)
    (f : First b (Fintype.card O) i) :
    FreeB C b O ↔ Reduced C b O (spanLimit b (Fintype.card O) i) :=
  (signal_locality batch letters f).trans (test_reduced (by omega) letters)

theorem obstruction_size (batch : 2≤b) (letters : 2≤Fintype.card O)
    (f : First b (Fintype.card O) i) (crit : Minor S b O) :
    S.card≤spanLimit b (Fintype.card O) i := by
  obtain ⟨_,inj⟩ := pair_of_card letters
  by_contra! big
  apply splice_failure (by omega) inj (Subset.refl _) crit.1
  apply (obstruction_test batch letters f).mpr
  intro W sub small
  apply crit.2 W
  exact Finset.ssubset_iff_subset_ne.mpr ⟨sub,by intro e;subst W;omega⟩

#print axioms pair_of_card
#print axioms free_down
#print axioms test_reduced
#print axioms narrow_test
#print axioms broad_test
#print axioms signal_locality
#print axioms obstruction_test
#print axioms obstruction_size
end Reveal
