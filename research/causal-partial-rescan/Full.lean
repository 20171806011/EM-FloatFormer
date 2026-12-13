import PrefixCuts
import Install
namespace Rescan
open Finset
open scoped Classical

variable {A B : Type} {P : Finset A} {N : Finset B} {s r l h b M : ℕ}

theorem high_board (room : s≤P.card+N.card) :
    ∃ x∈layer P N s,x.1.card=min P.card s := by
  obtain ⟨V,v,sz⟩ := exists_subset_card_eq (min_le_left P.card s)
  obtain ⟨H,g,c⟩ := exists_subset_card_eq (by omega : s-min P.card s≤N.card)
  exact ⟨(V,H),layer_mem.mpr ⟨v,g,show V.card+H.card=s by omega⟩,sz⟩

theorem has_worlds (room : s≤P.card+N.card) : (layer P N s).Nonempty := by
  obtain ⟨x,a,_⟩ := high_board room
  exact ⟨x,a⟩

theorem room_iff (room : s≤P.card+N.card) :
    admissible (layer P N s) s r l ↔ s-l≤r ∧ min P.card s≤l := by
  constructor
  · rintro ⟨z,g⟩
    obtain ⟨x,m,n⟩ := high_board room
    have a := g _ m
    have v := (layer_mem.mp m).2.2
    unfold weight at v
    exact ⟨z,by omega⟩
  rintro ⟨z,g⟩
  refine ⟨z,?_⟩
  intro x m
  obtain ⟨a,_,v⟩ := layer_mem.mp m
  unfold weight at v
  have n := card_le_card a
  omega

def Region (p n s r l b M : ℕ) :=
  s-l≤r ∧ min p s≤l ∧ Cuts p n s (limit s r l b) M

variable [DecidableEq A] [DecidableEq B]

theorem full_exact (room : s≤P.card+N.card) :
    Feasible (layer P N s) N s r l b M ↔ Region P.card N.card s r l b M := by
  rw [exact Subset.rfl (has_worlds room),room_iff room,prefix_iff,Region,and_assoc]

theorem forced_exact (room : s≤P.card+N.card) :
    (∃ p : Program (layer P N s) M,Good p (required N) s r l b) ↔
      Region P.card N.card s r l b M := by
  rw [must_ask,full_exact room]

#print axioms high_board
#print axioms has_worlds
#print axioms room_iff
#print axioms full_exact
#print axioms forced_exact
end Rescan
