import Slice
namespace Timing
open Finset
open scoped Classical

variable {L X : Type} [DecidableEq L]

def sense (B : Finset L) (j : L) := decide (j∈B)

theorem constant_query {p : Bool → Tree L X} {S : Finset X} {E : X → Finset L}
    {q : ℕ} {j : L} {b : Bool} (same : ∀ x∈S, sense (E x) j=b)
    (ok : ∀ x∈S, (Tree.ask j p).out (sense (E x))=x)
    (bill : ∀ x∈S, (Tree.ask j p).cost (sense (E x))≤q) :
    (∀ x∈S, (p b).out (sense (E x))=x) ∧
    (∀ x∈S, (p b).cost (sense (E x))≤q) := by
  constructor
  · intro x m;simpa [Tree.out,same x m] using ok x m
  intro x m
  have g := bill x m
  rw [Tree.cost,same _ m] at g
  omega

/-- U contains the coordinates not yet resolved by earlier splits.
The test may repeat an old coordinate; a constant branch cannot enlarge
the support, so only genuine two-way splits debit a coordinate. -/
theorem node_bound (E : X → Finset L) (p : Tree L X)
    (S : Finset X) (U : Finset L) (s z q : ℕ)
    (size : U.card=s+z) (ones : ∀ x∈S,(E x ∩ U).card=s)
    (known : ∀ x∈S,∀ y∈S,∀ a∉U,a∈E x ↔ a∈E y)
    (ok : ∀ x∈S, p.out (sense (E x))=x)
    (bill : ∀ x∈S, p.cost (sense (E x))≤q) :
    S.card≤volume s z q := by
  induction p generalizing S U s z q with
  | leaf x =>
    apply le_trans _ (volume_pos _ _ _)
    exact card_le_one.mpr fun a m b h => (ok a m).symm.trans (ok b h)
  | ask j p ih =>
    by_cases high : ∀ x∈S,j∈E x
    · obtain ⟨right,pay⟩ := constant_query (b:=true)
        (fun x m => by simp [sense,high x m]) ok bill
      exact ih true _ _ _ _ _ size ones known right pay
    by_cases low : ∀ x∈S,j∉E x
    · obtain ⟨right,pay⟩ := constant_query (b:=false)
        (fun x m => by simp [sense,low x m]) ok bill
      exact ih false _ _ _ _ _ size ones known right pay
    push Not at high low
    obtain ⟨x,m,no⟩ := high
    obtain ⟨y,g,yes⟩ := low
    have fresh : j∈U := by
      by_contra h
      exact no ((known y g x m j h).mp yes)
    have a := card_pos.mpr (show (E y ∩ U).Nonempty from ⟨j,mem_inter.mpr ⟨yes,fresh⟩⟩)
    rw [ones _ g] at a
    have b : 0<z := by
      have sub : E x ∩ U ⊆ U.erase j := by
        intro r h
        obtain ⟨e,t⟩ := mem_inter.mp h
        exact mem_erase.mpr ⟨fun rj => no (rj ▸ e),t⟩
      have h := card_le_card sub
      rw [ones _ m,card_erase_of_mem fresh,size] at h
      omega
    have c := bill _ m
    rw [Tree.cost] at c
    cases s with
    | zero => omega
    | succ s =>
      cases z with
      | zero => omega
      | succ z =>
        cases q with
        | zero => omega
        | succ q =>
          have pos : (S.filter fun w => j∈E w).card≤volume s (z+1) q := by
            apply ih true _ (U.erase j) _ _ _
            · rw [card_erase_of_mem fresh];omega
            · intro w h
              obtain ⟨u,r⟩ := mem_filter.mp h
              rw [inter_erase,card_erase_of_mem (mem_inter.mpr ⟨r,fresh⟩),ones _ u]
              omega
            · intro i mi l ml r e
              obtain ⟨ii,ig⟩ := mem_filter.mp mi
              obtain ⟨ll,lg⟩ := mem_filter.mp ml
              by_cases v : r=j
              · subst r;exact iff_of_true ig lg
              exact known i ii l ll r (fun h => e (mem_erase.mpr ⟨v,h⟩))
            · intro w h
              obtain ⟨u,r⟩ := mem_filter.mp h
              simpa [Tree.out,sense,r] using ok w u
            intro w h
            obtain ⟨u,r⟩ := mem_filter.mp h
            simpa [Tree.cost,sense,r] using bill w u
          have neg : (S.filter fun w => j∉E w).card≤volume (s+1) z q := by
            apply ih false _ (U.erase j) _ _ _
            · rw [card_erase_of_mem fresh];omega
            · intro w h
              obtain ⟨u,r⟩ := mem_filter.mp h
              have absent : j∉E w ∩ U := fun g => r (mem_inter.mp g).1
              rw [inter_erase,erase_eq_of_notMem absent,ones _ u]
            · intro i mi l ml r e
              obtain ⟨ii,ig⟩ := mem_filter.mp mi
              obtain ⟨ll,lg⟩ := mem_filter.mp ml
              by_cases v : r=j
              · subst r;exact iff_of_false ig lg
              exact known i ii l ll r (fun h => e (mem_erase.mpr ⟨v,h⟩))
            · intro w h
              obtain ⟨u,r⟩ := mem_filter.mp h
              simpa [Tree.out,sense,r] using ok w u
            intro w h
            obtain ⟨u,r⟩ := mem_filter.mp h
            simpa [Tree.cost,sense,r] using bill w u
          have h := (Nat.add_le_add pos neg).trans (capacity_step s z q)
          rwa [card_filter_add_card_filter_not] at h

#print axioms constant_query
#print axioms node_bound
end Timing
