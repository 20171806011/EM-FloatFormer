import Price
namespace Reset
open Finset
open scoped Classical

variable {L X : Type} [DecidableEq L]
variable {a : Option L} {rep : Bool → Finset L} {child : Bool → Plan L X}
variable {x : X} {D B : Finset L} {c r : ℕ} {cs : List ℕ} {b : Bool}

def Good (p : Plan L X) (cs : List ℕ) (B D : Finset L) (x : X) (r : ℕ) :=
  Runs p cs B D x ∧ hits p B D≤r

theorem descend (ok : Good (.tick a rep child) (c::cs) B D x r)
    (e : answer B D a=b) :
    bit b≤min r (c+cs.sum) ∧
    Good (child b) cs B (mark D a b \ rep b) x (min r (c+cs.sum)-bit b) := by
  have h := hit_budget ok.1 ok.2
  rw [hits_step,e,List.sum_cons] at h
  obtain ⟨m,_⟩ := ok
  rw [Runs,e] at m
  exact ⟨by omega,m.2.2,by omega⟩

/-- U tracks coordinates not resolved by earlier informative splits.
A constant probe may even create new debt. It cannot increase capacity. -/
theorem node_bound (E : X → Finset L) (p : Plan L X)
    (S : Finset X) (U D : Finset L) (s z r : ℕ) (cs : List ℕ)
    (size : U.card=s+z) (ones : ∀ x∈S,(E x ∩ U).card=s)
    (known : ∀ x∈S,∀ y∈S,∀ j∉U,j∈E x ↔ j∈E y)
    (ok : ∀ x∈S,Good p cs (E x) D x r) :
    S.card≤capacity s z r cs := by
  induction p generalizing S U D s z r cs with
  | done y =>
    apply le_trans _ (positive _ _ _ _)
    apply card_le_one.mpr
    intro a m b h
    have e := (ok _ m).1
    have f := (ok _ h).1
    cases cs with
    | nil => exact e.1.symm.trans f.1
    | cons _ _ => exact False.elim e
  | tick a rep child ih =>
    cases cs with
    | nil =>
      apply le_trans _ (positive _ _ _ _)
      exact card_le_one.mpr fun _ m _ _ => False.elim (ok _ m).1
    | cons c cs =>
      have constant : ∀ b,(∀ x∈S,answer (E x) D a=b) → S.card≤capacity s z r (c::cs) := by
        intro b same
        have v := ih b S U (mark D a b \ rep b) s z (min r (c+cs.sum)-bit b) cs size
          ones known (fun x m => (descend (ok x m) (same x m)).2)
        exact v.trans (earlier _ _ _ _ (by omega))
      cases a with
      | none => exact constant false (fun _ _ => rfl)
      | some j =>
        by_cases blocked : j∈D
        · exact constant false (fun _ _ => by simp [answer,blocked])
        by_cases high : ∀ x∈S,j∈E x
        · exact constant true (fun x m => by simp [answer,high x m,blocked])
        by_cases low : ∀ x∈S,j∉E x
        · exact constant false (fun x m => by simp [answer,low x m])
        push Not at high low
        obtain ⟨x,m,no⟩ := high
        obtain ⟨y,g,yes⟩ := low
        have fresh : j∈U := by
          by_contra h
          exact no ((known y g x m j h).mp yes)
        have a1 := card_pos.mpr (show (E y ∩ U).Nonempty from ⟨j,mem_inter.mpr ⟨yes,fresh⟩⟩)
        rw [ones _ g] at a1
        have a2 : 0<z := by
          have sub : E x ∩ U ⊆ U.erase j := by
            intro l h
            obtain ⟨e,t⟩ := mem_inter.mp h
            exact mem_erase.mpr ⟨fun rj => no (rj ▸ e),t⟩
          have h := card_le_card sub
          rw [ones _ m,card_erase_of_mem fresh,size] at h
          omega
        have a3 : 0<min r (c+cs.sum) :=
          (descend (b:=true) (ok y g) (by simp [answer,yes,blocked])).1
        rw [split _ _ _ _ _ a1 a2 a3]
        have pos : (S.filter fun v => j∈E v).card≤
            capacity (s-1) z (min r (c+cs.sum)-1) cs := by
          apply ih true _ (U.erase j) (mark D (some j) true \ rep true)
          · rw [card_erase_of_mem fresh];omega
          · intro w h
            obtain ⟨u,l⟩ := mem_filter.mp h
            rw [inter_erase,card_erase_of_mem (mem_inter.mpr ⟨l,fresh⟩),ones _ u]
          · intro i mi l ml v e
            obtain ⟨ii,ig⟩ := mem_filter.mp mi
            obtain ⟨ll,lg⟩ := mem_filter.mp ml
            by_cases u : v=j
            · subst v;exact iff_of_true ig lg
            exact known i ii l ll v (fun h => e (mem_erase.mpr ⟨u,h⟩))
          intro w h
          obtain ⟨u,l⟩ := mem_filter.mp h
          exact (descend (b:=true) (ok w u) (by simp [answer,l,blocked])).2
        have neg : (S.filter fun v => j∉E v).card≤
            capacity s (z-1) (min r (c+cs.sum)) cs := by
          apply ih false _ (U.erase j) (mark D (some j) false \ rep false)
          · rw [card_erase_of_mem fresh];omega
          · intro w h
            obtain ⟨u,l⟩ := mem_filter.mp h
            have absent : j∉E w ∩ U := fun g => l (mem_inter.mp g).1
            rw [inter_erase,erase_eq_of_notMem absent,ones _ u]
          · intro i mi l ml v e
            obtain ⟨ii,ig⟩ := mem_filter.mp mi
            obtain ⟨ll,lg⟩ := mem_filter.mp ml
            by_cases u : v=j
            · subst v;exact iff_of_false ig lg
            exact known i ii l ll v (fun h => e (mem_erase.mpr ⟨u,h⟩))
          intro w h
          obtain ⟨u,l⟩ := mem_filter.mp h
          exact (descend (b:=false) (ok w u) (by simp [answer,l])).2
        have out := Nat.add_le_add pos neg
        rwa [card_filter_add_card_filter_not] at out

#print axioms descend
#print axioms node_bound
end Reset
