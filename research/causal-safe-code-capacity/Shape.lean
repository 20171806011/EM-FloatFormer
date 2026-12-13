import Corners
import Threshold
namespace Reveal
open Finset
variable {J : Type} [Fintype J] [DecidableEq J] {C : Book J}

def Rectangle (C : Book J) :=
  C.card=4 ∧ ∃ x y a b : Truth J, C={x,y,a,b} ∧
    Between x y a ∧ Between x y b ∧ Between a b x ∧ Between a b y

omit [DecidableEq J] in
theorem box_rule (rect : Rectangle C) : Triple C := by
  obtain ⟨_,x,y,a,b,eq,h1,h2,h3,h4⟩ := rect
  have r1 := swap.mp h1
  have r2 := swap.mp h2
  have r3 := swap.mp h3
  have r4 := swap.mp h4
  intro i hi j hj k hk
  rw [eq] at hi hj hk
  simp only [mem_insert,mem_singleton] at hi hj hk
  rcases hi with e|e|e|e <;> rcases hj with g|g|g|g <;>
    rcases hk with m|m|m|m <;> rw [e,g,m] <;>
    first | exact Or.inl (equal_left _ _) | exact Or.inl (equal_right _ _)
          | exact Or.inr (Or.inl (equal_left _ _))
          | exact Or.inl (by assumption) | exact Or.inr (Or.inl (by assumption))
          | exact Or.inr (Or.inr (by assumption))

omit [DecidableEq J] in
theorem normal (ok : Triple C) (live : C.Nonempty) : Chain C ∨ Rectangle C := by
  obtain ⟨x,u,y,v,all⟩ := diameter ok C (Subset.refl _) live
  by_cases axis : ∀ a∈C, ∀ b∈C, Axis x a b
  · exact Or.inl ⟨x,u,axis⟩
  push Not at axis
  obtain ⟨a,ha,b,hb,miss⟩ := axis
  obtain ⟨m,n⟩ := corners ok u v all ha hb miss
  have eq : C={x,y,a,b} := by
    ext w
    simp only [mem_insert,mem_singleton]
    refine ⟨only_four ok u v all ha hb miss,?_⟩
    rintro (e|e|e|e) <;> rw [e] <;> assumption
  have xa : x≠a := fun e => miss (Or.inl (e ▸ equal_left _ _))
  have xb : x≠b := fun e => miss (Or.inr (e ▸ equal_left _ _))
  have ya : y≠a := by intro e;subst a;exact miss (Or.inr (all b hb))
  have yb : y≠b := by intro e;subst b;exact miss (Or.inl (all a ha))
  have ab : a≠b := by intro e;subst b;exact miss (Or.inl (equal_right _ _))
  have xy : x≠y := by
    intro e
    subst y
    exact xa (funext (fun j => (all a ha j rfl).symm))
  have num : C.card=4 := by
    rw [eq,card_insert_of_notMem (by simp [xy,xa,xb]),
      card_insert_of_notMem (by simp [ya,yb]),card_insert_of_notMem (by simp [ab]),card_singleton]
  exact Or.inr ⟨num,x,y,a,b,eq,all a ha,all b hb,m,n⟩

theorem classification (live : C.Nonempty) :
    Universal C ↔ Chain C ∨ Rectangle C := by
  rw [characterization]
  exact ⟨fun h => normal h live,fun h => h.elim chain_rule box_rule⟩

omit [DecidableEq J] in
theorem chain_size (ok : Chain C) : C.card≤Fintype.card J+1 := by
  obtain ⟨x,_,line⟩ := ok
  let rank := fun a => (diff x a).card
  have one {a b : Truth J} (h : Between x b a) (eq : rank a=rank b) : a=b := by
    have same := eq_of_subset_of_card_le ((between_iff _ _ _).mp h) eq.ge
    funext j
    by_cases e : x j=a j
    · have yes : x j=b j := by
        by_contra no
        have m := (in_diff _ _ _).mpr no
        rw [← same] at m
        exact (in_diff _ _ _).mp m e
      exact e.symm.trans yes
    · have t := (in_diff _ _ _).mpr e
      rw [same] at t
      exact opposite _ _ _ e ((in_diff _ _ _).mp t)
  have inj : Set.InjOn rank (↑C : Set (Truth J)) := by
    intro a ha b hb eq
    rcases line a ha b hb with h|h
    · exact one h eq
    · exact (one h eq.symm).symm
  have sub : C.image rank ⊆ range (Fintype.card J+1) := by
    intro i m
    obtain ⟨v,_,rfl⟩ := mem_image.mp m
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
  have g := card_le_card sub
  rwa [card_image_of_injOn inj,card_range] at g

theorem count (ok : Universal C) : C.card≤max (Fintype.card J+1) 4 := by
  by_cases live : C.Nonempty
  · rcases (classification live).mp ok with h|h
    · exact (chain_size h).trans (le_max_left _ _)
    · exact h.1.le.trans (le_max_right _ _)
  · simp [not_nonempty_iff_eq_empty.mp live]

#print axioms box_rule
#print axioms normal
#print axioms classification
#print axioms chain_size
#print axioms count
end Reveal
