import Width
namespace Reveal
open Finset
variable {J X O : Type} [Fintype J] [DecidableEq J]
variable {C : Book J} {P : Process C X O} {t T : ℕ}
open scoped Classical

def Paired (O : Type) := ∀ a b c : O, a=b ∨ a=c ∨ b=c

theorem paired_bool : Paired Bool := by unfold Paired;decide

omit [DecidableEq J] in
theorem near {a b c : Truth J} (h : (diff a b).card≤1) :
    Between a c b ∨ Between b c a := by
  by_contra! nope
  unfold Between at nope
  push Not at nope
  obtain ⟨⟨i,ic,ib⟩,⟨j,jc,ja⟩⟩ := nope
  have ij := card_le_one.mp h i ((in_diff a b i).mpr ib.symm) j ((in_diff a b j).mpr ja)
  grind

theorem next_close {q : Policy X J} (ok : Terminal P T q) {x y z : X}
    (a : t≤T) (h : T-t≤2) (u : same P t x y) (v : same P t x z)
    (e : P.signal y t=P.signal z t) : (diff (P.goal y) (P.goal z)).card≤1 := by
  have both : same P (min T (t+1)) y z := by
    intro r hr
    by_cases eq : r=t
    · rwa [eq]
    exact (u r (by omega)).symm.trans (v r (by omega))
  have lim := common_bound ok (min_le_left T (t+1)) both
  rw [doubled] at lim
  omega

/-- With two ticks left, some two of any three compatible trajectories
agree one more signal. No consistency between other continuations is used. -/
theorem late_triple (two : Paired O) {q : Policy X J} (ok : Terminal P T q)
    (x : X) (a : t≤T) (h : T-t≤2) : Triple (cell P x t) := by
  intro u hu v hv w hw
  obtain ⟨i,hi,rfl⟩ := (mem_filter.mp hu).2
  obtain ⟨j,hj,rfl⟩ := (mem_filter.mp hv).2
  obtain ⟨k,hk,rfl⟩ := (mem_filter.mp hw).2
  rcases two (P.signal i t) (P.signal j t) (P.signal k t) with e|e|e
  · exact Or.inr (near (next_close ok a h hi hj e))
  · rcases near (c:=P.goal j) (next_close ok a h hi hk e) with b|b
    · exact Or.inl b
    · exact Or.inr (Or.inr (swap.mp b))
  · rcases near (c:=P.goal i) (next_close ok a h hj hk e) with b|b
    · exact Or.inl (swap.mp b)
    · exact Or.inr (Or.inl (swap.mp b))

theorem paired_price (two : Paired O) (wide : Wide C) : NoPrice C O := by
  rintro X P T ⟨q,ok⟩
  apply finish_safe ok
  intro x t time
  have live : (cell P x t).Nonempty := ⟨_,member P x t⟩
  by_cases large : 4≤width (cell P x t)
  · exact bridge_bound ok time (wide _ (filter_subset _ _) live large)
  by_cases close : T-t≤2
  · exact bridge_bound ok time (diameter (late_triple two ok x time close)
      _ (Subset.refl _) live)
  omega

theorem small_cube (two : Paired O) (h : Fintype.card J≤3) : NoPrice C O := by
  apply paired_price two
  intro S _ _ big
  unfold width at big
  omega

#print axioms paired_bool
#print axioms near
#print axioms next_close
#print axioms late_triple
#print axioms paired_price
#print axioms small_cube
end Reveal
