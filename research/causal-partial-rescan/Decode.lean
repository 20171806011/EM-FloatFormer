import Program
namespace Rescan
open Finset
open scoped Classical

variable {A B : Type} [DecidableEq B] {X : Family A B} {P : Finset A} {N : Finset B}
  {M s r l b : ℕ} {p : Program X M}

def seen (p : Program X M) (x : ↥X) := (p.tag x,(p.early x).1)

/-- Final restoration forces the entire visible bank; a possible single
question about any hidden site forces the entire hidden bank. -/
theorem identified (sub : X⊆layer P N s) (ok : Good p (may N) s r l b) :
    Function.Injective (seen p) := by
  intro x y e
  obtain ⟨m,t⟩ := Prod.mk.inj e
  apply Subtype.ext
  apply Prod.ext
  · have g := (ok.second x none (by trivial)).2.visible
    rw [m,t] at g
    exact g.symm.trans (ok.second y none (by trivial)).2.visible
  ext j
  by_cases h : j∈N
  · have g := (ok.second x (some j) h).1
    rw [m,t] at g
    have u := g.symm.trans (ok.second y (some j) h).1
    simpa [reply] using u
  have a := (layer_mem.mp (sub x.property)).2.1
  have v := (layer_mem.mp (sub y.property)).2.1
  exact iff_of_false (fun i => h (a i)) (fun i => h (v i))

theorem limits (sub : X⊆layer P N s) (ok : Good p (may N) s r l b) (x : ↥X) :
    s-l≤x.val.2.card ∧ s-l≤r ∧ seen p x∈options x.val (limit s r l b) M := by
  have z := (ok.second x none (by trivial)).2
  obtain ⟨first,hidden,pay⟩ := ok.first x
  obtain ⟨a,c,g⟩ := budget z (layer_mem.mp (sub x.property)).2.2 pay
  exact ⟨a.trans (card_le_card hidden),c,
      mem_product.mpr ⟨mem_univ _,tape_mem.mpr ⟨first,g⟩⟩⟩

theorem extract (sub : X⊆layer P N s) (nonempty : X.Nonempty)
    (fit : Feasible X N s r l b M) :
    admissible X s r l ∧ Code X (limit s r l b) M := by
  obtain ⟨p,ok⟩ := fit
  obtain ⟨x,m⟩ := nonempty
  have h := limits sub ok
  exact ⟨⟨(h ⟨x,m⟩).2.1,fun y i => (h ⟨y,i⟩).1⟩,
    seen p,identified sub ok,fun y => (h y).2.2⟩

#print axioms identified
#print axioms limits
#print axioms extract
end Rescan
