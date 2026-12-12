import Criterion
namespace Flush
open Finset
open scoped Classical

variable {L : Type} [DecidableEq L] {U Q : Finset L} {X : Family L} {s r l M : ℕ}

/-- Externally constrained read phase, followed by a table on the
temporary receipt list. Phase two can consult only the tag and challenge. -/
structure Machine (L : Type) (M : ℕ) where
  pay : List Bool → Finset L × Fin M
  act : Fin M → Option L → Finset L
  respond : Fin M → Option L → Bool

def Executes (a : Machine L M) (U : Finset L) (X : Family L) (Q : Finset L) (r l : ℕ) :=
  ∀ B∈X,
    let receipt := inspect U.toList B
    let saved := a.pay receipt.1
    receipt.1=U.toList.map (fun i => decide (i∈B)) ∧ receipt.2=∅ ∧
    saved.1⊆B ∧ saved.1.card≤r ∧
    ∀ j,permitted Q j →
        a.respond saved.2 j=reply B j ∧ (a.act saved.2 j).card≤l ∧
        Disjoint saved.1 (a.act saved.2 j) ∧ saved.1 ∪ a.act saved.2 j=B

theorem present (sub : ∀ B∈X,B⊆U) (nonempty : X.Nonempty) :
    (∃ a : Machine L M, Executes a U X Q r l) ↔ Feasible X Q r l M := by
  let tape := fun x : ↥X => (inspect U.toList x.val).1
  constructor
  · rintro ⟨a,h⟩
    let p : Program X M :=
      ⟨fun x => (a.pay (tape x)).1,fun x => (a.pay (tape x)).2,a.act,a.respond⟩
    refine ⟨p,?_,?_⟩
    · intro x
      have g := (h x.val x.property).2.2
      exact ⟨g.1,g.2.1⟩
    intro x
    exact (h x.val x.property).2.2.2.2
  rintro ⟨p,ok⟩
  have inj : Function.Injective tape := by
    intro x y g
    exact Subtype.ext (identifies (sub _ x.property) (sub _ y.property) g)
  obtain ⟨B,m⟩ := nonempty
  let f := fun x : ↥X => (p.early x,p.tag x)
  let pay := Function.extend tape f (fun _ => f ⟨B,m⟩)
  refine ⟨⟨pay,p.late,p.answer⟩,?_⟩
  intro S member
  let x : ↥X := ⟨S,member⟩
  have g : pay (inspect U.toList S).1=(p.early x,p.tag x) := inj.extend_apply _ _ x
  dsimp only
  rw [g]
  obtain ⟨a,b⟩ := all_clear U S (sub _ member)
  exact ⟨a,b,(ok.before x).1,(ok.before x).2,ok.after x⟩

theorem machine_exact (sub : ∀ B∈X,B⊆U) (u : Uniform X s) (nonempty : X.Nonempty) :
    (∃ a : Machine L M, Executes a U X Q r l) ↔
      s-r≤l ∧ cost X Q (s-r)≤M := by
  rw [present sub nonempty,exact u nonempty]

#print axioms present
#print axioms machine_exact
end Flush
