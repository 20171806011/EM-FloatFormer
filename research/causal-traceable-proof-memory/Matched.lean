import Flip
namespace Sealed
open Finset
noncomputable section
variable {m : ℕ} {I : Type} [DecidableEq I] {Z : Type}

/-- Swap a parity bit and the corresponding bit of a free first-coordinate tape.
All hidden randomness exists before the late question, and is independent of θ,B. -/
def exchange (i : I) (p : Z → Bool) (f : Z → Z) (a : Z × (I → Bool)) :=
  if p a.1=a.2 i then a else (f a.1,toggle i a.2)

theorem exchange_twice (i : I) (p : Z → Bool) (f : Z → Z)
    (inv : Function.Involutive f) (neg : ∀ z, p (f z) = !(p z)) :
    Function.Involutive (exchange i p f) := by
  rintro ⟨z,g⟩
  by_cases e : p z=g i
  · simp [exchange,e]
  · have rev : p (f z)≠toggle i g i := by simpa [neg,toggle] using e
    simp only [exchange,e,rev,ite_false]
    exact Prod.ext (inv z) (toggle_twice i g)

theorem exchange_read (i : I) (p : Z → Bool) (f : Z → Z)
    (neg : ∀ z, p (f z) = !(p z)) (a : Z × (I → Bool)) :
    p (exchange i p f a).1=a.2 i := by
  by_cases e : p a.1=a.2 i
  · simp [exchange,e]
  · rw [exchange,ite_eq_right e]
    simp only [neg]
    cases u : p a.1 <;> cases w : a.2 i <;> simp_all

theorem exchange_preserves (i j : I) (ne : i≠j) (p q : Z → Bool) (f : Z → Z)
    (stable : ∀ z, q (f z)=q z) (a : Z × (I → Bool)) :
    q (exchange i p f a).1=q a.1 ∧ (exchange i p f a).2 j=a.2 j := by
  unfold exchange
  split
  · simp
  · simp [stable,toggle,Ne.symm ne]

abbrev Input (m : ℕ) := Seed m × Tape m

theorem couple_points (i j : Window m) (ne : i≠j) :
    ∃ σ : Equiv.Perm (Input m), ∀ a : Input m,
      parity (σ a).1 i=a.2 i ∧ parity (σ a).1 j=a.2 j := by
  obtain ⟨f,inv,neg,stable⟩ := isolate i j ne
  obtain ⟨g,rev,flip,other⟩ := isolate j i ne.symm
  let p := fun z : Seed m => parity z i
  let q := fun z : Seed m => parity z j
  let e := exchange i p f
  let h := exchange j q g
  let E : Equiv.Perm (Input m) := Function.Involutive.toPerm e (exchange_twice i p f inv neg)
  let H : Equiv.Perm (Input m) := Function.Involutive.toPerm h (exchange_twice j q g rev flip)
  refine ⟨E.trans H,fun a => ?_⟩
  have u := exchange_preserves i j ne p q f stable a
  have v := exchange_preserves j i ne.symm q p g other (e a)
  exact ⟨v.1.trans (exchange_read i p f neg a),(exchange_read j q g flip (e a)).trans u.2⟩

/-- The observation includes both complete old rows, the entire fresh tape, and
the entire answer table. The permutation is independent of η, θ and B. -/
def inspect (i j : Window m) (x : Pattern (Window m)) (θ : Bool) (B : Tape m) :=
  (logbook θ x i,logbook θ x j,B,fun k => θ ^^ B k)

theorem matched_law (i j : Window m) (ne : i≠j) :
    ∃ σ : Equiv.Perm (Input m), ∀ (a : Input m) (η : Tape m) (θ : Bool) (B : Tape m),
      inspect i j (codedPattern (σ a).1 η) θ B =
        inspect i j (freePattern a.2 η) θ B := by
  obtain ⟨σ,eq⟩ := couple_points i j ne
  refine ⟨σ,fun a η θ B => ?_⟩
  obtain ⟨u,v⟩ := eq a
  simp only [inspect,logbook,codedPattern,freePattern,u,v]

#print axioms exchange_twice
#print axioms exchange_read
#print axioms exchange_preserves
#print axioms couple_points
#print axioms matched_law
end
end Sealed
