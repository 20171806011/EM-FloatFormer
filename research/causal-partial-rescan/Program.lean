import Base
namespace Rescan
open Finset
open scoped Classical

variable {A B : Type}

def may (N : Finset B) : Option B → Prop
  | none => True
  | some i => i∈N

def required (N : Finset B) : Option B → Prop
  | none => N=∅
  | some i => i∈N

def reply [DecidableEq B] (H : Finset B) : Option B → Bool
  | none => false
  | some i => decide (i∈H)

/-- A full first inspection, then the actual early writes and a private tag.
The new controller receives only this tag, the second receipt and a challenge. -/
structure Program (X : Family A B) (M : ℕ) where
  early : ↥X → Board A B
  tag : ↥X → Fin M
  late : Fin M → Finset A → Option B → Board A B
  answer : Fin M → Finset A → Option B → Bool

variable [DecidableEq B] {X : Family A B} {P : Finset A} {N : Finset B}
  {M s r l b : ℕ}

structure Settles (x e z : Board A B) (s l b : ℕ) : Prop where
  visible : z.1=x.1
  separate : Disjoint e.2 z.2
  original : e.2 ∪ z.2=x.2
  late : weight z≤l
  total : weight e+weight z≤s+b

structure Good (p : Program X M) (ask : Option B → Prop) (s r l b : ℕ) : Prop where
  first : ∀ x,(p.early x).1⊆x.val.1 ∧ (p.early x).2⊆x.val.2 ∧ weight (p.early x)≤r
  second : ∀ x j,ask j →
    p.answer (p.tag x) (p.early x).1 j=reply x.val.2 j ∧
    Settles x.val (p.early x) (p.late (p.tag x) (p.early x).1 j) s l b

def Feasible (X : Family A B) (N : Finset B) (s r l b M : ℕ) :=
  ∃ p : Program X M,Good p (may N) s r l b

/-- Requiring one question (when a candidate exists) gives the same region
as allowing a separate branch without any question. -/
theorem must_ask :
    (∃ p : Program X M,Good p (required N) s r l b) ↔ Feasible X N s r l b M := by
  constructor
  · rintro ⟨p,a⟩
    have ex : ∃ j,required N j := by
      by_cases z : N=∅
      · exact ⟨none,z⟩
      obtain ⟨i,t⟩ := nonempty_iff_ne_empty.mpr z
      exact ⟨some i,t⟩
    obtain ⟨j,k⟩ := ex
    let q : Program X M := ⟨p.early,p.tag,fun m T _ => p.late m T j,
      fun m T u => match u with
        | none => false
        | some i => p.answer m T (some i)⟩
    refine ⟨q,a.first,?_⟩
    intro x u h
    refine ⟨?_,(a.second x j k).2⟩
    cases u with
    | none => rfl
    | some i => exact (a.second x (some i) h).1
  rintro ⟨p,a⟩
  refine ⟨p,a.first,?_⟩
  intro x j k
  apply a.second
  cases j with
  | none => trivial
  | some i => exact k

theorem ledger {x e z : Board A B} (ok : Settles x e z s l b) (size : weight x=s) :
    weight z+e.2.card=s ∧ weight e+weight z=s+e.1.card := by
  have a := card_union_of_disjoint ok.separate
  rw [ok.original] at a
  unfold weight at *
  rw [ok.visible]
  omega

theorem budget {x e z : Board A B} (ok : Settles x e z s l b)
    (size : weight x=s) (early : weight e≤r) :
    s-l≤e.2.card ∧ s-l≤r ∧ e.1.card≤limit s r l b := by
  obtain ⟨h,g⟩ := ledger ok size
  have a := ok.late
  have c := ok.total
  unfold weight at *
  unfold limit
  omega

#print axioms must_ask
#print axioms ledger
#print axioms budget
end Rescan
