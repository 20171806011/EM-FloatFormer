import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Fold
namespace Patch
open Finset

abbrev Tape (I : Type) := I → ℕ → Bool
abbrev Truth (I : Type) := I → Bool
abbrev Bits (J : Type) := J → Bool → Bool
abbrev Target (I J : Type) := Truth I → J → Bool

variable {I J : Type} [DecidableEq I] [DecidableEq J]
variable {e T : ℕ}

def need (e : ℕ) := 2*e+1

/-- At most e wrong readings per address, not e mistakes shared globally. -/
def channel (e : ℕ) (z : Truth I) (u : Tape I) :=
  ∀ i, ∃ bad : Finset ℕ, bad.card ≤ e ∧ ∀ r, r ∉ bad → u i r=z i

def blank (I : Type) : Truth I := fun _ => false
def single (i : I) : Truth I := fun k => decide (k=i)
def hard (I : Type) (e : ℕ) : Tape I := fun _ r => decide (r<e)
def shadow (i : I) (e : ℕ) : Tape I :=
  fun k r => if k=i ∧ 2*e≤r then true else hard I e k r

theorem hard_legal (I : Type) (e : ℕ) : channel e (blank I) (hard I e) := by
  intro i
  refine ⟨range e,by simp,?_⟩
  intro r h
  simp only [hard,blank,decide_eq_false_iff_not]
  exact fun g => h (mem_range.mpr g)

theorem shadow_legal (i : I) (e : ℕ) :
    channel e (single i) (shadow i e) := by
  intro k
  by_cases eq : k=i
  · subst k
    refine ⟨(range e).image (fun r => r+e), by
      have h := card_image_le (s:=range e) (f:=fun r => r+e)
      simpa using h,?_⟩
    intro r h
    by_cases hi : 2*e≤r
    · simp [shadow,single,hi]
    have lt : r<e := by
      by_contra no
      exact h (mem_image.mpr ⟨r-e,mem_range.mpr (by omega),by omega⟩)
    simp [shadow,single,hard,lt]
  · refine ⟨range e,by simp,?_⟩
    intro r h
    simp only [mem_range] at h
    simp [shadow,hard,single,eq,h]

def vote (e : ℕ) (u : Tape I) : Truth I :=
  fun i => decide (e<((range (need e)).filter (fun r => u i r=true)).card)

omit [DecidableEq I] in
theorem majority {z : Truth I} {u : Tape I} (ok : channel e z u) :
    vote e u=z := by
  funext i
  obtain ⟨bad,bnd,good⟩ := ok i
  cases hi : z i with
  | false =>
    simp only [vote,decide_eq_false_iff_not,not_lt]
    apply le_trans _ bnd
    apply card_le_card
    intro r h
    by_contra no
    have err := (mem_filter.mp h).2
    rw [good r no,hi] at err
    contradiction
  | true =>
    simp only [vote,decide_eq_true_eq]
    have small : ((range (need e)).filter (fun r => ¬u i r=true)).card ≤ bad.card := by
      apply card_le_card
      intro r h
      by_contra no
      exact (mem_filter.mp h).2 ((good r no).trans hi)
    have total := card_filter_add_card_filter_not (s:=range (need e)) (fun r => u i r=true)
    rw [card_range] at total
    unfold need at total small ⊢
    omega

/-- A i contains the jobs depending on the value at address i. -/
structure Support (A : I → Finset J) (f : Target I J) : Prop where
  touched : ∀ i, (A i).Nonempty
  sourced : ∀ j, ∃ i, j∈A i
  determined : ∀ z z' j, (∀ i, j∈A i → z i=z' i) → f z j=f z' j
  sensitive : ∀ i j, j∈A i → f (blank I) j ≠ f (single i) j

/-- Consumed prefixes and physical patch after t completed ticks. -/
structure Policy (I J : Type) where
  reads : Tape I → ℕ → I → ℕ
  bits : Tape I → ℕ → Bits J

/-- The lower bound uses only these necessary conditions, not restrictions
on computation, storage of audits, or advance knowledge of the deadline.
Unpaid query adaptivity is relaxed to monotone counts with a prefix cap. -/
structure Works [Fintype I] (e T : ℕ) (f : Target I J) (P : Policy I J) : Prop where
  cap : ∀ u t, (∑ i, P.reads u t i)≤t
  mono : ∀ u t s, t≤s → ∀ i, P.reads u t i≤P.reads u s i
  blind : ∀ u v t, (∀ i r, r<P.reads u t i → u i r=v i r) → P.bits u t=P.bits v t
  before : ∀ u j b, P.bits u 0 j b=false
  one : ∀ u t j k, P.bits u t j ≠ P.bits u (t+1) j →
    P.bits u t k ≠ P.bits u (t+1) k → j=k
  protect : ∀ z u, channel e z u → ∀ t, t≤T → ∀ j, P.bits u t j (!(f z j))=false
  finish : ∀ z u, channel e z u → ∀ j, P.bits u T j (f z j)=true

/-- A genuine fixed implementation: one block of consecutive polls per
address, and one dedicated deploy tick per job (ticks numbered from zero). -/
structure Plan [Fintype I] (e T : ℕ) (A : I → Finset J) where
  pos : I ≃ Fin (Fintype.card I)
  write : J → ℕ
  unique : Function.Injective write
  last : ∀ j, write j<T
  ready : ∀ i j, j∈A i → ((pos i).val + 1)*need e ≤ write j+1

#print axioms hard_legal
#print axioms shadow_legal
#print axioms majority
end Patch
