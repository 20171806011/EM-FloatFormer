import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace Rescan
open Finset
open scoped Classical

/-- Visible bank first; surviving unscanned bank second. -/
abbrev Board (A B : Type) := Finset A × Finset B
abbrev Family (A B : Type) := Finset (Board A B)

variable {A B : Type} [DecidableEq A] [DecidableEq B]

def weight (x : Board A B) := x.1.card+x.2.card

def layer (P : Finset A) (N : Finset B) (s : ℕ) : Family A B :=
  (P.powerset ×ˢ N.powerset).filter fun x => weight x=s

omit [DecidableEq A] [DecidableEq B] in
theorem layer_mem {P : Finset A} {N : Finset B} {s : ℕ} {x : Board A B} :
    x∈layer P N s ↔ x.1⊆P ∧ x.2⊆N ∧ weight x=s := by
  rw [layer,mem_filter,mem_product,mem_powerset,mem_powerset,and_assoc]

def tapes (V : Finset A) (h : ℕ) : Finset (Finset A) :=
  V.powerset.filter fun T => T.card≤h

omit [DecidableEq A] in
theorem tape_mem {T V : Finset A} {h : ℕ} :
    T∈tapes V h ↔ T⊆V ∧ T.card≤h := by rw [tapes,mem_filter,mem_powerset]

def options (x : Board A B) (h M : ℕ) :=
  (univ : Finset (Fin M)) ×ˢ tapes x.1 h

def Code (X : Family A B) (h M : ℕ) :=
  ∃ f : ↥X → Fin M × Finset A,Function.Injective f ∧ ∀ x,f x∈options x.val h M

def admissible (X : Family A B) (s r l : ℕ) :=
  s-l≤r ∧ ∀ x∈X,s-l≤x.2.card

/-- Excess service available for lights reset a second time. -/
def limit (s r l b : ℕ) := min b (r-(s-l))

def shadow (Y : Family A B) (h : ℕ) : Finset (Finset A) :=
  Y.biUnion (fun x => tapes x.1 h)

def Hall (X : Family A B) (h M : ℕ) :=
  ∀ Y⊆X,Y.card≤M*(shadow Y h).card

#print axioms layer_mem
#print axioms tape_mem
end Rescan
