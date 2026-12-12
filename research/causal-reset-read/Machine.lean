import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace Reset
open Finset
open scoped Classical

/-- At each node, test a lamp or idle; after the answer, choose a batch
of restorations and the next node. No access to the unobserved board. -/
inductive Plan (L X : Type) where
  | done (x : X)
  | tick (a : Option L) (rep : Bool → Finset L) (child : Bool → Plan L X)

variable {L X : Type} [DecidableEq L]

def bit (b : Bool) : ℕ := if b then 1 else 0

def answer (B D : Finset L) : Option L → Bool
  | none => false
  | some a => decide (a∈B ∧ a∉D)

def mark (D : Finset L) (a : Option L) (b : Bool) :=
  match a with
  | none => D
  | some j => if b then insert j D else D

/-- B is the original board. D is the set currently owed; live board B minus D.
Each read of a lit lamp resets it. A restoration can only repay real debt. -/
def Runs : Plan L X → List ℕ → Finset L → Finset L → X → Prop
  | .done y, [], _, D,x => y=x ∧ D=∅
  | .tick a rep child, c::cs,B,D,x =>
    let b := answer B D a
    let G := mark D a b
    rep b⊆G ∧ (rep b).card≤c ∧ Runs (child b) cs B (G \ rep b) x
  | _,_,_,_,_ => False

def tally (f : Bool → Finset L → ℕ) : Plan L X → Finset L → Finset L → ℕ
  | .done _,_,_ => 0
  | .tick a rep child,B,D =>
    let b := answer B D a
    f b (rep b) + tally f (child b) B (mark D a b \ rep b)

def hits := tally (L:=L) (X:=X) (fun b _ => bit b)
def paid := tally (L:=L) (X:=X) (fun _ R => R.card)

variable {B D : Finset L} {p : Plan L X} {x : X} {cs : List ℕ}

theorem mark_size (B D : Finset L) (a : Option L) :
    (mark D a (answer B D a)).card=D.card+bit (answer B D a) := by
  cases a with
  | none => rfl
  | some j =>
    by_cases h : j∈B ∧ j∉D
    · simp [mark,answer,bit,h,card_insert_of_notMem h.2]
    simp [mark,answer,bit,h]

theorem legal_damage (init : D⊆B) (a : Option L) (R : Finset L) :
    mark D a (answer B D a) \ R ⊆ B := by
  apply Subset.trans sdiff_subset
  cases a with
  | none => exact init
  | some j =>
    by_cases h : j∈B ∧ j∉D
    · simpa [mark,answer,h] using insert_subset h.1 init
    simpa [mark,answer,h] using init

theorem hits_step (a : Option L) (rep : Bool → Finset L) (child : Bool → Plan L X)
    (B D : Finset L) :
    hits (.tick a rep child) B D=bit (answer B D a) +
      hits (child (answer B D a)) B (mark D a (answer B D a) \ rep (answer B D a)) := rfl

theorem paid_step (a : Option L) (rep : Bool → Finset L) (child : Bool → Plan L X)
    (B D : Finset L) :
    paid (.tick a rep child) B D=(rep (answer B D a)).card +
      paid (child (answer B D a)) B (mark D a (answer B D a) \ rep (answer B D a)) := rfl

/-- Exact pathwise ledger. This includes re-reading a restored lamp. -/
theorem ledger (ok : Runs p cs B D x) : paid p B D=D.card+hits p B D ∧ paid p B D≤cs.sum := by
  induction p generalizing cs D with
  | done _ =>
    cases cs with
    | nil =>
      rw [Runs] at ok
      rw [ok.2];exact ⟨rfl,le_rfl⟩
    | cons _ _ => exact False.elim ok
  | tick a rep child ih =>
    cases cs with
    | nil => exact False.elim ok
    | cons c cs =>
      rw [Runs] at ok
      obtain ⟨sub,cap,next⟩ := ok
      obtain ⟨e,b⟩ := ih (answer B D a) next
      have sz := card_le_card sub
      rw [card_sdiff_of_subset sub,mark_size] at e
      rw [mark_size] at sz
      rw [paid_step,hits_step,List.sum_cons]
      constructor <;> omega

theorem hit_budget {r : ℕ} (ok : Runs p cs B D x) (h : hits p B D≤r) :
    hits p B D≤min r cs.sum := by
  obtain ⟨a,b⟩ := ledger ok
  omega

#print axioms mark_size
#print axioms legal_damage
#print axioms hits_step
#print axioms paid_step
#print axioms ledger
#print axioms hit_budget
end Reset
