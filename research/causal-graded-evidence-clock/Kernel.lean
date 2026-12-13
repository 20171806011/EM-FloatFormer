import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Grade
open Finset

inductive Tick where
  | s | l
  deriving DecidableEq

def dur : Tick → ℕ
  | .s => 2
  | .l => 3

def bill (t : Tick) : ℝ := 1/(dur t : ℝ) + dur t
def fits (t u : Tick) : Prop := dur t + dur u ≤ 5
instance (t u : Tick) : Decidable (fits t u) := inferInstanceAs (Decidable (dur t + dur u ≤ 5))

theorem timing : bill .s = 5/2 ∧ bill .l = 10/3 ∧
    fits .s .s ∧ fits .s .l ∧ fits .l .s ∧ ¬fits .l .l ∧ 5 < 3*dur .s := by
  norm_num [fits,bill,dur]

inductive Answer where
  | zero | one | defer
  deriving DecidableEq

abbrev Mass := ℝ × ℝ

def loss (v : Mass) : Answer → ℝ
  | .zero => v.2
  | .one => v.1
  | .defer => (v.1+v.2)/3

def bayes (v : Mass) := min (min v.2 v.1) ((v.1+v.2)/3)
def decideAt (v : Mass) : Answer :=
  if v.2 ≤ v.1 then
    if v.2 ≤ (v.1+v.2)/3 then .zero else .defer
  else if v.1 ≤ (v.1+v.2)/3 then .one else .defer

theorem decision_lower (v : Mass) (a : Answer) : bayes v ≤ loss v a := by
  cases a with
  | zero => exact (min_le_left _ _).trans (min_le_left _ _)
  | one => exact (min_le_left _ _).trans (min_le_right _ _)
  | defer => exact min_le_right _ _

theorem decision_tight (v : Mass) : loss v (decideAt v) = bayes v := by
  unfold bayes decideAt
  split
  next h =>
    rw [min_eq_left h]
    split
    next hh => rw [min_eq_left hh]; rfl
    next hh => rw [min_eq_right (le_of_not_ge hh)]; rfl
  next h =>
    rw [min_eq_right (le_of_not_ge h)]
    split
    next hh => rw [min_eq_left hh]; rfl
    next hh => rw [min_eq_right (le_of_not_ge hh)]; rfl

abbrev Kernel (n : ℕ) := Tick → Fin n → Mass
abbrev Next := Option Tick
variable {n : ℕ}

/-- Each column is conditional on one value of the bit. -/
def proper (k : Kernel n) : Prop :=
  ∀ t, (∑ o, (k t o).1)=1 ∧ (∑ o, (k t o).2)=1 ∧
    ∀ o, 0 < (k t o).1 ∧ 0 < (k t o).2 ∧ (k t o).1 ≠ (k t o).2

def first (k : Kernel n) (t : Tick) (o : Fin n) : Mass :=
  ((k t o).1/2, (k t o).2/2)
def step (v : Mass) (w : Mass) : Mass := (v.1*w.1,v.2*w.2)
def weight (v : Mass) := v.1 + v.2
def posterior (v : Mass) := v.2 / weight v

def branchRisk (k : Kernel n) (t : Tick) (o : Fin n) : Next → ℝ
  | none => bayes (first k t o)
  | some u => ∑ j, bayes (step (first k t o) (k u j))
def branchEnergy (k : Kernel n) (t : Tick) (o : Fin n) : Next → ℝ
  | none => 0
  | some u => weight (first k t o) * bill u

def charge (k : Kernel n) (p : ℝ) (t : Tick) (o : Fin n) (a : Next) :=
  branchRisk k t o a + p*branchEnergy k t o a

/-- Sum the unnormalized leaf losses of an arbitrary decoder. -/
def decoded (k : Kernel n) (t : Tick) (o : Fin n) (d : Option (Fin n) → Answer) :
    Next → ℝ
  | none => loss (first k t o) (d none)
  | some u => ∑ j, loss (step (first k t o) (k u j)) (d (some j))

theorem decoder_bound (k : Kernel n) (t : Tick) (o : Fin n) (a : Next)
    (d : Option (Fin n) → Answer) : branchRisk k t o a ≤ decoded k t o d a := by
  cases a with
  | none => exact decision_lower _ _
  | some u => exact sum_le_sum fun j _ => decision_lower _ _

theorem decoder_attain (k : Kernel n) (t : Tick) (o : Fin n) (a : Next) :
    ∃ d, decoded k t o d a = branchRisk k t o a := by
  cases a with
  | none => exact ⟨fun _ => decideAt (first k t o),decision_tight _⟩
  | some u =>
    let d : Option (Fin n) → Answer := fun j => match j with
      | none => .defer
      | some i => decideAt (step (first k t o) (k u i))
    exact ⟨d,sum_congr rfl fun j _ => decision_tight _⟩

/-- Terminal decisions already minimized. A fixed word still permits
    any report-dependent stopping rule. -/
inductive Tree (n : ℕ) where
  | stop
  | start (t : Tick) (a : Fin n → Next)

def legal : Tree n → Prop
  | .stop => True
  | .start t a => ∀ o u, a o = some u → fits t u

def fixed : Tree n → Prop
  | .stop => True
  | .start _ a => ∃ u : Tick, ∀ o, a o = none ∨ a o = some u

def risk (k : Kernel n) : Tree n → ℝ
  | .stop => 1/3
  | .start t a => ∑ o, branchRisk k t o (a o)

def energy (k : Kernel n) : Tree n → ℝ
  | .stop => 0
  | .start t a => bill t + ∑ o, branchEnergy k t o (a o)

def value (k : Kernel n) (p : ℝ) (T : Tree n) := risk k T + p*energy k T

theorem value_start (k : Kernel n) (p : ℝ) (t : Tick) (a : Fin n → Next) :
    value k p (.start t a) = p*bill t + ∑ o, charge k p t o (a o) := by
  unfold value
  rw [risk,energy,mul_add,mul_sum]
  simp only [charge,sum_add_distrib]
  ring

theorem no_read_floor (a : Answer) : (1:ℝ)/3 ≤ loss (1/2,1/2) a := by
  cases a <;> norm_num [loss]

end Grade
#print axioms Grade.timing
#print axioms Grade.decision_lower
#print axioms Grade.decision_tight
#print axioms Grade.decoder_bound
#print axioms Grade.decoder_attain
#print axioms Grade.value_start
#print axioms Grade.no_read_floor
