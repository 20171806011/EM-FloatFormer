import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Max
namespace Select
open Finset
variable {I U : Type} [DecidableEq I]

abbrev World (I : Type) := Bool × Finset I
abbrev Report (I : Type) := Bool × I
abbrev Physical (I : Type) := (I → Bool) × Finset I

/-- Every immutable certificate carries the same independently free bit.
Its pre-existing eligibility is a separate observer-supplied mask. -/
def sealedFile (x : World I) : Physical I := (fun _ => x.1,x.2)
def initialView (i : I) (a : Physical I) : World I := (a.1 i,a.2)

def active (x : World I) := x.2.Nonempty
def dropAt (x : World I) (i : I) : World I := (x.1,x.2.erase i)
def after (x : World I) (w : List I) : World I := (x.1,x.2 \ w.toFinset)

def honest (x : World I) (z : Report I) := z.1=x.1 ∧ z.2∈x.2

def audit (a : Physical I) (w : List I) (z : Report I) :=
  z.1=a.1 z.2 ∧ z.2∈a.2 ∧ z.2∉w.toFinset

omit [DecidableEq I] in
theorem observed (x : World I) (i : I) : initialView i (sealedFile x)=x := rfl

theorem valid_iff (x : World I) (w : List I) (z : Report I) :
    audit (sealedFile x) w z ↔ honest (after x w) z := by
  simp only [audit,sealedFile,honest,after,mem_sdiff]

theorem empty_word (x : World I) : after x []=x := by simp [after]

theorem after_append (x : World I) (u v : List I) :
    after x (u++v)=after (after x u) v := by
  refine Prod.ext rfl ?_
  ext i
  simp [after,and_assoc]

theorem after_one (x : World I) (i : I) : after x [i]=dropAt x i := by
  refine Prod.ext rfl ?_
  ext j
  simp [after,dropAt,and_comm]

theorem earlier {x : World I} {w : List I} (g : active (after x w)) : active x := by
  obtain ⟨i,p⟩ := g
  exact ⟨i,(mem_sdiff.mp p).1⟩

theorem earlier_one {x : World I} {i : I} (g : active (dropAt x i)) : active x :=
  earlier (w:=[i]) (by rwa [after_one])

structure Machine (I U : Type) where
  start : World I → U
  step : U → I → U
  read : U → Report I

variable (M : Machine I U)

def run (x : World I) (w : List I) : U := w.foldl M.step (M.start x)

def paid (d : U → U → ℕ) (h : ℕ) := ∀ u i, d u (M.step u i)≤h

def bounded (k : ℕ) := ∀ x w, w.length≤k → active (after x w) →
  honest (after x w) (M.read (run M x w))

def reusable := ∀ x w, active (after x w) → honest (after x w) (M.read (run M x w))

omit [DecidableEq I] in
theorem next_state (x : World I) (w : List I) (i : I) :
    run M x (w++[i])=M.step (run M x w) i := by rw [run,List.foldl_append];rfl

theorem any_cut (h : reusable M) (k : ℕ) : bounded M k := fun x w _ => h x w

theorem local_test :
    bounded M 1 ↔
      (∀ x, active x → honest x (M.read (M.start x))) ∧
      ∀ x i, active (dropAt x i) → honest (dropAt x i) (M.read (M.step (M.start x) i)) := by
  constructor
  · intro h
    constructor
    · intro x
      simpa [empty_word,run] using h x [] (by simp)
    · intro x i
      simpa [after_one,run] using h x [i] (by simp)
  · rintro ⟨a,b⟩ x (_|⟨i,_|⟨j,xs⟩⟩) len
    · simpa [empty_word,run] using a x
    · simpa [after_one,run] using b x i
    · simp at len

#print axioms observed
#print axioms valid_iff
#print axioms empty_word
#print axioms after_append
#print axioms after_one
#print axioms earlier
#print axioms earlier_one
#print axioms next_state
#print axioms any_cut
#print axioms local_test
end Select
