import Record
namespace Patch
open Finset

/-- p is the desired parity branch. The old score depends only on s. -/
def quarter (s : Bool) : ℕ := if s then 3 else 1
def truth (p s a b live : Bool) :=
  if live && ((a ^^ b) == p) then !s else s
def output (h : Bool → Bool) (s a b live : Bool) :=
  if live && h (a ^^ b) then !s else s

def branch (p : Bool) (h : Bool → Bool) := h p=true ∧ h (!p)=false

def line (p s fixed live row : Bool) :=
  (([false,true] : List Bool).map fun moving =>
    if row then truth p s fixed moving live else truth p s moving fixed live)

def positives (x : List Bool) := (x.filter id).length
def hits (s : Bool) (x : List Bool) := (x.filter (· == s)).length

/-- All row/column totals, even conditional on unchanged/sensitive subpopulation. -/
theorem visible_lines : ∀ p q s fixed live row : Bool,
    positives (line p s fixed live row) = positives (line q s fixed live row) ∧
    hits s (line p s fixed live row) = hits s (line q s fixed live row) := by
  decide +kernel

theorem calibrated : ∀ p s fixed row : Bool,
    positives (line p s fixed false row ++ line p s fixed true row) = quarter s ∧
    hits s (line p s fixed false row ++ line p s fixed true row) = 3 := by
  decide +kernel

theorem old_rule : ∀ s a b live : Bool, output (fun _ => false) s a b live = s := by
  decide +kernel

theorem no_damage (p : Bool) (h : Bool → Bool) :
    (∀ s a b live, truth p s a b live=s → output h s a b live=s) ↔ h (!p)=false := by
  constructor
  · intro old
    have g := old false false (!p) true (by cases p <;> rfl)
    cases p <;> simpa [output] using g
  · intro ok s a b live e
    by_cases z : (a ^^ b) = p
    · cases live
      · rfl
      · simp [truth,z] at e
    · have ne : (a ^^ b) = !p := by
        cases a <;> cases b <;> cases p <;> simp_all
      simp [output,ne,ok]

theorem correction (p : Bool) (h : Bool → Bool) :
    (∀ s a b live, output h s a b live=truth p s a b live) ↔ branch p h := by
  constructor
  · intro exactAll
    have m := exactAll false false p true
    exact ⟨by simpa [output,truth] using m,
      (no_damage p h).mp (fun s a b l g => (exactAll s a b l).trans g)⟩
  · rintro ⟨on,off⟩ s a b l
    by_cases g : (a ^^ b) = p
    · simp [output,truth,g,on]
    · have ne : (a ^^ b) = !p := by
        cases a <;> cases b <;> cases p <;> simp_all
      simp [output,truth,ne,off]

theorem opposite (p : Bool) (h : Bool → Bool) :
    ¬(branch p h ∧ branch (!p) h) := by
  rintro ⟨a,b⟩
  exact Bool.false_ne_true (a.2.symm.trans b.1)

#print axioms visible_lines
#print axioms calibrated
#print axioms old_rule
#print axioms no_damage
#print axioms correction
#print axioms opposite
end Patch
