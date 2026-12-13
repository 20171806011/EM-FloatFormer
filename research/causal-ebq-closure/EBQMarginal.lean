import EBQOverlap
namespace EBQ

/-- Six exact types, four parity types. -/
abbrev Owner := Sum (Fin 6) (Bool × Bool)

def drift (odd : Bool) : Owner → Site → Bool
  | .inl _, _ => false
  | .inr (a,_), .z => a
  | .inr (_,b), .o => b
  | .inr (a,b), .t => (a ^^ b) ^^ odd

def swap (omitted : Site) : Owner → Owner
  | .inl n => .inl n
  | .inr (a,b) => match omitted with
    | .z => .inr (!a,b)
    | .o => .inr (a,!b)
    | .t => .inr (a,b)

def absent (i j : Site) : Site :=
  if i ≠ .z ∧ j ≠ .z then .z else if i ≠ .o ∧ j ≠ .o then .o else .t

theorem omit_pair (i j : Site) : i ≠ absent i j ∧ j ≠ absent i j := by
  cases i <;> cases j <;> decide

theorem swap_twice (k : Site) (h : Owner) : swap k (swap k h) = h := by
  rcases h with n|⟨a,b⟩
  · rfl
  · cases k <;> cases a <;> cases b <;> rfl

theorem drift_equal {k i : Site} (hki : i ≠ k) (h : Owner) :
    drift false h i = drift true (swap k h) i := by
  rcases h with n|⟨a,b⟩
  · rfl
  · cases k <;> cases i <;> cases a <;> cases b <;> first | rfl | contradiction

def complete (v : Site → Ans) : Bool :=
  decide (v .z ≠ .u ∧ v .o ≠ .u ∧ v .t ≠ .u)

def tripleSeal (odd : Bool) (h : Owner) (high : Bool)
    (v : Site → Ans) : Site → Bool × Bool := fun i =>
  bits (if high && complete v && drift odd h i then rot (v i) else v i)

theorem peek (a : Ans) : phase (bits a) = a := by cases a <;> rfl

theorem no_shortcut (odd : Bool) (h : Owner) (high : Bool) (v : Site → Ans)
    (gate : high = false ∨ complete v = false) (i : Site) :
    phase (tripleSeal odd h high v i) = v i := by
  unfold tripleSeal; rw [peek]
  rcases gate with g|g <;> simp [g]

theorem same_column {i k : Site} (hi : i ≠ k) (h : Owner) (high : Bool) (v : Site → Ans) :
    tripleSeal false h high v i = tripleSeal true (swap k h) high v i := by
  unfold tripleSeal; rw [drift_equal hi]

/-- One parent permutation matches two *entire* response columns.
It does not depend on the gain, phases, or erasures. -/
theorem paired_tables (i j : Site) :
    ∃ f : Owner → Owner, (∀ h, f (f h) = h) ∧
      ∀ h high v, tripleSeal false h high v i = tripleSeal true (f h) high v i ∧
                   tripleSeal false h high v j = tripleSeal true (f h) high v j := by
  exact ⟨swap (absent i j), swap_twice _, fun h g v =>
    ⟨same_column (omit_pair i j).1 h g v, same_column (omit_pair i j).2 h g v⟩⟩

end EBQ

#print axioms EBQ.omit_pair
#print axioms EBQ.swap_twice
#print axioms EBQ.drift_equal
#print axioms EBQ.peek
#print axioms EBQ.no_shortcut
#print axioms EBQ.same_column
#print axioms EBQ.paired_tables
