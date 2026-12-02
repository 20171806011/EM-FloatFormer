import Std

/-!
A row is an entire binary trajectory of a physical acquisition lineage. Inspecting
one row reveals all its scored ages under the independent-truth audit specified
by the model. All row comparisons here are executable on a finite age grid.
-/

namespace M8Audit

abbrev Panel (S T : Nat) := Fin S → Fin T → Bool

/-- Exactly one unit is charged when at least one entry of a row differs. -/
def rowCost {T : Nat} (left right : Fin T → Bool) : Nat :=
  if ∀ j, left j = right j then 0 else 1

def rowDist {S T : Nat} (x y : Panel S T) : Nat :=
  ((List.finRange S).map fun i => rowCost (x i) (y i)).sum

def agrees {S T : Nat} (a : Fin S → Bool) (x g : Panel S T) : Prop :=
  ∀ i, a i = true → ∀ j, x i j = g i j

/-- `g` outside the audited mask has no effect on the patch. -/
def patch {S T : Nat} (a : Fin S → Bool) (g y : Panel S T) : Panel S T :=
  fun i => if a i then g i else y i

/-- This counts exactly the audited lineages on which the proxy was wrong. -/
def spent {S T : Nat} (a : Fin S → Bool) (g y : Panel S T) : Nat :=
  ((List.finRange S).map fun i => if a i then rowCost (g i) (y i) else 0).sum

theorem distance_split {S T : Nat} {a : Fin S → Bool} {x g y : Panel S T}
    (h : agrees a x g) :
    rowDist x y = spent a g y + rowDist x (patch a g y) := by
  have splitRow (i : Fin S) :
      rowCost (x i) (y i) =
        (if a i then rowCost (g i) (y i) else 0) + rowCost (x i) (patch a g y i) := by
    cases ha : a i with
    | false => simp [patch, ha]
    | true =>
      have hx : x i = g i := funext (h i ha)
      simp [patch, ha, hx, rowCost]
  unfold rowDist spent
  generalize List.finRange S = rows
  induction rows with
  | nil => rfl
  | cons i rows ih =>
    simp only [List.map_cons, List.sum_cons]
    have hi := splitRow i
    omega

/-- The audit-refined distance ball, including consistency and overspend. -/
theorem audit_budget_iff {S T : Nat} (a : Fin S → Bool) (x g y : Panel S T) (k : Nat) :
    (agrees a x g ∧ rowDist x y ≤ k) ↔
    (agrees a x g ∧ spent a g y ≤ k ∧ rowDist x (patch a g y) ≤ k - spent a g y) := by
  constructor
  · rintro ⟨ha, hd⟩
    have he := distance_split (y := y) ha
    exact ⟨ha, by omega, by omega⟩
  · rintro ⟨ha, hs, hr⟩
    have he := distance_split (y := y) ha
    exact ⟨ha, by omega⟩

/-- Whenever the audited data fit the budget, the patched proxy itself is a witness. -/
theorem audit_consistent_iff {S T : Nat} (a : Fin S → Bool) (g y : Panel S T) (k : Nat) :
    (∃ x, agrees a x g ∧ rowDist x y ≤ k) ↔ spent a g y ≤ k := by
  constructor
  · rintro ⟨x, hx⟩
    exact ((audit_budget_iff a x g y k).mp hx).2.1
  · intro hs
    have ha : agrees a (patch a g y) g := by
      intro i hi j
      simp [patch, hi]
    refine ⟨patch a g y, (audit_budget_iff a _ g y k).mpr ⟨ha, hs, ?_⟩⟩
    have hzero (rows : List (Fin S)) :
        (rows.map fun i => rowCost (patch a g y i) (patch a g y i)).sum = 0 := by
      induction rows with
      | nil => rfl
      | cons i rows ih =>
        simp only [List.map_cons, List.sum_cons, ih, Nat.add_zero]
        simp [rowCost]
    simp [rowDist, hzero]

#print axioms distance_split
#print axioms audit_budget_iff
#print axioms audit_consistent_iff

end M8Audit
