import Mathlib.Data.Fintype.Basic

/-! Guards for the observable action/receipt unrolling of a finite controller.
Only the label, not the raw origin or any latent variable, keys the update. -/
namespace FactorPolicy

variable {L A Y : Type} [DecidableEq A]

abbrev Hist (A Y : Type) := List (A × Y)

def edge (C : L → A) (U : L → Y → L)
    (p : Option L) (a : A) (y : Y) : Option L :=
  match p with
  | none => none
  | some l => if C l = a then some (U l y) else none

def walk (s : L) (C : ℕ → L → A) (U : ℕ → L → Y → L) :
    Hist A Y → Option L
  | [] => some s
  | (a,y)::u => edge (C u.length) (U u.length) (walk s C U u) a y

def legal (s : L) (C : ℕ → L → A) (U : ℕ → L → Y → L)
    (tag : Hist A Y → Option L) :=
  tag [] = some s ∧
    ∀ u a y, tag ((a,y)::u) = edge (C u.length) (U u.length) (tag u) a y

theorem actual_and_only (s : L) (C : ℕ → L → A) (U : ℕ → L → Y → L)
    (tag : Hist A Y → Option L) :
    legal s C U tag ↔ tag = walk s C U := by
  constructor
  · rintro ⟨h₀,h⟩
    funext u
    induction u with
    | nil => exact h₀
    | cons p u ih =>
      obtain ⟨a,y⟩ := p
      rw [h,walk,ih]
  rintro rfl
  exact ⟨rfl,fun _ _ _ => rfl⟩

def route (C : L → A) (p : Option L) : Option A :=
  p.map C

omit [DecidableEq A] in
theorem route_guards (C : L → A) (p : Option L) (d : Option A) :
    ((p = none → d = none) ∧ (∀ l, p = some l → d = some (C l))) ↔ d = route C p := by
  cases p <;> simp [route]

theorem edge_guards (C : L → A) (U : L → Y → L)
    (p : Option L) (a : A) (y : Y) (q : Option L) :
    ((q ≠ none ↔ route C p = some a) ∧
      (∀ l, p = some l → route C p = some a → q = some (U l y))) ↔
      q = edge C U p a y := by
  cases p with
  | none => cases q <;> simp [route,edge]
  | some l =>
    by_cases h : C l=a
    · cases q <;> simp [route,edge,h]
    cases q <;> simp [route,edge,h]

theorem same_tag_no_extra_history (s : L) (C : ℕ → L → A) (U : ℕ → L → Y → L)
    {u v : Hist A Y} (len : u.length=v.length) (q : walk s C U u=walk s C U v)
    (a : A) (y : Y) :
    walk s C U ((a,y)::u) = walk s C U ((a,y)::v) := by
  rw [walk,walk,len,q]

theorem cost_uses_actual_only {S : Type} (s : L) (C : ℕ → L → A) (U : ℕ → L → Y → L)
    (tag : Hist A Y → Option L) (h : legal s C U tag)
    (summed_cost : (Hist A Y → Option L) → S) :
    summed_cost tag = summed_cost (walk s C U) :=
  congrArg summed_cost ((actual_and_only s C U tag).mp h)

end FactorPolicy
