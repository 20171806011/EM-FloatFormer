import Std

namespace AuditCut

inductive Walk {V : Type} (adj : V → V → Prop) : V → V → Prop
  | stay (v) : Walk adj v v
  | step {a b c} : Walk adj a b → adj b c → Walk adj a c

inductive SplitEdge {C V : Type}
    (inner : V → V → Prop) (attach : C → V → Prop) : Sum C V → Sum C V → Prop
  | internal {a b} : inner a b → SplitEdge inner attach (.inr a) (.inr b)
  | outOfTerminal {c v} : attach c v → SplitEdge inner attach (.inl c) (.inr v)
  | intoTerminal {c v} : attach c v → SplitEdge inner attach (.inr v) (.inl c)

theorem lift_inner {C V : Type} {inner : V → V → Prop} {attach : C → V → Prop}
    {a b : V} (p : Walk inner a b) :
    Walk (SplitEdge inner attach) (.inr a) (.inr b) := by
  induction p with
  | stay => exact .stay _
  | step _ e ih => exact .step ih (.internal e)

theorem walk_append {V : Type} {adj : V → V → Prop} {a b c : V}
    (p : Walk adj a b) (q : Walk adj b c) : Walk adj a c := by
  induction q with
  | stay => exact p
  | step _ e ih => exact .step ih e

def FromColor {C V : Type} (attach : C → V → Prop) (inner : V → V → Prop)
    (start : C) (dest : Sum C V) : Prop :=
  match dest with
    | .inl c => start = c
    | .inr v => ∃ j, attach start j ∧ Walk inner j v

theorem status_preserved_along_split_walk {C V : Type}
    {inner : V → V → Prop} {attach : C → V → Prop}
    (h : ∀ (a b : C) (u v : V), attach a u → attach b v → Walk inner u v → a = b)
    {a : C} {y z : Sum C V} (p : Walk (SplitEdge inner attach) y z)
    (initial : FromColor attach inner a y) : FromColor attach inner a z := by
  induction p with
  | stay => exact initial
  | step w e ih =>
    cases e with
    | internal ee =>
      obtain ⟨j, hj, hp⟩ : ∃ j, attach a j ∧ Walk inner j _ := ih
      exact ⟨j, hj, .step hp ee⟩
    | outOfTerminal e =>
      have hprev := ih
      change a = _ at hprev
      subst a
      exact ⟨_, e, .stay _⟩
    | intoTerminal e =>
      obtain ⟨j, hj, hp⟩ : ∃ j, attach a j ∧ Walk inner j _ := ih
      exact h a _ j _ hj e hp

theorem no_cross_color_walk {C V : Type}
    {inner : V → V → Prop} {attach : C → V → Prop}
    (h : ∀ (a b : C) (u v : V), attach a u → attach b v → Walk inner u v → a = b)
    {a : C} {z : Sum C V} (p : Walk (SplitEdge inner attach) (.inl a) z) :
    FromColor attach inner a z :=
  status_preserved_along_split_walk h p rfl

theorem terminal_separation_iff {C V : Type}
    (inner : V → V → Prop) (attach : C → V → Prop) :
    (∀ (a b : C), Walk (SplitEdge inner attach) (.inl a) (.inl b) → a=b) ↔
    (∀ (a b : C) (u v : V), attach a u → attach b v → Walk inner u v → a=b) := by
  constructor
  · intro h a b u v hu hv p
    have pu : Walk (SplitEdge inner attach) (.inl a) (.inr u) :=
      .step (.stay _) (.outOfTerminal hu)
    have pv : Walk (SplitEdge inner attach) (.inl a) (.inr v) :=
      walk_append pu (lift_inner p)
    exact h a b (.step pv (.intoTerminal hv))
  · intro h a b p
    exact no_cross_color_walk h p

structure Column where
  color : Nat
  targetAudit : Nat
  otherAudit : Nat

inductive Choice where
  | keep | target | other | both
  deriving DecidableEq

def choiceCost (x : Column) : Choice → Nat
  | .keep => 0
  | .target => x.targetAudit
  | .other => x.otherAudit
  | .both => x.targetAudit + x.otherAudit

def pathMin (x : Column) : Nat := min x.targetAudit x.otherAudit

def colorCost (c : Nat) (x : Column) : Nat :=
  if x.color = c then 0 else pathMin x

def keepColor (c : Nat) (x : Column) : Choice :=
  if x.color = c then .keep
  else if x.targetAudit ≤ x.otherAudit then .target else .other

theorem keepColor_feasible (c : Nat) (x : Column) (h : keepColor c x = .keep) :
    x.color = c := by
  unfold keepColor at h
  split at h
  · assumption
  · split at h <;> contradiction

theorem keepColor_cost (c : Nat) (x : Column) :
    choiceCost x (keepColor c x) = colorCost c x := by
  unfold keepColor colorCost
  by_cases h : x.color = c
  · simp [h, choiceCost]
  · simp [h]
    by_cases hp : x.targetAudit ≤ x.otherAudit
    · simp [hp, choiceCost, pathMin, Nat.min_eq_left hp]
    · have hp' : x.otherAudit ≤ x.targetAudit := by omega
      simp [hp, choiceCost, pathMin, Nat.min_eq_right hp']

theorem each_compatible_choice_cost (c : Nat) (x : Column) (op : Choice)
    (h : op = .keep → x.color = c) : colorCost c x ≤ choiceCost x op := by
  by_cases hc : x.color = c
  · simp [colorCost, hc]
  · cases op with
    | keep => exact (hc (h rfl)).elim
    | target => simp [colorCost, hc, pathMin, choiceCost, Nat.min_le_left]
    | other => simp [colorCost, hc, pathMin, choiceCost, Nat.min_le_right]
    | both =>
      simp [colorCost, hc, choiceCost]
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)

def paid (xs : List (Column × Choice)) : Nat :=
  match xs with
  | [] => 0
  | (x, op) :: ys => choiceCost x op + paid ys

def totalColorCost (c : Nat) (xs : List Column) : Nat :=
  match xs with
  | [] => 0
  | x :: ys => colorCost c x + totalColorCost c ys

theorem plan_matching_color_lower (c : Nat) (plan : List (Column × Choice))
    (h : ∀ x op, (x,op) ∈ plan → op = .keep → x.color = c) :
    totalColorCost c (plan.map Prod.fst) ≤ paid plan := by
  induction plan with
  | nil => exact Nat.le_refl 0
  | cons head tail ih =>
    obtain ⟨x,op⟩ := head
    have one := each_compatible_choice_cost c x op
      (fun hh => h x op (by simp) hh)
    have rest := ih (fun y q hy hh => h y q (by simp [hy]) hh)
    simp only [List.map_cons, totalColorCost, paid]
    exact Nat.add_le_add one rest

theorem color_attains (c : Nat) (xs : List Column) :
    paid (xs.map fun x => (x,keepColor c x)) = totalColorCost c xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, paid, totalColorCost, keepColor_cost, ih]

def totalWeight (xs : List Column) : Nat :=
  match xs with
  | [] => 0
  | x::ys => pathMin x + totalWeight ys

def keptWeight (c : Nat) (xs : List Column) : Nat :=
  match xs with
  | [] => 0
  | x::ys => (if x.color = c then pathMin x else 0) + keptWeight c ys

theorem total_minus_kept (c : Nat) (xs : List Column) :
    totalColorCost c xs + keptWeight c xs = totalWeight xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hh : x.color = c <;>
      simp [totalColorCost, keptWeight, totalWeight, colorCost, hh] <;> omega

structure FlowTerm where
  targetRow : Bool
  olderInside : Bool
  laterInside : Bool
  mass : Int

def componentNew (xs : List FlowTerm) : Int :=
  match xs with
  | [] => 0
  | x::ys => (if x.laterInside then x.mass else 0) + componentNew ys

def componentOld (xs : List FlowTerm) : Int :=
  match xs with
  | [] => 0
  | x::ys => (if x.olderInside && !x.targetRow then x.mass else 0) + componentOld ys

def componentTarget (xs : List FlowTerm) : Int :=
  match xs with
  | [] => 0
  | x::ys => (if x.laterInside && x.targetRow then x.mass else 0) + componentTarget ys

/-- Row/column balances of each split component recover the target
    truth mass attached to its color, without knowing the internal cells. -/
theorem component_balance (xs : List FlowTerm)
    (h : ∀ x ∈ xs, x.targetRow = false → x.olderInside = x.laterInside) :
    componentNew xs - componentOld xs = componentTarget xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hrest := ih (fun y hy => h y (by simp [hy]))
    have hhead := h x (by simp)
    cases ht : x.targetRow
    · have hside := hhead ht
      simp only [componentNew, componentOld, componentTarget, ht, hside]
      cases hn : x.laterInside <;> simp [hn] <;> omega
    · simp [componentNew, componentOld, componentTarget, ht]
      omega

theorem distinct_brier_coefficients (p q q' : Int)
    (h : 2*(q-p) = 2*(q'-p)) : q=q' := by
  omega

theorem brier_truth_slope (p q s : Int) :
    ((s-p)*(s-p)-(s-q)*(s-q)) -
      (p*p-q*q) = 2*s*(q-p) := by
  have shift (a b : Int) : a*(b*2) = 2*(a*b) := by
    rw [← Int.mul_assoc]
    exact Int.mul_comm _ _
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simp only [shift]
  omega

#print axioms lift_inner
#print axioms walk_append
#print axioms status_preserved_along_split_walk
#print axioms no_cross_color_walk
#print axioms terminal_separation_iff
#print axioms keepColor_feasible
#print axioms keepColor_cost
#print axioms each_compatible_choice_cost
#print axioms plan_matching_color_lower
#print axioms color_attains
#print axioms total_minus_kept
#print axioms component_balance
#print axioms distinct_brier_coefficients
#print axioms brier_truth_slope

end AuditCut

