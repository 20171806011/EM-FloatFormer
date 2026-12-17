import Lean

namespace Panel

def mass {α : Type} (xs : List (Nat × α)) (p : α → Bool) : Nat :=
  (xs.map (fun r => if p r.2 then r.1 else 0)).sum

theorem mass_mono {α : Type} (xs : List (Nat × α)) (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) : mass xs p ≤ mass xs q := by
  induction xs with
  | nil => simp [mass]
  | cons r rs ih =>
    simp only [mass, List.map_cons, List.sum_cons] at *
    cases hp : p r.2 with
    | false => simp [hp]; split <;> omega
    | true => simp [hp, h _ hp]; omega

theorem old_event_contained {n : Nat}
    (xs : List (Nat × (Fin n → Bool))) (old new : Fin n → Bool)
    (i : Fin n) (flip : old i ≠ new i) : by
    classical
    exact mass xs (fun y => decide (y = old)) ≤ mass xs (fun y => decide (y i ≠ new i)) := by
  classical
  apply mass_mono
  intro y hy
  have heq : y = old := of_decide_eq_true hy
  subst y
  exact decide_eq_true flip

-- On any changed coordinate, the old joint event is contained in
-- "the new coordinate is wrong". This certificate is independent of n.
theorem changed_row_half (old new total wrong : Nat)
    (sub : old ≤ wrong) (majority : 2 * wrong ≤ total) :
    2 * old ≤ total ∧ 2 * old ≤ 2 * new + total := by omega

-- margin is the signed excess of the selected new coordinate (in count units).
theorem changed_row_margin (old new total wrong margin : Nat)
    (sub : old ≤ wrong) (gap : 2 * wrong + margin ≤ total) :
    2 * old + margin ≤ total ∧ 2 * old + margin ≤ 2 * new + total := by omega

theorem unchanged_row_zero (old new : Nat) (same : old = new) :
    2 * old ≤ 2 * new := by omega

-- Numerators are joint masses of (observation, correctness).
-- Common units permit arbitrary unequal observation weights.
structure Row where
  before : Nat
  after : Nat
  total : Nat

theorem finite_aggregate (rows : List Row)
    (bound : ∀ r ∈ rows, 2 * r.before ≤ 2 * r.after + r.total) :
    2 * (rows.map Row.before).sum ≤ 2 * (rows.map Row.after).sum +
      (rows.map Row.total).sum := by
  induction rows with
  | nil => simp
  | cons r rest ih =>
    have hr := bound r (by simp)
    have ht := ih (by
      intro a ha
      exact bound a (by simp [ha]))
    simp only [List.map_cons, List.sum_cons]
    omega

structure W where
  a : Int -- 00
  b : Int -- 10
  c : Int -- 01
  d : Int -- 11

def total (w : W) := w.a + w.b + w.c + w.d
def swap (w : W) : W := ⟨w.a,w.c,w.b,w.d⟩
def add (p q : W) : W := ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d⟩
def x (w : W) := w.b + w.d
def y (w : W) := w.c + w.d
def h00 (w : W) := (total w - x w) + (total w - y w)
def h10 (w : W) := x w + (total w - y w)
def h01 (w : W) := (total w - x w) + y w
def exampleA (m t : Int) : W := ⟨m-t,3*t,0,m-2*t⟩
def exampleB (m t : Int) : W := swap (exampleA m t)

theorem example_valid (m t : Int) (ht : 0 < t) (hm : 4*t < m) :
    let a := exampleA m t
    let b := exampleB m t
    0 ≤ a.a ∧ 0 ≤ a.b ∧ 0 ≤ a.c ∧ 0 ≤ a.d ∧
    0 ≤ b.a ∧ 0 ≤ b.b ∧ 0 ≤ b.c ∧ 0 ≤ b.d ∧
    total a = 2*m ∧ total b = 2*m := by
  simp only [exampleA,exampleB,swap,total]
  omega

theorem strict_modes (m t : Int) (ht : 0 < t) :
    let a := exampleA m t
    let b := exampleB m t
    let p := add a b
    2*x p < total p ∧ 2*y p < total p ∧
    total a < 2*x a ∧ 2*y a < total a ∧
    2*x b < total b ∧ total b < 2*y b := by
  simp only [exampleA,exampleB,swap,add,total,x,y]
  omega

-- The improvement also holds for *each* labeled question, not solely on average.
theorem each_bit_gain (m t : Int) :
    let a := exampleA m t
    let b := exampleB m t
    let p := add a b
    x a + (total b - x b) = (total p - x p) + 2*t ∧
    (total a - y a) + y b = (total p - y p) + 2*t := by
  simp only [exampleA,exampleB,swap,add,total,x,y]
  omega

theorem panel_scores (m t : Int) :
    let a := exampleA m t
    let b := exampleB m t
    let p := add a b
    total p = 4*m ∧ p.a = 2*m-2*t ∧ a.b+b.c = 6*t ∧
    p.a = a.b+b.c + (2*m-8*t) := by
  simp only [exampleA,exampleB,swap,add,total]
  omega

theorem joint_mode_unchanged (m t : Int) (ht : 0 < t) (hm : 4*t < m) :
    let a := exampleA m t
    let b := exampleB m t
    a.b < a.a ∧ a.c < a.a ∧ a.d < a.a ∧
    b.b < b.a ∧ b.c < b.a ∧ b.d < b.a := by
  simp only [exampleA,exampleB,swap]
  omega

-- Same per-coordinate posterior, opposite preferred action for panel loss.
theorem margins_hide_flip_sign :
    let a : W := ⟨4,2,0,4⟩
    let b : W := ⟨0,6,4,0⟩
    total a = total b ∧ x a = x b ∧ y a = y b ∧
    a.b < a.a ∧ b.a < b.b := by decide

-- Joint-objective chooser can include the old action unconditionally.
theorem retaining_old_cannot_hurt (old updated : Nat) :
    old ≤ max old updated := Nat.le_max_left old updated

#print axioms mass_mono
#print axioms old_event_contained
#print axioms changed_row_half
#print axioms changed_row_margin
#print axioms unchanged_row_zero
#print axioms finite_aggregate
#print axioms example_valid
#print axioms strict_modes
#print axioms each_bit_gain
#print axioms panel_scores
#print axioms joint_mode_unchanged
#print axioms margins_hide_flip_sign
#print axioms retaining_old_cannot_hurt

end Panel
