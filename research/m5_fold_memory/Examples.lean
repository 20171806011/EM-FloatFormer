import Std

/-! Concrete fold tables. A row is the initial (observable) branch.
The other coordinate t in [0,1) is unknown at encoding time. A label
selects one column for the *whole* cell. Gap 1 asks for distinct integer
offsets; gap 2 asks for a vacant integer interval between sheets. -/

namespace M5.Examples

abbrev Action := Fin 2

/-- Constructive exhaustive quantification over finite lookup tables.
Both alternatives return kernel proof terms; no compiled-code oracle. -/
private def allMaps (m : Nat) : (n : Nat) →
    (P : (Fin n → Fin m) → Prop) → (∀ f, Decidable (P f)) →
    Decidable (∀ f, P f)
  | 0, P, d =>
    match d (fun i => Fin.elim0 i) with
    | isTrue h => isTrue fun f => by
        have he : f = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
        exact he ▸ h
    | isFalse h => isFalse fun all => h (all _)
  | n+1, P, d =>
    letI sub (b : Fin m) : Decidable (∀ g, P (Fin.cases b g)) :=
      allMaps m n (fun g => P (Fin.cases b g)) (fun g => d _)
    if h : ∀ b g, P (Fin.cases b g) then
      isTrue fun f => by
        have he : Fin.cases (motive := fun _ => Fin m) (f 0) (fun i => f i.succ) = f := by
          funext i
          refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
        exact he ▸ h (f 0) (fun i => f i.succ)
    else isFalse fun all => h (fun _ _ => all _)

local instance {n m : Nat} {P : (Fin n → Fin m) → Prop} [d : ∀ f, Decidable (P f)] :
    Decidable (∀ f, P f) := allMaps m n P d

def CellOK {n k : Nat} (table : Fin n → Action → Nat) (gap : Nat)
    (label : Fin n → Fin k) (read : Fin k → Action) : Prop :=
  ∀ x y, x ≠ y → label x = label y →
    let a := read (label x)
    table x a + gap ≤ table y a ∨ table y a + gap ≤ table x a

local instance {n k : Nat} (table : Fin n → Action → Nat) (gap : Nat)
    (label : Fin n → Fin k) (read : Fin k → Action) :
    Decidable (CellOK table gap label read) := by unfold CellOK; infer_instance

/-- Rows (0,0), (0,1), (1,0). -/
def corner : Fin 3 → Action → Nat
  | 0, _ => 0
  | 1, a => if a = 1 then 1 else 0
  | 2, a => if a = 0 then 1 else 0

theorem corner_pairs_separated :
    ∀ x y, x ≠ y → corner x 0 ≠ corner y 0 ∨ corner x 1 ≠ corner y 1 := by decide

theorem corner_exact_two :
    CellOK corner 1 (fun x => if x = 2 then 1 else (0 : Fin 2))
      (fun _ => 1) := by decide

theorem corner_exact_no_one :
    ∀ (e : Fin 3 → Fin 1) (a : Fin 1 → Action), ¬CellOK corner 1 e a := by decide

theorem corner_robust_three :
    CellOK corner 2 id (fun _ => 0) := by decide

theorem corner_robust_no_two :
    ∀ (e : Fin 3 → Fin 2) (a : Fin 2 → Action), ¬CellOK corner 2 e a := by decide

/-- Rows (0,0), (0,1), (0,2), (1,0), (2,0). -/
def cross : Fin 5 → Action → Nat
  | 0, _ => 0
  | 1, a => if a = 1 then 1 else 0
  | 2, a => if a = 1 then 2 else 0
  | 3, a => if a = 0 then 1 else 0
  | 4, a => if a = 0 then 2 else 0

theorem cross_pairs_separated :
    ∀ x y, x ≠ y → cross x 0 ≠ cross y 0 ∨ cross x 1 ≠ cross y 1 := by decide

theorem cross_exact_two :
    CellOK cross 1 (fun x => if x.val ≤ 2 then (0 : Fin 2) else 1)
      (fun m => if m = 0 then 1 else 0) := by decide

theorem cross_exact_no_one :
    ∀ (e : Fin 5 → Fin 1) (a : Fin 1 → Action), ¬CellOK cross 1 e a := by decide

theorem cross_robust_three :
    CellOK cross 2 (fun x => (([0,1,0,2,1] : List (Fin 3)).get x))
      (fun m => if m = 0 then 1 else 0) := by decide

theorem cross_robust_no_two :
    ∀ (e : Fin 5 → Fin 2) (a : Fin 2 → Action), ¬CellOK cross 2 e a := by decide

theorem cross_fixed_exact_three :
    ∀ a, CellOK cross 1
      (fun x => if a = 0 then (([0,1,2,0,0] : List (Fin 3)).get x)
                else (([0,0,0,1,2] : List (Fin 3)).get x)) (fun _ => a) := by decide

theorem cross_fixed_exact_no_two :
    ∀ (a : Action) (e : Fin 5 → Fin 2), ¬CellOK cross 1 e (fun _ => a) := by decide

theorem cross_fixed_robust_four :
    ∀ a, CellOK cross 2
      (fun x => if a = 0 then (([0,1,2,3,0] : List (Fin 4)).get x)
                else (([0,3,0,1,2] : List (Fin 4)).get x)) (fun _ => a) := by decide

theorem cross_fixed_robust_no_three :
    ∀ (a : Action) (e : Fin 5 → Fin 3), ¬CellOK cross 2 e (fun _ => a) := by decide

/-- All four possible binary rows; each tolerant cell must be a singleton. -/
def square (x : Fin 4) (a : Action) : Nat :=
  if a = 0 then x.val / 2 else x.val % 2

theorem square_exact_two :
    CellOK square 1 (fun x => (⟨x.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))
      (fun _ => 0) := by decide

theorem square_exact_no_one :
    ∀ (e : Fin 4 → Fin 1) (a : Fin 1 → Action), ¬CellOK square 1 e a := by decide

theorem square_robust_four :
    CellOK square 2 id (fun _ => 0) := by decide

theorem square_robust_no_three :
    ∀ (e : Fin 4 → Fin 3) (a : Fin 3 → Action), ¬CellOK square 2 e a := by decide

/-- Two different coordinates can each have a triple collision in a
simple two-column table only with at least five rows. Here a simple table
means that no coordinate pair occurs twice. Padding a smaller table by
fresh pairs reduces it to this four-row obstruction. -/
def hasTriple (p : Fin 4 → Fin 2) : Prop :=
  ((p 0 = 1 ∧ p 1 = 1 ∧ p 2 = 1) ∨ (p 0 = 1 ∧ p 1 = 1 ∧ p 3 = 1) ∨
   (p 0 = 1 ∧ p 2 = 1 ∧ p 3 = 1) ∨ (p 1 = 1 ∧ p 2 = 1 ∧ p 3 = 1))

def meetsTwice (p q : Fin 4 → Fin 2) : Prop :=
  ∃ i : Fin 4, ∃ j : Fin 4, i ≠ j ∧ p i = 1 ∧ q i = 1 ∧ p j = 1 ∧ q j = 1

theorem twoTriplesMeet :
    ∀ (p q : Fin 4 → Fin 2), hasTriple p → hasTriple q → meetsTwice p q := by
  intro p q hp hq
  unfold hasTriple at hp hq
  rcases hp with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    rcases hq with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    first
    | exact ⟨0, 1, by decide, by assumption, by assumption, by assumption, by assumption⟩
    | exact ⟨0, 2, by decide, by assumption, by assumption, by assumption, by assumption⟩
    | exact ⟨0, 3, by decide, by assumption, by assumption, by assumption, by assumption⟩
    | exact ⟨1, 2, by decide, by assumption, by assumption, by assumption, by assumption⟩
    | exact ⟨1, 3, by decide, by assumption, by assumption, by assumption, by assumption⟩
    | exact ⟨2, 3, by decide, by assumption, by assumption, by assumption, by assumption⟩

theorem four_rows_obstruction (table : Fin 4 → Action → Nat)
    (simple : ∀ i j, table i 0 = table j 0 → table i 1 = table j 1 → i = j)
    (left right : Nat)
    (hleft : hasTriple (fun x => if table x 0 = left then 1 else 0))
    (hright : hasTriple (fun x => if table x 1 = right then 1 else 0)) : False := by
  obtain ⟨i, j, ne, il, ir, jl, jr⟩ := twoTriplesMeet _ _ hleft hright
  have atLeft (x : Fin 4) (h : (if table x 0 = left then (1 : Fin 2) else 0) = 1) :
      table x 0 = left := by split at h <;> simp_all
  have atRight (x : Fin 4) (h : (if table x 1 = right then (1 : Fin 2) else 0) = 1) :
      table x 1 = right := by split at h <;> simp_all
  exact ne (simple i j ((atLeft i il).trans (atLeft j jl).symm)
                       ((atRight i ir).trans (atRight j jr).symm))

/-- An unused message can be added without affecting the protocol. -/
theorem pad {n k l : Nat} {table : Fin n → Action → Nat} {gap : Nat}
    (hle : k ≤ l) (label : Fin n → Fin k) (read : Fin k → Action)
    (h : CellOK table gap label read) :
    ∃ (label' : Fin n → Fin l) (read' : Fin l → Action), CellOK table gap label' read' := by
  let label' (x : Fin n) : Fin l := (label x).castLE hle
  let read' (i : Fin l) : Action := if hi : i.val < k then read ⟨i.val, hi⟩ else 0
  refine ⟨label', read', ?_⟩
  intro x y hxy hmsg
  have heq : label x = label y := Fin.ext (congrArg (fun m : Fin l => m.val) hmsg)
  simpa [read', label', (label x).isLt] using h x y hxy heq

#print axioms corner_pairs_separated
#print axioms corner_exact_two
#print axioms corner_exact_no_one
#print axioms corner_robust_three
#print axioms corner_robust_no_two
#print axioms cross_pairs_separated
#print axioms cross_exact_two
#print axioms cross_exact_no_one
#print axioms cross_robust_three
#print axioms cross_robust_no_two
#print axioms cross_fixed_exact_three
#print axioms cross_fixed_exact_no_two
#print axioms cross_fixed_robust_four
#print axioms cross_fixed_robust_no_three
#print axioms square_exact_two
#print axioms square_exact_no_one
#print axioms square_robust_four
#print axioms square_robust_no_three
#print axioms twoTriplesMeet
#print axioms four_rows_obstruction
#print axioms pad

end M5.Examples
