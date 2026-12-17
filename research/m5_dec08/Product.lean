import Std

/-!
Two queries, each with two candidate actions. At zero noise a selected
column must take distinct values on the entire message cell. The counter-
example saturates the elementary product upper bound while its graph of
pair obstructions is empty. Zero is a repeated physical return, not an
extra observation. No assumption of globally injective columns is made.

The Dec 02 baseline (commit 2d5cd0f, research/m5_fold_memory/README.md,
section 3; LateQueries.four_edges) already attains two versus four labels
using a query-prescribed column and a union of pair obstructions. Here
each query can choose either column on each message and no pair is
incompatible. This is a different restriction and a different lower bound.
-/
namespace M5.Product

abbrev Q := Fin 2
abbrev A := Fin 2

/-- A fixed encoder and one action at each (stored message, late query). -/
def Joint {X M Y : Type} (t : X → Q → A → Y) (e : X → M) (read : M → Q → A) : Prop :=
  ∀ x y, x ≠ y → e x = e y → ∀ q, t x q (read (e x) q) ≠ t y q (read (e x) q)

def Single {X M Y : Type} (t : X → Q → A → Y) (q : Q) (e : X → M) (read : M → A) : Prop :=
  ∀ x y, x ≠ y → e x=e y → t x q (read (e x)) ≠ t y q (read (e x))

/-- Concatenate the individual messages before the query is known.
For two binary single-query encoders this alphabet has four elements. -/
theorem product_upper {X M₀ M₁ Y : Type} (t : X → Q → A → Y)
    {e₀ : X → M₀} {e₁ : X → M₁} {a₀ : M₀ → A} {a₁ : M₁ → A}
    (h₀ : Single t 0 e₀ a₀) (h₁ : Single t 1 e₁ a₁) :
    Joint t (fun x => (e₀ x,e₁ x)) (fun m q => if q=0 then a₀ m.1 else a₁ m.2) := by
  intro x y diff same q
  by_cases zero : q=0
  · subst q; exact h₀ x y diff (congrArg Prod.fst same)
  · have nz : q.val ≠ 0 := fun hv => zero (Fin.ext hv)
    have one : q=1 := Fin.ext (by change q.val = 1; have := q.isLt; omega)
    subst q; exact h₁ x y diff (congrArg Prod.snd same)

/-- Four copies per quadrant. Quadrant numbering is 2*row+column. -/
def group (x : Fin 16) : Fin 4 := ⟨x.val/4,by have := x.isLt; omega⟩

def coordinate (g : Fin 4) (q : Q) : A :=
  if q=0 then ⟨g.val/2, by have := g.isLt; omega⟩ else ⟨g.val%2,by omega⟩

def history (g u : Fin 4) : Fin 16 := ⟨4*g.val+u.val,by have := g.isLt; have := u.isLt; omega⟩

theorem group_history : ∀ g u, group (history g u) = g := by decide

/-- A matching action returns a distinct positive ID; the other action
returns the same zero for every history in the other half. -/
def table (x : Fin 16) (q : Q) (a : A) : Nat :=
  if coordinate (group x) q = a then x.val+1 else 0

theorem two_individually (q : Q) :
    Single table q (fun x => coordinate (group x) q) id := by
  intro x y diff same
  simp [table,same]
  exact fun eq => diff (Fin.ext eq)

local instance {n : Nat} {P : Fin n → Prop} [DecidablePred P] : Decidable (∃ i, P i) :=
  decidable_of_iff (¬ ∀ i, ¬P i) (by classical simp)

theorem single_column_collision : ∀ q a, ∃ x y, x ≠ y ∧ table x q a = table y q a := by decide

theorem no_one_individually (q : Q) (e : Fin 16 → Fin 1) (a : Fin 1 → A) :
    ¬ Single table q e a := by
  intro h
  obtain ⟨x,y,diff,tie⟩ := single_column_collision q (a 0)
  have hx : e x=0 := Subsingleton.elim _ _
  have hy : e y=0 := Subsingleton.elim _ _
  have sep := h x y diff (hx.trans hy.symm)
  rw [hx] at sep
  exact sep tie

theorem pairs_compatible :
    ∀ x y, x ≠ y → ∀ q, ∃ a, table x q a ≠ table y q a := by decide

theorem four_together : Joint table group coordinate := by
  intro x y diff same q
  simp [table,same]
  exact fun eq => diff (Fin.ext eq)

/-- Pigeonhole certificates on 3 and 4 entries use kernel evaluation
only. The hard direction never enumerates the 3^16 possible encoders. -/
private def allMaps (m : Nat) : (n : Nat) → (P : (Fin n → Fin m) → Prop) →
    (∀ f, Decidable (P f)) → Decidable (∀ f, P f)
  | 0, P, d =>
    match d (fun i => Fin.elim0 i) with
    | isTrue h => isTrue fun f => by
        have eq : f = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
        exact eq ▸ h
    | isFalse h => isFalse fun all => h (all _)
  | n+1, P, d =>
    letI sub (b : Fin m) : Decidable (∀ g, P (Fin.cases b g)) :=
      allMaps m n (fun g => P (Fin.cases b g)) (fun g => d _)
    if h : ∀ b g, P (Fin.cases b g) then
      isTrue fun f => by
        have eq : Fin.cases (motive := fun _ => Fin m) (f 0) (fun i => f i.succ) = f := by
          funext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
        exact eq ▸ h (f 0) (fun i => f i.succ)
    else isFalse fun all => h (fun _ _ => all _)

local instance {m n : Nat} {P : (Fin n → Fin m) → Prop} [d : ∀ f, Decidable (P f)] :
    Decidable (∀ f, P f) := allMaps m n P d

theorem missed_quadrant :
    ∀ r : Fin 3 → Fin 4, ∃ g, ∀ m, r m ≠ g := by decide

theorem repeated_label :
    ∀ e : Fin 4 → Fin 3, ∃ u v, u ≠ v ∧ e u = e v := by decide

def planIndex (r : Q → A) : Fin 4 :=
  ⟨2*(r 0).val+(r 1).val,by have := (r 0).isLt; have := (r 1).isLt; omega⟩

theorem wrong_coordinate :
    ∀ (r : Q → A) (g : Fin 4), planIndex r ≠ g → ∃ q, coordinate g q ≠ r q := by decide

theorem no_three_together (e : Fin 16 → Fin 3) (act : Fin 3 → Q → A) :
    ¬ Joint table e act := by
  intro h
  obtain ⟨g,missing⟩ := missed_quadrant (fun m => planIndex (act m))
  obtain ⟨u,v,ne,shared⟩ := repeated_label (fun u => e (history g u))
  have diff : history g u ≠ history g v := by
    intro eq
    have eqv := congrArg Fin.val eq
    change 4*g.val+u.val=4*g.val+v.val at eqv
    exact ne (Fin.ext (by omega))
  obtain ⟨q,wrong⟩ := wrong_coordinate (act (e (history g u))) g (missing _)
  have conflict := h _ _ diff shared q
  exact conflict (by simp only [table,group_history,if_neg wrong])

/-- Freezing either action loses the binary separate-query solution. -/
theorem both_actions_essential (q : Q) (a : A) (e : Fin 16 → Fin 2) :
    ¬Single table q e (fun _ => a) := by
  intro ok
  have wrongGroup : ∀ (q : Q) (a : A), ∃ g, coordinate g q ≠ a := by decide
  obtain ⟨g,wrong⟩ := wrongGroup q a
  have repeatTwo : ∀ c : Fin 4 → Fin 2, ∃ u v, u ≠ v ∧ c u=c v := by decide
  obtain ⟨u,v,different,same⟩ := repeatTwo (fun i => e (history g i))
  have diff : history g u ≠ history g v := by
    intro eq
    have eqv := congrArg Fin.val eq
    change 4*g.val+u.val=4*g.val+v.val at eqv
    exact different (Fin.ext (by omega))
  exact ok _ _ diff same (by simp only [table, group_history, if_neg wrong])

/-- The same compatibility table applies to the integer-gap-2 stability
criterion on doubled starts, including the repeated zero. -/
theorem doubled_compatibility (u v : Nat) :
    (2*u+2 ≤ 2*v ∨ 2*v+2 ≤ 2*u) ↔ u ≠ v := by omega

#print axioms both_actions_essential
#print axioms doubled_compatibility
#print axioms product_upper
#print axioms group_history
#print axioms two_individually
#print axioms single_column_collision
#print axioms no_one_individually
#print axioms pairs_compatible
#print axioms four_together
#print axioms missed_quadrant
#print axioms repeated_label
#print axioms wrong_coordinate
#print axioms no_three_together
end M5.Product
