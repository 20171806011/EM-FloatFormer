import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace ScopedEvidence

def sign (x : Bool) : ℤ := if x then 1 else -1

theorem sign_not (x : Bool) : sign (!x) = -sign x := by cases x <;> rfl
theorem sign_nonzero (x : Bool) : sign x ≠ 0 := by cases x <;> decide

def Compatible {ι : Type} (p : ι → Option Bool) (x : ι → Bool) : Prop :=
  ∀ i b, p i = some b → x i = b

def Covered {ι : Type} (p : ι → Option Bool) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∃ b, p i = some b

def Read {ι : Type} (s : Finset ι) (anchor : Bool) (x : ι → Bool) : ℤ :=
  sign anchor * ∏ i ∈ s, sign (x i)

def Determined {ι : Type} (p : ι → Option Bool) (s : Finset ι) (anchor : Bool) : Prop :=
  ∀ x y, Compatible p x → Compatible p y → Read s anchor x = Read s anchor y

theorem completeDefault {ι : Type} (p : ι → Option Bool) :
    Compatible p (fun i => (p i).getD true) := by
  intro i b h
  simp [h]

theorem covered_gives_same {ι : Type} {p : ι → Option Bool} {s : Finset ι}
    (h : Covered p s) (anchor : Bool) : Determined p s anchor := by
  intro x y hx hy
  unfold Read
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  obtain ⟨b, hb⟩ := h i hi
  rw [hx i b hb, hy i b hb]

theorem compatible_flip_missing {ι : Type} [DecidableEq ι] {p : ι → Option Bool}
    {x : ι → Bool} (hx : Compatible p x) {j : ι} (h : p j = none) :
    Compatible p (Function.update x j (!x j)) := by
  intro i b hseen
  by_cases hij : i = j
  · subst i
    rw [h] at hseen
    contradiction
  · rw [Function.update_of_ne hij]
    exact hx i b hseen

theorem read_nonzero {ι : Type} (s : Finset ι) (anchor : Bool) (x : ι → Bool) :
    Read s anchor x ≠ 0 := by
  unfold Read
  exact mul_ne_zero (sign_nonzero anchor) (Finset.prod_ne_zero_iff.mpr
    (fun i _ => sign_nonzero (x i)))

theorem read_flip_in_support {ι : Type} [DecidableEq ι] {s : Finset ι}
    {j : ι} (h : j ∈ s) (anchor : Bool) (x : ι → Bool) :
    Read s anchor (Function.update x j (!x j)) = -Read s anchor x := by
  unfold Read
  have hrest :
      (∏ i ∈ s.erase j, sign (Function.update x j (!x j) i)) =
      ∏ i ∈ s.erase j, sign (x i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [← Finset.mul_prod_erase s (fun i => sign (Function.update x j (!x j) i)) h,
    ← Finset.mul_prod_erase s (fun i => sign (x i)) h]
  rw [Function.update_self, sign_not, hrest]
  ring

theorem read_flip_outside_support {ι : Type} [DecidableEq ι] {s : Finset ι}
    {j : ι} (h : j ∉ s) (anchor : Bool) (x : ι → Bool) :
    Read s anchor (Function.update x j (!x j)) = Read s anchor x := by
  unfold Read
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  apply congrArg sign
  apply Function.update_of_ne
  intro heq
  exact h (heq ▸ hi)

theorem missing_opposite {ι : Type} [DecidableEq ι] {p : ι → Option Bool}
    {s : Finset ι} {j : ι} (h : j ∈ s) (hmiss : p j = none) (anchor : Bool) :
    ∃ x y, Compatible p x ∧ Compatible p y ∧
      Read s anchor y = -Read s anchor x ∧ Read s anchor x ≠ 0 := by
  let x : ι → Bool := fun i => (p i).getD true
  have hx := completeDefault p
  exact ⟨x, Function.update x j (!x j), hx, compatible_flip_missing hx hmiss,
    read_flip_in_support h anchor x, read_nonzero s anchor x⟩

theorem determined_iff_covered {ι : Type} [DecidableEq ι] (p : ι → Option Bool)
    (s : Finset ι) (anchor : Bool) : Determined p s anchor ↔ Covered p s := by
  constructor
  · intro h i hi
    cases he : p i with
    | some t => exact ⟨t, rfl⟩
    | none =>
        obtain ⟨x, y, hx, hy, hop, hnz⟩ := missing_opposite hi he anchor
        have hsame := h x y hx hy
        exfalso
        apply hnz
        linarith
  · exact (covered_gives_same · anchor)

theorem covered_after_read {ι : Type} [DecidableEq ι] (p : ι → Option Bool)
    (s : Finset ι) (j : ι) (b : Bool) :
    Covered (Function.update p j (some b)) s ↔
      ∀ i ∈ s, i = j ∨ ∃ t, p i = some t := by
  constructor
  · intro h i hi
    by_cases he : i = j
    · exact Or.inl he
    · exact Or.inr (by simpa [Function.update_of_ne he] using h i hi)
  · intro h i hi
    rcases h i hi with rfl | hn
    · exact ⟨b, by simp⟩
    · by_cases he : i = j
      · subst i
        exact ⟨b, by simp⟩
      · simpa [Function.update_of_ne he] using hn

abbrev Slot := Bool × Bool  -- version bit, side bit

def just (v s : Bool) : Finset Slot := {(v, s)}
def relation (v : Bool) : Finset Slot := {(v, false), (v, true)}

theorem split_certifies_local {p : Slot → Option Bool} {v side t : Bool}
    (h : p (v, side) = some t) (anchor : Bool) :
    Determined p (just v side) anchor := by
  apply (determined_iff_covered _ _ _).2
  intro i hi
  have he : i = (v, side) := Finset.mem_singleton.mp hi
  exact ⟨t, he.symm ▸ h⟩

theorem split_does_not_certify_other {p : Slot → Option Bool} {v side : Bool}
    (h : p (v, side) = none) (anchor : Bool) :
    ¬ Determined p (just v side) anchor := by
  intro hd
  obtain ⟨b, hb⟩ := (determined_iff_covered _ _ _).mp hd (v, side)
    (Finset.mem_singleton_self _)
  simp [h] at hb

theorem split_does_not_certify_relation {p : Slot → Option Bool} {v side : Bool}
    (h : p (v, side) = none) (anchor : Bool) :
    ¬ Determined p (relation v) anchor := by
  intro hd
  have hs : (v, side) ∈ relation v := by cases side <;> simp [relation]
  obtain ⟨b, hb⟩ := (determined_iff_covered _ _ _).mp hd (v, side) hs
  simp [h] at hb

theorem other_version_not_a_replacement {p : Slot → Option Bool} (v side b : Bool)
    (h : p (v, side) = none) (anchor : Bool) :
    ¬ Determined (Function.update p (!v, side) (some b)) (just v side) anchor := by
  apply split_does_not_certify_other
  have hneq : (v, side) ≠ (!v, side) := by cases v <;> simp
  rwa [Function.update_of_ne hneq]

theorem shared_gate_impossible {p : Slot → Option Bool} {v side t : Bool}
    (hlocal : p (v, side) = some t) (hopp : p (v, !side) = none)
    (a b : Bool) :
    ¬ ∃ g : Bool,
      (g = true ↔ Determined p (just v side) a) ∧
      (g = true ↔ Determined p (relation v) b) := by
  rintro ⟨g, h1, h2⟩
  have hg := h1.mpr (split_certifies_local hlocal a)
  exact split_does_not_certify_relation hopp b (h2.mp hg)

theorem opposite_fork_brier (q : ℚ) :
    (q ^ 2 + (q - 1) ^ 2) / 2 = (q - 1/2) ^ 2 + 1/4 := by ring

theorem opposite_fork_brier_minimax (q : ℚ) :
    1/4 ≤ max (q ^ 2) ((q - 1) ^ 2) := by
  have h := opposite_fork_brier q
  have h' := sq_nonneg (q - 1/2)
  have a := le_max_left (q ^ 2) ((q - 1) ^ 2)
  have b := le_max_right (q ^ 2) ((q - 1) ^ 2)
  linarith

theorem opposite_fork_brier_achieved :
    max ((1/2 : ℚ) ^ 2) ((1/2 - 1 : ℚ) ^ 2) = 1/4 := by norm_num

structure OldWire where
  leftSign : Bool
  rightSign : Bool
  leftAddress : Bool
  rightAddress : Bool
  deriving DecidableEq

def eraseSigns (w : OldWire) : OldWire := { w with leftSign := true, rightSign := true }
def leftIntervention (w : OldWire) : OldWire := { w with leftSign := !w.leftSign }

theorem full_wire_retains_intervention (w : OldWire) : leftIntervention w ≠ w := by
  intro h
  have he := congrArg OldWire.leftSign h
  cases hw : w.leftSign <;> simp [leftIntervention, hw] at he

theorem erased_effective_input_collides (w : OldWire) :
    eraseSigns (leftIntervention w) = eraseSigns w := rfl

theorem erased_reader_invariant {α : Type} (f : OldWire → α) (w : OldWire) :
    f (eraseSigns (leftIntervention w)) = f (eraseSigns w) := by
  rw [erased_effective_input_collides]

#print axioms sign_not
#print axioms sign_nonzero
#print axioms completeDefault
#print axioms covered_gives_same
#print axioms compatible_flip_missing
#print axioms read_nonzero
#print axioms read_flip_in_support
#print axioms read_flip_outside_support
#print axioms missing_opposite
#print axioms determined_iff_covered
#print axioms covered_after_read
#print axioms split_certifies_local
#print axioms split_does_not_certify_other
#print axioms split_does_not_certify_relation
#print axioms other_version_not_a_replacement
#print axioms shared_gate_impossible
#print axioms opposite_fork_brier
#print axioms opposite_fork_brier_minimax
#print axioms opposite_fork_brier_achieved
#print axioms full_wire_retains_intervention
#print axioms erased_effective_input_collides
#print axioms erased_reader_invariant
end ScopedEvidence
