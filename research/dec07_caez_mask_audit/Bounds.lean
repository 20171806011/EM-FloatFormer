import Init

-- Each code contributes a natural-number weighted count for its two choices.
-- For balanced accuracy, use p = positives_at_code * all_negatives and
-- n = negatives_at_code * all_positives before dividing the final total.
namespace AvailabilityCeiling

def scored (choices : List (Bool × Nat × Nat)) : Nat :=
  match choices with
  | [] => 0
  | (b, p, n) :: xs => (if b then p else n) + scored xs

def ceiling (choices : List (Bool × Nat × Nat)) : Nat :=
  match choices with
  | [] => 0
  | (_, p, n) :: xs => max p n + ceiling xs

theorem score_le_ceiling (xs : List (Bool × Nat × Nat)) : scored xs ≤ ceiling xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs h =>
    obtain ⟨b,p,n⟩ := x
    cases b
    · exact Nat.add_le_add (Nat.le_max_right p n) h
    · exact Nat.add_le_add (Nat.le_max_left p n) h

def best (xs : List (Nat × Nat)) : List (Bool × Nat × Nat) :=
  xs.map fun (p,n) => (decide (n ≤ p),p,n)

theorem ceiling_attainable (xs : List (Nat × Nat)) : scored (best xs) = ceiling (best xs) := by
  induction xs with
  | nil => rfl
  | cons x xs h =>
    obtain ⟨p,n⟩ := x
    by_cases hp : n ≤ p
    · simp [best, scored, ceiling, hp, Nat.max_eq_left hp] at *
      exact h
    · have hn : p ≤ n := Nat.le_of_lt (Nat.lt_of_not_ge hp)
      simp [best, scored, ceiling, hp, Nat.max_eq_right hn] at *
      exact h

#print axioms score_le_ceiling
#print axioms ceiling_attainable
end AvailabilityCeiling
