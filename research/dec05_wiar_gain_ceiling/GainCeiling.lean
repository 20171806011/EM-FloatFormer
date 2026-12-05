import Std

namespace GainCeiling

structure Band where
  lo : Nat
  hi : Nat

def active (i : Band) (g : Nat) := i.lo ≤ g ∧ g < i.hi

/-- Maximum lower edge of the bands hit at g, or zero when none hit. -/
def pivot (g : Nat) : List Band → Nat
  | [] => 0
  | i :: xs =>
    if i.lo ≤ g ∧ g < i.hi then max i.lo (pivot g xs) else pivot g xs

theorem pivot_le (g : Nat) (xs : List Band) : pivot g xs ≤ g := by
  induction xs with
  | nil => simp [pivot]
  | cons i xs ih =>
    by_cases h : i.lo ≤ g ∧ g < i.hi
    · simpa [pivot,h,Nat.max_le] using And.intro h.1 ih
    · simpa [pivot,h] using ih

theorem active_lower_le_pivot (g : Nat) (xs : List Band) (b : Band)
    (hm : b ∈ xs) (ha : active b g) : b.lo ≤ pivot g xs := by
  induction xs with
  | nil => simp at hm
  | cons i xs ih =>
    simp only [List.mem_cons] at hm
    rcases hm with hh | hh
    · subst i
      simp only [active] at ha
      simpa [pivot,ha] using Nat.le_max_left b.lo (pivot g xs)
    · have hp := ih hh
      by_cases h : i.lo ≤ g ∧ g < i.hi
      · simpa [pivot,h] using Nat.le_trans hp (Nat.le_max_right i.lo (pivot g xs))
      · simpa [pivot,h] using hp

/-- Scanning lower edges is sufficient: no hit at g is lost at the pivot. -/
theorem pivot_preserves_hits (g : Nat) (xs : List Band) (b : Band)
    (hm : b ∈ xs) (ha : active b g) : active b (pivot g xs) :=
  ⟨active_lower_le_pivot g xs b hm ha, Nat.lt_of_le_of_lt (pivot_le g xs) ha.2⟩

theorem pivot_is_left_edge_or_zero (g : Nat) (xs : List Band) :
    pivot g xs = 0 ∨ ∃ b ∈ xs, pivot g xs = b.lo := by
  induction xs with
  | nil => simp [pivot]
  | cons i xs ih =>
    by_cases h : i.lo ≤ g ∧ g < i.hi
    · by_cases hh : i.lo ≤ pivot g xs
      · rw [pivot, if_pos h, Nat.max_eq_right hh]
        rcases ih with hz | ⟨b,hb,he⟩
        · exact Or.inl hz
        · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, he⟩
      · exact Or.inr ⟨i, by simp, by simp [pivot,h,Nat.max_eq_left (by omega : pivot g xs ≤ i.lo)]⟩
    · rw [pivot, if_neg h]
      rcases ih with hz | ⟨b,hb,he⟩
      · exact Or.inl hz
      · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, he⟩

theorem disjoint_individually_reachable :
    active ⟨0, 1⟩ 0 ∧ active ⟨2, 3⟩ 2 ∧
    (∀ g, ¬ (active ⟨0, 1⟩ g ∧ active ⟨2, 3⟩ g)) := by
  refine ⟨by simp [active],by simp [active], ?_⟩
  intro g
  simp only [active]
  omega

#print axioms pivot_le
#print axioms active_lower_le_pivot
#print axioms pivot_preserves_hits
#print axioms pivot_is_left_edge_or_zero
#print axioms disjoint_individually_reachable
end GainCeiling
