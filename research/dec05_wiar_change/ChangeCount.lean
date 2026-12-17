import Std

namespace ChangeCount

def below (a : Int) (xs : List Int) : Nat :=
  (xs.filter fun x => decide (x < a)).length

def outside (a b : Int) (xs : List Int) : Nat :=
  (xs.filter fun x => decide (x < a ∨ b ≤ x)).length

/-- Counts, not probabilities after conditioning on a selected panel.
All comparisons keep ties on the half-open side. -/
theorem count_outside (a b : Int) (h : a ≤ b) (xs : List Int) :
    outside a b xs + below b xs = below a xs + xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases ha : x < a
    · have hb : x < b := by omega
      simp [outside, below, ha, hb] at ih ⊢
      omega
    · by_cases hb : x < b
      · have hn : ¬ b ≤ x := by omega
        simp [outside, below, ha, hb, hn] at ih ⊢
        omega
      · have hn : b ≤ x := by omega
        simp [outside, below, ha, hb, hn] at ih ⊢
        omega

theorem includes_upper_excludes_lower :
    outside 90 110 [90, 110] = 1 := by decide

theorem equal_nearest_margin_different_change_count :
    min (100 - (55 : Int)) (110 - 100) = min (100 - 90) (180 - 100) ∧
    outside 55 110 [120,120,120,120,120,120,120,120,120,95] = 9 ∧
    outside 90 180 [120,120,120,120,120,120,120,120,120,95] = 0 := by decide

#print axioms count_outside
#print axioms includes_upper_excludes_lower
#print axioms equal_nearest_margin_different_change_count
end ChangeCount
