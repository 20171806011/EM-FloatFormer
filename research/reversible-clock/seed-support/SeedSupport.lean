import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SeedSupport

theorem perpendicular_slices_meet {n : ℕ} (i j : Fin n) (h : i ≠ j) (a b : Bool) :
    ∃ x : Fin n → Bool, x i = a ∧ x j = b := by
  exact ⟨fun k => if k = i then a else b, by simp, by simp [Ne.symm h]⟩

theorem disjoint_half_slices_same_coordinate {n : ℕ} (i j : Fin n) (a b : Bool)
    (disjoint : ∀ x : Fin n → Bool, x i = a → x j ≠ b) : i = j := by
  by_contra h
  obtain ⟨x, hi, hj⟩ := perpendicular_slices_meet i j h a b
  exact disjoint x hi hj

theorem balanced_losses_pullback {n : ℕ} (x : Fin n → ℝ)
    (h : ∀ j, (1 : ℝ) - 1/(n : ℝ) ≥ 1-x j) :
    ∀ j, 1/(n : ℝ) ≤ x j := by
  intro j
  linarith [h j]

theorem positive_coordinate_mass_requires_seed {n m : ℕ} (f : Fin m → Fin n)
    (h : ∀ j, ∃ i, f i = j) : n ≤ m := by
  simpa using Fintype.card_le_of_surjective f h

theorem dyadic_half_cell_fixes_one (n k : ℕ) (h : 2 ^ k * 2 = (2 : ℕ) ^ n) :
    k + 1 = n := by
  have hp : StrictMono (fun i : ℕ => (2 : ℕ)^i) :=
    pow_right_strictMono₀ (by decide)
  exact hp.injective (by simpa [pow_succ] using h)

end SeedSupport

#print axioms SeedSupport.perpendicular_slices_meet
#print axioms SeedSupport.disjoint_half_slices_same_coordinate
#print axioms SeedSupport.balanced_losses_pullback
#print axioms SeedSupport.positive_coordinate_mass_requires_seed
#print axioms SeedSupport.dyadic_half_cell_fixes_one
