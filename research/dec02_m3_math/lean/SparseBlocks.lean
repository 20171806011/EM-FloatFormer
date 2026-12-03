import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace M3SparseBlocks

open scoped BigOperators

/-- Edges in heavy-row/heavy-column block intersections are bounded by
the number of block pairs times their square capacity. -/
theorem heavy_intersections {ι κ : Type*} (rows : Finset ι) (cols : Finset κ)
    (weight : ι → κ → ℕ) (cap : ℕ)
    (h : ∀ i ∈ rows, ∀ j ∈ cols, weight i j ≤ cap) :
    (∑ i ∈ rows, ∑ j ∈ cols, weight i j) ≤ rows.card * (cols.card * cap) := by
  calc
    _ ≤ ∑ _i ∈ rows, ∑ _j ∈ cols, cap :=
      Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ h i hi j hj
    _ = _ := by simp

/-- Every edge outside a heavy-heavy intersection has a light endpoint.
Consequently one of the two light-endpoint families retains 3/8 of all edges. -/
theorem light_side {ι : Type*} (edges : Finset ι) (heavyRow heavyCol : ι → Bool)
    (small : 4 * (∑ e ∈ edges, if heavyRow e && heavyCol e then 1 else 0) ≤
      edges.card) :
    3 * edges.card ≤ 8 * (∑ e ∈ edges, if heavyRow e then 0 else 1) ∨
    3 * edges.card ≤ 8 * (∑ e ∈ edges, if heavyCol e then 0 else 1) := by
  have cover : (∑ _e ∈ edges, (1 : ℕ)) ≤ ∑ e ∈ edges,
      ((if heavyRow e && heavyCol e then 1 else 0) +
       (if heavyRow e then 0 else 1) + (if heavyCol e then 0 else 1)) := by
    apply Finset.sum_le_sum
    intro e _
    cases heavyRow e <;> cases heavyCol e <;> decide
  have ones : (∑ _e ∈ edges, (1 : ℕ)) = edges.card := by simp
  rw [ones] at cover
  simp only [Finset.sum_add_distrib] at cover
  omega

/-- A lower count of surviving wedges gives ordered rectangles by the square
of the actual common-neighbor count of each retained ordered row pair. -/
theorem long_wedge_rectangles {ι κ : Type*} [DecidableEq κ]
    (pairs : Finset (ι × ι)) (neighbors : ι → Finset κ) (long : ι × ι → Bool)
    (w : ℕ)
    (budget : w + (∑ p ∈ pairs, if long p then 0 else
      ((neighbors p.1) ∩ (neighbors p.2)).card) ≤
      ∑ p ∈ pairs, ((neighbors p.1) ∩ (neighbors p.2)).card) :
    w ^ 2 ≤ pairs.card * ∑ p ∈ pairs,
      (if long p then ((neighbors p.1) ∩ (neighbors p.2)).card else 0) ^ 2 := by
  let b (p : ι × ι) := ((neighbors p.1) ∩ (neighbors p.2)).card
  let keep (p : ι × ι) := if long p then b p else 0
  let drop (p : ι × ι) := if long p then 0 else b p
  have parts : (∑ p ∈ pairs, b p) = (∑ p ∈ pairs, keep p) + ∑ p ∈ pairs, drop p := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    cases h : long p <;> simp [keep, drop, h]
  change w + (∑ p ∈ pairs, drop p) ≤ ∑ p ∈ pairs, b p at budget
  have retained : w ≤ ∑ p ∈ pairs, keep p := by omega
  exact (Nat.pow_le_pow_left retained 2).trans
    (sq_sum_le_card_mul_sum_sq (s := pairs) (f := keep))

/-- The product of the two polynomial estimates eliminates the action gap
exactly, giving the degree-density exponent 8/19 and logarithm power 2/19. -/
theorem eliminate_action_gap (D d n L A B : ℝ)
    (hd : 0 < d) (hD : 0 ≤ D) (hA : 0 ≤ A) (hn : 0 ≤ n)
    (wide : D^12 * d ≤ A * n^5)
    (harmonic : D^7 ≤ B * n^3 * d * L^2) :
    D^19 ≤ A * B * n^8 * L^2 := by
  apply (mul_le_mul_iff_left₀ hd).mp
  calc
    D^19 * d = (D^12 * d) * D^7 := by ring
    _ ≤ (A * n^5) * D^7 := mul_le_mul_of_nonneg_right wide (pow_nonneg hD _)
    _ ≤ (A * n^5) * (B * n^3 * d * L^2) :=
      mul_le_mul_of_nonneg_left harmonic (mul_nonneg hA (pow_nonneg hn _))
    _ = (A * B * n^8 * L^2) * d := by ring

#print axioms heavy_intersections
#print axioms light_side
#print axioms long_wedge_rectangles
#print axioms eliminate_action_gap

end M3SparseBlocks
