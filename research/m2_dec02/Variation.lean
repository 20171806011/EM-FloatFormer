import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace M2Variation

/-- Average the reciprocals of the denominators at two reflected readings. -/
theorem reflection (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    4 / (u + v) ≤ 1 / u + 1 / v := by
  calc
    4 / (u + v) ≤ (u + v) / (u * v) :=
      (div_le_div_iff₀ (add_pos hu hv) (mul_pos hu hv)).2 (by
        nlinarith [sq_nonneg (u - v)])
    _ = 1 / u + 1 / v := by
      field_simp [ne_of_gt hu, ne_of_gt hv]; ring

/-- Homogeneous loss-cost estimate at a constant action density. -/
theorem cubic_budget (p A k I C : ℝ) (hA : 0 < A) (hp : 0 < p)
    (hC : 0 ≤ C) (h : k * I * p ^ 3 ≤ C * (3 * p / A - 2)) :
    k * I * A ^ 3 ≤ C := by
  have ht : 0 ≤ (p - A) ^ 2 * (p + 2 * A) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hA3 : 0 < A ^ 3 := pow_pos hA _
  have hy : (3 * p / A - 2) * A ^ 3 ≤ p ^ 3 := by
    have he : (3 * p / A - 2) * A ^ 3 = 3 * p * A ^ 2 - 2 * A ^ 3 := by
      field_simp [ne_of_gt hA]
    rw [he]
    nlinarith only [ht]
  have h₁ := mul_le_mul_of_nonneg_right h hA3.le
  have h₂ := mul_le_mul_of_nonneg_left hy hC
  by_contra! hc
  have h₃ := mul_lt_mul_of_pos_right hc (pow_pos hp 3)
  nlinarith only [h₁, h₂, h₃]

def unitScale : Nat := 10 ^ 12

def ceilDiv (u v : Nat) : Nat := (u + v - 1) / v

/-- Radial chord correction and trapezoidal upper sum. The finite nodes
    are integer lower heights in units of 10⁻¹². -/
def shellCertified (n : Nat) (heights : List Nat) : Bool := Id.run do
  let correction := ceilDiv (171 ^ 2 * unitScale) (4 * 50 ^ 2 * n ^ 2)
  unless decide (0 < n) && heights.length == n + 1 &&
      heights.all (fun h => decide (correction < h)) do return false
  let heightsInv := heights.map fun h => ceilDiv (unitScale ^ 2) (h - correction)
  let twiceSum := 2 * heightsInv.sum - heightsInv.head! - heightsInv.getLast!
  -- Clear the denominators in 6 J < (1621026597/10⁹)² (171/50)³.
  return decide (3 * twiceSum * (10 ^ 9) ^ 2 * 50 ^ 2 <
    1621026597 ^ 2 * 171 ^ 2 * n * unitScale)

structure Row where
  height : Nat
  level : Nat
  goodWeight : Nat

/-- Each row stores a right-endpoint H bound, a decreasing effective weight
    and the constant weight paid by the flat endpoint, all in units of 10⁻¹². -/
def hybridSum (n j previous cost moment : Nat) :
    List Row → Option (Nat × Nat)
  | [] => some (cost, moment)
  | row :: rest =>
    let den := 100 * n
    let tn := 524 * n - 459 * (j + 1)
    if row.level ≤ previous ∧ 0 < tn ∧ 0 < row.height ∧
        row.level * (row.goodWeight * den + tn * unitScale) ≤
          2 * row.goodWeight * tn * row.height then
      hybridSum n (j + 1) row.level (cost + row.goodWeight)
        (moment + ((j + 1) ^ 3 - j ^ 3) * row.level) rest
    else none

def hybridCertified (n : Nat) (rows : List Row) : Bool :=
  decide (0 < n) && rows.length == n &&
    match hybridSum n 0 (100 * unitScale) 0 0 rows with
    | none => false
    | some (cost, moment) =>
      let den := 100 * n
      decide ((10 ^ 9) ^ 2 * (3 * unitScale * den ^ 3 * 524 ^ 2 +
        6 * 459 * den ^ 2 * 100 ^ 2 * cost) <
        2 * 1846213033 ^ 2 * 459 ^ 3 * 100 ^ 2 * moment)

#print axioms reflection
#print axioms cubic_budget

end M2Variation
