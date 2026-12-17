import Std

namespace ExactHardBridge

def decodeBit (truth correct : Bool) : Bool := if correct then truth else !truth

def bit (v : Bool) : Int := if v then 1 else 0

theorem invert_binary_correctness (prediction truth : Bool) :
    decodeBit truth (prediction == truth) = prediction := by
  cases prediction <;> cases truth <;> decide

theorem bit_gain_on_same_target (old new truth : Bool) :
    bit (new == truth) - bit (old == truth) = (bit new - bit old) * (2 * bit truth - 1) := by
  cases old <;> cases new <;> cases truth <;> decide

/-- In one fixed cache stratum, comparing hard forecasts needs only one positive subtotal
    of the candidate with prediction 1 once the old accuracy and target margin are known. -/
theorem group_accuracy_from_one_subtotal
    (n predicted1 positive positivePredicted1 oldCorrect : Int) :
    positivePredicted1 + ((n - predicted1) - (positive - positivePredicted1)) - oldCorrect =
      n - predicted1 - positive + 2 * positivePredicted1 - oldCorrect := by omega

/-- Two stratum subtotals must add to the published pooled positive subtotal. -/
theorem two_strata_interval_exact (x pooled l0 u0 l1 u1 : Int) :
    (l0 ≤ x ∧ x ≤ u0 ∧ pooled - u1 ≤ x ∧ x ≤ pooled - l1) ↔
      (∃ y : Int, l0 ≤ x ∧ x ≤ u0 ∧ l1 ≤ y ∧ y ≤ u1 ∧ x + y = pooled) := by
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨pooled-x, a, b, by omega, by omega, by omega⟩
  · rintro ⟨y,a,b,c,d,e⟩
    exact ⟨a,b,by omega,by omega⟩

/-- A targeted group count, not a request for every cross cell, fixes both group gains. -/
theorem common_pool_transfers_one_subtotal
    (pool x y q a b : Int) (h : x + y = pool) (hₓ : x = q) :
    (a + 2*x, b + 2*y) = (a + 2*q, b + 2*(pool-q)) := by
  have hy : y = pool-q := by omega
  rw [hₓ,hy]

#print axioms invert_binary_correctness
#print axioms bit_gain_on_same_target
#print axioms group_accuracy_from_one_subtotal
#print axioms two_strata_interval_exact
#print axioms common_pool_transfers_one_subtotal

end ExactHardBridge
