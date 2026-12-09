import Std
set_option autoImplicit false

namespace ReferenceBudget

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n+1, k+1 => choose n (k+1) + choose n k

def tailMass (u v : Nat) : Nat → Nat → Nat
  | n, 0 => (u+v)^n
  | 0, _+1 => 0
  | n+1, k+1 => u*tailMass u v n (k+1) + v*tailMass u v n k

theorem chooseVanishing (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [choose]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp [choose, ih k (by omega), ih (k+1) (by omega)]

theorem tailVanishing (u v n k : Nat) (h : n < k) : tailMass u v n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [tailMass]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp [tailMass, ih k (by omega), ih (k+1) (by omega)]

theorem firstTermBelowTail (u v n k : Nat) :
    choose n k * v^k * u^(n-k) ≤ tailMass u v n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose, tailMass]
  | succ n ih =>
    cases k with
    | zero => simpa [choose, tailMass] using Nat.pow_le_pow_left (Nat.le_add_right u v) (n+1)
    | succ k =>
      by_cases h : k < n
      · have one : n+1-(k+1) = (n-(k+1))+1 := by omega
        have two : n+1-(k+1) = n-k := by omega
        have ea : choose n (k+1) * v^(k+1) * u^(n+1-(k+1)) =
            u * (choose n (k+1) * v^(k+1) * u^(n-(k+1))) := by
          simp only [one, Nat.pow_succ]
          ac_rfl
        have eb : choose n k * v^(k+1) * u^(n+1-(k+1)) =
            v * (choose n k * v^k * u^(n-k)) := by
          rw [two, Nat.pow_succ]
          ac_rfl
        simp only [choose, tailMass, Nat.add_mul]
        rw [ea, eb]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih (k+1))) (Nat.mul_le_mul_left _ (ih k))
      · by_cases he : k = n
        · subst k
          have ha : n < n+1 := by omega
          simp only [choose, tailMass, chooseVanishing _ _ ha, tailVanishing _ _ _ _ ha,
            Nat.zero_add, Nat.mul_zero, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
          rw [Nat.pow_succ]
          have he : choose n n*(v^n*v)=v*(choose n n*v^n) := by ac_rfl
          rw [he]
          exact Nat.mul_le_mul_left _ (by simpa using ih n)
        · have ha : n+1 < k+1 := by omega
          rw [chooseVanishing _ _ ha, tailVanishing _ _ _ _ ha]
          simp

theorem tailBelowSubsetMoment (u v n k : Nat) :
    tailMass u v n k ≤ choose n k * v^k * (u+v)^(n-k) := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose, tailMass]
  | succ n ih =>
    cases k with
    | zero => simp [choose, tailMass]
    | succ k =>
      by_cases h : k < n
      · have one : n+1-(k+1) = (n-(k+1))+1 := by omega
        have two : n+1-(k+1) = n-k := by omega
        have ea : (u+v)*(choose n (k+1)*v^(k+1)*(u+v)^(n-(k+1))) =
            choose n (k+1)*v^(k+1)*(u+v)^(n+1-(k+1)) := by
          simp only [one, Nat.pow_succ]
          ac_rfl
        have eb : v*(choose n k*v^k*(u+v)^(n-k)) =
            choose n k*v^(k+1)*(u+v)^(n+1-(k+1)) := by
          rw [two, Nat.pow_succ]
          ac_rfl
        have aa := Nat.mul_le_mul (Nat.le_add_right u v) (ih (k+1))
        have bb := Nat.mul_le_mul_left v (ih k)
        simp only [choose, tailMass, Nat.add_mul]
        rw [← ea, ← eb]
        exact Nat.add_le_add aa bb
      · by_cases he : k = n
        · subst k
          have ha : n < n+1 := by omega
          simp only [choose, tailMass, chooseVanishing _ _ ha, tailVanishing _ _ _ _ ha,
            Nat.zero_add, Nat.mul_zero, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
          rw [Nat.pow_succ]
          have he : choose n n*(v^n*v)=v*(choose n n*v^n) := by ac_rfl
          rw [he]
          exact Nat.mul_le_mul_left _ (by simpa using ih n)
        · have ha : n+1 < k+1 := by omega
          rw [chooseVanishing _ _ ha, tailVanishing _ _ _ _ ha]
          simp

-- The far-regime quantile therefore really has exponent 1/b: both
-- inequalities carry the same v^b factor, not just log-scale estimates.
theorem samePowerTailBracket (r b u v : Nat) :
    choose (r+b) b * v^b * u^r ≤ tailMass u v (r+b) b ∧
    tailMass u v (r+b) b ≤ choose (r+b) b * v^b * (u+v)^r := by
  have he : r+b-b=r := by omega
  constructor
  · simpa only [he] using firstTermBelowTail u v (r+b) b
  · simpa only [he] using tailBelowSubsetMoment u v (r+b) b

-- In an exact rational replay the change in cumulative numerator is
-- bounded by the same Lipschitz constant times its added sample weight.
theorem telescopingDiscreteGuard
    (f : Nat → Nat) (C s j : Nat) (h : ∀ k, f (k+1) ≤ f k + C) :
    f (s+j) ≤ f s + C*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hv := h (s+j)
    rw [Nat.mul_succ, ← Nat.add_assoc]
    omega

#print axioms chooseVanishing
#print axioms tailVanishing
#print axioms firstTermBelowTail
#print axioms tailBelowSubsetMoment
#print axioms samePowerTailBracket
#print axioms telescopingDiscreteGuard
end ReferenceBudget
