import ThresholdLower

namespace M6.Capacity
open ThresholdLower

/-- Maximum number of ordered bins in the binary clocked interface. -/
def capacity (s T : Nat) : Nat :=
  let m := min T s
  2^m * (1 + (T - m))

private theorem fullTree (s T : Nat) (h : T ≤ s) :
    budget (2^s) T + 1 = 2^T := by
  induction T with
  | zero => rfl
  | succ j ih =>
    have hj : j ≤ s := by omega
    have hp := Nat.pow_le_pow_right (n := 2) (by decide) hj
    have hprev := ih hj
    simp only [budget, Nat.min_eq_left hp, Nat.pow_succ]
    omega

private theorem afterFull (s d : Nat) :
    budget (2^s) (s+d) + 1 = 2^s * (1+d) := by
  induction d with
  | zero => simpa using fullTree s s (by omega)
  | succ d ih =>
    have hp := Nat.pow_le_pow_right (n := 2) (by decide) (show s ≤ s+d by omega)
    change budget (2^s) ((s+d)+1) + 1 = 2^s * ((1+d)+1)
    rw [budget, Nat.min_eq_right hp, Nat.mul_succ]
    omega

theorem closedForm (s T : Nat) : budget (2^s) T + 1 = capacity s T := by
  by_cases h : T ≤ s
  · simpa [capacity, Nat.min_eq_left h] using fullTree s T h
  · have hs : s ≤ T := by omega
    have e : s + (T-s) = T := by omega
    simpa only [capacity, Nat.min_eq_right hs, e] using afterFull s (T-s)

/-- Exact worst-case clock requirement for all codes of an F-bit ADC. -/
def ticks (s F : Nat) : Nat :=
  if F ≤ s then F else s + (2^(F-s)-1)

theorem inverse (s T F : Nat) :
    2^F ≤ capacity s T ↔ ticks s F ≤ T := by
  by_cases ht : T ≤ s
  · rw [capacity, Nat.min_eq_left ht]
    simp only [Nat.sub_self, Nat.add_zero, Nat.mul_one]
    rw [Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
    by_cases hf : F ≤ s
    · simp [ticks, hf]
    · have hd : 0 < F - s := by omega
      have he := Nat.pow_lt_pow_right (by decide : 1 < 2) hd
      simp only [Nat.pow_zero] at he
      simp only [ticks, ite_eq_right hf]
      omega
  · have hst : s ≤ T := by omega
    rw [capacity, Nat.min_eq_right hst]
    by_cases hf : F ≤ s
    · have hpow := Nat.pow_le_pow_right (n := 2) (by decide) hf
      have hmul := Nat.mul_le_mul_left (2^s) (show 1 ≤ 1 + (T-s) by omega)
      simp only [Nat.mul_one] at hmul
      simp only [ticks, ite_eq_left hf]
      exact ⟨fun _ => Nat.le_trans hf hst, fun _ => Nat.le_trans hpow hmul⟩
    · have he : F = s + (F-s) := by omega
      conv => lhs; lhs; rw [he, Nat.pow_add]
      have hpos : 0 < 2^(F-s) := Nat.pow_pos (by decide)
      simp only [ticks, ite_eq_right hf]
      constructor
      · intro h
        have := Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))
        omega
      · intro h
        exact Nat.mul_le_mul_left _ (by omega)

private theorem exp_strict (n : Nat) : n + 3 < 2^(n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change n + 1 + 3 < 2^((n+2)+1)
    rw [Nat.pow_succ]
    omega

/-- One state bit may be saved at the last comparison because both branches may emit. -/
theorem noSlowdown (s F : Nat) : ticks s F = F ↔ F ≤ s+1 := by
  by_cases h : F ≤ s
  · simp only [ticks, ite_eq_left h, true_iff]
    omega
  · simp only [ticks, ite_eq_right h]
    by_cases h1 : F = s+1
    · subst F
      simp
    · have d : F-s = (F-s-2)+2 := by omega
      have he := exp_strict (F-s-2)
      rw [← d] at he
      omega

/-- Two serial ports having the same 8-bit resolution but different writable state. -/
theorem eightBitExamples :
    ticks 0 8 = 255 ∧ ticks 2 8 = 65 ∧ ticks 4 8 = 19 ∧ ticks 7 8 = 8 := by
  decide

/-- Regime with no observation-dependent bits between comparisons. -/
theorem zeroState (T : Nat) : capacity 0 T = T+1 := by
  simp [capacity, Nat.add_comm]

/-- The per-query partition bound including a finite, public threshold alphabet.
Both cut counts refer to the same physical comparison port. -/
theorem finitePort {J P s T : Nat}
    (control : J ≤ budget (2^s) T) (port : J ≤ P) :
    J+1 ≤ min (capacity s T) (P+1) := by
  rw [← closedForm]
  omega

#print axioms closedForm
#print axioms inverse
#print axioms noSlowdown
#print axioms eightBitExamples
#print axioms zeroState
#print axioms finitePort

end M6.Capacity
