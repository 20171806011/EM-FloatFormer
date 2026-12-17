import Std

/-! Integer bit certificate at ε = 2^(-12 q), r = 2^(-6 q),
σ = 2^(-3 q). Constants absorb base changes in log(2/σ), 8 log(1/r)
and can be rounded upwards to integers. The numerical input is the two
finite-scale model bounds after this substitution, not their asymptotic
exponents. -/
namespace M3MatchedBits

/-- Least number of binary bits for an alphabet of size n. -/
def bits (n : Nat) : Nat := if n ≤ 1 then 0 else (n-1).log2+1

theorem bits_le_iff (n b : Nat) : bits n ≤ b ↔ n ≤ 2^b := by
  unfold bits
  split
  · next hn =>
      have hp := Nat.pow_pos (by decide : 0 < 2) (n := b)
      omega
  · next hn =>
      have h : n-1 ≠ 0 := by omega
      have hlog := Nat.log2_lt (k := b) h
      omega

/-- Two finite-size estimates squeeze the optimal integer bit count about
11q. The two error sides retain their respective cubic and twelfth powers.
At these resolutions bits(q+1) grows as log log(1/ε). -/
theorem matched_window (q N Clo Chi : Nat)
    (lower : 2^(33*q) ≤ Clo*(q+1)*N^3)
    (upper : N^12 ≤ Chi*(q+1)^2*2^(132*q)) :
    33*q ≤ 3*bits N + bits Clo + bits (q+1) ∧
    12*bits N ≤ 132*q + bits Chi + 2*bits (q+1) + 11 := by
  have up (z : Nat) : z ≤ 2^bits z := (bits_le_iff z (bits z)).mp (Nat.le_refl _)
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul (up Clo) (up (q+1))) (Nat.pow_le_pow_left (up N) 3)
  have e1 : 2^(bits Clo) * 2^(bits (q+1)) * (2^(bits N))^3 =
      (2:Nat)^(bits Clo+bits (q+1)+bits N*3) := by
    rw [Nat.pow_add,Nat.pow_add,Nat.pow_mul]
  have low := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (e1 ▸ Nat.le_trans lower h1)
  constructor
  · omega
  · by_cases h : N ≤ 1
    · simp [bits,h]
    · have hbits : 0 < bits N := by simp [bits,h]
      have hs : 2^(bits N-1) < N := by
        by_cases hs' : N ≤ 2^(bits N-1)
        · have hb := (bits_le_iff N (bits N-1)).mpr hs'
          omega
        · omega
      have hs' := Nat.pow_lt_pow_left hs (by decide : (12:Nat) ≠ 0)
      have h₂ := Nat.mul_le_mul_right (2^(132*q)) (Nat.mul_le_mul (up Chi) (Nat.pow_le_pow_left (up (q+1)) 2))
      have ew : 2^(bits Chi) * (2^(bits (q+1)))^2 * 2^(132*q) =
          (2:Nat)^(bits Chi + bits (q+1)*2 + 132*q) := by
        rw [Nat.pow_add,Nat.pow_add,Nat.pow_mul 2 (bits (q+1)) 2]
      have h₃ := Nat.lt_of_lt_of_le hs' (ew ▸ Nat.le_trans upper h₂)
      rw [← Nat.pow_mul] at h₃
      have h₄ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h₃
      omega

#print axioms bits_le_iff
#print axioms matched_window
end M3MatchedBits
