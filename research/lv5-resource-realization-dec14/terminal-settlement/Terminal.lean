import Std
namespace Terminal
theorem lowBin (s d D K : Nat) (a : s + D < K) (b : d ≤ D) :
    s + d < K := by omega
theorem highBin (s d K : Nat) (a : K ≤ s) : K ≤ s + d := by omega
theorem singletonDistinguish (s t D K : Nat) (a : s < t) (b : t < K)
    (c : K ≤ t + D) : ∃ d ≤ D, s + d < K ∧ K ≤ t + d := by
  exact ⟨K-t, by omega, by omega, by omega⟩
theorem markedCap (s d : Nat) (a : s ≤ 1) (b : d ≤ 1) : s+d ≤ 2 := by omega
theorem markedPosteriorThreshold : 3*13 < 4*10 := by decide
theorem unmarkedPosteriorThreshold : 4*2 < 3*3 := by decide
theorem priorProbeDominates : 5*1 < 3*2 := by decide
theorem weightedBenefit : (48 : Nat) / 2 - (48 / 2 - (10 - 3*3)) = 1 := by decide
end Terminal
