import CarryBalance

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n₀ n₁ n₂ F b S₀ S₁ S₂ m i p j : ℕ}

theorem slope_midpoint (q : 1 ≤ b) (c : S₂ ≤ F) (d : S₀+S₂ = 2*S₁)
    (step : S₁ = S₀+2)
    (h : 2*n₁ ≤ n₀+n₂+1)
    (l : MiddleFit n₀ b F S₀ m) (r : MiddleFit n₂ b F S₂ m)
    (u : i+p+j = m) (e : stretch b 1 0 j ≤ stretch b 1 0 i) :
    n₁ ≤ firstPart b S₁*stretch b 1 0 i + p*(F-S₁+1) +
      lastPart b S₁*stretch b 1 0 j := by
  have x := l i p j u
  have y := r i p j u
  rw [stretch_linear b (firstPart b S₀),stretch_linear b (lastPart b S₀)] at x
  rw [stretch_linear b (firstPart b S₂),stretch_linear b (lastPart b S₂)] at y
  have v : firstPart b S₀ + firstPart b S₂ ≤ 2*firstPart b S₁ := by
    unfold firstPart
    omega
  have w : firstPart b S₀+lastPart b S₀+firstPart b S₂+lastPart b S₂ =
      2*(firstPart b S₁+lastPart b S₁) := by
    have f := (parts q S₀).2.2.2
    have g := (parts q S₁).2.2.2
    have t := (parts q S₂).2.2.2
    omega
  have z : (F-S₀+1)+(F-S₂+1) = 2*(F-S₁+1) := by omega
  have k : firstPart b S₀*stretch b 1 0 i+lastPart b S₀*stretch b 1 0 j+
      firstPart b S₂*stretch b 1 0 i+lastPart b S₂*stretch b 1 0 j ≤
      2*(firstPart b S₁*stretch b 1 0 i+lastPart b S₁*stretch b 1 0 j) := by
    nlinarith [congrArg (· * stretch b 1 0 j) w]
  have t : p*(F-S₀+1)+p*(F-S₂+1) = 2*(p*(F-S₁+1)) := by
    rw [← Nat.mul_add,z]; ring
  omega

theorem integer_concavity (q : 1 ≤ b) (c : S₂ ≤ F) (d : S₀+S₂ = 2*S₁)
    (step : S₁ = S₀+2)
    (h : 2*n₁ ≤ n₀+n₂+1)
    (l : MiddleFit n₀ b F S₀ m) (r : MiddleFit n₂ b F S₂ m) :
    MiddleFit n₁ b F S₁ m := by
  intro i p j u
  rw [stretch_linear b (firstPart b S₁),stretch_linear b (lastPart b S₁)]
  rcases le_total (stretch b 1 0 j) (stretch b 1 0 i) with z|z
  · exact slope_midpoint q c d step h l r u z
  · have v := slope_midpoint q c d step h l r (show j+p+i = m by omega) z
    have k := (parts q S₁).2.2.1
    nlinarith

end Carry

#print axioms Carry.slope_midpoint
#print axioms Carry.integer_concavity
