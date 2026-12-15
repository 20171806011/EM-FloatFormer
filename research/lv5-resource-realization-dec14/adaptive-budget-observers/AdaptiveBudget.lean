import Std
namespace AdaptiveBudget
theorem boundByWorst (v c d B : Nat) :
    v + max c d ≤ B ↔ v + c ≤ B ∧ v + d ≤ B := by omega
theorem box (v g B : Nat) (hg : g ≤ B) :
    v + g ≤ B ↔ v ≤ B - g := by omega
theorem safePrefix (v p s B : Nat) :
    v + p + s ≤ B → v + p ≤ B := by omega
def safe (u v c d : Nat) : Prop := u+c ≤ 2 ∧ v+d ≤ 2
theorem siblingStrict :
    ¬safe 1 0 2 0 ∧ safe 0 1 2 0 ∧ ¬safe 1 0 2 2 ∧ ¬safe 0 1 2 2 := by
  unfold safe; decide
theorem adaptiveCommon : safe 1 0 1 1 ∧ safe 0 1 1 1 := by unfold safe; decide
-- Conditional odds threshold: prior odds three exceed likelihood ratio two.
theorem oddsRobust : 3*1 > (2*1 : Nat) := by decide
end AdaptiveBudget
