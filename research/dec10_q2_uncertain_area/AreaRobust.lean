import Lean
namespace AreaRobust

-- h is a half-turn on an arbitrary integer scale.
-- L and U bound the area-scaled ideal response; 2h is one turn.
theorem idealResidueMargin (h L U a : Int)
    (hn : 0 < L) (ha : L ≤ a ∧ a ≤ U) (hc : U + L ≤ h)
    (p : Int) (hp : p = 0 ∨ p = 1) :
    L ≤ a + p * h ∧ a + p * h ≤ 2*h - L := by
  rcases hp with hp | hp <;> simp [hp] <;> omega

theorem idealResidueWithError (h L E a : Int)
    (ha : L ≤ a ∧ a ≤ 2*h-L)
    (r : Int) (hr : -E ≤ r ∧ r ≤ E) :
    L-E ≤ a+r ∧ a+r ≤ 2*h-(L-E) := by omega

theorem closedErrorBallsSeparate (L E T x : Int)
    (hh : L > E+T) (hx : L-E ≤ x) :
    ¬ (-T ≤ x ∧ x ≤ T) := by omega

-- Construct a common base/extra report if total pair tolerance reaches margin.
theorem thresholdContact (L E T : Int)
    (hL : 0 ≤ L) (hE : 0 ≤ E) (hT : 0 ≤ T) (h : L ≤ E+T) :
    ∃ shift : Int, -E ≤ shift ∧ shift ≤ 0 ∧ 0 ≤ L+shift ∧ L+shift ≤ T := by
  by_cases hh : L ≤ E
  · exact ⟨-L, by omega, by omega, by omega, by omega⟩
  · exact ⟨-E, by omega, by omega, by omega, by omega⟩

-- Numerical comparisons for the proof's split at 5/8, scaled exactly.
theorem outerEnvelope (D A : Int)
    (hD : 0 < D) (hA : 4*D ≤ 5*A ∧ A ≤ D) :
    25 * 5 * D < 4 * 32 * D ∧
    14*D-15*A ≤ 2*D ∧ 25 * 2 * D < 4 * 64 * D := by omega

theorem parityExhaustive (n : Int) : n % 2 = 0 ∨ n % 2 = 1 := by omega

#print axioms idealResidueMargin
#print axioms idealResidueWithError
#print axioms closedErrorBallsSeparate
#print axioms thresholdContact
#print axioms outerEnvelope
#print axioms parityExhaustive
end AreaRobust
