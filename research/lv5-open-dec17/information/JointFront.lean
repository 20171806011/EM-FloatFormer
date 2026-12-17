import Std
namespace JointFront
/-- Sixteen times the light-colour intensity in the joint witness;
    w scales a guessed fraction by four. -/
def light (w : Int) : Int :=
  10 - w + 5 * (if 1 ≤ w then w-1 else 0)

/-- Sixteen times the heavy-colour intensity in the same witness. -/
def heavy (w : Int) : Int := 9 + 4*w

theorem light_min (w : Int) : 9 ≤ light w := by
  unfold light
  split <;> omega

theorem heavy_min (w : Int) (hw : 0 ≤ w) : 9 ≤ heavy w := by
  unfold heavy
  omega

theorem minima_attained : light 1 = 9 ∧ heavy 0 = 9 := by decide

/-- If b=8*beta, the 3:1 mixture cancels the two linear slopes exactly. -/
theorem intensity_mix (b : Int) : 3*(4+b) + (24-3*b) = 36 := by omega

/-- Scaled joint exponent 9/8 is strictly larger than its marginal value. -/
theorem positive_gap (t : Nat) (ht : 0 < t) : 8*t < 9*t := by omega

#print axioms JointFront.light_min
#print axioms JointFront.heavy_min
#print axioms JointFront.minima_attained
#print axioms JointFront.intensity_mix
#print axioms JointFront.positive_gap
end JointFront

