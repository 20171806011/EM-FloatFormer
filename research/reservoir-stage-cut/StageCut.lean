import Std

namespace StageCut
abbrev Signal := Int → Int

/-- Reset is a pulse just before the input at frame r; it clears the delayed, not direct, path. -/
def stage (g d : Int) (r : Option Int) (x : Signal) (t : Int) : Int :=
  x t + match r with
  | none => g * x (t-d)
  | some s => if t-d < s ∧ s ≤ t then 0 else g * x (t-d)

def out (a b d : Int) (p q : Option Int) (x : Signal) (t : Int) :=
  stage b d q (stage a d p x) t

theorem passive (a b d : Int) (x : Signal) (t : Int) :
    out a b d none none x t = out b a d none none x t := by
  simp only [out, stage, Int.mul_add]
  rw [Int.mul_left_comm b a]
  ac_rfl

def bit (age v : Int) : Signal := fun t => if t = -age then v else 0

-- d=2 ticks, query at 0, pulse age=4. Early cut at -3; late cut at -1.
theorem deep_pass (a b v : Int) :
    out a b 2 none none (bit 4 v) 0 = b*(a*v) := by simp [out, stage, bit]
theorem deep_early_device (a b v : Int) :
    out a b 2 (some (-3)) none (bit 4 v) 0 = 0 := by simp [out, stage, bit]
theorem deep_early_filter (a b v : Int) :
    out a b 2 none (some (-3)) (bit 4 v) 0 = b*(a*v) := by simp [out, stage, bit]
theorem deep_late_device (a b v : Int) :
    out a b 2 (some (-1)) none (bit 4 v) 0 = b*(a*v) := by simp [out, stage, bit]
theorem deep_late_filter (a b v : Int) :
    out a b 2 none (some (-1)) (bit 4 v) 0 = 0 := by simp [out, stage, bit]

theorem shallow_late_device (a b v : Int) :
    out a b 2 (some (-1)) none (bit 2 v) 0 = b*v := by simp [out, stage, bit]
theorem shallow_late_filter (a b v : Int) :
    out a b 2 none (some (-1)) (bit 2 v) 0 = a*v := by simp [out, stage, bit]
theorem shallow_cancel (a v : Int) :
    out a (-a) 2 none none (bit 2 v) 0 = 0 := by simp [out, stage, bit, Int.neg_mul]; omega
#print axioms passive
#print axioms deep_pass
#print axioms deep_early_device
#print axioms deep_early_filter
#print axioms deep_late_device
#print axioms deep_late_filter
#print axioms shallow_late_device
#print axioms shallow_late_filter
#print axioms shallow_cancel
end StageCut
