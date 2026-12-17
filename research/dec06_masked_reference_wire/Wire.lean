import Std
namespace Wire

def mix (target polarity : Bool) := Bool.xor target polarity
def err (d t : Bool) : Nat := if d = t then 0 else 1

theorem restore (t p : Bool) : mix (mix t p) p = t := by
  cases t <;> cases p <;> rfl

theorem wrong_reference (t p : Bool) : mix (mix t p) (!p) = !t := by
  cases t <;> cases p <;> rfl

theorem swapped_coordinates (t p : Bool) : mix (!(mix t p)) p = !t := by
  cases t <;> cases p <;> rfl

theorem same_reading_opposite_target (t p : Bool) :
    mix (!t) (!p) = mix t p := by
  cases t <;> cases p <;> rfl

theorem paired_error (d t : Bool) : err d t + err d (!t) = 1 := by
  cases d <;> cases t <;> decide

#print axioms restore
#print axioms wrong_reference
#print axioms swapped_coordinates
#print axioms same_reading_opposite_target
#print axioms paired_error
end Wire
