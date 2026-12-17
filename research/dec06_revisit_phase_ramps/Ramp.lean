import Std
namespace Ramp

def coherent (a b : Int) : Nat := (a+b).natAbs
def perTone (a b : Int) : Nat := a.natAbs+b.natAbs
def gridDelay2 (a b : Int) : Nat := max (coherent a b) (coherent a (-b))

theorem invariantFlipSecond (a b : Int) : perTone a (-b) = perTone a b := by
  simp [perTone]

theorem gridInvariantFlipSecond (a b : Int) : gridDelay2 a (-b) = gridDelay2 a b := by
  simp [gridDelay2, Nat.max_comm]

theorem reversal :
    coherent 2 (-2) < coherent 2 0 ∧ perTone 2 0 < perTone 2 (-2) := by decide

theorem amplitudeExample :
    (1:Int).natAbs + (-1:Int).natAbs = (1:Int).natAbs + (1:Int).natAbs := by decide

#print axioms invariantFlipSecond
#print axioms gridInvariantFlipSecond
#print axioms reversal
#print axioms amplitudeExample
end Ramp
