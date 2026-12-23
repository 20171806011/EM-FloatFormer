import Lean

def ab (z : Int) := if z < 0 then -z else z

theorem exchange (z b : Int) (hb : 0 ≤ b) :
  ab (z+b) + ab (z-b) = 2 * (if ab z ≤ b then b else ab z) := by
  unfold ab
  repeat first | split | omega

#print axioms exchange
