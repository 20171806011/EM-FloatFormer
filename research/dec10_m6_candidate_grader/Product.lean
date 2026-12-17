import Std
namespace M6Product
def bit (x i : Nat) := (x >>> i) % 2
def parity5 (x : Nat) := bit x 0 ^^^ bit x 1 ^^^ bit x 2 ^^^ bit x 3 ^^^ bit x 4
def mul4 (u v : Nat) :=
  (if v % 2 = 1 then u else 0) ^^^
  (if bit v 1 = 1 then (2*u % 4) ^^^ (if bit u 1 = 1 then 3 else 0) else 0)
def fitCount (a b : Nat) := ((List.range 16).filter fun z =>
  mul4 (z%4) (z/4) == parity5 ((z+16) &&& a) + 2*parity5 ((z+16) &&& b)).length
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem cap : (List.range 32).all (fun a => (List.range 32).all (fun b => decide (fitCount a b ≤ 7))) = true := by decide
theorem attained : fitCount 0 0 = 7 := by decide
#print axioms cap
#print axioms attained
end M6Product
