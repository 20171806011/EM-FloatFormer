import Std
namespace M6Routed
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def bit (x i : Nat) := (x >>> i) % 2
def parity (x : Nat) := bit x 0 ^^^ bit x 1 ^^^ bit x 2 ^^^ bit x 3 ^^^ bit x 4 ^^^ bit x 5 ^^^ bit x 6
def qval (q x : Nat) := parity (q &&& x)
-- z = (x0,x1,x2,x3,x6) packed into successive bits; x3 is the switch.
def correction (z : Nat) :=
  let a := bit z 0
  let b := bit z 1
  let s := bit z 3
  let h := a * b
  (b ^^^ (s * (h ^^^ bit z 4))) + 2 * (a ^^^ ((1-s) * (h ^^^ bit z 2)))
def ctrl (x : Nat) := x % 16 + 16 * bit x 6
def word (x : Nat) := x + 128 * (qval 85 x ^^^ bit (correction (ctrl x)) 0)
                        + 256 * (qval 102 x ^^^ bit (correction (ctrl x)) 1) + 512 * qval 120 x
def read79 (w : Nat) :=
  if bit w 3 = 0 then bit w 4 ^^^ bit w 7 else 1 ^^^ bit w 5 ^^^ bit w 8
def read127 (w : Nat) :=
  if bit w 3 = 0 then bit w 5 ^^^ bit w 7 else 1 ^^^ bit w 4 ^^^ bit w 8
theorem switches79 : (List.range 128).all (fun x => read79 (word x) == qval 79 x) = true := by decide
theorem switches127 : (List.range 128).all (fun x => read127 (word x) == qval 127 x) = true := by decide

-- Count all simultaneous agreements of two affine scalar comparators.
-- Each integer 0..63 consists of a 5-bit slope and a constant.
def fitCount (a b : Nat) := ((List.range 32).filter fun z =>
  correction z == parity ((z+32) &&& a) + 2*parity ((z+32) &&& b)).length
theorem cap : (List.range 64).all (fun a => (List.range 64).all (fun b => decide (fitCount a b ≤ 16))) = true := by decide
theorem sharp : fitCount 2 1 = 16 := by decide
#print axioms switches79
#print axioms switches127
#print axioms cap
#print axioms sharp
end M6Routed
