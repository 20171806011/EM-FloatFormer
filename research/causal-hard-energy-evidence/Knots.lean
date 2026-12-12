import Lab

namespace Hard

abbrev Weights := ℕ × ℕ

/-- Raw channel numerator pairs. Both denominators are 720. -/
def s13 : List Weights := [(225,15),(15,225),(200,40),(40,200),(150,90),(90,150)]
def l13 : List Weights := [(225,15),(15,225),(200,40),(40,200),(168,72),(72,168)]

def rows (k : List Weights) : ℕ → List Weights
  | 0 => [(1,1)]
  | n+1 => (rows k n).flatMap (fun a => k.map fun b => (a.1*b.1,a.2*b.2))

def knot (v : Weights) : Weights :=
  let g := Nat.gcd v.1 v.2
  (max v.1 v.2 / g,(v.1+v.2) / g)

def strikes (m : ℕ) :=
  ((1,2) :: (rows s13 (m+1) ++ rows l13 m).map knot).eraseDups

def quote (a : Weights) (r : List Weights) : ℕ :=
  r.foldl (fun z v => z + (a.2 * max v.1 v.2 - a.1 * (v.1+v.2))) 0

def passes (m : ℕ) : Bool :=
  (strikes m).all fun a => 720 * quote a (rows l13 m) ≤ quote a (rows s13 (m+1))

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem block_one : (strikes 1).length = 11 ∧ passes 1 = true := by decide +kernel

theorem block_two : (strikes 2).length = 24 ∧ passes 2 = true := by decide +kernel

theorem block_three : (strikes 3).length = 45 ∧ passes 3 = true := by decide +kernel

end Hard
#print axioms Hard.block_one
#print axioms Hard.block_two
#print axioms Hard.block_three
