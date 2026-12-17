import Lean
namespace Design

-- Five local targets, with parity even/odd/even/odd/even.
def signs : List Int := [-1,1,-1,1,-1]
def ix : List Nat := [0,1,2,3,4]
def gram (i j : Nat) : Int :=
  let s := signs[i]!
  let t := signs[j]!
  ((if i=j then 55 else -1)*614- (225+15*(s+t)+615*s*t))/4

theorem gram_values :
    ix.map (fun i => ix.map (gram i)) =
    [[8240,-56,-356,-56,-356],[-56,8225,-56,-371,-56],
     [-356,-56,8240,-56,-356],[-56,-371,-56,8225,-56],
     [-356,-56,-356,-56,8240]] := by decide

def inner (a b : List Int) : Int := ((a.zip b).map (fun (x,y) => x*y)).sum
def ga (c : List Int) : List Int := ix.map (fun i => inner (ix.map (gram i)) c)
def norm (c : List Int) : Int := inner c (ga c)

def ratioNumerator (v : List Int) (q : Int) (i : Nat) :=
  56*(gram i i*q-v[i]!*v[i]!)
def ratioDenominator (q : Int) := 8596*55*q

def symbols : List Int := [-1,0,1]
def rows (n : Nat) : List (List Int) :=
  match n with
  | 0 => [[]]
  | n+1 => symbols.flatMap (fun x => (rows n).map (x::·))
def cand : List (List Int) := (rows 5).filter (fun c => (c.find? (· != 0)) == some 1)
def best : List Int := [1,-1,-1,1,-1]

def certLower (c : List Int) : Bool :=
  let v := ga c
  let q := inner c v
  decide (0 < q) && ix.any (fun i =>
    decide (2884 * ratioDenominator q ≤ 3663 * ratioNumerator v q i))

def certUpper (c : List Int) : Bool :=
  let v := ga c
  let q := inner c v
  decide (0 < q) && ix.all (fun i =>
    decide (3663 * ratioNumerator v q i ≤ 2884 * ratioDenominator q))

theorem candidates_count : cand.length = 121 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem exact_candidate_lower : cand.all certLower = true := by decide

theorem selected_attains : cand.contains best = true ∧ certUpper best = true := by decide

-- Functional ambiguity: two calibrated vectors are annihilated by the
-- same added scalar functional, while the designated target is moved.
-- This verifies the coordinates of the rank-one construction, not its norm.
def offset (eta u d : Int) (y : Int) : Int := y+eta*u*d

theorem annihilated_calibration (eta u v a b : Int) :
    offset eta u 0 a = a ∧ offset eta v 0 b = b := by simp [offset]

theorem displacement (eta u d y : Int) :
    offset eta u d y - y = eta*u*d := by
  simp only [offset]
  omega

#print axioms gram_values
#print axioms candidates_count
#print axioms exact_candidate_lower
#print axioms selected_attains
#print axioms annihilated_calibration
#print axioms displacement
end Design
