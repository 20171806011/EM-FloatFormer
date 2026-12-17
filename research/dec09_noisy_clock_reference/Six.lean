import Std
namespace Six

/-- Six-bit masks for all subsets; bit x is phase x. Addition of x rotates the mask. -/
def pts := List.range 6
def sets := List.range 64
def members (a : Nat) := pts.filter (fun x => a.testBit x)
def rot (b x : Nat) := ((b * 2^x) % 64) ||| (b / 2^(6-x))
def fit (a b : Nat) := ((members a).foldl (fun s x => s ||| rot b x) 0) != 63
def sel (a : Nat) := (a &&& 21 == 0 || a &&& 42 == 0) && (members a).length ≤ 2
def diag (x : Nat) := rot 7 x   -- a three-point consecutive interval
def pairs := pts.map (fun x => rot 5 x)  -- all six distance-two pairs
def antiFree (s : Nat) := (s &&& rot s 3) == 0
def misses (s b : Nat) := s &&& b == 0

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- An old cell which can coexist with the two ambiguous triples and each diagonal
has one parity and at most two elements. -/
theorem old_cell_screen :
    sets.all (fun a => !(fit a 21 && fit a 42 && pts.all (fun x => fit a (diag x))) ||
      sel a) = true := by decide

/-- One two-element old cell forces different bridge messages on all six diagonal inputs. -/
theorem separate_diagonals :
    pairs.all (fun a => pts.all (fun i => pts.all (fun j =>
      i == j || !(fit a ((diag i) ||| (diag j)))))) = true := by decide

/-- Every antipodal-free set misses either 0 or 3, and also misses some distance-two pair. -/
theorem delivery_certificates :
    sets.all (fun s => !(antiFree s) || ((misses s 1 || misses s 8) &&
      pairs.any (fun p => misses s p))) = true := by decide

/-- The four specified old cells partition the circle; the six possible distance-two
exclusions each work for every one of these cells. Bits 5,16,10,32 are {0,2},{4},{1,3},{5}. -/
theorem four_old_certificate :
    ((5 ||| 16 ||| 10 ||| 32 : Nat) == 63 &&
      [5,16,10,32].all (fun a => pairs.all (fun p => fit a (63-p)))) = true := by decide

/-- Exact old phase and one absent residue suffice at r=2. -/
theorem exact_old_certificate :
    pts.all (fun x => [1,8].all (fun p => fit (2^x) (63-p))) = true := by decide

#print axioms old_cell_screen
#print axioms separate_diagonals
#print axioms delivery_certificates
#print axioms four_old_certificate
#print axioms exact_old_certificate
end Six
