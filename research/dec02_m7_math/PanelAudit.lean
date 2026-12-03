import MultiShared

namespace M7.PanelAudit
open M7.MultiShared

/-- Input pairs are (seven-bit record, multiplicity), retaining all three
questions and both potential answers. The top bit is the frozen cache. -/
abbrev Rows := List (Nat × Nat)

def correct (x mask q : Nat) : Int :=
  ((x / 2^(2*q + (mask / 2^q) % 2)) % 2 : Nat)

def score (x mask : Nat) : Int := correct x mask 0 + correct x mask 1 + correct x mask 2

def weights (rs : Rows) (policy0 policy1 bit : Nat) : List Int :=
  rs.flatMap fun (x,n) => if x / 64 = bit then
    List.replicate n (score x policy1 - score x policy0) else []

def successes (rs : Rows) (policy0 policy1 : Nat) : Int :=
  (rs.map fun (x,n) => (n : Int) * score x (if x / 64 = 0 then policy0 else policy1)).sum

/-- Each dual intercept is independent of the radius. -/
theorem dual_affine (hi lo : List Int) (k : Nat) (a b : Int) :
    dualCapacity hi lo k a b = (k : Int)*(a-b) + dualCapacity hi lo 0 a b := by
  simp [dualCapacity, Int.add_assoc]

abbrev Segment := Nat × Int × Int

/-- A segment contains its length and the two prices. Consecutive segments
start at the next unused radius. -/
def prices (hi lo : List Int) (start : Nat) : List Segment → List Int
  | [] => []
  | (n,a,b) :: rest =>
    let offset := dualCapacity hi lo 0 a b
    ((List.range' start n).map fun (k : Nat) => (k : Int)*(a-b) + offset) ++ prices hi lo (start+n) rest

def legalPrices (ss : List Segment) : Bool := ss.all fun (_,a,b) => decide (b ≤ a)

def dualCurve (g : Int) (hi lo : List Int) (down up : List Segment) : List (Int × Int) :=
  (prices hi lo 0 down).zipWith (fun d r => (g-d,g+r))
    (prices (hi.map (- ·)) (lo.map (- ·)) 0 up)

#print axioms dual_affine
end M7.PanelAudit
