import Std

namespace AdaptiveCrossed

def quadratic (a z : Int) : Int := a*z - z*z

theorem quadraticGap (a z v : Int) :
    quadratic a v - quadratic a z = (v-z)*(a-v-z) := by
  simp only [quadratic, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem atLeft (a z : Int) (ha : a ≤ 0) (hz : 0 ≤ z) :
    quadratic a z ≤ quadratic a 0 := by
  have p : 0 ≤ (0-z)*(a-0-z) := Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  rw [← quadraticGap] at p
  omega

theorem atRight (a z h : Int) (ha : h+h ≤ a) (hz : z ≤ h) :
    quadratic a z ≤ quadratic a h := by
  have p : 0 ≤ (h-z)*(a-h-z) := Int.mul_nonneg (by omega) (by omega)
  rw [← quadraticGap] at p
  omega

theorem atVertex (a z v : Int) (ha : a = v+v) :
    quadratic a z ≤ quadratic a v := by
  have h : a-v-z = v-z := by omega
  have p : 0 ≤ (v-z)*(a-v-z) := by
    rw [h]
    by_cases hsign : 0 ≤ v-z
    · exact Int.mul_nonneg hsign hsign
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  rw [← quadraticGap] at p
  omega

theorem dualAverageTimes32 (g c d : Int) :
    15*(g-c+d) + (g+c-d) + 15*(g+c+d) + (g-c-d) = 32*g+28*d := by
  omega

theorem signedInterval (d z : Int) (hz : 0 ≤ z) (h : z ≤ d) :
    0 ≤ z ∧ z ≤ d := ⟨hz,h⟩

theorem negativeSignedInterval (d z : Int) (hz : 0 ≤ z) (h : z ≤ -d) :
    d ≤ -z ∧ -z ≤ 0 := by omega

def sym (b : Bool) : Int := if b then 1 else -1

structure Point where
  x : Bool
  y : Bool
  f : Bool
  u₀ : Bool
  u₁ : Bool

def bits : List Bool := [false,true]

def points : List Point :=
  bits.flatMap fun x => bits.flatMap fun y => bits.flatMap fun f =>
    bits.flatMap fun u₀ => bits.map fun u₁ => ⟨x,y,f,u₀,u₁⟩

abbrev Report := Int × Int × Int

def report (p : Point) : Report :=
  (sym p.x + sym p.u₀, sym p.y + sym p.f,
    2*sym p.x + sym p.y - sym p.f + sym p.u₁)

def support : List Report := (points.map report).eraseDups

def d₂ (r : Report) : Int := r.2.2 - 2*r.1

def direction (r : Report) : Int :=
  if d₂ r < 0 then -1 else if d₂ r > 0 then 1 else 0

def weight (r : Report) : Nat := (d₂ r).natAbs

inductive Cell where
  | alignedSmall | alignedLarge | inwardSmall | outwardSmall | zeroAmbiguous | largeDisputed | invalid
  deriving DecidableEq

def kind (r : Report) : Cell :=
  if r.2.1.natAbs = 2 then
    if weight r = 1 then .alignedSmall else if weight r = 3 then .alignedLarge else .invalid
  else if r.2.1 ≠ 0 then .invalid
  else if weight r = 3 ∨ weight r = 5 then .largeDisputed
  else if weight r ≠ 1 then .invalid
  else if r.1 = 0 then .zeroAmbiguous
  else if r.1.natAbs ≠ 2 then .invalid
  else if 2*r.2.2 = 3*r.1 then .inwardSmall
  else if 2*r.2.2 = 5*r.1 then .outwardSmall
  else .invalid

def kc : Cell → Int × Int
  | .alignedSmall | .alignedLarge => (2,0)
  | .inwardSmall => (2,2)
  | .outwardSmall => (-2,-2)
  | .zeroAmbiguous => (0,0)
  | .largeDisputed => (2,-2)
  | .invalid => (0,0)

def z₈ : Cell → Int
  | .alignedSmall | .inwardSmall => 4
  | .alignedLarge => 8
  | .largeDisputed => 1
  | _ => 0

def fibre (r : Report) : List Point := points.filter (fun p => report p = r)

def verified (r : Report) : Bool :=
  let fibre := fibre r
  let d := direction r
  let g := kind r
  decide (g ≠ .invalid ∧ 0 < fibre.length ∧ z₈ g ≤ 4 * (weight r : Int) ∧
    (fibre.map fun p => -2*d*sym p.u₀).sum = (fibre.length : Int)*(kc g).1 ∧
    (fibre.map fun p => d*(sym p.f-sym p.y)).sum = (fibre.length : Int)*(kc g).2)

def count (c : Cell) : Nat := (points.filter fun p => kind (report p) = c).length

set_option maxRecDepth 10000 in
theorem allRawCells :
    points.length = 32 ∧ support.length = 30 ∧
    support.all verified = true ∧
    count .alignedSmall = 8 ∧ count .alignedLarge = 8 ∧
    count .inwardSmall = 2 ∧ count .outwardSmall = 2 ∧
    count .zeroAmbiguous = 4 ∧ count .largeDisputed = 8 := by decide

def gain₆₄ (p : Point) : Int :=
  let r := report p
  let n := z₈ (kind r)
  (0 - 16*direction r*sym p.u₀*n) - n*n

def common₆₄ (p : Point) : Int :=
  let r := report p
  8*direction r*z₈ (kind r)*(sym p.f+sym p.y)

def diff₆₄ (p : Point) : Int :=
  let r := report p
  8*direction r*z₈ (kind r)*(sym p.f-sym p.y)

set_option maxRecDepth 10000 in
theorem policyExact :
    (points.map gain₆₄).sum = 1112 ∧
    (points.map common₆₄).sum = 0 ∧ (points.map diff₆₄).sum = 0 ∧
    (8*48+8*64+2*104+2*0+4*0+8*1 : Int) = 1112 ∧
    (1112*256 : Int) = 139*(32*64) := by decide

theorem fixedBlendGap (a b : Int) :
    4*b*b - 7*(4*a*b-7*a*a) = (2*b-7*a)*(2*b-7*a) := by
  have h2 (v : Int) : 2*v = v+v := by omega
  have h4 (v : Int) : 4*v = v+v+v+v := by omega
  have h7 (v : Int) : 7*v = v+v+v+v+v+v+v := by omega
  simp only [h2, h4, h7, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

#print axioms quadraticGap
#print axioms atLeft
#print axioms atRight
#print axioms atVertex
#print axioms dualAverageTimes32
#print axioms signedInterval
#print axioms negativeSignedInterval
#print axioms allRawCells
#print axioms policyExact
#print axioms fixedBlendGap

end AdaptiveCrossed
