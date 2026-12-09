import Std
set_option autoImplicit false

namespace RevisionObjective

-- Unit PSK multiplied by 2: a,b,c,d ↦ (a+b√2,c+d√2).
def point : Nat → Int × Int × Int × Int
  | 0 => ( 2, 0, 0, 0)
  | 1 => ( 0, 1, 0, 1)
  | 2 => ( 0, 0, 2, 0)
  | 3 => ( 0,-1, 0, 1)
  | 4 => (-2, 0, 0, 0)
  | 5 => ( 0,-1, 0,-1)
  | 6 => ( 0, 0,-2, 0)
  | _ => ( 0, 1, 0,-1)

def risk : Nat → Int
  | 1 | 2 | 5 | 6 => 1
  | _ => -1

def aug (a b : Int × Int × Int × Int) : Int × Int × Int × Int :=
  (a.1+b.1, a.2.1+b.2.1, a.2.2.1+b.2.2.1, a.2.2.2+b.2.2.2)

def selected (m : Nat) : List Nat := (List.range 8).filter (fun k => m.testBit k)

def obs (mask : Nat) : Int × Int × Int × Int :=
  let ids := selected mask
  let (x,y,z,w) := (ids.map point).foldl aug (0,0,0,0)
  let h := (ids.map risk).foldl (·+·) 0
  let k : Int := ids.length
  (k*(8-k), x*x+2*y*y+z*z+2*w*w, 2*(x*y+z*w), h*h)

def poly (m : Nat) : Int × Int :=
  let (d,a,b,h2) := obs m
  (2*(d-h2-a), d-h2-2*b)

def cap (m : Nat) : Bool :=
  let (a,b) := poly m
  decide (0 ≤ a+b ∧ 0 ≤ a+2*b)

def hemisphere (i : Nat) : Nat :=
  (List.range 4).foldl (fun m d => m + 2^((i+d)%8)) 0

def hemis : List Nat := (List.range 8).map hemisphere

def normalizedWavePerfect (m : Nat) : Bool :=
  let (d,a,b,_) := obs m
  d != 0 && 8*a == 2*d*4 && 8*b == d*4

def normalizedEffectPerfect (m : Nat) : Bool :=
  let (d,_,_,h2) := obs m
  d != 0 && d == h2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mixture_cap_all_masks : ((List.range 256).all cap) = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem exact_hemisphere_maximizers :
    ((List.range 256).all fun m => normalizedWavePerfect m == hemis.contains m) = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem exact_risk_maximizers :
    ((List.range 256).filter normalizedEffectPerfect) = [102,153] := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem all_wave_optima_erase_risk :
    hemis.all (fun m => (obs m).2.2.2 == 0) = true := by decide

theorem effect_optima_erase_coherent_mean :
    obs 102 = (16,0,0,16) ∧ obs 153 = (16,0,0,16) := by decide

theorem adjacent_control :
    obs 6 = (12,8,4,4) ∧ poly 6 = (0,0) := by decide

-- Denominator 64: with p=1/8 or 3/8, scalar Brier, not vector Brier.
theorem proper_loss_numerators :
    ((1:Nat)*7+3*5)/2 = 11 ∧ 2*6 = 12 ∧ 12-11 = (1:Nat) := by decide

theorem pmf_deltas (p q : Int) : p*(1-q)*(1-q)+(1-p)*q*q =
    p*(1-p)+(p-q)*(p-q) := by
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,
    Int.mul_assoc,Int.mul_left_comm,Int.mul_comm,Int.mul_one,Int.one_mul]
  omega

#print axioms mixture_cap_all_masks
#print axioms exact_hemisphere_maximizers
#print axioms exact_risk_maximizers
#print axioms all_wave_optima_erase_risk
#print axioms effect_optima_erase_coherent_mean
#print axioms adjacent_control
#print axioms proper_loss_numerators
#print axioms pmf_deltas

end RevisionObjective
