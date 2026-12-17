import Std
namespace GaussianFour
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def scale : Nat := 10^12
def grid : Nat := 400
def expN : Nat := 2^16
def base : Nat := 2 * grid^2 * expN
def den : Nat := scale * 1000 * grid

def roundDiv (upper : Bool) (a b : Nat) : Nat :=
  (a + if upper then b-1 else 0) / b

def expBounds (upper : Bool) (z : Nat) : Nat :=
  let initial := if upper then roundDiv true (scale*base) (base+z*z)
    else roundDiv false (scale*(base-z*z)) base
  (List.range 16).foldl (fun v _ => roundDiv upper (v*v) scale) initial

def density (upper : Bool) (a b m : Int) : Nat :=
  let p := (a-m).natAbs
  let q := (b-m).natAbs
  if upper then
    400 * expBounds true (if a ≤ m ∧ m ≤ b then 0 else min p q)
  else 398 * expBounds false (max p q)

def intervalSum (a b : Int) (f : Int → Int → Nat) : Nat :=
  let len := (b-a).toNat
  ((List.range ((len+3)/4)).map (fun (i : Nat) =>
    let l := a+4*(i : Int)
    let r := min (l+4) b
    (r-l).toNat * f l r)).sum

def sc : Nat := den - intervalSum (-400) 400 (fun a b => density false a b 0)
def so : Nat := intervalSum (-400) 400 (fun a b => density true a b 570)
def sm : Nat := den/2 - intervalSum 0 285 (fun a b => density false a b 0)

def joint : Nat := intervalSum (-2800) (1710+2800) (fun a b =>
  min (density false a b 0 + density false a b 1140)
      (density false a b 570 + density false a b 1710))

theorem center_cert : 3 * sc < den := by decide
theorem offcenter_cert : 3 * so < den := by decide
theorem monotone_cert : 3 * sm < den := by decide
theorem bayes_cert : 4 * den < 3 * joint := by decide
theorem norm_lower_pi22_7 : 2 * 22 * 398^2 < 7 * 1000^2 := by decide
theorem norm_upper_pi333_106 : 106 * 1000^2 < 2 * 333 * 400^2 := by decide

#print axioms center_cert
#print axioms offcenter_cert
#print axioms monotone_cert
#print axioms bayes_cert
#print axioms norm_lower_pi22_7
#print axioms norm_upper_pi333_106

end GaussianFour
