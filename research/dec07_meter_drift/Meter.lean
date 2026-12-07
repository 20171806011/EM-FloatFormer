import Lean

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace Meter

-- Integer coefficient pair a + b √2. Time unit for the unequal design is T/4.
def S := Int × Int
def add (x y : S) : S := (x.1 + y.1, x.2 + y.2)
def sub (x y : S) : S := (x.1 - y.1, x.2 - y.2)
def mul (x y : S) : S := (x.1*y.1 + 2*x.2*y.2, x.1*y.2+x.2*y.1)
def power (x : S) : Nat → S
  | 0 => (1,0)
  | n+1 => mul x (power x n)
def unequalFootprint (p : Nat) : S :=
  let inside := add (sub (power (2,-1) p) (power (2,0) p)) (power (2,1) p)
  sub (add inside inside) (sub (power (4,0) p) (power (0,0) p))

theorem unequal_moments :
    (unequalFootprint 1).1 = 0 ∧ (unequalFootprint 1).2 = 0 ∧
    (unequalFootprint 2).1 = 0 ∧ (unequalFootprint 2).2 = 0 ∧
    (unequalFootprint 3).1 = 0 ∧ (unequalFootprint 3).2 = 0 ∧
    (unequalFootprint 4).1 = -16 ∧ (unequalFootprint 4).2 = 0 := by decide

def equalFootprint (n mask p : Nat) : Int :=
  ((List.range n).map (fun j =>
    (if mask.testBit j then (1 : Int) else -1) *
      (((j : Int)+1)^p - (j : Int)^p))).sum

def quadraticSchedules (n : Nat) : List Nat :=
  (List.range (2^n)).filter fun b =>
    equalFootprint n b 1 == 0 && equalFootprint n b 2 == 0 && equalFootprint n b 3 == 0

theorem equal_no_short_quadratic :
    (List.range 7 |>.map (fun k => (quadraticSchedules (k+1)).length)) =
      [0,0,0,0,0,0,0] := by decide

theorem equal_eight_exact : quadraticSchedules 8 = [105,150] := by decide

theorem equal_eight_cubic : equalFootprint 8 105 4 = -192 := by decide

theorem four_equal_moments :
    equalFootprint 4 9 1 = 0 ∧ equalFootprint 4 9 2 = 0 ∧
    equalFootprint 4 9 3 = 12 := by decide

-- Errors here are in half-quantum units; all hypotheses are explicit.
theorem unequal_round_ceiling (e a b c d f : Int)
    (ha : -e ≤ a ∧ a ≤ e) (hb : -e ≤ b ∧ b ≤ e)
    (hc : -e ≤ c ∧ c ≤ e) (hd : -e ≤ d ∧ d ≤ e)
    (hf : -e ≤ f ∧ f ≤ e) :
    -8*e ≤ -a+2*b-2*c+2*d-f ∧ -a+2*b-2*c+2*d-f ≤ 8*e := by omega

theorem unequal_round_attains (e : Int) :
    -(-e)+2*e-2*(-e)+2*e-(-e)=8*e := by omega

theorem eight_round_ceiling (e a b d f g i j : Int)
    (ha : -e ≤ a ∧ a ≤ e) (hb : -e ≤ b ∧ b ≤ e)
    (hd : -e ≤ d ∧ d ≤ e) (hf : -e ≤ f ∧ f ≤ e)
    (hg : -e ≤ g ∧ g ≤ e) (hi : -e ≤ i ∧ i ≤ e)
    (hj : -e ≤ j ∧ j ≤ e) :
    -12*e ≤ -a+2*b-2*d+2*f-2*g+2*i-j ∧ -a+2*b-2*d+2*f-2*g+2*i-j ≤ 12*e := by omega

theorem eight_round_attains (e : Int) :
    -(-e)+2*e-2*(-e)+2*e-2*(-e)+2*e-(-e)=12*e := by omega

theorem four_round_ceiling (e a b d f : Int)
    (ha : -e ≤ a ∧ a ≤ e) (hb : -e ≤ b ∧ b ≤ e)
    (hd : -e ≤ d ∧ d ≤ e) (hf : -e ≤ f ∧ f ≤ e) :
    -6*e ≤ -a+2*b-2*d+f ∧ -a+2*b-2*d+f ≤ 6*e := by omega

#print axioms unequal_moments
#print axioms equal_no_short_quadratic
#print axioms equal_eight_exact
#print axioms equal_eight_cubic
#print axioms four_equal_moments
#print axioms unequal_round_ceiling
#print axioms unequal_round_attains
#print axioms eight_round_ceiling
#print axioms eight_round_attains
#print axioms four_round_ceiling

end Meter
