import Std

/- Exact fixed-instance check: scaled complex coordinates, no metrology axiom. -/
namespace MultiportStabilityFixture

abbrev G := Int × Int
def plus (a b : G) : G := (a.1 + b.1, a.2 + b.2)
def minus (a b : G) : G := (a.1 - b.1, a.2 - b.2)
def prod (a b : G) : G := (a.1*b.1-a.2*b.2, a.1*b.2+a.2*b.1)
def cj (a : G) : G := (a.1,-a.2)
def mul (n : Int) (a : G) : G := (n*a.1,n*a.2)
def sq (a : G) : Int := a.1*a.1+a.2*a.2

-- Complex phase d = (999999 + 2000 i) / D, tap numerators over 5.
def D : Int := 1000001
def d : G := (999999,2000)
def xP : G := (4,2)
def yP : G := (1,-2)
def xM : G := (1,2)
def yM : G := (4,-2)

def rowX (x : G) : G := prod d x
def rowY (y : G) : G := mul D y
def coh (x y : G) : G := plus (rowX x) (rowY y)
def drop3 (x y : G) : Int :=
  sq (mul 2 (coh x y)) - sq (plus (rowX x) (mul 2 (rowY y)))
def drop4 (x y : G) : Int :=
  sq (mul 2 (coh x y)) - sq (plus (mul 2 (rowX x)) (rowY y))
def denSq : Int := (10*D)*(10*D)

theorem phase_is_unit : sq d = D*D := by decide

theorem fixed_cross_products :
    prod (rowX xP) (cj (rowY yP)) = prod (rowX xM) (cj (rowY yM)) ∧
    sq (rowX xP) + sq (rowY yP) = sq (rowX xM) + sq (rowY yM) ∧
    prod (rowX yP) (cj (rowY xP)) = prod (rowX yM) (cj (rowY xM)) ∧
    sq (rowX yP) + sq (rowY xP) = sq (rowX yM) + sq (rowY xM) := by decide

-- Actual coherent coordinate difference has denominator 5 D.
theorem old_report_gap_nonzero :
    0 < sq (minus (coh xP yP) (coh xM yM)) := by decide

-- Midpoint's distance uses denominator 2·5D; this threshold is radius 1/1000.
theorem old_midpoint_inside_both_error_disks :
    sq (minus (coh xP yP) (coh xM yM))*1000*1000 < denSq ∧
    sq (minus (coh yP xP) (coh yM xM))*1000*1000 < denSq := by decide

-- W3/W4 test uses strictly greater than 3/8.
theorem opposite_indexed_edits :
    3*denSq < 8*drop3 xP yP ∧ 8*drop4 xP yP < 3*denSq ∧
    8*drop3 xM yM < 3*denSq ∧ 3*denSq < 8*drop4 xM yM := by decide

-- Independent single input's power gap = 3/5.
theorem pilot_gap : sq xP - sq xM = 15 ∧ sq yM - sq yP = 15 := by decide

#print axioms phase_is_unit
#print axioms fixed_cross_products
#print axioms old_report_gap_nonzero
#print axioms old_midpoint_inside_both_error_disks
#print axioms opposite_indexed_edits
#print axioms pilot_gap
end MultiportStabilityFixture
