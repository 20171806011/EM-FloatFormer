import Std

namespace JointPilotFixture

/- Scenario-specific powers expressed in hundredths after unit-energy budgeting.
   Matched phase d common to the two intact upstream blocks drops out of powers. -/
abbrev G := Int × Int
def x (high : Bool) : G := (if high then 4 else 1, 2)
def shift90 (w : G) : G := (-w.2,w.1)
def add (z w : G) : G := (z.1+w.1,z.2+w.2)
def sub (z w : G) : G := (z.1-w.1,z.2-w.2)
def norm2 (z : G) : Int := z.1*z.1+z.2*z.2
def independent (a b : Bool) : G := (2*norm2 (x a),2*norm2 (x b))
def separated (a b : Bool) : G := (norm2 (x a),norm2 (x b))
def joint (quad a b : Bool) : G :=
  let p := x a
  let q := if quad then shift90 (x b) else x b
  (norm2 (add p q),norm2 (sub p q))
def gap (z w : G) : Nat := max (z.1-w.1).natAbs (z.2-w.2).natAbs
def pairs (f : Bool → Bool → G) : List Nat :=
  [gap (f false false) (f false true), gap (f false false) (f true false),
   gap (f false false) (f true true), gap (f false true) (f true false),
   gap (f false true) (f true true), gap (f true false) (f true true)]

theorem independent_min_gap : (pairs independent).foldl min 100 = 30 := by decide
theorem separate_min_gap : (pairs separated).foldl min 100 = 15 := by decide
theorem same_phase_mixed_worlds_identical :
    joint false true false = (41,9) ∧ joint false false true = (41,9) := by decide
theorem quadrature_centers :
    joint true false false = (10,10) ∧ joint true false true = (37,13) ∧
    joint true true false = (13,37) ∧ joint true true true = (40,40) := by decide
theorem quadrature_min_gap : (pairs (joint true)).foldl min 100 = 24 := by decide

theorem reading_budget_reversal :
    (pairs separated).foldl min 100 ≤ 2*10 ∧ 2*10 < (pairs (joint true)).foldl min 100 := by decide
theorem shared_offset_recovers_alias :
    add (joint true false false) (15,15) = (25,25) ∧
    add (joint true true true) (-15,-15) = (25,25) := by decide

#print axioms independent_min_gap
#print axioms separate_min_gap
#print axioms same_phase_mixed_worlds_identical
#print axioms quadrature_centers
#print axioms quadrature_min_gap
#print axioms reading_budget_reversal
#print axioms shared_offset_recovers_alias
end JointPilotFixture
