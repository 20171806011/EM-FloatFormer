import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation

namespace Round3Bench
def c (s : Fin 2) (x : Fin 9) : Nat := if s = 0 then x.val / 3 else x.val % 3
def diff (a b : Nat) : Nat := max (a-b) (b-a)
def safe (q s : Fin 2) (x y : Fin 9) : Prop :=
  c q x = c q y ∨ diff (c s x) (c s y) = 2
instance (q s : Fin 2) (x y : Fin 9) : Decidable (safe q s x y) :=
  inferInstanceAs (Decidable (_ = _ ∨ _ = _))
def cross : Fin 9 → Fin 7 := ![0,1,2,3,4,5,2,6,0]
def pre : Fin 9 → Fin 5 := ![0,1,2,3,4,3,0,1,2]
def post : Fin 9 → Fin 4 := ![0,1,0,2,3,2,0,1,0]

theorem cross_witness : ∀ (x y : Fin 9) (q : Fin 2),
    cross x = cross y → safe q (if q=0 then 1 else 0) x y := by decide

theorem pre_witness : ∀ (x y : Fin 9) (q : Fin 2),
    pre x = pre y → safe q (if (pre x).val<3 then 0 else 1) x y := by decide

theorem post_witness : ∀ (x y : Fin 9) (q : Fin 2),
    post x = post y → safe q q x y := by decide

theorem cross_only : ∀ x y, x ≠ y → safe 0 1 x y → safe 1 0 x y →
    ((x=0 ∧ y=8) ∨ (x=8 ∧ y=0) ∨ (x=2 ∧ y=6) ∨ (x=6 ∧ y=2)) := by decide

def jointPair (x y : Fin 9) : Prop :=
  (safe 0 0 x y ∨ safe 0 1 x y) ∧ (safe 1 0 x y ∨ safe 1 1 x y)
instance (x y : Fin 9) : Decidable (jointPair x y) :=
  inferInstanceAs (Decidable ((_ ∨ _) ∧ (_ ∨ _)))

theorem center_alone : ∀ x, jointPair 4 x → x=4 := by decide

def edge (p : Fin 9) : Prop := p=1 ∨ p=3 ∨ p=5 ∨ p=7
def corner (p : Fin 9) : Prop := p=0 ∨ p=2 ∨ p=6 ∨ p=8
instance (p : Fin 9) : Decidable (edge p) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))
instance (p : Fin 9) : Decidable (corner p) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

theorem edges_no_triple : ∀ x y z, edge x → edge y → edge z → x≠y → x≠z → y≠z →
    jointPair x y → jointPair x z → ¬ jointPair y z := by decide

theorem edge_pair_no_corner : ∀ x y z, edge x → edge y → corner z → x≠y →
    jointPair x y → jointPair x z → ¬ jointPair y z := by decide

theorem pre_no_triple : ∀ x y z a, x≠y → x≠z → y≠z →
    safe 0 a x y → safe 1 a x y → safe 0 a x z → safe 1 a x z →
    ¬ (safe 0 a y z ∧ safe 1 a y z) := by decide

def val (q : Fin 2) (x : Fin 9) : Int :=
  if q=0 then 5*c 0 x+13*c 1 x else 12*c 0 x
def a (x : Fin 9) : Int := val 0 x - val 1 x
def hs (s : Fin 2) (x : Fin 9) : Int := if s=0 then a x else val 1 x
def hold (q s : Fin 2) (x y : Fin 9) : Prop :=
  (hs s x-hs s y).natAbs > 12 ∨ (val q x-val q y).natAbs ≤ 4
instance (q s : Fin 2) (x y : Fin 9) : Decidable (hold q s x y) :=
  inferInstanceAs (Decidable (_ > _ ∨ _ ≤ _))
def acode : Fin 9 → Fin 3 := ![2,2,0,1,1,1,0,0,0]

theorem hold_a_witness : ∀ x y q, acode x=acode y → hold q 0 x y := by decide
theorem hold_cross_witness : ∀ x y q, c 0 x=c 0 y → hold q q x y := by decide
theorem hold_a_distinct : ∀ x y, x≠y → hold 0 0 x y →
  (a x - a y).natAbs > 12 := by decide

theorem hold_b_requires_outer : ∀ x y, x≠y → hold 0 1 x y →
  (c 0 x=0 ∧ c 0 y=2) ∨ (c 0 x=2 ∧ c 0 y=0) := by decide

#print axioms cross_witness
#print axioms pre_witness
#print axioms post_witness
#print axioms cross_only
#print axioms center_alone
#print axioms edges_no_triple
#print axioms edge_pair_no_corner
#print axioms pre_no_triple
#print axioms hold_a_witness
#print axioms hold_cross_witness
#print axioms hold_a_distinct
#print axioms hold_b_requires_outer
end Round3Bench
