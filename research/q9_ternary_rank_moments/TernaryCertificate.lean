import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Q9Ternary

def bit (p : Prop) [Decidable p] : Int := if p then 1 else 0

/-- Threshold count coordinates: (u,v) correspond to the predicted
numbers of grades 0 and grades at most 1, (U,V) to the truth.
The endpoint flags include the absent-left and absent-right conventions. -/
theorem ternary_pair_product (u v U V : ℕ) (hv : u<v) (_hV : U≤V) :
    (bit (u≤U)+bit (U≤u ∧ u<V)-1) *
    (bit (U<v ∧ v≤V)+bit (V≤v)-1)
      = bit (U=u ∧ V=v) := by
  unfold bit
  split_ifs <;> simp_all <;> omega

/-- When there are no predicted middle grades, the two outer
endpoint flags suffice, including constant predictions. -/
theorem no_middle_product (u U V : ℕ) (hV : U≤V) :
    bit (u≤U) * bit (V≤u) = bit (U=u ∧ V=u) := by
  unfold bit
  split_ifs <;> simp_all; omega

/-- The only pair terms that survive expansion are across the two
cutpoint boundaries (duplicate rank roles can be substituted). -/
theorem expand_pair_product (A B C D : Int) :
    (A+B-1)*(C+D-1) = 1-A-B-C-D + A*C + A*D + B*C + B*D := by ring

-- The finite counterexamples preserve all the asserted margins exactly.
def state (i j k : ℕ) : Fin 3 → ℕ := fun p => if p.val=0 then i else if p.val=1 then j else k
def code (a b y : Fin 3 → ℕ) (p : Fin 3) : ℕ :=
  (if y p=a p then 1 else 0) + (if y p=b p then 2 else 0)

def old4 := state 0 0 0
def new4 := state 0 1 2
def plus4 : List (Fin 3 → ℕ) := old4 :: ([state 0 1 2,state 0 2 3,state 1 1 1,state 1 2 2] ++
  [state 0 1 2,state 0 2 3,state 1 1 1,state 1 2 2])
def minus4 : List (Fin 3 → ℕ) := old4 :: ([state 0 1 1,state 0 2 2,state 1 1 2,state 1 2 3] ++
  [state 0 1 1,state 0 2 2,state 1 1 2,state 1 2 3])

def pc (a b : Fin 3 → ℕ) (rows : List (Fin 3 → ℕ)) (i j : Fin 3) (x y : Fin 4) : Nat :=
  (rows.filter fun t => code a b t i = x.val ∧ code a b t j = y.val).length
def cc (C : Fin 3 → ℕ) (rows : List (Fin 3 → ℕ)) : Nat :=
  (rows.filter fun t => ∀ i : Fin 3, t i = C i).length
def ncorrect (C : Fin 3 → ℕ) (rows : List (Fin 3 → ℕ)) : Nat :=
  (rows.map fun t => ([0,1,2] : List (Fin 3)).countP (fun i => t i == C i)).sum

theorem four_grades_same_all_pairs :
    ∀ (i j : Fin 3) (x y : Fin 4), pc old4 new4 plus4 i j x y=pc old4 new4 minus4 i j x y := by decide

theorem four_grades_opposite_net :
    cc old4 plus4=1 ∧ cc old4 minus4=1 ∧ cc new4 plus4=2 ∧ cc new4 minus4=0 ∧
    ncorrect old4 plus4=7 ∧ ncorrect old4 minus4=7 ∧
    ncorrect new4 plus4=13 ∧ ncorrect new4 minus4=13 := by decide

-- Pad the two-rank ternary witness by one always-correct zero coordinate.
def old3 := state 0 0 0
def new3 := state 0 0 1
def plus3 : List (Fin 3 → ℕ) := old3 :: [state 0 0 1,state 0 0 1,state 0 1 2,state 0 1 2]
def minus3 : List (Fin 3 → ℕ) := old3 :: [state 0 0 2,state 0 0 2,state 0 1 1,state 0 1 1]
theorem three_grades_same_all_singles :
    ∀ (i : Fin 3) (x : Fin 4), pc old3 new3 plus3 i i x x=pc old3 new3 minus3 i i x x := by decide
theorem three_grades_opposite_net :
    cc old3 plus3=1 ∧ cc old3 minus3=1 ∧ cc new3 plus3=2 ∧ cc new3 minus3=0 ∧
    ncorrect old3 plus3=9 ∧ ncorrect old3 minus3=9 ∧
    ncorrect new3 plus3=10 ∧ ncorrect new3 minus3=10 := by decide

end Q9Ternary
#print axioms Q9Ternary.ternary_pair_product
#print axioms Q9Ternary.no_middle_product
#print axioms Q9Ternary.expand_pair_product
#print axioms Q9Ternary.four_grades_same_all_pairs
#print axioms Q9Ternary.four_grades_opposite_net
#print axioms Q9Ternary.three_grades_same_all_singles
#print axioms Q9Ternary.three_grades_opposite_net
