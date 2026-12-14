import Std

namespace Noisy.Cross
set_option maxHeartbeats 3000000

def bucket (a b c : Nat) (x y z color : Bool) : Nat :=
  max (if x=color then a else 0)
    (max (if y=color then b else 0) (if z=color then c else 0))

def row (a b c : Nat) (x y z : Bool) :=
  bucket a b c x y z false + bucket a b c x y z true

def center (x y z : Bool) := row 3 2 1 x y z + row 1 2 3 x y z
def first (x y z : Bool) := row 2 3 1 x y z + row 2 1 3 x y z
def last (x y z : Bool) := row 3 1 2 x y z + row 1 3 2 x y z

theorem standalone_bound (x y z : Bool) :
    center x y z ≤ 10 ∧ first x y z ≤ 10 ∧ last x y z ≤ 10 := by
  cases x <;> cases y <;> cases z <;> decide

theorem standalone_common : center false true false = 10 := by decide

theorem crossed_average_upper (x y z : Bool) :
    center x y z + first x y z + last x y z ≤ 28 := by
  cases x <;> cases y <;> cases z <;> decide

theorem crossed_average_witness :
    center false true false + first false true false + last false true false = 28 := by decide

theorem crossed_deterministic_worst (x y z : Bool) :
    min (center x y z) (min (first x y z) (last x y z)) ≤ 9 := by
  cases x <;> cases y <;> cases z <;> decide

theorem crossed_worst_witness :
    min (center false true false)
      (min (first false true false) (last false true false)) = 9 := by decide

theorem crossed_balanced_lottery :
    center true false false + center false true false + center false false true = 28 ∧
    first true false false + first false true false + first false false true = 28 ∧
    last true false false + last false true false + last false false true = 28 := by decide

def plus (lo hi : Rat) (inS outS : Bool) :=
  if inS then hi else if outS then lo else 0

def minus (lo hi : Rat) (inS outS : Bool) :=
  if outS then 1-lo else if inS then 1-hi else 0

def hit (b : Bool) : Rat := if b then 1 else 0

theorem paired_outcomes (lo hi : Rat) (hs : lo ≤ hi) (inS outS : Bool) :
    plus lo hi inS outS + minus lo hi inS outS ≤ 1+(hi-lo)*hit inS := by
  cases inS <;> cases outS <;> simp [plus,minus,hit] <;> grind

theorem paired_equality (lo hi : Rat) (inS : Bool) :
    plus lo hi inS true + minus lo hi inS true = 1+(hi-lo)*hit inS := by
  cases inS <;> simp [plus,minus,hit] <;> grind

end Noisy.Cross
