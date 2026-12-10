import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
namespace Rare

-- State order 00, 01, 10, 11, with common mass denominator 256.
def states : List (Bool × Bool × Nat) :=
  [(false,false,225),(false,true,15),(true,false,15),(true,true,1)]

def mass (f : Bool → Bool → Bool) (c j v : Bool) : Nat :=
  (states.filterMap fun (x,y,w) => if f x y == c && (if j then y else x) == v then some w else none).sum

def term (f : Bool → Bool → Bool) (c j : Bool) : Nat × Nat :=
  let a := mass f c j false
  let b := mass f c j true
  ((a+b)^(a+b), a^a*b^b)

def power (f : Bool → Bool → Bool) : Nat × Nat :=
  ([(false,false),(false,true),(true,false),(true,true)].map (fun (c,j) => term f c j)).foldl
    (fun (a,b) (x,y) => (a*x,b*y)) (1,1)

def tab (a b c d x y : Bool) : Bool := if x then if y then d else c else if y then b else a

def joint : Bool → Bool → Bool := fun x y => x || y

def atLeastJoint (f : Bool → Bool → Bool) : Prop :=
  (power joint).1 * (power f).2 ≤ (power f).1 * (power joint).2

instance (f : Bool → Bool → Bool) : Decidable (atLeastJoint f) :=
  inferInstanceAs (Decidable (_ ≤ _))

theorem joint_min_sum : ∀ a b c d : Bool, atLeastJoint (tab a b c d) := by decide +kernel

theorem joint_strict_coordinate :
    (power joint).1 * (power (fun x _ => x)).2 <
    (power (fun x _ => x)).1 * (power joint).2 := by decide +kernel

theorem symmetric_joint_masses : ∀ c v : Bool, mass joint c false v = mass joint c true v := by decide +kernel

theorem rare_range_comparison (p n q h loss : ℝ) (hp : 0 < p) (hn : 1 < n)
    (hq : q ≤ n*p) (hl : loss ≤ q) (hh : n*n*p < (n-1)*h) :
    loss < (1-1/n)*h := by
  have hn0 : 0 < n := by linarith
  have hu : n*p < ((n-1)*h)/n := (lt_div_iff₀ hn0).2 (by nlinarith only [hh])
  have he : ((n-1)*h)/n = (1-1/n)*h := by
    field_simp [ne_of_gt hn0] <;> ring
  exact (lt_of_le_of_lt (hl.trans hq) hu).trans_eq he

end Rare
#print axioms Rare.joint_min_sum
#print axioms Rare.joint_strict_coordinate
#print axioms Rare.symmetric_joint_masses
#print axioms Rare.rare_range_comparison
