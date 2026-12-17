import Std
namespace Gain

def value (b : Bool) : Int := if b then 1 else 0
def helps (b r : Bool) : Int := if !b && r then 1 else 0
def harms (b r : Bool) : Int := if b && !r then 1 else 0

theorem paired_identity (b r : Bool) :
    value r - value b = helps b r - harms b r := by
  cases b <;> cases r <;> decide

theorem separate_flip_from_gain (b r : Bool) :
    helps b r + harms b r = value (Bool.xor b r) := by
  cases b <;> cases r <;> decide

theorem aggregate_identity (xs : List (Bool × Bool)) :
    (xs.map (fun x => value x.2 - value x.1)).sum =
    (xs.map (fun x => helps x.1 x.2)).sum -
    (xs.map (fun x => harms x.1 x.2)).sum := by
  induction xs with
  | nil => decide
  | cons z zs ih =>
    rcases z with ⟨b,r⟩
    simp only [List.map_cons,List.sum_cons]
    have h := paired_identity b r
    omega

#print axioms paired_identity
#print axioms separate_flip_from_gain
#print axioms aggregate_identity
end Gain
