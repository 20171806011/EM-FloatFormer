import Std
set_option autoImplicit false
namespace MatchedCounts

def hit (x : Bool) : Nat := if x then 1 else 0

abbrev Case := Bool × Bool × Bool

def cnt (q : Case → Bool) : List Case → Nat
  | [] => 0
  | x::xs => hit (q x)+cnt q xs

def first (x : Case) := x.1
def second (x : Case) := x.2.1
def third (x : Case) := x.2.2
def scopedHit (x : Case) := x.1 && x.2.1 && !x.2.2
def bothReverse (x : Case) := x.1 && x.2.1 && x.2.2

theorem overlap_pointwise (x : Case) :
    hit (first x)+hit (second x) ≤ 1+hit (third x)+hit (scopedHit x) := by
  rcases x with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem overlap_certificate (xs : List Case) :
    cnt first xs+cnt second xs ≤ xs.length+cnt third xs+cnt scopedHit xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
      have hp := overlap_pointwise x
      simp only [cnt,List.length_cons]
      omega

theorem flip_pointwise (x : Case) :
    hit (first x)+hit (second x)+hit (third x) ≤ 2+hit (bothReverse x) := by
  rcases x with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem flip_certificate (xs : List Case) :
    cnt first xs+cnt second xs+cnt third xs ≤ 2*xs.length+cnt bothReverse xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
      have hp := flip_pointwise x
      simp only [cnt,List.length_cons]
      omega

theorem deterministic_cues_cannot_answer_opposites {X : Type}
    (f : X → Bool) (x y : X) (h : x=y) :
    ¬ (f x = true ∧ f y = false) := by
  intro hh
  rw [h,hh.2] at hh
  simp at hh

theorem pinned_integer_bounds :
    (473:Nat)+510-512-174=297 ∧
    (303:Nat)+484-512-0=275 ∧
    (510:Nat)+1019-2*512=505 ∧
    (484:Nat)+993-2*512=453 := by decide

#print axioms overlap_certificate
#print axioms flip_certificate
#print axioms deterministic_cues_cannot_answer_opposites
#print axioms pinned_integer_bounds
end MatchedCounts
