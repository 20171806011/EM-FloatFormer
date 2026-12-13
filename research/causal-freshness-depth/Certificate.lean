import PairRank
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace Revision

variable {n r : ℕ} {A : Type} {T : A → Square n} {x y : Vec n}

def path (T : A → Square n) (x : Vec n) : List A → Vec n
  | [] => x
  | o::a => mul (T o) (path T x a)

def Supported (T : A → Square n) (x : Vec n) := ∀ a, 0 < path T x a 0
def EqualReport (r : ℕ) (x y : Vec n) := ∀ i : Ix n, i.val ≤ r → x i/x 0 = y i/y 0
def EqualAlong (T : A → Square n) (r : ℕ) (x y : Vec n) (a : List A) :=
  EqualReport r (path T x a) (path T y a)

theorem captured (u : 0 < x 0) (v : 0 < y 0) :
    EqualReport r x y ↔ safe r (pair x y) := by
  constructor
  · intro h
    refine ⟨fun i j => by unfold pair; ring,?_⟩
    intro i j a b
    have g := (div_eq_div_iff u.ne' v.ne').mp (h i a)
    have e := (div_eq_div_iff u.ne' v.ne').mp (h j b)
    apply mul_right_cancel₀ v.ne'
    unfold pair
    linear_combination y j*g-y i*e
  intro f i a
  have z := f.2 i 0 a (Nat.zero_le _)
  exact (div_eq_div_iff u.ne' v.ne').mpr (sub_eq_zero.mp z)

def witness (T : A → Square n) (x y : Vec n) (a : List A) :=
  pair (path T x a) (path T y a)

theorem witness_step (T : A → Square n) (x y : Vec n) (a : List A) (o : A) :
    witness T x y (o::a) = lift (T o) (witness T x y a) := pair_update _ _ _

theorem all_words (p : Supported T x) (q : Supported T y) :
    (∀ a, EqualAlong T r x y a) ↔
    (∀ a, a.length ≤ depth n r → EqualAlong T r x y a) := by
  refine ⟨fun h a _ => h a,?_⟩
  intro e
  have g (a : List A) (b : a.length ≤ depth n r) : safe r (witness T x y a) :=
    (captured (p a) (q a)).mp (e a b)
  intro a
  have z := finite_certificate (T:=fun o => lift (T o)) (witness_step T x y) (depth_bound g) a
  exact (captured (p a) (q a)).mpr (safe_span g z)

theorem mismatch_at_most (p : Supported T x) (q : Supported T y)
    (u : ∃ a, ¬EqualAlong T r x y a) :
    ∃ a, a.length ≤ depth n r ∧ ¬EqualAlong T r x y a := by
  by_contra! g
  obtain ⟨a,e⟩ := u
  exact e ((all_words p q).mpr g a)

def brier (p t : ℝ) := (1-p)*t^2+p*(1-t)^2

theorem charge (p t : ℝ) : brier p t - brier p p = (t-p)^2 := by
  unfold brier; ring

theorem exact_score (p t : ℝ) : brier p t = brier p p ↔ t=p := by
  rw [← sub_eq_zero,charge,sq_eq_zero_iff,sub_eq_zero]

theorem observable (c d a b : ℝ) (p : 0 < c) (q : 0 < d) :
    a/c=b/d ↔ a*d-b*c=0 := by rw [div_eq_div_iff p.ne' q.ne', sub_eq_zero]

end Revision

#print axioms Revision.captured
#print axioms Revision.witness_step
#print axioms Revision.all_words
#print axioms Revision.mismatch_at_most
#print axioms Revision.charge
#print axioms Revision.exact_score
#print axioms Revision.observable
