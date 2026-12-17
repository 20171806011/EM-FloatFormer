import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Errata

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem common_real (x y e : F) (_h : 0 ≤ e) :
    (∃ r : F, |r-x| ≤ e ∧ |r-y| ≤ e) ↔ |x-y| ≤ 2*e := by
  constructor
  · rintro ⟨r,hx,hy⟩
    have hh := abs_add_le (x-r) (r-y)
    have hs : x-r+(r-y)=x-y := by ring
    rw [hs, abs_sub_comm x r] at hh
    linarith
  · intro hxy
    refine ⟨(x+y)/2,?_,?_⟩ <;> apply abs_le.mpr <;> have hbr := abs_le.mp hxy <;> constructor <;> linarith

theorem scaled_hold (as bs xs ys : F) :
    (∀ r : F, |r-as/52| ≤ 6/52 → |r-bs/52| ≤ 6/52 → |xs/52-ys/52| ≤ 2*(4/52)) ↔
    (12 < |as-bs| ∨ |xs-ys| ≤ 8) := by
  have eq (u v : F) : |u/52-v/52| = |u-v|/52 := by
    rw [← sub_div]
    by_cases h : 0 ≤ u-v
    · rw [abs_of_nonneg h, abs_of_nonneg (div_nonneg h (by positivity))]
    · have hn : u-v ≤ 0 := le_of_lt (lt_of_not_ge h)
      rw [abs_of_nonpos hn, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hn (by positivity)), neg_div]
  constructor
  · intro h
    by_cases z : 12 < |as-bs|
    · exact Or.inl z
    · have hz : |as/52-bs/52| ≤ 2*(6/52) := by rw [eq]; linarith
      obtain ⟨r,h₁,h₂⟩ := (common_real _ _ _ (by norm_num)).mpr hz
      apply Or.inr
      have hh := h r h₁ h₂
      rw [eq] at hh
      linarith
  · rintro (h|h) r h₁ h₂
    · have hh := (common_real _ _ _ (by norm_num)).mp ⟨r,h₁,h₂⟩
      rw [eq] at hh; linarith
    · rw [eq]; linarith

def x (z : Fin 9) : Int := (5*(z.val/3)+13*(z.val%3) : Nat)
def y (z : Fin 9) : Int := (12*(z.val/3) : Nat)
def a (z : Fin 9) : Int := x z-y z
def b (z : Fin 9) : Int := y z
def V (q : Fin 2) (z : Fin 9) : Int := if q=0 then x z else y z
def S (s : Fin 2) (z : Fin 9) : Int := if s=0 then a z else b z
def good (q s : Fin 2) (z w : Fin 9) : Prop :=
  (S s z-S s w).natAbs>12 ∨ (V q z-V q w).natAbs ≤ 8
instance (q s : Fin 2) (z w : Fin 9) : Decidable (good q s z w) :=
  inferInstanceAs (Decidable (_ > _ ∨ _ ≤ _))

theorem old_counterexample :
    good 0 0 0 3 ∧ good 0 1 0 3 ∧ (a 0-a 3).natAbs = 7 ∧
    (b 0-b 3).natAbs=12 ∧ (x 0-x 3).natAbs=5 := by decide

theorem when_second_A : ∀ z w, z≠w → good 1 0 z w →
    (a z-a w).natAbs > 12 := by decide

theorem when_AB : ∀ z w, z≠w → good 0 0 z w → good 1 1 z w →
    (a z-a w).natAbs > 12 := by decide

theorem when_BB : ∀ z w, z≠w → good 0 1 z w → good 1 1 z w →
    ((z.val/3=0 ∧ w.val/3=2) ∨ (z.val/3=2 ∧ w.val/3=0)) := by decide

def aCode : Fin 9 → Fin 3 := ![2,2,0,1,1,1,0,0,0]
theorem upper_three_A : ∀ z w q, aCode z=aCode w → good q 0 z w := by decide
theorem upper_three_cross : ∀ z w q, z.val/3=w.val/3 → good q q z w := by decide

-- Physical boundary samples in units of 1/16.
def atom (i : Fin 4) : ℕ := ![1,8,9,16] i
def band (i : Fin 4) : ℕ := ![0,1,1,2] i
def sig (v : Fin 16) : ℕ × ℕ :=
    (band ⟨v.val/4,by omega⟩, band ⟨v.val%4,by omega⟩)
def pos (v : Fin 16) (i : Fin 2) : ℕ :=
    atom (if i=0 then ⟨v.val/4,by omega⟩ else ⟨v.val%4,by omega⟩)
def dist (n m : ℕ) := max (n-m) (m-n)
def comp (z w : Fin 16) : Prop :=
    (dist (pos z 0) (pos w 0)>7 ∨ dist (pos z 1) (pos w 1)≤2) ∧
    (dist (pos z 1) (pos w 1)>7 ∨ dist (pos z 0) (pos w 0)≤2)
instance (z w : Fin 16) : Decidable (comp z w) :=
  inferInstanceAs (Decidable ((_ > _ ∨ _ ≤ _) ∧ (_ > _ ∨ _ ≤ _)))

theorem cross_different : ∀ z w, sig z ≠ sig w → comp z w →
  (dist (pos z 0) (pos w 0)>7 ∧ dist (pos z 1) (pos w 1)>7) := by decide

theorem comp_signature_cap : ∀ x y z, sig x≠sig y → sig x≠sig z → sig y≠sig z →
    comp x y → comp x z → ¬ comp y z := by decide

theorem multi_signature_fiber : ∀ x y z, x≠y → sig x=sig y → sig x≠sig z →
    comp x z → ¬ comp y z := by decide

#print axioms common_real
#print axioms scaled_hold
#print axioms old_counterexample
#print axioms when_second_A
#print axioms when_AB
#print axioms when_BB
#print axioms upper_three_A
#print axioms upper_three_cross
#print axioms cross_different
#print axioms comp_signature_cap
#print axioms multi_signature_fiber
end Errata
