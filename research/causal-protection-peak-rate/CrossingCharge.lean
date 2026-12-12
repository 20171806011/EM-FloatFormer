import Oscillation
namespace Reveal
open Finset
open scoped Classical
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem terminal_distance (x : K) (box : |x|≤1) (c : Bool) :
    |x-signBit c|=loss x c := by
  have a := abs_le.mp box
  cases c
  · simp [signBit,loss]
    rw [abs_of_nonneg (by linarith)]
    ring
  · simp [signBit,loss]
    rw [abs_of_nonpos (by linarith)]
    ring

theorem polarity (x : K) (box : |x|≤1) (c : Bool) :
    (1≤|x-signBit c| → |x-signBit c|=1+|x|) ∧
    (|x-signBit c|<1 → |x-signBit c|=1-|x|) := by
  rw [terminal_distance x box]
  cases c <;> simp [loss,signBit] <;>
    rcases le_total 0 x with p|p <;>
    first | (rw [abs_of_nonneg p];constructor <;> intro h <;> linarith)
          | (rw [abs_of_nonpos p];constructor <;> intro h <;> linarith)

theorem crossing_charge {A x y b : K} (wide : 1≤A) (c : Bool)
    (parent : |x|≤1) (child : |y|≤1) (adverse : 1≤|x-signBit c|)
    (step : |x-y|≤1) (base : A*(1-|y|)≤b)
    (recurse : 1≤|y-signBit c| → A+|y|≤b) :
    1+A*|x|≤|x-y|+b := by
  rcases le_or_gt 1 |y-signBit c| with again|cross
  · have a := recurse again
    have z := abs_sub_le x y 0
    simp only [sub_zero] at z
    have h := mul_nonneg (sub_nonneg.mpr wide) (sub_nonneg.mpr parent)
    nlinarith
  have a := (polarity x parent c).1 adverse
  have d := (polarity y child c).2 cross
  have h := abs_sub_le x y (signBit c)
  have g : 0≤1-|x|-|y| := by linarith
  have f := mul_nonneg (sub_nonneg.mpr wide) g
  nlinarith

theorem collect_charge {O : Type} [Fintype O] (w : O → K) (x : K) (i : O)
    (base : ∀ a, 1-|x|≤w a) (peak : 1+(Fintype.card O:K)*|x|≤w i) :
    (Fintype.card O:K)+|x|≤∑ a,w a := by
  have h : (∑ a : O, ((1-|x|)+(if i=a then ((Fintype.card O:K)+1)*|x| else 0)))≤
      ∑ a,w a := by
    apply sum_le_sum
    intro a _
    by_cases e : i=a
    · subst a
      rw [ite_eq_left rfl]
      linarith
    rw [ite_eq_right e,add_zero]
    exact base a
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq,ite_eq_left (mem_univ i)] at h
  linarith

#print axioms terminal_distance
#print axioms polarity
#print axioms crossing_charge
#print axioms collect_charge
end Reveal
