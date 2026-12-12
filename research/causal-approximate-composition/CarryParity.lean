import CarryBands

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J : Type} [Fintype I] [Fintype J]

def independentLaw (p : Law I) (q : Law J) : Law (I × J) where
  p u := p.p u.1*q.p u.2
  nn u := mul_nonneg (p.nn _) (q.nn _)
  total := by rw [Fintype.sum_prod_type];simp [← mul_sum,p.total,q.total]

def addTrial (B : Pair J) : Pair (Bool × J) where
  left := independentLaw standard.left B.left
  right := independentLaw standard.right B.right

theorem add_trial (B : Pair J) :
    tail (addTrial B) = step standard (tail B) := by
  funext u v
  simp only [tail,addTrial,independentLaw,Fintype.sum_prod_type,step,mul_assoc]

def Fourths (x y : ℝ) := ∃ m : ℕ, x = 4^m*y ∨ y = 4^m*x

theorem fourths_symm {x y : ℝ} (h : Fourths x y) : Fourths y x := by
  obtain ⟨m,e⟩ := h
  exact ⟨m,e.symm⟩

theorem fourths_mul {x y : ℝ} (h : Fourths x y) : Fourths (4*x) y := by
  obtain ⟨m,e|e⟩ := h
  · exact ⟨m+1,Or.inl (by rw [e,pow_succ];ring)⟩
  cases m with
  | zero =>
    simp only [pow_zero,one_mul] at e
    exact ⟨1,Or.inl (by rw [e,pow_one])⟩
  | succ m =>
    rw [pow_succ] at e
    exact ⟨m,Or.inr (by rw [e];ring)⟩

theorem fourths_scale {x y : ℝ} (h : Fourths x y) (c : ℝ) : Fourths (c*x) (c*y) := by
  obtain ⟨m,e|e⟩ := h
  · exact ⟨m,Or.inl (by rw [e];ring)⟩
  · exact ⟨m,Or.inr (by rw [e];ring)⟩

theorem fourths_gap {x y : ℝ} (h : Fourths x y) (a : 0 ≤ x) (b : 0 ≤ y) :
    x = y ∨ 4*x ≤ y ∨ 4*y ≤ x := by
  obtain ⟨m,h⟩ := h
  cases m with
  | zero =>
    simp only [pow_zero,one_mul] at h
    exact Or.inl (h.elim id Eq.symm)
  | succ m =>
    have p : (4:ℝ) ≤ 4^(m+1) := by
      rw [pow_succ]
      linarith [one_le_pow₀ (show (1:ℝ) ≤ 4 by norm_num) (n := m)]
    rcases h with h|h
    · exact Or.inr (Or.inr ((mul_le_mul_of_nonneg_right p b).trans_eq h.symm))
    · exact Or.inr (Or.inl ((mul_le_mul_of_nonneg_right p a).trans_eq h.symm))

def EvenRows (B : Pair J) :=
  (∀ j, Fourths (B.left.p j) (B.right.p j)) ∧
  ∃ j, B.left.p j = B.right.p j ∧ 0 < B.left.p j

def OddRows (B : Pair J) :=
  (∀ j, 2*B.left.p j ≤ B.right.p j ∨ 2*B.right.p j ≤ B.left.p j) ∧
  (∃ j, B.left.p j = 2*B.right.p j ∧ 0 < B.right.p j) ∧
  (∃ j, B.right.p j = 2*B.left.p j ∧ 0 < B.left.p j)

theorem to_odd {B : Pair J} (e : EvenRows B) : OddRows (addTrial B) := by
  obtain ⟨f,i,t,p⟩ := e
  refine ⟨?_,⟨(true,i),?_⟩,⟨(false,i),?_⟩⟩
  · rintro ⟨b,j⟩
    have a := B.left.nn j
    have c := B.right.nn j
    cases b <;> norm_num [addTrial,independentLaw,standard,toss] <;>
      rcases fourths_gap (f j) a c with u|u|u <;> first | left; linarith | right; linarith
  all_goals
    norm_num [addTrial,independentLaw,standard,toss]
    constructor <;> linarith

theorem two_more {B : Pair J} (e : EvenRows B) : EvenRows (addTrial (addTrial B)) := by
  obtain ⟨f,i,t,p⟩ := e
  refine ⟨?_,⟨(true,false,i),?_⟩⟩
  · rintro ⟨b,b',j⟩
    have h := f j
    cases b <;> cases b' <;> norm_num [addTrial,independentLaw,standard,toss]
    · convert fourths_scale (fourths_symm (fourths_mul (fourths_symm h))) (1/9) using 1 <;> ring
    · convert fourths_scale h (2/9) using 1 <;> ring
    · convert fourths_scale h (2/9) using 1 <;> ring
    · convert fourths_scale (fourths_mul h) (1/9) using 1 <;> ring
  norm_num [addTrial,independentLaw,standard,toss]
  constructor <;> linarith

end Carry

#print axioms Carry.add_trial
#print axioms Carry.fourths_symm
#print axioms Carry.fourths_mul
#print axioms Carry.fourths_scale
#print axioms Carry.fourths_gap
#print axioms Carry.to_odd
#print axioms Carry.two_more
