import Anchor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Q10Power
open Complex

noncomputable def evalFour (a b c d z : ℂ) : ℂ := a+b*z+c*z^2+d*z^3

theorem unit_mixed_powers (z : ℂ) (hz : normSq z=1) :
    z^3*bar z=z^2 ∧ z^3*(bar z)^2=z ∧ z^3*(bar z)^3=1 := by
  have h := unit_mul_bar z hz
  refine ⟨?_,?_,?_⟩
  · calc
      z^3*bar z=z^2*(z*bar z) := by ring
      _=z^2 := by rw [h,mul_one]
  · calc
      z^3*(bar z)^2=z*(z*bar z)^2 := by ring
      _=z := by rw [h,one_pow,mul_one]
  · calc
      z^3*(bar z)^3=(z*bar z)^3 := by ring
      _=1 := by rw [h,one_pow]

theorem evaluate_reflected_four (a b c d m z : ℂ) (hz : normSq z=1) :
    evalFour (m*bar d) (m*bar c) (m*bar b) (m*bar a) z =
      m*z^3*bar (evalFour a b c d z) := by
  obtain ⟨h1,h2,h3⟩ := unit_mixed_powers z hz
  unfold evalFour
  simp only [bar,map_add,map_mul,map_pow] at *
  calc
    _ = m*((starRingEnd ℂ) a*z^3+(starRingEnd ℂ) b*z^2+(starRingEnd ℂ) c*z+(starRingEnd ℂ) d) := by ring
    _ = m*((starRingEnd ℂ) a*z^3+(starRingEnd ℂ) b*(z^3*(starRingEnd ℂ) z)+
              (starRingEnd ℂ) c*(z^3*((starRingEnd ℂ) z)^2)+
              (starRingEnd ℂ) d*(z^3*((starRingEnd ℂ) z)^3)) := by rw [h1,h2,h3,mul_one]
    _ = _ := by ring

theorem four_reflection_preserves_power (a b c d m z : ℂ) (hm : normSq m=1) (hz : normSq z=1) :
    normSq (evalFour (m*bar d) (m*bar c) (m*bar b) (m*bar a) z) =
      normSq (evalFour a b c d z) := by
  rw [evaluate_reflected_four _ _ _ _ _ _ hz]
  simp [normSq_mul,map_pow,hm,hz,normSq_conj]

structure Five where
  x0 : ℂ
  x1 : ℂ
  x2 : ℂ
  x3 : ℂ
  x4 : ℂ

noncomputable def evalFive (x : Five) (z : ℂ) : ℂ :=
  x.x0+x.x1*z+x.x2*z^2+x.x3*z^3+x.x4*z^4

noncomputable def convolve (a b c d p : ℂ) : Five :=
  ⟨a,b+p*a,c+p*b,d+p*c,p*d⟩

theorem eval_conv (a b c d p z : ℂ) :
    evalFive (convolve a b c d p) z = (1+p*z)*evalFour a b c d z := by
  unfold evalFive convolve evalFour
  ring

theorem preserve_power_under_common_factor (a b c d p m z : ℂ)
    (hm : normSq m=1) (hz : normSq z=1) :
    normSq (evalFive (convolve (m*bar d) (m*bar c) (m*bar b) (m*bar a) p) z) =
      normSq (evalFive (convolve a b c d p) z) := by
  rw [eval_conv,eval_conv,normSq_mul,normSq_mul,four_reflection_preserves_power _ _ _ _ _ _ hm hz]

noncomputable def X : Five := ⟨1,2,1,3,2⟩
noncomputable def Y : Five := ⟨1,3,2,1,2⟩
noncomputable def Z : Five := ⟨1,1,4,1,2⟩

theorem finite_anchors :
    X.x0=1 ∧ Y.x0=1 ∧ Z.x0=1 ∧ X.x4=2 ∧ Y.x4=2 ∧ Z.x4=2 ∧
      evalFive X 1=9 ∧ evalFive Y 1=9 ∧ evalFive Z 1=9 := by
  norm_num [X,Y,Z,evalFive]

theorem scalar_compares (z : ℂ) (hz : normSq z=1) :
    normSq (evalFive X z)=normSq (evalFive Y z) := by
  have XX : X=convolve 1 0 1 1 2 := by norm_num [X,convolve]
  have YY : Y=convolve (1*bar 1) (1*bar 1) (1*bar 0) (1*bar 1) 2 := by
    norm_num [Y,convolve,bar]
  rw [XX,YY,preserve_power_under_common_factor _ _ _ _ _ _ _ (by simp) hz]

theorem finite_answers_at_negative_one :
    evalFive X (-1) = -1 ∧ evalFive Y (-1) = 1 ∧ evalFive Z (-1) = 5 := by
  norm_num [X,Y,Z,evalFive]

theorem finite_power_at_negative_one :
    normSq (evalFive X (-1))=1 ∧ normSq (evalFive Y (-1))=1 ∧ normSq (evalFive Z (-1))=25 := by
  rw [finite_answers_at_negative_one.1,finite_answers_at_negative_one.2.1,finite_answers_at_negative_one.2.2]
  norm_num [normSq_apply]

theorem not_mirror (m : ℂ) (hm : normSq m=1) : Y.x0 ≠ m*bar X.x4 := by
  intro h
  have e := fourth_gain_reflection_required Y.x0 X.x4 m hm h
  norm_num [X,Y,normSq_apply] at e

noncomputable def center (u : ℂ) : ℂ := -(1+u^2)/2
noncomputable def grow (u : ℂ) : ℂ := 2*(bar u)^2
noncomputable def plusBlock (u : ℂ) : Five :=
  convolve 1 (center u+u) (center u-u) (u^2) (grow u)
noncomputable def minusBlock (u : ℂ) : Five :=
  convolve 1 (center u-u) (center u+u) (u^2) (grow u)

theorem unit_double_mul (u : ℂ) (hu : normSq u=1) :
    u^2*bar u=u ∧ u^2*(bar u)^2=1 ∧ normSq (u^2)=1 := by
  have e := unit_mul_bar u hu
  refine ⟨?_,?_,?_⟩
  · calc
      u^2*bar u=u*(u*bar u) := by ring
      _=u := by rw [e,mul_one]
  · rw [←mul_pow,e,one_pow]
  · rw [pow_two,normSq_mul,hu,mul_one]

theorem center_reflects (u : ℂ) (hu : normSq u=1) : u^2*bar (center u)=center u := by
  obtain ⟨_,h,_⟩ := unit_double_mul u hu
  unfold center
  simp only [bar,map_div₀,map_neg,map_add,map_one,map_pow,map_ofNat] at *
  linear_combination -(1/2:ℂ)*h

theorem family_anchors (u : ℂ) (hu : normSq u=1) :
    (plusBlock u).x0=1 ∧ (minusBlock u).x0=1 ∧
    (plusBlock u).x4=2 ∧ (minusBlock u).x4=2 ∧
    evalFive (plusBlock u) 1=0 ∧ evalFive (minusBlock u) 1=0 := by
  obtain ⟨_,h,_⟩ := unit_double_mul u hu
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  · change grow u*u^2=2
    unfold grow
    linear_combination 2*h
  · change grow u*u^2=2
    unfold grow
    linear_combination 2*h
  · unfold plusBlock
    rw [eval_conv]
    unfold evalFour center
    ring
  · unfold minusBlock
    rw [eval_conv]
    unfold evalFour center
    ring

theorem family_same_all_power (u z : ℂ) (hu : normSq u=1) (hz : normSq z=1) :
    normSq (evalFive (plusBlock u) z) = normSq (evalFive (minusBlock u) z) := by
  obtain ⟨h1,h2,h3⟩ := unit_double_mul u hu
  have hC := center_reflects u hu
  have F : minusBlock u=convolve (u^2*bar (u^2)) (u^2*bar (center u-u))
        (u^2*bar (center u+u)) (u^2*bar 1) (grow u) := by
    unfold minusBlock
    simp only [bar,map_pow,map_sub,map_add,map_one] at *
    rw [mul_sub,mul_add,hC,h1,h2,mul_one]
  rw [F,plusBlock,preserve_power_under_common_factor _ _ _ _ _ _ _ h3 hz]

theorem family_diff_middle (u : ℂ) (hu : normSq u=1) :
    (plusBlock u).x1-(minusBlock u).x1=2*u ∧
    (plusBlock u).x2-(minusBlock u).x2=2*(2*bar u-u) ∧
    (plusBlock u).x3-(minusBlock u).x3=2*(-2*bar u) := by
  obtain ⟨h1,h2,h3⟩ := unit_double_mul (bar u) (by simpa [normSq_conj] using hu)
  simp only [bar,starRingEnd_self_apply] at h1
  simp only [plusBlock,minusBlock,convolve,grow]
  constructor
  · ring
  · constructor
    · linear_combination 4*h1
    · linear_combination -4*h1

#print axioms unit_mixed_powers
#print axioms evaluate_reflected_four
#print axioms four_reflection_preserves_power
#print axioms eval_conv
#print axioms preserve_power_under_common_factor
#print axioms finite_anchors
#print axioms scalar_compares
#print axioms finite_answers_at_negative_one
#print axioms finite_power_at_negative_one
#print axioms not_mirror
#print axioms unit_double_mul
#print axioms center_reflects
#print axioms family_anchors
#print axioms family_same_all_power
#print axioms family_diff_middle
end Q10Power
