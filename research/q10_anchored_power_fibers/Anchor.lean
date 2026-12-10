import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Q10Power
open Complex

noncomputable abbrev bar (z : ℂ) : ℂ := (starRingEnd ℂ) z

theorem bar_nonzero {z : ℂ} (h : z ≠ 0) : bar z ≠ 0 := by
  exact (map_ne_zero (starRingEnd ℂ)).mpr h

theorem unit_mul_bar (z : ℂ) (h : normSq z=1) : z*bar z=1 := by
  rw [Complex.mul_conj,h,Complex.ofReal_one]

theorem three_determined (a b c B C : ℂ) (ha : a≠0)
    (s : a+b+c=a+B+C) (r2 : c*bar a=C*bar a) :
    b=B ∧ c=C := by
  have hc := mul_right_cancel₀ (bar_nonzero ha) r2
  constructor
  · linear_combination s - hc
  · exact hc

theorem four_reflection_only (a b c d B C D : ℂ) (ha : a≠0)
    (s : a+b+c+d=a+B+C+D)
    (r3 : d*bar a=D*bar a)
    (r2 : c*bar a+d*bar b=C*bar a+D*bar B)
    (r1 : b*bar a+c*bar b+d*bar c=B*bar a+C*bar B+D*bar C) :
    (b=B ∧ c=C ∧ d=D) ∨
      ∃ m : ℂ, normSq m=1 ∧ a=m*bar d ∧ B=m*bar c ∧ C=m*bar b ∧ D=m*bar a := by
  have hd := mul_right_cancel₀ (bar_nonzero ha) r3
  subst D
  by_cases hb : b=B
  · left
    refine ⟨hb, ?_,rfl⟩
    linear_combination s - hb
  · right
    let δ := B-b
    have hn : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
    have hj := bar_nonzero hn
    have hB : B=b+δ := by dsimp [δ]; ring
    have hC : C=c-δ := by dsimp [δ]; linear_combination -s
    let m := δ/bar δ
    have hm : normSq m=1 := by
      dsimp only [m]
      rw [normSq_div,normSq_conj,div_self (ne_of_gt (Complex.normSq_pos.mpr hn))]
    have hmk : m * bar δ=δ := div_mul_cancel₀ _ hj
    have R : δ*bar a=d*bar δ := by
      rw [hB,hC] at r2
      simp only [bar,map_add] at r2 ⊢
      linear_combination r2
    have hdM : d=m*bar a := by
      apply mul_right_cancel₀ hj
      calc
        d*bar δ = δ*bar a := R.symm
        _ = (m*bar a)*bar δ := by rw [mul_right_comm,hmk]
    have Reb : c*bar δ=δ*bar B := by
      rw [hB,hC] at r1
      rw [hB]
      simp only [bar,map_add,map_sub] at r1 ⊢
      linear_combination -r1 - R
    have hcM : c=m*bar B := by
      apply mul_right_cancel₀ hj
      calc
        c*bar δ=δ*bar B := Reb
        _=(m*bar B)*bar δ := by rw [mul_right_comm,hmk]
    have ref (u v : ℂ) (h : u=m*bar v) : v=m*bar u := by
      rw [h]
      simp only [bar,map_mul,starRingEnd_self_apply]
      rw [←mul_assoc,unit_mul_bar m hm,one_mul]
    refine ⟨m,hm,ref d a hdM,ref c B hcM,?_,hdM⟩
    rw [hC,hcM,hB]
    simp only [bar,map_add]
    linear_combination hmk

theorem fourth_phase_set_by_first (a d m : ℂ) (hd : d≠0) (h : a=m*bar d) :
    m=a/bar d := by
  exact (eq_div_iff (bar_nonzero hd)).mpr h.symm

theorem fourth_gain_reflection_required (a d m : ℂ) (hm : normSq m=1) (h : a=m*bar d) :
    normSq a=normSq d := by rw [h,normSq_mul,hm,normSq_conj,one_mul]

theorem fourth_dc_reflection_constraint (S T u : ℂ) (hS : S=T) (hR : T=u*bar S) :
    S=u*bar S := hS.trans hR

/-- The reconstruction of five taps does not divide by the last tap. -/
theorem five_with_same_second_sample (a b c d e C D E : ℂ) (ha : a≠0)
    (s : a+b+c+d+e=a+b+C+D+E)
    (r4 : e*bar a=E*bar a) (r3 : d*bar a+e*bar b=D*bar a+E*bar b) :
    c=C ∧ d=D ∧ e=E := by
  have he := mul_right_cancel₀ (bar_nonzero ha) r4
  have hd : d=D := by
    apply mul_right_cancel₀ (bar_nonzero ha)
    linear_combination r3 - he*bar b
  exact ⟨by linear_combination s-hd-he,hd,he⟩

theorem fifth_middle_w_error (a b c d e B C D : ℂ) (ha : a≠0)
    (s : a+b+c+d+e=a+B+C+D+e)
    (r3 : d*bar a+e*bar b=D*bar a+e*bar B) :
    (D-d)=-(e/bar a)*bar (B-b) ∧ C-c=-(B-b)-(D-d) := by
  constructor
  · apply mul_right_cancel₀ (bar_nonzero ha)
    calc
      (D-d)*bar a = -e*bar (B-b) := by
        simp only [bar,map_sub]
        linear_combination -r3
      _ = (-(e/bar a)*bar (B-b))*bar a := by
        field_simp [bar_nonzero ha]
  · linear_combination -s

open Polynomial
/-- A safe interpolation gate for unaliased complete-power equality. -/
theorem equal_product_if_enough_bins {J : Type*} [Fintype J] (z : J→ℂ)
    (hz : Function.Injective z) (P Q : ℂ[X])
    (hp : P.natDegree<Fintype.card J) (hq : Q.natDegree<Fintype.card J)
    (h : ∀ j,P.eval (z j)=Q.eval (z j)) : P=Q := by
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P-Q) hz
  · intro j
    simp [h j]
  · exact (natDegree_sub_le P Q).trans_lt (max_lt_iff.mpr ⟨hp,hq⟩)

#print axioms bar_nonzero
#print axioms unit_mul_bar
#print axioms three_determined
#print axioms four_reflection_only
#print axioms fourth_phase_set_by_first
#print axioms fourth_gain_reflection_required
#print axioms fourth_dc_reflection_constraint
#print axioms five_with_same_second_sample
#print axioms fifth_middle_w_error
#print axioms equal_product_if_enough_bins
end Q10Power
