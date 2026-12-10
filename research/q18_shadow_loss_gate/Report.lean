import Offset
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum

open Set
namespace Q18Loss

/-- The endpoints are not just interval arithmetic: every asserted exact D
loss is feasible for some amplitude compatible with the old receipt. -/
theorem full_device_band (l u d y : ℝ) (h : l≤u) :
    (∃ a : ℝ,l≤a ∧ a≤u ∧ (a-d)^2=y) ↔
      bLo l u d≤y ∧ y≤bHi l u d := by
  constructor
  · rintro ⟨a,alo,ahi,eq⟩
    exact ⟨eq ▸ square_nearest l u d a alo ahi,eq ▸ convex_square_endpoint l u d a alo ahi⟩
  · rintro ⟨lo,hi⟩
    let a0 := clamp l u d
    let a1 := if (l-d)^2≤(u-d)^2 then u else l
    have hlo : a0∈Icc l u := clamp_inside l u d h
    have hhi : a1∈Icc l u := by unfold a1; split_ifs <;> simpa using h
    have e : (a1-d)^2=bHi l u d := by
      unfold a1 bHi
      split_ifs with H
      · rw [max_eq_right H]
      · rw [max_eq_left (le_of_not_ge H)]
    have cont : Continuous (fun a : ℝ => (a-d)^2) := (continuous_id.sub continuous_const).pow _
    have iv := isPreconnected_Icc.intermediate_value hlo hhi cont.continuousOn
    obtain ⟨a,⟨h1,h2⟩,he⟩ := iv ⟨lo, e.symm ▸ hi⟩
    exact ⟨a,h1,h2,he⟩

theorem full_transfer_band (l u d y : ℝ) (h : l≤u) (hl : 0≤l) (hd : 0≤d) :
    (∃ a : ℝ,l≤a ∧ a≤u ∧ (a+d)^2=y) ↔ tLo l d≤y ∧ y≤tHi u d := by
  constructor
  · rintro ⟨a,ha1,ha2,he⟩
    rw [←he]
    unfold tLo tHi
    exact ⟨by nlinarith [mul_nonneg (show 0≤a-l by linarith) (show 0≤a+l+2*d by linarith)],
      by nlinarith [mul_nonneg (show 0≤u-a by linarith) (show 0≤a+u+2*d by linarith)]⟩
  · intro hy
    have cont : Continuous (fun a : ℝ => (a+d)^2) := (continuous_id.add continuous_const).pow _
    obtain ⟨a,⟨h1,h2⟩,he⟩ := intermediate_value_Icc h cont.continuousOn hy
    exact ⟨a,h1,h2,he⟩

theorem expand_band (l u y eta : ℝ) (h : l≤u) (he : 0≤eta) :
    (∃ q : ℝ,l≤q ∧ q≤u ∧ |y-q|≤eta) ↔ l-eta≤y ∧ y≤u+eta := by
  constructor
  · rintro ⟨q,ql,qh,dy⟩
    obtain ⟨d1,d2⟩ := abs_le.mp dy
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨lo,hi⟩
    refine ⟨clamp l u y,(clamp_inside l u y h).1,(clamp_inside l u y h).2,?_⟩
    by_cases hl : y≤l
    · rw [clamp,max_eq_left hl,min_eq_right h]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · by_cases hu : u≤y
      · rw [clamp,max_eq_right (le_of_not_ge hl),min_eq_left hu]
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      · rw [clamp,max_eq_right (le_of_not_ge hl),min_eq_right (le_of_not_ge hu),sub_self,abs_zero]
        exact he

theorem point_cap_authorization_exact : authGap (1:ℝ) 1 (1/2)=2 := by
  rw [auth_formula]
  all_goals norm_num

theorem point_cap_diagnosis_exact :
    let D : ℝ := 1/2
    max (lowGap 1 1 (bestLow 1 1 D)) (highGap 1 1 D)=2/3 := by
  dsimp
  norm_num [bestLow,lowTurn,lowGap,highGap,min_def,max_def]

theorem point_boundary_shared_report :
    (1+1/2:ℝ)^2-1=(1/2:ℝ)^2+1 ∧ ((1:ℝ)-1/2)^2=(1/2)^2 := by norm_num

theorem wide_cap_exact :
    max (lowGap (1:ℝ) 2 (bestLow 1 2 (3/4))) (highGap 1 2 (3/4))=0 ∧
      authGap (1:ℝ) 2 (3/4)=3/2 := by
  rw [auth_formula]
  all_goals norm_num [bestLow,lowTurn,lowGap,highGap,min_def,max_def]

theorem tri_boundary_equal_report :
    ((1:ℝ)-1/6)^2-1/3=(1/6:ℝ)^2+1/3 := by norm_num

/-- The wide-prior counterexample shares both the old signed and the new squared report. -/
theorem wide_prior_shared_receipts :
    |(3/2:ℝ)-2| ≤ 1/2 ∧ |(3/2:ℝ)-1| ≤ 1/2 ∧
      |(37/16:ℝ)-(2-3/4)^2| ≤ 3/4 ∧ |(37/16:ℝ)-(-1-3/4)^2| ≤ 3/4 := by norm_num

#print axioms full_device_band
#print axioms full_transfer_band
#print axioms expand_band
#print axioms point_cap_authorization_exact
#print axioms point_cap_diagnosis_exact
#print axioms point_boundary_shared_report
#print axioms wide_cap_exact
#print axioms tri_boundary_equal_report
#print axioms wide_prior_shared_receipts
end Q18Loss
