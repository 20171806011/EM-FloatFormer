import TwoSignature

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Reflection

def mirror (x : V3) : V3 := !₂[x 0,-x 1,-x 2]

theorem mirror_norm (x : V3) : ‖mirror x‖=‖x‖ := by
  rw [←sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_three,norm_three]
  change x 0^2+(-x 1)^2+(-x 2)^2=_
  rw [neg_sq,neg_sq]

theorem mirror_inner (x y : V3) : ⟪mirror x,mirror y⟫_ℝ=⟪x,y⟫_ℝ := by
  rw [inner_three,inner_three]
  change x 0*y 0+(-x 1)*(-y 1)+(-x 2)*(-y 2)=_
  ring

def reverseJoint (W : Frame) : Frame :=
  ⟨W.v,W.g,mirror W.d,mirror W.h,W.muted,(mirror_inner _ _).trans W.perp⟩

theorem reflect_valid {W : Frame} (h : mild W) : mild (reverseJoint W) := by
  change |W.d 0|≤8 ∧ |W.h 0|≤2 ∧ |W.g 1|+|W.g 2|+
    2*(|(-W.d 1)|+|(-W.d 2)|+|(-W.h 1)|+|(-W.h 2)|)≤24
  simp only [abs_neg]
  exact h

theorem reflect_gap {W : Frame} {κ : ℝ} (h : dominates W κ) : dominates (reverseJoint W) κ := by
  simpa only [dominates,reverseJoint,mirror_norm] using h

theorem reflect_value (W : Frame) : frameValue (reverseJoint W)=frameValue W := by
  simp only [frameValue,reverseJoint,mirror_norm]

theorem reflect_match (W : Frame) : margMatch (reverseJoint W) W := by
  refine ⟨fun a => ?_,fun _ => rfl⟩
  simp only [column,PiLp.add_apply,PiLp.smul_apply]
  rfl

theorem mirror_beam (x : V3) (b : Direction) : beam (mirror x) b= -beam x b := by
  change (-x 1)*b.x+(-x 2)*b.y= -(x 1*b.x+x 2*b.y)
  ring

theorem reflect_response (W : Frame) (a b : Direction) :
    crossAt (reverseJoint W) a b= -crossAt W a b := by
  simp only [crossAt,column,beam_add,beam_scale,reverseJoint,mirror_beam]
  ring

theorem reflected_table (W : Frame) : crossTable (reverseJoint W)= -crossTable W := by
  apply contract_ext
  intro a b
  rw [contract_table,reflect_response,contract_neg,contract_table]

theorem reflect_scores (W : Frame) (a b : Direction) :
    scoreAt (reverseJoint W) a b=scoreAt W a b := by
  rw [score_test (reflect_match _),reflect_response,neg_sq]

theorem negative_identified {W U : Frame} (hm : margMatch W U)
    (h : crossTable W= -crossTable U) : indistinguishable (reverseJoint W) U := by
  apply signature_full
  · exact ⟨fun a => ((reflect_match W).1 a).trans (hm.1 a),hm.2⟩
  · rw [reflected_table,h,neg_neg]

theorem unsigned_reference {W U : Frame} {κ : ℝ} (hκ : 0≤κ) (hl : κ≤1)
    (hw : dominates W κ) (hu : dominates U κ) (hm : margMatch W U) (h : unsigned W U) :
    frameValue W=frameValue U := by
  rcases h with h|h
  · exact reference_congr hκ hl hw hu (signature_full hm h)
  · exact (reflect_value W).symm.trans (reference_congr hκ hl (reflect_gap hw) hu
      (negative_identified hm h))

end Reflection

section ResponseAxis

def singleAxis (W : Frame) : V3 :=
  !₂[0,column W axis 0,column W verticalAxis 0]

def signDebt (W : Frame) := ‖W.d‖^2-(W.d 0^2+W.h 0^2)

theorem axis_response (W : Frame) (a : Direction) :
    beam (singleAxis W) a=column W a 0 := by
  change column W axis 0*a.x+column W verticalAxis 0*a.y=_
  simp only [column,cosAt,sinAt,axis,verticalAxis,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem axis_size (W : Frame) :
    ‖lastPair (singleAxis W)‖^2=W.d 0^2+W.h 0^2 := by
  rw [plane_energy]
  change column W axis 0^2+column W verticalAxis 0^2=_
  simp only [column,cosAt,sinAt,axis,verticalAxis,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  linear_combination (W.d 0^2+W.h 0^2)*W.v.norm

theorem beam_peak (c : V3) (a : Direction) :
    beam c a^2≤‖lastPair c‖^2 := by
  rw [plane_energy]
  unfold beam
  have h : (c 1*a.x+c 2*a.y)^2+(c 1*a.y-c 2*a.x)^2=c 1^2+c 2^2 := by
    linear_combination (c 1^2+c 2^2)*a.norm
  linarith only [h,sq_nonneg (c 1*a.y-c 2*a.x)]

theorem beam_max (c : V3) : beam c (face c)=‖lastPair c‖ := by
  unfold beam
  rw [←face_left c,←face_right c]
  linear_combination ‖lastPair c‖*(face c).norm

theorem response_cap (W : Frame) (a : Direction) :
    column W a 0^2≤W.d 0^2+W.h 0^2 := by
  rw [←axis_size,←axis_response]
  exact beam_peak _ _

theorem base_cap (W : Frame) (b : Direction) : beam W.g b^2≤‖W.g‖^2 := by
  apply (beam_peak _ _).trans
  rw [norm_three,plane_energy,W.muted]
  simp

theorem peak_axis (W : Frame) : column W (face (singleAxis W)) 0^2=W.d 0^2+W.h 0^2 := by
  rw [←axis_response,beam_max,axis_size]

theorem peak_base (W : Frame) : beam W.g (face W.g)^2=‖W.g‖^2 := by
  rw [beam_max,plane_energy,norm_three,W.muted]
  simp

end ResponseAxis

section Neutral

def neutral (W : Frame) := auditor (face (singleAxis W)) (face W.g)
  (column W (face (singleAxis W)) 0) (beam W.g (face W.g)) 0

theorem neutral_fee (W : Frame) : frameGap W (neutral W)=signDebt W := by
  have he := frame_normalize W (neutral W)
  rw [neutral,audit_risk] at he
  unfold signDebt frameValue neutral at *
  linarith only [he,peak_axis W,peak_base W]

theorem neutral_flip (W : Frame) : frameGap (reverseJoint W) (neutral W)=signDebt W := by
  have h := frame_normalize W (neutral W)
  have g := frame_normalize (reverseJoint W) (neutral W)
  rw [neutral,audit_risk,reflect_value,(reflect_match W).1,(reflect_match W).2] at g
  rw [neutral_fee,neutral,audit_risk] at h
  unfold neutral
  linarith only [h,g]

theorem fee_branchwise (W : Frame) (T : Test) :
    frameGap W T=fair (fun z => fair (fun y =>
      expectationFee W T.a z (T.b z) y (T.output z y))) := by
  simp only [expected_charge]
  simp only [frameGap,fair,show sg false= -1 by rfl,show sg true=1 by rfl]
  ring

theorem anti_charge (W : Frame) (a : Direction) (z : Bool) (b : Direction)
    (y : Bool) (p : Report) :
    (expectationFee W a z b y p+expectationFee (reverseJoint W) a z b y p)/2=
      ‖W.d‖^2-column W a 0^2+‖W.g‖^2-beam W.g b^2+
      (p.1-sg z*column W a 0)^2+(p.2-sg y*beam W.g b)^2 := by
  have hh : beam (column (reverseJoint W) a) b= -beam (column W a) b :=
    reflect_response _ _ _
  simp only [expectationFee,returnAt,beam_add,beam_scale,hh,(reflect_match W).1,
    show (reverseJoint W).g=W.g from rfl,show ‖(reverseJoint W).d‖=‖W.d‖ from mirror_norm _]
  linear_combination -(column W a 0)^2*sg_sq z-(beam W.g b)^2*sg_sq y

theorem anti_lower (W : Frame) (T : Test) :
    signDebt W≤(frameGap W T+frameGap (reverseJoint W) T)/2 := by
  have he : signDebt W≤fair (fun z => fair (fun y =>
      (expectationFee W T.a z (T.b z) y (T.output z y)+
      expectationFee (reverseJoint W) T.a z (T.b z) y (T.output z y))/2)) := by
    refine le_fair fun z => le_fair fun y => ?_
    rw [anti_charge,signDebt]
    linarith only [response_cap W T.a,base_cap W (T.b z),
      sq_nonneg ((T.output z y).1-sg z*column W T.a 0),
      sq_nonneg ((T.output z y).2-sg y*beam W.g (T.b z))]
  rw [fee_branchwise,fee_branchwise]
  unfold fair at he ⊢
  linarith only [he]

end Neutral

section SignPrice

theorem perpendicular_cost (W : Frame) :
    W.h 0^2*‖W.d‖^2≤‖W.h‖^2*‖lastPair W.d‖^2 := by
  have h := W.perp
  rw [inner_three] at h
  have hr : (W.d 0*W.h 0)^2=(W.d 1*W.h 1+W.d 2*W.h 2)^2 := by
    exact sq_eq_sq_iff_eq_or_eq_neg.mpr (Or.inr (by linarith only [h]))
  rw [norm_three,norm_three,plane_energy]
  linarith only [hr,sq_nonneg (W.d 1*W.h 2-W.d 2*W.h 1)]

theorem weak_price {W : Frame} {κ : ℝ} (hw : dominates W κ) :
    W.h 0^2≤κ^2*‖lastPair W.d‖^2 := by
  by_cases hd : ‖W.d‖=0
  · have hh : ‖W.h‖=0 := by
      have h : ‖W.h‖≤κ*‖W.d‖ := hw
      exact le_antisymm (by simpa [hd] using h) (norm_nonneg _)
    have he : W.h 0=0 := by rw [norm_eq_zero.mp hh];rfl
    rw [he]
    exact (by norm_num;positivity)
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hd)
  have hs := (sq_le_sq₀ (norm_nonneg W.h) ((norm_nonneg _).trans hw)).mpr hw
  rw [mul_pow] at hs
  linarith only [perpendicular_cost W,
    mul_le_mul_of_nonneg_right hs (sq_nonneg ‖lastPair W.d‖)]

theorem sign_bounds {W : Frame} {κ : ℝ} (hw : dominates W κ) :
    (1-κ^2)*‖lastPair W.d‖^2≤signDebt W ∧ signDebt W≤‖lastPair W.d‖^2 := by
  have he : signDebt W=‖lastPair W.d‖^2-W.h 0^2 := by
    rw [signDebt,norm_three,plane_energy]
    ring
  constructor <;> linarith only [he,weak_price hw,sq_nonneg (W.h 0)]

theorem sign_exact {W U : Frame} {κ : ℝ} (hκ : 0≤κ) (hl : κ≤1)
    (hw : dominates W κ) (hu : dominates U κ) (hm : margMatch W U)
    (h : crossTable W= -crossTable U) (C : ℝ) :
    (∃ T,frameGap W T≤C ∧ frameGap U T≤C) ↔ signDebt W≤C := by
  have he := gap_congr hκ hl (reflect_gap hw) hu (negative_identified hm h)
  constructor
  · rintro ⟨T,h₁,h₂⟩
    linarith only [anti_lower W T,h₁,h₂,he T]
  · intro hc
    exact ⟨neutral W,(neutral_fee W).trans_le hc,
      ((he _).symm.trans (neutral_flip W)).trans_le hc⟩

theorem sign_erasable {W U : Frame} {κ : ℝ} (hκ : 0≤κ) (hl : κ<1)
    (hw : dominates W κ) (hu : dominates U κ) (hm : margMatch W U)
    (h : ∀ a b,scoreAt W a b=scoreAt U a b) :
    front W=front U ↔ crossTable W=crossTable U ∨ lastPair W.d=0 := by
  rcases (all_scores hm).mp h with h|h
  · exact iff_of_true (front_congr hκ hl hw hu (signature_full hm h)) (Or.inl h)
  rw [←common_optimum hκ hl hw hu]
  constructor
  · rintro ⟨T,h₁,h₂⟩
    right
    have hc := (sign_exact hκ hl.le hw hu hm h 0).mp ⟨T,h₁.le,h₂.le⟩
    have hp : 0<1-κ^2 := by nlinarith only [hl,hκ]
    by_contra hn
    exact (not_lt_of_ge ((sign_bounds hw).1.trans hc))
      (mul_pos hp (sq_pos_of_pos (norm_pos_iff.mpr hn)))
  · rintro (he|hz)
    · exact (common_optimum hκ hl hw hu).mpr (front_congr hκ hl hw hu (signature_full hm he))
    · have hc := (sign_bounds hw).2
      rw [hz,norm_zero] at hc
      obtain ⟨T,h₁,h₂⟩ := (sign_exact hκ hl.le hw hu hm h 0).mpr (by simpa using hc)
      exact ⟨T,le_antisymm h₁ (frame_lower hκ hl.le hw T),
        le_antisymm h₂ (frame_lower hκ hl.le hu T)⟩

end SignPrice

end Feedback

#print axioms Feedback.mirror_norm
#print axioms Feedback.mirror_inner
#print axioms Feedback.reflect_valid
#print axioms Feedback.reflect_gap
#print axioms Feedback.reflect_value
#print axioms Feedback.reflect_match
#print axioms Feedback.mirror_beam
#print axioms Feedback.reflect_response
#print axioms Feedback.reflected_table
#print axioms Feedback.reflect_scores
#print axioms Feedback.negative_identified
#print axioms Feedback.unsigned_reference
#print axioms Feedback.axis_response
#print axioms Feedback.axis_size
#print axioms Feedback.beam_peak
#print axioms Feedback.beam_max
#print axioms Feedback.response_cap
#print axioms Feedback.base_cap
#print axioms Feedback.peak_axis
#print axioms Feedback.peak_base
#print axioms Feedback.neutral_fee
#print axioms Feedback.neutral_flip
#print axioms Feedback.fee_branchwise
#print axioms Feedback.anti_charge
#print axioms Feedback.anti_lower
#print axioms Feedback.perpendicular_cost
#print axioms Feedback.weak_price
#print axioms Feedback.sign_bounds
#print axioms Feedback.sign_exact
#print axioms Feedback.sign_erasable
