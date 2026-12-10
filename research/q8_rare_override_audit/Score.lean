import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp

namespace Q8RareAudit
noncomputable section

structure RowScore where
  planned : Bool → ℝ
  baseline : Bool → ℝ

def bit (b : Bool) : ℝ := if b then 1 else 0
def mean (p : ℝ) (s : RowScore) (x y : Bool) : ℝ :=
    (1-p) * s.planned x + p*s.baseline y
def moment (p : ℝ) (s : RowScore) (x y : Bool) : ℝ :=
    (1-p) * (s.planned x)^2 + p*(s.baseline y)^2
def variance (p : ℝ) (s : RowScore) (x y : Bool) : ℝ :=
    moment p s x y - (mean p s x y)^2
def rowDelta (w : ℝ) (x y : Bool) : ℝ := w*(bit x-bit y)
def unbiased (p w : ℝ) (s : RowScore) : Prop := ∀ x y, mean p s x y=rowDelta w x y

def scoreAt (p w c : ℝ) : RowScore :=
  ⟨fun x => (w*bit x-c)/(1-p), fun y => -(w*bit y-c)/p⟩
def halfWidthRisk (p w : ℝ) : ℝ := w^2/(4*p*(1-p))

theorem centered_unbiased (p w c : ℝ) (h0 : 0<p) (h1 : p<1) :
    unbiased p w (scoreAt p w c) := by
  intro x y
  have e : 1-p≠0 := by linarith
  unfold mean rowDelta scoreAt
  dsimp
  field_simp [h0.ne',e]
  ring

theorem every_unbiased_is_centered (p w : ℝ) (s : RowScore)
    (h0 : 0<p) (h1 : p<1) (h : unbiased p w s) :
    ∃ c, s=scoreAt p w c := by
  let c := -(1-p)*s.planned false
  have e : 0<1-p := by linarith
  let a := h false false
  let b := h true false
  let d := h false true
  simp [mean,rowDelta,bit] at a b d
  refine ⟨c,?_⟩
  cases s with
  | mk f g =>
    change RowScore.mk f g=RowScore.mk _ _
    congr
    · funext x
      dsimp [c] at *
      cases x <;> norm_num [bit]
      · field_simp [e.ne']
        ring
      · apply (eq_div_iff e.ne').2
        nlinarith
    · funext x
      dsimp [c] at *
      cases x <;> norm_num [bit] <;>
        apply (eq_div_iff h0.ne').2 <;> nlinarith

theorem tied_centers_risk (p w c : ℝ) (b : Bool) (h0 : 0<p) (h1 : p<1) :
    variance p (scoreAt p w c) b b=(w*bit b-c)^2/(p*(1-p)) := by
  have E := centered_unbiased p w c h0 h1 b b
  have ep : 1-p≠0 := by linarith
  unfold variance
  rw [E]
  unfold moment rowDelta scoreAt
  dsimp
  field_simp [h0.ne',ep]
  ring

theorem centered_exact_all_four (p w : ℝ) (x y : Bool) (h0 : 0<p) (h1 : p<1) :
    variance p (scoreAt p w (w/2)) x y=halfWidthRisk p w-(rowDelta w x y)^2 := by
  have E := centered_unbiased p w (w/2) h0 h1 x y
  have ep : 1-p≠0 := by linarith
  unfold variance
  rw [E]
  unfold moment halfWidthRisk scoreAt
  dsimp
  have e := show ((w*bit x-w/2)^2)=w^2/4 from by cases x <;> simp [bit] <;> ring
  have f := show ((w*bit y-w/2)^2)=w^2/4 from by cases y <;> simp [bit] <;> ring
  rw [div_pow,div_pow,neg_sq,e,f]
  field_simp [h0.ne',ep]
  ring

theorem hard_tie_prior_floor (p w : ℝ) (s : RowScore) (h0 : 0<p) (h1 : p<1)
    (hb : unbiased p w s) :
    halfWidthRisk p w ≤ (variance p s false false+variance p s true true)/2 := by
  obtain ⟨c,ec⟩ := every_unbiased_is_centered p w s h0 h1 hb
  rw [ec,tied_centers_risk p w c false h0 h1,tied_centers_risk p w c true h0 h1]
  unfold halfWidthRisk
  simp [bit]
  have D : 0<p*(1-p) := mul_pos h0 (by linarith)
  rw [← add_div,div_div]
  have H : w^2/4≤ (c^2+(w-c)^2)/2 := by nlinarith [sq_nonneg (c-w/2)]
  calc
    _ = (w^2/4)/(p*(1-p)) := by rw [div_div,mul_assoc]
    _ ≤ ((c^2+(w-c)^2)/2)/(p*(1-p)) := div_le_div_of_nonneg_right H D.le
    _ = _ := by field_simp [D.ne']

theorem minimum_rare_override_variance (p w : ℝ) (s : RowScore)
    (h0 : 0<p) (h1 : p<1) (hb : unbiased p w s) :
    halfWidthRisk p w ≤ max (variance p s false false) (variance p s true true) := by
  have h := hard_tie_prior_floor p w s h0 h1 hb
  linarith [le_max_left (variance p s false false) (variance p s true true),le_max_right (variance p s false false) (variance p s true true)]

theorem exact_centered_tie_attainment (p w : ℝ) (h0 : 0<p) (h1 : p<1) :
    variance p (scoreAt p w (w/2)) true true=halfWidthRisk p w := by
  rw [centered_exact_all_four p w true true h0 h1]
  simp [rowDelta]

#print axioms centered_unbiased
#print axioms every_unbiased_is_centered
#print axioms tied_centers_risk
#print axioms centered_exact_all_four
#print axioms hard_tie_prior_floor
#print axioms minimum_rare_override_variance
#print axioms exact_centered_tie_attainment
end
end Q8RareAudit
