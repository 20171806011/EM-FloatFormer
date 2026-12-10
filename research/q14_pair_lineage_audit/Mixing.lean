import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp

namespace Q14PairAudit
noncomputable section

structure Table where
  pp : ℝ
  pn : ℝ
  np : ℝ
  nn : ℝ

def Table.mass (p : Table) : ℝ := (p.pp+p.pn+p.np+p.nn)/4

def Table.inUnit (p : Table) : Prop :=
  0≤p.pp ∧ p.pp≤1 ∧ 0≤p.pn ∧ p.pn≤1 ∧ 0≤p.np ∧ p.np≤1 ∧ 0≤p.nn ∧ p.nn≤1

def Fits (p y d : ℝ) : Prop :=
  0≤y ∧ y≤1 ∧ 0≤d ∧ d≤1 ∧ (1-d)*p≤y ∧ y≤(1-d)*p+d

def FitTable (p q e : Table) : Prop :=
  Fits p.pp q.pp e.pp ∧ Fits p.pn q.pn e.pn ∧
  Fits p.np q.np e.np ∧ Fits p.nn q.nn e.nn

def high (d : ℝ) := (1+d)/2
def low (d : ℝ) := (1-d)/2
def cleanU (s d : ℝ) : Table := ⟨high s,high d,low d,low s⟩
def cleanV (s d : ℝ) : Table := ⟨high s,low d,high d,low s⟩
def observed (s k : ℝ) : Table := ⟨high s,low k,high k,low s⟩
noncomputable def localRate (d k : ℝ) : ℝ := (d+k)/(1+d)
def charged (e : ℝ) : Table := ⟨0,e,e,0⟩

theorem fits_is_mixture {p y e : ℝ} (hy : 0≤y ∧ y≤1) :
    Fits p y e ↔ 0≤e ∧ e≤1 ∧ ∃ (r : ℝ), 0≤r ∧ r≤1 ∧ y=(1-e)*p+e*r := by
  constructor
  · rintro ⟨_,_,he,he1,hl,hr⟩
    by_cases h0 : e=0
    · refine ⟨he,he1,0,by norm_num,by norm_num,?_⟩
      rw [h0] at hl hr ⊢
      linarith
    · let r := (y-(1-e)*p)/e
      have ep : 0<e := lt_of_le_of_ne he (Ne.symm h0)
      refine ⟨he,he1,r,div_nonneg (by linarith) he,(div_le_one₀ ep).2 (by linarith),?_⟩
      dsimp [r]
      field_simp
      ring
  · rintro ⟨he,he1,r,hr,hr1,hy'⟩
    refine ⟨hy.1,hy.2,he,he1,?_,?_⟩
    · linarith [mul_nonneg he hr]
    · linarith [mul_le_mul_of_nonneg_left hr1 he]

noncomputable def minMismatch (p q : ℝ) : ℝ := max ((p-q)/p) ((q-p)/(1-p))

theorem fixed_table_cell_certificate (p q e : ℝ) (hp : 0<p ∧ p<1)
    (hq : 0≤q ∧ q≤1) (he : 0≤e ∧ e≤1) :
    Fits p q e ↔ minMismatch p q≤e := by
  unfold minMismatch
  rw [max_le_iff,div_le_iff₀ hp.1,div_le_iff₀ (by linarith [hp.2] : 0<1-p)]
  constructor
  · rintro ⟨_,_,_,_,h1,h2⟩
    exact ⟨by linarith,by nlinarith⟩
  · rintro ⟨h1,h2⟩
    exact ⟨hq.1,hq.2,he.1,he.2,by linarith,by nlinarith⟩

theorem discordant_overlap_cost {d y e f : ℝ} (hd : 0≤d)
    (h : Fits (high d) y e) (l : Fits (low d) y f) :
    2*d/(1+d)≤e+f := by
  have T : (1-e)*high d≤(1-f)*low d+f := h.2.2.2.2.1.trans l.2.2.2.2.2
  unfold high low at T
  apply (div_le_iff₀ (by linarith : 0<1+d)).2
  nlinarith

theorem pooled_overlap_necessary (s d eps : ℝ) (hd : 0≤d)
    (q e f : Table) (hu : FitTable (cleanU s d) q e) (hv : FitTable (cleanV s d) q f)
    (he : e.mass≤eps) (hf : f.mass≤eps) :
    d/(2*(1+d))≤eps := by
  have d1 := discordant_overlap_cost hd hu.2.1 hv.2.1
  have d2 := discordant_overlap_cost hd hv.2.2.1 hu.2.2.1
  have er : 0≤e.pp ∧ 0≤e.nn := ⟨hu.1.2.2.1,hu.2.2.2.2.2.1⟩
  have fr : 0≤f.pp ∧ 0≤f.nn := ⟨hv.1.2.2.1,hv.2.2.2.2.2.1⟩
  have ratio : d/(2*(1+d)) = (2*d/(1+d))/4 := by
    rw [div_mul_eq_div_div_swap,mul_div_assoc]
    ring
  unfold Table.mass at he hf
  rw [ratio]
  linarith

theorem two_worlds_row_sum_lower (s d : ℝ) (hd : 0≤d)
    (q e f : Table) (hu : FitTable (cleanU s d) q e) (hv : FitTable (cleanV s d) q f) :
    d/(1+d)≤e.mass+f.mass := by
  have d1 := discordant_overlap_cost hd hu.2.1 hv.2.1
  have d2 := discordant_overlap_cost hd hv.2.2.1 hu.2.2.1
  have ep : 0≤e.pp := hu.1.2.2.1
  have en : 0≤e.nn := hu.2.2.2.2.2.1
  have fp : 0≤f.pp := hv.1.2.2.1
  have fn : 0≤f.nn := hv.2.2.2.2.2.1
  rw [mul_div_assoc] at d1 d2
  unfold Table.mass
  linarith

theorem two_public_variants_pooled (s d eps : ℝ) (hd : 0≤d)
    (q₁ q₂ e₁ e₂ f₁ f₂ : Table)
    (hu₁ : FitTable (cleanU s d) q₁ e₁) (hv₁ : FitTable (cleanV s d) q₁ f₁)
    (hu₂ : FitTable (cleanU s d) q₂ e₂) (hv₂ : FitTable (cleanV s d) q₂ f₂)
    (hu : (e₁.mass+e₂.mass)/2≤eps) (hv : (f₁.mass+f₂.mass)/2≤eps) :
    d/(2*(1+d))≤eps := by
  have a := two_worlds_row_sum_lower s d hd q₁ e₁ f₁ hu₁ hv₁
  have b := two_worlds_row_sum_lower s d hd q₂ e₂ f₂ hu₂ hv₂
  have e : d/(2*(1+d))=(d/(1+d))/2 := by
    rw [div_mul_eq_div_div_swap]
  rw [e]
  linarith

theorem cap_overlap_necessary (s d emax : ℝ) (hd : 0≤d)
    (q e f : Table) (hu : FitTable (cleanU s d) q e) (hv : FitTable (cleanV s d) q f)
    (he : e.pn≤emax) (hf : f.pn≤emax) :
    d/(1+d)≤emax := by
  have d1 := discordant_overlap_cost hd hu.2.1 hv.2.1
  rw [mul_div_assoc] at d1
  linarith

theorem exact_agreement_pair (p : ℝ) (h : 0≤p ∧ p≤1) : Fits p p 0 := by
  simp [Fits,h.1,h.2]

theorem mirror_report (p y e : ℝ) (h : Fits p y e) : Fits (1-p) (1-y) e := by
  obtain ⟨q0,q1,r0,r1,lo,hi⟩ := h
  refine ⟨by linarith,by linarith,r0,r1,?_,?_⟩ <;> nlinarith

theorem strict_shortcut_common_law (s d k : ℝ) (hs : 0≤s ∧ s≤1)
    (hd : 0≤d ∧ d≤1) (hk : 0≤k ∧ k≤d) :
    let e := localRate d k
    let q := observed s k
    0≤e ∧ e≤1 ∧ (charged e).mass = (d+k)/(2*(1+d)) ∧
      FitTable (cleanU s d) q (charged e) ∧
      FitTable (cleanV s d) q (charged e) := by
  dsimp only
  let t := localRate d k
  have hD : 0<1+d := by linarith [hd.1]
  have ht : 0≤t := div_nonneg (by linarith [hd.1,hk.1]) hD.le
  have h1 : t≤1 := (div_le_one₀ hD).2 (by linarith [hk.2,hd.2])
  have eq : (1+d)*t=d+k := by rw [mul_comm]; exact div_mul_cancel₀ _ hD.ne'
  have Plus : Fits (high d) (low k) t := by
    have e : (1-t)*high d=low k := by unfold high low; nlinarith
    exact ⟨by unfold low; linarith [hk.2,hd.2],by unfold low; linarith [hk.1],
      ht,h1,e.le,by rw [e]; linarith⟩
  have Minus : Fits (low d) (low k) t := by
    have hh : 0≤low d := by unfold low; linarith [hd.2]
    have A : (1-t)*low d≤low d := mul_le_of_le_one_left hh (by linarith)
    have B : low d≤low k := by unfold low; linarith [hk.2]
    have C : low k≤(1-t)*low d+t := by unfold low; nlinarith [hk.1]
    exact ⟨by unfold low; linarith [hk.2,hd.2],by unfold low; linarith [hk.1],
      ht,h1,A.trans B,C⟩
  have P : Fits (high s) (high s) 0 :=
    exact_agreement_pair _ ⟨by unfold high; linarith [hs.1],by unfold high; linarith [hs.2]⟩
  have N : Fits (low s) (low s) 0 :=
    exact_agreement_pair _ ⟨by unfold low; linarith [hs.2],by unfold low; linarith [hs.1]⟩
  have rwH (x : ℝ) : 1-high x=low x := by unfold high low; ring
  have rwL (x : ℝ) : 1-low x=high x := by unfold high low; ring
  refine ⟨ht,h1,?_,?_,?_⟩
  · change (charged t).mass=(d+k)/(2*(1+d))
    dsimp [Table.mass,charged,t,localRate]
    field_simp [hD.ne']
    ring
  · exact ⟨P,Plus,by change Fits (low d) (high k) t; simpa only [rwH,rwL] using mirror_report _ _ _ Plus,N⟩
  · exact ⟨P,Minus,by change Fits (high d) (high k) t; simpa only [rwL] using mirror_report _ _ _ Minus,N⟩

theorem pooled_overlap_sharp (s d eps : ℝ) (hs : 0≤s ∧ s≤1)
    (hd : 0≤d ∧ d≤1) :
    (∃ q e f : Table, FitTable (cleanU s d) q e ∧ FitTable (cleanV s d) q f ∧
      e.mass≤eps ∧ f.mass≤eps) ↔ d/(2*(1+d))≤eps := by
  constructor
  · rintro ⟨q,e,f,hu,hv,he,hf⟩
    exact pooled_overlap_necessary s d eps hd.1 q e f hu hv he hf
  · intro H
    have p := strict_shortcut_common_law s d 0 hs hd ⟨by norm_num,hd.1⟩
    rcases p with ⟨_,_,e,hu,hv⟩
    rw [add_zero] at e
    exact ⟨_,_,_,hu,hv,e.le.trans H,e.le.trans H⟩

def OutcomeFits (p q e : ℝ) : Prop := 0≤q ∧ q≤1 ∧ 0≤e ∧ e≤1 ∧ |p-q|≤e

def OutcomeFitTable (p q e : Table) : Prop :=
  OutcomeFits p.pp q.pp e.pp ∧ OutcomeFits p.pn q.pn e.pn ∧
  OutcomeFits p.np q.np e.np ∧ OutcomeFits p.nn q.nn e.nn

theorem adaptive_link_pooled_necessity (s d eps : ℝ) (hd : 0≤d)
    (q e f : Table) (hu : OutcomeFitTable (cleanU s d) q e)
    (hv : OutcomeFitTable (cleanV s d) q f) (he : e.mass≤eps) (hf : f.mass≤eps) :
    d/4≤eps := by
  have u1 : |high d-q.pn|≤e.pn := hu.2.1.2.2.2.2
  have v1 : |q.pn-low d|≤f.pn := (abs_sub_comm _ _).le.trans hv.2.1.2.2.2.2
  have v2 : |high d-q.np|≤f.np := hv.2.2.1.2.2.2.2
  have u2 : |q.np-low d|≤e.np := (abs_sub_comm _ _).le.trans hu.2.2.1.2.2.2.2
  have a := (abs_sub_le (high d) q.pn (low d)).trans (add_le_add u1 v1)
  have b := (abs_sub_le (high d) q.np (low d)).trans (add_le_add v2 u2)
  have ee : |high d-low d|=d := by
    rw [show high d-low d=d by unfold high low; ring,abs_of_nonneg hd]
  rw [ee] at a b
  obtain ⟨ep,en⟩ := (⟨hu.1.2.2.1,hu.2.2.2.2.2.1⟩ : 0≤e.pp ∧ 0≤e.nn)
  obtain ⟨fp,fn⟩ := (⟨hv.1.2.2.1,hv.2.2.2.2.2.1⟩ : 0≤f.pp ∧ 0≤f.nn)
  unfold Table.mass at he hf
  linarith

theorem adaptive_link_midpoint (s d : ℝ) (hs : 0≤s ∧ s≤1) (hd : 0≤d ∧ d≤1) :
    OutcomeFitTable (cleanU s d) (observed s 0) (charged (d/2)) ∧
    OutcomeFitTable (cleanV s d) (observed s 0) (charged (d/2)) ∧
      (charged (d/2)).mass=d/4 := by
  have X : OutcomeFits (high s) (high s) 0 := by
    unfold OutcomeFits high; simp; exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have Y : OutcomeFits (low s) (low s) 0 := by
    unfold OutcomeFits low; simp; exact ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have P : OutcomeFits (high d) (1/2) (d/2) := by
    have ww : high d-1/2=d/2 := by unfold high; ring
    unfold OutcomeFits
    rw [ww,abs_of_nonneg (by linarith [hd.1])]
    refine ⟨by norm_num,by norm_num,by linarith [hd.1],by linarith [hd.2],le_rfl⟩
  have N : OutcomeFits (low d) (1/2) (d/2) := by
    have ww : low d-1/2= -(d/2) := by unfold low; ring
    unfold OutcomeFits
    rw [ww,abs_neg,abs_of_nonneg (by linarith [hd.1])]
    refine ⟨by norm_num,by norm_num,by linarith [hd.1],by linarith [hd.2],le_rfl⟩
  have p : high 0=1/2 := by norm_num [high]
  have n : low 0=1/2 := by norm_num [low]
  constructor
  · exact ⟨X,by simpa only [observed,cleanU,charged,n] using P,
      by simpa only [observed,cleanU,charged,p] using N,Y⟩
  · constructor
    · exact ⟨X,by simpa only [observed,cleanV,charged,n] using N,
        by simpa only [observed,cleanV,charged,p] using P,Y⟩
    · unfold Table.mass charged
      dsimp
      ring

theorem opposite_worlds_have_same_label_marginals (s d k : ℝ) :
    (cleanU s d).mass=1/2 ∧ (cleanV s d).mass=1/2 ∧ (observed s k).mass=1/2 := by
  unfold cleanU cleanV observed Table.mass high low
  dsimp
  constructor
  · ring
  · constructor <;> ring

#print axioms fits_is_mixture
#print axioms fixed_table_cell_certificate
#print axioms discordant_overlap_cost
#print axioms pooled_overlap_necessary
#print axioms two_worlds_row_sum_lower
#print axioms two_public_variants_pooled
#print axioms cap_overlap_necessary
#print axioms exact_agreement_pair
#print axioms mirror_report
#print axioms strict_shortcut_common_law
#print axioms pooled_overlap_sharp
#print axioms adaptive_link_pooled_necessity
#print axioms adaptive_link_midpoint
#print axioms opposite_worlds_have_same_label_marginals
end
end Q14PairAudit
