import Ledger

namespace Q15BlindLedger

noncomputable section

def PanelTP (alarms : Table) (u1 : ℕ) : ℝ := alarms.listed+u1
def PanelFN (quiet : Table) (u0 : ℕ) : ℝ := quiet.listed+u0
def PanelFP (alarms : Table) (u1 : ℕ) : ℝ := (alarms.size : ℝ) - PanelTP alarms u1
def precision (alarms : Table) (u1 : ℕ) : ℝ := PanelTP alarms u1 / alarms.size
def detRecall (alarms quiet : Table) (u1 u0 : ℕ) : ℝ :=
    PanelTP alarms u1 / (PanelTP alarms u1+PanelFN quiet u0)
def falseRate (alarms : Table) (hours : ℝ) (u1 : ℕ) : ℝ := PanelFP alarms u1 / hours

theorem nondecreasing_fraction (x y X Y : ℝ)
    (xy : 0<x+y) (XY : 0<X+Y) (hx : 0≤x) (hy : 0≤y)
    (hX : x≤X) (hY : Y≤y) :
    x/(x+y)≤X/(X+Y) := by
  apply (div_le_div_iff₀ xy XY).mpr
  have A := mul_le_mul_of_nonneg_left hY hx
  have B := mul_le_mul_of_nonneg_right hX hy
  nlinarith

theorem eval_alarms_monotone (t : Table) (u v : ℕ) (h : u≤v) :
    PanelTP t u≤PanelTP t v := by
  unfold PanelTP
  gcongr

theorem eval_misses_monotone (t : Table) (u v : ℕ) (h : u≤v) :
    PanelFN t u≤PanelFN t v := by
  unfold PanelFN
  gcongr

theorem detection_metric_order (alarms quiet : Table) (hours : ℝ) (hh : 0<hours)
    (hp : 0<alarms.listed+quiet.listed)
    (u1 u0 v1 v0 : ℕ) (h1 : u1≤v1) (h0 : v0≤u0) :
    precision alarms u1≤precision alarms v1 ∧
      detRecall alarms quiet u1 u0≤detRecall alarms quiet v1 v0 ∧
      falseRate alarms hours v1≤falseRate alarms hours u1 := by
  have T := eval_alarms_monotone alarms u1 v1 h1
  have F := eval_misses_monotone quiet v0 u0 h0
  have H : (0:ℝ)<(alarms.listed:ℝ)+quiet.listed := by exact_mod_cast hp
  refine ⟨div_le_div_of_nonneg_right T (by positivity),?_,
      div_le_div_of_nonneg_right (by unfold PanelFP; linarith) hh.le⟩
  apply nondecreasing_fraction
  · unfold PanelTP PanelFN
    linarith [show 0≤(u1:ℝ) by positivity,show 0≤(u0:ℝ) by positivity]
  · unfold PanelTP PanelFN
    linarith [show 0≤(v1:ℝ) by positivity,show 0≤(v0:ℝ) by positivity]
  · unfold PanelTP; positivity
  · unfold PanelFN; positivity
  · exact T
  · exact F

theorem same_extremes_for_three_metrics (alarms quiet : Table) (hours : ℝ) (hh : 0<hours)
    (hp : 0<alarms.listed+quiet.listed)
    (l1 h1 l0 h0 u1 u0 : ℕ) (H1 : l1≤u1 ∧ u1≤h1) (H0 : l0≤u0 ∧ u0≤h0) :
    (precision alarms l1≤precision alarms u1 ∧ precision alarms u1≤precision alarms h1) ∧
    (detRecall alarms quiet l1 h0≤detRecall alarms quiet u1 u0 ∧
      detRecall alarms quiet u1 u0≤detRecall alarms quiet h1 l0) ∧
    (falseRate alarms hours h1≤falseRate alarms hours u1 ∧
      falseRate alarms hours u1≤falseRate alarms hours l1) := by
  have a := detection_metric_order alarms quiet hours hh hp l1 h0 u1 u0 H1.1 H0.2
  have b := detection_metric_order alarms quiet hours hh hp u1 u0 h1 l0 H1.2 H0.1
  exact ⟨⟨a.1,b.1⟩,⟨a.2.1,b.2.1⟩,⟨b.2.2,a.2.2⟩⟩

theorem exact_conditional_audit_mass (q h raw : ℝ) (hq : 0<q) (H : raw=q*h) :
    raw/q=h := by rw [H,mul_comm,mul_div_cancel_right₀ _ hq.ne']

theorem fixed_tp_distinct_fn_separates_recall (tp fnA fnB : ℝ)
    (hpos : 0<tp) (hf : 0≤fnA) (h : fnA<fnB) :
    tp/(tp+fnB)<tp/(tp+fnA) := by
  exact div_lt_div_of_pos_left hpos (by linarith) (by linarith)

end

def alertPanel : Table := ⟨2,3,3,12⟩
def quietPanel : Table := ⟨2,4,4,70⟩

theorem possible_low_natural_ledger :
    (compatible alertPanel.neither 0 0 5 ∧ boundedCross alertPanel 1 1 3 1 5) ∧
    (compatible quietPanel.neither 0 0 16 ∧ boundedCross quietPanel 1 1 3 1 16) := by
  norm_num [compatible,boundedCross,alertPanel,quietPanel,Table.cross]

theorem possible_high_natural_ledger :
    (compatible alertPanel.neither 0 0 12 ∧ boundedCross alertPanel 1 1 3 1 12) ∧
    (compatible quietPanel.neither 0 0 9 ∧ boundedCross quietPanel 1 1 3 1 9) := by
  norm_num [compatible,boundedCross,alertPanel,quietPanel,Table.cross]

theorem natural_outputs_differ_with_equal_prevalence :
    PanelTP alertPanel 5+PanelFN quietPanel 16=39 ∧
    PanelTP alertPanel 12+PanelFN quietPanel 9=39 ∧
    precision alertPanel 5=13/20 ∧ precision alertPanel 12=1 ∧
    detRecall alertPanel quietPanel 5 16=1/3 ∧ detRecall alertPanel quietPanel 12 9=20/39 ∧
    falseRate alertPanel 1 5=7 ∧ falseRate alertPanel 1 12=0 := by
  norm_num [detRecall,precision,falseRate,PanelFP,PanelTP,PanelFN,alertPanel,quietPanel,Table.listed,Table.size]

theorem both_worlds_total_hidden_21 : (5:ℕ)+16=12+9 := rfl

#print axioms nondecreasing_fraction
#print axioms eval_alarms_monotone
#print axioms eval_misses_monotone
#print axioms detection_metric_order
#print axioms same_extremes_for_three_metrics
#print axioms exact_conditional_audit_mass
#print axioms fixed_tp_distinct_fn_separates_recall
#print axioms possible_low_natural_ledger
#print axioms possible_high_natural_ledger
#print axioms natural_outputs_differ_with_equal_prevalence
#print axioms both_worlds_total_hidden_21
end Q15BlindLedger
