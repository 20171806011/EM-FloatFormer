import Static
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FunProp

noncomputable section
namespace Pace

def residual (L v d : ℝ) :=
  1/(1-v)^2-4/v^2+2*v/d+L*(1-2*v+d)
def rootPoly (v : ℝ) :=
  let q := v^2-v+lim
  v^2*q^2 - 4*(1-v)^2*q^2 + 3*v^4*(1-v)^2*q + v^5*(1-v)^2*(1-2*v)

def lo : ℝ := 76025767420898/100000000000000
def hi : ℝ := 76025767420899/100000000000000
def dlo : ℝ := 11390284369230/100000000000000
def dhi : ℝ := 11390284369233/100000000000000

structure Center (v d L : ℝ) : Prop where
  vl : 76/100 ≤ v
  vu : v ≤ 77/100
  dl : 113/1000 ≤ d
  du : d ≤ 115/1000
  ll : 58 < L
  lu : L < 59
  price : L = v/d^2
  tangent : residual L v d = 0
  target : m v d = lim
  lower : 1150694661500/100000000000 < 1 + a v d
  upper : 1+a v d < 1150694661502/100000000000

theorem root_exists : ∃ v : ℝ, (lo ≤ v ∧ v ≤ hi) ∧ rootPoly v = 0 := by
  have h : Continuous rootPoly := by unfold rootPoly lim; fun_prop
  apply intermediate_value_Icc (show lo ≤ hi by norm_num [lo,hi]) h.continuousOn
  constructor <;> norm_num [rootPoly,lim,lo,hi]

theorem root_residual {v d : ℝ} (hv : 0 < v) (hv' : v < 1) (hd : 0 < d)
    (hd' : v*d = v^2-v+lim) :
    rootPoly v = (v^4*(1-v)^2*d^2) * residual (v/d^2) v d := by
  have hx : 0 < 1-v := sub_pos.mpr hv'
  unfold rootPoly residual
  rw [← hd']
  field_simp
  ring

theorem root_center {v : ℝ} (hl : lo ≤ v) (hu : v ≤ hi) (hr : rootPoly v = 0) :
    ∃ d L : ℝ, Center v d L := by
  let d := (v^2-v+lim)/v
  have vl : 76/100 ≤ v := (show 76/100 ≤ lo by norm_num [lo]).trans hl
  have vu : v ≤ 77/100 := hu.trans (by norm_num [hi])
  have hv : 0 < v := by linarith
  have hv' : v < 1 := by linarith
  have hd' : v*d = v^2-v+lim := mul_div_cancel₀ _ hv.ne'
  have dl : dlo ≤ d := by
    apply le_of_mul_le_mul_left _ hv
    rw [hd']
    have h0 : 0 ≤ (v-lo)*(v+lo-1-dlo) :=
      mul_nonneg (sub_nonneg.mpr hl) (by unfold lo dlo; linarith)
    unfold lo dlo at h0
    unfold lim dlo
    linarith
  have du : d ≤ dhi := by
    apply le_of_mul_le_mul_left _ hv
    rw [hd']
    have h0 : 0 ≤ (hi-v)*(hi+v-1-dhi) :=
      mul_nonneg (sub_nonneg.mpr hu) (by unfold hi dhi; linarith)
    unfold hi dhi at h0
    unfold lim dhi
    linarith
  have dl' : 113/1000 ≤ d := (show 113/1000 ≤ dlo by norm_num [dlo]).trans dl
  have du' : d ≤ 115/1000 := du.trans (by norm_num [dhi])
  have hd : 0 < d := by linarith
  have hdlo : 0 < dlo := by norm_num [dlo]
  have hlo : 0 < lo := by norm_num [lo]
  have hhi0 : 0 < hi := by norm_num [hi]
  have hlo1 : 0 < 1-lo := by norm_num [lo]
  have hhi : hi < 1 := by norm_num [hi]
  refine ⟨d,v/d^2,vl,vu,dl',du',?_,?_,rfl,?_,?_,?_,?_⟩
  · calc
      (58:ℝ) < lo/dhi^2 := by norm_num [lo,dhi]
      _ ≤ v/d^2 := by gcongr
  · calc
      v/d^2 ≤ hi/dlo^2 := by gcongr
      _ < 59 := by norm_num [hi,dlo]
  · have hx : 0 < 1-v := sub_pos.mpr hv'
    rw [root_residual hv hv' hd hd'] at hr
    exact (mul_eq_zero.mp hr).resolve_left (by positivity)
  · unfold m
    linarith
  · unfold a
    have hx : 0 < 1-hi := sub_pos.mpr hhi
    have hy : 0 < 1-v := sub_pos.mpr hv'
    calc
      (1150694661500:ℝ)/100000000000 <
          1+(1/(1-lo)+4*(1-hi)/hi+lo^2/dhi) := by norm_num [lo,hi,dhi]
      _ ≤ _ := by gcongr
  · unfold a
    have hx : 0 < 1-hi := sub_pos.mpr hhi
    have hy : 0 < 1-v := sub_pos.mpr hv'
    calc
      _ ≤ 1+(1/(1-hi)+4*(1-lo)/lo+hi^2/dlo) := by gcongr
      _ < (1150694661502:ℝ)/100000000000 := by norm_num [lo,hi,dlo]

theorem center_exists : ∃ v d L : ℝ, Center v d L := by
  obtain ⟨v,⟨hl,hu⟩,hr⟩ := root_exists
  exact ⟨v,root_center hl hu hr⟩

theorem center_feasible {v d L : ℝ} (h : Center v d L) :
    0 < v ∧ v < 1 ∧ 0 < d ∧ d < v^2/4 := by
  have h1 := h.vl
  have h2 := h.vu
  have h3 := h.dl
  have h4 := h.du
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  nlinarith

theorem realizing_pair {v d : ℝ} (hv : 0 < v) (hd : 0 < d) (hg : d ≤ v^2/4) :
    ∃ y z : ℝ, 0 < y ∧ 0 < z ∧ y+z=v ∧ y*z=d := by
  let r := Real.sqrt (v^2-4*d)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr' : r^2 = v^2-4*d := Real.sq_sqrt (by linarith)
  have hrv : r < v := (sq_lt_sq₀ hr hv.le).mp (by linarith)
  exact ⟨(v-r)/2,(v+r)/2,by linarith,by linarith,by ring,by linarith⟩

end Pace
#print axioms Pace.root_exists
#print axioms Pace.root_residual
#print axioms Pace.root_center
#print axioms Pace.center_exists
#print axioms Pace.center_feasible
#print axioms Pace.realizing_pair
