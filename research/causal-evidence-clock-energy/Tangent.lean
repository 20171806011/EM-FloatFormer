import Center

noncomputable section
namespace Pace

def curvature (L v d t b : ℝ) :=
  1/((1-v)^2*(1-t)) + 4/(v^2*t) + (d-b/4)/d^2 - L
def remsq (v d t b : ℝ) :=
  (v*(b-d) - (d-b/2)*(t-v))^2/(d^2*b)

theorem ad_remainder {v d L t b : ℝ} (h : Center v d L)
    (ht : 0 < t) (ht' : t < 1) (hb : 0 < b) :
    A L t b - A L v d = curvature L v d t b * (t-v)^2 + remsq v d t b := by
  obtain ⟨hv,hv',hd,_⟩ := center_feasible h
  have hx : 0 < 1-t := sub_pos.mpr ht'
  have hy : 0 < 1-v := sub_pos.mpr hv'
  have h1 : 1/(1-t) - 1/(1-v) =
      1/(1-v)^2*(t-v) + 1/((1-v)^2*(1-t))*(t-v)^2 := by
    field_simp
    ring
  have h2 : 4*(1-t)/t - 4*(1-v)/v =
      -(4/v^2)*(t-v) + 4/(v^2*t)*(t-v)^2 := by
    field_simp
    ring
  have h3 : t^2/b + L*m t b - (v^2/d + L*m v d) =
      (2*v/d+L*(1-2*v+d))*(t-v) + ((d-b/4)/d^2-L)*(t-v)^2 + remsq v d t b := by
    rw [h.price]
    unfold m remsq
    field_simp
    ring
  have h4 : residual L v d * (t-v) = 0 := by rw [h.tangent,zero_mul]
  unfold residual at h4
  unfold A a curvature
  linear_combination h1+h2+h3+h4

theorem curvature_lower {v d L t b : ℝ} (h : Center v d L) (ht : 129/200 ≤ t)
    (ht' : t < 1) (hb : b ≤ t^2/4) : 0 < curvature L v d t b := by
  obtain ⟨hv,hv',hd,_⟩ := center_feasible h
  have hx : 0 < 1-t := sub_pos.mpr ht'
  have hy : 0 < 1-v := sub_pos.mpr hv'
  have ht0 : 0 < t := by linarith
  have hc : b ≤ 1/4 := by nlinarith
  have h1 : (489:ℝ)/10 ≤ 1/((1-v)^2*(1-t)) := by
    calc
      (489:ℝ)/10 ≤ 1/((1-76/100)^2*(1-129/200)) := by norm_num
      _ ≤ _ := by gcongr; exact h.vl
  have h2 : (67:ℝ)/10 ≤ 4/(v^2*t) := by
    calc
      (67:ℝ)/10 ≤ 4/((77/100)^2*1) := by norm_num
      _ ≤ _ := by gcongr; exact h.vu
  have h3 : (7:ℝ)/2 ≤ (d-b/4)/d^2 := by
    calc
      (7:ℝ)/2 ≤ (113/1000-(1/4)/4)/(115/1000)^2 := by norm_num
      _ ≤ _ := by gcongr <;> linarith [h.du,h.dl]
  unfold curvature
  linarith [h.lu]

theorem central_support {v d L t b : ℝ} (h : Center v d L) (ht : 129/200 ≤ t)
    (ht' : t < 1) (hb : 0 < b) (hb' : b ≤ t^2/4) :
    A L v d ≤ A L t b ∧ (A L v d = A L t b → t=v ∧ b=d) := by
  obtain ⟨hv,_,hd,_⟩ := center_feasible h
  have he := ad_remainder h (by linarith : 0 < t) ht' hb
  have hc := curvature_lower h ht ht' hb'
  have hs : 0 ≤ remsq v d t b := by unfold remsq; positivity
  have hn := mul_nonneg hc.le (sq_nonneg (t-v))
  refine ⟨by linarith, ?_⟩
  intro hh
  have hg : curvature L v d t b * (t-v)^2 = 0 := by linarith
  have ht0 : t=v := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hg).resolve_left hc.ne'))
  refine ⟨ht0,?_⟩
  have hr : remsq v d t b = 0 := by linarith
  unfold remsq at hr
  rw [ht0,sub_self,mul_zero,sub_zero] at hr
  have hz := (div_eq_zero_iff.mp hr).resolve_right (by positivity)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp hz)).resolve_left hv.ne')

theorem small_support {L t b : ℝ} (hl : 0 ≤ L) (hu : L < 59) (ht : 0 < t)
    (ht' : t ≤ 129/200) (hb : 0 < b) (hb' : b ≤ t^2/4) :
    9+L*p0 ≤ A L t b := by
  have ht1 : 0 < 1-t := by linarith
  have hp := pre_support ht1 (by positivity : 0 < t/2) (by positivity : 0 < t/2)
    (by ring) hl (by unfold L0; linarith)
  have hh : w3 (1-t) (t/2) (t/2) + L*m3 (1-t) (t/2) (t/2) = A L t (t^2/4) := by
    unfold w3 m3 A a m
    field_simp
    ring
  rw [hh] at hp
  apply hp.trans
  have h1 : L*t*b ≤ 4 := by
    calc
      L*t*b ≤ 59*(129/200)*((129/200)^2/4) := by
        have hs : b ≤ (129/200)^2/4 := hb'.trans (by gcongr)
        gcongr
      _ ≤ _ := by norm_num
  have h2 : A L t b - A L t (t^2/4) = (t^2/4-b)*(4-L*t*b)/b := by
    unfold A a m
    field_simp
    ring
  apply sub_nonneg.mp
  rw [h2]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr h1)) hb.le

theorem ad_support {v d L t b : ℝ} (h : Center v d L) (ht : 0 < t)
    (ht' : t < 1) (hb : 0 < b) (hb' : b ≤ t^2/4) :
    A L v d ≤ A L t b ∧ (A L v d = A L t b → t=v ∧ b=d) := by
  rcases le_total (129/200) t with hg|hg
  · exact central_support h hg ht' hb hb'
  have hu : A L v d < 9+L*p0 := by
    unfold A
    rw [h.target]
    unfold lim p0
    linarith [h.ll,h.upper]
  have hi := hu.trans_le (small_support (by linarith [h.ll]) h.lu ht hg hb hb')
  exact ⟨hi.le,fun he => (ne_of_lt hi he).elim⟩

theorem unique_center {v d L t b K : ℝ} (h : Center v d L) (k : Center t b K) :
    t=v ∧ b=d ∧ K=L := by
  obtain ⟨hv,hv',hd,hd'⟩ := center_feasible h
  obtain ⟨ht,ht',hb,hb'⟩ := center_feasible k
  obtain ⟨h1,h2⟩ := ad_support h ht ht' hb hb'.le
  have h3 := (ad_support k hv hv' hd hd'.le).1
  unfold A at h1 h2 h3
  rw [h.target,k.target] at h1 h2 h3
  obtain ⟨hh,hb0⟩ := h2 (by linarith)
  exact ⟨hh,hb0,by rw [k.price,h.price,hh,hb0]⟩

end Pace
#print axioms Pace.ad_remainder
#print axioms Pace.curvature_lower
#print axioms Pace.central_support
#print axioms Pace.small_support
#print axioms Pace.ad_support
#print axioms Pace.unique_center
