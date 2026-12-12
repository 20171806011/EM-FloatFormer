import Prefix

noncomputable section
namespace Pace

def unitCost : Clock := ⟨1,1,by norm_num⟩
def miss (t : ℝ) : ℝ := max (1-t) 0
def lim : ℝ := 196/729
def p0 : ℝ := 8/27
def L0 : ℝ := 6561/100
def m3 (x y z : ℝ) := (1-x)*(1-y)*(1-z)
def w3 (x y z : ℝ) := 1/x+1/y+1/z
def m (t b : ℝ) := t*(1-t+b)
def s (t b : ℝ) := 1/(1-t)+t/b
def a (t b : ℝ) := 1/(1-t)+4*(1-t)/t+t^2/b
def F (L t b : ℝ) := s t b + L*m t b
def A (L t b : ℝ) := a t b + L*m t b

theorem miss_valid : Prob miss := by
  intro x hx
  exact ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩

theorem pre_reduce {x y z : ℝ} (hy : 0 < y) (hz : 0 < z) (hs : x+y+z=1) :
    m3 x y z = m (y+z) (y*z) ∧ w3 x y z = s (y+z) (y*z) := by
  rw [show x = 1-(y+z) by linarith]
  refine ⟨by unfold m3 m; ring, ?_⟩
  unfold w3 s
  have h : 1/y+1/z = (y+z)/(y*z) := by field_simp; ring
  rw [add_assoc,h]

theorem f3_reduce {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hs : x+y+z=1) : (([x,y,z].map miss).prod) = m3 x y z := by
  simp [miss,max_eq_left (by linarith : (0:ℝ) ≤ 1-x),
    max_eq_left (by linarith : (0:ℝ) ≤ 1-y), max_eq_left (by linarith : (0:ℝ) ≤ 1-z),m3,mul_assoc]

theorem full_reduce {x y z : ℝ} (hs : x+y+z=1) :
    full unitCost [x,y,z] = 1+w3 x y z := by
  simp [full,cost,unitCost,w3]
  linarith

theorem adaptive_reduce {x y z : ℝ} (hy : 0 < y) (hz : 0 < z) (hs : x+y+z=1) :
    envelope unitCost miss [x,y,z] = 1 + a (y+z) (y*z) := by
  have h := three_gap unitCost miss x hy hz
  rw [full_reduce hs,(pre_reduce hy hz hs).2,miss,max_eq_left (by linarith : (0:ℝ) ≤ 1-x)] at h
  rw [show envelope unitCost miss [x,y,z] = 1+s (y+z) (y*z) -
      (1-(1-x))*(1*(y-z)^2/(y*z*(y+z))) by change _ - _ = _ * (1*_ / _) at h; linarith]
  have hk : (y+z)/(y*z) - (1-(1-x))*(1*(y-z)^2/(y*z*(y+z))) =
      4*(1-(y+z))/(y+z)+(y+z)^2/(y*z) := by
    rw [show x=1-(y+z) by linarith]
    field_simp
    ring
  unfold s a
  linarith [hk]

theorem equal_kink {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/3) :
    F L0 (2*u) (u^2) - (9+L0*p0) =
      (3*u-1)^2*(9*u-2)^2*(25-18*u)/(50*u*(1-2*u)) := by
  have h : 0 < 1-2*u := by linarith
  unfold F s m L0 p0
  field_simp
  ring

theorem small_pair {t b : ℝ} (ht : 0 < t) (ht' : t ≤ 2/3)
    (hb : 0 < b) (hb' : b ≤ t^2/4) :
    9+L0*p0 ≤ F L0 t b := by
  let u := t/2
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1/3 := by unfold u; linarith
  have htu : 2*u=t := by unfold u; ring
  have hbu : b ≤ u^2 := by unfold u; linarith
  have hu2 : u^2 ≤ 1/9 := by nlinarith
  have hnum : L0 * (b*u^2) ≤ 1 := by
    have h := mul_le_mul (hbu.trans hu2) hu2 (sq_nonneg _) (by norm_num)
    unfold L0
    linarith
  have hinv : 0 ≤ 1/(b*u^2)-L0 :=
    sub_nonneg.mpr ((le_div_iff₀ (by positivity : (0:ℝ) < b*u^2)).mpr hnum)
  have h1 : 9+L0*p0 ≤ F L0 (2*u) (u^2) := by
    apply sub_nonneg.mp
    rw [equal_kink hu hu']
    have hp : 0 < 1-2*u := by linarith
    have hn : 0 < 25-18*u := by linarith
    positivity
  rw [htu] at h1
  apply h1.trans
  have h2 : F L0 t b - F L0 t (u^2) = t*(u^2-b)*(1/(b*u^2)-L0) := by
    unfold F s m
    have h : 0 < 1-t := by linarith
    field_simp
    ring
  exact sub_nonneg.mp (h2.symm ▸ mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr hbu)) hinv)

theorem pre_kink {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : x+y+z=1) :
    9+L0*p0 ≤ w3 x y z + L0*m3 x y z := by
  have h : ∀ i j k : ℝ, 1/3 ≤ i → 0 < j → 0 < k → i+j+k=1 →
      9+L0*p0 ≤ w3 i j k + L0*m3 i j k := by
    intro i j k hi hj hk hsum
    rw [(pre_reduce hj hk hsum).1,(pre_reduce hj hk hsum).2]
    exact small_pair (by linarith) (by linarith) (mul_pos hj hk) (by nlinarith [sq_nonneg (j-k)])
  by_cases h1 : 1/3 ≤ x
  · exact h x y z h1 hy hz hs
  by_cases h2 : 1/3 ≤ y
  · simpa only [w3,m3,add_comm (1/y) (1/x),mul_comm (1-y) (1-x)] using h y x z h2 hx hz (by linarith)
  have h3 := h z x y (by linarith) hx hy (by linarith)
  rwa [show w3 x y z = w3 z x y by unfold w3;ring,
      show m3 x y z = m3 z x y by unfold m3;ring]

theorem pre_support {x y z L : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : x+y+z=1)
    (hl : 0 ≤ L) (hu : L ≤ L0) : 9+L*p0 ≤ w3 x y z + L*m3 x y z := by
  have h1 := pre_kink hx hy hz hs
  by_cases he : m3 x y z ≤ p0
  · linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr he)]
  have hg : good [x,y,z] := by simp [good,hx,hy,hz]
  have h2 := flat_lower unitCost _ hg
  rw [full_reduce hs] at h2
  have h3 : flat unitCost [x,y,z] = 10 := by
    simp [flat,unitCost,← add_assoc,hs]
    norm_num
  rw [h3] at h2
  linarith [mul_nonneg hl (sub_nonneg.mpr (le_of_not_ge he))]

theorem pre_bound {x y z p : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hs : x+y+z=1) (hp : m3 x y z ≤ p) : 10+L0*(p0-p) ≤ full unitCost [x,y,z] := by
  rw [full_reduce hs]
  linarith [pre_kink hx hy hz hs,mul_le_mul_of_nonneg_left hp (show 0 ≤ L0 by unfold L0; norm_num)]

theorem rational_word :
    failure miss (adapt [2/9,2/9,5/9]) = lim ∧
    energy unitCost miss (adapt [2/9,2/9,5/9]) = 404/35 ∧
    energy unitCost miss (staticPlan [2/9,2/9,5/9]) = 59/5 ∧
    10+L0*(p0-lim) = 59/5 := by
  have hg : good [(2:ℝ)/9,2/9,5/9] := by norm_num [good]
  rw [failure_word,adapt_word,(adapt_exact _ _ _ hg).1,(static_exact _ _ _).1]
  norm_num [envelope,full,cost,flat,unitCost,miss,lim,L0,p0]

end Pace
#print axioms Pace.miss_valid
#print axioms Pace.pre_reduce
#print axioms Pace.f3_reduce
#print axioms Pace.full_reduce
#print axioms Pace.adaptive_reduce
#print axioms Pace.equal_kink
#print axioms Pace.small_pair
#print axioms Pace.pre_kink
#print axioms Pace.pre_support
#print axioms Pace.pre_bound
#print axioms Pace.rational_word
