import Gibbs

noncomputable section
namespace Near

def Edge (S B K d e y z j h : ℝ) : Prop :=
  (B=d ∧ S ≤ d*(1-z) ∧ K=j*S) ∨
  (B=1-y ∧ S=e*B ∧ K=h*S) ∨
  (B=y ∧ S=e*B ∧ K=h*S) ∨ 1/1200 ≤ K

theorem supportA {S B K d e y z j h v : ℝ}
    (cross : Edge S B K d e y z j h)
    (hs : S ≤ 1) (hb : B ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1/10000)
    (hd : y < d) (hy : 0 < y) (he : 0 < e)
    (hj : 0 ≤ j) (hj' : j ≤ 1/10000) (hh : j ≤ h)
    (slope : v*(1-y-d)=(h-j)*e*(1-y)) :
    plane j v (-v*d) S B ≤ K := by
  unfold plane
  rcases cross with ⟨rfl,_,rfl⟩|⟨hu,ha,rfl⟩|⟨hu,ha,rfl⟩|far
  · linarith only
  · rw [ha,hu]; linarith only [slope]
  · rw [ha,hu]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (mul_pos he hy).le,
      mul_nonneg hv (sub_pos.mpr hd).le]
  · have hd' := hy.trans hd
    linarith only [far,mul_le_mul_of_nonneg_left hs hj,
      mul_le_mul_of_nonneg_left hb hv,mul_nonneg hv hd'.le,hj',hv']

theorem supportB {S B K d e y z j h r : ℝ}
    (cross : Edge S B K d e y z j h)
    (hs : S ≤ 1) (hb : 0 ≤ B) (he : 0 < e)
    (hr : j-h ≤ r) (hr' : h+r ≤ 1/10000)
    (hh : h ≤ j) (hh' : 0 ≤ h)
    (slope : r*(1-z-e)=(j-h)*(1-z)) :
    plane (h+r) (-r*e) 0 S B ≤ K := by
  have vr := (sub_nonneg.mpr hh).trans hr
  unfold plane
  rcases cross with ⟨hb',ha,rfl⟩|⟨_,ha,rfl⟩|⟨_,ha,rfl⟩|far
  · rw [hb']
    have h1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hr)
    have h2 := congrArg (fun t => d*t) slope
    linarith only [h1,h2]
  · rw [ha]; linarith only
  · rw [ha]; linarith only
  · linarith only [far,hr', mul_le_mul_of_nonneg_left hs (add_nonneg hh' vr),
      mul_nonneg (mul_nonneg vr he.le) hb]

theorem gain_edge {x y : ℝ} (hx : 249/1000 ≤ x) (hx' : x ≤ 251/1000)
    (hy : 249/1000 ≤ y) (hy' : y ≤ 251/1000) :
    373/1000 ≤ (1-x)*y+x*(1-y) ∧ (1-x)*y+x*(1-y) ≤ 377/1000 ∧
    J ((1-x)*y) (x*(1-y)) ≤ 1/30000 := by
  have a : 0 < (1-x)*y := mul_pos (by linarith) (by linarith)
  have b : 0 < x*(1-y) := mul_pos (by linarith) (by linarith)
  have lo : 373/1000 ≤ (1-x)*y+x*(1-y) := by
    nlinarith only [mul_nonneg (by linarith : 0 ≤ x-249/1000) (by linarith : 0 ≤ 1-2*y), hy]
  have hi : (1-x)*y+x*(1-y) ≤ 377/1000 := by
    nlinarith only [mul_nonneg (by linarith : 0 ≤ 251/1000-x) (by linarith : 0 ≤ 1-2*y), hy']
  refine ⟨lo,hi,le_trans (pair_bounds a b).2 ?_⟩
  rw [div_pow, div_le_iff₀ (by positivity)]
  have h : ((1-x)*y-x*(1-y))^2 ≤ (2/1000:ℝ)^2 := by
    rw [show (1-x)*y-x*(1-y)=y-x by ring]
    nlinarith only [mul_nonneg (by linarith : 0 ≤ y-x+2/1000) (by linarith : 0 ≤ 2/1000-(y-x))]
  linarith only [h,(sq_le_sq₀ (by norm_num) (le_trans (by norm_num) lo)).mpr lo]

theorem coefficientsA {d e y j h v : ℝ} (hd : d ≤ 377/1000)
    (he : 373/1000 ≤ e) (he' : e ≤ 377/1000)
    (hy : 249/1000 ≤ y) (hy' : y ≤ 251/1000) (hj : 0 ≤ j) (hl : j ≤ h)
    (hh : h ≤ 1/30000) (hv : v*(1-y-d)=(h-j)*e*(1-y)) :
    0 ≤ v ∧ v ≤ 1/30000 := by
  have h0 : 0 < 1-y-d := by linarith
  have h1 : 0 ≤ e*(1-y) := mul_nonneg (by linarith) (by linarith)
  have h2 := mul_le_mul (by linarith : h-j ≤ 1/30000)
      (show e*(1-y) ≤ (377/1000)*(751/1000) from
        mul_le_mul he' (by linarith) (by linarith) (by norm_num)) h1 (by norm_num)
  constructor
  · exact nonneg_of_mul_nonneg_left (by rw [hv,mul_assoc]; exact mul_nonneg (by linarith) h1) h0
  · apply (mul_le_mul_iff_left₀ h0).mp
    linarith only [hv,h2,hy',hd]

theorem coefficientsB {e z j h r : ℝ}
    (he : 373/1000 ≤ e) (he' : e ≤ 377/1000)
    (hz : 249/1000 ≤ z) (hz' : z ≤ 251/1000) (hh : 0 ≤ h) (hl : h ≤ j)
    (hj : j ≤ 1/30000) (hr : r*(1-z-e)=(j-h)*(1-z)) :
    j-h ≤ r ∧ h+r ≤ 1/10000 ∧ -2/30000 ≤ -r*e ∧ -r*e ≤ 0 := by
  have h0 : 0 < 1-z-e := by linarith
  have hlo : j-h ≤ r := by
    apply (mul_le_mul_iff_left₀ h0).mp
    linarith only [hr,mul_nonneg (sub_nonneg.mpr hl) (by linarith : 0 ≤ e)]
  have hhi : r ≤ 3*(j-h) := by
    apply (mul_le_mul_iff_left₀ h0).mp
    linarith only [hr,mul_nonneg (sub_nonneg.mpr hl) (by linarith : 0 ≤ 2-2*z-3*e)]
  have hv := mul_le_mul (by linarith : r ≤ 1/10000) he' (by linarith) (by norm_num)
  have hp : 0 ≤ r*e := mul_nonneg (by linarith) (by linarith)
  refine ⟨hlo,by linarith,by linarith,by linarith⟩

end Near

