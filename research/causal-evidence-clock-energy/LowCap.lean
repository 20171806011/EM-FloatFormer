import Hold

noncomputable section
namespace Pace

def W (x : ℝ) := K x (1-x) tau
def slope (u : ℝ) := (1/u^2-2*H*u-56/225)/(1-2*u)

theorem slope_floor {u : ℝ} (hu : 0<u) (hu' : u ≤ 5/12) :
    J ≤ slope u := by
  have hp : 0 < 1-2*u := by linarith
  have hp' : 0 < 1-u*2 := by linarith
  have he : slope u-J =
      (5-12*u)*(15+36*u-152*u^2)/(75*u^2*(1-2*u)) := by
    unfold slope J H
    field_simp
    ring
  apply sub_nonneg.mp
  rw [he]
  have h1 : 0 ≤ 5-12*u := by linarith
  have h2 : 0 < 15+36*u-152*u^2 := by nlinarith
  positivity

theorem low_remainder {u x : ℝ} (hu : 0 < u) (hu' : u ≤ 5/12)
    (hx : 0 < x) (hx' : x ≤ 5/12) :
    W x + slope u * R x - (W u + slope u * R u) =
      (x-u)^2 * (1/(x*u^2)+H-slope u) := by
  have hp : 0 < 1-2*u := by linarith
  have hp' : 0 < 1-u*2 := by linarith
  have hy : 0 < 1-x := by linarith
  have hz : 0 < 1-u := by linarith
  unfold W K C cost holdClock H tau slope R
  unfold H
  field_simp
  ring

theorem low_tangent {u x : ℝ} (hu : 0 < u) (hu' : u ≤ 5/12)
    (hx : 0 < x) (hx' : x ≤ 5/12) :
    W u + slope u * R u ≤ W x + slope u * R x := by
  have hp : 0 < 1-2*u := by linarith
  have hp' : 0 < 1-u*2 := by linarith
  have he : 1/(x*u^2)+H-slope u =
      ((1-2*u)/x-1+(56/15)*u^2)/(u^2*(1-2*u)) := by
    unfold slope H
    field_simp
    ring
  apply sub_nonneg.mp
  rw [low_remainder hu hu' hx hx',he]
  have h1 : (1-2*u)/(5/12) ≤ (1-2*u)/x := by gcongr
  have h2 : 0 ≤ (1-2*u)/x-1+(56/15)*u^2 := by
    nlinarith [sq_nonneg (u-5/12)]
  positivity

theorem low_support {x y z u : ℝ} (h : admissible x y z) (hu : 0 < u) (hu' : u ≤ 5/12) :
    W u + slope u * R u ≤ K x y z + slope u * P x y := by
  have hs := slope_floor hu hu'
  have hh : H ≤ slope u := (show H ≤ J by norm_num [H,J]).trans hs
  have h0 : 0 ≤ slope u := (show 0 ≤ H by norm_num [H]).trans hh
  obtain ⟨hx,hy,hz,hxy,hxz⟩ := h
  have ht : 0 < 1-x := by linarith
  rcases le_total x (5/12) with he|he
  · apply (low_tangent hu hu' hx he).trans
    apply le_trans _ (post_choice ⟨hx,hy,hz,hxy,hxz⟩ hh)
    unfold W K
    linarith [mul_le_mul_of_nonneg_left (clock_min hz) hx.le]
  have hp := unpaid_late hy hxy
  rcases le_total (R (5/12)) (P x y) with hg|hg
  · have hs' := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hg)
    have hc := chord_support (x:=x) (y:=y) (z:=z) ⟨hx,hy,hz,hxy,hxz⟩
    have hq : W (5/12) + J*R (5/12) = 4+H+J/4 := by
      norm_num [W,K,C,cost,holdClock,tau,H,J,R]
    linarith [low_tangent hu hu' (by norm_num : (0:ℝ)<5/12) le_rfl]
  by_cases h5 : x = 5/12
  · subst x
    apply (low_tangent hu hu' (by norm_num : (0:ℝ) < 5/12) le_rfl).trans
    apply le_trans _ (post_choice ⟨by norm_num,hy,hz,hxy,hxz⟩ hh)
    unfold W K
    linarith [clock_min hz]
  have hhx : 7/12 ≤ x := by
    have h1 := hp.trans hg
    unfold R at h1
    by_contra h2
    nlinarith [mul_pos (show 0 < x-5/12 by exact sub_pos.mpr (lt_of_le_of_ne he (Ne.symm h5)))
      (show 0 < 7/12-x by linarith)]
  have hw : W (1-x) ≤ K x y z := by
    have hg' := long_first (x:=x) (y:=y) (z:=z) ⟨hx,hy,hz,hxy,hxz⟩ (by unfold tau; linarith)
    rw [← full_two hx (by linarith)] at hg'
    unfold W K
    rw [sub_sub_cancel]
    unfold K at hg'
    linarith [mul_le_mul_of_nonneg_left (clock_min hx) ht.le]
  apply (low_tangent hu hu' ht (by linarith)).trans
  rw [show R (1-x)=R x by unfold R; ring]
  exact add_le_add hw (mul_le_mul_of_nonneg_left hp h0)

end Pace
#print axioms Pace.slope_floor
#print axioms Pace.low_remainder
#print axioms Pace.low_tangent
#print axioms Pace.low_support
