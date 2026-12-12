import Frontier

noncomputable section
namespace Pace

def H : ℝ := 784/225
def tau : ℝ := 15/28
def J : ℝ := 704/45
def cap : ℝ := 110/441
def holdClock : Clock := ⟨1,H,by norm_num⟩
def C (x : ℝ) := cost holdClock x
def P (x y : ℝ) := (1-x)*(1-y)
def R (x : ℝ) := x*(1-x)
def K (x y z : ℝ) := C x + (1-x)*C y + x*C z
def admissible (x y z : ℝ) : Prop :=
  0<x ∧ 0<y ∧ 0<z ∧ x+y≤1 ∧ x+z≤1

theorem clock_min {t : ℝ} (ht : 0 < t) : C tau ≤ C t := by
  apply sub_nonneg.mp
  have he : C t - C tau = (28*t-15)^2/(225*t) := by
    unfold C cost holdClock tau H
    field_simp
    ring
  rw [he]
  positivity

theorem clock_order {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ tau) :
    C y ≤ C x :=
  cost_tight (c:=holdClock) (D:=tau) (by norm_num [holdClock,H])
    (by norm_num [holdClock,H,tau]) hx hxy hy

theorem unpaid_late {x y : ℝ} (hy : 0 < y) (hl : x+y ≤ 1) :
    R x ≤ P x y := by
  unfold R P
  nlinarith [mul_nonneg (show 0 ≤ 1-x by linarith) (show 0 ≤ 1-x-y by linarith)]

theorem full_two {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    C x + C (1-x) = 1/(R x)+H := by
  have ht : 0 < 1-x := sub_pos.mpr hu
  unfold C cost holdClock R
  field_simp
  ring

theorem price_tangent {p r : ℝ} (hp : 0<p) (hr : 0<r) :
    1/p+H+1/p^2*p ≤ 1/r+H+1/p^2*r := by
  apply sub_nonneg.mp
  have he : (1/r+H+1/p^2*r)-(1/p+H+1/p^2*p) = (r-p)^2/(r*p^2) := by
    field_simp
    ring
  rw [he]
  positivity

theorem fixed_two_support {x y p : ℝ} (hx : 0 < x) (hy : 0 < y) (hl : x+y ≤ 1)
    (hp : 0 < p) (hp' : p ≤ 1/4) :
    1/p+H+1/p^2*p ≤ K x y y + 1/p^2 * P x y := by
  have hu : x < 1 := by linarith
  have ht : 0 < 1-x := by linarith
  have hr : 0 < R x := mul_pos hx ht
  apply (price_tangent hp hr).trans
  rw [← full_two hx hu]
  have he : K x y y + 1/p^2 * P x y - (C x+C (1-x)+1/p^2 * R x) =
      (1-x-y)*(1/(y*(1-x))-H+1/p^2*(1-x)) := by
    unfold K P R C cost holdClock
    field_simp
    ring
  apply sub_nonneg.mp
  rw [he]
  have hprice : (16:ℝ) ≤ 1/p^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  apply mul_nonneg (by linarith)
  unfold H
  rcases le_total (1-x) (1/2) with h|h
  · have hi : 4 ≤ 1/(y*(1-x)) :=
      (le_div_iff₀ (by positivity)).mpr (by nlinarith)
    linarith [show 0 ≤ 1/p^2*(1-x) by positivity]
  · have h1 : 16*(1/2) ≤ 1/p^2*(1-x) := by gcongr
    linarith [show 0 ≤ 1/(y*(1-x)) by positivity]

theorem post_choice {x y z L : ℝ} (h : admissible x y z) (hl : H ≤ L) :
    K x (1-x) z + L * R x ≤ K x y z + L * P x y := by
  obtain ⟨hx,hy,_,hlx,_⟩ := h
  have ht : 0 < 1-x := by linarith
  have he : K x y z+L*P x y - (K x (1-x) z + L * R x) =
      (1-x)*(1-x-y)*(1/(y*(1-x))+(L-H)) := by
    unfold K P R C cost holdClock
    field_simp
    ring
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg (mul_nonneg ht.le (by linarith))
    (add_nonneg (by positivity) (sub_nonneg.mpr hl))

theorem long_first {x y z : ℝ} (h : admissible x y z) (hx : 1-tau ≤ x) :
    1/(R x)+H ≤ K x y z := by
  obtain ⟨hx0,hy,hz,hxy,hxz⟩ := h
  have ht : 0 < 1-x := by linarith
  have h1 := clock_order hy (by linarith : y ≤ 1-x) (by linarith)
  have h2 := clock_order hz (by linarith : z ≤ 1-x) (by linarith)
  rw [← full_two hx0 (by linarith)]
  unfold K
  linarith [mul_le_mul_of_nonneg_left h1 ht.le,mul_le_mul_of_nonneg_left h2 hx0.le]

theorem deterministic_floor {x y z p : ℝ} (h : admissible x y z)
    (hl : tau*(1-tau) ≤ p) (hm : P x y ≤ p) : 1/p+H ≤ K x y z := by
  obtain ⟨hx,hy,hz,hxy,hxz⟩ := h
  have ht : 0 < 1-x := by linarith
  rcases le_total (1-tau) x with h1|h1
  · apply le_trans _ (long_first ⟨hx,hy,hz,hxy,hxz⟩ h1)
    exact add_le_add (one_div_le_one_div_of_le (mul_pos hx ht) ((unpaid_late hy hxy).trans hm)) le_rfl
  · have h2 := clock_order hx h1 (by norm_num [tau])
    have hg : 1/p+H ≤ C tau + C (1-tau) := by
      rw [full_two (by norm_num [tau]) (by norm_num [tau])]
      exact add_le_add (one_div_le_one_div_of_le (by norm_num [R,tau]) hl) le_rfl
    unfold K
    linarith [mul_le_mul_of_nonneg_left (clock_min hy) ht.le,
      mul_le_mul_of_nonneg_left (clock_min hz) hx.le]

theorem chord_identity {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    K x (1-x) tau + J*R x - (4+H+J/4) =
      (12*x-5)^2*(9-19*x)/(225*x) := by
  have ht : 0 < 1-x := sub_pos.mpr hu
  unfold K C cost holdClock R tau H J
  field_simp
  ring

theorem chord_support {x y z : ℝ} (h : admissible x y z) :
    4+H+J/4 ≤ K x y z + J*P x y := by
  obtain ⟨hx,hy,hz,hxy,hxz⟩ := h
  have ht : 0 < 1-x := by linarith
  have hr : 0 < R x := mul_pos hx ht
  rcases le_total (1-tau) x with hl|hl
  · have hk := long_first ⟨hx,hy,hz,hxy,hxz⟩ hl
    have hp := unpaid_late hy hxy
    have hu : R x ≤ 1/4 := by unfold R; nlinarith [sq_nonneg (x-1/2)]
    have hm := price_tangent (by norm_num : (0:ℝ) < 1/4) hr
    unfold J
    linarith
  · apply le_trans _ (post_choice ⟨hx,hy,hz,hxy,hxz⟩ (show H ≤ J by norm_num [H,J]))
    have hc : 4+H+J/4 ≤ K x (1-x) tau + J*R x := by
      apply sub_nonneg.mp
      rw [chord_identity hx (by linarith)]
      have hn : 0 < 9-19*x := by unfold tau at hl; linarith
      positivity
    unfold K at hc ⊢
    linarith [mul_le_mul_of_nonneg_left (clock_min hz) hx.le]

end Pace
#print axioms Pace.clock_min
#print axioms Pace.clock_order
#print axioms Pace.unpaid_late
#print axioms Pace.full_two
#print axioms Pace.price_tangent
#print axioms Pace.fixed_two_support
#print axioms Pace.post_choice
#print axioms Pace.long_first
#print axioms Pace.deterministic_floor
#print axioms Pace.chord_identity
#print axioms Pace.chord_support
