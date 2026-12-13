import After
import Eight
import Mathlib.Algebra.BigOperators.Intervals
open scoped InnerProductSpace
open Finset
noncomputable section
namespace Spectral

section
variable {U E Z X M : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

theorem length_loss (H : Channel X U E) (T : Outer U E Z) (hg : H.gapRatio = 0)
    (x : X) (a : Probe U) (b : E) :
    (‖slope H x‖-‖b‖)^2 ≤ lossPart H x a b := by
  have h (v : Probe U) (d : E) : ‖T.make (probeVec v) d‖ = ‖d‖ := by
    nlinarith [outer_norm T v d,norm_nonneg (T.make (probeVec v) d),norm_nonneg d]
  have hl := abs_norm_sub_norm_le (feature H T x) (T.make (probeVec a) b)
  have ht := (sandwich H T x a b).1
  rw [hg,sub_zero,one_mul,dist_eq_norm] at ht
  have hu := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs, feature,h,h] at hu
  exact hu.trans ht

theorem average_length (H : Channel X U E) (T : Outer U E Z) (hg : H.gapRatio = 0)
    (x : X) (a : Probe U) (u v : E) :
    (‖slope H x‖-(‖u‖+‖v‖)/2)^2 ≤ cost H x ⟨a,u,v⟩ := by
  have hn := length_loss H T hg x a (-v)
  rw [norm_neg] at hn
  simp only [cost]
  nlinarith [length_loss H T hg x a u,sq_nonneg (‖u‖-‖v‖)]

def midpointGain (R : Readout M Bool U E) := (‖R.quote false‖+‖R.quote true‖)/2

theorem two_options (H : Channel X U E) (T : Outer U E Z) (hg : H.gapRatio = 0)
    (R : Readout M Bool U E) (m : M) (x : X) :
    (‖slope H x‖-midpointGain R)^2 ≤ cost H x (decode R m) ∨
      ‖slope H x‖^2 ≤ cost H x (decode R m) := by
  unfold decode midpointGain
  cases R.write m true <;> cases R.write m false
  · right; rw [no_receipt]; exact le_add_of_nonneg_left (sq_nonneg _)
  · exact Or.inl (average_length H T hg x _ _ _)
  · left; rw [add_comm]; exact average_length H T hg x _ _ _
  · right; rw [no_receipt]; exact le_add_of_nonneg_left (sq_nonneg _)

theorem pair_floor (H : Channel X U E) (T : Outer U E Z) (hg : H.gapRatio = 0)
    (R : Readout M Bool U E) (m n : M) (x y : X)
    (hx : ((‖slope H y‖-‖slope H x‖)/2)^2 ≤ ‖slope H x‖^2)
    (hy : ((‖slope H y‖-‖slope H x‖)/2)^2 ≤ ‖slope H y‖^2) :
    ((‖slope H y‖-‖slope H x‖)/2)^2 ≤
      max (cost H x (decode R m)) (cost H y (decode R n)) := by
  rcases two_options H T hg R m x with h|h
  · rcases two_options H T hg R n y with g|g
    · nlinarith [le_max_left (cost H x (decode R m)) (cost H y (decode R n)),
        le_max_right (cost H x (decode R m)) (cost H y (decode R n)),
        sq_nonneg (‖slope H x‖+‖slope H y‖-2*midpointGain R)]
    exact le_max_of_le_right (hy.trans g)
  exact le_max_of_le_left (hx.trans h)

end


/-- Angular part of the two-dimensional command error. -/
theorem turn_error {y r B C : ℝ}
    (hy : 0 ≤ y) (hr : 0 ≤ r) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hBs : B^2 = 1+y^2) (hCs : C^2 = 1+r^2) :
    2*(B - (1+y*r)/C) ≤ (y-r)^2 := by
  have he : (B*C-(1+y*r))*(B*C+(1+y*r)) = (y-r)^2 := by
    linear_combination C^2*hBs + (1+y^2)*hCs
  have hl : 2 ≤ B*C+(1+y*r) := by nlinarith [mul_nonneg hy hr]
  have hu : 0 ≤ B*C-(1+y*r) := by
    by_contra! h
    nlinarith [mul_neg_of_neg_of_pos h (show 0 < B*C+(1+y*r) by linarith)]
  have h1 : 2*(B*C-(1+y*r)) ≤ (y-r)^2 := by
    rw [←he,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left hl hu
  rw [← mul_div_cancel_right₀ B (show C ≠ 0 by linarith),←sub_div,←mul_div_assoc,
    div_le_iff₀ (show 0<C by linarith)]
  exact h1.trans (le_mul_of_one_le_right (sq_nonneg _) hC)

/-- Slack due to the nonconstant response length. -/
theorem radial_room {h y A B : ℝ} (hh : 0 ≤ h)
    (hy : h/2 ≤ y) (hy' : y ≤ h)
    (ha : 1 ≤ A) (hb : 1 ≤ B) (ha' : A ≤ 6/5) (hb' : B ≤ 6/5)
    (hAs : A^2 = 1+h^2) (hBs : B^2 = 1+y^2) :
    h^3*(h-y) ≤ 25*((B-1)*(A-B)) := by
  have ab : B ≤ A := by nlinarith
  have h1 : h^2 ≤ 10*(B-1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 5/2 - (1+B) by linarith)]
  have h2 : h*(h-y) ≤ (5/2)*(A-B) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ab) (show 0 ≤ 5/2-(A+B) by linarith),
      mul_nonneg (show 0 ≤ y by linarith) (sub_nonneg.mpr hy')]
  have he := mul_le_mul h1 h2 (mul_nonneg hh (sub_nonneg.mpr hy')) (by linarith)
  linarith

theorem plateau_upper {h y r A B C : ℝ} (hh : 0 ≤ h)
    (hy : h/2 ≤ y) (hy' : y ≤ h) (hr : 0 ≤ r)
    (ha : 1 ≤ A) (hb : 1 ≤ B) (hc : 1 ≤ C) (ha' : A ≤ 6/5) (hb' : B ≤ 6/5)
    (hAs : A^2 = 1+h^2) (hBs : B^2 = 1+y^2) (hCs : C^2 = 1+r^2)
    (close : 32*(y-r)^2 ≤ h^3*(h-y)) :
    1+y^2+((1+A)/2)^2-(1+A)*((1+y*r)/C) ≤ ((A-1)/2)^2 := by
  have h1 := turn_error (by linarith : 0 ≤ y) hr hb hc hBs hCs
  have h2 := radial_room hh hy hy' ha hb ha' hb' hAs hBs
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1+A)/2 by linarith)
  have h4 := mul_le_mul_of_nonneg_right
    (show (1+A)/2 ≤ 6/5 by linarith) (sq_nonneg (y-r))
  linarith [sq_nonneg (y-r)]

theorem run_precision {h z u e w : ℝ} (hh : 0 ≤ h) (he : 0 ≤ e)
    (hw : 0 ≤ w) (hsmall : 8*e ≤ h) (hgap : w ≤ 1-z)
    (hclose : (z-u)^2 ≤ e^2*w) :
    32*(h*z-h*u)^2 ≤ h^3*(h-h*z) := by
  have h1 : 32*e^2 ≤ h^2 := by nlinarith
  have h2 := mul_le_mul h1 hgap hw (sq_nonneg h)
  have h3 : 32*(z-u)^2 ≤ h^2*(1-z) := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg h)
  linarith

theorem run_saturated {h z e : ℝ} (he : 0 ≤ e) (hsmall : 8*e ≤ h)
    (hz : z ≤ 1) (hgap : 1-z ≤ 2*e^2) :
    32*(h*z-h)^2 ≤ h^3*(h-h*z) := by
  have h1 : 32*(1-z) ≤ h^2 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hz)
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg h)
  linarith

theorem odd_even_names (n : ℕ) :
    (∑ i ∈ range n, (2^(i+2)+2^(i+1) : ℕ))+6 = 6*2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ,pow_succ]
    omega

theorem run_window_step (n j : ℕ) :
    n+(min (j+1) (2*n)+1)/2 ≤ n+(min j (2*n)+1)/2+1 := by omega

end Spectral

#print axioms Spectral.length_loss
#print axioms Spectral.average_length
#print axioms Spectral.two_options
#print axioms Spectral.pair_floor
#print axioms Spectral.turn_error
#print axioms Spectral.radial_room
#print axioms Spectral.plateau_upper
#print axioms Spectral.run_precision
#print axioms Spectral.run_saturated
#print axioms Spectral.odd_even_names
#print axioms Spectral.run_window_step
