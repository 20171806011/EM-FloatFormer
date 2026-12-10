import ClockRisk
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Q2PhaseClock
open Set MeasureTheory intervalIntegral

noncomputable def velocityBump (K r x : ℝ) : ℝ := max 0 (r-K*|x|)
noncomputable def timeBump (K r x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, velocityBump K r t

theorem continuous_velocityBump (K r : ℝ) : Continuous (velocityBump K r) := by
  unfold velocityBump
  exact continuous_const.max (continuous_const.sub (continuous_const.mul continuous_abs))

theorem velocity_bounds (K r x : ℝ) (hK : 0≤K) (hr : 0≤r) :
    0≤velocityBump K r x ∧ velocityBump K r x≤r := by
  unfold velocityBump
  exact ⟨le_max_left _ _,max_le hr (by nlinarith [mul_nonneg hK (abs_nonneg x)])⟩

theorem velocity_lipschitz (K r x y : ℝ) (hK : 0≤K) :
    |velocityBump K r x-velocityBump K r y|≤K*|x-y| := by
  unfold velocityBump
  rw [max_comm 0 (r-K*|x|),max_comm 0 (r-K*|y|)]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  have q : r-K*|x|-(r-K*|y|)=-(K*(|x|-|y|)) := by ring
  rw [q,abs_neg,abs_mul,abs_of_nonneg hK]
  exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) hK

theorem timeBump_derivative (K r x : ℝ) :
    HasDerivAt (timeBump K r) (velocityBump K r x) x :=
  ((continuous_velocityBump K r).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem integral_affine (K r x : ℝ) :
    (∫ t in (0:ℝ)..x, r-K*t) = r*x-K*x^2/2 := by
  have hv : Continuous (fun t : ℝ => r-K*t) := continuous_const.sub (continuous_const.mul continuous_id)
  have hd (y : ℝ) : HasDerivAt (fun z : ℝ => r*z-(K/2)*z^2) (r-K*y) y := by
    convert ((hasDerivAt_id y).const_mul r).sub (((hasDerivAt_id y).pow 2).const_mul (K/2)) using 1
    · funext z
      simp only [id,Pi.sub_apply,Pi.pow_apply]
    · simp only [id]
      ring
  rw [integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (hv.intervalIntegrable _ _)]
  ring

theorem bump_odd (K r x : ℝ) : timeBump K r (-x) = -timeBump K r x := by
  have h := intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=x) (velocityBump K r)
  have h' : (∫ t in (0:ℝ)..x, velocityBump K r t) = ∫ t in -x..(0:ℝ), velocityBump K r t := by
    simpa [velocityBump,abs_neg] using h
  unfold timeBump
  rw [h',integral_symm]

theorem timeBump_at_height (K r h : ℝ) (hK : 0≤K) (hh : 0≤h) (hR : K*h≤r) :
    timeBump K r h=r*h-K*h^2/2 := by
  unfold timeBump
  rw [integral_congr (g:=fun t : ℝ => r-K*t) ?_,integral_affine]
  intro t ht
  rw [uIcc_of_le hh] at ht
  rw [velocityBump,abs_of_nonneg ht.1,max_eq_right]
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left ht.2 hK).trans hR)

theorem bump_saturates (K r h x : ℝ) (hK : 0≤K) (hR : r=K*h) (hh : 0≤h) (hx : h≤x) :
    timeBump K r x=timeBump K r h := by
  have zz : (∫ t in h..x, velocityBump K r t)=0 := by
    rw [integral_congr (g:=fun _ => (0:ℝ)) ?_,intervalIntegral.integral_zero]
    intro y hy
    rw [uIcc_of_le hx] at hy
    rw [velocityBump,hR,abs_of_nonneg (hh.trans hy.1),max_eq_left]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left hy.1 hK)
  have cont := continuous_velocityBump K r
  have adj := integral_add_adjacent_intervals (μ:=volume)
    (cont.intervalIntegrable 0 h) (cont.intervalIntegrable h x)
  unfold timeBump
  rw [zz,add_zero] at adj
  exact adj.symm

theorem bump_nonneg_on_pos (K r x : ℝ) (hx : 0≤x) : 0≤timeBump K r x := by
  unfold timeBump
  have hf := continuous_velocityBump K r
  have h := integral_mono_on (μ:=volume) (f:=fun _ => (0:ℝ)) (g:=velocityBump K r) hx
    (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
    (fun _ _ => le_max_left _ _)
  simpa only [intervalIntegral.integral_zero] using h

theorem bump_nondec_pos (K r x y : ℝ) (hxy : x≤y) : timeBump K r x≤timeBump K r y := by
  unfold timeBump
  have cf := continuous_velocityBump K r
  have hs := integral_mono_on (μ:=volume) (f:=fun _ => (0:ℝ)) (g:=velocityBump K r) hxy
    (continuous_const.intervalIntegrable _ _) (cf.intervalIntegrable _ _) (fun _ _ => le_max_left _ _)
  rw [intervalIntegral.integral_zero] at hs
  have h := integral_add_adjacent_intervals (μ:=volume) (cf.intervalIntegrable 0 x) (cf.intervalIntegrable x y)
  linarith

theorem bump_matches_all_timestamps (K r h L eta x : ℝ)
    (hK : 0≤K) (hh : 0≤h) (hR : K*h≤r) (hr : r*h-K*h^2/2=eta)
    (hg : h=L ∨ r=K*h) (hx : |x|≤L) :
    |timeBump K r x|≤eta := by
  have ht : timeBump K r h=eta := (timeBump_at_height K r h hK hh hR).trans hr
  have w : timeBump K r |x|≤eta := by
    by_cases H : |x|≤h
    · exact (bump_nondec_pos K r _ _ H).trans_eq ht
    · rcases hg with q|q
      · exact False.elim (H (q ▸ hx))
      · exact (bump_saturates K r h |x| hK q hh (le_of_not_ge H)).trans_le ht.le
  have n := bump_nonneg_on_pos K r |x| (abs_nonneg x)
  by_cases h0 : 0≤x
  · rw [abs_of_nonneg h0] at w n
    rwa [abs_of_nonneg n]
  · have h1 : x≤0 := le_of_not_ge h0
    rw [abs_of_nonpos h1,bump_odd] at w n
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- Taylor remainder obtained by integrating a Lipschitz derivative bound, not by assuming a second derivative exists at a knot. -/
theorem Taylor_pos (v : ℝ → ℝ) (K x : ℝ) (hx : 0≤x) (H : Continuous v)
    (hv : ∀ y, 0≤y → y≤x → |v y-v 0|≤K*y) :
    |(∫ y in (0:ℝ)..x, v y-v 0)|≤K*x^2/2 := by
  have f : Continuous (fun y : ℝ => v y-v 0) := H.sub continuous_const
  have CL : Continuous (fun y : ℝ => (0:ℝ)-K*y) := continuous_const.sub (continuous_const.mul continuous_id)
  have CR : Continuous (fun y : ℝ => (0:ℝ)-(-K)*y) := continuous_const.sub (continuous_const.mul continuous_id)
  have lo := integral_mono_on (μ:=volume) hx (CL.intervalIntegrable _ _) (f.intervalIntegrable _ _)
    (fun y hy => by linarith [(abs_le.mp (hv y hy.1 hy.2)).1])
  have hi := integral_mono_on (μ:=volume) hx (f.intervalIntegrable _ _) (CR.intervalIntegrable _ _)
    (fun y hy => by linarith [(abs_le.mp (hv y hy.1 hy.2)).2])
  rw [integral_affine] at lo hi
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Taylor_from_clock_speed (v : ℝ → ℝ) (K x : ℝ) (H : Continuous v)
    (hv : ∀ y, |y|≤|x| → |v y-v 0|≤K*|y|) :
    |(∫ y in (0:ℝ)..x, v y)-v 0*x|≤K*x^2/2 := by
  have J : (∫ y in (0:ℝ)..x, v y-v 0) = (∫ y in (0:ℝ)..x, v y)-v 0*x := by
    rw [integral_sub (H.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const]
    simp [smul_eq_mul,mul_comm]
  rw [←J]
  by_cases h : 0≤x
  · apply Taylor_pos v K x h H
    intro y hy hy'
    simpa only [abs_of_nonneg hy] using hv y (by simpa [abs_of_nonneg h,abs_of_nonneg hy] using hy')
  · have h0 : 0≤(-x) := by linarith
    have cv : Continuous (fun y => v (-y)) := H.comp continuous_neg
    have B := Taylor_pos (fun y => v (-y)) K (-x) h0 cv (by
      intro y hy hy'
      simpa only [neg_zero,abs_neg,abs_of_nonneg hy] using
        hv (-y) (by simpa only [abs_neg,abs_of_nonneg hy,abs_of_nonpos (le_of_not_ge h)] using hy'))
    simp only [neg_zero,neg_sq] at B
    have e := intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=-x) (fun y => v y-v 0)
    simp only [neg_neg,neg_zero] at e
    simpa only [e,intervalIntegral.integral_symm 0 x,abs_neg] using B

#print axioms continuous_velocityBump
#print axioms velocity_bounds
#print axioms velocity_lipschitz
#print axioms timeBump_derivative
#print axioms integral_affine
#print axioms bump_odd
#print axioms timeBump_at_height
#print axioms bump_saturates
#print axioms bump_nonneg_on_pos
#print axioms bump_nondec_pos
#print axioms bump_matches_all_timestamps
#print axioms Taylor_pos
#print axioms Taylor_from_clock_speed
end Q2PhaseClock
