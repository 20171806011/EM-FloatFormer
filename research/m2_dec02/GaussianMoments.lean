import GaussianSech
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace M2Gaussian

noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1
noncomputable def I (y : ℝ) : ℝ := ∫ g, sech (y * (g / 2)) ∂γ
noncomputable def I' (y : ℝ) : ℝ := ∫ g, sechD (y * (g / 2)) * (g / 2) ∂γ
noncomputable def I'' (y : ℝ) : ℝ := ∫ g, sechDD (y * (g / 2)) * (g / 2)^2 ∂γ

private theorem second_moment : (∫ g : ℝ, g ^ 2 ∂γ) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

private theorem g_mem : MemLp (fun g : ℝ => g) 2 γ :=
  memLp_two_of_variance_ne_zero (by fun_prop) (by simp)

private theorem g2_int : Integrable (fun g : ℝ => g ^ 2) γ := g_mem.integrable_sq
private theorem g_abs_int : Integrable (fun g : ℝ => |g|) γ := (g_mem.integrable (by norm_num)).abs

private theorem abs_moment : (∫ g : ℝ, |g| ∂γ) ≤ 1 := by
  have bound : ∀ g : ℝ, |g| ≤ (1 + g^2) / 2 := fun g => by
    nlinarith [sq_nonneg (|g| - 1), sq_abs g]
  have h := integral_mono g_abs_int ((integrable_const (1 : ℝ)).add g2_int |>.div_const 2) bound
  simpa [integral_div, integral_add (integrable_const (1 : ℝ)) g2_int, second_moment] using h

private theorem sech_cont : Continuous sech := continuous_iff_continuousAt.2
  fun x => (sech_hasDerivAt x).continuousAt
private theorem sechD_cont : Continuous sechD := continuous_iff_continuousAt.2
  fun x => (sechD_hasDerivAt x).continuousAt
private theorem sechDD_cont : Continuous sechDD := by
  exact sech_cont.mul (continuous_const.sub (continuous_const.mul (sech_cont.pow 2)))

private theorem val_int (y : ℝ) : Integrable (fun g : ℝ => sech (y * (g / 2))) γ := by
  apply (integrable_const (1 : ℝ)).mono'
  · exact (sech_cont.comp (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun g => by
      simpa only [Real.norm_eq_abs, abs_of_pos (sech_pos _)] using sech_le_one (y * (g / 2))

private theorem g1_bound (y g : ℝ) :
    |sechD (y * (g / 2)) * (g / 2)| ≤ |g| / 2 := by
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  simpa using mul_le_mul_of_nonneg_right (abs_sechD_le (y * (g / 2))) (by positivity : 0 ≤ |g| / 2)

private theorem g2_bound (y g : ℝ) :
    |sechDD (y * (g / 2)) * (g / 2)^2| ≤ g^2 / 4 := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg (g / 2))]
  calc
    _ ≤ 1 * (g/2)^2 := mul_le_mul_of_nonneg_right (abs_sechDD_le _) (sq_nonneg _)
    _ = _ := by ring

private theorem meas1 (y : ℝ) : AEStronglyMeasurable (fun g : ℝ => sechD (y * (g / 2)) * (g / 2)) γ :=
  ((sechD_cont.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable

private theorem meas2 (y : ℝ) : AEStronglyMeasurable (fun g : ℝ => sechDD (y * (g / 2)) * (g / 2)^2) γ :=
  ((sechDD_cont.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable

set_option maxHeartbeats 1800000 in
private theorem integral_dominated_global (μ : Measure ℝ) (F D : ℝ → ℝ → ℝ) (b : ℝ → ℝ)
    (y : ℝ) (hm : ∀ t, AEStronglyMeasurable (F t) μ) (hi : Integrable (F y) μ)
    (hm' : AEStronglyMeasurable (D y) μ) (hb : ∀ t g, |D t g| ≤ b g)
    (hbi : Integrable b μ) (hd : ∀ t g, HasDerivAt (fun x => F x g) (D t g) t) :
    HasDerivAt (fun x => ∫ g, F x g ∂μ) (∫ g, D y g ∂μ) y := by
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (μ := μ) (s := Set.univ) (x₀ := y) (bound := b) Filter.univ_mem
    (Eventually.of_forall hm) hi hm' (Eventually.of_forall fun g t _ => hb t g)
    hbi (Eventually.of_forall fun g t _ => hd t g)).2

set_option maxHeartbeats 1800000 in
theorem I_hasDerivAt (y : ℝ) : HasDerivAt I (I' y) y := by
  apply integral_dominated_global γ (fun t g => sech (t * (g / 2)))
    (fun t g => sechD (t * (g / 2)) * (g / 2)) (fun g => |g| / 2) y
    (fun t => (val_int t).aestronglyMeasurable) (val_int y) (meas1 y) g1_bound
    (g_abs_int.div_const 2)
  intro t g
  convert (sech_hasDerivAt (t * (g / 2))).comp t ((hasDerivAt_id t).mul_const (g / 2))
    using 1 <;> first | rfl | simp

set_option maxHeartbeats 1800000 in
theorem I'_hasDerivAt (y : ℝ) : HasDerivAt I' (I'' y) y := by
  have hi := (g_abs_int.div_const 2).mono' (meas1 y) (Eventually.of_forall fun g => g1_bound y g)
  apply integral_dominated_global γ (fun t g => sechD (t * (g / 2)) * (g / 2))
    (fun t g => sechDD (t * (g / 2)) * (g / 2)^2) (fun g => g^2 / 4) y
    meas1 hi (meas2 y) g2_bound (g2_int.div_const 4)
  intro t g
  convert (((sechD_hasDerivAt (t * (g / 2))).comp t
    ((hasDerivAt_id t).mul_const (g / 2))).mul_const (g / 2)) using 1 <;> first
    | rfl
    | simp [pow_two, mul_assoc]

theorem I_nonneg (y : ℝ) : 0 ≤ I y := integral_nonneg fun _ => (sech_pos _).le

theorem I_le_one (y : ℝ) : I y ≤ 1 := by
  simpa [I] using integral_mono (val_int y) (integrable_const (1 : ℝ)) (fun g => sech_le_one (y * (g/2)))

theorem I_antitone_abs {x y : ℝ} (h : |x| ≤ |y|) : I y ≤ I x := by
  apply integral_mono (val_int y) (val_int x)
  intro g
  exact inv_anti₀ (Real.cosh_pos _) (Real.cosh_le_cosh.mpr
    (by simpa only [abs_mul] using mul_le_mul_of_nonneg_right h (abs_nonneg (g/2))))

theorem I''_zero : I'' 0 = -1/4 := by
  have h (g : ℝ) : sechDD (0*(g/2))*(g/2)^2 = g^2 * (-1/4) := by
    simp [sechDD, sech]
    ring
  unfold I''
  simp_rw [h]
  rw [integral_mul_const, second_moment, one_mul]

theorem I'_bound (y : ℝ) : |I' y| ≤ 1/2 := by
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ g : ℝ, |g|/2 ∂γ := integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      (g_abs_int.div_const 2) (Eventually.of_forall fun g => g1_bound y g)
    _ ≤ _ := by rw [integral_div]; linarith [abs_moment]

theorem I''_bound (y : ℝ) : |I'' y| ≤ 1/4 := by
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ g : ℝ, g^2/4 ∂γ := integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      (g2_int.div_const 4) (Eventually.of_forall fun g => g2_bound y g)
    _ = _ := by rw [integral_div, second_moment]

theorem I_lower (y : ℝ) : Real.exp (-(y^2 / 8)) ≤ I y := by
  let a := y^2/8
  let c := Real.exp (-a)
  have hle (g : ℝ) : (1+a - a*g^2)*c ≤ sech (y*(g/2)) := by
    calc
      _ ≤ Real.exp (a - a*g^2) * c := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (a - a*g^2)]) (Real.exp_pos _).le
      _ = Real.exp (-((y*(g/2))^2/2)) := by
        dsimp [c,a]; rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := exp_lower_sech _
  have h0 := integrable_const (μ := γ) (1+a)
  have h1 := g2_int.const_mul a
  have h := integral_mono ((h0.sub h1).mul_const c) (val_int y) hle
  change (∫ g : ℝ, (1 + a - a*g^2)*c ∂γ) ≤ I y at h
  rw [integral_mul_const, integral_sub h0 h1, integral_const_mul, second_moment] at h
  simpa [c, a] using h

#print axioms I_hasDerivAt
#print axioms I'_hasDerivAt
#print axioms I_nonneg
#print axioms I_le_one
#print axioms I_antitone_abs
#print axioms I''_zero
#print axioms I'_bound
#print axioms I''_bound
#print axioms I_lower

end M2Gaussian
