import GaussianKink
import Mathlib.Analysis.Real.Pi.Bounds

/-! Uniform integrability of the actual finite Gaussian crease penalties
and the integrated leading coefficient. -/
noncomputable section
namespace M5.GaussianKink
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
open M5.GaussianFold

def bell (z : ℝ) := exp (-(1/2:ℝ)*z^2)
def secondMoment := ∫ u : ℝ, u^2*phi u

theorem bell_second_integrable : Integrable fun z : ℝ => z^2*bell z := by
  simpa [bell] using integrable_rpow_mul_exp_neg_mul_sq (by norm_num : 0 < (1/2:ℝ))
    (by norm_num : -1 < (2:ℝ))

theorem phi_second_integrable : Integrable fun z : ℝ => z^2*phi z := by
  convert bell_second_integrable.const_mul (√(2*π))⁻¹ using 1
  ext z
  unfold bell phi
  ring

theorem opposite_density (z u : ℝ) (hz : 0≤z) (hu : u≤0) : phi (z-u) ≤ bell z * phi u := by
  unfold phi bell
  rw [show exp (-(1/2:ℝ)*z^2)*((√(2*π))⁻¹*exp (-(1/2:ℝ)*u^2)) =
      (√(2*π))⁻¹*(exp (-(1/2:ℝ)*z^2)*exp (-(1/2:ℝ)*u^2)) by ring, ←exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hz hu]

theorem minority_bounds (L z : ℝ) (hL : 0<L) (hz : 0≤z) :
    mass (-L) 0 z ≤ bell z ∧ mass (-L) 0 z*(mean (-L) 0 z)^2 ≤ bell z*secondMoment := by
  have hn : -L≤0 := by linarith
  have bp : 0≤bell z := (exp_pos _).le
  have hc := phi_continuous.comp (continuous_const.sub continuous_id : Continuous (fun u : ℝ => z-u))
  have hh : (∫ u in -L..0, phi u) ≤ 1 := by
    rw [intervalIntegral.integral_of_le hn, ←phi_mass]
    exact setIntegral_le_integral phi_integrable (ae_of_all _ fun u => (phi_pos u).le)
  have h2 : (∫ u in -L..0, u^2*phi u) ≤ secondMoment := by
    rw [intervalIntegral.integral_of_le hn]
    exact setIntegral_le_integral phi_second_integrable (ae_of_all _ fun u =>
      mul_nonneg (sq_nonneg _) (phi_pos _).le)
  constructor
  · calc
      _ ≤ ∫ u in -L..0, bell z*phi u := intervalIntegral.integral_mono_on hn (hc.intervalIntegrable _ _)
        ((continuous_const.mul phi_continuous).intervalIntegrable _ _)
        (fun u hu => opposite_density z u hz hu.2)
      _ ≤ _ := by rw [intervalIntegral.integral_const_mul]; simpa using mul_le_mul_of_nonneg_left hh bp
  · have hv := within_variance (-L) 0 1 z 0 (by linarith)
    have nn := loss_nonneg (-L) 0 1 z (1*mean (-L) 0 z) hn
    have base : mass (-L) 0 z*mean (-L) 0 z^2 ≤ loss (-L) 0 1 z 0 := by nlinarith [hv]
    calc
      _ ≤ _ := base
      _ = ∫ u in -L..0, u^2*phi (z-u) := by simp [loss]
      _ ≤ ∫ u in -L..0, bell z*(u^2*phi u) := by
        apply intervalIntegral.integral_mono_on hn (((continuous_id.pow 2).mul hc).intervalIntegrable _ _)
          ((continuous_const.mul ((continuous_id.pow 2).mul phi_continuous)).intervalIntegrable _ _)
        intro u hu
        simpa [mul_left_comm] using mul_le_mul_of_nonneg_left (opposite_density z u hz hu.2) (sq_nonneg u)
      _ ≤ _ := by rw [intervalIntegral.integral_const_mul]; exact mul_le_mul_of_nonneg_left h2 bp

theorem majority_mean (L z : ℝ) (hL : 1≤L) (hz : 0≤z) :
    0≤mean 0 L z ∧ mean 0 L z ≤ z+exp (1/2:ℝ) := by
  have hpos : 0<L := by linarith
  have hc := phi_continuous.comp (continuous_const.sub continuous_id : Continuous (fun u : ℝ => z-u))
  have hm := mass_positive 0 L z hpos
  have lower (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : exp (-(1/2:ℝ))*phi z ≤ phi (z-u) := by
    unfold phi
    rw [show exp (-(1/2:ℝ))*((√(2*π))⁻¹*exp (-(1/2:ℝ)*z^2)) =
       (√(2*π))⁻¹*(exp (-(1/2:ℝ))*exp (-(1/2:ℝ)*z^2)) by ring, ←exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    nlinarith [mul_nonneg hz hu.1, mul_nonneg (sub_nonneg.mpr hu.2) (add_nonneg hu.1 zero_le_one)]
  have low : exp (-(1/2:ℝ))*phi z ≤ mass 0 L z := by
    calc
      _ = ∫ _u in (0:ℝ)..1, exp (-(1/2:ℝ))*phi z := by simp
      _ ≤ ∫ u in (0:ℝ)..1, phi (z-u) := intervalIntegral.integral_mono_on zero_le_one
        intervalIntegrable_const (hc.intervalIntegrable _ _) lower
      _ ≤ _ := intervalIntegral.integral_mono_interval le_rfl zero_le_one hL
        (ae_of_all _ fun u => (phi_pos _).le) (hc.intervalIntegrable _ _)
  have lo := mul_le_mul_of_nonneg_left low (exp_pos (1/2:ℝ)).le
  rw [←mul_assoc, ←exp_add, add_neg_cancel, exp_zero, one_mul] at lo
  constructor
  · exact div_nonneg (intervalIntegral.integral_nonneg hpos.le fun u hu =>
      mul_nonneg hu.1 (phi_pos _).le) hm.le
  · unfold mean
    apply (div_le_iff₀ hm).2
    rw [moment_formula,sub_zero,add_mul]
    linarith [phi_pos (z-L)]

def envelope (a b z : ℝ) := 2*(a^2+b^2) *
  (secondMoment + 2*z^2 + 2*(exp (1/2:ℝ))^2)*bell z

theorem envelope_integrable (a b : ℝ) : Integrable (envelope a b) := by
  have ib := integrable_exp_neg_mul_sq (by norm_num : 0 < (1/2:ℝ))
  have h : Integrable (fun z : ℝ => (secondMoment+2*exp (1/2:ℝ)^2)*bell z + 2*(z^2*bell z)) :=
    (ib.const_mul _).add (bell_second_integrable.const_mul 2)
  convert h.const_mul (2*(a^2+b^2)) using 1
  ext z
  unfold envelope
  ring

theorem gain_nonneg (L a b z : ℝ) (hL : 0<L) : 0 ≤ gain L a b z := by
  have h := (mass_positive (-L) 0 z (by linarith)).le
  have k := (mass_positive 0 L z hL).le
  exact mul_nonneg (div_nonneg (mul_nonneg h k) (add_nonneg h k)) (sq_nonneg _)

theorem positive_envelope (L a b z : ℝ) (hL : 1≤L) (hz : 0≤z) :
    gain L a b z ≤ envelope a b z := by
  let p := mass (-L) 0 z
  let q := mass 0 L z
  let u := mean (-L) 0 z
  let v := mean 0 L z
  let c := exp (1/2:ℝ)
  have hc : 0≤c := (exp_pos _).le
  have hp : 0<p := mass_positive _ _ _ (by linarith)
  have hq : 0<q := mass_positive _ _ _ (by linarith)
  have w : p*q/(p+q) ≤ p := by
    apply (div_le_iff₀ (add_pos hp hq)).2
    nlinarith [sq_nonneg p]
  have H := minority_bounds L z (by linarith) hz
  have V := majority_mean L z hL hz
  change p≤bell z ∧ p*u^2≤bell z*secondMoment at H
  change 0≤v ∧ v≤z+c at V
  have v2 : v^2 ≤ 2*z^2+2*c^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr V.2) (show 0≤ z+c+v by linarith [V.1]),
      sq_nonneg (z-c)]
  have pv : p*v^2 ≤ bell z*(2*z^2+2*c^2) :=
    mul_le_mul H.1 v2 (sq_nonneg _) (exp_pos _).le
  have both : p*u^2+p*v^2 ≤ bell z*secondMoment+bell z*(2*z^2+2*c^2) := add_le_add H.2 pv
  have sq : (a*u-b*v)^2 ≤ 2*(a^2+b^2)*(u^2+v^2) := by
    nlinarith [sq_nonneg (a*u+b*v), sq_nonneg (a*v), sq_nonneg (b*u)]
  calc
    gain L a b z ≤ p*(a*u-b*v)^2 := mul_le_mul_of_nonneg_right w (sq_nonneg _)
    _ ≤ p*(2*(a^2+b^2)*(u^2+v^2)) := mul_le_mul_of_nonneg_left sq hp.le
    _ = 2*(a^2+b^2)*(p*u^2+p*v^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left both (by positivity : 0≤2*(a^2+b^2))
    _ = envelope a b z := by unfold envelope; dsimp [c]; ring

theorem mass_reflect (l r z : ℝ) : mass (-r) (-l) (-z) = mass l r z := by
  unfold mass
  rw [←intervalIntegral.integral_comp_neg (f := fun u : ℝ => phi (-z-u))]
  apply intervalIntegral.integral_congr
  intro u _
  change phi (-z- -u) = phi (z-u)
  unfold phi
  rw [show (-z- -u)^2 = (z-u)^2 by ring]

theorem mean_reflect (l r z : ℝ) : mean (-r) (-l) (-z) = -mean l r z := by
  unfold mean
  rw [mass_reflect, moment_formula, moment_formula, mass_reflect]
  have e (u : ℝ) : phi (-z- -u) = phi (z-u) := by
    unfold phi
    rw [show (-z- -u)^2 = (z-u)^2 by ring]
  rw [e,e]
  ring

theorem gain_reflect (L a b z : ℝ) : gain L a b (-z) = gain L b a z := by
  have ml := mass_reflect 0 L z
  have mr := mass_reflect (-L) 0 z
  have ul := mean_reflect 0 L z
  have ur := mean_reflect (-L) 0 z
  simp only [neg_zero, neg_neg] at ml mr ul ur
  unfold gain
  rw [ml,mr,ul,ur]
  ring_nf

theorem gain_envelope (L a b z : ℝ) (hL : 1≤L) : ‖gain L a b z‖ ≤ envelope a b z := by
  rw [Real.norm_eq_abs, abs_of_nonneg (gain_nonneg _ _ _ _ (by linarith))]
  by_cases h : 0≤z
  · exact positive_envelope L a b z hL h
  · have k := positive_envelope L b a (-z) hL (by linarith)
    rw [gain_reflect] at k
    simpa [envelope, bell, add_comm (b^2) (a^2)] using k

/-- The cubic coefficient integral, including the equal sheet prior 1/2.
Here L=1/σ. This gives convergence of the actual integrated finite-window
excess from finite_gaussian_excess. -/
theorem integrated_coefficient (a b : ℝ) :
    Tendsto (fun L => (∫ z : ℝ, gain L a b z)/2) atTop (𝓝
      ((∫ z : ℝ, tail z*(1-tail z)*(a*(z-phi z/tail z)-b*(z+phi z/(1-tail z)))^2)/2)) := by
  apply Tendsto.div_const
  apply tendsto_integral_filter_of_dominated_convergence (envelope a b)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL using (gain_cont L a b hL).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL using ae_of_all _ (fun z => gain_envelope L a b z hL)
  · exact envelope_integrable a b
  · exact ae_of_all _ (fun z => gain_limit z a b)

/-- Finite-scale Bayes risks and the limit use the same real coefficient. -/
def coefficientAt (σ a b : ℝ) := (∫ z : ℝ, gain (1/σ) a b z)/2

theorem risk_with_coefficient (σ a b : ℝ) (hσ : 0<σ) (hL : 1≤1/σ) :
    risk σ a b (pooled (1/σ) a b) = oracleRisk σ a b +
      ENNReal.ofReal (σ^3*coefficientAt σ a b) := by
  have hi : Integrable (gain (1/σ) a b) := Integrable.mono' (envelope_integrable a b)
    (gain_cont _ _ _ (by positivity)).aestronglyMeasurable
    (ae_of_all _ fun z => gain_envelope _ _ _ z hL)
  rw [finite_gaussian_excess σ a b hσ, ←ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun z => gain_nonneg _ _ _ z (by positivity)),
    ←ENNReal.ofReal_mul (by positivity : 0 ≤ σ^3/2)]
  congr 2
  unfold coefficientAt
  ring

theorem coefficient_limit (a b : ℝ) :
    Tendsto (fun σ => coefficientAt σ a b) (𝓝[>] 0) (𝓝
      ((∫ z : ℝ, tail z*(1-tail z)*(a*(z-phi z/tail z)-b*(z+phi z/(1-tail z)))^2)/2)) := by
  simpa only [Function.comp_def, coefficientAt, one_div] using
    (integrated_coefficient a b).comp tendsto_inv_nhdsGT_zero

def contrast (a b z : ℝ) := a*(z-phi z/tail z) - b*(z+phi z/(1-tail z))

/-- The antisymmetric choice b=-a still has a nonzero cubic penalty. The
sum of the two half-normal means has derivative 2-4/π at z=0. -/
theorem contrast_nonzero (a b : ℝ) (hne : a≠0 ∨ b≠0) : ∃ z, contrast a b z ≠ 0 := by
  by_cases hsum : a+b=0
  · have ha : a≠0 := by intro h; rcases hne with t|t <;> apply t <;> linarith
    let S := fun z : ℝ => 2*z + phi z/(1-tail z)-phi z/tail z
    have p := phi_pos 0
    have q := tail_deriv 0
    have dphi : HasDerivAt phi 0 0 := by simpa using phi_deriv 0
    have d : HasDerivAt S (2-8*phi 0^2) 0 := by
      convert ((((hasDerivAt_id (0:ℝ)).const_mul 2).add
        (dphi.div (q.const_sub 1) (by rw [tail_zero]; norm_num))).sub
        (dphi.div q (by rw [tail_zero]; norm_num))) using 1
      all_goals first | rfl | (norm_num [S,tail_zero]; ring)
    have coef : phi 0^2 = 1/(2*π) := by
      simp only [phi,zero_pow (by decide : 2≠0),mul_zero,exp_zero,mul_one, inv_pow,
        Real.sq_sqrt (by positivity : 0≤2*π), one_div]
    have hs : ∃ z, S z ≠ 0 := by
      by_contra! all
      have zero : S = fun _ => 0 := funext all
      rw [zero] at d
      have h := d.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
      rw [coef] at h
      field_simp at h
      linarith [Real.pi_gt_three]
    obtain ⟨z,hz⟩ := hs
    refine ⟨z, ?_⟩
    have hb : b = -a := by linarith
    rw [show contrast a b z = a*S z by unfold contrast S; rw [hb]; ring]
    exact mul_ne_zero ha hz
  · refine ⟨0, ?_⟩
    have eq : contrast a b 0 = -2*phi 0*(a+b) := by
      unfold contrast
      rw [tail_zero]
      ring
    rw [eq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (phi_pos 0).ne') hsum

theorem coefficient_positive (a b : ℝ) (hne : a≠0 ∨ b≠0) :
    0 < (∫ z : ℝ, tail z*(1-tail z)*(contrast a b z)^2)/2 := by
  let f := fun z : ℝ => tail z*(1-tail z)*(contrast a b z)^2
  have c : Continuous (contrast a b) :=
    (continuous_const.mul (continuous_id.sub (phi_continuous.div tail_continuous
      (fun t => (tail_strict t).1.ne')))).sub (continuous_const.mul (continuous_id.add
        (phi_continuous.div (continuous_const.sub tail_continuous)
          (fun t => (sub_pos.mpr (tail_strict t).2).ne'))))
  have cf : Continuous f :=
    (tail_continuous.mul (continuous_const.sub tail_continuous)).mul (c.pow 2)
  have hfi : Integrable f := Integrable.mono' (envelope_integrable a b) cf.aestronglyMeasurable
    (ae_of_all _ fun z => le_of_tendsto (gain_limit z a b).norm (by
      filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL using gain_envelope L a b z hL))
  obtain ⟨z,hz⟩ := contrast_nonzero a b hne
  have pos (t : ℝ) := tail_strict t
  have nn : 0 ≤ f := fun t => mul_nonneg (mul_nonneg (pos t).1.le (sub_nonneg.mpr (pos t).2.le))
    (sq_nonneg _)
  have hz' : f z ≠ 0 := (mul_pos (mul_pos (pos z).1 (sub_pos.mpr (pos z).2))
    (sq_pos_of_ne_zero hz)).ne'
  exact div_pos (integral_pos_of_integrable_nonneg_ne_zero cf hfi nn hz') (by norm_num)

theorem cubic_comparison (a b : ℝ) (hne : a≠0 ∨ b≠0) :
    ∃ c C : ℝ, 0<c ∧ ∀ᶠ σ : ℝ in 𝓝[>] 0,
      oracleRisk σ a b + ENNReal.ofReal (c*σ^3) ≤ risk σ a b (pooled (1/σ) a b) ∧
      risk σ a b (pooled (1/σ) a b) ≤ oracleRisk σ a b + ENNReal.ofReal (C*σ^3) := by
  let v := (∫ z : ℝ, tail z*(1-tail z)*(contrast a b z)^2)/2
  have hv : 0<v := coefficient_positive a b hne
  have conv : Tendsto (fun σ => coefficientAt σ a b) (𝓝[>] 0) (𝓝 v) := coefficient_limit a b
  refine ⟨v/2,2*v,by linarith,?_⟩
  have nearby := conv.eventually (Ioo_mem_nhds (by linarith : v/2<v) (by linarith : v<2*v))
  have scale : Tendsto (fun σ : ℝ => 1/σ) (𝓝[>] 0) atTop := by simpa using
    (tendsto_inv_nhdsGT_zero : Tendsto (fun σ : ℝ => σ⁻¹) (𝓝[>] 0) atTop)
  filter_upwards [self_mem_nhdsWithin, nearby, scale.eventually (eventually_ge_atTop 1)] with σ hσ hc hL
  have hp : 0<σ := hσ
  rw [risk_with_coefficient σ a b hp hL]
  constructor
  · apply add_le_add le_rfl
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm (v/2)]
    exact mul_le_mul_of_nonneg_left hc.1.le (by positivity)
  · apply add_le_add le_rfl
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm (2*v)]
    exact mul_le_mul_of_nonneg_left hc.2.le (by positivity)

#print axioms cubic_comparison
#print axioms contrast_nonzero
#print axioms coefficient_positive
#print axioms bell_second_integrable
#print axioms phi_second_integrable
#print axioms opposite_density
#print axioms minority_bounds
#print axioms majority_mean
#print axioms envelope_integrable
#print axioms gain_nonneg
#print axioms positive_envelope
#print axioms mass_reflect
#print axioms mean_reflect
#print axioms gain_reflect
#print axioms gain_envelope
#print axioms integrated_coefficient
#print axioms risk_with_coefficient
#print axioms coefficient_limit
end M5.GaussianKink
