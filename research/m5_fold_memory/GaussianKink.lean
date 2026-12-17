import GaussianFold
import ContinuousTarget

/-! Actual finite-window Gaussian likelihoods for a unit-uniform pair touching
at a continuous scalar crease. In standardized coordinates u=(X-1)/σ,
z=(Y-1)/σ, the joint density is σ φ(z-u)/2 for -1/σ ≤ u ≤ 1/σ.
A decision d in these coordinates predicts the physical scalar σ*d. -/
noncomputable section
namespace M5.GaussianKink
open MeasureTheory Set
open scoped ENNReal
open M5.GaussianFold

def mass (l r z : ℝ) := ∫ u in l..r, phi (z-u)
def moment (l r z : ℝ) := ∫ u in l..r, u*phi (z-u)
def mean (l r z : ℝ) := moment l r z / mass l r z
def loss (l r a z d : ℝ) := ∫ u in l..r, (d-a*u)^2*phi (z-u)

theorem mass_positive (l r z : ℝ) (h : l<r) : 0 < mass l r z :=
  intervalIntegral.integral_pos h ((phi_continuous.comp (continuous_const.sub continuous_id)).continuousOn)
    (fun u _ => (phi_pos (z-u)).le) ⟨l, ⟨le_rfl,h.le⟩,phi_pos _⟩

theorem mass_formula (l r z : ℝ) : mass l r z = tail (z-r)-tail (z-l) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v : ℝ => tail (z-v))
  · intro u _
    convert (tail_deriv (z-u)).comp u ((hasDerivAt_id u).const_sub z) using 1
    all_goals first | rfl | simp
  · exact (phi_continuous.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _

theorem moment_formula (l r z : ℝ) :
    moment l r z = z*mass l r z + phi (z-l)-phi (z-r) := by
  have d (u : ℝ) : HasDerivAt (fun v : ℝ => z*tail (z-v)-phi (z-v)) (u*phi (z-u)) u := by
    have lin := (hasDerivAt_id u).const_sub z
    convert (((tail_deriv (z-u)).comp u lin).const_mul z).sub
      ((phi_deriv (z-u)).comp u lin) using 1
    all_goals first | rfl | (simp; ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := l) (b := r)
    (fun u _ => d u) ((continuous_id.mul (phi_continuous.comp
      (continuous_const.sub continuous_id))).intervalIntegrable _ _)
  rw [mass_formula]
  unfold moment
  rw [h]
  ring

theorem mass_cont (l r : ℝ) : Continuous (mass l r) := by
  rw [show mass l r = fun z => tail (z-r)-tail (z-l) from funext (mass_formula l r)]
  exact (tail_continuous.comp (continuous_id.sub continuous_const)).sub
    (tail_continuous.comp (continuous_id.sub continuous_const))

theorem mean_cont (l r : ℝ) (h : l<r) : Continuous (mean l r) := by
  have c : Continuous (moment l r) := by
    rw [show moment l r = fun z => z*mass l r z + phi (z-l)-phi (z-r)
      from funext (moment_formula l r)]
    exact ((continuous_id.mul (mass_cont l r)).add
      (phi_continuous.comp (continuous_id.sub continuous_const))).sub
      (phi_continuous.comp (continuous_id.sub continuous_const))
  exact c.div (mass_cont l r) fun z => (mass_positive l r z h).ne'

theorem loss_nonneg (l r a z d : ℝ) (h : l≤r) : 0 ≤ loss l r a z d :=
  intervalIntegral.integral_nonneg h fun _ _ => mul_nonneg (sq_nonneg _) (phi_pos _).le

theorem loss_expansion (l r a z d : ℝ) : loss l r a z d =
    d^2*mass l r z-2*d*a*moment l r z +
      a^2*(∫ u in l..r, u^2*phi (z-u)) := by
  have h := phi_continuous.comp (continuous_const.sub continuous_id : Continuous (fun u : ℝ => z-u))
  have h0 : Continuous (fun u : ℝ => d^2*phi (z-u)) := continuous_const.mul h
  have h1 : Continuous (fun u : ℝ => (2*d*a)*(u*phi (z-u))) :=
    continuous_const.mul (continuous_id.mul h)
  have h2 : Continuous (fun u : ℝ => a^2*(u^2*phi (z-u))) :=
    continuous_const.mul ((continuous_id.pow 2).mul h)
  have h01 : Continuous (fun u : ℝ => d^2*phi (z-u) - (2*d*a)*(u*phi (z-u))) := h0.sub h1
  calc
    _ = ∫ u in l..r, (d^2*phi (z-u) - (2*d*a)*(u*phi (z-u))) + a^2*(u^2*phi (z-u)) := by
      apply intervalIntegral.integral_congr
      intro u _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (h01.intervalIntegrable _ _)
        (h2.intervalIntegrable _ _), intervalIntegral.integral_sub (h0.intervalIntegrable _ _)
        (h1.intervalIntegrable _ _)]
      simp only [intervalIntegral.integral_const_mul, mass, moment]

theorem within_variance (l r a z d : ℝ) (h : l<r) :
    loss l r a z d = loss l r a z (a*mean l r z) + mass l r z*(d-a*mean l r z)^2 := by
  rw [loss_expansion,loss_expansion]
  unfold mean
  have hn := (mass_positive l r z h).ne'
  field_simp
  ring

def pooled (L a b z : ℝ) :=
  (mass (-L) 0 z*(a*mean (-L) 0 z) + mass 0 L z*(b*mean 0 L z)) /
    (mass (-L) 0 z + mass 0 L z)

def oracle (L a b z : ℝ) := loss (-L) 0 a z (a*mean (-L) 0 z) +
  loss 0 L b z (b*mean 0 L z)

def gain (L a b z : ℝ) := mass (-L) 0 z*mass 0 L z / (mass (-L) 0 z+mass 0 L z) *
  (a*mean (-L) 0 z-b*mean 0 L z)^2

def jointLoss (L a b z d : ℝ) := loss (-L) 0 a z d + loss 0 L b z d

theorem pooled_cont (L a b : ℝ) (hL : 0<L) : Continuous (pooled L a b) :=
  ((mass_cont (-L) 0).mul (continuous_const.mul (mean_cont (-L) 0 (by linarith))) |>.add
    ((mass_cont 0 L).mul (continuous_const.mul (mean_cont 0 L hL)))).div
    ((mass_cont (-L) 0).add (mass_cont 0 L)) fun z =>
      (add_pos (mass_positive (-L) 0 z (by linarith)) (mass_positive 0 L z hL)).ne'

theorem gain_cont (L a b : ℝ) (hL : 0<L) : Continuous (gain L a b) :=
  (((mass_cont (-L) 0).mul (mass_cont 0 L)).div ((mass_cont (-L) 0).add (mass_cont 0 L))
    fun z => (add_pos (mass_positive (-L) 0 z (by linarith)) (mass_positive 0 L z hL)).ne').mul
    (((continuous_const.mul (mean_cont (-L) 0 (by linarith))).sub
      (continuous_const.mul (mean_cont 0 L hL))).pow 2)

theorem joint_variance (L a b z d : ℝ) (hL : 0<L) : jointLoss L a b z d =
    oracle L a b z + gain L a b z +
      (mass (-L) 0 z+mass 0 L z)*(d-pooled L a b z)^2 := by
  have h₀ : -L<0 := by linarith
  rw [jointLoss, within_variance (-L) 0 a z d h₀, within_variance 0 L b z d hL]
  have pair := M5.ContinuousTarget.hidden_label_variance (mass (-L) 0 z) (mass 0 L z)
    (a*mean (-L) 0 z) (b*mean 0 L z) d
    (add_pos (mass_positive _ _ _ h₀) (mass_positive _ _ _ hL))
  unfold oracle gain pooled
  linarith

/-- Expected physical squared error under the normalized joint density. -/
def risk (σ a b : ℝ) (d : ℝ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (σ^3/2) * ∫⁻ z, ENNReal.ofReal (jointLoss (1/σ) a b z (d z))

def oracleRisk (σ a b : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (σ^3/2) * ∫⁻ z, ENNReal.ofReal (oracle (1/σ) a b z)

theorem gaussian_bayes_optimal (σ a b : ℝ) (hσ : 0<σ) (d : ℝ → ℝ) :
    risk σ a b (pooled (1/σ) a b) ≤ risk σ a b d := by
  have hL : 0<1/σ := by positivity
  apply mul_le_mul_right
  apply lintegral_mono
  intro z
  apply ENNReal.ofReal_le_ofReal
  rw [joint_variance _ _ _ _ _ hL, joint_variance _ _ _ _ _ hL]
  have h := add_pos (mass_positive (-(1/σ)) 0 z (by linarith)) (mass_positive 0 (1/σ) z hL)
  simp only [sub_self, zero_pow (by decide : 2≠0), mul_zero, add_zero]
  exact le_add_of_nonneg_right (mul_nonneg h.le (sq_nonneg _))

theorem finite_gaussian_excess (σ a b : ℝ) (hσ : 0<σ) :
    risk σ a b (pooled (1/σ) a b) = oracleRisk σ a b +
      ENNReal.ofReal (σ^3/2) * ∫⁻ z, ENNReal.ofReal (gain (1/σ) a b z) := by
  let L := 1/σ
  have hL : 0<L := by dsimp [L]; positivity
  have eq (z : ℝ) : ENNReal.ofReal (jointLoss L a b z (pooled L a b z)) =
      ENNReal.ofReal (gain L a b z) + ENNReal.ofReal (oracle L a b z) := by
    rw [joint_variance L a b z _ hL]
    have ha := (mass_positive (-L) 0 z (by linarith)).le
    have hb := (mass_positive 0 L z hL).le
    have hg : 0 ≤ gain L a b z := mul_nonneg (div_nonneg (mul_nonneg ha hb)
      (add_nonneg ha hb)) (sq_nonneg _)
    have ho : 0 ≤ oracle L a b z := add_nonneg
      (loss_nonneg _ _ _ _ _ (by linarith)) (loss_nonneg _ _ _ _ _ hL.le)
    simp only [sub_self, zero_pow (by decide : 2≠0), mul_zero, add_zero, ENNReal.ofReal_add ho hg]
    exact add_comm _ _
  unfold risk oracleRisk
  change ENNReal.ofReal (σ^3/2)*(∫⁻ z, ENNReal.ofReal (jointLoss L a b z (pooled L a b z))) = _
  simp_rw [eq]
  rw [lintegral_add_left (gain_cont L a b hL).measurable.ennreal_ofReal, mul_add, add_comm]

/-- Both Gaussian half-lines have positive probability at every finite read. -/
theorem tail_strict (z : ℝ) : 0 < tail z ∧ tail z < 1 := by
  have left := mass_positive (-1) 0 z (by norm_num)
  have right := mass_positive 0 1 z (by norm_num)
  rw [mass_formula, sub_zero] at left right
  have tot := intervalIntegral.integral_Iic_add_Ioi (b := z-1)
    phi_integrable.integrableOn phi_integrable.integrableOn
  have nn : 0 ≤ ∫ x in Iic (z-1), phi x :=
    setIntegral_nonneg measurableSet_Iic fun x _ => (phi_pos x).le
  rw [phi_mass] at tot
  change _ + tail (z-1) = 1 at tot
  constructor <;> linarith [tail_nonneg (z - -1)]

theorem tail_limits : Filter.Tendsto tail Filter.atTop (nhds 0) ∧
    Filter.Tendsto tail Filter.atBot (nhds 1) := by
  constructor
  · exact tendsto_integral_Ioi_zero Filter.tendsto_id
  · have h := tendsto_integral_Iic_zero (f := phi) (μ := volume)
      (Filter.tendsto_id : Filter.Tendsto (fun x : ℝ => x) Filter.atBot Filter.atBot)
    have eq : tail = fun x : ℝ => 1-∫ v in Iic x, phi v := by
      funext x
      have hx := intervalIntegral.integral_Iic_add_Ioi (b := x)
        phi_integrable.integrableOn phi_integrable.integrableOn
      rw [phi_mass] at hx
      change _ + tail x = 1 at hx
      linarith
    rw [eq]
    simpa using h.const_sub 1

/-- Pointwise convergence of the genuine finite-window Gaussian penalty to
the half-line coefficient integrand. The outer domination estimate is in
GAUSSIAN_TARGET.md. -/
theorem gain_limit (z a b : ℝ) :
    Filter.Tendsto (fun L => gain L a b z) Filter.atTop
      (nhds (tail z*(1-tail z)*(a*(z-phi z/tail z)-b*(z+phi z/(1-tail z)))^2)) := by
  have plus : Filter.Tendsto (fun L : ℝ => z+L) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 fun r => ?_
    filter_upwards [Filter.eventually_ge_atTop (r-z)] with L h using by linarith
  have minus : Filter.Tendsto (fun L : ℝ => z-L) Filter.atTop Filter.atBot := by
    refine Filter.tendsto_atBot.2 fun r => ?_
    filter_upwards [Filter.eventually_ge_atTop (z-r)] with L h using by linarith
  have pBot : Filter.Tendsto phi Filter.atBot (nhds 0) := by
    have even : (fun x : ℝ => phi (-x)) = phi := by funext x; simp [phi]
    simpa only [Function.comp_def, even] using phi_tendsto_zero.comp Filter.tendsto_neg_atBot_atTop
  have hL : Filter.Tendsto (fun L => mass (-L) 0 z) Filter.atTop (nhds (tail z)) := by
    simp_rw [mass_formula, sub_zero, sub_neg_eq_add]
    simpa [Function.comp_def] using (tail_limits.1.comp plus).const_sub (tail z)
  have hR : Filter.Tendsto (fun L => mass 0 L z) Filter.atTop (nhds (1-tail z)) := by
    simp_rw [mass_formula, sub_zero]
    exact (tail_limits.2.comp minus).sub_const (tail z)
  have Q := (tail_strict z).1.ne'
  have P : 1-tail z ≠ 0 := (sub_pos.mpr (tail_strict z).2).ne'
  have mL : Filter.Tendsto (fun L => mean (-L) 0 z) Filter.atTop (nhds (z-phi z/tail z)) := by
    simp_rw [mean,moment_formula,sub_zero,sub_neg_eq_add]
    have h := (((hL.const_mul z).add (phi_tendsto_zero.comp plus)).sub_const (phi z)).div hL Q
    convert h using 2 <;> first | rfl | (field_simp; ring)
  have mR : Filter.Tendsto (fun L => mean 0 L z) Filter.atTop (nhds (z+phi z/(1-tail z))) := by
    simp_rw [mean,moment_formula,sub_zero]
    have h := (((hR.const_mul z).add_const (phi z)).sub (pBot.comp minus)).div hR P
    convert h using 2 <;> first | rfl | (field_simp; ring)
  have hsum : tail z+(1-tail z) ≠ 0 := by linarith
  have h := ((hL.mul hR).div (hL.add hR) hsum).mul (((mL.const_mul a).sub (mR.const_mul b)).pow 2)
  simpa [gain] using h

theorem oracle_optimal (L a b z d₀ d₁ : ℝ) (hL : 0<L) :
    oracle L a b z ≤ loss (-L) 0 a z d₀ + loss 0 L b z d₁ := by
  have hn : -L<0 := by linarith
  rw [within_variance (-L) 0 a z d₀ hn, within_variance 0 L b z d₁ hL]
  unfold oracle
  exact add_le_add (le_add_of_nonneg_right (mul_nonneg (mass_positive _ _ _ hn).le (sq_nonneg _)))
    (le_add_of_nonneg_right (mul_nonneg (mass_positive _ _ _ hL).le (sq_nonneg _)))

/-- The independent noise sample appears explicitly in this source integral.
The uniform-u prior and the physical-target scaling are outside the two sums. -/
def generated (l r a : ℝ) (d : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Ioc l r, ∫⁻ e : ℝ, ENNReal.ofReal ((d (u+e)-a*u)^2*phi e)

def jointKernel (a : ℝ) (d : ℝ → ℝ) (z u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((d z-a*u)^2*phi (z-u))

theorem jointKernel_measurable (a : ℝ) (d : ℝ → ℝ) (hd : Measurable d) :
    Measurable (Function.uncurry (jointKernel a d)) :=
  ((((hd.comp measurable_fst).sub (measurable_const.mul measurable_snd)).pow_const 2).mul
    (phi_continuous.measurable.comp (measurable_fst.sub measurable_snd))).ennreal_ofReal

theorem loss_kernel (l r a z : ℝ) (h : l≤r) (d : ℝ → ℝ) :
    ENNReal.ofReal (loss l r a z (d z)) = ∫⁻ u in Ioc l r, jointKernel a d z u := by
  unfold loss jointKernel
  rw [intervalIntegral.integral_of_le h, ofReal_integral_eq_lintegral_ofReal]
  · have c : Continuous (fun u : ℝ => (d z-a*u)^2*phi (z-u)) :=
      ((continuous_const.sub (continuous_const.mul continuous_id)).pow 2).mul
        (phi_continuous.comp (continuous_const.sub continuous_id))
    exact (c.intervalIntegrable l r).1
  · exact ae_of_all _ fun u => mul_nonneg (sq_nonneg _) (phi_pos _).le

theorem kernel_generated (l r a : ℝ) (d : ℝ → ℝ) (hd : Measurable d) :
    (∫⁻ z : ℝ, ∫⁻ u in Ioc l r, jointKernel a d z u) = generated l r a d := by
  rw [lintegral_lintegral_swap (jointKernel_measurable a d hd).aemeasurable]
  unfold generated
  apply lintegral_congr
  intro u
  rw [← lintegral_add_right_eq_self (μ := volume) (fun z => jointKernel a d z u) u]
  apply lintegral_congr
  intro e
  simp [jointKernel,add_comm e u]

theorem risk_from_source (σ a b : ℝ) (d : ℝ → ℝ) (hσ : 0<σ) (hd : Measurable d) :
    risk σ a b d = ENNReal.ofReal (σ^3/2) *
      (generated (-(1/σ)) 0 a d + generated 0 (1/σ) b d) := by
  let L := 1/σ
  have hL : 0<L := by dsimp [L]; positivity
  have hl : -L≤0 := by linarith
  have eq (z : ℝ) : ENNReal.ofReal (jointLoss L a b z (d z)) =
      (∫⁻ u in Ioc (-L) 0, jointKernel a d z u) + ∫⁻ u in Ioc 0 L, jointKernel b d z u := by
    rw [jointLoss, ENNReal.ofReal_add (loss_nonneg _ _ _ _ _ hl) (loss_nonneg _ _ _ _ _ hL.le),
      loss_kernel _ _ _ _ hl d, loss_kernel _ _ _ _ hL.le d]
  unfold risk
  change ENNReal.ofReal (σ^3/2)*(∫⁻ z, ENNReal.ofReal (jointLoss L a b z (d z))) = _
  simp_rw [eq]
  rw [lintegral_add_left ((jointKernel_measurable a d hd).lintegral_prod_right
      (ν := volume.restrict (Ioc (-L) 0))), kernel_generated _ _ _ _ hd, kernel_generated _ _ _ _ hd]

#print axioms jointKernel_measurable
#print axioms loss_kernel
#print axioms kernel_generated
#print axioms risk_from_source
#print axioms tail_strict
#print axioms tail_limits
#print axioms gain_limit
#print axioms oracle_optimal
#print axioms mass_positive
#print axioms mass_formula
#print axioms moment_formula
#print axioms mass_cont
#print axioms mean_cont
#print axioms loss_nonneg
#print axioms loss_expansion
#print axioms within_variance
#print axioms pooled_cont
#print axioms gain_cont
#print axioms joint_variance
#print axioms gaussian_bayes_optimal
#print axioms finite_gaussian_excess
end M5.GaussianKink
