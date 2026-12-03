module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Subadditive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The wrapped observation experiment and the Gaussian sign test.
The minimax theorem takes a supremum over the closed parameter interval.
The sign test conditions on a known radius and equal sign probabilities. -/

@[expose] public section
noncomputable section
namespace M5.ModuloExact
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

def wrapped (a x : ℝ) : ℝ := Int.fract (x + a)

/-- The two endpoint experiments agree for every noise realization and every encoder. -/
theorem endpoint_transcript {M : Type*} (a b n₀ n₁ : ℝ) (encode : ℝ → M) :
    (encode (wrapped a 0 + n₀), wrapped b 0 + n₁) =
    (encode (wrapped a 1 + n₀), wrapped b 1 + n₁) := by
  simp [wrapped, Int.fract_one_add]

def estimate {Ω M : Type*} (a b : ℝ) (n₀ n₁ : Ω → ℝ)
    (encode : ℝ → M) (decode : M × ℝ → ℝ) (x : ℝ) (ω : Ω) : ℝ :=
  decode (encode (wrapped a x + n₀ ω), wrapped b x + n₁ ω)

def stateRisk {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : ℝ → Ω → ℝ) (x : ℝ) : ℝ := ∫ ω, (d x ω - x)^2 ∂μ

/-- The endpoint converse applies to any joint noise law, including the two
independent Gaussians, and to any number of cache messages. -/
theorem wrap_minimax_lower {Ω M : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a b : ℝ) (n₀ n₁ : Ω → ℝ)
    (encode : ℝ → M) (decode : M × ℝ → ℝ)
    (h₀ : Integrable (fun ω ↦ (estimate a b n₀ n₁ encode decode 0 ω - 0)^2) μ)
    (h₁ : Integrable (fun ω ↦ (estimate a b n₀ n₁ encode decode 1 ω - 1)^2) μ) :
    1/4 ≤ max (stateRisk μ (estimate a b n₀ n₁ encode decode) 0)
      (stateRisk μ (estimate a b n₀ n₁ encode decode) 1) := by
  let d := estimate a b n₀ n₁ encode decode
  have eq (ω : Ω) : d 0 ω = d 1 ω := congrArg decode (endpoint_transcript a b _ _ encode)
  have h : (∫ _ : Ω, (1/2 : ℝ) ∂μ) ≤
      ∫ ω, ((d 0 ω - 0)^2 + (d 1 ω - 1)^2) ∂μ := by
    apply integral_mono (integrable_const _) (h₀.add h₁)
    intro ω
    change (1/2 : ℝ) ≤ (d 0 ω - 0)^2 + (d 1 ω - 1)^2
    rw [eq]
    nlinarith [sq_nonneg (d 1 ω - 1/2)]
  rw [integral_add h₀ h₁] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  change 1/4 ≤ max (stateRisk μ d 0) (stateRisk μ d 1)
  change 1/2 ≤ stateRisk μ d 0 + stateRisk μ d 1 at h
  linarith [le_max_left (stateRisk μ d 0) (stateRisk μ d 1),
    le_max_right (stateRisk μ d 0) (stateRisk μ d 1)]

/-- A constant decoder attains the matching bound everywhere. -/
theorem wrap_minimax_upper {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    stateRisk μ (fun _ _ ↦ 1/2) x ≤ 1/4 := by
  simp [stateRisk]
  nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]

/-- Additive Gaussian first-read laws coincide exactly when their means coincide. -/
theorem sign_law_eq_iff (f : ℝ → ℝ) (c u : ℝ) (v : ℝ≥0) :
    gaussianReal (f (c+u)) v = gaussianReal (f (c-u)) v ↔ f (c+u) = f (c-u) := by
  constructor
  · intro h
    rw [← integral_id_gaussianReal (μ := f (c+u)) (v := v), h, integral_id_gaussianReal]
  · intro h
    rw [h]

/-- With equal original likelihoods, every cache has equal pushforward laws. -/
theorem symmetric_cache {M : Type*} [MeasurableSpace M]
    (f : ℝ → ℝ) (c u : ℝ) (v : ℝ≥0) (encode : ℝ → M)
    (h : f (c+u) = f (c-u)) :
    (gaussianReal (f (c+u)) v).map encode = (gaussianReal (f (c-u)) v).map encode := by
  rw [h]

/-- With hidden random radius, the two arms may mix many means. Gaussian
convolution preserves equality exactly, for arbitrary finite mixing laws. -/
theorem mixed_sign_laws_iff (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (v : ℝ≥0) :
    μ ∗ gaussianReal 0 v = ν ∗ gaussianReal 0 v ↔ μ = ν := by
  constructor
  · intro h
    apply Measure.ext_of_charFun
    funext t
    have hc := congrArg (fun m : Measure ℝ ↦ charFun m t) h
    simp only [charFun_conv, charFun_gaussianReal] at hc
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) hc
  · rintro rfl
    rfl

/-- The set S marks observations decoded as the larger mean. This is twice
the equal-prior classification error. -/
def twiceSignError (l r : ℝ) (v : ℝ≥0) (S : Set ℝ) : ℝ≥0∞ :=
  gaussianReal l v S + gaussianReal r v Sᶜ

theorem sign_density_order (l r y : ℝ) (v : ℝ≥0) (hlr : l ≤ r)
    (hy : (l+r)/2 ≤ y) : gaussianPDF l v y ≤ gaussianPDF r v y := by
  apply ENNReal.ofReal_le_ofReal
  unfold gaussianPDFReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr hlr) (show 0 ≤ 2*y-r-l by linarith)]

theorem sign_density_order_left (l r y : ℝ) (v : ℝ≥0) (hlr : l ≤ r)
    (hy : y ≤ (l+r)/2) : gaussianPDF r v y ≤ gaussianPDF l v y := by
  apply ENNReal.ofReal_le_ofReal
  unfold gaussianPDFReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr hlr) (show 0 ≤ r+l-2*y by linarith)]

/-- Exact MAP converse against every measurable decision set. -/
theorem midpoint_optimal (l r : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (hlr : l ≤ r)
    (S : Set ℝ) (hS : MeasurableSet S) :
    twiceSignError l r v (Ici ((l+r)/2)) ≤ twiceSignError l r v S := by
  classical
  unfold twiceSignError
  simp only [gaussianReal_apply _ hv]
  rw [← lintegral_piecewise measurableSet_Ici.nullMeasurableSet,
    ← lintegral_piecewise hS.nullMeasurableSet]
  apply lintegral_mono
  intro y
  by_cases h : y ∈ Ici ((l+r)/2) <;> by_cases s : y ∈ S <;> simp [piecewise, h, s]
  · exact sign_density_order _ _ _ _ hlr h
  · exact sign_density_order_left _ _ _ _ hlr (le_of_lt (lt_of_not_ge h))

def variance (σ : ℝ) : ℝ≥0 := ⟨σ^2, sq_nonneg _⟩

theorem affine_standard_normal (m σ : ℝ) :
    (gaussianReal 0 1).map (fun z ↦ σ*z+m) = gaussianReal m (variance σ) := by
  have heq : (fun z : ℝ ↦ σ*z+m) = (fun z ↦ z+m) ∘ (fun z ↦ σ*z) := rfl
  rw [heq, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const]
  simp only [mul_zero, zero_add, mul_one]
  rfl

def normalTail (t : ℝ) : ℝ≥0∞ := gaussianReal 0 1 (Ici t)

/-- At the optimal sign threshold each conditional error is the standard
normal upper tail at the mean separation divided by twice the noise SD. -/
theorem midpoint_exact (l r σ : ℝ) (hσ : 0 < σ) :
    twiceSignError l r (variance σ) (Ici ((l+r)/2)) =
      normalTail ((r-l)/(2*σ)) + normalTail ((r-l)/(2*σ)) := by
  have hvar : variance σ ≠ 0 := by
    intro h
    have h' : σ^2 = 0 := congrArg NNReal.toReal h
    nlinarith
  have : NullSingletonClass (gaussianReal r (variance σ)) :=
    nullSingletonClass_gaussianReal hvar
  rw [twiceSignError, compl_Ici, measure_congr (Iio_ae_eq_Iic (μ := gaussianReal r (variance σ)))]
  have reflect : (gaussianReal 0 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
    simpa using (gaussianReal_map_neg (μ := 0) (v := 1))
  have right : (gaussianReal 0 1).map (fun z : ℝ ↦ σ * (-z) + r) =
      gaussianReal r (variance σ) := by
    change (gaussianReal 0 1).map ((fun z ↦ σ*z+r) ∘ (fun z ↦ -z)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), reflect, affine_standard_normal]
  rw [← affine_standard_normal l σ, ← right, Measure.map_apply (by fun_prop) measurableSet_Ici,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 1 <;> apply congrArg (gaussianReal 0 1) <;> ext z <;>
    simp only [mem_preimage, mem_Ici, mem_Iic, div_le_iff₀ (by positivity : 0 < 2*σ)] <;>
    constructor <;> intro h <;> nlinarith

/-- A smooth fold can have a nonzero odd part at order three. -/
theorem cubic_perturbation_gap (a u : ℝ) :
    (u^2 + a*u^3) - ((-u)^2 + a*(-u)^3) = 2*a*u^3 := by ring

/-- At radius one the sign means can agree while the Jacobian magnitudes
differ. The polynomial has quadratic leading term at the crease. -/
theorem unequal_slopes_equal_means :
    let f : ℝ → ℝ := fun x ↦ x^2 + (x^5-x^3)/4
    f 1 = f (-1) ∧ |deriv f 1| ≠ |deriv f (-1)| := by
  dsimp only
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t^2 + (t^5-t^3)/4)
      (2*x + (5*x^4 - 3*x^2)/4) x := by
    convert (hasDerivAt_pow 2 x).add
      (((hasDerivAt_pow 5 x).sub (hasDerivAt_pow 3 x)).div_const 4) using 1
    norm_num
  rw [(hd 1).deriv, (hd (-1)).deriv]
  norm_num

/-- Equal Jacobian magnitudes are also compatible with distinct sign means
on a smooth quadratic fold perturbed by an odd polynomial. -/
theorem equal_slopes_unequal_means :
    let f : ℝ → ℝ := fun x ↦ x^2 + (5*x^3-3*x^5)/20
    f 1 ≠ f (-1) ∧ |deriv f 1| = |deriv f (-1)| := by
  dsimp only
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t^2 + (5*t^3-3*t^5)/20)
      (2*x + (5*(3*x^2) - 3*(5*x^4))/20) x := by
    convert (hasDerivAt_pow 2 x).add ((((hasDerivAt_pow 3 x).const_mul 5).sub
      ((hasDerivAt_pow 5 x).const_mul 3)).div_const 20) using 1
    norm_num
  rw [(hd 1).deriv, (hd (-1)).deriv]
  norm_num

/-- Conditional one-bit Bayes risk for the locally unwrapped problem.
Here p is the probability of bit one at the observed second-read phase
and v is the unnormalized first moment of the target minus the reading
on that bit. The flat-phase experiment has unconditional second moment one
and first moment zero. Both d's are corrections to the second read. -/
def correctionRisk (p v d₁ d₀ : ℝ) : ℝ :=
  1 + p*d₁^2 + (1-p)*d₀^2 - 2*v*(d₁-d₀)

theorem correction_excess (p v d₁ d₀ : ℝ) (hp : 0 < p) (hq : p < 1) :
    correctionRisk p v d₁ d₀ =
      1 - v^2/(p*(1-p)) + p*(d₁-v/p)^2 + (1-p)*(d₀+v/(1-p))^2 := by
  unfold correctionRisk
  field_simp [ne_of_gt hp, ne_of_gt (sub_pos.mpr hq)]
  ring

theorem correction_optimal (p v d₁ d₀ : ℝ) (hp : 0 < p) (hq : p < 1) :
    correctionRisk p v (v/p) (-v/(1-p)) = 1-v^2/(p*(1-p)) ∧
    correctionRisk p v (v/p) (-v/(1-p)) ≤ correctionRisk p v d₁ d₀ := by
  rw [correction_excess p v (v/p) (-v/(1-p)) hp hq,
    correction_excess p v d₁ d₀ hp hq]
  simp only [neg_div, neg_add_cancel, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
    true_and]
  nlinarith [mul_nonneg hp.le (sq_nonneg (d₁-v/p)),
    mul_nonneg (sub_nonneg.mpr hq.le) (sq_nonneg (d₀+v/(1-p)))]

/-- A one-bit encoder plus a correction to the second real observation. -/
structure BlockCode where
  encode : ℝ → Bool
  encode_measurable : Measurable encode
  correction : Bool → ℝ → ℝ
  correction_measurable : ∀ b, Measurable (correction b)

/-- Coordinates are the uniform fractional position and the two independent
unit Gaussian errors. -/
def cellLaw : Measure (ℝ × ℝ × ℝ) :=
  (volume.restrict (Ico (0 : ℝ) 1)).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))

/-- Integrated square loss in a translated unit cell. Using the nonnegative
integral also admits policies of infinite risk. -/
def cellLoss (c : BlockCode) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω : ℝ × ℝ × ℝ, ENNReal.ofReal ((ω.2.2 +
    c.correction (c.encode ((k : ℝ) + ω.1 + ω.2.1)) ((k : ℝ) + ω.1 + ω.2.2))^2) ∂cellLaw

def blockLoss (c : BlockCode) (n : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range n, cellLoss c k

/-- Unnormalized optimal Bayes error on the unwrapped interval [0,n]. -/
def optimalBlockLoss (n : ℕ) : ℝ≥0∞ := ⨅ c : BlockCode, blockLoss c n

def translateCode (c : BlockCode) (i : ℕ) : BlockCode where
  encode := fun x ↦ c.encode (i+x)
  encode_measurable := c.encode_measurable.comp (measurable_const_add _)
  correction := fun b y ↦ c.correction b (i+y)
  correction_measurable := fun b ↦ (c.correction_measurable b).comp (measurable_const_add _)

theorem translated_cell (c : BlockCode) (i j : ℕ) :
    cellLoss (translateCode c i) j = cellLoss c (i+j) := by
  simp only [cellLoss, translateCode, Nat.cast_add, add_assoc]

theorem split_block_loss (c : BlockCode) (m n : ℕ) :
    blockLoss c (m+n) = blockLoss c m + blockLoss (translateCode c m) n := by
  simp only [blockLoss, Finset.sum_range_add, translated_cell]

/-- Genie-aided block converse for the actual independent Gaussian reads,
quantifying over every measurable binary encoder and second-read decoder. -/
theorem optimal_block_superadditive (m n : ℕ) :
    optimalBlockLoss m + optimalBlockLoss n ≤ optimalBlockLoss (m+n) := by
  apply le_iInf
  intro c
  rw [split_block_loss]
  exact add_le_add (iInf_le _ c) (iInf_le _ (translateCode c m))

def ignoreBit : BlockCode where
  encode := fun _ ↦ false
  encode_measurable := measurable_const
  correction := fun _ _ ↦ 0
  correction_measurable := fun _ ↦ measurable_const

theorem normal_second_moment :
    (∫⁻ z : ℝ, ENNReal.ofReal (z^2) ∂gaussianReal 0 1) = 1 := by
  have hm := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hm
  simp only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hm
  have hi : Integrable (fun z : ℝ ↦ z^2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun z ↦ sq_nonneg z)), hm]
  simp

theorem ignore_bit_cell (k : ℕ) : cellLoss ignoreBit k = 1 := by
  simp only [cellLoss, ignoreBit, add_zero, cellLaw]
  rw [lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
    ENNReal.ofReal_one, mul_one]
  rw [lintegral_prod _ (by fun_prop)]
  simp [normal_second_moment]

theorem optimal_block_upper (n : ℕ) : optimalBlockLoss n ≤ n := by
  calc
    optimalBlockLoss n ≤ blockLoss ignoreBit n := iInf_le (fun c ↦ blockLoss c n) ignoreBit
    _ = _ := by simp [blockLoss, ignore_bit_cell]

theorem optimal_block_finite (n : ℕ) : optimalBlockLoss n ≠ ∞ :=
  ne_top_of_le_ne_top (by simp) (optimal_block_upper n)

theorem block_subadditive : Subadditive (fun n ↦ -(optimalBlockLoss n).toReal) := by
  intro m n
  have h := ENNReal.toReal_mono (optimal_block_finite (m+n)) (optimal_block_superadditive m n)
  rw [ENNReal.toReal_add (optimal_block_finite m) (optimal_block_finite n)] at h
  linarith

def blockConstant : ℝ := -block_subadditive.lim

/-- The constant is the supremum of finite block optima per unit length. -/
theorem block_constant_variational : blockConstant =
    sSup ((fun n : ℕ ↦ (optimalBlockLoss n).toReal / n) '' Ici 1) := by
  rw [blockConstant, Subadditive.lim, ← Real.sSup_neg]
  congr 1
  ext t
  change (∃ n : ℕ, n ∈ Ici 1 ∧ -(optimalBlockLoss n).toReal / n = -t) ↔
    ∃ n : ℕ, n ∈ Ici 1 ∧ (optimalBlockLoss n).toReal / n = t
  simp only [neg_div, neg_inj]

theorem block_bounded_below : BddBelow (range fun n : ℕ ↦ -(optimalBlockLoss n).toReal / n) := by
  use -1
  rintro _ ⟨n, rfl⟩
  cases n with
  | zero => simp
  | succ n =>
    have h := ENNReal.toReal_mono (by simp : (n.succ : ℝ≥0∞) ≠ ∞) (optimal_block_upper n.succ)
    rw [ENNReal.toReal_natCast] at h
    rw [le_div_iff₀ (by positivity)]
    simpa using (neg_le_neg h)

/-- Existence of the rescaled optimal Bayes-risk limit for the actual
unwrapped two-Gaussian experiment on increasing uniform intervals. -/
theorem block_limit : Filter.Tendsto (fun n : ℕ ↦ (optimalBlockLoss n).toReal / n)
    Filter.atTop (nhds blockConstant) := by
  have h := (block_subadditive.tendsto_lim block_bounded_below).neg
  change Filter.Tendsto (fun n : ℕ ↦ -(-(optimalBlockLoss n).toReal / n))
    Filter.atTop (nhds (-block_subadditive.lim)) at h
  simpa only [neg_div, neg_neg, blockConstant] using h

/-- Every finite-interval optimum gives a rigorous lower bound on the
asymptotic unwrapped constant. -/
theorem block_converse (n : ℕ) (hn : n ≠ 0) :
    (optimalBlockLoss n).toReal / n ≤ blockConstant := by
  have h := block_subadditive.lim_le_div block_bounded_below hn
  change block_subadditive.lim ≤ -(optimalBlockLoss n).toReal / n at h
  rw [neg_div] at h
  unfold blockConstant
  linarith

/-- Error in physical noise units with the literal wrapped Gaussian reads on
one cell of width s, starting at l + s*k. -/
def wrappedCellLoss (c : BlockCode) (a b l s : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω : ℝ × ℝ × ℝ,
    let x := l + s*((k : ℝ) + ω.1)
    let w := wrapped a x + s*ω.2.1
    let y := wrapped b x + s*ω.2.2
    ENNReal.ofReal (((y + c.correction (c.encode w) y - x)/s)^2) ∂cellLaw

def normalizeCode (c : BlockCode) (l a b s : ℝ) : BlockCode where
  encode := fun w ↦ c.encode (l+a+s*w)
  encode_measurable := c.encode_measurable.comp (by fun_prop)
  correction := fun bit y ↦ (b + c.correction bit (l+b+s*y))/s
  correction_measurable := fun bit ↦ (measurable_const.add
    ((c.correction_measurable bit).comp (by fun_prop))).div_const s

theorem fractional_in_cell : ∀ᵐ ω ∂cellLaw, ω.1 ∈ Ico (0 : ℝ) 1 :=
  Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_restrict_mem measurableSet_Ico)

/-- On intervals where both wrap origins are known, a scaled unwrapped
one-bit code simulates the original code with exactly the same normalized
loss, including its dependence on the first noisy read. -/
theorem wrapped_cell_reduction (c : BlockCode) (a b A B l s : ℝ) (hs : 0 < s) (k : ℕ)
    (h : ∀ t ∈ Ico (0 : ℝ) 1, let x := l+s*((k : ℝ)+t)
      wrapped a x = x+A ∧ wrapped b x = x+B) :
    wrappedCellLoss c a b l s k = cellLoss (normalizeCode c l A B s) k := by
  apply lintegral_congr_ae
  filter_upwards [fractional_in_cell] with ω hω
  dsimp only [normalizeCode]
  obtain ⟨ha, hb⟩ := h ω.1 hω
  rw [ha, hb]
  have ew : l+s*((k : ℝ)+ω.1)+A+s*ω.2.1 = l+A+s*((k : ℝ)+ω.1+ω.2.1) := by ring
  have ey : l+s*((k : ℝ)+ω.1)+B+s*ω.2.2 = l+B+s*((k : ℝ)+ω.1+ω.2.2) := by ring
  rw [ew, ey]
  congr 2
  field_simp [hs.ne']
  ring

theorem wrapped_block_converse (c : BlockCode) (a b A B l s : ℝ) (hs : 0 < s) (n : ℕ)
    (h : ∀ k < n, ∀ t ∈ Ico (0 : ℝ) 1, let x := l+s*((k : ℝ)+t)
      wrapped a x = x+A ∧ wrapped b x = x+B) :
    optimalBlockLoss n ≤ ∑ k ∈ Finset.range n, wrappedCellLoss c a b l s k := by
  calc
    optimalBlockLoss n ≤ blockLoss (normalizeCode c l A B s) n :=
      iInf_le (fun p ↦ blockLoss p n) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      exact (wrapped_cell_reduction c a b A B l s hs k (h k (Finset.mem_range.mp hk))).symm

theorem wrapped_small (c x : ℝ) (hc : 0 ≤ c) (hx : 0 ≤ x) (hxc : x < 1-c) :
    wrapped c x = x+c :=
  Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

theorem wrapped_half (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :
    wrapped (1/2) x = if x < 1/2 then x+1/2 else x-1/2 := by
  unfold wrapped
  split_ifs with h
  · exact Int.fract_eq_self.mpr ⟨by linarith [hx.1], by linarith⟩
  · apply Int.fract_eq_iff.mpr
    exact ⟨by linarith, by linarith [hx.2], 1, by push_cast; ring⟩

def cutBlockLoss (p : BlockCode) (a b s : ℝ) (m n : ℕ) : ℝ≥0∞ :=
  (∑ k ∈ Finset.range m, wrappedCellLoss p a b 0 s k) +
  ∑ k ∈ Finset.range n, wrappedCellLoss p a b (1/2) s k

/-- A finite-noise converse on both actual wrap orders with the same code
on both pieces. The small shift can be s cubed. The left block starts at
zero, the right block at one half, and both stop before the next cut. -/
theorem both_order_cut_converse (p : BlockCode) (c s : ℝ) (m n : ℕ)
    (hs : 0 < s) (hc : 0 ≤ c) (hch : c ≤ 1/2)
    (hm : s*m ≤ 1/2) (hn : s*n ≤ 1/2-c) :
    optimalBlockLoss m + optimalBlockLoss n ≤ cutBlockLoss p c (1/2) s m n ∧
    optimalBlockLoss m + optimalBlockLoss n ≤ cutBlockLoss p (1/2) c s m n := by
  have low : ∀ k < m, ∀ t ∈ Ico (0 : ℝ) 1, let x := 0+s*((k : ℝ)+t)
      wrapped c x = x+c ∧ wrapped (1/2) x = x+1/2 := by
    intro k hk t ht
    have hkn : (k : ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hk
    have hxt : s*((k : ℝ)+t) < s*m :=
      mul_lt_mul_of_pos_left (by linarith [ht.2]) hs
    have hx0 : 0 ≤ s*((k : ℝ)+t) := mul_nonneg hs.le (add_nonneg (Nat.cast_nonneg _) ht.1)
    dsimp only
    exact ⟨wrapped_small c _ hc (by linarith) (by linarith),
      wrapped_small (1/2) _ (by norm_num) (by linarith) (by linarith)⟩
  have high : ∀ k < n, ∀ t ∈ Ico (0 : ℝ) 1, let x := 1/2+s*((k : ℝ)+t)
      wrapped c x = x+c ∧ wrapped (1/2) x = x+(-1/2) := by
    intro k hk t ht
    have hkn : (k : ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
    have hxt : s*((k : ℝ)+t) < s*n :=
      mul_lt_mul_of_pos_left (by linarith [ht.2]) hs
    have hx0 : 0 ≤ s*((k : ℝ)+t) := mul_nonneg hs.le (add_nonneg (Nat.cast_nonneg _) ht.1)
    dsimp only
    constructor
    · exact wrapped_small c _ hc (by linarith) (by linarith)
    · rw [wrapped_half _ ⟨by linarith, by linarith⟩, ite_eq_right (by linarith)]
      ring
  constructor
  · exact add_le_add (wrapped_block_converse p _ _ _ _ 0 s hs m low)
      (wrapped_block_converse p _ _ _ _ (1/2) s hs n high)
  · exact add_le_add (wrapped_block_converse p _ _ _ _ 0 s hs m
      (fun k hk t ht ↦ (low k hk t ht).symm))
      (wrapped_block_converse p _ _ _ _ (1/2) s hs n
      (fun k hk t ht ↦ (high k hk t ht).symm))

def halfInverse (y : ℝ) : ℝ := if y < 1/2 then y+1/2 else y-1/2

/-- Small-shift-last achievability: the encoder can undo the noisy half
wrap on the whole interior, including both sides of its own jump. -/
theorem first_half_inverse (x η h : ℝ) (hx : x ∈ Ico (0 : ℝ) 1)
    (hleft : h < x) (hright : x < 1-h) (hη : |η| ≤ h) :
    halfInverse (wrapped (1/2) x + η) = x+η := by
  have hη' := abs_le.mp hη
  rw [wrapped_half x hx]
  unfold halfInverse
  split_ifs <;> linarith

def guardedBit (h w : ℝ) (e : ℝ → Bool) : Bool :=
  if w ≤ 4*h then false else if 1-4*h ≤ w then true else e w

def clipCorrection (D d : ℝ) : ℝ := max (-D) (min D d)

/-- Projecting an arbitrary real decoder correction costs at most the
squared Gaussian tail residual, pointwise and uniformly in the code. -/
theorem clip_correction_cost (D d u : ℝ) (hD : 0 ≤ D) :
    (clipCorrection D d-u)^2 ≤ (d-u)^2 + (max 0 (|u|-D))^2 := by
  unfold clipCorrection
  by_cases low : d ≤ -D
  · rw [min_eq_right (by linarith), max_eq_left low]
    by_cases h : u ≤ -D
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      nlinarith [sq_nonneg (d-u)]
    · nlinarith [sq_nonneg (max 0 (|u|-D)),
        mul_nonneg (show 0 ≤ -D-d by linarith) (show 0 ≤ 2*u+D-d by linarith)]
  · by_cases high : D ≤ d
    · rw [min_eq_left high, max_eq_right (by linarith)]
      by_cases h : D ≤ u
      · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
        nlinarith [sq_nonneg (d-u)]
      · nlinarith [sq_nonneg (max 0 (|u|-D)),
          mul_nonneg (show 0 ≤ d-D by linarith) (show 0 ≤ d+D-2*u by linarith)]
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      linarith [sq_nonneg (max 0 (|u|-D))]

/-- The guard leaves an arbitrary fine-scale cache rule available in the bulk. -/
theorem guarded_bit_bulk (h x η : ℝ) (e : ℝ → Bool) (hl : 5*h < x)
    (hr : x < 1-5*h) (hη : |η| ≤ h) :
    guardedBit h (x+η) e = e (x+η) := by
  have he := abs_le.mp hη
  simp only [guardedBit, ite_eq_right (show ¬ x+η ≤ 4*h by linarith),
    ite_eq_right (show ¬ 1-4*h ≤ x+η by linarith)]

/-- In the half-shift-last order, the hard override resolves the only
ambiguous strip using the first bit. Its complement recovers the ordinary
noisy second coordinate, regardless of the bit there. -/
theorem second_half_inverse (x η₀ η₁ h : ℝ) (e : ℝ → Bool)
    (hx : x ∈ Ico (0 : ℝ) 1) (hh : 0 < h) (hsmall : 10*h < 1)
    (h₀ : |η₀| ≤ h/8) (h₁ : |η₁| ≤ h/8) :
    let y := wrapped (1/2) x+η₁
    (|y-1/2| ≤ h →
      y-1/2 + (if guardedBit h (x+η₀) e then 1 else 0) = x+η₁) ∧
    (h < |y-1/2| → halfInverse y = x+η₁) := by
  have e₀ := abs_le.mp h₀
  have e₁ := abs_le.mp h₁
  dsimp only
  rw [wrapped_half x hx]
  by_cases half : x < 1/2
  · rw [ite_eq_left half]
    constructor
    · intro hstrip
      have strip := abs_le.mp hstrip
      have left : x+η₀ ≤ 4*h := by linarith
      rw [guardedBit, ite_eq_left left]
      change x+1/2+η₁-1/2+0 = x+η₁
      ring
    · intro hout
      rcases lt_abs.mp hout with hi | lo
      · rw [halfInverse, ite_eq_right (by linarith)]
        ring
      · linarith [hx.1]
  · rw [ite_eq_right half]
    constructor
    · intro hstrip
      have strip := abs_le.mp hstrip
      have right : 1-4*h ≤ x+η₀ := by linarith
      have left : ¬ x+η₀ ≤ 4*h := by linarith
      rw [guardedBit, ite_eq_right left, ite_eq_left right]
      change x-1/2+η₁-1/2+1 = x+η₁
      ring
    · intro hout
      rcases lt_abs.mp hout with hi | lo
      · linarith [hx.2]
      · rw [halfInverse, ite_eq_left (by linarith)]
        ring

#print axioms endpoint_transcript
#print axioms wrap_minimax_lower
#print axioms wrap_minimax_upper
#print axioms sign_law_eq_iff
#print axioms symmetric_cache
#print axioms mixed_sign_laws_iff
#print axioms sign_density_order
#print axioms sign_density_order_left
#print axioms midpoint_optimal
#print axioms affine_standard_normal
#print axioms midpoint_exact
#print axioms cubic_perturbation_gap
#print axioms unequal_slopes_equal_means
#print axioms equal_slopes_unequal_means
#print axioms correction_excess
#print axioms correction_optimal
#print axioms translated_cell
#print axioms split_block_loss
#print axioms optimal_block_superadditive
#print axioms normal_second_moment
#print axioms ignore_bit_cell
#print axioms optimal_block_upper
#print axioms optimal_block_finite
#print axioms block_subadditive
#print axioms block_constant_variational
#print axioms block_bounded_below
#print axioms block_limit
#print axioms block_converse
#print axioms fractional_in_cell
#print axioms wrapped_cell_reduction
#print axioms wrapped_block_converse
#print axioms wrapped_small
#print axioms wrapped_half
#print axioms both_order_cut_converse
#print axioms first_half_inverse
#print axioms guarded_bit_bulk
#print axioms clip_correction_cost
#print axioms second_half_inverse
end M5.ModuloExact
