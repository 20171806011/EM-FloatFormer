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
  simp only [lintegral_prod _ (by fun_prop), normal_second_moment, lintegral_const,
    measure_univ, mul_one, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
    ENNReal.ofReal_one]

theorem optimal_block_upper (n : ℕ) : optimalBlockLoss n ≤ n := by
  calc
    _ ≤ blockLoss ignoreBit n := iInf_le _ _
    _ = _ := by simp [blockLoss, ignore_bit_cell]

theorem optimal_block_finite (n : ℕ) : optimalBlockLoss n ≠ ∞ :=
  ne_top_of_le_ne_top (by simp) (optimal_block_upper n)

theorem block_subadditive : Subadditive (fun n ↦ -(optimalBlockLoss n).toReal) := by
  intro m n
  have h := ENNReal.toReal_mono (optimal_block_finite (m+n)) (optimal_block_superadditive m n)
  rw [ENNReal.toReal_add (optimal_block_finite m) (optimal_block_finite n)] at h
  linarith

def blockConstant : ℝ := -block_subadditive.lim

theorem block_bounded_below : BddBelow (range fun n : ℕ ↦ -(optimalBlockLoss n).toReal / n) := by
  use -1
  rintro _ ⟨n, rfl⟩
  cases n with
  | zero => simp
  | succ n =>
    have h := ENNReal.toReal_mono (by simp : (n.succ : ℝ≥0∞) ≠ ∞) (optimal_block_upper n.succ)
    rw [le_div_iff₀ (by positivity)]
    simpa using (neg_le_neg h)

/-- Existence of the rescaled optimal Bayes-risk limit for the actual
unwrapped two-Gaussian experiment on increasing uniform intervals. -/
theorem block_limit : Filter.Tendsto (fun n : ℕ ↦ (optimalBlockLoss n).toReal / n)
    Filter.atTop (nhds blockConstant) := by
  simpa [blockConstant] using (block_subadditive.tendsto_lim block_bounded_below).neg

/-- Every finite-interval optimum gives a rigorous lower bound on the
asymptotic unwrapped constant. -/
theorem block_converse (n : ℕ) (hn : n ≠ 0) :
    (optimalBlockLoss n).toReal / n ≤ blockConstant := by
  have h := block_subadditive.lim_le_div block_bounded_below hn
  simpa [blockConstant] using neg_le_neg h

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
  quasiMeasurePreserving_fst.tendsto_ae (ae_restrict_mem measurableSet_Ico)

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
  dsimp only at ha hb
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
    _ ≤ blockLoss (normalizeCode c l A B s) n := iInf_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      exact (wrapped_cell_reduction c a b A B l s hs k (h k (Finset.mem_range.mp hk))).symm

#print axioms endpoint_transcript
#print axioms wrap_minimax_lower
#print axioms wrap_minimax_upper
#print axioms sign_law_eq_iff
#print axioms symmetric_cache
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
#print axioms block_bounded_below
#print axioms block_limit
#print axioms block_converse
#print axioms fractional_in_cell
#print axioms wrapped_cell_reduction
#print axioms wrapped_block_converse
end M5.ModuloExact
