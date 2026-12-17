import GaussianProtocol
import ModuloExact
import Mathlib.MeasureTheory.Function.Floor

/-! Tagged quadratic centers. The two observations have independent Gaussian
noise with the same standard deviation. -/
noncomputable section
namespace M5.GaussianCenter

open MeasureTheory ProbabilityTheory Set M5.GaussianFold M5.GaussianProtocol
open scoped ENNReal

/-- Decode the center 4i from the first reading, with wrap at the edge of
the finite index set for observations arbitrarily far outside the support. -/
def header (n : ℕ) (y : ℝ) : Fin (n+1) :=
  ⟨⌊(y+1)/4⌋₊ % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem header_measurable (n : ℕ) : Measurable (header n) := by
  let project : ℕ → Fin (n+1) := fun k => ⟨k % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  exact (measurable_of_countable project).comp
    (Nat.measurable_floor.comp ((measurable_id.add_const 1).div_const 4))

theorem header_correct {n : ℕ} (i : Fin (n+1)) {u e : ℝ} (hu : |u| ≤ 1)
    (he : |e| ≤ 1/2) : header n (4*(i.val:ℝ)+u^2+e) = i := by
  have heu := abs_le.mp he
  have hsq := pow_le_pow_left₀ (abs_nonneg u) hu 2
  rw [sq_abs, one_pow] at hsq
  let y := (4*(i.val:ℝ)+u^2+e+1)/4
  have hlo : (i.val:ℝ) ≤ y := by dsimp [y]; linarith [sq_nonneg u, heu.1]
  have hhi : y < (i.val:ℝ)+1 := by dsimp [y]; linarith [heu.2]
  have hf : ⌊y⌋₊ = i.val := (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hlo)).2 ⟨hlo,hhi⟩
  apply Fin.ext
  change ⌊y⌋₊ % (n+1) = i.val
  rw [hf, Nat.mod_eq_of_lt i.isLt]

theorem normal_shift_moment (b s : ℝ) :
    (∫⁻ z : ℝ, ENNReal.ofReal ((b+s*z)^2) ∂gaussianReal 0 1) = ENNReal.ofReal (b^2+s^2) := by
  let μ := gaussianReal 0 1
  have h₁ : Integrable (fun z : ℝ => z) μ :=
    memLp_one_iff_integrable.1 (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by norm_num))
  have h₂ : Integrable (fun z : ℝ => z^2) μ :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).integrable_sq
  have he : (fun z : ℝ => (b+s*z)^2) = fun z => b^2 + (2*b*s)*z + s^2*z^2 := by
    funext z; ring
  have hi : Integrable (fun z : ℝ => (b+s*z)^2) μ := by
    rw [he]
    exact ((integrable_const _).add (h₁.const_mul _)).add (h₂.const_mul _)
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hv
  simp only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hv
  have hb : Integrable (fun z : ℝ => b^2 + (2*b*s)*z) μ :=
    (integrable_const _).add (h₁.const_mul _)
  have hlin : Integrable (fun z : ℝ => (2*b*s)*z) μ := h₁.const_mul _
  have hzero : (∫ z : ℝ, (2*b*s)*z ∂μ) = 0 := by
    rw [integral_const_mul (2*b*s) (fun z : ℝ => z), show μ = gaussianReal 0 1 from rfl,
      integral_id_gaussianReal, mul_zero]
  have hc : Integrable (fun z : ℝ => s^2*z^2) μ := h₂.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => sq_nonneg _), he,
    integral_add hb hc, integral_add (f := fun _ : ℝ => b^2) (integrable_const _) hlin]
  rw [hzero]
  simp [integral_const_mul, μ, hv]

/-- Error in the mean of the raw second-read estimator. Its first-read
message is label(header y), with the action for the late query absorbed into
good; the center cancels when the true target is subtracted. -/
def bias {M Q : Type*} {n : ℕ} (good : Fin (n+1) → Q → M → Bool)
    (label : Fin (n+1) → M) (i : Fin (n+1)) (q : Q) (u e : ℝ) : ℝ :=
  if good i q (label (header n (4*(i.val:ℝ)+u^2+e))) then 0 else u^3-u

def taggedMSE {M Q : Type*} {n : ℕ} (good : Fin (n+1) → Q → M → Bool)
    (label : Fin (n+1) → M) (i : Fin (n+1)) (q : Q) (u s : ℝ) : ℝ≥0∞ :=
  ∫⁻ w, ∫⁻ z, ENNReal.ofReal ((bias good label i q u (s*w) + s*z)^2)
    ∂gaussianReal 0 1 ∂gaussianReal 0 1

theorem covered_gaussian_upper {M Q : Type*} {n : ℕ}
    (good : Fin (n+1) → Q → M → Bool) (label : Fin (n+1) → M)
    (cover : ∀ i q, good i q (label i) = true) (i : Fin (n+1)) (q : Q) {u : ℝ}
    (hu : |u| ≤ 1) (s : ℝ) :
    taggedMSE good label i q u s ≤ ENNReal.ofReal (s^2) +
      4 * (gaussianReal 0 1) {w : ℝ | 1/2 < |s*w|} := by
  let E := {w : ℝ | 1/2 < |s*w|}
  have hE : MeasurableSet E := (isOpen_lt continuous_const (continuous_const.mul continuous_id).abs).measurableSet
  have bound (w : ℝ) : ENNReal.ofReal ((bias good label i q u (s*w))^2 + s^2) ≤
      ENNReal.ofReal (s^2) + E.indicator (fun _ => (4:ℝ≥0∞)) w := by
    by_cases h : w ∈ E
    · rw [indicator_of_mem h, ← ENNReal.ofReal_ofNat (n := 4),
        ← ENNReal.ofReal_add (sq_nonneg _ ) (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have hab : |u^3-u| ≤ 2 := calc
        _ ≤ |u^3|+|u| := abs_sub _ _
        _ ≤ 2 := by rw [abs_pow]; nlinarith [pow_le_pow_left₀ (abs_nonneg u) hu 3]
      have hs := pow_le_pow_left₀ (abs_nonneg _) hab 2
      rw [sq_abs] at hs
      unfold bias
      split <;> nlinarith
    · rw [indicator_of_notMem h, add_zero]
      have hsmall : |s*w| ≤ 1/2 := le_of_not_gt h
      simp [bias, header_correct i hu hsmall, cover]
  unfold taggedMSE
  simp_rw [normal_shift_moment]
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal (s^2) + E.indicator (fun _ => (4:ℝ≥0∞)) w ∂gaussianReal 0 1 :=
      lintegral_mono bound
    _ = _ := by rw [lintegral_add_left measurable_const, lintegral_indicator_const hE]; simp [E]

theorem header_tail_quadratic (s : ℝ) :
    (gaussianReal 0 1) {w : ℝ | 1/2 < |s*w|} ≤ ENNReal.ofReal (4*s^2) := by
  let E := {w : ℝ | 1/2 < |s*w|}
  have hE : MeasurableSet E := (isOpen_lt continuous_const (continuous_const.mul continuous_id).abs).measurableSet
  have bound (w : ℝ) : E.indicator (fun _ => (1:ℝ≥0∞)) w ≤
      ENNReal.ofReal (4*s^2) * ENNReal.ofReal (w^2) := by
    by_cases h : w ∈ E
    · rw [indicator_of_mem h, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have ht : 1/2 < |s*w| := h
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) ht.le 2
      rw [sq_abs] at this
      nlinarith
    · rw [indicator_of_notMem h]; exact zero_le
  simpa only [lintegral_indicator_const hE, one_mul, lintegral_const_mul _ (by fun_prop :
    Measurable fun w : ℝ => ENNReal.ofReal (w^2)), M5.ModuloExact.normal_second_moment, mul_one] using
    (lintegral_mono (μ := gaussianReal 0 1) bound)

/-- The probability of the exceptional header event is the ordinary double
Gaussian tail, which can be bounded by the Mills bound in GaussianFold. -/
theorem header_tail_exact {s : ℝ} (hs : 0 < s) :
    (gaussianReal 0 1) {w : ℝ | 1/2 < |s*w|} =
      2 * ENNReal.ofReal (tail ((1/2)/s)) := by
  let a : ℝ := (1/2)/s
  have ha : 0 < a := by dsimp [a]; positivity
  have hset : {w : ℝ | 1/2 < |s*w|} = Ioi a ∪ Iio (-a) := by
    ext w
    change 1/2 < |s*w| ↔ a < w ∨ w < -a
    rw [abs_mul, abs_of_pos hs, mul_comm, ← div_lt_iff₀ hs]
    change a < |w| ↔ _
    by_cases hw : 0 ≤ w
    · rw [abs_of_nonneg hw]
      constructor
      · exact Or.inl
      · rintro (h | h) <;> linarith
    · rw [abs_of_nonpos (le_of_not_ge hw)]
      constructor
      · intro h; right; linarith
      · rintro (h | h) <;> linarith
  have hpre : (fun w : ℝ => -w) ⁻¹' Ioi a = Iio (-a) := by
    ext w
    change a < -w ↔ w < -a
    constructor <;> intro h <;> linarith
  have hneg := congrArg (fun ν : Measure ℝ => ν (Ioi a)) (gaussianReal_map_neg (μ := 0) (v := 1))
  change (gaussianReal 0 1).map (fun w : ℝ => -w) (Ioi a) = (gaussianReal (-0) 1) (Ioi a) at hneg
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi, hpre, neg_zero] at hneg
  have hpos : (gaussianReal 0 1) (Ioi a) = ENNReal.ofReal (tail a) := by
    rw [gaussianReal_apply_eq_integral (0:ℝ) (by norm_num : (1:NNReal) ≠ 0)]
    have hpdf : gaussianPDFReal 0 1 = phi := by
      funext w
      simp only [gaussianPDFReal, phi, sub_zero, NNReal.coe_one, mul_one]
      congr 2
      ring
    rw [hpdf]; rfl
  have hd : Disjoint (Ioi a) (Iio (-a)) := Set.disjoint_left.2 fun x hx hx' =>
    (by have h₁ : a < x := hx; have h₂ : x < -a := hx'; linarith)
  rw [hset, measure_union hd measurableSet_Iio, hneg, hpos, two_mul]

/-- The signed-uniform prior has density one half on [-1,1]. -/
theorem covered_full_uniform {M Q : Type*} {n : ℕ}
    (good : Fin (n+1) → Q → M → Bool) (label : Fin (n+1) → M)
    (cover : ∀ i q, good i q (label i) = true) (i : Fin (n+1)) (q : Q) (s : ℝ) :
    (∫⁻ u in Icc (-1:ℝ) 1, taggedMSE good label i q u s) ≤
      2 * ENNReal.ofReal (17*s^2) := by
  have h (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 1) : taggedMSE good label i q u s ≤
      ENNReal.ofReal (17*s^2) := by
    have hh := covered_gaussian_upper good label cover i q (abs_le.mpr hu) s
    apply hh.trans
    calc
      _ ≤ ENNReal.ofReal (s^2)+4*ENNReal.ofReal (4*s^2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (header_tail_quadratic s) zero_le)
      _ = ENNReal.ofReal (17*s^2) := by
        rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
          ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
        congr 1
        ring
  calc
    _ ≤ ∫⁻ _ in Icc (-1:ℝ) 1, ENNReal.ofReal (17*s^2) := setLIntegral_mono' measurableSet_Icc h
    _ = _ := by rw [setLIntegral_const, Real.volume_Icc, mul_comm]; norm_num

/-- A query's action as a function of its first standardized raw observation.
This allows the analyst to include the entire encoder and action table. -/
def mean₂ (c s : ℝ) (linear : ℝ → Bool) (u w : ℝ) : ℝ :=
  (c + if linear w then u else u^3)/s

/-- Actual pointwise risk in standardized observation coordinates. -/
def pointRisk (c s : ℝ) (linear : ℝ → Bool) (dec : ℝ → ℝ → ℝ) (u : ℝ) : ℝ≥0∞ :=
  twoReadRisk (c+u) ((c+u^2)/s) (mean₂ c s linear u) dec

theorem neighbor_bounds {u s : ℝ} (hu : u ∈ Icc (0:ℝ) (1/2)) (hs : 0 < s)
    (hs' : s ≤ 1/2) (c : ℝ) (linear : ℝ → Bool) :
    |(c+u^2)/s - (c+(u+s)^2)/s| ≤ 3 ∧
      ∀ w, |mean₂ c s linear u w - mean₂ c s linear (u+s) w| ≤ 3 := by
  let v := u+s
  have h₀ : 0 ≤ u := hu.1
  have h₁ : u ≤ 1 := by linarith [hu.2]
  have hv₀ : 0 ≤ v := by dsimp [v]; linarith
  have hv₁ : v ≤ 1 := by dsimp [v]; linarith [hu.2]
  have d₁ : (c+u)/s-(c+v)/s = -1 := by dsimp [v]; field_simp; ring
  have d₂ : (c+u^2)/s-(c+v^2)/s = -(v+u) := by dsimp [v]; field_simp; ring
  have d₃ : (c+u^3)/s-(c+v^3)/s = -(v^2+v*u+u^2) := by dsimp [v]; field_simp; ring
  constructor
  · change |(c+u^2)/s-(c+v^2)/s| ≤ 3
    rw [d₂, abs_neg, abs_of_nonneg (add_nonneg hv₀ h₀)]
    linarith
  · intro w
    change |mean₂ c s linear u w - mean₂ c s linear v w| ≤ 3
    unfold mean₂
    split
    · rw [d₁]; norm_num
    · rw [d₃, abs_neg, abs_of_nonneg (by positivity)]
      nlinarith only [mul_le_mul hv₁ hv₁ hv₀ zero_le_one,
        mul_le_mul hv₁ h₁ h₀ zero_le_one, mul_le_mul h₁ h₁ h₀ zero_le_one]

/-- Translation of the interval used to test pairs. -/
theorem shifted_half (f : ℝ → ℝ≥0∞) (s : ℝ) :
    (∫⁻ u in Icc (0:ℝ) (1/2), f (u+s)) = ∫⁻ u in Icc s (1/2+s), f u := by
  have h := ((measurePreserving_add_right (volume : Measure ℝ) s).restrict_preimage_emb
    (Homeomorph.addRight s).measurableEmbedding (Icc s (1/2+s))).lintegral_comp_emb
    (Homeomorph.addRight s).measurableEmbedding f
  have hset : (fun x : ℝ => x+s) ⁻¹' Icc s (1/2+s) = Icc 0 (1/2) := by
    ext x
    change (s ≤ x+s ∧ x+s ≤ 1/2+s) ↔ _
    simp
  rwa [hset] at h

/-- Full signed-uniform prior. This testing lower bound includes arbitrary
first-read-dependent selection of the linear or cubic follow-up, and a
decoder which can see the full first reading. The left side is a positive
constant times s². The right side is four times the unnormalized risk over
[-1,1], or eight times the uniform-prior Bayes risk of the given protocol. -/
theorem full_uniform_lower {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2)
    (c : ℝ) (linear : ℝ → Bool) (dec : ℝ → ℝ → ℝ)
    (hm : ∀ u ∈ Icc (0:ℝ) (1/2), ∀ w,
      Measurable (sampleLoss (c+u) ((c+u^2)/s) (mean₂ c s linear u) dec w))
    (hi : ∀ u ∈ Icc (0:ℝ) (1/2), Measurable (fun w => ∫⁻ z,
      sampleLoss (c+u) ((c+u^2)/s) (mean₂ c s linear u) dec w z))
    (hr : Measurable (pointRisk c s linear dec)) :
    ENNReal.ofReal (s^2/2 * (phi 4)^2) ≤
      4 * ∫⁻ u in Icc (-1:ℝ) 1, pointRisk c s linear dec u := by
  let R := pointRisk c s linear dec
  let k := ENNReal.ofReal (s^2/2 * (phi 4)^2)
  have pair (u : ℝ) (hu : u ∈ Icc (0:ℝ) (1/2)) : k ≤ R u + R (u+s) := by
    obtain ⟨h₀,h₁⟩ := neighbor_bounds hu hs hs' c linear
    have h := adaptive_pair_floor (c+u) (c+(u+s)) ((c+u^2)/s) ((c+(u+s)^2)/s)
      (mean₂ c s linear u) (mean₂ c s linear (u+s)) dec h₀ h₁ (hm _ hu) (hi _ hu)
    rw [show (c+u-(c+(u+s)))^2 = s^2 by ring] at h
    exact h
  have hsum := setLIntegral_mono' (μ := (volume : Measure ℝ)) measurableSet_Icc pair
  rw [setLIntegral_const, Real.volume_Icc, sub_zero, lintegral_add_left hr, shifted_half] at hsum
  have lh : Icc (0:ℝ) (1/2) ⊆ Icc (-1:ℝ) 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  have rh : Icc s (1/2+s) ⊆ Icc (-1:ℝ) 1 := Icc_subset_Icc (by linarith) (by linarith)
  have hh := hsum.trans (add_le_add (lintegral_mono_set (f := R) lh) (lintegral_mono_set (f := R) rh))
  have hh' := mul_le_mul_of_nonneg_left hh (by norm_num : 0 ≤ (2:ℝ≥0∞))
  calc
    k = 2 * (k * ENNReal.ofReal (1/2)) := by
      rw [mul_left_comm, ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    _ ≤ _ := by simpa only [mul_add, ← two_mul, ← mul_assoc, show (2:ℝ≥0∞)*2=4 by norm_num] using hh'

private theorem sampleLoss_measurable_z (s c u w : ℝ) (linear : ℝ → Bool)
    (dec : ℝ → ℝ → ℝ) (hd : Measurable (Function.uncurry dec)) :
    Measurable (sampleLoss (c+u) ((c+u^2)/s) (mean₂ c s linear u) dec w) := by
  change Measurable (fun z : ℝ => ENNReal.ofReal ((dec w z - (c + u)) ^ 2 *
    (phi (w - (c + u ^ 2) / s) * phi (z - mean₂ c s linear u w))))
  have hd' : Measurable (fun z : ℝ => dec w z) :=
    hd.comp ((show Measurable (fun _ : ℝ => w) from measurable_const).prodMk measurable_id)
  have hsq : Measurable (fun z : ℝ => (dec w z - (c + u)) ^ 2) :=
    (hd'.sub (show Measurable (fun _ : ℝ => c + u) from measurable_const)).pow_const 2
  have hphi : Measurable (fun z : ℝ => phi (w - (c + u ^ 2) / s) * phi (z - mean₂ c s linear u w)) :=
    (show Measurable (fun _ : ℝ => phi (w - (c + u ^ 2) / s)) from measurable_const).mul
      (phi_continuous.measurable.comp (measurable_id.sub
        (show Measurable (fun _ : ℝ => mean₂ c s linear u w) from measurable_const)))
  exact (hsq.mul hphi).ennreal_ofReal

private theorem sampleLoss_inner_measurable_w (s c u : ℝ) (linear : ℝ → Bool)
    (dec : ℝ → ℝ → ℝ) (hl : Measurable linear) (hd : Measurable (Function.uncurry dec)) :
    Measurable (fun w : ℝ => ∫⁻ z, sampleLoss (c+u) ((c+u^2)/s)
      (mean₂ c s linear u) dec w z) := by
  apply Measurable.lintegral_prod_right' (f := fun q : ℝ × ℝ =>
    sampleLoss (c+u) ((c+u^2)/s) (mean₂ c s linear u) dec q.1 q.2)
  unfold sampleLoss
  have hchoice : MeasurableSet {q : ℝ × ℝ | linear q.1 = true} :=
    (hl.comp measurable_fst) (measurableSet_singleton true)
  have hpost : Measurable (fun q : ℝ × ℝ => mean₂ c s linear u q.1) := by
    unfold mean₂
    exact ((show Measurable (fun _ : ℝ × ℝ => c) from measurable_const).add
      (Measurable.ite hchoice
        (show Measurable (fun _ : ℝ × ℝ => u) from measurable_const)
        (show Measurable (fun _ : ℝ × ℝ => u^3) from measurable_const))).div_const s
  have hsq : Measurable (fun q : ℝ × ℝ => (dec q.1 q.2 - (c + u)) ^ 2) :=
    (hd.sub (show Measurable (fun _ : ℝ × ℝ => c + u) from measurable_const)).pow_const 2
  have hphi1 : Measurable (fun q : ℝ × ℝ => phi (q.1 - (c + u ^ 2) / s)) :=
    phi_continuous.measurable.comp (measurable_fst.sub
      (show Measurable (fun _ : ℝ × ℝ => (c + u ^ 2) / s) from measurable_const))
  have hphi2 : Measurable (fun q : ℝ × ℝ => phi (q.2 - mean₂ c s linear u q.1)) :=
    phi_continuous.measurable.comp (measurable_snd.sub hpost)
  exact (hsq.mul (hphi1.mul hphi2)).ennreal_ofReal

private theorem sampleLoss_joint_measurable (s c : ℝ) (linear : ℝ → Bool)
    (dec : ℝ → ℝ → ℝ) (hl : Measurable linear) (hd : Measurable (Function.uncurry dec)) :
    Measurable (fun p : (ℝ × ℝ) × ℝ => sampleLoss (c+p.1.1) ((c+p.1.1^2)/s)
      (mean₂ c s linear p.1.1) dec p.1.2 p.2) := by
  unfold sampleLoss
  have hc : Measurable (fun _ : (ℝ × ℝ) × ℝ => c) := measurable_const
  have hu : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1.1) := measurable_fst.fst
  have hw : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1.2) := measurable_fst.snd
  have hz : Measurable (fun p : (ℝ × ℝ) × ℝ => p.2) := measurable_snd
  have hdec : Measurable (fun p : (ℝ × ℝ) × ℝ => dec p.1.2 p.2) :=
    hd.comp (hw.prodMk hz)
  have hchoice : MeasurableSet {p : (ℝ × ℝ) × ℝ | linear p.1.2 = true} :=
    (hl.comp hw) (measurableSet_singleton true)
  have hpost : Measurable (fun p : (ℝ × ℝ) × ℝ => mean₂ c s linear p.1.1 p.1.2) := by
    unfold mean₂
    exact (hc.add (Measurable.ite hchoice hu (hu.pow_const 3))).div_const s
  have hsq : Measurable (fun p : (ℝ × ℝ) × ℝ => (dec p.1.2 p.2 - (c + p.1.1)) ^ 2) :=
    (hdec.sub (hc.add hu)).pow_const 2
  have hphi1 : Measurable (fun p : (ℝ × ℝ) × ℝ => phi (p.1.2 - (c + p.1.1 ^ 2) / s)) :=
    phi_continuous.measurable.comp (hw.sub ((hc.add (hu.pow_const 2)).div_const s))
  have hphi2 : Measurable (fun p : (ℝ × ℝ) × ℝ => phi (p.2 - mean₂ c s linear p.1.1 p.1.2)) :=
    phi_continuous.measurable.comp (hz.sub hpost)
  exact (hsq.mul (hphi1.mul hphi2)).ennreal_ofReal

private theorem pointRisk_measurable (s c : ℝ) (linear : ℝ → Bool)
    (dec : ℝ → ℝ → ℝ) (hl : Measurable linear) (hd : Measurable (Function.uncurry dec)) :
    Measurable (pointRisk c s linear dec) := by
  change Measurable (fun u : ℝ => ∫⁻ w, ∫⁻ z, sampleLoss (c+u) ((c+u^2)/s)
    (mean₂ c s linear u) dec w z)
  exact ((sampleLoss_joint_measurable s c linear dec hl hd).lintegral_prod_right'
    (ν := (volume : Measure ℝ))).lintegral_prod_right' (ν := (volume : Measure ℝ))

/-- The testing lower bound for every measurable decoder and action rule.
Infinite second moments are allowed. -/
theorem measurable_protocol_lower {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2) (c : ℝ)
    (linear : ℝ → Bool) (dec : ℝ → ℝ → ℝ) (hl : Measurable linear)
    (hd : Measurable (Function.uncurry dec)) :
    ENNReal.ofReal (s^2/2 * (phi 4)^2) ≤
      4 * ∫⁻ u in Icc (-1:ℝ) 1, pointRisk c s linear dec u :=
  full_uniform_lower hs hs' c linear dec
    (fun u _ w => sampleLoss_measurable_z s c u w linear dec hd)
    (fun u _ => sampleLoss_inner_measurable_w s c u linear dec hl hd)
    (pointRisk_measurable s c linear dec hl hd)

/-- Sum of the query risks at fixed radius for a tagged site. The first noise
w determines the sole stored message. The second read is c+s*z, so the
decoder estimates the centered target by subtracting c. -/
def radiusRisk {M Q : Type*} [Fintype Q] (good : M → Q → Bool)
    (enc : ℝ → M) (dec : M → Q → ℝ → ℝ) (c s u : ℝ) : ℝ :=
  ∫ w, phi w * querySum good s u (enc (c+u^2+s*w))
    (fun q z => dec (enc (c+u^2+s*w)) q (c+s*z)-c)

/-- Below cover, at a missing tagged site. This integrates both signs,
both Gaussian observations, and the entire unit-uniform magnitude prior.
The right side sums the query risks; divide by the number of queries for
their uniform mean. -/
theorem uncovered_full_uniform {M Q : Type*} [Fintype Q] (good : M → Q → Bool)
    (missing : ∀ m, ∃ q, good m q = false) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (enc : ℝ → M) (dec : M → Q → ℝ → ℝ) (c : ℝ)
    (hi : ∀ u ∈ Icc 0 d, ∀ w q, Integrable (signMSE u
      ((if good (enc (c+u^2+d^3*w)) q then u else u^3)/d^3)
      (fun z => dec (enc (c+u^2+d^3*w)) q (c+d^3*z)-c)))
    (hw : ∀ u ∈ Icc 0 d, Integrable (fun w => phi w *
      querySum good (d^3) u (enc (c+u^2+d^3*w))
        (fun q z => dec (enc (c+u^2+d^3*w)) q (c+d^3*z)-c)))
    (hr : IntervalIntegrable (radiusRisk good enc dec c (d^3)) volume 0 1) :
    (2*tail 1/3)*d^3 ≤ ∫ u in (0:ℝ)..1, radiusRisk good enc dec c (d^3) u := by
  have hsub : uIcc (0:ℝ) d ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hd.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hd'
  have hsmall := uncovered_menu_lower good missing hd (fun u w => enc (c+u^2+d^3*w))
    (fun u w q z => dec (enc (c+u^2+d^3*w)) q (c+d^3*z)-c) hi hw (hr.mono_set hsub)
  apply le_trans hsmall
  apply intervalIntegral.integral_mono_interval le_rfl hd.le hd' _ hr
  apply ae_of_all
  intro u
  apply integral_nonneg
  intro w
  apply mul_nonneg (phi_pos w).le
  apply Finset.sum_nonneg
  intro q _
  apply integral_nonneg
  intro z
  exact div_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (phi_pos _).le)
    (mul_nonneg (sq_nonneg _) (phi_pos _).le)) (by norm_num)

#print axioms header_measurable
#print axioms header_correct
#print axioms normal_shift_moment
#print axioms covered_gaussian_upper
#print axioms header_tail_quadratic
#print axioms header_tail_exact
#print axioms covered_full_uniform
#print axioms neighbor_bounds
#print axioms shifted_half
#print axioms full_uniform_lower
#print axioms sampleLoss_measurable_z
#print axioms sampleLoss_inner_measurable_w
#print axioms sampleLoss_joint_measurable
#print axioms pointRisk_measurable
#print axioms measurable_protocol_lower
#print axioms uncovered_full_uniform
end M5.GaussianCenter
