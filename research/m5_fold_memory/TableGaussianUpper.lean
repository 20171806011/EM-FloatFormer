import TableProtocol
import GaussianTable
import ModuloExact

/-! Average the guarded and gap-one reconstruction rules over an actual
unit-uniform coordinate and an independent Gaussian perturbation. -/
noncomputable section
namespace M5.TableGaussianUpper
open MeasureTheory ProbabilityTheory Set M5.GaussianFold M5.TableProtocol M5.Scalar
open scoped ENNReal

def noise (s : ℝ) : Measure ℝ := (gaussianReal 0 1).map (fun z => s*z)

theorem right_mass (b : ℝ) : gaussianReal 0 1 (Ioi b) = ENNReal.ofReal (tail b) := by
  rw [gaussianReal_apply_eq_integral (0:ℝ) (by norm_num : (1:NNReal) ≠ 0)]
  have h : gaussianPDFReal 0 1 = phi := by
    funext z
    simp only [gaussianPDFReal, phi, sub_zero, NNReal.coe_one, mul_one]
    congr 2
    ring
  rw [h]; rfl

theorem left_mass (b : ℝ) : gaussianReal 0 1 (Iio (-b)) = ENNReal.ofReal (tail b) := by
  have h := congrArg (fun μ : Measure ℝ => μ (Ioi b)) (gaussianReal_map_neg (μ := 0) (v := 1))
  change (gaussianReal 0 1).map (fun z : ℝ => -z) (Ioi b) = gaussianReal (-0) 1 (Ioi b) at h
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi, neg_zero, right_mass] at h
  have eq : (fun z : ℝ => -z) ⁻¹' Ioi b = Iio (-b) := by
    ext z
    change b < -z ↔ z < -b
    constructor <;> intro hz <;> linarith
  rwa [eq] at h

theorem exit_mass {s : ℝ} (hs : 0 < s) (t : ℝ) :
    noise s {e | t+e ∉ Ico (0:ℝ) 1} =
      ENNReal.ofReal (tail (t/s)) + ENNReal.ofReal (tail ((1-t)/s)) := by
  have hset : (fun z : ℝ => s*z) ⁻¹' {e | t+e ∉ Ico (0:ℝ) 1} =
      Iio (-(t/s)) ∪ Ici ((1-t)/s) := by
    ext z
    change (¬ (0 ≤ t+s*z ∧ t+s*z < 1)) ↔ _ ∨ _
    simp only [mem_Iio, mem_Ici, ← neg_div, lt_div_iff₀ hs, div_le_iff₀ hs]
    constructor
    · intro h
      by_cases h₀ : 0 ≤ t+s*z
      · exact Or.inr (by linarith [le_of_not_gt (fun h₁ => h ⟨h₀,h₁⟩), mul_comm s z])
      · exact Or.inl (by linarith [mul_comm s z])
    · rintro (l|r) ⟨h₀,h₁⟩ <;> linarith [mul_comm s z]
  have dj : Disjoint (Iio (-(t/s))) (Ici ((1-t)/s)) := by
    apply Set.disjoint_left.2
    intro z hz hz'
    have l : z < (-t)/s := by rw [neg_div]; exact hz
    have r : (1-t)/s ≤ z := hz'
    linarith [(lt_div_iff₀ hs).1 l, (div_le_iff₀ hs).1 r]
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have hE : MeasurableSet {e : ℝ | t+e ∉ Ico (0:ℝ) 1} :=
    (measurableSet_Ico.preimage (measurable_const.add measurable_id)).compl
  rw [noise, Measure.map_apply (by fun_prop) hE, hset, measure_union dj measurableSet_Ici,
    ← measure_congr Ioi_ae_eq_Ici, right_mass, left_mass]

def clip (y : ℝ) := max 0 (min 1 y)

theorem clip_mem (y : ℝ) : clip y ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clipped_square (t : Residual) (e : ℝ) : (clip (t.val+e)-t.val)^2 ≤ e^2 := by
  have ht := t.property
  unfold clip
  rcases le_total (t.val+e) 0 with h|h
  · rw [min_eq_right (by linarith), max_eq_left h]
    nlinarith [mul_nonneg (show 0 ≤ -e-t.val by linarith) (show 0 ≤ -e+t.val by linarith [ht.1])]
  · by_cases h₁ : t.val+e ≤ 1
    · rw [min_eq_right h₁, max_eq_right h]; simp
    · rw [min_eq_left (le_of_not_ge h₁), max_eq_right zero_le_one]
      nlinarith [mul_nonneg (show 0 ≤ e-(1-t.val) by linarith)
        (show 0 ≤ e+(1-t.val) by linarith [ht.2])]

theorem noise_second_moment (s : ℝ) :
    (∫⁻ e, ENNReal.ofReal (e^2) ∂noise s) = ENNReal.ofReal (s^2) := by
  rw [noise, lintegral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, ENNReal.ofReal_mul (sq_nonneg s)]
  rw [lintegral_const_mul _ (by fun_prop), M5.ModuloExact.normal_second_moment, mul_one]

/-- On this positive-mass rectangle the clipped estimator saves at least
three quarters of a noise variance. Its source width is s/2. -/
theorem endpoint_saving {s t z : ℝ} (hs : 0 < s) (ht : t ∈ Icc (0:ℝ) (s/2))
    (hz : z ∈ Icc (-2:ℝ) (-1)) :
    3*s^2/4 ≤ (s*z)^2 - (clip (t+s*z)-t)^2 := by
  have he : s*z ≤ -s := by simpa using mul_le_mul_of_nonneg_left hz.2 hs.le
  have hy : t+s*z ≤ 0 := by linarith [ht.2]
  simp only [clip, min_eq_right (by linarith : t+s*z ≤ 1), max_eq_left hy, zero_sub, neg_sq]
  nlinarith only [mul_nonneg (by linarith : 0 ≤ -s*z-s) (by linarith : 0 ≤ -s*z+s),
    mul_nonneg (show 0 ≤ s/2-t by linarith [ht.2]) (show 0 ≤ s/2+t by linarith [ht.1])]

theorem endpoint_mass_pos : 0 < gaussianReal 0 1 (Icc (-2:ℝ) (-1)) := by
  rw [gaussianReal_apply_eq_integral (0:ℝ) (by norm_num : (1:NNReal) ≠ 0)]
  apply ENNReal.ofReal_pos.mpr
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ -1)]
  apply intervalIntegral.intervalIntegral_pos_of_pos
    ((integrable_gaussianPDFReal _ _).intervalIntegrable)
  · intro z
    exact gaussianPDFReal_pos _ _ _ (by norm_num)
  · norm_num

/-- Improvement over using the raw observation on a known unit sheet.
Linearity for the integrable squared losses identifies this with their
Bayes-experiment MSE difference, and the optimal estimator saves at least
as much. The lower-bound coefficient is strictly positive. -/
theorem endpoint_saving_integrated {s : ℝ} (hs : 0 < s) (small : s ≤ 1) :
    ENNReal.ofReal (3*s^3/8) * gaussianReal 0 1 (Icc (-2:ℝ) (-1)) ≤
      ∫⁻ t in Ico (0:ℝ) 1, ∫⁻ z, ENNReal.ofReal
        ((s*z)^2 - (clip (t+s*z)-t)^2) ∂gaussianReal 0 1 := by
  let S := Icc (-2:ℝ) (-1)
  let J := Icc (0:ℝ) (s/2)
  let c := ENNReal.ofReal (3*s^2/4)
  let gain := fun t z : ℝ => ENNReal.ofReal ((s*z)^2 - (clip (t+s*z)-t)^2)
  have hp (t : ℝ) (ht : t ∈ J) : c * gaussianReal 0 1 S ≤
      ∫⁻ z, gain t z ∂gaussianReal 0 1 := by
    rw [← setLIntegral_const]
    exact (setLIntegral_mono' measurableSet_Icc (fun z hz =>
      ENNReal.ofReal_le_ofReal (endpoint_saving hs ht hz))).trans (setLIntegral_le_lintegral _ _)
  have hsub : J ⊆ Ico (0:ℝ) 1 := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  calc
    _ = ∫⁻ _ in J, c * gaussianReal 0 1 S := by
      rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_right_comm]
      dsimp only [c, S]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 2; ring
    _ ≤ ∫⁻ t in J, ∫⁻ z, gain t z ∂gaussianReal 0 1 := setLIntegral_mono' measurableSet_Icc hp
    _ ≤ _ := lintegral_mono_set hsub

theorem crossing_mass {s : ℝ} (hs : 0 < s) :
    (∫⁻ t in Ico (0:ℝ) 1, noise s {e | t+e ∉ Ico (0:ℝ) 1}) = ENNReal.ofReal (2*crossing s) := by
  simp_rw [exit_mass hs, ← ENNReal.ofReal_add (tail_nonneg _) (tail_nonneg _)]
  let f := fun t : ℝ => tail (t/s) + tail ((1-t)/s)
  have hc : Continuous f := (tail_continuous.comp (continuous_id.div_const s)).add
    (tail_continuous.comp ((continuous_const.sub continuous_id).div_const s))
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hc.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self)
    (ae_of_all _ fun t => add_nonneg (tail_nonneg _) (tail_nonneg _))]
  apply congrArg ENNReal.ofReal
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  change (∫ t in (0:ℝ)..1, tail (t/s) + tail ((1-t)/s)) = _
  rw [intervalIntegral.integral_add (f := fun t => tail (t/s)) (g := fun t => tail ((1-t)/s))
    ((tail_continuous.comp (continuous_id.div_const s)).intervalIntegrable _ _)
    ((tail_continuous.comp ((continuous_const.sub continuous_id).div_const s)).intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left (fun t => tail (t/s)) 1]
  simp [crossing, two_mul]

def risk {H M : Type} [DecidableEq H] (r : ℝ) (j : H → ℕ) (enc : H → M) (s : ℝ) (i : H) :=
  ∫⁻ t in Ico (0:ℝ) 1, ∫⁻ e, ENNReal.ofReal (loss r j enc clip i t ((j i:ℝ)+t+e)) ∂noise s

theorem soft_upper {H M : Type} [DecidableEq H] (j : H → ℕ) (enc : H → M)
    (gap : M5Grid.Gap j enc 1) (i : H) {s : ℝ} (hs : 0 < s) :
    risk 0 j enc s i ≤ ENNReal.ofReal (s^2) + 2*ENNReal.ofReal (2*crossing s) := by
  let E := fun t : ℝ => {e : ℝ | t+e ∉ Ico (0:ℝ) 1}
  calc
    _ ≤ ∫⁻ t in Ico (0:ℝ) 1, ENNReal.ofReal (s^2) + 2*noise s (E t) := by
      apply setLIntegral_mono' measurableSet_Ico
      intro t ht
      let u : Residual := ⟨t,ht⟩
      apply (exact_expected j enc gap clip clip_mem i u (noise s)).trans
      apply add_le_add_left
      rw [← noise_second_moment]
      exact lintegral_mono fun e => ENNReal.ofReal_le_ofReal (clipped_square u e)
    _ = _ := by
      dsimp only [E]
      rw [lintegral_add_left measurable_const, setLIntegral_const,
        lintegral_const_mul' _ _ (by norm_num), crossing_mass hs]
      simp

#print axioms right_mass
#print axioms left_mass
#print axioms exit_mass
#print axioms clip_mem
#print axioms clipped_square
#print axioms noise_second_moment
#print axioms endpoint_saving
#print axioms endpoint_mass_pos
#print axioms endpoint_saving_integrated
#print axioms crossing_mass
#print axioms soft_upper
end M5.TableGaussianUpper
