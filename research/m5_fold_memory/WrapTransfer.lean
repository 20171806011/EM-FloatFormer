module
public import WrapCodes
public import WrapUniform
public import WrapTails

/-! Integrated upper comparison for the two original observation orders. -/
@[expose] public section
noncomputable section
namespace M5.ModuloExact
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

def unwrappedAt (p : BlockCode) (z : ℝ) (g : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((g.2 + p.correction (p.encode (z+g.1)) (z+g.2))^2)

def referenceState (p : BlockCode) (s x : ℝ) : ℝ≥0∞ :=
  ∫⁻ g, unwrappedAt p (x/s) g ∂noisePair

theorem reference_cell (p : BlockCode) (k : ℕ) : cellLoss p k =
    ∫⁻ t in Ico (0 : ℝ) 1, ∫⁻ g, unwrappedAt p (k+t) g ∂noisePair := by
  apply lintegral_prod
  apply Measurable.aemeasurable
  have he := p.encode_measurable
  have hd : Measurable (fun v : Bool × ℝ ↦ p.correction v.1 v.2) :=
    measurable_from_prod_countable_right p.correction_measurable
  have hc : Measurable (fun ω : ℝ × ℝ × ℝ ↦ p.correction
      (p.encode ((k:ℝ)+ω.1+ω.2.1)) ((k:ℝ)+ω.1+ω.2.2)) :=
    hd.comp ((he.comp (by fun_prop)).prodMk (by fun_prop))
  exact ((measurable_snd.snd.add hc).pow_const 2).ennreal_ofReal

theorem reference_upper (p : BlockCode) (s : ℝ) (hs : 0 < s) (n : ℕ)
    (hn : 1 ≤ s*n) :
    (∫⁻ x in Ico (0 : ℝ) 1, referenceState p s x) ≤ ENNReal.ofReal s * blockLoss p n := by
  calc
    _ ≤ ∫⁻ x in Ico (0 : ℝ) (0+s*n), referenceState p s x :=
      lintegral_mono_set (Ico_subset_Ico le_rfl (by linarith))
    _ = _ := by
      rw [affine_block_integral _ _ _ hs, blockLoss]
      simp only [referenceState, zero_add, mul_div_cancel_left₀ _ hs.ne', ← reference_cell]

def badGuard (h : ℝ) : Set ℝ := {x | ¬ (5*h < x ∧ x < 1-5*h)}
def badCut (c : ℝ) : Set ℝ := {x | ¬x < 1-c}
def badNoise (s h : ℝ) : Set (ℝ × ℝ) := {g | ¬ (|s*g.1| ≤ h/8 ∧ |s*g.2| ≤ h/8)}

theorem measurable_bad_guard (h : ℝ) : MeasurableSet (badGuard h) :=
  (measurableSet_Ioo (a := 5*h) (b := 1-5*h)).compl

theorem measurable_bad_cut (c : ℝ) : MeasurableSet (badCut c) :=
  (measurableSet_Iio (a := 1-c)).compl

theorem measurable_bad_noise (s h : ℝ) : MeasurableSet (badNoise s h) :=
  ((measurableSet_le (by fun_prop : Measurable fun g : ℝ × ℝ ↦ |s*g.1|) measurable_const).inter
    (measurableSet_le (by fun_prop : Measurable fun g : ℝ × ℝ ↦ |s*g.2|) measurable_const)).compl

theorem guard_mass (h : ℝ) (hh : 0 ≤ h) :
    (volume.restrict (Ico (0 : ℝ) 1)) (badGuard h) ≤ ENNReal.ofReal (10*h) := by
  rw [Measure.restrict_apply (measurable_bad_guard _)]
  have inc : badGuard h ∩ Ico (0 : ℝ) 1 ⊆ Icc 0 (5*h) ∪ Icc (1-5*h) 1 := by
    intro x hx
    by_cases hlow : x ≤ 5*h
    · exact Or.inl ⟨hx.2.1, hlow⟩
    · exact Or.inr ⟨le_of_not_gt (fun hmid ↦ hx.1 ⟨lt_of_not_ge hlow,hmid⟩),hx.2.2.le⟩
  calc
    _ ≤ _ := measure_mono inc
    _ ≤ _ := measure_union_le _ _
    _ = _ := by
      rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1
      ring

theorem cut_mass (c : ℝ) :
    (volume.restrict (Ico (0 : ℝ) 1)) (badCut c) ≤ ENNReal.ofReal c := by
  rw [Measure.restrict_apply (measurable_bad_cut _)]
  have inc : badCut c ∩ Ico (0 : ℝ) 1 ⊆ Icc (1-c) 1 := fun _ hx ↦ ⟨le_of_not_gt hx.1, hx.2.2.le⟩
  calc
    _ ≤ volume (Icc (1-c) 1) := measure_mono inc
    _ = _ := by rw [Real.volume_Icc]; congr 1; ring

def envelopeDensity (p : BlockCode) (D c s h x : ℝ) (g : ℝ × ℝ) : ℝ≥0∞ :=
  unwrappedAt p (x/s) g + ENNReal.ofReal ((max 0 (|g.2|-D))^2) +
    (badGuard h).indicator (fun _ ↦ ENNReal.ofReal ((|g.2|+D)^2)) x +
    (badCut c).indicator (fun _ ↦ ENNReal.ofReal (1/s^2)) x +
    (badNoise s h).indicator (fun _ ↦ ENNReal.ofReal (1/s^2)) g

theorem envelope_density_eq (p : BlockCode) (D c s h x : ℝ) (g : ℝ × ℝ) (hs : 0 < s) :
    ENNReal.ofReal (transferEnvelope p D c s h x g.1 g.2) = envelopeDensity p D c s h x g := by
  have eq (z : ℝ) : (x+s*z)/s = x/s+z := by field_simp
  simp only [transferEnvelope, unwrappedError, envelopeDensity, unwrappedAt, eq,
    indicator_apply, badGuard, badCut, badNoise, mem_ofPred_eq, ite_not]
  split_ifs <;> simp (disch := positivity) [ENNReal.ofReal_add]

def envelopeState (p : BlockCode) (D c s h x : ℝ) : ℝ≥0∞ :=
  referenceState p s x + clipPenalty D +
    (badGuard h).indicator (fun _ ↦ guardMoment D) x +
    (badCut c).indicator (fun _ ↦ ENNReal.ofReal (1/s^2)) x + noisePenalty h s

theorem envelope_noise_integral (p : BlockCode) (D c s h x : ℝ) :
    (∫⁻ g, envelopeDensity p D c s h x g ∂noisePair) = envelopeState p D c s h x := by
  classical
  unfold envelopeDensity envelopeState
  rw [lintegral_add_right _ (measurable_const.indicator (measurable_bad_noise s h)),
    lintegral_indicator_const (measurable_bad_noise s h), lintegral_add_right _ measurable_const]
  have noiseProb : noisePair univ = 1 := by simp [noisePair]
  simp only [lintegral_const, noiseProb, mul_one]
  by_cases hg : x ∈ badGuard h
  · simp only [indicator_of_mem hg]
    rw [lintegral_add_right _ (by fun_prop), lintegral_add_right _ (by fun_prop)]
    rfl
  · simp only [indicator_of_notMem hg, add_zero]
    rw [lintegral_add_right _ (by fun_prop)]
    rfl

def transferPenalty (D c s h : ℝ) : ℝ≥0∞ :=
  clipPenalty D + guardMoment D * ENNReal.ofReal (10*h) +
    ENNReal.ofReal (1/s^2) * ENNReal.ofReal c + noisePenalty h s

theorem envelope_source_integral (p : BlockCode) (D c s h : ℝ) (hh : 0 ≤ h) :
    (∫⁻ x in Ico (0 : ℝ) 1, envelopeState p D c s h x) ≤
      (∫⁻ x in Ico (0 : ℝ) 1, referenceState p s x) + transferPenalty D c s h := by
  unfold envelopeState transferPenalty
  rw [lintegral_add_right _ measurable_const,
    lintegral_add_right _ (measurable_const.indicator (measurable_bad_cut _)),
    lintegral_add_right _ (measurable_const.indicator (measurable_bad_guard _)),
    lintegral_add_right _ measurable_const, lintegral_indicator_const (measurable_bad_cut _),
    lintegral_indicator_const (measurable_bad_guard _)]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
    ENNReal.ofReal_one, mul_one]
  simp only [← add_assoc]
  gcongr
  · exact guard_mass h hh
  · exact cut_mass c

theorem integrated_transfer (p : BlockCode) (D c s h : ℝ) (n : ℕ) (hn : 1 ≤ s*n)
    (hc : 0 ≤ c) (hs : 0 < s) (hD : 0 ≤ D) (hh : 0 < h) (hsmall : 10*h < 1) :
    wrapNormalizedRisk (smallLastCode p D c s) (1/2) c s ≤
      ENNReal.ofReal s * blockLoss p n + transferPenalty D c s h ∧
    wrapNormalizedRisk (halfLastCode p D c s h) c (1/2) s ≤
      ENNReal.ofReal s * blockLoss p n + transferPenalty D c s h := by
  have common := (envelope_source_integral p D c s h hh.le).trans
    (add_le_add (reference_upper p s hs n hn) le_rfl)
  have bound (q : BlockCode) (a b : ℝ)
      (H : ∀ x ∈ Ico (0 : ℝ) 1, ∀ g, wrapLossAt q a b s x g ≤
        ENNReal.ofReal (transferEnvelope p D c s h x g.1 g.2)) :
      wrapNormalizedRisk q a b s ≤ ENNReal.ofReal s * blockLoss p n + transferPenalty D c s h := by
    apply le_trans _ common
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    rw [← envelope_noise_integral]
    apply lintegral_mono
    intro g
    exact (H x hx g).trans_eq (envelope_density_eq p D c s h x g hs)
  exact ⟨bound _ _ _ (fun x hx g ↦ ENNReal.ofReal_le_ofReal
    (both_transfer_bound p D c s h x g.1 g.2 hx hc hs hD hh hsmall).1),
    bound _ _ _ (fun x hx g ↦ ENNReal.ofReal_le_ofReal
    (both_transfer_bound p D c s h x g.1 g.2 hx hc hs hD hh hsmall).2)⟩

theorem optimal_transfer (D c s h : ℝ) (n : ℕ) (hn : 1 ≤ s*n)
    (hc : 0 ≤ c) (hs : 0 < s) (hD : 0 ≤ D) (hh : 0 < h) (hsmall : 10*h < 1) :
    optimalWrapRisk (1/2) c s ≤ ENNReal.ofReal s * optimalBlockLoss n + transferPenalty D c s h ∧
    optimalWrapRisk c (1/2) s ≤ ENNReal.ofReal s * optimalBlockLoss n + transferPenalty D c s h := by
  have hh₀ : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  simp only [optimalBlockLoss, ENNReal.mul_iInf_of_ne hh₀ ENNReal.ofReal_ne_top,
    ENNReal.iInf_add]
  constructor
  · refine le_iInf fun p ↦ ?_
    exact (iInf_le (fun q ↦ wrapNormalizedRisk q (1/2) c s) (smallLastCode p D c s)).trans
      (integrated_transfer p D c s h n hn hc hs hD hh hsmall).1
  · refine le_iInf fun p ↦ ?_
    exact (iInf_le (fun q ↦ wrapNormalizedRisk q c (1/2) s) (halfLastCode p D c s h)).trans
      (integrated_transfer p D c s h n hn hc hs hD hh hsmall).2

def coveringCells (s : ℝ) : ℕ := 2*(completeCells s+2)

theorem covering_cells_atTop : Tendsto coveringCells (𝓝[>] 0) atTop :=
  tendsto_atTop_mono (fun s ↦ show completeCells s ≤ 2*(completeCells s+2) by omega)
    complete_cells_atTop

theorem covering_cells_mass : Tendsto (fun s : ℝ ↦ s*(coveringCells s)) (𝓝[>] 0) (𝓝 1) := by
  have h₀ : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := ((tendsto_const_nhds (x := (2:ℝ))).mul complete_cells_mass).add
    ((tendsto_const_nhds (x := (4:ℝ))).mul h₀)
  convert h using 1
  · funext s
    simp only [coveringCells, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    ring
  · norm_num

theorem covering_cells_cover {s : ℝ} (hs : 0 < s) (hsmall : s < 1/2) :
    1 ≤ s*(coveringCells s) := by
  have h₁ : 0 ≤ 1-s := by linarith
  have hp := mul_nonneg (mul_nonneg hs.le h₁) (show 0 ≤ 1+s by linarith)
  have hsc : s^3 ≤ s := by nlinarith
  have hb := (complete_cells_bounds s hs (by linarith)).1
  simp only [coveringCells, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  nlinarith

theorem covering_block_limit :
    Tendsto (fun s : ℝ ↦ ENNReal.ofReal s * optimalBlockLoss (coveringCells s))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal blockConstant)) := by
  have h := covering_cells_mass.mul (block_limit.comp covering_cells_atTop)
  have h' : Tendsto (fun s : ℝ ↦ s*(optimalBlockLoss (coveringCells s)).toReal)
      (𝓝[>] 0) (𝓝 blockConstant) := by
    simp only [one_mul] at h
    refine h.congr' ?_
    filter_upwards [covering_cells_atTop.eventually (eventually_ne_atTop 0)] with s hk
    have hk' : (coveringCells s : ℝ) ≠ 0 := by exact_mod_cast hk
    dsimp only [Function.comp_apply]
    field_simp
  refine ((ENNReal.continuous_ofReal.tendsto _).comp h').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change ENNReal.ofReal (s*_) = _
  rw [ENNReal.ofReal_mul (show 0 ≤ s from (show 0<s from hs).le),
    ENNReal.ofReal_toReal (optimal_block_finite _)]

theorem fixed_transfer_limit (D h : ℝ) (hh : 0 < h) :
    Tendsto (fun s : ℝ ↦ ENNReal.ofReal s * optimalBlockLoss (coveringCells s) +
      transferPenalty D (s^3) s h) (𝓝[>] 0) (𝓝 (ENNReal.ofReal blockConstant +
      (clipPenalty D + guardMoment D * ENNReal.ofReal (10*h)))) := by
  have h₀ : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hcut : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (1/s^2) * ENNReal.ofReal (s^3))
      (𝓝[>] 0) (𝓝 0) := by
    have h' := (ENNReal.continuous_ofReal.tendsto 0).comp h₀
    rw [ENNReal.ofReal_zero] at h'
    refine h'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    change ENNReal.ofReal s = _
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hn : s ≠ 0 := (show 0 < s from hs).ne'
    field_simp
  have hp := ((tendsto_const_nhds (x := clipPenalty D + guardMoment D * ENNReal.ofReal (10*h))).add
    hcut).add (noisePenalty_limit hh)
  simpa only [transferPenalty, add_zero] using covering_block_limit.add hp

/-- Every level above the unwrapped block constant is attainable in both
wrap orders. D can be fixed first, then the guard width h, then s. -/
theorem original_asymptotic_upper (b : ℝ≥0∞) (hb : ENNReal.ofReal blockConstant < b) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), optimalWrapRisk (s^3) (1/2) s < b ∧
      optimalWrapRisk (1/2) (s^3) s < b := by
  let C := ENNReal.ofReal blockConstant
  have hclip : Tendsto (fun D ↦ C + clipPenalty D) atTop (𝓝 C) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := C)).add clipPenalty_limit
  obtain ⟨D, hD, hDb⟩ := ((eventually_ge_atTop (0:ℝ)).and (hclip.eventually_lt_const hb)).exists
  have h₀ : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hguard : Tendsto (fun t : ℝ ↦ guardMoment D * ENNReal.ofReal (10*t)) (𝓝[>] 0) (𝓝 0) := by
    have hr := (ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_const_nhds (x := (10:ℝ))).mul h₀)
    simpa only [mul_zero, ENNReal.ofReal_zero, Function.comp_def] using
      ((ENNReal.continuous_const_mul (guardMoment_ne_top D)).tendsto _).comp hr
  have hlim : Tendsto (fun t : ℝ ↦ C + (clipPenalty D + guardMoment D * ENNReal.ofReal (10*t)))
      (𝓝[>] 0) (𝓝 (C+clipPenalty D)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := C)).add
      ((tendsto_const_nhds (x := clipPenalty D)).add hguard)
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ 10*t < 1 := by
    filter_upwards [self_mem_nhdsWithin, h₀.eventually_lt_const (by norm_num : (0:ℝ)<1/10)]
      with t ht hq
    exact ⟨ht, by linarith⟩
  obtain ⟨h, ⟨hh,hsmall⟩, hhb⟩ := (small.and (hlim.eventually_lt_const hDb)).exists
  filter_upwards [self_mem_nhdsWithin, h₀.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    (fixed_transfer_limit D h hh).eventually_lt_const hhb] with s hs hs₁ hbound
  have hs' : 0 < s := hs
  have h := optimal_transfer D (s^3) s h (coveringCells s) (covering_cells_cover hs' hs₁)
    (by positivity) hs' hD hh hsmall
  exact ⟨h.2.trans_lt hbound,h.1.trans_lt hbound⟩

/-- Matching uniform Bayes risk asymptotics for the original two orders.
The common constant is the unwrapped Fekete value over all one-bit codes. -/
theorem original_wrap_limit :
    Tendsto (fun s : ℝ ↦ optimalWrapRisk (s^3) (1/2) s) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal blockConstant)) ∧
    Tendsto (fun s : ℝ ↦ optimalWrapRisk (1/2) (s^3) s) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal blockConstant)) := by
  have lower (a : ℝ≥0∞) (ha : a < ENNReal.ofReal blockConstant) :
      ∀ᶠ s in 𝓝[>] (0 : ℝ), a < optimalWrapRisk (s^3) (1/2) s ∧
        a < optimalWrapRisk (1/2) (s^3) s := by
    obtain ⟨z, hz, hz'⟩ := exists_between ha
    have hn : z ≠ ∞ := ne_top_of_lt hz'
    have qlt : z.toReal < blockConstant := by
      rwa [← ENNReal.ofReal_toReal hn, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg] at hz'
    filter_upwards [original_asymptotic_converse z.toReal qlt] with s hs
    rw [ENNReal.ofReal_toReal hn] at hs
    exact ⟨hz.trans_le hs.1,hz.trans_le hs.2⟩
  exact ⟨tendsto_order.mpr ⟨fun a ha ↦ (lower a ha).mono fun _ h ↦ h.1,
    fun b hb ↦ (original_asymptotic_upper b hb).mono fun _ h ↦ h.1⟩,
    tendsto_order.mpr ⟨fun a ha ↦ (lower a ha).mono fun _ h ↦ h.2,
    fun b hb ↦ (original_asymptotic_upper b hb).mono fun _ h ↦ h.2⟩⟩

#print axioms reference_cell
#print axioms reference_upper
#print axioms measurable_bad_guard
#print axioms measurable_bad_cut
#print axioms measurable_bad_noise
#print axioms guard_mass
#print axioms cut_mass
#print axioms envelope_density_eq
#print axioms envelope_noise_integral
#print axioms envelope_source_integral
#print axioms integrated_transfer
#print axioms optimal_transfer
#print axioms covering_cells_atTop
#print axioms covering_cells_mass
#print axioms covering_cells_cover
#print axioms covering_block_limit
#print axioms fixed_transfer_limit
#print axioms original_asymptotic_upper
#print axioms original_wrap_limit
end M5.ModuloExact
