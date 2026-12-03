module
public import GaussianBins
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-! Translation energy of bounded, constant-output steps on the real line.
Repeated thresholds are allowed. Both tails of the step function may be nonzero. -/
@[expose] public section
namespace M6.StepFourier
open MeasureTheory FourierTransform Set
open scoped ComplexInnerProductSpace
noncomputable section

private def cover (d : ℝ) : List ℝ → ℝ → ℝ
  | [] => fun _ => 0
  | t :: ts => fun x => (Icc (t-d) (t+d)).indicator (fun _ => (1:ℝ)) x + cover d ts x

private theorem cover_nonneg (d : ℝ) (ts : List ℝ) (x : ℝ) : 0 ≤ cover d ts x := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    exact add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) ih

private theorem one_le_cover (d : ℝ) (ts : List ℝ) (x : ℝ) (hx : x ∈ GaussianBins.bands d ts) :
    1 ≤ cover d ts x := by
  induction ts with
  | nil => simp [GaussianBins.bands] at hx
  | cons t ts ih =>
    change 1 ≤ (Icc (t-d) (t+d)).indicator _ x + cover d ts x
    simp only [GaussianBins.bands, Set.mem_union] at hx
    rcases hx with first | later
    · rw [Set.indicator_of_mem first]
      linarith [cover_nonneg d ts x]
    · exact (ih later).trans (le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => zero_le_one) x))

private theorem cover_integrable (d : ℝ) (ts : List ℝ) : Integrable (cover d ts) := by
  induction ts with
  | nil => exact integrable_zero _ _ _
  | cons t ts ih =>
    exact ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (measure_Icc_lt_top.ne))).add ih

private theorem integral_cover (d : ℝ) (hd : 0 ≤ d) (ts : List ℝ) :
    (∫ x, cover d ts x) = ts.length * (2*d) := by
  induction ts with
  | nil => simp [cover]
  | cons t ts ih =>
    simp only [cover]
    rw [integral_add ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (measure_Icc_lt_top.ne))) (cover_integrable d ts),
      integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), ih]
    push_cast [List.length_cons]
    simp only [smul_eq_mul, mul_one]
    ring

def increment (f : ℝ → ℂ) (h x : ℝ) : ℂ := f (x+h) - f x

/-- Each jump can affect only a band of width 2|h|, and each squared difference
is at most four. This estimate includes the two unbounded terminal cells. -/
private theorem translation_energy_of_stable (ts : List ℝ) (f : ℝ → ℂ)
    (bounded : ∀ i, ‖f i‖ ≤ 1) (h : ℝ)
    (stable : ∀ x, x ∉ GaussianBins.bands |h| ts → f (x+h) = f x) :
    (∫ x, ‖increment f h x‖^2) ≤ 8*ts.length*|h| := by
  calc
    _ ≤ ∫ x, 4 * cover |h| ts x := by
      apply integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
        ((cover_integrable |h| ts).const_mul 4)
      apply ae_of_all
      intro x
      by_cases hx : x ∈ GaussianBins.bands |h| ts
      · have hs := one_le_cover |h| ts x hx
        have hb := (norm_sub_le (f (x+h)) (f x)).trans
          (add_le_add (bounded _) (bounded _))
        dsimp only [increment]
        nlinarith [norm_nonneg (f (x+h) - f x)]
      · simp only [increment, stable x hx, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        exact mul_nonneg (by norm_num) (cover_nonneg _ _ _)
    _ = _ := by rw [integral_const_mul, integral_cover _ (abs_nonneg _)]; ring

theorem translation_energy (ts : List ℝ) (out : Fin (ts.length+1) → ℂ)
    (bounded : ∀ i, ‖out i‖ ≤ 1) (h : ℝ) :
    (∫ x, ‖increment (fun y => out (GaussianBins.bin ts y)) h x‖^2) ≤ 8*ts.length*|h| := by
  apply translation_energy_of_stable ts _ (fun _ => bounded _)
  intro x hx
  exact congrArg out (GaussianBins.bin_eq_off_bands ts (x := x) (y := x+h) (by simp) hx).symm

/-- The ordinary Lebesgue-integral Fourier transform of a translated difference. -/
theorem fourier_increment {f : ℝ → ℂ} (hf : Integrable f) (h ξ : ℝ) :
    𝓕 (increment f h) ξ = ((Real.fourierChar (h*ξ) : ℂ)-1) * 𝓕 f ξ := by
  let g := f ∘ fun x : ℝ => x+h
  have hg : Integrable g := (measurePreserving_add_right volume h).integrable_comp_of_integrable hf
  have eq : 𝓕 (increment f h) ξ = 𝓕 g ξ - 𝓕 f ξ := by
    simp only [Real.fourier_eq]
    simp only [increment, smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).mpr hg)
      ((Real.fourierIntegral_convergent_iff ξ).mpr hf)
  rw [eq]
  have std (u : ℝ → ℂ) : 𝓕 u ξ = Fourier.fourierIntegral Real.fourierChar volume u ξ :=
    Real.fourier_real_eq u ξ
  rw [std g, std f]
  simp only [g, Fourier.fourierIntegral_comp_add_right, Circle.smul_def, smul_eq_mul]
  ring

/-- One Fourier shell. The upper endpoint is excluded so that dyadic shells partition a tail. -/
def shell (B : ℝ) : Set ℝ := {ξ | B ≤ |ξ| ∧ |ξ| < 2*B}

private theorem shell_measurable (B : ℝ) : MeasurableSet (shell B) :=
  (measurableSet_le measurable_const continuous_abs.measurable).inter
    (measurableSet_lt continuous_abs.measurable measurable_const)

private theorem shell_multiplier {B ξ : ℝ} (hB : 0 < B) (hξ : ξ ∈ shell B) :
    1 ≤ ‖(Real.fourierChar ((4*B)⁻¹ * ξ) : ℂ) - 1‖ := by
  obtain ⟨hl, hu⟩ := hξ
  let θ := 2*Real.pi*((4*B)⁻¹*ξ)
  have angle : |θ| = Real.pi * (|ξ| / B) / 2 := by
    simp only [θ, abs_mul, abs_inv, abs_of_pos hB, abs_of_pos Real.pi_pos,
      abs_of_pos (show (0:ℝ)<2 by norm_num), abs_of_pos (show (0:ℝ)<4 by norm_num)]
    ring
  have lo : 1 ≤ |ξ|/B := (one_le_div hB).mpr hl
  have hi : |ξ|/B < 2 := (div_lt_iff₀ hB).mpr hu
  have hc : Real.cos θ ≤ 0 := by
    rw [← Real.cos_abs, angle]
    apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> nlinarith [Real.pi_pos]
  have hr : (Real.fourierChar ((4*B)⁻¹*ξ) : ℂ).re ≤ 0 := by
    simpa only [Real.fourierChar_apply, Complex.exp_ofReal_mul_I_re, θ] using hc
  have bound := Complex.abs_re_le_norm ((Real.fourierChar ((4*B)⁻¹*ξ) : ℂ)-1)
  rw [Complex.sub_re, Complex.one_re, abs_of_nonpos (by linarith)] at bound
  linarith

/-- Integral-form Plancherel for the class of step functions and their increments. -/
def SquareLaw : Prop := ∀ {f : ℝ → ℂ} {b : ℝ}, Integrable f → Measurable f →
    (∀ x, ‖f x‖ ≤ b) → (∀ᵐ x, ContinuousAt f x) →
    Integrable (fun ξ => ‖𝓕 f ξ‖^2) ∧ ((∫ ξ, ‖𝓕 f ξ‖^2) = ∫ x, ‖f x‖^2)

/-- A shift of one quarter of the head wavelength controls an entire dyadic shell. -/
theorem shell_of_plancherel (law : SquareLaw) {f : ℝ → ℂ} (hf : Integrable f) (hm : Measurable f)
    (bounded : ∀ x, ‖f x‖ ≤ 1) (reg : ∀ᵐ x, ContinuousAt f x) (B : ℝ) (hB : 0 < B) :
    (∫ ξ in shell B, ‖𝓕 f ξ‖^2) ≤ ∫ x, ‖increment f (4*B)⁻¹ x‖^2 := by
  let h := (4*B)⁻¹
  let g := increment f h
  have mp := measurePreserving_add_right (volume : Measure ℝ) h
  have hg : Integrable g := (mp.integrable_comp_of_integrable hf).sub hf
  have hgm : Measurable g := (hm.comp (measurable_id.add_const h)).sub hm
  have hgb (x : ℝ) : ‖g x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [bounded (x+h), bounded x])
  have hgr : ∀ᵐ x, ContinuousAt g x := by
    filter_upwards [mp.quasiMeasurePreserving.tendsto_ae.eventually reg, reg] with x e₁ e₂
    exact (e₁.comp (f := fun z : ℝ => z+h) (continuousAt_id.add_const h)).sub e₂
  have fi := (law hf hm bounded reg).1
  have gi := (law hg hgm hgb hgr).1
  calc
    _ ≤ ∫ ξ in shell B, ‖𝓕 g ξ‖^2 := by
      apply setIntegral_mono_on fi.integrableOn gi.integrableOn (shell_measurable _)
      intro ξ hξ
      change ‖𝓕 f ξ‖^2 ≤ ‖𝓕 (increment f h) ξ‖^2
      rw [fourier_increment hf, norm_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) (shell_multiplier hB hξ)) 2
    _ ≤ ∫ ξ, ‖𝓕 g ξ‖^2 := setIntegral_le_integral gi (ae_of_all _ fun _ => sq_nonneg _)
    _ = _ := (law hg hgm hgb hgr).2

/-- Dyadic summation of ordinary Fourier energy. The constant C is the spatial
translation-energy coefficient, independent of the frequency cutoff. -/
theorem tail_of_plancherel (law : SquareLaw) {f : ℝ → ℂ} (hf : Integrable f) (hm : Measurable f)
    (bounded : ∀ x, ‖f x‖ ≤ 1) (reg : ∀ᵐ x, ContinuousAt f x)
    (B : ℝ) (hB : 0 < B) (C : ℝ)
    (increments : ∀ h > 0, (∫ x, ‖increment f h x‖^2) ≤ C*h) :
    (∫ ξ in {x : ℝ | B ≤ |x|}, ‖𝓕 f ξ‖^2) ≤ C/(2*B) := by
  let b (j : ℕ) := (2:ℝ)^j*B
  have bp (j : ℕ) : 0 < b j := mul_pos (by positivity) hB
  have bs (j : ℕ) : b (j+1) = 2*b j := by simp [b, pow_succ]; ring
  have bm : StrictMono b := strictMono_nat_of_lt_succ (fun j => by rw [bs]; linarith [bp j])
  have decomp : {x : ℝ | B ≤ |x|} = ⋃ j, shell (b j) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,lo,hi⟩ := exists_nat_pow_near ((one_le_div hB).mpr hx) (by norm_num : (1:ℝ) < 2)
      apply mem_iUnion.mpr
      refine ⟨n, (le_div_iff₀ hB).mp lo, ?_⟩
      rw [← bs]
      exact (div_lt_iff₀ hB).mp hi
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact (show B ≤ b n from (by simpa [b] using bm.monotone (Nat.zero_le n))).trans hn.1
  have ord {i j : ℕ} (hij : i < j) : Disjoint (shell (b i)) (shell (b j)) := by
    apply Set.disjoint_left.mpr
    intro x hi hj
    have gap := bm.monotone (show i+1 ≤ j by omega)
    rw [bs] at gap
    exact (not_lt_of_ge (gap.trans hj.1)) hi.2
  have sep : Pairwise (fun i j : ℕ => Disjoint (shell (b i)) (shell (b j))) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with lo | hi
    · exact ord lo
    · exact (ord hi).symm
  have hs := hasSum_integral_iUnion (μ := volume) (f := fun ξ => ‖𝓕 f ξ‖^2)
    (fun j => shell_measurable (b j)) sep (law hf hm bounded reg).1.integrableOn
  have ht := hasSum_geometric_two' (C/(2*B))
  rw [decomp, ← hs.tsum_eq, ← ht.tsum_eq]
  apply hs.summable.tsum_le_tsum _ ht.summable
  intro j
  calc
    _ ≤ ∫ x, ‖increment f (4*b j)⁻¹ x‖^2 := shell_of_plancherel law hf hm bounded reg _ (bp j)
    _ ≤ C*(4*b j)⁻¹ := increments _ (by positivity [bp j])
    _ = _ := by dsimp only [b]; ring

/-- A bounded compact step with J stored breakpoints has spectral energy at most
4J/B above B cycles per input unit. No separation between its thresholds is needed. -/
theorem step_tail_of_plancherel (law : SquareLaw) (ts : List ℝ) (out : Fin (ts.length+1) → ℂ)
    (bounded : ∀ i, ‖out i‖ ≤ 1) (B : ℝ) (hB : 0 < B)
    (hf : Integrable (fun x => out (GaussianBins.bin ts x)))
    (hm : Measurable (fun x => out (GaussianBins.bin ts x)))
    (reg : ∀ᵐ x, ContinuousAt (fun y => out (GaussianBins.bin ts y)) x) :
    (∫ ξ in {x : ℝ | B ≤ |x|}, ‖𝓕 (fun y => out (GaussianBins.bin ts y)) ξ‖^2) ≤
      4*ts.length/B := by
  calc
    _ ≤ (8*ts.length)/(2*B) := tail_of_plancherel law hf hm (fun _ => bounded _) reg B hB
      (8*ts.length) (fun h hh => by simpa only [abs_of_pos hh] using translation_energy ts out bounded h)
    _ = _ := by ring

/-- The compactly restricted phase functions used in the Fourier slice. -/
def windowStep (a b : ℝ) (ts : List ℝ) (label : ℕ → ℂ) : ℝ → ℂ :=
  (Icc a b).indicator (fun x => label (GaussianBins.rank ts x))

theorem measurable_windowStep (a b : ℝ) (ts : List ℝ) (label : ℕ → ℂ) :
    Measurable (windowStep a b ts label) :=
  ((measurable_of_countable label).comp (GaussianBins.measurable_rank ts)).indicator measurableSet_Icc

theorem bounded_windowStep (a b : ℝ) (ts : List ℝ) (label : ℕ → ℂ)
    (bd : ∀ n, ‖label n‖ ≤ 1) (x : ℝ) : ‖windowStep a b ts label x‖ ≤ 1 := by
  by_cases hx : x ∈ Icc a b <;> simp [windowStep, hx, bd]

theorem integrable_windowStep (a b : ℝ) (ts : List ℝ) (label : ℕ → ℂ)
    (bd : ∀ n, ‖label n‖ ≤ 1) : Integrable (windowStep a b ts label) := by
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  exact (integrableOn_const (C := (1:ℝ)) measure_Icc_lt_top.ne).mono'
    (((measurable_of_countable label).comp (GaussianBins.measurable_rank ts)).aestronglyMeasurable)
    (ae_of_all _ fun _ => bd _)

private theorem window_stable (a b : ℝ) (ts : List ℝ) (label : ℕ → ℂ) (x y : ℝ)
    (outside : x ∉ GaussianBins.bands |y-x| (a::b::ts)) :
    windowStep a b ts label y = windowStep a b ts label x := by
  simp only [GaussianBins.bands, mem_union, not_or] at outside
  obtain ⟨ha,hb,ht⟩ := outside
  have hd := abs_le.mp (le_refl |y-x|)
  have sign : y ∈ Icc a b ↔ x ∈ Icc a b := by
    simp only [mem_Icc] at *
    constructor
    · rintro ⟨lo,hi⟩
      constructor
      · by_contra! h; exact ha ⟨by linarith, by linarith [abs_nonneg (y-x)]⟩
      · by_contra! h; exact hb ⟨by linarith [abs_nonneg (y-x)], by linarith⟩
    · rintro ⟨lo,hi⟩
      constructor
      · by_contra! h; exact ha ⟨by linarith [abs_nonneg (y-x)], by linarith⟩
      · by_contra! h; exact hb ⟨by linarith, by linarith [abs_nonneg (y-x)]⟩
  have eq := congrArg Fin.val (GaussianBins.bin_eq_off_bands ts (x := x) (y := y) le_rfl ht)
  simp only [GaussianBins.bin] at eq
  simp only [windowStep, indicator_apply, sign, eq]

private theorem eventually_away (ts : List ℝ) {x : ℝ} (hx : x ∉ ts) :
    ∀ᶠ y in nhds x, x ∉ GaussianBins.bands |y-x| ts := by
  induction ts with
  | nil => simp [GaussianBins.bands]
  | cons t ts ih =>
    simp only [List.mem_cons, not_or] at hx
    have hp : 0 < |t-x| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hx.1))
    filter_upwards [Metric.ball_mem_nhds x hp, ih hx.2] with y hy he
    change |y-x| < |t-x| at hy
    simp only [GaussianBins.bands, Set.mem_union]
    rintro (hin | hin)
    · obtain ⟨hlo,hhi⟩ := hin
      exact (not_le_of_gt hy) (abs_le.mpr ⟨by linarith, by linarith⟩)
    · exact he hin

theorem regular_windowStep (a b : ℝ) (ts : List ℝ) (label : ℕ → ℂ) :
    ∀ᵐ x, ContinuousAt (windowStep a b ts label) x := by
  let all := a::b::ts
  filter_upwards [all.toFinset.finite_toSet.countable.ae_notMem (volume : Measure ℝ)] with x hx
  have away := eventually_away all (x := x) (by simpa using hx)
  apply (continuousAt_congr (g := fun _ => windowStep a b ts label x) ?_).mpr continuousAt_const
  filter_upwards [away] with y hy
  exact window_stable a b ts label x y hy

/-- The unrestricted complex phases may depend on the bin label and frequency.
The two domain endpoints cost one additional jump each. -/
theorem window_tail_of_plancherel (law : SquareLaw) (a b : ℝ) (ts : List ℝ) (label : ℕ → ℂ) (bd : ∀ n, ‖label n‖ ≤ 1)
    (B : ℝ) (hB : 0 < B) : (∫ ξ in {x : ℝ | B ≤ |x|}, ‖𝓕 (windowStep a b ts label) ξ‖^2) ≤
      4*(ts.length+2)/B := by
  let f := windowStep a b ts label
  have hinc (h : ℝ) (hp : 0 < h) : (∫ x, ‖increment f h x‖^2) ≤ 8*(ts.length+2)*h := by
    have hs := translation_energy_of_stable (a::b::ts) f (bounded_windowStep a b ts label bd) h
      (fun x hx => window_stable a b ts label x (x+h) (by simpa using hx))
    simp only [abs_of_pos hp, List.length_cons, Nat.cast_add, Nat.cast_one] at hs
    exact hs.trans_eq (by ring)
  calc
    _ ≤ (8*(ts.length+2))/(2*B) := tail_of_plancherel law (integrable_windowStep a b ts label bd)
      (measurable_windowStep a b ts label) (bounded_windowStep a b ts label bd)
      (regular_windowStep a b ts label) B hB _ hinc
    _ = _ := by ring

#print axioms translation_energy
#print axioms fourier_increment
#print axioms shell_of_plancherel
#print axioms tail_of_plancherel
#print axioms step_tail_of_plancherel
#print axioms regular_windowStep
#print axioms window_tail_of_plancherel
end
end M6.StepFourier
