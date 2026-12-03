module
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact squared risk and perturbation probabilities for a threshold ADC on
one Gaussian observation. The threshold list may include repetitions and
need not be sorted. All real inputs, including the two tails, are decoded. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal
namespace M6.GaussianBins
noncomputable section

/-- Number of weak threshold comparisons returning true. -/
def rank : List ℝ → ℝ → ℕ
  | [], _ => 0
  | t :: ts, x => (if t ≤ x then 1 else 0) + rank ts x

theorem rank_le_length (ts : List ℝ) (x : ℝ) : rank ts x ≤ ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [rank, List.length_cons]; split <;> omega

theorem measurable_rank (ts : List ℝ) : Measurable (rank ts) := by
  induction ts with
  | nil => exact measurable_const
  | cons t ts ih =>
    exact (Measurable.ite (p := fun x : ℝ => t ≤ x) measurableSet_Ici
      (measurable_const (a := (1:ℕ))) (measurable_const (a := (0:ℕ)))).add ih

def bin (ts : List ℝ) (x : ℝ) : Fin (ts.length+1) := ⟨rank ts x, Nat.lt_succ_of_le (rank_le_length ts x)⟩

private theorem measurable_fiber (ts : List ℝ) (i : Fin (ts.length+1)) :
    MeasurableSet {x | bin ts x = i} := by
  have he : {x | bin ts x = i} = (rank ts) ⁻¹' {i.val} := by
    ext x
    exact Fin.ext_iff
  rw [he]
  exact measurable_rank ts (measurableSet_singleton _)

/-- For any constant-output lookup table, the exact conditional Gaussian risk
is the weighted sum over its bins. Zero variance is included. -/
theorem gaussian_mse_eq_sum (ts : List ℝ) (out : Fin (ts.length+1) → ℝ)
    (target μ : ℝ) (v : ℝ≥0) :
    (∫ x, (out (bin ts x)-target)^2 ∂gaussianReal μ v) =
      ∑ i, (gaussianReal μ v).real {x | bin ts x = i} * (out i-target)^2 := by
  classical
  let part (i : Fin (ts.length+1)) : ℝ → ℝ :=
    {x | bin ts x = i}.indicator (fun _ => (out i-target)^2)
  have hf (i) : Integrable (part i) (gaussianReal μ v) :=
    (integrable_const _).indicator (measurable_fiber ts i)
  calc
    _ = ∫ x, ∑ i, part i x ∂gaussianReal μ v := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      simp [part, Set.indicator_apply]
    _ = ∑ i, ∫ x, part i x ∂gaussianReal μ v := integral_finsetSum _ (fun i _ => hf i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact (integral_indicator_const _ (measurable_fiber ts i)).trans (smul_eq_mul ..)

/-- Each probability in the risk sum is an ordinary Lebesgue integral of the
Gaussian density when the variance is positive. -/
theorem gaussian_mass_eq_pdf (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (s : Set ℝ) :
    (gaussianReal μ v).real s = ∫ x in s, gaussianPDFReal μ v x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral μ hv,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg μ v))]

def bands (d : ℝ) : List ℝ → Set ℝ
  | [] => ∅
  | t :: ts => Set.Icc (t-d) (t+d) ∪ bands d ts

/-- A perturbation changes a bin only near one of the comparator cuts. -/
theorem bin_eq_off_bands (ts : List ℝ) {x y d : ℝ} (h : |y-x| ≤ d)
    (hout : x ∉ bands d ts) : bin ts x = bin ts y := by
  apply Fin.ext
  change rank ts x = rank ts y
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have hcut : x ∉ Set.Icc (t-d) (t+d) := fun hx => hout (Or.inl hx)
    have hrest : x ∉ bands d ts := fun hx => hout (Or.inr hx)
    have hxy := abs_le.mp h
    have hc : t ≤ x ↔ t ≤ y := by
      constructor
      · intro htx
        by_contra! hty
        exact hcut ⟨by linarith [abs_nonneg (y-x)], by linarith⟩
      · intro hty
        by_contra! htx
        exact hcut ⟨by linarith, by linarith [abs_nonneg (y-x)]⟩
    simp only [rank, hc, ih hrest]

theorem pdf_le_peak (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal μ v x ≤ (Real.sqrt (2*Real.pi*v))⁻¹ := by
  rw [gaussianPDFReal]
  have he : Real.exp (-(x-μ)^2/(2*v)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  simpa only [mul_one] using mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (Real.sqrt_nonneg _))

theorem gaussian_band_mass_le (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t d : ℝ) (hd : 0 ≤ d) :
    (gaussianReal μ v).real (Set.Icc (t-d) (t+d)) ≤ (2*d) * (Real.sqrt (2*Real.pi*v))⁻¹ := by
  rw [gaussian_mass_eq_pdf μ hv]
  let peak := (Real.sqrt (2*Real.pi*v))⁻¹
  calc
    _ ≤ ∫ _ in Set.Icc (t-d) (t+d), peak := by
      apply setIntegral_mono_on (integrable_gaussianPDFReal μ v).integrableOn
        (integrableOn_const (measure_Icc_lt_top.ne)) measurableSet_Icc
      exact fun x _ => pdf_le_peak μ v x
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      dsimp [peak]
      ring

theorem gaussian_bands_mass_le (ts : List ℝ) (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (d : ℝ) (hd : 0 ≤ d) :
    (gaussianReal μ v).real (bands d ts) ≤ ts.length * ((2*d) * (Real.sqrt (2*Real.pi*v))⁻¹) := by
  induction ts with
  | nil => simp [bands]
  | cons t ts ih =>
    calc
      _ ≤ (gaussianReal μ v).real (Set.Icc (t-d) (t+d)) + (gaussianReal μ v).real (bands d ts) :=
        measureReal_union_le _ _
      _ ≤ _ := by
        push_cast [List.length_cons]
        linarith [gaussian_band_mass_le μ hv t d hd]

/-- Probability of any change in bin under an arbitrary bounded displacement
of the held Gaussian observation. It can depend on the observation itself. -/
theorem gaussian_bin_change_le (ts : List ℝ) (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (d : ℝ) (hd : 0 ≤ d) (read : ℝ → ℝ) (hread : ∀ x, |read x - x| ≤ d) :
    (gaussianReal μ v).real {x | bin ts x ≠ bin ts (read x)} ≤
      ts.length * ((2*d) * (Real.sqrt (2*Real.pi*v))⁻¹) := by
  apply le_trans _ (gaussian_bands_mass_le ts μ hv d hd)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  by_contra h
  exact hx (bin_eq_off_bands ts (hread x) h)

/-- For a slope rounded to within half a step, the mean shifts by at most
S·step/2 on |s|≤S. Bounded sample-and-hold error adds to that radius. -/
theorem quantized_slope_droop_change (ts : List ℝ) (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (a aq s S step δ : ℝ) (e : ℝ → ℝ) (hs : |s| ≤ S) (ha : |a-aq| ≤ step/2)
    (he : ∀ x, |e x| ≤ δ) :
    (gaussianReal μ v).real {x | bin ts x ≠ bin ts (x+(a-aq)*s+e x)} ≤
      ts.length * ((2*(step/2*S+δ)) * (Real.sqrt (2*Real.pi*v))⁻¹) := by
  have hstep := (abs_nonneg (a-aq)).trans ha
  have hS := (abs_nonneg s).trans hs
  have hδ := (abs_nonneg (e 0)).trans (he 0)
  apply gaussian_bin_change_le ts μ hv (step/2*S+δ) (add_nonneg (mul_nonneg hstep hS) hδ)
  intro x
  rw [show x+(a-aq)*s+e x-x = (a-aq)*s+e x by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add (mul_le_mul ha hs (abs_nonneg _) hstep) (he x)

private theorem measurableSet_bands (ts : List ℝ) (d : ℝ) : MeasurableSet (bands d ts) := by
  induction ts with
  | nil => exact MeasurableSet.empty
  | cons t ts ih => exact measurableSet_Icc.union ih

private theorem integrable_read_loss (ts : List ℝ) (out : Fin (ts.length+1) → ℝ)
    (z : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] (read : ℝ → ℝ) (hm : Measurable read) :
    Integrable (fun x => (out (bin ts (read x))-z)^2) ν := by
  classical
  let part (i : Fin (ts.length+1)) := (read ⁻¹' {y | bin ts y = i}).indicator
    (fun _ => (out i-z)^2)
  have he : (fun x => (out (bin ts (read x))-z)^2) = fun x => ∑ i, part i x := by
    funext x
    simp [part, Set.indicator_apply]
  rw [he]
  exact integrable_finsetSum _ fun i _ => (integrable_const _).indicator (hm (measurable_fiber ts i))

/-- A bounded change to each held input changes the Gaussian squared risk by
at most the loss ceiling times the total Gaussian mass near cuts. The
explicit upper bound is uniform in the Gaussian mean. -/
theorem gaussian_mse_perturbation (ts : List ℝ) (out : Fin (ts.length+1) → ℝ)
    (z μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (d : ℝ) (hd : 0 ≤ d)
    (read : ℝ → ℝ) (hm : Measurable read) (hread : ∀ x, |read x-x| ≤ d)
    (L : ℝ) (hL : 0 ≤ L) (hbound : ∀ i, (out i-z)^2 ≤ L) :
    (∫ x, (out (bin ts (read x))-z)^2 ∂gaussianReal μ v) ≤
      (∫ x, (out (bin ts x)-z)^2 ∂gaussianReal μ v) +
      (ts.length * ((2*d) * (Real.sqrt (2*Real.pi*v))⁻¹)) * L := by
  classical
  let ν := gaussianReal μ v
  let loss (x : ℝ) := (out (bin ts x)-z)^2
  let extra := (bands d ts).indicator (fun _ : ℝ => L)
  have hbase : Integrable loss ν := integrable_read_loss ts out z ν id measurable_id
  have hpert : Integrable (fun x => loss (read x)) ν := integrable_read_loss ts out z ν read hm
  have hextra : Integrable extra ν := (integrable_const _).indicator (measurableSet_bands ts d)
  have hpt (x : ℝ) : loss (read x) ≤ loss x + extra x := by
    by_cases hx : x ∈ bands d ts
    · rw [show extra x = L from indicator_of_mem hx _]
      exact (hbound _).trans (le_add_of_nonneg_left (sq_nonneg _))
    · rw [show extra x = 0 from indicator_of_notMem hx _, add_zero]
      dsimp [loss]
      rw [bin_eq_off_bands ts (hread x) hx]
  have hi := integral_mono hpert (hbase.add hextra) hpt
  change (∫ x, loss (read x) ∂ν) ≤ ∫ x, loss x + extra x ∂ν at hi
  rw [integral_add hbase hextra] at hi
  have hband : (∫ x, extra x ∂ν) = ν.real (bands d ts)*L :=
    (integral_indicator_const L (measurableSet_bands ts d)).trans (smul_eq_mul ..)
  rw [hband] at hi
  exact hi.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (gaussian_bands_mass_le ts μ hv d hd) hL))

#print axioms gaussian_mse_eq_sum
#print axioms gaussian_mass_eq_pdf
#print axioms bin_eq_off_bands
#print axioms gaussian_bin_change_le
#print axioms quantized_slope_droop_change
#print axioms gaussian_mse_perturbation
end
end M6.GaussianBins
