import ParallelADC
import RomAndSlope
import GaussianBins
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! The same pre-query message answers the two Gaussian experiments. The two
endpoint risks use the same noise draw in this coupling, which preserves each
endpoint's marginal. Freezing that draw reduces the analytic input to a
deterministic two-ridge tube estimate on source space. -/
namespace M6.GaussianRisk
open MeasureTheory ProbabilityTheory Set ParallelADC
open scoped NNReal ENNReal BigOperators
noncomputable section

abbrev Source := ℝ × ℝ × ℝ

def target (t : Bool) (p : Source) : ℝ :=
  if t then p.2.2 - (p.2.1 + Real.exp p.2.1) else p.2.2

def residual (a : Bool → ℝ) (g : Bool → ℝ → ℝ) (t : Bool) (z : ℝ × Source) : ℝ :=
  g t (z.2.1-a t*z.2.2.1+z.1) - target t z.2

def tube (a : Bool → ℝ) (g : Bool → ℝ → ℝ) (e : ℝ) : Set (ℝ × Source) :=
  {z | |residual a g false z| ≤ e ∧ |residual a g true z| ≤ e}

/-- A step table is represented by its actual threshold list, including zero cuts. -/
def Step (J : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ (ts : List ℝ) (_ : ts.length < J) (label : ℕ → ℝ),
    ∀ x, f x = label (GaussianBins.rank ts x)

private theorem count_rank (ts : List ℝ) (x : ℝ) :
    ts.countP (fun c => decide (c ≤ x)) = GaussianBins.rank ts x := by
  induction ts with
  | nil => rfl
  | cons c ts ih =>
    by_cases h : c ≤ x <;> simp [GaussianBins.rank, h, ih, Nat.add_comm]

theorem reader_step {k s R : ℕ} (m : Reader k (2^s) ℝ ℝ) (T : ℕ) (bank : List ℝ)
    (words : bank.length ≤ R) (covers : ∀ c ∈ cuts m T, c ∈ bank) :
    Step (min (capacity k s T) (R+1)) (fun x => read m x T) := by
  obtain ⟨ts,short,out,_,eq⟩ := bankFactorization m T bank words covers
  let J := min (capacity k s T) (R+1)
  refine ⟨ts,short,fun n => if h : n < J then out ⟨n,h⟩ else 0,fun x => ?_⟩
  have h : GaussianBins.rank ts x < J := (GaussianBins.rank_le_length ts x).trans_lt short
  change ParallelADC.read m x T = (if hn : GaussianBins.rank ts x < J then out ⟨_,hn⟩ else 0)
  rw [eq, dite_eq_left h]
  congr 1
  apply Fin.ext
  exact count_rank ts x

theorem Step.measurable {J : ℕ} {f : ℝ → ℝ} (h : Step J f) : Measurable f := by
  obtain ⟨ts,_,label,eq⟩ := h
  rw [funext eq]
  exact (measurable_of_countable label).comp (GaussianBins.measurable_rank ts)

theorem measurable_tube {a : Bool → ℝ} {g : Bool → ℝ → ℝ}
    (hg : ∀ t, Measurable (g t)) (e : ℝ) : MeasurableSet (tube a g e) := by
  have ht (t : Bool) : Measurable (target t) := by
    cases t
    · exact measurable_snd.comp measurable_snd
    · exact (measurable_snd.comp measurable_snd).sub
        ((measurable_fst.comp measurable_snd).add (Real.measurable_exp.comp (measurable_fst.comp measurable_snd)))
  have h (t : Bool) : Measurable (residual a g t) := by
    unfold residual
    exact ((hg t).comp (by fun_prop)).sub ((ht t).comp measurable_snd)
  exact (measurableSet_le (h false).norm measurable_const).inter
    (measurableSet_le (h true).norm measurable_const)

/-- A deterministic geometric inequality. It quantifies over one fixed pair of
step functions and source points only. The offset is frozen before integration. -/
def FrozenBound (src : Measure Source) (A e : ℝ) (J : ℕ) (B : ℝ) : Prop :=
  ∀ (a : Bool → ℝ) (g : Bool → ℝ → ℝ), (∀ t, |a t| ≤ A) → (∀ t, Step J (g t)) →
    ∀ h : ℝ, src.real (Prod.mk h ⁻¹' tube a g e) ≤ B

/-- Pointwise union bound and Markov's inequality for both endpoint risks.
The source-dependent encoder is shared across questions. -/
theorem collision_mass {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {N : ℕ} (encode : X → Fin N) (e : Fin N → Bool → X → ℝ) {r : ℝ} (hr : 0 < r)
    (hi : ∀ t, Integrable (fun x => (e (encode x) t x)^2) μ)
    (risk : ∀ t, (∫ x, (e (encode x) t x)^2 ∂μ) ≤ r^2) :
    1/2 ≤ ∑ m, μ.real {x | |e m false x| ≤ 2*r ∧ |e m true x| ≤ 2*r} := by
  let loss := fun x => (e (encode x) false x)^2 + (e (encode x) true x)^2
  let bad := {x | 4*r^2 ≤ loss x}
  let good := fun m => {x | |e m false x| ≤ 2*r ∧ |e m true x| ≤ 2*r}
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := loss)
    (Filter.Eventually.of_forall (fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)))
    ((hi false).add (hi true)) (4*r^2)
  change 4*r^2*μ.real bad ≤ ∫ x, (e (encode x) false x)^2 + (e (encode x) true x)^2 ∂μ at hmark
  rw [integral_add (hi false) (hi true)] at hmark
  have hbad : μ.real bad ≤ 1/2 := by
    by_contra! h
    have hp := mul_pos (by positivity : 0 < 4*r^2) (sub_pos.mpr h)
    nlinarith [risk false, risk true]
  have cover : (univ : Set X) ⊆ bad ∪ ⋃ m, good m := by
    intro x _
    by_cases h : x ∈ bad
    · exact Or.inl h
    · apply Or.inr
      apply mem_iUnion.mpr
      refine ⟨encode x,?_⟩
      change ¬ 4*r^2 ≤ (e (encode x) false x)^2 + (e (encode x) true x)^2 at h
      have h0 : (e (encode x) false x)^2 < (2*r)^2 := by nlinarith [sq_nonneg (e (encode x) true x)]
      have h1 : (e (encode x) true x)^2 < (2*r)^2 := by nlinarith [sq_nonneg (e (encode x) false x)]
      exact ⟨(abs_lt_of_sq_lt_sq h0 (by positivity)).le, (abs_lt_of_sq_lt_sq h1 (by positivity)).le⟩
  have hsum := (measureReal_mono (μ := μ) cover).trans (measureReal_union_le bad (⋃ m, good m))
  rw [show μ.real univ = 1 by simp [measureReal_def]] at hsum
  have hrest := measureReal_iUnion_fintype_le (μ := μ) good
  change 1/2 ≤ ∑ m, μ.real (good m)
  linarith

/-- From fixed-noise source tubes to joint Gaussian probabilities. -/
theorem joint_bound (src : Measure Source) [IsProbabilityMeasure src] (variance : ℝ≥0)
    (S : Set (ℝ × Source)) (hS : MeasurableSet S) {B : ℝ} (hB : 0 ≤ B)
    (per : ∀ h : ℝ, src.real (Prod.mk h ⁻¹' S) ≤ B) :
    ((gaussianReal 0 variance).prod src).real S ≤ B := by
  have h : (gaussianReal 0 variance).prod src S ≤ ENNReal.ofReal B := by
    rw [Measure.prod_apply hS]
    calc
      _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal B ∂gaussianReal 0 variance := by
        apply lintegral_mono
        intro z
        change src (Prod.mk z ⁻¹' S) ≤ ENNReal.ofReal B
        rw [← ofReal_measureReal (μ := src)]
        exact ENNReal.ofReal_le_ofReal (per z)
      _ = _ := by simp
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa [measureReal_def, ENNReal.toReal_ofReal hB] using h'

/-- Actual Gaussian endpoint risks, source-only cache, quantized physical slopes
and a finite ROM. B is a bound on a *single* unconditional source tube. -/
theorem gaussian_adc_lower {k s T R N wa : ℕ} (src : Measure Source) [IsProbabilityMeasure src]
    (A : ℝ) (hA : 0 ≤ A) (code : Fin N → Bool → Fin (2^wa))
    (dec : Fin N → Bool → Reader k (2^s) ℝ ℝ) (bank : List ℝ) (words : bank.length ≤ R)
    (covers : ∀ m t c, c ∈ cuts (dec m t) T → c ∈ bank) (encode : Source → Fin N)
    (r : ℝ≥0) (hr : 0 < (r:ℝ)) (B : ℝ) (hB : 0 ≤ B)
    (geo : FrozenBound src A (2*r) (min (capacity k s T) (R+1)) B) :
    let μ := (gaussianReal 0 r).prod src
    let err := fun m => residual (fun t => RomAndSlope.slope wa A (code m t))
                                 (fun t x => read (dec m t) x T)
    (∀ t, Integrable (fun z => (err (encode z.2) t z)^2) μ) →
    (∀ t, (∫ z, (err (encode z.2) t z)^2 ∂μ) ≤ (r:ℝ)^2) →
    1/2 ≤ (N:ℝ)*B := by
  intro μ err hi risk
  have hc := collision_mass μ (fun z => encode z.2) err hr hi risk
  have single (m : Fin N) : μ.real {z | |err m false z| ≤ 2*r ∧ |err m true z| ≤ 2*r} ≤ B := by
    let a := fun t => RomAndSlope.slope wa A (code m t)
    let g := fun t x => read (dec m t) x T
    have step (t) := reader_step (dec m t) T bank words (covers m t)
    exact joint_bound src r (tube a g (2*r)) (measurable_tube (fun t => (step t).measurable) _)
      hB (geo a g (fun t => RomAndSlope.slope_bounded wa hA (code m t)) step)
  exact hc.trans (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun m _ => single m))

#print axioms reader_step
#print axioms collision_mass
#print axioms gaussian_adc_lower
end
end M6.GaussianRisk

