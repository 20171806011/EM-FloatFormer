import Assembly
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Average

/-! Convert the pointwise supporting-line count into the global screen mass. -/
open MeasureTheory Set
open scoped BigOperators
namespace Dec02.Assembly

/-- Freeze a positive-probability source segment and a protocol seed. The
seed can avoid a separately specified null exceptional set for that segment. -/
theorem freeze_segment_seed {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {I : ℕ} (hI : 0 < I) (p budget : Fin I → ℝ)
    (cost : Fin I → Ω → ℝ) (exception : Fin I → Set Ω)
    (hp : ∀ i, 0 < p i) (hint : ∀ i, Integrable (cost i) ν)
    (null : ∀ i, ν (exception i) = 0)
    (total : (∑ i, p i * ∫ ω, cost i ω ∂ν) ≤ ∑ i, p i * budget i) :
    ∃ i ω, ω ∉ exception i ∧ cost i ω ≤ budget i := by
  have selected : ∃ i, (∫ ω, cost i ω ∂ν) ≤ budget i := by
    by_contra! large
    have nonempty : (Finset.univ : Finset (Fin I)).Nonempty := ⟨⟨0, hI⟩, Finset.mem_univ _⟩
    exact (Finset.sum_lt_sum_of_nonempty nonempty
      (fun i _ => mul_lt_mul_of_pos_left (large i) (hp i))).not_ge total
  obtain ⟨i, hi⟩ := selected
  obtain ⟨ω, outside, hs⟩ := exists_notMem_null_le_integral (hint i) (null i)
  exact ⟨i, ω, outside, hs.trans hi⟩

/-- After freezing the seed and source segment, the expected normalized risk
mass is at most one. Integrate the pointwise count of master queries passing
the triangular screen to obtain the average retained mass. -/
theorem triangle_screen_mass {P : ℕ} (μ : Measure State) [IsProbabilityMeasure μ]
    (E : Fin P → Set State) (meas : ∀ t, MeasurableSet (E t))
    (riskMass : State → ℝ) (hint : Integrable riskMass μ)
    (risk : (∫ x, riskMass x ∂μ) ≤ 1) {A b ℓ : ℝ}
    (hA : 0 ≤ A) (hb : b ≤ 1)
    (support : ∀ x,
      (P : ℝ) * (1 - A * (b * (1 + 2*ℓ) + (1-b) * riskMass x)) ≤
      ∑ t, (E t).indicator (fun _ => (1 : ℝ)) x) :
    (P : ℝ) * (1 - A * (1 + 2*b*ℓ)) ≤ ∑ t, μ.real (E t) := by
  let d : ℝ := P * (1 - A * b * (1 + 2*ℓ))
  let k : ℝ := P * A * (1-b)
  have hk : 0 ≤ k := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hA) (sub_nonneg.mpr hb)
  have point (x : State) :
      d - k * riskMass x ≤ ∑ t, (E t).indicator (fun _ => (1 : ℝ)) x := by
    calc
      _ = (P : ℝ) * (1 - A * (b * (1+2*ℓ) + (1-b) * riskMass x)) := by dsimp [d, k]; ring
      _ ≤ _ := support x
  have hInd (t : Fin P) : Integrable ((E t).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator (meas t)
  have ave := integral_mono ((integrable_const d).sub (hint.const_mul k))
    (integrable_finsetSum _ (fun t _ => hInd t)) point
  change (∫ x, d - k * riskMass x ∂μ) ≤ ∫ x, ∑ t, (E t).indicator (fun _ => (1 : ℝ)) x ∂μ at ave
  rw [integral_sub (integrable_const _) (hint.const_mul k), integral_const_mul k riskMass,
    integral_finsetSum _ (fun t _ => hInd t)] at ave
  simp only [integral_const, probReal_univ, one_smul] at ave
  have hI (t : Fin P) : (∫ x, (E t).indicator (fun _ => (1 : ℝ)) x ∂μ) = μ.real (E t) :=
    integral_indicator_one (meas t)
  simp_rw [hI] at ave
  calc
    _ = d - k := by dsimp [d, k]; ring
    _ ≤ d - k * (∫ x, riskMass x ∂μ) := by
      have bound := mul_le_mul_of_nonneg_left risk hk
      linarith
    _ ≤ _ := ave

/-- The per-state dyadic energy count can grow linearly with risk mass.
Its global first moment is still bounded uniformly in the number of levels. -/
theorem integrated_bad_count {P : ℕ} (μ : Measure State) [IsProbabilityMeasure μ]
    (n : Fin P → State → ℕ) (hint : ∀ t, Integrable (fun x => (n t x : ℝ)) μ)
    (riskMass : State → ℝ) (hrisk : Integrable riskMass μ)
    (risk : (∫ x, riskMass x ∂μ) ≤ 1) {K : ℝ} (hK : 0 ≤ K)
    (localCount : ∀ x, (∑ t, (n t x : ℝ)) ≤ P * K * (1 + riskMass x)) :
    (∑ t, ∫ x, (n t x : ℝ) ∂μ) ≤ P * (2*K) := by
  let k : ℝ := P*K
  have point (x : State) : (∑ t, (n t x : ℝ)) ≤ k + k * riskMass x := by
    simpa only [k, mul_add, mul_one] using localCount x
  have ave := integral_mono (integrable_finsetSum _ (fun t _ => hint t))
    ((integrable_const k).add (hrisk.const_mul k)) point
  change (∫ x, ∑ t, (n t x : ℝ) ∂μ) ≤ ∫ x, k + k * riskMass x ∂μ at ave
  rw [integral_finsetSum _ (fun t _ => hint t), integral_add (integrable_const _) (hrisk.const_mul k),
    integral_const_mul k riskMass] at ave
  simp only [integral_const, probReal_univ, one_smul] at ave
  have hk : 0 ≤ k := mul_nonneg (Nat.cast_nonneg _) hK
  calc
    _ ≤ k + k * ∫ x, riskMass x ∂μ := ave
    _ ≤ k + k * 1 := add_le_add_right (mul_le_mul_of_nonneg_left risk hk) _
    _ = _ := by dsimp [k]; ring

#print axioms integrated_bad_count
#print axioms freeze_segment_seed
#print axioms triangle_screen_mass
end Dec02.Assembly
