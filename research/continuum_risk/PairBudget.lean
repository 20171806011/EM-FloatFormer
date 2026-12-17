import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

namespace ContinuumRisk
open MeasureTheory Set
open scoped ENNReal

/-- Actual measure-theoretic no-overcounting lemma. Each marginal may use
at most the original source mass; pair counts are never summed unweighted. -/
theorem pair_marginal_budget {X : Type*} [MeasurableSpace X]
    (P : Measure X) (π : Measure (X×X)) (f : X→ℝ)
    (hleft : Measure.map Prod.fst π≤P) (hright : Measure.map Prod.snd π≤P)
    (hf : Integrable f P) (hn : ∀ x, 0≤f x) :
    (∫ p, (f p.1+f p.2) ∂π) ≤ 2*(∫ x, f x ∂P) := by
  have hl : Integrable f (Measure.map Prod.fst π) := hf.mono_measure hleft
  have hr : Integrable f (Measure.map Prod.snd π) := hf.mono_measure hright
  have hlf := hl.comp_measurable measurable_fst
  have hrf := hr.comp_measurable measurable_snd
  have hadd := integral_add hlf hrf
  simp only [Function.comp_def] at hadd
  rw [hadd]
  rw [← integral_map measurable_fst.aemeasurable hl.aestronglyMeasurable,
    ← integral_map measurable_snd.aemeasurable hr.aestronglyMeasurable]
  have h1 := integral_mono_measure hleft (ae_of_all _ hn) hf
  have h2 := integral_mono_measure hright (ae_of_all _ hn) hf
  linarith

/-- Integrate a pair-dependent obstruction without multiplying the risk by
how many candidate partners a state happens to have. -/
theorem pair_energy_budget {X : Type*} [MeasurableSpace X]
    (P : Measure X) (π : Measure (X×X)) (f : X→ℝ) (E : X×X→ℝ)
    (hleft : Measure.map Prod.fst π≤P) (hright : Measure.map Prod.snd π≤P)
    (hf : Integrable f P) (hn : ∀ x, 0≤f x) (hE : Integrable E π)
    (hpair : ∀ᵐ p ∂π, E p≤f p.1+f p.2) :
    (∫ p, E p ∂π) ≤ 2*(∫ x, f x ∂P) := by
  have hl := (hf.mono_measure hleft).comp_measurable measurable_fst
  have hr := (hf.mono_measure hright).comp_measurable measurable_snd
  exact (integral_mono_ae hE (hl.add hr) hpair).trans
    (pair_marginal_budget P π f hleft hright hf hn)

/-- Finite weighted coupling certificate for reproductions with positive-mass grid cells. -/
theorem finite_pair_budget {n : ℕ} (w : Fin n→Fin n→ℝ) (p f : Fin n→ℝ)
    (hw : ∀ i j, 0≤w i j) (hf : ∀ i, 0≤f i)
    (hrow : ∀ i, ∑ j, w i j≤p i) (hcol : ∀ j, ∑ i, w i j≤p j) :
    (∑ i, ∑ j, w i j*(f i+f j))≤2*∑ i, p i*f i := by
  have hrow' : (∑ i, ∑ j, w i j*f i)≤∑ i, p i*f i := by
    apply Finset.sum_le_sum
    intro i hi
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i) (hf i)
  have hcol' : (∑ i, ∑ j, w i j*f j)≤∑ j, p j*f j := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j hj
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol j) (hf j)
  simp_rw [mul_add,Finset.sum_add_distrib]
  linarith

/-- The common-query conclusion uses the same integrated R, never a hidden-state-specific t. -/
theorem some_common_query {R : ℝ→ℝ} {B : ℝ}
    (hR : IntegrableOn R (Icc (0:ℝ) 1))
    (hB : B<(∫ t in Icc (0:ℝ) 1, R t)) :
    ∃ t∈Icc (0:ℝ) 1, B<R t := by
  by_contra hn
  have hp : ∀ t∈Icc (0:ℝ) 1, R t≤B := by simpa using hn
  have hi := setIntegral_mono_on hR
    (integrableOn_const (by simp : volume (Icc (0:ℝ) 1)≠∞)) measurableSet_Icc hp
  have hc : (∫ _ in Icc (0:ℝ) 1, B)=B := by simp
  rw [hc] at hi
  linarith

/-- Final constant with pair marginals bounded by one source copy each. -/
theorem crossing_budget {κ β σ h I P : ℝ} (hh : 0<h)
    (he : κ*β*σ^3/(48*h)≤P) (hp : P≤2*I) :
    κ*β*σ^3/(96*h)≤I := by
  have hid : κ*β*σ^3/(96*h)=(κ*β*σ^3/(48*h))/2 := by ring
  rw [hid]
  linarith
end ContinuumRisk

#print axioms ContinuumRisk.pair_marginal_budget
#print axioms ContinuumRisk.pair_energy_budget
#print axioms ContinuumRisk.finite_pair_budget
#print axioms ContinuumRisk.some_common_query
#print axioms ContinuumRisk.crossing_budget
