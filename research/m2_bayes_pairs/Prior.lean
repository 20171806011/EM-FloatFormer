import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! Lower original-prior mass for subsets of the joint support and extraction
of a single active label name across all anchors for a prescribed query pair. -/

namespace M2PairPrior
open Set MeasureTheory
open scoped ENNReal

abbrev State := (ℝ × ℝ) × ℝ

noncomputable def box : Set State :=
  (Icc 0 (Real.log 2) ×ˢ Icc 0 (Real.log 2)) ×ˢ Icc 0 1

noncomputable def leb : Measure State :=
  ((volume : Measure ℝ).prod (volume : Measure ℝ)).prod (volume : Measure ℝ)

noncomputable def law (c ell : ℝ) : Measure State :=
  (leb.restrict box).withDensity
    (fun p => ENNReal.ofReal (c * Real.exp (p.1.1 + ell*p.1.2)))

/-- For the original two priors take ell=0, c=1/log 2 or ell=1, c=1.
The residual coordinate here is the actual Z on [0,1]. -/
theorem volume_to_prior {c ell : ℝ} (hc : 0 ≤ c) (hell : 0 ≤ ell) {E : Set State}
    (hm : MeasurableSet E) (hbox : E ⊆ box) :
    ENNReal.ofReal c * leb E ≤ law c ell E := by
  have hlow : ∀ p ∈ E, ENNReal.ofReal c ≤
      ENNReal.ofReal (c * Real.exp (p.1.1 + ell*p.1.2)) := by
    intro p hp
    have h := hbox hp
    have h₁ : 0 ≤ p.1.1 := h.1.1.1
    have h₂ : 0 ≤ p.1.2 := h.1.2.1
    apply ENNReal.ofReal_le_ofReal
    exact le_mul_of_one_le_right hc (Real.one_le_exp (by positivity))
  rw [law, withDensity_apply _ hm]
  have h := setLIntegral_mono' (μ := leb.restrict box) hm hlow
  rw [setLIntegral_const, Measure.restrict_apply hm, inter_eq_left.mpr hbox] at h
  exact h

/-- If active witnesses give joint probability m, then one label name
works on at least m/3. The choice is pair-dependent but common to all
states in this smaller cohort, even across different anchor cells. -/
theorem common_name {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {A B C : Set X} {m : ℝ} (h : m ≤ μ.real ((A ∪ B) ∪ C)) :
    m/3 ≤ μ.real A ∨ m/3 ≤ μ.real B ∨ m/3 ≤ μ.real C := by
  have h₁ := measureReal_union_le (μ := μ) (A ∪ B) C
  have h₂ := measureReal_union_le (μ := μ) A B
  by_contra! hall
  obtain ⟨hA,hB,hC⟩ := hall
  linarith

#print axioms volume_to_prior
#print axioms common_name
end M2PairPrior
