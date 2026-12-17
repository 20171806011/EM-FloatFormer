import ProductCoupling
import GaussianPair
import PairBudget
import Mathlib.Tactic

namespace SensorBins
/-- Apply a per-pair risk obstruction to the CONSTRUCTED weights. -/
theorem finite_risk_certificate {n : ℕ} (w f : Fin n → ℝ)
    (G : Fin n → Fin n → Prop) [DecidableRel G] (q e : ℝ)
    (hw : ∀ i, 0≤w i) (hf : ∀ i, 0≤f i)
    (hB : 0<∑ k, w k) (he : 0≤e)
    (hnear : ∀ i, (∑ j, if G i j then 0 else w j)≤q)
    (hpair : ∀ i j, G i j → e≤f i+f j) :
    e*((∑ k, w k)-q) ≤ 2*∑ i, w i*f i := by
  have hm := mul_le_mul_of_nonneg_left (weight_mass w G q hw hB hnear) he
  have hl : e*(∑ i, ∑ j, pairWeight w G i j) ≤
      ∑ i, ∑ j, pairWeight w G i j*(f i+f j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    by_cases hij : G i j
    · simpa [mul_comm] using mul_le_mul_of_nonneg_left (hpair i j hij)
        (weight_nonneg w G hw i j)
    · simp [pairWeight,hij]
  exact hm.trans (hl.trans (ContinuumRisk.finite_pair_budget (pairWeight w G) w f
    (weight_nonneg w G hw) hf (weight_row w G hw hB) (weight_col w G hw hB)))

/-- Approximate centers: one sensor bin and radius sigma gives the 3 sigma Gaussian bound. -/
theorem actual_mean_gap {μ μ' b b' σ : ℝ}
    (h1 : |μ-b|≤σ) (h2 : |μ'-b'|≤σ) (hb : |b-b'|≤σ) :
    |μ'-μ|≤3*σ := by
  calc
    _ ≤ |μ'-b'|+|b'-b|+|b-μ| := by
      have h := abs_sub_le μ' b' μ
      have h' := abs_sub_le b' b μ
      linarith
    _ ≤ 3*σ := by rw [abs_sub_comm b' b,abs_sub_comm b μ]; linarith

/-- The target-near relation includes the complete within-component uncertainty. -/
theorem actual_target_gap {T T' τ τ' d e : ℝ}
    (h1 : |T-τ|≤e) (h2 : |T'-τ'|≤e) (hg : d+2*e≤|τ'-τ|) :
    d≤|T'-T| := by
  have h := abs_sub_le τ' T' τ
  have h' := abs_sub_le T' T τ
  rw [abs_sub_comm τ' T',abs_sub_comm T τ] at *
  linarith

/-- Algebra for the Gaussian overlap and the two dominated marginals. -/
theorem risk_from_mass {R E p q κ d : ℝ} (hκ : 0≤κ)
    (hm : p-q≤E) (hpair : κ*d^2/2*E≤2*R) :
    κ*d^2/4*(p-q)≤R := by
  have h := mul_le_mul_of_nonneg_left hm (show 0≤κ*d^2/2 by positivity)
  nlinarith

/-- A common fixed question can be summed over messages before averaging the seed. -/
theorem sum_certificates {n : ℕ} (p q R : Fin n → ℝ) (c : ℝ)
    (h : ∀ i, c*(p i-q i)≤R i) :
    c*((∑ i, p i)-(∑ i, q i))≤∑ i, R i := by
  simpa only [Finset.sum_sub_distrib, Finset.mul_sum, mul_sub] using
    Finset.sum_le_sum (fun i _ => h i)

/-- A sensor bin is an analysis device, not an additional decoder observation. -/
theorem close_means_ambiguous (g : ℝ→ℝ) {σ T T' : ℝ}
    (hσ : 0<σ)
    (hf : MeasureTheory.Integrable (fun y =>
      ProbabilityTheory.gaussianPDFReal (-σ/4) ⟨σ^2,sq_nonneg σ⟩ y*(g y-T)^2))
    (hf' : MeasureTheory.Integrable (fun y =>
      ProbabilityTheory.gaussianPDFReal (σ/4) ⟨σ^2,sq_nonneg σ⟩ y*(g y-T')^2)) :
    ContinuumRisk.overlapConstant*(T'-T)^2/2 ≤
      (∫ y, ProbabilityTheory.gaussianPDFReal (-σ/4) ⟨σ^2,sq_nonneg σ⟩ y*(g y-T)^2)+
      (∫ y, ProbabilityTheory.gaussianPDFReal (σ/4) ⟨σ^2,sq_nonneg σ⟩ y*(g y-T')^2) := by
  apply ContinuumRisk.gaussian_pair_integrated g hσ _ hf hf'
  rw [abs_of_nonneg (by linarith : 0≤σ/4-(-σ/4))]
  linarith
end SensorBins

#print axioms SensorBins.finite_risk_certificate
#print axioms SensorBins.actual_mean_gap
#print axioms SensorBins.actual_target_gap
#print axioms SensorBins.risk_from_mass
#print axioms SensorBins.sum_certificates
#print axioms SensorBins.close_means_ambiguous
