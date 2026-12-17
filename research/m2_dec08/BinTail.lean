import BinCode
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Actual standard normal mass of residue decoding errors, and their
    contribution to squared risk after clipping. -/
namespace M2BinTail
open MeasureTheory ProbabilityTheory Set M2BinCode

local notation "γ" => gaussianReal 0 1

theorem gaussian_two_tails (a : ℝ) (ha : 0 ≤ a) :
    (γ).real {z : ℝ | a ≤ |z|} ≤ 2 * Real.exp (-(a^2)/2) := by
  have up := measure_ge_le_exp_mul_mgf (X := (id : ℝ → ℝ)) (μ := γ) a ha
    (integrable_exp_mul_gaussianReal a)
  have down := measure_le_le_exp_mul_mgf (X := (id : ℝ → ℝ)) (μ := γ)
    (-a) (neg_nonpos.mpr ha) (integrable_exp_mul_gaussianReal (-a))
  rw [mgf_id_gaussianReal] at up down
  simp only [NNReal.coe_one, zero_mul, zero_add, one_mul, id_eq] at up down
  rw [← Real.exp_add] at up down
  have upper : (γ).real {z : ℝ | a ≤ z} ≤ Real.exp (-(a^2)/2) := by
    convert up using 1
    congr 1
    ring
  have lower : (γ).real {z : ℝ | z ≤ -a} ≤ Real.exp (-(a^2)/2) := by
    convert down using 1
    congr 1
    ring
  have inc : {z : ℝ | a ≤ |z|} ⊆ {z : ℝ | a ≤ z} ∪ {z : ℝ | z ≤ -a} := by
    intro z hz
    change a ≤ |z| at hz
    change a ≤ z ∨ z ≤ -a
    by_cases hp : 0 ≤ z
    · exact Or.inl (by simpa [abs_of_nonneg hp] using hz)
    · right; rw [abs_of_neg (lt_of_not_ge hp)] at hz; linarith
  calc
    _ ≤ (γ).real ({z : ℝ | a ≤ z} ∪ {z : ℝ | z ≤ -a}) := measureReal_mono inc
    _ ≤ _ := (measureReal_union_le _ _).trans (by linarith only [upper,lower])

def failure (B : ℕ) (x : ℝ) : Set ℝ :=
  {z | recover (B : ℤ) (nearest x % (B : ℤ)) (x+z) ≠ nearest x}

theorem bin_failure_mass (B : ℕ) (hB : 0<B) (x : ℝ) :
    (γ).real (failure B x) ≤ 2 * Real.exp (-((B : ℝ)-1)^2 / 8) := by
  have hp : (1:ℝ) ≤ B := by exact_mod_cast hB
  have inc : failure B x ⊆ {z : ℝ | ((B:ℝ)-1)/2 ≤ |z|} := by
    intro z hz
    change ((B : ℝ) - 1)/2 ≤ |z|
    by_contra! h
    exact hz (exact_recovery B hB x z h)
  have h := (measureReal_mono (μ := γ) inc).trans
    (gaussian_two_tails (((B:ℝ)-1)/2) (by linarith))
  have hs : -(((B : ℝ)-1)/2)^2/2 = -((B : ℝ)-1)^2/8 := by ring
  rwa [hs] at h

/-- A clipped loss bounded everywhere by H² costs at most H² times the
    certified Gaussian error mass, for each state and stored residue. -/
theorem failure_integral (B : ℕ) (hB : 0<B) (x H : ℝ) (loss : ℝ → ℝ)
    (hi : IntegrableOn loss (failure B x) γ) (hc : ∀ z, loss z ≤ H^2) :
    (∫ z in failure B x, loss z ∂γ) ≤ (2 * Real.exp (-((B:ℝ)-1)^2/8))*H^2 := by
  calc
    _ ≤ ∫ _ in failure B x, H^2 ∂γ :=
      setIntegral_mono_ae hi (integrable_const _) (ae_of_all _ hc)
    _ = (γ).real (failure B x)*H^2 := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (bin_failure_mass B hB x) (sq_nonneg H)

#print axioms gaussian_two_tails
#print axioms bin_failure_mass
#print axioms failure_integral
end M2BinTail
