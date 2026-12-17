import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace M2PermutedStability
open MeasureTheory BigOperators

/-- Moving the real sensing action moves the two auxiliary Gaussian centers
with one exact scalar shift; the old gain and old cached label are fixed. -/
theorem center_shift {v a b s T g : ℝ} :
    (v-a*s)-(v-b*s)=(b-a)*s ∧
    (T-g*(v-a*s))-(T-g*(v-b*s))=g*(a-b)*s := by
  constructor <;> ring

/-- Hilbert/Bochner triangle comparison for arbitrary source measures.
The mass factor comes from the actual unnormalized cell. -/
theorem unnormalized_bound {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (μ : Measure X) [IsFiniteMeasure μ]
    (δ : X → H) (hδ : Integrable δ μ) {K : ℝ} (h : ∀ᵐ x ∂μ, ‖δ x‖ ≤ K) :
    ‖∫ x, δ x ∂μ‖ ≤ μ.real Set.univ * K := by
  exact (norm_integral_le_integral_norm _).trans (by
    simpa only [integral_const, smul_eq_mul] using
      (integral_mono_ae hδ.norm (integrable_const K) h))

/-- Any probability mass partition satisfies the sum-of-squares bound used
to transfer derivative energies through the two-dimensional perturbation. -/
theorem mass_squares {n : ℕ} (p : Fin n → ℝ) (h : ∀ i, 0 ≤ p i) (h' : ∑ i, p i ≤ 1) :
    ∑ i, p i^2 ≤ 1 := by
  have hpart (i : Fin n) : p i ≤ 1 :=
    (Finset.single_le_sum (f:=p) (fun k _ => h k) (Finset.mem_univ i)).trans h'
  have ht : ∀ i, p i^2 ≤ p i := by
    intro i
    nlinarith only [mul_nonneg (h i) (show 0 ≤ 1-p i by linarith [hpart i])]
  exact (Finset.sum_le_sum fun i _ => ht i).trans h'

theorem power_balance :
    (2:ℚ)*(7/25)-(3/2)*(26/25) = -1 ∧
    (8:ℚ)-3*(26/25)-3=47/25 ∧
    (8:ℚ)-(26/25)-5=49/25 ∧
    (39:ℚ)/25/2=39/50 := by norm_num

end M2PermutedStability
#print axioms M2PermutedStability.center_shift
#print axioms M2PermutedStability.unnormalized_bound
#print axioms M2PermutedStability.mass_squares
#print axioms M2PermutedStability.power_balance
