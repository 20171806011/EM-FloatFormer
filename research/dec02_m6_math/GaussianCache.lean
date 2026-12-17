module
public import GaussianBins
public import RealContinuumM6
import Mathlib.Tactic.Ring

/-! At the uniform-source endpoint, fix the other source coordinates. Each
pre-query message then specifies one Gaussian observation law and one ADC
table. Its conditional expected reconstruction is a single real level, even
if the table is large and each message chooses its own slope and variance. -/

public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
namespace M6.GaussianCache
open GaussianBins
noncomputable section

def risk (ts : List ℝ) (out : Fin (ts.length+1) → ℝ) (μ : ℝ) (v : ℝ≥0) (z : ℝ) : ℝ :=
  ∫ x, (out (bin ts x)-z)^2 ∂gaussianReal μ v

def reconstructionMean (ts : List ℝ) (out : Fin (ts.length+1) → ℝ) (μ : ℝ) (v : ℝ≥0) : ℝ :=
  ∑ i, (gaussianReal μ v).real {x | bin ts x = i} * out i

theorem continuous_risk (ts : List ℝ) (out : Fin (ts.length+1) → ℝ) (μ : ℝ) (v : ℝ≥0) :
    Continuous (risk ts out μ v) := by
  have h (z : ℝ) := gaussian_mse_eq_sum ts out z μ v
  unfold risk
  simp_rw [h]
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_const.sub continuous_id).pow 2)

theorem gaussian_mse_ge_sq_bias (ts : List ℝ) (out : Fin (ts.length+1) → ℝ)
    (μ : ℝ) (v : ℝ≥0) (z : ℝ) :
    (z - reconstructionMean ts out μ v)^2 ≤ risk ts out μ v z := by
  let w (i : Fin (ts.length+1)) := (gaussianReal μ v).real {x | bin ts x = i}
  let b := reconstructionMean ts out μ v
  have hmass : ∑ i, w i = 1 := by
    simpa [w] using (gaussian_mse_eq_sum ts (fun _ => 1) 0 μ v).symm
  have hcenter : ∑ i, w i*(out i-b) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, one_mul]
    exact sub_self _
  have hvar : 0 ≤ ∑ i, w i*(out i-b)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg measureReal_nonneg (sq_nonneg _)
  have hdecomp : ∑ i, w i*(out i-z)^2 =
      (∑ i, w i*(out i-b)^2) + (∑ i, w i*(out i-b))*(2*(b-z)) + (∑ i, w i)*(b-z)^2 := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  unfold risk
  rw [gaussian_mse_eq_sum]
  change (z-b)^2 ≤ ∑ i, w i*(out i-z)^2
  rw [hdecomp, hcenter, hmass, zero_mul, add_zero, one_mul]
  nlinarith only [hvar]

/-- The cache endpoint bound is unconditional in alphabet size, slope,
Gaussian variance (including zero), and measurable message assignment.
The only z-dependent information before the noisy read is the message. -/
theorem gaussian_cache_endpoint {N : ℕ} [NeZero N] (enc : ℝ → Fin N) (henc : Measurable enc)
    (ts : Fin N → List ℝ) (out : (m : Fin N) → Fin ((ts m).length+1) → ℝ)
    (μ : Fin N → ℝ) (v : Fin N → ℝ≥0) :
    1/(12*(N:ℝ)^2) ≤ ∫ z in (0:ℝ)..1, risk (ts (enc z)) (out (enc z)) (μ (enc z)) (v (enc z)) z := by
  classical
  let f (m : Fin N) := risk (ts m) (out m) (μ m) (v m)
  let c (m : Fin N) := reconstructionMean (ts m) (out m) (μ m) (v m)
  let part (m : Fin N) := {z | enc z = m}.indicator (f m)
  have hsum : (fun z => f (enc z) z) = fun z => ∑ m, part m z := by
    funext z
    simp [part, Set.indicator_apply]
  have hint : IntervalIntegrable (fun z => f (enc z) z) volume 0 1 := by
    rw [hsum, intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    apply integrable_finsetSum
    intro m _
    exact ((continuous_risk (ts m) (out m) (μ m) (v m)).intervalIntegrable 0 1).1.indicator
      (henc (measurableSet_singleton m))
  apply (RealContinuum.nearest_mse_lower c).trans
  apply intervalIntegral.integral_mono_on zero_le_one
    ((RealContinuum.continuous_nearestLoss c).intervalIntegrable _ _) hint
  intro z _
  apply (RealContinuum.nearestLoss_le c z (enc z)).trans
  exact gaussian_mse_ge_sq_bias _ _ _ _ _

#print axioms gaussian_mse_ge_sq_bias
#print axioms gaussian_cache_endpoint
end
end M6.GaussianCache
