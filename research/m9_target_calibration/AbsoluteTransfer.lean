module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! U5 3b-I with identity observations, coordinate tasks and additive squared
loss. The signal, calibrated residual and future-task mismatch range over
disks. Their adversarial directions can align. T bounds the *future* error
and can stay fixed when the calibration baseline is subtracted. -/
public section
namespace M9.Absolute
open scoped BigOperators
noncomputable section

/-- Conditional squared bias plus noise variance for a single feedback row. -/
def mse (z d b : ℂ) (V w : ℝ) : ℝ :=
  ‖(w - 1) • z + w • d - b‖ ^ 2 + V * w ^ 2

def risk (R r T V w : ℝ) : ℝ :=
  ((1 - w) * R + w * r + T) ^ 2 + V * w ^ 2

theorem mse_le_risk {R r T : ℝ} (V : ℝ) {w : ℝ} (hw : w ∈ Set.Icc 0 1)
    {z d b : ℂ} (hz : ‖z‖ ≤ R) (hd : ‖d‖ ≤ r) (hb : ‖b‖ ≤ T) :
    mse z d b V w ≤ risk R r T V w := by
  have h₁ : ‖(w - 1) • z‖ ≤ (1 - w) * R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [hw.2])]
    simpa only [neg_sub] using mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hw.2)
  have h₂ : ‖w • d‖ ≤ w * r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw.1]
    exact mul_le_mul_of_nonneg_left hd hw.1
  have h := norm_sub_le ((w - 1) • z + w • d) b
  have h' := norm_add_le ((w - 1) • z) (w • d)
  unfold mse risk
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2) le_rfl

theorem mse_corner (R r T V w : ℝ) :
    mse (-(R : ℂ)) (r : ℂ) (-(T : ℂ)) V w = risk R r T V w := by
  have he : (w - 1) • (-(R : ℂ)) + w • (r : ℂ) - (-(T : ℂ)) =
      (((1 - w) * R + w * r + T : ℝ) : ℂ) := by
    simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  unfold mse risk
  rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- A single real corner attains the trace MSE bound on the full complex
product. This also supplies a real adversary for signed order intervals. -/
theorem product_worst_mse {ι : Type*} [Fintype ι] (R r T V w : ι → ℝ)
    (hw : ∀ i, w i ∈ Set.Icc 0 1)
    (hR : ∀ i, 0 ≤ R i) (hr : ∀ i, 0 ≤ r i) (hT : ∀ i, 0 ≤ T i) :
    IsGreatest {q : ℝ | ∃ z d b : ι → ℂ,
      (∀ i, ‖z i‖ ≤ R i ∧ ‖d i‖ ≤ r i ∧ ‖b i‖ ≤ T i) ∧
      q = ∑ i, mse (z i) (d i) (b i) (V i) (w i)}
      (∑ i, risk (R i) (r i) (T i) (V i) (w i)) := by
  constructor
  · refine ⟨fun i => -(R i : ℂ), fun i => (r i : ℂ), fun i => -(T i : ℂ), ?_, ?_⟩
    · intro i
      simp [Complex.norm_real, abs_of_nonneg, hR i, hr i, hT i]
    · exact Finset.sum_congr rfl (fun i _ => (mse_corner (R i) (r i) (T i) (V i) (w i)).symm)
  · rintro _ ⟨z, d, b, h, rfl⟩
    exact Finset.sum_le_sum (fun i _ => mse_le_risk (V i) (hw i) (h i).1 (h i).2.1 (h i).2.2)

/-- Curvature, first-order gain and baseline of the exact risk. -/
def curvature (R r V : ℝ) := (R - r) ^ 2 + V
def gain (R r T : ℝ) := (R + T) * (R - r)
def baseline (R T : ℝ) := (R + T) ^ 2
def quad (A D C w : ℝ) := C - 2 * D * w + A * w ^ 2

theorem risk_eq_quad (R r T V w : ℝ) :
    risk R r T V w = quad (curvature R r V) (gain R r T) (baseline R T) w := by
  unfold risk quad curvature gain baseline
  ring

/-- Clipped quadratic minimizer including a flat or linear objective. -/
def weight (A D : ℝ) : ℝ := if D ≤ 0 then 0 else if A ≤ D then 1 else D / A
def value (A D C : ℝ) : ℝ :=
  if D ≤ 0 then C else if A ≤ D then C - 2 * D + A else C - D ^ 2 / A

theorem weight_spec {A D C : ℝ} (hA : 0 ≤ A) :
    weight A D ∈ Set.Icc 0 1 ∧ quad A D C (weight A D) = value A D C ∧
    (∀ w ∈ Set.Icc (0 : ℝ) 1, value A D C ≤ quad A D C w) ∧
    (value A D C < C ↔ 0 < D) := by
  unfold weight value
  by_cases hD : D ≤ 0
  · simp only [ite_eq_left hD]
    refine ⟨⟨le_rfl, zero_le_one⟩, by simp [quad], ?_, by simp [not_lt.mpr hD]⟩
    intro w hw
    unfold quad
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hD hw.1, mul_nonneg hA (sq_nonneg w)]
  · have hd := lt_of_not_ge hD
    simp only [ite_eq_right hD]
    by_cases h : A ≤ D
    · simp only [ite_eq_left h]
      refine ⟨⟨zero_le_one, le_rfl⟩, by simp [quad], ?_, by constructor <;> intro <;> linarith⟩
      intro w hw
      unfold quad
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hw.2),
        mul_nonneg hA (sq_nonneg (1 - w))]
    · have ha : 0 < A := lt_trans hd (lt_of_not_ge h)
      simp only [ite_eq_right h]
      refine ⟨⟨div_nonneg hd.le ha.le, (div_le_one ha).2 (le_of_not_ge h)⟩, ?_, ?_, ?_⟩
      · unfold quad
        field_simp
        ring
      · intro w _
        unfold quad
        apply le_of_mul_le_mul_left (a := A) _ ha
        field_simp [ne_of_gt ha]
        nlinarith [sq_nonneg (A * w - D)]
      · constructor
        · exact fun _ => hd
        · exact fun _ => sub_lt_self _ (div_pos (sq_pos_of_pos hd) ha)

theorem pooled_quad {ι : Type*} [Fintype ι] (R r T V : ι → ℝ) (w : ℝ) :
    (∑ i, risk (R i) (r i) (T i) (V i) w) =
      quad (∑ i, curvature (R i) (r i) (V i)) (∑ i, gain (R i) (r i) (T i))
        (∑ i, baseline (R i) (T i)) w := by
  simp only [risk_eq_quad, quad, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum]

/-- Exact shared gain, attained minimax value and strict gate. -/
theorem scalar_minimax {ι : Type*} [Fintype ι] (R r T V : ι → ℝ) (hV : ∀ i, 0 ≤ V i) :
    let A := ∑ i, curvature (R i) (r i) (V i)
    let D := ∑ i, gain (R i) (r i) (T i)
    let C := ∑ i, baseline (R i) (T i)
    weight A D ∈ Set.Icc 0 1 ∧
      (∑ i, risk (R i) (r i) (T i) (V i) (weight A D)) = value A D C ∧
      (∀ w ∈ Set.Icc (0 : ℝ) 1, value A D C ≤ ∑ i, risk (R i) (r i) (T i) (V i) w) ∧
      (value A D C < C ↔ 0 < D) := by
  dsimp only
  simp_rw [pooled_quad]
  exact weight_spec (Finset.sum_nonneg (fun i _ => add_nonneg (sq_nonneg _) (hV i)))

/-- Arbitrary diagonal gains. Strict improvement over the zero-feedback sum
requires and suffices that at least one coordinate has positive gain. -/
theorem diagonal_minimax {ι : Type*} [Fintype ι] (R r T V : ι → ℝ) (hV : ∀ i, 0 ≤ V i) :
    let A := fun i => curvature (R i) (r i) (V i)
    let D := fun i => gain (R i) (r i) (T i)
    let C := fun i => baseline (R i) (T i)
    (∀ i, weight (A i) (D i) ∈ Set.Icc 0 1) ∧
      (∑ i, risk (R i) (r i) (T i) (V i) (weight (A i) (D i))) = ∑ i, value (A i) (D i) (C i) ∧
      (∀ w : ι → ℝ, (∀ i, w i ∈ Set.Icc 0 1) → (∑ i, value (A i) (D i) (C i)) ≤
        ∑ i, risk (R i) (r i) (T i) (V i) (w i)) ∧
      ((∑ i, value (A i) (D i) (C i)) < ∑ i, C i ↔ ∃ i, 0 < D i) := by
  intro A D C
  have hs i := @weight_spec (A i) (D i) (C i) (add_nonneg (sq_nonneg _) (hV i))
  simp_rw [risk_eq_quad]
  refine ⟨fun i => (hs i).1, Finset.sum_congr rfl (fun i _ => (hs i).2.1),
    fun w hw => Finset.sum_le_sum (fun i _ => (hs i).2.2.1 _ (hw i)), ?_⟩
  have hle i : value (A i) (D i) (C i) ≤ C i := by
    simpa [quad] using (hs i).2.2.1 0 ⟨le_rfl, zero_le_one⟩
  constructor
  · contrapose!
    intro hn
    exact Finset.sum_le_sum (fun i _ => le_of_not_gt (fun h => (hn i).not_gt ((hs i).2.2.2.mp h)))
  · rintro ⟨i, hi⟩
    exact Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, (hs i).2.2.2.mpr hi⟩

#print axioms mse_le_risk
#print axioms mse_corner
#print axioms product_worst_mse
#print axioms risk_eq_quad
#print axioms weight_spec
#print axioms pooled_quad
#print axioms scalar_minimax
#print axioms diagonal_minimax

/-- Shrinking the observation uncertainty with the future-task bound held
fixed preserves every shared-weight certificate, including after optimizing. -/
theorem gate_monotone {ι : Type*} [Fintype ι] (R T old new : ι → ℝ)
    (h : ∀ i, new i ≤ old i) (hRT : ∀ i, 0 ≤ R i + T i) :
    0 < (∑ i, gain (R i) (old i) (T i)) → 0 < (∑ i, gain (R i) (new i) (T i)) := by
  intro hp
  apply lt_of_lt_of_le hp (Finset.sum_le_sum ?_)
  intro i _
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (h i) _) (hRT i)

/-- One U5 identity observation, signal radius 2, future-task radius 11 and
one unit of noise variance. Calibrating [9,11] changes the minimax weight
from 0 to 1 and strictly improves the absolute MSE. -/
theorem calibrated_absolute_witness :
    weight (curvature 2 11 1) (gain 2 11 11) = 0 ∧
    weight (curvature 2 1 1) (gain 2 1 11) = 1 ∧
    risk 2 1 11 1 1 = 145 ∧ risk 2 11 11 1 0 = 169 ∧
    (1 : ℝ)^2 < 2^2 ∧ ¬ ((11 : ℝ)^2 < 2^2) := by
  norm_num [weight, curvature, gain, risk]

#print axioms gate_monotone
#print axioms calibrated_absolute_witness

end
end M9.Absolute
