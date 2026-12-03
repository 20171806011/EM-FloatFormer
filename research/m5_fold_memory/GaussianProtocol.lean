import GaussianFold
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A finite query menu at an uncovered crease. The first noise sample is
fixed. For each radius the encoder gets its whole noisy unsigned reading.
The follow-up decoder may even know the radius and the first noise. -/
noncomputable section
namespace M5.GaussianProtocol
open MeasureTheory Set M5.GaussianFold
open scoped BigOperators

def amplitude (good : Bool) (u s : ℝ) : ℝ :=
  if good then u / s else u^3 / s

def queryRisk {M Q : Type*} (good : M → Q → Bool) (enc : ℝ → M)
    (c noise s u : ℝ) (dec : Q → ℝ → ℝ → ℝ) (q : Q) : ℝ :=
  ∫ z, signMSE u (amplitude (good (enc (c+u^2+noise)) q) u s) (dec q u) z

/-- Unnormalized sum over questions, integrated over uniform positive radii
in the crease. The bound is uniform in the realized independent first noise
and in the encoder. Averaging these conditional inequalities preserves it. -/
theorem uncovered_menu_floor {M Q : Type*} [Fintype Q]
    (good : M → Q → Bool) (bad : ∀ m, ∃ q, good m q = false)
    (enc : ℝ → M) (c noise d : ℝ) (hd : 0 < d) (dec : Q → ℝ → ℝ → ℝ)
    (hi : ∀ u ∈ Icc 0 d, ∀ q, Integrable
      (signMSE u (amplitude (good (enc (c+u^2+noise)) q) u (d^3)) (dec q u)))
    (hr : IntervalIntegrable (fun u => ∑ q, queryRisk good enc c noise (d^3) u dec q)
      volume 0 d) :
    2 * tail 1 * (d^3 / 3) ≤
      ∫ u in (0:ℝ)..d, ∑ q, queryRisk good enc c noise (d^3) u dec q := by
  have hpoint (u : ℝ) (hu : u ∈ Icc 0 d) :
      2 * tail 1 * u^2 ≤ ∑ q, queryRisk good enc c noise (d^3) u dec q := by
    obtain ⟨q, hq⟩ := bad (enc (c+u^2+noise))
    have ha : 0 ≤ u^3 / d^3 := div_nonneg (pow_nonneg hu.1 _) (pow_nonneg hd.le _)
    have scale : u^3 / d^3 ≤ 1 :=
      (div_le_one (pow_pos hd _)).2 (pow_le_pow_left₀ hu.1 hu.2 _)
    have hin := hi u hu q
    simp [amplitude, hq] at hin
    calc
      _ ≤ 2 * tail (u^3 / d^3) * u^2 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (tail_antitone scale) (by norm_num)) (sq_nonneg _)
      _ ≤ queryRisk good enc c noise (d^3) u dec q := by
        simpa [queryRisk, amplitude, hq] using paired_sign_lower u ha (dec q u) hin
      _ ≤ _ := Finset.single_le_sum (f := queryRisk good enc c noise (d^3) u dec)
        (fun i _ => integral_nonneg fun z => by
          unfold signMSE
          exact div_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (phi_pos _).le)
            (mul_nonneg (sq_nonneg _) (phi_pos _).le)) (by norm_num))
        (Finset.mem_univ q)
  have h := intervalIntegral.integral_mono_on hd.le
    ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _) hr hpoint
  rw [intervalIntegral.integral_const_mul, integral_pow] at h
  simpa using h

/-- With an untagged first reading, an action label shared across two centers
cannot choose each center's exclusive linear action. The finite sum above can
therefore average over the two centers, even with arbitrarily many messages. -/
theorem center_blind_obstruction {M : Type*} (action : M → Bool) (m : M) :
    ∃ center : Bool, (action m == center) = false := by
  cases action m
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

#print axioms uncovered_menu_floor
#print axioms center_blind_obstruction
end M5.GaussianProtocol
