import Uniform

/-! Soft-noise upper bound for the actual guarded table decoder. The source
coordinate can be averaged against any prior after this conditional bound. -/
noncomputable section
namespace M5.TableProtocol
open MeasureTheory Set M5.Scalar
open scoped ENNReal
variable {H M : Type}

def loss [DecidableEq H] (j : H → Nat) (enc : H → M) (d : ℝ → ℝ)
    (i : H) (t y : ℝ) : ℝ :=
  match guardedDecoder j enc (1/2) (enc i) y with
  | none => 1 + t^2
  | some (k, _) => (if k = i then 0 else 1) + (d (y - j k) - t)^2

theorem loss_le_two [DecidableEq H] (j : H → Nat) (enc : H → M) (d : ℝ → ℝ)
    (hd : ∀ y, d y ∈ Icc (0:ℝ) 1) (i : H) (t : Residual) (y : ℝ) :
    loss j enc d i t.val y ≤ 2 := by
  have ht := t.property
  unfold loss
  split
  · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2.le)]
  · rename_i k v
    have h := hd (y - j k)
    have h₁ : 0 ≤ 1 - (d (y-j k)-t.val) := by linarith [h.2, ht.1]
    have h₂ : 0 ≤ 1 + (d (y-j k)-t.val) := by linarith [h.1, ht.2]
    split <;> nlinarith [mul_nonneg h₁ h₂]

/-- The excess over any clipped known-label coordinate rule is at most
twice the probability that the noise leaves the half-unit guard. -/
theorem guarded_expected [DecidableEq H] (j : H → Nat) (enc : H → M)
    (safe : Guarded j enc) (d : ℝ → ℝ) (hd : ∀ y, d y ∈ Icc (0:ℝ) 1)
    (i : H) (t : Residual) (μ : Measure ℝ) :
    (∫⁻ e, ENNReal.ofReal (loss j enc d i t.val (pack (j i) t + e)) ∂μ) ≤
      (∫⁻ e, ENNReal.ofReal ((d (t.val+e)-t.val)^2) ∂μ) +
        2 * μ {e : ℝ | 1/2 < |e|} := by
  let E := {e : ℝ | 1/2 < |e|}
  have hm : MeasurableSet E := (isOpen_lt continuous_const continuous_abs).measurableSet
  rw [← lintegral_indicator_const hm (2 : ℝ≥0∞)]
  rw [← lintegral_add_right _ (measurable_const.indicator hm)]
  apply lintegral_mono
  intro e
  by_cases h : e ∈ E
  · rw [indicator_of_mem h]
    calc
      _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (loss_le_two j enc d hd i t _)
      _ ≤ _ := by simp
  · rw [indicator_of_notMem h, add_zero]
    have he : |e| ≤ 1/2 := le_of_not_gt h
    have hz : |(pack (j i) t + e) - pack (j i) t| ≤ 1/2 := by simpa using he
    obtain ⟨_, hit, _⟩ := guarded_sample_bound j enc (1/2) (by norm_num) safe i t _ hz
    simp [loss, hit, pack, add_assoc, add_left_comm, add_comm]

#print axioms loss_le_two
#print axioms guarded_expected
end M5.TableProtocol
