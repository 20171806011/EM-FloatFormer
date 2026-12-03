import Uniform
import GridRisk

/-! Soft-noise upper bound for the actual guarded table decoder. The source
coordinate can be averaged against any prior after this conditional bound. -/
noncomputable section
namespace M5.TableProtocol
open MeasureTheory Set M5.Scalar
open scoped ENNReal
variable {H M : Type}

def loss [DecidableEq H] (radius : ℝ) (j : H → Nat) (enc : H → M) (d : ℝ → ℝ)
    (i : H) (t y : ℝ) : ℝ :=
  match guardedDecoder j enc radius (enc i) y with
  | none => 1 + t^2
  | some (k, _) => (if k = i then 0 else 1) + (d (y - j k) - t)^2

theorem loss_le_two [DecidableEq H] (radius : ℝ) (j : H → Nat) (enc : H → M) (d : ℝ → ℝ)
    (hd : ∀ y, d y ∈ Icc (0:ℝ) 1) (i : H) (t : Residual) (y : ℝ) :
    loss radius j enc d i t.val y ≤ 2 := by
  have ht := t.property
  unfold loss
  split
  · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2.le)]
  · rename_i k _ _
    have h := hd (y - j k)
    have h₁ : 0 ≤ 1 - (d (y-j k)-t.val) := by linarith [h.2, ht.1]
    have h₂ : 0 ≤ 1 + (d (y-j k)-t.val) := by linarith [h.1, ht.2]
    split <;> nlinarith [mul_nonneg h₁ h₂]

/-- The excess over any clipped known-label coordinate rule is at most
twice the probability that the noise leaves the half-unit guard. -/
theorem expected_from_event [DecidableEq H] (radius : ℝ) (j : H → Nat) (enc : H → M)
    (d : ℝ → ℝ) (hd : ∀ y, d y ∈ Icc (0:ℝ) 1)
    (i : H) (t : Residual) (μ : Measure ℝ) (E : Set ℝ) (hm : MeasurableSet E)
    (correct : ∀ e ∉ E, ∃ v, guardedDecoder j enc radius (enc i) (pack (j i) t + e) = some (i,v)) :
    (∫⁻ e, ENNReal.ofReal (loss radius j enc d i t.val (pack (j i) t + e)) ∂μ) ≤
      (∫⁻ e, ENNReal.ofReal ((d (t.val+e)-t.val)^2) ∂μ) +
        2 * μ E := by
  rw [← lintegral_indicator_const hm (2 : ℝ≥0∞)]
  rw [← lintegral_add_right _ (measurable_const.indicator hm)]
  apply lintegral_mono
  intro e
  dsimp only
  by_cases h : e ∈ E
  · rw [indicator_of_mem h]
    calc
      _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (loss_le_two radius j enc d hd i t _)
      _ ≤ _ := by simp
  · rw [indicator_of_notMem h, add_zero]
    obtain ⟨_, hit⟩ := correct e h
    have coord : pack (j i) t + e - j i = t.val+e := by unfold pack; ring
    simp [loss, hit, coord]

theorem guarded_expected [DecidableEq H] (j : H → Nat) (enc : H → M)
    (safe : Guarded j enc) (d : ℝ → ℝ) (hd : ∀ y, d y ∈ Icc (0:ℝ) 1)
    (i : H) (t : Residual) (μ : Measure ℝ) :
    (∫⁻ e, ENNReal.ofReal (loss (1/2) j enc d i t.val (pack (j i) t + e)) ∂μ) ≤
      (∫⁻ e, ENNReal.ofReal ((d (t.val+e)-t.val)^2) ∂μ) +
        2 * μ {e : ℝ | 1/2 < |e|} := by
  apply expected_from_event _ _ _ _ hd _ _ _ _ (isOpen_lt continuous_const continuous_abs).measurableSet
  intro e h
  have he : |e| ≤ 1/2 := le_of_not_gt h
  have hz : |(pack (j i) t + e) - pack (j i) t| ≤ 1/2 := by simpa using he
  obtain ⟨v, hit, _⟩ := guarded_sample_bound j enc (1/2) (by norm_num) safe i t _ hz
  exact ⟨v,hit⟩

/-- Under a gap-one code errors are confined to exits from the true sheet. -/
theorem exact_expected [DecidableEq H] (j : H → Nat) (enc : H → M)
    (gap : M5Grid.Gap j enc 1) (d : ℝ → ℝ) (hd : ∀ y, d y ∈ Icc (0:ℝ) 1)
    (i : H) (t : Residual) (μ : Measure ℝ) :
    (∫⁻ e, ENNReal.ofReal (loss 0 j enc d i t.val (pack (j i) t + e)) ∂μ) ≤
      (∫⁻ e, ENNReal.ofReal ((d (t.val+e)-t.val)^2) ∂μ) +
        2 * μ {e : ℝ | t.val+e ∉ Ico (0:ℝ) 1} := by
  classical
  apply expected_from_event _ _ _ _ hd _ _ _ _ (measurableSet_Ico.preimage
    (measurable_const.add measurable_id)).compl
  intro e h
  have ht : t.val+e ∈ Ico (0:ℝ) 1 := by simpa using h
  let y := pack (j i) t + e
  have f : Feasible j enc 0 (enc i) y i := by
    exact ⟨rfl, by dsimp [y,pack]; linarith [ht.1], by dsimp [y,pack]; linarith [ht.2]⟩
  have has : ∃ k, Feasible j enc 0 (enc i) y k := ⟨i,f⟩
  have hf := has.choose_spec
  have eq : has.choose = i := by
    by_contra ne
    obtain le | le := gap _ _ ne hf.1
    · have r : (j has.choose:ℝ)+1 ≤ j i := by exact_mod_cast le
      linarith [hf.2.2, f.2.1]
    · have r : (j i:ℝ)+1 ≤ j has.choose := by exact_mod_cast le
      linarith [hf.2.1, f.2.2]
  change ∃ _, guardedDecoder j enc 0 (enc i) y = _
  simp [guardedDecoder, has, eq]

#print axioms loss_le_two
#print axioms expected_from_event
#print axioms guarded_expected
#print axioms exact_expected
end M5.TableProtocol
