module
public import ModuloExact
public import Mathlib.MeasureTheory.Function.Floor

/-! Integer-period one-bit codes in the unit Gaussian experiment. -/
@[expose] public section
noncomputable section
namespace M5.ModuloExact
open MeasureTheory Set Filter
open scoped ENNReal Topology

def phase (L x : ℝ) : ℝ := L * Int.fract (x/L)

theorem phase_periodic (L : ℝ) (hL : 0 < L) : Function.Periodic (phase L) L := by
  intro x
  unfold phase
  rw [add_div, div_self hL.ne', Int.fract_add_one]

theorem phase_inside (L x : ℝ) (hL : 0 < L) (hx : x ∈ Ico 0 L) : phase L x = x := by
  rw [phase, Int.fract_eq_self.mpr ⟨div_nonneg hx.1 hL.le,
    (div_lt_iff₀ hL).mpr (by linarith [hx.2])⟩]
  exact mul_div_cancel₀ x hL.ne'

structure PeriodicCode (n : ℕ) extends BlockCode where
  encode_periodic : Function.Periodic encode (n : ℝ)
  correction_periodic : ∀ b, Function.Periodic (correction b) (n : ℝ)

def periodize (p : BlockCode) (n : ℕ) (hn : 0 < n) (D : ℝ) : PeriodicCode n where
  encode := fun w ↦ p.encode (phase n w)
  encode_measurable := p.encode_measurable.comp
    ((show Measurable (fun _ : ℝ ↦ (n : ℝ)) from measurable_const).mul
      (measurable_fract.comp (measurable_id.div_const (n : ℝ))))
  correction := fun b y ↦ clipCorrection D (p.correction b (phase n y))
  correction_measurable := fun b ↦ by
    have hphase : Measurable (phase n) :=
      (show Measurable (fun _ : ℝ ↦ (n : ℝ)) from measurable_const).mul
        (measurable_fract.comp (measurable_id.div_const (n : ℝ)))
    have hp : Measurable (fun y ↦ p.correction b (phase n y)) :=
      (p.correction_measurable b).comp hphase
    unfold clipCorrection
    exact measurable_const.max (measurable_const.min hp)
  encode_periodic := fun w ↦ congrArg _ (phase_periodic n (by exact_mod_cast hn) w)
  correction_periodic := fun b y ↦ congrArg (fun z ↦ clipCorrection D (p.correction b z))
    (phase_periodic n (by exact_mod_cast hn) y)

theorem translate_periodic (n : ℕ) (p : PeriodicCode n) :
    translateCode p.toBlockCode n = p.toBlockCode := by
  cases p with
  | mk c he hd =>
    cases c with
    | mk e em d dm =>
      unfold translateCode
      congr 1
      · funext x
        rw [add_comm]
        exact he x
      · funext b x
        rw [add_comm]
        exact hd b x

theorem repeated_period_risk (n m : ℕ) (p : PeriodicCode n) :
    blockLoss p.toBlockCode (m*n) = m * blockLoss p.toBlockCode n := by
  induction m with
  | zero => simp [blockLoss]
  | succ m ih =>
    rw [Nat.succ_mul, add_comm (m*n) n, split_block_loss, translate_periodic, ih]
    push_cast
    ring

/-- A periodic measurable policy can be used on growing intervals. Its
per-period simultaneous expected loss bounds the actual block limit. -/
theorem block_le_periodic (n : ℕ) (hn : 0 < n) (p : PeriodicCode n)
    (hf : blockLoss p.toBlockCode n ≠ ∞) :
    blockConstant ≤ (blockLoss p.toBlockCode n).toReal / n := by
  have hlim : Tendsto (fun m : ℕ ↦ m*n) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_right m hn) tendsto_id
  apply le_of_tendsto_of_tendsto (block_limit.comp hlim) tendsto_const_nhds
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have h₀ : optimalBlockLoss (m*n) ≤ m * blockLoss p.toBlockCode n := by
    rw [← repeated_period_risk]
    exact iInf_le (fun q ↦ blockLoss q (m*n)) p.toBlockCode
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hf) h₀
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hr
  change (optimalBlockLoss (m*n)).toReal / (m*n : ℕ) ≤ _
  rw [Nat.cast_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ (n:ℝ) by positivity)]

#print axioms phase_periodic
#print axioms phase_inside
#print axioms translate_periodic
#print axioms repeated_period_risk
#print axioms block_le_periodic
end M5.ModuloExact
