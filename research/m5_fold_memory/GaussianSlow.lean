import GaussianFold
import ModuloExact
import Mathlib.MeasureTheory.Function.Floor

/-! A one-message decoder for all finitely many quadratic fold centers.
The second read identifies the center and selects the appropriate inverse.
All reported risks integrate the actual unbounded noise, including tag errors. -/
noncomputable section
namespace M5.GaussianSlow
open MeasureTheory ProbabilityTheory Set M5.GaussianFold
open scoped ENNReal

def clip (t : ℝ) := min 1 (max (-1) t)

theorem clip_mem (t : ℝ) : clip t ∈ Icc (-1:ℝ) 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

theorem clip_error {u : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) (t : ℝ) :
    (clip t-u)^2 ≤ (t-u)^2 := by
  have h : |clip t-u| ≤ |t-u| := by
    by_cases lo : t ≤ -1
    · rw [clip, max_eq_left lo, min_eq_right (by norm_num : (-1:ℝ) ≤ 1),
        abs_of_nonpos (by linarith [hu.1] : -1-u ≤ 0),
        abs_of_nonpos (by linarith [hu.1] : t-u ≤ 0)]
      linarith
    · rw [clip, max_eq_right (le_of_not_ge lo)]
      by_cases hi : t ≤ 1
      · rw [min_eq_right hi]
      · rw [min_eq_left (le_of_not_ge hi), abs_of_nonneg (by linarith [hu.2] : 0 ≤ 1-u),
          abs_of_nonneg (by linarith [hu.2] : 0 ≤ t-u)]
        linarith
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

def signal (linear : Bool) (u : ℝ) := if linear then u else u^3
def inverse (linear : Bool) (r : ℝ) := if linear then r else cubeDecode r
def signed (neg : Bool) (t : ℝ) := if neg then -t else t

theorem cubeDecode_neg (y : ℝ) : cubeDecode (-y) = -cubeDecode y := by
  unfold cubeDecode; rw [neg_neg]; ring

/-- The header used for the second read has its windows centered at 4i. -/
def postHeader (n : ℕ) (y : ℝ) : Fin (n+1) :=
  ⟨⌊(y+2)/4⌋₊ % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem post_header_correct {n : ℕ} (i : Fin (n+1)) {r e : ℝ}
    (hr : |r| ≤ 1) (he : |e| ≤ 1/2) : postHeader n (4*(i.val:ℝ)+r+e) = i := by
  have ha := abs_le.mp hr
  have hb := abs_le.mp he
  let y := (4*(i.val:ℝ)+r+e+2)/4
  have hlo : (i.val:ℝ) ≤ y := by dsimp [y]; linarith [ha.1,hb.1]
  have hhi : y < (i.val:ℝ)+1 := by dsimp [y]; linarith [ha.2,hb.2]
  have hf : ⌊y⌋₊ = i.val := (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hlo)).2 ⟨hlo,hhi⟩
  apply Fin.ext
  change ⌊y⌋₊ % (n+1) = i.val
  rw [hf, Nat.mod_eq_of_lt i.isLt]

/-- The action can be any fixed admissible action for the revealed query.
Only the function 'linear' for that action and the noisy scalar are used. -/
def decode {n : ℕ} (linear : Fin (n+1) → Bool) (y : ℝ) : ℝ :=
  let j := postHeader n y
  4*(j.val:ℝ)+clip (inverse (linear j) (y-4*(j.val:ℝ)))

theorem decode_measurable {n : ℕ} (linear : Fin (n+1) → Bool) : Measurable (decode linear) := by
  let project : ℕ → Fin (n+1) := fun k => ⟨k % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  have hm : Measurable (postHeader n) := (measurable_of_countable project).comp
    (Nat.measurable_floor.comp ((measurable_id.add_const 2).div_const 4))
  have hc : Measurable fun y => 4*((postHeader n y).val:ℝ) :=
    (measurable_of_countable (fun k : Fin (n+1) => 4*(k.val:ℝ))).comp hm
  have hcond : MeasurableSet {y | linear (postHeader n y) = true} :=
    ((measurable_of_countable linear).comp hm) (measurableSet_singleton true)
  have hclip : Continuous clip := continuous_const.min (continuous_const.max continuous_id)
  exact hc.add (hclip.measurable.comp (Measurable.ite hcond (measurable_id.sub hc)
    (cubeDecode_continuous.measurable.comp (measurable_id.sub hc))))

def loss {n : ℕ} (linear : Fin (n+1) → Bool) (i : Fin (n+1)) (u e : ℝ) : ℝ :=
  (decode linear (4*(i.val:ℝ)+signal (linear i) u+e) - (4*(i.val:ℝ)+u))^2

theorem loss_max {n : ℕ} (linear : Fin (n+1) → Bool) (i : Fin (n+1)) {u : ℝ}
    (hu : u ∈ Icc (-1:ℝ) 1) (e : ℝ) : loss linear i u e ≤ (4*(n:ℝ)+2)^2 := by
  let y := 4*(i.val:ℝ)+signal (linear i) u+e
  let j := postHeader n y
  let v := clip (inverse (linear j) (y-4*(j.val:ℝ)))
  have hv : v ∈ Icc (-1:ℝ) 1 := clip_mem _
  have hi : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hj : (j.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hh : |4*(j.val:ℝ)+v-(4*(i.val:ℝ)+u)| ≤ 4*(n:ℝ)+2 := by
    apply abs_le.mpr
    constructor <;> linarith [hv.1,hv.2,hu.1,hu.2,Nat.cast_nonneg (α := ℝ) i.val,
      Nat.cast_nonneg (α := ℝ) j.val]
  rw [show loss linear i u e = (4*(j.val:ℝ)+v-(4*(i.val:ℝ)+u))^2 from rfl]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2

theorem loss_on_guard {n : ℕ} (linear : Fin (n+1) → Bool) (i : Fin (n+1)) {u e : ℝ}
    (hu : u ∈ Icc (-1:ℝ) 1) (he : |e| ≤ 1/2) :
    loss linear i u e ≤ (inverse (linear i) (signal (linear i) u+e)-u)^2 := by
  have ha := abs_le.mpr hu
  have hb : |signal (linear i) u| ≤ 1 := by
    unfold signal
    split
    · exact ha
    · rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) ha 3
  unfold loss decode
  simp only [post_header_correct i hb he]
  rw [show 4*(i.val:ℝ)+signal (linear i) u+e-4*(i.val:ℝ) = signal (linear i) u+e by ring,
    add_sub_add_left_eq_sub]
  exact clip_error hu _

theorem cube_half_ennreal (e : ℝ) :
    (∫⁻ u in Ioc (0:ℝ) 1, ENNReal.ofReal ((cubeDecode (u^3+e)-u)^2)) ≤
      ENNReal.ofReal (16*|e|) := by
  have hc : Continuous (fun u : ℝ => (cubeDecode (u^3+e)-u)^2) :=
    ((cubeDecode_continuous.comp ((continuous_id.pow 3).add continuous_const)).sub continuous_id).pow 2
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (ae_of_all _ fun u => sq_nonneg _), ← intervalIntegral.integral_of_le zero_le_one]
  exact ENNReal.ofReal_le_ofReal (halfCubicRisk_le e)

theorem ideal_half (linear neg : Bool) (e : ℝ) :
    (∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal
      ((inverse linear (signal linear (signed neg t)+e)-signed neg t)^2)) ≤
      ENNReal.ofReal (e^2+16*|e|) := by
  cases linear
  · cases neg
    · apply (cube_half_ennreal e).trans
      apply ENNReal.ofReal_le_ofReal
      linarith [sq_nonneg e]
    · have eq (t : ℝ) : (inverse false (signal false (signed true t)+e)-signed true t)^2 =
          (cubeDecode (t^3+ -e)-t)^2 := by
        simp only [inverse, signal, signed, Bool.false_eq_true, ↓reduceIte]
        rw [show (-t)^3+e = -(t^3+ -e) by ring, cubeDecode_neg]
        ring
      simp only [eq]
      apply (cube_half_ennreal (-e)).trans
      apply ENNReal.ofReal_le_ofReal
      rw [abs_neg]; linarith [sq_nonneg e]
  · have eq (t : ℝ) : inverse true (signal true (signed neg t)+e)-signed neg t = e := by
      simp [inverse, signal]
    simp only [eq, setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    apply ENNReal.ofReal_le_ofReal
    linarith [abs_nonneg e]

def oneMessageRisk {n : ℕ} (linear : Fin (n+1) → Bool) (i : Fin (n+1)) (neg : Bool) (s : ℝ) :
    ℝ≥0∞ := ∫⁻ z, ∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal
      (loss linear i (signed neg t) (s*z)) ∂volume ∂gaussianReal 0 1

theorem noise_integral (s : ℝ) :
    (∫⁻ z : ℝ, ENNReal.ofReal ((s*z)^2+16*|s*z|) ∂gaussianReal 0 1) ≤
      ENNReal.ofReal (s^2 + 32*|s|) := by
  have bound (z : ℝ) : ENNReal.ofReal ((s*z)^2+16*|s*z|) ≤ ENNReal.ofReal (16*|s|) +
      ENNReal.ofReal (s^2+16*|s|)*ENNReal.ofReal (z^2) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hh : |z| ≤ 1+z^2 := by nlinarith only [sq_nonneg (|z|-1/2), sq_abs z]
    rw [abs_mul]
    nlinarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg s)]
  have hh := lintegral_mono (μ := gaussianReal 0 1) bound
  rw [lintegral_add_left measurable_const, lintegral_const_mul _ (by fun_prop),
    M5.ModuloExact.normal_second_moment, mul_one, lintegral_const, measure_univ, mul_one,
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hh
  convert hh using 2
  ring

/-- One stored message and any fixed admissible action per query suffice.
This is already averaged over all Gaussian observations, with a bound for
each sign of the uniform source, including either sign separately. -/
theorem one_message_upper {n : ℕ} (linear : Fin (n+1) → Bool) (i : Fin (n+1))
    (neg : Bool) (s : ℝ) : oneMessageRisk linear i neg s ≤
      ENNReal.ofReal (s^2+32*|s|) + ENNReal.ofReal ((4*(n:ℝ)+2)^2) *
        (gaussianReal 0 1) {z : ℝ | 1/2 < |s*z|} := by
  let E := {z : ℝ | 1/2 < |s*z|}
  let B := ENNReal.ofReal ((4*(n:ℝ)+2)^2)
  have hE : MeasurableSet E := (isOpen_lt continuous_const (continuous_const.mul continuous_id).abs).measurableSet
  have hu (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : signed neg t ∈ Icc (-1:ℝ) 1 := by
    cases neg <;> simp only [signed, Bool.false_eq_true, ↓reduceIte, mem_Icc] <;>
      constructor <;> linarith [ht.1,ht.2]
  have hb (z : ℝ) : (∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal (loss linear i (signed neg t) (s*z))) ≤
      ENNReal.ofReal ((s*z)^2+16*|s*z|) + E.indicator (fun _ => B) z := by
    by_cases hz : z ∈ E
    · rw [indicator_of_mem hz]
      calc
        _ ≤ ∫⁻ _ in Ioc (0:ℝ) 1, B := setLIntegral_mono' measurableSet_Ioc fun t ht =>
          ENNReal.ofReal_le_ofReal (loss_max linear i (hu t ht) _)
        _ = B := by simp [Real.volume_Ioc]
        _ ≤ _ := le_add_self
    · rw [indicator_of_notMem hz, add_zero]
      apply le_trans _ (ideal_half (linear i) neg (s*z))
      apply setLIntegral_mono' measurableSet_Ioc
      intro t ht
      exact ENNReal.ofReal_le_ofReal (loss_on_guard linear i (hu t ht) (le_of_not_gt hz))
  have h := lintegral_mono (μ := gaussianReal 0 1) hb
  rw [lintegral_add_right _ (measurable_const.indicator hE), lintegral_indicator_const hE] at h
  exact h.trans (add_le_add (noise_integral s) le_rfl)

#print axioms clip_mem
#print axioms clip_error
#print axioms cubeDecode_neg
#print axioms post_header_correct
#print axioms decode_measurable
#print axioms loss_max
#print axioms loss_on_guard
#print axioms cube_half_ennreal
#print axioms ideal_half
#print axioms noise_integral
#print axioms one_message_upper
end M5.GaussianSlow
