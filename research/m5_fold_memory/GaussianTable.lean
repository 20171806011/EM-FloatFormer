import GaussianFold

/-! Equal-prior Gaussian sheet decisions and the uniform-coordinate lower bound.
The standardized observation is relative to the common boundary. -/
noncomputable section
namespace M5.GaussianTable
open MeasureTheory Set M5.GaussianFold
open scoped ENNReal

def pairLoss (b s t : ℝ) (dec : ℝ → Bool) : ℝ :=
  (∫ z, if dec z then phi (z+(t+b)/s) else phi (z-(t+b)/s)) / 2

/-- The likelihood midpoint works at all radii, even without seeing the radius.
Here 2b is the separation between the near endpoints of the two sheets. -/
theorem pair_threshold (b s : ℝ) :
    (∫ t in (0:ℝ)..1, pairLoss b s t (fun z => decide (0 ≤ z))) =
      ∫ t in (0:ℝ)..1, tail ((t+b)/s) := by
  apply intervalIntegral.integral_congr
  intro t _
  unfold pairLoss
  simp only [decide_eq_true_eq]
  rw [branch_threshold]
  ring

theorem pair_converse {b s : ℝ} (hb : 0 ≤ b) (hs : 0 < s) (dec : ℝ → Bool)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, Integrable
      (fun z => if dec z then phi (z+(t+b)/s) else phi (z-(t+b)/s)))
    (hr : IntervalIntegrable (fun t => pairLoss b s t dec) volume 0 1) :
    (∫ t in (0:ℝ)..1, tail ((t+b)/s)) ≤ ∫ t in (0:ℝ)..1, pairLoss b s t dec := by
  apply intervalIntegral.integral_mono_on (f := fun t => tail ((t+b)/s)) zero_le_one
    ((tail_continuous.comp ((continuous_id.add continuous_const).div_const s)).intervalIntegrable _ _) hr
  intro t ht
  have h := branch_optimal (div_nonneg (add_nonneg ht.1 hb) hs.le) dec (hi _ ht)
  unfold pairLoss
  linarith

theorem gap_upper {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    (∫ t in (0:ℝ)..1, tail ((t+b)/s)) ≤ phi (b/s)/(b/s) := by
  have h := intervalIntegral.integral_mono_on (f := fun t => tail ((t+b)/s)) zero_le_one
    ((tail_continuous.comp ((continuous_id.add continuous_const).div_const s)).intervalIntegrable 0 1)
    (intervalIntegrable_const (b := (1:ℝ)) (c := tail (b/s)) (a := (0:ℝ)) (μ := volume))
    (fun t ht => tail_antitone (div_le_div_of_nonneg_right (by linarith [ht.1]) hs.le))
  have hc : (∫ t in (0:ℝ)..1, tail ((t+b)/s)) ≤ tail (b/s) := by simpa using h
  exact hc.trans (guarded_crossing (div_pos hb hs))

theorem gap_exact (b : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ t in (0:ℝ)..1, tail ((t+b)/s)) =
      s * (phi (b/s) - b/s * tail (b/s) -
        phi ((1+b)/s) + (1+b)/s * tail ((1+b)/s)) := by
  rw [intervalIntegral.integral_comp_add_right (fun t => tail (t/s)) b, zero_add,
    intervalIntegral.integral_comp_div tail hs.ne', smul_eq_mul,
    ← intervalIntegral.integral_interval_sub_left (tail_continuous.intervalIntegrable 0 _)
      (tail_continuous.intervalIntegrable 0 _), integrated_tail, integrated_tail]
  ring

/-- Joint coordinate loss in received coordinate y and unsigned standardized
noise z. The two signs have their original N(0,1) density. -/
def coordDensity (s y z estimate : ℝ) : ℝ :=
  ((if y-s*z ∈ Icc (0:ℝ) 1 then (estimate-(y-s*z))^2 else 0) +
    (if y+s*z ∈ Icc (0:ℝ) 1 then (estimate-(y+s*z))^2 else 0)) * phi z

def coordRisk (s : ℝ) (dec : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ∫⁻ z in Ici (0:ℝ), ENNReal.ofReal (coordDensity s y z (dec y))

/-- Every estimator pays at least the truncated second Gaussian moment on
the interior of the sheet. Taking A large after sending s to zero makes
the lower coefficient tend to the full standard Gaussian second moment. -/
theorem interior_lower {s A : ℝ} (hs : 0 ≤ s) (dec : ℝ → ℝ) :
    (∫⁻ z in Icc (0:ℝ) A, ENNReal.ofReal (2*(s*z)^2 * phi z)) *
      ENNReal.ofReal (1-2*s*A) ≤ coordRisk s dec := by
  let J := Icc (s*A) (1-s*A)
  let k := ∫⁻ z in Icc (0:ℝ) A, ENNReal.ofReal (2*(s*z)^2 * phi z)
  have point (y : ℝ) (hy : y ∈ J) :
      k ≤ ∫⁻ z in Ici (0:ℝ), ENNReal.ofReal (coordDensity s y z (dec y)) := by
    refine le_trans (b := ∫⁻ z in Icc (0:ℝ) A, ENNReal.ofReal (coordDensity s y z (dec y))) ?_
      (lintegral_mono_set Icc_subset_Ici_self)
    apply setLIntegral_mono' measurableSet_Icc
    intro z hz
    have hsz := mul_le_mul_of_nonneg_left hz.2 hs
    have hn := mul_nonneg hs hz.1
    have h₁ : y-s*z ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h₂ : y+s*z ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    apply ENNReal.ofReal_le_ofReal
    simp only [coordDensity, ite_eq_left h₁, ite_eq_left h₂]
    apply mul_le_mul_of_nonneg_right _ (phi_pos _).le
    nlinarith [sq_nonneg (dec y - y)]
  calc
    _ = ∫⁻ _ in J, k := by
      rw [setLIntegral_const, Real.volume_Icc]
      congr 2
      ring
    _ ≤ ∫⁻ y in J, ∫⁻ z in Ici (0:ℝ), ENNReal.ofReal (coordDensity s y z (dec y)) :=
      setLIntegral_mono' measurableSet_Icc point
    _ ≤ _ := setLIntegral_le_lintegral _ _

#print axioms pair_threshold
#print axioms pair_converse
#print axioms gap_upper
#print axioms gap_exact
#print axioms interior_lower
end M5.GaussianTable
