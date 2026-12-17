import GaussianFold

/-! An untagged first reading, and an interior lower bound for two adaptive
Gaussian reads. Coordinates of the observations are in units of their noise SD. -/
noncomputable section
namespace M5.GaussianProtocol
open MeasureTheory Set M5.GaussianFold
open scoped ENNReal

/-- Two equally probable centers need opposite actions. An untagged noisy
square gives the same message for both, even if the radius is revealed. -/
theorem untagged_centers_lower {M : Type*} (action : M → Bool)
    (enc : ℝ → M) {d : ℝ} (hd : 0 < d) (dec : ℝ → ℝ → Bool → ℝ → ℝ)
    (hi : ∀ u ∈ Icc 0 d, ∀ w i, Integrable (signMSE u
      ((if action (enc (u^2+d^3*w)) == i then u else u^3)/d^3) (dec u w i)))
    (hw : ∀ u ∈ Icc 0 d, Integrable (fun w => phi w *
      querySum (fun m i => action m == i) (d^3) u (enc (u^2+d^3*w)) (dec u w)))
    (hr : IntervalIntegrable (fun u => ∫ w, phi w *
      querySum (fun m i => action m == i) (d^3) u (enc (u^2+d^3*w)) (dec u w)) volume 0 d) :
    (2 * tail 1 / 3) * d^3 ≤ ∫ u in (0:ℝ)..d, ∫ w, phi w *
      querySum (fun m i => action m == i) (d^3) u (enc (u^2+d^3*w)) (dec u w) := by
  apply uncovered_menu_lower (fun m i => action m == i) _ hd
    (fun u w => enc (u^2+d^3*w)) dec hi hw hr
  intro m
  exact ⟨!(action m), by cases action m <;> rfl⟩

def sampleLoss (u a : ℝ) (b : ℝ → ℝ) (dec : ℝ → ℝ → ℝ) (w z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((dec w z-u)^2 * (phi (w-a) * phi (z-b w)))

def twoReadRisk (u a : ℝ) (b : ℝ → ℝ) (dec : ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ w, ∫⁻ z, sampleLoss u a b dec w z

theorem on_unit_interval (f : ℝ → ℝ≥0∞) (a : ℝ) (k : ℝ≥0∞)
    (h : ∀ y ∈ Icc a (a+1), k ≤ f y) : k ≤ ∫⁻ y, f y := by
  calc
    k = ∫⁻ _ in Icc a (a+1), k := by simp [Real.volume_Icc]
    _ ≤ ∫⁻ y in Icc a (a+1), f y := setLIntegral_mono' measurableSet_Icc h
    _ ≤ _ := setLIntegral_le_lintegral _ _

theorem density_floor {y a b : ℝ} (hy : y ∈ Icc a (a+1)) (h : |a-b| ≤ 3) :
    phi 4 ≤ phi (y-b) := by
  have hh := abs_le.mp h
  have lo : -4 ≤ y-b := by linarith [hy.1]
  have up : y-b ≤ 4 := by linarith [hy.2]
  unfold phi
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr up) (show 0 ≤ y-b+4 by linarith)]

/-- Two arbitrary signals u,v with each mean separation at most three
standard deviations. The second mean can depend on the first observation,
so the lower bound includes an encoder selecting a follow-up action. -/
theorem adaptive_pair_floor (u v a a' : ℝ) (b b' : ℝ → ℝ) (dec : ℝ → ℝ → ℝ)
    (h₀ : |a-a'| ≤ 3) (h₁ : ∀ w, |b w-b' w| ≤ 3)
    (hm : ∀ w, Measurable (sampleLoss u a b dec w))
    (hi : Measurable (fun w => ∫⁻ z, sampleLoss u a b dec w z)) :
    ENNReal.ofReal ((u-v)^2 / 2 * (phi 4)^2) ≤
      twoReadRisk u a b dec + twoReadRisk v a' b' dec := by
  unfold twoReadRisk
  rw [← lintegral_add_left hi]
  apply on_unit_interval _ a
  intro w hw
  rw [← lintegral_add_left (hm w)]
  apply on_unit_interval _ (b w)
  intro z hz
  have product_bound (m n : ℝ) (hw' : phi 4 ≤ phi (w-m)) (hz' : phi 4 ≤ phi (z-n)) :
      (phi 4)^2 ≤ phi (w-m)*phi (z-n) := by
    rw [sq]
    exact mul_le_mul hw' hz' (phi_pos _).le (phi_pos _).le
  have p := product_bound a (b w) (density_floor hw (by simp)) (density_floor hz (by simp))
  have p' := product_bound a' (b' w) (density_floor hw h₀) (density_floor hz (h₁ w))
  unfold sampleLoss
  rw [← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (mul_nonneg (phi_pos _).le (phi_pos _).le))
    (mul_nonneg (sq_nonneg _) (mul_nonneg (phi_pos _).le (phi_pos _).le))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((dec w z-u)^2 + (dec w z-v)^2) * (phi 4)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith only [sq_nonneg (2*dec w z-u-v)]
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left p (sq_nonneg _))
        (mul_le_mul_of_nonneg_left p' (sq_nonneg _))

#print axioms untagged_centers_lower
#print axioms on_unit_interval
#print axioms density_floor
#print axioms adaptive_pair_floor
end M5.GaussianProtocol
