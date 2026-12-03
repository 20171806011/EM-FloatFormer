import GaussianFold
import GridRisk

/-! A Gaussian lower bound directly on the effective integer table of any
message/action protocol. Observation likelihoods integrate the unit-uniform
source coordinate, and the losing pair may depend on the entire protocol. -/
noncomputable section
namespace M5.TableConverse
open MeasureTheory Set M5.GaussianFold
open scoped ENNReal

def likelihood (j s y : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (phi ((y-(j+t))/s)/s)

theorem likelihood_measurable (j s : ℝ) : Measurable (likelihood j s) := by
  apply Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ =>
    ENNReal.ofReal (phi ((p.1-(j+p.2))/s)/s))
  exact ((phi_continuous.measurable.comp
    ((measurable_fst.sub (measurable_const.add measurable_snd)).div_const s)).div_const s).ennreal_ofReal

theorem likelihood_lower {j s y l : ℝ} (hs : 0 < s) (hl : 0 ≤ l) (hr : l+s/2 ≤ 1)
    (near : ∀ t ∈ Icc l (l+s/2), |y-(j+t)| ≤ s) :
    ENNReal.ofReal (phi 1/2) ≤ likelihood j s y := by
  calc
    _ = ∫⁻ _ in Icc l (l+s/2), ENNReal.ofReal (phi 1 / s) := by
      rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (div_nonneg (phi_pos 1).le hs.le)]
      congr 1
      field_simp
      ring
    _ ≤ ∫⁻ t in Icc l (l+s/2), ENNReal.ofReal (phi ((y-(j+t))/s)/s) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      apply ENNReal.ofReal_le_ofReal
      apply div_le_div_of_nonneg_right _ hs.le
      have h := abs_le.mp (near t ht)
      have h₁ : -1 ≤ (y-(j+t))/s := (le_div_iff₀ hs).2 (by linarith [h.1])
      have h₂ : (y-(j+t))/s ≤ 1 := (div_le_iff₀ hs).2 (by linarith [h.2])
      unfold phi
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (by linarith : 0 ≤ (y-(j+t))/s+1)]
    _ ≤ _ := lintegral_mono_set (Icc_subset_Icc hl hr)

variable {H M : Type*} [DecidableEq H]

def error (j : H → ℕ) (m : H → M) (d : M → ℝ → H) (s : ℝ) (i : H) : ℝ≥0∞ :=
  ∫⁻ y, if d (m i) y = i then 0 else likelihood (j i) s y

theorem pair_on_interval (j : H → ℕ) (m : H → M) (d : M → ℝ → H)
    {i k : H} (ne : i ≠ k) (same : m i = m k)
    (hm : MeasurableSet {y | d (m i) y = i}) (s a w : ℝ)
    (hi : ∀ y ∈ Icc a (a+w), ENNReal.ofReal (phi 1/2) ≤ likelihood (j i) s y)
    (hk : ∀ y ∈ Icc a (a+w), ENNReal.ofReal (phi 1/2) ≤ likelihood (j k) s y) :
    ENNReal.ofReal (phi 1/2) * ENNReal.ofReal w ≤ error j m d s i + error j m d s k := by
  have hmi : Measurable (fun y => if d (m i) y = i then (0:ℝ≥0∞) else likelihood (j i) s y) :=
    Measurable.ite hm measurable_const (likelihood_measurable _ _)
  unfold error
  rw [← lintegral_add_left hmi]
  calc
    _ = ∫⁻ _ in Icc a (a+w), ENNReal.ofReal (phi 1/2) := by simp [Real.volume_Icc]
    _ ≤ ∫⁻ y in Icc a (a+w), _ := by
      apply setLIntegral_mono' measurableSet_Icc
      intro y hy
      by_cases hit : d (m i) y = i
      · have miss : d (m k) y ≠ k := by rw [← same, hit]; exact ne
        simpa [hit, miss] using hk y hy
      · simp only [ite_eq_right hit]
        exact (hi y hy).trans le_self_add
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- A collision already costs a constant. The bound is for actual label
loss of the two sheets under an arbitrary decision rule. -/
theorem collision (j : H → ℕ) (m : H → M) (d : M → ℝ → H) {i k : H}
    (ne : i ≠ k) (same : m i = m k) (eq : j i = j k)
    (hm : MeasurableSet {y | d (m i) y = i}) {s : ℝ} (hs : 0 < s) (small : s ≤ 1) :
    ENNReal.ofReal (phi 1/2) * ENNReal.ofReal (1/2) ≤ error j m d s i + error j m d s k := by
  apply pair_on_interval j m d ne same hm s (j i)
  all_goals intro y hy
  all_goals try rw [← eq]
  all_goals
    apply likelihood_lower hs (l := y-j i) (by linarith [hy.1]) (by linarith [hy.2])
    intro t ht
    exact abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem touching (j : H → ℕ) (m : H → M) (d : M → ℝ → H) {i k : H}
    (ne : i ≠ k) (same : m i = m k) (eq : j k = j i + 1)
    (hm : MeasurableSet {y | d (m i) y = i}) {s : ℝ} (hs : 0 < s) (small : s ≤ 1) :
    ENNReal.ofReal (phi 1/2) * ENNReal.ofReal (s/2) ≤ error j m d s i + error j m d s k := by
  apply pair_on_interval j m d ne same hm s ((j i:ℝ)+1)
  · intro y hy
    apply likelihood_lower hs (l := 1-s/2) (by linarith) (by linarith)
    intro t ht
    exact abs_le.mpr ⟨by linarith [hy.1, ht.2], by linarith [hy.2, ht.1]⟩
  · intro y hy
    rw [eq, Nat.cast_add, Nat.cast_one]
    apply likelihood_lower hs (l := 0) le_rfl (by linarith)
    intro t ht
    exact abs_le.mpr ⟨by linarith [hy.1, ht.2], by linarith [hy.2, ht.1]⟩

theorem failed_guard (j : H → ℕ) (m : H → M) (d : M → ℝ → H)
    (hm : ∀ i, MeasurableSet {y | d (m i) y = i}) (failed : ¬M5Grid.Gap j m 2)
    {s : ℝ} (hs : 0 < s) (small : s ≤ 1) :
    ∃ i k, i ≠ k ∧ ENNReal.ofReal (phi 1/2) * ENNReal.ofReal (s/2) ≤
      error j m d s i + error j m d s k := by
  classical
  unfold M5Grid.Gap at failed
  simp only [Classical.not_forall, not_or] at failed
  obtain ⟨i,k,ne,same,h₁,h₂⟩ := failed
  rcases (by omega : j i = j k ∨ j k = j i+1 ∨ j i = j k+1) with eq | eq | eq
  · refine ⟨i,k,ne,le_trans ?_ (collision j m d ne same eq (hm i) hs small)⟩
    gcongr <;> linarith
  · exact ⟨i,k,ne,touching j m d ne same eq (hm i) hs small⟩
  · exact ⟨k,i,ne.symm,touching j m d ne.symm same.symm eq (hm k) hs small⟩

theorem failed_injection (j : H → ℕ) (m : H → M) (d : M → ℝ → H)
    (hm : ∀ i, MeasurableSet {y | d (m i) y = i}) (failed : ¬M5Grid.Gap j m 1)
    {s : ℝ} (hs : 0 < s) (small : s ≤ 1) :
    ∃ i k, i ≠ k ∧ ENNReal.ofReal (phi 1/2) * ENNReal.ofReal (1/2) ≤
      error j m d s i + error j m d s k := by
  classical
  unfold M5Grid.Gap at failed
  simp only [Classical.not_forall, not_or] at failed
  obtain ⟨i,k,ne,same,h₁,h₂⟩ := failed
  exact ⟨i,k,ne,collision j m d ne same (by omega) (hm i) hs small⟩

/-- Sum the loss in the actual finite prior. Each losing pair can depend on
the protocol. The risk may also include a nonnegative coordinate loss. -/
theorem prior_floor [Fintype H] (prior loss : H → ℝ≥0∞) {p c : ℝ≥0∞}
    (support : ∀ i, p ≤ prior i) (pair : ∃ i k, i ≠ k ∧ c ≤ loss i + loss k) :
    p*c ≤ ∑ i, prior i * loss i := by
  classical
  obtain ⟨i,k,ne,h⟩ := pair
  calc
    _ ≤ p * (loss i + loss k) := by gcongr
    _ = p*loss i + p*loss k := mul_add _ _ _
    _ ≤ prior i * loss i + prior k * loss k := by gcongr <;> apply support
    _ = ∑ a ∈ ({i,k}:Finset H), prior a * loss a := by simp [ne]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp)

#print axioms likelihood_measurable
#print axioms likelihood_lower
#print axioms pair_on_interval
#print axioms collision
#print axioms touching
#print axioms failed_guard
#print axioms failed_injection
#print axioms prior_floor
end M5.TableConverse
