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

theorem kernel_lower {x s : ℝ} (hs : 0 < s) (hx : |x| ≤ s) :
    phi 1 / s ≤ phi (x/s) / s := by
  apply div_le_div_of_nonneg_right _ hs.le
  have h := abs_le.mp hx
  have h₁ : -1 ≤ x/s := (le_div_iff₀ hs).2 (by linarith [h.1])
  have h₂ : x/s ≤ 1 := (div_le_iff₀ hs).2 (by linarith [h.2])
  unfold phi
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (by linarith : 0 ≤ x/s+1)]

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
      exact kernel_lower hs (near t ht)
    _ ≤ _ := lintegral_mono_set (Icc_subset_Icc hl hr)

variable {H M : Type} [DecidableEq H]

def error (j : H → ℕ) (m : H → M) (d : M → ℝ → H) (s : ℝ) (i : H) : ℝ≥0∞ :=
  ∫⁻ y, if d (m i) y = i then 0 else likelihood (j i) s y

def fullRisk (j : H → ℕ) (m : H → M) (d : M → ℝ → H × ℝ) (s : ℝ) (i : H) : ℝ≥0∞ :=
  ∫⁻ y, ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal
    (((if (d (m i) y).1 = i then 0 else 1) + ((d (m i) y).2-t)^2) *
      (phi ((y-((j i:ℝ)+t))/s)/s))

theorem error_le_full (j : H → ℕ) (m : H → M) (d : M → ℝ → H × ℝ)
    {s : ℝ} (hs : 0 < s) (i : H) :
    error j m (fun k y => (d k y).1) s i ≤ fullRisk j m d s i := by
  apply lintegral_mono
  intro y
  dsimp only
  split
  · exact zero_le _
  · rename_i miss
    apply lintegral_mono
    intro t
    apply ENNReal.ofReal_le_ofReal
    simp only [ite_eq_right miss]
    exact le_mul_of_one_le_left (div_nonneg (phi_pos _).le hs.le)
      (by linarith [sq_nonneg ((d (m i) y).2-t)])

theorem full_coordinate_floor (j : H → ℕ) (m : H → M) (d : M → ℝ → H × ℝ)
    {s : ℝ} (hs : 0 < s) (small : s ≤ 1/4) (i : H) :
    ENNReal.ofReal (phi 1*s^2/32) ≤ fullRisk j m d s i := by
  let a : ℝ := j i
  let J := Icc (a+1/4) (a+1/2)
  let f := fun y t : ℝ => ENNReal.ofReal
    (((if (d (m i) y).1=i then 0 else 1) + ((d (m i) y).2-t)^2) * (phi ((y-(a+t))/s)/s))
  have point (y : ℝ) (hy : y ∈ J) :
      ENNReal.ofReal (phi 1*s^2/8) ≤ ∫⁻ t in Icc (0:ℝ) 1, f y t := by
    let b := y-a
    let v := (d (m i) y).2
    have h₁ : 1/4 ≤ b := by dsimp [b]; linarith [hy.1]
    have h₂ : b ≤ 1/2 := by dsimp [b]; linarith [hy.2]
    obtain ⟨l,hl,hr,far,near⟩ : ∃ l : ℝ, 0 ≤ l ∧ l+s/2 ≤ 1 ∧
        (∀ t ∈ Icc l (l+s/2), s/2 ≤ |v-t|) ∧ (∀ t ∈ Icc l (l+s/2), |y-(a+t)| ≤ s) := by
      by_cases h : b ≤ v
      · refine ⟨b-s, by linarith, by linarith, ?_, ?_⟩
        · intro t ht; exact (by linarith [ht.2] : s/2 ≤ v-t).trans (le_abs_self _)
        · intro t ht; dsimp [b] at *; exact abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      · refine ⟨b+s/2, by linarith, by linarith, ?_, ?_⟩
        · intro t ht; exact (by linarith [ht.1] : s/2 ≤ -(v-t)).trans (neg_le_abs _)
        · intro t ht; dsimp [b] at *; exact abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    calc
      _ = ∫⁻ _ in Icc l (l+s/2), ENNReal.ofReal ((s/2)^2*(phi 1/s)) := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul
          (mul_nonneg (sq_nonneg _) (div_nonneg (phi_pos _).le hs.le))]
        congr 1; field_simp; ring
      _ ≤ ∫⁻ t in Icc l (l+s/2), f y t := by
        apply setLIntegral_mono' measurableSet_Icc
        intro t ht
        apply ENNReal.ofReal_le_ofReal
        have hv := pow_le_pow_left₀ (by positivity : 0 ≤ s/2) (far t ht) 2
        rw [sq_abs] at hv
        have nonneg : (0:ℝ) ≤ (if (d (m i) y).1=i then 0 else 1) := by split <;> norm_num
        exact mul_le_mul (le_trans hv (le_add_of_nonneg_left nonneg)) (kernel_lower hs (near t ht))
          (div_nonneg (phi_pos _).le hs.le) (add_nonneg nonneg (sq_nonneg _))
      _ ≤ _ := lintegral_mono_set (Icc_subset_Icc hl hr)
  calc
    _ = ∫⁻ _ in J, ENNReal.ofReal (phi 1*s^2/8) := by
      rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul
        (div_nonneg (mul_nonneg (phi_pos _).le (sq_nonneg _)) (by norm_num))]
      congr 1; ring
    _ ≤ ∫⁻ y in J, ∫⁻ t in Icc (0:ℝ) 1, f y t := setLIntegral_mono' measurableSet_Icc point
    _ ≤ _ := setLIntegral_le_lintegral _ _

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
    gcongr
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

def capacity {Q A : Type} (j : Q → A → H → ℕ) (legal : Q → A → Prop) (K g : ℕ) : Prop :=
  ∃ (enc : H → Fin K) (act : Fin K → Q → A), (∀ m q, legal q (act m q)) ∧
    ∀ q, M5Grid.Gap (fun e => j q (act (enc e) q) e) enc g

/-- A Bayes converse for every legal encoder and menu, including protocols
chosen separately for each noise level. The weights are joint probabilities
of the sheet and question; the inequality also holds for unnormalized weights. -/
theorem budget_converse {Q A : Type} [Fintype H] [Fintype Q]
    (j : Q → A → H → ℕ) (legal : Q → A → Prop) (K g : ℕ) (hg : g=1 ∨ g=2)
    (short : ¬capacity j legal K g) (enc : H → Fin K) (act : Fin K → Q → A)
    (ok : ∀ m q, legal q (act m q)) (d : Q → Fin K → ℝ → H)
    (hm : ∀ q i, MeasurableSet {y | d q (enc i) y = i})
    (prior : Q → H → ℝ≥0∞) {p : ℝ≥0∞} (support : ∀ q i, p ≤ prior q i)
    {s : ℝ} (hs : 0 < s) (small : s ≤ 1) :
    p * (ENNReal.ofReal (phi 1/2) * ENNReal.ofReal ((if g = 1 then 1 else s)/2)) ≤
      ∑ q, ∑ i, prior q i * error (fun e => j q (act (enc e) q) e) enc (d q) s i := by
  classical
  have bad : ¬ ∀ q, M5Grid.Gap (fun e => j q (act (enc e) q) e) enc g :=
    fun h => short ⟨enc,act,ok,h⟩
  obtain ⟨q, hq⟩ := Classical.not_forall.mp bad
  apply le_trans _ (Finset.single_le_sum (f := fun q => ∑ i, prior q i *
    error (fun e => j q (act (enc e) q) e) enc (d q) s i) (by intros; positivity)
    (Finset.mem_univ q))
  apply prior_floor _ _ (support q)
  rcases hg with rfl | rfl
  · simpa using failed_injection _ enc (d q) (hm q) hq hs small
  · simpa using failed_guard _ enc (d q) (hm q) hq hs small

theorem full_budget_converse {Q A : Type} [Fintype H] [Fintype Q]
    (j : Q → A → H → ℕ) (legal : Q → A → Prop) (K g : ℕ) (hg : g=1 ∨ g=2)
    (short : ¬capacity j legal K g) (enc : H → Fin K) (act : Fin K → Q → A)
    (ok : ∀ m q, legal q (act m q)) (d : Q → Fin K → ℝ → H × ℝ)
    (hm : ∀ q i, MeasurableSet {y | (d q (enc i) y).1 = i})
    (prior : Q → H → ℝ≥0∞) {p : ℝ≥0∞} (support : ∀ q i, p ≤ prior q i)
    {s : ℝ} (hs : 0 < s) (small : s ≤ 1) :
    p * (ENNReal.ofReal (phi 1/2) * ENNReal.ofReal ((if g = 1 then 1 else s)/2)) ≤
      ∑ q, ∑ i, prior q i * fullRisk (fun e => j q (act (enc e) q) e) enc (d q) s i := by
  apply (budget_converse j legal K g hg short enc act ok (fun q m y => (d q m y).1)
    hm prior support hs small).trans
  exact Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun i _ =>
    mul_le_mul_right (error_le_full _ _ (d q) hs i) _

#print axioms likelihood_measurable
#print axioms kernel_lower
#print axioms likelihood_lower
#print axioms error_le_full
#print axioms full_coordinate_floor
#print axioms pair_on_interval
#print axioms collision
#print axioms touching
#print axioms failed_guard
#print axioms failed_injection
#print axioms prior_floor
#print axioms budget_converse
#print axioms full_budget_converse
end M5.TableConverse
