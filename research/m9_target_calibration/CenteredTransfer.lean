import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Centered calibration and the diagonal, prior-averaged U5 decision problem.
The calibration residual and target mismatch are adversarial. The squared loss
uses the second moments of the centered signal and uncorrelated feedback noise.
The estimates below allow a separate bound on target mismatch: subtracting a
measured calibration offset alone does not identify a future task offset. -/
namespace M9.Centered

open scoped BigOperators
open Set
noncomputable section

def midpoint (l u : ℝ) := (l + u) / 2
def radius (l u : ℝ) := (u - l) / 2

theorem residual_interval (l u d : ℝ) :
    l ≤ d ∧ d ≤ u ↔ |d - midpoint l u| ≤ radius l u := by
  unfold midpoint radius
  rw [abs_le]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

theorem radius_minimax (l u c : ℝ) (h : l ≤ u) :
    max |l - midpoint l u| |u - midpoint l u| = radius l u ∧
    radius l u ≤ max |l - c| |u - c| := by
  unfold midpoint radius
  constructor
  · rw [abs_of_nonpos (by linarith : l - (l+u)/2 ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ u - (l+u)/2)]
    apply le_antisymm (max_le (by linarith) (by linarith))
    exact le_trans (by linarith) (le_max_right _ _)
  · have hl := (neg_le_abs (l-c)).trans (le_max_left |l-c| |u-c|)
    have hu := (le_abs_self (u-c)).trans (le_max_right |l-c| |u-c|)
    linarith

theorem energy_radius {J : Type*} [Fintype J] (l u d : J → ℝ)
    (hd : ∀ j, l j ≤ d j ∧ d j ≤ u j) :
    (∑ j, (d j - midpoint (l j) (u j)) ^ 2) ≤ ∑ j, radius (l j) (u j) ^ 2 := by
  apply Finset.sum_le_sum
  intro j _
  have h := (residual_interval _ _ _).mp (hd j)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

theorem energy_radius_attained {J : Type*} [Fintype J] (l u : J → ℝ) :
    (∑ j, (u j - midpoint (l j) (u j)) ^ 2) = ∑ j, radius (l j) (u j) ^ 2 := by
  apply Finset.sum_congr rfl
  intro j _
  unfold midpoint radius
  ring

theorem norm_half_width {J : Type*} [Fintype J] (l u : J → ℝ) :
    Real.sqrt (∑ j, radius (l j) (u j) ^ 2) =
      Real.sqrt (∑ j, (u j - l j) ^ 2) / 2 := by
  have h : (∑ j, radius (l j) (u j) ^ 2) = (1/2 : ℝ)^2 * ∑ j, (u j - l j)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold radius
    ring
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

theorem origin_comparison {J : Type*} [Fintype J] (l u : J → ℝ)
    (h : ∀ j, l j ≤ u j) :
    (∑ j, radius (l j) (u j)^2) ≤ ∑ j, (max |l j| |u j|)^2 := by
  apply Finset.sum_le_sum
  intro j _
  have hj := (radius_minimax _ _ 0 (h j)).2
  simp only [sub_zero] at hj
  exact pow_le_pow_left₀ (by unfold radius; linarith [h j]) hj 2

theorem origin_radius_identity (l u : ℝ) (h : l ≤ u) :
    max |l| |u| = radius l u + |midpoint l u| := by
  unfold midpoint radius
  by_cases hp : 0 ≤ (l+u)/2
  · rw [abs_of_nonneg hp, abs_of_nonneg (by linarith : 0 ≤ u),
      max_eq_right (abs_le.mpr ⟨by linarith, h⟩)]
    ring
  · rw [abs_of_nonpos (le_of_not_ge hp), abs_of_nonpos (by linarith : l ≤ 0),
      max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
    ring

theorem signed_origin_strict {J : Type*} [Fintype J] (l u : J → ℝ)
    (h : ∀ j, l j ≤ u j) (hne : ∃ j, midpoint (l j) (u j) ≠ 0) :
    (∑ j, radius (l j) (u j)^2) < ∑ j, (max |l j| |u j|)^2 := by
  obtain ⟨i, hi⟩ := hne
  have hn j : 0 ≤ radius (l j) (u j) := by unfold radius; linarith [h j]
  apply Finset.sum_lt_sum
  · intro j _
    rw [origin_radius_identity _ _ (h j)]
    exact pow_le_pow_left₀ (hn j) (le_add_of_nonneg_right (abs_nonneg _)) 2
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [origin_radius_identity _ _ (h i)]
    have hp := abs_pos.mpr hi
    nlinarith [mul_nonneg (hn i) hp.le, sq_pos_of_pos hp]
theorem positive_origin_strict {J : Type*} [Fintype J] (l u : J → ℝ)
    (hl : ∀ j, 0 ≤ l j) (hu : ∀ j, l j ≤ u j) (hp : ∃ j, 0 < l j) :
    (∑ j, radius (l j) (u j)^2) < ∑ j, u j ^ 2 := by
  obtain ⟨i, hi⟩ := hp
  apply Finset.sum_lt_sum
  · intro j _
    apply pow_le_pow_left₀ <;> unfold radius <;> linarith [hl j, hu j]
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    exact pow_lt_pow_left₀ (by unfold radius; linarith [hu i])
      (by unfold radius; linarith [hu i]) (by decide)

/-- Each noisy complex measurement supplies a closed disk at the query point. -/
def lens {I : Type*} (y : I → ℂ) (s : I → ℝ) : Set ℂ :=
  {z | ∀ i, ‖z - y i‖ ≤ s i}

theorem complex_envelope {X I : Type*} (D : X → X → ℝ) (loc : I → X)
    (δ : X → ℂ) (y : I → ℂ) (L e : ℝ)
    (hLip : ∀ x z, ‖δ x - δ z‖ ≤ L * D x z)
    (hobs : ∀ i, ‖δ (loc i) - y i‖ ≤ e) (x : X) :
    δ x ∈ lens y (fun i => e + L * D x (loc i)) := by
  intro i
  calc
    ‖δ x - y i‖ ≤ ‖δ x - δ (loc i)‖ + ‖δ (loc i) - y i‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith [hLip x (loc i), hobs i]

/-- A nonempty bounded complex set has a smallest enclosing disk. Optimize
the radius on the compact feasible set of center-radius pairs below one witness. -/
theorem smallest_disk (S : Set ℂ) (hne : S.Nonempty) (p : ℂ) (R : ℝ)
    (hR : ∀ z ∈ S, ‖z-p‖ ≤ R) :
    ∃ c : ℂ, ∃ r : ℝ, 0 ≤ r ∧ (∀ z ∈ S, ‖z-c‖ ≤ r) ∧
      ∀ c' : ℂ, ∀ r' : ℝ, (∀ z ∈ S, ‖z-c'‖ ≤ r') → r ≤ r' := by
  obtain ⟨z₀, hz₀⟩ := hne
  let K := (Metric.closedBall z₀ R) ×ˢ Icc (0 : ℝ) R
  let F : Set (ℂ × ℝ) := {q | ∀ z ∈ S, ‖z - q.1‖ ≤ q.2}
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hF : IsClosed F := by
    change IsClosed {q : ℂ × ℝ | ∀ z, ∀ _ : z ∈ S, ‖z - q.1‖ ≤ q.2}
    simp only [ofPred_forall]
    exact isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_le ((continuous_const.sub continuous_fst).norm) continuous_snd
  have memK (c : ℂ) (t : ℝ) (ht : t ≤ R) (hf : (c,t) ∈ F) : (c,t) ∈ K := by
    have h := hf z₀ hz₀
    refine ⟨?_, (norm_nonneg _).trans h, ht⟩
    change dist c z₀ ≤ R
    rw [dist_comm, dist_eq_norm]
    exact h.trans ht
  have hp : (p,R) ∈ F := hR
  obtain ⟨q, hq, hm⟩ := (hK.inter_right hF).exists_isMinOn
    (show (K ∩ F).Nonempty from ⟨(p,R), memK p R le_rfl hp, hp⟩) continuous_snd.continuousOn
  refine ⟨q.1, q.2, hq.1.2.1, hq.2, ?_⟩
  intro c t ht
  by_cases h : t ≤ R
  · exact hm ⟨memK c t h ht, ht⟩
  · exact hq.1.2.2.trans (le_of_not_ge h)

theorem complex_lens_center {I : Type*} (i : I) (y : I → ℂ) (s : I → ℝ)
    (h : (lens y s).Nonempty) :
    ∃ c : ℂ, ∃ r : ℝ, 0 ≤ r ∧ (∀ z ∈ lens y s, ‖z-c‖ ≤ r) ∧
      ∀ c' : ℂ, ∀ r' : ℝ, (∀ z ∈ lens y s, ‖z-c'‖ ≤ r') → r ≤ r' :=
  smallest_disk _ h (y i) (s i) (fun _ hz => hz i)

theorem disk_product_energy {J : Type*} [Fintype J] (r : J → ℝ) (hr : ∀ j, 0 ≤ r j) :
    (∀ z : J → ℂ, (∀ j, ‖z j‖ ≤ r j) → (∑ j, ‖z j‖^2) ≤ ∑ j, (r j)^2) ∧
    (∀ j, ‖(r j : ℂ)‖ ≤ r j) ∧ (∑ j, ‖(r j : ℂ)‖^2) = ∑ j, (r j)^2 := by
  have he j : ‖(r j : ℂ)‖ = r j := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr j)]
  exact ⟨fun z hz => Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hz j) 2,
    fun j => (he j).le, Finset.sum_congr rfl fun j _ => by rw [he]⟩

/-- MSE when the bias difference is adversarially aligned. The signal prior
variance is a, the observation noise variance is v, and b bounds target bias. -/
def risk (a v r b w : ℝ) := a*(1-w)^2 + v*w^2 + (w*r+b)^2
def curvature (a v r : ℝ) := a + v + r^2
def gain (a r b : ℝ) := a - r*b
def weight (m g : ℝ) := max g 0 / m
def quad (C m g w : ℝ) := C + m*w^2 - 2*g*w

theorem risk_identity (a v r b w : ℝ) :
    risk a v r b w = quad (a+b^2) (curvature a v r) (gain a r b) w := by
  unfold risk quad curvature gain
  ring

theorem quadratic_minimax (C m g : ℝ) (hm : 0 ≤ m) (hg : g ≤ m) :
    0 ≤ weight m g ∧ weight m g ≤ 1 ∧
    quad C m g (weight m g) = C - (max g 0)^2/m ∧
    (∀ w, 0 ≤ w → quad C m g (weight m g) ≤ quad C m g w) ∧
    (quad C m g (weight m g) < C ↔ 0 < g) := by
  by_cases h : 0 < g
  · have hM : 0 < m := lt_of_lt_of_le h hg
    have hn := ne_of_gt hM
    unfold weight quad
    rw [max_eq_left h.le]
    have he : C + m * (g/m)^2 - 2*g*(g/m) = C - g^2/m := by field_simp; ring
    refine ⟨div_nonneg h.le hm, (div_le_one hM).2 hg, he, ?_, ?_⟩
    · intro w _
      have hid : C + m*w^2 - 2*g*w - (C - g^2/m) = m*(w-g/m)^2 := by field_simp; ring
      nlinarith only [he, hid, mul_nonneg hm (sq_nonneg (w-g/m))]
    · rw [he]
      exact iff_of_true (sub_lt_self _ (div_pos (sq_pos_of_pos h) hM)) h
  · have hg0 := le_of_not_gt h
    simp only [weight, max_eq_right hg0, zero_div, quad, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero, sub_zero, le_refl, zero_le_one, true_and, lt_self_iff_false]
    refine ⟨?_, ?_⟩
    · intro w hw
      nlinarith only [mul_nonneg hm (sq_nonneg w), mul_nonpos_of_nonpos_of_nonneg hg0 hw]
    · exact iff_of_false id h

/-- Upper bound and a single simultaneous attaining adversary for the complex
product. Confining the adversary to the real diameter gives the signed case. -/
def productMSE {J : Type*} [Fintype J] (a v w : J → ℝ) (z t : J → ℂ) :=
  ∑ j, (a j*(1-w j)^2 + v j*(w j)^2 + ‖(w j : ℂ)*z j - t j‖^2)

theorem product_worst_case {J : Type*} [Fintype J] (a v r b w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hr : ∀ j, 0 ≤ r j) (hb : ∀ j, 0 ≤ b j) :
    (∀ z t, (∀ j, ‖z j‖ ≤ r j) → (∀ j, ‖t j‖ ≤ b j) →
      productMSE a v w z t ≤ ∑ j, risk (a j) (v j) (r j) (b j) (w j)) ∧
    productMSE a v w (fun j => (r j : ℂ)) (fun j => -(b j : ℂ)) =
      ∑ j, risk (a j) (v j) (r j) (b j) (w j) := by
  constructor
  · intro z t hz ht
    apply Finset.sum_le_sum
    intro j _
    unfold risk
    apply add_le_add_right
    apply pow_le_pow_left₀ (norm_nonneg _)
    calc
      ‖(w j : ℂ)*z j - t j‖ ≤ ‖(w j : ℂ)*z j‖ + ‖t j‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw j)]
        exact add_le_add (mul_le_mul_of_nonneg_left (hz j) (hw j)) (ht j)
  · apply Finset.sum_congr rfl
    intro j _
    unfold risk
    rw [sub_neg_eq_add, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (add_nonneg (mul_nonneg (hw j) (hr j)) (hb j))]

theorem signed_product_worst_case {J : Type*} [Fintype J] (a v r b w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hr : ∀ j, 0 ≤ r j) (hb : ∀ j, 0 ≤ b j) :
    (∀ z t : J → ℝ, (∀ j, |z j| ≤ r j) → (∀ j, |t j| ≤ b j) →
      productMSE a v w (fun j => (z j : ℂ)) (fun j => (t j : ℂ)) ≤
        ∑ j, risk (a j) (v j) (r j) (b j) (w j)) ∧
    productMSE a v w (fun j => (r j : ℂ)) (fun j => -(b j : ℂ)) =
      ∑ j, risk (a j) (v j) (r j) (b j) (w j) := by
  obtain ⟨h, e⟩ := product_worst_case a v r b w hw hr hb
  exact ⟨fun z t hz ht => h _ _ (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hz)
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using ht), e⟩

/-- Pointwise comparison with the anchor under the *same* target mismatch.
Both extremes are attained by the same real corner also inside the disk product. -/
theorem product_worst_excess {J : Type*} [Fintype J] (a v r b w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hr : ∀ j, 0 ≤ r j) (hb : ∀ j, 0 ≤ b j) :
    let excess := fun z t => productMSE a v w z t - productMSE a v (fun _ => 0) z t
    let E := ∑ j, (risk (a j) (v j) (r j) (b j) (w j) - risk (a j) (v j) (r j) (b j) 0)
    (∀ z t, (∀ j, ‖z j‖ ≤ r j) → (∀ j, ‖t j‖ ≤ b j) → excess z t ≤ E) ∧
    excess (fun j => (r j : ℂ)) (fun j => -(b j : ℂ)) = E := by
  dsimp only
  constructor
  · intro z t hz ht
    unfold productMSE
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    have hn : ‖(w j : ℂ)*z j - t j‖ ≤ w j*r j + ‖t j‖ := by
      apply (norm_sub_le _ _).trans
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw j)]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (hz j) (hw j)) _
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    simp only [risk, Complex.ofReal_zero, zero_mul, zero_sub, norm_neg]
    nlinarith only [hs, mul_le_mul_of_nonneg_left (ht j) (mul_nonneg (hw j) (hr j))]
  · rw [(product_worst_case a v r b w hw hr hb).2,
      (product_worst_case a v r b (fun _ => 0) (fun _ => le_rfl) hr hb).2,
      Finset.sum_sub_distrib]

theorem scalar_minimax (a v r b : ℝ) (ha : 0 ≤ a) (hv : 0 ≤ v) (hr : 0 ≤ r) (hb : 0 ≤ b) :
    let m := curvature a v r
    let g := gain a r b
    0 ≤ weight m g ∧ weight m g ≤ 1 ∧
    risk a v r b (weight m g) = a+b^2-(max g 0)^2/m ∧
    (∀ w, 0 ≤ w → risk a v r b (weight m g) ≤ risk a v r b w) ∧
    (risk a v r b (weight m g) < risk a v r b 0 ↔ r*b < a) := by
  dsimp only
  have h := quadratic_minimax (a+b^2) (curvature a v r) (gain a r b)
    (by unfold curvature; linarith [sq_nonneg r])
    (by unfold gain curvature; linarith [sq_nonneg r, mul_nonneg hr hb])
  simpa only [risk_identity, quad, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero,
    gain, sub_pos] using h

theorem pooled_risk {J : Type*} [Fintype J] (a v r b : J → ℝ) (w : ℝ) :
    (∑ j, risk (a j) (v j) (r j) (b j) w) = quad (∑ j, (a j+(b j)^2))
      (∑ j, curvature (a j) (v j) (r j)) (∑ j, gain (a j) (r j) (b j)) w := by
  simp only [risk_identity, quad, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]

theorem pooled_minimax {J : Type*} [Fintype J] (a v r b : J → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hv : ∀ j, 0 ≤ v j) (hr : ∀ j, 0 ≤ r j) (hb : ∀ j, 0 ≤ b j) :
    let C := ∑ j, (a j+(b j)^2)
    let m := ∑ j, curvature (a j) (v j) (r j)
    let g := ∑ j, gain (a j) (r j) (b j)
    let R := fun w => ∑ j, risk (a j) (v j) (r j) (b j) w
    0 ≤ weight m g ∧ weight m g ≤ 1 ∧ R (weight m g) = C - (max g 0)^2/m ∧
      (∀ w, 0 ≤ w → R (weight m g) ≤ R w) ∧ (R (weight m g) < R 0 ↔ 0 < g) := by
  dsimp only
  simp only [pooled_risk]
  have h := quadratic_minimax (∑ j, (a j+(b j)^2)) (∑ j, curvature (a j) (v j) (r j))
    (∑ j, gain (a j) (r j) (b j))
    (Finset.sum_nonneg fun j _ => by unfold curvature; linarith [ha j, hv j, sq_nonneg (r j)])
    (Finset.sum_le_sum fun j _ => by
      unfold gain curvature
      linarith [sq_nonneg (r j), hv j, mul_nonneg (hr j) (hb j)])
  simpa only [quad, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero] using h

theorem coordinate_minimax {J : Type*} [Fintype J] (a v r b : J → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hv : ∀ j, 0 ≤ v j) (hr : ∀ j, 0 ≤ r j) (hb : ∀ j, 0 ≤ b j) :
    let m := fun j => curvature (a j) (v j) (r j)
    let g := fun j => gain (a j) (r j) (b j)
    let w := fun j => weight (m j) (g j)
    let R := fun (f : J → ℝ) => ∑ j, risk (a j) (v j) (r j) (b j) (f j)
    (∀ j, 0 ≤ w j ∧ w j ≤ 1) ∧ R w = ∑ j, (a j+(b j)^2 - (max (g j) 0)^2/(m j)) ∧
      (∀ f, (∀ j, 0 ≤ f j) → R w ≤ R f) ∧ (R w < R (fun _ => 0) ↔ ∃ j, r j*b j < a j) := by
  dsimp only
  have h := fun j => scalar_minimax (a j) (v j) (r j) (b j) (ha j) (hv j) (hr j) (hb j)
  refine ⟨fun j => ⟨(h j).1, (h j).2.1⟩, Finset.sum_congr rfl fun j _ => (h j).2.2.1,
    fun f hf => Finset.sum_le_sum fun j _ => (h j).2.2.2.1 _ (hf j), ?_⟩
  constructor
  · intro hlt
    by_contra! hn
    apply not_lt_of_ge _ hlt
    apply Finset.sum_le_sum
    intro j _
    exact le_of_not_gt fun hj => (not_lt_of_ge (hn j)) ((h j).2.2.2.2.mp hj)
  · rintro ⟨i, hi⟩
    exact Finset.sum_lt_sum (fun j _ => (h j).2.2.2.1 0 le_rfl)
      ⟨i, Finset.mem_univ _, (h i).2.2.2.2.mpr hi⟩

/-- U5 one-dimensional BA gate with residual target coupling b = L r. -/
theorem ba_gate_monotone (a L r B : ℝ) (hL : 0 ≤ L) (hr : 0 ≤ r) (h : r ≤ B) :
    L*B^2 < a → r*(L*r) < a := by
  intro hB
  have hsq := pow_le_pow_left₀ hr h 2
  nlinarith [mul_le_mul_of_nonneg_left hsq hL]

theorem fixed_target_gate_monotone (a r B b : ℝ) (hb : 0 ≤ b) (h : r ≤ B) :
    0 < gain a B b → 0 < gain a r b := by
  intro hB
  unfold gain at hB ⊢
  linarith [mul_le_mul_of_nonneg_right h hb]

/-- With a strict radius gap, the set of certified squared-budget thresholds
has a strict inclusion. The midpoint threshold supplies an explicit new task. -/
theorem energy_gate_extension (q Q : ℝ) (h : q < Q) :
    (∀ τ, Q < τ → q < τ) ∧ q < (q+Q)/2 ∧ ¬ Q < (q+Q)/2 := by
  exact ⟨fun _ hτ => h.trans hτ, by linarith, by linarith⟩

theorem strict_gate_witness :
    radius 9 11 * (1 * radius 9 11) < 4 ∧ ¬ (1*(11:ℝ)^2 < 4) := by
  norm_num [radius]

/-- Only the observation offset is subtracted here. The same raw U5 target
mismatch bound 11 is retained on both sides of the comparison. -/
theorem fixed_target_gate_witness :
    gain 12 (radius 9 11) 11 > 0 ∧ gain 12 11 11 ≤ 0 := by
  norm_num [gain, radius]

theorem signed_upper_counterexample :
    (0:ℝ) < 1 ∧ (1:ℝ)^2 + 1^2 < (radius (-9) 1)^2 + (radius 1 1)^2 := by
  norm_num [radius]

end
end M9.Centered

open M9.Centered
#print axioms residual_interval
#print axioms radius_minimax
#print axioms energy_radius
#print axioms energy_radius_attained
#print axioms norm_half_width
#print axioms origin_comparison
#print axioms origin_radius_identity
#print axioms signed_origin_strict
#print axioms positive_origin_strict
#print axioms complex_envelope
#print axioms smallest_disk
#print axioms complex_lens_center
#print axioms disk_product_energy
#print axioms risk_identity
#print axioms quadratic_minimax
#print axioms product_worst_case
#print axioms signed_product_worst_case
#print axioms product_worst_excess
#print axioms scalar_minimax
#print axioms pooled_risk
#print axioms pooled_minimax
#print axioms coordinate_minimax
#print axioms ba_gate_monotone
#print axioms fixed_target_gate_monotone
#print axioms energy_gate_extension
#print axioms strict_gate_witness
#print axioms fixed_target_gate_witness
#print axioms signed_upper_counterexample
