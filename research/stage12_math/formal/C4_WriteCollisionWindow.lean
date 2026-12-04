import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# EM-FloatFormer Stage 12 Math: Conjecture 4 Formal Suite (`Stage12Math.C4`)

Machine-checked Lean 4.36.0 (`mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
formalization of Conjecture 4 (jointly audited with GPT-6.2-Astra `ultra`),
compiled with `-DwarningAsError=true` and audited strictly against
`{propext, Classical.choice, Quot.sound}`:

1. **Direct-Logit Cross-Primitive Spillover, RMSNorm Order Invariance, Corrected
   Two-Sided Knife-Edge & Prompt-Routed Separation**:
   - `rms_scale_pos`, `rms_affine_logits`, `rms_order_invariance`: exact positive
     scalar factorization of bias-free unembedding after diagonal-gain RMSNorm,
     preserving all strict orderings, ties, and argmax sets over `ℝ`.
   - `takeover_pos_iff`, `takeover_neg_iff`: tight positive- and negative-tail
     thresholds for foreign-vocabulary argmax takeover.
   - `strict_grammar_vertex_iff`: exact single-foreign all-`z` vertex criterion.
   - `simultaneous_grammar_iff`, `knife_edge_equal_slope_and_mean`,
     `knife_edge_intercept_counterexample`: corrected codimension-2 knife-edge
     characterization (both endpoint slope equalities AND all four paired
     intercept inequalities) plus explicit counterexample falsifying slope-only
     sufficiency even when grammar holds at `z = 0`.
   - `routed_write_separation`: constructive prompt-conditioned write preserving
     strict grammar for all `z` with arbitrary independent primitive slopes.
2. **Unequal-Norm Window Geometry, Selective Readout & Gram Conditioning**:
   - `window_schur_decomposition`: exact unequal-norm Schur-complement identity
     in any real inner-product space.
   - `window_common_differential_equal_norm`: exact equal-norm common-mode vs
     differential-mode decomposition.
   - `window_selective_readout_bound`, `window_selective_readout_attained`:
     exact distractor-orthogonal readout attenuation bound `1 - ρ²` and exact
     Gram-Schmidt attainment.
   - `window_kernel_iff`, `window_nonidentifiable_iff`: exact kernel and
     non-identifiability criterion `ρ² = 1` with explicit witness `(‖y‖, -ρ‖x‖)`.
   - `gram_trace_det_gap`, `gram_condition_optimal_iff`: exact Gram conditioning
     optimality `κ₂(G) = 1 ↔ ρ = 0 ∧ ‖r₁‖ = ‖r₂‖`.
3. **Asymmetric Field-Weight Desynchronization (`S1` vs `ANS`)**:
   - `decision_weight_ratio`, `equal_decision_weight_ratio`: exact `1 + T / λ`
     (`71×` / `81×`) Stage 12 `P1/P2` loss asymmetry vs `1×` equal supervision.
   - `gradient_sign_dominance`, `weighted_gradient_sign_dominance`: shared-coordinate
     instantaneous gradient-sign dominance.
   - `sigNeg_range`, `sigNeg_strictAnti`, `softplus_support`: derivative-free
     strict supporting inequality for binary logistic cross-entropy.
   - `kkt_exists_unique`, `l2_reg_min_gap`, `l2_reg_min_iff_kkt`,
     `l2_reg_margin_sign_iff`, `twofield_min_iff`, `twofield_desync_rectangle_iff`,
     `equal_prior_desync_band`, `equal_prior_band_nonempty_iff`,
     `ball_min_from_multiplier`: unique global minimizer, exact three-way margin
     sign law, exact `(+, -)` desynchronization rectangle, common-prior band
     nonemptiness `↔ w₂ < w₁`, and Euclidean norm-ball correspondence.
   - `opposed_leverage_min_iff_kkt`, `opposed_leverage_exists_unique`,
     `opposed_leverage_margin_iff`: exact opposing-leverage 1D logistic global
     minimizer and sharp `(+, -)` threshold.
-/

namespace Stage12Math.C4

/-! ## Section 1: RMSNorm Invariance, Affine Cross-Primitive Spillover & Routed Separation -/

/-- Positive scalar RMSNorm denominator inverse `(ε + ‖h + z • r‖² / D)⁻¹/²`. -/
noncomputable def rmsScale {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (D eps : ℝ) (h r : E) (z : ℝ) : ℝ :=
  (Real.sqrt (eps + ‖h + z • r‖ ^ 2 / D))⁻¹

/-- Bias-free linear head applied to RMS-normalized hidden vector `h + z • r`,
where `head : E →ₗ[ℝ] (ι → ℝ)` composes the fixed diagonal gain `Γ` and
unembedding matrix `W` (`head x = W (Γ x)`). -/
noncomputable def rmsLogits {E ι : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (head : E →ₗ[ℝ] (ι → ℝ)) (D eps : ℝ) (h r : E) (z : ℝ) : ι → ℝ :=
  head (rmsScale D eps h r z • (h + z • r))

/-- The RMSNorm inverse scale factor is strictly positive for every `D > 0, ε > 0`. -/
theorem rms_scale_pos {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {D eps : ℝ} (hD : 0 < D) (heps : 0 < eps) (h r : E) (z : ℝ) :
    0 < rmsScale D eps h r z := by
  unfold rmsScale
  have hnn : 0 ≤ ‖h + z • r‖ ^ 2 / D := div_nonneg (sq_nonneg _) hD.le
  have hpos : 0 < eps + ‖h + z • r‖ ^ 2 / D := by linarith
  exact inv_pos.mpr (Real.sqrt_pos.mpr hpos)

/-- Exact scalar-times-affine factorization of post-RMSNorm logits for a final
additive write `h + z • r`. -/
theorem rms_affine_logits {E ι : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (head : E →ₗ[ℝ] (ι → ℝ)) (D eps : ℝ) (h r : E) (z : ℝ) (t : ι) :
    rmsLogits head D eps h r z t =
      rmsScale D eps h r z * (head h t + z * head r t) := by
  unfold rmsLogits
  rw [map_smul, map_add, map_smul]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]

/-- RMSNorm preserves every strict logit comparison and tie identically over `ℝ`. -/
theorem rms_order_invariance {E ι : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (head : E →ₗ[ℝ] (ι → ℝ)) {D eps : ℝ} (hD : 0 < D) (heps : 0 < eps)
    (h r : E) (z : ℝ) (t₁ t₂ : ι) :
    (rmsLogits head D eps h r z t₁ < rmsLogits head D eps h r z t₂ ↔
      head h t₁ + z * head r t₁ < head h t₂ + z * head r t₂) ∧
    (rmsLogits head D eps h r z t₁ = rmsLogits head D eps h r z t₂ ↔
      head h t₁ + z * head r t₁ = head h t₂ + z * head r t₂) := by
  have hs : 0 < rmsScale D eps h r z := rms_scale_pos hD heps h r z
  rw [rms_affine_logits, rms_affine_logits]
  refine ⟨mul_lt_mul_iff_right₀ hs, ?_⟩
  constructor
  · intro heq
    have hms : rmsScale D eps h r z *
        ((head h t₁ + z * head r t₁) - (head h t₂ + z * head r t₂)) =
        rmsScale D eps h r z * (head h t₁ + z * head r t₁) -
        rmsScale D eps h r z * (head h t₂ + z * head r t₂) := by ring
    have hdiff : rmsScale D eps h r z *
        ((head h t₁ + z * head r t₁) - (head h t₂ + z * head r t₂)) = 0 := by
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hs.ne')
  · intro heq
    rw [heq]

/-- **Positive-Tail Foreign Takeover (`takeover_pos_iff`)**:
When a foreign token slope `e` exceeds the upper legal slope `d₂ > d₁`, the
foreign token strictly beats both legal tokens iff `z` exceeds the exact
critical threshold `max ((a₁ - b) / (e - d₁)) ((a₂ - b) / (e - d₂))`. -/
theorem takeover_pos_iff {a₁ a₂ d₁ d₂ b e z : ℝ} (hd : d₁ < d₂) (he : d₂ < e) :
    max (a₁ + d₁ * z) (a₂ + d₂ * z) < b + e * z ↔
      max ((a₁ - b) / (e - d₁)) ((a₂ - b) / (e - d₂)) < z := by
  have he1 : 0 < e - d₁ := by linarith
  have he2 : 0 < e - d₂ := by linarith
  have h1 : z * (e - d₁) = e * z - d₁ * z := by ring
  have h2 : z * (e - d₂) = e * z - d₂ * z := by ring
  rw [max_lt_iff, max_lt_iff, div_lt_iff₀ he1, div_lt_iff₀ he2]
  constructor
  · rintro ⟨hl1, hl2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hr1, hr2⟩
    exact ⟨by linarith, by linarith⟩

/-- **Negative-Tail Foreign Takeover (`takeover_neg_iff`)**:
When a foreign token slope `e` lies strictly below the lower legal slope
`d₁ < d₂`, the foreign token strictly beats both legal tokens iff
`z < -max ((a₁ - b) / (d₁ - e)) ((a₂ - b) / (d₂ - e))`. -/
theorem takeover_neg_iff {a₁ a₂ d₁ d₂ b e z : ℝ} (hd : d₁ < d₂) (he : e < d₁) :
    max (a₁ + d₁ * z) (a₂ + d₂ * z) < b + e * z ↔
      z < -max ((a₁ - b) / (d₁ - e)) ((a₂ - b) / (d₂ - e)) := by
  have he1 : 0 < d₁ - e := by linarith
  have he2 : 0 < d₂ - e := by linarith
  have hneg : z < -max ((a₁ - b) / (d₁ - e)) ((a₂ - b) / (d₂ - e)) ↔
      max ((a₁ - b) / (d₁ - e)) ((a₂ - b) / (d₂ - e)) < -z := by
    constructor
    · intro h
      linarith
    · intro h
      linarith
  have h1 : (-z) * (d₁ - e) = e * z - d₁ * z := by ring
  have h2 : (-z) * (d₂ - e) = e * z - d₂ * z := by ring
  rw [hneg, max_lt_iff, max_lt_iff, div_lt_iff₀ he1, div_lt_iff₀ he2]
  constructor
  · rintro ⟨hl1, hl2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hr1, hr2⟩
    exact ⟨by linarith, by linarith⟩

/-- **Exact Single-Foreign All-`z` Vertex Criterion (`strict_grammar_vertex_iff`)**:
A foreign affine line `b + e * z` stays strictly below the upper envelope of two
legal lines `a₁ + d₁ * z, a₂ + d₂ * z` (`d₁ < d₂`) for all `z ∈ ℝ` iff `e ∈ [d₁, d₂]`
and the foreign line lies strictly below their crossover vertex `k = (a₁ - a₂) / (d₂ - d₁)`. -/
theorem strict_grammar_vertex_iff {a₁ a₂ d₁ d₂ b e : ℝ} (hd : d₁ < d₂) :
    (∀ z : ℝ, b + e * z < max (a₁ + d₁ * z) (a₂ + d₂ * z)) ↔
      (d₁ ≤ e ∧ e ≤ d₂) ∧
      b + e * ((a₁ - a₂) / (d₂ - d₁)) < a₁ + d₁ * ((a₁ - a₂) / (d₂ - d₁)) := by
  set k : ℝ := (a₁ - a₂) / (d₂ - d₁)
  have hdpos : 0 < d₂ - d₁ := by linarith
  have hvert : a₁ + d₁ * k = a₂ + d₂ * k := by
    dsimp [k]
    field_simp [hdpos.ne']
    ring
  constructor
  · intro hall
    have hvk : b + e * k < a₁ + d₁ * k := by
      have hk := hall k
      rw [← hvert, max_self] at hk
      exact hk
    have he2 : e ≤ d₂ := by
      rcases lt_or_ge d₂ e with hgt | hle
      · exfalso
        set z0 : ℝ := max ((a₁ - b) / (e - d₁)) ((a₂ - b) / (e - d₂)) + 1
        have hz0 : max ((a₁ - b) / (e - d₁)) ((a₂ - b) / (e - d₂)) < z0 := by linarith
        have htake := (takeover_pos_iff hd hgt).mpr hz0
        linarith [hall z0]
      · exact hle
    have he1 : d₁ ≤ e := by
      rcases lt_or_ge e d₁ with hlt | hge
      · exfalso
        set z0 : ℝ := -max ((a₁ - b) / (d₁ - e)) ((a₂ - b) / (d₂ - e)) - 1
        have hz0 : z0 < -max ((a₁ - b) / (d₁ - e)) ((a₂ - b) / (d₂ - e)) := by linarith
        have htake := (takeover_neg_iff hd hlt).mpr hz0
        linarith [hall z0]
      · exact hge
    exact ⟨⟨he1, he2⟩, hvk⟩
  · rintro ⟨⟨he1, he2⟩, hvk⟩ z
    rcases le_or_gt z k with hzk | hkz
    · have hgap : 0 ≤ (e - d₁) * (k - z) := mul_nonneg (by linarith) (by linarith)
      have hid : b + e * z - (a₁ + d₁ * z) =
          (b + e * k - (a₁ + d₁ * k)) - (e - d₁) * (k - z) := by ring
      have hlt : b + e * z < a₁ + d₁ * z := by linarith
      exact lt_of_lt_of_le hlt (le_max_left _ _)
    · have hgap : 0 ≤ (d₂ - e) * (z - k) := mul_nonneg (by linarith) (by linarith)
      have hvk2 : b + e * k < a₂ + d₂ * k := by linarith [hvert]
      have hid : b + e * z - (a₂ + d₂ * z) =
          (b + e * k - (a₂ + d₂ * k)) - (d₂ - e) * (z - k) := by ring
      have hlt : b + e * z < a₂ + d₂ * z := by linarith
      exact lt_of_lt_of_le hlt (le_max_right _ _)

private lemma matched_lower_intercept_iff {a₁ a₂ b d₁ d₂ : ℝ} (hd : d₁ < d₂) :
    (∀ z : ℝ, b + d₁ * z < max (a₁ + d₁ * z) (a₂ + d₂ * z)) ↔ b < a₁ := by
  constructor
  · intro hall
    have hdpos : 0 < d₂ - d₁ := by linarith
    set z0 : ℝ := (a₁ - a₂) / (d₂ - d₁) - 1
    have hdiff : (a₁ + d₁ * z0) - (a₂ + d₂ * z0) = d₂ - d₁ := by
      dsimp [z0]
      field_simp [hdpos.ne']
      ring
    have hle : a₂ + d₂ * z0 ≤ a₁ + d₁ * z0 := by linarith
    have hz := hall z0
    rw [max_eq_left hle] at hz
    linarith
  · intro hba z
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

private lemma matched_upper_intercept_iff {a₁ a₂ b d₁ d₂ : ℝ} (hd : d₁ < d₂) :
    (∀ z : ℝ, b + d₂ * z < max (a₁ + d₁ * z) (a₂ + d₂ * z)) ↔ b < a₂ := by
  constructor
  · intro hall
    have hdpos : 0 < d₂ - d₁ := by linarith
    set z0 : ℝ := (a₁ - a₂) / (d₂ - d₁) + 1
    have hdiff : (a₂ + d₂ * z0) - (a₁ + d₁ * z0) = d₂ - d₁ := by
      dsimp [z0]
      field_simp [hdpos.ne']
      ring
    have hle : a₁ + d₁ * z0 ≤ a₂ + d₂ * z0 := by linarith
    have hz := hall z0
    rw [max_eq_right hle] at hz
    linarith
  · intro hba z
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

/-- **Corrected Two-Sided Cross-Primitive Knife-Edge (`simultaneous_grammar_iff`)**:
For two disjoint binary primitives with shared affine slopes `d₁₁ < d₁₂` and
`d₂₁ < d₂₂` and prompt-specific baselines `(a₁₁, a₁₂; b₁₁, b₁₂)` and
`(a₂₁, a₂₂; b₂₁, b₂₂)`, strict grammar preservation holds on BOTH primitives for
all `z ∈ ℝ` iff BOTH endpoint slope equalities (`d₁₁ = d₂₁ ∧ d₁₂ = d₂₂`) AND
all four paired baseline intercept advantages (`b₁₁ < a₁₁`, `b₁₂ < a₁₂`,
`b₂₁ < a₂₁`, `b₂₂ < a₂₂`) hold simultaneously. -/
theorem simultaneous_grammar_iff
    {a₁₁ a₁₂ b₁₁ b₁₂ a₂₁ a₂₂ b₂₁ b₂₂ d₁₁ d₁₂ d₂₁ d₂₂ : ℝ}
    (hd₁ : d₁₁ < d₁₂) (hd₂ : d₂₁ < d₂₂) :
    ((∀ z : ℝ,
        b₁₁ + d₂₁ * z < max (a₁₁ + d₁₁ * z) (a₁₂ + d₁₂ * z) ∧
        b₁₂ + d₂₂ * z < max (a₁₁ + d₁₁ * z) (a₁₂ + d₁₂ * z)) ∧
     (∀ z : ℝ,
        b₂₁ + d₁₁ * z < max (a₂₁ + d₂₁ * z) (a₂₂ + d₂₂ * z) ∧
        b₂₂ + d₁₂ * z < max (a₂₁ + d₂₁ * z) (a₂₂ + d₂₂ * z))) ↔
      (d₁₁ = d₂₁ ∧ d₁₂ = d₂₂ ∧
       b₁₁ < a₁₁ ∧ b₁₂ < a₁₂ ∧ b₂₁ < a₂₁ ∧ b₂₂ < a₂₂) := by
  constructor
  · rintro ⟨hp1, hp2⟩
    have hp1_l : ∀ z : ℝ, b₁₁ + d₂₁ * z < max (a₁₁ + d₁₁ * z) (a₁₂ + d₁₂ * z) := fun z => (hp1 z).1
    have hp1_u : ∀ z : ℝ, b₁₂ + d₂₂ * z < max (a₁₁ + d₁₁ * z) (a₁₂ + d₁₂ * z) := fun z => (hp1 z).2
    have hp2_l : ∀ z : ℝ, b₂₁ + d₁₁ * z < max (a₂₁ + d₂₁ * z) (a₂₂ + d₂₂ * z) := fun z => (hp2 z).1
    have hp2_u : ∀ z : ℝ, b₂₂ + d₁₂ * z < max (a₂₁ + d₂₁ * z) (a₂₂ + d₂₂ * z) := fun z => (hp2 z).2
    have hs1_l := ((strict_grammar_vertex_iff hd₁).mp hp1_l).1
    have hs1_u := ((strict_grammar_vertex_iff hd₁).mp hp1_u).1
    have hs2_l := ((strict_grammar_vertex_iff hd₂).mp hp2_l).1
    have hs2_u := ((strict_grammar_vertex_iff hd₂).mp hp2_u).1
    have heq1 : d₁₁ = d₂₁ := le_antisymm hs1_l.1 hs2_l.1
    have heq2 : d₁₂ = d₂₂ := le_antisymm hs2_u.2 hs1_u.2
    subst heq1
    subst heq2
    exact ⟨rfl, rfl,
      (matched_lower_intercept_iff hd₁).mp hp1_l,
      (matched_upper_intercept_iff hd₁).mp hp1_u,
      (matched_lower_intercept_iff hd₂).mp hp2_l,
      (matched_upper_intercept_iff hd₂).mp hp2_u⟩
  · rintro ⟨heq1, heq2, hb11, hb12, hb21, hb22⟩
    subst heq1
    subst heq2
    refine ⟨fun z => ⟨?_, ?_⟩, fun z => ⟨?_, ?_⟩⟩
    · exact (matched_lower_intercept_iff hd₁).mpr hb11 z
    · exact (matched_upper_intercept_iff hd₁).mpr hb12 z
    · exact (matched_lower_intercept_iff hd₂).mpr hb21 z
    · exact (matched_upper_intercept_iff hd₂).mpr hb22 z

/-- Endpoint slope equality forces equal within-pair decision slopes and equal
pair mean shifts (codimension-2 constraint in free `ℝ⁴` slope space). -/
theorem knife_edge_equal_slope_and_mean {d₁₁ d₁₂ d₂₁ d₂₂ : ℝ}
    (h1 : d₁₁ = d₂₁) (h2 : d₁₂ = d₂₂) :
    d₁₂ - d₁₁ = d₂₂ - d₂₁ ∧ (d₁₁ + d₁₂) / 2 = (d₂₁ + d₂₂) / 2 := by
  exact ⟨by linarith, by linarith⟩

/-- Explicit counterexample falsifying slope-only sufficiency: matched slopes
`(-1, +1)` and strict legality at `z = 0` still permit foreign takeover at `z = -2`. -/
theorem knife_edge_intercept_counterexample :
    ∃ a₁ a₂ b₁ b₂ d₁ d₂ : ℝ,
      d₁ < d₂ ∧
      b₁ + d₁ * 0 < max (a₁ + d₁ * 0) (a₂ + d₂ * 0) ∧
      b₂ + d₂ * 0 < max (a₁ + d₁ * 0) (a₂ + d₂ * 0) ∧
      ∃ z : ℝ, max (a₁ + d₁ * z) (a₂ + d₂ * z) < b₁ + d₁ * z := by
  refine ⟨-2, 2, 1, 0, -1, 1, by norm_num, ?_, ?_, -2, ?_⟩
  · have hm : max (-2 + -1 * (0 : ℝ)) (2 + 1 * 0) = 2 := by
      rw [max_eq_right (by norm_num)]
      norm_num
    linarith
  · have hm : max (-2 + -1 * (0 : ℝ)) (2 + 1 * 0) = 2 := by
      rw [max_eq_right (by norm_num)]
      norm_num
    linarith
  · have hm : max (-2 + -1 * (-2 : ℝ)) (2 + 1 * -2) = 0 := by
      rw [max_eq_left (by norm_num)]
      norm_num
    linarith

/-- **Constructive Prompt-Routed Separation (`routed_write_separation`)**:
A prompt-conditioned write assigning own scores `(K z, -K z)` (`K > 0`) and
foreign score `-c` (`c > 0`) preserves strict grammar for all `z ∈ ℝ` with
binary decision gap `2 K |z|` and independent slope `K` across primitives. -/
theorem routed_write_separation (K c z : ℝ) (hK : 0 < K) (hc : 0 < c) :
    max (K * z) (-(K * z)) = K * |z| ∧
    -c < max (K * z) (-(K * z)) ∧
    |K * z - -(K * z)| = 2 * K * |z| := by
  have hm : max (K * z) (-(K * z)) = K * |z| := by
    rw [← abs_eq_max_neg, abs_mul, abs_of_pos hK]
  refine ⟨hm, ?_, ?_⟩
  · rw [hm]
    linarith only [hc, mul_nonneg hK.le (abs_nonneg z)]
  · have h : K * z - -(K * z) = (2 * K) * z := by ring
    rw [h, abs_mul, abs_of_pos (mul_pos (by norm_num) hK)]

/-! ## Section 2: Unequal-Norm Window Geometry, Selective Readout & Gram Conditioning -/

/-- **General Unequal-Norm Schur-Complement Identity (`window_schur_decomposition`)**:
In any real inner-product space `E`, for `⟨x, y⟩ = ρ ‖x‖ ‖y‖`,
`‖u • x + v • y‖² = ‖x‖² (1 - ρ²) u² + (ρ ‖x‖ u + ‖y‖ v)²`. -/
theorem window_schur_decomposition {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) (u v ρ : ℝ)
    (hc : inner ℝ x y = ρ * ‖x‖ * ‖y‖) :
    ‖u • x + v • y‖ ^ 2 =
      ‖x‖ ^ 2 * (1 - ρ ^ 2) * u ^ 2 + (ρ * ‖x‖ * u + ‖y‖ * v) ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hc]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- **Equal-Norm Common/Differential Decomposition (`window_common_differential_equal_norm`)**:
When `‖y‖ = ‖x‖`, the write energy decomposes orthogonally into common-mode
`(1 + ρ)/2 * (u + v)²` and differential-mode `(1 - ρ)/2 * (u - v)²`. -/
theorem window_common_differential_equal_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) (u v ρ : ℝ)
    (hc : inner ℝ x y = ρ * ‖x‖ * ‖y‖) (he : ‖y‖ = ‖x‖) :
    ‖u • x + v • y‖ ^ 2 =
      ‖x‖ ^ 2 * ((1 + ρ) / 2 * (u + v) ^ 2 + (1 - ρ) / 2 * (u - v) ^ 2) := by
  rw [window_schur_decomposition x y u v ρ hc, he]
  ring

/-- **Selective-Readout Attenuation Bound (`window_selective_readout_bound`)**:
Any readout direction `w` cancelling the distractor window (`⟨w, y⟩ = 0`) has
squared sensitivity to `x` bounded by `‖w‖² ‖x‖² (1 - ρ²)`. -/
theorem window_selective_readout_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y w : E) (ρ : ℝ) (hy : 0 < ‖y‖)
    (hc : inner ℝ x y = ρ * ‖x‖ * ‖y‖) (hw : inner ℝ w y = 0) :
    |inner ℝ w x| ^ 2 ≤ ‖w‖ ^ 2 * ‖x‖ ^ 2 * (1 - ρ ^ 2) := by
  let t : ℝ := -(ρ * ‖x‖) / ‖y‖
  have ht : ρ * ‖x‖ + ‖y‖ * t = 0 := by
    dsimp [t]
    field_simp [hy.ne']
    ring
  have hq := window_schur_decomposition x y 1 t ρ hc
  simp only [one_smul, mul_one, one_pow, ht, zero_pow (by decide : 2 ≠ 0), add_zero] at hq
  have hi := abs_real_inner_le_norm w (x + t • y)
  rw [inner_add_right, real_inner_smul_right, hw, mul_zero, add_zero] at hi
  have hh := mul_self_le_mul_self (abs_nonneg _) hi
  simpa only [← sq, mul_pow, hq, mul_assoc] using hh

/-- **Gram-Schmidt Attainment of Selective Readout (`window_selective_readout_attained`)**:
When `‖x‖ > 0, ‖y‖ > 0, ρ² < 1`, the Gram-Schmidt orthogonalized direction
`w = x - (ρ ‖x‖ / ‖y‖) • y` is nonzero, rejects `y`, and attains exact equality
`|⟨w, x⟩|² = ‖w‖² ‖x‖² (1 - ρ²)`. -/
theorem window_selective_readout_attained {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) (ρ : ℝ)
    (hx : 0 < ‖x‖) (hy : 0 < ‖y‖)
    (hc : inner ℝ x y = ρ * ‖x‖ * ‖y‖) (hρ : ρ ^ 2 < 1) :
    ∃ w : E, w ≠ 0 ∧ inner ℝ w y = 0 ∧
      |inner ℝ w x| ^ 2 = ‖w‖ ^ 2 * ‖x‖ ^ 2 * (1 - ρ ^ 2) := by
  let t : ℝ := -(ρ * ‖x‖) / ‖y‖
  let w : E := x + t • y
  have ht : ρ * ‖x‖ + ‖y‖ * t = 0 := by
    dsimp [t]
    field_simp [hy.ne']
    ring
  have hwy : inner ℝ w y = 0 := by
    dsimp [w]
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hc]
    dsimp [t]
    field_simp [hy.ne']
    ring
  have hw_sq : ‖w‖ ^ 2 = ‖x‖ ^ 2 * (1 - ρ ^ 2) := by
    have hq := window_schur_decomposition x y 1 t ρ hc
    simp only [one_smul, mul_one, one_pow, ht, zero_pow (by decide : 2 ≠ 0), add_zero] at hq
    exact hq
  have hwnz : w ≠ 0 := by
    intro hw0
    rw [hw0, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hw_sq
    have hpos : 0 < ‖x‖ ^ 2 * (1 - ρ ^ 2) :=
      mul_pos (sq_pos_of_pos hx) (sub_pos.mpr hρ)
    linarith
  have hwx : inner ℝ w x = ‖x‖ ^ 2 * (1 - ρ ^ 2) := by
    dsimp [w]
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm x y, hc]
    dsimp [t]
    field_simp [hy.ne']
    ring
  refine ⟨w, hwnz, hwy, ?_⟩
  rw [hwx, hw_sq, sq_abs]
  ring

/-- Exact kernel characterization of the two-window linear write `u • x + v • y`. -/
theorem window_kernel_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) (u v ρ : ℝ) (hx : 0 < ‖x‖)
    (hc : inner ℝ x y = ρ * ‖x‖ * ‖y‖) (hρ : ρ ^ 2 ≤ 1) :
    u • x + v • y = 0 ↔ (1 - ρ ^ 2) * u ^ 2 = 0 ∧ ρ * ‖x‖ * u + ‖y‖ * v = 0 := by
  have h := window_schur_decomposition x y u v ρ hc
  constructor
  · intro hh
    rw [hh, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
    have hn : 0 ≤ ‖x‖ ^ 2 * (1 - ρ ^ 2) * u ^ 2 :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hρ)) (sq_nonneg _)
    have hzsq : (ρ * ‖x‖ * u + ‖y‖ * v) ^ 2 = 0 := by
      linarith only [h, hn, sq_nonneg (ρ * ‖x‖ * u + ‖y‖ * v)]
    have hs : ρ * ‖x‖ * u + ‖y‖ * v = 0 := by simpa using hzsq
    refine ⟨?_, hs⟩
    rw [hs] at h
    have hz : ‖x‖ ^ 2 * ((1 - ρ ^ 2) * u ^ 2) = 0 := by nlinarith only [h]
    exact (mul_eq_zero.mp hz).resolve_left (by positivity)
  · rintro ⟨hm, hs⟩
    rw [mul_assoc (‖x‖ ^ 2), hm, hs] at h
    exact norm_eq_zero.mp (by nlinarith [h] : ‖u • x + v • y‖ = 0)

/-- **Strict Non-Identifiability Criterion (`window_nonidentifiable_iff`)**:
Two nonzero window columns admit a nontrivial blind direction `(u, v) ≠ (0, 0)`
with `u • x + v • y = 0` iff `ρ² = 1`, witnessed explicitly by `(‖y‖, -ρ ‖x‖)`. -/
theorem window_nonidentifiable_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) (ρ : ℝ) (hx : 0 < ‖x‖) (hy : 0 < ‖y‖)
    (hc : inner ℝ x y = ρ * ‖x‖ * ‖y‖) (hρ : ρ ^ 2 ≤ 1) :
    (∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ u • x + v • y = 0) ↔ ρ ^ 2 = 1 := by
  constructor
  · rintro ⟨u, v, hn, h⟩
    obtain ⟨ha, hb⟩ := (window_kernel_iff x y u v ρ hx hc hρ).mp h
    rcases mul_eq_zero.mp ha with h1 | hu
    · linarith only [h1]
    · have hh : u = 0 := by simpa using hu
      subst u
      simp only [mul_zero, zero_add] at hb
      have hv := (mul_eq_zero.mp hb).resolve_left hy.ne'
      exact False.elim (hn.elim (fun f => f rfl) (fun f => f hv))
  · intro h1
    refine ⟨‖y‖, -(ρ * ‖x‖), Or.inl hy.ne', (window_kernel_iff x y _ _ ρ hx hc hρ).mpr ⟨?_, ?_⟩⟩
    · rw [h1]
      ring
    · ring

/-- Polynomial certificate for the 2×2 Gram matrix `G = [[a², ρab], [ρab, b²]]`:
`(tr G)² - 4 det G = (a² - b²)² + (2 a b ρ)²`. -/
theorem gram_trace_det_gap (a b ρ : ℝ) :
    (a ^ 2 + b ^ 2) ^ 2 - 4 * (a ^ 2 * b ^ 2 * (1 - ρ ^ 2)) =
      (a ^ 2 - b ^ 2) ^ 2 + (2 * a * b * ρ) ^ 2 := by
  ring

/-- **Exact Gram Conditioning Optimality (`gram_condition_optimal_iff`)**:
For a nonsingular 2×2 window Gram matrix (`a > 0, b > 0, ρ² < 1`),
`(tr G)² / det G ≥ 4`, with equality (`κ₂(G) = 1`) iff BOTH orthogonality
(`ρ = 0`) AND column-norm balance (`a = b`) hold simultaneously. -/
theorem gram_condition_optimal_iff (a b ρ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hρ : ρ ^ 2 < 1) :
    4 ≤ (a ^ 2 + b ^ 2) ^ 2 / (a ^ 2 * b ^ 2 * (1 - ρ ^ 2)) ∧
    ((a ^ 2 + b ^ 2) ^ 2 / (a ^ 2 * b ^ 2 * (1 - ρ ^ 2)) = 4 ↔ ρ = 0 ∧ a = b) := by
  have hd : 0 < a ^ 2 * b ^ 2 * (1 - ρ ^ 2) :=
    mul_pos (mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hb)) (sub_pos.mpr hρ)
  have hh := gram_trace_det_gap a b ρ
  constructor
  · rw [le_div_iff₀ hd]
    linarith only [hh, sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (2 * a * b * ρ)]
  · rw [div_eq_iff hd.ne']
    constructor
    · intro h
      have h1 : (a ^ 2 - b ^ 2) ^ 2 = 0 := by
        linarith only [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (2 * a * b * ρ), hh, h]
      have h2 : (2 * a * b * ρ) ^ 2 = 0 := by
        linarith only [sq_nonneg (2 * a * b * ρ), hh, h, h1]
      have h3 : 2 * a * b * ρ = 0 := by simpa using h2
      refine ⟨(mul_eq_zero.mp h3).resolve_left (by positivity), ?_⟩
      have hab : a ^ 2 - b ^ 2 = 0 := by simpa using h1
      exact (sq_eq_sq₀ ha.le hb.le).mp (sub_eq_zero.mp hab)
    · rintro ⟨rfl, rfl⟩
      ring

/-! ## Section 3: Asymmetric Field-Weight Desynchronization (`S1` vs `ANS`) -/

/-- Exact effective token-weight ratio in Stage 12 `P1/P2` supervision
`L = CE(S1) + (λ / T) * ∑ CE_t`: `w_S / w_A = 1 + T / λ` (`71` for `T = 7`,
`81` for `T = 8` at `λ = 0.1`). -/
theorem decision_weight_ratio {T lam : ℝ} (hT : 2 ≤ T) (hlam : 0 < lam) :
    (1 + lam / T) / (lam / T) = 1 + T / lam ∧
    (T = 7 → lam = 1 / 10 → (1 + lam / T) / (lam / T) = 71) ∧
    (T = 8 → lam = 1 / 10 → (1 + lam / T) / (lam / T) = 81) := by
  have hTne : T ≠ 0 := by linarith
  have hratio : (1 + lam / T) / (lam / T) = 1 + T / lam := by
    field_simp [hTne, hlam.ne']
    ring
  refine ⟨hratio, ?_, ?_⟩
  · intro h7 hl
    rw [hratio, h7, hl]
    norm_num
  · intro h8 hl
    rw [hratio, h8, hl]
    norm_num

/-- Under equal `S1/ANS` decision supervision `0.5 * (CE(S1) + CE(ANS)) + λ * meanCE`,
both decision fields receive identical effective weight (`ratio = 1`). -/
theorem equal_decision_weight_ratio {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam) :
    (1 / 2 + lam / T) / (1 / 2 + lam / T) = 1 := by
  have hpos : 0 < 1 / 2 + lam / T := by
    have hdiv : 0 < lam / T := div_pos hlam hT
    linarith
  exact div_self hpos.ne'

/-- **Shared-Coordinate Instantaneous Gradient-Sign Dominance (`gradient_sign_dominance`)**:
On a shared parameter coordinate `g = x + y`, whenever `|y| < |x|`, the summed
gradient strictly inherits the sign of `x`; in general `x * (x + y) > 0 ↔ -x² < x * y`. -/
theorem gradient_sign_dominance (x y : ℝ) :
    (|y| < |x| → 0 < x * (x + y)) ∧
    (0 < x * (x + y) ↔ -x ^ 2 < x * y) := by
  have hexp : x * (x + y) = x ^ 2 + x * y := by ring
  refine ⟨?_, ?_⟩
  · intro h
    have hxy : -|x| < y ∧ y < |x| :=
      ⟨by linarith [neg_le_abs y], by linarith [le_abs_self y]⟩
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h hxy
      have hxpos : 0 < x := lt_of_le_of_lt (abs_nonneg y) h
      exact mul_pos hxpos (by linarith [hxy.1])
    · rw [abs_of_nonpos hx] at h hxy
      have hxneg : x < 0 := by linarith [abs_nonneg y]
      exact mul_pos_of_neg_of_neg hxneg (by linarith [hxy.2])
  · constructor
    · intro h
      linarith [hexp]
    · intro h
      linarith [hexp]

/-- Two-term weighted corollary: on a shared coordinate `w₁ * g₁ + w₂ * g₂`
(`w₁, w₂ > 0`), if `|g₁| > (w₂ / w₁) * |g₂|`, the first field strictly dictates
the summed gradient sign before adaptive optimizers compute moments. -/
theorem weighted_gradient_sign_dominance {w₁ w₂ g₁ g₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hdom : (w₂ / w₁) * |g₂| < |g₁|) :
    0 < (w₁ * g₁) * (w₁ * g₁ + w₂ * g₂) := by
  have hmul : w₂ * |g₂| < w₁ * |g₁| := by
    have h1 := mul_lt_mul_of_pos_left hdom hw₁
    have hsimp : w₁ * ((w₂ / w₁) * |g₂|) = w₂ * |g₂| := by
      rw [← mul_assoc, mul_div_cancel₀ w₂ hw₁.ne']
    linarith
  have habs : |w₂ * g₂| < |w₁ * g₁| := by
    rw [abs_mul, abs_mul, abs_of_pos hw₁, abs_of_pos hw₂]
    exact hmul
  exact (gradient_sign_dominance (w₁ * g₁) (w₂ * g₂)).1 habs

/-- Logistic error probability `q(x) = σ(-x) = 1 / (1 + exp x)`. -/
noncomputable def sigNeg (x : ℝ) : ℝ := 1 / (1 + Real.exp x)

/-- Binary logistic cross-entropy loss (softplus) `φ(x) = log (1 + exp (-x))`. -/
noncomputable def softplusNeg (x : ℝ) : ℝ := Real.log (1 + Real.exp (-x))

/-- Scalar L2-regularized binary logistic objective `J(t) = w φ(b + t) + (μ / 2) t²`. -/
noncomputable def regLogistic1D (w mu b t : ℝ) : ℝ :=
  w * softplusNeg (b + t) + (mu / 2) * t ^ 2

/-- Orthogonal two-field L2-regularized binary logistic objective. -/
noncomputable def regLogistic2D (w₁ w₂ mu b₁ b₂ t₁ t₂ : ℝ) : ℝ :=
  regLogistic1D w₁ mu b₁ t₁ + regLogistic1D w₂ mu b₂ t₂

/-- Opposing shared-leverage 1D binary logistic objective
`F(u) = w₁ φ(b₁ + c₁ u) + w₂ φ(b₂ - c₂ u)`. -/
noncomputable def opposedObj (w₁ w₂ c₁ c₂ b₁ b₂ u : ℝ) : ℝ :=
  w₁ * softplusNeg (b₁ + c₁ * u) + w₂ * softplusNeg (b₂ - c₂ * u)

private lemma div_eq_div_of_mul_eq {a b c d : ℝ} (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d = c * b) : a / b = c / d := by
  have h1 : (a / b - c / d) * (b * d) = a * d - c * b := by
    field_simp [hb, hd]
  have h2 : (a / b - c / d) * (b * d) = 0 := by linarith [h1, h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (mul_ne_zero hb hd))

private lemma sigNeg_zero : sigNeg 0 = 1 / 2 := by
  unfold sigNeg
  rw [Real.exp_zero]
  norm_num

/-- Strict `(0, 1)` bounds for the logistic error probability `q(x) = 1 / (1 + exp x)`. -/
theorem sigNeg_range (x : ℝ) : 0 < sigNeg x ∧ sigNeg x < 1 := by
  unfold sigNeg
  have he : 0 < Real.exp x := Real.exp_pos x
  have hden : 0 < 1 + Real.exp x := by linarith
  exact ⟨div_pos zero_lt_one hden, (div_lt_one hden).mpr (by linarith)⟩

/-- `q(x) = 1 / (1 + exp x)` is strictly decreasing on `ℝ`. -/
theorem sigNeg_strictAnti {x y : ℝ} (hxy : x < y) : sigNeg y < sigNeg x := by
  unfold sigNeg
  have hx : 0 < 1 + Real.exp x := by linarith [Real.exp_pos x]
  have hy : 0 < 1 + Real.exp y := by linarith [Real.exp_pos y]
  have hexp : Real.exp x < Real.exp y := Real.exp_lt_exp.mpr hxy
  rw [div_lt_div_iff₀ hy hx]
  linarith

/-- **Derivative-Free Softplus Supporting Inequality (`softplus_support`)**:
For every `x, s ∈ ℝ`, `φ(x + s) - φ(x) ≥ -q(x) * s`, with strict inequality
whenever `s ≠ 0`, proved via `(1 - q) e^(q s) + q e^(-(1 - q) s) ≥ 1`. -/
theorem softplus_support (x s : ℝ) :
    -sigNeg x * s ≤ softplusNeg (x + s) - softplusNeg x ∧
    (s ≠ 0 → -sigNeg x * s < softplusNeg (x + s) - softplusNeg x) := by
  set q : ℝ := sigNeg x
  have hq_rng := sigNeg_range x
  have hq0 : 0 < q := hq_rng.1
  have hq1 : q < 1 := hq_rng.2
  have h1q : 0 < 1 - q := by linarith
  have h1e : 0 < 1 + Real.exp x := by linarith [Real.exp_pos x]
  have h1en : 0 < 1 + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
  have h1ens : 0 < 1 + Real.exp (-(x + s)) := by linarith [Real.exp_pos (-(x + s))]
  have hneg_add : Real.exp (-(x + s)) = Real.exp (-x) * Real.exp (-s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hinv : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]
    have hz : x + -x = 0 := by ring
    rw [hz, Real.exp_zero]
  have h1q_eq : 1 - q = Real.exp x / (1 + Real.exp x) := by
    have hq_def : q = 1 / (1 + Real.exp x) := rfl
    rw [hq_def]
    field_simp [h1e.ne']
    ring
  have hfrac : (1 + Real.exp (-(x + s))) / (1 + Real.exp (-x)) =
      (1 - q) + q * Real.exp (-s) := by
    rw [h1q_eq]
    have hq_def : q = 1 / (1 + Real.exp x) := rfl
    rw [hq_def, hneg_add]
    have hprod : (1 + Real.exp (-x) * Real.exp (-s)) * (1 + Real.exp x) =
        (Real.exp x + Real.exp (-s)) * (1 + Real.exp (-x)) := by
      calc (1 + Real.exp (-x) * Real.exp (-s)) * (1 + Real.exp x)
          = 1 + Real.exp x + Real.exp (-x) * Real.exp (-s) +
              (Real.exp x * Real.exp (-x)) * Real.exp (-s) := by ring
        _ = 1 + Real.exp x + Real.exp (-x) * Real.exp (-s) + 1 * Real.exp (-s) := by rw [hinv]
        _ = Real.exp x + 1 + Real.exp (-s) + Real.exp (-x) * Real.exp (-s) := by ring
        _ = Real.exp x + Real.exp x * Real.exp (-x) + Real.exp (-s) +
              Real.exp (-x) * Real.exp (-s) := by rw [hinv]
        _ = (Real.exp x + Real.exp (-s)) * (1 + Real.exp (-x)) := by ring
    have hcomb : Real.exp x / (1 + Real.exp x) + 1 / (1 + Real.exp x) * Real.exp (-s) =
        (Real.exp x + Real.exp (-s)) / (1 + Real.exp x) := by
      field_simp [h1e.ne']
    rw [hcomb]
    exact div_eq_div_of_mul_eq h1en.ne' h1e.ne' hprod
  have hexp_shift : Real.exp (-s) * Real.exp (q * s) = Real.exp (-(1 - q) * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp_eval : Real.exp (softplusNeg (x + s) - softplusNeg x + q * s) =
      (1 - q) * Real.exp (q * s) + q * Real.exp (-(1 - q) * s) := by
    unfold softplusNeg
    rw [Real.exp_add, Real.exp_sub, Real.exp_log h1ens, Real.exp_log h1en, hfrac]
    calc ((1 - q) + q * Real.exp (-s)) * Real.exp (q * s)
        = (1 - q) * Real.exp (q * s) + q * (Real.exp (-s) * Real.exp (q * s)) := by ring
      _ = (1 - q) * Real.exp (q * s) + q * Real.exp (-(1 - q) * s) := by rw [hexp_shift]
  have he1 : q * s + 1 ≤ Real.exp (q * s) := Real.add_one_le_exp (q * s)
  have he2 : -(1 - q) * s + 1 ≤ Real.exp (-(1 - q) * s) := Real.add_one_le_exp (-(1 - q) * s)
  have hlin : (1 - q) * (q * s + 1) + q * (-(1 - q) * s + 1) = 1 := by ring
  constructor
  · have hge1 : Real.exp 0 ≤ Real.exp (softplusNeg (x + s) - softplusNeg x + q * s) := by
      rw [Real.exp_zero, hexp_eval]
      have hm1 := mul_le_mul_of_nonneg_left he1 h1q.le
      have hm2 := mul_le_mul_of_nonneg_left he2 hq0.le
      linarith
    have h0le := Real.exp_le_exp.mp hge1
    linarith
  · intro hs
    have hqs_ne : q * s ≠ 0 := mul_ne_zero hq0.ne' hs
    have he1_lt : q * s + 1 < Real.exp (q * s) := Real.add_one_lt_exp hqs_ne
    have hgt1 : Real.exp 0 < Real.exp (softplusNeg (x + s) - softplusNeg x + q * s) := by
      rw [Real.exp_zero, hexp_eval]
      have hm1 := mul_lt_mul_of_pos_left he1_lt h1q
      have hm2 := mul_le_mul_of_nonneg_left he2 hq0.le
      linarith
    have h0lt := Real.exp_lt_exp.mp hgt1
    linarith

/-- Existence and uniqueness of the scalar stationary point `μ * t = w * q(b + t)`. -/
theorem kkt_exists_unique {w mu : ℝ} (hw : 0 < w) (hmu : 0 < mu) (b : ℝ) :
    ∃! t : ℝ, mu * t = w * sigNeg (b + t) := by
  let G : ℝ → ℝ := fun t => mu * t - w * sigNeg (b + t)
  have hmono : ∀ t₁ t₂ : ℝ, t₁ < t₂ → G t₁ < G t₂ := by
    intro t₁ t₂ h12
    have hq : sigNeg (b + t₂) < sigNeg (b + t₁) := sigNeg_strictAnti (by linarith)
    have hmul1 : mu * t₁ < mu * t₂ := mul_lt_mul_of_pos_left h12 hmu
    have hmul2 : w * sigNeg (b + t₂) < w * sigNeg (b + t₁) := mul_lt_mul_of_pos_left hq hw
    dsimp [G]
    linarith
  have hcont : Continuous G := by
    have h1 : Continuous (fun t : ℝ => mu * t) := continuous_const.mul continuous_id
    have h2 : Continuous (fun t : ℝ => b + t) := continuous_const.add continuous_id
    have h3 : Continuous (fun t : ℝ => 1 + Real.exp (b + t)) :=
      continuous_const.add (Real.continuous_exp.comp h2)
    have h4 : Continuous (fun t : ℝ => sigNeg (b + t)) :=
      continuous_const.div h3
        (fun t => (by linarith [Real.exp_pos (b + t)] : 1 + Real.exp (b + t) ≠ 0))
    exact h1.sub (continuous_const.mul h4)
  have h0le : (0 : ℝ) ≤ w / mu := div_nonneg hw.le hmu.le
  have hG0 : G 0 < 0 := by
    dsimp [G]
    rw [mul_zero]
    have hpos : 0 < w * sigNeg (b + 0) := mul_pos hw (sigNeg_range (b + 0)).1
    linarith
  have hG1 : 0 < G (w / mu) := by
    dsimp [G]
    have hcancel : mu * (w / mu) = w := mul_div_cancel₀ w hmu.ne'
    have hlt : w * sigNeg (b + w / mu) < w * 1 :=
      mul_lt_mul_of_pos_left (sigNeg_range (b + w / mu)).2 hw
    linarith
  have h0mem : (0 : ℝ) ∈ Set.Icc (G 0) (G (w / mu)) := ⟨hG0.le, hG1.le⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc h0le hcont.continuousOn h0mem
  refine ⟨t, sub_eq_zero.mp ht, ?_⟩
  intro t' ht'
  have hGt' : G t' = 0 := sub_eq_zero.mpr ht'
  rcases lt_trichotomy t' t with hlt | heq | hgt
  · exfalso
    have := hmono t' t hlt
    linarith
  · exact heq
  · exfalso
    have := hmono t t' hgt
    linarith

/-- Quadratic lower gap at any KKT stationary point `μ * t = w * q(b + t)`:
`J(t + s) - J(t) ≥ (μ / 2) * s²`. -/
theorem l2_reg_min_gap {w mu b t : ℝ} (hw : 0 < w)
    (hkkt : mu * t = w * sigNeg (b + t)) (s : ℝ) :
    (mu / 2) * s ^ 2 ≤ regLogistic1D w mu b (t + s) - regLogistic1D w mu b t := by
  have hsup := (softplus_support (b + t) s).1
  have harg : b + (t + s) = (b + t) + s := by ring
  rw [← harg] at hsup
  have hmul : w * (-sigNeg (b + t) * s) ≤
      w * (softplusNeg (b + (t + s)) - softplusNeg (b + t)) :=
    mul_le_mul_of_nonneg_left hsup hw.le
  have hdist : w * (softplusNeg (b + (t + s)) - softplusNeg (b + t)) =
      w * softplusNeg (b + (t + s)) - w * softplusNeg (b + t) := by ring
  have hqdiff : (mu / 2) * (t + s) ^ 2 - (mu / 2) * t ^ 2 =
      mu * t * s + (mu / 2) * s ^ 2 := by ring
  have hcancel : w * (-sigNeg (b + t) * s) + mu * t * s = 0 := by
    calc w * (-sigNeg (b + t) * s) + mu * t * s
        = (mu * t - w * sigNeg (b + t)) * s := by ring
      _ = 0 := by rw [hkkt]; ring
  unfold regLogistic1D
  linarith

/-- Exact equivalence between global minimality of `regLogistic1D` and the KKT
stationarity equation `μ * t = w * q(b + t)` (no calculus API required). -/
theorem l2_reg_min_iff_kkt {w mu b t : ℝ} (hw : 0 < w) (hmu : 0 < mu) :
    (∀ x : ℝ, regLogistic1D w mu b t ≤ regLogistic1D w mu b x) ↔
      mu * t = w * sigNeg (b + t) := by
  constructor
  · intro hmin
    obtain ⟨t₀, ht₀, _⟩ := kkt_exists_unique hw hmu b
    have hgap := l2_reg_min_gap hw ht₀ (t - t₀)
    have hadd : t₀ + (t - t₀) = t := by ring
    rw [hadd] at hgap
    have hle : regLogistic1D w mu b t ≤ regLogistic1D w mu b t₀ := hmin t₀
    have hsq0 : (mu / 2) * (t - t₀) ^ 2 ≤ 0 := by linarith
    have hsq_nn : 0 ≤ (t - t₀) ^ 2 := sq_nonneg (t - t₀)
    have hmu2 : 0 < mu / 2 := by linarith
    have hsq_eq : (t - t₀) ^ 2 = 0 := by
      rcases eq_or_lt_of_le hsq_nn with h0 | hpos
      · exact h0.symm
      · exfalso
        have hpos_mul : 0 < (mu / 2) * (t - t₀) ^ 2 := mul_pos hmu2 hpos
        linarith
    have hteq : t = t₀ := sub_eq_zero.mp (by simpa using hsq_eq)
    rw [hteq]
    exact ht₀
  · intro hkkt x
    have hgap := l2_reg_min_gap hw hkkt (x - t)
    have hadd : t + (x - t) = x := by ring
    rw [hadd] at hgap
    have hnn : 0 ≤ (mu / 2) * (x - t) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith

/-- **Exact Three-Way Margin Sign Law (`l2_reg_margin_sign_iff`)**:
At the stationary point `μ * t = w * q(b + t)` (`w, μ > 0`), `0 < t < w / μ`
and `sign(b + t) = sign(b + w / (2 μ))` including exact ties. -/
theorem l2_reg_margin_sign_iff {w mu b t : ℝ} (hw : 0 < w) (hmu : 0 < mu)
    (hkkt : mu * t = w * sigNeg (b + t)) :
    (0 < t ∧ t < w / mu) ∧
    (0 < b + t ↔ -(w / (2 * mu)) < b) ∧
    (b + t < 0 ↔ b < -(w / (2 * mu))) ∧
    (b + t = 0 ↔ b = -(w / (2 * mu))) := by
  have h2mu : 0 < 2 * mu := by linarith
  have hcomm1 : t * mu = mu * t := mul_comm t mu
  have hcomm2 : t * (2 * mu) = 2 * (mu * t) := by ring
  have ht_pos : 0 < t := by
    have hmul : 0 < mu * t := by
      rw [hkkt]
      exact mul_pos hw (sigNeg_range (b + t)).1
    rcases lt_or_ge 0 t with h | h
    · exact h
    · exfalso
      have hge : 0 ≤ mu * (-t) := mul_nonneg hmu.le (by linarith)
      have hneg : mu * (-t) = -(mu * t) := by ring
      linarith
  have ht_lt : t < w / mu := by
    rw [lt_div_iff₀ hmu]
    have hlt : w * sigNeg (b + t) < w * 1 :=
      mul_lt_mul_of_pos_left (sigNeg_range (b + t)).2 hw
    linarith [hcomm1]
  have hpos_iff : 0 < b + t ↔ -(w / (2 * mu)) < b := by
    constructor
    · intro hpos
      have hqlt : sigNeg (b + t) < 1 / 2 := by
        rw [← sigNeg_zero]
        exact sigNeg_strictAnti hpos
      have hmut : mu * t < w / 2 := by
        have h1 := mul_lt_mul_of_pos_left hqlt hw
        linarith
      have ht_half : t < w / (2 * mu) := by
        rw [lt_div_iff₀ h2mu]
        linarith [hcomm2]
      linarith
    · intro hb
      rcases lt_or_ge 0 (b + t) with hpos | hle
      · exact hpos
      · exfalso
        have hqge : 1 / 2 ≤ sigNeg (b + t) := by
          rw [← sigNeg_zero]
          rcases eq_or_lt_of_le hle with h0 | hneg
          · exact le_of_eq (by rw [h0])
          · exact (sigNeg_strictAnti hneg).le
        have hmut : w / 2 ≤ mu * t := by
          have h1 := mul_le_mul_of_nonneg_left hqge hw.le
          linarith
        have ht_ge : w / (2 * mu) ≤ t := by
          rw [div_le_iff₀ h2mu]
          linarith [hcomm2]
        linarith
  have hneg_iff : b + t < 0 ↔ b < -(w / (2 * mu)) := by
    constructor
    · intro hneg
      have hqgt : 1 / 2 < sigNeg (b + t) := by
        rw [← sigNeg_zero]
        exact sigNeg_strictAnti hneg
      have hmut : w / 2 < mu * t := by
        have h1 := mul_lt_mul_of_pos_left hqgt hw
        linarith
      have ht_half : w / (2 * mu) < t := by
        rw [div_lt_iff₀ h2mu]
        linarith [hcomm2]
      linarith
    · intro hb
      rcases lt_or_ge (b + t) 0 with hneg | hge
      · exact hneg
      · exfalso
        have hqle : sigNeg (b + t) ≤ 1 / 2 := by
          rw [← sigNeg_zero]
          rcases eq_or_lt_of_le hge with h0 | hpos
          · exact le_of_eq (by rw [← h0])
          · exact (sigNeg_strictAnti hpos).le
        have hmut : mu * t ≤ w / 2 := by
          have h1 := mul_le_mul_of_nonneg_left hqle hw.le
          linarith
        have ht_le : t ≤ w / (2 * mu) := by
          rw [le_div_iff₀ h2mu]
          linarith [hcomm2]
        linarith
  have hzero_iff : b + t = 0 ↔ b = -(w / (2 * mu)) := by
    constructor
    · intro h0
      have hq : sigNeg (b + t) = 1 / 2 := by rw [h0, sigNeg_zero]
      have hmut : mu * t = w / 2 := by
        rw [hkkt, hq]
        ring
      have ht_eq : t = w / (2 * mu) := by
        rw [eq_div_iff h2mu.ne']
        linarith [hcomm2]
      linarith
    · intro hb
      rcases lt_trichotomy (b + t) 0 with hlt | heq | hgt
      · exfalso
        linarith [hneg_iff.mp hlt]
      · exact heq
      · exfalso
        linarith [hpos_iff.mp hgt]
  exact ⟨⟨ht_pos, ht_lt⟩, hpos_iff, hneg_iff, hzero_iff⟩

/-- Two-field global minimality iff simultaneous KKT stationarity on both fields. -/
theorem twofield_min_iff {w₁ w₂ mu b₁ b₂ t₁ t₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hmu : 0 < mu) :
    (∀ x₁ x₂ : ℝ,
      regLogistic2D w₁ w₂ mu b₁ b₂ t₁ t₂ ≤ regLogistic2D w₁ w₂ mu b₁ b₂ x₁ x₂) ↔
      (mu * t₁ = w₁ * sigNeg (b₁ + t₁) ∧ mu * t₂ = w₂ * sigNeg (b₂ + t₂)) := by
  constructor
  · intro hmin
    have h1 : ∀ x₁ : ℝ, regLogistic1D w₁ mu b₁ t₁ ≤ regLogistic1D w₁ mu b₁ x₁ := by
      intro x₁
      have hx := hmin x₁ t₂
      unfold regLogistic2D at hx
      linarith
    have h2 : ∀ x₂ : ℝ, regLogistic1D w₂ mu b₂ t₂ ≤ regLogistic1D w₂ mu b₂ x₂ := by
      intro x₂
      have hx := hmin t₁ x₂
      unfold regLogistic2D at hx
      linarith
    exact ⟨(l2_reg_min_iff_kkt hw₁ hmu).mp h1, (l2_reg_min_iff_kkt hw₂ hmu).mp h2⟩
  · rintro ⟨hk1, hk2⟩ x₁ x₂
    have h1 := (l2_reg_min_iff_kkt hw₁ hmu).mpr hk1 x₁
    have h2 := (l2_reg_min_iff_kkt hw₂ hmu).mpr hk2 x₂
    unfold regLogistic2D
    linarith

/-- **Exact `(+, -)` Desynchronization Rectangle (`twofield_desync_rectangle_iff`)**:
At the global minimizer `(t₁, t₂)` of `regLogistic2D`, field 1 flips positive
(`b₁ + t₁ > 0`) while field 2 stays negative (`b₂ + t₂ < 0`) iff
`b₁ > -w₁ / (2 μ)` and `b₂ < -w₂ / (2 μ)`. -/
theorem twofield_desync_rectangle_iff {w₁ w₂ mu b₁ b₂ t₁ t₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hmu : 0 < mu)
    (hmin : ∀ x₁ x₂ : ℝ,
      regLogistic2D w₁ w₂ mu b₁ b₂ t₁ t₂ ≤ regLogistic2D w₁ w₂ mu b₁ b₂ x₁ x₂) :
    (0 < b₁ + t₁ ∧ b₂ + t₂ < 0) ↔
      (-(w₁ / (2 * mu)) < b₁ ∧ b₂ < -(w₂ / (2 * mu))) := by
  obtain ⟨hk1, hk2⟩ := (twofield_min_iff hw₁ hw₂ hmu).mp hmin
  have hs1 := (l2_reg_margin_sign_iff hw₁ hmu hk1).2.1
  have hs2 := (l2_reg_margin_sign_iff hw₂ hmu hk2).2.2.1
  exact and_congr hs1 hs2

/-- **Common-Prior Ordered Desynchronization Band (`equal_prior_desync_band`)**:
When both fields share a common prior `b₁ = b₂ = b`, strict `(+, -)`
desynchronization holds iff `-w₁ / (2 μ) < b < -w₂ / (2 μ)`. -/
theorem equal_prior_desync_band {w₁ w₂ mu b t₁ t₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hmu : 0 < mu)
    (hmin : ∀ x₁ x₂ : ℝ,
      regLogistic2D w₁ w₂ mu b b t₁ t₂ ≤ regLogistic2D w₁ w₂ mu b b x₁ x₂) :
    (0 < b + t₁ ∧ b + t₂ < 0) ↔
      (-(w₁ / (2 * mu)) < b ∧ b < -(w₂ / (2 * mu))) :=
  twofield_desync_rectangle_iff hw₁ hw₂ hmu hmin

/-- **Exact Band Nonemptiness Criterion (`equal_prior_band_nonempty_iff`)**:
The common-prior `(+, -)` desynchronization band `(-w₁ / (2 μ), -w₂ / (2 μ))` is
nonempty iff `w₂ < w₁` (and for `w₂ ≤ w₁`, empty iff equal weights `w₁ = w₂`). -/
theorem equal_prior_band_nonempty_iff {w₁ w₂ mu : ℝ} (hmu : 0 < mu) :
    (∃ b : ℝ, -(w₁ / (2 * mu)) < b ∧ b < -(w₂ / (2 * mu))) ↔ w₂ < w₁ := by
  have h2mu : 0 < 2 * mu := by linarith
  constructor
  · rintro ⟨b, hb1, hb2⟩
    have hlt : w₂ / (2 * mu) < w₁ / (2 * mu) := by linarith
    rw [div_lt_div_iff₀ h2mu h2mu] at hlt
    exact (mul_lt_mul_iff_left₀ h2mu).mp hlt
  · intro hlt
    refine ⟨-(w₁ + w₂) / (4 * mu), ?_, ?_⟩
    · have hdiff1 : -(w₁ + w₂) / (4 * mu) - -(w₁ / (2 * mu)) = (w₁ - w₂) / (4 * mu) := by
        field_simp [hmu.ne']
        ring
      have hpos : 0 < (w₁ - w₂) / (4 * mu) := div_pos (by linarith) (by linarith)
      linarith
    · have hdiff2 : -(w₂ / (2 * mu)) - -(w₁ + w₂) / (4 * mu) = (w₁ - w₂) / (4 * mu) := by
        field_simp [hmu.ne']
        ring
      have hpos : 0 < (w₁ - w₂) / (4 * mu) := div_pos (by linarith) (by linarith)
      linarith

/-- **Norm-Ball Equivalence from KKT Multiplier (`ball_min_from_multiplier`)**:
For any `μ > 0`, the unique L2-regularized minimizer `(t₁, t₂)` is also the
unique strict global minimizer of the unpenalized logistic loss on the closed
Euclidean ball `x₁² + x₂² ≤ t₁² + t₂²`. -/
theorem ball_min_from_multiplier {w₁ w₂ mu b₁ b₂ t₁ t₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hmu : 0 < mu)
    (hmin : ∀ x₁ x₂ : ℝ,
      regLogistic2D w₁ w₂ mu b₁ b₂ t₁ t₂ ≤ regLogistic2D w₁ w₂ mu b₁ b₂ x₁ x₂)
    {x₁ x₂ : ℝ} (hball : x₁ ^ 2 + x₂ ^ 2 ≤ t₁ ^ 2 + t₂ ^ 2) :
    w₁ * softplusNeg (b₁ + t₁) + w₂ * softplusNeg (b₂ + t₂) ≤
      w₁ * softplusNeg (b₁ + x₁) + w₂ * softplusNeg (b₂ + x₂) ∧
    ((x₁ ≠ t₁ ∨ x₂ ≠ t₂) →
      w₁ * softplusNeg (b₁ + t₁) + w₂ * softplusNeg (b₂ + t₂) <
        w₁ * softplusNeg (b₁ + x₁) + w₂ * softplusNeg (b₂ + x₂)) := by
  obtain ⟨hk1, hk2⟩ := (twofield_min_iff hw₁ hw₂ hmu).mp hmin
  have hg1 := l2_reg_min_gap hw₁ hk1 (x₁ - t₁)
  have hg2 := l2_reg_min_gap hw₂ hk2 (x₂ - t₂)
  have ha1 : t₁ + (x₁ - t₁) = x₁ := by ring
  have ha2 : t₂ + (x₂ - t₂) = x₂ := by ring
  rw [ha1] at hg1
  rw [ha2] at hg2
  unfold regLogistic1D at hg1 hg2
  have hrad : 0 ≤ (mu / 2) * ((t₁ ^ 2 + t₂ ^ 2) - (x₁ ^ 2 + x₂ ^ 2)) :=
    mul_nonneg (by linarith) (by linarith)
  have hsq_nn : 0 ≤ (mu / 2) * ((x₁ - t₁) ^ 2 + (x₂ - t₂) ^ 2) :=
    mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hquad1 : (mu / 2) * ((t₁ ^ 2 + t₂ ^ 2) - (x₁ ^ 2 + x₂ ^ 2)) =
      ((mu / 2) * t₁ ^ 2 - (mu / 2) * x₁ ^ 2) + ((mu / 2) * t₂ ^ 2 - (mu / 2) * x₂ ^ 2) := by
    ring
  have hquad2 : (mu / 2) * ((x₁ - t₁) ^ 2 + (x₂ - t₂) ^ 2) =
      (mu / 2) * (x₁ - t₁) ^ 2 + (mu / 2) * (x₂ - t₂) ^ 2 := by ring
  have hcomb : (mu / 2) * ((t₁ ^ 2 + t₂ ^ 2) - (x₁ ^ 2 + x₂ ^ 2)) +
      (mu / 2) * ((x₁ - t₁) ^ 2 + (x₂ - t₂) ^ 2) ≤
      (w₁ * softplusNeg (b₁ + x₁) + w₂ * softplusNeg (b₂ + x₂)) -
        (w₁ * softplusNeg (b₁ + t₁) + w₂ * softplusNeg (b₂ + t₂)) := by
    linarith
  refine ⟨by linarith, ?_⟩
  intro hne
  have hsq_of_ne : ∀ {z : ℝ}, z ≠ 0 → 0 < z ^ 2 := by
    intro z hz
    rcases lt_trichotomy z 0 with hlt | heq | hgt
    · have hsq : z ^ 2 = (-z) * (-z) := by ring
      rw [hsq]
      exact mul_pos (by linarith) (by linarith)
    · exact False.elim (hz heq)
    · have hsq : z ^ 2 = z * z := by ring
      rw [hsq]
      exact mul_pos hgt hgt
  have hsq_pos : 0 < (x₁ - t₁) ^ 2 + (x₂ - t₂) ^ 2 := by
    rcases hne with h1 | h2
    · have h1p : 0 < (x₁ - t₁) ^ 2 := hsq_of_ne (sub_ne_zero.mpr h1)
      linarith [sq_nonneg (x₂ - t₂)]
    · have h2p : 0 < (x₂ - t₂) ^ 2 := hsq_of_ne (sub_ne_zero.mpr h2)
      linarith [sq_nonneg (x₁ - t₁)]
  have hstrict : 0 < (mu / 2) * ((x₁ - t₁) ^ 2 + (x₂ - t₂) ^ 2) :=
    mul_pos (by linarith) hsq_pos
  linarith

private lemma opposed_kkt_strictMono {w₁ w₂ c₁ c₂ u₁ u₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (b₁ b₂ : ℝ) (hu : u₁ < u₂) :
    w₂ * c₂ * sigNeg (b₂ - c₂ * u₁) - w₁ * c₁ * sigNeg (b₁ + c₁ * u₁) <
      w₂ * c₂ * sigNeg (b₂ - c₂ * u₂) - w₁ * c₁ * sigNeg (b₁ + c₁ * u₂) := by
  have h1 : b₁ + c₁ * u₁ < b₁ + c₁ * u₂ := by
    have := mul_lt_mul_of_pos_left hu hc₁
    linarith
  have h2 : b₂ - c₂ * u₂ < b₂ - c₂ * u₁ := by
    have := mul_lt_mul_of_pos_left hu hc₂
    linarith
  have hq1 : sigNeg (b₁ + c₁ * u₂) < sigNeg (b₁ + c₁ * u₁) := sigNeg_strictAnti h1
  have hq2 : sigNeg (b₂ - c₂ * u₁) < sigNeg (b₂ - c₂ * u₂) := sigNeg_strictAnti h2
  have hm1 : w₁ * c₁ * sigNeg (b₁ + c₁ * u₂) < w₁ * c₁ * sigNeg (b₁ + c₁ * u₁) :=
    mul_lt_mul_of_pos_left hq1 (mul_pos hw₁ hc₁)
  have hm2 : w₂ * c₂ * sigNeg (b₂ - c₂ * u₁) < w₂ * c₂ * sigNeg (b₂ - c₂ * u₂) :=
    mul_lt_mul_of_pos_left hq2 (mul_pos hw₂ hc₂)
  linarith

/-- Existence and uniqueness of the stationary point of the opposing-leverage
1D binary logistic objective `F(u) = w₁ φ(b₁ + c₁ u) + w₂ φ(b₂ - c₂ u)`. -/
theorem opposed_leverage_exists_unique {w₁ w₂ c₁ c₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (b₁ b₂ : ℝ) :
    ∃! u : ℝ, w₁ * c₁ * sigNeg (b₁ + c₁ * u) = w₂ * c₂ * sigNeg (b₂ - c₂ * u) := by
  let H : ℝ → ℝ := fun u =>
    w₂ * c₂ * sigNeg (b₂ - c₂ * u) - w₁ * c₁ * sigNeg (b₁ + c₁ * u)
  have hwc1 : 0 < w₁ * c₁ := mul_pos hw₁ hc₁
  have hwc2 : 0 < w₂ * c₂ := mul_pos hw₂ hc₂
  have hcont : Continuous H := by
    have hlin1 : Continuous (fun u : ℝ => b₁ + c₁ * u) :=
      continuous_const.add (continuous_const.mul continuous_id)
    have hlin2 : Continuous (fun u : ℝ => b₂ - c₂ * u) :=
      continuous_const.sub (continuous_const.mul continuous_id)
    have hden1 : Continuous (fun u : ℝ => 1 + Real.exp (b₁ + c₁ * u)) :=
      continuous_const.add (Real.continuous_exp.comp hlin1)
    have hden2 : Continuous (fun u : ℝ => 1 + Real.exp (b₂ - c₂ * u)) :=
      continuous_const.add (Real.continuous_exp.comp hlin2)
    have hs1 : Continuous (fun u : ℝ => sigNeg (b₁ + c₁ * u)) :=
      continuous_const.div hden1
        (fun u => (by linarith [Real.exp_pos (b₁ + c₁ * u)] : 1 + Real.exp (b₁ + c₁ * u) ≠ 0))
    have hs2 : Continuous (fun u : ℝ => sigNeg (b₂ - c₂ * u)) :=
      continuous_const.div hden2
        (fun u => (by linarith [Real.exp_pos (b₂ - c₂ * u)] : 1 + Real.exp (b₂ - c₂ * u) ≠ 0))
    exact (continuous_const.mul hs2).sub (continuous_const.mul hs1)
  set K₁ : ℝ := 2 * (w₂ * c₂) / (w₁ * c₁)
  set K₂ : ℝ := 2 * (w₁ * c₁) / (w₂ * c₂)
  have hK₁ : 0 < K₁ := div_pos (by linarith) hwc1
  have hK₂ : 0 < K₂ := div_pos (by linarith) hwc2
  set uL : ℝ := min (-b₁ / c₁) ((b₂ - K₁) / c₂)
  set uR : ℝ := max (b₂ / c₂) ((K₂ - b₁) / c₁)
  have huL_le_uR : uL ≤ uR := by
    have h1 : uL ≤ -b₁ / c₁ := min_le_left _ _
    have h2 : (K₂ - b₁) / c₁ ≤ uR := le_max_right _ _
    have hdiff : (K₂ - b₁) / c₁ - (-b₁ / c₁) = K₂ / c₁ := by
      field_simp [hc₁.ne']
      ring
    have hpos : 0 < K₂ / c₁ := div_pos hK₂ hc₁
    linarith
  have hHL : H uL < 0 := by
    have h1 : c₁ * uL ≤ -b₁ := by
      have hm := mul_le_mul_of_nonneg_left (min_le_left (-b₁ / c₁) ((b₂ - K₁) / c₂)) hc₁.le
      have hc : c₁ * (-b₁ / c₁) = -b₁ := mul_div_cancel₀ (-b₁) hc₁.ne'
      linarith
    have hb1_le : b₁ + c₁ * uL ≤ 0 := by linarith
    have hexp1 : Real.exp (b₁ + c₁ * uL) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr hb1_le
    have hden1 : 0 < 1 + Real.exp (b₁ + c₁ * uL) := by linarith [Real.exp_pos (b₁ + c₁ * uL)]
    have hq1_ge : 1 / 2 ≤ sigNeg (b₁ + c₁ * uL) := by
      unfold sigNeg
      rw [div_le_div_iff₀ (by norm_num) hden1]
      linarith
    have ht1 : (w₁ * c₁) / 2 ≤ w₁ * c₁ * sigNeg (b₁ + c₁ * uL) := by
      have hm := mul_le_mul_of_nonneg_left hq1_ge hwc1.le
      linarith
    have h2 : c₂ * uL ≤ b₂ - K₁ := by
      have hm := mul_le_mul_of_nonneg_left (min_le_right (-b₁ / c₁) ((b₂ - K₁) / c₂)) hc₂.le
      have hc : c₂ * ((b₂ - K₁) / c₂) = b₂ - K₁ := mul_div_cancel₀ (b₂ - K₁) hc₂.ne'
      linarith
    have hK1_lt : K₁ < 1 + Real.exp (b₂ - c₂ * uL) := by
      have he := Real.add_one_le_exp (b₂ - c₂ * uL)
      linarith
    have hden2 : 0 < 1 + Real.exp (b₂ - c₂ * uL) := by linarith [Real.exp_pos (b₂ - c₂ * uL)]
    have hq2_lt : sigNeg (b₂ - c₂ * uL) < 1 / K₁ := by
      unfold sigNeg
      rw [div_lt_div_iff₀ hden2 hK₁]
      linarith
    have hK1_mul : K₁ * (w₁ * c₁) = 2 * (w₂ * c₂) := div_mul_cancel₀ (2 * (w₂ * c₂)) hwc1.ne'
    have hK1_id : w₂ * c₂ * (1 / K₁) = (w₁ * c₁) / 2 := by
      rw [one_div, ← div_eq_mul_inv]
      refine div_eq_div_of_mul_eq hK₁.ne' (by norm_num) ?_
      calc (w₂ * c₂) * 2 = 2 * (w₂ * c₂) := by ring
        _ = K₁ * (w₁ * c₁) := hK1_mul.symm
        _ = (w₁ * c₁) * K₁ := by ring
    have ht2 : w₂ * c₂ * sigNeg (b₂ - c₂ * uL) < (w₁ * c₁) / 2 := by
      have hm := mul_lt_mul_of_pos_left hq2_lt hwc2
      linarith
    dsimp [H]
    linarith
  have hHR : 0 < H uR := by
    have h1 : b₂ ≤ c₂ * uR := by
      have hm := mul_le_mul_of_nonneg_left (le_max_left (b₂ / c₂) ((K₂ - b₁) / c₁)) hc₂.le
      have hc : c₂ * (b₂ / c₂) = b₂ := mul_div_cancel₀ b₂ hc₂.ne'
      linarith
    have hb2_le : b₂ - c₂ * uR ≤ 0 := by linarith
    have hexp2 : Real.exp (b₂ - c₂ * uR) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr hb2_le
    have hden2 : 0 < 1 + Real.exp (b₂ - c₂ * uR) := by linarith [Real.exp_pos (b₂ - c₂ * uR)]
    have hq2_ge : 1 / 2 ≤ sigNeg (b₂ - c₂ * uR) := by
      unfold sigNeg
      rw [div_le_div_iff₀ (by norm_num) hden2]
      linarith
    have ht2 : (w₂ * c₂) / 2 ≤ w₂ * c₂ * sigNeg (b₂ - c₂ * uR) := by
      have hm := mul_le_mul_of_nonneg_left hq2_ge hwc2.le
      linarith
    have h2 : K₂ - b₁ ≤ c₁ * uR := by
      have hm := mul_le_mul_of_nonneg_left (le_max_right (b₂ / c₂) ((K₂ - b₁) / c₁)) hc₁.le
      have hc : c₁ * ((K₂ - b₁) / c₁) = K₂ - b₁ := mul_div_cancel₀ (K₂ - b₁) hc₁.ne'
      linarith
    have hK2_lt : K₂ < 1 + Real.exp (b₁ + c₁ * uR) := by
      have he := Real.add_one_le_exp (b₁ + c₁ * uR)
      linarith
    have hden1 : 0 < 1 + Real.exp (b₁ + c₁ * uR) := by linarith [Real.exp_pos (b₁ + c₁ * uR)]
    have hq1_lt : sigNeg (b₁ + c₁ * uR) < 1 / K₂ := by
      unfold sigNeg
      rw [div_lt_div_iff₀ hden1 hK₂]
      linarith
    have hK2_mul : K₂ * (w₂ * c₂) = 2 * (w₁ * c₁) := div_mul_cancel₀ (2 * (w₁ * c₁)) hwc2.ne'
    have hK2_id : w₁ * c₁ * (1 / K₂) = (w₂ * c₂) / 2 := by
      rw [one_div, ← div_eq_mul_inv]
      refine div_eq_div_of_mul_eq hK₂.ne' (by norm_num) ?_
      calc (w₁ * c₁) * 2 = 2 * (w₁ * c₁) := by ring
        _ = K₂ * (w₂ * c₂) := hK2_mul.symm
        _ = (w₂ * c₂) * K₂ := by ring
    have ht1 : w₁ * c₁ * sigNeg (b₁ + c₁ * uR) < (w₂ * c₂) / 2 := by
      have hm := mul_lt_mul_of_pos_left hq1_lt hwc1
      linarith
    dsimp [H]
    linarith
  have h0mem : (0 : ℝ) ∈ Set.Icc (H uL) (H uR) := ⟨hHL.le, hHR.le⟩
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc huL_le_uR hcont.continuousOn h0mem
  have hukkt : w₁ * c₁ * sigNeg (b₁ + c₁ * u) = w₂ * c₂ * sigNeg (b₂ - c₂ * u) := by
    dsimp [H] at hu
    linarith
  refine ⟨u, hukkt, ?_⟩
  intro u' hu'
  rcases lt_trichotomy u' u with hlt | heq | hgt
  · exfalso
    have := opposed_kkt_strictMono hw₁ hw₂ hc₁ hc₂ b₁ b₂ hlt
    linarith
  · exact heq
  · exfalso
    have := opposed_kkt_strictMono hw₁ hw₂ hc₁ hc₂ b₁ b₂ hgt
    linarith

/-- Global minimality of the opposing-leverage 1D logistic objective iff
stationary balance `w₁ c₁ q(b₁ + c₁ u) = w₂ c₂ q(b₂ - c₂ u)`. -/
theorem opposed_leverage_min_iff_kkt {w₁ w₂ c₁ c₂ b₁ b₂ u : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (∀ x : ℝ, opposedObj w₁ w₂ c₁ c₂ b₁ b₂ u ≤ opposedObj w₁ w₂ c₁ c₂ b₁ b₂ x) ↔
      w₁ * c₁ * sigNeg (b₁ + c₁ * u) = w₂ * c₂ * sigNeg (b₂ - c₂ * u) := by
  have hstrict_at_kkt : ∀ {v x : ℝ},
      w₁ * c₁ * sigNeg (b₁ + c₁ * v) = w₂ * c₂ * sigNeg (b₂ - c₂ * v) →
      opposedObj w₁ w₂ c₁ c₂ b₁ b₂ v ≤ opposedObj w₁ w₂ c₁ c₂ b₁ b₂ x ∧
      (x ≠ v → opposedObj w₁ w₂ c₁ c₂ b₁ b₂ v < opposedObj w₁ w₂ c₁ c₂ b₁ b₂ x) := by
    intro v x hv
    set s : ℝ := x - v
    have hx1 : b₁ + c₁ * x = (b₁ + c₁ * v) + c₁ * s := by dsimp [s]; ring
    have hx2 : b₂ - c₂ * x = (b₂ - c₂ * v) + -(c₂ * s) := by dsimp [s]; ring
    have hsup1 := softplus_support (b₁ + c₁ * v) (c₁ * s)
    have hsup2 := softplus_support (b₂ - c₂ * v) (-(c₂ * s))
    rw [← hx1] at hsup1
    rw [← hx2] at hsup2
    have hcancel : w₁ * (-sigNeg (b₁ + c₁ * v) * (c₁ * s)) +
        w₂ * (-sigNeg (b₂ - c₂ * v) * -(c₂ * s)) = 0 := by
      calc w₁ * (-sigNeg (b₁ + c₁ * v) * (c₁ * s)) +
            w₂ * (-sigNeg (b₂ - c₂ * v) * -(c₂ * s))
          = (w₂ * c₂ * sigNeg (b₂ - c₂ * v) - w₁ * c₁ * sigNeg (b₁ + c₁ * v)) * s := by ring
        _ = 0 := by rw [hv]; ring
    have hdist1 : w₁ * (softplusNeg (b₁ + c₁ * x) - softplusNeg (b₁ + c₁ * v)) =
        w₁ * softplusNeg (b₁ + c₁ * x) - w₁ * softplusNeg (b₁ + c₁ * v) := by ring
    have hdist2 : w₂ * (softplusNeg (b₂ - c₂ * x) - softplusNeg (b₂ - c₂ * v)) =
        w₂ * softplusNeg (b₂ - c₂ * x) - w₂ * softplusNeg (b₂ - c₂ * v) := by ring
    constructor
    · have hm1 := mul_le_mul_of_nonneg_left hsup1.1 hw₁.le
      have hm2 := mul_le_mul_of_nonneg_left hsup2.1 hw₂.le
      unfold opposedObj
      linarith
    · intro hne
      have hsne : s ≠ 0 := sub_ne_zero.mpr hne
      have hm1 := mul_lt_mul_of_pos_left (hsup1.2 (mul_ne_zero hc₁.ne' hsne)) hw₁
      have hm2 := mul_le_mul_of_nonneg_left hsup2.1 hw₂.le
      unfold opposedObj
      linarith
  constructor
  · intro hmin
    obtain ⟨u₀, hu₀, _⟩ := opposed_leverage_exists_unique hw₁ hw₂ hc₁ hc₂ b₁ b₂
    rcases eq_or_ne u u₀ with rfl | hne
    · exact hu₀
    · exfalso
      have hlt := (hstrict_at_kkt hu₀).2 hne
      linarith [hmin u₀]
  · intro hkkt x
    exact (hstrict_at_kkt hkkt).1

/-- **Opposing Shared-Leverage Margin Classification (`opposed_leverage_margin_iff`)**:
At the global minimizer `u` of `F(u) = w₁ φ(b₁ + c₁ u) + w₂ φ(b₂ - c₂ u)`,
with `U = max (-b₁ / c₁) (b₂ / c₂)`, strict `(+, -)` desynchronization holds iff
`(1 + exp (b₁ + c₁ U)) / (1 + exp (b₂ - c₂ U)) < (w₁ c₁) / (w₂ c₂)`. -/
theorem opposed_leverage_margin_iff {w₁ w₂ c₁ c₂ b₁ b₂ u : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hmin : ∀ x : ℝ, opposedObj w₁ w₂ c₁ c₂ b₁ b₂ u ≤ opposedObj w₁ w₂ c₁ c₂ b₁ b₂ x) :
    (0 < b₁ + c₁ * u ∧ b₂ - c₂ * u < 0) ↔
      (1 + Real.exp (b₁ + c₁ * max (-b₁ / c₁) (b₂ / c₂))) /
        (1 + Real.exp (b₂ - c₂ * max (-b₁ / c₁) (b₂ / c₂))) <
      (w₁ * c₁) / (w₂ * c₂) := by
  have hkkt := (opposed_leverage_min_iff_kkt hw₁ hw₂ hc₁ hc₂).mp hmin
  set U : ℝ := max (-b₁ / c₁) (b₂ / c₂)
  have h1 : (0 < b₁ + c₁ * u ∧ b₂ - c₂ * u < 0) ↔ U < u := by
    have ha : 0 < b₁ + c₁ * u ↔ -b₁ / c₁ < u := by
      rw [div_lt_iff₀ hc₁]
      have hcomm : u * c₁ = c₁ * u := mul_comm u c₁
      constructor
      · intro h
        linarith
      · intro h
        linarith
    have hb : b₂ - c₂ * u < 0 ↔ b₂ / c₂ < u := by
      rw [div_lt_iff₀ hc₂]
      have hcomm : u * c₂ = c₂ * u := mul_comm u c₂
      constructor
      · intro h
        linarith
      · intro h
        linarith
    rw [ha, hb, ← max_lt_iff]
  have h2 : U < u ↔
      w₂ * c₂ * sigNeg (b₂ - c₂ * U) - w₁ * c₁ * sigNeg (b₁ + c₁ * U) < 0 := by
    constructor
    · intro hlt
      have hm := opposed_kkt_strictMono hw₁ hw₂ hc₁ hc₂ b₁ b₂ hlt
      linarith
    · intro hneg
      rcases lt_trichotomy U u with hlt | heq | hgt
      · exact hlt
      · exfalso
        rw [heq] at hneg
        linarith
      · exfalso
        have hm := opposed_kkt_strictMono hw₁ hw₂ hc₁ hc₂ b₁ b₂ hgt
        linarith
  have h3 : w₂ * c₂ * sigNeg (b₂ - c₂ * U) - w₁ * c₁ * sigNeg (b₁ + c₁ * U) < 0 ↔
      (1 + Real.exp (b₁ + c₁ * U)) / (1 + Real.exp (b₂ - c₂ * U)) <
        (w₁ * c₁) / (w₂ * c₂) := by
    have hd1 : 0 < 1 + Real.exp (b₁ + c₁ * U) := by linarith [Real.exp_pos (b₁ + c₁ * U)]
    have hd2 : 0 < 1 + Real.exp (b₂ - c₂ * U) := by linarith [Real.exp_pos (b₂ - c₂ * U)]
    have hwc2 : 0 < w₂ * c₂ := mul_pos hw₂ hc₂
    unfold sigNeg
    have hrew1 : w₁ * c₁ * (1 / (1 + Real.exp (b₁ + c₁ * U))) =
        (w₁ * c₁) / (1 + Real.exp (b₁ + c₁ * U)) := by
      rw [one_div, div_eq_mul_inv]
    have hrew2 : w₂ * c₂ * (1 / (1 + Real.exp (b₂ - c₂ * U))) =
        (w₂ * c₂) / (1 + Real.exp (b₂ - c₂ * U)) := by
      rw [one_div, div_eq_mul_inv]
    have hsub : (w₂ * c₂) / (1 + Real.exp (b₂ - c₂ * U)) -
          (w₁ * c₁) / (1 + Real.exp (b₁ + c₁ * U)) < 0 ↔
        (w₂ * c₂) / (1 + Real.exp (b₂ - c₂ * U)) <
          (w₁ * c₁) / (1 + Real.exp (b₁ + c₁ * U)) := by
      constructor
      · intro h
        linarith
      · intro h
        linarith
    rw [hrew1, hrew2, hsub, div_lt_div_iff₀ hd2 hd1, div_lt_div_iff₀ hd2 hwc2]
    have hcomm : (1 + Real.exp (b₁ + c₁ * U)) * (w₂ * c₂) =
        (w₂ * c₂) * (1 + Real.exp (b₁ + c₁ * U)) := mul_comm _ _
    constructor
    · intro h
      linarith
    · intro h
      linarith
  exact h1.trans (h2.trans h3)

/-! ## Transitive Kernel Axiom Audit -/

#print axioms rms_scale_pos
#print axioms rms_affine_logits
#print axioms rms_order_invariance
#print axioms takeover_pos_iff
#print axioms takeover_neg_iff
#print axioms strict_grammar_vertex_iff
#print axioms simultaneous_grammar_iff
#print axioms knife_edge_equal_slope_and_mean
#print axioms knife_edge_intercept_counterexample
#print axioms routed_write_separation
#print axioms window_schur_decomposition
#print axioms window_common_differential_equal_norm
#print axioms window_selective_readout_bound
#print axioms window_selective_readout_attained
#print axioms window_kernel_iff
#print axioms window_nonidentifiable_iff
#print axioms gram_trace_det_gap
#print axioms gram_condition_optimal_iff
#print axioms decision_weight_ratio
#print axioms equal_decision_weight_ratio
#print axioms gradient_sign_dominance
#print axioms weighted_gradient_sign_dominance
#print axioms sigNeg_range
#print axioms sigNeg_strictAnti
#print axioms softplus_support
#print axioms kkt_exists_unique
#print axioms l2_reg_min_gap
#print axioms l2_reg_min_iff_kkt
#print axioms l2_reg_margin_sign_iff
#print axioms twofield_min_iff
#print axioms twofield_desync_rectangle_iff
#print axioms equal_prior_desync_band
#print axioms equal_prior_band_nonempty_iff
#print axioms ball_min_from_multiplier
#print axioms opposed_leverage_exists_unique
#print axioms opposed_leverage_min_iff_kkt
#print axioms opposed_leverage_margin_iff

end Stage12Math.C4
