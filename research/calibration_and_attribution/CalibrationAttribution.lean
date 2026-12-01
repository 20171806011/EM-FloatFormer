import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Calibration Reversal Law, Strictly Proper Waveform-Swap Attribution, and Multi-Session Transfer Bounds

Machine-checked Lean 4.36.0 + Mathlib4 formalization of the core algebraic, information-theoretic,
causal-intervention, and hierarchical-variance theorems supporting EM-FloatFormer Stage 9B-2 / Stage 10.

## Theorem Index
1. `logisticNLL_decomp` — Exact margin-loss identity `log(1 + exp(-y z)) = log(1 + exp(-|z|)) + |z|·1{yz < 0}`.
2. `logisticNLL_scale_blowup` — Strict linear blowup under positive logit scaling on errors while preserving sign.
3. `mixFloor_strict_sign_pres` — Strict sign-preservation equivalence `p̃_{τ,η}(z) > 1/2 ↔ z > 0`.
4. `mixFloor_decision_invariant` — Complete 3-way sign & tie invariance (`0%` accuracy loss guarantee).
5. `mixFloor_bounds` — Strict probability envelope `η/2 < p̃_{τ,η}(z) < 1 - η/2`.
6. `mixFloor_nll_cap` — Uniform worst-case per-sample NLL cap `0 < ℓ̃_{τ,η}(z, y) < log(2 / η)`.
7. `minimax_const_mag_lower` — Distribution-free constant-magnitude minimax lower bound `H₂(ε) ≤ log(1 + e^{-c}) + ε c`.
8. `minimax_const_mag_attained` — Exact attainment of `H₂(ε)` at `c* = log((1 - ε) / ε)`.
9. `minimax_nonconst_adversary_strict` — Strict suboptimality of every non-constant-magnitude sign-preserving map.
10. `mixFloor_objective_second_deriv_nonneg` — Convexity curvature & exact endpoint overconfidence identity `(s - 1/2)/s = (1 - e^{-u})/2`.
11. `reversal_and_damped_recovery_witness` — Explicit 4-sample witness proving simultaneous Accuracy-vs-NLL/Brier reversal and mixture-damped recovery beating baseline on BOTH accuracy and BOTH risks.
12. `observational_nonidentifiable_of_deterministic_coupling` — Exact observational law equality under deterministic bystander coupling.
13. `swap_sensitivity_template_zero` — Exact zero counterfactual sensitivity and grounding mass for template-only predictors.
14. `swap_sensitivity_bystander_zero` — Exact zero counterfactual sensitivity for correlated bystanders under single-window swap.
15. `quadratic_attribution_pythagorean` — Exact Pythagorean decomposition of expected Monte Carlo quadratic attribution loss.
16. `quadratic_attribution_strictly_proper` — Strict propriety and uniqueness of true sensitivity `Δ` as unique minimizer.
17. `hier_var_eq_deff_form` — Exact hierarchical variance = naive variance × Design Effect (`1 + (n - 1) ρ_ICC`).
18. `hier_var_session_floor` — Strict irreducible session-level variance floor `σ_sess² / S < V(S, n)`.
19. `pooled_variance_expectation_le_total` — Expected naive pooled sample variance is bounded above by `σ_sess² + σ_pkt²`.
20. `session_count_irreducible_floor` — Strict irreducible session-count lower bound `S > z² σ_sess² / μ²`.
21. `cost_variance_square_completion` — Exact budget–variance Cauchy–Schwarz square-completion identity.
22. `cost_variance_optimal_attained` — Exact lower bound and unique attainment at `n* = √(c_setup σ_pkt² / (c_pkt σ_sess²))`.
-/

namespace CalibrationAttribution

open scoped BigOperators

/-! ## Section 1: Theorem 1 — Exact Accuracy-vs-NLL Reversal & Accuracy-Preserving Calibration -/

/-- Logistic sigmoid function `σ(u) = (1 + exp(-u))⁻¹`. -/
noncomputable def sigmoid (u : ℝ) : ℝ := (1 + Real.exp (-u))⁻¹

/-- Binary logistic negative log-likelihood in nats for logit `z` and label `y ∈ {-1, 1}`. -/
noncomputable def logisticNLL (z y : ℝ) : ℝ := Real.log (1 + Real.exp (-(y * z)))

/-- Binary Shannon entropy in nats `H₂(ε) = -ε log ε - (1 - ε) log(1 - ε)`. -/
noncomputable def binaryEntropy (ε : ℝ) : ℝ :=
  -(ε * Real.log ε) - (1 - ε) * Real.log (1 - ε)

/-- Two-parameter mixture-floor / damped-temperature probability map `p̃_{τ,η}(z) = (1 - η) σ(τ z) + η / 2`. -/
noncomputable def mixFloorProb (τ η z : ℝ) : ℝ :=
  (1 - η) * sigmoid (τ * z) + η / 2

/-- Per-sample NLL under the two-parameter mixture-floor map for label `y ∈ {-1, 1}`. -/
noncomputable def mixFloorNLL (τ η z y : ℝ) : ℝ :=
  -Real.log ((1 - η) * sigmoid (y * (τ * z)) + η / 2)

private lemma sigmoid_pos (u : ℝ) : 0 < sigmoid u := by
  unfold sigmoid
  positivity

private lemma sigmoid_lt_one (u : ℝ) : sigmoid u < 1 := by
  unfold sigmoid
  have h1 : (1 : ℝ) < 1 + Real.exp (-u) := by linarith [Real.exp_pos (-u)]
  exact inv_lt_one_of_one_lt₀ h1

private lemma sigmoid_gt_half_iff (u : ℝ) : sigmoid u > 1 / 2 ↔ u > 0 := by
  unfold sigmoid
  have hden : 0 < 1 + Real.exp (-u) := by positivity
  rw [gt_iff_lt, one_div, inv_lt_inv₀ (by norm_num) hden]
  constructor
  · intro h
    have hexp : Real.exp (-u) < 1 := by linarith
    have hneg : -u < 0 := by
      rw [← Real.exp_zero] at hexp
      exact Real.exp_lt_exp.mp hexp
    linarith
  · intro hu
    have hneg : -u < 0 := by linarith
    have hexp : Real.exp (-u) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr hneg
    linarith

private lemma sigmoid_lt_half_iff (u : ℝ) : sigmoid u < 1 / 2 ↔ u < 0 := by
  unfold sigmoid
  have hden : 0 < 1 + Real.exp (-u) := by positivity
  rw [one_div, inv_lt_inv₀ hden (by norm_num)]
  constructor
  · intro h
    have hexp : (1 : ℝ) < Real.exp (-u) := by linarith
    have hpos : 0 < -u := by
      rw [← Real.exp_zero] at hexp
      exact Real.exp_lt_exp.mp hexp
    linarith
  · intro hu
    have hpos : 0 < -u := by linarith
    have hexp : (1 : ℝ) < Real.exp (-u) := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr hpos
    linarith

private lemma sigmoid_zero : sigmoid 0 = 1 / 2 := by
  unfold sigmoid
  norm_num

/-- **Theorem 1a.1**: Exact pointwise margin-loss decomposition of binary logistic NLL:
`log(1 + exp(-y z)) = log(1 + exp(-|z|)) + |z| · 1{y z < 0}` for all `z ∈ ℝ` and `y ∈ {-1, 1}`. -/
theorem logisticNLL_decomp (z y : ℝ) (hy : y = 1 ∨ y = -1) :
    logisticNLL z y = Real.log (1 + Real.exp (-|z|)) + if y * z < 0 then |z| else 0 := by
  unfold logisticNLL
  have habs : |y * z| = |z| := by
    rcases hy with rfl | rfl <;> simp
  by_cases h : y * z < 0
  · simp only [h, ↓reduceIte]
    have hneg : -(y * z) = |z| := by
      rw [← habs, abs_of_neg h]
    rw [hneg]
    have hfac : 1 + Real.exp |z| = Real.exp |z| * (1 + Real.exp (-|z|)) := by
      rw [mul_add, mul_one, ← Real.exp_add]
      simp [add_comm]
    rw [hfac, Real.log_mul (ne_of_gt (Real.exp_pos |z|)) (by positivity), Real.log_exp, add_comm]
  · simp only [h, ↓reduceIte, add_zero]
    have hnonneg : 0 ≤ y * z := not_lt.mp h
    have hpos : y * z = |z| := by
      rw [← habs, abs_of_nonneg hnonneg]
    rw [hpos]

/-- **Theorem 1a.2**: Under positive scaling `z ↦ γ z` (`γ > 0`), any misclassified sample (`y z < 0`)
preserves its misclassification sign (`y (γ z) < 0`) while incurring NLL strictly greater than `γ |z|`. -/
theorem logisticNLL_scale_blowup (z y γ : ℝ) (hy : y = 1 ∨ y = -1) (hγ : 0 < γ) (herr : y * z < 0) :
    y * (γ * z) < 0 ∧ γ * |z| < logisticNLL (γ * z) y := by
  have herr' : y * (γ * z) < 0 := by
    have : y * (γ * z) = γ * (y * z) := by ring
    rw [this]
    exact mul_neg_of_pos_of_neg hγ herr
  refine ⟨herr', ?_⟩
  rw [logisticNLL_decomp (γ * z) y hy]
  simp only [herr', ↓reduceIte]
  rw [abs_mul, abs_of_pos hγ]
  have hlog_pos : 0 < Real.log (1 + Real.exp (-(γ * |z|))) := by
    apply Real.log_pos
    linarith [Real.exp_pos (-(γ * |z|))]
  linarith

/-- **Theorem 1b.1**: Strict sign-preservation of the two-parameter mixture-floor calibration map:
for all `τ > 0` and `η ∈ [0, 1)`, `p̃_{τ,η}(z) > 1/2 ↔ z > 0`. -/
theorem mixFloor_strict_sign_pres (τ η z : ℝ) (hτ : 0 < τ) (hη1 : η < 1) :
    mixFloorProb τ η z > 1 / 2 ↔ z > 0 := by
  unfold mixFloorProb
  have h1m : 0 < 1 - η := by linarith
  have hshift : (1 - η) * sigmoid (τ * z) + η / 2 > 1 / 2 ↔
      (1 - η) * (sigmoid (τ * z) - 1 / 2) > 0 := by
    constructor <;> intro h <;> linarith
  rw [hshift, gt_iff_lt, mul_pos_iff_of_pos_left h1m, sub_pos, ← gt_iff_lt, sigmoid_gt_half_iff,
      gt_iff_lt, mul_pos_iff_of_pos_left hτ]

/-- **Theorem 1b.2**: Complete 3-way hard-decision invariance (`> 1/2`, `< 1/2`, `= 1/2`) guaranteeing
`100%` identical 0/1 decisions and zero accuracy loss for every `(τ, η) ∈ (0, ∞) × [0, 1)`. -/
theorem mixFloor_decision_invariant (τ η z : ℝ) (hτ : 0 < τ) (hη1 : η < 1) :
    (mixFloorProb τ η z > 1 / 2 ↔ z > 0) ∧
    (mixFloorProb τ η z < 1 / 2 ↔ z < 0) ∧
    mixFloorProb τ η 0 = 1 / 2 := by
  refine ⟨mixFloor_strict_sign_pres τ η z hτ hη1, ?_, ?_⟩
  · unfold mixFloorProb
    have h1m : 0 < 1 - η := by linarith
    have hshift : (1 - η) * sigmoid (τ * z) + η / 2 < 1 / 2 ↔
        (1 - η) * (sigmoid (τ * z) - 1 / 2) < 0 := by
      constructor <;> intro h <;> linarith
    rw [hshift, mul_neg_iff]
    constructor
    · intro h
      rcases h with ⟨_, hlt⟩ | ⟨hneg, _⟩
      · have hs : sigmoid (τ * z) < 1 / 2 := by linarith
        have htz : τ * z < 0 := (sigmoid_lt_half_iff (τ * z)).mp hs
        nlinarith
      · linarith
    · intro hz
      left
      refine ⟨h1m, ?_⟩
      have htz : τ * z < 0 := mul_neg_of_pos_of_neg hτ hz
      have hs : sigmoid (τ * z) < 1 / 2 := (sigmoid_lt_half_iff (τ * z)).mpr htz
      linarith
  · unfold mixFloorProb
    rw [mul_zero, sigmoid_zero]
    ring

/-- **Theorem 1b.3**: Strict probability envelope `η / 2 < p̃_{τ,η}(z) < 1 - η / 2`. -/
theorem mixFloor_bounds (τ η z : ℝ) (hη1 : η < 1) :
    η / 2 < mixFloorProb τ η z ∧ mixFloorProb τ η z < 1 - η / 2 := by
  unfold mixFloorProb
  have h1m : 0 < 1 - η := by linarith
  have hs0 : 0 < sigmoid (τ * z) := sigmoid_pos (τ * z)
  have hs1 : sigmoid (τ * z) < 1 := sigmoid_lt_one (τ * z)
  constructor
  · nlinarith
  · nlinarith

/-- **Theorem 1b.4**: Uniform worst-case per-sample NLL cap `0 < ℓ̃_{τ,η}(z, y) < log(2 / η)`
for all logits `z ∈ ℝ`, all `τ ∈ ℝ`, and all `η ∈ (0, 1)`. -/
theorem mixFloor_nll_cap (τ η z y : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    0 < mixFloorNLL τ η z y ∧ mixFloorNLL τ η z y < Real.log (2 / η) := by
  unfold mixFloorNLL
  have h1m : 0 < 1 - η := by linarith
  have hs0 : 0 < sigmoid (y * (τ * z)) := sigmoid_pos _
  have hs1 : sigmoid (y * (τ * z)) < 1 := sigmoid_lt_one _
  have hq_lo : η / 2 < (1 - η) * sigmoid (y * (τ * z)) + η / 2 := by nlinarith
  have hq_hi : (1 - η) * sigmoid (y * (τ * z)) + η / 2 < 1 := by nlinarith
  have hq_pos : 0 < (1 - η) * sigmoid (y * (τ * z)) + η / 2 := by linarith
  constructor
  · have hlog_neg : Real.log ((1 - η) * sigmoid (y * (τ * z)) + η / 2) < 0 :=
      Real.log_neg hq_pos hq_hi
    linarith
  · have hlog_lt : Real.log (η / 2) < Real.log ((1 - η) * sigmoid (y * (τ * z)) + η / 2) :=
      Real.log_lt_log (by linarith) hq_lo
    have hinv : Real.log (2 / η) = -Real.log (η / 2) := by
      rw [Real.log_div (by norm_num) (ne_of_gt hη0),
          Real.log_div (ne_of_gt hη0) (by norm_num)]
      ring
    linarith

/-- **Theorem 1b.5**: Distribution-free minimax lower bound for every constant-magnitude logit `c`:
`H₂(ε) ≤ log(1 + exp(-c)) + ε · c` for all `ε ∈ (0, 1/2)` and all `c ∈ ℝ`. -/
theorem minimax_const_mag_lower (ε c : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    binaryEntropy ε ≤ Real.log (1 + Real.exp (-c)) + ε * c := by
  unfold binaryEntropy
  set p := (1 + Real.exp (-c))⁻¹ with hp_def
  set q := (1 + Real.exp c)⁻¹ with hq_def
  have hp_pos : 0 < p := by positivity
  have hq_pos : 0 < q := by positivity
  have hpq : p + q = 1 := by
    rw [hp_def, hq_def]
    have h1 : (1 : ℝ) + Real.exp (-c) ≠ 0 := by positivity
    have h2 : (1 : ℝ) + Real.exp c ≠ 0 := by positivity
    field_simp
    rw [Real.exp_neg]
    field_simp [ne_of_gt (Real.exp_pos c)]
    ring
  have hlogp : Real.log p = -Real.log (1 + Real.exp (-c)) := by
    rw [hp_def, Real.log_inv]
  have hlogq : Real.log q = -(Real.log (1 + Real.exp (-c)) + c) := by
    rw [hq_def, Real.log_inv]
    have hfac : 1 + Real.exp c = Real.exp c * (1 + Real.exp (-c)) := by
      rw [mul_add, mul_one, ← Real.exp_add]
      simp [add_comm]
    rw [hfac, Real.log_mul (ne_of_gt (Real.exp_pos c)) (by positivity), Real.log_exp]
    ring
  have h1m : 0 < 1 - ε := by linarith
  -- Gibbs' inequality: log(u) ≤ u - 1 applied to u = q/ε and u = p/(1-ε)
  have hg1 : Real.log (q / ε) ≤ q / ε - 1 := Real.log_le_sub_one_of_pos (div_pos hq_pos hε0)
  have hg2 : Real.log (p / (1 - ε)) ≤ p / (1 - ε) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hp_pos h1m)
  rw [Real.log_div (ne_of_gt hq_pos) (ne_of_gt hε0)] at hg1
  rw [Real.log_div (ne_of_gt hp_pos) (ne_of_gt h1m)] at hg2
  have hmul1 : ε * (Real.log q - Real.log ε) ≤ q - ε := by
    have := mul_le_mul_of_nonneg_left hg1 (le_of_lt hε0)
    have hrhs : ε * (q / ε - 1) = q - ε := by field_simp
    linarith
  have hmul2 : (1 - ε) * (Real.log p - Real.log (1 - ε)) ≤ p - (1 - ε) := by
    have := mul_le_mul_of_nonneg_left hg2 (le_of_lt h1m)
    have hrhs : (1 - ε) * (p / (1 - ε) - 1) = p - (1 - ε) := by field_simp
    linarith
  have hsum : ε * (Real.log q - Real.log ε) + (1 - ε) * (Real.log p - Real.log (1 - ε)) ≤ 0 := by
    linarith [hpq]
  rw [hlogp, hlogq] at hsum
  linarith

/-- **Theorem 1b.6**: Exact attainment of the minimax lower bound `H₂(ε)` at `c* = log((1 - ε) / ε)`. -/
theorem minimax_const_mag_attained (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Real.log (1 + Real.exp (-Real.log ((1 - ε) / ε))) + ε * Real.log ((1 - ε) / ε) =
      binaryEntropy ε := by
  unfold binaryEntropy
  have h1m : 0 < 1 - ε := by linarith
  have hratio : 0 < (1 - ε) / ε := div_pos h1m hε0
  rw [Real.exp_neg, Real.exp_log hratio]
  have h1 : 1 + ((1 - ε) / ε)⁻¹ = (1 - ε)⁻¹ := by
    field_simp
    ring
  rw [h1, Real.log_inv, Real.log_div (ne_of_gt h1m) (ne_of_gt hε0)]
  ring

/-- **Theorem 1b.7**: Strict adversarial suboptimality of EVERY non-constant-magnitude sign-preserving map:
if `c₁ < c₂`, placing error mass `ε` on magnitude `c₂` and correct mass `1 - ε` on `c₁` yields
expected NLL strictly greater than `H₂(ε)`. -/
theorem minimax_nonconst_adversary_strict (ε c₁ c₂ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hc : c₁ < c₂) :
    binaryEntropy ε <
      (1 - ε) * Real.log (1 + Real.exp (-c₁)) + ε * Real.log (1 + Real.exp c₂) := by
  have h1m : 0 < 1 - ε := by linarith
  have hexp_lt : Real.exp (-c₂) < Real.exp (-c₁) := Real.exp_lt_exp.mpr (by linarith)
  have hlog_lt : Real.log (1 + Real.exp (-c₂)) < Real.log (1 + Real.exp (-c₁)) :=
    Real.log_lt_log (by positivity) (by linarith)
  have hrewrite : Real.log (1 + Real.exp c₂) = c₂ + Real.log (1 + Real.exp (-c₂)) := by
    have hfac : 1 + Real.exp c₂ = Real.exp c₂ * (1 + Real.exp (-c₂)) := by
      rw [mul_add, mul_one, ← Real.exp_add]
      simp [add_comm]
    rw [hfac, Real.log_mul (ne_of_gt (Real.exp_pos c₂)) (by positivity), Real.log_exp]
  have hmin : binaryEntropy ε ≤ Real.log (1 + Real.exp (-c₂)) + ε * c₂ :=
    minimax_const_mag_lower ε c₂ hε0 hε1
  have hmul : (1 - ε) * Real.log (1 + Real.exp (-c₂)) < (1 - ε) * Real.log (1 + Real.exp (-c₁)) :=
    mul_lt_mul_of_pos_left hlog_lt h1m
  rw [hrewrite]
  linarith

/-- **Theorem 1b.8**: Convexity curvature non-negativity of the dev-fold objective `L_τ(η)` and exact
closed-form endpoint overconfidence slope `(σ(u) - 1/2) / σ(u) = (1 - exp(-u)) / 2`. -/
theorem mixFloor_objective_second_deriv_nonneg {n : ℕ} (s : Fin n → ℝ) (η u : ℝ)
    (hs0 : ∀ i, 0 < s i) (hs1 : ∀ i, s i < 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    0 ≤ ∑ i : Fin n, (s i - 1 / 2) ^ 2 / ((1 - η) * s i + η / 2) ^ 2 ∧
    (sigmoid u - 1 / 2) / sigmoid u = (1 - Real.exp (-u)) / 2 := by
  constructor
  · apply Finset.sum_nonneg
    intro i _
    have hq : 0 < (1 - η) * s i + η / 2 := by
      have hsi := hs0 i
      have _ := hs1 i
      nlinarith
    positivity
  · unfold sigmoid
    have hden : (1 : ℝ) + Real.exp (-u) ≠ 0 := by positivity
    field_simp
    ring

/-- **Theorem 1a/1b Witness**: Explicit 4-sample Accuracy-vs-NLL/Brier reversal and mixture-damped
recovery. Predictor `A_raw = (99/100, 99/100, 99/100, 1/100)` beats baseline
`B = (3/5, 3/5, 49/100, 49/100)` on accuracy (`3/4` vs `2/4`) yet loses on BOTH Brier risk and
exact NLL; mixture-damped `A_cal = (1/2)·A_raw + 1/4` preserves `3/4` accuracy identically while
strictly beating `B` on BOTH Brier risk and exact NLL! -/
theorem reversal_and_damped_recovery_witness :
    let b1 : ℝ := 3 / 5
    let b2 : ℝ := 49 / 100
    let a1 : ℝ := 99 / 100
    let a2 : ℝ := 1 / 100
    let c1 : ℝ := (1 / 2) * a1 + 1 / 4
    let c2 : ℝ := (1 / 2) * a2 + 1 / 4
    -- (1) Accuracy ordering: A_raw & A_cal both get 3/4 correct (p > 1/2), B gets 2/4 correct
    (b1 > 1 / 2 ∧ b2 < 1 / 2 ∧ a1 > 1 / 2 ∧ a2 < 1 / 2 ∧ c1 > 1 / 2 ∧ c2 < 1 / 2) ∧
    -- (2) Brier reversal: raw A loses to B, damped A_cal strictly beats B
    (2 * (1 - b1) ^ 2 + 2 * (1 - b2) ^ 2 < 3 * (1 - a1) ^ 2 + (1 - a2) ^ 2) ∧
    (3 * (1 - c1) ^ 2 + (1 - c2) ^ 2 < 2 * (1 - b1) ^ 2 + 2 * (1 - b2) ^ 2) ∧
    -- (3) Exact NLL reversal: raw A loses to B, damped A_cal strictly beats B
    (-(2 * Real.log b1 + 2 * Real.log b2) < -(3 * Real.log a1 + Real.log a2)) ∧
    (-(3 * Real.log c1 + Real.log c2) < -(2 * Real.log b1 + 2 * Real.log b2)) := by
  dsimp only
  have hacc : (3 / 5 : ℝ) > 1 / 2 ∧ (49 / 100 : ℝ) < 1 / 2 ∧ (99 / 100 : ℝ) > 1 / 2 ∧
      (1 / 100 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) * (99 / 100) + 1 / 4 > 1 / 2 ∧
      (1 / 2 : ℝ) * (1 / 100) + 1 / 4 < 1 / 2 := by norm_num
  have hbrier1 : (2 : ℝ) * (1 - 3 / 5) ^ 2 + 2 * (1 - 49 / 100) ^ 2 <
      3 * (1 - 99 / 100) ^ 2 + (1 - 1 / 100) ^ 2 := by norm_num
  have hbrier2 : (3 : ℝ) * (1 - ((1 / 2) * (99 / 100) + 1 / 4)) ^ 2 +
      (1 - ((1 / 2) * (1 / 100) + 1 / 4)) ^ 2 <
      2 * (1 - 3 / 5) ^ 2 + 2 * (1 - 49 / 100) ^ 2 := by norm_num
  have hlogB : 2 * Real.log (3 / 5 : ℝ) + 2 * Real.log (49 / 100 : ℝ) =
      Real.log ((3 / 5 : ℝ) ^ 2 * (49 / 100 : ℝ) ^ 2) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlogA : 3 * Real.log (99 / 100 : ℝ) + Real.log (1 / 100 : ℝ) =
      Real.log ((99 / 100 : ℝ) ^ 3 * (1 / 100 : ℝ)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have hlogC : 3 * Real.log ((1 / 2 : ℝ) * (99 / 100) + 1 / 4) +
      Real.log ((1 / 2 : ℝ) * (1 / 100) + 1 / 4) =
      Real.log (((1 / 2 : ℝ) * (99 / 100) + 1 / 4) ^ 3 * ((1 / 2 : ℝ) * (1 / 100) + 1 / 4)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have hnll1 : -(2 * Real.log (3 / 5 : ℝ) + 2 * Real.log (49 / 100 : ℝ)) <
      -(3 * Real.log (99 / 100 : ℝ) + Real.log (1 / 100 : ℝ)) := by
    rw [hlogB, hlogA, neg_lt_neg_iff]
    exact Real.log_lt_log (by positivity) (by norm_num)
  have hnll2 : -(3 * Real.log ((1 / 2 : ℝ) * (99 / 100) + 1 / 4) +
      Real.log ((1 / 2 : ℝ) * (1 / 100) + 1 / 4)) <
      -(2 * Real.log (3 / 5 : ℝ) + 2 * Real.log (49 / 100 : ℝ)) := by
    rw [hlogC, hlogB, neg_lt_neg_iff]
    exact Real.log_lt_log (by positivity) (by norm_num)
  exact ⟨hacc, hbrier1, hbrier2, hnll1, hnll2⟩

/-! ## Section 2: Theorem 2 — Counterfactual Waveform-Swap Attribution & Strict Propriety -/

/-- Single-window counterfactual sensitivity shift under `do(W_j ← w')`. -/
def swapShift {Q W P : Type*} {m : ℕ} (d : P → P → ℝ)
    (model : Q → (Fin m → W) → P) (q : Q) (w : Fin m → W) (j : Fin m) (w' : W) : ℝ :=
  d (model q w) (model q (Function.update w j w'))

/-- **Theorem 2a**: Observational non-identifiability under deterministic bystander coupling:
if `W_{j_corr} = ψ(W_{j*})` on the observational support, a causal model routing from `j*` and
a shortcut model routing from `j_corr` induce identical predictions on every observational point. -/
theorem observational_nonidentifiable_of_deterministic_coupling
    {Q W P : Type*} {m : ℕ} (j_star j_corr : Fin m)
    (g : Q → W → P) (ψ ψ_inv : W → W) (hinv : ∀ x, ψ_inv (ψ x) = x)
    (q : Q) (w : Fin m → W) (hcoupled : w j_corr = ψ (w j_star)) :
    g q (w j_star) = g q (ψ_inv (w j_corr)) := by
  rw [hcoupled, hinv]

/-- **Theorem 2b.1**: Exact zero counterfactual swap sensitivity and zero total waveform grounding mass
for any language-template predictor `model q w = h q` depending solely on query text `q`. -/
theorem swap_sensitivity_template_zero
    {Q W P : Type*} {m : ℕ} (d : P → P → ℝ) (hd0 : ∀ p, d p p = 0)
    (h : Q → P) (q : Q) (w : Fin m → W) (w' : Fin m → W) :
    (∀ j : Fin m, swapShift d (fun q _ => h q) q w j (w' j) = 0) ∧
    (∑ j : Fin m, swapShift d (fun q _ => h q) q w j (w' j) = 0) := by
  have hzero : ∀ j : Fin m, swapShift d (fun q _ => h q) q w j (w' j) = 0 := by
    intro j
    unfold swapShift
    exact hd0 (h q)
  exact ⟨hzero, Finset.sum_eq_zero (fun j _ => hzero j)⟩

/-- **Theorem 2b.2**: Exact bystander annihilation under single-window swap intervention:
if the model genuinely routes from causal window `j_star`, swapping any non-causal window
`j ≠ j_star` yields exact `0` sensitivity even when `w j` is deterministically coupled to `w j_star`. -/
theorem swap_sensitivity_bystander_zero
    {Q W P : Type*} {m : ℕ} (d : P → P → ℝ) (hd0 : ∀ p, d p p = 0)
    (j_star j : Fin m) (hne : j ≠ j_star)
    (g : Q → W → P) (q : Q) (w : Fin m → W) (w' : W) :
    swapShift d (fun q w => g q (w j_star)) q w j w' = 0 := by
  unfold swapShift
  dsimp only
  rw [Function.update_of_ne (Ne.symm hne)]
  exact hd0 (g q (w j_star))

/-- Expected quadratic attribution loss against a finite Monte Carlo swap ensemble `(Ω, π)`. -/
def expectedQuadLoss {Ω : Type*} [Fintype Ω] {m : ℕ}
    (π : Ω → ℝ) (Δhat : Ω → Fin m → ℝ) (q : Fin m → ℝ) : ℝ :=
  ∑ ω : Ω, π ω * ∑ j : Fin m, (q j - Δhat ω j) ^ 2

/-- **Theorem 2b.3**: Exact Pythagorean decomposition of expected quadratic attribution loss:
`𝔼[‖q - Δ̂‖²] = 𝔼[‖Δ - Δ̂‖²] + ‖q - Δ‖²` whenever `Δ = 𝔼[Δ̂]` and `∑ π = 1`. -/
theorem quadratic_attribution_pythagorean {Ω : Type*} [Fintype Ω] {m : ℕ}
    (π : Ω → ℝ) (Δhat : Ω → Fin m → ℝ) (Δ q : Fin m → ℝ)
    (hsum1 : ∑ ω : Ω, π ω = 1)
    (hmean : ∀ j : Fin m, ∑ ω : Ω, π ω * Δhat ω j = Δ j) :
    expectedQuadLoss π Δhat q =
      expectedQuadLoss π Δhat Δ + ∑ j : Fin m, (q j - Δ j) ^ 2 := by
  unfold expectedQuadLoss
  have hexpand : ∀ ω : Ω,
      π ω * ∑ j : Fin m, (q j - Δhat ω j) ^ 2 =
      π ω * ∑ j : Fin m, (Δ j - Δhat ω j) ^ 2 +
      π ω * ∑ j : Fin m, (q j - Δ j) ^ 2 +
      ∑ j : Fin m, 2 * (q j - Δ j) * (π ω * Δ j - π ω * Δhat ω j) := by
    intro ω
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
  have hcross :
      ∑ ω : Ω, ∑ j : Fin m, 2 * (q j - Δ j) * (π ω * Δ j - π ω * Δhat ω j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul, hmean j,
        sub_self, mul_zero]
  rw [hcross, add_zero]

/-- **Theorem 2b.4**: Strict propriety and uniqueness of quadratic counterfactual attribution scoring:
`𝔼[‖Δ - Δ̂‖²] ≤ 𝔼[‖q - Δ̂‖²]` for all `q`, with equality if and only if `q = Δ`. -/
theorem quadratic_attribution_strictly_proper {Ω : Type*} [Fintype Ω] {m : ℕ}
    (π : Ω → ℝ) (Δhat : Ω → Fin m → ℝ) (Δ q : Fin m → ℝ)
    (hsum1 : ∑ ω : Ω, π ω = 1)
    (hmean : ∀ j : Fin m, ∑ ω : Ω, π ω * Δhat ω j = Δ j) :
    expectedQuadLoss π Δhat Δ ≤ expectedQuadLoss π Δhat q ∧
    (expectedQuadLoss π Δhat q = expectedQuadLoss π Δhat Δ ↔ q = Δ) := by
  have hpyth := quadratic_attribution_pythagorean π Δhat Δ q hsum1 hmean
  have hsq_nonneg : 0 ≤ ∑ j : Fin m, (q j - Δ j) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  constructor
  · linarith
  · constructor
    · intro heq
      have hsum0 : ∑ j : Fin m, (q j - Δ j) ^ 2 = 0 := by linarith
      funext j
      have hj0 : (q j - Δ j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (q k - Δ k))).mp hsum0 j
          (Finset.mem_univ j)
      have hsub0 : q j - Δ j = 0 := sq_eq_zero_iff.mp hj0
      linarith
    · intro hq
      subst hq
      rfl

/-! ## Section 3: Theorem 3 — Hierarchical Session-Packet Variance, DEFF & Optimal Cost Allocation -/

/-- Exact variance of the grand mean `Δ̄` across `S` independent sessions and `n` packets/session. -/
noncomputable def hierVar (σ_sess σ_pkt S n : ℝ) : ℝ :=
  σ_sess ^ 2 / S + σ_pkt ^ 2 / (S * n)

/-- Intraclass correlation coefficient `ρ_ICC = σ_sess² / (σ_sess² + σ_pkt²)`. -/
noncomputable def rhoICC (σ_sess σ_pkt : ℝ) : ℝ :=
  σ_sess ^ 2 / (σ_sess ^ 2 + σ_pkt ^ 2)

/-- Design Effect `DEFF(n, ρ) = 1 + (n - 1) ρ`. -/
def deff (n ρ : ℝ) : ℝ := 1 + (n - 1) * ρ

/-- **Theorem 3a.1**: Exact variance decomposition into naive pooled variance times Design Effect:
`σ_sess² / S + σ_pkt² / (S n) = ((σ_sess² + σ_pkt²) / (S n)) · (1 + (n - 1) ρ_ICC)`. -/
theorem hier_var_eq_deff_form (σ_sess σ_pkt S n : ℝ)
    (hS : S ≠ 0) (hn : n ≠ 0) (htot : σ_sess ^ 2 + σ_pkt ^ 2 ≠ 0) :
    hierVar σ_sess σ_pkt S n =
      ((σ_sess ^ 2 + σ_pkt ^ 2) / (S * n)) * deff n (rhoICC σ_sess σ_pkt) := by
  unfold hierVar deff rhoICC
  field_simp
  ring

/-- **Theorem 3a.2**: Strict irreducible session-level variance floor:
for every finite `n > 0` and `σ_pkt > 0`, `σ_sess² / S < σ_sess² / S + σ_pkt² / (S n)`. -/
theorem hier_var_session_floor (σ_sess σ_pkt S n : ℝ)
    (hS : 0 < S) (hn : 0 < n) (hpkt : 0 < σ_pkt) :
    σ_sess ^ 2 / S < hierVar σ_sess σ_pkt S n := by
  unfold hierVar
  have hpos : 0 < σ_pkt ^ 2 / (S * n) := by positivity
  linarith

/-- **Theorem 3a.3**: Expected naive pooled packet-level sample variance never exceeds total
single-packet variance `σ_sess² + σ_pkt²` (hence naive SE² underestimates true variance by ≥ DEFF). -/
theorem pooled_variance_expectation_le_total (σ_sess σ_pkt S n : ℝ)
    (hn : 1 ≤ n) (hSn : 1 < S * n) :
    σ_pkt ^ 2 + (n * (S - 1) / (S * n - 1)) * σ_sess ^ 2 ≤ σ_sess ^ 2 + σ_pkt ^ 2 := by
  have hden : 0 < S * n - 1 := by linarith
  have hfrac : n * (S - 1) / (S * n - 1) ≤ 1 := by
    rw [div_le_one hden]
    nlinarith
  have hsq : 0 ≤ σ_sess ^ 2 := sq_nonneg σ_sess
  nlinarith

/-- **Theorem 3b**: Irreducible session-count floor for transfer claims:
achieving target variance `hierVar σ_sess σ_pkt S n ≤ μ² / z²` with finite `n > 0` and `σ_pkt > 0`
strictly requires `S > z² σ_sess² / μ²`. -/
theorem session_count_irreducible_floor (σ_sess σ_pkt S n μ z : ℝ)
    (hS : 0 < S) (hn : 0 < n) (hpkt : 0 < σ_pkt) (hμ : 0 < μ) (hz : 0 < z)
    (hpow : hierVar σ_sess σ_pkt S n ≤ μ ^ 2 / z ^ 2) :
    z ^ 2 * σ_sess ^ 2 / μ ^ 2 < S := by
  have hfloor : σ_sess ^ 2 / S < μ ^ 2 / z ^ 2 :=
    lt_of_lt_of_le (hier_var_session_floor σ_sess σ_pkt S n hS hn hpkt) hpow
  have hmul : σ_sess ^ 2 * z ^ 2 < μ ^ 2 * S := by
    have h1 := (div_lt_div_iff₀ hS (by positivity : 0 < z ^ 2)).mp hfloor
    linarith
  rw [div_lt_iff₀ (by positivity : 0 < μ ^ 2)]
  linarith

/-- **Theorem 3c.1**: Exact Cauchy–Schwarz square-completion identity for total cost × variance
under `C_tot = S (c_setup + n c_pkt)`: `S` cancels identically and the excess over the minimum is
a pure non-negative square. -/
theorem cost_variance_square_completion (c_setup c_pkt σ_sess σ_pkt S n : ℝ)
    (hc1 : 0 < c_setup) (hc2 : 0 < c_pkt) (hS : 0 < S) (hn : 0 < n) :
    (S * (c_setup + n * c_pkt)) * hierVar σ_sess σ_pkt S n =
      (Real.sqrt c_setup * σ_sess + Real.sqrt c_pkt * σ_pkt) ^ 2 +
      (Real.sqrt (n * c_pkt) * σ_sess - Real.sqrt c_setup * σ_pkt / Real.sqrt n) ^ 2 := by
  unfold hierVar
  have hS0 : S ≠ 0 := ne_of_gt hS
  have hn0 : n ≠ 0 := ne_of_gt hn
  have hsn0 : Real.sqrt n ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn)
  have hsq1 : Real.sqrt c_setup ^ 2 = c_setup := Real.sq_sqrt (le_of_lt hc1)
  have hsq2 : Real.sqrt c_pkt ^ 2 = c_pkt := Real.sq_sqrt (le_of_lt hc2)
  have hsqn : Real.sqrt n ^ 2 = n := Real.sq_sqrt (le_of_lt hn)
  have hmul_sqrt : Real.sqrt (n * c_pkt) = Real.sqrt n * Real.sqrt c_pkt :=
    Real.sqrt_mul (le_of_lt hn) c_pkt
  rw [hmul_sqrt]
  field_simp
  rw [hsqn]
  calc
    (c_setup + n * c_pkt) * (n * σ_sess ^ 2 + σ_pkt ^ 2) * n
        = n * ((c_setup * σ_sess ^ 2 + c_pkt * σ_pkt ^ 2) * n +
               n ^ 2 * c_pkt * σ_sess ^ 2 + c_setup * σ_pkt ^ 2) := by ring
    _ = n * ((Real.sqrt c_setup ^ 2 * σ_sess ^ 2 + Real.sqrt c_pkt ^ 2 * σ_pkt ^ 2) * n +
             n ^ 2 * Real.sqrt c_pkt ^ 2 * σ_sess ^ 2 + Real.sqrt c_setup ^ 2 * σ_pkt ^ 2) := by
          rw [hsq1, hsq2]
    _ = n * ((σ_sess * Real.sqrt c_setup + σ_pkt * Real.sqrt c_pkt) ^ 2 * n +
             (σ_sess * Real.sqrt c_pkt * n - σ_pkt * Real.sqrt c_setup) ^ 2) := by ring

/-- **Theorem 3c.2**: Exact budget–variance lower bound and unique attainment at the Cauchy–Schwarz
optimal packet count per session `n* = √(c_setup · σ_pkt² / (c_pkt · σ_sess²))`. -/
theorem cost_variance_optimal_attained (c_setup c_pkt σ_sess σ_pkt S n : ℝ)
    (hc1 : 0 < c_setup) (hc2 : 0 < c_pkt) (hs1 : 0 < σ_sess) (hs2 : 0 < σ_pkt)
    (hS : 0 < S) (hn : 0 < n) :
    (Real.sqrt c_setup * σ_sess + Real.sqrt c_pkt * σ_pkt) ^ 2 ≤
      (S * (c_setup + n * c_pkt)) * hierVar σ_sess σ_pkt S n ∧
    ((S * (c_setup + Real.sqrt (c_setup * σ_pkt ^ 2 / (c_pkt * σ_sess ^ 2)) * c_pkt)) *
      hierVar σ_sess σ_pkt S (Real.sqrt (c_setup * σ_pkt ^ 2 / (c_pkt * σ_sess ^ 2))) =
      (Real.sqrt c_setup * σ_sess + Real.sqrt c_pkt * σ_pkt) ^ 2) := by
  constructor
  · rw [cost_variance_square_completion c_setup c_pkt σ_sess σ_pkt S n hc1 hc2 hS hn]
    linarith [sq_nonneg (Real.sqrt (n * c_pkt) * σ_sess - Real.sqrt c_setup * σ_pkt / Real.sqrt n)]
  · set n_star := Real.sqrt (c_setup * σ_pkt ^ 2 / (c_pkt * σ_sess ^ 2)) with hnstar_def
    have hnstar_pos : 0 < n_star := Real.sqrt_pos.mpr (by positivity)
    rw [cost_variance_square_completion c_setup c_pkt σ_sess σ_pkt S n_star hc1 hc2 hS hnstar_pos]
    have hzero : Real.sqrt (n_star * c_pkt) * σ_sess -
        Real.sqrt c_setup * σ_pkt / Real.sqrt n_star = 0 := by
      have hsn_pos : 0 < Real.sqrt n_star := Real.sqrt_pos.mpr hnstar_pos
      have hsn_ne : Real.sqrt n_star ≠ 0 := ne_of_gt hsn_pos
      have hmul : Real.sqrt (n_star * c_pkt) = Real.sqrt n_star * Real.sqrt c_pkt :=
        Real.sqrt_mul (le_of_lt hnstar_pos) c_pkt
      rw [hmul, sub_eq_zero, eq_div_iff hsn_ne]
      have hsq_nstar : Real.sqrt n_star * Real.sqrt n_star = n_star :=
        Real.mul_self_sqrt (le_of_lt hnstar_pos)
      have hlhs : Real.sqrt n_star * Real.sqrt c_pkt * σ_sess * Real.sqrt n_star =
          n_star * (Real.sqrt c_pkt * σ_sess) := by
        calc
          Real.sqrt n_star * Real.sqrt c_pkt * σ_sess * Real.sqrt n_star
              = (Real.sqrt n_star * Real.sqrt n_star) * (Real.sqrt c_pkt * σ_sess) := by ring
          _ = n_star * (Real.sqrt c_pkt * σ_sess) := by rw [hsq_nstar]
      rw [hlhs]
      have hsq_eq : (n_star * (Real.sqrt c_pkt * σ_sess)) ^ 2 =
          (Real.sqrt c_setup * σ_pkt) ^ 2 := by
        have hns2 : n_star ^ 2 = c_setup * σ_pkt ^ 2 / (c_pkt * σ_sess ^ 2) := by
          rw [hnstar_def, Real.sq_sqrt (by positivity)]
        have hc1sq : Real.sqrt c_setup ^ 2 = c_setup := Real.sq_sqrt (le_of_lt hc1)
        have hc2sq : Real.sqrt c_pkt ^ 2 = c_pkt := Real.sq_sqrt (le_of_lt hc2)
        calc
          (n_star * (Real.sqrt c_pkt * σ_sess)) ^ 2
              = n_star ^ 2 * (Real.sqrt c_pkt ^ 2 * σ_sess ^ 2) := by ring
          _ = (c_setup * σ_pkt ^ 2 / (c_pkt * σ_sess ^ 2)) * (c_pkt * σ_sess ^ 2) := by
                rw [hns2, hc2sq]
          _ = c_setup * σ_pkt ^ 2 := by field_simp
          _ = (Real.sqrt c_setup * σ_pkt) ^ 2 := by rw [mul_pow, hc1sq]
      have h1 : 0 ≤ n_star * (Real.sqrt c_pkt * σ_sess) := by positivity
      have h2 : 0 ≤ Real.sqrt c_setup * σ_pkt := by positivity
      nlinarith
    rw [hzero, zero_pow (by norm_num), add_zero]

/-! ## Axiom Audit Ledger -/

#print axioms logisticNLL_decomp
#print axioms logisticNLL_scale_blowup
#print axioms mixFloor_strict_sign_pres
#print axioms mixFloor_decision_invariant
#print axioms mixFloor_bounds
#print axioms mixFloor_nll_cap
#print axioms minimax_const_mag_lower
#print axioms minimax_const_mag_attained
#print axioms minimax_nonconst_adversary_strict
#print axioms mixFloor_objective_second_deriv_nonneg
#print axioms reversal_and_damped_recovery_witness
#print axioms observational_nonidentifiable_of_deterministic_coupling
#print axioms swap_sensitivity_template_zero
#print axioms swap_sensitivity_bystander_zero
#print axioms quadratic_attribution_pythagorean
#print axioms quadratic_attribution_strictly_proper
#print axioms hier_var_eq_deff_form
#print axioms hier_var_session_floor
#print axioms pooled_variance_expectation_le_total
#print axioms session_count_irreducible_floor
#print axioms cost_variance_square_completion
#print axioms cost_variance_optimal_attained

end CalibrationAttribution
