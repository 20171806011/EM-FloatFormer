import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Stage 8 Math Lab: Certified M9 & M5 Feedback Identifiability & Shared-Action Bounds (`Stage8Math.M9M5FeedbackIdent`)

Self-contained, zero-`sorry`, standard-axioms-only Lean 4.36.0 formalization of all 20 root
theorems certified in `M9_M5_DRAFT.md` v2.1 (`#59`, numerically certified 12/12 PASS with `0`
counterexamples in `#62`):

1. **M9.1 — Physical Baseband Confound Operator, Nonlinear QPSK Curve & Rank-1 `k`-Probe Fisher**:
   - `quadrature_iq_det_exact`, `symbol_cfo_two_window_collision_and_three_window_sep`,
     `bpsk_always_rank_deficient`, `qpsk_four_probe_rank_obstruction`,
     `qpsk_five_and_pi4_four_full_rank`
   - `qpsk_nonlinear_ambiguity_curve_exact`: exact all-order complex IQ mixer ambiguity curve
     mapping `(u, v) ↦ (1, 0)`, `(v, u) ↦ (0, 1)`, `(-u, -v) ↦ (-1, 0)`, `(-v, -u) ↦ (0, -1)`.
   - `rank_one_k_probe_fisher_attainment`: exact rank-1 matrix `G* = (k/‖z‖²) z zᵀ` attainment
     `(F + G*) z = v = (F + kI) z`, budget `G* ⪯ kI`, and universal PSD Cauchy–Schwarz minimax
     lower bound `zᵀ v ≤ uᵀ (F + G) u` for all symmetric PSD `G ⪯ kI` and `(F + G) u = v`.
2. **M9.2 — Cross-Task Transfer Cone, All-`η` High-Prob Bound, Soft-Thresholding & Ridge**:
   - `transfer_cone_minimax_exact`, `transfer_damped_dichotomy`, `ridge_eigen_transfer_identity`
   - `high_prob_transfer_all_eta_bound`: exact deterministic all-`η ≥ 0` bound with `|1 - η| u + b`.
   - `soft_threshold_moments_transfer_bound`: pointwise soft-thresholding properties, moments-only
     lower bound `2η(u - b)(u - t) - η²(u² + V)`, and uniform strict positivity for all `u ≥ u₀`.
3. **M9.3 — Multi-Mechanism Risk, MAP TV Margin, Huber–Chernoff Misspec & Surgical Revision**:
   - `multi_mechanism_risk_decomposition`, `map_tv_margin_stability`,
     `binary_flip_llr_threshold`, `surgical_revision_iff_cov_orth`
   - `huber_chernoff_misspec_exponent`: exact `r / (1 + r) ≤ r^s` prior-exponent Chernoff
     inequality and exact piecewise maximization `max_{s ∈ [0,1]} (s Δ - s² d²) = Ψ(Δ, d²) > 0`.
4. **M5.1–M5.2 — 2× Sharpened Hellinger–Le Cam & `(2K₀-1)`-Free Exact Fold-Floor Kernels**:
   - `bhattacharyya_tv_lecam_sharpened`, `fold_collision_integer_and_jensen_kernel`
   - `fold_near_threshold_exact_kernel`: multi-branch span-variance kernel `(g² + (n-2)D²)/2`,
     universal Lagrangian fiber lower bound across all `n : ℕ`, exact variational step
     `u² ρ / 2 - N u³ / 3 = ρ³ / (6 N²)` at `u = ρ / N ≤ D` (`K₀ ≤ N < 2 K₀`), hitting exact
     `1/48` (`K₀ = N = 1`) and `1/162` (`K₀ = 3/4, N = 1`).
-/

namespace Stage8Math.M9M5FeedbackIdent

open scoped BigOperators Matrix

/-! ## Section 1: M9.1 — Physical Confound Operator, Nonlinear Curve & Rank-1 `k`-Probe Fisher -/

/-- The `4 × 4` static single-carrier IQ-vs-gain/phase sub-operator `M(ψ₁, ψ₂)` where `ψ = 2φ₀`. -/
noncomputable def iqSubMat (ψ₁ ψ₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 0, Real.cos ψ₁, Real.sin ψ₁],
    ![0, 1, -Real.sin ψ₁, Real.cos ψ₁],
    ![1, 0, Real.cos ψ₂, Real.sin ψ₂],
    ![0, 1, -Real.sin ψ₂, Real.cos ψ₂]]

private lemma iqSubMat_det (ψ₁ ψ₂ : ℝ) :
    (iqSubMat ψ₁ ψ₂).det = (Real.cos ψ₂ - Real.cos ψ₁) ^ 2 + (Real.sin ψ₂ - Real.sin ψ₁) ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three]
  dsimp only [Matrix.submatrix]
  simp [iqSubMat, Fin.succAbove]
  ring

/-- **Root Theorem 1 (`quadrature_iq_det_exact` — Thm M9.1(3))**:
Exact `4 × 4` determinant identity `4 * sin((ψ₂ - ψ₁)/2)^2`, collinear BPSK 2D nullspace
witnesses, and quadrature maximum `det = 4`. -/
theorem quadrature_iq_det_exact (ψ₁ ψ₂ : ℝ) :
    (iqSubMat ψ₁ ψ₂).det = (Real.cos ψ₂ - Real.cos ψ₁) ^ 2 + (Real.sin ψ₂ - Real.sin ψ₁) ^ 2 ∧
    (iqSubMat ψ₁ ψ₂).det = 4 * Real.sin ((ψ₂ - ψ₁) / 2) ^ 2 ∧
    (iqSubMat ψ₁ ψ₁).mulVec ![1, 0, -Real.cos ψ₁, -Real.sin ψ₁] = 0 ∧
    (iqSubMat ψ₁ ψ₁).mulVec ![0, 1, Real.sin ψ₁, -Real.cos ψ₁] = 0 ∧
    (iqSubMat ψ₁ (ψ₁ + Real.pi)).det = 4 := by
  have hdet1 := iqSubMat_det ψ₁ ψ₂
  have hdet2 : ∀ a b : ℝ,
      (Real.cos b - Real.cos a) ^ 2 + (Real.sin b - Real.sin a) ^ 2 =
        4 * Real.sin ((b - a) / 2) ^ 2 := fun a b => by
    have hcos := Real.cos_sub b a
    have hsin1 := Real.sin_sq_add_cos_sq a
    have hsin2 := Real.sin_sq_add_cos_sq b
    have hhalf : Real.cos (b - a) = 1 - 2 * Real.sin ((b - a) / 2) ^ 2 := by
      have h := Real.cos_two_mul' ((b - a) / 2)
      have h2 : 2 * ((b - a) / 2) = b - a := by ring
      rw [h2] at h
      have hsc := Real.sin_sq_add_cos_sq ((b - a) / 2)
      linarith
    nlinarith
  refine ⟨hdet1, hdet1.trans (hdet2 ψ₁ ψ₂), ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [iqSubMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      nlinarith [Real.sin_sq_add_cos_sq ψ₁]
  · ext i
    fin_cases i <;> simp [iqSubMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      nlinarith [Real.sin_sq_add_cos_sq ψ₁]
  · rw [iqSubMat_det ψ₁ (ψ₁ + Real.pi), hdet2 ψ₁ (ψ₁ + Real.pi)]
    have hsub : (ψ₁ + Real.pi - ψ₁) / 2 = Real.pi / 2 := by ring
    rw [hsub, Real.sin_pi_div_two]
    norm_num

/-- **Root Theorem 2 (`symbol_cfo_two_window_collision_and_three_window_sep` — Thm M9.1(2))**:
Two-window exact symbol-vs-CFO collision, future divergence, and three-window injectivity. -/
theorem symbol_cfo_two_window_collision_and_three_window_sep (t₁ t₂ t₃ δ : ℝ) (h12 : t₁ ≠ t₂) :
    let φ2 := -(δ * t₁) / (t₂ - t₁)
    let ω2 := δ / (t₂ - t₁)
    ((0 : ℝ) + 0 * t₁ + 0 * δ = φ2 + ω2 * t₁ + 0 * 0) ∧
    ((0 : ℝ) + 0 * t₂ + 1 * δ = φ2 + ω2 * t₂ + 1 * 0) ∧
    ((φ2 + ω2 * t₃ + 1 * 0) - ((0 : ℝ) + 0 * t₃ + 1 * δ) = δ * (t₃ - t₂) / (t₂ - t₁)) ∧
    (∀ φ ω Δ : ℝ,
      φ + ω * t₁ = 0 →
      φ + ω * t₂ = 0 →
      φ + ω * t₃ + Δ = 0 →
      φ = 0 ∧ ω = 0 ∧ Δ = 0) := by
  intro φ2 ω2
  have hsub : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [φ2, ω2]; field_simp [hsub]; ring
  · dsimp [φ2, ω2]; field_simp [hsub]; ring
  · dsimp [φ2, ω2]; field_simp [hsub]; ring
  · intro φ ω Δ h1 h2 h3
    have hω : ω * (t₂ - t₁) = 0 := by linarith
    have hω0 : ω = 0 := (mul_eq_zero.mp hω).resolve_right hsub
    have hφ0 : φ = 0 := by rw [hω0, zero_mul, add_zero] at h1; exact h1
    have hΔ0 : Δ = 0 := by rw [hφ0, hω0, zero_mul, add_zero, zero_add] at h3; exact h3
    exact ⟨hφ0, hω0, hΔ0⟩

/-- Linearized 7-parameter EM confound probe operator `O_cal : (Fin K × Bool) × Fin 7 → ℝ`. -/
noncomputable def emProbeMat {K : ℕ} (t ω φ s : Fin K → ℝ) :
    Matrix (Fin K × Bool) (Fin 7) ℝ :=
  Matrix.of fun row col =>
    let k := row.1
    if row.2 = false then
      match col.val with
      | 0 => 1
      | 5 => Real.cos (2 * φ k)
      | 6 => Real.sin (2 * φ k)
      | _ => 0
    else
      match col.val with
      | 1 => 1
      | 2 => t k
      | 3 => -ω k
      | 4 => s k
      | 5 => -Real.sin (2 * φ k)
      | 6 => Real.cos (2 * φ k)
      | _ => 0

/-- **Root Theorem 3 (`bpsk_always_rank_deficient` — Thm M9.1(4) `K_min = ∞`)**:
For ANY number of probes `K` with collinear/BPSK phases, `ker(emProbeMat)` contains 2
linearly independent confounds. -/
theorem bpsk_always_rank_deficient {K : ℕ} (t ω φ s : Fin K → ℝ) (φ₀ : ℝ)
    (hcos : ∀ k : Fin K, Real.cos (2 * φ k) = Real.cos (2 * φ₀))
    (hsin : ∀ k : Fin K, Real.sin (2 * φ k) = Real.sin (2 * φ₀)) :
    let h1 : Fin 7 → ℝ := ![1, 0, 0, 0, 0, -Real.cos (2 * φ₀), -Real.sin (2 * φ₀)]
    let h2 : Fin 7 → ℝ := ![0, 1, 0, 0, 0, Real.sin (2 * φ₀), -Real.cos (2 * φ₀)]
    (emProbeMat t ω φ s).mulVec h1 = 0 ∧
    (emProbeMat t ω φ s).mulVec h2 = 0 ∧
    (∀ a b : ℝ, a • h1 + b • h2 = 0 → a = 0 ∧ b = 0) := by
  intro h1 h2
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨k, b⟩
    cases b <;>
      simp [emProbeMat, h1, Matrix.mulVec, dotProduct, Fin.sum_univ_seven, hcos k, hsin k] <;>
      nlinarith [Real.sin_sq_add_cos_sq (2 * φ₀)]
  · ext ⟨k, b⟩
    cases b <;>
      simp [emProbeMat, h2, Matrix.mulVec, dotProduct, Fin.sum_univ_seven, hcos k, hsin k] <;>
      nlinarith [Real.sin_sq_add_cos_sq (2 * φ₀)]
  · intro a b hab
    have h0 := congrFun hab 0
    have h1' := congrFun hab 1
    simp [h1, h2] at h0 h1'
    exact ⟨h0, h1'⟩

/-- **Root Theorem 4 (`qpsk_four_probe_rank_obstruction` — Thm M9.1(4) `K_min > 4` for QPSK)**:
Any 4 axis-aligned QPSK probes admit a nonzero confound `θ ≠ 0` in `ker(emProbeMat)`. -/
theorem qpsk_four_probe_rank_obstruction (t ω φ s : Fin 4 → ℝ)
    (hsin0 : ∀ k : Fin 4, Real.sin (2 * φ k) = 0) :
    ∃ θ : Fin 7 → ℝ, θ ≠ 0 ∧ (emProbeMat t ω φ s).mulVec θ = 0 := by
  let L : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) :=
    { toFun := fun θ i =>
        match i with
        | ⟨0, _⟩ => θ 0
        | ⟨1, _⟩ => θ 5
        | ⟨2, _⟩ => (emProbeMat t ω φ s).mulVec θ (0, true)
        | ⟨3, _⟩ => (emProbeMat t ω φ s).mulVec θ (1, true)
        | ⟨4, _⟩ => (emProbeMat t ω φ s).mulVec θ (2, true)
        | ⟨5, _⟩ => (emProbeMat t ω φ s).mulVec θ (3, true)
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [Matrix.mulVec_add]
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [Matrix.mulVec_smul] }
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have hdom : Module.finrank ℝ (Fin 7 → ℝ) = 7 := by simp
  have hcod : Module.finrank ℝ (LinearMap.range L) ≤ 6 := by
    have hle := Submodule.finrank_le (LinearMap.range L)
    simpa using hle
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨θ, hθker, hθne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hL0 : L θ = 0 := LinearMap.mem_ker.mp hθker
  refine ⟨θ, hθne, ?_⟩
  ext ⟨k, b⟩
  cases b
  · have h0 : θ 0 = 0 := by simpa [L] using congrFun hL0 0
    have h5 : θ 5 = 0 := by simpa [L] using congrFun hL0 1
    simp [emProbeMat, Matrix.mulVec, dotProduct, Fin.sum_univ_seven, hsin0 k, h0, h5]
  · fin_cases k
    · simpa [L] using congrFun hL0 2
    · simpa [L] using congrFun hL0 3
    · simpa [L] using congrFun hL0 4
    · simpa [L] using congrFun hL0 5

/-- **Root Theorem 5 (`qpsk_five_and_pi4_four_full_rank` — Thm M9.1(4) `K_min = 5` vs `4`)**:
Explicit 5-probe axis-aligned QPSK and 4-probe `π/4`-diverse designs both achieve full rank 7. -/
theorem qpsk_five_and_pi4_four_full_rank (Δω : ℝ) (hΔω : Δω ≠ 0) :
    (∀ θ : Fin 7 → ℝ,
      (emProbeMat ![0, 0, 1, 2, 0] ![0, 0, 0, 0, Δω] ![0, Real.pi / 2, 0, 0, 0]
        ![0, 0, 0, 1, 0]).mulVec θ = 0 → θ = 0) ∧
    (∀ θ : Fin 7 → ℝ,
      (emProbeMat ![0, 1, 2, 0] ![0, 0, 0, Δω] ![0, Real.pi / 2, Real.pi / 4, 0]
        ![0, 0, 1, 0]).mulVec θ = 0 → θ = 0) := by
  have h2pi2 : 2 * (Real.pi / 2) = Real.pi := by ring
  have h2pi4 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  refine ⟨?_, ?_⟩
  · intro θ h0
    have hu0 := congrFun h0 (0, false)
    have hv0 := congrFun h0 (0, true)
    have hu1 := congrFun h0 (1, false)
    have hv1 := congrFun h0 (1, true)
    have hv2 := congrFun h0 (2, true)
    have hv3 := congrFun h0 (3, true)
    have hv4 := congrFun h0 (4, true)
    simp [emProbeMat, Matrix.mulVec, dotProduct, Fin.sum_univ_seven, h2pi2] at hu0 hv0 hu1 hv1 hv2 hv3 hv4
    have hθ0 : θ 0 = 0 := by linarith
    have hθ5 : θ 5 = 0 := by linarith
    have hθ1 : θ 1 = 0 := by linarith
    have hθ6 : θ 6 = 0 := by linarith
    have hθ2 : θ 2 = 0 := by linarith
    have hθ4 : θ 4 = 0 := by linarith
    have hθ3 : θ 3 = 0 := by
      have hmul : Δω * θ 3 = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hΔω
    ext i
    fin_cases i <;> assumption
  · intro θ h0
    have hu0 := congrFun h0 (0, false)
    have hv0 := congrFun h0 (0, true)
    have hu1 := congrFun h0 (1, false)
    have hv1 := congrFun h0 (1, true)
    have hu2 := congrFun h0 (2, false)
    have hv2 := congrFun h0 (2, true)
    have hv3 := congrFun h0 (3, true)
    simp [emProbeMat, Matrix.mulVec, dotProduct, Fin.sum_univ_seven, h2pi2, h2pi4] at hu0 hv0 hu1 hv1 hu2 hv2 hv3
    have hθ0 : θ 0 = 0 := by linarith
    have hθ5 : θ 5 = 0 := by linarith
    have hθ6 : θ 6 = 0 := by linarith
    have hθ1 : θ 1 = 0 := by linarith
    have hθ2 : θ 2 = 0 := by linarith
    have hθ4 : θ 4 = 0 := by linarith
    have hθ3 : θ 3 = 0 := by
      have hmul : Δω * θ 3 = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hΔω
    ext i
    fin_cases i <;> assumption

/-- **Root Theorem 6 (`qpsk_nonlinear_ambiguity_curve_exact` — Thm M9.1(5) v2.1)**:
For every `|g| < 1`, setting `s = √(1 + g²)`, `A = s / (1 - g²)`, `u = 1/s`, `v = -g/s`
(representing `e^{-i arctan g}` at `φ₀ = 0` and `(v, u) = e^{i(π/2 + arctan g)}` at `φ₀ = π/2`),
the exact nonlinear AGC + IQ mixer `z ↦ A * (z + i g z̄)` (in real/imag coordinates
`(x, y) ↦ (A*(x + g*y), A*(y + g*x))`) preserves ALL FOUR axis-aligned QPSK points identically! -/
theorem qpsk_nonlinear_ambiguity_curve_exact {g : ℝ} (hg : |g| < 1) :
    let s := Real.sqrt (1 + g ^ 2)
    let A := s / (1 - g ^ 2)
    let u := 1 / s
    let v := -g / s
    let iqMix : ℝ × ℝ → ℝ × ℝ := fun p => (A * (p.1 + g * p.2), A * (p.2 + g * p.1))
    u ^ 2 + v ^ 2 = 1 ∧
    iqMix (u, v) = (1, 0) ∧
    iqMix (v, u) = (0, 1) ∧
    iqMix (-u, -v) = (-1, 0) ∧
    iqMix (-v, -u) = (0, -1) := by
  intro s A u v iqMix
  have h1g2_pos : 0 < 1 - g ^ 2 := by
    have h := abs_lt.mp hg
    nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 + g ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [u, v]
    field_simp [hs_pos.ne']
    nlinarith [hs_sq]
  · dsimp [iqMix, A, u, v]
    ext
    · field_simp [hs_pos.ne', h1g2_pos.ne']; ring
    · field_simp [hs_pos.ne', h1g2_pos.ne']; ring
  · dsimp [iqMix, A, u, v]
    ext
    · field_simp [hs_pos.ne', h1g2_pos.ne']; ring
    · field_simp [hs_pos.ne', h1g2_pos.ne']; ring
  · dsimp [iqMix, A, u, v]
    ext
    · field_simp [hs_pos.ne', h1g2_pos.ne']; ring
    · field_simp [hs_pos.ne', h1g2_pos.ne']; ring
  · dsimp [iqMix, A, u, v]
    ext
    · field_simp [hs_pos.ne', h1g2_pos.ne']; ring
    · field_simp [hs_pos.ne', h1g2_pos.ne']; ring

private lemma psd_cauchy_schwarz {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (hSymm : ∀ i j, B i j = B j i)
    (hPSD : ∀ x : Fin d → ℝ, 0 ≤ dotProduct x (B.mulVec x))
    (x y : Fin d → ℝ) :
    (dotProduct x (B.mulVec y)) ^ 2 ≤
      dotProduct x (B.mulVec x) * dotProduct y (B.mulVec y) := by
  have hcomm : dotProduct y (B.mulVec x) = dotProduct x (B.mulVec y) := by
    unfold dotProduct Matrix.mulVec
    calc ∑ i : Fin d, y i * ∑ j : Fin d, B i j * x j
        = ∑ i : Fin d, ∑ j : Fin d, y i * (B i j * x j) := by simp_rw [Finset.mul_sum]
      _ = ∑ j : Fin d, ∑ i : Fin d, y i * (B i j * x j) := Finset.sum_comm
      _ = ∑ j : Fin d, x j * ∑ i : Fin d, B j i * y i := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hSymm i j]; ring
  set a := dotProduct y (B.mulVec y)
  set b := dotProduct x (B.mulVec y)
  set c := dotProduct x (B.mulVec x)
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c := fun t => by
    have h0 := hPSD (x + t • y)
    have hexp : dotProduct (x + t • y) (B.mulVec (x + t • y)) = a * t ^ 2 + 2 * b * t + c := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomm]
      dsimp [a, b, c]
      ring
    linarith
  have ha_nn : 0 ≤ a := hPSD y
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · have hb0 : b = 0 := by
      by_contra hbne
      have hval := hquad (-(c + 1) / (2 * b))
      rw [← ha0] at hval
      have hsimp : 0 * (-(c + 1) / (2 * b)) ^ 2 + 2 * b * (-(c + 1) / (2 * b)) + c = -1 := by
        field_simp [hbne]
        ring
      linarith
    rw [hb0, ← ha0]
    norm_num
  · have hval := hquad (-b / a)
    have hsimp : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = c - b ^ 2 / a := by
      field_simp [ha_pos.ne']
      ring
    have hle : b ^ 2 / a ≤ c := by linarith
    have hm := (div_le_iff₀ ha_pos).mp hle
    linarith

/-- **Root Theorem 7 (`rank_one_k_probe_fisher_attainment` — Thm M9.1(6) v2.1)**:
For any symmetric PSD prior Fisher matrix `F`, `k > 0`, and `z ≠ 0` with `v = F z + k z`:
1. The rank-1 `k`-probe augmentation `G* = (k / ‖z‖²) z zᵀ` obeys the probe budget
   `∀ x, xᵀ G* x ≤ k ‖x‖²`, attains `(F + G*) z = v`, and yields `zᵀ (F + G*) z = zᵀ v > 0`.
2. For ANY symmetric PSD `G ⪯ k I` and ANY unbiased weight vector `u` satisfying `(F + G) u = v`,
   PSD Cauchy–Schwarz yields `(zᵀ v)² ≤ (zᵀ (F + G) z)(uᵀ (F + G) u)` and hence the exact
   minimax MSE lower bound `zᵀ v ≤ uᵀ (F + G) u` (attained with zero gap by `G*`, `u = z`). -/
theorem rank_one_k_probe_fisher_attainment {d : ℕ}
    (F : Matrix (Fin d) (Fin d) ℝ)
    (hFsymm : ∀ i j, F i j = F j i)
    (hFpsd : ∀ x : Fin d → ℝ, 0 ≤ dotProduct x (F.mulVec x))
    {k : ℝ} (hk : 0 < k) (z : Fin d → ℝ) (hz : z ≠ 0) :
    let v : Fin d → ℝ := F.mulVec z + k • z
    let nz : ℝ := dotProduct z z
    let Gstar : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (k / nz) * (z i * z j)
    0 < dotProduct z v ∧
    (∀ x : Fin d → ℝ, dotProduct x (Gstar.mulVec x) ≤ k * dotProduct x x) ∧
    (F + Gstar).mulVec z = v ∧
    dotProduct z ((F + Gstar).mulVec z) = dotProduct z v ∧
    (∀ (G : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ),
      (∀ i j, G i j = G j i) →
      (∀ x : Fin d → ℝ, 0 ≤ dotProduct x (G.mulVec x)) →
      (∀ x : Fin d → ℝ, dotProduct x (G.mulVec x) ≤ k * dotProduct x x) →
      (F + G).mulVec u = v →
      (dotProduct z v) ^ 2 ≤ dotProduct z ((F + G).mulVec z) * dotProduct u ((F + G).mulVec u) ∧
      dotProduct z v ≤ dotProduct u ((F + G).mulVec u)) := by
  intro v nz Gstar
  have hnz_pos : 0 < nz := by
    have hne : ∃ i : Fin d, z i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hz (funext hall)
    obtain ⟨i0, hi0⟩ := hne
    have hsq0 : 0 < z i0 * z i0 := mul_self_pos.mpr hi0
    have hle : z i0 * z i0 ≤ ∑ i : Fin d, z i * z i :=
      Finset.single_le_sum (f := fun i : Fin d => z i * z i)
        (fun i _ => mul_self_nonneg (z i)) (Finset.mem_univ i0)
    unfold nz dotProduct
    linarith
  have hzv_pos : 0 < dotProduct z v := by
    dsimp [v]
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hFz := hFpsd z
    have hkz : 0 < k * dotProduct z z := mul_pos hk hnz_pos
    linarith
  have hGstar_vec : ∀ x : Fin d → ℝ,
      Gstar.mulVec x = ((k / nz) * dotProduct z x) • z := fun x => by
    ext i
    simp only [Gstar, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ j : Fin d, k / nz * (z i * z j) * x j
        = ∑ j : Fin d, (k / nz * z i) * (z j * x j) :=
            Finset.sum_congr rfl fun j _ => by ring
      _ = (k / nz * z i) * ∑ j : Fin d, z j * x j := (Finset.mul_sum _ _ _).symm
      _ = k / nz * (∑ j : Fin d, z j * x j) * z i := by ring
  have hGstar_z : Gstar.mulVec z = k • z := by
    rw [hGstar_vec z]
    have hcancel : k / nz * dotProduct z z = k := div_mul_cancel₀ k hnz_pos.ne'
    rw [hcancel]
  have hatt : (F + Gstar).mulVec z = v := by
    rw [Matrix.add_mulVec, hGstar_z]
  refine ⟨hzv_pos, ?_, hatt, by rw [hatt], ?_⟩
  · intro x
    rw [hGstar_vec x, dotProduct_smul, smul_eq_mul]
    have hcs : (dotProduct x z) ^ 2 ≤ dotProduct x x * dotProduct z z := by
      unfold dotProduct
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) x z
      have hl : ∑ i : Fin d, x i ^ 2 = ∑ i : Fin d, x i * x i :=
        Finset.sum_congr rfl fun i _ => sq (x i)
      have hr : ∑ i : Fin d, z i ^ 2 = ∑ i : Fin d, z i * z i :=
        Finset.sum_congr rfl fun i _ => sq (z i)
      rwa [hl, hr] at h
    have hcomm : dotProduct z x = dotProduct x z := dotProduct_comm z x
    rw [hcomm]
    have hrew : k / nz * dotProduct x z * dotProduct x z = k / nz * (dotProduct x z) ^ 2 := by ring
    rw [hrew]
    have hdiv : (dotProduct x z) ^ 2 / nz ≤ dotProduct x x :=
      (div_le_iff₀ hnz_pos).mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hdiv hk.le
    have hrew2 : k * ((dotProduct x z) ^ 2 / nz) = k / nz * (dotProduct x z) ^ 2 := by ring
    linarith
  · intro G u hGsymm hGpsd hGcap hu
    have hBsymm : ∀ i j, (F + G) i j = (F + G) j i := fun i j => by
      simp [hFsymm i j, hGsymm i j]
    have hBpsd : ∀ x : Fin d → ℝ, 0 ≤ dotProduct x ((F + G).mulVec x) := fun x => by
      rw [Matrix.add_mulVec, dotProduct_add]
      linarith [hFpsd x, hGpsd x]
    have hcs_raw := psd_cauchy_schwarz (F + G) hBsymm hBpsd z u
    have hcs : (dotProduct z v) ^ 2 ≤
        dotProduct z ((F + G).mulVec z) * dotProduct u ((F + G).mulVec u) := by
      rwa [← hu]
    have hdom : dotProduct z ((F + G).mulVec z) ≤ dotProduct z v := by
      dsimp [v]
      rw [Matrix.add_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith [hGcap z]
    have hBu_nn : 0 ≤ dotProduct u ((F + G).mulVec u) := hBpsd u
    have hmul_le : dotProduct z ((F + G).mulVec z) * dotProduct u ((F + G).mulVec u) ≤
        dotProduct z v * dotProduct u ((F + G).mulVec u) :=
      mul_le_mul_of_nonneg_right hdom hBu_nn
    have hsq_le : dotProduct z v * dotProduct z v ≤
        dotProduct z v * dotProduct u ((F + G).mulVec u) := by
      nlinarith
    exact ⟨hcs, le_of_mul_le_mul_left hsq_le hzv_pos⟩

/-! ## Section 2: M9.2 — Cross-Task Transfer Cone, All-`η` Bound, Soft-Thresholding & Ridge -/

/-- Worst-case expected transfer gain `2ηu(u - b) - η²(u² + V)`. -/
def minimaxTransferGain (η u b V : ℝ) : ℝ :=
  2 * η * u * (u - b) - η ^ 2 * (u ^ 2 + V)

/-- **Root Theorem 8 (`transfer_cone_minimax_exact` — Thm M9.2(1a))**:
Exact minimax-in-`δ_⊥` transfer polynomial `2ηu(u - b) - η²(u² + V)` with attainment. -/
theorem transfer_cone_minimax_exact (η s b V : ℝ) (hη : 0 ≤ η) (hb : 0 ≤ b) :
    (∀ t : ℝ, |t| ≤ b →
      minimaxTransferGain η |s| b V ≤ (s + t) ^ 2 - (((1 - η) * s + t) ^ 2 + η ^ 2 * V)) ∧
    (∃ tStar : ℝ, |tStar| = b ∧
      (s + tStar) ^ 2 - (((1 - η) * s + tStar) ^ 2 + η ^ 2 * V) =
        minimaxTransferGain η |s| b V) := by
  have halg : ∀ t : ℝ,
      (s + t) ^ 2 - (((1 - η) * s + t) ^ 2 + η ^ 2 * V) =
        2 * η * s ^ 2 + 2 * η * s * t - η ^ 2 * (s ^ 2 + V) := fun t => by ring
  refine ⟨?_, ?_⟩
  · intro t ht
    rw [halg t]
    unfold minimaxTransferGain
    have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
    have hst : -(|s| * b) ≤ s * t := by
      have habs : |s * t| ≤ |s| * b := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ht (abs_nonneg s)
      linarith [(abs_le.mp habs).1]
    have hmul := mul_le_mul_of_nonneg_left hst (by linarith : 0 ≤ 2 * η)
    have hrew : 2 * η * |s| * (|s| - b) = 2 * η * |s| ^ 2 - 2 * η * (|s| * b) := by ring
    rw [hrew, hsq]
    linarith
  · refine ⟨if 0 ≤ s then -b else b, ?_, ?_⟩
    · split_ifs
      · rw [abs_neg, abs_of_nonneg hb]
      · exact abs_of_nonneg hb
    · rw [halg]
      unfold minimaxTransferGain
      split_ifs with hs
      · rw [abs_of_nonneg hs]; ring
      · rw [abs_of_neg (lt_of_not_ge hs)]; ring

/-- **Root Theorem 9 (`transfer_damped_dichotomy` — Thm M9.2(1b))**:
Exact undamped cone `u > b + √(b² + V)`, optimal damped cone `u > b` with `η* = u(u-b)/(u²+V)`,
and universal non-positivity for `u ≤ b`. -/
theorem transfer_damped_dichotomy {u b V : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) (hV : 0 ≤ V) :
    (0 < minimaxTransferGain 1 u b V ↔ b + Real.sqrt (b ^ 2 + V) < u) ∧
    (b < u →
      let ηStar := u * (u - b) / (u ^ 2 + V)
      0 < ηStar ∧ ηStar ≤ 1 ∧
      minimaxTransferGain ηStar u b V = u ^ 2 * (u - b) ^ 2 / (u ^ 2 + V) ∧
      0 < minimaxTransferGain ηStar u b V ∧
      ∀ η : ℝ, minimaxTransferGain η u b V ≤ minimaxTransferGain ηStar u b V) ∧
    (u ≤ b → ∀ η : ℝ, 0 ≤ η →
      minimaxTransferGain η u b V ≤ -(η ^ 2 * (u ^ 2 + V)) ∧
      minimaxTransferGain η u b V ≤ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold minimaxTransferGain
    have hsq : Real.sqrt (b ^ 2 + V) ^ 2 = b ^ 2 + V := Real.sq_sqrt (by positivity)
    have hsr_nn : 0 ≤ Real.sqrt (b ^ 2 + V) := Real.sqrt_nonneg _
    constructor
    · intro hpos
      have hub : b < u := by nlinarith
      have hdiff_sq : b ^ 2 + V < (u - b) ^ 2 := by nlinarith
      have hlt : Real.sqrt (b ^ 2 + V) < u - b := by
        calc Real.sqrt (b ^ 2 + V) < Real.sqrt ((u - b) ^ 2) :=
              Real.sqrt_lt_sqrt (by positivity) hdiff_sq
          _ = u - b := Real.sqrt_sq (by linarith)
      linarith
    · intro hlt
      have hdiff : Real.sqrt (b ^ 2 + V) < u - b := by linarith
      have hsq_lt : Real.sqrt (b ^ 2 + V) ^ 2 < (u - b) ^ 2 := by nlinarith
      rw [hsq] at hsq_lt
      nlinarith
  · intro hbu ηStar
    have hu_pos : 0 < u := lt_of_le_of_lt hb hbu
    have hden : 0 < u ^ 2 + V := by positivity
    have hη_pos : 0 < ηStar := div_pos (mul_pos hu_pos (by linarith)) hden
    have hη_le1 : ηStar ≤ 1 := by
      dsimp [ηStar]
      rw [div_le_one hden]
      nlinarith
    have hval : minimaxTransferGain ηStar u b V = u ^ 2 * (u - b) ^ 2 / (u ^ 2 + V) := by
      unfold minimaxTransferGain
      dsimp [ηStar]
      field_simp [hden.ne']
      ring
    have hval_pos : 0 < minimaxTransferGain ηStar u b V := by
      rw [hval]
      have h1 : 0 < u ^ 2 := sq_pos_of_pos hu_pos
      have h2 : 0 < (u - b) ^ 2 := sq_pos_of_pos (by linarith)
      positivity
    refine ⟨hη_pos, hη_le1, hval, hval_pos, fun η => ?_⟩
    rw [hval]
    unfold minimaxTransferGain
    have hcomp :
        u ^ 2 * (u - b) ^ 2 / (u ^ 2 + V) - (2 * η * u * (u - b) - η ^ 2 * (u ^ 2 + V)) =
          (u ^ 2 + V) * (η - u * (u - b) / (u ^ 2 + V)) ^ 2 := by
      field_simp [hden.ne']
      ring
    have hnn : 0 ≤ (u ^ 2 + V) * (η - u * (u - b) / (u ^ 2 + V)) ^ 2 := by positivity
    linarith
  · intro hub η hη
    unfold minimaxTransferGain
    have h1 : 2 * η * u * (u - b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have h2 : 0 ≤ η ^ 2 * (u ^ 2 + V) := by positivity
    exact ⟨by linarith, by linarith⟩

/-- **Root Theorem 10 (`high_prob_transfer_all_eta_bound` — Thm M9.2(1c) v2.1)**:
Valid all-`η ≥ 0` single-realization transfer lower bound (fixing the `η > 1` sign bug):
for ALL `η ≥ 0`, `|h| ≤ b`, `|z| ≤ t`, setting `u := |s|`,
`2ηu(u - b) - η²u² - 2η(|1 - η|u + b)t - η²t² ≤ (s + h)² - ((1 - η)s + h - η z)²`. -/
theorem high_prob_transfer_all_eta_bound {η s h z b t : ℝ}
    (hη : 0 ≤ η) (hh : |h| ≤ b) (hz : |z| ≤ t) :
    let u := |s|
    2 * η * u * (u - b) - η ^ 2 * u ^ 2 - 2 * η * (|1 - η| * u + b) * t - η ^ 2 * t ^ 2 ≤
      (s + h) ^ 2 - ((1 - η) * s + h - η * z) ^ 2 := by
  intro u
  have hexp :
      (s + h) ^ 2 - ((1 - η) * s + h - η * z) ^ 2 =
        2 * η * s ^ 2 + 2 * η * (s * h) - η ^ 2 * s ^ 2 +
          2 * η * (((1 - η) * s + h) * z) - η ^ 2 * z ^ 2 := by ring
  rw [hexp]
  have hs2 : s ^ 2 = u ^ 2 := (sq_abs s).symm
  have hsh : -(u * b) ≤ s * h := by
    have habs : |s * h| ≤ u * b := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hh (abs_nonneg s)
    linarith [(abs_le.mp habs).1]
  have hcross : -((|1 - η| * u + b) * t) ≤ ((1 - η) * s + h) * z := by
    have h1 : |(1 - η) * s + h| ≤ |1 - η| * u + b := by
      calc |(1 - η) * s + h| ≤ |(1 - η) * s| + |h| := abs_add_le _ _
        _ = |1 - η| * u + |h| := by rw [abs_mul]
        _ ≤ |1 - η| * u + b := by linarith
    have habs : |((1 - η) * s + h) * z| ≤ (|1 - η| * u + b) * t := by
      rw [abs_mul]
      exact mul_le_mul h1 hz (abs_nonneg z) (by positivity [le_trans (abs_nonneg h) hh])
    linarith [(abs_le.mp habs).1]
  have hz2 : z ^ 2 ≤ t ^ 2 := by
    have h := mul_self_le_mul_self (abs_nonneg z) hz
    rw [← sq, ← sq, sq_abs] at h
    exact h
  have hm1 := mul_le_mul_of_nonneg_left hsh (by linarith : 0 ≤ 2 * η)
  have hm2 := mul_le_mul_of_nonneg_left hcross (by linarith : 0 ≤ 2 * η)
  have hm3 := mul_le_mul_of_nonneg_left hz2 (sq_nonneg η)
  rw [hs2]
  linarith

/-- Pointwise soft-thresholding operator `h_t(s) = sgn(s) (|s| - t)_+`. -/
noncomputable def softThresh (t s : ℝ) : ℝ :=
  if 0 ≤ s then max 0 (s - t) else -max 0 (-s - t)

/-- **Root Theorem 11 (`soft_threshold_moments_transfer_bound` — Thm M9.2(1d) v2.1)**:
Moments-only soft-thresholding achievability across arbitrary zero-mean variance-`V` noise laws:
1. Pointwise properties: `∀ t ≥ 0, ∀ s, |softThresh t s - s| ≤ t ∧ (softThresh t s)² ≤ s²`.
2. Worst-case moment transfer bound: whenever `|μ_h - η a| ≤ η t`, `m₂ ≤ η²(u² + V)`,
   `u = |a| > max(t, b)`:
   `2η(u - b)(u - t) - η²(u² + V) ≤ 2 a μ_h - 2 b |μ_h| - m₂`.
3. Uniform strict positivity for ALL `u ≥ u₀ > max(t, b)` whenever
   `0 < η < 2 (u₀ - b)(u₀ - t) / (u₀² + V)`. -/
theorem soft_threshold_moments_transfer_bound :
    (∀ t s : ℝ, 0 ≤ t → |softThresh t s - s| ≤ t ∧ (softThresh t s) ^ 2 ≤ s ^ 2) ∧
    (∀ η a b t μh m2 V : ℝ,
      0 ≤ η → 0 ≤ b → 0 ≤ t → t < |a| → b < |a| →
      |μh - η * a| ≤ η * t → m2 ≤ η ^ 2 * (|a| ^ 2 + V) →
      2 * η * (|a| - b) * (|a| - t) - η ^ 2 * (|a| ^ 2 + V) ≤
        2 * a * μh - 2 * b * |μh| - m2) ∧
    (∀ u0 u b t V η : ℝ,
      0 ≤ b → 0 ≤ t → 0 ≤ V → t < u0 → b < u0 → u0 ≤ u →
      0 < η → η < 2 * (u0 - b) * (u0 - t) / (u0 ^ 2 + V) →
      0 < 2 * η * (u - b) * (u - t) - η ^ 2 * (u ^ 2 + V)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t s ht
    unfold softThresh
    split_ifs with hs
    · rcases le_total t s with hts | hst
      · rw [max_eq_right (by linarith)]
        refine ⟨?_, by nlinarith⟩
        have : s - t - s = -t := by ring
        rw [this, abs_neg, abs_of_nonneg ht]
      · rw [max_eq_left (by linarith)]
        refine ⟨?_, by rw [zero_pow (by norm_num)]; exact sq_nonneg s⟩
        rw [zero_sub, abs_neg, abs_of_nonneg hs]
        exact hst
    · have hs' : s < 0 := lt_of_not_ge hs
      rcases le_total t (-s) with hts | hst
      · rw [max_eq_right (by linarith)]
        refine ⟨?_, by nlinarith⟩
        have : -(-s - t) - s = t := by ring
        rw [this, abs_of_nonneg ht]
      · rw [max_eq_left (by linarith)]
        refine ⟨?_, by rw [neg_zero, zero_pow (by norm_num)]; exact sq_nonneg s⟩
        rw [neg_zero, zero_sub, abs_neg, abs_of_neg hs']
        exact hst
  · intro η a b t μh m2 V hη _ _ htu hbu hmean hm2
    have hband := abs_le.mp hmean
    rcases le_total 0 a with ha | ha
    · have habs : |a| = a := abs_of_nonneg ha
      rw [habs] at htu hbu hm2 ⊢
      have hμ_ge : η * (a - t) ≤ μh := by linarith [hband.1]
      have hμ_nn : 0 ≤ μh := le_trans (mul_nonneg hη (by linarith)) hμ_ge
      rw [abs_of_nonneg hμ_nn]
      have h1 : 2 * (a - b) * (η * (a - t)) ≤ 2 * (a - b) * μh :=
        mul_le_mul_of_nonneg_left hμ_ge (by linarith)
      linarith
    · have habs : |a| = -a := abs_of_nonpos ha
      rw [habs] at htu hbu hm2 ⊢
      have hμ_le : μh ≤ -(η * (-a - t)) := by linarith [hband.2]
      have hμ_np : μh ≤ 0 := le_trans hμ_le (neg_nonpos.mpr (mul_nonneg hη (by linarith)))
      rw [abs_of_nonpos hμ_np]
      have h1 : 2 * (-a - b) * (η * (-a - t)) ≤ 2 * (-a - b) * (-μh) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
  · intro u0 u b t V η hb ht hV htu0 hbu0 hu0u hη0 hηlt
    have hu0_pos : 0 < u0 := lt_of_le_of_lt hb hbu0
    have hu_pos : 0 < u := lt_of_lt_of_le hu0_pos hu0u
    have hd0 : 0 < u0 ^ 2 + V := by positivity
    have hd : 0 < u ^ 2 + V := by positivity
    -- Exact monotonicity of (u - b)(u - t) / (u^2 + V) for u ≥ u0 > max(b, t) ≥ 0
    have hmono : (u0 - b) * (u0 - t) / (u0 ^ 2 + V) ≤ (u - b) * (u - t) / (u ^ 2 + V) := by
      rw [div_le_div_iff₀ hd0 hd]
      have hdiff :
          (u - b) * (u - t) * (u0 ^ 2 + V) - (u0 - b) * (u0 - t) * (u ^ 2 + V) =
            (u - u0) * (b * u * (u0 - t) + t * u0 * (u - b) + V * ((u - b) + (u0 - t))) := by
        ring
      have hbr : 0 ≤ b * u * (u0 - t) + t * u0 * (u - b) + V * ((u - b) + (u0 - t)) := by
        have h1 : 0 ≤ b * u * (u0 - t) := mul_nonneg (mul_nonneg hb hu_pos.le) (by linarith)
        have h2 : 0 ≤ t * u0 * (u - b) := mul_nonneg (mul_nonneg ht hu0_pos.le) (by linarith)
        have h3 : 0 ≤ V * ((u - b) + (u0 - t)) := mul_nonneg hV (by linarith)
        linarith
      have hnn := mul_nonneg (by linarith : 0 ≤ u - u0) hbr
      linarith
    have hη_lt_u : η < 2 * (u - b) * (u - t) / (u ^ 2 + V) := by
      have h2 : 2 * ((u0 - b) * (u0 - t) / (u0 ^ 2 + V)) ≤
          2 * ((u - b) * (u - t) / (u ^ 2 + V)) := by linarith
      have hr1 : 2 * ((u0 - b) * (u0 - t) / (u0 ^ 2 + V)) =
          2 * (u0 - b) * (u0 - t) / (u0 ^ 2 + V) := by ring
      have hr2 : 2 * ((u - b) * (u - t) / (u ^ 2 + V)) =
          2 * (u - b) * (u - t) / (u ^ 2 + V) := by ring
      linarith
    have hm := (lt_div_iff₀ hd).mp hη_lt_u
    have hfin := mul_lt_mul_of_pos_left hm hη0
    linarith

/-- **Root Theorem 12 (`ridge_eigen_transfer_identity` — Thm M9.2(2), corrected numerator)**:
Exact spectral ridge transfer gain, Lorentzian negative-transfer cone at `μ = 0`, and global
non-negativity at optimal Bayes shrinkage `μ* = 1/p₀` with numerator `γ*(p₀*γ + 1)`. -/
theorem ridge_eigen_transfer_identity {p₀ γ μ : ℝ} (hp₀ : 0 < p₀) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) :
    (0 < γ + μ →
      p₀ - (p₀ * μ ^ 2 + γ) / (γ + μ) ^ 2 =
        γ * (p₀ * γ + 2 * p₀ * μ - 1) / (γ + μ) ^ 2) ∧
    (0 < γ → (p₀ - (p₀ * 0 ^ 2 + γ) / (γ + 0) ^ 2 < 0 ↔ γ < 1 / p₀)) ∧
    (p₀ - (p₀ * (1 / p₀) ^ 2 + γ) / (γ + 1 / p₀) ^ 2 = p₀ * (p₀ * γ / (1 + p₀ * γ)) ∧
      0 ≤ p₀ * (p₀ * γ / (1 + p₀ * γ)) ∧
      (0 < p₀ * (p₀ * γ / (1 + p₀ * γ)) ↔ 0 < γ)) := by
  have _ := hμ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hpos
    field_simp [hpos.ne']
    ring
  · intro hγpos
    have hrew : p₀ - (p₀ * 0 ^ 2 + γ) / (γ + 0) ^ 2 = p₀ - 1 / γ := by
      field_simp [hγpos.ne']
      ring
    rw [hrew, sub_lt_zero, lt_div_iff₀ hγpos, lt_div_iff₀ hp₀]
    constructor <;> intro h <;> linarith
  · have hden1 : γ + 1 / p₀ ≠ 0 := by positivity
    have hden2 : 1 + p₀ * γ ≠ 0 := by positivity
    field_simp [hp₀.ne', hden1, hden2]
    ring
  · positivity
  · have hden : 0 < 1 + p₀ * γ := by positivity
    constructor
    · intro hpos
      by_contra hle
      have h0 : γ = 0 := le_antisymm (le_of_not_gt hle) hγ
      rw [h0] at hpos
      simp at hpos
    · intro hγpos
      positivity

/-! ## Section 3: M9.3 — Multi-Mechanism Risk, MAP TV Margin, Huber–Chernoff & Surgical Revision -/

/-- **Root Theorem 13 (`multi_mechanism_risk_decomposition` — Thm M9.3(1))**:
Exact `M`-mechanism 3-term split into within-mechanism variance, pairwise ambiguity, and
readout mismatch `(g - μ̄)^2`. -/
theorem multi_mechanism_risk_decomposition {M : ℕ} (w V μ : Fin M → ℝ) (g : ℝ)
    (hw : ∑ m : Fin M, w m = 1) :
    let μbar := ∑ m : Fin M, w m * μ m
    ∑ m : Fin M, w m * (V m + (g - μ m) ^ 2) =
      (∑ m : Fin M, w m * V m) +
        (1 / 2 : ℝ) * ∑ m : Fin M, ∑ l : Fin M, w m * w l * (μ m - μ l) ^ 2 +
        (g - μbar) ^ 2 := by
  intro μbar
  have hpair :
      (1 / 2 : ℝ) * ∑ m : Fin M, ∑ l : Fin M, w m * w l * (μ m - μ l) ^ 2 =
        (∑ m : Fin M, w m * (μ m) ^ 2) - μbar ^ 2 := by
    have hinner : ∀ m : Fin M,
        ∑ l : Fin M, w m * w l * (μ m - μ l) ^ 2 =
          (w m * (μ m) ^ 2) * (∑ l : Fin M, w l) -
            2 * (w m * μ m) * (∑ l : Fin M, w l * μ l) +
            w m * (∑ l : Fin M, w l * (μ l) ^ 2) := fun m => by
      have hexp : ∀ l : Fin M, w m * w l * (μ m - μ l) ^ 2 =
          (w m * (μ m) ^ 2) * w l - (2 * (w m * μ m)) * (w l * μ l) + w m * (w l * (μ l) ^ 2) :=
        fun l => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hinner, hw, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hw]
    change (1 / 2 : ℝ) *
      ((∑ m : Fin M, w m * (μ m) ^ 2) - 2 * μbar * μbar +
        1 * (∑ l : Fin M, w l * (μ l) ^ 2)) = (∑ m : Fin M, w m * (μ m) ^ 2) - μbar ^ 2
    ring
  have hlhs : ∑ m : Fin M, w m * (V m + (g - μ m) ^ 2) =
      (∑ m : Fin M, w m * V m) + g ^ 2 * (∑ m : Fin M, w m) -
        2 * g * (∑ m : Fin M, w m * μ m) + (∑ m : Fin M, w m * (μ m) ^ 2) := by
    have hexp : ∀ m : Fin M, w m * (V m + (g - μ m) ^ 2) =
        w m * V m + g ^ 2 * w m - (2 * g) * (w m * μ m) + w m * (μ m) ^ 2 := fun m => by ring
    simp_rw [hexp]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hlhs, hpair, hw]
  change (∑ m : Fin M, w m * V m) + g ^ 2 * 1 - 2 * g * μbar + (∑ m : Fin M, w m * (μ m) ^ 2) =
    (∑ m : Fin M, w m * V m) + ((∑ m : Fin M, w m * (μ m) ^ 2) - μbar ^ 2) + (g - μbar) ^ 2
  ring

/-- **Root Theorem 14 (`map_tv_margin_stability` — Thm M9.3(2a))**:
Sharp `‖p₁ - p₀‖_∞ ≤ TV(w₁, w₀)` shift bound and `TV < Γ₀ / 2` MAP winner stability. -/
theorem map_tv_margin_stability {M L : ℕ} (w0 w1 : Fin M → ℝ) (q : Fin L → Fin M → ℝ)
    (hw0 : ∑ m : Fin M, w0 m = 1) (hw1 : ∑ m : Fin M, w1 m = 1)
    (hq : ∀ d m, 0 ≤ q d m ∧ q d m ≤ 1) :
    let tv := (1 / 2 : ℝ) * ∑ m : Fin M, |w1 m - w0 m|
    let p0 : Fin L → ℝ := fun d => ∑ m : Fin M, w0 m * q d m
    let p1 : Fin L → ℝ := fun d => ∑ m : Fin M, w1 m * q d m
    (∀ d : Fin L, |p1 d - p0 d| ≤ tv) ∧
    (∀ (dStar : Fin L) (Γ₀ : ℝ),
      (∀ d : Fin L, d ≠ dStar → Γ₀ ≤ p0 dStar - p0 d) →
      tv < Γ₀ / 2 →
      ∀ d : Fin L, d ≠ dStar → p1 d < p1 dStar) := by
  intro tv p0 p1
  have hshift : ∀ d : Fin L, |p1 d - p0 d| ≤ tv := by
    intro d
    have hzero : ∑ m : Fin M, (w1 m - w0 m) * (1 / 2 : ℝ) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hw1, hw0, sub_self, zero_mul]
    have hdiff : p1 d - p0 d = ∑ m : Fin M, (w1 m - w0 m) * (q d m - 1 / 2) := by
      dsimp [p1, p0]
      have h1 : (∑ m : Fin M, w1 m * q d m) - (∑ m : Fin M, w0 m * q d m) =
          ∑ m : Fin M, (w1 m - w0 m) * q d m := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring
      have h2 : ∑ m : Fin M, (w1 m - w0 m) * (q d m - 1 / 2) =
          (∑ m : Fin M, (w1 m - w0 m) * q d m) - ∑ m : Fin M, (w1 m - w0 m) * (1 / 2) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [h1, h2, hzero, sub_zero]
    rw [hdiff]
    calc |∑ m : Fin M, (w1 m - w0 m) * (q d m - 1 / 2)|
        ≤ ∑ m : Fin M, |(w1 m - w0 m) * (q d m - 1 / 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m : Fin M, |w1 m - w0 m| * (1 / 2 : ℝ) := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [abs_mul]
            have hqm : |q d m - 1 / 2| ≤ 1 / 2 :=
              abs_le.mpr ⟨by linarith [(hq d m).1], by linarith [(hq d m).2]⟩
            exact mul_le_mul_of_nonneg_left hqm (abs_nonneg _)
      _ = tv := by rw [← Finset.sum_mul]; dsimp [tv]; ring
  refine ⟨hshift, ?_⟩
  intro dStar Γ₀ hmar htv d hd
  have h1 := abs_le.mp (hshift dStar)
  have h2 := abs_le.mp (hshift d)
  have h3 := hmar d hd
  linarith

/-- **Root Theorem 15 (`binary_flip_llr_threshold` — Thm M9.3(2b))**:
Exact binary flip log-likelihood-ratio threshold `ln((1 - 2q₀)/(2q₁ - 1))`. -/
theorem binary_flip_llr_threshold {q₀ q₁ w : ℝ}
    (hq₀ : q₀ < 1 / 2) (hq₁ : 1 / 2 < q₁) (hw0 : 0 < w) (hw1 : w < 1) :
    1 / 2 < w * q₁ + (1 - w) * q₀ ↔
      Real.log ((1 - 2 * q₀) / (2 * q₁ - 1)) < Real.log (w / (1 - w)) := by
  have h1w : 0 < 1 - w := by linarith
  have hnum : 0 < 1 - 2 * q₀ := by linarith
  have hden : 0 < 2 * q₁ - 1 := by linarith
  rw [Real.log_lt_log_iff (div_pos hnum hden) (div_pos hw0 h1w),
    div_lt_div_iff₀ hden h1w]
  constructor <;> intro h <;> nlinarith

/-- Piecewise Huber–Chernoff concave-conjugate exponent `Ψ(Δ, d²) = max_{s∈[0,1]}(sΔ - s²d²)`. -/
noncomputable def psiHuber (Δ d2 : ℝ) : ℝ :=
  if Δ ≤ 2 * d2 then Δ ^ 2 / (4 * d2) else Δ - d2

/-- **Root Theorem 16 (`huber_chernoff_misspec_exponent` — Thm M9.3(2c) v2.1)**:
Repaired misspecified posterior concentration exponent with exact prior-odds exponent `s`:
1. `∀ r > 0, ∀ s ∈ [0, 1], r / (1 + r) ≤ r^s`.
2. Prior-odds softmax bound: `1 / (1 + (πs / πm) * exp(-z)) ≤ (πm / πs)^s * exp(s * z)`.
3. Exact maximization: `s* = min(1, Δ / (2 d²)) ∈ (0, 1]` attains `Ψ(Δ, d²) > 0` and
   globally dominates `s Δ - s² d²` over all `s ∈ [0, 1]`. -/
theorem huber_chernoff_misspec_exponent :
    (∀ r s : ℝ, 0 < r → 0 ≤ s → s ≤ 1 → r / (1 + r) ≤ r ^ s) ∧
    (∀ πm πs z s : ℝ, 0 < πm → 0 < πs → 0 ≤ s → s ≤ 1 →
      1 / (1 + (πs / πm) * Real.exp (-z)) ≤ (πm / πs) ^ s * Real.exp (s * z)) ∧
    (∀ Δ d : ℝ, 0 < Δ → 0 < d →
      let sStar := min 1 (Δ / (2 * d ^ 2))
      0 < sStar ∧ sStar ≤ 1 ∧ 0 < psiHuber Δ (d ^ 2) ∧
      sStar * Δ - sStar ^ 2 * d ^ 2 = psiHuber Δ (d ^ 2) ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → s * Δ - s ^ 2 * d ^ 2 ≤ psiHuber Δ (d ^ 2)) := by
  have hfrac : ∀ r s : ℝ, 0 < r → 0 ≤ s → s ≤ 1 → r / (1 + r) ≤ r ^ s := by
    intro r s hr hs0 hs1
    rw [div_le_iff₀ (by linarith : 0 < 1 + r)]
    have hpow_le : r ^ (1 - s) ≤ 1 + r := by
      rcases le_total r 1 with hr1 | hr1
      · have h1 : r ^ (1 - s) ≤ 1 := Real.rpow_le_one hr.le hr1 (by linarith)
        linarith
      · have h1 : r ^ (1 - s) ≤ r ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
        rw [Real.rpow_one] at h1
        linarith
    have hmul := mul_le_mul_of_nonneg_left hpow_le (Real.rpow_pos_of_pos hr s).le
    have hcomb : r ^ s * r ^ (1 - s) = r := by
      rw [← Real.rpow_add hr, add_sub_cancel, Real.rpow_one]
    linarith
  refine ⟨hfrac, ?_, ?_⟩
  · intro πm πs z s hπm hπs hs0 hs1
    set r := (πm / πs) * Real.exp z
    have hr : 0 < r := mul_pos (div_pos hπm hπs) (Real.exp_pos z)
    have hlhs : 1 / (1 + (πs / πm) * Real.exp (-z)) = r / (1 + r) := by
      dsimp [r]
      have hexp_inv : Real.exp (-z) = (Real.exp z)⁻¹ := Real.exp_neg z
      rw [hexp_inv]
      have hd1 : 1 + πs / πm * (Real.exp z)⁻¹ ≠ 0 := by positivity
      have hd2 : 1 + πm / πs * Real.exp z ≠ 0 := by positivity
      field_simp [hπm.ne', hπs.ne', (Real.exp_pos z).ne', hd1, hd2]
      ring
    have hrhs : r ^ s = (πm / πs) ^ s * Real.exp (s * z) := by
      dsimp [r]
      rw [Real.mul_rpow (div_pos hπm hπs).le (Real.exp_pos z).le, ← Real.exp_mul, mul_comm z s]
    rw [hlhs, ← hrhs]
    exact hfrac r s hr hs0 hs1
  · intro Δ d hΔ hd sStar
    have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd
    have hs_pos : 0 < sStar := lt_min one_pos (div_pos hΔ (by positivity))
    have hs_le1 : sStar ≤ 1 := min_le_left _ _
    unfold psiHuber
    split_ifs with hcase
    · have hs_eq : sStar = Δ / (2 * d ^ 2) := by
        dsimp [sStar]
        exact min_eq_right ((div_le_one (by positivity)).mpr hcase)
      refine ⟨hs_pos, hs_le1, by positivity, ?_, ?_⟩
      · rw [hs_eq]
        field_simp [hd2.ne']
        ring
      · intro s _ _
        have hcomp : Δ ^ 2 / (4 * d ^ 2) - (s * Δ - s ^ 2 * d ^ 2) =
            (s * d - Δ / (2 * d)) ^ 2 := by
          field_simp [hd.ne']
          ring
        have hnn : 0 ≤ (s * d - Δ / (2 * d)) ^ 2 := sq_nonneg _
        linarith
    · have hgt : 2 * d ^ 2 < Δ := lt_of_not_ge hcase
      have hs_eq : sStar = 1 := by
        dsimp [sStar]
        exact min_eq_left ((one_le_div (by positivity)).mpr hgt.le)
      refine ⟨hs_pos, hs_le1, by linarith, ?_, ?_⟩
      · rw [hs_eq]; ring
      · intro s hs0 hs1
        have hfact : (Δ - d ^ 2) - (s * Δ - s ^ 2 * d ^ 2) =
            (1 - s) * (Δ - (1 + s) * d ^ 2) := by ring
        have h1 : 0 ≤ 1 - s := by linarith
        have h2 : 0 ≤ Δ - (1 + s) * d ^ 2 := by nlinarith
        have hnn := mul_nonneg h1 h2
        linarith

/-- **Root Theorem 17 (`surgical_revision_iff_cov_orth` — Thm M9.3(3))**:
Covariance-orthogonal surgical local belief revision equivalence (`C_new Σ₀ q = 0`). -/
theorem surgical_revision_iff_cov_orth {d k : ℕ}
    (C : Matrix (Fin k) (Fin d) ℝ) (Sigma0 : Matrix (Fin d) (Fin d) ℝ)
    (Sinv : Matrix (Fin k) (Fin k) ℝ) (q : Fin d → ℝ)
    (hPD : ∀ z : Fin k → ℝ, z ≠ 0 → 0 < ∑ i : Fin k, z i * Sinv.mulVec z i) :
    let v : Fin k → ℝ := C.mulVec (Sigma0.mulVec q)
    ((∀ δy : Fin k → ℝ, ∑ i : Fin k, v i * Sinv.mulVec δy i = 0) ↔ v = 0) ∧
    ((∑ i : Fin k, v i * Sinv.mulVec v i = 0) ↔ v = 0) := by
  intro v
  refine ⟨?_, ?_⟩
  · constructor
    · intro hall
      by_contra hvne
      have hpos := hPD v hvne
      linarith [hall v]
    · intro hv0 δy
      rw [hv0]; simp
  · constructor
    · intro h0
      by_contra hvne
      have hpos := hPD v hvne
      linarith
    · intro hv0
      rw [hv0]; simp

/-! ## Section 4: M5.1–M5.2 — 2× Sharpened Hellinger–Le Cam & Exact Fold-Floor Kernels -/

/-- **Root Theorem 18 (`bhattacharyya_tv_lecam_sharpened` — Thm M5.1(3))**:
Exact `TV ≤ √(1 - α²)` and 2× sharpened two-point minimax MSE floor
`(t₁ - t₂)²/8 * α² ≤ (t₁ - t₂)²/4 * (1 - √(1 - α²)) ≤ max(R₁, R₂)`. -/
theorem bhattacharyya_tv_lecam_sharpened {ι : Type*} (s : Finset ι) (P Q g : ι → ℝ) (t₁ t₂ : ℝ)
    (hP : ∀ i ∈ s, 0 ≤ P i) (hQ : ∀ i ∈ s, 0 ≤ Q i)
    (hsumP : ∑ i ∈ s, P i = 1) (hsumQ : ∑ i ∈ s, Q i = 1) :
    let α := ∑ i ∈ s, Real.sqrt (P i * Q i)
    let tv := (1 / 2 : ℝ) * ∑ i ∈ s, |P i - Q i|
    let R1 := ∑ i ∈ s, P i * (g i - t₁) ^ 2
    let R2 := ∑ i ∈ s, Q i * (g i - t₂) ^ 2
    0 ≤ α ∧ α ≤ 1 ∧
    tv ≤ Real.sqrt (1 - α ^ 2) ∧
    (t₁ - t₂) ^ 2 / 8 * α ^ 2 ≤ (t₁ - t₂) ^ 2 / 4 * (1 - Real.sqrt (1 - α ^ 2)) ∧
    (t₁ - t₂) ^ 2 / 4 * (1 - Real.sqrt (1 - α ^ 2)) ≤ max R1 R2 := by
  intro α tv R1 R2
  have hα_nn : 0 ≤ α := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hα_le1 : α ≤ 1 := by
    have hpt : ∀ i ∈ s, Real.sqrt (P i * Q i) ≤ (P i + Q i) / 2 := fun i hi => by
      have hPi := hP i hi
      have hQi := hQ i hi
      have hsq : P i * Q i ≤ ((P i + Q i) / 2) ^ 2 := by nlinarith [sq_nonneg (P i - Q i)]
      calc Real.sqrt (P i * Q i) ≤ Real.sqrt (((P i + Q i) / 2) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (P i + Q i) / 2 := Real.sqrt_sq (by linarith)
    calc α ≤ ∑ i ∈ s, (P i + Q i) / 2 := Finset.sum_le_sum hpt
      _ = ((∑ i ∈ s, P i) + (∑ i ∈ s, Q i)) / 2 := by
            simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
      _ = 1 := by rw [hsumP, hsumQ]; norm_num
  have hcs :
      (∑ i ∈ s, |P i - Q i|) ^ 2 ≤
        (∑ i ∈ s, (Real.sqrt (P i) - Real.sqrt (Q i)) ^ 2) *
          (∑ i ∈ s, (Real.sqrt (P i) + Real.sqrt (Q i)) ^ 2) := by
    have hfact : ∀ i ∈ s, |P i - Q i| =
        |Real.sqrt (P i) - Real.sqrt (Q i)| * (Real.sqrt (P i) + Real.sqrt (Q i)) := fun i hi => by
      have hdiff : P i - Q i =
          (Real.sqrt (P i) - Real.sqrt (Q i)) * (Real.sqrt (P i) + Real.sqrt (Q i)) := by
        have h1 := Real.sq_sqrt (hP i hi)
        have h2 := Real.sq_sqrt (hQ i hi)
        nlinarith
      rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    rw [Finset.sum_congr rfl hfact]
    have hsq_cs := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i => |Real.sqrt (P i) - Real.sqrt (Q i)|)
      (fun i => Real.sqrt (P i) + Real.sqrt (Q i))
    simp only [sq_abs] at hsq_cs
    exact hsq_cs
  have hSminus : ∑ i ∈ s, (Real.sqrt (P i) - Real.sqrt (Q i)) ^ 2 = 2 - 2 * α := by
    have hpt : ∀ i ∈ s, (Real.sqrt (P i) - Real.sqrt (Q i)) ^ 2 =
        P i + Q i - 2 * Real.sqrt (P i * Q i) := fun i hi => by
      rw [sub_sq, Real.sq_sqrt (hP i hi), Real.sq_sqrt (hQ i hi), Real.sqrt_mul (hP i hi)]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsumP, hsumQ]
    change 1 + 1 - 2 * α = 2 - 2 * α
    ring
  have hSplus : ∑ i ∈ s, (Real.sqrt (P i) + Real.sqrt (Q i)) ^ 2 = 2 + 2 * α := by
    have hpt : ∀ i ∈ s, (Real.sqrt (P i) + Real.sqrt (Q i)) ^ 2 =
        P i + Q i + 2 * Real.sqrt (P i * Q i) := fun i hi => by
      rw [add_sq, Real.sq_sqrt (hP i hi), Real.sq_sqrt (hQ i hi), Real.sqrt_mul (hP i hi)]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsumP, hsumQ]
    change 1 + 1 + 2 * α = 2 + 2 * α
    ring
  have htv_nn : 0 ≤ tv := mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have htv_le : tv ≤ Real.sqrt (1 - α ^ 2) := by
    rw [hSminus, hSplus] at hcs
    have htv_sq : tv ^ 2 ≤ 1 - α ^ 2 := by dsimp [tv]; nlinarith
    calc tv = Real.sqrt (tv ^ 2) := (Real.sqrt_sq htv_nn).symm
      _ ≤ Real.sqrt (1 - α ^ 2) := Real.sqrt_le_sqrt htv_sq
  have h1α2_nn : 0 ≤ 1 - α ^ 2 := by nlinarith
  have hhalf : α ^ 2 / 2 ≤ 1 - Real.sqrt (1 - α ^ 2) := by
    have hsr_le1 : Real.sqrt (1 - α ^ 2) ≤ 1 := by
      calc Real.sqrt (1 - α ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
        _ = 1 := Real.sqrt_one
    have hden : 0 < 1 + Real.sqrt (1 - α ^ 2) := by linarith [Real.sqrt_nonneg (1 - α ^ 2)]
    have hid : (1 - Real.sqrt (1 - α ^ 2)) * (1 + Real.sqrt (1 - α ^ 2)) = α ^ 2 := by
      have hsq := Real.sq_sqrt h1α2_nn
      nlinarith
    nlinarith
  have hsharpen : (t₁ - t₂) ^ 2 / 8 * α ^ 2 ≤ (t₁ - t₂) ^ 2 / 4 * (1 - Real.sqrt (1 - α ^ 2)) := by
    have hm := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ (t₁ - t₂) ^ 2 / 4)
    linarith
  have hlecam : (t₁ - t₂) ^ 2 / 4 * (1 - Real.sqrt (1 - α ^ 2)) ≤ max R1 R2 := by
    have hmin_sum : ∑ i ∈ s, min (P i) (Q i) = 1 - tv := by
      have hpt : ∀ i ∈ s, min (P i) (Q i) = (P i + Q i - |P i - Q i|) / 2 := fun i _ => by
        rcases le_total (P i) (Q i) with h | h
        · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
        · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
      rw [Finset.sum_congr rfl hpt]
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        hsumP, hsumQ]
      dsimp [tv]; ring
    have havg : (t₁ - t₂) ^ 2 / 4 * (1 - tv) ≤ (R1 + R2) / 2 := by
      have hlhs_eq : (t₁ - t₂) ^ 2 / 4 * (1 - tv) =
          ∑ i ∈ s, (t₁ - t₂) ^ 2 / 4 * min (P i) (Q i) := by
        rw [← hmin_sum, Finset.mul_sum]
      have hrhs_eq : (R1 + R2) / 2 =
          ∑ i ∈ s, (P i * (g i - t₁) ^ 2 + Q i * (g i - t₂) ^ 2) / 2 := by
        dsimp [R1, R2]
        simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.sum_add_distrib]
      rw [hlhs_eq, hrhs_eq]
      refine Finset.sum_le_sum fun i hi => ?_
      have hmin_nn : 0 ≤ min (P i) (Q i) := le_min (hP i hi) (hQ i hi)
      have hm1 : min (P i) (Q i) ≤ P i := min_le_left _ _
      have hm2 : min (P i) (Q i) ≤ Q i := min_le_right _ _
      have hsq_mid : (t₁ - t₂) ^ 2 / 2 ≤ (g i - t₁) ^ 2 + (g i - t₂) ^ 2 := by
        nlinarith [sq_nonneg (2 * g i - t₁ - t₂)]
      have h1 : min (P i) (Q i) * ((g i - t₁) ^ 2 + (g i - t₂) ^ 2) ≤
          P i * (g i - t₁) ^ 2 + Q i * (g i - t₂) ^ 2 := by
        nlinarith [sq_nonneg (g i - t₁), sq_nonneg (g i - t₂)]
      nlinarith
    have hmax : (R1 + R2) / 2 ≤ max R1 R2 := by
      linarith [le_max_left R1 R2, le_max_right R1 R2]
    have hmono : (t₁ - t₂) ^ 2 / 4 * (1 - Real.sqrt (1 - α ^ 2)) ≤
        (t₁ - t₂) ^ 2 / 4 * (1 - tv) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  exact ⟨hα_nn, hα_le1, htv_le, hsharpen, hlecam⟩

/-- **Root Theorem 19 (`fold_collision_integer_and_jensen_kernel` — Thm M5.2(3i) baseline)**:
Discrete multiplicity-variance bound and cubic Jensen fold-collision lower bound across `N` cells. -/
theorem fold_collision_integer_and_jensen_kernel :
    (∀ k : ℕ, ((k : ℝ) - 1) / 2 ≤ (k : ℝ) * ((k : ℝ) ^ 2 - 1) / 12) ∧
    (∀ (N : ℕ) [NeZero N] (K0 : ℝ) (μ : Fin N → ℝ),
      0 < K0 →
      ∑ m : Fin N, μ m = 1 →
      (1 / (N : ℝ) ^ 2) * (max 0 (1 - (N : ℝ) / (2 * K0))) ^ 3 ≤
        ∑ m : Fin N, (max 0 (μ m - 1 / (2 * K0))) ^ 3) ∧
    ((1 : ℝ) / (6 * 1 ^ 2 * (2 * 1 - 1) ^ 2) * (1 - 1 / (2 * 1 : ℝ)) ^ 3 = 1 / 48) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have hnat : ((k : ℝ) - 1) * ((k : ℝ) - 2) ≥ 0 := by
      rcases k with _ | _ | k'
      · norm_num
      · norm_num
      · push_cast; nlinarith
    have hid : (k : ℝ) * ((k : ℝ) ^ 2 - 1) / 12 - ((k : ℝ) - 1) / 2 =
        ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) + 3) / 12 := by ring
    have hnn : 0 ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) + 3) / 12 := by
      have hm := mul_nonneg hnat (by positivity : 0 ≤ (k : ℝ) + 3)
      linarith
    linarith
  · intro N _ K0 μ hK0 hsum
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    let x : Fin N → ℝ := fun m => max 0 (μ m - 1 / (2 * K0))
    let a : ℝ := max 0 (1 / (N : ℝ) - 1 / (2 * K0))
    have ha_nn : 0 ≤ a := le_max_left 0 _
    have hx_nn : ∀ m : Fin N, 0 ≤ x m := fun m => le_max_left 0 _
    have htan : ∀ m : Fin N, a ^ 3 + 3 * a ^ 2 * (x m - a) ≤ (x m) ^ 3 := fun m => by
      have hfact : (x m) ^ 3 - (a ^ 3 + 3 * a ^ 2 * (x m - a)) = (x m - a) ^ 2 * (x m + 2 * a) := by
        ring
      have hnn : 0 ≤ (x m - a) ^ 2 * (x m + 2 * a) :=
        mul_nonneg (sq_nonneg _) (by linarith [hx_nn m, ha_nn])
      linarith
    have hsum_tan := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => htan m
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_tan
    have hsum_x_ge : (N : ℝ) * a ≤ ∑ m : Fin N, x m := by
      have hge0 : 0 ≤ ∑ m : Fin N, x m := Finset.sum_nonneg fun m _ => hx_nn m
      have hge_diff : 1 - (N : ℝ) / (2 * K0) ≤ ∑ m : Fin N, x m := by
        have hpt : ∀ m : Fin N, μ m - 1 / (2 * K0) ≤ x m := fun m => le_max_right 0 _
        have hs := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hpt m
        rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at hs
        have hrew : (N : ℝ) * (1 / (2 * K0)) = (N : ℝ) / (2 * K0) := by ring
        linarith
      dsimp [a]
      rw [mul_max_of_nonneg _ _ hN_pos.le, mul_zero]
      have hrew : (N : ℝ) * (1 / (N : ℝ) - 1 / (2 * K0)) = 1 - (N : ℝ) / (2 * K0) := by
        field_simp [hN_pos.ne']
      rw [hrew]
      exact max_le hge0 hge_diff
    have hN_a3 : (N : ℝ) * a ^ 3 ≤ ∑ m : Fin N, (x m) ^ 3 := by
      have hterm : 0 ≤ 3 * a ^ 2 * ((∑ m : Fin N, x m) - (N : ℝ) * a) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have hscale : (1 / (N : ℝ) ^ 2) * (max 0 (1 - (N : ℝ) / (2 * K0))) ^ 3 = (N : ℝ) * a ^ 3 := by
      have hNa : (N : ℝ) * a = max 0 (1 - (N : ℝ) / (2 * K0)) := by
        dsimp [a]
        rw [mul_max_of_nonneg _ _ hN_pos.le, mul_zero]
        have hrew : (N : ℝ) * (1 / (N : ℝ) - 1 / (2 * K0)) = 1 - (N : ℝ) / (2 * K0) := by
          field_simp [hN_pos.ne']
        rw [hrew]
      rw [← hNa]
      field_simp [hN_pos.ne']
    linarith
  · norm_num

/-- **Root Theorem 20 (`fold_near_threshold_exact_kernel` — Thm M5.2(3i) v2.1 `(2K₀-1)`-free)**:
Exact near-threshold multi-branch span-variance & Lagrangian variational kernel:
1. *Multi-branch span-variance*: For any `n ≥ 2` fiber points `x : Fin n → ℝ` with endpoints
   `i₀ ≠ i₁` spanning `S = x i₁ - x i₀` obeying the cosine-fiber gap bounds (`n = 2 ⇒ g ≤ S`,
   `n = 3 ⇒ 2 D ≤ S`, `4 ≤ n ⇒ (n - 2) D ≤ S`) and `0 ≤ g ≤ D`, EVERY decoder value `c : ℝ`
   incurs squared-error sum `∑ i, (x i - c)² ≥ S² / 2 ≥ (g² + (n - 2) D²) / 2`.
2. *Universal Lagrangian fiber bound*: For EVERY `n : ℕ` (including `n = 0, 1`), `0 ≤ g ≤ D`,
   and `0 ≤ λ ≤ D² / 2`:
   `λ * ((n : ℝ) - 1) - max 0 (λ - g² / 2) ≤ if n < 2 then 0 else (g² + ((n : ℝ) - 2) * D²) / 2`.
3. *Exact variational step*: For `0 < K₀ ≤ N < 2 K₀`, putting `D = 1 / (2 K₀)`, `ρ = 1 - N D`,
   `u = ρ / N`: `0 < u ≤ D` and `u² ρ / 2 - N u³ / 3 = ρ³ / (6 N²)`, evaluating identically to
   `1/48` at `(K₀ = 1, N = 1)` and `1/162` at `(K₀ = 3/4, N = 1)`. -/
theorem fold_near_threshold_exact_kernel :
    (∀ {n : ℕ} (x : Fin n → ℝ) (i0 i1 : Fin n) (g D c : ℝ),
      2 ≤ n → i0 ≠ i1 → 0 ≤ g → g ≤ D →
      (n = 2 → g ≤ x i1 - x i0) →
      (n = 3 → 2 * D ≤ x i1 - x i0) →
      (4 ≤ n → ((n : ℝ) - 2) * D ≤ x i1 - x i0) →
      (g ^ 2 + ((n : ℝ) - 2) * D ^ 2) / 2 ≤ ∑ i : Fin n, (x i - c) ^ 2) ∧
    (∀ (n : ℕ) (g D lam : ℝ),
      0 ≤ g → g ≤ D → 0 ≤ lam → lam ≤ D ^ 2 / 2 →
      lam * ((n : ℝ) - 1) - max 0 (lam - g ^ 2 / 2) ≤
        if n < 2 then 0 else (g ^ 2 + ((n : ℝ) - 2) * D ^ 2) / 2) ∧
    (∀ K0 N : ℝ, 0 < K0 → K0 ≤ N → N < 2 * K0 →
      let D := 1 / (2 * K0)
      let ρ := 1 - N * D
      let u := ρ / N
      0 < u ∧ u ≤ D ∧ u ^ 2 * ρ / 2 - N * u ^ 3 / 3 = ρ ^ 3 / (6 * N ^ 2)) ∧
    ((1 - 1 * (1 / (2 * (1 : ℝ)))) ^ 3 / (6 * 1 ^ 2) = 1 / 48) ∧
    ((1 - 1 * (1 / (2 * (3 / 4 : ℝ)))) ^ 3 / (6 * 1 ^ 2) = 1 / 162) := by
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
  · intro n x i0 i1 g D c hn hne hg hgD h2 h3 h4
    have hend : (x i0 - c) ^ 2 + (x i1 - c) ^ 2 ≤ ∑ i : Fin n, (x i - c) ^ 2 := by
      have hsub : ({i0, i1} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun i _ _ => sq_nonneg (x i - c))
      rw [Finset.sum_pair hne] at hle
      exact hle
    have hspan_sq : (x i1 - x i0) ^ 2 / 2 ≤ (x i0 - c) ^ 2 + (x i1 - c) ^ 2 := by
      nlinarith [sq_nonneg ((x i0 - c) + (x i1 - c))]
    have hlow : (g ^ 2 + ((n : ℝ) - 2) * D ^ 2) / 2 ≤ (x i1 - x i0) ^ 2 / 2 := by
      have hD : 0 ≤ D := le_trans hg hgD
      rcases eq_or_lt_of_le hn with rfl | hgt2
      · have hs := h2 rfl
        have hsq : g ^ 2 ≤ (x i1 - x i0) ^ 2 := by nlinarith
        norm_num
        linarith
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt2) with rfl | hgt3
        · have hs := h3 rfl
          have hsq : (2 * D) ^ 2 ≤ (x i1 - x i0) ^ 2 := by nlinarith
          have hg2 : g ^ 2 ≤ D ^ 2 := by nlinarith
          norm_num
          nlinarith
        · have hn4 : 4 ≤ n := Nat.succ_le_of_lt hgt3
          have hs := h4 hn4
          have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
          have hsq : (((n : ℝ) - 2) * D) ^ 2 ≤ (x i1 - x i0) ^ 2 := by
            have hnn : 0 ≤ ((n : ℝ) - 2) * D := mul_nonneg (by linarith) hD
            nlinarith
          have hg2 : g ^ 2 ≤ D ^ 2 := by nlinarith
          have hquad : 1 + ((n : ℝ) - 2) ≤ ((n : ℝ) - 2) ^ 2 := by nlinarith
          have hD2 : (1 + ((n : ℝ) - 2)) * D ^ 2 ≤ ((n : ℝ) - 2) ^ 2 * D ^ 2 :=
            mul_le_mul_of_nonneg_right hquad (sq_nonneg D)
          nlinarith
    linarith
  · intro n g D lam _ _ hlam0 hlamD
    split_ifs with hn2
    · interval_cases n
      · have hmax : 0 ≤ max 0 (lam - g ^ 2 / 2) := le_max_left _ _
        simp only [Nat.cast_zero]; linarith
      · have hmax : 0 ≤ max 0 (lam - g ^ 2 / 2) := le_max_left _ _
        simp only [Nat.cast_one]; linarith
    · have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (not_lt.mp hn2)
      have hmin : lam - max 0 (lam - g ^ 2 / 2) ≤ g ^ 2 / 2 := by
        have h := le_max_right (0 : ℝ) (lam - g ^ 2 / 2)
        linarith
      have hmul : lam * ((n : ℝ) - 2) ≤ (D ^ 2 / 2) * ((n : ℝ) - 2) :=
        mul_le_mul_of_nonneg_right hlamD (by linarith)
      linarith
  · intro K0 N hK0 hKN hN2K D ρ u
    have hN : 0 < N := lt_of_lt_of_le hK0 hKN
    have hρ : 0 < ρ := by
      dsimp [ρ, D]
      have hlt : N * (1 / (2 * K0)) < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]
        exact hN2K
      linarith
    have hu_pos : 0 < u := div_pos hρ hN
    have hu_le : u ≤ D := by
      dsimp [u, ρ, D]
      rw [div_le_div_iff₀ hN (by positivity)]
      have hrew : (1 - N * (1 / (2 * K0))) * (2 * K0) = 2 * K0 - N := by
        field_simp [hK0.ne']
      linarith
    have heq : u ^ 2 * ρ / 2 - N * u ^ 3 / 3 = ρ ^ 3 / (6 * N ^ 2) := by
      dsimp [u]
      field_simp [hN.ne']
      ring
    exact ⟨hu_pos, hu_le, heq⟩

/-! ## Section 5: Standard Kernel Axiom Audit (All 20 Root Theorems) -/

#print axioms quadrature_iq_det_exact
#print axioms symbol_cfo_two_window_collision_and_three_window_sep
#print axioms bpsk_always_rank_deficient
#print axioms qpsk_four_probe_rank_obstruction
#print axioms qpsk_five_and_pi4_four_full_rank
#print axioms qpsk_nonlinear_ambiguity_curve_exact
#print axioms rank_one_k_probe_fisher_attainment
#print axioms transfer_cone_minimax_exact
#print axioms transfer_damped_dichotomy
#print axioms high_prob_transfer_all_eta_bound
#print axioms soft_threshold_moments_transfer_bound
#print axioms ridge_eigen_transfer_identity
#print axioms multi_mechanism_risk_decomposition
#print axioms map_tv_margin_stability
#print axioms binary_flip_llr_threshold
#print axioms huber_chernoff_misspec_exponent
#print axioms surgical_revision_iff_cov_orth
#print axioms bhattacharyya_tv_lecam_sharpened
#print axioms fold_collision_integer_and_jensen_kernel
#print axioms fold_near_threshold_exact_kernel

end Stage8Math.M9M5FeedbackIdent
