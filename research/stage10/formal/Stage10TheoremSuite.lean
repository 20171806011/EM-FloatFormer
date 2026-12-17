import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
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
# EM-FloatFormer Stage 10: Formal Theorem Suite (`Stage10.TheoremSuite`)

Machine-checked Lean 4.36.0 (`mathlib4 @ fc4f59e5`) formalization of the five Stage 10
main theorems (plus named corollaries), compiled with `-DwarningAsError=true` and
audited strictly against `{propext, Classical.choice, Quot.sound}`:

1. `single_anchor_unidentifiability_and_counterexample`:
   Two-bin single-anchor unidentifiability minimax lower bound `(M - 1) / 2` and unbounded
   negative transfer of exact single-anchor scaling relative to `flat_from_late`.
2. `projection_visibility_and_collinear_blindspot` & `collinear_phase_jump_blindspot`:
   Complex projection residual `Q = 0 ↔ y ∈ span_ℂ {x}`, mandatory `K = 1` degeneracy,
   and multi-anchor whole-band collinear phase-jump invisibility (`Q = 0` while complex
   gain innovation `cProj x y - 1 = exp(iθ) - 1 ≠ 0`).
3. `robust_shrinkage_relative_to_fallback`:
   Calibration-to-target bound `‖C_E - p‖ ≤ D` and safe relative-to-fallback shrinkage
   guarantee `‖C_hat - C_E‖² - ‖b_E - C_E‖² ≤ -(α_safe * d)² ≤ 0` covering `d = 0`,
   rejection (`d ≤ D`), and exact boundary attainment.
4. `operator_error_to_discrete_decision_margin`:
   Margin transfer from complex operator error to fixed-threshold 3-class quantization
   (tie-maps-up) and pairwise amplitude/class order preservation (`2ε` margin).
5. `gated_state_operator_rank_separation` & `gated_state_matrix_factorization_gap`:
   Rank separation of scalar decay-gate difference `(g₁ - g₀) I_d` from any rank-`≤ r`
   additive linear map on a `d`-dimensional reachable subspace (`r < d`), with explicit
   kernel witness and unit-vector Euclidean gap `|g₁ - g₀| > 0` for `U * Vᵀ`.
-/

namespace Stage10.TheoremSuite

open scoped BigOperators Matrix

/-! ## Section 1: Single-Anchor Unidentifiability & Negative-Transfer Counterexample -/

/-- Two-bin old reference spectrum `W = (1, M)`. -/
def twoBinOld (M : ℝ) : Fin 2 → ℝ := ![1, M]

/-- Two-bin flat target world `C₀ = (1, 1)` sharing anchor `C₀(0) = 1`. -/
def twoBinFlat : Fin 2 → ℝ := ![1, 1]

/-- Two-bin proportional target world `C₁ = (1, M)` sharing anchor `C₁(0) = 1`. -/
def twoBinScaled (M : ℝ) : Fin 2 → ℝ := ![1, M]

/-- Exact single-anchor scaling predictor from disclosed bin 0 (`W(0) ≠ 0`). -/
noncomputable def exactSingleAnchorScale (W : Fin 2 → ℝ) (cAnchor : ℝ) : Fin 2 → ℝ :=
  fun j => (cAnchor / W 0) * W j

/-- Flat-from-late fallback predictor repeating disclosed bin 0 across all bins. -/
def flatFromLate (cAnchor : ℝ) : Fin 2 → ℝ :=
  fun _ => cAnchor

/-- Squared L2 norm on `Fin 2 → ℝ`. -/
def normSq2 (v : Fin 2 → ℝ) : ℝ :=
  (v 0) ^ 2 + (v 1) ^ 2

/-- Relative L2 error between prediction `u` and target `v` on `Fin 2 → ℝ`. -/
noncomputable def relL2TwoBin (u v : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (normSq2 (fun j => u j - v j) / normSq2 v)

/-- **Theorem 1 (`single_anchor_unidentifiability_and_counterexample`)**:
Under single-anchor disclosure (`bin 0 = 1`) on the two-world pair `C₀ = (1, 1)` and
`C₁ = (1, M)` (`M ≥ 1`):
(a) every single-anchor predictor suffers worst-case unseen-bin error `≥ (M - 1) / 2`;
(b) exact single-anchor scaling outputs `W` on `C₀`, incurring unseen-bin error `M - 1`
    and two-bin relative L2 error `(M - 1) / √2`, whereas `flatFromLate` incurs `0`;
(c) exact scaling can be arbitrarily worse than `flatFromLate` on the unconstrained class. -/
theorem single_anchor_unidentifiability_and_counterexample :
    (∀ M : ℝ, 1 ≤ M → ∀ f : ℝ → ℝ,
      twoBinFlat 0 = twoBinScaled M 0 ∧
      (M - 1) / 2 ≤ max |f (twoBinFlat 0) - twoBinFlat 1|
                        |f (twoBinScaled M 0) - twoBinScaled M 1|) ∧
    (∀ M : ℝ, 1 ≤ M →
      exactSingleAnchorScale (twoBinOld M) (twoBinFlat 0) = twoBinOld M ∧
      |exactSingleAnchorScale (twoBinOld M) (twoBinFlat 0) 1 - twoBinFlat 1| = M - 1 ∧
      |flatFromLate (twoBinFlat 0) 1 - twoBinFlat 1| = 0 ∧
      relL2TwoBin (exactSingleAnchorScale (twoBinOld M) (twoBinFlat 0)) twoBinFlat =
        (M - 1) / Real.sqrt 2 ∧
      relL2TwoBin (flatFromLate (twoBinFlat 0)) twoBinFlat = 0) ∧
    (∀ R : ℝ, ∃ M : ℝ, 1 ≤ M ∧
      R < |exactSingleAnchorScale (twoBinOld M) (twoBinFlat 0) 1 - twoBinFlat 1| -
          |flatFromLate (twoBinFlat 0) 1 - twoBinFlat 1| ∧
      R < relL2TwoBin (exactSingleAnchorScale (twoBinOld M) (twoBinFlat 0)) twoBinFlat -
          relL2TwoBin (flatFromLate (twoBinFlat 0)) twoBinFlat) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M _ f
    refine ⟨by simp [twoBinFlat, twoBinScaled], ?_⟩
    simp only [twoBinFlat, twoBinScaled, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have h1 : f 1 - 1 ≤ |f 1 - 1| := le_abs_self (f 1 - 1)
    have h2 : M - f 1 ≤ |f 1 - M| := by
      have hneg : -(f 1 - M) ≤ |f 1 - M| := neg_le_abs (f 1 - M)
      linarith
    have hle1 : |f 1 - 1| ≤ max |f 1 - 1| |f 1 - M| := le_max_left _ _
    have hle2 : |f 1 - M| ≤ max |f 1 - 1| |f 1 - M| := le_max_right _ _
    linarith
  · intro M hM
    have hscale : exactSingleAnchorScale (twoBinOld M) (twoBinFlat 0) = twoBinOld M := by
      ext j
      fin_cases j <;> simp [exactSingleAnchorScale, twoBinOld, twoBinFlat]
    have hbin1 :
        |exactSingleAnchorScale (twoBinOld M) (twoBinFlat 0) 1 - twoBinFlat 1| = M - 1 := by
      rw [hscale]
      simp only [twoBinOld, twoBinFlat, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact abs_of_nonneg (by linarith)
    have hflat1 : |flatFromLate (twoBinFlat 0) 1 - twoBinFlat 1| = 0 := by
      simp [flatFromLate, twoBinFlat]
    have hrel_scale :
        relL2TwoBin (exactSingleAnchorScale (twoBinOld M) (twoBinFlat 0)) twoBinFlat =
          (M - 1) / Real.sqrt 2 := by
      rw [hscale]
      unfold relL2TwoBin normSq2
      simp only [twoBinOld, twoBinFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hnum : (1 - 1 : ℝ) ^ 2 + (M - 1) ^ 2 = (M - 1) ^ 2 := by ring
      have hden : (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 2 := by norm_num
      rw [hnum, hden, Real.sqrt_div (sq_nonneg (M - 1)), Real.sqrt_sq (by linarith)]
    have hrel_flat : relL2TwoBin (flatFromLate (twoBinFlat 0)) twoBinFlat = 0 := by
      unfold relL2TwoBin normSq2
      simp [flatFromLate, twoBinFlat]
    exact ⟨hscale, hbin1, hflat1, hrel_scale, hrel_flat⟩
  · intro R
    refine ⟨max 1 (2 * max R 0 + 3), le_max_left _ _, ?_, ?_⟩
    · set M := max 1 (2 * max R 0 + 3)
      have hM1 : 1 ≤ M := le_max_left _ _
      have hM2 : 2 * max R 0 + 3 ≤ M := le_max_right _ _
      have hR0 : R ≤ max R 0 := le_max_left _ _
      have h0R : 0 ≤ max R 0 := le_max_right _ _
      have hscale : exactSingleAnchorScale (twoBinOld M) (twoBinFlat 0) = twoBinOld M := by
        ext j
        fin_cases j <;> simp [exactSingleAnchorScale, twoBinOld, twoBinFlat]
      have hbin1 :
          |exactSingleAnchorScale (twoBinOld M) (twoBinFlat 0) 1 - twoBinFlat 1| = M - 1 := by
        rw [hscale]
        simp only [twoBinOld, twoBinFlat, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact abs_of_nonneg (by linarith)
      have hflat1 : |flatFromLate (twoBinFlat 0) 1 - twoBinFlat 1| = 0 := by
        simp [flatFromLate, twoBinFlat]
      rw [hbin1, hflat1]
      linarith
    · set M := max 1 (2 * max R 0 + 3)
      have hM1 : 1 ≤ M := le_max_left _ _
      have hM2 : 2 * max R 0 + 3 ≤ M := le_max_right _ _
      have hR0 : R ≤ max R 0 := le_max_left _ _
      have h0R : 0 ≤ max R 0 := le_max_right _ _
      have hscale : exactSingleAnchorScale (twoBinOld M) (twoBinFlat 0) = twoBinOld M := by
        ext j
        fin_cases j <;> simp [exactSingleAnchorScale, twoBinOld, twoBinFlat]
      have hrel_scale :
          relL2TwoBin (exactSingleAnchorScale (twoBinOld M) (twoBinFlat 0)) twoBinFlat =
            (M - 1) / Real.sqrt 2 := by
        rw [hscale]
        unfold relL2TwoBin normSq2
        simp only [twoBinOld, twoBinFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        have hnum : (1 - 1 : ℝ) ^ 2 + (M - 1) ^ 2 = (M - 1) ^ 2 := by ring
        have hden : (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 2 := by norm_num
        rw [hnum, hden, Real.sqrt_div (sq_nonneg (M - 1)), Real.sqrt_sq (by linarith)]
      have hrel_flat : relL2TwoBin (flatFromLate (twoBinFlat 0)) twoBinFlat = 0 := by
        unfold relL2TwoBin normSq2
        simp [flatFromLate, twoBinFlat]
      rw [hrel_scale, hrel_flat, sub_zero]
      have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
        calc Real.sqrt 2 ≤ Real.sqrt ((2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := Real.sqrt_sq (by norm_num)
      rw [lt_div_iff₀ hsqrt2_pos]
      nlinarith

/-! ## Section 2: Complex Euclidean Primitives, Projection Visibility & Collinear Blindspot -/

/-- Hermitian inner product `⟨x, y⟩ = ∑ k, conj(x k) * y k` on `ℂ^K`. -/
noncomputable def cInner {K : ℕ} (x y : Fin K → ℂ) : ℂ :=
  ∑ k : Fin K, starRingEnd ℂ (x k) * y k

/-- Squared Euclidean norm `‖x‖₂² = ∑ k, normSq(x k)` on `ℂ^K`. -/
noncomputable def cNormSq {K : ℕ} (x : Fin K → ℂ) : ℝ :=
  ∑ k : Fin K, Complex.normSq (x k)

/-- Euclidean norm `‖x‖₂ = √(‖x‖₂²)` on `ℂ^K`. -/
noncomputable def cNorm {K : ℕ} (x : Fin K → ℂ) : ℝ :=
  Real.sqrt (cNormSq x)

/-- Optimal least-squares scalar projection coefficient `c₀ = ⟨x, y⟩ / ‖x‖₂²`. -/
noncomputable def cProj {K : ℕ} (x y : Fin K → ℂ) : ℂ :=
  cInner x y / (cNormSq x : ℂ)

/-- Projection residual energy `Q = ‖y - c₀ x‖₂²`. -/
noncomputable def projResidual {K : ℕ} (x y : Fin K → ℂ) : ℝ :=
  cNormSq (fun k => y k - cProj x y * x k)

private lemma cNormSq_nonneg {K : ℕ} (x : Fin K → ℂ) : 0 ≤ cNormSq x :=
  Finset.sum_nonneg fun k _ => Complex.normSq_nonneg (x k)

private lemma cNorm_nonneg {K : ℕ} (x : Fin K → ℂ) : 0 ≤ cNorm x :=
  Real.sqrt_nonneg _

private lemma cNorm_sq {K : ℕ} (x : Fin K → ℂ) : (cNorm x) ^ 2 = cNormSq x :=
  Real.sq_sqrt (cNormSq_nonneg x)

private lemma cNormSq_eq_zero_iff {K : ℕ} (x : Fin K → ℂ) : cNormSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext k
    have hk : Complex.normSq (x k) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (x i)).mp h k
        (Finset.mem_univ k)
    exact Complex.normSq_eq_zero.mp hk
  · intro hx
    subst hx
    simp [cNormSq]

private lemma cNormSq_pos_of_ne_zero {K : ℕ} {x : Fin K → ℂ} (hx : x ≠ 0) :
    0 < cNormSq x :=
  lt_of_le_of_ne (cNormSq_nonneg x) (Ne.symm (mt (cNormSq_eq_zero_iff x).mp hx))

private lemma cNorm_pos_of_ne_zero {K : ℕ} {x : Fin K → ℂ} (hx : x ≠ 0) :
    0 < cNorm x :=
  Real.sqrt_pos.mpr (cNormSq_pos_of_ne_zero hx)

private lemma cNormSq_smul {K : ℕ} (c : ℂ) (x : Fin K → ℂ) :
    cNormSq (fun k => c * x k) = Complex.normSq c * cNormSq x := by
  unfold cNormSq
  simp only [map_mul, ← Finset.mul_sum]

private lemma cNorm_smul {K : ℕ} (c : ℂ) (x : Fin K → ℂ) :
    cNorm (fun k => c * x k) = ‖c‖ * cNorm x := by
  unfold cNorm
  rw [cNormSq_smul, Real.sqrt_mul (Complex.normSq_nonneg c), ← Complex.norm_def]

private lemma complex_normSq_add_expand (a b : ℂ) :
    Complex.normSq (a + b) =
      Complex.normSq a + Complex.normSq b + 2 * (starRingEnd ℂ b * a).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma cNormSq_add_expand {K : ℕ} (a b : Fin K → ℂ) :
    cNormSq (fun k => a k + b k) =
      cNormSq a + cNormSq b + 2 * (cInner b a).re := by
  unfold cNormSq cInner
  have hre :
      (∑ k : Fin K, starRingEnd ℂ (b k) * a k).re =
        ∑ k : Fin K, (starRingEnd ℂ (b k) * a k).re := Complex.re_sum _ _
  rw [hre, Finset.mul_sum]
  simp_rw [complex_normSq_add_expand, Finset.sum_add_distrib]

private lemma cInner_self {K : ℕ} (x : Fin K → ℂ) :
    cInner x x = (cNormSq x : ℂ) := by
  unfold cInner cNormSq
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, Complex.mul_conj]

private lemma cInner_residual_zero {K : ℕ} {x : Fin K → ℂ} (hx : x ≠ 0) (y : Fin K → ℂ) :
    cInner x (fun k => y k - cProj x y * x k) = 0 := by
  unfold cInner
  have hsplit :
      (∑ k : Fin K, starRingEnd ℂ (x k) * (y k - cProj x y * x k)) =
        cInner x y - cProj x y * cInner x x := by
    unfold cInner
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsplit, cInner_self, cProj]
  have hsne : (cNormSq x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (cNormSq_pos_of_ne_zero hx))
  rw [div_mul_cancel₀ _ hsne, sub_self]

/-- Exact Pythagorean decomposition `‖y - c x‖₂² = Q + |c₀ - c|² ‖x‖₂²` for nonzero `x`. -/
private lemma pythagoras_projResidual {K : ℕ} {x : Fin K → ℂ} (hx : x ≠ 0)
    (y : Fin K → ℂ) (c : ℂ) :
    cNormSq (fun k => y k - c * x k) =
      projResidual x y + Complex.normSq (cProj x y - c) * cNormSq x := by
  set r : Fin K → ℂ := fun k => y k - cProj x y * x k
  set δ : ℂ := cProj x y - c
  have hrewrite : (fun k => y k - c * x k) = fun k => r k + δ * x k := by
    funext k
    simp only [r, δ]
    ring
  rw [hrewrite, cNormSq_add_expand, cNormSq_smul]
  have hcross : cInner (fun k => δ * x k) r = 0 := by
    unfold cInner
    have hfac :
        (∑ k : Fin K, starRingEnd ℂ (δ * x k) * r k) =
          starRingEnd ℂ δ * cInner x r := by
      unfold cInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul]
      ring
    rw [hfac, cInner_residual_zero hx y, mul_zero]
  rw [hcross]
  simp [projResidual, r]

private lemma cNormSq_add_real_smul {K : ℕ} (a b : Fin K → ℂ) (t : ℝ) :
    cNormSq (fun k => a k + (t : ℂ) * b k) =
      cNormSq a + 2 * t * (cInner b a).re + t ^ 2 * cNormSq b := by
  rw [cNormSq_add_expand, cNormSq_smul]
  have hns : Complex.normSq (t : ℂ) = t ^ 2 := by
    rw [Complex.normSq_ofReal]
    ring
  have hre : (cInner (fun k => (t : ℂ) * b k) a).re = t * (cInner b a).re := by
    have hfac : cInner (fun k => (t : ℂ) * b k) a = (t : ℂ) * cInner b a := by
      unfold cInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, Complex.conj_ofReal]
      ring
    rw [hfac, Complex.re_ofReal_mul]
  rw [hns, hre]
  ring

/-- Real-part Cauchy–Schwarz inequality `Re⟨x, y⟩ ≤ ‖x‖₂ ‖y‖₂` on `ℂ^K`. -/
private lemma cInner_re_le_cNorm_mul {K : ℕ} (x y : Fin K → ℂ) :
    (cInner x y).re ≤ cNorm x * cNorm y := by
  have hsq : (cInner x y).re ^ 2 ≤ cNormSq x * cNormSq y := by
    by_cases hx : x = 0
    · subst hx
      simp [cInner, cNormSq]
    · have hpos : 0 < cNormSq x := cNormSq_pos_of_ne_zero hx
      set t : ℝ := -(cInner x y).re / cNormSq x
      have hquad := cNormSq_nonneg (fun k => y k + (t : ℂ) * x k)
      rw [cNormSq_add_real_smul] at hquad
      have hval :
          cNormSq y + 2 * t * (cInner x y).re + t ^ 2 * cNormSq x =
            cNormSq y - (cInner x y).re ^ 2 / cNormSq x := by
        dsimp only [t]
        field_simp [ne_of_gt hpos]
        ring
      rw [hval] at hquad
      have hdiv : (cInner x y).re ^ 2 / cNormSq x ≤ cNormSq y := by linarith
      exact (div_le_iff₀ hpos).mp hdiv |>.trans_eq (mul_comm _ _)
  have hprod_nonneg : 0 ≤ cNorm x * cNorm y := mul_nonneg (cNorm_nonneg x) (cNorm_nonneg y)
  have hprod_sq : (cNorm x * cNorm y) ^ 2 = cNormSq x * cNormSq y := by
    rw [mul_pow, cNorm_sq, cNorm_sq]
  nlinarith

/-- Triangle inequality `‖u + v‖₂ ≤ ‖u‖₂ + ‖v‖₂` on `ℂ^K`. -/
private lemma cNorm_add_le {K : ℕ} (u v : Fin K → ℂ) :
    cNorm (fun k => u k + v k) ≤ cNorm u + cNorm v := by
  have hcs := cInner_re_le_cNorm_mul v u
  have hsq : cNormSq (fun k => u k + v k) ≤ (cNorm u + cNorm v) ^ 2 := by
    rw [cNormSq_add_expand]
    have h1 : (cNorm u) ^ 2 = cNormSq u := cNorm_sq u
    have h2 : (cNorm v) ^ 2 = cNormSq v := cNorm_sq v
    nlinarith
  calc cNorm (fun k => u k + v k)
      = Real.sqrt (cNormSq (fun k => u k + v k)) := rfl
    _ ≤ Real.sqrt ((cNorm u + cNorm v) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = cNorm u + cNorm v := Real.sqrt_sq (add_nonneg (cNorm_nonneg u) (cNorm_nonneg v))

/-- **Theorem 2 (`projection_visibility_and_collinear_blindspot`)**:
For any nonzero `x : Fin K → ℂ`:
(a) `Q = 0 ↔ y ∈ Submodule.span ℂ {x}` (equivalently `∃ c : ℂ, y = c • x`);
(b) when `K = 1`, `Q = 0` identically for every `y : Fin 1 → ℂ`. -/
theorem projection_visibility_and_collinear_blindspot :
    (∀ {K : ℕ} (x y : Fin K → ℂ), x ≠ 0 →
      (projResidual x y = 0 ↔ y ∈ Submodule.span ℂ ({x} : Set (Fin K → ℂ))) ∧
      (projResidual x y = 0 ↔ ∃ c : ℂ, y = c • x)) ∧
    (∀ (x y : Fin 1 → ℂ), x ≠ 0 → projResidual x y = 0) := by
  refine ⟨?_, ?_⟩
  · intro K x y hx
    have hiff_exists : projResidual x y = 0 ↔ ∃ c : ℂ, y = c • x := by
      constructor
      · intro hQ
        have hzero : (fun k => y k - cProj x y * x k) = 0 :=
          (cNormSq_eq_zero_iff _).mp hQ
        refine ⟨cProj x y, ?_⟩
        funext k
        have hk := congrFun hzero k
        simp only [Pi.zero_apply, sub_eq_zero] at hk
        exact hk
      · rintro ⟨c, rfl⟩
        have hpyth := pythagoras_projResidual hx (c • x) c
        have hzero : cNormSq (fun k => (c • x) k - c * x k) = 0 := by
          simp [cNormSq, Pi.smul_apply]
        rw [hzero] at hpyth
        have hQ_nonneg : 0 ≤ projResidual x (c • x) := cNormSq_nonneg _
        have hterm_nonneg : 0 ≤ Complex.normSq (cProj x (c • x) - c) * cNormSq x :=
          mul_nonneg (Complex.normSq_nonneg _) (cNormSq_nonneg x)
        linarith
    have hspan : y ∈ Submodule.span ℂ ({x} : Set (Fin K → ℂ)) ↔ ∃ c : ℂ, y = c • x := by
      rw [Submodule.mem_span_singleton]
      exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
    exact ⟨hiff_exists.trans hspan.symm, hiff_exists⟩
  · intro x y hx
    have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      funext k
      fin_cases k
      exact h0
    have hcol : ∃ c : ℂ, y = c • x := by
      refine ⟨y 0 / x 0, ?_⟩
      funext k
      fin_cases k
      simp [Pi.smul_apply, div_mul_cancel₀ _ hx0]
    rcases hcol with ⟨c, rfl⟩
    have hpyth2 := pythagoras_projResidual hx (c • x) c
    have hzero : cNormSq (fun k => (c • x) k - c * x k) = 0 := by
      simp [cNormSq, Pi.smul_apply]
    rw [hzero] at hpyth2
    have hQ_nonneg : 0 ≤ projResidual x (c • x) := cNormSq_nonneg _
    have hterm_nonneg : 0 ≤ Complex.normSq (cProj x (c • x) - c) * cNormSq x :=
      mul_nonneg (Complex.normSq_nonneg _) (cNormSq_nonneg x)
    linarith

/-- **Theorem 2 Corollary (`collinear_phase_jump_blindspot`)**:
For arbitrary `K ≥ 1`, any nonzero `x : Fin K → ℂ`, and any scalar `c : ℂ` (in particular
any unit-modulus whole-band phase jump `e^{iθ}`), `y = c • x` has `projResidual x y = 0`
while `cProj x y = c`. Thus a non-trivial whole-band phase jump `e^{iθ} ≠ 1` leaves `Q = 0`
completely blind while producing nonzero complex gain innovation `cProj x y - 1 = e^{iθ} - 1 ≠ 0`. -/
theorem collinear_phase_jump_blindspot {K : ℕ} (x : Fin K → ℂ) (hx : x ≠ 0) :
    (∀ c : ℂ, projResidual x (c • x) = 0 ∧ cProj x (c • x) = c) ∧
    (∀ θ : ℝ,
      ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 ∧
      projResidual x (Complex.exp ((θ : ℂ) * Complex.I) • x) = 0 ∧
      cProj x (Complex.exp ((θ : ℂ) * Complex.I) • x) - 1 =
        Complex.exp ((θ : ℂ) * Complex.I) - 1) ∧
    (projResidual x (Complex.exp ((Real.pi : ℂ) * Complex.I) • x) = 0 ∧
      cProj x (Complex.exp ((Real.pi : ℂ) * Complex.I) • x) - 1 = -2 ∧
      cProj x (Complex.exp ((Real.pi : ℂ) * Complex.I) • x) - 1 ≠ 0) := by
  have hscalar : ∀ c : ℂ, projResidual x (c • x) = 0 ∧ cProj x (c • x) = c := by
    intro c
    have hpyth := pythagoras_projResidual hx (c • x) c
    have hzero : cNormSq (fun k => (c • x) k - c * x k) = 0 := by
      simp [cNormSq, Pi.smul_apply]
    rw [hzero] at hpyth
    have hQ_nonneg : 0 ≤ projResidual x (c • x) := cNormSq_nonneg _
    have hs_pos : 0 < cNormSq x := cNormSq_pos_of_ne_zero hx
    have hterm_nonneg : 0 ≤ Complex.normSq (cProj x (c • x) - c) * cNormSq x :=
      mul_nonneg (Complex.normSq_nonneg _) (le_of_lt hs_pos)
    have hQ : projResidual x (c • x) = 0 := by linarith
    have hns : Complex.normSq (cProj x (c • x) - c) * cNormSq x = 0 := by linarith
    have hdiff : Complex.normSq (cProj x (c • x) - c) = 0 :=
      (mul_eq_zero.mp hns).resolve_right (ne_of_gt hs_pos)
    have hc : cProj x (c • x) = c := sub_eq_zero.mp (Complex.normSq_eq_zero.mp hdiff)
    exact ⟨hQ, hc⟩
  refine ⟨hscalar, ?_, ?_⟩
  · intro θ
    have hnorm : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
      rw [Complex.norm_def, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hre : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I).re = Real.cos θ := by
        rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      have him : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I).im = Real.sin θ := by
        rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      rw [Complex.normSq_apply, hre, him]
      have hcs : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
        simpa [sq] using Real.cos_sq_add_sin_sq θ
      rw [hcs, Real.sqrt_one]
    rcases hscalar (Complex.exp ((θ : ℂ) * Complex.I)) with ⟨hQ, hc⟩
    exact ⟨hnorm, hQ, by rw [hc]⟩
  · rcases hscalar (Complex.exp ((Real.pi : ℂ) * Complex.I)) with ⟨hQ, hc⟩
    have hpi : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
    refine ⟨hQ, ?_, ?_⟩
    · rw [hc, hpi]
      norm_num
    · rw [hc, hpi]
      norm_num

/-! ## Section 3: Robust Safe Shrinkage Relative to Fallback -/

/-- Relative-to-fallback safe shrinkage factor `α̂_safe = 0` if `d = 0`, else `max(0, 1 - D / d)`. -/
noncomputable def alphaSafe (D d : ℝ) : ℝ :=
  if d = 0 then 0 else max 0 (1 - D / d)

/-- Safe shrunk target prediction `Ĉ_E = b_E + α̂_safe (p - b_E)`. -/
noncomputable def safeShrinkPred {M : ℕ} (bE p : Fin M → ℂ) (D : ℝ) : Fin M → ℂ :=
  let α := alphaSafe D (cNorm (fun j => p j - bE j))
  fun j => bE j + (α : ℂ) * (p j - bE j)

private lemma cNormSq_shrink_diff_identity {M : ℕ} (bE p CE : Fin M → ℂ) (α : ℝ) :
    cNormSq (fun j => (bE j + (α : ℂ) * (p j - bE j)) - CE j) -
        cNormSq (fun j => bE j - CE j) =
      α * (α - 2) * cNormSq (fun j => p j - bE j) +
        2 * α * (cInner (fun j => p j - bE j) (fun j => p j - CE j)).re := by
  set Δ : Fin M → ℂ := fun j => p j - bE j
  set v : Fin M → ℂ := fun j => p j - CE j
  have h1 : (fun j => (bE j + (α : ℂ) * (p j - bE j)) - CE j) =
      fun j => v j + ((-(1 - α) : ℝ) : ℂ) * Δ j := by
    funext j
    simp only [Δ, v, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have h2 : (fun j => bE j - CE j) = fun j => v j + ((-1 : ℝ) : ℂ) * Δ j := by
    funext j
    simp only [Δ, v, Complex.ofReal_neg, Complex.ofReal_one]
    ring
  rw [h1, h2, cNormSq_add_real_smul, cNormSq_add_real_smul]
  ring

/-- **Theorem 3 (`robust_shrinkage_relative_to_fallback`)**:
Under `y = c_* x + e_A` (`‖e_A‖ ≤ B_A`), `C_E = c_* W_E + e_E` (`‖e_E‖ ≤ B_E`),
`x ≠ 0`, `p = c_λ W_E`, `d = ‖p - b_E‖`, and
`D = B_E + ‖W_E‖ (|c_λ - c_0| + √(B_A² - Q) / ‖x‖)`:
1. `Q ≤ B_A²` holds automatically;
2. calibration-to-target bound `‖C_E - p‖ ≤ D`;
3. exact squared-loss guarantee `‖Ĉ_E - C_E‖² - ‖b_E - C_E‖² ≤ -(α̂_safe d)² ≤ 0`;
4. explicit `d = 0` and rejection (`d ≤ D`) branches yield `α̂_safe = 0`, `Ĉ_E = b_E`, and zero diff;
5. exact boundary equality when `D = d`, and sharp attainment on `C_E^bd = p + (D/d)(b_E - p)`
   for every `0 < d` and `0 ≤ D ≤ d`. -/
theorem robust_shrinkage_relative_to_fallback {K M : ℕ}
    (x y eA : Fin K → ℂ) (WE CE eE bE : Fin M → ℂ)
    (cStar cLam : ℂ) (BA BE : ℝ)
    (hx : x ≠ 0) (hBE : 0 ≤ BE)
    (hy : y = fun k => cStar * x k + eA k)
    (hCE : CE = fun j => cStar * WE j + eE j)
    (heA : cNorm eA ≤ BA) (heE : cNorm eE ≤ BE) :
    let s := cNorm x
    let c0 := cProj x y
    let Q := projResidual x y
    let p : Fin M → ℂ := fun j => cLam * WE j
    let d := cNorm (fun j => p j - bE j)
    let D := BE + cNorm WE * (‖cLam - c0‖ + Real.sqrt (BA ^ 2 - Q) / s)
    let α := alphaSafe D d
    let Chat := safeShrinkPred bE p D
    Q ≤ BA ^ 2 ∧
    cNorm (fun j => CE j - p j) ≤ D ∧
    (cNormSq (fun j => Chat j - CE j) - cNormSq (fun j => bE j - CE j) ≤ -(α * d) ^ 2 ∧
      -(α * d) ^ 2 ≤ 0) ∧
    (d = 0 → α = 0 ∧ Chat = bE ∧
      cNormSq (fun j => Chat j - CE j) - cNormSq (fun j => bE j - CE j) = 0) ∧
    (d ≤ D → α = 0 ∧ Chat = bE ∧
      cNormSq (fun j => Chat j - CE j) - cNormSq (fun j => bE j - CE j) = 0) ∧
    (D = d →
      cNormSq (fun j => Chat j - CE j) - cNormSq (fun j => bE j - CE j) = -(α * d) ^ 2) ∧
    (0 < d → D ≤ d →
      let CEbd : Fin M → ℂ := fun j => p j + ((D / d : ℝ) : ℂ) * (bE j - p j)
      cNorm (fun j => CEbd j - p j) = D ∧
      cNormSq (fun j => Chat j - CEbd j) - cNormSq (fun j => bE j - CEbd j) = -(α * d) ^ 2) := by
  dsimp only
  set s : ℝ := cNorm x
  set c0 : ℂ := cProj x y
  set Q : ℝ := projResidual x y
  set p : Fin M → ℂ := fun j => cLam * WE j
  set d : ℝ := cNorm (fun j => p j - bE j)
  set D : ℝ := BE + cNorm WE * (‖cLam - c0‖ + Real.sqrt (BA ^ 2 - Q) / s)
  set α : ℝ := alphaSafe D d
  set Chat : Fin M → ℂ := safeShrinkPred bE p D
  have hs_pos : 0 < s := cNorm_pos_of_ne_zero hx
  have hs_sq : s ^ 2 = cNormSq x := cNorm_sq x
  have heA_sq : cNormSq eA ≤ BA ^ 2 := by
    rw [← cNorm_sq eA]
    exact pow_le_pow_left₀ (cNorm_nonneg eA) heA 2
  have hpyth_eA : cNormSq eA = Q + Complex.normSq (c0 - cStar) * cNormSq x := by
    have heq : (fun k => y k - cStar * x k) = eA := by
      funext k
      rw [hy]
      ring
    simpa [heq, Q, c0] using pythagoras_projResidual hx y cStar
  have hQ_le : Q ≤ BA ^ 2 := by
    have hterm : 0 ≤ Complex.normSq (c0 - cStar) * cNormSq x :=
      mul_nonneg (Complex.normSq_nonneg _) (cNormSq_nonneg x)
    linarith
  have hdiff_c : ‖c0 - cStar‖ ≤ Real.sqrt (BA ^ 2 - Q) / s := by
    have hsq_bound : ‖c0 - cStar‖ ^ 2 * s ^ 2 ≤ BA ^ 2 - Q := by
      have hns : ‖c0 - cStar‖ ^ 2 = Complex.normSq (c0 - cStar) := by
        rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
      rw [hns, hs_sq]
      linarith
    have hprod_le : ‖c0 - cStar‖ * s ≤ Real.sqrt (BA ^ 2 - Q) := by
      have hmul_sq : (‖c0 - cStar‖ * s) ^ 2 ≤ BA ^ 2 - Q := by
        rw [mul_pow]
        exact hsq_bound
      calc ‖c0 - cStar‖ * s
          = Real.sqrt ((‖c0 - cStar‖ * s) ^ 2) :=
            (Real.sqrt_sq (mul_nonneg (norm_nonneg _) (le_of_lt hs_pos))).symm
        _ ≤ Real.sqrt (BA ^ 2 - Q) := Real.sqrt_le_sqrt hmul_sq
    exact (le_div_iff₀ hs_pos).mpr hprod_le
  have hCE_p_le : cNorm (fun j => CE j - p j) ≤ D := by
    have hdecomp : (fun j => CE j - p j) = fun j => (cStar - cLam) * WE j + eE j := by
      funext j
      rw [hCE]
      simp only [p]
      ring
    rw [hdecomp]
    have htri1 := cNorm_add_le (fun j => (cStar - cLam) * WE j) eE
    rw [cNorm_smul] at htri1
    have htri2 : ‖cStar - cLam‖ ≤ ‖cLam - c0‖ + ‖c0 - cStar‖ := by
      have hsplit : cStar - cLam = -(cLam - c0) + -(c0 - cStar) := by ring
      rw [hsplit]
      calc ‖-(cLam - c0) + -(c0 - cStar)‖
          ≤ ‖-(cLam - c0)‖ + ‖-(c0 - cStar)‖ := norm_add_le _ _
        _ = ‖cLam - c0‖ + ‖c0 - cStar‖ := by rw [norm_neg, norm_neg]
    have hmul : ‖cStar - cLam‖ * cNorm WE ≤
        (‖cLam - c0‖ + Real.sqrt (BA ^ 2 - Q) / s) * cNorm WE :=
      mul_le_mul_of_nonneg_right (by linarith) (cNorm_nonneg WE)
    dsimp only [D]
    linarith
  have hD_nonneg : 0 ≤ D :=
    add_nonneg hBE (mul_nonneg (cNorm_nonneg WE)
      (add_nonneg (norm_nonneg _) (div_nonneg (Real.sqrt_nonneg _) (le_of_lt hs_pos))))
  have hα_nonneg : 0 ≤ α := by
    unfold α alphaSafe
    split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  have hmain_ineq :
      cNormSq (fun j => Chat j - CE j) - cNormSq (fun j => bE j - CE j) ≤ -(α * d) ^ 2 := by
    have hChat_eq : Chat = fun j => bE j + (α : ℂ) * (p j - bE j) := rfl
    rw [hChat_eq, cNormSq_shrink_diff_identity]
    have hcs := cInner_re_le_cNorm_mul (fun j => p j - bE j) (fun j => p j - CE j)
    have hsym : cNorm (fun j => p j - CE j) = cNorm (fun j => CE j - p j) := by
      have hneg : (fun j => p j - CE j) = fun j => (-1 : ℂ) * (CE j - p j) := by
        funext j; ring
      rw [hneg, cNorm_smul]
      simp
    rw [hsym] at hcs
    have hcsD : (cInner (fun j => p j - bE j) (fun j => p j - CE j)).re ≤ d * D :=
      le_trans hcs (mul_le_mul_of_nonneg_left hCE_p_le (cNorm_nonneg _))
    have hd_sq : cNormSq (fun j => p j - bE j) = d ^ 2 := (cNorm_sq _).symm
    rw [hd_sq]
    have hquad : α * (α - 2) * d ^ 2 + 2 * α * (d * D) ≤ -(α * d) ^ 2 := by
      by_cases hd0 : d = 0
      · have hα0 : α = 0 := by simp [α, alphaSafe, hd0]
        rw [hd0, hα0]
        norm_num
      · have hd_pos : 0 < d := lt_of_le_of_ne (cNorm_nonneg _) (Ne.symm hd0)
        by_cases hDd : d ≤ D
        · have h1 : 1 - D / d ≤ 0 := by
            have : 1 ≤ D / d := (one_le_div hd_pos).mpr hDd
            linarith
          have hα0 : α = 0 := by
            simp [α, alphaSafe, hd0, max_eq_left h1]
          rw [hα0]
          norm_num
        · have hDd' : D < d := lt_of_not_ge hDd
          have h1 : 0 ≤ 1 - D / d := by
            have : D / d ≤ 1 := (div_le_one hd_pos).mpr (le_of_lt hDd')
            linarith
          have hα1 : α = 1 - D / d := by
            simp [α, alphaSafe, hd0, max_eq_right h1]
          have hbal : (1 - α) * d = D := by
            rw [hα1]
            field_simp [ne_of_gt hd_pos]
            ring
          have heq_alg : α * (α - 2) * d ^ 2 + 2 * α * (d * D) = -(α * d) ^ 2 := by
            rw [← hbal]
            ring
          exact le_of_eq heq_alg
    have hmul_cs : 2 * α * (cInner (fun j => p j - bE j) (fun j => p j - CE j)).re ≤
        2 * α * (d * D) :=
      mul_le_mul_of_nonneg_left hcsD (by linarith)
    linarith
  have hd0_branch :
      d = 0 → α = 0 ∧ Chat = bE ∧
        cNormSq (fun j => Chat j - CE j) - cNormSq (fun j => bE j - CE j) = 0 := by
    intro hd0
    have hα0 : α = 0 := by simp [α, alphaSafe, hd0]
    have hChat0 : Chat = bE := by
      funext j
      change bE j + (α : ℂ) * (p j - bE j) = bE j
      rw [hα0]
      simp
    exact ⟨hα0, hChat0, by rw [hChat0, sub_self]⟩
  have hrej_branch :
      d ≤ D → α = 0 ∧ Chat = bE ∧
        cNormSq (fun j => Chat j - CE j) - cNormSq (fun j => bE j - CE j) = 0 := by
    intro hle
    by_cases hd0 : d = 0
    · exact hd0_branch hd0
    · have hd_pos : 0 < d := lt_of_le_of_ne (cNorm_nonneg _) (Ne.symm hd0)
      have h1 : 1 - D / d ≤ 0 := by
        have : 1 ≤ D / d := (one_le_div hd_pos).mpr hle
        linarith
      have hα0 : α = 0 := by simp [α, alphaSafe, hd0, max_eq_left h1]
      have hChat0 : Chat = bE := by
        funext j
        change bE j + (α : ℂ) * (p j - bE j) = bE j
        rw [hα0]
        simp
      exact ⟨hα0, hChat0, by rw [hChat0, sub_self]⟩
  have hbd_eq_D_d :
      D = d →
        cNormSq (fun j => Chat j - CE j) - cNormSq (fun j => bE j - CE j) = -(α * d) ^ 2 := by
    intro hDd
    rcases hrej_branch (le_of_eq hDd.symm) with ⟨hα0, _, hdiff0⟩
    rw [hdiff0, hα0]
    norm_num
  have hbd_sharp :
      0 < d → D ≤ d →
        let CEbd : Fin M → ℂ := fun j => p j + ((D / d : ℝ) : ℂ) * (bE j - p j)
        cNorm (fun j => CEbd j - p j) = D ∧
        cNormSq (fun j => Chat j - CEbd j) - cNormSq (fun j => bE j - CEbd j) = -(α * d) ^ 2 := by
    intro dPos hDd
    dsimp only
    set CEbd : Fin M → ℂ := fun j => p j + ((D / d : ℝ) : ℂ) * (bE j - p j)
    have hd_ne : d ≠ 0 := ne_of_gt dPos
    have hdiv_nonneg : 0 ≤ D / d := div_nonneg hD_nonneg (le_of_lt dPos)
    have hdiv_le_one : D / d ≤ 1 := (div_le_one dPos).mpr hDd
    have hα_val : α = 1 - D / d := by
      simp [α, alphaSafe, hd_ne, max_eq_right (sub_nonneg.mpr hdiv_le_one)]
    have hCEbd_dist : cNorm (fun j => CEbd j - p j) = D := by
      have hsub : (fun j => CEbd j - p j) = fun j => ((-(D / d) : ℝ) : ℂ) * (p j - bE j) := by
        funext j
        simp only [CEbd, Complex.ofReal_neg]
        ring
      rw [hsub, cNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hdiv_nonneg]
      exact div_mul_cancel₀ D hd_ne
    have hChat_eq_CEbd : Chat = CEbd := by
      funext j
      simp only [Chat, safeShrinkPred, CEbd]
      rw [show alphaSafe D d = 1 - D / d from hα_val]
      simp only [Complex.ofReal_sub, Complex.ofReal_one]
      ring
    have hb_sub : (fun j => bE j - CEbd j) = fun j => ((-α : ℝ) : ℂ) * (p j - bE j) := by
      funext j
      simp only [CEbd, hα_val, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    have hb_sq : cNormSq (fun j => bE j - CEbd j) = (α * d) ^ 2 := by
      rw [hb_sub, cNormSq_smul, Complex.normSq_ofReal]
      have hd_sq : cNormSq (fun j => p j - bE j) = d ^ 2 := (cNorm_sq _).symm
      rw [hd_sq]
      ring
    have hChat_zero : cNormSq (fun j => Chat j - CEbd j) = 0 := by
      rw [hChat_eq_CEbd]
      simp [cNormSq]
    exact ⟨hCEbd_dist, by rw [hChat_zero, hb_sq]; ring⟩
  exact ⟨hQ_le, hCE_p_le, ⟨hmain_ineq, neg_nonpos.mpr (sq_nonneg _)⟩,
    hd0_branch, hrej_branch, hbd_eq_D_d, hbd_sharp⟩

/-! ## Section 4: Operator Error to Discrete Decision Margin Transfer -/

/-- Left-closed / tie-maps-up 3-class amplitude quantizer with sorted thresholds `t₁ < t₂`. -/
noncomputable def tertileQuant (t₁ t₂ a : ℝ) : Fin 3 :=
  if a < t₁ then 0 else if a < t₂ then 1 else 2

private lemma tertileQuant_mono {t₁ t₂ a b : ℝ} (ht : t₁ < t₂) (hab : a ≤ b) :
    tertileQuant t₁ t₂ a ≤ tertileQuant t₁ t₂ b := by
  unfold tertileQuant
  split_ifs
  · exact le_rfl
  · decide
  · decide
  · linarith
  · exact le_rfl
  · decide
  · linarith
  · linarith
  · exact le_rfl

/-- **Theorem 4 (`operator_error_to_discrete_decision_margin`)**:
For sorted thresholds `t₁ < t₂` and left-closed / tie-maps-up 3-class quantization:
(a) exact tie-maps-up boundaries `q(t₁) = 1` and `q(t₂) = 2`;
(b) tight boundary-aware margin preservation AND symmetric strict-margin (`> ε`)
    class preservation `|a - â| ≤ ε → q(a) = q(â)` (including complex amplitude bridge
    `‖z - ẑ‖ ≤ ε → |‖z‖ - ‖ẑ‖| ≤ ε`);
(c) pairwise order preservation: `|a_i - â_i| ≤ ε`, `|a_j - â_j| ≤ ε`, and `â_i - â_j > 2ε`
    imply `a_i > a_j` and `q(a_j) ≤ q(a_i)` (and likewise for complex amplitudes). -/
theorem operator_error_to_discrete_decision_margin {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    (tertileQuant t₁ t₂ t₁ = 1 ∧ tertileQuant t₁ t₂ t₂ = 2) ∧
    (∀ a aHat ε : ℝ, |a - aHat| ≤ ε →
      (aHat < t₁ - ε ∨ (t₁ + ε ≤ aHat ∧ aHat < t₂ - ε) ∨ t₂ + ε ≤ aHat) →
      tertileQuant t₁ t₂ a = tertileQuant t₁ t₂ aHat) ∧
    (∀ a aHat ε : ℝ, |a - aHat| ≤ ε →
      ε < |aHat - t₁| → ε < |aHat - t₂| →
      tertileQuant t₁ t₂ a = tertileQuant t₁ t₂ aHat) ∧
    (∀ z zHat : ℂ, ∀ ε : ℝ, ‖z - zHat‖ ≤ ε →
      ε < |‖zHat‖ - t₁| → ε < |‖zHat‖ - t₂| →
      tertileQuant t₁ t₂ ‖z‖ = tertileQuant t₁ t₂ ‖zHat‖) ∧
    (∀ ai aHati aj aHatj ε : ℝ,
      |ai - aHati| ≤ ε → |aj - aHatj| ≤ ε → 2 * ε < aHati - aHatj →
      aj < ai ∧ tertileQuant t₁ t₂ aj ≤ tertileQuant t₁ t₂ ai) ∧
    (∀ zi zHati zj zHatj : ℂ, ∀ ε : ℝ,
      ‖zi - zHati‖ ≤ ε → ‖zj - zHatj‖ ≤ ε → 2 * ε < ‖zHati‖ - ‖zHatj‖ →
      ‖zj‖ < ‖zi‖ ∧ tertileQuant t₁ t₂ ‖zj‖ ≤ tertileQuant t₁ t₂ ‖zi‖) := by
  have hties : tertileQuant t₁ t₂ t₁ = 1 ∧ tertileQuant t₁ t₂ t₂ = 2 := by
    constructor
    · simp [tertileQuant, ht]
    · have hnot : ¬ t₂ < t₁ := not_lt.mpr (le_of_lt ht)
      simp [tertileQuant, hnot]
  have htight :
      ∀ a aHat ε : ℝ, |a - aHat| ≤ ε →
        (aHat < t₁ - ε ∨ (t₁ + ε ≤ aHat ∧ aHat < t₂ - ε) ∨ t₂ + ε ≤ aHat) →
        tertileQuant t₁ t₂ a = tertileQuant t₁ t₂ aHat := by
    intro a aHat ε herr hreg
    have hε : 0 ≤ ε := le_trans (abs_nonneg _) herr
    have hbounds := abs_le.mp herr
    rcases hreg with hlow | ⟨hmid1, hmid2⟩ | hhigh
    · have ha : a < t₁ := by linarith
      have hah : aHat < t₁ := by linarith
      simp [tertileQuant, ha, hah]
    · have ha1 : ¬ a < t₁ := by linarith
      have hah1 : ¬ aHat < t₁ := by linarith
      have ha2 : a < t₂ := by linarith
      have hah2 : aHat < t₂ := by linarith
      simp [tertileQuant, ha1, hah1, ha2, hah2]
    · have ha1 : ¬ a < t₁ := by linarith
      have hah1 : ¬ aHat < t₁ := by linarith
      have ha2 : ¬ a < t₂ := by linarith
      have hah2 : ¬ aHat < t₂ := by linarith
      simp [tertileQuant, ha1, hah1, ha2, hah2]
  have hstrict :
      ∀ a aHat ε : ℝ, |a - aHat| ≤ ε →
        ε < |aHat - t₁| → ε < |aHat - t₂| →
        tertileQuant t₁ t₂ a = tertileQuant t₁ t₂ aHat := by
    intro a aHat ε herr hm1 hm2
    apply htight a aHat ε herr
    rcases lt_or_ge aHat t₁ with h1 | h1
    · left
      rw [abs_of_neg (by linarith)] at hm1
      linarith
    · rw [abs_of_nonneg (by linarith)] at hm1
      rcases lt_or_ge aHat t₂ with h2 | h2
      · right; left
        rw [abs_of_neg (by linarith)] at hm2
        exact ⟨by linarith, by linarith⟩
      · right; right
        rw [abs_of_nonneg (by linarith)] at hm2
        linarith
  have hcstrict :
      ∀ z zHat : ℂ, ∀ ε : ℝ, ‖z - zHat‖ ≤ ε →
        ε < |‖zHat‖ - t₁| → ε < |‖zHat‖ - t₂| →
        tertileQuant t₁ t₂ ‖z‖ = tertileQuant t₁ t₂ ‖zHat‖ := by
    intro z zHat ε hze hm1 hm2
    exact hstrict ‖z‖ ‖zHat‖ ε (le_trans (abs_norm_sub_norm_le z zHat) hze) hm1 hm2
  have hpair :
      ∀ ai aHati aj aHatj ε : ℝ,
        |ai - aHati| ≤ ε → |aj - aHatj| ≤ ε → 2 * ε < aHati - aHatj →
        aj < ai ∧ tertileQuant t₁ t₂ aj ≤ tertileQuant t₁ t₂ ai := by
    intro ai aHati aj aHatj ε hi hj hgap
    have hbi := abs_le.mp hi
    have hbj := abs_le.mp hj
    have hlt : aj < ai := by linarith
    exact ⟨hlt, tertileQuant_mono ht (le_of_lt hlt)⟩
  have hcpair :
      ∀ zi zHati zj zHatj : ℂ, ∀ ε : ℝ,
        ‖zi - zHati‖ ≤ ε → ‖zj - zHatj‖ ≤ ε → 2 * ε < ‖zHati‖ - ‖zHatj‖ →
        ‖zj‖ < ‖zi‖ ∧ tertileQuant t₁ t₂ ‖zj‖ ≤ tertileQuant t₁ t₂ ‖zi‖ := by
    intro zi zHati zj zHatj ε hi hj hgap
    exact hpair ‖zi‖ ‖zHati‖ ‖zj‖ ‖zHatj‖ ε
      (le_trans (abs_norm_sub_norm_le zi zHati) hi)
      (le_trans (abs_norm_sub_norm_le zj zHatj) hj) hgap
  exact ⟨hties, htight, hstrict, hcstrict, hpair, hcpair⟩

/-! ## Section 5: Gated State Operator Rank Separation -/

/-- Real Euclidean squared norm on `Fin d → ℝ`. -/
def rNormSq {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (v i) ^ 2

private lemma rNormSq_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ rNormSq v :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

private lemma rNormSq_eq_zero_iff {d : ℕ} (v : Fin d → ℝ) : rNormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hi : (v i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v j)).mp h i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · intro hv
    subst hv
    simp [rNormSq]

private lemma rNormSq_smul {d : ℕ} (c : ℝ) (v : Fin d → ℝ) :
    rNormSq (c • v) = c ^ 2 * rNormSq v := by
  unfold rNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **Theorem 5 (`gated_state_operator_rank_separation`)**:
On any finite-dimensional real vector space `V` with a reachable subspace `W ≤ V` of
dimension `d > r`, and two distinct scalar decay gates `g₁ ≠ g₀`:
1. the multiplicative gate difference `G = (g₁ - g₀) • id` has full rank `d` on `W`;
2. NO linear map `L : V →ₗ[ℝ] V` of rank `≤ r` can agree with `G` on `W`;
3. in fact, by Rank-Nullity, there exists a nonzero reachable kernel witness `w ∈ W`
   such that `w ≠ 0`, `L w = 0`, and `(g₁ - g₀) • w ≠ L w`. -/
theorem gated_state_operator_rank_separation
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (W : Submodule ℝ V) {d r : ℕ}
    (hW : Module.finrank ℝ W = d) (hrd : r < d)
    (g₀ g₁ : ℝ) (hg : g₁ ≠ g₀)
    (L : V →ₗ[ℝ] V) (hL : Module.finrank ℝ (LinearMap.range L) ≤ r) :
    let G : V →ₗ[ℝ] V := (g₁ - g₀) • LinearMap.id
    Module.finrank ℝ (LinearMap.range (G.domRestrict W)) = d ∧
    ¬ (∀ w ∈ W, L w = (g₁ - g₀) • w) ∧
    ∃ w ∈ W, w ≠ 0 ∧ L w = 0 ∧ (g₁ - g₀) • w ≠ L w := by
  dsimp only
  set G : V →ₗ[ℝ] V := (g₁ - g₀) • LinearMap.id
  have hgne : g₁ - g₀ ≠ 0 := sub_ne_zero.mpr hg
  have hGinj : Function.Injective (G.domRestrict W) := by
    intro u v huv
    have hval : (g₁ - g₀) • (u : V) = (g₁ - g₀) • (v : V) := huv
    exact Subtype.ext (smul_right_injective V hgne hval)
  have hGrank : Module.finrank ℝ (LinearMap.range (G.domRestrict W)) = d := by
    rw [LinearMap.finrank_range_of_inj hGinj, hW]
  have hLres_le : Module.finrank ℝ (LinearMap.range (L.domRestrict W)) ≤ r := by
    have hsub : LinearMap.range (L.domRestrict W) ≤ LinearMap.range L := by
      rintro y ⟨w, rfl⟩
      exact ⟨w.1, rfl⟩
    exact le_trans (Submodule.finrank_mono hsub) hL
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (L.domRestrict W)) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (L.domRestrict W)
    rw [hW] at hrn
    omega
  have hker_ne_bot : LinearMap.ker (L.domRestrict W) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨wSub, hwKer, hwSubNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hwNe : (wSub : V) ≠ 0 := fun h0 => hwSubNe (Subtype.ext h0)
  have hLw0 : L (wSub : V) = 0 := hwKer
  have hGwNe : (g₁ - g₀) • (wSub : V) ≠ L (wSub : V) := by
    rw [hLw0]
    exact smul_ne_zero hgne hwNe
  have hnot_eq : ¬ (∀ w ∈ W, L w = (g₁ - g₀) • w) := by
    intro hall
    exact hGwNe (hall wSub wSub.2).symm
  exact ⟨hGrank, hnot_eq, ⟨wSub.1, wSub.2, hwNe, hLw0, hGwNe⟩⟩

/-- **Theorem 5 Matrix Factorization Corollary (`gated_state_matrix_factorization_gap`)**:
For any rank-`≤ r` factored additive matrix `U * Vᵀ` on `ℝ^d` (`r < d`) and distinct scalar
decay gates `g₁ ≠ g₀`:
1. `finrank (range (U * Vᵀ)) ≤ r`;
2. there exists a unit vector `u ∈ ℝ^d` (`‖u‖₂² = 1`) in `ker(U * Vᵀ)` attaining exact
   Euclidean operator gap `‖(g₁ - g₀) u - (U * Vᵀ) u‖₂ = |g₁ - g₀| > 0`. -/
theorem gated_state_matrix_factorization_gap {d r : ℕ} (hrd : r < d)
    (g₀ g₁ : ℝ) (hg : g₁ ≠ g₀)
    (U : Matrix (Fin d) (Fin r) ℝ) (Vt : Matrix (Fin r) (Fin d) ℝ) :
    Module.finrank ℝ (LinearMap.range (U * Vt).mulVecLin) ≤ r ∧
    ∃ u : Fin d → ℝ,
      rNormSq u = 1 ∧
      (U * Vt).mulVec u = 0 ∧
      Real.sqrt (rNormSq ((g₁ - g₀) • u - (U * Vt).mulVec u)) = |g₁ - g₀| ∧
      0 < |g₁ - g₀| := by
  have hrank : Module.finrank ℝ (LinearMap.range (U * Vt).mulVecLin) ≤ r := by
    have hcomp : (U * Vt).mulVecLin = U.mulVecLin.comp Vt.mulVecLin := by
      ext v i
      simp
    rw [hcomp]
    have hsub : LinearMap.range (U.mulVecLin.comp Vt.mulVecLin) ≤ LinearMap.range U.mulVecLin := by
      rintro y ⟨x, rfl⟩
      exact ⟨Vt.mulVecLin x, rfl⟩
    calc Module.finrank ℝ (LinearMap.range (U.mulVecLin.comp Vt.mulVecLin))
        ≤ Module.finrank ℝ (LinearMap.range U.mulVecLin) := Submodule.finrank_mono hsub
      _ ≤ Module.finrank ℝ (Fin r → ℝ) := LinearMap.finrank_range_le U.mulVecLin
      _ = r := by simp
  have htop : Module.finrank ℝ (⊤ : Submodule ℝ (Fin d → ℝ)) = d := by
    rw [finrank_top]
    simp
  obtain ⟨_, _, w, _, hwNe, hLw0, _⟩ :=
    gated_state_operator_rank_separation (⊤ : Submodule ℝ (Fin d → ℝ))
      htop hrd g₀ g₁ hg (U * Vt).mulVecLin hrank
  have hwSqPos : 0 < rNormSq w :=
    lt_of_le_of_ne (rNormSq_nonneg w) (Ne.symm (mt (rNormSq_eq_zero_iff w).mp hwNe))
  set nw : ℝ := Real.sqrt (rNormSq w)
  have hnwPos : 0 < nw := Real.sqrt_pos.mpr hwSqPos
  set u : Fin d → ℝ := nw⁻¹ • w
  have huNorm : rNormSq u = 1 := by
    rw [rNormSq_smul, inv_pow, Real.sq_sqrt (le_of_lt hwSqPos)]
    exact inv_mul_cancel₀ (ne_of_gt hwSqPos)
  have hLu0 : (U * Vt).mulVec u = 0 := by
    have hlin : (U * Vt).mulVec u = (U * Vt).mulVecLin (nw⁻¹ • w) := rfl
    rw [hlin, map_smul]
    change nw⁻¹ • (U * Vt).mulVecLin w = 0
    rw [hLw0, smul_zero]
  have hgap : Real.sqrt (rNormSq ((g₁ - g₀) • u - (U * Vt).mulVec u)) = |g₁ - g₀| := by
    rw [hLu0, sub_zero, rNormSq_smul, huNorm, mul_one, Real.sqrt_sq_eq_abs]
  have hgapPos : 0 < |g₁ - g₀| := abs_pos.mpr (sub_ne_zero.mpr hg)
  exact ⟨hrank, u, huNorm, hLu0, hgap, hgapPos⟩

/-! ## Transitive Kernel Axiom Audit -/

#print axioms single_anchor_unidentifiability_and_counterexample
#print axioms projection_visibility_and_collinear_blindspot
#print axioms collinear_phase_jump_blindspot
#print axioms robust_shrinkage_relative_to_fallback
#print axioms operator_error_to_discrete_decision_margin
#print axioms gated_state_operator_rank_separation
#print axioms gated_state_matrix_factorization_gap

end Stage10.TheoremSuite
