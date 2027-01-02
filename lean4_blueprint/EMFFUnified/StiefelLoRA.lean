/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Wave 3 Stiefel / Unitary Cayley LoRA & Attention Bilinear Geometry (`EMFFUnified/StiefelLoRA.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib4 formalization aligned 1:1 with GUT-09 Wave 3
(`modules/GUT_09_W3_attention_stiefel_lora_and_lean.md`,
`certificates/check_gut09_w3_attention_stiefel_lora.py`):
1. Exact `2 × 2` skew-symmetric Cayley transform `Q(ω) = (I₂ - S(ω))⁻¹ (I₂ + S(ω))`:
   invertibility for all `ω : ℝ`, exact orthogonality `Q(ω)ᵀ Q(ω) = I₂`, unit determinant,
   exact preservation of Stiefel frames `Wᵀ W = I` (zero Gram error), exact global second-order
   curvature identity `‖Q(ω) - (I₂ + 2 S(ω))‖_F² = (ω² / (1 + ω²)) ‖2 S(ω)‖_F²`, exact contrast
   with Euclidean tangent-step Gram drift `32 ω⁴ > 0`, and complex `U(1)` Cayley unitarity.
2. Exact symbolic `PrefixLatchedConditionalLoRALinear` text-branch zero-perturbation invariance
   (`gIq = false → text_branch_drift = 0` identically for arbitrary EM-branch LoRA factors;
   honoring Museum M-014 by framing runtime BF16 byte equality as a separate empirical check).
3. Exact `2 × 2` Attention Bilinear `W_Qᵀ W_K` Bottleneck & `θ₀`-Anchored Rank-2 Escape:
   - Tied-QK (`ΔW_Q = ΔW_K = u vᵀ`) around ANY baseline `W₀` obeys
     `det((W₀ + u vᵀ)ᵀ (W₀ + u vᵀ) - W₀ᵀ W₀) = -(w₁ v₂ - w₂ v₁)² ≤ 0`;
   - Cold-start untied rank-1 (`W_{Q,0} = W_{K,0} = 0`) obeys `symDet(ΔW_Qᵀ ΔW_K) ≤ 0`;
   - Anchored full-rank untied rank-1 pair around `(I₂, I₂)` escapes with exact rank-2
     `ΔM = ε I₂` and identically zero bilinear cross-curvature `ΔW_Qᵀ ΔW_K = 0`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero `opaque`, and zero custom axioms.
-/

@[expose] public section

namespace EMFFUnified.StiefelLoRA

open scoped BigOperators

/-! ## Section 1: `2 × 2` Matrix Primitives & Exact Stiefel / Unitary Cayley Retraction -/

section CayleyStiefel

/-- Explicit `2 × 2` real matrix record for zero-overhead algebraic certification. -/
structure M2 where
  /-- `(1, 1)` entry. -/
  a11 : ℝ
  /-- `(1, 2)` entry. -/
  a12 : ℝ
  /-- `(2, 1)` entry. -/
  a21 : ℝ
  /-- `(2, 2)` entry. -/
  a22 : ℝ

/-- `2 × 2` identity matrix `I₂`. -/
def id2 : M2 := ⟨1, 0, 0, 1⟩

/-- `2 × 2` zero matrix `0`. -/
def zero2 : M2 := ⟨0, 0, 0, 0⟩

/-- `2 × 2` transpose `Aᵀ`. -/
def trans2 (A : M2) : M2 := ⟨A.a11, A.a21, A.a12, A.a22⟩

/-- `2 × 2` matrix addition `A + B`. -/
def add2 (A B : M2) : M2 :=
  ⟨A.a11 + B.a11, A.a12 + B.a12, A.a21 + B.a21, A.a22 + B.a22⟩

/-- `2 × 2` matrix subtraction `A - B`. -/
def sub2 (A B : M2) : M2 :=
  ⟨A.a11 - B.a11, A.a12 - B.a12, A.a21 - B.a21, A.a22 - B.a22⟩

/-- `2 × 2` matrix multiplication `A * B`. -/
def mul2 (A B : M2) : M2 :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21,
   A.a11 * B.a12 + A.a12 * B.a22,
   A.a21 * B.a11 + A.a22 * B.a21,
   A.a21 * B.a12 + A.a22 * B.a22⟩

/-- `2 × 2` scalar multiplication `c • A`. -/
def smul2 (c : ℝ) (A : M2) : M2 :=
  ⟨c * A.a11, c * A.a12, c * A.a21, c * A.a22⟩

/-- `2 × 2` squared Frobenius norm `‖A‖_F²`. -/
def frobSqM2 (A : M2) : ℝ :=
  A.a11 ^ 2 + A.a12 ^ 2 + A.a21 ^ 2 + A.a22 ^ 2

/-- `2 × 2` determinant `det(A)`. -/
def detM2 (A : M2) : ℝ :=
  A.a11 * A.a22 - A.a12 * A.a21

/-- `2 × 2` symmetric-part determinant `det((A + Aᵀ) / 2)`. -/
noncomputable def symDetM2 (A : M2) : ℝ :=
  A.a11 * A.a22 - ((A.a12 + A.a21) / 2) ^ 2

/-- General rank-`≤ 1` matrix `u vᵀ` on `M2`. -/
def rank1M2 (u1 u2 v1 v2 : ℝ) : M2 :=
  ⟨u1 * v1, u1 * v2, u2 * v1, u2 * v2⟩

/-- Skew-symmetric `2 × 2` Lie-algebra generator `S(ω) = [[0, -ω], [ω, 0]] ∈ so(2)`. -/
def skew2 (ω : ℝ) : M2 :=
  ⟨0, -ω, ω, 0⟩

/-- Exact Cayley retraction `Q(ω) = (I₂ - S(ω))⁻¹ (I₂ + S(ω)) ∈ SO(2)` for any `ω : ℝ`. -/
noncomputable def cayley2 (ω : ℝ) : M2 :=
  ⟨(1 - ω ^ 2) / (1 + ω ^ 2),
   (-2 * ω) / (1 + ω ^ 2),
   (2 * ω) / (1 + ω ^ 2),
   (1 - ω ^ 2) / (1 + ω ^ 2)⟩

/-- Denominator `1 + ω²` is strictly positive for every `ω : ℝ`. -/
lemma one_add_sq_pos (ω : ℝ) : 0 < 1 + ω ^ 2 := by
  nlinarith [sq_nonneg ω]

/-- **Exact Cayley Matrix Equation (`cayley2_solves_cayley_equation`)**:
For every `ω : ℝ`, `(I₂ - S(ω)) Q(ω) = I₂ + S(ω)` and `Q(ω) (I₂ - S(ω)) = I₂ + S(ω)`
unconditionally (zero small-step singularity). -/
theorem cayley2_solves_cayley_equation (ω : ℝ) :
    mul2 (sub2 id2 (skew2 ω)) (cayley2 ω) = add2 id2 (skew2 ω) ∧
    mul2 (cayley2 ω) (sub2 id2 (skew2 ω)) = add2 id2 (skew2 ω) := by
  have hden : 1 + ω ^ 2 ≠ 0 := (one_add_sq_pos ω).ne'
  dsimp only [mul2, sub2, add2, id2, skew2, cayley2]
  refine ⟨?_, ?_⟩
  · congr 1 <;> (field_simp [hden] <;> ring)
  · congr 1 <;> (field_simp [hden] <;> ring)

/-- **Theorem W3-1 Core (`cayley2_exact_orthogonality`)**:
For every `ω : ℝ`, the Cayley retraction `Q(ω)` satisfies exact orthogonality
`Q(ω)ᵀ Q(ω) = I₂`, `Q(ω) Q(ω)ᵀ = I₂`, and `det(Q(ω)) = 1` (zero Stiefel Gram drift!). -/
theorem cayley2_exact_orthogonality (ω : ℝ) :
    mul2 (trans2 (cayley2 ω)) (cayley2 ω) = id2 ∧
    mul2 (cayley2 ω) (trans2 (cayley2 ω)) = id2 ∧
    detM2 (cayley2 ω) = 1 := by
  have hden : 1 + ω ^ 2 ≠ 0 := (one_add_sq_pos ω).ne'
  dsimp only [mul2, trans2, cayley2, id2, detM2]
  refine ⟨?_, ?_, ?_⟩
  · congr 1 <;> (field_simp [hden] <;> ring)
  · congr 1 <;> (field_simp [hden] <;> ring)
  · field_simp [hden] <;> ring

/-- Left identity law `I₂ W = W` on `M2`. -/
lemma mul2_id_left (W : M2) : mul2 id2 W = W := by
  cases W
  unfold mul2 id2
  congr 1 <;> ring

/-- Associative Gram-matrix pullback `(Q W)ᵀ (Q W) = Wᵀ (Qᵀ Q) W` on `M2`. -/
lemma mul2_trans_mul (Q W : M2) :
    mul2 (trans2 (mul2 Q W)) (mul2 Q W) =
      mul2 (trans2 W) (mul2 (mul2 (trans2 Q) Q) W) := by
  unfold mul2 trans2
  congr 1 <;> ring

/-- **Stiefel Frame Invariance (`cayley2_preserves_stiefel_frame`)**:
For every orthogonal `2 × 2` frame `W` (`Wᵀ W = I₂`) and every unit vector `(w₁, w₂) ∈ St(2, 1)`
(`w₁² + w₂² = 1`), the Cayley update `Q(ω) W` preserves `Wᵀ W = I₂` and `‖Q(ω) w‖₂² = 1`
identically (exact zero Gram drift). -/
theorem cayley2_preserves_stiefel_frame (ω : ℝ) (W : M2)
    (hW : mul2 (trans2 W) W = id2) (w1 w2 : ℝ) (hw : w1 ^ 2 + w2 ^ 2 = 1) :
    mul2 (trans2 (mul2 (cayley2 ω) W)) (mul2 (cayley2 ω) W) = id2 ∧
    ((cayley2 ω).a11 * w1 + (cayley2 ω).a12 * w2) ^ 2 +
      ((cayley2 ω).a21 * w1 + (cayley2 ω).a22 * w2) ^ 2 = 1 := by
  have hden : 1 + ω ^ 2 ≠ 0 := (one_add_sq_pos ω).ne'
  refine ⟨?_, ?_⟩
  · rw [mul2_trans_mul, (cayley2_exact_orthogonality ω).1, mul2_id_left, hW]
  · rw [← hw]
    dsimp only [cayley2]
    field_simp [hden] <;> ring

/-- **Theorem W3-1 Exact Global Curvature Bound (`cayley2_exact_curvature_residual_bound`)**:
Let `Δ = 2 S(ω)` be the tangent step at `I₂` (`‖Δ‖_F² = 8 ω²`) and
`E_Cay = Q(ω) - (I₂ + Δ)` be the Cayley retraction curvature residual. Then unconditionally:
1. Exact identity: `‖E_Cay‖_F² = (ω² / (1 + ω²)) * ‖Δ‖_F² = 8 ω⁴ / (1 + ω²)`;
2. Global quadratic upper bound: `‖E_Cay‖_F² ≤ ω² * ‖Δ‖_F² = (1 / 8) ‖Δ‖_F⁴`
   (matching `‖E_Cay‖_F ≤ (1 / 2) ‖Δ‖₂ ‖Δ‖_F` with sharp constant `1 / 2`). -/
theorem cayley2_exact_curvature_residual_bound (ω : ℝ) :
    let Δ : M2 := smul2 2 (skew2 ω)
    let eCay : M2 := sub2 (cayley2 ω) (add2 id2 Δ)
    frobSqM2 Δ = 8 * ω ^ 2 ∧
    frobSqM2 eCay = (ω ^ 2 / (1 + ω ^ 2)) * frobSqM2 Δ ∧
    frobSqM2 eCay ≤ ω ^ 2 * frobSqM2 Δ := by
  dsimp only
  have hpos : 0 < 1 + ω ^ 2 := one_add_sq_pos ω
  have hden : 1 + ω ^ 2 ≠ 0 := hpos.ne'
  have hDelta : frobSqM2 (smul2 2 (skew2 ω)) = 8 * ω ^ 2 := by
    unfold frobSqM2 smul2 skew2; ring
  have hExact :
      frobSqM2 (sub2 (cayley2 ω) (add2 id2 (smul2 2 (skew2 ω)))) =
        (ω ^ 2 / (1 + ω ^ 2)) * frobSqM2 (smul2 2 (skew2 ω)) := by
    rw [hDelta]
    dsimp only [frobSqM2, sub2, add2, smul2, cayley2, id2, skew2]
    field_simp [hden] <;> ring
  refine ⟨hDelta, hExact, ?_⟩
  rw [hExact, hDelta]
  have hfrac : ω ^ 2 / (1 + ω ^ 2) ≤ ω ^ 2 := by
    rw [div_le_iff₀ hpos]
    have hring : ω ^ 2 * (1 + ω ^ 2) - ω ^ 2 = (ω ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg (ω ^ 2)]
  have hnn : 0 ≤ 8 * ω ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_right hfrac hnn

/-- **Contrast: Euclidean Tangent-Step Gram Drift (`euclidean_tangent_step_gram_drift`)**:
Unlike the Cayley retraction (exact zero Gram drift), a Euclidean LoRA tangent update
`W_Euc = I₂ + 2 S(ω)` incurs exact Gram error `W_Eucᵀ W_Euc - I₂ = 4 ω² I₂`, with squared
Frobenius Gram violation `32 ω⁴ > 0` for every `ω ≠ 0`. -/
theorem euclidean_tangent_step_gram_drift (ω : ℝ) :
    let wEuc : M2 := add2 id2 (smul2 2 (skew2 ω))
    let gramErr : M2 := sub2 (mul2 (trans2 wEuc) wEuc) id2
    gramErr = smul2 (4 * ω ^ 2) id2 ∧
    frobSqM2 gramErr = 32 * ω ^ 4 ∧
    (ω ≠ 0 → 0 < frobSqM2 gramErr) := by
  dsimp only
  have hEq :
      sub2 (mul2 (trans2 (add2 id2 (smul2 2 (skew2 ω)))) (add2 id2 (smul2 2 (skew2 ω)))) id2 =
        smul2 (4 * ω ^ 2) id2 := by
    unfold sub2 mul2 trans2 add2 smul2 id2 skew2
    congr 1 <;> ring
  have hNorm :
      frobSqM2
        (sub2 (mul2 (trans2 (add2 id2 (smul2 2 (skew2 ω)))) (add2 id2 (smul2 2 (skew2 ω)))) id2) =
          32 * ω ^ 4 := by
    rw [hEq]
    unfold frobSqM2 smul2 id2
    ring
  refine ⟨hEq, hNorm, ?_⟩
  intro hne
  rw [hNorm]
  have hpos : 0 < ω ^ 2 := sq_pos_of_ne_zero hne
  have hpow : 32 * ω ^ 4 = 32 * (ω ^ 2) ^ 2 := by ring
  rw [hpow]
  positivity

/-- **Complex `U(1)` Cayley Unitarity (`complex_cayley1_unitary`)**:
The scalar complex Cayley map `(1 + i ω) / (1 - i ω) = (1 - ω²)/(1 + ω²) + i (2 ω)/(1 + ω²)`
lies identically on the unit circle `U(1)` for every `ω : ℝ`. -/
theorem complex_cayley1_unitary (ω : ℝ) :
    ((1 - ω ^ 2) / (1 + ω ^ 2)) ^ 2 + ((2 * ω) / (1 + ω ^ 2)) ^ 2 = 1 := by
  have hden : 1 + ω ^ 2 ≠ 0 := (one_add_sq_pos ω).ne'
  field_simp [hden] <;> ring

end CayleyStiefel

/-! ## Section 2: Exact Prefix-Latched Zero-Perturbation Gate Invariance (`Gate E` Symbolic Core) -/

section PrefixLatchedGate

/-- Matrix-vector product on finite indices `Fin m → Fin n → ℝ`. -/
def matVecFin {m n : ℕ} (M : Fin m → Fin n → ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun i => ∑ j : Fin n, M i j * x j

/-- Matrix-matrix product `B * A` on finite indices. -/
def matMulFin {dOut r dIn : ℕ} (B : Fin dOut → Fin r → ℝ) (A : Fin r → Fin dIn → ℝ) :
    Fin dOut → Fin dIn → ℝ :=
  fun i k => ∑ j : Fin r, B i j * A j k

/-- Symbolic `PrefixLatchedConditionalLoRALinear` forward map:
when `iqPresent = false` (pure text branch), returns `W_base h` directly (zero arithmetic on
the EM LoRA branch); when `iqPresent = true`, adds `alpha * (B A) h`. -/
def prefixLatchedForward {dOut r dIn : ℕ}
    (iqPresent : Bool) (alpha : ℝ)
    (Wbase : Fin dOut → Fin dIn → ℝ)
    (B : Fin dOut → Fin r → ℝ)
    (A : Fin r → Fin dIn → ℝ)
    (h : Fin dIn → ℝ) : Fin dOut → ℝ :=
  if iqPresent then
    fun i => matVecFin Wbase h i + alpha * matVecFin (matMulFin B A) h i
  else
    matVecFin Wbase h

/-- Additive-gate equivalent form `W_base h + (if iqPresent then alpha else 0) * (B A) h`. -/
def prefixLatchedAdditive {dOut r dIn : ℕ}
    (iqPresent : Bool) (alpha : ℝ)
    (Wbase : Fin dOut → Fin dIn → ℝ)
    (B : Fin dOut → Fin r → ℝ)
    (A : Fin r → Fin dIn → ℝ)
    (h : Fin dIn → ℝ) : Fin dOut → ℝ :=
  fun i =>
    matVecFin Wbase h i +
      (if iqPresent then alpha else 0) * matVecFin (matMulFin B A) h i

/-- **Exact Symbolic Text-Branch Zero-Perturbation Theorem (`prefix_latched_text_branch_zero_drift`)**:
For arbitrary host weights `Wbase`, arbitrary LoRA adapters `(B₁, A₁)` and `(B₂, A₂)` of any
rank `r` and any norm, and arbitrary text hidden state `h`, setting `iqPresent = false` gives
identically zero text-branch drift (both pointwise and in squared `ℓ₂` norm), establishing
structured non-leakage `m_NL^{unstruct} = 0`. *(Per Museum M-014, runtime BF16 byte equality
`Gate E` remains additionally verified post-reload empirically.)* -/
theorem prefix_latched_text_branch_zero_drift {dOut r dIn : ℕ}
    (alpha1 alpha2 : ℝ)
    (Wbase : Fin dOut → Fin dIn → ℝ)
    (B1 B2 : Fin dOut → Fin r → ℝ)
    (A1 A2 : Fin r → Fin dIn → ℝ)
    (h : Fin dIn → ℝ) :
    prefixLatchedForward false alpha1 Wbase B1 A1 h =
      prefixLatchedForward false alpha2 Wbase B2 A2 h ∧
    prefixLatchedAdditive false alpha1 Wbase B1 A1 h =
      prefixLatchedForward false alpha2 Wbase B2 A2 h ∧
    (∑ i : Fin dOut,
      (prefixLatchedForward false alpha1 Wbase B1 A1 h i -
        prefixLatchedForward false alpha2 Wbase B2 A2 h i) ^ 2) = 0 := by
  refine ⟨rfl, ?_, ?_⟩
  · funext i
    change matVecFin Wbase h i + (0 : ℝ) * matVecFin (matMulFin B1 A1) h i = matVecFin Wbase h i
    ring
  · exact Finset.sum_eq_zero (fun i _ => by
      change (matVecFin Wbase h i - matVecFin Wbase h i) ^ 2 = 0
      ring)

end PrefixLatchedGate

/-! ## Section 3: Attention Bilinear `W_Qᵀ W_K` Bottleneck & `θ₀`-Anchored Rank-2 Escape -/

section AttentionBilinearBottleneck

/-- Effective attention logit increment `ΔM = (W_{Q,0} + ΔW_Q)ᵀ (W_{K,0} + ΔW_K) - W_{Q,0}ᵀ W_{K,0}`. -/
def attnDeltaLogit2 (Wq0 Wk0 dWq dWk : M2) : M2 :=
  sub2
    (mul2 (trans2 (add2 Wq0 dWq)) (add2 Wk0 dWk))
    (mul2 (trans2 Wq0) Wk0)

/-- **Theorem W3-2(1) Tied-QK Rank-1 Inertia (`attention_tied_qk_rank1_det_nonpos`)**:
Around ANY baseline attention weight `W₀ ∈ ℝ^{2 × 2}`, every tied-QK rank-`≤ 1` update
`ΔW_Q = ΔW_K = u vᵀ` produces a symmetric logit increment whose determinant equals
`-(w₁ v₂ - w₂ v₁)² ≤ 0` where `w = W₀ᵀ u`. -/
theorem attention_tied_qk_rank1_det_nonpos (W0 : M2) (u1 u2 v1 v2 : ℝ) :
    let dW := rank1M2 u1 u2 v1 v2
    let dM := attnDeltaLogit2 W0 W0 dW dW
    let w1 := W0.a11 * u1 + W0.a21 * u2
    let w2 := W0.a12 * u1 + W0.a22 * u2
    detM2 dM = -(w1 * v2 - w2 * v1) ^ 2 ∧ detM2 dM ≤ 0 := by
  dsimp only
  have hid :
      detM2 (attnDeltaLogit2 W0 W0 (rank1M2 u1 u2 v1 v2) (rank1M2 u1 u2 v1 v2)) =
        -((W0.a11 * u1 + W0.a21 * u2) * v2 - (W0.a12 * u1 + W0.a22 * u2) * v1) ^ 2 := by
    unfold detM2 attnDeltaLogit2 sub2 mul2 trans2 add2 rank1M2
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  nlinarith [sq_nonneg ((W0.a11 * u1 + W0.a21 * u2) * v2 - (W0.a12 * u1 + W0.a22 * u2) * v1)]

/-- **Theorem W3-2(2) Cold-Start & Tied-QK Rank-1 Impossibility (`attention_bottleneck_impossible`)**:
For every target magnitude `ε > 0`, the positive-definite effective logit update `ΔM = ε I₂`
(attainable by a single nuclear-norm-bounded logit update of norm `2 ε`) is **globally impossible**
(for arbitrary norm!) under BOTH:
1. Cold-start untied rank-1 `(ΔW_Q, ΔW_K)` around `W_{Q,0} = W_{K,0} = 0`;
2. Tied-QK rank-1 `ΔW_Q = ΔW_K = u vᵀ` around ANY baseline `W₀ ∈ ℝ^{2 × 2}`. -/
theorem attention_bottleneck_impossible (eps : ℝ) (heps : 0 < eps) :
    (∀ uq1 uq2 vq1 vq2 uk1 uk2 vk1 vk2 : ℝ,
      let dM := attnDeltaLogit2 zero2 zero2
        (rank1M2 uq1 uq2 vq1 vq2) (rank1M2 uk1 uk2 vk1 vk2)
      ¬ (dM.a11 = eps ∧ dM.a22 = eps ∧ dM.a12 + dM.a21 = 0)) ∧
    (∀ W0 : M2, ∀ u1 u2 v1 v2 : ℝ,
      let dW := rank1M2 u1 u2 v1 v2
      let dM := attnDeltaLogit2 W0 W0 dW dW
      ¬ (dM.a11 = eps ∧ dM.a22 = eps ∧ dM.a12 = 0 ∧ dM.a21 = 0)) := by
  refine ⟨?_, ?_⟩
  · intro uq1 uq2 vq1 vq2 uk1 uk2 vk1 vk2 dM ⟨h11, h22, hskew⟩
    have hsym_nonpos : symDetM2 dM ≤ 0 := by
      have hid :
          symDetM2 dM =
            -(1 / 4 : ℝ) * ((uq1 * uk1 + uq2 * uk2) * (vq1 * vk2 - vq2 * vk1)) ^ 2 := by
        dsimp only [dM]
        unfold symDetM2 attnDeltaLogit2 sub2 mul2 trans2 add2 zero2 rank1M2
        ring
      rw [hid]
      nlinarith [sq_nonneg ((uq1 * uk1 + uq2 * uk2) * (vq1 * vk2 - vq2 * vk1))]
    have hsym_pos : symDetM2 dM = eps ^ 2 := by
      unfold symDetM2
      rw [h11, h22, hskew]
      ring
    nlinarith [sq_pos_of_pos heps]
  · intro W0 u1 u2 v1 v2 dW dM ⟨h11, h22, h12, h21⟩
    have hdet_nonpos := (attention_tied_qk_rank1_det_nonpos W0 u1 u2 v1 v2).2
    change detM2 dM ≤ 0 at hdet_nonpos
    have hdet_pos : detM2 dM = eps ^ 2 := by
      unfold detM2
      rw [h11, h22, h12, h21]
      ring
    nlinarith [sq_pos_of_pos heps]

/-- **Theorem W3-2(3) `θ₀`-Anchored Untied Rank-2 Bilinear Escape (`attention_anchored_untied_escape`)**:
Around the pretrained full-rank anchor `(W_{Q,0}, W_{K,0}) = (I₂, I₂)`, untied paired rank-1
updates `ΔW_Q = [[ε, 0], [0, 0]]` and `ΔW_K = [[0, 0], [0, ε]]` escape the rank-1 bottleneck
with exact rank-2 effective logit update `ΔM = ε I₂` (`det ΔM = ε² > 0`) AND identically zero
second-order bilinear cross-curvature `ΔW_Qᵀ ΔW_K = 0`!
(Instantiated explicitly at rational `ε = 1 / 2` with `det ΔM = 1 / 4`.) -/
theorem attention_anchored_untied_escape (eps : ℝ) :
    let dWq : M2 := rank1M2 eps 0 1 0
    let dWk : M2 := rank1M2 0 eps 0 1
    let dM : M2 := attnDeltaLogit2 id2 id2 dWq dWk
    detM2 dWq = 0 ∧
    detM2 dWk = 0 ∧
    mul2 (trans2 dWq) dWk = zero2 ∧
    dM = smul2 eps id2 ∧
    detM2 dM = eps ^ 2 := by
  dsimp only [detM2, attnDeltaLogit2, sub2, mul2, trans2, add2, smul2, id2, zero2, rank1M2]
  refine ⟨by ring, by ring, ?_, ?_, by ring⟩
  · congr 1 <;> ring
  · congr 1 <;> ring

/-- Exact rational instantiation of `attention_anchored_untied_escape` at `ε = 1 / 2`. -/
theorem attention_anchored_untied_escape_rational_half :
    let dWq : M2 := rank1M2 (1 / 2) 0 1 0
    let dWk : M2 := rank1M2 0 (1 / 2) 0 1
    let dM : M2 := attnDeltaLogit2 id2 id2 dWq dWk
    dM = smul2 (1 / 2) id2 ∧ detM2 dM = 1 / 4 ∧ mul2 (trans2 dWq) dWk = zero2 := by
  dsimp only
  have h := attention_anchored_untied_escape (1 / 2 : ℝ)
  dsimp only at h
  refine ⟨h.2.2.2.1, ?_, h.2.2.1⟩
  rw [h.2.2.2.2]
  norm_num

end AttentionBilinearBottleneck

end EMFFUnified.StiefelLoRA
