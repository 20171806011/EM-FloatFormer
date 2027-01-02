/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import EMFFUnified.PeelingConservation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Co-Channel Tensor Identifiability & Subspace Separator Geometry (`EMFFUnified/CoChannelIdentifiability.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib4 formalization aligned 1:1 with GUT-12 Wave 3
(`modules/GUT_12_W3_caf_tensor_identifiability_and_diff_separator.md` and pure-stdlib
certificate `certificates/check_gut12_w3_caf_tensor_sep.py`):
1. **2-Emitter Algebraic Kruskal-Rank Uniqueness Core**:
   Self-contained `2 × 2` matrix algebra (`Mat2`) proving that any invertible mixing ambiguity `B`
   preserving joint diagonalization of two CAF slices `diag(d11, d12)` and `diag(d21, d22)` with
   nonzero slice determinant `d11 * d22 - d12 * d21 ≠ 0` MUST be monomial (either diagonal or
   anti-diagonal permutation scaling, `kruskal_two_slice_unique_monomial`).
2. **Exact `SO(2)` Gaussian Rotational Non-Identifiability & `OVERLAP_UNRESOLVED` Justification**:
   Proves `rotSO2 θ` satisfies `R Rᵀ = I`, `Rᵀ R = I`, `det R = 1`, exact mixing invariance
   `(A R)(Rᵀ s) = A s` (`so2_mixing_invariance`), invariance of all proportional isotropic CAF
   slices (`so2_preserves_isotropic_caf_slices`), exact vanishing of circular Gaussian 4th-order
   cumulant vs. nonzero QPSK (`-1`) and 16-QAM (`-17/25`) contrasts (`constellation_fourth_cumulants`),
   and an explicit non-monomial `SO(2)` ambiguity witness (`pythagorean_so2_non_monomial_witness`).
3. **Uniform Subspace-Coherence Cap Monotonicity & Hann `O(x^{-3})` Contraction**:
   Proves nonnegativity, zero characterization, and strict monotonicity of `-ln(1 - μ^2)` on
   `[0, 1)` (`coherenceCap_strictMono`), plus exact Hann-vs-Dirichlet `4/21` (`5.25x` contraction)
   sidelobe superiority (`hann_beats_dirichlet_envelope`, `hann_exact_factor_at_five_halves`).
4. **Stiefel Orthogonality & `U(1)` Equivariance of Spectral Subspace Separators**:
   Proves norm-squared preservation under `St(2, 2)` orthogonal operators (`stiefel2_preserves_norm_sq`)
   and exact `U(1) ≅ SO(2)` rotation equivariance (`complex_scalar_mul_comm_u1`).

All logs are in **nats** (`Real.log`). Clean cloud-CI blueprint with zero placeholders and zero
custom axioms.
-/

@[expose] public section

namespace EMFFUnified.CoChannelIdentifiability

/-! ## Section 1: Algebraic 2-Emitter Kruskal-Rank Uniqueness Core -/

section TwoEmitterKruskal

/-- Lightweight `2 × 2` real matrix structure for explicit algebraic identifiability proofs. -/
@[ext]
structure Mat2 where
  /-- Top-left entry `(0, 0)`. -/
  a : ℝ
  /-- Top-right entry `(0, 1)`. -/
  b : ℝ
  /-- Bottom-left entry `(1, 0)`. -/
  c : ℝ
  /-- Bottom-right entry `(1, 1)`. -/
  d : ℝ

/-- Identity `2 × 2` matrix. -/
def Mat2.one : Mat2 := ⟨1, 0, 0, 1⟩

/-- Diagonal `2 × 2` matrix `diag(d1, d2)`. -/
def Mat2.diag (d1 d2 : ℝ) : Mat2 := ⟨d1, 0, 0, d2⟩

/-- Scalar multiple `r * I_2`. -/
def Mat2.scalar (r : ℝ) : Mat2 := ⟨r, 0, 0, r⟩

/-- Matrix multiplication on `Mat2`. -/
def Mat2.mul (X Y : Mat2) : Mat2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

/-- Transpose of a `2 × 2` matrix. -/
def Mat2.transpose (X : Mat2) : Mat2 := ⟨X.a, X.c, X.b, X.d⟩

/-- Determinant of a `2 × 2` matrix. -/
def Mat2.det (X : Mat2) : ℝ := X.a * X.d - X.b * X.c

/-- First coordinate of matrix-vector product `X * (v1, v2)ᵀ`. -/
def Mat2.apply1 (X : Mat2) (v1 v2 : ℝ) : ℝ := X.a * v1 + X.b * v2

/-- Second coordinate of matrix-vector product `X * (v1, v2)ᵀ`. -/
def Mat2.apply2 (X : Mat2) (v1 v2 : ℝ) : ℝ := X.c * v1 + X.d * v2

/-- A `2 × 2` matrix is monomial (permutation times invertible diagonal scaling) iff
either its off-diagonals vanish (diagonal) or its diagonals vanish (anti-diagonal swap). -/
def Mat2.IsMonomial (B : Mat2) : Prop :=
  (B.b = 0 ∧ B.c = 0 ∧ B.a ≠ 0 ∧ B.d ≠ 0) ∨
    (B.a = 0 ∧ B.d = 0 ∧ B.b ≠ 0 ∧ B.c ≠ 0)

/-- Associativity of `2 × 2` matrix multiplication. -/
theorem Mat2.mul_assoc (X Y Z : Mat2) : (X.mul Y).mul Z = X.mul (Y.mul Z) := by
  ext <;> simp [Mat2.mul] <;> ring

/-- Right multiplicative identity for `Mat2`. -/
theorem Mat2.mul_one (X : Mat2) : X.mul Mat2.one = X := by
  ext <;> simp [Mat2.mul, Mat2.one]

/-- Left multiplicative identity for `Mat2`. -/
theorem Mat2.one_mul (X : Mat2) : Mat2.one.mul X = X := by
  ext <;> simp [Mat2.mul, Mat2.one]

/-- Multiplicativity of the `2 × 2` determinant. -/
theorem Mat2.det_mul (X Y : Mat2) : (X.mul Y).det = X.det * Y.det := by
  simp [Mat2.det, Mat2.mul]
  ring

/-- Transpose anti-homomorphism `(X Y)ᵀ = Yᵀ Xᵀ` on `Mat2`. -/
theorem Mat2.transpose_mul (X Y : Mat2) : (X.mul Y).transpose = Y.transpose.mul X.transpose := by
  ext <;> simp [Mat2.transpose, Mat2.mul] <;> ring

/-- **Theorem W3.1a Algebraic Core (`kruskal_two_slice_unique_monomial`)**:
If an invertible ambiguity matrix `B` (`det B ≠ 0`) simultaneously preserves diagonality of two
CAF slices `diag(d11, d12)` and `diag(d21, d22)` whose profile determinant satisfies
`d11 * d22 - d12 * d21 ≠ 0` (Kruskal rank `k_R = 2`), then `B` MUST be monomial
(either diagonal scaling or anti-diagonal permutation scaling). -/
theorem kruskal_two_slice_unique_monomial (B : Mat2) (hdet : B.det ≠ 0)
    {d11 d12 d21 d22 : ℝ} (hkruskal : d11 * d22 - d12 * d21 ≠ 0)
    (hdiag1 : (B.mul ((Mat2.diag d11 d12).mul B.transpose)).b = 0)
    (hdiag2 : (B.mul ((Mat2.diag d21 d22).mul B.transpose)).b = 0) :
    B.IsMonomial := by
  have heq1 : B.a * B.c * d11 + B.b * B.d * d12 = 0 := by
    simpa [Mat2.mul, Mat2.diag, Mat2.transpose, mul_comm, mul_left_comm, mul_assoc] using hdiag1
  have heq2 : B.a * B.c * d21 + B.b * B.d * d22 = 0 := by
    simpa [Mat2.mul, Mat2.diag, Mat2.transpose, mul_comm, mul_left_comm, mul_assoc] using hdiag2
  have hac_id :
      (B.a * B.c) * (d11 * d22 - d12 * d21) =
        d22 * (B.a * B.c * d11 + B.b * B.d * d12) -
          d12 * (B.a * B.c * d21 + B.b * B.d * d22) := by
    ring
  have hbd_id :
      (B.b * B.d) * (d11 * d22 - d12 * d21) =
        d11 * (B.a * B.c * d21 + B.b * B.d * d22) -
          d21 * (B.a * B.c * d11 + B.b * B.d * d12) := by
    ring
  have hac_mul : (B.a * B.c) * (d11 * d22 - d12 * d21) = 0 := by
    rw [hac_id, heq1, heq2]; ring
  have hbd_mul : (B.b * B.d) * (d11 * d22 - d12 * d21) = 0 := by
    rw [hbd_id, heq1, heq2]; ring
  have hac : B.a * B.c = 0 := (mul_eq_zero.mp hac_mul).resolve_right hkruskal
  have hbd : B.b * B.d = 0 := (mul_eq_zero.mp hbd_mul).resolve_right hkruskal
  unfold Mat2.IsMonomial
  by_cases ha : B.a = 0
  · right
    have hbc_ne : B.b * B.c ≠ 0 := by
      intro hzero
      apply hdet
      simp [Mat2.det, ha, hzero]
    have hb_ne : B.b ≠ 0 := left_ne_zero_of_mul hbc_ne
    have hc_ne : B.c ≠ 0 := right_ne_zero_of_mul hbc_ne
    have hd : B.d = 0 := (mul_eq_zero.mp hbd).resolve_left hb_ne
    exact ⟨ha, hd, hb_ne, hc_ne⟩
  · left
    have hc : B.c = 0 := (mul_eq_zero.mp hac).resolve_left ha
    have had_ne : B.a * B.d ≠ 0 := by
      intro hzero
      apply hdet
      simp [Mat2.det, hc, hzero]
    have hd_ne : B.d ≠ 0 := right_ne_zero_of_mul had_ne
    have hb : B.b = 0 := (mul_eq_zero.mp hbd).resolve_right hd_ne
    exact ⟨hb, hc, ha, hd_ne⟩

end TwoEmitterKruskal

/-! ## Section 2: `SO(2)` Gaussian Rotational Non-Identifiability & `OVERLAP_UNRESOLVED` -/

section GaussianNonIdentifiability

/-- Planar rotation matrix `R(θ) ∈ SO(2)`. -/
noncomputable def rotSO2 (θ : ℝ) : Mat2 :=
  ⟨Real.cos θ, -Real.sin θ, Real.sin θ, Real.cos θ⟩

/-- Right orthogonality `R(θ) R(θ)ᵀ = I_2` of every planar rotation `R(θ) ∈ SO(2)`. -/
theorem rotSO2_mul_transpose (θ : ℝ) : (rotSO2 θ).mul (rotSO2 θ).transpose = Mat2.one := by
  have hsc := Real.sin_sq_add_cos_sq θ
  ext <;> simp only [rotSO2, Mat2.mul, Mat2.transpose, Mat2.one]
  · have hrew : Real.cos θ * Real.cos θ + -Real.sin θ * -Real.sin θ =
        Real.sin θ ^ 2 + Real.cos θ ^ 2 := by ring
    rw [hrew, hsc]
  · ring
  · ring
  · have hrew : Real.sin θ * Real.sin θ + Real.cos θ * Real.cos θ =
        Real.sin θ ^ 2 + Real.cos θ ^ 2 := by ring
    rw [hrew, hsc]

/-- Left orthogonality `R(θ)ᵀ R(θ) = I_2` of every planar rotation `R(θ) ∈ SO(2)`. -/
theorem rotSO2_transpose_mul (θ : ℝ) : (rotSO2 θ).transpose.mul (rotSO2 θ) = Mat2.one := by
  have hsc := Real.sin_sq_add_cos_sq θ
  ext <;> simp only [rotSO2, Mat2.mul, Mat2.transpose, Mat2.one]
  · have hrew : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ =
        Real.sin θ ^ 2 + Real.cos θ ^ 2 := by ring
    rw [hrew, hsc]
  · ring
  · ring
  · have hrew : -Real.sin θ * -Real.sin θ + Real.cos θ * Real.cos θ =
        Real.sin θ ^ 2 + Real.cos θ ^ 2 := by ring
    rw [hrew, hsc]

/-- Unit determinant `det(R(θ)) = 1` for every `R(θ) ∈ SO(2)`. -/
theorem rotSO2_det (θ : ℝ) : (rotSO2 θ).det = 1 := by
  have hsc := Real.sin_sq_add_cos_sq θ
  simp only [rotSO2, Mat2.det]
  have hrew : Real.cos θ * Real.cos θ - -Real.sin θ * Real.sin θ =
      Real.sin θ ^ 2 + Real.cos θ ^ 2 := by ring
  rw [hrew, hsc]

/-- **Exact `SO(2)` Mixing Invariance (`so2_mixing_invariance`)**:
For any mixing matrix `A`, any rotation angle `θ`, and any source vector `(s1, s2)`,
setting `A_tilde = A * R(θ)` and `s_tilde = R(θ)ᵀ * s` produces the EXACT same mixed waveform
`A_tilde * s_tilde = A * s`. -/
theorem so2_mixing_invariance (A : Mat2) (θ s1 s2 : ℝ) :
    let At := A.mul (rotSO2 θ)
    let st1 := (rotSO2 θ).transpose.apply1 s1 s2
    let st2 := (rotSO2 θ).transpose.apply2 s1 s2
    At.apply1 st1 st2 = A.apply1 s1 s2 ∧ At.apply2 st1 st2 = A.apply2 s1 s2 := by
  have hsc := Real.sin_sq_add_cos_sq θ
  constructor
  · simp only [Mat2.mul, Mat2.transpose, Mat2.apply1, Mat2.apply2, rotSO2]
    have hrew :
        (A.a * Real.cos θ + A.b * Real.sin θ) * (Real.cos θ * s1 + Real.sin θ * s2) +
            (A.a * -Real.sin θ + A.b * Real.cos θ) * (-Real.sin θ * s1 + Real.cos θ * s2) =
          (A.a * s1 + A.b * s2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
      ring
    rw [hrew, hsc, mul_one]
  · simp only [Mat2.mul, Mat2.transpose, Mat2.apply1, Mat2.apply2, rotSO2]
    have hrew :
        (A.c * Real.cos θ + A.d * Real.sin θ) * (Real.cos θ * s1 + Real.sin θ * s2) +
            (A.c * -Real.sin θ + A.d * Real.cos θ) * (-Real.sin θ * s1 + Real.cos θ * s2) =
          (A.c * s1 + A.d * s2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
      ring
    rw [hrew, hsc, mul_one]

/-- **Exact Invariance of All Proportional Isotropic CAF Slices (`so2_preserves_isotropic_caf_slices`)**:
When both emitters share identical cyclic profile `r` (`diag(r, r) = r I_2`), every `SO(2)`
rotation preserves the observation CAF slice `(A R)(r I_2)(A R)ᵀ = A (r I_2) Aᵀ` identically. -/
theorem so2_preserves_isotropic_caf_slices (A : Mat2) (θ r : ℝ) :
    (A.mul (rotSO2 θ)).mul ((Mat2.scalar r).mul (A.mul (rotSO2 θ)).transpose) =
      A.mul ((Mat2.scalar r).mul A.transpose) := by
  have hcomm : (rotSO2 θ).mul ((Mat2.scalar r).mul (rotSO2 θ).transpose) = Mat2.scalar r := by
    have hsc := Real.sin_sq_add_cos_sq θ
    ext
    · simp only [rotSO2, Mat2.mul, Mat2.transpose, Mat2.scalar]
      have hrew :
          Real.cos θ * (r * Real.cos θ + 0 * -Real.sin θ) +
            -Real.sin θ * (0 * Real.cos θ + r * -Real.sin θ) =
          r * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      rw [hrew, hsc, mul_one]
    · simp only [rotSO2, Mat2.mul, Mat2.transpose, Mat2.scalar]; ring
    · simp only [rotSO2, Mat2.mul, Mat2.transpose, Mat2.scalar]; ring
    · simp only [rotSO2, Mat2.mul, Mat2.transpose, Mat2.scalar]
      have hrew :
          Real.sin θ * (r * Real.sin θ + 0 * Real.cos θ) +
            Real.cos θ * (0 * Real.sin θ + r * Real.cos θ) =
          r * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      rw [hrew, hsc, mul_one]
  calc
    (A.mul (rotSO2 θ)).mul ((Mat2.scalar r).mul (A.mul (rotSO2 θ)).transpose)
        = (A.mul (rotSO2 θ)).mul ((Mat2.scalar r).mul ((rotSO2 θ).transpose.mul A.transpose)) := by
          rw [Mat2.transpose_mul]
    _ = A.mul ((rotSO2 θ).mul ((Mat2.scalar r).mul ((rotSO2 θ).transpose.mul A.transpose))) := by
          rw [Mat2.mul_assoc]
    _ = A.mul ((rotSO2 θ).mul (((Mat2.scalar r).mul (rotSO2 θ).transpose).mul A.transpose)) := by
          rw [← Mat2.mul_assoc (Mat2.scalar r)]
    _ = A.mul (((rotSO2 θ).mul ((Mat2.scalar r).mul (rotSO2 θ).transpose)).mul A.transpose) := by
          rw [← Mat2.mul_assoc (rotSO2 θ)]
    _ = A.mul ((Mat2.scalar r).mul A.transpose) := by
          rw [hcomm]

/-- Circularly symmetric 4th-order cumulant contrast `κ_4 = E[|s|^4] - 2 (E[|s|^2])^2`. -/
def fourthCumulant (m4 m2 : ℝ) : ℝ := m4 - 2 * m2 ^ 2

/-- **Constellation 4th-Order Cumulant Separation (`constellation_fourth_cumulants`)**:
Circular complex Gaussian has `κ_4 = 0`, whereas unit-power QPSK has `κ_4 = -1 ≠ 0` and
unit-power 16-QAM has `κ_4 = -17/25 = -0.68 ≠ 0`. -/
theorem constellation_fourth_cumulants :
    fourthCumulant 2 1 = 0 ∧
      fourthCumulant 1 1 = -1 ∧
      fourthCumulant (33 / 25) 1 = -(17 / 25) := by
  unfold fourthCumulant
  norm_num

/-- Explicit rational `SO(2)` rotation matrix `(3/5, -4/5; 4/5, 3/5)` witnessing strict
non-monomial rotational ambiguity on isotropic Gaussian collisions. -/
noncomputable def rotPythagorean : Mat2 := ⟨3 / 5, -(4 / 5), 4 / 5, 3 / 5⟩

/-- **Theorem W3.1c Formal Non-Identifiability Witness (`pythagorean_so2_non_monomial_witness`)**:
`rotPythagorean ∈ SO(2)` has determinant `1`, preserves isotropic covariance & all proportional
CAF slices identically (`R (r I_2) Rᵀ = r I_2`), and is strictly NOT monomial — proving that
identical-CAF circular Gaussian collisions are algebraically non-identifiable and mathematically
require `OVERLAP_UNRESOLVED` abstention. -/
theorem pythagorean_so2_non_monomial_witness (r : ℝ) :
    rotPythagorean.mul rotPythagorean.transpose = Mat2.one ∧
      rotPythagorean.det = 1 ∧
      rotPythagorean.mul ((Mat2.scalar r).mul rotPythagorean.transpose) = Mat2.scalar r ∧
      ¬ rotPythagorean.IsMonomial := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> simp [rotPythagorean, Mat2.mul, Mat2.transpose, Mat2.one] <;> norm_num
  · simp [rotPythagorean, Mat2.det]; norm_num
  · ext <;> simp [rotPythagorean, Mat2.mul, Mat2.transpose, Mat2.scalar] <;> ring
  · intro hmon
    rcases hmon with ⟨hb, _, _, _⟩ | ⟨ha, _, _, _⟩
    · simp [rotPythagorean] at hb
    · simp [rotPythagorean] at ha

end GaussianNonIdentifiability

/-! ## Section 3: Subspace-Coherence Cap Monotonicity & Hann `O(x^{-3})` Contraction -/

section CoherenceCapAndHann

/-- Uniform high-SNR non-local co-channel TC cap `Φ(μ) = -ln(1 - μ^2)` (in **nats**). -/
noncomputable def coherenceCap (mu : ℝ) : ℝ :=
  - Real.log (1 - mu ^ 2)

/-- Exact vanishing of the coherence cap at zero residual overlap `μ = 0`. -/
theorem coherenceCap_zero : coherenceCap 0 = 0 := by
  simp [coherenceCap]

/-- Nonnegativity of the coherence cap `-ln(1 - μ^2) ≥ 0` on `[0, 1)`. -/
theorem coherenceCap_nonneg {mu : ℝ} (h0 : 0 ≤ mu) (h1 : mu < 1) :
    0 ≤ coherenceCap mu := by
  unfold coherenceCap
  have hmu2_nn : 0 ≤ mu ^ 2 := by
    have : mu ^ 2 = mu * mu := by ring
    rw [this]
    exact mul_nonneg h0 h0
  have hmu2_lt : mu ^ 2 < 1 := by nlinarith [h0, h1]
  have hpos : 0 < 1 - mu ^ 2 := by linarith
  have hle : 1 - mu ^ 2 ≤ 1 := by linarith
  have hlog : Real.log (1 - mu ^ 2) ≤ 0 := Real.log_nonpos (le_of_lt hpos) hle
  linarith

/-- **Strict Monotonicity of the Subspace-Coherence Cap (`coherenceCap_strictMono`)**:
Reducing residual subspace coherence `0 ≤ μ_1 < μ_2 < 1` strictly tightens the high-SNR
non-local co-channel TC cap `-ln(1 - μ_1^2) < -ln(1 - μ_2^2)`. -/
theorem coherenceCap_strictMono {mu1 mu2 : ℝ} (h0 : 0 ≤ mu1) (hlt : mu1 < mu2) (h2 : mu2 < 1) :
    coherenceCap mu1 < coherenceCap mu2 := by
  unfold coherenceCap
  have hpos2 : 0 < 1 - mu2 ^ 2 := by nlinarith
  have hlt_arg : 1 - mu2 ^ 2 < 1 - mu1 ^ 2 := by nlinarith
  have hlog := Real.log_lt_log hpos2 hlt_arg
  linarith

/-- Non-strict monotonicity of `coherenceCap` on `[0, 1)`. -/
theorem coherenceCap_mono {mu1 mu2 : ℝ} (h0 : 0 ≤ mu1) (hle : mu1 ≤ mu2) (h2 : mu2 < 1) :
    coherenceCap mu1 ≤ coherenceCap mu2 := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_refl _
  · exact le_of_lt (coherenceCap_strictMono h0 hlt h2)

/-- **Hann vs. Dirichlet Sidelobe Contraction (`hann_beats_dirichlet_envelope`)**:
For every normalized cyclic-frequency offset `x = N * Δα ≥ 2`, the `O(x^{-3})` Hann envelope
`1 / (π x (x^2 - 1))` strictly beats the `O(x^{-1})` rectangular Dirichlet envelope `1 / (π x)`. -/
theorem hann_beats_dirichlet_envelope {x : ℝ} (hx : 2 ≤ x) :
    1 / (Real.pi * x * (x ^ 2 - 1)) < 1 / (Real.pi * x) := by
  have hx_pos : 0 < x := by linarith
  have hx2 : 1 < x ^ 2 - 1 := by nlinarith
  have hden1 : 0 < Real.pi * x := mul_pos Real.pi_pos hx_pos
  have hden2 : 0 < Real.pi * x * (x ^ 2 - 1) := mul_pos hden1 (by linarith)
  have hden1_ne : Real.pi * x ≠ 0 := ne_of_gt hden1
  have hden2_ne : Real.pi * x * (x ^ 2 - 1) ≠ 0 := ne_of_gt hden2
  have hl : 1 / (Real.pi * x * (x ^ 2 - 1)) * (Real.pi * x * (x ^ 2 - 1)) = 1 :=
    one_div_mul_cancel hden2_ne
  have hr : 1 / (Real.pi * x) * (Real.pi * x * (x ^ 2 - 1)) = x ^ 2 - 1 := by
    rw [← mul_assoc, one_div_mul_cancel hden1_ne, one_mul]
  have hmul :
      1 / (Real.pi * x * (x ^ 2 - 1)) * (Real.pi * x * (x ^ 2 - 1)) <
        1 / (Real.pi * x) * (Real.pi * x * (x ^ 2 - 1)) := by
    linarith
  exact lt_of_mul_lt_mul_right hmul (le_of_lt hden2)

/-- Exact `4/21` (`5.25x` contraction) Hann-to-Dirichlet envelope ratio at `x = 5/2 = 2.5`. -/
theorem hann_exact_factor_at_five_halves :
    1 / (Real.pi * (5 / 2) * ((5 / 2) ^ 2 - 1)) = (4 / 21) * (1 / (Real.pi * (5 / 2))) := by
  have hden1 : 0 < Real.pi * (5 / 2) * ((5 / 2) ^ 2 - 1) := by
    have h1 : (0 : ℝ) < Real.pi * (5 / 2) := mul_pos Real.pi_pos (by norm_num)
    exact mul_pos h1 (by norm_num)
  have hden2 : 0 < Real.pi * (5 / 2) := mul_pos Real.pi_pos (by norm_num)
  have hmul :
      1 / (Real.pi * (5 / 2) * ((5 / 2) ^ 2 - 1)) * (Real.pi * (5 / 2) * ((5 / 2) ^ 2 - 1)) =
        (4 / 21) * (1 / (Real.pi * (5 / 2))) * (Real.pi * (5 / 2) * ((5 / 2) ^ 2 - 1)) := by
    rw [one_div_mul_cancel (ne_of_gt hden1)]
    have hstep :
        (4 / 21 : ℝ) * (1 / (Real.pi * (5 / 2))) * (Real.pi * (5 / 2) * ((5 / 2) ^ 2 - 1)) =
          (4 / 21) * ((1 / (Real.pi * (5 / 2))) * (Real.pi * (5 / 2))) * ((5 / 2) ^ 2 - 1) := by
      ring
    rw [hstep, one_div_mul_cancel (ne_of_gt hden2)]
    norm_num
  exact mul_right_cancel₀ (ne_of_gt hden1) hmul

end CoherenceCapAndHann

/-! ## Section 4: Stiefel Orthogonality & `U(1)` Equivariance of Spectral Separators -/

section StiefelAndU1Equivariance

/-- **Stiefel Manifold Energy Conservation (`stiefel2_preserves_norm_sq`)**:
Every orthogonal `2 × 2` subspace bank `U ∈ St(2, 2)` (`Uᵀ U = I_2`) preserves Euclidean
signal energy identically (`‖U v‖^2 = ‖v‖^2`). -/
theorem stiefel2_preserves_norm_sq (U : Mat2) (horth : U.transpose.mul U = Mat2.one)
    (v1 v2 : ℝ) :
    U.apply1 v1 v2 ^ 2 + U.apply2 v1 v2 ^ 2 = v1 ^ 2 + v2 ^ 2 := by
  have h00 : U.a * U.a + U.c * U.c = 1 := by
    have := congrArg Mat2.a horth
    simpa [Mat2.mul, Mat2.transpose, Mat2.one] using this
  have h01 : U.a * U.b + U.c * U.d = 0 := by
    have := congrArg Mat2.b horth
    simpa [Mat2.mul, Mat2.transpose, Mat2.one] using this
  have h11 : U.b * U.b + U.d * U.d = 1 := by
    have := congrArg Mat2.d horth
    simpa [Mat2.mul, Mat2.transpose, Mat2.one] using this
  simp only [Mat2.apply1, Mat2.apply2]
  have hrew :
      (U.a * v1 + U.b * v2) ^ 2 + (U.c * v1 + U.d * v2) ^ 2 =
        (U.a * U.a + U.c * U.c) * v1 ^ 2 + 2 * (U.a * U.b + U.c * U.d) * v1 * v2 +
          (U.b * U.b + U.d * U.d) * v2 ^ 2 := by
    ring
  rw [hrew, h00, h01, h11]
  ring

/-- Any complex-linear `2 × 2` real representation `M = [[α, -β], [β, α]]` (representing
multiplication by complex scalar `α + i β` inside a spectral/FRESH filter bin) commutes
identically with every `U(1) ≅ SO(2)` global carrier phase rotation `rotSO2 φ`. -/
theorem complex_scalar_mul_comm_u1 (α β φ : ℝ) :
    let M : Mat2 := ⟨α, -β, β, α⟩
    M.mul (rotSO2 φ) = (rotSO2 φ).mul M := by
  ext <;> simp [rotSO2, Mat2.mul] <;> ring

/-- **Exact `U(1)` Equivariance of Spectral Subspace Filtering**:
Applying a complex-linear spectral bin filter `M = α + iβ` after global carrier rotation `e^{iφ}`
equals rotating the filtered output by `e^{iφ}` identically. -/
theorem spectral_bin_filter_u1_equivariant (α β φ x y : ℝ) :
    let M : Mat2 := ⟨α, -β, β, α⟩
    let rx := (rotSO2 φ).apply1 x y
    let ry := (rotSO2 φ).apply2 x y
    let mx := M.apply1 x y
    let my := M.apply2 x y
    M.apply1 rx ry = (rotSO2 φ).apply1 mx my ∧
      M.apply2 rx ry = (rotSO2 φ).apply2 mx my := by
  constructor <;> simp [rotSO2, Mat2.apply1, Mat2.apply2] <;> ring

end StiefelAndU1Equivariance

end EMFFUnified.CoChannelIdentifiability
