/-
Copyright (c) 2026 UMT-3 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-3 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# UMT-3 Shared Mathematical Foundations (`UMT3/Basic.lean`)

Shared definitions and verified kernel lemmas for the complete `UMT-3` continuous-gauge
formalization across all 10 chapters (`Ch01`–`Ch10`, 64 mathematical claims):
1. Real & complex finite-dimensional inner products, norms, matrices, Frobenius norm,
   orthogonality and complex unitarity.
2. Continuous gauge actions: `U(1)` phase rotation, positive gain `ℝ₊`, linear phase-ramp
   (CFO/clock), and discrete Heisenberg-Weyl translation/modulation invariants.
3. Gaussian mutual information, MMSE, capacity-MSE identities, and KL divergence bounds.
4. Square-ADC cell quantization helpers and leading threshold slope
   `Δ² * (1 - exp (-R) + exp (-R) / (1 + s)²) / 6`.
5. Cyclic autocorrelation (CAF), fourth-order moment/cumulant, and two-view mixing kernels.
6. Closed real intervals and dyadic outward error bounds.
-/

@[expose] public section

namespace UMT3

open scoped BigOperators

/-! ## Section 1: Real and Complex Vectors, Matrices, and Unitarity -/

section LinearAlgebraHelpers

/-- Real Euclidean inner product on `Fin n → ℝ`. -/
def dotProd {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

/-- Squared Euclidean norm `‖v‖₂²` on `Fin n → ℝ`. -/
def vecSqNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (v i) ^ 2

/-- Euclidean norm `‖v‖₂` on `Fin n → ℝ`. -/
noncomputable def vecNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (vecSqNorm v)

/-- Real matrix-vector product `M u`. -/
def matVec {m p : ℕ} (M : Fin m → Fin p → ℝ) (u : Fin p → ℝ) : Fin m → ℝ :=
  fun i => ∑ j : Fin p, M i j * u j

/-- Real transpose matrix-vector product `Mᵀ z`. -/
def matTVec {m p : ℕ} (M : Fin m → Fin p → ℝ) (z : Fin m → ℝ) : Fin p → ℝ :=
  fun j => ∑ i : Fin m, M i j * z i

/-- Real matrix product `B * A`. -/
def matMul {d₁ r d₂ : ℕ} (B : Fin d₁ → Fin r → ℝ) (A : Fin r → Fin d₂ → ℝ) :
    Fin d₁ → Fin d₂ → ℝ :=
  fun i k => ∑ j : Fin r, B i j * A j k

/-- Real squared Frobenius norm `‖M‖_F²`. -/
def frobSqNorm {m p : ℕ} (M : Fin m → Fin p → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin p, (M i j) ^ 2

/-- Hermitian complex inner product `∑ i, conj (x i) * y i` on `Fin n → ℂ`. -/
def cDotProd {n : ℕ} (x y : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, starRingEnd ℂ (x i) * y i

/-- Real squared Euclidean norm `∑ i, normSq (v i)` on `Fin n → ℂ`. -/
def cSqNorm {n : ℕ} (v : Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, Complex.normSq (v i)

/-- Complex matrix-vector product `U v`. -/
def cMatVec {m p : ℕ} (U : Fin m → Fin p → ℂ) (v : Fin p → ℂ) : Fin m → ℂ :=
  fun i => ∑ j : Fin p, U i j * v j

/-- Complex conjugate-transpose matrix-vector product `Uᴴ z`. -/
def cMatHVec {m p : ℕ} (U : Fin m → Fin p → ℂ) (z : Fin m → ℂ) : Fin p → ℂ :=
  fun j => ∑ i : Fin m, starRingEnd ℂ (U i j) * z i

/-- Complex matrix product `B * A`. -/
def cMatMul {d₁ r d₂ : ℕ} (B : Fin d₁ → Fin r → ℂ) (A : Fin r → Fin d₂ → ℂ) :
    Fin d₁ → Fin d₂ → ℂ :=
  fun i k => ∑ j : Fin r, B i j * A j k

/-- Real orthogonality predicate `Mᵀ M = I` on square real matrices. -/
def IsRealOrthogonal {n : ℕ} (M : Fin n → Fin n → ℝ) : Prop :=
  ∀ j k : Fin n, (∑ i : Fin n, M i j * M i k) = if j = k then 1 else 0

/-- Complex unitarity predicate `Uᴴ U = I` and `U Uᴴ = I`. -/
def IsComplexUnitary {n : ℕ} (U : Fin n → Fin n → ℂ) : Prop :=
  (∀ j k : Fin n, (∑ i : Fin n, starRingEnd ℂ (U i j) * U i k) = if j = k then 1 else 0) ∧
  (∀ i l : Fin n, (∑ k : Fin n, U i k * starRingEnd ℂ (U l k)) = if i = l then 1 else 0)

lemma vecSqNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecSqNorm v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma vecNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

lemma frobSqNorm_nonneg {m p : ℕ} (M : Fin m → Fin p → ℝ) : 0 ≤ frobSqNorm M :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

lemma cSqNorm_nonneg {n : ℕ} (v : Fin n → ℂ) : 0 ≤ cSqNorm v :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

lemma dotProd_le_vecNorm_mul {n : ℕ} (x y : Fin n → ℝ) :
    dotProd x y ≤ vecNorm x * vecNorm y := by
  have hcs : (dotProd x y) ^ 2 ≤ vecSqNorm x * vecSqNorm y :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hx : 0 ≤ vecSqNorm x := vecSqNorm_nonneg x
  have hy : 0 ≤ vecSqNorm y := vecSqNorm_nonneg y
  have hsq : (dotProd x y) ^ 2 ≤ (vecNorm x * vecNorm y) ^ 2 := by
    calc
      (dotProd x y) ^ 2 ≤ vecSqNorm x * vecSqNorm y := hcs
      _ = (Real.sqrt (vecSqNorm x)) ^ 2 * (Real.sqrt (vecSqNorm y)) ^ 2 := by
        rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
      _ = (vecNorm x * vecNorm y) ^ 2 := by
        unfold vecNorm
        ring
  have hroot : dotProd x y ≤ Real.sqrt ((vecNorm x * vecNorm y) ^ 2) :=
    Real.le_sqrt_of_sq_le hsq
  rwa [Real.sqrt_sq (mul_nonneg (vecNorm_nonneg x) (vecNorm_nonneg y))] at hroot

lemma abs_dotProd_le_vecNorm_mul {n : ℕ} (x y : Fin n → ℝ) :
    |dotProd x y| ≤ vecNorm x * vecNorm y := by
  rw [abs_le]
  refine ⟨?_, dotProd_le_vecNorm_mul x y⟩
  have hneg : dotProd (-x) y = -dotProd x y := by
    unfold dotProd
    simp [Finset.sum_neg_distrib]
  have hnorm : vecSqNorm (-x) = vecSqNorm x := by
    unfold vecSqNorm
    simp
  have hle := dotProd_le_vecNorm_mul (-x) y
  rw [hneg] at hle
  have hvn : vecNorm (-x) = vecNorm x := by
    unfold vecNorm
    rw [hnorm]
  rw [hvn] at hle
  linarith

lemma frobSqNorm_matMul_le {d₁ r d₂ : ℕ}
    (B : Fin d₁ → Fin r → ℝ) (A : Fin r → Fin d₂ → ℝ) :
    frobSqNorm (matMul B A) ≤ frobSqNorm B * frobSqNorm A := by
  unfold frobSqNorm matMul
  have hpair : ∀ (i : Fin d₁) (k : Fin d₂),
      (∑ j : Fin r, B i j * A j k) ^ 2 ≤
        (∑ j : Fin r, (B i j) ^ 2) * (∑ j : Fin r, (A j k) ^ 2) :=
    fun i k => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => B i j) (fun j => A j k)
  calc
    ∑ i : Fin d₁, ∑ k : Fin d₂, (∑ j : Fin r, B i j * A j k) ^ 2
        ≤ ∑ i : Fin d₁, ∑ k : Fin d₂,
            (∑ j : Fin r, (B i j) ^ 2) * (∑ j : Fin r, (A j k) ^ 2) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => hpair i k))
    _ = ∑ i : Fin d₁, (∑ j : Fin r, (B i j) ^ 2) * (∑ k : Fin d₂, ∑ j : Fin r, (A j k) ^ 2) :=
          Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
    _ = (∑ i : Fin d₁, ∑ j : Fin r, (B i j) ^ 2) * (∑ k : Fin d₂, ∑ j : Fin r, (A j k) ^ 2) :=
          (Finset.sum_mul _ _ _).symm
    _ = (∑ i : Fin d₁, ∑ j : Fin r, (B i j) ^ 2) *
          (∑ j : Fin r, ∑ k : Fin d₂, (A j k) ^ 2) := by
          congr 1
          exact Finset.sum_comm

/-- Real orthogonal matrix preserves squared Euclidean norm: `‖M v‖₂² = ‖v‖₂²`. -/
lemma vecSqNorm_matVec_orthogonal {n : ℕ} (M : Fin n → Fin n → ℝ)
    (hM : IsRealOrthogonal M) (v : Fin n → ℝ) :
    vecSqNorm (matVec M v) = vecSqNorm v := by
  unfold vecSqNorm matVec
  have hexp : ∀ i : Fin n,
      (∑ j : Fin n, M i j * v j) ^ 2 =
        ∑ j : Fin n, ∑ k : Fin n, (M i j * M i k) * (v j * v k) := by
    intro i
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  calc
    ∑ i : Fin n, (∑ j : Fin n, M i j * v j) ^ 2
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (M i j * M i k) * (v j * v k) :=
          Finset.sum_congr rfl (fun i _ => hexp i)
    _ = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n, (M i j * M i k) * (v j * v k) :=
          Finset.sum_comm
    _ = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, (M i j * M i k) * (v j * v k) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ j : Fin n, ∑ k : Fin n, (∑ i : Fin n, M i j * M i k) * (v j * v k) :=
          Finset.sum_congr rfl (fun j _ =>
            Finset.sum_congr rfl (fun k _ => (Finset.sum_mul _ _ _).symm))
    _ = ∑ j : Fin n, ∑ k : Fin n, (if j = k then (1 : ℝ) else 0) * (v j * v k) :=
          Finset.sum_congr rfl (fun j _ =>
            Finset.sum_congr rfl (fun k _ => by rw [hM j k]))
    _ = ∑ j : Fin n, (v j) ^ 2 := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have hinner : ∀ k : Fin n,
              (if j = k then (1 : ℝ) else 0) * (v j * v k) =
                if k = j then (v j) ^ 2 else 0 := by
            intro k
            by_cases h : j = k
            · subst h; simp [sq]
            · have h' : k ≠ j := fun hc => h hc.symm
              simp [h, h']
          rw [Finset.sum_congr rfl (fun k _ => hinner k), Finset.sum_ite_eq']
          simp

/-- Complex unitary matrix preserves Hermitian squared norm: `‖U v‖₂² = ‖v‖₂²`. -/
lemma cDotProd_cMatVec_unitary {n : ℕ} (U : Fin n → Fin n → ℂ)
    (hU : IsComplexUnitary U) (x y : Fin n → ℂ) :
    cDotProd (cMatVec U x) (cMatVec U y) = cDotProd x y := by
  unfold cDotProd cMatVec
  have h1 : ∀ i : Fin n,
      starRingEnd ℂ (∑ j : Fin n, U i j * x j) * (∑ k : Fin n, U i k * y k) =
        ∑ j : Fin n, ∑ k : Fin n,
          (starRingEnd ℂ (U i j) * U i k) * (starRingEnd ℂ (x j) * y k) := by
    intro i
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_mul]
    ring
  calc
    ∑ i : Fin n, starRingEnd ℂ (∑ j : Fin n, U i j * x j) * (∑ k : Fin n, U i k * y k)
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (starRingEnd ℂ (U i j) * U i k) * (starRingEnd ℂ (x j) * y k) :=
          Finset.sum_congr rfl (fun i _ => h1 i)
    _ = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
            (starRingEnd ℂ (U i j) * U i k) * (starRingEnd ℂ (x j) * y k) :=
          Finset.sum_comm
    _ = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n,
            (starRingEnd ℂ (U i j) * U i k) * (starRingEnd ℂ (x j) * y k) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ j : Fin n, ∑ k : Fin n,
            (∑ i : Fin n, starRingEnd ℂ (U i j) * U i k) * (starRingEnd ℂ (x j) * y k) :=
          Finset.sum_congr rfl (fun j _ =>
            Finset.sum_congr rfl (fun k _ => (Finset.sum_mul _ _ _).symm))
    _ = ∑ j : Fin n, ∑ k : Fin n,
            (if j = k then (1 : ℂ) else 0) * (starRingEnd ℂ (x j) * y k) :=
          Finset.sum_congr rfl (fun j _ =>
            Finset.sum_congr rfl (fun k _ => by rw [hU.1 j k]))
    _ = ∑ j : Fin n, starRingEnd ℂ (x j) * y j := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have hinner : ∀ k : Fin n,
              (if j = k then (1 : ℂ) else 0) * (starRingEnd ℂ (x j) * y k) =
                if k = j then starRingEnd ℂ (x j) * y j else 0 := by
            intro k
            by_cases h : j = k
            · subst h; simp
            · have h' : k ≠ j := fun hc => h hc.symm
              simp [h, h']
          rw [Finset.sum_congr rfl (fun k _ => hinner k), Finset.sum_ite_eq']
          simp

end LinearAlgebraHelpers

/-! ## Section 2: Continuous Gauge Actions (`U(1) × ℝ₊ × HW`) -/

section GaugeActions

/-- Complex unit-circle phase factor `e^{iθ}`. -/
noncomputable def phaseFactor (θ : ℝ) : ℂ :=
  Complex.exp (↑θ * Complex.I)

/-- Continuous four-parameter gauge tuple `(gain, phase, freqRamp, delayStep)`. -/
structure GaugeParams where
  gain : ℝ
  phase : ℝ
  freqRamp : ℝ
  delayStep : ℤ
  hgain : 0 < gain

/-- Complex norm-squared of `phaseFactor θ` is identically `1`. -/
lemma normSq_phaseFactor (θ : ℝ) : Complex.normSq (phaseFactor θ) = 1 := by
  unfold phaseFactor
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- Phase factor composition law: `phaseFactor θ₁ * phaseFactor θ₂ = phaseFactor (θ₁ + θ₂)`. -/
lemma phaseFactor_mul (θ₁ θ₂ : ℝ) :
    phaseFactor θ₁ * phaseFactor θ₂ = phaseFactor (θ₁ + θ₂) := by
  unfold phaseFactor
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Phase factor inverse law: `phaseFactor θ * phaseFactor (-θ) = 1`. -/
lemma phaseFactor_inv (θ : ℝ) : phaseFactor θ * phaseFactor (-θ) = 1 := by
  rw [phaseFactor_mul, add_neg_cancel]
  unfold phaseFactor
  simp

/-- Apply `U(1) × ℝ₊ × phase-ramp` action on a length-`n` complex vector with cyclic index shift. -/
noncomputable def applyGauge {n : ℕ} [NeZero n] (g : GaugeParams) (x : Fin n → ℂ) : Fin n → ℂ :=
  fun k =>
    (g.gain : ℂ) * phaseFactor (g.phase + g.freqRamp * (k : ℝ)) *
      x ⟨Int.natMod ((k : ℤ) - g.delayStep) n,
        Int.natMod_lt (NeZero.ne n)⟩

/-- `U(1)` phase rotation preserves `cSqNorm`. -/
lemma cSqNorm_phase_invariance {n : ℕ} (θ : ℝ) (x : Fin n → ℂ) :
    cSqNorm (fun k => phaseFactor θ * x k) = cSqNorm x := by
  unfold cSqNorm
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_mul, normSq_phaseFactor, one_mul]

/-- Linear phase ramp `k ↦ phaseFactor (θ + ω * k) * x k` preserves `cSqNorm`. -/
lemma cSqNorm_ramp_invariance {n : ℕ} (θ ω : ℝ) (x : Fin n → ℂ) :
    cSqNorm (fun k => phaseFactor (θ + ω * (k : ℝ)) * x k) = cSqNorm x := by
  unfold cSqNorm
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_mul, normSq_phaseFactor, one_mul]

end GaugeActions

/-! ## Section 3: Gaussian Capacity, MMSE, and Real Logarithm Bounds -/

section GaussianInfoTheory

/-- Complex Gaussian capacity per complex chip `log (1 + snr)` (in nats). -/
noncomputable def gaussCap (snr : ℝ) : ℝ :=
  Real.log (1 + snr)

/-- Complex Gaussian MMSE factor `1 / (1 + snr)`. -/
noncomputable def gaussMMSE (snr : ℝ) : ℝ :=
  1 / (1 + snr)

/-- Binary symmetric-pair Gaussian KL divergence kernel `(1 / 2) * (a - 1 - log a)`. -/
noncomputable def gaussScaleKL (a : ℝ) : ℝ :=
  (a - 1 - Real.log a) / 2

lemma gaussCap_pos {snr : ℝ} (hsnr : 0 < snr) : 0 < gaussCap snr :=
  Real.log_pos (by linarith)

lemma gaussMMSE_pos {snr : ℝ} (hsnr : 0 ≤ snr) : 0 < gaussMMSE snr := by
  unfold gaussMMSE
  positivity

lemma gaussMMSE_lt_one {snr : ℝ} (hsnr : 0 < snr) : gaussMMSE snr < 1 := by
  unfold gaussMMSE
  rw [div_lt_one (by linarith)]
  linarith

/-- Fundamental inequality `log x ≤ x - 1` for `0 < x`. -/
lemma log_le_sub_one {x : ℝ} (hx : 0 < x) : Real.log x ≤ x - 1 :=
  Real.log_le_sub_one_of_pos hx

/-- Nonnegativity of scale KL `(a - 1 - log a) / 2 ≥ 0` for `a > 0`. -/
lemma gaussScaleKL_nonneg {a : ℝ} (ha : 0 < a) : 0 ≤ gaussScaleKL a := by
  unfold gaussScaleKL
  have h := log_le_sub_one ha
  linarith

end GaussianInfoTheory

/-! ## Section 4: Square-ADC Quantization & Leading Slope Kernel -/

section QuantizationHelpers

/-- Leading square-ADC excess variance slope:
`c_ADC(Δ, R, s) = Δ² * (1 - exp (-R) + exp (-R) / (1 + s)²) / 6`. -/
noncomputable def adcLeadingSlope (Δ R s : ℝ) : ℝ :=
  Δ ^ 2 * (1 - Real.exp (-R) + Real.exp (-R) / (1 + s) ^ 2) / 6

lemma adcLeadingSlope_nonneg (Δ R s : ℝ) (hR : 0 ≤ R) :
    0 ≤ adcLeadingSlope Δ R s := by
  unfold adcLeadingSlope
  have hexp : Real.exp (-R) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1 : 0 ≤ 1 - Real.exp (-R) := sub_nonneg.mpr hexp
  have h2 : 0 ≤ Real.exp (-R) / (1 + s) ^ 2 := by positivity
  have h3 : 0 ≤ Δ ^ 2 := sq_nonneg Δ
  positivity

lemma adcLeadingSlope_pos {Δ R s : ℝ} (hΔ : Δ ≠ 0) (hR : 0 < R) :
    0 < adcLeadingSlope Δ R s := by
  unfold adcLeadingSlope
  have hexp : Real.exp (-R) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1 : 0 < 1 - Real.exp (-R) := sub_pos.mpr hexp
  have h2 : 0 ≤ Real.exp (-R) / (1 + s) ^ 2 := by positivity
  have h3 : 0 < Δ ^ 2 := sq_pos_of_ne_zero hΔ
  positivity

/-- At `R = 0` (`exp (-0) = 1`), the ADC slope simplifies to `Δ² / (6 * (1 + s)²)`. -/
lemma adcLeadingSlope_zero_rate (Δ s : ℝ) :
    adcLeadingSlope Δ 0 s = Δ ^ 2 / (6 * (1 + s) ^ 2) := by
  unfold adcLeadingSlope
  simp only [neg_zero, Real.exp_zero, sub_self, zero_add, div_eq_mul_inv, one_mul, mul_inv]
  ring

end QuantizationHelpers

/-! ## Section 5: Cyclic Autocorrelation (CAF) & Fourth-Order Cumulants -/

section CyclostationaryMoments

/-- Two-channel cyclic second-order correlation slice `M₂(i, j)`. -/
def cafSlice2 {m : ℕ} (H : Fin m → Fin m → ℂ) (P : Fin m → ℝ) (i j : Fin m) : ℂ :=
  ∑ k : Fin m, H i k * (P k : ℂ) * starRingEnd ℂ (H j k)

/-- Diagonal cyclic fourth-order cumulant tensor entry `κ₄` for two-view mixing `H`. -/
def cumulant4Slice {m : ℕ} (H : Fin m → Fin m → ℂ) (κ : Fin m → ℝ)
    (i₁ i₂ j₁ j₂ : Fin m) : ℂ :=
  ∑ k : Fin m, (κ k : ℂ) * H i₁ k * H i₂ k *
    starRingEnd ℂ (H j₁ k) * starRingEnd ℂ (H j₂ k)

/-- Two-by-two determinant for complex 2-view mixing matrices. -/
def det2C (A : Fin 2 → Fin 2 → ℂ) : ℂ :=
  A 0 0 * A 1 1 - A 0 1 * A 1 0

/-- Two-by-two determinant for real 2-view mixing matrices. -/
def det2R (A : Fin 2 → Fin 2 → ℝ) : ℝ :=
  A 0 0 * A 1 1 - A 0 1 * A 1 0

lemma det2R_mul (A B : Fin 2 → Fin 2 → ℝ) :
    det2R (matMul A B) = det2R A * det2R B := by
  unfold det2R matMul
  simp [Fin.sum_univ_two]
  ring

lemma det2C_mul (A B : Fin 2 → Fin 2 → ℂ) :
    det2C (cMatMul A B) = det2C A * det2C B := by
  unfold det2C cMatMul
  simp [Fin.sum_univ_two]
  ring

end CyclostationaryMoments

/-! ## Section 6: Closed Real Intervals & Dyadic Outward Bounds -/

section IntervalHelpers

/-- Closed real interval `[lo, hi]` with proof `lo ≤ hi`. -/
structure ClosedInterval where
  lo : ℝ
  hi : ℝ
  hle : lo ≤ hi

/-- Membership predicate `x ∈ [I.lo, I.hi]`. -/
def ClosedInterval.mem (I : ClosedInterval) (x : ℝ) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

/-- Interval width `I.hi - I.lo ≥ 0`. -/
def ClosedInterval.width (I : ClosedInterval) : ℝ :=
  I.hi - I.lo

lemma ClosedInterval.width_nonneg (I : ClosedInterval) : 0 ≤ I.width :=
  sub_nonneg.mpr I.hle

/-- Intersection of two overlapping intervals. -/
def ClosedInterval.inter (I J : ClosedInterval)
    (h : max I.lo J.lo ≤ min I.hi J.hi) : ClosedInterval where
  lo := max I.lo J.lo
  hi := min I.hi J.hi
  hle := h

lemma ClosedInterval.mem_inter_iff (I J : ClosedInterval)
    (h : max I.lo J.lo ≤ min I.hi J.hi) (x : ℝ) :
    (I.inter J h).mem x ↔ I.mem x ∧ J.mem x := by
  unfold ClosedInterval.mem ClosedInterval.inter
  simp [le_min_iff, max_le_iff]
  tauto

/-- Outward rounding radius from a rational/dyadic grid of step `2^(-k)`. -/
noncomputable def dyadicOutwardBound (center radius : ℝ) : ClosedInterval :=
  ⟨center - |radius|, center + |radius|, by linarith [abs_nonneg radius]⟩

lemma mem_dyadicOutwardBound (center radius x : ℝ) (hx : |x - center| ≤ |radius|) :
    (dyadicOutwardBound center radius).mem x := by
  unfold dyadicOutwardBound ClosedInterval.mem
  rw [abs_le] at hx
  constructor <;> linarith

end IntervalHelpers

/-! ## Section 7: Stage 0 Axiom Self-Check -/

#print axioms dotProd_le_vecNorm_mul
#print axioms frobSqNorm_matMul_le
#print axioms vecSqNorm_matVec_orthogonal
#print axioms cDotProd_cMatVec_unitary
#print axioms normSq_phaseFactor
#print axioms phaseFactor_mul
#print axioms cSqNorm_ramp_invariance
#print axioms gaussScaleKL_nonneg
#print axioms adcLeadingSlope_pos
#print axioms det2C_mul
#print axioms ClosedInterval.mem_inter_iff

end UMT3
