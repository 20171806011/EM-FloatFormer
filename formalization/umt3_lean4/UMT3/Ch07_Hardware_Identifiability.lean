/-
Copyright (c) 2026 UMT-3 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-3 Contributors
-/
module

public import UMT3.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# UMT-3 Chapter 7: Hardware Mixing, Single-Mixture Impossibility,
  and Two-View Identifiability

Formalization of Track M3 claims `H1`–`H3` and `I1`–`I5`:
- `H1`: Augmented IQ image mixing `A_f = D_f M` (and `M D_f`), cyclic second- and fourth-order
  Kronecker transfer laws, and nonzero-cycle stationary noise cancellation.
- `H2`: Device-independent CAF loop similarity `L̃ = A_a L A_a⁻¹` (characteristic polynomial
  and trace invariance) and fourth-order characteristic tensor ratio
  `J̃ = (A_a ⊗ A_b) J (A_a ⊗ A_b)⁻¹`.
- `H3`: Two-sided conditioning bounds `h_- (‖α‖ - ‖β‖) ≤ σ_min(A_f)` and
  `‖A_f‖ ≤ h_+ (‖α‖ + ‖β‖)`, explicit inverse/product perturbation calculus (25),
  singular kernel boundaries, and absolute source/device gauge ambiguity.
- `I1` (`IMPOSSIBLE`): Law-level non-separability of a single unrestricted complex mixture
  (both proper Gaussian covariance splitting and distinct-cycle non-Gaussian source regrouping).
- `I2`: Exact two-view finite identifiability criterion (even/odd normal forms, 2×2 adjugate
  identity, connectedness + nonscalar similarity or 2D congruence span ↔ unique column lines
  up to one global exchange, including rank-1 weak links).
- `I3`: Local contraction basin (31)–(32), quadratic Newton convergence, projector/separation
  error bounds (33), and empirical fourth-cumulant error bridge.
- `I4`: All-cycle flat-channel criterion, traceless square identity `D² = zI`, closed-form
  projectors `P_± = (I ± D/γ)/2`, perturbation bounds, unitary ambiguity converse, and
  off-grid DFT detection.
- `I5`: Lifted bilinear equations (34) as a real isometry, cycle holonomy solvability iff `d ≠ 1`,
  and row-selection conditioning gap.
-/

@[expose] public section

namespace UMT3.Ch07

open scoped BigOperators
open UMT3

/-! ## Section 1: Two-by-Two Complex Matrix, Adjugate, Inverse, and Operator Bounds -/

section MatrixKernels

lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨v, hv⟩
  rcases v with _ | _ | _
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right hv))

lemma fin2_zero_ne_one : (0 : Fin 2) ≠ (1 : Fin 2) := by decide

lemma fin2_one_ne_zero : (1 : Fin 2) ≠ (0 : Fin 2) := by decide

/-- Complex conjugate transpose `Aᴴ` of a matrix `Fin m → Fin p → ℂ`. -/
def cAdj {m p : ℕ} (A : Fin m → Fin p → ℂ) : Fin p → Fin m → ℂ :=
  fun i j => starRingEnd ℂ (A j i)

/-- `n × n` complex identity matrix. -/
def cId (n : ℕ) : Fin n → Fin n → ℂ :=
  fun i j => if i = j then 1 else 0

/-- `2 × 2` complex matrix from explicit entries `[[a, b], [c, d]]`. -/
def mat2C (a b c d : ℂ) : Fin 2 → Fin 2 → ℂ :=
  fun i j => if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

@[simp] lemma mat2C_00 (a b c d : ℂ) : mat2C a b c d 0 0 = a := rfl
@[simp] lemma mat2C_01 (a b c d : ℂ) : mat2C a b c d 0 1 = b := rfl
@[simp] lemma mat2C_10 (a b c d : ℂ) : mat2C a b c d 1 0 = c := rfl
@[simp] lemma mat2C_11 (a b c d : ℂ) : mat2C a b c d 1 1 = d := rfl

/-- `2 × 2` complex diagonal matrix `diag(d₀, d₁)`. -/
def cDiag2 (d₀ d₁ : ℂ) : Fin 2 → Fin 2 → ℂ :=
  mat2C d₀ 0 0 d₁

/-- Rank-1 coordinate selector `E_{rr}` for `r : Fin 2`. -/
def cEjj (r : Fin 2) : Fin 2 → Fin 2 → ℂ :=
  fun i j => if i = r ∧ j = r then 1 else 0

/-- Trace of an `n × n` complex matrix. -/
def cTrace {n : ℕ} (A : Fin n → Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, A i i

/-- Classical `2 × 2` adjugate matrix `adj(A)`. -/
def adj2C (A : Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  mat2C (A 1 1) (-A 0 1) (-A 1 0) (A 0 0)

/-- Explicit inverse `(det A)⁻¹ * adj(A)` for `2 × 2` complex matrices. -/
noncomputable def inv2C (A : Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  fun i j => (det2C A)⁻¹ * adj2C A i j

/-- Squared Frobenius norm of a complex matrix. -/
def cFrobSq {m p : ℕ} (A : Fin m → Fin p → ℂ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin p, Complex.normSq (A i j)

/-- Frobenius norm of a complex matrix. -/
noncomputable def cFrob {m p : ℕ} (A : Fin m → Fin p → ℂ) : ℝ :=
  Real.sqrt (cFrobSq A)

/-- Kronecker product `A ⊗ B` indexed on `Fin 2 × Fin 2`. -/
def kron2 (A B : Fin 2 → Fin 2 → ℂ) : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℂ :=
  fun p q => A p.1 q.1 * B p.2 q.2

/-- General matrix multiplication over arbitrary finite index types `ι₁, ι₂, ι₃`. -/
def gMatMul {ι₁ ι₂ ι₃ : Type*} [Fintype ι₂]
    (B : ι₁ → ι₂ → ℂ) (A : ι₂ → ι₃ → ℂ) : ι₁ → ι₃ → ℂ :=
  fun i k => ∑ j : ι₂, B i j * A j k

/-- General matrix adjoint over finite index types. -/
def gAdj {ι₁ ι₂ : Type*} (A : ι₁ → ι₂ → ℂ) : ι₂ → ι₁ → ℂ :=
  fun i j => starRingEnd ℂ (A j i)

/-- General matrix trace over a finite index type. -/
def gTrace {ι : Type*} [Fintype ι] (A : ι → ι → ℂ) : ℂ :=
  ∑ i : ι, A i i

/-- General identity matrix over a finite index type with decidable equality. -/
def gId (ι : Type*) [DecidableEq ι] : ι → ι → ℂ :=
  fun i j => if i = j then 1 else 0

/-- Lower spectral gain bound `σ_min(A) ≥ s` (`0 ≤ s` and `∀ v, s² ‖v‖² ≤ ‖A v‖²`). -/
def HasLowerGain {m p : ℕ} (A : Fin m → Fin p → ℂ) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∀ v : Fin p → ℂ, s ^ 2 * cSqNorm v ≤ cSqNorm (cMatVec A v)

/-- Upper spectral operator norm bound `‖A‖₂ ≤ M` (`0 ≤ M` and `∀ v, ‖A v‖² ≤ M² ‖v‖²`). -/
def HasUpperBound {m p : ℕ} (A : Fin m → Fin p → ℂ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ v : Fin p → ℂ, cSqNorm (cMatVec A v) ≤ M ^ 2 * cSqNorm v

/-- Sequential matrix product `∏ L` via `cMatMul` (in list order). -/
def matListProd (n : ℕ) : List (Fin n → Fin n → ℂ) → (Fin n → Fin n → ℂ)
  | [] => cId n
  | A :: L => cMatMul A (matListProd n L)

@[simp] lemma cId_zero_zero : cId 2 0 0 = 1 := rfl
@[simp] lemma cId_zero_one : cId 2 0 1 = 0 := by simp [cId]
@[simp] lemma cId_one_zero : cId 2 1 0 = 0 := by simp [cId]
@[simp] lemma cId_one_one : cId 2 1 1 = 1 := rfl

@[simp] lemma cEjj0_00 : cEjj 0 0 0 = 1 := rfl
@[simp] lemma cEjj0_01 : cEjj 0 0 1 = 0 := by simp [cEjj]
@[simp] lemma cEjj0_10 : cEjj 0 1 0 = 0 := by simp [cEjj]
@[simp] lemma cEjj0_11 : cEjj 0 1 1 = 0 := by simp [cEjj]

@[simp] lemma cEjj1_00 : cEjj 1 0 0 = 0 := by simp [cEjj]
@[simp] lemma cEjj1_01 : cEjj 1 0 1 = 0 := by simp [cEjj]
@[simp] lemma cEjj1_10 : cEjj 1 1 0 = 0 := by simp [cEjj]
@[simp] lemma cEjj1_11 : cEjj 1 1 1 = 1 := rfl

lemma cFrobSq_nonneg {m p : ℕ} (A : Fin m → Fin p → ℂ) : 0 ≤ cFrobSq A :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))

lemma cMatMul_assoc {d₁ d₂ d₃ d₄ : ℕ}
    (A : Fin d₁ → Fin d₂ → ℂ) (B : Fin d₂ → Fin d₃ → ℂ) (C : Fin d₃ → Fin d₄ → ℂ) :
    cMatMul (cMatMul A B) C = cMatMul A (cMatMul B C) := by
  funext i l
  unfold cMatMul
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))

lemma cMatMul_cId_left {m p : ℕ} (A : Fin m → Fin p → ℂ) :
    cMatMul (cId m) A = A := by
  funext i j
  unfold cMatMul cId
  have h1 : ∀ k : Fin m, (if i = k then (1 : ℂ) else 0) * A k j =
      if k = i then A i j else 0 := by
    intro k
    by_cases hk : i = k
    · subst hk; simp
    · have hk' : k ≠ i := fun h => hk h.symm
      simp only [hk, hk', ↓reduceIte, zero_mul]
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_ite_eq']
  simp

lemma cMatMul_cId_right {m p : ℕ} (A : Fin m → Fin p → ℂ) :
    cMatMul A (cId p) = A := by
  funext i j
  unfold cMatMul cId
  have h1 : ∀ k : Fin p, A i k * (if k = j then (1 : ℂ) else 0) =
      if k = j then A i j else 0 := by
    intro k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_ite_eq']
  simp

lemma cMatVec_cMatMul {m r p : ℕ} (B : Fin m → Fin r → ℂ) (A : Fin r → Fin p → ℂ)
    (v : Fin p → ℂ) :
    cMatVec (cMatMul B A) v = cMatVec B (cMatVec A v) := by
  funext i
  unfold cMatVec cMatMul
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))

lemma cMatVec_cId {n : ℕ} (v : Fin n → ℂ) : cMatVec (cId n) v = v := by
  funext i
  unfold cMatVec cId
  have h1 : ∀ k : Fin n, (if i = k then (1 : ℂ) else 0) * v k = if k = i then v i else 0 := by
    intro k
    by_cases hk : i = k
    · subst hk; simp
    · have hk' : k ≠ i := fun h => hk h.symm
      simp only [hk, hk', ↓reduceIte, zero_mul]
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_ite_eq']
  simp

lemma cMatMul_inv2C_left {A : Fin 2 → Fin 2 → ℂ} (hdet : det2C A ≠ 0) :
    cMatMul (inv2C A) A = cId 2 := by
  have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := hdet
  funext i j
  unfold cMatMul inv2C adj2C det2C
  rw [Fin.sum_univ_two]
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
  · rw [cId_zero_zero, mat2C_00, mat2C_01]
    calc
      (A 0 0 * A 1 1 - A 0 1 * A 1 0)⁻¹ * A 1 1 * A 0 0 +
          (A 0 0 * A 1 1 - A 0 1 * A 1 0)⁻¹ * -A 0 1 * A 1 0
          = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (A 0 0 * A 1 1 - A 0 1 * A 1 0)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hdet'
  · rw [cId_zero_one, mat2C_00, mat2C_01]; ring
  · rw [cId_one_zero, mat2C_10, mat2C_11]; ring
  · rw [cId_one_one, mat2C_10, mat2C_11]
    calc
      (A 0 0 * A 1 1 - A 0 1 * A 1 0)⁻¹ * -A 1 0 * A 0 1 +
          (A 0 0 * A 1 1 - A 0 1 * A 1 0)⁻¹ * A 0 0 * A 1 1
          = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (A 0 0 * A 1 1 - A 0 1 * A 1 0)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hdet'

lemma cMatMul_inv2C_right {A : Fin 2 → Fin 2 → ℂ} (hdet : det2C A ≠ 0) :
    cMatMul A (inv2C A) = cId 2 := by
  have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := hdet
  funext i j
  unfold cMatMul inv2C adj2C det2C
  rw [Fin.sum_univ_two]
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
  · rw [cId_zero_zero, mat2C_00, mat2C_10]
    calc
      A 0 0 * ((A 0 0 * A 1 1 - A 0 1 * A 1 0)⁻¹ * A 1 1) +
          A 0 1 * ((A 0 0 * A 1 1 - A 0 1 * A 1 0)⁻¹ * -A 1 0)
          = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (A 0 0 * A 1 1 - A 0 1 * A 1 0)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hdet'
  · rw [cId_zero_one, mat2C_01, mat2C_11]; ring
  · rw [cId_one_zero, mat2C_00, mat2C_10]; ring
  · rw [cId_one_one, mat2C_01, mat2C_11]
    calc
      A 1 0 * ((A 0 0 * A 1 1 - A 0 1 * A 1 0)⁻¹ * -A 0 1) +
          A 1 1 * ((A 0 0 * A 1 1 - A 0 1 * A 1 0)⁻¹ * A 0 0)
          = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (A 0 0 * A 1 1 - A 0 1 * A 1 0)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hdet'

lemma det2C_of_cMatMul_eq_cId {A B : Fin 2 → Fin 2 → ℂ} (h : cMatMul A B = cId 2) :
    det2C A ≠ 0 := by
  intro h0
  have hdet : det2C (cMatMul A B) = det2C (cId 2) := congrArg det2C h
  rw [det2C_mul, h0, zero_mul] at hdet
  have hid : det2C (cId 2) = 1 := by
    unfold det2C
    rw [cId_zero_zero, cId_one_one, cId_zero_one, cId_one_zero]
    ring
  rw [hid] at hdet
  exact zero_ne_one hdet

lemma inv2C_unique_of_right {A B : Fin 2 → Fin 2 → ℂ} (h : cMatMul A B = cId 2) :
    B = inv2C A := by
  have hdet : det2C A ≠ 0 := det2C_of_cMatMul_eq_cId h
  calc
    B = cMatMul (cId 2) B := (cMatMul_cId_left B).symm
    _ = cMatMul (cMatMul (inv2C A) A) B := by rw [cMatMul_inv2C_left hdet]
    _ = cMatMul (inv2C A) (cMatMul A B) := cMatMul_assoc _ _ _
    _ = cMatMul (inv2C A) (cId 2) := by rw [h]
    _ = inv2C A := cMatMul_cId_right _

lemma det2C_cAdj (A : Fin 2 → Fin 2 → ℂ) :
    det2C (cAdj A) = starRingEnd ℂ (det2C A) := by
  unfold det2C cAdj
  simp only [map_sub, map_mul]
  ring

lemma cAdj_cMatMul {m r p : ℕ} (B : Fin m → Fin r → ℂ) (A : Fin r → Fin p → ℂ) :
    cAdj (cMatMul B A) = cMatMul (cAdj A) (cAdj B) := by
  funext i j
  unfold cAdj cMatMul
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_mul, mul_comm]

lemma cTrace_cMatMul_comm {m p : ℕ} (A : Fin m → Fin p → ℂ) (B : Fin p → Fin m → ℂ) :
    cTrace (cMatMul A B) = cTrace (cMatMul B A) := by
  unfold cTrace cMatMul
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => mul_comm _ _))

lemma gMatMul_assoc {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₂] [Fintype ι₃]
    (A : ι₁ → ι₂ → ℂ) (B : ι₂ → ι₃ → ℂ) (C : ι₃ → ι₄ → ℂ) :
    gMatMul (gMatMul A B) C = gMatMul A (gMatMul B C) := by
  funext i l
  unfold gMatMul
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))

lemma gMatMul_gId_left {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (A : ι₁ → ι₂ → ℂ) : gMatMul (gId ι₁) A = A := by
  funext i j
  unfold gMatMul gId
  have h1 : ∀ k : ι₁, (if i = k then (1 : ℂ) else 0) * A k j =
      if k = i then A i j else 0 := by
    intro k
    by_cases hk : i = k
    · subst hk; simp
    · have hk' : k ≠ i := fun h => hk h.symm
      simp only [hk, hk', ↓reduceIte, zero_mul]
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_ite_eq']
  simp

lemma gMatMul_gId_right {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    (A : ι₁ → ι₂ → ℂ) : gMatMul A (gId ι₂) = A := by
  funext i j
  unfold gMatMul gId
  have h1 : ∀ k : ι₂, A i k * (if k = j then (1 : ℂ) else 0) =
      if k = j then A i j else 0 := by
    intro k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_ite_eq']
  simp

lemma gTrace_gMatMul_comm {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : ι₁ → ι₂ → ℂ) (B : ι₂ → ι₁ → ℂ) :
    gTrace (gMatMul A B) = gTrace (gMatMul B A) := by
  unfold gTrace gMatMul
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => mul_comm _ _))

lemma cSqNorm_add_sqrt_le {n : ℕ} (x y : Fin n → ℂ) :
    Real.sqrt (cSqNorm (fun i => x i + y i)) ≤
      Real.sqrt (cSqNorm x) + Real.sqrt (cSqNorm y) := by
  have hx : 0 ≤ cSqNorm x := cSqNorm_nonneg x
  have hy : 0 ≤ cSqNorm y := cSqNorm_nonneg y
  have hxy : 0 ≤ Real.sqrt (cSqNorm x) + Real.sqrt (cSqNorm y) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine Real.sqrt_le_iff.mpr ⟨hxy, ?_⟩
  have hsum_x : (∑ i : Fin n, Complex.normSq (x i)) = cSqNorm x := rfl
  have hsum_y : (∑ i : Fin n, Complex.normSq (y i)) = cSqNorm y := rfl
  have hexp : ∀ i : Fin n,
      Complex.normSq (x i + y i) =
        Complex.normSq (x i) + Complex.normSq (y i) +
          2 * ((x i).re * (y i).re + (x i).im * (y i).im) := by
    intro i
    rw [Complex.normSq_add]
    congr 1
    congr 1
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hsum_add : cSqNorm (fun i => x i + y i) =
      cSqNorm x + cSqNorm y + 2 * ∑ i : Fin n, ((x i).re * (y i).re + (x i).im * (y i).im) := by
    unfold cSqNorm
    rw [Finset.sum_congr rfl (fun i _ => hexp i), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have hdot : ∑ i : Fin n, ((x i).re * (y i).re + (x i).im * (y i).im) ≤
      Real.sqrt (cSqNorm x) * Real.sqrt (cSqNorm y) := by
    let u : Fin n × Fin 2 → ℝ := fun p => if p.2 = 0 then (x p.1).re else (x p.1).im
    let v : Fin n × Fin 2 → ℝ := fun p => if p.2 = 0 then (y p.1).re else (y p.1).im
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin 2)) u v
    have hsum_uv : ∑ p : Fin n × Fin 2, u p * v p =
        ∑ i : Fin n, ((x i).re * (y i).re + (x i).im * (y i).im) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Fin.sum_univ_two]
      simp [u, v]
    have hsum_uu : ∑ p : Fin n × Fin 2, (u p) ^ 2 = cSqNorm x := by
      rw [Fintype.sum_prod_type, ← hsum_x]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Fin.sum_univ_two]
      simp [u, Complex.normSq_apply, sq]
    have hsum_vv : ∑ p : Fin n × Fin 2, (v p) ^ 2 = cSqNorm y := by
      rw [Fintype.sum_prod_type, ← hsum_y]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Fin.sum_univ_two]
      simp [v, Complex.normSq_apply, sq]
    rw [hsum_uv, hsum_uu, hsum_vv] at hcs
    have hle_sq : (∑ i : Fin n, ((x i).re * (y i).re + (x i).im * (y i).im)) ^ 2 ≤
        (Real.sqrt (cSqNorm x) * Real.sqrt (cSqNorm y)) ^ 2 := by
      calc
        (∑ i : Fin n, ((x i).re * (y i).re + (x i).im * (y i).im)) ^ 2
            ≤ cSqNorm x * cSqNorm y := hcs
        _ = (Real.sqrt (cSqNorm x)) ^ 2 * (Real.sqrt (cSqNorm y)) ^ 2 := by
            rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
        _ = (Real.sqrt (cSqNorm x) * Real.sqrt (cSqNorm y)) ^ 2 := by ring
    have hr := Real.le_sqrt_of_sq_le hle_sq
    rwa [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hr
  have hsq_rhs : (Real.sqrt (cSqNorm x) + Real.sqrt (cSqNorm y)) ^ 2 =
      cSqNorm x + cSqNorm y + 2 * (Real.sqrt (cSqNorm x) * Real.sqrt (cSqNorm y)) := by
    rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
    ring
  rw [hsum_add, hsq_rhs]
  linarith

lemma hasUpperBound_cId (n : ℕ) : HasUpperBound (cId n) 1 := by
  refine ⟨zero_le_one, fun v => ?_⟩
  rw [cMatVec_cId, one_pow, one_mul]

lemma hasUpperBound_cEjj (r : Fin 2) : HasUpperBound (cEjj r) 1 := by
  refine ⟨zero_le_one, fun v => ?_⟩
  unfold cSqNorm cMatVec
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rcases fin2_eq_zero_or_one r with rfl | rfl
  · rw [cEjj0_00, cEjj0_01, cEjj0_10, cEjj0_11]
    simp only [one_mul, zero_mul, add_zero, Complex.normSq_zero]
    linarith [Complex.normSq_nonneg (v 1)]
  · rw [cEjj1_00, cEjj1_01, cEjj1_10, cEjj1_11]
    simp only [one_mul, zero_mul, zero_add, Complex.normSq_zero]
    linarith [Complex.normSq_nonneg (v 0)]

lemma hasUpperBound_of_cFrob {m p : ℕ} (A : Fin m → Fin p → ℂ) :
    HasUpperBound A (cFrob A) := by
  refine ⟨Real.sqrt_nonneg _, fun v => ?_⟩
  have hcs : ∀ i : Fin m,
      Complex.normSq (cMatVec A v i) ≤
        (∑ j : Fin p, Complex.normSq (A i j)) * cSqNorm v := by
    intro i
    unfold cMatVec cSqNorm
    have hnorm : ‖∑ j : Fin p, A i j * v j‖ ≤ ∑ j : Fin p, ‖A i j‖ * ‖v j‖ := by
      calc
        ‖∑ j : Fin p, A i j * v j‖ ≤ ∑ j : Fin p, ‖A i j * v j‖ := norm_sum_le _ _
        _ = ∑ j : Fin p, ‖A i j‖ * ‖v j‖ :=
          Finset.sum_congr rfl (fun j _ => Complex.norm_mul _ _)
    have hsq1 : Complex.normSq (∑ j : Fin p, A i j * v j) = ‖∑ j : Fin p, A i j * v j‖ ^ 2 :=
      Complex.normSq_eq_norm_sq _
    have hsq2 : (∑ j : Fin p, ‖A i j‖ * ‖v j‖) ^ 2 ≤
        (∑ j : Fin p, ‖A i j‖ ^ 2) * (∑ j : Fin p, ‖v j‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖) (fun j => ‖v j‖)
    have hsq3 : ‖∑ j : Fin p, A i j * v j‖ ^ 2 ≤ (∑ j : Fin p, ‖A i j‖ * ‖v j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hA : (∑ j : Fin p, ‖A i j‖ ^ 2) = ∑ j : Fin p, Complex.normSq (A i j) :=
      Finset.sum_congr rfl (fun j _ => (Complex.normSq_eq_norm_sq _).symm)
    have hv : (∑ j : Fin p, ‖v j‖ ^ 2) = ∑ j : Fin p, Complex.normSq (v j) :=
      Finset.sum_congr rfl (fun j _ => (Complex.normSq_eq_norm_sq _).symm)
    rw [hA, hv] at hsq2
    linarith
  calc
    cSqNorm (cMatVec A v) = ∑ i : Fin m, Complex.normSq (cMatVec A v i) := rfl
    _ ≤ ∑ i : Fin m, (∑ j : Fin p, Complex.normSq (A i j)) * cSqNorm v :=
        Finset.sum_le_sum (fun i _ => hcs i)
    _ = cFrobSq A * cSqNorm v := by
        unfold cFrobSq
        rw [← Finset.sum_mul]
    _ = (cFrob A) ^ 2 * cSqNorm v := by
        unfold cFrob
        rw [Real.sq_sqrt (cFrobSq_nonneg A)]

lemma hasUpperBound_cMatMul {m r p : ℕ}
    {B : Fin m → Fin r → ℂ} {A : Fin r → Fin p → ℂ} {M_B M_A : ℝ}
    (hB : HasUpperBound B M_B) (hA : HasUpperBound A M_A) :
    HasUpperBound (cMatMul B A) (M_B * M_A) := by
  refine ⟨mul_nonneg hB.1 hA.1, fun v => ?_⟩
  rw [cMatVec_cMatMul]
  calc
    cSqNorm (cMatVec B (cMatVec A v)) ≤ M_B ^ 2 * cSqNorm (cMatVec A v) := hB.2 _
    _ ≤ M_B ^ 2 * (M_A ^ 2 * cSqNorm v) :=
        mul_le_mul_of_nonneg_left (hA.2 v) (sq_nonneg _)
    _ = (M_B * M_A) ^ 2 * cSqNorm v := by ring

lemma hasUpperBound_add {m p : ℕ}
    {A B : Fin m → Fin p → ℂ} {M_A M_B : ℝ}
    (hA : HasUpperBound A M_A) (hB : HasUpperBound B M_B) :
    HasUpperBound (fun i j => A i j + B i j) (M_A + M_B) := by
  refine ⟨add_nonneg hA.1 hB.1, fun v => ?_⟩
  have hvec : cMatVec (fun i j => A i j + B i j) v =
      fun i => cMatVec A v i + cMatVec B v i := by
    funext i
    unfold cMatVec
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hvec]
  have htri := cSqNorm_add_sqrt_le (cMatVec A v) (cMatVec B v)
  have h1 : Real.sqrt (cSqNorm (cMatVec A v)) ≤ M_A * Real.sqrt (cSqNorm v) := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hA.1 (Real.sqrt_nonneg _), ?_⟩
    rw [mul_pow, Real.sq_sqrt (cSqNorm_nonneg v)]
    exact hA.2 v
  have h2 : Real.sqrt (cSqNorm (cMatVec B v)) ≤ M_B * Real.sqrt (cSqNorm v) := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hB.1 (Real.sqrt_nonneg _), ?_⟩
    rw [mul_pow, Real.sq_sqrt (cSqNorm_nonneg v)]
    exact hB.2 v
  have hcomb : Real.sqrt (cSqNorm (fun i => cMatVec A v i + cMatVec B v i)) ≤
      (M_A + M_B) * Real.sqrt (cSqNorm v) := by
    linarith
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcomb 2
  rw [Real.sq_sqrt (cSqNorm_nonneg _), mul_pow, Real.sq_sqrt (cSqNorm_nonneg v)] at hsq
  exact hsq

lemma hasUpperBound_neg {m p : ℕ} {A : Fin m → Fin p → ℂ} {M : ℝ}
    (hA : HasUpperBound A M) : HasUpperBound (fun i j => -A i j) M := by
  refine ⟨hA.1, fun v => ?_⟩
  have hvec : cMatVec (fun i j => -A i j) v = fun i => -(cMatVec A v i) := by
    funext i
    unfold cMatVec
    simp_rw [neg_mul]
    rw [Finset.sum_neg_distrib]
  rw [hvec]
  have hnorm : cSqNorm (fun i => -(cMatVec A v i)) = cSqNorm (cMatVec A v) := by
    unfold cSqNorm
    refine Finset.sum_congr rfl (fun i _ => Complex.normSq_neg _)
  rw [hnorm]
  exact hA.2 v

lemma hasUpperBound_smul {m p : ℕ} (c : ℂ) {A : Fin m → Fin p → ℂ} {M : ℝ}
    (hA : HasUpperBound A M) :
    HasUpperBound (fun i j => c * A i j) (‖c‖ * M) := by
  refine ⟨mul_nonneg (norm_nonneg c) hA.1, fun v => ?_⟩
  have hvec : cMatVec (fun i j => c * A i j) v = fun i => c * cMatVec A v i := by
    funext i
    unfold cMatVec
    simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hvec]
  have hnorm : cSqNorm (fun i => c * cMatVec A v i) = ‖c‖ ^ 2 * cSqNorm (cMatVec A v) := by
    unfold cSqNorm
    simp_rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq c, ← Finset.mul_sum]
  rw [hnorm]
  calc
    ‖c‖ ^ 2 * cSqNorm (cMatVec A v) ≤ ‖c‖ ^ 2 * (M ^ 2 * cSqNorm v) :=
        mul_le_mul_of_nonneg_left (hA.2 v) (sq_nonneg _)
    _ = (‖c‖ * M) ^ 2 * cSqNorm v := by ring

lemma hasUpperBound_inv_of_lowerGain {n : ℕ}
    {A Ainv : Fin n → Fin n → ℂ} {s : ℝ}
    (hMul : cMatMul A Ainv = cId n) (hs : 0 < s) (hA : HasLowerGain A s) :
    HasUpperBound Ainv (1 / s) := by
  refine ⟨by positivity, fun v => ?_⟩
  have hv : cMatVec A (cMatVec Ainv v) = v := by
    rw [← cMatVec_cMatMul, hMul, cMatVec_cId]
  have hlow := hA.2 (cMatVec Ainv v)
  rw [hv] at hlow
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hdiv : cSqNorm (cMatVec Ainv v) ≤ cSqNorm v / s ^ 2 :=
    (le_div_iff₀ hs2).mpr (by linarith)
  calc
    cSqNorm (cMatVec Ainv v) ≤ cSqNorm v / s ^ 2 := hdiv
    _ = (1 / s) ^ 2 * cSqNorm v := by ring

end MatrixKernels

/-! ## Section 2: `H1` — Augmented IQ Mixing, Cyclic 2nd/4th Laws, and Noise Cancellation -/

section ClaimH1

/-- `2 × 2` augmented IQ imbalance matrix `[[α, β], [conj β, conj α]]`. -/
def iqMix (α β : ℂ) : Fin 2 → Fin 2 → ℂ :=
  mat2C α β (starRingEnd ℂ β) (starRingEnd ℂ α)

/-- Augmented coordinate pair `(x, conj x)ᵀ`. -/
def augVec (x : ℂ) : Fin 2 → ℂ :=
  fun i => if i = 0 then x else starRingEnd ℂ x

/-- Sample-weighted second-order cyclic autocorrelation matrix `C_{ac} = ∑ w_r Y_r(a) Y_r(c)ᴴ`. -/
def cafCov {R V : ℕ} (w : Fin R → ℝ) (Y : Fin R → Fin V → Fin 2 → ℂ) (a c : Fin V) :
    Fin 2 → Fin 2 → ℂ :=
  fun i j => ∑ r : Fin R, (w r : ℂ) * Y r a i * starRingEnd ℂ (Y r c j)

/-- Uncentered fourth-order tensor entry `E[Y_{a,i₁} Y_{b,i₂} conj(Y_{c,j₁}) conj(Y_{d,j₂})]`. -/
def mom4Tensor {R V : ℕ} (w : Fin R → ℝ) (Y : Fin R → Fin V → Fin 2 → ℂ)
    (a b c d : Fin V) : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℂ :=
  fun p q =>
    ∑ r : Fin R,
      (w r : ℂ) * Y r a p.1 * Y r b p.2 *
        starRingEnd ℂ (Y r c q.1) * starRingEnd ℂ (Y r d q.2)

/-- Unconjugated two-slot pair moment `E[Y_{a,i} Y_{b,j}]`. -/
def pairUnconj {R V : ℕ} (w : Fin R → ℝ) (Y : Fin R → Fin V → Fin 2 → ℂ)
    (a b : Fin V) : Fin 2 → Fin 2 → ℂ :=
  fun i j => ∑ r : Fin R, (w r : ℂ) * Y r a i * Y r b j

/-- Fourth-order cumulant tensor `K_{ab|cd}` subtracting the three centered pair pairings. -/
def cum4Tensor {R V : ℕ} (w : Fin R → ℝ) (Y : Fin R → Fin V → Fin 2 → ℂ)
    (a b c d : Fin V) : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℂ :=
  fun p q =>
    mom4Tensor w Y a b c d p q -
      pairUnconj w Y a b p.1 p.2 * starRingEnd ℂ (pairUnconj w Y c d q.1 q.2) -
      cafCov w Y a c p.1 q.1 * cafCov w Y b d p.2 q.2 -
      cafCov w Y a d p.1 q.2 * cafCov w Y b c p.2 q.1

/-- **Claim H1 (PROVED) — Augmented IQ Mixing & Filter Transfer (`[Full General]`)**:
For arbitrary complex IQ weights `α, β` and scalar filter legs `hpos, hneg`, applying filter then
imbalance (or imbalance then filter) acts linearly on `(x, conj x)ᵀ` via `A_f = M D_f` or `D_f M`,
and `det(iqMix α β) = |α|² - |β|²`. -/
theorem h1_augmented_iq_transfer (α β hpos hneg x : ℂ) :
    let yFilterFirst := α * (hpos * x) + β * starRingEnd ℂ (hneg * x)
    let yFilterNeg := β * starRingEnd ℂ (hpos * x) + α * (hneg * x)
    let yImbFirst := hpos * (α * x + β * starRingEnd ℂ x)
    let yImbNeg := hneg * (α * x + β * starRingEnd ℂ x)
    ((fun i : Fin 2 => if i = 0 then yFilterFirst else starRingEnd ℂ yFilterNeg) =
        cMatVec (cMatMul (iqMix α β) (cDiag2 hpos (starRingEnd ℂ hneg))) (augVec x)) ∧
    ((fun i : Fin 2 => if i = 0 then yImbFirst else starRingEnd ℂ yImbNeg) =
        cMatVec (cMatMul (cDiag2 hpos (starRingEnd ℂ hneg)) (iqMix α β)) (augVec x)) ∧
    det2C (iqMix α β) = ((Complex.normSq α - Complex.normSq β : ℝ) : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    unfold augVec cMatVec cMatMul iqMix cDiag2
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
      simp only [fin2_one_ne_zero, ↓reduceIte, map_mul]
      ring
    · repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
      simp only [fin2_one_ne_zero, ↓reduceIte, map_add, map_mul, Complex.conj_conj]
      ring
  · funext i
    unfold augVec cMatVec cMatMul iqMix cDiag2
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
      simp only [fin2_one_ne_zero, ↓reduceIte]
      ring
    · repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
      simp only [fin2_one_ne_zero, ↓reduceIte, map_add, map_mul, Complex.conj_conj]
      ring
  · unfold det2C iqMix
    rw [mat2C_00, mat2C_01, mat2C_10, mat2C_11]
    have hα : α * starRingEnd ℂ α = (Complex.normSq α : ℂ) := Complex.mul_conj α
    have hβ : β * starRingEnd ℂ β = (Complex.normSq β : ℂ) := Complex.mul_conj β
    rw [Complex.ofReal_sub, ← hα, ← hβ]

/-- **Claim H1 (PROVED) — Cyclic 2nd and 4th Order Transfer Laws (`[Full General]`)**:
Under arbitrary vertex-dependent linear transfers `Y_r(f) = A_f X_r(f)` (including `D_f M` and
`M D_f`), the second-order CAF slice transforms as `C̃_{ac} = A_a C_{ac} A_cᴴ` and the
fourth-order cumulant tensor transforms via Kronecker lift
`K̃_{ab|cd} = (A_a ⊗ A_b) K_{ab|cd} (A_c ⊗ A_d)ᴴ`. -/
theorem h1_cyclic_second_and_fourth_laws {R V : ℕ} (w : Fin R → ℝ)
    (A : Fin V → Fin 2 → Fin 2 → ℂ) (X : Fin R → Fin V → Fin 2 → ℂ)
    (a b c d : Fin V) :
    let Y : Fin R → Fin V → Fin 2 → ℂ := fun r f => cMatVec (A f) (X r f)
    (cafCov w Y a c = cMatMul (A a) (cMatMul (cafCov w X a c) (cAdj (A c)))) ∧
    (cum4Tensor w Y a b c d =
      gMatMul (kron2 (A a) (A b))
        (gMatMul (cum4Tensor w X a b c d) (gAdj (kron2 (A c) (A d))))) := by
  intro Y
  have hcaf : ∀ f g, cafCov w Y f g = cMatMul (A f) (cMatMul (cafCov w X f g) (cAdj (A g))) := by
    intro f g
    funext i j
    unfold cafCov cMatMul cAdj Y cMatVec
    calc
      ∑ r : Fin R, (w r : ℂ) * (∑ k : Fin 2, A f i k * X r f k) *
          starRingEnd ℂ (∑ l : Fin 2, A g j l * X r g l)
          = ∑ r : Fin R, ∑ k : Fin 2, ∑ l : Fin 2,
              A f i k * ((w r : ℂ) * X r f k * starRingEnd ℂ (X r g l)) *
                starRingEnd ℂ (A g j l) := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            have hL : (w r : ℂ) * (∑ k : Fin 2, A f i k * X r f k) =
                ∑ k : Fin 2, (w r : ℂ) * (A f i k * X r f k) := Finset.mul_sum _ _ _
            rw [map_sum, hL, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun l _ => by rw [map_mul]; ring)
      _ = ∑ k : Fin 2, ∑ r : Fin R, ∑ l : Fin 2,
              A f i k * ((w r : ℂ) * X r f k * starRingEnd ℂ (X r g l)) *
                starRingEnd ℂ (A g j l) := Finset.sum_comm
      _ = ∑ k : Fin 2, ∑ l : Fin 2, ∑ r : Fin R,
              A f i k * ((w r : ℂ) * X r f k * starRingEnd ℂ (X r g l)) *
                starRingEnd ℂ (A g j l) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ k : Fin 2, A f i k *
            ∑ l : Fin 2, (∑ r : Fin R, (w r : ℂ) * X r f k * starRingEnd ℂ (X r g l)) *
              starRingEnd ℂ (A g j l) := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun l _ => ?_)
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun r _ => by ring)
  have hpair : ∀ f g i j,
      pairUnconj w Y f g i j =
        ∑ k : Fin 2, ∑ l : Fin 2, A f i k * A g j l * pairUnconj w X f g k l := by
    intro f g i j
    unfold pairUnconj Y cMatVec
    calc
      ∑ r : Fin R, (w r : ℂ) * (∑ k : Fin 2, A f i k * X r f k) *
          (∑ l : Fin 2, A g j l * X r g l)
          = ∑ r : Fin R, ∑ k : Fin 2, ∑ l : Fin 2,
              A f i k * A g j l * ((w r : ℂ) * X r f k * X r g l) := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            have hL : (w r : ℂ) * (∑ k : Fin 2, A f i k * X r f k) =
                ∑ k : Fin 2, (w r : ℂ) * (A f i k * X r f k) := Finset.mul_sum _ _ _
            rw [hL, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun l _ => by ring)
      _ = ∑ k : Fin 2, ∑ r : Fin R, ∑ l : Fin 2,
              A f i k * A g j l * ((w r : ℂ) * X r f k * X r g l) := Finset.sum_comm
      _ = ∑ k : Fin 2, ∑ l : Fin 2, ∑ r : Fin R,
              A f i k * A g j l * ((w r : ℂ) * X r f k * X r g l) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ k : Fin 2, ∑ l : Fin 2,
            A f i k * A g j l * ∑ r : Fin R, (w r : ℂ) * X r f k * X r g l := by
            refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
            rw [Finset.mul_sum]
  constructor
  · exact hcaf a c
  · funext p q
    unfold cum4Tensor
    have h4 : mom4Tensor w Y a b c d p q =
        gMatMul (kron2 (A a) (A b))
          (gMatMul (mom4Tensor w X a b c d) (gAdj (kron2 (A c) (A d)))) p q := by
      unfold mom4Tensor Y cMatVec
      calc
        ∑ r : Fin R,
            (w r : ℂ) * (∑ i₁ : Fin 2, A a p.1 i₁ * X r a i₁) *
              (∑ i₂ : Fin 2, A b p.2 i₂ * X r b i₂) *
              starRingEnd ℂ (∑ j₁ : Fin 2, A c q.1 j₁ * X r c j₁) *
              starRingEnd ℂ (∑ j₂ : Fin 2, A d q.2 j₂ * X r d j₂)
            = ∑ r : Fin R, ∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
                A a p.1 i₁ * A b p.2 i₂ *
                  ((w r : ℂ) * X r a i₁ * X r b i₂ *
                    starRingEnd ℂ (X r c j₁) * starRingEnd ℂ (X r d j₂)) *
                  (starRingEnd ℂ (A c q.1 j₁) * starRingEnd ℂ (A d q.2 j₂)) := by
              refine Finset.sum_congr rfl (fun r _ => ?_)
              simp only [map_sum]
              have hi1 : (w r : ℂ) * ∑ i₁ : Fin 2, A a p.1 i₁ * X r a i₁ =
                  ∑ i₁ : Fin 2, (w r : ℂ) * (A a p.1 i₁ * X r a i₁) := Finset.mul_sum _ _ _
              rw [hi1, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun i₁ _ => ?_)
              have hi2 : (w r : ℂ) * (A a p.1 i₁ * X r a i₁) *
                    ∑ i₂ : Fin 2, A b p.2 i₂ * X r b i₂ =
                  ∑ i₂ : Fin 2, (w r : ℂ) * (A a p.1 i₁ * X r a i₁) *
                    (A b p.2 i₂ * X r b i₂) := Finset.mul_sum _ _ _
              rw [hi2, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun i₂ _ => ?_)
              have hj1 : (w r : ℂ) * (A a p.1 i₁ * X r a i₁) * (A b p.2 i₂ * X r b i₂) *
                    ∑ j₁ : Fin 2, starRingEnd ℂ (A c q.1 j₁ * X r c j₁) =
                  ∑ j₁ : Fin 2, (w r : ℂ) * (A a p.1 i₁ * X r a i₁) * (A b p.2 i₂ * X r b i₂) *
                    starRingEnd ℂ (A c q.1 j₁ * X r c j₁) := Finset.mul_sum _ _ _
              rw [hj1, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun j₁ _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j₂ _ => by simp only [map_mul]; ring)
        _ = ∑ i₁ : Fin 2, ∑ r : Fin R, ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
                A a p.1 i₁ * A b p.2 i₂ *
                  ((w r : ℂ) * X r a i₁ * X r b i₂ *
                    starRingEnd ℂ (X r c j₁) * starRingEnd ℂ (X r d j₂)) *
                  (starRingEnd ℂ (A c q.1 j₁) * starRingEnd ℂ (A d q.2 j₂)) := Finset.sum_comm
        _ = ∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ r : Fin R, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
                A a p.1 i₁ * A b p.2 i₂ *
                  ((w r : ℂ) * X r a i₁ * X r b i₂ *
                    starRingEnd ℂ (X r c j₁) * starRingEnd ℂ (X r d j₂)) *
                  (starRingEnd ℂ (A c q.1 j₁) * starRingEnd ℂ (A d q.2 j₂)) :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ r : Fin R, ∑ j₂ : Fin 2,
                A a p.1 i₁ * A b p.2 i₂ *
                  ((w r : ℂ) * X r a i₁ * X r b i₂ *
                    starRingEnd ℂ (X r c j₁) * starRingEnd ℂ (X r d j₂)) *
                  (starRingEnd ℂ (A c q.1 j₁) * starRingEnd ℂ (A d q.2 j₂)) :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
        _ = ∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2, ∑ r : Fin R,
                A a p.1 i₁ * A b p.2 i₂ *
                  ((w r : ℂ) * X r a i₁ * X r b i₂ *
                    starRingEnd ℂ (X r c j₁) * starRingEnd ℂ (X r d j₂)) *
                  (starRingEnd ℂ (A c q.1 j₁) * starRingEnd ℂ (A d q.2 j₂)) :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)))
        _ = gMatMul (kron2 (A a) (A b))
              (gMatMul (mom4Tensor w X a b c d) (gAdj (kron2 (A c) (A d)))) p q := by
              symm
              dsimp only [gMatMul, kron2, mom4Tensor, gAdj]
              simp only [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl (fun i₁ _ => Finset.sum_congr rfl (fun i₂ _ => ?_))
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j₁ _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j₂ _ => ?_)
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun r _ => by ring)
    have hp1 : pairUnconj w Y a b p.1 p.2 * starRingEnd ℂ (pairUnconj w Y c d q.1 q.2) =
        ∑ p' : Fin 2 × Fin 2, kron2 (A a) (A b) p p' *
          ∑ q' : Fin 2 × Fin 2,
            (pairUnconj w X a b p'.1 p'.2 * starRingEnd ℂ (pairUnconj w X c d q'.1 q'.2)) *
              gAdj (kron2 (A c) (A d)) q' q := by
      rw [hpair a b p.1 p.2, hpair c d q.1 q.2]
      calc
        (∑ i₁ : Fin 2, ∑ i₂ : Fin 2, A a p.1 i₁ * A b p.2 i₂ * pairUnconj w X a b i₁ i₂) *
            starRingEnd ℂ
              (∑ j₁ : Fin 2, ∑ j₂ : Fin 2, A c q.1 j₁ * A d q.2 j₂ * pairUnconj w X c d j₁ j₂)
            = ∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
                (A a p.1 i₁ * A b p.2 i₂) *
                  (pairUnconj w X a b i₁ i₂ * starRingEnd ℂ (pairUnconj w X c d j₁ j₂)) *
                  (starRingEnd ℂ (A c q.1 j₁) * starRingEnd ℂ (A d q.2 j₂)) := by
              simp only [map_sum]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun i₁ _ => ?_)
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun i₂ _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j₁ _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j₂ _ => by simp only [map_mul]; ring)
        _ = ∑ p' : Fin 2 × Fin 2, kron2 (A a) (A b) p p' *
              ∑ q' : Fin 2 × Fin 2,
                (pairUnconj w X a b p'.1 p'.2 * starRingEnd ℂ (pairUnconj w X c d q'.1 q'.2)) *
                  gAdj (kron2 (A c) (A d)) q' q := by
              symm
              dsimp only [kron2, gAdj]
              simp only [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl (fun i₁ _ => Finset.sum_congr rfl (fun i₂ _ => ?_))
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j₁ _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j₂ _ => by ring)
    have hc1 : cafCov w Y a c p.1 q.1 * cafCov w Y b d p.2 q.2 =
        ∑ p' : Fin 2 × Fin 2, kron2 (A a) (A b) p p' *
          ∑ q' : Fin 2 × Fin 2,
            (cafCov w X a c p'.1 q'.1 * cafCov w X b d p'.2 q'.2) *
              gAdj (kron2 (A c) (A d)) q' q := by
      rw [hcaf a c, hcaf b d]
      unfold cMatMul cAdj
      calc
        (∑ i₁ : Fin 2, A a p.1 i₁ * ∑ j₁ : Fin 2,
            cafCov w X a c i₁ j₁ * starRingEnd ℂ (A c q.1 j₁)) *
            (∑ i₂ : Fin 2, A b p.2 i₂ * ∑ j₂ : Fin 2,
              cafCov w X b d i₂ j₂ * starRingEnd ℂ (A d q.2 j₂))
            = ∑ i₁ : Fin 2, ∑ j₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₂ : Fin 2,
                (A a p.1 i₁ * A b p.2 i₂) * (cafCov w X a c i₁ j₁ * cafCov w X b d i₂ j₂) *
                  (starRingEnd ℂ (A c q.1 j₁) * starRingEnd ℂ (A d q.2 j₂)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun i₁ _ => ?_)
              have hA1 : A a p.1 i₁ *
                    ∑ j₁ : Fin 2, cafCov w X a c i₁ j₁ * starRingEnd ℂ (A c q.1 j₁) =
                  ∑ j₁ : Fin 2, A a p.1 i₁ *
                    (cafCov w X a c i₁ j₁ * starRingEnd ℂ (A c q.1 j₁)) := Finset.mul_sum _ _ _
              rw [hA1, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun j₁ _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun i₂ _ => ?_)
              have hA2 : A b p.2 i₂ *
                    ∑ j₂ : Fin 2, cafCov w X b d i₂ j₂ * starRingEnd ℂ (A d q.2 j₂) =
                  ∑ j₂ : Fin 2, A b p.2 i₂ *
                    (cafCov w X b d i₂ j₂ * starRingEnd ℂ (A d q.2 j₂)) := Finset.mul_sum _ _ _
              rw [hA2, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j₂ _ => by ring)
        _ = ∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
                (A a p.1 i₁ * A b p.2 i₂) * (cafCov w X a c i₁ j₁ * cafCov w X b d i₂ j₂) *
                  (starRingEnd ℂ (A c q.1 j₁) * starRingEnd ℂ (A d q.2 j₂)) :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ p' : Fin 2 × Fin 2, kron2 (A a) (A b) p p' *
              ∑ q' : Fin 2 × Fin 2,
                (cafCov w X a c p'.1 q'.1 * cafCov w X b d p'.2 q'.2) *
                  gAdj (kron2 (A c) (A d)) q' q := by
              symm
              dsimp only [kron2, gAdj]
              simp only [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl (fun i₁ _ => Finset.sum_congr rfl (fun i₂ _ => ?_))
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j₁ _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j₂ _ => by ring)
    have hc2 : cafCov w Y a d p.1 q.2 * cafCov w Y b c p.2 q.1 =
        ∑ p' : Fin 2 × Fin 2, kron2 (A a) (A b) p p' *
          ∑ q' : Fin 2 × Fin 2,
            (cafCov w X a d p'.1 q'.2 * cafCov w X b c p'.2 q'.1) *
              gAdj (kron2 (A c) (A d)) q' q := by
      rw [hcaf a d, hcaf b c]
      unfold cMatMul cAdj
      calc
        (∑ i₁ : Fin 2, A a p.1 i₁ * ∑ j₂ : Fin 2,
            cafCov w X a d i₁ j₂ * starRingEnd ℂ (A d q.2 j₂)) *
            (∑ i₂ : Fin 2, A b p.2 i₂ * ∑ j₁ : Fin 2,
              cafCov w X b c i₂ j₁ * starRingEnd ℂ (A c q.1 j₁))
            = ∑ i₁ : Fin 2, ∑ j₂ : Fin 2, ∑ i₂ : Fin 2, ∑ j₁ : Fin 2,
                (A a p.1 i₁ * A b p.2 i₂) * (cafCov w X a d i₁ j₂ * cafCov w X b c i₂ j₁) *
                  (starRingEnd ℂ (A c q.1 j₁) * starRingEnd ℂ (A d q.2 j₂)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun i₁ _ => ?_)
              have hA1 : A a p.1 i₁ *
                    ∑ j₂ : Fin 2, cafCov w X a d i₁ j₂ * starRingEnd ℂ (A d q.2 j₂) =
                  ∑ j₂ : Fin 2, A a p.1 i₁ *
                    (cafCov w X a d i₁ j₂ * starRingEnd ℂ (A d q.2 j₂)) := Finset.mul_sum _ _ _
              rw [hA1, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun j₂ _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun i₂ _ => ?_)
              have hA2 : A b p.2 i₂ *
                    ∑ j₁ : Fin 2, cafCov w X b c i₂ j₁ * starRingEnd ℂ (A c q.1 j₁) =
                  ∑ j₁ : Fin 2, A b p.2 i₂ *
                    (cafCov w X b c i₂ j₁ * starRingEnd ℂ (A c q.1 j₁)) := Finset.mul_sum _ _ _
              rw [hA2, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j₁ _ => by ring)
        _ = ∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₂ : Fin 2, ∑ j₁ : Fin 2,
                (A a p.1 i₁ * A b p.2 i₂) * (cafCov w X a d i₁ j₂ * cafCov w X b c i₂ j₁) *
                  (starRingEnd ℂ (A c q.1 j₁) * starRingEnd ℂ (A d q.2 j₂)) :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
                (A a p.1 i₁ * A b p.2 i₂) * (cafCov w X a d i₁ j₂ * cafCov w X b c i₂ j₁) *
                  (starRingEnd ℂ (A c q.1 j₁) * starRingEnd ℂ (A d q.2 j₂)) :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
        _ = ∑ p' : Fin 2 × Fin 2, kron2 (A a) (A b) p p' *
              ∑ q' : Fin 2 × Fin 2,
                (cafCov w X a d p'.1 q'.2 * cafCov w X b c p'.2 q'.1) *
                  gAdj (kron2 (A c) (A d)) q' q := by
              symm
              dsimp only [kron2, gAdj]
              simp only [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl (fun i₁ _ => Finset.sum_congr rfl (fun i₂ _ => ?_))
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j₁ _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j₂ _ => by ring)
    have h4' : gMatMul (kron2 (A a) (A b))
        (gMatMul (mom4Tensor w X a b c d) (gAdj (kron2 (A c) (A d)))) p q =
        ∑ p' : Fin 2 × Fin 2, kron2 (A a) (A b) p p' *
          ∑ q' : Fin 2 × Fin 2, mom4Tensor w X a b c d p' q' * gAdj (kron2 (A c) (A d)) q' q :=
      rfl
    rw [h4, h4', hp1, hc1, hc2]
    unfold gMatMul
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]

/-- **Claim H1 (PROVED) — Nonzero-Cycle Stationary Noise Cancellation (`[Full General]`)**:
If `ζ : ℂ` satisfies `ζ ^ T = 1` and `ζ ≠ 1`, then any translation-invariant noise cumulant
`κ` modulated across a period `0, …, T - 1` cancels identically to zero. -/
theorem h1_nonzero_cycle_stationary_noise_cancellation {T : ℕ} (ζ κ : ℂ)
    (hζ_ne : ζ ≠ 1) (hζ_pow : ζ ^ T = 1) :
    (∑ t ∈ Finset.range T, ζ ^ t * κ) = 0 := by
  have hgeom_all : ∀ m : ℕ, (1 - ζ) * ∑ t ∈ Finset.range m, ζ ^ t = 1 - ζ ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hgeom := hgeom_all T
  rw [hζ_pow, sub_self] at hgeom
  have hne : 1 - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm hζ_ne)
  have hsum0 : ∑ t ∈ Finset.range T, ζ ^ t = 0 := (mul_eq_zero.mp hgeom).resolve_left hne
  rw [← Finset.sum_mul, hsum0, zero_mul]

end ClaimH1

/-! ## Section 3: `H2` — CAF Loop and Fourth-Order Characteristic Invariants -/

section ClaimH2

/-- **Claim H2 (PROVED) — CAF Loop Similarity (`[Full General]`)**:
For invertible hardware matrices `A_a, A_b, A_c, A_d` and invertible `C_{cb}, C_{ad}`,
the observed CAF loop `L̃ = C̃_{ab} C̃_{cb}⁻¹ C̃_{cd} C̃_{ad}⁻¹` is similar to `L` via
`A_a L A_a⁻¹`, preserving trace, determinant, and characteristic polynomial `det(λI - L)`. -/
theorem h2_caf_loop_similarity_and_charpoly
    (A_a A_b A_c A_d C_ab C_cb C_cd C_ad : Fin 2 → Fin 2 → ℂ)
    (hAa : det2C A_a ≠ 0) (hAb : det2C A_b ≠ 0)
    (hAc : det2C A_c ≠ 0) (hAd : det2C A_d ≠ 0)
    (hCcb : det2C C_cb ≠ 0) (hCad : det2C C_ad ≠ 0) :
    let Cab' := cMatMul A_a (cMatMul C_ab (cAdj A_b))
    let Ccb' := cMatMul A_c (cMatMul C_cb (cAdj A_b))
    let Ccd' := cMatMul A_c (cMatMul C_cd (cAdj A_d))
    let Cad' := cMatMul A_a (cMatMul C_ad (cAdj A_d))
    let L := cMatMul C_ab (cMatMul (inv2C C_cb) (cMatMul C_cd (inv2C C_ad)))
    let L' := cMatMul Cab' (cMatMul (inv2C Ccb') (cMatMul Ccd' (inv2C Cad')))
    L' = cMatMul A_a (cMatMul L (inv2C A_a)) ∧
    cTrace L' = cTrace L ∧
    det2C L' = det2C L ∧
    ∀ lam : ℂ,
      det2C (fun i j => lam * cId 2 i j - L' i j) =
        det2C (fun i j => lam * cId 2 i j - L i j) := by
  intro Cab' Ccb' Ccd' Cad' L L'
  have hAb_adj : det2C (cAdj A_b) ≠ 0 := by rw [det2C_cAdj]; exact star_ne_zero.mpr hAb
  have hAd_adj : det2C (cAdj A_d) ≠ 0 := by rw [det2C_cAdj]; exact star_ne_zero.mpr hAd
  have hCcb'_det : det2C Ccb' ≠ 0 := by
    change det2C (cMatMul A_c (cMatMul C_cb (cAdj A_b))) ≠ 0
    rw [det2C_mul, det2C_mul]
    exact mul_ne_zero hAc (mul_ne_zero hCcb hAb_adj)
  have hCad'_det : det2C Cad' ≠ 0 := by
    change det2C (cMatMul A_a (cMatMul C_ad (cAdj A_d))) ≠ 0
    rw [det2C_mul, det2C_mul]
    exact mul_ne_zero hAa (mul_ne_zero hCad hAd_adj)
  have hinv_Ccb' : inv2C Ccb' =
      cMatMul (inv2C (cAdj A_b)) (cMatMul (inv2C C_cb) (inv2C A_c)) := by
    have hmul : cMatMul Ccb' (cMatMul (inv2C (cAdj A_b)) (cMatMul (inv2C C_cb) (inv2C A_c))) =
        cId 2 := by
      change cMatMul (cMatMul A_c (cMatMul C_cb (cAdj A_b)))
          (cMatMul (inv2C (cAdj A_b)) (cMatMul (inv2C C_cb) (inv2C A_c))) = cId 2
      rw [cMatMul_assoc A_c, cMatMul_assoc C_cb (cAdj A_b), ← cMatMul_assoc (cAdj A_b),
        cMatMul_inv2C_right hAb_adj, cMatMul_cId_left, ← cMatMul_assoc C_cb,
        cMatMul_inv2C_right hCcb, cMatMul_cId_left, cMatMul_inv2C_right hAc]
    calc
      inv2C Ccb' = cMatMul (inv2C Ccb') (cId 2) := (cMatMul_cId_right _).symm
      _ = cMatMul (inv2C Ccb')
            (cMatMul Ccb' (cMatMul (inv2C (cAdj A_b)) (cMatMul (inv2C C_cb) (inv2C A_c)))) := by
          rw [hmul]
      _ = cMatMul (cMatMul (inv2C Ccb') Ccb')
            (cMatMul (inv2C (cAdj A_b)) (cMatMul (inv2C C_cb) (inv2C A_c))) :=
          (cMatMul_assoc _ _ _).symm
      _ = cMatMul (inv2C (cAdj A_b)) (cMatMul (inv2C C_cb) (inv2C A_c)) := by
          rw [cMatMul_inv2C_left hCcb'_det, cMatMul_cId_left]
  have hinv_Cad' : inv2C Cad' =
      cMatMul (inv2C (cAdj A_d)) (cMatMul (inv2C C_ad) (inv2C A_a)) := by
    have hmul : cMatMul Cad' (cMatMul (inv2C (cAdj A_d)) (cMatMul (inv2C C_ad) (inv2C A_a))) =
        cId 2 := by
      change cMatMul (cMatMul A_a (cMatMul C_ad (cAdj A_d)))
          (cMatMul (inv2C (cAdj A_d)) (cMatMul (inv2C C_ad) (inv2C A_a))) = cId 2
      rw [cMatMul_assoc A_a, cMatMul_assoc C_ad (cAdj A_d), ← cMatMul_assoc (cAdj A_d),
        cMatMul_inv2C_right hAd_adj, cMatMul_cId_left, ← cMatMul_assoc C_ad,
        cMatMul_inv2C_right hCad, cMatMul_cId_left, cMatMul_inv2C_right hAa]
    calc
      inv2C Cad' = cMatMul (inv2C Cad') (cId 2) := (cMatMul_cId_right _).symm
      _ = cMatMul (inv2C Cad')
            (cMatMul Cad' (cMatMul (inv2C (cAdj A_d)) (cMatMul (inv2C C_ad) (inv2C A_a)))) := by
          rw [hmul]
      _ = cMatMul (cMatMul (inv2C Cad') Cad')
            (cMatMul (inv2C (cAdj A_d)) (cMatMul (inv2C C_ad) (inv2C A_a))) :=
          (cMatMul_assoc _ _ _).symm
      _ = cMatMul (inv2C (cAdj A_d)) (cMatMul (inv2C C_ad) (inv2C A_a)) := by
          rw [cMatMul_inv2C_left hCad'_det, cMatMul_cId_left]
  have hsim : L' = cMatMul A_a (cMatMul L (inv2C A_a)) := by
    dsimp only [L', Cab', Ccd', L]
    rw [hinv_Ccb', hinv_Cad']
    simp only [cMatMul_assoc]
    rw [← cMatMul_assoc (cAdj A_b) (inv2C (cAdj A_b)), cMatMul_inv2C_right hAb_adj,
      cMatMul_cId_left]
    rw [← cMatMul_assoc (inv2C A_c) A_c, cMatMul_inv2C_left hAc, cMatMul_cId_left]
    rw [← cMatMul_assoc (cAdj A_d) (inv2C (cAdj A_d)), cMatMul_inv2C_right hAd_adj,
      cMatMul_cId_left]
  refine ⟨hsim, ?_, ?_, ?_⟩
  · rw [hsim, cTrace_cMatMul_comm A_a, cMatMul_assoc L (inv2C A_a) A_a,
      cMatMul_inv2C_left hAa, cMatMul_cId_right]
  · rw [hsim, det2C_mul, det2C_mul]
    have hdetinv : det2C A_a * det2C (inv2C A_a) = 1 := by
      rw [← det2C_mul, cMatMul_inv2C_right hAa]
      unfold det2C
      rw [cId_zero_zero, cId_one_one, cId_zero_one, cId_one_zero]
      ring
    calc
      det2C A_a * (det2C L * det2C (inv2C A_a))
          = (det2C A_a * det2C (inv2C A_a)) * det2C L := by ring
      _ = det2C L := by rw [hdetinv, one_mul]
  · intro lam
    have hchar : (fun i j => lam * cId 2 i j - L' i j) =
        cMatMul A_a (cMatMul (fun i j => lam * cId 2 i j - L i j) (inv2C A_a)) := by
      rw [hsim]
      funext i j
      unfold cMatMul cId
      have hscale : ∑ k : Fin 2, A_a i k *
          (∑ l : Fin 2, (lam * (if k = l then (1 : ℂ) else 0) - L k l) * inv2C A_a l j) =
          lam * (∑ k : Fin 2, A_a i k * inv2C A_a k j) -
            ∑ k : Fin 2, A_a i k * (∑ l : Fin 2, L k l * inv2C A_a l j) := by
        have h1 : ∀ k : Fin 2,
            ∑ l : Fin 2, (lam * (if k = l then (1 : ℂ) else 0) - L k l) * inv2C A_a l j =
              lam * inv2C A_a k j - ∑ l : Fin 2, L k l * inv2C A_a l j := by
          intro k
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          congr 1
          have ht : ∀ l : Fin 2,
              lam * (if k = l then (1 : ℂ) else 0) * inv2C A_a l j =
                if l = k then lam * inv2C A_a k j else 0 := by
            intro l
            by_cases hkl : k = l
            · subst hkl; simp
            · have hlk : l ≠ k := fun h => hkl h.symm
              simp only [hkl, hlk, ↓reduceIte, mul_zero, zero_mul]
          rw [Finset.sum_congr rfl (fun l _ => ht l), Finset.sum_ite_eq']
          simp
        simp_rw [h1, mul_sub, Finset.sum_sub_distrib]
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [hscale]
      have hmid : (∑ k : Fin 2, A_a i k * inv2C A_a k j) = if i = j then (1 : ℂ) else 0 := by
        have hm := congrFun (congrFun (cMatMul_inv2C_right hAa) i) j
        simpa [cMatMul, cId] using hm
      rw [hmid]
    rw [hchar, det2C_mul, det2C_mul]
    have hdetinv : det2C A_a * det2C (inv2C A_a) = 1 := by
      rw [← det2C_mul, cMatMul_inv2C_right hAa]
      unfold det2C
      rw [cId_zero_zero, cId_one_one, cId_zero_one, cId_one_zero]
      ring
    calc
      det2C A_a * (det2C (fun i j => lam * cId 2 i j - L i j) * det2C (inv2C A_a))
          = (det2C A_a * det2C (inv2C A_a)) * det2C (fun i j => lam * cId 2 i j - L i j) := by
          ring
      _ = det2C (fun i j => lam * cId 2 i j - L i j) := by rw [hdetinv, one_mul]

/-- **Claim H2 (PROVED) — Fourth-Order Characteristic Ratio Similarity (`[Full General]`)**:
On the `4 × 4` Kronecker product space `Fin 2 × Fin 2` (or any finite space `ι`), if
`K̃ = P K Q` and `G̃ = P G Q` with invertible `P, Q, G`, then `K̃ G̃⁻¹ = P (K G⁻¹) P⁻¹`, hence
`tr(K̃ G̃⁻¹) = tr(K G⁻¹)`. -/
theorem h2_fourth_ratio_trace_invariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Pinv Q Qinv K G Ginv : ι → ι → ℂ)
    (hP_left : gMatMul Pinv P = gId ι) (hP_right : gMatMul P Pinv = gId ι)
    (_hQ_left : gMatMul Qinv Q = gId ι) (hQ_right : gMatMul Q Qinv = gId ι)
    (hG_right : gMatMul G Ginv = gId ι) :
    let K' := gMatMul P (gMatMul K Q)
    let G' := gMatMul P (gMatMul G Q)
    let G'inv := gMatMul Qinv (gMatMul Ginv Pinv)
    gMatMul G' G'inv = gId ι ∧
    gMatMul K' G'inv = gMatMul P (gMatMul (gMatMul K Ginv) Pinv) ∧
    gTrace (gMatMul K' G'inv) = gTrace (gMatMul K Ginv) := by
  intro K' G' G'inv
  have hGG' : gMatMul G' G'inv = gId ι := by
    dsimp only [G', G'inv]
    rw [gMatMul_assoc P, gMatMul_assoc G Q, ← gMatMul_assoc Q Qinv, hQ_right, gMatMul_gId_left,
      ← gMatMul_assoc G Ginv, hG_right, gMatMul_gId_left, hP_right]
  have hratio : gMatMul K' G'inv = gMatMul P (gMatMul (gMatMul K Ginv) Pinv) := by
    dsimp only [K', G'inv]
    rw [gMatMul_assoc P, gMatMul_assoc K Q, ← gMatMul_assoc Q Qinv, hQ_right, gMatMul_gId_left,
      ← gMatMul_assoc K Ginv]
  refine ⟨hGG', hratio, ?_⟩
  rw [hratio, gTrace_gMatMul_comm P, gMatMul_assoc (gMatMul K Ginv) Pinv P, hP_left,
    gMatMul_gId_right]

end ClaimH2

/-! ## Section 4: `H3` — Two-Sided Conditioning, Explicit Error Calculus (25), and Boundaries -/

section ClaimH3

/-- **Claim H3 (PROVED) — Two-Sided Conditioning of IQ + Filter Front End (`[Full General]`)**:
If filter legs satisfy `h_- ≤ ‖H_±‖ ≤ h_+` and `‖β‖ ≤ ‖α‖`, then for both filter orders
`A_f = D_f M` and `A_f = M D_f`, every `v ∈ ℂ²` satisfies
`(h_- (‖α‖ - ‖β‖))² ‖v‖² ≤ ‖A_f v‖² ≤ (h_+ (‖α‖ + ‖β‖))² ‖v‖²`. -/
theorem h3_iq_two_sided_conditioning (α β hpos hneg : ℂ)
    (hmin_r hmax_r : ℝ)
    (hhmin_nn : 0 ≤ hmin_r) (hβ_le : ‖β‖ ≤ ‖α‖)
    (hpos_low : hmin_r ≤ ‖hpos‖) (hneg_low : hmin_r ≤ ‖hneg‖)
    (hpos_high : ‖hpos‖ ≤ hmax_r) (hneg_high : ‖hneg‖ ≤ hmax_r) :
    let m := hmin_r * (‖α‖ - ‖β‖)
    let Mplus := hmax_r * (‖α‖ + ‖β‖)
    let D := cDiag2 hpos (starRingEnd ℂ hneg)
    let M := iqMix α β
    (HasLowerGain (cMatMul D M) m ∧ HasUpperBound (cMatMul D M) Mplus) ∧
    (HasLowerGain (cMatMul M D) m ∧ HasUpperBound (cMatMul M D) Mplus) := by
  intro m Mplus D M
  have hm_nn : 0 ≤ m := mul_nonneg hhmin_nn (sub_nonneg.mpr hβ_le)
  have hhmax_nn : 0 ≤ hmax_r := le_trans (norm_nonneg hpos) hpos_high
  have hMp_nn : 0 ≤ Mplus := mul_nonneg hhmax_nn (add_nonneg (norm_nonneg α) (norm_nonneg β))
  have hM_bounds : ∀ v : Fin 2 → ℂ,
      (‖α‖ - ‖β‖) ^ 2 * cSqNorm v ≤ cSqNorm (cMatVec M v) ∧
      cSqNorm (cMatVec M v) ≤ (‖α‖ + ‖β‖) ^ 2 * cSqNorm v := by
    intro v
    have hnormsq_M : cSqNorm (cMatVec M v) =
        (‖α‖ ^ 2 + ‖β‖ ^ 2) * cSqNorm v +
          4 * (α * starRingEnd ℂ β * v 0 * starRingEnd ℂ (v 1)).re := by
      unfold cSqNorm cMatVec M iqMix
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      rw [mat2C_00, mat2C_01, mat2C_10, mat2C_11]
      rw [Complex.normSq_add, Complex.normSq_add]
      have hα : Complex.normSq α = ‖α‖ ^ 2 := Complex.normSq_eq_norm_sq α
      have hβ : Complex.normSq β = ‖β‖ ^ 2 := Complex.normSq_eq_norm_sq β
      have h0 : Complex.normSq (α * v 0) = ‖α‖ ^ 2 * Complex.normSq (v 0) := by
        rw [Complex.normSq_mul, hα]
      have h1 : Complex.normSq (β * v 1) = ‖β‖ ^ 2 * Complex.normSq (v 1) := by
        rw [Complex.normSq_mul, hβ]
      have h2 : Complex.normSq (starRingEnd ℂ β * v 0) = ‖β‖ ^ 2 * Complex.normSq (v 0) := by
        rw [Complex.normSq_mul, Complex.normSq_conj, hβ]
      have h3 : Complex.normSq (starRingEnd ℂ α * v 1) = ‖α‖ ^ 2 * Complex.normSq (v 1) := by
        rw [Complex.normSq_mul, Complex.normSq_conj, hα]
      have hre : (starRingEnd ℂ β * v 0 * starRingEnd ℂ (starRingEnd ℂ α * v 1)).re =
          (α * starRingEnd ℂ β * v 0 * starRingEnd ℂ (v 1)).re := by
        rw [map_mul, Complex.conj_conj]
        congr 1
        ring
      have hre1 : (α * v 0 * starRingEnd ℂ (β * v 1)).re =
          (α * starRingEnd ℂ β * v 0 * starRingEnd ℂ (v 1)).re := by
        rw [map_mul]
        congr 1
        ring
      have hvn : (∑ i : Fin 2, Complex.normSq (v i)) =
          Complex.normSq (v 0) + Complex.normSq (v 1) := Fin.sum_univ_two _
      rw [h0, h1, h2, h3, hre1, hre, hvn]
      ring
    have hcross_abs : |4 * (α * starRingEnd ℂ β * v 0 * starRingEnd ℂ (v 1)).re| ≤
        2 * ‖α‖ * ‖β‖ * cSqNorm v := by
      have hre_le : |(α * starRingEnd ℂ β * v 0 * starRingEnd ℂ (v 1)).re| ≤
          ‖α * starRingEnd ℂ β * v 0 * starRingEnd ℂ (v 1)‖ := Complex.abs_re_le_norm _
      have hnorm_prod : ‖α * starRingEnd ℂ β * v 0 * starRingEnd ℂ (v 1)‖ =
          ‖α‖ * ‖β‖ * (‖v 0‖ * ‖v 1‖) := by
        simp only [Complex.norm_mul, Complex.norm_conj]
        ring
      have h2ab : 2 * (‖v 0‖ * ‖v 1‖) ≤ cSqNorm v := by
        unfold cSqNorm
        rw [Fin.sum_univ_two, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
        have hsq : 0 ≤ (‖v 0‖ - ‖v 1‖) ^ 2 := sq_nonneg _
        linarith
      calc
        |4 * (α * starRingEnd ℂ β * v 0 * starRingEnd ℂ (v 1)).re|
            = 4 * |(α * starRingEnd ℂ β * v 0 * starRingEnd ℂ (v 1)).re| := by
              rw [abs_mul]; norm_num
        _ ≤ 4 * (‖α‖ * ‖β‖ * (‖v 0‖ * ‖v 1‖)) := by
              linarith [hre_le, hnorm_prod]
        _ = ‖α‖ * ‖β‖ * (2 * (2 * (‖v 0‖ * ‖v 1‖))) := by ring
        _ ≤ ‖α‖ * ‖β‖ * (2 * cSqNorm v) := by
              refine mul_le_mul_of_nonneg_left (by linarith)
                (mul_nonneg (norm_nonneg α) (norm_nonneg β))
        _ = 2 * ‖α‖ * ‖β‖ * cSqNorm v := by ring
    rw [abs_le] at hcross_abs
    rw [hnormsq_M]
    constructor <;> linarith [hcross_abs.1, hcross_abs.2]
  have hD_bounds : ∀ v : Fin 2 → ℂ,
      hmin_r ^ 2 * cSqNorm v ≤ cSqNorm (cMatVec D v) ∧
      cSqNorm (cMatVec D v) ≤ hmax_r ^ 2 * cSqNorm v := by
    intro v
    unfold cSqNorm cMatVec D cDiag2
    simp_rw [Fin.sum_univ_two]
    rw [mat2C_00, mat2C_01, mat2C_10, mat2C_11]
    simp only [zero_mul, add_zero, zero_add]
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_conj,
      Complex.normSq_eq_norm_sq hpos, Complex.normSq_eq_norm_sq hneg]
    have hp_lo : hmin_r ^ 2 ≤ ‖hpos‖ ^ 2 := pow_le_pow_left₀ hhmin_nn hpos_low 2
    have hn_lo : hmin_r ^ 2 ≤ ‖hneg‖ ^ 2 := pow_le_pow_left₀ hhmin_nn hneg_low 2
    have hp_hi : ‖hpos‖ ^ 2 ≤ hmax_r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpos_high 2
    have hn_hi : ‖hneg‖ ^ 2 ≤ hmax_r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hneg_high 2
    have hv0 : 0 ≤ Complex.normSq (v 0) := Complex.normSq_nonneg _
    have hv1 : 0 ≤ Complex.normSq (v 1) := Complex.normSq_nonneg _
    constructor <;> nlinarith
  refine ⟨⟨⟨hm_nn, fun v => ?_⟩, ⟨hMp_nn, fun v => ?_⟩⟩,
      ⟨⟨hm_nn, fun v => ?_⟩, ⟨hMp_nn, fun v => ?_⟩⟩⟩
  · rw [cMatVec_cMatMul]
    calc
      m ^ 2 * cSqNorm v = hmin_r ^ 2 * ((‖α‖ - ‖β‖) ^ 2 * cSqNorm v) := by dsimp [m]; ring
      _ ≤ hmin_r ^ 2 * cSqNorm (cMatVec M v) :=
          mul_le_mul_of_nonneg_left (hM_bounds v).1 (sq_nonneg _)
      _ ≤ cSqNorm (cMatVec D (cMatVec M v)) := (hD_bounds _).1
  · rw [cMatVec_cMatMul]
    calc
      cSqNorm (cMatVec D (cMatVec M v)) ≤ hmax_r ^ 2 * cSqNorm (cMatVec M v) := (hD_bounds _).2
      _ ≤ hmax_r ^ 2 * ((‖α‖ + ‖β‖) ^ 2 * cSqNorm v) :=
          mul_le_mul_of_nonneg_left (hM_bounds v).2 (sq_nonneg _)
      _ = Mplus ^ 2 * cSqNorm v := by dsimp [Mplus]; ring
  · rw [cMatVec_cMatMul]
    calc
      m ^ 2 * cSqNorm v = (‖α‖ - ‖β‖) ^ 2 * (hmin_r ^ 2 * cSqNorm v) := by dsimp [m]; ring
      _ ≤ (‖α‖ - ‖β‖) ^ 2 * cSqNorm (cMatVec D v) :=
          mul_le_mul_of_nonneg_left (hD_bounds v).1 (sq_nonneg _)
      _ ≤ cSqNorm (cMatVec M (cMatVec D v)) := (hM_bounds _).1
  · rw [cMatVec_cMatMul]
    calc
      cSqNorm (cMatVec M (cMatVec D v)) ≤ (‖α‖ + ‖β‖) ^ 2 * cSqNorm (cMatVec D v) :=
          (hM_bounds _).2
      _ ≤ (‖α‖ + ‖β‖) ^ 2 * (hmax_r ^ 2 * cSqNorm v) :=
          mul_le_mul_of_nonneg_left (hD_bounds v).2 (sq_nonneg _)
      _ = Mplus ^ 2 * cSqNorm v := by dsimp [Mplus]; ring

/-- Helper for Equation (25): matrix list product perturbation bound `∏(b + e) - ∏ b`. -/
lemma matListProd_perturbation_bound {n : ℕ}
    (pairs : List ((Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) × ℝ × ℝ))
    (hb : ∀ p ∈ pairs, HasUpperBound p.1 p.2.2.1)
    (herr : ∀ p ∈ pairs, HasUpperBound (fun r c => p.2.1 r c - p.1 r c) p.2.2.2) :
    HasUpperBound (matListProd n (pairs.map (fun p => p.1)))
      ((pairs.map (fun p => p.2.2.1)).prod) ∧
    HasUpperBound
      (fun r c => matListProd n (pairs.map (fun p => p.2.1)) r c -
        matListProd n (pairs.map (fun p => p.1)) r c)
      ((pairs.map (fun p => p.2.2.1 + p.2.2.2)).prod -
        (pairs.map (fun p => p.2.2.1)).prod) := by
  induction pairs with
  | nil =>
    simp only [List.map_nil, matListProd, List.prod_nil, sub_self]
    refine ⟨hasUpperBound_cId n, le_rfl, fun v => ?_⟩
    have hz : cMatVec (fun (_ _ : Fin n) => (0 : ℂ)) v = fun _ => 0 := by
      funext i; unfold cMatVec; simp
    rw [hz]
    unfold cSqNorm
    simp
  | cons p ps ih =>
    have hb_ps : ∀ q ∈ ps, HasUpperBound q.1 q.2.2.1 := fun q hq => hb q (List.mem_cons_of_mem p hq)
    have herr_ps : ∀ q ∈ ps, HasUpperBound (fun r c => q.2.1 r c - q.1 r c) q.2.2.2 :=
      fun q hq => herr q (List.mem_cons_of_mem p hq)
    obtain ⟨ih_B, ih_err⟩ := ih hb_ps herr_ps
    have hBp := hb p (List.mem_cons_self)
    have hEp := herr p (List.mem_cons_self)
    have hps_hat : HasUpperBound (matListProd n (ps.map (fun q => q.2.1)))
        ((ps.map (fun q => q.2.2.1 + q.2.2.2)).prod) := by
      have heq : matListProd n (ps.map (fun q => q.2.1)) =
          fun r c => matListProd n (ps.map (fun q => q.1)) r c +
            (matListProd n (ps.map (fun q => q.2.1)) r c -
              matListProd n (ps.map (fun q => q.1)) r c) := by
        funext r c; ring
      rw [heq]
      have hadd := hasUpperBound_add ih_B ih_err
      have hsum : (ps.map (fun q => q.2.2.1)).prod +
          ((ps.map (fun q => q.2.2.1 + q.2.2.2)).prod - (ps.map (fun q => q.2.2.1)).prod) =
          (ps.map (fun q => q.2.2.1 + q.2.2.2)).prod := by ring
      rwa [hsum] at hadd
    simp only [List.map_cons, matListProd, List.prod_cons]
    refine ⟨hasUpperBound_cMatMul hBp ih_B, ?_⟩
    have hdecomp :
        (fun r c =>
          cMatMul p.2.1 (matListProd n (ps.map (fun q => q.2.1))) r c -
          cMatMul p.1 (matListProd n (ps.map (fun q => q.1))) r c) =
        fun r c =>
          cMatMul (fun r' c' => p.2.1 r' c' - p.1 r' c')
            (matListProd n (ps.map (fun q => q.2.1))) r c +
          cMatMul p.1
            (fun r' c' =>
              matListProd n (ps.map (fun q => q.2.1)) r' c' -
              matListProd n (ps.map (fun q => q.1)) r' c') r c := by
      funext r c
      unfold cMatMul
      simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hdecomp]
    have hterm1 := hasUpperBound_cMatMul hEp hps_hat
    have hterm2 := hasUpperBound_cMatMul hBp ih_err
    have hcomb := hasUpperBound_add hterm1 hterm2
    have hbd : p.2.2.2 * (ps.map (fun q => q.2.2.1 + q.2.2.2)).prod +
        p.2.2.1 * ((ps.map (fun q => q.2.2.1 + q.2.2.2)).prod -
          (ps.map (fun q => q.2.2.1)).prod) =
        (p.2.2.1 + p.2.2.2) * (ps.map (fun q => q.2.2.1 + q.2.2.2)).prod -
          p.2.2.1 * (ps.map (fun q => q.2.2.1)).prod := by ring
    rwa [hbd] at hcomb

/-- **Claim H3 (PROVED) — Inverse Perturbation and Product Error Calculus (25) (`[Full General]`)**:
1. For any invertible `A, Ahat` with `σ_min(A) ≥ s > e ≥ ‖Ahat - A‖`, the perturbed matrix has
   `σ_min(Ahat) ≥ s - e` and `‖Ahat⁻¹ - A⁻¹‖ ≤ e / (s (s - e))`.
2. For any sequential matrix product of factors with norm bounds `b_j` and error bounds `e_j`,
   the accumulated product error is bounded by `∏ (b_j + e_j) - ∏ b_j` (equation (25)). -/
theorem h3_inverse_and_product_perturbation_bound {n : ℕ}
    (A Ainv Ahat AhatInv : Fin n → Fin n → ℂ) (s e : ℝ)
    (hs : 0 < s) (hes : e < s)
    (hA_right : cMatMul A Ainv = cId n)
    (hAinv_left : cMatMul Ainv A = cId n)
    (hAhat_right : cMatMul Ahat AhatInv = cId n)
    (hLow : HasLowerGain A s)
    (hErr : HasUpperBound (fun i j => Ahat i j - A i j) e) :
    HasLowerGain Ahat (s - e) ∧
    HasUpperBound (fun i j => AhatInv i j - Ainv i j) (e / (s * (s - e))) ∧
    ∀ (pairs : List ((Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) × ℝ × ℝ)),
      (∀ p ∈ pairs, HasUpperBound p.1 p.2.2.1) →
      (∀ p ∈ pairs, HasUpperBound (fun r c => p.2.1 r c - p.1 r c) p.2.2.2) →
      HasUpperBound
        (fun r c => matListProd n (pairs.map (fun p => p.2.1)) r c -
          matListProd n (pairs.map (fun p => p.1)) r c)
        ((pairs.map (fun p => p.2.2.1 + p.2.2.2)).prod -
          (pairs.map (fun p => p.2.2.1)).prod) := by
  have hse_pos : 0 < s - e := sub_pos.mpr hes
  have hAhat_low : HasLowerGain Ahat (s - e) := by
    refine ⟨hse_pos.le, fun v => ?_⟩
    have hsplit : cMatVec A v = fun i =>
        cMatVec Ahat v i + cMatVec (fun r c => A r c - Ahat r c) v i := by
      funext i
      unfold cMatVec
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      ring
    have hnorm_A : s * Real.sqrt (cSqNorm v) ≤ Real.sqrt (cSqNorm (cMatVec A v)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt (cSqNorm_nonneg v)]
      exact hLow.2 v
    have hdiff_neg : HasUpperBound (fun r c => A r c - Ahat r c) e := by
      have hn := hasUpperBound_neg hErr
      have heq : (fun r c => A r c - Ahat r c) = (fun r c => -(Ahat r c - A r c)) := by
        funext r c; ring
      rwa [heq]
    have hnorm_diff : Real.sqrt (cSqNorm (cMatVec (fun r c => A r c - Ahat r c) v)) ≤
        e * Real.sqrt (cSqNorm v) := by
      refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hErr.1 (Real.sqrt_nonneg _), ?_⟩
      rw [mul_pow, Real.sq_sqrt (cSqNorm_nonneg v)]
      exact hdiff_neg.2 v
    have htri := cSqNorm_add_sqrt_le (cMatVec Ahat v) (cMatVec (fun r c => A r c - Ahat r c) v)
    rw [← hsplit] at htri
    have hsub : (s - e) * Real.sqrt (cSqNorm v) ≤ Real.sqrt (cSqNorm (cMatVec Ahat v)) := by
      nlinarith
    have hsq := pow_le_pow_left₀ (mul_nonneg hse_pos.le (Real.sqrt_nonneg _)) hsub 2
    rw [Real.sq_sqrt (cSqNorm_nonneg _), mul_pow, Real.sq_sqrt (cSqNorm_nonneg v)] at hsq
    exact hsq
  have hAinv_up : HasUpperBound Ainv (1 / s) :=
    hasUpperBound_inv_of_lowerGain hA_right hs hLow
  have hAhatInv_up : HasUpperBound AhatInv (1 / (s - e)) :=
    hasUpperBound_inv_of_lowerGain hAhat_right hse_pos hAhat_low
  have hinv_diff : (fun i j => AhatInv i j - Ainv i j) =
      fun i j => -(cMatMul Ainv (cMatMul (fun r c => Ahat r c - A r c) AhatInv) i j) := by
    funext i j
    have h1 : cMatMul Ainv (cMatMul (fun r c => Ahat r c - A r c) AhatInv) =
        fun r c => Ainv r c - AhatInv r c := by
      have hsplit : cMatMul (fun r c => Ahat r c - A r c) AhatInv =
          fun r c => cMatMul Ahat AhatInv r c - cMatMul A AhatInv r c := by
        funext r c
        unfold cMatMul
        simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [hsplit, hAhat_right]
      funext r c
      have hrow : cMatMul Ainv (fun r' c' => cId n r' c' - cMatMul A AhatInv r' c') r c =
          cMatMul Ainv (cId n) r c - cMatMul Ainv (cMatMul A AhatInv) r c := by
        unfold cMatMul
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hrow, cMatMul_cId_right, ← cMatMul_assoc, hAinv_left, cMatMul_cId_left]
    rw [h1]
    ring
  have hinv_err : HasUpperBound (fun i j => AhatInv i j - Ainv i j) (e / (s * (s - e))) := by
    rw [hinv_diff]
    have hprod := hasUpperBound_cMatMul hAinv_up (hasUpperBound_cMatMul hErr hAhatInv_up)
    have hbound : (1 / s) * (e * (1 / (s - e))) = e / (s * (s - e)) := by
      field_simp [hs.ne', hse_pos.ne']
    rw [hbound] at hprod
    exact hasUpperBound_neg hprod
  refine ⟨hAhat_low, hinv_err, fun pairs hb herr => ?_⟩
  exact (matListProd_perturbation_bound pairs hb herr).2

/-- **Claim H3 (PROVED) — Two-Sided Nulls and Gauge Ambiguity (`[Full General]`)**:
1. At `α = β = 1`, every purely imaginary input `(ir, -ir)` lies in `ker(iqMix 1 1)`.
2. When `D = diag(0, 1)` and `M = iqMix 1 (1/2)`, `D M` annihilates `M⁻¹ e₀` while `D M e₀ ≠ 0`,
   and `M D` annihilates `e₀` while `M D (M⁻¹ e₀) ≠ 0`.
3. For any nonzero `d`, rescaling `(X', H') = (d * X, H / d)` gives identical observations,
   blocking absolute source/device separation without an extra prior. -/
theorem h3_two_sided_null_and_gauge_ambiguity :
    (∀ r : ℝ, cMatVec (iqMix 1 1) (augVec (r * Complex.I)) = fun _ => 0) ∧
    (let D := cDiag2 0 1
     let M := iqMix 1 (1 / 2 : ℂ)
     let e0 : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0
     let minvE0 := cMatVec (inv2C M) e0
     cMatVec (cMatMul D M) minvE0 = (fun _ => 0) ∧
     cMatVec (cMatMul D M) e0 ≠ (fun _ => 0) ∧
     cMatVec (cMatMul M D) e0 = (fun _ => 0) ∧
     cMatVec (cMatMul M D) minvE0 ≠ (fun _ => 0)) ∧
    (∀ (d X H : ℂ), d ≠ 0 → (d * X) * (H / d) = X * H) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    funext i
    unfold cMatVec iqMix augVec
    rw [Fin.sum_univ_two]
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · rw [mat2C_00, mat2C_01]
      simp only [fin2_one_ne_zero, ↓reduceIte, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    · rw [mat2C_10, mat2C_11]
      simp only [fin2_one_ne_zero, ↓reduceIte, map_mul, Complex.conj_I,
        Complex.conj_ofReal, map_one]
      ring
  · dsimp only
    set D := cDiag2 0 1
    set M := iqMix 1 (1 / 2 : ℂ)
    set e0 : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0
    set minvE0 := cMatVec (inv2C M) e0
    have hMdet : det2C M ≠ 0 := by
      unfold M det2C iqMix
      rw [mat2C_00, mat2C_01, mat2C_10, mat2C_11]
      simp only [map_one, map_div₀, map_ofNat]
      norm_num
    have h1 : cMatVec (cMatMul D M) minvE0 = fun _ => 0 := by
      have hvec : cMatVec M minvE0 = e0 := by
        rw [← cMatVec_cMatMul, cMatMul_inv2C_right hMdet, cMatVec_cId]
      rw [cMatVec_cMatMul, hvec]
      funext i
      unfold cMatVec D cDiag2 e0
      rw [Fin.sum_univ_two]
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · rw [mat2C_00, mat2C_01]; simp
      · rw [mat2C_10, mat2C_11]; simp
    have h2 : cMatVec (cMatMul D M) e0 ≠ fun _ => 0 := by
      intro hzero
      have hrow1 := congrFun hzero 1
      unfold cMatVec cMatMul D M cDiag2 iqMix e0 at hrow1
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hrow1
      repeat (first | rw [mat2C_00] at hrow1 | rw [mat2C_01] at hrow1 |
        rw [mat2C_10] at hrow1 | rw [mat2C_11] at hrow1)
      have hif0 : (if (0 : Fin 2) = 0 then (1 : ℂ) else 0) = 1 := rfl
      have hif1 : (if (1 : Fin 2) = 0 then (1 : ℂ) else 0) = 0 := by simp
      rw [hif0, hif1] at hrow1
      simp only [map_one, map_div₀, map_ofNat] at hrow1
      norm_num at hrow1
    have h3 : cMatVec (cMatMul M D) e0 = fun _ => 0 := by
      funext i
      unfold cMatVec cMatMul D M cDiag2 iqMix e0
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
        simp
      · repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
        simp
    have h4 : cMatVec (cMatMul M D) minvE0 ≠ fun _ => 0 := by
      intro hzero
      have hrow0 := congrFun hzero 0
      unfold minvE0 cMatVec cMatMul D M inv2C adj2C det2C iqMix cDiag2 e0 at hrow0
      simp_rw [Fin.sum_univ_two] at hrow0
      repeat (first | rw [mat2C_00] at hrow0 | rw [mat2C_01] at hrow0 |
        rw [mat2C_10] at hrow0 | rw [mat2C_11] at hrow0)
      simp only [fin2_one_ne_zero, ↓reduceIte, map_one, map_div₀, map_ofNat] at hrow0
      norm_num at hrow0
    exact ⟨h1, h2, h3, h4⟩
  · intro d X H hd
    field_simp [hd]

end ClaimH3

/-! ## Section 5: `I1` (`IMPOSSIBLE`) — Single Complex Mixture Non-Separability -/

section ClaimI1

/-- **Claim I1 (IMPOSSIBLE) — Gaussian Non-Separability
(`[Core Algebraic Kernel + Exact Witness]`)**:
For any positive covariance scale `K > 0` and any mixing fraction `p ∈ (0, 1)` (in particular
`p = 1/5` vs `p = 2/5`), independent Gaussian components with variances `pK` and `(1-p)K` induce
the exact same sum law `N(0, K)` and characteristic function `exp(-t² K / 2)`. Moreover, for any
zero-mean orthogonal sources with variances `pK, (1-p)K`, the residual `S₁ - p(S₁ + S₂)` has
zero cross-covariance with `Y = S₁ + S₂` and irreducible variance `p(1-p)K > 0`. -/
theorem i1_single_mixture_gaussian_nonseparability_impossible :
    (∀ K : ℝ, 0 < K → ∀ p₁ p₂ : ℝ, 0 < p₁ → p₁ < 1 → 0 < p₂ → p₂ < 1 →
      p₁ * K + (1 - p₁) * K = K ∧
      p₂ * K + (1 - p₂) * K = K ∧
      (∀ t : ℝ, Real.exp (-(t ^ 2 * (p₁ * K)) / 2) * Real.exp (-(t ^ 2 * ((1 - p₁) * K)) / 2) =
        Real.exp (-(t ^ 2 * (p₂ * K)) / 2) * Real.exp (-(t ^ 2 * ((1 - p₂) * K)) / 2))) ∧
    ((1 / 5 : ℝ) ≠ (2 / 5 : ℝ) ∧ (1 / 5 : ℝ) ≠ 1 - (2 / 5 : ℝ)) ∧
    (∀ {R : ℕ} (w S₁ S₂ : Fin R → ℝ) (p K : ℝ),
      0 < K → 0 < p → p < 1 →
      (∑ r : Fin R, w r * S₁ r ^ 2) = p * K →
      (∑ r : Fin R, w r * S₂ r ^ 2) = (1 - p) * K →
      (∑ r : Fin R, w r * (S₁ r * S₂ r)) = 0 →
      let Y : Fin R → ℝ := fun r => S₁ r + S₂ r
      (∑ r : Fin R, w r * ((S₁ r - p * Y r) * Y r)) = 0 ∧
      0 < (∑ r : Fin R, w r * (S₁ r - p * Y r) ^ 2) ∧
      (∑ r : Fin R, w r * (S₁ r - p * Y r) ^ 2) = p * (1 - p) * K) := by
  refine ⟨?_, ⟨by norm_num, by norm_num⟩, ?_⟩
  · intro K _hK p₁ _ _ p₂ _ _
    refine ⟨by ring, by ring, fun t => ?_⟩
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  · intro R w S₁ S₂ p K hK hp0 hp1 hvar1 hvar2 hcov Y
    have horth : ∑ r : Fin R, w r * ((S₁ r - p * Y r) * Y r) = 0 := by
      have hexp : ∀ r : Fin R,
          w r * ((S₁ r - p * Y r) * Y r) =
            (1 - p) * (w r * S₁ r ^ 2) - p * (w r * S₂ r ^ 2) +
              (1 - 2 * p) * (w r * (S₁ r * S₂ r)) := by
        intro r
        dsimp only [Y]
        ring
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp_rw [← Finset.mul_sum]
      rw [hvar1, hvar2, hcov]
      ring
    have hmse : ∑ r : Fin R, w r * (S₁ r - p * Y r) ^ 2 = p * (1 - p) * K := by
      have hexp : ∀ r : Fin R,
          w r * (S₁ r - p * Y r) ^ 2 =
            (1 - p) ^ 2 * (w r * S₁ r ^ 2) + p ^ 2 * (w r * S₂ r ^ 2) -
              2 * p * (1 - p) * (w r * (S₁ r * S₂ r)) := by
        intro r
        dsimp only [Y]
        ring
      simp_rw [hexp]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp_rw [← Finset.mul_sum]
      rw [hvar1, hvar2, hcov]
      ring
    have hpos : 0 < p * (1 - p) * K := by
      have h1mp : 0 < 1 - p := sub_pos.mpr hp1
      positivity
    exact ⟨horth, by rw [hmse]; exact hpos, hmse⟩

/-- **Claim I1 (IMPOSSIBLE) — Distinct Cyclic Non-Gaussian Mixtures Are Still Unidentifiable**:
Three independent non-Gaussian sources `A, B, C` with distinct positive variance cycles
`P_j(n) = 2 + cos(2π j n / 11)` (`j = 1, 2, 3`) admit two valid two-source partitions `(A + B, C)`
and `(A, B + C)` with identical total sum `A + B + C` and identical total cyclic variance, yet
non-permutable source cycle signatures at `n = 1`. -/
theorem i1_nongaussian_distinct_cycles_nonseparability_impossible :
    let P1 : ℤ → ℝ := fun n => 2 + Real.cos (2 * Real.pi * 1 * (n : ℝ) / 11)
    let P2 : ℤ → ℝ := fun n => 2 + Real.cos (2 * Real.pi * 2 * (n : ℝ) / 11)
    let P3 : ℤ → ℝ := fun n => 2 + Real.cos (2 * Real.pi * 3 * (n : ℝ) / 11)
    (∀ n : ℤ, 0 < P1 n ∧ 0 < P2 n ∧ 0 < P3 n) ∧
    (∀ (A B C : ℤ → ℂ) (n : ℤ), (A n + B n) + C n = A n + (B n + C n)) ∧
    (∀ n : ℤ, (P1 n + P2 n) + P3 n = P1 n + (P2 n + P3 n)) ∧
    (P1 1 + P2 1 ≠ P1 1 ∧ P1 1 + P2 1 ≠ P2 1 + P3 1 ∧ P3 1 ≠ P1 1) := by
  intro P1 P2 P3
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_, ?_⟩ <;> linarith [Real.neg_one_le_cos (2 * Real.pi * 1 * (n : ℝ) / 11),
      Real.neg_one_le_cos (2 * Real.pi * 2 * (n : ℝ) / 11),
      Real.neg_one_le_cos (2 * Real.pi * 3 * (n : ℝ) / 11)]
  · intro A B C n; ring
  · intro n; ring
  · have hpi : 0 < Real.pi := Real.pi_pos
    have h2_mem : 2 * Real.pi * 1 * ((1 : ℤ) : ℝ) / 11 ∈ Set.Icc (0 : ℝ) Real.pi := by
      constructor <;> linarith
    have h4_mem : 2 * Real.pi * 2 * ((1 : ℤ) : ℝ) / 11 ∈ Set.Icc (0 : ℝ) Real.pi := by
      constructor <;> linarith
    have h6_mem : 2 * Real.pi * 3 * ((1 : ℤ) : ℝ) / 11 ∈ Set.Icc (0 : ℝ) Real.pi := by
      constructor <;> linarith
    have h12 : Real.cos (2 * Real.pi * 2 * ((1 : ℤ) : ℝ) / 11) <
        Real.cos (2 * Real.pi * 1 * ((1 : ℤ) : ℝ) / 11) :=
      Real.strictAntiOn_cos h2_mem h4_mem (by linarith)
    have h13 : Real.cos (2 * Real.pi * 3 * ((1 : ℤ) : ℝ) / 11) <
        Real.cos (2 * Real.pi * 1 * ((1 : ℤ) : ℝ) / 11) :=
      Real.strictAntiOn_cos h2_mem h6_mem (by linarith)
    have hp2 : 0 < P2 1 := by
      dsimp only [P2]; linarith [Real.neg_one_le_cos (2 * Real.pi * 2 * ((1 : ℤ) : ℝ) / 11)]
    have hne1 : P1 1 + P2 1 ≠ P1 1 := by linarith
    have hne2 : P1 1 + P2 1 ≠ P2 1 + P3 1 := by
      dsimp only [P1, P2, P3]
      linarith
    have hne3 : P3 1 ≠ P1 1 := by
      dsimp only [P1, P3]
      linarith
    exact ⟨hne1, hne2, hne3⟩

end ClaimI1

/-! ## Section 6: `I2` — Exact Two-View Finite Identifiability Criterion -/

section ClaimI2

/-- Column-line projector `P_j(A) = A E_{jj} A⁻¹` for a `2 × 2` invertible mixing matrix `A`. -/
noncomputable def colProj (A : Fin 2 → Fin 2 → ℂ) (j : Fin 2) : Fin 2 → Fin 2 → ℂ :=
  cMatMul A (cMatMul (cEjj j) (inv2C A))

lemma cEjj_add_complement :
    (fun r c => cEjj 0 r c + cEjj 1 r c) = cId 2 := by
  funext r c
  rcases fin2_eq_zero_or_one r with rfl | rfl <;> rcases fin2_eq_zero_or_one c with rfl | rfl
  · rw [cEjj0_00, cEjj1_00, cId_zero_zero]; ring
  · rw [cEjj0_01, cEjj1_01, cId_zero_one]; ring
  · rw [cEjj0_10, cEjj1_10, cId_one_zero]; ring
  · rw [cEjj0_11, cEjj1_11, cId_one_one]; ring

/-- **Claim I2 (PROVED) — Even/Odd Normal Forms and Adjugate Identity (`[Full General]`)**:
For any invertible `C` and arbitrary diagonal `D = diag(d₀, d₁)`,
`adj(C⁻ᴴ D C⁻¹) = |det C|⁻² C adj(D) Cᴴ` (even when `D` is singular). -/
theorem i2_even_odd_normal_form_and_adjugate (C : Fin 2 → Fin 2 → ℂ) (d₀ d₁ : ℂ)
    (hC : det2C C ≠ 0) :
    let Cinv := inv2C C
    let CinvH := cAdj Cinv
    let D := cDiag2 d₀ d₁
    adj2C (cMatMul CinvH (cMatMul D Cinv)) =
      fun i j => ((Complex.normSq (det2C C) : ℂ)⁻¹) *
        cMatMul C (cMatMul (adj2C D) (cAdj C)) i j := by
  intro Cinv CinvH D
  have hnorm_eq : (Complex.normSq (det2C C) : ℂ) =
      det2C C * starRingEnd ℂ (det2C C) := (Complex.mul_conj (det2C C)).symm
  funext i j
  dsimp only [Cinv, CinvH, D]
  rw [hnorm_eq]
  unfold det2C at hC
  unfold cMatMul cAdj inv2C adj2C cDiag2 det2C
  simp_rw [Fin.sum_univ_two]
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    · repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
      repeat (first | rw [map_inv₀] | rw [map_sub] | rw [map_mul] | rw [map_neg])
      field_simp [hC, star_ne_zero.mpr hC]
      ring

/-- Nonscalar similarity `M = C diag(d₀, d₁) C⁻¹` (`d₀ ≠ d₁`) forces any compatible
diagonalizing basis `C̃` to share the exact unordered pair of column projectors `{P₀(C), P₁(C)}`. -/
lemma i2_nonscalar_similarity_unique_projectors
    (C Ctilde : Fin 2 → Fin 2 → ℂ) (d₀ d₁ d₀' d₁' : ℂ)
    (hC : det2C C ≠ 0) (hCt : det2C Ctilde ≠ 0) (hne : d₀ ≠ d₁)
    (heq : cMatMul Ctilde (cMatMul (cDiag2 d₀' d₁') (inv2C Ctilde)) =
      cMatMul C (cMatMul (cDiag2 d₀ d₁) (inv2C C))) :
    (colProj Ctilde 0 = colProj C 0 ∧ colProj Ctilde 1 = colProj C 1) ∨
    (colProj Ctilde 0 = colProj C 1 ∧ colProj Ctilde 1 = colProj C 0) := by
  let U := cMatMul (inv2C C) Ctilde
  have hU_det : det2C U ≠ 0 := by
    dsimp [U]
    rw [det2C_mul]
    have hinv_det : det2C (inv2C C) ≠ 0 := by
      intro h0
      have h1 := det2C_of_cMatMul_eq_cId (cMatMul_inv2C_left hC)
      exact h1 h0
    exact mul_ne_zero hinv_det hCt
  have hU_comm : cMatMul U (cDiag2 d₀' d₁') = cMatMul (cDiag2 d₀ d₁) U := by
    have hmul : cMatMul (inv2C C)
        (cMatMul (cMatMul Ctilde (cMatMul (cDiag2 d₀' d₁') (inv2C Ctilde))) Ctilde) =
        cMatMul (inv2C C)
          (cMatMul (cMatMul C (cMatMul (cDiag2 d₀ d₁) (inv2C C))) Ctilde) := by
      rw [heq]
    rw [cMatMul_assoc Ctilde, cMatMul_assoc (cDiag2 d₀' d₁'), cMatMul_inv2C_left hCt,
      cMatMul_cId_right, ← cMatMul_assoc (inv2C C) Ctilde] at hmul
    rw [cMatMul_assoc C, ← cMatMul_assoc (inv2C C) C, cMatMul_inv2C_left hC,
      cMatMul_cId_left, cMatMul_assoc (cDiag2 d₀ d₁)] at hmul
    exact hmul
  have h00 : U 0 0 * d₀' = d₀ * U 0 0 := by
    have hc := congrFun (congrFun hU_comm 0) 0
    unfold cMatMul cDiag2 at hc
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hc
    rw [mat2C_00, mat2C_01, mat2C_10] at hc
    simpa using hc
  have h10 : U 1 0 * d₀' = d₁ * U 1 0 := by
    have hc := congrFun (congrFun hU_comm 1) 0
    unfold cMatMul cDiag2 at hc
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hc
    rw [mat2C_00, mat2C_10, mat2C_11] at hc
    simpa using hc
  have h01 : U 0 1 * d₁' = d₀ * U 0 1 := by
    have hc := congrFun (congrFun hU_comm 0) 1
    unfold cMatMul cDiag2 at hc
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hc
    rw [mat2C_00, mat2C_01, mat2C_11] at hc
    simpa using hc
  have h11 : U 1 1 * d₁' = d₁ * U 1 1 := by
    have hc := congrFun (congrFun hU_comm 1) 1
    unfold cMatMul cDiag2 at hc
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hc
    rw [mat2C_01, mat2C_10, mat2C_11] at hc
    simpa using hc
  have hC_U : Ctilde = cMatMul C U := by
    dsimp [U]
    rw [← cMatMul_assoc, cMatMul_inv2C_right hC, cMatMul_cId_left]
  have hCt_inv : inv2C Ctilde = cMatMul (inv2C U) (inv2C C) := by
    symm
    apply inv2C_unique_of_right
    rw [hC_U, cMatMul_assoc C U, ← cMatMul_assoc U (inv2C U), cMatMul_inv2C_right hU_det,
      cMatMul_cId_left, cMatMul_inv2C_right hC]
  have hproj_diag : ∀ u₀ u₁ : ℂ, u₀ ≠ 0 → u₁ ≠ 0 →
      U = cDiag2 u₀ u₁ →
      colProj Ctilde 0 = colProj C 0 ∧ colProj Ctilde 1 = colProj C 1 := by
    intro u₀ u₁ hu₀ hu₁ hUeq
    have hdiag_comm : ∀ r : Fin 2, cMatMul U (cMatMul (cEjj r) (inv2C U)) = cEjj r := by
      intro r
      have hd : (u₀ * u₁) * (u₀ * u₁)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero hu₀ hu₁)
      funext i j
      rw [hUeq]
      unfold cMatMul cDiag2 inv2C adj2C det2C
      simp_rw [Fin.sum_univ_two]
      rcases fin2_eq_zero_or_one r with rfl | rfl <;>
        rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        · repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
          repeat (first | rw [cEjj0_00] | rw [cEjj0_01] | rw [cEjj0_10] | rw [cEjj0_11] |
            rw [cEjj1_00] | rw [cEjj1_01] | rw [cEjj1_10] | rw [cEjj1_11])
          simp only [zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub,
            mul_one, one_mul, neg_zero]
          first
          | rfl
          | (rw [← hd]; ring)
    constructor
    · unfold colProj
      rw [hCt_inv, hC_U]
      simp only [cMatMul_assoc]
      rw [← cMatMul_assoc (cEjj 0) (inv2C U) (inv2C C),
        ← cMatMul_assoc U (cMatMul (cEjj 0) (inv2C U)) (inv2C C), hdiag_comm 0]
    · unfold colProj
      rw [hCt_inv, hC_U]
      simp only [cMatMul_assoc]
      rw [← cMatMul_assoc (cEjj 1) (inv2C U) (inv2C C),
        ← cMatMul_assoc U (cMatMul (cEjj 1) (inv2C U)) (inv2C C), hdiag_comm 1]
  have hproj_anti : ∀ u₀ u₁ : ℂ, u₀ ≠ 0 → u₁ ≠ 0 →
      U = mat2C 0 u₀ u₁ 0 →
      colProj Ctilde 0 = colProj C 1 ∧ colProj Ctilde 1 = colProj C 0 := by
    intro u₀ u₁ hu₀ hu₁ hUeq
    have hd : (-(u₀ * u₁)) * (-(u₀ * u₁))⁻¹ = 1 :=
      mul_inv_cancel₀ (neg_ne_zero.mpr (mul_ne_zero hu₀ hu₁))
    have hswap0 : cMatMul U (cMatMul (cEjj 0) (inv2C U)) = cEjj 1 := by
      funext i j
      rw [hUeq]
      unfold cMatMul inv2C adj2C det2C
      simp_rw [Fin.sum_univ_two]
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        · repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
          repeat (first | rw [cEjj0_00] | rw [cEjj0_01] | rw [cEjj0_10] | rw [cEjj0_11] |
            rw [cEjj1_00] | rw [cEjj1_01] | rw [cEjj1_10] | rw [cEjj1_11])
          simp only [zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub,
            mul_one, one_mul, neg_zero]
          first
          | rfl
          | (rw [← hd]; ring)
    have hswap1 : cMatMul U (cMatMul (cEjj 1) (inv2C U)) = cEjj 0 := by
      funext i j
      rw [hUeq]
      unfold cMatMul inv2C adj2C det2C
      simp_rw [Fin.sum_univ_two]
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        · repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
          repeat (first | rw [cEjj0_00] | rw [cEjj0_01] | rw [cEjj0_10] | rw [cEjj0_11] |
            rw [cEjj1_00] | rw [cEjj1_01] | rw [cEjj1_10] | rw [cEjj1_11])
          simp only [zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub,
            mul_one, one_mul, neg_zero]
          first
          | rfl
          | (rw [← hd]; ring)
    constructor
    · unfold colProj
      rw [hCt_inv, hC_U]
      simp only [cMatMul_assoc]
      rw [← cMatMul_assoc (cEjj 0) (inv2C U) (inv2C C),
        ← cMatMul_assoc U (cMatMul (cEjj 0) (inv2C U)) (inv2C C), hswap0]
    · unfold colProj
      rw [hCt_inv, hC_U]
      simp only [cMatMul_assoc]
      rw [← cMatMul_assoc (cEjj 1) (inv2C U) (inv2C C),
        ← cMatMul_assoc U (cMatMul (cEjj 1) (inv2C U)) (inv2C C), hswap1]
  by_cases hU00 : U 0 0 = 0
  · have hU10 : U 1 0 ≠ 0 := by
      intro h0
      apply hU_det
      unfold det2C
      rw [hU00, h0]
      ring
    have hd0' : d₀' = d₁ := by
      have hsub : U 1 0 * (d₀' - d₁) = 0 := by linear_combination h10
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hU10)
    have hU01 : U 0 1 ≠ 0 := by
      intro h0
      apply hU_det
      unfold det2C
      rw [hU00, h0]
      ring
    have hd1' : d₁' = d₀ := by
      have hsub : U 0 1 * (d₁' - d₀) = 0 := by linear_combination h01
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hU01)
    have hU11 : U 1 1 = 0 := by
      have hsub : (d₀ - d₁) * U 1 1 = 0 := by
        rw [hd1'] at h11
        linear_combination h11
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
    right
    refine hproj_anti (U 0 1) (U 1 0) hU01 hU10 ?_
    funext i j
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
    · exact hU00
    · rfl
    · rfl
    · exact hU11
  · have hd0' : d₀' = d₀ := by
      have hsub : U 0 0 * (d₀' - d₀) = 0 := by linear_combination h00
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hU00)
    have hU10 : U 1 0 = 0 := by
      have hsub : (d₀ - d₁) * U 1 0 = 0 := by
        rw [hd0'] at h10
        linear_combination h10
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
    have hU11 : U 1 1 ≠ 0 := by
      intro h0
      apply hU_det
      unfold det2C
      rw [hU10, h0]
      ring
    have hd1' : d₁' = d₁ := by
      have hsub : U 1 1 * (d₁' - d₁) = 0 := by linear_combination h11
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hU11)
    have hU01 : U 0 1 = 0 := by
      have hsub : (d₁ - d₀) * U 0 1 = 0 := by
        rw [hd1'] at h01
        linear_combination h01
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne.symm)
    left
    refine hproj_diag (U 0 0) (U 1 1) hU00 hU11 ?_
    funext i j
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
    · rfl
    · exact hU01
    · exact hU10
    · rfl

/-- Component passing criterion: either a nonscalar similarity diagonal `(d₀ ≠ d₁)` exists in
`Ms`, or two linearly independent congruence diagonals exist in `Hs`. -/
def ComponentPasses {K_M K_H : ℕ}
    (Ms : Fin K_M → (ℂ × ℂ)) (Hs : Fin K_H → (ℂ × ℂ)) : Prop :=
  (∃ m : Fin K_M, (Ms m).1 ≠ (Ms m).2) ∨
  (∃ h₁ h₂ : Fin K_H, (Hs h₁).1 * (Hs h₂).2 ≠ (Hs h₁).2 * (Hs h₂).1)

/-- Component column-line identifiability up to one permutation, relative to compatible
diagonal factorizations in the unrestricted `GL(2, ℂ)` model. -/
def ComponentIdentifiable {K_M K_H : ℕ} (C : Fin 2 → Fin 2 → ℂ)
    (Ms : Fin K_M → (ℂ × ℂ)) (Hs : Fin K_H → (ℂ × ℂ)) : Prop :=
  ∀ (Ctilde : Fin 2 → Fin 2 → ℂ) (Ms' : Fin K_M → (ℂ × ℂ)) (Hs' : Fin K_H → (ℂ × ℂ)),
    det2C Ctilde ≠ 0 →
    (∀ m : Fin K_M,
      cMatMul Ctilde (cMatMul (cDiag2 (Ms' m).1 (Ms' m).2) (inv2C Ctilde)) =
        cMatMul C (cMatMul (cDiag2 (Ms m).1 (Ms m).2) (inv2C C))) →
    (∀ h : Fin K_H,
      cMatMul Ctilde (cMatMul (cDiag2 (Hs' h).1 (Hs' h).2) (cAdj Ctilde)) =
        cMatMul C (cMatMul (cDiag2 (Hs h).1 (Hs h).2) (cAdj C))) →
    (colProj Ctilde 0 = colProj C 0 ∧ colProj Ctilde 1 = colProj C 1) ∨
    (colProj Ctilde 0 = colProj C 1 ∧ colProj Ctilde 1 = colProj C 0)

/-- Helper: given `C̃ diag(α', β') C̃ᴴ = C diag(α, β) Cᴴ` with `α, β ≠ 0` and
`C̃ diag(γ', δ') C̃ᴴ = C diag(γ, δ) Cᴴ` with `γ * β ≠ δ * α`, `C̃` and `C` induce
the same unordered column projectors. -/
lemma i2_congruence_pair_unique_projectors
    (C Ctilde : Fin 2 → Fin 2 → ℂ) (α β α' β' γ δ γ' δ' : ℂ)
    (hC : det2C C ≠ 0) (hCt : det2C Ctilde ≠ 0)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hα' : α' ≠ 0) (hβ' : β' ≠ 0)
    (hdiff : γ * β ≠ δ * α)
    (hBase : cMatMul Ctilde (cMatMul (cDiag2 α' β') (cAdj Ctilde)) =
      cMatMul C (cMatMul (cDiag2 α β) (cAdj C)))
    (hNum : cMatMul Ctilde (cMatMul (cDiag2 γ' δ') (cAdj Ctilde)) =
      cMatMul C (cMatMul (cDiag2 γ δ) (cAdj C))) :
    (colProj Ctilde 0 = colProj C 0 ∧ colProj Ctilde 1 = colProj C 1) ∨
    (colProj Ctilde 0 = colProj C 1 ∧ colProj Ctilde 1 = colProj C 0) := by
  have hcC : det2C (cAdj C) ≠ 0 := by rw [det2C_cAdj]; exact star_ne_zero.mpr hC
  have hcCt : det2C (cAdj Ctilde) ≠ 0 := by rw [det2C_cAdj]; exact star_ne_zero.mpr hCt
  have hinv_R : inv2C (cMatMul C (cMatMul (cDiag2 α β) (cAdj C))) =
      cMatMul (inv2C (cAdj C)) (cMatMul (cDiag2 α⁻¹ β⁻¹) (inv2C C)) := by
    symm
    apply inv2C_unique_of_right
    have hdiag_inv : cMatMul (cDiag2 α β) (cDiag2 α⁻¹ β⁻¹) = cId 2 := by
      funext i j
      unfold cMatMul cDiag2
      rw [Fin.sum_univ_two]
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        (repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11]))
      · rw [cId_zero_zero]; simp only [zero_mul, add_zero, mul_inv_cancel₀ hα]
      · rw [cId_zero_one]; ring
      · rw [cId_one_zero]; ring
      · rw [cId_one_one]; simp only [zero_mul, zero_add, mul_inv_cancel₀ hβ]
    rw [cMatMul_assoc C, cMatMul_assoc (cDiag2 α β) (cAdj C),
      ← cMatMul_assoc (cAdj C) (inv2C (cAdj C)), cMatMul_inv2C_right hcC, cMatMul_cId_left,
      ← cMatMul_assoc (cDiag2 α β), hdiag_inv, cMatMul_cId_left, cMatMul_inv2C_right hC]
  have hinv_L : inv2C (cMatMul Ctilde (cMatMul (cDiag2 α' β') (cAdj Ctilde))) =
      cMatMul (inv2C (cAdj Ctilde)) (cMatMul (cDiag2 α'⁻¹ β'⁻¹) (inv2C Ctilde)) := by
    symm
    apply inv2C_unique_of_right
    have hdiag_inv : cMatMul (cDiag2 α' β') (cDiag2 α'⁻¹ β'⁻¹) = cId 2 := by
      funext i j
      unfold cMatMul cDiag2
      rw [Fin.sum_univ_two]
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        (repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11]))
      · rw [cId_zero_zero]; simp only [zero_mul, add_zero, mul_inv_cancel₀ hα']
      · rw [cId_zero_one]; ring
      · rw [cId_one_zero]; ring
      · rw [cId_one_one]; simp only [zero_mul, zero_add, mul_inv_cancel₀ hβ']
    rw [cMatMul_assoc Ctilde, cMatMul_assoc (cDiag2 α' β') (cAdj Ctilde),
      ← cMatMul_assoc (cAdj Ctilde) (inv2C (cAdj Ctilde)), cMatMul_inv2C_right hcCt,
      cMatMul_cId_left, ← cMatMul_assoc (cDiag2 α' β'), hdiag_inv, cMatMul_cId_left,
      cMatMul_inv2C_right hCt]
  have hratio :
      cMatMul Ctilde (cMatMul (cDiag2 (γ' * α'⁻¹) (δ' * β'⁻¹)) (inv2C Ctilde)) =
        cMatMul C (cMatMul (cDiag2 (γ * α⁻¹) (δ * β⁻¹)) (inv2C C)) := by
    have hmul :
        cMatMul (cMatMul Ctilde (cMatMul (cDiag2 γ' δ') (cAdj Ctilde)))
          (inv2C (cMatMul Ctilde (cMatMul (cDiag2 α' β') (cAdj Ctilde)))) =
        cMatMul (cMatMul C (cMatMul (cDiag2 γ δ) (cAdj C)))
          (inv2C (cMatMul C (cMatMul (cDiag2 α β) (cAdj C)))) := by
      rw [hNum, hBase]
    rw [hinv_L, hinv_R] at hmul
    have hdiag_mul : ∀ x₁ x₂ y₁ y₂ : ℂ,
        cMatMul (cDiag2 x₁ x₂) (cDiag2 y₁ y₂) = cDiag2 (x₁ * y₁) (x₂ * y₂) := by
      intro x₁ x₂ y₁ y₂
      funext i j
      unfold cMatMul cDiag2
      rw [Fin.sum_univ_two]
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        · repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
          ring
    rw [cMatMul_assoc Ctilde, cMatMul_assoc (cDiag2 γ' δ') (cAdj Ctilde),
      ← cMatMul_assoc (cAdj Ctilde) (inv2C (cAdj Ctilde)), cMatMul_inv2C_right hcCt,
      cMatMul_cId_left, ← cMatMul_assoc (cDiag2 γ' δ'), hdiag_mul] at hmul
    rw [cMatMul_assoc C, cMatMul_assoc (cDiag2 γ δ) (cAdj C),
      ← cMatMul_assoc (cAdj C) (inv2C (cAdj C)), cMatMul_inv2C_right hcC,
      cMatMul_cId_left, ← cMatMul_assoc (cDiag2 γ δ), hdiag_mul] at hmul
    exact hmul
  have hnonscalar : γ * α⁻¹ ≠ δ * β⁻¹ := by
    intro h0
    apply hdiff
    calc
      γ * β = (γ * α⁻¹) * (α * β) := by field_simp [hα]
      _ = (δ * β⁻¹) * (α * β) := by rw [h0]
      _ = δ * α := by field_simp [hβ]
  exact i2_nonscalar_similarity_unique_projectors C Ctilde (γ * α⁻¹) (δ * β⁻¹)
    (γ' * α'⁻¹) (δ' * β'⁻¹) hC hCt hnonscalar hratio

/-- **Claim I2 (PROVED) — Component & Weak-Link Identifiability Criterion (`[Full General]`)**:
For any invertible root basis `C` and any adjoint-closed compatible diagonal list `(Ms, Hs)`
(representing opposite-color similarities and same-color/weak-self congruences), column lines are
identifiable up to one permutation **if and only if** `ComponentPasses Ms Hs` holds.
Furthermore, between two individually identified components, a nonzero rank-1 weak contact
`L = A_f diag(d, 0) A_gᴴ` (`d ≠ 0`) forces the two component permutations to match (`b₁ = b₂`). -/
theorem i2_component_criterion_iff {K_M K_H : ℕ} (C : Fin 2 → Fin 2 → ℂ)
    (hC : det2C C ≠ 0)
    (Ms : Fin K_M → (ℂ × ℂ)) (Hs : Fin K_H → (ℂ × ℂ))
    (hAdjClosed : ∀ h : Fin K_H, ∃ h' : Fin K_H,
      (Hs h').1 = starRingEnd ℂ (Hs h).1 ∧ (Hs h').2 = starRingEnd ℂ (Hs h).2) :
    (ComponentIdentifiable C Ms Hs ↔ ComponentPasses Ms Hs) ∧
    (∀ (d : ℂ) (b₁ b₂ : Bool), d ≠ 0 →
      (cDiag2 (if b₁ then 0 else d) (if b₁ then d else 0) =
        cDiag2 (if b₂ then 0 else d) (if b₂ then d else 0)) → b₁ = b₂) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hIdent
    by_contra hNotPass
    have hM_scalar : ∀ m : Fin K_M, (Ms m).1 = (Ms m).2 := by
      intro m
      by_contra hne
      exact hNotPass (Or.inl ⟨m, hne⟩)
    have hH_dep : ∀ h₁ h₂ : Fin K_H, (Hs h₁).1 * (Hs h₂).2 = (Hs h₁).2 * (Hs h₂).1 := by
      intro h₁ h₂
      by_contra hne
      exact hNotPass (Or.inr ⟨h₁, h₂, hne⟩)
    have hShear_diff : ∀ (S : Fin 2 → Fin 2 → ℂ),
        det2C S ≠ 0 → S 0 1 ≠ 0 → S 1 1 ≠ 0 →
        ¬ ((colProj (cMatMul C S) 0 = colProj C 0 ∧ colProj (cMatMul C S) 1 = colProj C 1) ∨
           (colProj (cMatMul C S) 0 = colProj C 1 ∧ colProj (cMatMul C S) 1 = colProj C 0)) := by
      intro S hS h01 h11 hEq
      have hinv : inv2C (cMatMul C S) = cMatMul (inv2C S) (inv2C C) := by
        symm
        apply inv2C_unique_of_right
        rw [cMatMul_assoc C S, ← cMatMul_assoc S (inv2C S), cMatMul_inv2C_right hS,
          cMatMul_cId_left, cMatMul_inv2C_right hC]
      have hconj : ∀ r : Fin 2,
          cMatMul (inv2C C) (cMatMul (colProj (cMatMul C S) r) C) =
            cMatMul S (cMatMul (cEjj r) (inv2C S)) := by
        intro r
        unfold colProj
        rw [hinv]
        simp only [cMatMul_assoc]
        rw [cMatMul_inv2C_left hC, cMatMul_cId_right,
          ← cMatMul_assoc (inv2C C) C, cMatMul_inv2C_left hC, cMatMul_cId_left]
      have hconj0 : ∀ r : Fin 2,
          cMatMul (inv2C C) (cMatMul (colProj C r) C) = cEjj r := by
        intro r
        unfold colProj
        simp only [cMatMul_assoc]
        rw [cMatMul_inv2C_left hC, cMatMul_cId_right,
          ← cMatMul_assoc (inv2C C) C, cMatMul_inv2C_left hC, cMatMul_cId_left]
      rcases hEq with ⟨_, hP1⟩ | ⟨_, hP1⟩
      · have heq1 := congrArg (fun M => cMatMul (inv2C C) (cMatMul M C)) hP1
        rw [hconj 1, hconj0 1] at heq1
        have h10 := congrFun (congrFun heq1 0) 1
        unfold cMatMul inv2C adj2C det2C at h10
        simp_rw [Fin.sum_univ_two] at h10
        rw [mat2C_01, mat2C_11] at h10
        repeat (first | rw [cEjj1_00] at h10 | rw [cEjj1_01] at h10 |
          rw [cEjj1_10] at h10 | rw [cEjj1_11] at h10)
        have hnum : S 0 1 * ((S 0 0 * S 1 1 - S 0 1 * S 1 0)⁻¹ * S 0 0) = 0 := by
          linear_combination h10
        have hS00 : S 0 0 = 0 := by
          rcases mul_eq_zero.mp hnum with h | h
          · exact False.elim (h01 h)
          · exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hS)
        have heq00 := congrFun (congrFun heq1 0) 0
        unfold cMatMul inv2C adj2C det2C at heq00
        simp_rw [Fin.sum_univ_two] at heq00
        rw [mat2C_00, mat2C_10] at heq00
        repeat (first | rw [cEjj1_00] at heq00 | rw [cEjj1_01] at heq00 |
          rw [cEjj1_10] at heq00 | rw [cEjj1_11] at heq00)
        rw [hS00] at heq00
        have hS10 : S 1 0 ≠ 0 := by
          intro h0
          apply hS
          unfold det2C
          rw [hS00, h0]
          ring
        have hdet_inv : (0 * S 1 1 - S 0 1 * S 1 0)⁻¹ ≠ 0 := by
          apply inv_ne_zero
          intro h0
          apply hS
          unfold det2C
          rw [hS00]
          exact h0
        have hzero : S 0 1 * ((0 * S 1 1 - S 0 1 * S 1 0)⁻¹ * S 1 0) = 0 := by
          linear_combination -heq00
        rcases mul_eq_zero.mp hzero with h | h
        · exact h01 h
        · rcases mul_eq_zero.mp h with h' | h'
          · exact hdet_inv h'
          · exact hS10 h'
      · have heq1 := congrArg (fun M => cMatMul (inv2C C) (cMatMul M C)) hP1
        rw [hconj 1, hconj0 0] at heq1
        have heq11 := congrFun (congrFun heq1 1) 1
        unfold cMatMul inv2C adj2C det2C at heq11
        simp_rw [Fin.sum_univ_two] at heq11
        rw [mat2C_01, mat2C_11, cEjj0_11] at heq11
        repeat (first | rw [cEjj1_00] at heq11 | rw [cEjj1_01] at heq11 |
          rw [cEjj1_10] at heq11 | rw [cEjj1_11] at heq11)
        have hzero0 : S 1 1 * ((S 0 0 * S 1 1 - S 0 1 * S 1 0)⁻¹ * S 0 0) = 0 := by
          linear_combination heq11
        have hS00 : S 0 0 = 0 := by
          rcases mul_eq_zero.mp hzero0 with h | h
          · exact False.elim (h11 h)
          · exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hS)
        have heq10 := congrFun (congrFun heq1 1) 0
        unfold cMatMul inv2C adj2C det2C at heq10
        simp_rw [Fin.sum_univ_two] at heq10
        rw [mat2C_00, mat2C_10, cEjj0_10] at heq10
        repeat (first | rw [cEjj1_00] at heq10 | rw [cEjj1_01] at heq10 |
          rw [cEjj1_10] at heq10 | rw [cEjj1_11] at heq10)
        have hzero1 : S 1 1 * ((S 0 0 * S 1 1 - S 0 1 * S 1 0)⁻¹ * (-S 1 0)) = 0 := by
          linear_combination heq10
        have hS10 : S 1 0 = 0 := by
          rcases mul_eq_zero.mp hzero1 with h | h
          · exact False.elim (h11 h)
          · exact neg_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (inv_ne_zero hS))
        apply hS
        unfold det2C
        rw [hS00, hS10]
        ring
    by_cases hH_all0 : ∀ h : Fin K_H, Hs h = (0, 0)
    · let S := mat2C 1 1 0 1
      have hSdet : det2C S ≠ 0 := by
        unfold det2C S; rw [mat2C_00, mat2C_01, mat2C_10, mat2C_11]; norm_num
      have hCtil : det2C (cMatMul C S) ≠ 0 := by rw [det2C_mul]; exact mul_ne_zero hC hSdet
      have hM_pres : ∀ m : Fin K_M,
          cMatMul (cMatMul C S) (cMatMul (cDiag2 (Ms m).1 (Ms m).2) (inv2C (cMatMul C S))) =
            cMatMul C (cMatMul (cDiag2 (Ms m).1 (Ms m).2) (inv2C C)) := by
        intro m
        have hinv : inv2C (cMatMul C S) = cMatMul (inv2C S) (inv2C C) := by
          symm
          apply inv2C_unique_of_right
          rw [cMatMul_assoc C S, ← cMatMul_assoc S (inv2C S), cMatMul_inv2C_right hSdet,
            cMatMul_cId_left, cMatMul_inv2C_right hC]
        have hmid : cMatMul S (cMatMul (cDiag2 (Ms m).1 (Ms m).2) (inv2C S)) =
            cDiag2 (Ms m).1 (Ms m).2 := by
          have hm := hM_scalar m
          funext i j
          unfold cMatMul cDiag2 inv2C adj2C S det2C
          simp_rw [Fin.sum_univ_two]
          rcases fin2_eq_zero_or_one i with rfl | rfl <;>
            rcases fin2_eq_zero_or_one j with rfl | rfl <;>
            · repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
              rw [hm]; ring
        rw [hinv]
        simp only [cMatMul_assoc]
        rw [← cMatMul_assoc (cDiag2 (Ms m).1 (Ms m).2) (inv2C S) (inv2C C),
          ← cMatMul_assoc S (cMatMul (cDiag2 (Ms m).1 (Ms m).2) (inv2C S)) (inv2C C), hmid]
      have hH_pres : ∀ h : Fin K_H,
          cMatMul (cMatMul C S) (cMatMul (cDiag2 (Hs h).1 (Hs h).2) (cAdj (cMatMul C S))) =
            cMatMul C (cMatMul (cDiag2 (Hs h).1 (Hs h).2) (cAdj C)) := by
        intro h
        have hh := hH_all0 h
        have hh1 : (Hs h).1 = 0 := congrArg Prod.fst hh
        have hh2 : (Hs h).2 = 0 := congrArg Prod.snd hh
        rw [hh1, hh2]
        funext i j
        unfold cMatMul cDiag2
        simp_rw [Fin.sum_univ_two]
        rcases fin2_eq_zero_or_one i with rfl | rfl <;>
          rcases fin2_eq_zero_or_one j with rfl | rfl <;>
          · repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
            ring
      exact hShear_diff S hSdet (by dsimp only [S]; rw [mat2C_01]; exact one_ne_zero)
        (by dsimp only [S]; rw [mat2C_11]; exact one_ne_zero)
        (hIdent (cMatMul C S) Ms Hs hCtil hM_pres hH_pres)
    · push Not at hH_all0
      rcases hH_all0 with ⟨h₀, h₀_ne⟩
      have hM_pres_any : ∀ (S : Fin 2 → Fin 2 → ℂ), det2C S ≠ 0 → ∀ m : Fin K_M,
          cMatMul (cMatMul C S) (cMatMul (cDiag2 (Ms m).1 (Ms m).2) (inv2C (cMatMul C S))) =
            cMatMul C (cMatMul (cDiag2 (Ms m).1 (Ms m).2) (inv2C C)) := by
        intro S hSdet m
        have hinv : inv2C (cMatMul C S) = cMatMul (inv2C S) (inv2C C) := by
          symm
          apply inv2C_unique_of_right
          rw [cMatMul_assoc C S, ← cMatMul_assoc S (inv2C S), cMatMul_inv2C_right hSdet,
            cMatMul_cId_left, cMatMul_inv2C_right hC]
        have hmid : cMatMul S (cMatMul (cDiag2 (Ms m).1 (Ms m).2) (inv2C S)) =
            cDiag2 (Ms m).1 (Ms m).2 := by
          have hm := hM_scalar m
          have hscale : cDiag2 (Ms m).1 (Ms m).2 = fun i j => (Ms m).1 * cId 2 i j := by
            funext i j
            unfold cDiag2
            rcases fin2_eq_zero_or_one i with rfl | rfl <;>
              rcases fin2_eq_zero_or_one j with rfl | rfl
            · rw [cId_zero_zero, mat2C_00]; ring
            · rw [cId_zero_one, mat2C_01]; ring
            · rw [cId_one_zero, mat2C_10]; ring
            · rw [cId_one_one, mat2C_11, hm]; ring
          rw [hscale]
          have hpull : cMatMul S (cMatMul (fun i j => (Ms m).1 * cId 2 i j) (inv2C S)) =
              fun i j => (Ms m).1 * cMatMul S (inv2C S) i j := by
            funext i j
            unfold cMatMul
            simp_rw [Fin.sum_univ_two]
            rcases fin2_eq_zero_or_one i with rfl | rfl <;>
              rcases fin2_eq_zero_or_one j with rfl | rfl <;>
              · repeat (first | rw [cId_zero_zero] | rw [cId_zero_one] |
                  rw [cId_one_zero] | rw [cId_one_one])
                ring
          rw [hpull, cMatMul_inv2C_right hSdet]
        rw [hinv]
        simp only [cMatMul_assoc]
        rw [← cMatMul_assoc (cDiag2 (Ms m).1 (Ms m).2) (inv2C S) (inv2C C),
          ← cMatMul_assoc S (cMatMul (cDiag2 (Ms m).1 (Ms m).2) (inv2C S)) (inv2C C), hmid]
      by_cases h1_zero : (Hs h₀).2 = 0
      · have h0_ne : (Hs h₀).1 ≠ 0 := fun h0 => h₀_ne (Prod.ext h0 h1_zero)
        let S := mat2C 1 1 0 1
        have hSdet : det2C S ≠ 0 := by
          unfold det2C S; rw [mat2C_00, mat2C_01, mat2C_10, mat2C_11]; norm_num
        have hCtil : det2C (cMatMul C S) ≠ 0 := by rw [det2C_mul]; exact mul_ne_zero hC hSdet
        have hH_pres : ∀ h : Fin K_H,
            cMatMul (cMatMul C S) (cMatMul (cDiag2 (Hs h).1 (Hs h).2) (cAdj (cMatMul C S))) =
              cMatMul C (cMatMul (cDiag2 (Hs h).1 (Hs h).2) (cAdj C)) := by
          intro h
          have hdep := hH_dep h₀ h
          rw [h1_zero, zero_mul] at hdep
          have hh2 : (Hs h).2 = 0 := (mul_eq_zero.mp hdep).resolve_left h0_ne
          have hmid : cMatMul S (cMatMul (cDiag2 (Hs h).1 (Hs h).2) (cAdj S)) =
              cDiag2 (Hs h).1 (Hs h).2 := by
            rw [hh2]
            funext i j
            unfold cMatMul cDiag2 cAdj S
            simp_rw [Fin.sum_univ_two]
            rcases fin2_eq_zero_or_one i with rfl | rfl <;>
              rcases fin2_eq_zero_or_one j with rfl | rfl <;>
              · repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
                repeat (first | rw [map_zero] | rw [map_one])
                ring
          rw [cAdj_cMatMul]
          simp only [cMatMul_assoc]
          rw [← cMatMul_assoc (cDiag2 (Hs h).1 (Hs h).2) (cAdj S) (cAdj C),
            ← cMatMul_assoc S (cMatMul (cDiag2 (Hs h).1 (Hs h).2) (cAdj S)) (cAdj C), hmid]
        exact hShear_diff S hSdet (by dsimp only [S]; rw [mat2C_01]; exact one_ne_zero)
          (by dsimp only [S]; rw [mat2C_11]; exact one_ne_zero)
          (hIdent (cMatMul C S) Ms Hs hCtil (hM_pres_any S hSdet) hH_pres)
      · by_cases h0_zero : (Hs h₀).1 = 0
        · let S := mat2C 1 0 1 1
          have hSdet : det2C S ≠ 0 := by
            unfold det2C S; rw [mat2C_00, mat2C_01, mat2C_10, mat2C_11]; norm_num
          have hCtil : det2C (cMatMul C S) ≠ 0 := by rw [det2C_mul]; exact mul_ne_zero hC hSdet
          have hH_pres : ∀ h : Fin K_H,
              cMatMul (cMatMul C S) (cMatMul (cDiag2 (Hs h).1 (Hs h).2) (cAdj (cMatMul C S))) =
                cMatMul C (cMatMul (cDiag2 (Hs h).1 (Hs h).2) (cAdj C)) := by
            intro h
            have hdep := hH_dep h₀ h
            rw [h0_zero, zero_mul] at hdep
            have hh1 : (Hs h).1 = 0 := (mul_eq_zero.mp hdep.symm).resolve_left h1_zero
            have hmid : cMatMul S (cMatMul (cDiag2 (Hs h).1 (Hs h).2) (cAdj S)) =
                cDiag2 (Hs h).1 (Hs h).2 := by
              rw [hh1]
              funext i j
              unfold cMatMul cDiag2 cAdj S
              simp_rw [Fin.sum_univ_two]
              rcases fin2_eq_zero_or_one i with rfl | rfl <;>
                rcases fin2_eq_zero_or_one j with rfl | rfl <;>
                · repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
                  repeat (first | rw [map_zero] | rw [map_one])
                  ring
            rw [cAdj_cMatMul]
            simp only [cMatMul_assoc]
            rw [← cMatMul_assoc (cDiag2 (Hs h).1 (Hs h).2) (cAdj S) (cAdj C),
              ← cMatMul_assoc S (cMatMul (cDiag2 (Hs h).1 (Hs h).2) (cAdj S)) (cAdj C), hmid]
          have hcompat := hIdent (cMatMul C S) Ms Hs hCtil (hM_pres_any S hSdet) hH_pres
          have hinv : inv2C (cMatMul C S) = cMatMul (inv2C S) (inv2C C) := by
            symm
            apply inv2C_unique_of_right
            rw [cMatMul_assoc C S, ← cMatMul_assoc S (inv2C S), cMatMul_inv2C_right hSdet,
              cMatMul_cId_left, cMatMul_inv2C_right hC]
          have hconj : ∀ r : Fin 2,
              cMatMul (inv2C C) (cMatMul (colProj (cMatMul C S) r) C) =
                cMatMul S (cMatMul (cEjj r) (inv2C S)) := by
            intro r
            unfold colProj
            rw [hinv]
            simp only [cMatMul_assoc]
            rw [cMatMul_inv2C_left hC, cMatMul_cId_right,
              ← cMatMul_assoc (inv2C C) C, cMatMul_inv2C_left hC, cMatMul_cId_left]
          have hconj0 : ∀ r : Fin 2,
              cMatMul (inv2C C) (cMatMul (colProj C r) C) = cEjj r := by
            intro r
            unfold colProj
            simp only [cMatMul_assoc]
            rw [cMatMul_inv2C_left hC, cMatMul_cId_right,
              ← cMatMul_assoc (inv2C C) C, cMatMul_inv2C_left hC, cMatMul_cId_left]
          rcases hcompat with ⟨hP0, _⟩ | ⟨hP0, _⟩
          · have heq0 := congrArg (fun M => cMatMul (inv2C C) (cMatMul M C)) hP0
            rw [hconj 0, hconj0 0] at heq0
            have h10 := congrFun (congrFun heq0 1) 0
            unfold cMatMul inv2C adj2C S det2C at h10
            simp_rw [Fin.sum_univ_two] at h10
            repeat (first | rw [mat2C_00] at h10 | rw [mat2C_01] at h10 |
              rw [mat2C_10] at h10 | rw [mat2C_11] at h10 |
              rw [cEjj0_00] at h10 | rw [cEjj0_01] at h10 |
              rw [cEjj0_10] at h10 | rw [cEjj0_11] at h10)
            norm_num at h10
          · have heq0 := congrArg (fun M => cMatMul (inv2C C) (cMatMul M C)) hP0
            rw [hconj 0, hconj0 1] at heq0
            have h00 := congrFun (congrFun heq0 0) 0
            unfold cMatMul inv2C adj2C S det2C at h00
            simp_rw [Fin.sum_univ_two] at h00
            repeat (first | rw [mat2C_00] at h00 | rw [mat2C_01] at h00 |
              rw [mat2C_10] at h00 | rw [mat2C_11] at h00 |
              rw [cEjj0_00] at h00 | rw [cEjj0_01] at h00 |
              rw [cEjj0_10] at h00 | rw [cEjj0_11] at h00)
            rw [cEjj1_00] at h00
            norm_num at h00
        · obtain ⟨h₀', hconj1, hconj2⟩ := hAdjClosed h₀
          have hratio_real : (Hs h₀).1 * starRingEnd ℂ (Hs h₀).2 =
              starRingEnd ℂ (Hs h₀).1 * (Hs h₀).2 := by
            have hd := hH_dep h₀ h₀'
            rw [hconj1, hconj2] at hd
            rw [mul_comm (Hs h₀).2] at hd
            exact hd
          have hratio_im : ((Hs h₀).2 / (Hs h₀).1).im = 0 := by
            have hdiv : ((Hs h₀).2 / (Hs h₀).1) =
                starRingEnd ℂ ((Hs h₀).2 / (Hs h₀).1) := by
              rw [map_div₀]
              field_simp [h0_zero, star_ne_zero.mpr h0_zero]
              linear_combination -hratio_real
            have him := congrArg Complex.im hdiv
            rw [Complex.conj_im] at him
            linarith
          let t : ℝ := ((Hs h₀).2 / (Hs h₀).1).re
          have ht_cast : (t : ℂ) = (Hs h₀).2 / (Hs h₀).1 :=
            Complex.ext rfl hratio_im.symm
          have ht_ne : t ≠ 0 := by
            intro h0
            rw [h0, Complex.ofReal_zero] at ht_cast
            exact h1_zero (div_eq_zero_iff.mp ht_cast.symm |>.resolve_right h0_zero)
          by_cases ht_pos : 0 < t
          · let k : ℝ := Real.sqrt t
            have hk_pos : 0 < k := Real.sqrt_pos.mpr ht_pos
            have hk2 : k ^ 2 = t := Real.sq_sqrt ht_pos.le
            let S := mat2C (3 / 5 : ℂ) (-4 / (5 * (k : ℂ))) (4 * (k : ℂ) / 5) (3 / 5 : ℂ)
            have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
            have hSdet : det2C S ≠ 0 := by
              unfold det2C S
              rw [mat2C_00, mat2C_01, mat2C_10, mat2C_11]
              have hdet1 : (3 / 5 : ℂ) * (3 / 5 : ℂ) -
                  (-4 / (5 * (k : ℂ))) * (4 * (k : ℂ) / 5) = 1 := by
                field_simp [hkC]; ring
              rw [hdet1]
              exact one_ne_zero
            have hCtil : det2C (cMatMul C S) ≠ 0 := by rw [det2C_mul]; exact mul_ne_zero hC hSdet
            have hH_pres : ∀ h : Fin K_H,
                cMatMul (cMatMul C S) (cMatMul (cDiag2 (Hs h).1 (Hs h).2) (cAdj (cMatMul C S))) =
                  cMatMul C (cMatMul (cDiag2 (Hs h).1 (Hs h).2) (cAdj C)) := by
              intro h
              have hh2 : (Hs h).2 = (t : ℂ) * (Hs h).1 := by
                have hdep := hH_dep h₀ h
                have hdiv : (Hs h).2 = ((Hs h₀).2 / (Hs h₀).1) * (Hs h).1 := by
                  field_simp [h0_zero]
                  calc
                    (Hs h).2 * (Hs h₀).1 = (Hs h₀).1 * (Hs h).2 := mul_comm _ _
                    _ = (Hs h₀).2 * (Hs h).1 := hdep
                rwa [ht_cast]
              have hmid : cMatMul S (cMatMul (cDiag2 (Hs h).1 (Hs h).2) (cAdj S)) =
                  cDiag2 (Hs h).1 (Hs h).2 := by
                rw [hh2]
                have hk2C : (k : ℂ) ^ 2 = (t : ℂ) := by rw [← Complex.ofReal_pow, hk2]
                funext i j
                unfold cMatMul cDiag2 cAdj S
                simp_rw [Fin.sum_univ_two]
                have hkc : starRingEnd ℂ (k : ℂ) = (k : ℂ) := Complex.conj_ofReal k
                rcases fin2_eq_zero_or_one i with rfl | rfl <;>
                  rcases fin2_eq_zero_or_one j with rfl | rfl
                · repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
                  repeat (first | rw [map_div₀] | rw [map_neg] | rw [map_mul] |
                    rw [map_ofNat] | rw [hkc])
                  field_simp [hkC]
                  linear_combination (-16 * (Hs h).1) * hk2C
                · repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
                  repeat (first | rw [map_div₀] | rw [map_mul] | rw [map_ofNat] | rw [hkc])
                  field_simp [hkC]
                  linear_combination (12 * (Hs h).1) * hk2C
                · repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
                  repeat (first | rw [map_div₀] | rw [map_neg] | rw [map_mul] |
                    rw [map_ofNat] | rw [hkc])
                  field_simp [hkC]
                  linear_combination (12 * (Hs h).1) * hk2C
                · repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
                  repeat (first | rw [map_div₀] | rw [map_mul] | rw [map_ofNat] | rw [hkc])
                  field_simp [hkC]
                  linear_combination (16 * (Hs h).1) * hk2C
              rw [cAdj_cMatMul]
              simp only [cMatMul_assoc]
              rw [← cMatMul_assoc (cDiag2 (Hs h).1 (Hs h).2) (cAdj S) (cAdj C),
                ← cMatMul_assoc S (cMatMul (cDiag2 (Hs h).1 (Hs h).2) (cAdj S)) (cAdj C), hmid]
            have hS01 : S 0 1 ≠ 0 := by
              dsimp only [S]
              rw [mat2C_01]
              intro h0
              have h4 : (-4 : ℂ) = 0 := (div_eq_zero_iff.mp h0).resolve_right
                (mul_ne_zero (by norm_num) hkC)
              norm_num at h4
            have hS11 : S 1 1 ≠ 0 := by
              dsimp only [S]; rw [mat2C_11]; norm_num
            exact hShear_diff S hSdet hS01 hS11
              (hIdent (cMatMul C S) Ms Hs hCtil (hM_pres_any S hSdet) hH_pres)
          · have ht_neg : t < 0 := lt_of_le_of_ne (not_lt.mp ht_pos) ht_ne
            let s : ℝ := -t
            have hs_pos : 0 < s := neg_pos.mpr ht_neg
            let k : ℝ := Real.sqrt s
            have hk_pos : 0 < k := Real.sqrt_pos.mpr hs_pos
            have hk2 : k ^ 2 = -t := Real.sq_sqrt hs_pos.le
            let S := mat2C (5 / 3 : ℂ) (4 / (3 * (k : ℂ))) (4 * (k : ℂ) / 3) (5 / 3 : ℂ)
            have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
            have hSdet : det2C S ≠ 0 := by
              unfold det2C S
              rw [mat2C_00, mat2C_01, mat2C_10, mat2C_11]
              have hdet1 : (5 / 3 : ℂ) * (5 / 3 : ℂ) -
                  (4 / (3 * (k : ℂ))) * (4 * (k : ℂ) / 3) = 1 := by
                field_simp [hkC]; ring
              rw [hdet1]
              exact one_ne_zero
            have hCtil : det2C (cMatMul C S) ≠ 0 := by rw [det2C_mul]; exact mul_ne_zero hC hSdet
            have hH_pres : ∀ h : Fin K_H,
                cMatMul (cMatMul C S) (cMatMul (cDiag2 (Hs h).1 (Hs h).2) (cAdj (cMatMul C S))) =
                  cMatMul C (cMatMul (cDiag2 (Hs h).1 (Hs h).2) (cAdj C)) := by
              intro h
              have hh2 : (Hs h).2 = (t : ℂ) * (Hs h).1 := by
                have hdep := hH_dep h₀ h
                have hdiv : (Hs h).2 = ((Hs h₀).2 / (Hs h₀).1) * (Hs h).1 := by
                  field_simp [h0_zero]
                  calc
                    (Hs h).2 * (Hs h₀).1 = (Hs h₀).1 * (Hs h).2 := mul_comm _ _
                    _ = (Hs h₀).2 * (Hs h).1 := hdep
                rwa [ht_cast]
              have hmid : cMatMul S (cMatMul (cDiag2 (Hs h).1 (Hs h).2) (cAdj S)) =
                  cDiag2 (Hs h).1 (Hs h).2 := by
                rw [hh2]
                have hk2C : (k : ℂ) ^ 2 = -(t : ℂ) := by
                  rw [← Complex.ofReal_pow, hk2, Complex.ofReal_neg]
                funext i j
                unfold cMatMul cDiag2 cAdj S
                simp_rw [Fin.sum_univ_two]
                have hkc : starRingEnd ℂ (k : ℂ) = (k : ℂ) := Complex.conj_ofReal k
                rcases fin2_eq_zero_or_one i with rfl | rfl <;>
                  rcases fin2_eq_zero_or_one j with rfl | rfl
                · repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
                  repeat (first | rw [map_div₀] | rw [map_mul] | rw [map_ofNat] | rw [hkc])
                  field_simp [hkC]
                  linear_combination (16 * (Hs h).1) * hk2C
                · repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
                  repeat (first | rw [map_div₀] | rw [map_mul] | rw [map_ofNat] | rw [hkc])
                  field_simp [hkC]
                  linear_combination (20 * (Hs h).1) * hk2C
                · repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
                  repeat (first | rw [map_div₀] | rw [map_mul] | rw [map_ofNat] | rw [hkc])
                  field_simp [hkC]
                  linear_combination (20 * (Hs h).1) * hk2C
                · repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
                  repeat (first | rw [map_div₀] | rw [map_mul] | rw [map_ofNat] | rw [hkc])
                  field_simp [hkC]
                  linear_combination (16 * (Hs h).1) * hk2C
              rw [cAdj_cMatMul]
              simp only [cMatMul_assoc]
              rw [← cMatMul_assoc (cDiag2 (Hs h).1 (Hs h).2) (cAdj S) (cAdj C),
                ← cMatMul_assoc S (cMatMul (cDiag2 (Hs h).1 (Hs h).2) (cAdj S)) (cAdj C), hmid]
            have hS01 : S 0 1 ≠ 0 := by
              dsimp only [S]
              rw [mat2C_01]
              intro h0
              have h4 : (4 : ℂ) = 0 := (div_eq_zero_iff.mp h0).resolve_right
                (mul_ne_zero (by norm_num) hkC)
              norm_num at h4
            have hS11 : S 1 1 ≠ 0 := by
              dsimp only [S]; rw [mat2C_11]; norm_num
            exact hShear_diff S hSdet hS01 hS11
              (hIdent (cMatMul C S) Ms Hs hCtil (hM_pres_any S hSdet) hH_pres)
  · rintro (⟨m, hm⟩ | ⟨h₁, h₂, hdet⟩) Ctilde Ms' Hs' hCt hM hH
    · exact i2_nonscalar_similarity_unique_projectors C Ctilde (Ms m).1 (Ms m).2
        (Ms' m).1 (Ms' m).2 hC hCt hm (hM m)
    · have hcC : det2C (cAdj C) ≠ 0 := by rw [det2C_cAdj]; exact star_ne_zero.mpr hC
      have hdet_nz : ∀ a b a' b' : ℂ, a * b ≠ 0 →
          cMatMul Ctilde (cMatMul (cDiag2 a' b') (cAdj Ctilde)) =
            cMatMul C (cMatMul (cDiag2 a b) (cAdj C)) → a' * b' ≠ 0 := by
        intro a b a' b' hab heq h0
        have hd := congrArg det2C heq
        rw [det2C_mul, det2C_mul, det2C_mul, det2C_mul] at hd
        have hdiag : det2C (cDiag2 a b) = a * b := by
          unfold det2C cDiag2; rw [mat2C_00, mat2C_01, mat2C_10, mat2C_11]; ring
        have hdiag' : det2C (cDiag2 a' b') = a' * b' := by
          unfold det2C cDiag2; rw [mat2C_00, mat2C_01, mat2C_10, mat2C_11]; ring
        rw [hdiag, hdiag', h0, zero_mul, mul_zero] at hd
        exact mul_ne_zero hC (mul_ne_zero hab hcC) hd.symm
      by_cases h2_nz : (Hs h₂).1 * (Hs h₂).2 ≠ 0
      · have h2'_nz := hdet_nz _ _ _ _ h2_nz (hH h₂)
        exact i2_congruence_pair_unique_projectors C Ctilde
          (Hs h₂).1 (Hs h₂).2 (Hs' h₂).1 (Hs' h₂).2
          (Hs h₁).1 (Hs h₁).2 (Hs' h₁).1 (Hs' h₁).2
          hC hCt (left_ne_zero_of_mul h2_nz) (right_ne_zero_of_mul h2_nz)
          (left_ne_zero_of_mul h2'_nz) (right_ne_zero_of_mul h2'_nz)
          hdet (hH h₂) (hH h₁)
      · by_cases h1_nz : (Hs h₁).1 * (Hs h₁).2 ≠ 0
        · have h1'_nz := hdet_nz _ _ _ _ h1_nz (hH h₁)
          exact i2_congruence_pair_unique_projectors C Ctilde
            (Hs h₁).1 (Hs h₁).2 (Hs' h₁).1 (Hs' h₁).2
            (Hs h₂).1 (Hs h₂).2 (Hs' h₂).1 (Hs' h₂).2
            hC hCt (left_ne_zero_of_mul h1_nz) (right_ne_zero_of_mul h1_nz)
            (left_ne_zero_of_mul h1'_nz) (right_ne_zero_of_mul h1'_nz)
            (by intro h; apply hdet; linear_combination -h) (hH h₁) (hH h₂)
        · have hsum_eq : cMatMul Ctilde
              (cMatMul (cDiag2 ((Hs' h₁).1 + (Hs' h₂).1) ((Hs' h₁).2 + (Hs' h₂).2))
                (cAdj Ctilde)) =
              cMatMul C
                (cMatMul (cDiag2 ((Hs h₁).1 + (Hs h₂).1) ((Hs h₁).2 + (Hs h₂).2)) (cAdj C)) := by
            have h1 := hH h₁
            have h2 := hH h₂
            funext i j
            have hadd := congrFun (congrFun h1 i) j
            have hadd2 := congrFun (congrFun h2 i) j
            unfold cMatMul cDiag2 at hadd hadd2 ⊢
            simp_rw [Fin.sum_univ_two] at hadd hadd2 ⊢
            rcases fin2_eq_zero_or_one i with rfl | rfl <;>
              rcases fin2_eq_zero_or_one j with rfl | rfl <;>
              · repeat (first | rw [mat2C_00] at hadd hadd2 ⊢ | rw [mat2C_01] at hadd hadd2 ⊢ |
                  rw [mat2C_10] at hadd hadd2 ⊢ | rw [mat2C_11] at hadd hadd2 ⊢)
                linear_combination hadd + hadd2
          have hsum_nz : ((Hs h₁).1 + (Hs h₂).1) * ((Hs h₁).2 + (Hs h₂).2) ≠ 0 := by
            push Not at h1_nz h2_nz
            rcases mul_eq_zero.mp h1_nz with h11 | h12 <;>
              rcases mul_eq_zero.mp h2_nz with h21 | h22
            · rw [h11, h21, zero_mul, mul_zero] at hdet
              exact False.elim (hdet rfl)
            · rw [h11, h22, zero_add, add_zero]
              intro hmul0
              rcases mul_eq_zero.mp hmul0 with h21' | h12'
              · rw [h21', mul_zero] at hdet; exact hdet (by rw [h11, zero_mul])
              · rw [h12', zero_mul] at hdet; exact hdet (by rw [h22, mul_zero])
            · rw [h12, h21, add_zero, zero_add]
              intro hmul0
              rcases mul_eq_zero.mp hmul0 with h11' | h22'
              · rw [h11', zero_mul] at hdet; exact hdet (by rw [h21, mul_zero])
              · rw [h22', mul_zero] at hdet; exact hdet (by rw [h12, zero_mul])
            · rw [h12, h22, mul_zero, zero_mul] at hdet
              exact False.elim (hdet rfl)
          have hsum'_nz := hdet_nz _ _ _ _ hsum_nz hsum_eq
          have hsum_diff : (Hs h₁).1 * ((Hs h₁).2 + (Hs h₂).2) ≠
              (Hs h₁).2 * ((Hs h₁).1 + (Hs h₂).1) := by
            intro heq
            apply hdet
            linear_combination heq
          exact i2_congruence_pair_unique_projectors C Ctilde
            ((Hs h₁).1 + (Hs h₂).1) ((Hs h₁).2 + (Hs h₂).2)
            ((Hs' h₁).1 + (Hs' h₂).1) ((Hs' h₁).2 + (Hs' h₂).2)
            (Hs h₁).1 (Hs h₁).2 (Hs' h₁).1 (Hs' h₁).2
            hC hCt (left_ne_zero_of_mul hsum_nz) (right_ne_zero_of_mul hsum_nz)
            (left_ne_zero_of_mul hsum'_nz) (right_ne_zero_of_mul hsum'_nz)
            hsum_diff hsum_eq (hH h₁)
  · intro d b₁ b₂ hd heq
    have h00 := congrFun (congrFun heq 0) 0
    unfold cDiag2 at h00
    rw [mat2C_00] at h00
    cases b₁ <;> cases b₂
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte] at h00; exact absurd h00 hd
    · simp only [Bool.false_eq_true, ↓reduceIte] at h00; exact absurd h00.symm hd
    · rfl

end ClaimI2

/-! ## Section 7: `I3` — Local Basin Contraction (31)–(32), Projector Bounds (33) -/

section ClaimI3

lemma vecNorm_add_le {n : ℕ} (x y : Fin n → ℝ) :
    vecNorm (fun i => x i + y i) ≤ vecNorm x + vecNorm y := by
  have hx : 0 ≤ vecSqNorm x := vecSqNorm_nonneg x
  have hy : 0 ≤ vecSqNorm y := vecSqNorm_nonneg y
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (vecNorm_nonneg x) (vecNorm_nonneg y), ?_⟩
  unfold vecSqNorm
  have hexp : ∀ i : Fin n, (x i + y i) ^ 2 = (x i) ^ 2 + (y i) ^ 2 + 2 * (x i * y i) :=
    fun i => by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdot := dotProd_le_vecNorm_mul x y
  unfold dotProd at hdot
  unfold vecNorm at hdot ⊢
  have hx' : (∑ i : Fin n, (x i) ^ 2) = vecSqNorm x := rfl
  have hy' : (∑ i : Fin n, (y i) ^ 2) = vecSqNorm y := rfl
  rw [hx', hy', add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  linarith

lemma vecNorm_neg {n : ℕ} (x : Fin n → ℝ) : vecNorm (fun i => -x i) = vecNorm x := by
  unfold vecNorm vecSqNorm
  simp

lemma vecNorm_triangle {n : ℕ} (x y z : Fin n → ℝ) :
    vecNorm (fun i => x i - z i) ≤
      vecNorm (fun i => x i - y i) + vecNorm (fun i => y i - z i) := by
  have hsum : (fun i => x i - z i) = fun i => (x i - y i) + (y i - z i) := by
    funext i; ring
  rw [hsum]
  exact vecNorm_add_le _ _

/-- **Claim I3 (PROVED) — Contraction Basin (31) and Quadratic Newton (32) (`[Full General]`)**:
Under the basin hypotheses (31): `0 < r < 1/2`, `0 < σ`, `0 ≤ M_D`, `0 ≤ δ`,
`e = (1+r)² δ ≤ σr/16`, `‖x_*‖ ≤ r/4`, and `2(1+r)δ + 2M_D r ≤ σ/2`:
1. Any `1/2`-contraction `T` on the `r`-ball around `x_*` with `‖T(x_*) - x_*‖ ≤ e/σ` maps the
   ball into itself, generates an exponentially Cauchy sequence `‖x_{k+1} - x_k‖ ≤ 2⁻ᵏ · (e/σ)`,
   and any fixed point `xhat` in the ball is unique and satisfies `‖xhat - x_*‖ ≤ 2e/σ` and
   `‖xhat‖ ≤ 3r/8`.
2. Any exact Newton sequence with `‖x_{j+1} - xhat‖ ≤ (2 M_D / σ) ‖x_j - xhat‖²` starting from
   `0` stays in `{‖x - xhat‖ ≤ 3r/8}` and satisfies `‖x_j - xhat‖ ≤ (1/2)^j · (3r/8)`. -/
theorem i3_basin_contraction_and_quadratic_newton {d : ℕ}
    (xstar xhat : Fin d → ℝ) (T : (Fin d → ℝ) → (Fin d → ℝ))
    (r σ M_D δ : ℝ)
    (hr0 : 0 < r) (_hr1 : r < 1 / 2) (hσ : 0 < σ) (_hMD : 0 ≤ M_D) (hδ : 0 ≤ δ)
    (hxstar : vecNorm xstar ≤ r / 4)
    (hlip : 2 * (1 + r) * δ + 2 * M_D * r ≤ σ / 2)
    (he : (1 + r) ^ 2 * δ ≤ σ * r / 16)
    (hcenter : vecNorm (fun i => T xstar i - xstar i) ≤ ((1 + r) ^ 2 * δ) / σ)
    (hcontract : ∀ x y : Fin d → ℝ,
      vecNorm (fun i => x i - xstar i) ≤ r →
      vecNorm (fun i => y i - xstar i) ≤ r →
      vecNorm (fun i => T x i - T y i) ≤ (1 / 2 : ℝ) * vecNorm (fun i => x i - y i)) :
    let e := (1 + r) ^ 2 * δ
    let seq : ℕ → (Fin d → ℝ) := Nat.rec xstar (fun _ prev => T prev)
    (∀ k : ℕ,
      vecNorm (fun i => seq k i - xstar i) ≤ 2 * (e / σ) ∧
      vecNorm (fun i => seq (k + 1) i - seq k i) ≤ (1 / 2 : ℝ) ^ k * (e / σ)) ∧
    (vecNorm (fun i => xhat i - xstar i) ≤ r → T xhat = xhat →
      vecNorm (fun i => xhat i - xstar i) ≤ 2 * e / σ ∧
      vecNorm xhat ≤ 3 * r / 8 ∧
      (∀ xhat' : Fin d → ℝ, vecNorm (fun i => xhat' i - xstar i) ≤ r → T xhat' = xhat' →
        xhat' = xhat)) ∧
    (∀ nseq : ℕ → (Fin d → ℝ),
      nseq 0 = (fun _ => 0) →
      (∀ j : ℕ, vecNorm (fun i => nseq (j + 1) i - xhat i) ≤
        (2 * M_D / σ) * (vecNorm (fun i => nseq j i - xhat i)) ^ 2) →
      vecNorm xhat ≤ 3 * r / 8 →
      ∀ j : ℕ,
        vecNorm (fun i => nseq j i - xhat i) ≤ (1 / 2 : ℝ) ^ j * (3 * r / 8)) := by
  intro e seq
  have hLip_r : 2 * M_D * r ≤ σ / 2 := by
    have hnonneg : 0 ≤ 2 * (1 + r) * δ := by positivity
    linarith
  have he_nn : 0 ≤ e := by dsimp [e]; positivity
  have hstep_r : 2 * (e / σ) ≤ r / 8 := by
    have hmul : 2 * (e / σ) = 2 * e / σ := by ring
    rw [hmul, div_le_iff₀ hσ]
    linarith
  have hball_r : 2 * (e / σ) ≤ r := by linarith
  have hseq : ∀ k : ℕ,
      vecNorm (fun i => seq k i - xstar i) ≤ 2 * (1 - (1 / 2 : ℝ) ^ k) * (e / σ) ∧
      vecNorm (fun i => seq (k + 1) i - seq k i) ≤ (1 / 2 : ℝ) ^ k * (e / σ) := by
    intro k
    induction k with
    | zero =>
      have h0 : vecNorm (fun i => seq 0 i - xstar i) = 0 := by
        have hz : (fun i => seq 0 i - xstar i) = fun _ => 0 := by
          funext i; change xstar i - xstar i = 0; ring
        rw [hz]
        unfold vecNorm vecSqNorm
        simp
      rw [h0]
      refine ⟨by norm_num, ?_⟩
      rw [pow_zero, one_mul]
      exact hcenter
    | succ k ih =>
      have hball_k : vecNorm (fun i => seq k i - xstar i) ≤ r := by
        have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by norm_num) k
        have h1 : 2 * (1 - (1 / 2 : ℝ) ^ k) * (e / σ) ≤ 2 * (e / σ) := by
          nlinarith [div_nonneg he_nn hσ.le]
        linarith [ih.1, h1, hball_r]
      have htri_k : vecNorm (fun i => seq (k + 1) i - xstar i) ≤
          vecNorm (fun i => seq (k + 1) i - seq k i) +
            vecNorm (fun i => seq k i - xstar i) :=
        vecNorm_triangle (seq (k + 1)) (seq k) xstar
      have hbound_k1 : vecNorm (fun i => seq (k + 1) i - xstar i) ≤
          2 * (1 - (1 / 2 : ℝ) ^ (k + 1)) * (e / σ) := by
        have hexp : (1 / 2 : ℝ) ^ k * (e / σ) + 2 * (1 - (1 / 2 : ℝ) ^ k) * (e / σ) =
            2 * (1 - (1 / 2 : ℝ) ^ (k + 1)) * (e / σ) := by
          rw [pow_succ]; ring
        linarith [htri_k, ih.1, ih.2]
      have hball_k1 : vecNorm (fun i => seq (k + 1) i - xstar i) ≤ r := by
        have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := pow_nonneg (by norm_num) (k + 1)
        have h1 : 2 * (1 - (1 / 2 : ℝ) ^ (k + 1)) * (e / σ) ≤ 2 * (e / σ) := by
          nlinarith [div_nonneg he_nn hσ.le]
        linarith [hbound_k1, h1, hball_r]
      have hstep_k1 : vecNorm (fun i => seq (k + 2) i - seq (k + 1) i) ≤
          (1 / 2 : ℝ) ^ (k + 1) * (e / σ) := by
        change vecNorm (fun i => T (seq (k + 1)) i - T (seq k) i) ≤ (1 / 2 : ℝ) ^ (k + 1) * (e / σ)
        have hc := hcontract (seq (k + 1)) (seq k) hball_k1 hball_k
        have hmul := mul_le_mul_of_nonneg_left ih.2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hp : (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * (e / σ)) = (1 / 2 : ℝ) ^ (k + 1) * (e / σ) := by
          rw [pow_succ]; ring
        linarith [hc, hmul]
      exact ⟨hbound_k1, hstep_k1⟩
  refine ⟨fun k => ⟨?_, (hseq k).2⟩, ?_, ?_⟩
  · have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by norm_num) k
    have h1 : 2 * (1 - (1 / 2 : ℝ) ^ k) * (e / σ) ≤ 2 * (e / σ) := by
      nlinarith [div_nonneg he_nn hσ.le]
    exact le_trans (hseq k).1 h1
  · intro hball_xhat hfix
    have hdiff : vecNorm (fun i => xhat i - xstar i) ≤
        (1 / 2 : ℝ) * vecNorm (fun i => xhat i - xstar i) + e / σ := by
      have h0 : vecNorm (fun i => xhat i - xstar i) ≤
          vecNorm (fun i => T xhat i - T xstar i) +
            vecNorm (fun i => T xstar i - xstar i) := by
        rw [hfix]
        exact vecNorm_triangle xhat (T xstar) xstar
      have hx_r : vecNorm (fun i => xstar i - xstar i) ≤ r := by
        have hz : (fun i => xstar i - xstar i) = fun _ => 0 := by funext i; ring
        rw [hz]
        unfold vecNorm vecSqNorm
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, Real.sqrt_zero]
        exact hr0.le
      have hc := hcontract xhat xstar hball_xhat hx_r
      linarith [h0, hc, hcenter]
    have h2e : vecNorm (fun i => xhat i - xstar i) ≤ 2 * e / σ := by
      linarith [hdiff, show 2 * (e / σ) = 2 * e / σ by ring]
    have hxhat_norm : vecNorm xhat ≤ 3 * r / 8 := by
      have hadd : vecNorm xhat ≤
          vecNorm (fun i => xhat i - xstar i) + vecNorm xstar := by
        have heq : xhat = fun i => (xhat i - xstar i) + xstar i := by funext i; ring
        conv_lhs => rw [heq]
        exact vecNorm_add_le _ _
      have h2e' : 2 * e / σ ≤ r / 8 := by
        have heq : 2 * e / σ = 2 * (e / σ) := by ring
        linarith [hstep_r]
      linarith [hadd, h2e, h2e', hxstar]
    refine ⟨h2e, hxhat_norm, ?_⟩
    intro xhat' hball' hfix'
    have hc := hcontract xhat' xhat hball' hball_xhat
    rw [hfix', hfix] at hc
    have h0 : vecNorm (fun i => xhat' i - xhat i) ≤ 0 := by linarith
    have hsq0 : vecSqNorm (fun i => xhat' i - xhat i) ≤ 0 := by
      have hge := Real.sqrt_nonneg (vecSqNorm (fun i => xhat' i - xhat i))
      have heq0 : vecNorm (fun i => xhat' i - xhat i) = 0 := le_antisymm h0 hge
      unfold vecNorm at heq0
      have hsq := congrArg (fun t => t ^ 2) heq0
      rw [Real.sq_sqrt (vecSqNorm_nonneg _), zero_pow (by norm_num)] at hsq
      exact hsq.le
    funext i
    have hi : (xhat' i - xhat i) ^ 2 ≤ 0 := by
      have hmem : (xhat' i - xhat i) ^ 2 ≤ vecSqNorm (fun j => xhat' j - xhat j) :=
        show (xhat' i - xhat i) ^ 2 ≤ ∑ j : Fin d, (xhat' j - xhat j) ^ 2 from
          Finset.single_le_sum (fun j _ => sq_nonneg (xhat' j - xhat j)) (Finset.mem_univ i)
      exact le_trans hmem hsq0
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))
  · intro nseq hn0 hquad hinit j
    induction j with
    | zero =>
      rw [hn0, pow_zero, one_mul]
      have heq : (fun i => (0 : ℝ) - xhat i) = fun i => -xhat i := by funext i; ring
      rw [heq, vecNorm_neg]
      exact hinit
    | succ j ih =>
      have hgain_le : (2 * M_D / σ) * (3 * r / 8) ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hσ]
        nlinarith [hLip_r, hr0]
      have hpow_le : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hstep1 : vecNorm (fun i => nseq j i - xhat i) ≤ 3 * r / 8 := by
        have hpos_r : 0 ≤ 3 * r / 8 := by linarith
        calc
          vecNorm (fun i => nseq j i - xhat i) ≤ (1 / 2 : ℝ) ^ j * (3 * r / 8) := ih
          _ ≤ 1 * (3 * r / 8) := mul_le_mul_of_nonneg_right hpow_le hpos_r
          _ = 3 * r / 8 := one_mul _
      have hcoef_nn : 0 ≤ 2 * M_D / σ := by positivity
      calc
        vecNorm (fun i => nseq (j + 1) i - xhat i)
            ≤ (2 * M_D / σ) * (vecNorm (fun i => nseq j i - xhat i)) ^ 2 := hquad j
        _ = ((2 * M_D / σ) * vecNorm (fun i => nseq j i - xhat i)) *
              vecNorm (fun i => nseq j i - xhat i) := by ring
        _ ≤ ((2 * M_D / σ) * (3 * r / 8)) *
              ((1 / 2 : ℝ) ^ j * (3 * r / 8)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hstep1 hcoef_nn) ih
              (vecNorm_nonneg _) (mul_nonneg hcoef_nn (by linarith))
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * (3 * r / 8)) := by
            refine mul_le_mul_of_nonneg_right hgain_le ?_
            exact mul_nonneg (pow_nonneg (by norm_num) j) (by linarith)
        _ = (1 / 2 : ℝ) ^ (j + 1) * (3 * r / 8) := by rw [pow_succ]; ring

/-- **Claim I3 (PROVED) — Projector Perturbation and Separation Bound (33) (`[Full General]`)**:
For `P = B₀ (I + X)⁻¹ E_{jj} (I + X) B₀⁻¹` and `Phat = B₀ (I + Xhat)⁻¹ E_{jj} (I + Xhat) B₀⁻¹`
with `‖X‖, ‖Xhat‖ ≤ a < 1`, `‖Xhat - X‖ ≤ d_x`, `‖B₀‖ ≤ M_B`, and `‖B₀⁻¹‖ ≤ M_Binv`
(`κ = M_B M_Binv`), we have `‖Phat - P‖ ≤ 2κ / (1-a)² · d_x`, `‖Phat‖ ≤ κ(1+a)/(1-a)`, and
the noisy separation bound `‖Phat (Y₀ + W) - P Y₀‖ ≤ (2κ/(1-a)²) d_x ‖Y₀‖ + κ(1+a)/(1-a) ‖W‖`. -/
theorem i3_projector_and_separation_bound
    (B₀ B₀inv X Xhat Zinv ZhatInv : Fin 2 → Fin 2 → ℂ) (j : Fin 2)
    (M_B M_Binv a dx : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hB₀ : HasUpperBound B₀ M_B) (hB₀inv : HasUpperBound B₀inv M_Binv)
    (hX : HasUpperBound X a) (hXhat : HasUpperBound Xhat a)
    (hdx : HasUpperBound (fun r c => Xhat r c - X r c) dx)
    (hZinv_left : cMatMul Zinv (fun r c => cId 2 r c + X r c) = cId 2)
    (hZinv_right : cMatMul (fun r c => cId 2 r c + X r c) Zinv = cId 2)
    (hZhatInv_right : cMatMul (fun r c => cId 2 r c + Xhat r c) ZhatInv = cId 2) :
    let κ := M_B * M_Binv
    let Z := fun r c => cId 2 r c + X r c
    let Zhat := fun r c => cId 2 r c + Xhat r c
    let P := cMatMul B₀ (cMatMul Zinv (cMatMul (cEjj j) (cMatMul Z B₀inv)))
    let Phat := cMatMul B₀ (cMatMul ZhatInv (cMatMul (cEjj j) (cMatMul Zhat B₀inv)))
    HasUpperBound (fun r c => Phat r c - P r c) (2 * κ / (1 - a) ^ 2 * dx) ∧
    HasUpperBound Phat (κ * (1 + a) / (1 - a)) ∧
    ∀ Y₀ W : Fin 2 → ℂ,
      Real.sqrt (cSqNorm (fun i => cMatVec Phat (fun k => Y₀ k + W k) i - cMatVec P Y₀ i)) ≤
        (2 * κ / (1 - a) ^ 2 * dx) * Real.sqrt (cSqNorm Y₀) +
          (κ * (1 + a) / (1 - a)) * Real.sqrt (cSqNorm W) := by
  intro κ Z Zhat P Phat
  have h1ma_pos : 0 < 1 - a := sub_pos.mpr ha1
  have hZ_up : HasUpperBound Z (1 + a) := hasUpperBound_add (hasUpperBound_cId 2) hX
  have hZhat_up : HasUpperBound Zhat (1 + a) := hasUpperBound_add (hasUpperBound_cId 2) hXhat
  have hZ_low : HasLowerGain Z (1 - a) := by
    refine ⟨h1ma_pos.le, fun v => ?_⟩
    have hsplit : v = fun i => cMatVec Z v i + cMatVec (fun r c => -X r c) v i := by
      funext i
      unfold cMatVec Z cId
      have hid : (∑ j : Fin 2, ((if i = j then (1 : ℂ) else 0) + X i j) * v j) =
          v i + ∑ j : Fin 2, X i j * v j := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        have h1 : ∀ k : Fin 2, (if i = k then (1 : ℂ) else 0) * v k =
            if k = i then v i else 0 := by
          intro k
          by_cases hk : i = k
          · subst hk; simp
          · have hk' : k ≠ i := fun h => hk h.symm; simp only [hk, hk', ↓reduceIte, zero_mul]
        rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_ite_eq']
        simp
      have hneg : (∑ j : Fin 2, (-X i j) * v j) = -(∑ j : Fin 2, X i j * v j) := by
        simp_rw [neg_mul]; rw [Finset.sum_neg_distrib]
      rw [hid, hneg]
      ring
    have htri := cSqNorm_add_sqrt_le (cMatVec Z v) (cMatVec (fun r c => -X r c) v)
    rw [← hsplit] at htri
    have hX_neg : Real.sqrt (cSqNorm (cMatVec (fun r c => -X r c) v)) ≤
        a * Real.sqrt (cSqNorm v) := by
      refine Real.sqrt_le_iff.mpr ⟨mul_nonneg ha0 (Real.sqrt_nonneg _), ?_⟩
      rw [mul_pow, Real.sq_sqrt (cSqNorm_nonneg v)]
      exact (hasUpperBound_neg hX).2 v
    have hsub : (1 - a) * Real.sqrt (cSqNorm v) ≤ Real.sqrt (cSqNorm (cMatVec Z v)) := by linarith
    have hsq := pow_le_pow_left₀ (mul_nonneg h1ma_pos.le (Real.sqrt_nonneg _)) hsub 2
    rw [Real.sq_sqrt (cSqNorm_nonneg _), mul_pow, Real.sq_sqrt (cSqNorm_nonneg v)] at hsq
    exact hsq
  have hZhat_low : HasLowerGain Zhat (1 - a) := by
    refine ⟨h1ma_pos.le, fun v => ?_⟩
    have hsplit : v = fun i => cMatVec Zhat v i + cMatVec (fun r c => -Xhat r c) v i := by
      funext i
      unfold cMatVec Zhat cId
      have hid : (∑ j : Fin 2, ((if i = j then (1 : ℂ) else 0) + Xhat i j) * v j) =
          v i + ∑ j : Fin 2, Xhat i j * v j := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        have h1 : ∀ k : Fin 2, (if i = k then (1 : ℂ) else 0) * v k =
            if k = i then v i else 0 := by
          intro k
          by_cases hk : i = k
          · subst hk; simp
          · have hk' : k ≠ i := fun h => hk h.symm; simp only [hk, hk', ↓reduceIte, zero_mul]
        rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_ite_eq']
        simp
      have hneg : (∑ j : Fin 2, (-Xhat i j) * v j) = -(∑ j : Fin 2, Xhat i j * v j) := by
        simp_rw [neg_mul]; rw [Finset.sum_neg_distrib]
      rw [hid, hneg]
      ring
    have htri := cSqNorm_add_sqrt_le (cMatVec Zhat v) (cMatVec (fun r c => -Xhat r c) v)
    rw [← hsplit] at htri
    have hX_neg : Real.sqrt (cSqNorm (cMatVec (fun r c => -Xhat r c) v)) ≤
        a * Real.sqrt (cSqNorm v) := by
      refine Real.sqrt_le_iff.mpr ⟨mul_nonneg ha0 (Real.sqrt_nonneg _), ?_⟩
      rw [mul_pow, Real.sq_sqrt (cSqNorm_nonneg v)]
      exact (hasUpperBound_neg hXhat).2 v
    have hsub : (1 - a) * Real.sqrt (cSqNorm v) ≤ Real.sqrt (cSqNorm (cMatVec Zhat v)) := by
      linarith
    have hsq := pow_le_pow_left₀ (mul_nonneg h1ma_pos.le (Real.sqrt_nonneg _)) hsub 2
    rw [Real.sq_sqrt (cSqNorm_nonneg _), mul_pow, Real.sq_sqrt (cSqNorm_nonneg v)] at hsq
    exact hsq
  have hZinv_up : HasUpperBound Zinv (1 / (1 - a)) :=
    hasUpperBound_inv_of_lowerGain hZinv_right h1ma_pos hZ_low
  have hZhatInv_up : HasUpperBound ZhatInv (1 / (1 - a)) :=
    hasUpperBound_inv_of_lowerGain hZhatInv_right h1ma_pos hZhat_low
  have hZdiff : (fun r c => Zhat r c - Z r c) = fun r c => Xhat r c - X r c := by
    funext r c; dsimp [Z, Zhat]; ring
  have hZinv_diff : (fun r c => ZhatInv r c - Zinv r c) =
      fun r c => -(cMatMul Zinv (cMatMul (fun r' c' => Zhat r' c' - Z r' c') ZhatInv) r c) := by
    funext r c
    have h1 : cMatMul Zinv (cMatMul (fun r' c' => Zhat r' c' - Z r' c') ZhatInv) =
        fun r' c' => Zinv r' c' - ZhatInv r' c' := by
      have hsplit : cMatMul (fun r' c' => Zhat r' c' - Z r' c') ZhatInv =
          fun r' c' => cMatMul Zhat ZhatInv r' c' - cMatMul Z ZhatInv r' c' := by
        funext r' c'; unfold cMatMul; simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [hsplit, hZhatInv_right]
      funext r' c'
      have hrow : cMatMul Zinv (fun r'' c'' => cId 2 r'' c'' - cMatMul Z ZhatInv r'' c'') r' c' =
          cMatMul Zinv (cId 2) r' c' - cMatMul Zinv (cMatMul Z ZhatInv) r' c' := by
        unfold cMatMul; simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hrow, cMatMul_cId_right, ← cMatMul_assoc, hZinv_left, cMatMul_cId_left]
    rw [h1]; ring
  have hZinv_err : HasUpperBound (fun r c => ZhatInv r c - Zinv r c) (dx / (1 - a) ^ 2) := by
    rw [hZinv_diff, hZdiff]
    have hp := hasUpperBound_cMatMul hZinv_up (hasUpperBound_cMatMul hdx hZhatInv_up)
    have hbd : 1 / (1 - a) * (dx * (1 / (1 - a))) = dx / (1 - a) ^ 2 := by
      field_simp [h1ma_pos.ne']
    rw [hbd] at hp
    exact hasUpperBound_neg hp
  have hcore_diff :
      (fun r c =>
        cMatMul ZhatInv (cMatMul (cEjj j) Zhat) r c -
          cMatMul Zinv (cMatMul (cEjj j) Z) r c) =
      fun r c =>
        cMatMul (fun r' c' => ZhatInv r' c' - Zinv r' c') (cMatMul (cEjj j) Zhat) r c +
          cMatMul Zinv (cMatMul (cEjj j) (fun r' c' => Zhat r' c' - Z r' c')) r c := by
    funext r c
    unfold cMatMul
    simp_rw [Fin.sum_univ_two]
    ring
  have hcore_up : HasUpperBound
      (fun r c =>
        cMatMul ZhatInv (cMatMul (cEjj j) Zhat) r c -
          cMatMul Zinv (cMatMul (cEjj j) Z) r c)
      (2 / (1 - a) ^ 2 * dx) := by
    rw [hcore_diff]
    have ht1 := hasUpperBound_cMatMul hZinv_err
      (hasUpperBound_cMatMul (hasUpperBound_cEjj j) hZhat_up)
    have hZdiff_up : HasUpperBound (fun r' c' => Zhat r' c' - Z r' c') dx := by
      rw [hZdiff]; exact hdx
    have ht2 := hasUpperBound_cMatMul hZinv_up
      (hasUpperBound_cMatMul (hasUpperBound_cEjj j) hZdiff_up)
    have hadd := hasUpperBound_add ht1 ht2
    have hbd : dx / (1 - a) ^ 2 * (1 * (1 + a)) + 1 / (1 - a) * (1 * dx) =
        2 / (1 - a) ^ 2 * dx := by
      field_simp [h1ma_pos.ne']
      ring
    rwa [hbd] at hadd
  have hP_diff_form : (fun r c => Phat r c - P r c) =
      cMatMul B₀ (cMatMul
        (fun r c =>
          cMatMul ZhatInv (cMatMul (cEjj j) Zhat) r c -
            cMatMul Zinv (cMatMul (cEjj j) Z) r c) B₀inv) := by
    funext r c
    dsimp only [Phat, P]
    unfold cMatMul
    simp_rw [Fin.sum_univ_two]
    ring
  have hP_err : HasUpperBound (fun r c => Phat r c - P r c) (2 * κ / (1 - a) ^ 2 * dx) := by
    rw [hP_diff_form]
    have hp := hasUpperBound_cMatMul hB₀ (hasUpperBound_cMatMul hcore_up hB₀inv)
    have hbd : M_B * (2 / (1 - a) ^ 2 * dx * M_Binv) = 2 * κ / (1 - a) ^ 2 * dx := by
      dsimp [κ]; ring
    rwa [hbd] at hp
  have hPhat_up : HasUpperBound Phat (κ * (1 + a) / (1 - a)) := by
    dsimp only [Phat]
    have hp := hasUpperBound_cMatMul hB₀
      (hasUpperBound_cMatMul hZhatInv_up
        (hasUpperBound_cMatMul (hasUpperBound_cEjj j)
          (hasUpperBound_cMatMul hZhat_up hB₀inv)))
    have hbd : M_B * (1 / (1 - a) * (1 * ((1 + a) * M_Binv))) = κ * (1 + a) / (1 - a) := by
      dsimp [κ]; field_simp [h1ma_pos.ne']
    rwa [hbd] at hp
  refine ⟨hP_err, hPhat_up, fun Y₀ W => ?_⟩
  have hsplit : (fun i => cMatVec Phat (fun k => Y₀ k + W k) i - cMatVec P Y₀ i) =
      fun i => cMatVec (fun r c => Phat r c - P r c) Y₀ i + cMatVec Phat W i := by
    funext i
    unfold cMatVec
    simp_rw [mul_add, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  have htri := cSqNorm_add_sqrt_le (cMatVec (fun r c => Phat r c - P r c) Y₀) (cMatVec Phat W)
  have h1 : Real.sqrt (cSqNorm (cMatVec (fun r c => Phat r c - P r c) Y₀)) ≤
      (2 * κ / (1 - a) ^ 2 * dx) * Real.sqrt (cSqNorm Y₀) := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hP_err.1 (Real.sqrt_nonneg _), ?_⟩
    rw [mul_pow, Real.sq_sqrt (cSqNorm_nonneg Y₀)]
    exact hP_err.2 Y₀
  have h2 : Real.sqrt (cSqNorm (cMatVec Phat W)) ≤
      (κ * (1 + a) / (1 - a)) * Real.sqrt (cSqNorm W) := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hPhat_up.1 (Real.sqrt_nonneg _), ?_⟩
    rw [mul_pow, Real.sq_sqrt (cSqNorm_nonneg W)]
    exact hPhat_up.2 W
  linarith

/-- **Claim I3 (PROVED) — Empirical Fourth-Cumulant Error Bridge (`[Full General]`)**:
1. If true second-order moments satisfy `‖m_ij‖ ≤ √B_*` and every degree-2 and degree-4 empirical
   monomial has estimation error `≤ z`, then the empirical fourth cumulant error is at most
   `z + 3 * (2 * √B_* * z + z²)`.
2. On any finite probability space with `D_m` monomials each having MSE `≤ B_* / m`, the union
   probability that any monomial exceeds error `z > 0` is at most `D_m * B_* / (m * z²)`. -/
theorem i3_empirical_cumulant_error_bridge
    (m4 m4_hat p12 p12_hat q34 q34_hat p13 p13_hat q24 q24_hat p14 p14_hat q23 q23_hat : ℂ)
    (Bstar z : ℝ) (_hB : 0 ≤ Bstar) (hz : 0 ≤ z)
    (hm4 : ‖m4_hat - m4‖ ≤ z)
    (hp12 : ‖p12_hat - p12‖ ≤ z) (hq34 : ‖q34_hat - q34‖ ≤ z)
    (hp13 : ‖p13_hat - p13‖ ≤ z) (hq24 : ‖q24_hat - q24‖ ≤ z)
    (hp14 : ‖p14_hat - p14‖ ≤ z) (hq23 : ‖q23_hat - q23‖ ≤ z)
    (hb12 : ‖p12‖ ≤ Real.sqrt Bstar) (hb34 : ‖q34‖ ≤ Real.sqrt Bstar)
    (hb13 : ‖p13‖ ≤ Real.sqrt Bstar) (hb24 : ‖q24‖ ≤ Real.sqrt Bstar)
    (hb14 : ‖p14‖ ≤ Real.sqrt Bstar) (hb23 : ‖q23‖ ≤ Real.sqrt Bstar) :
    ‖(m4_hat - p12_hat * q34_hat - p13_hat * q24_hat - p14_hat * q23_hat) -
      (m4 - p12 * q34 - p13 * q24 - p14 * q23)‖ ≤
      z + 3 * (2 * Real.sqrt Bstar * z + z ^ 2) ∧
    ∀ {Ω D_m m : ℕ} (prob : Fin Ω → ℝ) (err : Fin D_m → Fin Ω → ℝ),
      (0 < m) → (0 < z) →
      (∀ ω : Fin Ω, 0 ≤ prob ω) →
      (∀ j : Fin D_m, ∑ ω : Fin Ω, prob ω * (err j ω) ^ 2 ≤ Bstar / (m : ℝ)) →
      (∑ j : Fin D_m, ∑ ω : Fin Ω, if z ≤ |err j ω| then prob ω else 0) ≤
        (D_m : ℝ) * Bstar / ((m : ℝ) * z ^ 2) := by
  have hprod : ∀ a a' b b' : ℂ,
      ‖a' - a‖ ≤ z → ‖b' - b‖ ≤ z → ‖a‖ ≤ Real.sqrt Bstar → ‖b‖ ≤ Real.sqrt Bstar →
      ‖a' * b' - a * b‖ ≤ 2 * Real.sqrt Bstar * z + z ^ 2 := by
    intro a a' b b' ha hb hba hbb
    have hdecomp : a' * b' - a * b = (a' - a) * b + a * (b' - b) + (a' - a) * (b' - b) := by ring
    rw [hdecomp]
    calc
      ‖(a' - a) * b + a * (b' - b) + (a' - a) * (b' - b)‖
          ≤ ‖(a' - a) * b + a * (b' - b)‖ + ‖(a' - a) * (b' - b)‖ := norm_add_le _ _
      _ ≤ (‖(a' - a) * b‖ + ‖a * (b' - b)‖) + ‖(a' - a) * (b' - b)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = ‖a' - a‖ * ‖b‖ + ‖a‖ * ‖b' - b‖ + ‖a' - a‖ * ‖b' - b‖ := by
          simp only [Complex.norm_mul]
      _ ≤ z * Real.sqrt Bstar + Real.sqrt Bstar * z + z * z := by
          refine add_le_add (add_le_add
            (mul_le_mul ha hbb (norm_nonneg _) hz)
            (mul_le_mul hba hb (norm_nonneg _) (Real.sqrt_nonneg _)))
            (mul_le_mul ha hb (norm_nonneg _) hz)
      _ = 2 * Real.sqrt Bstar * z + z ^ 2 := by ring
  have h1 := hprod p12 p12_hat q34 q34_hat hp12 hq34 hb12 hb34
  have h2 := hprod p13 p13_hat q24 q24_hat hp13 hq24 hb13 hb24
  have h3 := hprod p14 p14_hat q23 q23_hat hp14 hq23 hb14 hb23
  refine ⟨?_, ?_⟩
  · have hsplit :
        (m4_hat - p12_hat * q34_hat - p13_hat * q24_hat - p14_hat * q23_hat) -
          (m4 - p12 * q34 - p13 * q24 - p14 * q23) =
        (m4_hat - m4) - (p12_hat * q34_hat - p12 * q34) -
          (p13_hat * q24_hat - p13 * q24) - (p14_hat * q23_hat - p14 * q23) := by ring
    rw [hsplit]
    calc
      ‖(m4_hat - m4) - (p12_hat * q34_hat - p12 * q34) -
          (p13_hat * q24_hat - p13 * q24) - (p14_hat * q23_hat - p14 * q23)‖
          ≤ ‖(m4_hat - m4) - (p12_hat * q34_hat - p12 * q34) -
              (p13_hat * q24_hat - p13 * q24)‖ + ‖p14_hat * q23_hat - p14 * q23‖ :=
            norm_sub_le _ _
      _ ≤ (‖(m4_hat - m4) - (p12_hat * q34_hat - p12 * q34)‖ +
            ‖p13_hat * q24_hat - p13 * q24‖) + ‖p14_hat * q23_hat - p14 * q23‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ((‖m4_hat - m4‖ + ‖p12_hat * q34_hat - p12 * q34‖) +
            ‖p13_hat * q24_hat - p13 * q24‖) + ‖p14_hat * q23_hat - p14 * q23‖ :=
          add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ z + 3 * (2 * Real.sqrt Bstar * z + z ^ 2) := by linarith
  · intro Ω D_m m prob err hm hz_pos hprob hmse
    have hz2 : 0 < z ^ 2 := sq_pos_of_pos hz_pos
    have hmarkov : ∀ j : Fin D_m,
        (∑ ω : Fin Ω, if z ≤ |err j ω| then prob ω else 0) ≤ Bstar / ((m : ℝ) * z ^ 2) := by
      intro j
      have hterm : ∀ ω : Fin Ω,
          (if z ≤ |err j ω| then prob ω else 0) * z ^ 2 ≤ prob ω * (err j ω) ^ 2 := by
        intro ω
        by_cases hge : z ≤ |err j ω|
        · simp only [hge, ↓reduceIte]
          have hsq : z ^ 2 ≤ (err j ω) ^ 2 := by
            rw [← sq_abs (err j ω)]
            exact pow_le_pow_left₀ hz_pos.le hge 2
          exact mul_le_mul_of_nonneg_left hsq (hprob ω)
        · simp only [hge, ↓reduceIte, zero_mul]
          exact mul_nonneg (hprob ω) (sq_nonneg _)
      have hsum : (∑ ω : Fin Ω, if z ≤ |err j ω| then prob ω else 0) * z ^ 2 ≤
          Bstar / (m : ℝ) := by
        calc
          (∑ ω : Fin Ω, if z ≤ |err j ω| then prob ω else 0) * z ^ 2
              = ∑ ω : Fin Ω, (if z ≤ |err j ω| then prob ω else 0) * z ^ 2 := Finset.sum_mul _ _ _
          _ ≤ ∑ ω : Fin Ω, prob ω * (err j ω) ^ 2 := Finset.sum_le_sum (fun ω _ => hterm ω)
          _ ≤ Bstar / (m : ℝ) := hmse j
      have hdiv := (le_div_iff₀ hz2).mpr hsum
      have hdiv_eq : (Bstar / (m : ℝ)) / z ^ 2 = Bstar / ((m : ℝ) * z ^ 2) := by
        field_simp [Nat.cast_ne_zero.mpr hm.ne', hz2.ne']
      rwa [hdiv_eq] at hdiv
    calc
      (∑ j : Fin D_m, ∑ ω : Fin Ω, if z ≤ |err j ω| then prob ω else 0)
          ≤ ∑ _j : Fin D_m, Bstar / ((m : ℝ) * z ^ 2) :=
            Finset.sum_le_sum (fun j _ => hmarkov j)
      _ = (D_m : ℝ) * (Bstar / ((m : ℝ) * z ^ 2)) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = (D_m : ℝ) * Bstar / ((m : ℝ) * z ^ 2) := by ring

end ClaimI3

/-! ## Section 8: `I4` — All-Cycle Flat-Channel Search, Closed Projectors, and Off-Grid DFT -/

section ClaimI4

/-- **Claim I4 (PROVED) — Traceless Square Identity and Projectors (`[Full General]`)**:
1. Every traceless `2 × 2` complex matrix `D` satisfies `D² = (tr(D²)/2) I`.
2. When `z = tr(D²)/2 ≠ 0` and `γ² = z`, `P_± = (I ± D/γ)/2` are complementary idempotent
   projectors (`P_+ + P_- = I`, `P_±² = P_±`, `P_+ P_- = 0`).
3. For `M = A diag(d₀, d₁) A⁻¹` (`d₀ ≠ d₁`), `D = M - (tr M / 2) I`, and `γ = (d₀ - d₁)/2`,
   `P_+ = A E₀₀ A⁻¹` and `P_- = A E₁₁ A⁻¹`. -/
theorem i4_traceless_square_and_closed_projectors
    (D : Fin 2 → Fin 2 → ℂ) (htr : cTrace D = 0) :
    let z := cTrace (cMatMul D D) / 2
    (cMatMul D D = fun i j => z * cId 2 i j) ∧
    (∀ γ : ℂ, γ ^ 2 = z → z ≠ 0 →
      let Pp : Fin 2 → Fin 2 → ℂ := fun i j => (cId 2 i j + D i j / γ) / 2
      let Pm : Fin 2 → Fin 2 → ℂ := fun i j => (cId 2 i j - D i j / γ) / 2
      (fun i j => Pp i j + Pm i j) = cId 2 ∧
      cMatMul Pp Pp = Pp ∧
      cMatMul Pm Pm = Pm ∧
      cMatMul Pp Pm = (fun _ _ => 0)) ∧
    (∀ (A : Fin 2 → Fin 2 → ℂ) (d₀ d₁ : ℂ),
      det2C A ≠ 0 → d₀ ≠ d₁ →
      let M := cMatMul A (cMatMul (cDiag2 d₀ d₁) (inv2C A))
      let D_M : Fin 2 → Fin 2 → ℂ := fun i j => M i j - (cTrace M / 2) * cId 2 i j
      let γ := (d₀ - d₁) / 2
      cTrace D_M = 0 ∧
      γ ^ 2 = cTrace (cMatMul D_M D_M) / 2 ∧
      (fun i j => (cId 2 i j + D_M i j / γ) / 2) = colProj A 0 ∧
      (fun i j => (cId 2 i j - D_M i j / γ) / 2) = colProj A 1) := by
  intro z
  have hD11 : D 1 1 = -D 0 0 := by
    unfold cTrace at htr
    rw [Fin.sum_univ_two] at htr
    exact eq_neg_of_add_eq_zero_right htr
  have hsq : cMatMul D D = fun i j => z * cId 2 i j := by
    funext i j
    dsimp only [z]
    unfold cTrace cMatMul
    simp_rw [Fin.sum_univ_two]
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
    · rw [cId_zero_zero, hD11]; ring
    · rw [cId_zero_one, hD11]; ring
    · rw [cId_one_zero, hD11]; ring
    · rw [cId_one_one, hD11]; ring
  refine ⟨hsq, ?_, ?_⟩
  · intro γ hγ hz Pp Pm
    have hγ_ne : γ ≠ 0 := fun h0 => hz (by rw [← hγ, h0]; ring)
    have hsum : (fun i j => Pp i j + Pm i j) = cId 2 := by
      funext i j; dsimp only [Pp, Pm]; ring
    have hidem_p : cMatMul Pp Pp = Pp := by
      funext i j
      dsimp only [Pp]
      unfold cMatMul
      have h1 : ∑ k : Fin 2, ((cId 2 i k + D i k / γ) / 2) * ((cId 2 k j + D k j / γ) / 2) =
          (cMatMul (cId 2) (cId 2) i j +
            (cMatMul (cId 2) D i j + cMatMul D (cId 2) i j) / γ +
            cMatMul D D i j / γ ^ 2) / 4 := by
        unfold cMatMul
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
          Fin.sum_univ_two]
        ring
      rw [h1, cMatMul_cId_left, cMatMul_cId_left, cMatMul_cId_right, hsq, hγ]
      field_simp [hγ_ne]
      ring
    have hidem_m : cMatMul Pm Pm = Pm := by
      funext i j
      dsimp only [Pm]
      unfold cMatMul
      have h1 : ∑ k : Fin 2, ((cId 2 i k - D i k / γ) / 2) * ((cId 2 k j - D k j / γ) / 2) =
          (cMatMul (cId 2) (cId 2) i j -
            (cMatMul (cId 2) D i j + cMatMul D (cId 2) i j) / γ +
            cMatMul D D i j / γ ^ 2) / 4 := by
        unfold cMatMul
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
          Fin.sum_univ_two]
        ring
      rw [h1, cMatMul_cId_left, cMatMul_cId_left, cMatMul_cId_right, hsq, hγ]
      field_simp [hγ_ne]
      ring
    have horth : cMatMul Pp Pm = fun _ _ => 0 := by
      funext i j
      dsimp only [Pp, Pm]
      unfold cMatMul
      have h1 : ∑ k : Fin 2, ((cId 2 i k + D i k / γ) / 2) * ((cId 2 k j - D k j / γ) / 2) =
          (cMatMul (cId 2) (cId 2) i j - cMatMul (cId 2) D i j / γ +
            cMatMul D (cId 2) i j / γ - cMatMul D D i j / γ ^ 2) / 4 := by
        unfold cMatMul
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
          Fin.sum_univ_two]
        ring
      rw [h1, cMatMul_cId_left, cMatMul_cId_left, cMatMul_cId_right, hsq, hγ]
      field_simp [hγ_ne]
      ring
    exact ⟨hsum, hidem_p, hidem_m, horth⟩
  · intro A d₀ d₁ hA hd M D_M γ
    have htrM : cTrace M = d₀ + d₁ := by
      dsimp only [M]
      rw [cTrace_cMatMul_comm A, cMatMul_assoc (cDiag2 d₀ d₁), cMatMul_inv2C_left hA,
        cMatMul_cId_right]
      unfold cTrace cDiag2
      rw [Fin.sum_univ_two, mat2C_00, mat2C_11]
    have hDM_eq : D_M = cMatMul A (cMatMul (cDiag2 γ (-γ)) (inv2C A)) := by
      have hdiag : (fun i j => cDiag2 d₀ d₁ i j - ((d₀ + d₁) / 2) * cId 2 i j) =
          cDiag2 γ (-γ) := by
        funext i j
        dsimp only [γ]
        unfold cDiag2
        rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
        · rw [cId_zero_zero, mat2C_00, mat2C_00]; ring
        · rw [cId_zero_one, mat2C_01, mat2C_01]; ring
        · rw [cId_one_zero, mat2C_10, mat2C_10]; ring
        · rw [cId_one_one, mat2C_11, mat2C_11]; ring
      have hconj_id : (fun i j => ((d₀ + d₁) / 2) * cId 2 i j) =
          cMatMul A (cMatMul (fun i j => ((d₀ + d₁) / 2) * cId 2 i j) (inv2C A)) := by
        funext i j
        have hm := congrFun (congrFun (cMatMul_inv2C_right hA) i) j
        have hpull : cMatMul A (cMatMul (fun r c => ((d₀ + d₁) / 2) * cId 2 r c) (inv2C A)) i j =
            ((d₀ + d₁) / 2) * cMatMul A (inv2C A) i j := by
          unfold cMatMul
          dsimp only
          simp_rw [Fin.sum_univ_two]
          rw [cId_zero_zero, cId_zero_one, cId_one_zero, cId_one_one]
          ring
        rw [hpull, hm]
      funext i j
      dsimp only [D_M, M]
      rw [htrM]
      have h1 := congrFun (congrFun hconj_id i) j
      rw [h1, ← hdiag]
      unfold cMatMul
      simp_rw [Fin.sum_univ_two]
      ring
    have htrDM : cTrace D_M = 0 := by
      rw [hDM_eq, cTrace_cMatMul_comm A, cMatMul_assoc (cDiag2 γ (-γ)), cMatMul_inv2C_left hA,
        cMatMul_cId_right]
      unfold cTrace cDiag2
      rw [Fin.sum_univ_two, mat2C_00, mat2C_11]
      ring
    have hDM_sq : cTrace (cMatMul D_M D_M) / 2 = γ ^ 2 := by
      rw [hDM_eq, cMatMul_assoc A, cMatMul_assoc (cDiag2 γ (-γ)) (inv2C A),
        ← cMatMul_assoc (inv2C A) A, cMatMul_inv2C_left hA, cMatMul_cId_left,
        ← cMatMul_assoc (cDiag2 γ (-γ)), cTrace_cMatMul_comm A,
        cMatMul_assoc (cMatMul (cDiag2 γ (-γ)) (cDiag2 γ (-γ))), cMatMul_inv2C_left hA,
        cMatMul_cId_right]
      unfold cTrace cMatMul cDiag2
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      rw [mat2C_00, mat2C_01, mat2C_10, mat2C_11]
      ring
    have hγ_ne : γ ≠ 0 := by
      dsimp only [γ]
      intro h0
      apply hd
      linear_combination 2 * h0
    have hP_conj : ∀ (c₀ c₁ : ℂ),
        (fun i j => (c₀ * cId 2 i j + c₁ * D_M i j) / 2) =
          cMatMul A
            (cMatMul (fun i j => (c₀ * cId 2 i j + c₁ * cDiag2 γ (-γ) i j) / 2) (inv2C A)) := by
      intro c₀ c₁
      rw [hDM_eq]
      funext i j
      have hm := congrFun (congrFun (cMatMul_inv2C_right hA) i) j
      unfold cMatMul at hm ⊢
      simp_rw [Fin.sum_univ_two] at hm ⊢
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        · repeat (first | rw [cId_zero_zero] at hm | rw [cId_zero_one] at hm |
            rw [cId_one_zero] at hm | rw [cId_one_one] at hm)
          rw [cId_zero_zero, cId_zero_one, cId_one_zero, cId_one_one]
          linear_combination -(c₀ / 2) * hm
    have hPp_diag : (fun i j => (cId 2 i j + (1 / γ) * cDiag2 γ (-γ) i j) / 2) = cEjj 0 := by
      funext i j
      unfold cDiag2
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
      · rw [cId_zero_zero, cEjj0_00, mat2C_00]; field_simp [hγ_ne]; ring
      · rw [cId_zero_one, cEjj0_01, mat2C_01]; ring
      · rw [cId_one_zero, cEjj0_10, mat2C_10]; ring
      · rw [cId_one_one, cEjj0_11, mat2C_11]; field_simp [hγ_ne]; ring
    have hPm_diag : (fun i j => (cId 2 i j + (-1 / γ) * cDiag2 γ (-γ) i j) / 2) = cEjj 1 := by
      funext i j
      unfold cDiag2
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
      · rw [cId_zero_zero, cEjj1_00, mat2C_00]; field_simp [hγ_ne]; ring
      · rw [cId_zero_one, cEjj1_01, mat2C_01]; ring
      · rw [cId_one_zero, cEjj1_10, mat2C_10]; ring
      · rw [cId_one_one, cEjj1_11, mat2C_11]; field_simp [hγ_ne]; ring
    refine ⟨htrDM, hDM_sq.symm, ?_, ?_⟩
    · have h1 := hP_conj 1 (1 / γ)
      have h1' : (fun i j => (1 * cId 2 i j + (1 / γ) * cDiag2 γ (-γ) i j) / 2) = cEjj 0 := by
        simpa only [one_mul] using hPp_diag
      rw [h1'] at h1
      have heq : (fun i j => (cId 2 i j + D_M i j / γ) / 2) =
          fun i j => (1 * cId 2 i j + (1 / γ) * D_M i j) / 2 := by
        funext i j; ring
      rw [heq, h1]
      rfl
    · have h2 := hP_conj 1 (-1 / γ)
      have h2' : (fun i j => (1 * cId 2 i j + (-1 / γ) * cDiag2 γ (-γ) i j) / 2) = cEjj 1 := by
        simpa only [one_mul] using hPm_diag
      rw [h2'] at h2
      have heq : (fun i j => (cId 2 i j - D_M i j / γ) / 2) =
          fun i j => (1 * cId 2 i j + (-1 / γ) * D_M i j) / 2 := by
        funext i j; ring
      rw [heq, h2]
      rfl

/-- **Claim I4 (PROVED) — Projector Perturbation and Unitary Converse (`[Full General]`)**:
1. Given traceless matrices `D, Dhat` with `‖Dhat - D‖ ≤ b_D`, `‖D‖ ≤ M_D`, `z = tr(D²)/2`,
   `zhat = tr(Dhat²)/2`, and root branch `γ² = z, γhat² = zhat` with `‖γhat + γ‖ ≥ ‖γ‖` and
   `e_z = 2 M_D b_D + b_D² < ‖z‖`, we have `‖zhat - z‖ ≤ e_z` and
   `‖Phat_± - P_±‖ ≤ (b_D + M_D e_z / ‖z‖) / (2 √(‖z‖ - e_z))`.
2. For scalar blocks on a flat channel, right-multiplying `A` by the unitary
   `U = (1/√2)[[1,1],[-1,1]]` preserves `C₀ = A U (A U)ᴴ = A Aᴴ` while moving projectors. -/
theorem i4_perturbation_bound_and_unitary_converse
    (D Dhat : Fin 2 → Fin 2 → ℂ) (γ γhat : ℂ) (M_D b_D : ℝ)
    (htr : cTrace D = 0) (htrhat : cTrace Dhat = 0)
    (hMD : HasUpperBound D M_D) (hbD : HasUpperBound (fun i j => Dhat i j - D i j) b_D)
    (hγ2 : γ ^ 2 = cTrace (cMatMul D D) / 2) (hγhat2 : γhat ^ 2 = cTrace (cMatMul Dhat Dhat) / 2)
    (hz_ne : cTrace (cMatMul D D) / 2 ≠ 0)
    (hez_lt : 2 * M_D * b_D + b_D ^ 2 < ‖cTrace (cMatMul D D) / 2‖)
    (hbranch : ‖γ‖ ≤ ‖γhat + γ‖) :
    let z := cTrace (cMatMul D D) / 2
    let zhat := cTrace (cMatMul Dhat Dhat) / 2
    let e_z := 2 * M_D * b_D + b_D ^ 2
    ‖zhat - z‖ ≤ e_z ∧
    HasUpperBound
      (fun i j => (cId 2 i j + Dhat i j / γhat) / 2 - (cId 2 i j + D i j / γ) / 2)
      ((b_D + M_D * e_z / ‖z‖) / (2 * Real.sqrt (‖z‖ - e_z))) ∧
    ∀ A : Fin 2 → Fin 2 → ℂ, det2C A ≠ 0 →
      let s := (1 / Real.sqrt 2 : ℂ)
      let U := mat2C s s (-s) s
      cMatMul U (cAdj U) = cId 2 ∧
      cMatMul (cMatMul A U) (cAdj (cMatMul A U)) = cMatMul A (cAdj A) ∧
      (colProj U 0 ≠ cEjj 0 ∧ colProj U 0 ≠ cEjj 1) := by
  intro z zhat e_z
  have hsqD : cMatMul D D = fun i j => z * cId 2 i j := by
    have hD11 : D 1 1 = -D 0 0 := by
      unfold cTrace at htr; rw [Fin.sum_univ_two] at htr; exact eq_neg_of_add_eq_zero_right htr
    funext i j; dsimp only [z]; unfold cTrace cMatMul
    simp_rw [Fin.sum_univ_two]
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
    · rw [cId_zero_zero, hD11]; ring
    · rw [cId_zero_one, hD11]; ring
    · rw [cId_one_zero, hD11]; ring
    · rw [cId_one_one, hD11]; ring
  have hsqDhat : cMatMul Dhat Dhat = fun i j => zhat * cId 2 i j := by
    have hD11 : Dhat 1 1 = -Dhat 0 0 := by
      unfold cTrace at htrhat
      rw [Fin.sum_univ_two] at htrhat
      exact eq_neg_of_add_eq_zero_right htrhat
    funext i j; dsimp only [zhat]; unfold cTrace cMatMul
    simp_rw [Fin.sum_univ_two]
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
    · rw [cId_zero_zero, hD11]; ring
    · rw [cId_zero_one, hD11]; ring
    · rw [cId_one_zero, hD11]; ring
    · rw [cId_one_one, hD11]; ring
  have hsq_diff : (fun i j => cMatMul Dhat Dhat i j - cMatMul D D i j) =
      fun i j => (zhat - z) * cId 2 i j := by
    funext i j
    have h1 := congrFun (congrFun hsqDhat i) j
    have h2 := congrFun (congrFun hsqD i) j
    rw [h1, h2]
    ring
  have hdiff_bound : HasUpperBound (fun i j => cMatMul Dhat Dhat i j - cMatMul D D i j) e_z := by
    have hdecomp : (fun i j => cMatMul Dhat Dhat i j - cMatMul D D i j) =
        fun i j =>
          cMatMul D (fun r c => Dhat r c - D r c) i j +
            (cMatMul (fun r c => Dhat r c - D r c) D i j +
              cMatMul (fun r c => Dhat r c - D r c) (fun r c => Dhat r c - D r c) i j) := by
      funext i j; unfold cMatMul; simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
    rw [hdecomp]
    have ht1 := hasUpperBound_cMatMul hMD hbD
    have ht2 := hasUpperBound_cMatMul hbD hMD
    have ht3 := hasUpperBound_cMatMul hbD hbD
    have hcomb := hasUpperBound_add ht1 (hasUpperBound_add ht2 ht3)
    have hbd : M_D * b_D + (b_D * M_D + b_D * b_D) = e_z := by dsimp [e_z]; ring
    rwa [hbd] at hcomb
  have hz_diff : ‖zhat - z‖ ≤ e_z := by
    let he1 : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0
    have he1_norm : cSqNorm he1 = 1 := by
      unfold cSqNorm he1; rw [Fin.sum_univ_two]; simp
    have hv := hdiff_bound.2 he1
    have hact : cMatVec (fun i j => cMatMul Dhat Dhat i j - cMatMul D D i j) he1 =
        fun i => (zhat - z) * he1 i := by
      rw [hsq_diff]
      funext i
      unfold cMatVec
      rw [Fin.sum_univ_two]
      have he10 : he1 0 = 1 := rfl
      have he11 : he1 1 = 0 := by simp [he1]
      dsimp only
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · rw [cId_zero_zero, cId_zero_one, he10, he11]; ring
      · rw [cId_one_zero, cId_one_one, he10, he11]; ring
    rw [hact] at hv
    have hnorm_lhs : cSqNorm (fun i => (zhat - z) * he1 i) = ‖zhat - z‖ ^ 2 := by
      have he1_sum : (∑ i : Fin 2, Complex.normSq (he1 i)) = 1 := he1_norm
      unfold cSqNorm
      simp_rw [Complex.normSq_mul, ← Finset.mul_sum, he1_sum, mul_one, Complex.normSq_eq_norm_sq]
    rw [hnorm_lhs, he1_norm, mul_one] at hv
    have hle := Real.sqrt_le_sqrt hv
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hdiff_bound.1] at hle
    exact hle
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hdiff_sub_pos : 0 < ‖z‖ - e_z := sub_pos.mpr hez_lt
  have hzhat_ge : ‖z‖ - e_z ≤ ‖zhat‖ := by
    have htri : ‖z‖ ≤ ‖zhat‖ + ‖zhat - z‖ := by
      have heq : z = zhat - (zhat - z) := by ring
      calc
        ‖z‖ = ‖zhat - (zhat - z)‖ := congrArg norm heq
        _ ≤ ‖zhat‖ + ‖zhat - z‖ := norm_sub_le _ _
    linarith [hz_diff]
  have hγ_norm : ‖γ‖ = Real.sqrt ‖z‖ := by
    have hsq : ‖γ‖ ^ 2 = ‖z‖ := by rw [← Complex.norm_pow, hγ2]
    calc
      ‖γ‖ = Real.sqrt (‖γ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg γ)).symm
      _ = Real.sqrt ‖z‖ := by rw [hsq]
  have hγ_pos : 0 < ‖γ‖ := by rw [hγ_norm]; exact Real.sqrt_pos.mpr hz_pos
  have hγ_ne : γ ≠ 0 := norm_ne_zero_iff.mp hγ_pos.ne'
  have hγhat_low : Real.sqrt (‖z‖ - e_z) ≤ ‖γhat‖ := by
    have hsq : ‖γhat‖ ^ 2 = ‖zhat‖ := by rw [← Complex.norm_pow, hγhat2]
    rw [← Real.sqrt_sq (norm_nonneg γhat), hsq]
    exact Real.sqrt_le_sqrt hzhat_ge
  have hγhat_pos : 0 < ‖γhat‖ := lt_of_lt_of_le (Real.sqrt_pos.mpr hdiff_sub_pos) hγhat_low
  have hγhat_ne : γhat ≠ 0 := norm_ne_zero_iff.mp hγhat_pos.ne'
  have hγ_diff : ‖γhat - γ‖ ≤ e_z / ‖γ‖ := by
    have hfac : (γhat - γ) * (γhat + γ) = zhat - z := by
      calc
        (γhat - γ) * (γhat + γ) = γhat ^ 2 - γ ^ 2 := by ring
        _ = zhat - z := by rw [hγhat2, hγ2]
    have hnorm : ‖γhat - γ‖ * ‖γhat + γ‖ = ‖zhat - z‖ := by
      rw [← Complex.norm_mul, hfac]
    have hle1 : ‖γhat - γ‖ * ‖γ‖ ≤ e_z := by
      have hmul := mul_le_mul_of_nonneg_left hbranch (norm_nonneg (γhat - γ))
      linarith [hnorm, hz_diff]
    exact (le_div_iff₀ hγ_pos).mpr hle1
  have hp_diff : HasUpperBound
      (fun i j => (cId 2 i j + Dhat i j / γhat) / 2 - (cId 2 i j + D i j / γ) / 2)
      ((b_D + M_D * e_z / ‖z‖) / (2 * Real.sqrt (‖z‖ - e_z))) := by
    have hdecomp :
        (fun i j => (cId 2 i j + Dhat i j / γhat) / 2 - (cId 2 i j + D i j / γ) / 2) =
        fun i j => (1 / (2 * γhat)) * (Dhat i j - D i j) +
          ((γ - γhat) / (2 * γ * γhat)) * D i j := by
      funext i j
      field_simp [hγ_ne, hγhat_ne]
      ring
    rw [hdecomp]
    have h1 := hasUpperBound_smul (1 / (2 * γhat)) hbD
    have h2 := hasUpperBound_smul ((γ - γhat) / (2 * γ * γhat)) hMD
    have hsum := hasUpperBound_add h1 h2
    have hez_nn : 0 ≤ e_z := le_trans (norm_nonneg _) hz_diff
    refine ⟨div_nonneg (add_nonneg hbD.1 (div_nonneg (mul_nonneg hMD.1 hez_nn) (norm_nonneg _)))
      (by positivity), fun v => ?_⟩
    have h2C : ‖(2 : ℂ)‖ = 2 := by norm_num
    have hsc1 : ‖1 / (2 * γhat)‖ * b_D ≤ b_D / (2 * Real.sqrt (‖z‖ - e_z)) := by
      rw [norm_div, norm_one, Complex.norm_mul, h2C]
      have hinv : (2 * ‖γhat‖)⁻¹ ≤ (2 * Real.sqrt (‖z‖ - e_z))⁻¹ := by
        have hs_pos : 0 < 2 * Real.sqrt (‖z‖ - e_z) :=
          mul_pos (by norm_num) (Real.sqrt_pos.mpr hdiff_sub_pos)
        exact inv_anti₀ hs_pos (by linarith)
      calc
        1 / (2 * ‖γhat‖) * b_D = (2 * ‖γhat‖)⁻¹ * b_D := by rw [one_div]
        _ ≤ (2 * Real.sqrt (‖z‖ - e_z))⁻¹ * b_D := mul_le_mul_of_nonneg_right hinv hbD.1
        _ = b_D / (2 * Real.sqrt (‖z‖ - e_z)) := by ring
    have hsc2 : ‖(γ - γhat) / (2 * γ * γhat)‖ * M_D ≤
        (M_D * e_z / ‖z‖) / (2 * Real.sqrt (‖z‖ - e_z)) := by
      rw [norm_div, norm_sub_rev γ γhat, Complex.norm_mul, Complex.norm_mul, h2C]
      have hnorm_num : ‖γhat - γ‖ / (2 * ‖γ‖ * ‖γhat‖) * M_D ≤
          (e_z / ‖γ‖) / (2 * ‖γ‖ * Real.sqrt (‖z‖ - e_z)) * M_D := by
        have hden : 2 * ‖γ‖ * Real.sqrt (‖z‖ - e_z) ≤ 2 * ‖γ‖ * ‖γhat‖ :=
          mul_le_mul_of_nonneg_left hγhat_low (by positivity)
        have hpos_d : 0 < 2 * ‖γ‖ * Real.sqrt (‖z‖ - e_z) :=
          mul_pos (mul_pos (by norm_num) hγ_pos) (Real.sqrt_pos.mpr hdiff_sub_pos)
        have hinv_le : (2 * ‖γ‖ * ‖γhat‖)⁻¹ ≤ (2 * ‖γ‖ * Real.sqrt (‖z‖ - e_z))⁻¹ :=
          inv_anti₀ hpos_d hden
        have h0 : 0 ≤ e_z / ‖γ‖ := div_nonneg hez_nn hγ_pos.le
        calc
          ‖γhat - γ‖ / (2 * ‖γ‖ * ‖γhat‖) * M_D
              = ‖γhat - γ‖ * (2 * ‖γ‖ * ‖γhat‖)⁻¹ * M_D := by rw [div_eq_mul_inv]
          _ ≤ (e_z / ‖γ‖) * (2 * ‖γ‖ * Real.sqrt (‖z‖ - e_z))⁻¹ * M_D := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul hγ_diff hinv_le (inv_nonneg.mpr (by positivity)) h0) hMD.1
          _ = (e_z / ‖γ‖) / (2 * ‖γ‖ * Real.sqrt (‖z‖ - e_z)) * M_D := by
              rw [div_eq_mul_inv (e_z / ‖γ‖)]
      have hsq_eq : ‖γ‖ * ‖γ‖ = ‖z‖ := by rw [← sq, hγ_norm, Real.sq_sqrt hz_pos.le]
      have halg : (e_z / ‖γ‖) / (2 * ‖γ‖ * Real.sqrt (‖z‖ - e_z)) * M_D =
          (M_D * e_z / ‖z‖) / (2 * Real.sqrt (‖z‖ - e_z)) := by
        have hs_ne : Real.sqrt (‖z‖ - e_z) ≠ 0 := (Real.sqrt_pos.mpr hdiff_sub_pos).ne'
        field_simp [hγ_pos.ne', hz_pos.ne', hs_ne]
        rw [← hsq_eq]
        ring
      linarith [hnorm_num, halg]
    have htot : ‖1 / (2 * γhat)‖ * b_D + ‖(γ - γhat) / (2 * γ * γhat)‖ * M_D ≤
        (b_D + M_D * e_z / ‖z‖) / (2 * Real.sqrt (‖z‖ - e_z)) := by
      have hadd := add_le_add hsc1 hsc2
      have hrhs : b_D / (2 * Real.sqrt (‖z‖ - e_z)) +
          (M_D * e_z / ‖z‖) / (2 * Real.sqrt (‖z‖ - e_z)) =
          (b_D + M_D * e_z / ‖z‖) / (2 * Real.sqrt (‖z‖ - e_z)) := by ring
      linarith
    calc
      cSqNorm (cMatVec _ v) ≤
          (‖1 / (2 * γhat)‖ * b_D + ‖(γ - γhat) / (2 * γ * γhat)‖ * M_D) ^ 2 * cSqNorm v :=
        hsum.2 v
      _ ≤ ((b_D + M_D * e_z / ‖z‖) / (2 * Real.sqrt (‖z‖ - e_z))) ^ 2 * cSqNorm v :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (add_nonneg (mul_nonneg (norm_nonneg _) hbD.1)
            (mul_nonneg (norm_nonneg _) hMD.1)) htot 2) (cSqNorm_nonneg v)
  refine ⟨hz_diff, hp_diff, fun A _hA => ?_⟩
  set s := (1 / Real.sqrt 2 : ℂ)
  set U := mat2C s s (-s) s
  have hsc : starRingEnd ℂ s = s := by
    dsimp only [s]; simp only [map_div₀, map_one, Complex.conj_ofReal]
  have hs2 : s * s = 1 / 2 := by
    dsimp only [s]
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hmul2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by rw [← sq]; exact hsq2
    rw [div_mul_div_comm, one_mul, hmul2]
  have hUU : cMatMul U (cAdj U) = cId 2 := by
    funext i j
    unfold cMatMul U cAdj
    rw [Fin.sum_univ_two]
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl <;>
      (repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11]))
    · rw [cId_zero_zero, hsc]; linear_combination 2 * hs2
    · rw [cId_zero_one, map_neg, hsc]; ring
    · rw [cId_one_zero, hsc]; ring
    · rw [cId_one_one, map_neg, hsc]; linear_combination 2 * hs2
  have hAUA : cMatMul (cMatMul A U) (cAdj (cMatMul A U)) = cMatMul A (cAdj A) := by
    rw [cAdj_cMatMul, cMatMul_assoc A U, ← cMatMul_assoc U (cAdj U), hUU, cMatMul_cId_left]
  have hdetU : det2C U = 1 := by
    unfold det2C U
    rw [mat2C_00, mat2C_01, mat2C_10, mat2C_11]
    linear_combination 2 * hs2
  have hP_ne0 : colProj U 0 ≠ cEjj 0 := by
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    unfold colProj cMatMul inv2C adj2C U at h01
    rw [hdetU, inv_one] at h01
    simp_rw [Fin.sum_univ_two] at h01
    rw [mat2C_00, mat2C_01] at h01
    repeat (first | rw [cEjj0_00] at h01 | rw [cEjj0_01] at h01 |
      rw [cEjj0_10] at h01 | rw [cEjj0_11] at h01)
    have hs0 : s * s = 0 := by linear_combination -h01
    rw [hs2] at hs0
    norm_num at hs0
  have hP_ne1 : colProj U 0 ≠ cEjj 1 := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    unfold colProj cMatMul inv2C adj2C U at h00
    rw [hdetU, inv_one] at h00
    simp_rw [Fin.sum_univ_two] at h00
    rw [mat2C_00, mat2C_01, mat2C_10, mat2C_11] at h00
    rw [cEjj0_00, cEjj0_01, cEjj0_10, cEjj0_11, cEjj1_00] at h00
    have hs0 : s * s = 0 := by linear_combination h00
    rw [hs2] at hs0
    norm_num at hs0
  exact ⟨hUU, hAUA, hP_ne0, hP_ne1⟩

/-- Length-`F` discrete Fourier transform coefficient at bin `k`. -/
noncomputable def dftCoeff {F : ℕ} (x : Fin F → ℂ) (k : Fin F) : ℂ :=
  ∑ t : Fin F, x t * phaseFactor (-2 * Real.pi * (k : ℝ) * (t : ℝ) / (F : ℝ))

/-- **Claim I4 (PROVED) — Off-Grid All-Cycle DFT Invertibility and Detection (`[Full General]`)**:
For any length `F ≥ 1` and any sequence `x : Fin F → ℂ`, the inverse DFT reconstructs
`F * x_s = ∑_k dftCoeff x k * exp(2π i k s / F)`. Consequently, any nonzero sequence (even an
off-grid oscillation) has at least one nonzero DFT coefficient. -/
theorem i4_dft_offgrid_nonzero_detection {F : ℕ} (hF : 0 < F) (x : Fin F → ℂ) :
    (∀ s : Fin F,
      (∑ k : Fin F, dftCoeff x k * phaseFactor (2 * Real.pi * (k : ℝ) * (s : ℝ) / (F : ℝ))) =
        (F : ℂ) * x s) ∧
    ((∃ s : Fin F, x s ≠ 0) → ∃ k : Fin F, dftCoeff x k ≠ 0) := by
  have hF_pos : (0 : ℝ) < (F : ℝ) := Nat.cast_pos.mpr hF
  have hF_neR : (F : ℝ) ≠ 0 := hF_pos.ne'
  have hF_neC : (F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hF.ne'
  have hidft : ∀ s : Fin F,
      (∑ k : Fin F, dftCoeff x k * phaseFactor (2 * Real.pi * (k : ℝ) * (s : ℝ) / (F : ℝ))) =
        (F : ℂ) * x s := by
    intro s
    have h1 : ∀ k : Fin F,
        dftCoeff x k * phaseFactor (2 * Real.pi * (k : ℝ) * (s : ℝ) / (F : ℝ)) =
          ∑ t : Fin F, x t * phaseFactor (-2 * Real.pi * (k : ℝ) * (t : ℝ) / (F : ℝ) +
            2 * Real.pi * (k : ℝ) * (s : ℝ) / (F : ℝ)) := by
      intro k
      unfold dftCoeff
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [mul_assoc, phaseFactor_mul]
    rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_comm]
    have hterm : ∀ t : Fin F,
        (∑ k : Fin F,
          x t * phaseFactor (-2 * Real.pi * (k : ℝ) * (t : ℝ) / (F : ℝ) +
            2 * Real.pi * (k : ℝ) * (s : ℝ) / (F : ℝ))) =
        if t = s then (F : ℂ) * x s else 0 := by
      intro t
      have hphase : ∀ k : Fin F,
          phaseFactor (-2 * Real.pi * (k : ℝ) * (t : ℝ) / (F : ℝ) +
            2 * Real.pi * (k : ℝ) * (s : ℝ) / (F : ℝ)) =
            (phaseFactor (2 * Real.pi * ((s : ℝ) - (t : ℝ)) / (F : ℝ))) ^ (k : ℕ) := by
        intro k
        unfold phaseFactor
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      simp_rw [hphase, ← Finset.mul_sum]
      by_cases hts : t = s
      · subst hts
        rw [sub_self, mul_zero, zero_div]
        simp only [↓reduceIte]
        have h1 : phaseFactor 0 = 1 := by unfold phaseFactor; simp
        rw [h1]
        simp only [one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
        ring
      · simp only [hts, ↓reduceIte]
        set θ : ℝ := 2 * Real.pi * ((s : ℝ) - (t : ℝ)) / (F : ℝ)
        set ζ : ℂ := phaseFactor θ
        have hpow : ζ ^ F = 1 := by
          unfold ζ phaseFactor
          rw [← Complex.exp_nat_mul]
          have harg : (F : ℂ) * (↑θ * Complex.I) =
              (((s : ℤ) - (t : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            dsimp only [θ]
            push_cast
            field_simp [hF_neR]
          rw [harg]
          have hper := Complex.exp_periodic.int_mul ((s : ℤ) - (t : ℤ)) 0
          rw [zero_add, Complex.exp_zero] at hper
          exact hper
        have hne1 : ζ ≠ 1 := by
          intro h1
          have hre := congrArg Complex.re h1
          have hcos : Real.cos θ = 1 := by
            unfold ζ phaseFactor at hre
            rw [Complex.exp_mul_I] at hre
            have hcos_eq : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I).re =
                Real.cos θ := by
              rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.ofReal_re,
                Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
              ring
            rwa [hcos_eq, Complex.one_re] at hre
          have hlo : -(2 * Real.pi) < θ := by
            dsimp only [θ]
            rw [lt_div_iff₀ hF_pos]
            have ht_lt : (t : ℝ) < (F : ℝ) := Nat.cast_lt.mpr t.isLt
            have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
            nlinarith [Real.pi_pos]
          have hhi : θ < 2 * Real.pi := by
            dsimp only [θ]
            rw [div_lt_iff₀ hF_pos]
            have hs_lt : (s : ℝ) < (F : ℝ) := Nat.cast_lt.mpr s.isLt
            have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
            nlinarith [Real.pi_pos]
          have hθ0 := (Real.cos_eq_one_iff_of_lt_of_lt hlo hhi).mp hcos
          have hst_ne : (s : ℝ) - (t : ℝ) ≠ 0 := by
            intro hsub
            apply hts
            apply Fin.ext
            exact Nat.cast_inj.mp (sub_eq_zero.mp hsub).symm
          dsimp only [θ] at hθ0
          have hzero : 2 * Real.pi * ((s : ℝ) - (t : ℝ)) = 0 :=
            (div_eq_zero_iff.mp hθ0).resolve_right hF_neR
          rcases mul_eq_zero.mp hzero with h2pi | hst0
          · linarith [Real.pi_pos]
          · exact hst_ne hst0
        have hsum_range : (∑ k : Fin F, ζ ^ (k : ℕ)) = ∑ k ∈ Finset.range F, ζ ^ k :=
          Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) F
        have hcancel := h1_nonzero_cycle_stationary_noise_cancellation ζ 1 hne1 hpow
        simp_rw [mul_one] at hcancel
        rw [hsum_range, hcancel, mul_zero]
    rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_ite_eq']
    simp
  refine ⟨hidft, fun ⟨s, hs⟩ => ?_⟩
  by_contra hall0
  push Not at hall0
  have hsum0 : (∑ k : Fin F,
      dftCoeff x k * phaseFactor (2 * Real.pi * (k : ℝ) * (s : ℝ) / (F : ℝ))) = 0 :=
    Finset.sum_eq_zero (fun k _ => by rw [hall0 k, zero_mul])
  rw [hidft s] at hsum0
  exact hs ((mul_eq_zero.mp hsum0).resolve_left hF_neC)

end ClaimI4

/-! ## Section 9: `I5` — Growing Frequency Graphs: Lifted Bilinear Equations and Linear Solve -/

section ClaimI5

/-- **Claim I5 (PROVED) — Lifted Bilinear Equations (34) and Real Isometry (`[Full General]`)**:
With `u_f = X_{f,01}` and `w_f = conj(X_{f,10})` on off-diagonal `X_f = [[0, u_f], [conj w_f, 0]]`,
the `(0,1)` entry of `(I + X_f) D (I + X_g)ᴴ` is `D_{01} + D_{11} u_f + D_{00} w_g + D_{10} u_f w_g`
(complex bilinear without conjugating unknowns), the conjugate `(1,0)` entry swaps `(f, g)` and
replaces `D` by `Dᴴ`, and `(X_{01}, X_{10}) ↦ (u, w)` is an exact real norm isometry. -/
theorem i5_lifted_equation_and_real_isometry (D : Fin 2 → Fin 2 → ℂ) (u_f w_f u_g w_g : ℂ) :
    let Xf := mat2C 0 u_f (starRingEnd ℂ w_f) 0
    let Xg := mat2C 0 u_g (starRingEnd ℂ w_g) 0
    let Zf : Fin 2 → Fin 2 → ℂ := fun i j => cId 2 i j + Xf i j
    let Zg : Fin 2 → Fin 2 → ℂ := fun i j => cId 2 i j + Xg i j
    let res := cMatMul Zf (cMatMul D (cAdj Zg))
    res 0 1 = D 0 1 + D 1 1 * u_f + D 0 0 * w_g + D 1 0 * u_f * w_g ∧
    starRingEnd ℂ (res 1 0) =
      (cAdj D) 0 1 + (cAdj D) 1 1 * u_g + (cAdj D) 0 0 * w_f + (cAdj D) 1 0 * u_g * w_f ∧
    Complex.normSq (Xf 0 1) + Complex.normSq (Xf 1 0) =
      Complex.normSq u_f + Complex.normSq w_f := by
  intro Xf Xg Zf Zg res
  refine ⟨?_, ?_, ?_⟩
  · unfold res Zf Zg Xf Xg cMatMul cAdj
    simp_rw [Fin.sum_univ_two]
    repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
    repeat (first | rw [cId_zero_zero] | rw [cId_zero_one] | rw [cId_one_zero] | rw [cId_one_one])
    simp only [map_add, map_zero, map_one, Complex.conj_conj]
    ring
  · unfold res Zf Zg Xf Xg cMatMul cAdj
    simp_rw [Fin.sum_univ_two]
    repeat (first | rw [mat2C_00] | rw [mat2C_01] | rw [mat2C_10] | rw [mat2C_11])
    repeat (first | rw [cId_zero_zero] | rw [cId_zero_one] | rw [cId_one_zero] | rw [cId_one_one])
    simp only [map_add, map_mul, map_zero, map_one, Complex.conj_conj]
    ring
  · unfold Xf
    rw [mat2C_01, mat2C_10]
    rw [Complex.normSq_conj]

/-- Cycle linear equations `a_k t_k + b_k t_{(k+1) mod L} = r_k` on `k : Fin L`. -/
def CycleEqs {L : ℕ} (hL : 0 < L) (a b r t : Fin L → ℂ) : Prop :=
  ∀ k : Fin L, a k * t k + b k * t ⟨(k.1 + 1) % L, Nat.mod_lt _ hL⟩ = r k

/-- Forward cycle holonomy multiplier `∏_{j=0}^{k-1} (-a_j / b_j)`. -/
noncomputable def cycleAlpha {L : ℕ} (a b : Fin L → ℂ) (_hL : 0 < L) : ℕ → ℂ
  | 0 => 1
  | k + 1 =>
    if hk : k < L then (-a ⟨k, hk⟩ / b ⟨k, hk⟩) * cycleAlpha a b _hL k
    else cycleAlpha a b _hL k

/-- Forward cycle affine constant `β_k`. -/
noncomputable def cycleBeta {L : ℕ} (a b r : Fin L → ℂ) (_hL : 0 < L) : ℕ → ℂ
  | 0 => 0
  | k + 1 =>
    if hk : k < L then
      r ⟨k, hk⟩ / b ⟨k, hk⟩ + (-a ⟨k, hk⟩ / b ⟨k, hk⟩) * cycleBeta a b r _hL k
    else cycleBeta a b r _hL k

lemma cycleAlpha_succ_lt {L : ℕ} (a b : Fin L → ℂ) (hL : 0 < L) {k : ℕ} (hk : k < L) :
    cycleAlpha a b hL (k + 1) = (-a ⟨k, hk⟩ / b ⟨k, hk⟩) * cycleAlpha a b hL k := by
  simp only [cycleAlpha, hk, ↓reduceDIte]

lemma cycleBeta_succ_lt {L : ℕ} (a b r : Fin L → ℂ) (hL : 0 < L) {k : ℕ} (hk : k < L) :
    cycleBeta a b r hL (k + 1) =
      r ⟨k, hk⟩ / b ⟨k, hk⟩ + (-a ⟨k, hk⟩ / b ⟨k, hk⟩) * cycleBeta a b r hL k := by
  simp only [cycleBeta, hk, ↓reduceDIte]

/-- **Claim I5 (PROVED) — Cycle Holonomy Linear Solve Criterion (`[Full General]`)**:
On any cycle of length `L ≥ 1` with `b_k ≠ 0` (`a_k t_k + b_k t_{(k+1) mod L} = r_k`),
every solution satisfies the affine holonomy equation `t₀ = c + d · t₀` where
`d = ∏_{k < L} (-a_k / b_k)`. Consequently, the cycle system has a unique solution for every
right-hand side `r` **if and only if** `d ≠ 1`. -/
theorem i5_cycle_holonomy_linear_solve_iff {L : ℕ} (hL : 0 < L)
    (a b : Fin L → ℂ) (hb : ∀ k : Fin L, b k ≠ 0) :
    let d := cycleAlpha a b hL L
    (∀ r : Fin L → ℂ, ∃! t : Fin L → ℂ, CycleEqs hL a b r t) ↔ d ≠ 1 := by
  intro d
  have hchar : ∀ (r t : Fin L → ℂ), CycleEqs hL a b r t →
      (∀ (k : ℕ) (hk : k < L),
        t ⟨k, hk⟩ = cycleAlpha a b hL k * t ⟨0, hL⟩ + cycleBeta a b r hL k) ∧
      t ⟨0, hL⟩ = d * t ⟨0, hL⟩ + cycleBeta a b r hL L := by
    intro r t hEq
    have hstep : ∀ k : ℕ, k ≤ L →
        (if hk : k < L then t ⟨k, hk⟩ else t ⟨0, hL⟩) =
          cycleAlpha a b hL k * t ⟨0, hL⟩ + cycleBeta a b r hL k := by
      intro k hkL
      induction k with
      | zero =>
        simp only [hL, ↓reduceDIte, cycleAlpha, cycleBeta, one_mul, add_zero]
      | succ k ih =>
        have hk_lt : k < L := Nat.lt_of_succ_le hkL
        have ih' := ih (Nat.le_of_lt hk_lt)
        simp only [hk_lt, ↓reduceDIte] at ih'
        have heq_k := hEq ⟨k, hk_lt⟩
        have hb_ne : b ⟨k, hk_lt⟩ ≠ 0 := hb ⟨k, hk_lt⟩
        have ht_next : (if hk1 : k + 1 < L then t ⟨k + 1, hk1⟩ else t ⟨0, hL⟩) =
            t ⟨(k + 1) % L, Nat.mod_lt _ hL⟩ := by
          by_cases hk1 : k + 1 < L
          · simp only [hk1, ↓reduceDIte]
            congr 1
            exact Fin.ext (Nat.mod_eq_of_lt hk1).symm
          · have hk1_eq : k + 1 = L := Nat.le_antisymm hkL (not_lt.mp hk1)
            simp only [hk1, ↓reduceDIte]
            congr 1
            exact Fin.ext (by dsimp only; rw [hk1_eq, Nat.mod_self])
        rw [ht_next]
        have hsolve : t ⟨(k + 1) % L, Nat.mod_lt _ hL⟩ =
            r ⟨k, hk_lt⟩ / b ⟨k, hk_lt⟩ + (-a ⟨k, hk_lt⟩ / b ⟨k, hk_lt⟩) * t ⟨k, hk_lt⟩ := by
          field_simp [hb_ne]
          linear_combination heq_k
        rw [hsolve, ih', cycleAlpha_succ_lt a b hL hk_lt, cycleBeta_succ_lt a b r hL hk_lt]
        ring
    refine ⟨fun k hk => ?_, ?_⟩
    · have hs := hstep k hk.le
      simpa [hk] using hs
    · have hs := hstep L le_rfl
      simpa [lt_irrefl] using hs
  constructor
  · intro huniq
    by_contra hd1
    have ht1 : CycleEqs hL a b (fun _ => 0) (fun k => cycleAlpha a b hL k.1) := by
      intro k
      rcases k with ⟨k, hk⟩
      by_cases hk1 : k + 1 < L
      · have hmod : ⟨(k + 1) % L, Nat.mod_lt _ hL⟩ = (⟨k + 1, hk1⟩ : Fin L) :=
          Fin.ext (Nat.mod_eq_of_lt hk1)
        rw [hmod]
        change a ⟨k, hk⟩ * cycleAlpha a b hL k +
            b ⟨k, hk⟩ * cycleAlpha a b hL (k + 1) = 0
        rw [cycleAlpha_succ_lt a b hL hk]
        field_simp [hb ⟨k, hk⟩]
        ring
      · have hk1_eq : k + 1 = L := Nat.le_antisymm hk (not_lt.mp hk1)
        have hmod : ⟨(k + 1) % L, Nat.mod_lt _ hL⟩ = (⟨0, hL⟩ : Fin L) :=
          Fin.ext (by dsimp only; rw [hk1_eq, Nat.mod_self])
        rw [hmod]
        change a ⟨k, hk⟩ * cycleAlpha a b hL k + b ⟨k, hk⟩ * cycleAlpha a b hL 0 = 0
        have hαL : (-a ⟨k, hk⟩ / b ⟨k, hk⟩) * cycleAlpha a b hL k = 1 := by
          rw [← cycleAlpha_succ_lt a b hL hk, hk1_eq]
          exact hd1
        have hα0 : cycleAlpha a b hL 0 = 1 := rfl
        rw [hα0]
        have hmul : a ⟨k, hk⟩ * cycleAlpha a b hL k = -b ⟨k, hk⟩ := by
          field_simp [hb ⟨k, hk⟩] at hαL
          linear_combination -hαL
        rw [hmul]
        ring
    have ht_zero : CycleEqs hL a b (fun _ => 0) (fun _ => 0) := by
      intro k; ring
    have heq1 := (huniq (fun _ => 0)).unique ht1 ht_zero
    have h0_eq := congrFun heq1 ⟨0, hL⟩
    change cycleAlpha a b hL 0 = 0 at h0_eq
    unfold cycleAlpha at h0_eq
    exact one_ne_zero h0_eq
  · intro hd_ne r
    let t₀ : ℂ := cycleBeta a b r hL L / (1 - d)
    let t : Fin L → ℂ := fun k => cycleAlpha a b hL k.1 * t₀ + cycleBeta a b r hL k.1
    have h1md : 1 - d ≠ 0 := sub_ne_zero.mpr (Ne.symm hd_ne)
    have ht_sol : CycleEqs hL a b r t := by
      intro k
      rcases k with ⟨k, hk⟩
      by_cases hk1 : k + 1 < L
      · have hmod : ⟨(k + 1) % L, Nat.mod_lt _ hL⟩ = (⟨k + 1, hk1⟩ : Fin L) :=
          Fin.ext (Nat.mod_eq_of_lt hk1)
        rw [hmod]
        dsimp only [t]
        rw [cycleAlpha_succ_lt a b hL hk, cycleBeta_succ_lt a b r hL hk]
        field_simp [hb ⟨k, hk⟩]
        ring
      · have hk1_eq : k + 1 = L := Nat.le_antisymm hk (not_lt.mp hk1)
        have hmod : ⟨(k + 1) % L, Nat.mod_lt _ hL⟩ = (⟨0, hL⟩ : Fin L) :=
          Fin.ext (by dsimp only; rw [hk1_eq, Nat.mod_self])
        rw [hmod]
        dsimp only [t]
        have hα0 : cycleAlpha a b hL 0 = 1 := rfl
        have hβ0 : cycleBeta a b r hL 0 = 0 := rfl
        rw [hα0, hβ0, one_mul, add_zero]
        have ht₀_eq : t₀ = d * t₀ + cycleBeta a b r hL L := by
          dsimp only [t₀]
          field_simp [h1md]
          ring
        have hstepα : d = (-a ⟨k, hk⟩ / b ⟨k, hk⟩) * cycleAlpha a b hL k := by
          dsimp only [d]
          rw [← cycleAlpha_succ_lt a b hL hk]
          exact congrArg (cycleAlpha a b hL) hk1_eq.symm
        have hstepβ : cycleBeta a b r hL L =
            r ⟨k, hk⟩ / b ⟨k, hk⟩ + (-a ⟨k, hk⟩ / b ⟨k, hk⟩) * cycleBeta a b r hL k := by
          rw [← cycleBeta_succ_lt a b r hL hk]
          exact congrArg (cycleBeta a b r hL) hk1_eq.symm
        rw [hstepα, hstepβ] at ht₀_eq
        field_simp [hb ⟨k, hk⟩] at ht₀_eq
        linear_combination ht₀_eq
    refine ⟨t, ht_sol, fun t' ht' => ?_⟩
    obtain ⟨hform, hclose⟩ := hchar r t' ht'
    have ht'0 : t' ⟨0, hL⟩ = t₀ := by
      dsimp only [t₀]
      field_simp [h1md]
      linear_combination hclose
    funext ⟨k, hk⟩
    rw [hform k hk, ht'0]

/-- **Claim I5 (PROVED) — Conditioning Gap (`[Core Algebraic Kernel + Exact Witness]`)**:
A full-rank well-conditioned Jacobian `R` does not guarantee that an arbitrary square row selection
is well-conditioned: selecting weak rows `diag(1, 10⁻⁸)` drops the directional gain from order
`1` to `10⁻⁸`, whereas including the anchor row preserves gain `1`. -/
theorem i5_row_selection_conditioning_gap :
    let eps : ℂ := (10 : ℂ)⁻¹ ^ 8
    let R_weak := cDiag2 1 eps
    let R_good := cDiag2 1 1
    let e₁ : Fin 2 → ℂ := fun i => if i = 1 then 1 else 0
    cSqNorm e₁ = 1 ∧
    cSqNorm (cMatVec R_weak e₁) = ((10 : ℝ)⁻¹ ^ 8) ^ 2 ∧
    HasLowerGain R_good 1 := by
  intro eps R_weak R_good e₁
  refine ⟨?_, ?_, ?_⟩
  · unfold cSqNorm e₁
    rw [Fin.sum_univ_two]
    simp
  · unfold cSqNorm cMatVec R_weak cDiag2 e₁
    simp_rw [Fin.sum_univ_two]
    rw [mat2C_00, mat2C_01, mat2C_10, mat2C_11]
    simp
    dsimp only [eps]
    have h10C : ‖(10 : ℂ)‖ = 10 := by norm_num
    rw [Complex.normSq_eq_norm_sq, Complex.norm_pow, Complex.norm_inv, h10C]
  · refine ⟨zero_le_one, fun v => ?_⟩
    rw [one_pow, one_mul]
    unfold cSqNorm cMatVec R_good cDiag2
    simp_rw [Fin.sum_univ_two]
    rw [mat2C_00, mat2C_01, mat2C_10, mat2C_11]
    simp

end ClaimI5

end UMT3.Ch07
